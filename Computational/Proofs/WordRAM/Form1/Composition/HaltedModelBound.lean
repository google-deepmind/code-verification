/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.Composition.HeadlineRAM
public import Computational.Proofs.LibsignalCli.CliKemFailCouplingDefs  -- proof-setup: allow-public-import
public import Computational.Proofs.LibsignalCli.MainHaltedDefs  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.Assembly  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.CompositionHaltedReds  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.M4ReductionsIface  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.ReSampDist  -- proof-setup: allow-public-import
import Computational.Proofs.LibsignalCli.MainHaltedKeyInd
import Computational.Proofs.LibsignalCli.MainHaltedLazy1Key
import Computational.Proofs.LibsignalCli.MainHaltedPrefix
import Computational.Proofs.E2E.Dsl.CompositionHaltedWitness

/-!
# Parametric Halted Multi-Session Composition Spine (`HaltedModelBound`, SC5)

Untrusted, proofs only. Establishes `targetAdvPerInstanceBounded_of_bh`, the exact tracker
equivalence `gameRSessionTracked_kemFailCoreTracker_eq`, and the parametric halted multi-session
composition telescope `sessionTracked_bias_le_redsHalted`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedModelBound

open scoped BigOperators ENNReal
open OracleSpec OracleComp
open _root_.ReductionDsl (isGameQuery)
open _root_.CryptoGames (Party SMSchemeR)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.LibsignalSession (Crypto GhostState PublicKey ShaCompress)
open _root_.CryptoGames.SM (Adversary ConfigR GameState MakesAtMostQueries deliverR initState
  injectR)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open CryptoVerification.E2E (BHModelInst Bytes SampledSessionKey bhTargetGameSpec
  configRefuseEarlyBobCorr deliverRM injectRM keyIndReductionBudget liftStateT paramsIdsWithSpqr
  sessionSchemeFixedSpk stageOneAsProbComp)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge (KemFailSessionTrack
  challRTrackHalted deliverRTrackHalted gameRTrackHalted initKemFailSessionTrack initKemFailTrack
  oracleImplRTrackHalted sampledSessionPqrOf stepKemFailSend transmitRTrackHalted)
open Computational.Proofs.LibsignalCli.MainHaltedDefs (TargetAdvPerInstanceBounded
  kemFailCoreTracker)
open Computational.Proofs.LibsignalCli.MainHaltedPrefixCore (SessionHaltTracker bhClassifyTarget
  bhE2EDrvImplWithSessionTracked bhE2EExpWithKiSessionTracked bhE2EStepLocalSmSessionTracked
  challRSessionTracked deliverRSessionTracked gameRSessionTracked oracleImplRSessionTracked
  smSchemeTrackState transmitRSessionTracked)
open Computational.Proofs.LibsignalCli.MainHaltedKeyInd (bhE2EDrvImplWithTracked
  bhE2EExpWithKiTracked bhE2EStepLocalSmTracked bhKindRedWithTracked
  boolBias_bhE2EExpWithKiTracked_1KeyReal_true_le)
open Computational.Proofs.LibsignalCli.MainHaltedLazy1Key
  (evalDist_bhPrefixLazyFullExpWithSessionTracked_1KeyReal_eq_bhPrefixExactFullExpWithSessionTracked)
open Computational.Proofs.LibsignalCli.MainHaltedPrefix
  (boolBias_bhE2EExpWithKiSessionTracked_false_le_sum_prefix_steps_of_lazyEq)
open Computational.Proofs.E2E.Dsl.M4ReductionsIface (BhTargetAdvPerInstanceBounded)
open Computational.Proofs.E2E.Dsl.CompositionHaltedWitness (initKemTrack)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (kemFailSessionTracker kindRealExp_eq
  makesAtMostQueries prefixEval_eq redsHalted)

theorem targetAdvPerInstanceBounded_of_bh {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool}
    {b : SignalPqxdh.QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
    (hB : BhTargetAdvPerInstanceBounded S B_A b qStart qs) :
    TargetAdvPerInstanceBounded B_A b qStart qs :=
  ⟨hB.ro, hB.send, hB.recv, hB.tot, hB.on, hB.ctl, hB.start, hB.dr, hB.inst⟩

private theorem liftM_state_run {τ α : Type} (p : ProbComp α) (tr : τ) :
    (liftM p : StateT τ ProbComp α).run tr = (fun a => (a, tr)) <$> p := by
  show (StateT.lift p).run tr = _
  simp [StateT.run_lift, map_eq_bind_pure_comp]

private theorem liftStateT_run_state {σ τ α : Type}
    (m : StateT σ ProbComp α) (s : σ) (tr : τ) :
    ((liftStateT m : StateT σ (StateT τ ProbComp) α).run s).run tr =
      (fun x => (x, tr)) <$> m.run s :=
  liftM_state_run (m.run s) tr

private theorem rawState_run {τ α : Type} (f : τ → ProbComp (α × τ)) (tr : τ) :
    StateT.run f tr = f tr := rfl

private theorem raw_set_bind {τ β : Type} (x : τ) (f : PUnit → StateT τ ProbComp β) (tr : τ) :
    (set x >>= f) tr = (f ()).run x := rfl

private theorem raw_pure_apply {τ α : Type} (a : α) (tr : τ) :
    (pure a : StateT τ ProbComp α) tr = pure (a, tr) := rfl

private theorem deliverRM_smSchemeTrackState_eq {Key St Msg Coins RCoins C τ : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (sm : SMSchemeR Key St Msg Coins RCoins C) (cfg : ConfigR St Msg C) (q : Party × C) :
    deliverRM (smSchemeTrackState (τ := τ) sm) cfg q = liftStateT (deliverR sm cfg q) := by
  rcases q with ⟨P, c⟩; ext s tr
  rw [liftStateT_run_state]
  unfold deliverRM deliverR smSchemeTrackState
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases s.win <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, map_pure]
  cases s.inTransit P.other c with
  | none => simp
  | some _ =>
    dsimp only
    simp only [StateT.run_bind, StateT.run_lift, liftM_state_run, map_eq_bind_pure_comp,
      bind_assoc, pure_bind, Function.comp_apply]
    congr 1; funext rc
    rcases sm.receive (s.st P) c rc with _ | ⟨st', t', i', m'⟩ <;>
      (dsimp only; split_ifs <;> simp [StateT.run_set, StateT.run_pure, map_eq_bind_pure_comp])

private theorem injectRM_smSchemeTrackState_eq {Key St Msg Coins RCoins C τ : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C) :
    injectRM (smSchemeTrackState (τ := τ) sm) Δ qep cfg =
      QueryImpl.mk fun q => liftStateT (injectR sm Δ qep cfg q) := by
  apply QueryImpl.ext; rintro ⟨P, c⟩; ext s tr
  rw [liftStateT_run_state]
  unfold injectRM injectR smSchemeTrackState
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases (s.win || (s.inTransit P.other c).isSome || !(s.safeInj Δ) || !(cfg.injOK c))
  · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift, liftM_state_run,
      map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    congr 1; funext rc
    rcases sm.receive (s.st P) c rc with _ | ⟨st', t', i', m'⟩
    · simp [StateT.run_pure]
    · dsimp only; split_ifs <;> simp [StateT.run_set, StateT.run_pure, map_eq_bind_pure_comp]
  · simp [StateT.run_pure, map_eq_bind_pure_comp]

private theorem kemFailCoreTracker_eq_kemFailSessionTracker {ℓ : ℕ}
    (F : ShaCompress) (K : MlKem) :
    kemFailCoreTracker (St := GhostState Bytes) (Msg := Plain ℓ) (C := Bytes) F K =
      kemFailSessionTracker (ℓ := ℓ) F K := by
  unfold kemFailCoreTracker kemFailSessionTracker initKemTrack
  congr 1
  funext _ Q w res st
  have hpred :
      (fun wp : Bytes × Party => @BEq.beq Bytes instBEqOfDecidableEq wp.1 w && wp.2 == Q.other) =
      (fun wp : Bytes × Party => wp.1 == w && wp.2 == Q.other) := by
    funext wp
    by_cases h : wp.1 = w
    · subst h; simp
    · simp [h, beq_false_of_ne h]
  rw [hpred]
  rcases res with _ | (_ | ⟨_, _, _⟩)
  · rfl
  · rfl
  · cases List.findIdx? (fun wp : Bytes × Party => wp.1 == w && wp.2 == Q.other) st.2.reverse <;>
      rfl

private theorem isQueryBoundP_or_add {ι : Type} {spec : OracleSpec ι} {α : Type}
    {p₁ p₂ p : ι → Prop} [DecidablePred p₁] [DecidablePred p₂] [DecidablePred p]
    (hsplit : ∀ t, p t → p₁ t ∨ p₂ t) {oa : OracleComp spec α} {n₁ n₂ : ℕ}
    (h₁ : oa.IsQueryBoundP p₁ n₁) (h₂ : oa.IsQueryBoundP p₂ n₂) :
    oa.IsQueryBoundP p (n₁ + n₂) := by
  induction oa using OracleComp.inductionOn generalizing n₁ n₂ with
  | pure _ => exact isQueryBoundP_pure _ _ _
  | query_bind t mx ih =>
    rw [isQueryBoundP_query_bind_iff] at h₁ h₂ ⊢
    by_cases hp : p t
    · rcases hsplit t hp with hp1 | hp2
      · have hpos := h₁.1.resolve_left (not_not.mpr hp1)
        refine ⟨Or.inr (by omega), fun u => ?_⟩
        have k₁ := h₁.2 u; simp only [hp1, ite_true] at k₁
        have k₂ : (mx u).IsQueryBoundP p₂ n₂ := (h₂.2 u).mono (by split <;> omega)
        simp only [hp, ite_true]
        exact (ih u k₁ k₂).mono (by omega)
      · have hpos := h₂.1.resolve_left (not_not.mpr hp2)
        refine ⟨Or.inr (by omega), fun u => ?_⟩
        have k₁ : (mx u).IsQueryBoundP p₁ n₁ := (h₁.2 u).mono (by split <;> omega)
        have k₂ := h₂.2 u; simp only [hp2, ite_true] at k₂
        simp only [hp, ite_true]
        exact (ih u k₁ k₂).mono (by omega)
    · refine ⟨Or.inl hp, fun u => ?_⟩
      simp only [hp, ite_false]
      have k₁ : (mx u).IsQueryBoundP p₁ n₁ := (h₁.2 u).mono (by split <;> omega)
      have k₂ : (mx u).IsQueryBoundP p₂ n₂ := (h₂.2 u).mono (by split <;> omega)
      exact ih u k₁ k₂

private theorem isGameQuery_bound_of_targetAdvPerInstanceBounded {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool}
    {b : SignalPqxdh.QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
    (hB : TargetAdvPerInstanceBounded B_A b qStart qs) :
    B_A.IsQueryBoundP (isGameQuery (G := bhTargetGameSpec S ℓ (BitVec 512)))
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) := by
  rcases hB with ⟨_, _, _, hTot, _, _, hStart, hDr, _⟩
  refine isQueryBoundP_or_add
    (p₁ := fun q =>
      bhClassifyTarget (fun _ => true) (fun _ => false) (fun _ => false) q = true ∨
      bhClassifyTarget (fun _ => false) (fun _ => true) (fun _ => false) q = true)
    (p₂ := fun q => bhClassifyTarget (fun _ => false) (fun _ => false) (fun _ => true) q = true)
    (fun q hq => by
      rcases q with _ | ((_ | _) | ⟨_, _⟩)
      · exact absurd hq (by simp [isGameQuery])
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr rfl)
    (isQueryBoundP_or_add (fun _ hq => hq) hTot hStart) hDr

private theorem bhE2EExpWithKiSessionTracked_eq_tracked
    {τ : Type} {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (secb : Bool) (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) :
    bhE2EExpWithKiSessionTracked T secb S P ki C K qep decT encT B =
      bhE2EExpWithKiTracked T.init
        (fun d => oracleImplRSessionTracked T
          (sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K)
            d.idA d.idB) ℓ d.spkCoins)
          (2 + 1) qep (configRefuseEarlyBobCorr decT encT))
        secb P ki C K B := by
  unfold bhE2EExpWithKiSessionTracked bhE2EExpWithKiTracked
  congr 1

/-- Exact equality between `gameRSessionTracked (kemFailCoreTracker F K)` and `gameRTrackHalted`. -/
theorem gameRSessionTracked_kemFailCoreTracker_eq
    {St Msg RCoins C : Type} [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (F : ShaCompress) (K : MlKem)
    (sm : SMSchemeR SampledSessionKey St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (A : Adversary St Msg (BitVec 512) C) :
    gameRSessionTracked (kemFailCoreTracker (St := St) (Msg := Msg) (C := C) F K)
        sm Δ qep cfg A =
      gameRTrackHalted sampledSessionPqrOf F K sm Δ qep cfg A := by
  have hTr : transmitRSessionTracked (kemFailCoreTracker (St := St) (Msg := Msg) (C := C) F K)
      sm Δ qep cfg = transmitRTrackHalted F K sm Δ qep cfg := by
    apply QueryImpl.ext; rintro ⟨P, m, r⟩; funext s ⟨tr, hw⟩
    unfold transmitRSessionTracked transmitRTrackHalted kemFailCoreTracker
    dsimp only
    change StateT.run (StateT.run _ s) (tr, hw) = StateT.run (StateT.run _ s) (tr, hw)
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases !(cfg.sendOK s P) <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
    cases s.win <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
    simp only [StateT.run_bind, StateT.run_lift, liftM_state_run,
      map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    congr 1; funext ⟨coins, bad⟩
    rcases s.epMgmt Δ qep P bad with _ | s₁ <;> simp only [StateT.run_pure]
    cases hcand : (stepKemFailSend F K tr P coins).cand.isSome <;>
      (simp only [StateT.run_bind, StateT.run_lift, StateT.run_get,
          StateT.run_set, StateT.run_pure, bind_assoc, pure_bind, hcand, ↓reduceIte]
       simp [hcand, raw_set_bind, raw_pure_apply, rawState_run, StateT.run_bind,
          StateT.run_lift, StateT.run_set, StateT.run_pure, map_eq_bind_pure_comp, bind_assoc])
  have hCh : challRSessionTracked (kemFailCoreTracker (St := St) (Msg := Msg) (C := C) F K)
      sm Δ qep cfg = challRTrackHalted F K sm Δ qep cfg := by
    apply QueryImpl.ext; rintro ⟨P, m₀, m₁, r⟩; funext s ⟨tr, hw⟩
    unfold challRSessionTracked challRTrackHalted kemFailCoreTracker
    dsimp only
    change StateT.run (StateT.run _ s) (tr, hw) = StateT.run (StateT.run _ s) (tr, hw)
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases !(cfg.sendOK s P) <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
    cases s.win <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
    simp only [StateT.run_bind, StateT.run_lift, liftM_state_run,
      map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    congr 1; funext ⟨coins, bad⟩
    rcases s.epMgmt Δ qep P bad with _ | s₁ <;> simp only [StateT.run_pure]
    cases (!(s₁.safeCh Δ P) || !(cfg.base.challAllowedIn (s₁.epoch P))) <;>
      simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
    cases hcand : (stepKemFailSend F K tr P coins).cand.isSome <;>
      (simp only [StateT.run_bind, StateT.run_lift, StateT.run_get,
          StateT.run_set, StateT.run_pure, bind_assoc, pure_bind, hcand, ↓reduceIte]
       simp [hcand, raw_set_bind, raw_pure_apply, rawState_run, StateT.run_bind,
          StateT.run_lift, StateT.run_set, StateT.run_pure, map_eq_bind_pure_comp, bind_assoc])
  have hDl : deliverRSessionTracked (kemFailCoreTracker (St := St) (Msg := Msg) (C := C) F K)
      sm cfg = deliverRTrackHalted F K sm cfg := by
    apply QueryImpl.ext; rintro ⟨Q, w⟩
    unfold deliverRSessionTracked deliverRTrackHalted kemFailCoreTracker
    simp only [deliverRM_smSchemeTrackState_eq]
    funext s ⟨tr, hw⟩
    change StateT.run (StateT.run _ s) (tr, hw) = StateT.run (StateT.run _ s) (tr, hw)
    simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_pure,
      liftStateT_run_state, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    congr 1; funext ⟨res, s'⟩
    rcases res with _ | (_ | ⟨m, t, i⟩)
    · simp [rawState_run, raw_pure_apply, StateT.run_pure, map_eq_bind_pure_comp]
    · simp [rawState_run, raw_pure_apply, StateT.run_pure, map_eq_bind_pure_comp]
    · simp only [pure_bind, rawState_run]
      cases List.findIdx? (fun wp => wp.1 == w && wp.2 == Q.other) hw.reverse <;> rfl
  have hOr : oracleImplRSessionTracked (kemFailCoreTracker (St := St) (Msg := Msg) (C := C) F K)
      sm Δ qep cfg = oracleImplRTrackHalted F K sm Δ qep cfg := by
    unfold oracleImplRSessionTracked oracleImplRTrackHalted
    rw [hTr, hCh, hDl, injectRM_smSchemeTrackState_eq]
  unfold gameRSessionTracked gameRTrackHalted
  refine congrArg (($ᵗ Bool : ProbComp Bool) >>= ·) (funext fun b => ?_)
  refine congrArg (($ᵗ SampledSessionKey : ProbComp SampledSessionKey) >>= ·) (funext fun k => ?_)
  dsimp only
  rw [hOr]
  dsimp only [kemFailCoreTracker, initKemFailSessionTrack, sampledSessionPqrOf]
  rw [StateT.run_bind]
  generalize
    ((simulateQ
        ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (GameState St Msg C) (StateT (KemFailSessionTrack F C) ProbComp)) +
          oracleImplRTrackHalted F K sm Δ qep cfg)
        A).run (initState sm.sendPart k b)).run
      (initKemFailTrack F k.2.2, []) = p
  exact congrArg (p >>= ·) (funext fun ⟨⟨b', s⟩, stTrack⟩ => rfl)

/-- Parametric halted multi-session telescope on `redsHalted` for **arbitrary** `P, C, K`: bounds
`𝒟[bhE2EExpWithKiSessionTracked … B_A].boolBias` by `2 * KeyInd1KeyRealAdvantage` plus the
`qStart`-session sum of `gameRTrackHalted` biases. -/
theorem sessionTracked_bias_le_redsHalted {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (hP : SignalPqxdh.WellFormedPrimitivesδ P)
    (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (hB : TargetAdvPerInstanceBounded B_A b qStart qs) :
    let ki := SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let Re := redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst
    let advK : SignalPqxdh.KeyIndAdversary S := ⟨Re.kindRed.eval (fun _ => B_A) ()⟩
    SignalPqxdh.QueryBounded advK (keyIndReductionBudget S qStart b) ∧
    (∀ k < qStart,
      ∀ o ∈ support (stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false)),
      ∀ flip, MakesAtMostQueries ((Re.prefixRed k).eval2 o.2 flip qTot false) (qs k)) ∧
    𝒟[bhE2EExpWithKiSessionTracked (kemFailCoreTracker C.F K) true S P ki C K qep decT encT
        B_A].boolBias ≤
      2 * SignalPqxdh.KeyInd1KeyRealAdvantage S P advK +
        ∑ k ∈ Finset.range qStart, ⨆ flip : Bool,
          𝒟[stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false) >>=
            fun o =>
              Prod.fst <$> gameRTrackHalted sampledSessionPqrOf C.F K
                (sessionSchemeFixedSpk
                  (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) o.1.1 o.1.2.1)
                  ℓ o.1.2.2)
                3 qep (configRefuseEarlyBobCorr decT encT)
                ((Re.prefixRed k).eval2 o.2 flip qTot false)].boolBias := by
  intro ki qDR qInst qTot Re advK
  obtain ⟨hQ_ki, hQ_sm⟩ := makesAtMostQueries (Pt := Pt) S ℓ P C K qep decT encT b qStart qs B_A hB
  refine ⟨hQ_ki, hQ_sm, ?_⟩
  let T := kemFailSessionTracker (ℓ := ℓ) C.F K
  have hTrEq : kemFailCoreTracker (St := GhostState Bytes) (Msg := Plain ℓ) (C := Bytes) C.F K =
      T := kemFailCoreTracker_eq_kemFailSessionTracker C.F K
  rw [hTrEq]
  have hHop1 :
      𝒟[bhE2EExpWithKiSessionTracked T true S P ki C K qep decT encT B_A].boolBias ≤
        2 * SignalPqxdh.KeyInd1KeyRealAdvantage S P
              ⟨(bhKindRedWithTracked T.init
                (fun d : BHModelInst S ℓ => oracleImplRSessionTracked T
                  (sessionSchemeFixedSpk
                    (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) d.idA d.idB)
                    ℓ d.spkCoins)
                  (2 + 1) qep (configRefuseEarlyBobCorr decT encT))
                P ki C K).eval (fun _ => B_A) ()⟩ +
          𝒟[bhE2EExpWithKiSessionTracked T false S P ki C K qep decT encT B_A].boolBias := by
    rw [bhE2EExpWithKiSessionTracked_eq_tracked T true,
      bhE2EExpWithKiSessionTracked_eq_tracked T false]
    exact boolBias_bhE2EExpWithKiTracked_1KeyReal_true_le T.init _ P C K B_A
  have hHop2 :=
    boolBias_bhE2EExpWithKiSessionTracked_false_le_sum_prefix_steps_of_lazyEq
      T S ki P C K qep decT encT qStart qTot B_A
      (fun k _ b_k =>
        evalDist_bhPrefixLazyFullExpWithSessionTracked_1KeyReal_eq_bhPrefixExactFullExpWithSessionTracked
          T S P C K qep decT encT k b_k B_A)
      hB.2.2.2.2.2.2.1
      (isGameQuery_bound_of_targetAdvPerInstanceBounded hB)
  have hKindAdvEq :
      SignalPqxdh.KeyInd1KeyRealAdvantage S P advK =
        SignalPqxdh.KeyInd1KeyRealAdvantage S P
          ⟨(bhKindRedWithTracked T.init
            (fun d : BHModelInst S ℓ => oracleImplRSessionTracked T
              (sessionSchemeFixedSpk
                (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) d.idA d.idB)
                ℓ d.spkCoins)
              (2 + 1) qep (configRefuseEarlyBobCorr decT encT))
            P ki C K).eval (fun _ => B_A) ()⟩ :=
    congrArg (fun x => 𝒟[x].boolBias)
      (kindRealExp_eq (Pt := Pt) S ℓ P C K qep decT encT hP b qStart qs B_A hB)
  refine (hHop1.trans (add_le_add le_rfl hHop2)).trans ?_
  rw [← hKindAdvEq]
  refine add_le_add le_rfl (Finset.sum_le_sum fun k hk => iSup_mono fun flip => le_of_eq ?_)
  refine congrArg (fun x => 𝒟[x].boolBias) ?_
  refine ((prefixEval_eq (Pt := Pt) S ℓ P C K qep decT encT hP b qStart qs B_A hB
    (Finset.mem_range.mp hk) flip).symm).trans ?_
  dsimp only [T] at hTrEq
  rw [← hTrEq]
  exact congrArg (_ >>= ·) (funext fun o => by rw [gameRSessionTracked_kemFailCoreTracker_eq])

end Computational.Proofs.WordRAM.Form1.Composition.HaltedModelBound
