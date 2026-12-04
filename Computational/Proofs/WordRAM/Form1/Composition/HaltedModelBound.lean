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
import Computational.Proofs.LibsignalCli.GenericGameModel
import Computational.Proofs.LibsignalCli.MainHaltedOnline
import Computational.Proofs.LibsignalCli.MainHaltedKeyInd
import Computational.Proofs.LibsignalCli.MainHaltedLazy1Key
import Computational.Proofs.LibsignalCli.MainHaltedPrefix
import Computational.Proofs.LibsignalCli.Oom.Bias
import Computational.Proofs.E2E.Dsl.CompositionHaltedWitness
import Computational.Proofs.WordRAM.Form1.Cli.KindAdvFit
import Computational.Proofs.WordRAM.Form1.ReSampModelLink
import Computational.Proofs.WordRAM.Session.ToMapsCongr
import Computational.Proofs.ReductionDsl.Soundness
import VCVio.EvalDist.ProbabilityBounds
import VCVio.OracleComp.EvalDist.Measure

/-!
# Parametric Halted Multi-Session Composition & Form-1 RAM Spine (`HaltedModelBound`, SC5)

Untrusted, proofs only. Establishes the **arbitrarily-parameterized** (`P, C, K, Dh, encPt, encT,
decT, δ_dh`) halted multi-session composition probability spine and Form-1 word-RAM reduction link
consumed by `modelSecureAbstract_of_haltedLink` (Lemma 3 abstract headline bridge):

1. **`composedAdvantage_le_sessionTracked_add_kemFail`**:
   Splits `ComposedAdvantage (modelIface …) A` into the `kemFailCoreTracker`-halted multi-session
   experiment bias `𝒟[bhE2EExpWithKiSessionTracked …].boolBias` plus
   `2 * Pr[K.KemFailBad (z.2.map coinBytes) = true]` on `cliE2EExpWithKiCoinLogged true` (for
   arbitrary `P, C, K, decT, encT`).
2. **`haltedModelTelescope_dsl`**:
   Applies `redsHalted` + `v1SessionRedsHaltedClamped` for arbitrary well-formed `(P, C, K, Dh,
   encPt, encT, decT, δ_dh)`, bounding `ComposedAdvantage` by
   `2 * KeyInd1KeyRealAdvantage S P advK_dsl + ∑ k < qStart, ⨆ flip, sessionAdvantageBoundG … +
   2 * Pr[KemFailBad]`.
3. **`stageOne_gameRTrackHalted_reSampR2_evalDist_eq`**:
   Proves `=ᵈ` invariance of the Stage-1-mixed `gameRTrackHalted` output distribution across
   `reSampR2`, enabling `redsHalted.prefixRed k` to swap cleanly to Form-1 `prefixStage1` /
   `prefixStage2` **before** invoking `HeadlineSession.boolBias_gameRTrackHalted_session_le`.
4. **`HaltedModelRAMLink` & `haltedModelBound_of_ramLink`**:
   Links a Form-1 `ModelRAMFamily` (`kindWireN S ℓ Pt n` for automatic `AllGameQueriesFit n` on
   `advK`) and SC4's `SessionRAMLink` directly to the parametric `sessionAdvantageBoundG` bound on
   `(D_sess …).toMaps` + `2 * Pr[KemFailBad]`, ready to compose with `ModelChainLinks` in
   `AbstractBridge.lean`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedModelBound

open scoped BigOperators ENNReal
open OracleSpec OracleComp
open _root_.MainSecurity (BitCodec LawfulBitCodec AllGameQueriesFit RAMWordWindow RAMWidthOK
  ramWireMax)
open _root_.ReductionDsl (Ty Ops Iface GameCodec TwoStageCostedReduction isGameQuery atomicSig
  e2eSessionTargetIface)
open _root_.CryptoGames (Party SMSchemeR)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey ShaCompress)
open _root_.CryptoGames.Ratchet.LibsignalInst (X25519RealizesDh dummyKey)
open _root_.CryptoGames.SM (Adversary ConfigR GameState MakesAtMostQueries deliverR initState
  injectR)
open CryptoVerification.LibsignalSpqrV1 (MlKem coinBytes spqrV1SessionUniformCoins)
open CryptoVerification.E2E (BHModelInst BHE2EDrvState Bytes CompositionCostedReductionFamily
  DhKerUniform Encaps1Total KeyIndAdvantageForHandshake ModelAdversaryPerInstanceBounded
  SampledSessionKey bhDecodePreKeyMsgE bhE2ECostBudget bhE2EDrvInstClean bhE2EExpWithKi
  bhE2EInstIkACorr bhIsBobRecvSMQuery bhTargetGameSpec boolBias_gameRTrackHalted_session_le
  composedSpec configRefuseEarlyBobCorr deliverRM injectRM keyIndReductionBudget liftStateT
  modelAdvRun modelIface paramsIdsWithSpqr sessionAdvantageBoundG sessionSchemeFixedSpk
  stageOneAsProbComp v1SessionRedsHaltedClamped ComposedAdvantage)
open CryptoVerification.E2E.RAM (BhG ModelPrimArgs ModelRAMReds ModelRAMFamily ModelRAMRedsOK
  kindWireN kindAdv prefixStage1 prefixStage2 modelRAMTime modelRAMTimeByKind modelWireMin)
open CryptoVerification.E2E.RAM (SessionRAMFamily sessionRAMTimeMax)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge (KemFailSessionTrack
  challRTrackHalted deliverRTrackHalted gameRTrackHalted initKemFailSessionTrack initKemFailTrack
  oracleImplRTrackHalted sampledSessionPqrOf stepKemFailDeliver stepKemFailSend
  transmitRTrackHalted)
open Computational.Proofs.LibsignalCli.MainHaltedCoupling (kemFailBadLog validBadLog_kemFailBadLog)
open Computational.Proofs.LibsignalCli.MainHaltedDefs (TargetAdvPerInstanceBounded
  kemFailCoreTracker validSessionHaltTracker_kemFailCoreTracker)
open Computational.Proofs.LibsignalCli.MainHaltedPrefixCore (SessionHaltTracker bhClassifyTarget
  bhE2EDrvImplWithSessionTracked bhE2EExpWithKiSessionTracked bhE2EStepLocalSmSessionTracked
  bhPrefixRedWithSessionTracked challRSessionTracked deliverRSessionTracked gameRSessionTracked
  oracleImplRSessionTracked smSchemeTrackState transmitRSessionTracked)
open Computational.Proofs.LibsignalCli.MainHaltedOnline
  (cliE2EExpWithKiCoinLogged_good_not_true_le_sessionTracked_pr)
open Computational.Proofs.LibsignalCli.MainHaltedKeyInd (bhE2EDrvImplWithTracked
  bhE2EExpWithKiTracked bhE2EStepLocalSmTracked bhKindRedWithTracked
  boolBias_bhE2EExpWithKiTracked_1KeyReal_true_le)
open Computational.Proofs.LibsignalCli.MainHaltedLazy1Key
  (evalDist_bhPrefixLazyFullExpWithSessionTracked_1KeyReal_eq_bhPrefixExactFullExpWithSessionTracked)
open Computational.Proofs.LibsignalCli.MainHaltedPrefix
  (boolBias_bhE2EExpWithKiSessionTracked_false_le_sum_prefix_steps_of_lazyEq)
open Computational.Proofs.LibsignalCli.CliKemFailCouplingDefs (cliE2EExpWithKiCoinLogged
  cliE2EExpWithKiCoinLogged_fst boolDist_le_of_good_val_le)
open Computational.Proofs.LibsignalCli.Oom.Bias (boolBias_le_add_two_mul_of_boolDist_le)
open Computational.Proofs.E2E.Dsl.M4ReductionsIface (BhTargetAdvPerInstanceBounded
  bhTargetAdvPerInstanceBounded_modelAdvRun)
open Computational.Proofs.E2E.Dsl.CompositionHaltedWitness (initKemTrack)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (kemFailSessionTracker kindRealExp_eq
  makesAtMostQueries prefixEval_eq redsHalted)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampR2)
open Computational.Proofs.WordRAM.Compile.ReSampDist (CoinUnif eval2_reSampR2)
open Computational.Proofs.WordRAM.Form1.ReSampModelLink (stageOneAsProbComp_eval1_reSampR2_deq)
open Computational.Proofs.WordRAM.Form1.Cli.KindAdvFit (allGameQueriesFit_kindAdv)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps sessionAdvantageBound_eq_G)
open Computational.Proofs.WordRAM.Session.MapsCongr (Classes sessionAdvantageBoundG_congr)
open Computational.Proofs.WordRAM.Session.ToMapsCongr (sessCongr_of_toMaps)
open Computational.Proofs.WordRAM.Session.Assembly (SessionRAMLink)

/-! ## 1. Query-budget & online KEM-failure coupling on `modelIface` -/

theorem targetAdvPerInstanceBounded_of_bh {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool}
    {b : SignalPqxdh.QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
    (hB : BhTargetAdvPerInstanceBounded S B_A b qStart qs) :
    TargetAdvPerInstanceBounded B_A b qStart qs :=
  ⟨hB.ro, hB.send, hB.recv, hB.tot, hB.on, hB.ctl, hB.start, hB.dr, hB.inst⟩

theorem targetAdvPerInstanceBounded_modelAdvRun {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {A : OracleComp (composedSpec S ℓ (GhostState Bytes)) Bool}
    {b : SignalPqxdh.QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
    (hA : ModelAdversaryPerInstanceBounded A b qStart qs) :
    TargetAdvPerInstanceBounded (modelAdvRun A) b qStart qs :=
  targetAdvPerInstanceBounded_of_bh (bhTargetAdvPerInstanceBounded_modelAdvRun hA)

private def toCouplingTracker {St Msg Coins C Key τ : Type}
    (T : SessionHaltTracker St Msg Coins C Key τ) :
    Computational.Proofs.LibsignalCli.MainHaltedCoupling.SessionHaltTracker St Msg Coins C Key τ where
  init := T.init
  checkSend s₁ P coins tr :=
    let r := T.onSend s₁ P coins tr
    (r.1, r.2.1)
  commitSend s₁ P coins ct tr :=
    (T.onSend s₁ P coins tr).2.2 ct
  onDeliver := T.onDeliver

private theorem validSessionHaltTracker_toCouplingTracker {St Msg Coins C Key τ : Type}
    {badGlobal : List Coins → Bool}
    {T : SessionHaltTracker St Msg Coins C Key τ}
    {TrInv : τ → List Coins → Prop}
    (hT : Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.ValidSessionHaltTracker badGlobal T
      TrInv) :
    Computational.Proofs.LibsignalCli.MainHaltedCoupling.ValidSessionHaltTracker badGlobal
      (toCouplingTracker T) TrInv where
  inv_init := hT.inv_init
  inv_mono := hT.inv_mono
  inv_deliver := hT.inv_deliver
  send_good := hT.send_good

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

private theorem raw_pure_comp {τ α β : Type} (g : α → β) (a : α) (tr : τ) :
    ((pure ∘ g) a : StateT τ ProbComp β).run tr = pure (g a, tr) := rfl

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
    rcases sm.receive (s.st P) c rc with _ | ⟨st', t', i', m'⟩
    · dsimp only
      split_ifs
      · simp [StateT.run_set, StateT.run_pure, map_eq_bind_pure_comp]
      · simp [StateT.run_pure]
    · dsimp only
      split_ifs <;> simp [StateT.run_set, StateT.run_pure, map_eq_bind_pure_comp]

private theorem injectRM_smSchemeTrackState_eq {Key St Msg Coins RCoins C τ : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C) :
    injectRM (smSchemeTrackState (τ := τ) sm) Δ qep cfg =
      fun q => liftStateT (injectR sm Δ qep cfg q) := by
  funext ⟨P, c⟩; ext s tr
  rw [liftStateT_run_state]
  unfold injectRM injectR smSchemeTrackState
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases (s.win || (s.inTransit P.other c).isSome || !(s.safeInj Δ) || !(cfg.injOK c))
  · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
      StateT.run_lift, liftM_state_run, map_eq_bind_pure_comp, bind_assoc, pure_bind,
      Function.comp_apply]
    congr 1; funext rc
    rcases sm.receive (s.st P) c rc with _ | ⟨st', t', i', m'⟩
    · simp [StateT.run_pure]
    · dsimp only
      split_ifs
      · simp [StateT.run_pure]
      · simp [StateT.run_set, StateT.run_pure, map_eq_bind_pure_comp]
      · simp [StateT.run_set, StateT.run_pure, map_eq_bind_pure_comp]
      · simp [StateT.run_pure]
  · simp [StateT.run_pure, map_eq_bind_pure_comp]

private theorem bhE2EExpWithKiSessionTracked_coupling_eq_prefixCore {τ : Type} {ℓ : ℕ}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (secb : Bool) (S : SignalPqxdh.Setup) (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) :
    Computational.Proofs.LibsignalCli.MainHaltedCoupling.bhE2EExpWithKiSessionTracked
        (toCouplingTracker T) secb S P ki C K qep decT encT B =
      bhE2EExpWithKiSessionTracked T secb S P ki C K qep decT encT B := by
  have hOr : ∀ {RCoins : Type} [SampleableType RCoins]
      (sm : SMSchemeR SampledSessionKey (GhostState Bytes) (Plain ℓ) (BitVec 512) RCoins Bytes)
      (Δ : ℕ) (cfg : ConfigR (GhostState Bytes) (Plain ℓ) Bytes),
      Computational.Proofs.LibsignalCli.MainHaltedCoupling.oracleImplRSessionTracked
        (toCouplingTracker T) sm Δ qep cfg =
      oracleImplRSessionTracked T sm Δ qep cfg := by
    intro RCoins _ sm Δ cfg
    have hTr : Computational.Proofs.LibsignalCli.MainHaltedCoupling.transmitRSessionTracked
        (toCouplingTracker T) sm Δ qep cfg = transmitRSessionTracked T sm Δ qep cfg := by
      rcases T with ⟨init, onSend, onDeliver⟩
      funext ⟨P, m, r⟩ s tr
      unfold Computational.Proofs.LibsignalCli.MainHaltedCoupling.transmitRSessionTracked
        transmitRSessionTracked toCouplingTracker
      dsimp only
      change StateT.run (StateT.run _ s) tr = StateT.run (StateT.run _ s) tr
      simp only [StateT.run_bind, StateT.run_get, pure_bind]
      cases !(cfg.sendOK s P) <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
      cases s.win <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
      simp only [StateT.run_bind, StateT.run_lift, liftM_state_run,
        map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
      congr 1; funext ⟨coins, bad⟩
      rcases s.epMgmt Δ qep P bad with _ | s₁
      · rfl
      · dsimp only
        cases hbad : (onSend s₁ P coins tr).1 <;>
          (simp only [StateT.run_bind, StateT.run_lift, StateT.run_get,
              StateT.run_set, StateT.run_pure, bind_assoc, pure_bind, hbad, ↓reduceIte]
           simp [hbad, raw_set_bind, raw_pure_apply, rawState_run, StateT.run_bind,
              StateT.run_lift, StateT.run_set, StateT.run_pure, map_eq_bind_pure_comp,
              bind_assoc])
    have hCh : Computational.Proofs.LibsignalCli.MainHaltedCoupling.challRSessionTracked
        (toCouplingTracker T) sm Δ qep cfg = challRSessionTracked T sm Δ qep cfg := by
      rcases T with ⟨init, onSend, onDeliver⟩
      funext ⟨P, m₀, m₁, r⟩ s tr
      unfold Computational.Proofs.LibsignalCli.MainHaltedCoupling.challRSessionTracked
        challRSessionTracked toCouplingTracker
      dsimp only
      change StateT.run (StateT.run _ s) tr = StateT.run (StateT.run _ s) tr
      simp only [StateT.run_bind, StateT.run_get, pure_bind]
      cases !(cfg.sendOK s P) <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
      cases s.win <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
      simp only [StateT.run_bind, StateT.run_lift, liftM_state_run,
        map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
      congr 1; funext ⟨coins, bad⟩
      rcases s.epMgmt Δ qep P bad with _ | s₁
      · rfl
      · dsimp only
        cases (!(s₁.safeCh Δ P) || !(cfg.base.challAllowedIn (s₁.epoch P))) <;>
          simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
        cases hbad : (onSend s₁ P coins tr).1 <;>
          (simp only [StateT.run_bind, StateT.run_lift, StateT.run_get,
              StateT.run_set, StateT.run_pure, bind_assoc, pure_bind, hbad, ↓reduceIte]
           simp [hbad, raw_set_bind, raw_pure_apply, rawState_run, StateT.run_bind,
              StateT.run_lift, StateT.run_set, StateT.run_pure, map_eq_bind_pure_comp,
              bind_assoc])
    have hDl : Computational.Proofs.LibsignalCli.MainHaltedCoupling.deliverRSessionTracked
        (toCouplingTracker T) sm cfg = deliverRSessionTracked T sm cfg := by
      funext ⟨P, c⟩
      unfold Computational.Proofs.LibsignalCli.MainHaltedCoupling.deliverRSessionTracked
        deliverRSessionTracked
      simp only [deliverRM_smSchemeTrackState_eq]
      ext s tr
      simp only [toCouplingTracker, StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_set,
        StateT.run_pure, liftStateT_run_state, map_eq_bind_pure_comp, bind_assoc, pure_bind,
        Function.comp_apply]
      simp [rawState_run]
    unfold Computational.Proofs.LibsignalCli.MainHaltedCoupling.oracleImplRSessionTracked
      oracleImplRSessionTracked
    rw [hTr, hCh, hDl, injectRM_smSchemeTrackState_eq]
  have hStep : ∀ (σH : BHE2EDrvState S ℓ × List τ) (i : ℕ)
      (q : (_root_.CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain),
      Computational.Proofs.LibsignalCli.MainHaltedCoupling.bhE2EStepLocalSmSessionTracked
        (toCouplingTracker T) C K qep decT encT σH i q =
      bhE2EStepLocalSmSessionTracked T C K qep decT encT σH i q := by
    intro σH i q
    unfold Computational.Proofs.LibsignalCli.MainHaltedCoupling.bhE2EStepLocalSmSessionTracked
      bhE2EStepLocalSmSessionTracked
    dsimp only
    by_cases hClean : (!bhE2EDrvInstClean σH.1 i) = true
    · simp only [hClean, ↓reduceIte]
    · simp only [hClean, Bool.false_eq_true, ↓reduceIte]
      cases σH.1.insts[i]? with
      | none => rfl
      | some d =>
        cases σH.1.instMeta[i]? with
        | none => rfl
        | some im =>
          dsimp only
          by_cases hEarly :
              (!im.bobAccepted && bhIsBobRecvSMQuery q && bhE2EInstIkACorr σH.1 d) = true
          · simp only [hEarly, ↓reduceIte]
          · simp only [hEarly, Bool.false_eq_true, ↓reduceIte]
            cases d.gs with
            | none => rfl
            | some _ =>
              have hInit : (toCouplingTracker T).init = T.init := rfl
              simp only [hInit, hOr]
              rcases q with (((_ | _) | ⟨P, c⟩) | ⟨P, c⟩) | _
              · rfl
              · rfl
              · cases P <;> dsimp only [
                    Computational.Proofs.LibsignalCli.MainHaltedCoupling.bhDecodeSmWireQuery]
                · cases (bhDecodePreKeyMsgE c).isSome <;> rfl
                · cases im.bobAccepted <;> cases bhDecodePreKeyMsgE c <;>
                    (dsimp only; first | rfl | (split_ifs <;> rfl))
              · cases P <;> dsimp only [
                    Computational.Proofs.LibsignalCli.MainHaltedCoupling.bhDecodeSmWireQuery]
                · cases (bhDecodePreKeyMsgE c).isSome <;> rfl
                · cases im.bobAccepted
                  · rfl
                  · cases bhDecodePreKeyMsgE c <;>
                      (dsimp only; first | rfl | (split_ifs <;> rfl))
              · rfl
  unfold Computational.Proofs.LibsignalCli.MainHaltedCoupling.bhE2EExpWithKiSessionTracked
    bhE2EExpWithKiSessionTracked
  have hDrv : Computational.Proofs.LibsignalCli.MainHaltedCoupling.bhE2EDrvImplWithSessionTracked
      (toCouplingTracker T) P ki C K qep decT encT =
      bhE2EDrvImplWithSessionTracked T P ki C K qep decT encT := by
    funext q
    rcases q with _ | ((_ | _) | ⟨_, _⟩)
    · rfl
    · rfl
    · rfl
    · dsimp only [
        Computational.Proofs.LibsignalCli.MainHaltedCoupling.bhE2EDrvImplWithSessionTracked,
        bhE2EDrvImplWithSessionTracked]
      simp only [hStep]
  rw [hDrv]

/-- Online identical-until-bad split of `ComposedAdvantage (modelIface …) A` into the
`kemFailCoreTracker`-halted model bias plus `2 * Pr[KemFailBad]` on `cliE2EExpWithKiCoinLogged`
(parametric in `P, C, K, decT, encT`). -/
theorem composedAdvantage_le_sessionTracked_add_kemFail {Pt : Type}
    (S : SignalPqxdh.Setup) (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (ℓ qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : OracleComp (composedSpec S ℓ (GhostState Bytes)) Bool) :
    let ki := SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P
    let B_A := modelAdvRun A
    ComposedAdvantage (modelIface (ℓ := ℓ) P ki C K qep decT encT) A ≤
      𝒟[bhE2EExpWithKiSessionTracked (kemFailCoreTracker C.F K) true S P ki C K qep decT encT
          B_A].boolBias +
        2 * Pr{let z ← cliE2EExpWithKiCoinLogged true S P ki C K ℓ qep decT encT B_A}[
          K.KemFailBad (z.2.map coinBytes) = true] := by
  intro ki B_A
  let expL := cliE2EExpWithKiCoinLogged true S P ki C K ℓ qep decT encT B_A
  let expH :=
    bhE2EExpWithKiSessionTracked (kemFailCoreTracker C.F K) true S P ki C K qep decT encT B_A
  have hAdv : ComposedAdvantage (modelIface (ℓ := ℓ) P ki C K qep decT encT) A =
      𝒟[bhE2EExpWithKi true S P ki C K ℓ qep decT encT B_A].boolBias := by
    unfold ComposedAdvantage
    rw [CryptoVerification.E2E.composedExp_modelIface]
  have hFst : Prod.fst <$> expL = bhE2EExpWithKi true S P ki C K ℓ qep decT encT B_A :=
    cliE2EExpWithKiCoinLogged_fst true S P ki C K ℓ qep decT encT B_A
  have hVal : ∀ val : Bool,
      Pr{let z ← expL}[z.1 = val ∧ ¬ (K.KemFailBad (z.2.map coinBytes) = true)] ≤
        Pr{let b ← expH}[b = val] + 0 := by
    intro val
    rw [add_zero]
    dsimp only [expH]
    rw [← bhE2EExpWithKiSessionTracked_coupling_eq_prefixCore (kemFailCoreTracker C.F K)
      true S P ki C K qep decT encT B_A]
    exact cliE2EExpWithKiCoinLogged_good_not_true_le_sessionTracked_pr
      (validBadLog_kemFailBadLog K)
      (validSessionHaltTracker_toCouplingTracker
        (validSessionHaltTracker_kemFailCoreTracker C.F K))
      true S P ki C K qep decT encT B_A val
  have hDist := boolDist_le_of_good_val_le expL expH
    (fun z => K.KemFailBad (z.2.map coinBytes) = true) 0 hVal
  rw [zero_add, hFst] at hDist
  rw [hAdv]
  exact boolBias_le_add_two_mul_of_boolDist_le _ _ _ hDist

/-! ## 2. Tracker bridges (`kemFailCoreTracker` ↔ `kemFailSessionTracker` ↔ `gameRTrackHalted`) -/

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
    · have h1 : @BEq.beq Bytes instBEqOfDecidableEq wp.1 w = false := decide_eq_false h
      have h2 : (wp.1 == w) = false := beq_false_of_ne h
      rw [h1, h2]
  rw [hpred]
  cases res with
  | none => rfl
  | some r =>
    cases r with
    | rejected => rfl
    | accepted _ _ _ =>
      cases List.findIdx? (fun wp : Bytes × Party => wp.1 == w && wp.2 == Q.other) st.2.reverse <;>
        rfl

private theorem isQueryBoundP_or_add {ι : Type} {spec : OracleSpec ι} {α : Type}
    {p₁ p₂ p : ι → Prop} [DecidablePred p₁] [DecidablePred p₂] [DecidablePred p]
    (hsplit : ∀ t, p t → p₁ t ∨ p₂ t) {oa : OracleComp spec α} {n₁ n₂ : ℕ}
    (h₁ : oa.IsQueryBoundP p₁ n₁) (h₂ : oa.IsQueryBoundP p₂ n₂) :
    oa.IsQueryBoundP p (n₁ + n₂) := by
  induction oa using OracleComp.inductionOn generalizing n₁ n₂ with
  | pure _ => trivial
  | query_bind t mx ih =>
    rw [isQueryBoundP_query_bind_iff] at h₁ h₂ ⊢
    refine ⟨?_, fun u => ?_⟩
    · by_cases hp : p t
      · rcases hsplit t hp with hp1 | hp2
        · exact Or.inr (by have := h₁.1.resolve_left (not_not.mpr hp1); omega)
        · exact Or.inr (by have := h₂.1.resolve_left (not_not.mpr hp2); omega)
      · exact Or.inl hp
    · have k₁ := h₁.2 u
      have k₂ := h₂.2 u
      by_cases hp : p t
      · rcases hsplit t hp with hp1 | hp2
        · have _hpos := h₁.1.resolve_left (not_not.mpr hp1)
          simp only [hp1, ite_true] at k₁
          have k₂' : (mx u).IsQueryBoundP p₂ n₂ := k₂.mono (by split <;> omega)
          have := ih u k₁ k₂'
          simp only [hp, ite_true]
          exact this.mono (by omega)
        · have _hpos := h₂.1.resolve_left (not_not.mpr hp2)
          simp only [hp2, ite_true] at k₂
          have k₁' : (mx u).IsQueryBoundP p₁ n₁ := k₁.mono (by split <;> omega)
          have := ih u k₁' k₂
          simp only [hp, ite_true]
          exact this.mono (by omega)
      · simp only [hp, ite_false]
        have k₁' : (mx u).IsQueryBoundP p₁ n₁ := k₁.mono (by split <;> omega)
        have k₂' : (mx u).IsQueryBoundP p₂ n₂ := k₂.mono (by split <;> omega)
        exact (ih u k₁' k₂').mono le_rfl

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
      rcases q with n | ((kq | cq) | ⟨i, sq⟩)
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
  have hStep : bhE2EStepLocalSmSessionTracked (S := S) T C K qep decT encT =
      bhE2EStepLocalSmTracked T.init
        (fun d => oracleImplRSessionTracked T
          (sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K)
            d.idA d.idB) ℓ d.spkCoins)
          (2 + 1) qep (configRefuseEarlyBobCorr decT encT)) := by
    funext ⟨σ, tracks⟩ i q
    unfold bhE2EStepLocalSmSessionTracked bhE2EStepLocalSmTracked
    dsimp only
    split_ifs with hClean
    · rfl
    · cases σ.insts[i]? <;> cases σ.instMeta[i]? <;> rfl
  unfold bhE2EExpWithKiSessionTracked bhE2EExpWithKiTracked
  have hDrv : bhE2EDrvImplWithSessionTracked T P ki C K qep decT encT =
      bhE2EDrvImplWithTracked T.init
        (fun d => oracleImplRSessionTracked T
          (sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K)
            d.idA d.idB) ℓ d.spkCoins)
          (2 + 1) qep (configRefuseEarlyBobCorr decT encT))
        P ki C K := by
    funext q; ext σH
    unfold bhE2EDrvImplWithSessionTracked bhE2EDrvImplWithTracked
    rcases q with n | ((kq | ⟨⟨sid⟩⟩) | ⟨i, sq⟩)
    · rfl
    · cases kq <;> rfl
    · rfl
    · simp only [StateT.run_bind, StateT.run_get, pure_bind, hStep]
  rw [hDrv]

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
    funext ⟨P, m, r⟩ s ⟨tr, hw⟩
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
          StateT.run_lift, StateT.run_set, StateT.run_pure, map_eq_bind_pure_comp,
          bind_assoc])
  have hCh : challRSessionTracked (kemFailCoreTracker (St := St) (Msg := Msg) (C := C) F K)
      sm Δ qep cfg = challRTrackHalted F K sm Δ qep cfg := by
    funext ⟨P, m₀, m₁, r⟩ s ⟨tr, hw⟩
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
          StateT.run_lift, StateT.run_set, StateT.run_pure, map_eq_bind_pure_comp,
          bind_assoc])
  have hDl : deliverRSessionTracked (kemFailCoreTracker (St := St) (Msg := Msg) (C := C) F K)
      sm cfg = deliverRTrackHalted F K sm cfg := by
    funext ⟨Q, w⟩
    unfold deliverRSessionTracked deliverRTrackHalted kemFailCoreTracker
    simp only [deliverRM_smSchemeTrackState_eq]
    funext s ⟨tr, hw⟩
    change StateT.run (StateT.run _ s) (tr, hw) = StateT.run (StateT.run _ s) (tr, hw)
    simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_pure,
      liftStateT_run_state, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    congr 1; funext ⟨res, s'⟩
    cases res with
    | none =>
      simp [rawState_run, raw_pure_apply, StateT.run_pure, map_eq_bind_pure_comp]
    | some r =>
      cases r with
      | rejected =>
        simp [rawState_run, raw_pure_apply, StateT.run_pure, map_eq_bind_pure_comp]
      | accepted m t i =>
        simp only [pure_bind, rawState_run]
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

/-! ## 3. Parametric DSL halted multi-session composition telescope (`haltedModelTelescope_dsl`) -/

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
  have hPref := (prefixEval_eq (Pt := Pt) S ℓ P C K qep decT encT hP b qStart qs B_A hB
    (Finset.mem_range.mp hk) flip).symm
  refine hPref.trans ?_
  dsimp only [T] at hTrEq
  rw [← hTrEq]
  refine congrArg (_ >>= ·) (funext fun o => ?_)
  rw [gameRSessionTracked_kemFailCoreTracker_eq]

/-! ## 4. `reSampR2` distribution invariance on `gameRTrackHalted` -/

private def packState2 {ι σ₁ σ₂ : Type} {T : OracleSpec ι}
    (impl : QueryImpl T (StateT σ₁ (StateT σ₂ ProbComp))) :
    QueryImpl T (StateT (σ₁ × σ₂) ProbComp) := fun q =>
  StateT.mk fun ⟨s₁, s₂⟩ =>
    (fun ⟨⟨a, s₁'⟩, s₂'⟩ => (a, (s₁', s₂'))) <$> ((impl q).run s₁).run s₂

private theorem simulateQ_run_run_eq_packState2 {ι σ₁ σ₂ α : Type} {T : OracleSpec ι}
    (impl : QueryImpl T (StateT σ₁ (StateT σ₂ ProbComp)))
    (oa : OracleComp T α) (s₁ : σ₁) (s₂ : σ₂) :
    ((simulateQ impl oa).run s₁).run s₂ =
      (fun ⟨a, ⟨s₁', s₂'⟩⟩ => ((a, s₁'), s₂')) <$>
        (simulateQ (packState2 impl) oa).run (s₁, s₂) := by
  induction oa using OracleComp.inductionOn generalizing s₁ s₂ with
  | pure a => simp
  | query_bind q k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    show (((impl q).run s₁).run s₂ >>= fun ⟨⟨u, s₁'⟩, s₂'⟩ => ((simulateQ impl (k u)).run s₁').run s₂') =
      (((fun ⟨⟨u, s₁'⟩, s₂'⟩ => (u, (s₁', s₂'))) <$> ((impl q).run s₁).run s₂) >>= fun ⟨u, s₁', s₂'⟩ =>
        (fun ⟨a, s₁'', s₂''⟩ => ((a, s₁''), s₂'')) <$> (simulateQ (packState2 impl) (k u)).run (s₁', s₂'))
    rw [bind_map_left]
    exact bind_congr fun ⟨⟨u, s₁'⟩, s₂'⟩ => ih u s₁' s₂'

/-- **Stage-1-mixed `gameRTrackHalted` output distribution invariance** under `reSampR2` on
`e2eSessionTargetIface`. -/
theorem stageOne_gameRTrackHalted_reSampR2_evalDist_eq {ℓ : ℕ} {Pt : Type}
    {Key RCoins : Type} [SampleableType Key] [SampleableType RCoins]
    {O : Ops (atomicSig ℓ Pt)} {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut ch rIn2 : Ty (atomicSig ℓ Pt)}
    (f : SampFn (e2eSessionTargetIface ℓ Pt))
    (hf : ∀ s x, f s x =ᵈ (e2eSessionTargetIface ℓ Pt).smp.samp s x)
    (R : TwoStageCostedReduction O (e2eSessionTargetIface ℓ Pt) G Cd rIn aIn aOut ch rIn2 .bool)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) (fuel : ℕ)
    (dflt : aOut.denote) (pqrOf : Key → BitVec 256) (F : ShaCompress) (K : MlKem)
    (sm : ch.denote → SMSchemeR Key (GhostState Bytes) (Plain ℓ) (BitVec 512) RCoins Bytes)
    (Δ qep : ℕ) (cfg : ConfigR (GhostState Bytes) (Plain ℓ) Bytes) (flip : rIn2.denote) :
    𝒟[stageOneAsProbComp ((reSampR2 f R).eval1 Adv x fuel dflt) >>= fun o =>
        Prod.fst <$> gameRTrackHalted pqrOf F K (sm o.1) Δ qep cfg
          ((reSampR2 f R).eval2 o.2 flip fuel dflt)] =
      𝒟[stageOneAsProbComp (R.eval1 Adv x fuel dflt) >>= fun o =>
        Prod.fst <$> gameRTrackHalted pqrOf F K (sm o.1) Δ qep cfg
          (R.eval2 o.2 flip fuel dflt)] := by
  refine EvalDistEq.evalDist_eq ?_
  refine (stageOneAsProbComp_eval1_reSampR2_deq f hf R Adv x fuel dflt).bind fun ⟨ctx, mid⟩ => ?_
  dsimp only
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  refine EvalDistEq.bind ?_ fun _ => EvalDistEq.refl _
  let impl2 := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes)
        (StateT (KemFailSessionTrack F Bytes) ProbComp)) +
    oracleImplRTrackHalted F K (sm ctx) Δ qep cfg
  have hc : CoinUnif (fun n => (e2eSessionTargetIface ℓ Pt).fwdU n) (packState2 impl2) :=
    fun n ⟨s₁, s₂⟩ => by
      simp [packState2, impl2, QueryImpl.liftTarget, ProbComp.uniformFin_def, map_eq_bind_pure_comp]
  unfold gameRTrackHalted
  dsimp only
  refine EvalDistEq.bind (EvalDistEq.refl ($ᵗ Bool : ProbComp Bool)) fun b => ?_
  refine EvalDistEq.bind (EvalDistEq.refl ($ᵗ Key : ProbComp Key)) fun k => ?_
  change (((simulateQ impl2 ((reSampR2 f R).eval2 mid flip fuel dflt)).run
      (initState (sm ctx).sendPart k b)).run (initKemFailTrack F (pqrOf k), []) >>= _) =ᵈ
    (((simulateQ impl2 (R.eval2 mid flip fuel dflt)).run
      (initState (sm ctx).sendPart k b)).run (initKemFailTrack F (pqrOf k), []) >>= _)
  rw [simulateQ_run_run_eq_packState2 impl2, simulateQ_run_run_eq_packState2 impl2,
    bind_map_left, bind_map_left]
  exact (eval2_reSampR2 f hf R mid flip fuel dflt _ (packState2 impl2) hc
    (initState (sm ctx).sendPart k b, (initKemFailTrack F (pqrOf k), []))).bind
    fun _ => EvalDistEq.refl _

/-! ## 5. Form-1 halted word-RAM composition link (`HaltedModelRAMLink`) -/

/-- **Form-1 word-RAM link for halted multi-session composition (`redsHalted`)** at `(w, n)`.

Evaluates `kindAdv` at `kindWireN S ℓ Pt n` (`fitBridgeR`, so `AllGameQueriesFit n advK.run` holds
unconditionally via `KindAdvFit.allGameQueriesFit_kindAdv`) and links `prefixStage1` /
`prefixStage2` to `redsHalted.prefixRed k` on `gameRTrackHalted`.

**Why `HaltedModelRAMLink` is satisfiable**:
Instantiate `D` by compiling `redsHalted` (lifted to `atomicE2EOps` via `AtomicLiftDefs`, where
`hmacSha256Op` is absent) through `Inst1.pureKindTransducerOf` (`pureKindTransducerOf_ok_and_sim`)
and SC7p's 2-stage `Inst2` (`stateful_withKindFuels2_compileJ2_capQ_game_eq_of_holes_kind` applied
to `gameRTrackHalted` instead of `SM.gameR`, plus `stageOne_gameRTrackHalted_reSampR2_evalDist_eq`
above):
* under `SetupFits32 S` and `modelWireMin ≤ n` (`2 ^ 16 ≤ n`), every `KeyIndQuery S` emitted by
  `redsHalted.kindRed` encodes in `< 2 ^ 15 < n` bits, so `fitBridgeR` agrees identically with
  `unifBridge` (`kindWireN` = `kindWire` on reachable runs);
* under `AllGameQueriesFit n B_A`, every `SessG ℓ` query emitted by `redsHalted.prefixRed k` is
  either an unwrapped ciphertext/plaintext of `B_A` (strictly shorter than `B_A`'s query, `≤ n`)
  or a short fixed control query (`< 128 ≤ n`), giving `AllGameQueriesFit n (prefixStage2 …)`. -/
structure HaltedModelRAMLink {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : SignalPqxdh.Setup) (ℓ w n : ℕ)
    (D : (P : SignalPqxdh.Primitives) → (C : Crypto) → (K : MlKem) → (qep : ℕ) →
      (decT : PublicKey → Option Pt) → (encT : Pt → PublicKey) →
      (Dh : DHFun (BitVec 256) Pt) → (encPt : Pt → Bytes) → ModelRAMFamily) : Prop where
  ok : ∀ (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ),
    RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs n + modelRAMTimeByKind S ℓ qep b qStart qs n)) n →
      ModelRAMRedsOK S ℓ Pt qep w n b qStart qs
        (D P C K qep decT encT Dh encPt b qStart (∑ k ∈ Finset.range qStart, qs k)
          (Finset.sup (Finset.range qStart) qs))
  kindQB_and_adv : ∀ (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes),
    SignalPqxdh.WellFormedPrimitivesδ P →
    ∀ (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ),
      RAMWidthOK w
        (2 * (modelRAMTime S ℓ qep b qStart qs n + modelRAMTimeByKind S ℓ qep b qStart qs n)) n →
      ∀ (B_A : OracleComp (unifSpec + BhG S ℓ) Bool),
        BhTargetAdvPerInstanceBounded S B_A b qStart qs →
        AllGameQueriesFit n B_A →
        let qDR := ∑ k ∈ Finset.range qStart, qs k
        let qInst := Finset.sup (Finset.range qStart) qs
        let qTot := b.q_total + qStart + qDR
        let c := bhE2ECostBudget S b qStart qDR qInst qep ℓ
        let MP : ModelPrimArgs ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
        let R := D P C K qep decT encT Dh encPt b qStart qDR qInst
        let Re := redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst
        let advK := kindAdv MP w qTot c (kindWireN S ℓ Pt n) R.kindRed B_A
        SignalPqxdh.QueryBounded advK (keyIndReductionBudget S qStart b) ∧
          SignalPqxdh.KeyInd1KeyRealAdvantage S P advK =
            SignalPqxdh.KeyInd1KeyRealAdvantage S P ⟨Re.kindRed.eval (fun _ => B_A) ()⟩
  prefix_halted : ∀ (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes),
    SignalPqxdh.WellFormedPrimitivesδ P →
    ∀ (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ),
      RAMWidthOK w
        (2 * (modelRAMTime S ℓ qep b qStart qs n + modelRAMTimeByKind S ℓ qep b qStart qs n)) n →
      ∀ (B_A : OracleComp (unifSpec + BhG S ℓ) Bool),
        BhTargetAdvPerInstanceBounded S B_A b qStart qs →
        AllGameQueriesFit n B_A →
        let qDR := ∑ k ∈ Finset.range qStart, qs k
        let qInst := Finset.sup (Finset.range qStart) qs
        let qTot := b.q_total + qStart + qDR
        let c := bhE2ECostBudget S b qStart qDR qInst qep ℓ
        let MP : ModelPrimArgs ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
        let R := D P C K qep decT encT Dh encPt b qStart qDR qInst
        let Re := redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst
        (∀ k < qStart,
          ∀ o ∈ support (stageOneAsProbComp (prefixStage1 MP w qTot c (R.prefixRed k) B_A)),
          ∀ flip,
            MakesAtMostQueries (prefixStage2 (S := S) MP w qTot c (R.prefixRed k) o.2 flip)
              (qs k) ∧
            AllGameQueriesFit n (prefixStage2 (S := S) MP w qTot c (R.prefixRed k) o.2 flip)) ∧
        (∀ k < qStart, ∀ flip : Bool,
          𝒟[stageOneAsProbComp (prefixStage1 MP w qTot c (R.prefixRed k) B_A) >>=
            fun o =>
              Prod.fst <$> gameRTrackHalted sampledSessionPqrOf C.F K
                (sessionSchemeFixedSpk
                  (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) o.1.1 o.1.2.1)
                  ℓ o.1.2.2)
                3 qep (configRefuseEarlyBobCorr decT encT)
                (prefixStage2 (S := S) MP w qTot c (R.prefixRed k) o.2 flip)].boolBias =
            𝒟[stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false) >>=
              fun o =>
                Prod.fst <$> gameRTrackHalted sampledSessionPqrOf C.F K
                  (sessionSchemeFixedSpk
                    (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) o.1.1 o.1.2.1)
                    ℓ o.1.2.2)
                  3 qep (configRefuseEarlyBobCorr decT encT)
                  ((Re.prefixRed k).eval2 o.2 flip qTot false)].boolBias)

/-- **Parametric Form-1 Halted Multi-Session Composition Bound**: combines `HaltedModelRAMLink`
with SC4's `SessionRAMLink` to bound `ComposedAdvantage (modelIface …) A` by
`2 * KeyInd1KeyRealAdvantage S P advK` (with `QueryBounded` + `AllGameQueriesFit n advK.run`),
the `qStart`-session sum of `sessionAdvantageBoundG` at `(D_sess …).toMaps`, and
`2 * Pr[KemFailBad]` on `cliE2EExpWithKiCoinLogged`. -/
theorem haltedModelBound_of_ramLink {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : SignalPqxdh.Setup) (ℓ w n : ℕ)
    {D_comp : (P : SignalPqxdh.Primitives) → (C : Crypto) → (K : MlKem) → (qep : ℕ) →
      (decT : PublicKey → Option Pt) → (encT : Pt → PublicKey) →
      (Dh : DHFun (BitVec 256) Pt) → (encPt : Pt → Bytes) → ModelRAMFamily}
    {D_sess : SessionRAMFamily Pt} {Kc : ℕ → ℕ → Classes Pt ℓ}
    (hComp : HaltedModelRAMLink S ℓ w n D_comp)
    (hSess : SessionRAMLink ℓ w n D_sess Kc)
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (δ_dh : ℝ≥0∞)
    (hP : SignalPqxdh.WellFormedPrimitivesδ P)
    (hK : Encaps1Total K) (hD : ∀ k x, C.D k (C.E k x) = x) (hℓ : ℓ < 10 ^ 6)
    (hDh : Dh.Commutes) (hX : X25519RealizesDh C Dh encPt encT)
    (hdec : ∀ T, decT (encT T) = some T) (hdum : ∀ T, encT T ≠ dummyKey)
    (hz : ∀ x, Dh.dh x 0 = 0) (hker : DhKerUniform Dh)
    (hδ : ∀ Q : Pt, 𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256))] {x | Dh.dh x Dh.base = Q} ≤ δ_dh)
    (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
    (hW_comp : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs n + modelRAMTimeByKind S ℓ qep b qStart qs n)) n)
    (hW_sess : ∀ k < qStart, RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep (qs k) n) n)
    (A : OracleComp (composedSpec S ℓ (GhostState Bytes)) Bool)
    (hA : ModelAdversaryPerInstanceBounded A b qStart qs)
    (hfit : AllGameQueriesFit n (modelAdvRun A)) :
    let ki := SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let c := bhE2ECostBudget S b qStart qDR qInst qep ℓ
    let MP : ModelPrimArgs ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
    let R := D_comp P C K qep decT encT Dh encPt b qStart qDR qInst
    let B_A := modelAdvRun A
    let advK := kindAdv MP w qTot c (kindWireN S ℓ Pt n) R.kindRed B_A
    SignalPqxdh.QueryBounded advK (keyIndReductionBudget S qStart b) ∧
    AllGameQueriesFit n advK.run ∧
    (∀ k < qStart,
      ∀ o ∈ support (stageOneAsProbComp (prefixStage1 MP w qTot c (R.prefixRed k) B_A)),
      ∀ flip,
        MakesAtMostQueries (prefixStage2 (S := S) MP w qTot c (R.prefixRed k) o.2 flip) (qs k) ∧
        AllGameQueriesFit n (prefixStage2 (S := S) MP w qTot c (R.prefixRed k) o.2 flip)) ∧
    ComposedAdvantage (modelIface (ℓ := ℓ) P ki C K qep decT encT) A ≤
      2 * SignalPqxdh.KeyInd1KeyRealAdvantage S P advK +
        (∑ k ∈ Finset.range qStart, ⨆ flip : Bool,
          sessionAdvantageBoundG C Dh encPt qep (qs k) δ_dh
            (stageOneAsProbComp (prefixStage1 MP w qTot c (R.prefixRed k) B_A))
            (fun o => o.1.2.2)
            (fun o => (D_sess C K o.1.1 o.1.2.1 Dh encPt encT decT 0 qep (qs k)).toMaps
              (Pt := Pt) (ℓ := ℓ) ⟨C, K, Dh, encPt, encT, decT, 0⟩ w (qs k) qep)
            (fun o => prefixStage2 (S := S) MP w qTot c (R.prefixRed k) o.2 flip)) +
        2 * Pr{let z ← cliE2EExpWithKiCoinLogged true S P ki C K ℓ qep decT encT B_A}[
          K.KemFailBad (z.2.map coinBytes) = true] := by
  intro ki qDR qInst qTot c MP R B_A advK
  have hBh := bhTargetAdvPerInstanceBounded_modelAdvRun hA
  have hTgt := targetAdvPerInstanceBounded_of_bh hBh
  obtain ⟨hQB_ram, hAdvK_eq⟩ := hComp.kindQB_and_adv P C K qep decT encT Dh encPt hP b qStart qs
    hW_comp B_A hBh hfit
  obtain ⟨hMQ_ram, hPref_eq⟩ := hComp.prefix_halted P C K qep decT encT Dh encPt hP b qStart qs
    hW_comp B_A hBh hfit
  have hFitK : AllGameQueriesFit n advK.run :=
    allGameQueriesFit_kindAdv n MP w qTot c R.kindRed B_A
  refine ⟨hQB_ram, hFitK, hMQ_ram, ?_⟩
  have hOnline := composedAdvantage_le_sessionTracked_add_kemFail S P C K ℓ qep decT encT A
  have hDsl := (sessionTracked_bias_le_redsHalted S ℓ P C K qep decT encT hP b qStart qs B_A
    hTgt).2.2
  refine hOnline.trans (add_le_add ?_ le_rfl)
  refine hDsl.trans ?_
  rw [← hAdvK_eq]
  refine add_le_add le_rfl (Finset.sum_le_sum fun k hk => iSup_mono fun flip => ?_)
  have hk_lt : k < qStart := Finset.mem_range.mp hk
  rw [← hPref_eq k hk_lt flip]
  let oa := stageOneAsProbComp (prefixStage1 MP w qTot c (R.prefixRed k) B_A)
  let A_sm := fun o : (IdentityKey × IdentityKey × BitVec 256) × _ =>
    prefixStage2 (S := S) MP w qTot c (R.prefixRed k) o.2 flip
  have hStepSess := boolBias_gameRTrackHalted_session_le (Pt := Pt) ℓ C K Dh encPt encT decT
    hK hD hℓ hDh hX hdec hdum hz hker qep (qs k) (hq32 k hk_lt) δ_dh hδ
    oa (fun o => o.1.1) (fun o => o.1.2.1) (fun o => o.1.2.2) A_sm
    (fun o ho => (hMQ_ram k hk_lt o ho flip).1)
  refine hStepSess.trans (le_of_eq ?_)
  rw [sessionAdvantageBound_eq_G]
  exact (sessionAdvantageBoundG_congr C Dh encPt δ_dh oa (fun o => o.1.2.2)
    (fun o => (D_sess C K o.1.1 o.1.2.1 Dh encPt encT decT 0 qep (qs k)).toMaps
      (Pt := Pt) (ℓ := ℓ) ⟨C, K, Dh, encPt, encT, decT, 0⟩ w (qs k) qep)
    (fun o => dslMaps (qs k)
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K o.1.1 o.1.2.1 Dh encPt encT decT 0 qep (qs k)))
    A_sm
    (fun _ _ => sessCongr_of_toMaps _ _ _ _ _)
    (fun o _ => hSess.agree C K o.1.1 o.1.2.1 Dh encPt encT decT qep (qs k) (hW_sess k hk_lt))
    (fun o _ => hSess.pres C K o.1.1 o.1.2.1 Dh encPt encT decT qep (qs k))
    (hSess.refuse qep (qs k))
    (fun o ho => hSess.adv qep (qs k) (A_sm o) (hMQ_ram k hk_lt o ho flip).1
      (hMQ_ram k hk_lt o ho flip).2)).symm

end Computational.Proofs.WordRAM.Form1.Composition.HaltedModelBound
