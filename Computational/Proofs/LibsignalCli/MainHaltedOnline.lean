/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LibsignalCli.MainHaltedCoupling -- proof-setup: allow-public-import
import VCVio.EvalDist.MeasureTVDist.Event
import VCVio.EvalDist.Monad.Basic
import VCVio.EvalDist.ProbabilityBounds
import VCVio.OracleComp.EvalDist.Measure

/-!
# Online Coin-Log to `SessionHaltTracker` Coupling

Proves the per-query identical-until-bad coupling between `oracleLoggedTracked` and
`oracleHaltedLogged` (`oracleLogged_agree_halted`) and lifts it across the multi-session E2E
driver (`cliE2EExpWithKiCoinLogged_good_le_sessionTracked_pr`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.LibsignalCli.MainHaltedOnline

open Computational.Proofs.LibsignalCli.MainHaltedCoupling (
  AgreeInv PreservesInvBad ProjectsToHalted ProjectsToLogged SessionHaltTracker ValidBadLog
  ValidSessionHaltTracker bhDecodeSmWireQuery bhE2EDrvImplWithSessionTracked
  bhE2EExpWithKiSessionTracked bhE2ELocalStartSessionTracked bhE2EStepLocalSmCoinLogged
  bhE2EStepLocalSmSessionTracked challHaltedLogged challLoggedTracked cliE2EDrvImplWithCoinLogged
  cliE2EExpWithKiCoinLogged deliverBothLogged oracleHaltedLogged oracleHaltedLogged_proj
  oracleImplRSessionTracked oracleLoggedTracked oracleLoggedTracked_proj transmitHaltedLogged
  transmitLoggedTracked
)
open CryptoGames (Party SMSchemeR)
open CryptoGames.CBC (Plain)
open CryptoGames.LibsignalSession (Crypto GhostState PublicKey)
open CryptoGames.SM (ConfigR GameState samIfNec spec)
open CryptoVerification.E2E (
  BHE2EDrvState BHE2ESmResp BHModelInst Bytes ModelDriverInstanceMeta SampledSessionKey
  allTestedSessionsFresh bhDecodePreKeyMsgE bhDrvKiQueryOk bhE2EDrvInstClean bhE2EDrvWon
  bhE2EGuard bhE2EInstIkACorr bhE2EMirror bhIsBobAcceptSMResp bhIsBobRecvSMQuery
  bhKiRefusedByInstMeta bhPackSmResp bhTargetGameSpec bhUnpackSmResp compositionLocalStart
  configRefuseEarlyBobCorr liftStateT oracleImplRM paramsIdsWithSpqr sessionSchemeFixedSpk
  smSchemeCoinLogged
)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open MeasureTheory (lintegral_mono)

/-! ## Monad and measure helpers -/

private def liftProb2 {σ Coins α : Type} (c : ProbComp α) :
    StateT σ (StateT (List Coins) ProbComp) α :=
  StateT.lift (StateT.lift c)

private theorem liftProb2_run {σ Coins α : Type} (c : ProbComp α) (s : σ) (gLog : List Coins) :
    ((liftProb2 c).run s).run gLog = (fun a => ((a, s), gLog)) <$> c := by
  dsimp [liftProb2, StateT.lift, StateT.run]
  simp [map_eq_bind_pure_comp, bind_assoc]

private theorem liftProb2_agreeInv {σ Coins α : Type}
    (good : List Coins → Prop) (Inv : σ → List Coins → Prop) (c : ProbComp α) :
    AgreeInv good Inv (liftProb2 c) (liftProb2 c) :=
  AgreeInv.refl
    { pres_bad := fun s gLog hbad z hz => by
        rw [liftProb2_run, support_map] at hz
        rcases hz with ⟨a, _, rfl⟩
        exact hbad
      pres_inv := fun s gLog hinv z hz => by
        rw [liftProb2_run, support_map] at hz
        rcases hz with ⟨a, _, rfl⟩
        exact hinv }

@[simp] private theorem liftM_writer_run {Coins α : Type} (c : ProbComp α) :
    (liftM c : WriterT (List Coins) ProbComp α).run = (fun a => (a, [])) <$> c := by
  dsimp [liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift, WriterT.liftTell]

/-! ## Single-query session oracle support and agreement -/

private def sendCoupledBody {Key St Msg Coins RCoins C τ : Type} [SampleableType Coins]
    (T : SessionHaltTracker St Msg Coins C Key τ)
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (halted : Bool) (P : Party) (r : Option Coins)
    (extraSkip : GameState St Msg C → Bool)
    (chooseMsg : GameState St Msg C → GameState St Msg C → Msg) (isCh : Bool) :
    StateT (GameState St Msg C) (StateT (τ × List Coins) ProbComp) (Option C) := do
  let s ← get
  if !(cfg.sendOK s P) then return none
  if s.win then return none
  let (coins, bad) ← StateT.lift (liftM (samIfNec r : ProbComp (Coins × Bool)))
  match s.epMgmt Δ qep P bad with
  | none => return none
  | some s₁ =>
    if extraSkip s₁ then return none
    let tg ← StateT.lift get
    if halted && (T.checkSend s₁ P coins tg.1).1 then
      StateT.lift (set ((T.checkSend s₁ P coins tg.1).2, tg.2 ++ [coins]))
      return none
    else
      let m := chooseMsg s s₁
      let out := sm.send (s₁.st P) m coins
      set (s₁.record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, out.2⟩ isCh)
      StateT.lift (set (T.commitSend s₁ P coins out.2 tg.1, tg.2 ++ [coins]))
      return some out.2

private theorem sendCoupledBody_run_eqs {Key St Msg Coins RCoins C τ : Type} [SampleableType Coins]
    (T : SessionHaltTracker St Msg Coins C Key τ)
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (gs : GameState St Msg C) (tr₀ : τ) (gLog : List Coins) :
    (∀ P m r,
      ((transmitLoggedTracked T sm Δ qep cfg (P, m, r)).run gs).run (tr₀, gLog) =
        ((sendCoupledBody T sm Δ qep cfg false P r (fun _ => false) (fun _ _ => m) false).run
          gs).run (tr₀, gLog)) ∧
    (∀ P m r,
      ((transmitHaltedLogged T sm Δ qep cfg (P, m, r)).run gs).run (tr₀, gLog) =
        ((sendCoupledBody T sm Δ qep cfg true P r (fun _ => false) (fun _ _ => m) false).run
          gs).run (tr₀, gLog)) ∧
    (∀ P m₀ m₁ r,
      ((challLoggedTracked T sm Δ qep cfg (P, m₀, m₁, r)).run gs).run (tr₀, gLog) =
        ((sendCoupledBody T sm Δ qep cfg false P r
          (fun s₁ => !(s₁.safeCh Δ P) || !(cfg.base.challAllowedIn (s₁.epoch P)))
          (fun s s₁ => (cfg.base.challMsg (s₁.epoch P)).getD (if s.b then m₁ else m₀)) true).run
          gs).run (tr₀, gLog)) ∧
    (∀ P m₀ m₁ r,
      ((challHaltedLogged T sm Δ qep cfg (P, m₀, m₁, r)).run gs).run (tr₀, gLog) =
        ((sendCoupledBody T sm Δ qep cfg true P r
          (fun s₁ => !(s₁.safeCh Δ P) || !(cfg.base.challAllowedIn (s₁.epoch P)))
          (fun s s₁ => (cfg.base.challMsg (s₁.epoch P)).getD (if s.b then m₁ else m₀)) true).run
          gs).run (tr₀, gLog)) := by
  refine ⟨fun P m r => ?_, fun P m r => ?_, fun P m₀ m₁ r => ?_, fun P m₀ m₁ r => ?_⟩
  · unfold transmitLoggedTracked sendCoupledBody
    simp only [StateT.run_bind, StateT.run_get, Bool.false_eq_true, Bool.false_and, ↓reduceIte,
      pure_bind]
    rfl
  · unfold transmitHaltedLogged sendCoupledBody
    simp only [StateT.run_bind, StateT.run_get, Bool.false_eq_true, Bool.true_and, ↓reduceIte,
      pure_bind]
    rfl
  · unfold challLoggedTracked sendCoupledBody
    simp only [StateT.run_bind, StateT.run_get, Bool.false_eq_true, Bool.false_and, ↓reduceIte,
      pure_bind]
    rfl
  · unfold challHaltedLogged sendCoupledBody
    simp only [StateT.run_bind, StateT.run_get, Bool.true_and, pure_bind]
    rfl

private theorem oracleCoupled_step {Key St Msg Coins RCoins C τ : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Coins] [SampleableType RCoins]
    {badGlobal : List Coins → Bool} {T : SessionHaltTracker St Msg Coins C Key τ}
    {TrInv : τ → List Coins → Prop} (hT : ValidSessionHaltTracker badGlobal T TrInv)
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (halted : Bool) (q : (spec St Msg Coins C).Domain)
    (gs : GameState St Msg C) (tr₀ : τ) (gLog : List Coins)
    {z : ((spec St Msg Coins C).Range q × GameState St Msg C) × (τ × List Coins)}
    (hz : z ∈ support ((((if halted then oracleHaltedLogged T sm Δ qep cfg q
      else oracleLoggedTracked T sm Δ qep cfg q)).run gs).run (tr₀, gLog))) :
    (z.2.2 = gLog ∨ ∃ c, z.2.2 = gLog ++ [c]) ∧ (TrInv tr₀ gLog → TrInv z.2.1 z.2.2) := by
  have hLift : ∀ {α : Type} (x : StateT (GameState St Msg C) ProbComp α)
      {w : (α × GameState St Msg C) × (τ × List Coins)},
      w ∈ support (((liftStateT x : StateT (GameState St Msg C)
          (StateT (τ × List Coins) ProbComp) α).run gs).run (tr₀, gLog)) →
      (w.2.2 = gLog ∨ ∃ c, w.2.2 = gLog ++ [c]) ∧ (TrInv tr₀ gLog → TrInv w.2.1 w.2.2) := by
    intro α x w hw
    dsimp [liftStateT, liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift,
      StateT.lift, StateT.run] at hw
    simp only [support_bind, Set.mem_iUnion, exists_prop, support_pure, Set.mem_singleton_iff] at hw
    rcases hw with ⟨_, _, rfl⟩
    exact ⟨.inl rfl, id⟩
  have hSend : ∀ (P : Party) (r : Option Coins) (extraSkip : GameState St Msg C → Bool)
      (chooseMsg : GameState St Msg C → GameState St Msg C → Msg) (isCh : Bool)
      {w : (Option C × GameState St Msg C) × (τ × List Coins)},
      w ∈ support (((sendCoupledBody T sm Δ qep cfg halted P r extraSkip chooseMsg isCh).run gs).run
        (tr₀, gLog)) →
      (w.2.2 = gLog ∨ ∃ c, w.2.2 = gLog ++ [c]) ∧ (TrInv tr₀ gLog → TrInv w.2.1 w.2.2) := by
    intro P r extraSkip chooseMsg isCh w hw
    unfold sendCoupledBody at hw
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hw
    cases hok : cfg.sendOK gs P
    · simp only [hok, Bool.not_false, ↓reduceIte, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hw
      subst hw
      exact ⟨.inl rfl, id⟩
    · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hw
      cases hwin : gs.win
      · simp only [hwin, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift] at hw
        dsimp [liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift, StateT.lift] at hw
        simp only [bind_assoc, pure_bind, support_bind, Set.mem_iUnion, exists_prop] at hw
        rcases hw with ⟨cb, _, hw⟩
        cases hep : gs.epMgmt Δ qep P cb.2 with
        | none =>
          simp only [hep, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw
          subst hw
          exact ⟨.inl rfl, id⟩
        | some s₁ =>
          simp only [hep] at hw
          cases hex : extraSkip s₁
          · simp only [hex, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
              StateT.run_get, bind_assoc, pure_bind] at hw
            cases hchk : halted && (T.checkSend s₁ P cb.1 tr₀).1
            · simp only [hchk, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
                StateT.run_set, StateT.run_pure, bind_assoc, pure_bind, support_pure,
                Set.mem_singleton_iff] at hw
              subst hw
              exact ⟨.inr ⟨cb.1, rfl⟩, fun htr => (hT.send_good s₁ P cb.1 htr).2.2 _⟩
            · simp only [hchk, ↓reduceIte, StateT.run_bind, StateT.run_lift, StateT.run_set,
                StateT.run_pure, bind_assoc, pure_bind, support_pure, Set.mem_singleton_iff] at hw
              subst hw
              exact ⟨.inr ⟨cb.1, rfl⟩, fun htr => (hT.send_good s₁ P cb.1 htr).2.1⟩
          · simp only [hex, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw
            subst hw
            exact ⟨.inl rfl, id⟩
      · simp only [hwin, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw
        subst hw
        exact ⟨.inl rfl, id⟩
  obtain ⟨hTrL, hTrH, hChL, hChH⟩ := sendCoupledBody_run_eqs T sm Δ qep cfg gs tr₀ gLog
  rcases q with (((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P
  · cases halted
    · change z ∈ support (((transmitLoggedTracked T sm Δ qep cfg (P, m, r)).run gs).run (tr₀, gLog)) at hz
      rw [hTrL] at hz
      exact hSend P r (fun _ => false) (fun _ _ => m) false hz
    · change z ∈ support (((transmitHaltedLogged T sm Δ qep cfg (P, m, r)).run gs).run (tr₀, gLog)) at hz
      rw [hTrH] at hz
      exact hSend P r (fun _ => false) (fun _ _ => m) false hz
  · cases halted
    · change z ∈ support (((challLoggedTracked T sm Δ qep cfg (P, m₀, m₁, r)).run gs).run (tr₀, gLog)) at hz
      rw [hChL] at hz
      exact hSend P r (fun s₁ => !(s₁.safeCh Δ P) || !(cfg.base.challAllowedIn (s₁.epoch P)))
        (fun s s₁ => (cfg.base.challMsg (s₁.epoch P)).getD (if s.b then m₁ else m₀)) true hz
    · change z ∈ support (((challHaltedLogged T sm Δ qep cfg (P, m₀, m₁, r)).run gs).run (tr₀, gLog)) at hz
      rw [hChH] at hz
      exact hSend P r (fun s₁ => !(s₁.safeCh Δ P) || !(cfg.base.challAllowedIn (s₁.epoch P)))
        (fun s s₁ => (cfg.base.challMsg (s₁.epoch P)).getD (if s.b then m₁ else m₀)) true hz
  · have hDel : z ∈ support (((deliverBothLogged T sm cfg (P, c)).run gs).run (tr₀, gLog)) := by
      cases halted
      · exact hz
      · exact hz
    unfold deliverBothLogged at hDel
    dsimp only at hDel
    simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, pure_bind] at hDel
    dsimp [liftStateT, liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift,
      StateT.lift, StateT.run] at hDel
    simp only [bind_assoc, pure_bind, support_bind, Set.mem_iUnion, exists_prop,
      support_pure, Set.mem_singleton_iff] at hDel
    rcases hDel with ⟨⟨res, gs'⟩, _, rfl⟩
    exact ⟨.inl rfl, fun htr => hT.inv_deliver gs P c res htr⟩
  · cases halted
    · exact hLift _ hz
    · exact hLift _ hz
  · cases halted
    · exact hLift _ hz
    · exact hLift _ hz

theorem oracleLoggedTracked_step {Key St Msg Coins RCoins C τ : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Coins] [SampleableType RCoins]
    {badGlobal : List Coins → Bool} {T : SessionHaltTracker St Msg Coins C Key τ}
    {TrInv : τ → List Coins → Prop} (hT : ValidSessionHaltTracker badGlobal T TrInv)
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (q : (spec St Msg Coins C).Domain)
    (gs : GameState St Msg C) (tr₀ : τ) (gLog : List Coins)
    {z : ((spec St Msg Coins C).Range q × GameState St Msg C) × (τ × List Coins)}
    (hz : z ∈ support (((oracleLoggedTracked T sm Δ qep cfg q).run gs).run (tr₀, gLog))) :
    (z.2.2 = gLog ∨ ∃ c, z.2.2 = gLog ++ [c]) ∧ (TrInv tr₀ gLog → TrInv z.2.1 z.2.2) := by
  exact oracleCoupled_step hT sm Δ qep cfg false q gs tr₀ gLog hz

theorem oracleHaltedLogged_step {Key St Msg Coins RCoins C τ : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Coins] [SampleableType RCoins]
    {badGlobal : List Coins → Bool} {T : SessionHaltTracker St Msg Coins C Key τ}
    {TrInv : τ → List Coins → Prop} (hT : ValidSessionHaltTracker badGlobal T TrInv)
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (q : (spec St Msg Coins C).Domain)
    (gs : GameState St Msg C) (tr₀ : τ) (gLog : List Coins)
    {z : ((spec St Msg Coins C).Range q × GameState St Msg C) × (τ × List Coins)}
    (hz : z ∈ support (((oracleHaltedLogged T sm Δ qep cfg q).run gs).run (tr₀, gLog))) :
    (z.2.2 = gLog ∨ ∃ c, z.2.2 = gLog ++ [c]) ∧ (TrInv tr₀ gLog → TrInv z.2.1 z.2.2) := by
  exact oracleCoupled_step hT sm Δ qep cfg true q gs tr₀ gLog hz

theorem oracleLogged_agree_halted {Key St Msg Coins RCoins C τ : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Coins] [SampleableType RCoins]
    {badGlobal : List Coins → Bool} {T : SessionHaltTracker St Msg Coins C Key τ}
    {TrInv : τ → List Coins → Prop} (hT : ValidSessionHaltTracker badGlobal T TrInv)
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (q : (spec St Msg Coins C).Domain)
    (gs : GameState St Msg C) (tr₀ : τ) (gLog : List Coins) (htr₀ : TrInv tr₀ gLog)
    (p : ((spec St Msg Coins C).Range q × GameState St Msg C) × (τ × List Coins) → Prop) :
    Pr{let z ← ((oracleLoggedTracked T sm Δ qep cfg q).run gs).run (tr₀, gLog)}[
        p z ∧ badGlobal z.2.2 = false] =
      Pr{let z ← ((oracleHaltedLogged T sm Δ qep cfg q).run gs).run (tr₀, gLog)}[
        p z ∧ badGlobal z.2.2 = false] := by
  have hSend : ∀ (P : Party) (r : Option Coins) (extraSkip : GameState St Msg C → Bool)
      (chooseMsg : GameState St Msg C → GameState St Msg C → Msg) (isCh : Bool)
      (p' : (Option C × GameState St Msg C) × (τ × List Coins) → Prop),
      Pr{let z ← ((sendCoupledBody T sm Δ qep cfg false P r extraSkip chooseMsg isCh).run gs).run
          (tr₀, gLog)}[p' z ∧ badGlobal z.2.2 = false] =
        Pr{let z ← ((sendCoupledBody T sm Δ qep cfg true P r extraSkip chooseMsg isCh).run gs).run
            (tr₀, gLog)}[p' z ∧ badGlobal z.2.2 = false] := fun P r extraSkip chooseMsg isCh p' => by
    let _ : MeasurableSpace (Coins × Bool) := ⊤
    unfold sendCoupledBody
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases cfg.sendOK gs P
    · rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases gs.win
      · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift]
        dsimp [liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift, StateT.lift]
        simp only [bind_assoc, pure_bind]
        rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
        congr 1
        funext cb
        cases gs.epMgmt Δ qep P cb.2 with
        | none => rfl
        | some s₁ =>
          cases hex : extraSkip s₁
          · simp only [hex, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
              StateT.run_get, StateT.run_set, StateT.run_pure, Bool.true_and,
              bind_assoc, pure_bind, map_eq_bind_pure_comp, Function.comp_apply]
            by_cases hbg : badGlobal (gLog ++ [cb.1]) = false
            · simp [(hT.send_good s₁ P cb.1 htr₀).1 hbg]
            · cases hb : (T.checkSend s₁ P cb.1 tr₀).1
              · simp
              · simp [hbg]
          · simp only [hex, ↓reduceIte]
      · rfl
  obtain ⟨hTrL, hTrH, hChL, hChH⟩ := sendCoupledBody_run_eqs T sm Δ qep cfg gs tr₀ gLog
  rcases q with (((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P
  · change Pr{let z ← ((transmitLoggedTracked T sm Δ qep cfg (P, m, r)).run gs).run (tr₀, gLog)}[
        p z ∧ badGlobal z.2.2 = false] =
      Pr{let z ← ((transmitHaltedLogged T sm Δ qep cfg (P, m, r)).run gs).run (tr₀, gLog)}[
        p z ∧ badGlobal z.2.2 = false]
    rw [hTrL, hTrH]
    exact hSend P r (fun _ => false) (fun _ _ => m) false p
  · change Pr{let z ← ((challLoggedTracked T sm Δ qep cfg (P, m₀, m₁, r)).run gs).run (tr₀, gLog)}[
        p z ∧ badGlobal z.2.2 = false] =
      Pr{let z ← ((challHaltedLogged T sm Δ qep cfg (P, m₀, m₁, r)).run gs).run (tr₀, gLog)}[
        p z ∧ badGlobal z.2.2 = false]
    rw [hChL, hChH]
    exact hSend P r (fun s₁ => !(s₁.safeCh Δ P) || !(cfg.base.challAllowedIn (s₁.epoch P)))
      (fun s s₁ => (cfg.base.challMsg (s₁.epoch P)).getD (if s.b then m₁ else m₀)) true p
  · rfl
  · rfl
  · rfl

/-! ## Promotion and wire-decode equivalence helpers -/

private theorem bhE2ELocalStartSessionTracked_proj {τ : Type} {S : SignalPqxdh.Setup} {ℓ : ℕ}
    (initTrack : SampledSessionKey → τ)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (bMode? : Option Bool)
    (σ : BHE2EDrvState S ℓ) (tracks : List τ) (sid : SignalPqxdh.SessionId S) :
    (fun p => (p.1, p.2.1)) <$>
        bhE2ELocalStartSessionTracked initTrack ki C K bMode? (σ, tracks) sid =
      compositionLocalStart ki C K bMode? σ sid := by
  unfold bhE2ELocalStartSessionTracked compositionLocalStart
  dsimp only
  cases bhE2EGuard σ sid with
  | none => simp [map_eq_bind_pure_comp]
  | some g =>
    simp only [map_eq_bind_pure_comp, bind_assoc]
    congr 1
    funext ⟨kr1, st1⟩
    cases kr1 with
    | drKeyResp dk => simp [map_eq_bind_pure_comp, bind_assoc]
    | _ => simp

private theorem bhE2ELocalStartSessionTracked_support {τ : Type} {S : SignalPqxdh.Setup} {ℓ : ℕ}
    (initTrack : SampledSessionKey → τ)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (bMode? : Option Bool)
    (σ : BHE2EDrvState S ℓ) (tracks : List τ) (sid : SignalPqxdh.SessionId S)
    {p : Option ℕ × (BHE2EDrvState S ℓ × List τ)}
    (hp : p ∈ support (bhE2ELocalStartSessionTracked initTrack ki C K bMode? (σ, tracks) sid))
    {t : τ} (ht : t ∈ p.2.2) :
    t ∈ tracks ∨ ∃ k, t = initTrack k := by
  unfold bhE2ELocalStartSessionTracked at hp
  dsimp only at hp
  cases h : bhE2EGuard σ sid with
  | none =>
    simp only [h, support_pure, Set.mem_singleton_iff] at hp
    subst hp
    exact .inl ht
  | some g =>
    rcases g with ⟨_, _, u, j⟩
    simp only [h, support_bind, Set.mem_iUnion, exists_prop] at hp
    rcases hp with ⟨⟨kr1, st1⟩, _, hp⟩
    cases kr1 with
    | drKeyResp dk =>
      simp only [support_bind, Set.mem_iUnion, exists_prop, support_pure,
        Set.mem_singleton_iff] at hp
      rcases hp with ⟨⟨kr2, st2⟩, _, ac, _, rfl⟩
      dsimp only at ht
      split at ht
      · rcases List.mem_append.mp ht with hm | hm
        · exact .inl hm
        · exact .inr ⟨_, List.mem_singleton.mp hm⟩
      · exact .inl ht
    | _ =>
      simp only [support_pure, Set.mem_singleton_iff] at hp
      subst hp
      exact .inl ht

private inductive SmStepCase (S : SignalPqxdh.Setup) (ℓ : ℕ)
  | noop
  | ikACorr (im' : ModelDriverInstanceMeta S)
  | active (d : BHModelInst S ℓ) (im : ModelDriverInstanceMeta S)
      (gs : GameState (GhostState Bytes) (Plain ℓ) Bytes)
      (q' : (spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)

private def classifySmStep {S : SignalPqxdh.Setup} {ℓ : ℕ}
    (σ : BHE2EDrvState S ℓ) (i : ℕ)
    (q : (spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain) :
    SmStepCase S ℓ :=
  if !bhE2EDrvInstClean σ i then .noop
  else
    match σ.insts[i]?, σ.instMeta[i]? with
    | some d, some im =>
      if !im.bobAccepted && bhIsBobRecvSMQuery q && bhE2EInstIkACorr σ d then
        .ikACorr
          { im with
            bobAccepted := true
            ikACorrAtAccept := true }
      else
        match d.gs, bhDecodeSmWireQuery im d q with
        | some gs, some q' => .active d im gs q'
        | _, _ => .noop
    | _, _ => .noop

private def applySmResp {S : SignalPqxdh.Setup} {ℓ : ℕ}
    (σ : BHE2EDrvState S ℓ) (i : ℕ) (d : BHModelInst S ℓ) (im : ModelDriverInstanceMeta S)
    (q' : (spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    (r : (spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Range q')
    (gs' : GameState (GhostState Bytes) (Plain ℓ) Bytes) : BHE2ESmResp ℓ × BHE2EDrvState S ℓ :=
  let im' := if !im.bobAccepted && bhIsBobAcceptSMResp q' r then
      { im with
        bobAccepted := true
        ikACorrAtAccept := bhE2EInstIkACorr σ d }
    else im
  (bhPackSmResp q' r,
    { σ with
      insts := σ.insts.set i { d with gs := some gs' }
      instMeta := σ.instMeta.set i im' })

private theorem bhE2EStepLocalSmCoinLogged_eq_classify {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (σ : BHE2EDrvState S ℓ) (i : ℕ)
    (q : (spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain) :
    bhE2EStepLocalSmCoinLogged C K qep decT encT σ i q =
      match classifySmStep σ i q with
      | .noop => pure ((none, none, none), σ)
      | .ikACorr im' => pure ((none, none, none), { σ with instMeta := σ.instMeta.set i im' })
      | .active d im gs q' => do
        let spqr := spqrV1SessionUniformCoins C.F K
        let sch := sessionSchemeFixedSpk (paramsIdsWithSpqr C spqr d.idA d.idB) ℓ d.spkCoins
        let cfg := configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT
        let (r, gs') ← (oracleImplRM (smSchemeCoinLogged sch) (2 + 1) qep cfg q').run gs
        return applySmResp σ i d im q' r gs' := by
  unfold bhE2EStepLocalSmCoinLogged classifySmStep
  cases bhE2EDrvInstClean σ i
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases σ.insts[i]? with
    | none => rfl
    | some d =>
      cases σ.instMeta[i]? with
      | none => rfl
      | some im =>
        dsimp only
        cases (!im.bobAccepted && bhIsBobRecvSMQuery q && bhE2EInstIkACorr σ d)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases d.gs with
          | none => rfl
          | some gs =>
            dsimp only
            rcases q with (((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P
            · rfl
            · rfl
            · cases P
              · dsimp [bhDecodeSmWireQuery]
                cases (bhDecodePreKeyMsgE c).isSome
                · rfl
                · rfl
              · dsimp [bhDecodeSmWireQuery]
                cases hbob : im.bobAccepted
                · simp only [Bool.not_false, ↓reduceIte]
                  cases bhDecodePreKeyMsgE c with
                  | none => rfl
                  | some _ =>
                    dsimp only
                    split_ifs
                    · simp [applySmResp, hbob]
                    · rfl
                · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  cases bhDecodePreKeyMsgE c with
                  | none => simp [applySmResp, hbob]
                  | some _ =>
                    dsimp only
                    split_ifs
                    · simp [applySmResp, hbob]
                    · rfl
            · cases P
              · dsimp [bhDecodeSmWireQuery]
                cases (bhDecodePreKeyMsgE c).isSome
                · rfl
                · rfl
              · dsimp [bhDecodeSmWireQuery]
                cases hbob : im.bobAccepted
                · simp only [Bool.not_false, ↓reduceIte]
                · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  cases bhDecodePreKeyMsgE c with
                  | none => simp [applySmResp, hbob]
                  | some _ =>
                    dsimp only
                    split_ifs
                    · simp [applySmResp, hbob]
                    · rfl
            · rfl
        · rfl

private theorem bhE2EStepLocalSmSessionTracked_eq_classify {τ : Type}
    {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (σ : BHE2EDrvState S ℓ) (tracks : List τ) (i : ℕ)
    (q : (spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain) :
    bhE2EStepLocalSmSessionTracked T C K qep decT encT (σ, tracks) i q =
      match classifySmStep σ i q with
      | .noop => pure ((none, none, none), (σ, tracks))
      | .ikACorr im' =>
        pure ((none, none, none), ({ σ with instMeta := σ.instMeta.set i im' }, tracks))
      | .active d im gs q' => do
        let spqr := spqrV1SessionUniformCoins C.F K
        let sch := sessionSchemeFixedSpk (paramsIdsWithSpqr C spqr d.idA d.idB) ℓ d.spkCoins
        let cfg := configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT
        let tr₀ := (tracks[i]?).getD (T.init default)
        let ((r, gs'), tr') ←
          ((oracleImplRSessionTracked T sch (2 + 1) qep cfg q').run gs).run tr₀
        let p := applySmResp σ i d im q' r gs'
        return (p.1, (p.2, tracks.set i tr')) := by
  unfold bhE2EStepLocalSmSessionTracked classifySmStep
  dsimp only
  cases bhE2EDrvInstClean σ i
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases σ.insts[i]? with
    | none => rfl
    | some d =>
      cases σ.instMeta[i]? with
      | none => rfl
      | some im =>
        dsimp only
        cases (!im.bobAccepted && bhIsBobRecvSMQuery q && bhE2EInstIkACorr σ d)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases d.gs with
          | none => rfl
          | some gs =>
            cases bhDecodeSmWireQuery im d q with
            | none => rfl
            | some q' => rfl
        · rfl

/-! ## Coupled multi-session E2E driver and main inequality -/

private def stepLocalSmCoupled {τ : Type} {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (initTrack : SampledSessionKey → τ)
    (ora : SMSchemeR SampledSessionKey (GhostState Bytes) (Plain ℓ) (BitVec 512)
        (BitVec 256) Bytes → ConfigR (GhostState Bytes) (Plain ℓ) Bytes →
      QueryImpl (spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
        (StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes)
          (StateT (τ × List (BitVec 512)) ProbComp)))
    (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (i : ℕ)
    (q : (spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain) :
    StateT (BHE2EDrvState S ℓ × List τ) (StateT (List (BitVec 512)) ProbComp)
      ((spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Range q) := do
  let (σ, tracks) ← get
  match classifySmStep σ i q with
  | .noop => return bhUnpackSmResp q (none, none, none)
  | .ikACorr im' =>
    set ({ σ with instMeta := σ.instMeta.set i im' }, tracks)
    return bhUnpackSmResp q (none, none, none)
  | .active d im gs q' =>
    let spqr := spqrV1SessionUniformCoins C.F K
    let sch := sessionSchemeFixedSpk (paramsIdsWithSpqr C spqr d.idA d.idB) ℓ d.spkCoins
    let cfg := configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT
    let tr₀ := (tracks[i]?).getD (initTrack default)
    let gLog ← StateT.lift get
    let z ← liftProb2 (((ora sch cfg q').run gs).run (tr₀, gLog))
    let p := applySmResp σ i d im q' z.1.1 z.1.2
    set (p.2, tracks.set i z.2.1)
    StateT.lift (set z.2.2)
    return bhUnpackSmResp q p.1

private def drvImplCoupled {τ : Type} {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (initTrack : SampledSessionKey → τ)
    (ora : SMSchemeR SampledSessionKey (GhostState Bytes) (Plain ℓ) (BitVec 512)
        (BitVec 256) Bytes → ConfigR (GhostState Bytes) (Plain ℓ) Bytes →
      QueryImpl (spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
        (StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes)
          (StateT (τ × List (BitVec 512)) ProbComp)))
    (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    QueryImpl (unifSpec + bhTargetGameSpec S ℓ (BitVec 512))
      (StateT (BHE2EDrvState S ℓ × List τ) (StateT (List (BitVec 512)) ProbComp)) := QueryImpl.mk fun q =>
  match q with
  | .inl n => liftProb2 (query (spec := unifSpec) n : ProbComp (Fin (n + 1)))
  | .inr (.inl (.inl kq)) => do
    let σH ← get
    let σ := σH.1
    if !bhDrvKiQueryOk P σ.toModelDriverBase kq then
      return .noneResp
    else if bhKiRefusedByInstMeta σ.instMeta kq then
      return .noneResp
    else
      let (kr, st') ← liftProb2 ((ki kq).run σ.st)
      set (bhE2EMirror { σ with st := st' } kq kr, σH.2)
      return kr
  | .inr (.inl (.inr (.startDR sid))) => do
    let σH ← get
    let (idx?, σH') ← liftProb2 (bhE2ELocalStartSessionTracked initTrack ki C K (some σH.1.b) σH sid)
    set σH'
    return idx?
  | .inr (.inr ⟨i, sq⟩) => stepLocalSmCoupled initTrack ora C K decT encT i sq

private theorem stepLocalSmCoupled_run_eq {τ : Type} {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (initTrack : SampledSessionKey → τ)
    (ora : SMSchemeR SampledSessionKey (GhostState Bytes) (Plain ℓ) (BitVec 512)
        (BitVec 256) Bytes → ConfigR (GhostState Bytes) (Plain ℓ) Bytes →
      QueryImpl (spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
        (StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes)
          (StateT (τ × List (BitVec 512)) ProbComp)))
    (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (σ : BHE2EDrvState S ℓ) (tracks : List τ) (gLog : List (BitVec 512))
    (i : ℕ) (q : (spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain) :
    (((stepLocalSmCoupled initTrack ora C K decT encT i q).run (σ, tracks)).run gLog) =
      match classifySmStep σ i q with
      | .noop => pure ((bhUnpackSmResp q (none, none, none), (σ, tracks)), gLog)
      | .ikACorr im' =>
        pure ((bhUnpackSmResp q (none, none, none),
          ({ σ with instMeta := σ.instMeta.set i im' }, tracks)), gLog)
      | .active d im gs q' =>
        (fun z =>
          let p := applySmResp σ i d im q' z.1.1 z.1.2
          ((bhUnpackSmResp q p.1, (p.2, tracks.set i z.2.1)), z.2.2)) <$>
        (((ora (sessionSchemeFixedSpk
            (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) d.idA d.idB) ℓ d.spkCoins)
            (configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT)
            q').run gs).run ((tracks[i]?).getD (initTrack default), gLog)) := by
  unfold stepLocalSmCoupled
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases classifySmStep σ i q with
  | noop => rfl
  | ikACorr im' => rfl
  | active d im gs q' =>
    dsimp only [liftProb2, StateT.lift, StateT.run, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, set, StateT.set, pure, StateT.pure]
    simp [map_eq_bind_pure_comp, bind_assoc]

private theorem drvImplLogged_proj {τ : Type} {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (t : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain) :
    ProjectsToLogged
      (drvImplCoupled T.init (fun sch cfg => oracleLoggedTracked T sch (2 + 1) qep cfg)
        P ki C K decT encT t)
      (cliE2EDrvImplWithCoinLogged P ki C K qep decT encT t) := by
  intro σ tracks gLog
  rcases t with n | ((kq | ctl) | ⟨i, sq⟩)
  · rw [show drvImplCoupled T.init (fun sch cfg => oracleLoggedTracked T sch (2 + 1) qep cfg)
        P ki C K decT encT (.inl n) = liftProb2 _ from rfl, liftProb2_run]
    dsimp [cliE2EDrvImplWithCoinLogged, liftM, monadLift, MonadLiftT.monadLift,
      MonadLift.monadLift, StateT.lift, StateT.run, WriterT.liftTell, WriterT.run]
    simp [map_eq_bind_pure_comp, bind_assoc]
  · dsimp only [drvImplCoupled, cliE2EDrvImplWithCoinLogged]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases (!bhDrvKiQueryOk P σ.toModelDriverBase kq)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases bhKiRefusedByInstMeta σ.instMeta kq
      · simp [StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure, liftProb2_run,
          WriterT.run_bind, WriterT.run_pure, map_eq_bind_pure_comp, bind_assoc, List.append_nil]
      · simp [StateT.run_pure, WriterT.run_pure, List.append_nil]
    · simp [WriterT.run_pure, List.append_nil]
  · cases ctl with
    | startDR sid =>
      dsimp only [drvImplCoupled, cliE2EDrvImplWithCoinLogged]
      simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_set, StateT.run_pure,
        pure_bind, WriterT.run_bind, WriterT.run_pure, liftProb2_run, liftM_writer_run]
      rw [← bhE2ELocalStartSessionTracked_proj T.init ki C K (some σ.b) σ tracks sid]
      simp [map_eq_bind_pure_comp, bind_assoc, List.append_nil]
  · dsimp only [drvImplCoupled, cliE2EDrvImplWithCoinLogged]
    simp only [StateT.run_bind, StateT.run_get, pure_bind, WriterT.run_bind, StateT.run_lift]
    rw [stepLocalSmCoupled_run_eq, bhE2EStepLocalSmCoinLogged_eq_classify]
    cases classifySmStep σ i sq with
    | noop => simp [WriterT.run_pure, List.append_nil]
    | ikACorr im' => simp [WriterT.run_pure, StateT.run_set, StateT.run_pure, List.append_nil]
    | active d im gs q' =>
      let sch := sessionSchemeFixedSpk
        (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) d.idA d.idB) ℓ d.spkCoins
      let cfg := configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT
      let tr₀ := (tracks[i]?).getD (T.init default)
      dsimp only
      have hRe :
          (fun z => ((z.1.1, z.1.2.1), z.2)) <$>
            ((fun z =>
              ((bhUnpackSmResp sq (applySmResp σ i d im q' z.1.1 z.1.2).1,
                ((applySmResp σ i d im q' z.1.1 z.1.2).2, tracks.set i z.2.1)), z.2.2)) <$>
              (((oracleLoggedTracked T sch (2 + 1) qep cfg q').run gs).run (tr₀, gLog))) =
          (fun y : (_ × _) × List (BitVec 512) =>
            ((bhUnpackSmResp sq (applySmResp σ i d im q' y.1.1 y.1.2).1,
              (applySmResp σ i d im q' y.1.1 y.1.2).2), y.2)) <$>
            ((fun z => (z.1, z.2.2)) <$>
              (((oracleLoggedTracked T sch (2 + 1) qep cfg q').run gs).run (tr₀, gLog))) := by
        simp only [Functor.map_map]
      dsimp only [sch, cfg, tr₀] at hRe
      erw [hRe, oracleLoggedTracked_proj]
      simp [WriterT.run_bind, WriterT.run_pure, StateT.run_set, StateT.run_pure,
        map_eq_bind_pure_comp, bind_assoc, List.append_nil]

private theorem drvImplHalted_proj {τ : Type} {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (t : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain) :
    ProjectsToHalted
      (drvImplCoupled T.init (fun sch cfg => oracleHaltedLogged T sch (2 + 1) qep cfg)
        P ki C K decT encT t)
      (bhE2EDrvImplWithSessionTracked T P ki C K qep decT encT t) := by
  intro ⟨σ, tracks⟩ gLog
  rcases t with n | ((kq | ctl) | ⟨i, sq⟩)
  · rw [show drvImplCoupled T.init (fun sch cfg => oracleHaltedLogged T sch (2 + 1) qep cfg)
        P ki C K decT encT (.inl n) = liftProb2 _ from rfl, liftProb2_run]
    dsimp [bhE2EDrvImplWithSessionTracked, liftM, monadLift, MonadLiftT.monadLift,
      MonadLift.monadLift, StateT.lift, StateT.run]
    simp [map_eq_bind_pure_comp, bind_assoc]
  · dsimp only [drvImplCoupled, bhE2EDrvImplWithSessionTracked]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases (!bhDrvKiQueryOk P σ.toModelDriverBase kq)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases bhKiRefusedByInstMeta σ.instMeta kq
      · simp [StateT.run_bind, StateT.run_set, StateT.run_pure, liftProb2_run,
          map_eq_bind_pure_comp, bind_assoc]
      · simp [StateT.run_pure]
    · simp
  · cases ctl with
    | startDR sid =>
      dsimp only [drvImplCoupled, bhE2EDrvImplWithSessionTracked]
      simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
        pure_bind, liftProb2_run]
      dsimp only [liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift,
        StateT.lift, StateT.run]
      simp [map_eq_bind_pure_comp, bind_assoc]
  · dsimp only [drvImplCoupled, bhE2EDrvImplWithSessionTracked]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    rw [stepLocalSmCoupled_run_eq, bhE2EStepLocalSmSessionTracked_eq_classify]
    cases classifySmStep σ i sq with
    | noop => simp
    | ikACorr im' => simp [StateT.run_set, StateT.run_pure]
    | active d im gs q' =>
      let sch := sessionSchemeFixedSpk
        (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) d.idA d.idB) ℓ d.spkCoins
      let cfg := configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT
      let tr₀ := (tracks[i]?).getD (T.init default)
      dsimp only
      have hRe :
          Prod.fst <$>
            ((fun z =>
              ((bhUnpackSmResp sq (applySmResp σ i d im q' z.1.1 z.1.2).1,
                ((applySmResp σ i d im q' z.1.1 z.1.2).2, tracks.set i z.2.1)), z.2.2)) <$>
              (((oracleHaltedLogged T sch (2 + 1) qep cfg q').run gs).run (tr₀, gLog))) =
          (fun y : (_ × _) × τ =>
            (bhUnpackSmResp sq (applySmResp σ i d im q' y.1.1 y.1.2).1,
              ((applySmResp σ i d im q' y.1.1 y.1.2).2, tracks.set i y.2))) <$>
            ((fun z => (z.1, z.2.1)) <$>
              (((oracleHaltedLogged T sch (2 + 1) qep cfg q').run gs).run (tr₀, gLog))) := by
        simp only [Functor.map_map]
      dsimp only [sch, cfg, tr₀] at hRe
      erw [hRe, oracleHaltedLogged_proj]
      simp [StateT.run_bind, StateT.run_set, StateT.run_pure, map_eq_bind_pure_comp, bind_assoc]

private theorem drvImplCoupled_agreeInv {τ : Type} {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    {badGlobal : List (BitVec 512) → Bool} (hBad : ValidBadLog badGlobal)
    {T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ}
    {TrInv : τ → List (BitVec 512) → Prop} (hT : ValidSessionHaltTracker badGlobal T TrInv)
    (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (t : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain) :
    AgreeInv (fun w => badGlobal w = false)
      (fun (σH : BHE2EDrvState S ℓ × List τ) gLog => ∀ tr ∈ σH.2, TrInv tr gLog)
      (drvImplCoupled T.init (fun sch cfg => oracleLoggedTracked T sch (2 + 1) qep cfg)
        P ki C K decT encT t)
      (drvImplCoupled T.init (fun sch cfg => oracleHaltedLogged T sch (2 + 1) qep cfg)
        P ki C K decT encT t) := by
  let good : List (BitVec 512) → Prop := fun w => badGlobal w = false
  let DrvInv : BHE2EDrvState S ℓ × List τ → List (BitVec 512) → Prop :=
    fun σH gLog => ∀ tr ∈ σH.2, TrInv tr gLog
  have hTr0 : ∀ (tracks : List τ) (gLog : List (BitVec 512)) (i : ℕ),
      (∀ tr ∈ tracks, TrInv tr gLog) → TrInv ((tracks[i]?).getD (T.init default)) gLog := by
    intro tracks gLog i hinv
    cases hget : tracks[i]? with
    | none => simpa using hT.inv_init default gLog
    | some tr => simpa using hinv tr (List.mem_of_getElem? hget)
  rcases t with n | ((kq | ctl) | ⟨i, sq⟩)
  · exact liftProb2_agreeInv good DrvInv _
  · dsimp only [drvImplCoupled]
    have hTriv : ∀ {α : Type}
        (m : StateT (BHE2EDrvState S ℓ × List τ) (StateT (List (BitVec 512)) ProbComp) α),
        (∀ σ tracks gLog z, z ∈ support ((m.run (σ, tracks)).run gLog) →
          z.1.2.2 = tracks ∧ z.2 = gLog) → AgreeInv good DrvInv m m := fun m hm =>
      AgreeInv.refl
        { pres_bad := fun ⟨σ, tracks⟩ gLog hbad z hz => by
            rw [(hm σ tracks gLog z hz).2]
            exact hbad
          pres_inv := fun ⟨σ, tracks⟩ gLog hinv z hz => by
            obtain ⟨ht, hg⟩ := hm σ tracks gLog z hz
            dsimp only [DrvInv] at hinv ⊢
            rw [ht, hg]
            exact hinv }
    refine hTriv _ fun σ tracks gLog z hz => ?_
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
    split_ifs at hz
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨rfl, rfl⟩
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨rfl, rfl⟩
    · simp only [StateT.run_bind, liftProb2_run, StateT.run_set, StateT.run_pure,
        map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply,
        support_bind, Set.mem_iUnion, exists_prop, support_pure, Set.mem_singleton_iff] at hz
      rcases hz with ⟨_, _, rfl⟩
      exact ⟨rfl, rfl⟩
  · cases ctl with
    | startDR sid =>
      dsimp only [drvImplCoupled]
      have hStartPres : ∀ {α : Type}
          (m : StateT (BHE2EDrvState S ℓ × List τ) (StateT (List (BitVec 512)) ProbComp) α),
          (∀ σ tracks gLog z, z ∈ support ((m.run (σ, tracks)).run gLog) →
            z.2 = gLog ∧ ∀ tr ∈ z.1.2.2, tr ∈ tracks ∨ ∃ k, tr = T.init k) →
          AgreeInv good DrvInv m m := fun m hm =>
        AgreeInv.refl
          { pres_bad := fun ⟨σ, tracks⟩ gLog hbad z hz => by
              rw [(hm σ tracks gLog z hz).1]
              exact hbad
            pres_inv := fun ⟨σ, tracks⟩ gLog hinv z hz => by
              obtain ⟨hg, htr⟩ := hm σ tracks gLog z hz
              rw [hg]
              intro tr hmem
              rcases htr tr hmem with hmem' | ⟨k, rfl⟩
              · exact hinv tr hmem'
              · exact hT.inv_init k gLog }
      refine hStartPres _ fun σ tracks gLog z hz => ?_
      simp only [StateT.run_bind, StateT.run_get, pure_bind, liftProb2_run, StateT.run_set,
        StateT.run_pure, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply,
        support_bind, Set.mem_iUnion, exists_prop, support_pure, Set.mem_singleton_iff] at hz
      rcases hz with ⟨p, hp, rfl⟩
      exact ⟨rfl, fun tr htr =>
        bhE2ELocalStartSessionTracked_support T.init ki C K (some σ.b) σ tracks sid hp htr⟩
  · dsimp only [drvImplCoupled]
    have hpres (ora : SMSchemeR SampledSessionKey (GhostState Bytes) (Plain ℓ) (BitVec 512)
          (BitVec 256) Bytes → ConfigR (GhostState Bytes) (Plain ℓ) Bytes → QueryImpl _ _)
        (hstep : ∀ sch cfg q' gs tr₀ gLog z,
          z ∈ support (((ora sch cfg q').run gs).run (tr₀, gLog)) →
          (z.2.2 = gLog ∨ ∃ c, z.2.2 = gLog ++ [c]) ∧ (TrInv tr₀ gLog → TrInv z.2.1 z.2.2)) :
        PreservesInvBad good DrvInv (stepLocalSmCoupled T.init ora C K decT encT i sq) := by
      have hSupp : ∀ (σ : BHE2EDrvState S ℓ) tracks gLog z,
          z ∈ support (((stepLocalSmCoupled T.init ora C K decT encT i sq).run (σ, tracks)).run gLog) →
          (z.1.2.2 = tracks ∧ z.2 = gLog) ∨
          (∃ w, (z.2 = gLog ∨ ∃ c, z.2 = gLog ++ [c]) ∧ z.1.2.2 = tracks.set i w ∧
            (TrInv ((tracks[i]?).getD (T.init default)) gLog → TrInv w z.2)) := by
        intro σ tracks gLog z hz
        rw [stepLocalSmCoupled_run_eq] at hz
        cases hcls : classifySmStep σ i sq with
        | noop =>
          rw [hcls] at hz
          simp only [support_pure, Set.mem_singleton_iff] at hz
          subst hz
          exact .inl ⟨rfl, rfl⟩
        | ikACorr im' =>
          rw [hcls] at hz
          simp only [support_pure, Set.mem_singleton_iff] at hz
          subst hz
          exact .inl ⟨rfl, rfl⟩
        | active d im gs q' =>
          rw [hcls, support_map] at hz
          rcases hz with ⟨w, hw, rfl⟩
          obtain ⟨hg, htr'⟩ := hstep _ _ q' gs _ gLog w hw
          exact .inr ⟨w.2.1, hg, rfl, htr'⟩
      refine
        { pres_bad := fun ⟨σ, tracks⟩ gLog hbad z hz => ?_
          pres_inv := fun ⟨σ, tracks⟩ gLog hinv z hz => ?_ }
      · rcases hSupp σ tracks gLog z hz with ⟨_, hg⟩ | ⟨_, hg, _, _⟩
        · rw [hg]
          exact hbad
        · rcases hg with heq | ⟨c, heq⟩
          · dsimp only [good]
            rw [heq]
            exact hbad
          · dsimp only [good]
            rw [heq]
            exact fun hg => hbad (hBad.snoc_false gLog c hg)
      · rcases hSupp σ tracks gLog z hz with ⟨ht, hg⟩ | ⟨w, hg, ht, htr'⟩
        · intro t hm
          rw [ht] at hm
          rw [hg]
          exact hinv t hm
        · intro t hm
          rw [ht] at hm
          rcases List.mem_or_eq_of_mem_set hm with hmem | rfl
          · rcases hg with heq | ⟨c, heq⟩
            · rw [heq]
              exact hinv t hmem
            · rw [heq]
              exact hT.inv_mono c (hinv t hmem)
          · exact htr' (hTr0 tracks gLog i hinv)
    refine
      { pres₁ := hpres _ fun sch cfg q' gs tr₀ gLog z hz =>
          oracleLoggedTracked_step hT sch (2 + 1) qep cfg q' gs tr₀ gLog hz
        pres₂ := hpres _ fun sch cfg q' gs tr₀ gLog z hz =>
          oracleHaltedLogged_step hT sch (2 + 1) qep cfg q' gs tr₀ gLog hz
        agree := fun ⟨σ, tracks⟩ gLog hinv _ p => ?_ }
    rw [stepLocalSmCoupled_run_eq, stepLocalSmCoupled_run_eq]
    cases classifySmStep σ i sq with
    | noop => rfl
    | ikACorr im' => rfl
    | active d im gs q' =>
      rw [prEvent_map, prEvent_map]
      exact oracleLogged_agree_halted hT _ (2 + 1) qep _ q' gs _ gLog (hTr0 tracks gLog i hinv) _

/-- For any monotone-sticky `badGlobal` and valid per-session `SessionHaltTracker` `T`, good-log
outcomes `(val, gLog)` with `badGlobal gLog = false` in `cliE2EExpWithKiCoinLogged` occur with
probability at most that of `val` in `bhE2EExpWithKiSessionTracked T`. -/
theorem cliE2EExpWithKiCoinLogged_good_le_sessionTracked_pr {τ : Type} {ℓ : ℕ} {Pt : Type}
    {badGlobal : List (BitVec 512) → Bool} (hBad : ValidBadLog badGlobal)
    {T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ}
    {TrInv : τ → List (BitVec 512) → Prop} (hT : ValidSessionHaltTracker badGlobal T TrInv)
    (secb : Bool) (S : SignalPqxdh.Setup) (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) (val : Bool) :
    Pr{let w ← cliE2EExpWithKiCoinLogged secb S P ki C K ℓ qep decT encT B}[
        w.1 = val ∧ badGlobal w.2 = false] ≤
      Pr{let b ← bhE2EExpWithKiSessionTracked T secb S P ki C K qep decT encT B}[b = val] := by
  let fin (b b' : Bool) (σ : BHE2EDrvState S ℓ) : ProbComp Bool :=
    if !allTestedSessionsFresh P σ.st then $ᵗ Bool else return (b' == b || bhE2EDrvWon σ b)
  let implL := drvImplCoupled T.init (fun sch cfg => oracleLoggedTracked T sch (2 + 1) qep cfg)
    P ki C K decT encT
  let implH := drvImplCoupled T.init (fun sch cfg => oracleHaltedLogged T sch (2 + 1) qep cfg)
    P ki C K decT encT
  let mkBody impl (b : Bool) :
      StateT (BHE2EDrvState S ℓ × List τ) (StateT (List (BitVec 512)) ProbComp) Bool := do
    let b' ← simulateQ impl B
    let σH ← get
    liftProb2 (fin b b' σH.1)
  let s₀ (b : Bool) : BHE2EDrvState S ℓ := { b := b, st := SignalPqxdh.KeyIndState.empty S secb }
  have hLHS :
      cliE2EExpWithKiCoinLogged secb S P ki C K ℓ qep decT encT B =
        (($ᵗ Bool : ProbComp Bool) >>= fun b =>
          (fun z => (z.1.1, z.2)) <$> (((mkBody implL b).run (s₀ b, [])).run [])) := by
    unfold cliE2EExpWithKiCoinLogged
    simp only [WriterT.run_bind, liftM_writer_run, map_eq_bind_pure_comp, bind_assoc,
      pure_bind, Function.comp_apply, List.nil_append]
    congr 1
    funext b
    have hsim := ProjectsToLogged.simulateQ implL
      (cliE2EDrvImplWithCoinLogged P ki C K qep decT encT)
      (drvImplLogged_proj T P ki C K qep decT encT) B (s₀ b) [] []
    have hsim' :
        ((simulateQ (cliE2EDrvImplWithCoinLogged P ki C K qep decT encT) B).run (s₀ b)).run =
          (fun z => ((z.1.1, z.1.2.1), z.2)) <$> (((simulateQ implL B).run (s₀ b, [])).run []) := by
      simpa [List.nil_append] using hsim.symm
    dsimp only [s₀] at hsim'
    rw [hsim']
    dsimp only [mkBody]
    simp only [StateT.run_bind, StateT.run_get, pure_bind, liftProb2_run,
      map_eq_bind_pure_comp, bind_assoc, Function.comp_apply]
    congr 1
    funext z
    dsimp only [fin]
    cases allTestedSessionsFresh P z.1.2.1.st
    · simp [map_eq_bind_pure_comp, bind_assoc, List.append_nil]
    · simp [WriterT.run_pure, map_eq_bind_pure_comp, List.append_nil]
  have hRHS :
      bhE2EExpWithKiSessionTracked T secb S P ki C K qep decT encT B =
        (($ᵗ Bool : ProbComp Bool) >>= fun b =>
          (fun z => z.1.1) <$> (((mkBody implH b).run (s₀ b, [])).run [])) := by
    unfold bhE2EExpWithKiSessionTracked
    congr 1
    funext b
    have hsim := ProjectsToHalted.simulateQ implH
      (bhE2EDrvImplWithSessionTracked T P ki C K qep decT encT)
      (drvImplHalted_proj T P ki C K qep decT encT) B (s₀ b, []) []
    rw [← hsim]
    dsimp only [mkBody, fin]
    simp [StateT.run_bind, StateT.run_get, liftProb2_run, map_eq_bind_pure_comp, bind_assoc]
  rw [hLHS, hRHS, prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
  refine lintegral_mono fun b => ?_
  rw [prEvent_map, prEvent_map]
  have hAgree : AgreeInv (fun w => badGlobal w = false)
      (fun (σH : BHE2EDrvState S ℓ × List τ) gLog => ∀ tr ∈ σH.2, TrInv tr gLog)
      (mkBody implL b) (mkBody implH b) :=
    AgreeInv.bind
      (AgreeInv.simulateQ implL implH
        (drvImplCoupled_agreeInv hBad hT P ki C K qep decT encT) B)
      fun b' => AgreeInv.bind (AgreeInv.get _ _) fun σH => liftProb2_agreeInv _ _ (fin b b' σH.1)
  have heq := hAgree.agree (s₀ b, []) [] (fun _ h => nomatch h) hBad.nil_false
    (fun z => z.1.1 = val)
  dsimp only at heq ⊢
  rw [heq]
  exact prEvent_mono _ _ _ fun _ h => h.1

/-- `¬ (badGlobal w.2 = true)` variant matching `CliKemFailCoupling.cliPqAdvantage_le_of_e2eHalted`. -/
theorem cliE2EExpWithKiCoinLogged_good_not_true_le_sessionTracked_pr {τ : Type} {ℓ : ℕ} {Pt : Type}
    {badGlobal : List (BitVec 512) → Bool} (hBad : ValidBadLog badGlobal)
    {T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ}
    {TrInv : τ → List (BitVec 512) → Prop} (hT : ValidSessionHaltTracker badGlobal T TrInv)
    (secb : Bool) (S : SignalPqxdh.Setup) (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) (val : Bool) :
    Pr{let w ← cliE2EExpWithKiCoinLogged secb S P ki C K ℓ qep decT encT B}[
        w.1 = val ∧ ¬ (badGlobal w.2 = true)] ≤
      Pr{let b ← bhE2EExpWithKiSessionTracked T secb S P ki C K qep decT encT B}[b = val] := by
  have hcongr :
      Pr{let w ← cliE2EExpWithKiCoinLogged secb S P ki C K ℓ qep decT encT B}[
          w.1 = val ∧ ¬ (badGlobal w.2 = true)] =
        Pr{let w ← cliE2EExpWithKiCoinLogged secb S P ki C K ℓ qep decT encT B}[
          w.1 = val ∧ badGlobal w.2 = false] :=
    prEvent_congr _ _ _ fun _ => by simp
  rw [hcongr]
  exact cliE2EExpWithKiCoinLogged_good_le_sessionTracked_pr hBad hT secb S P ki C K qep decT encT B val

end Computational.Proofs.LibsignalCli.MainHaltedOnline
