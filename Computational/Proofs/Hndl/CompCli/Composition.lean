/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.CompCli.Defs
public import Computational.Proofs.Hndl.CompCli.ZeroDdhSession -- proof-setup: allow-public-import
public import Computational.Proofs.Hndl.CompCli.HndlLazy1Key -- proof-setup: allow-public-import
public import Computational.Proofs.LibsignalCli.HeadlineSession -- proof-setup: allow-public-import
public import Computational.Proofs.LibsignalCli.MainHaltedDefs
import Computational.Proofs.LibsignalCli.MainHaltedKeyInd
import Computational.Proofs.LibsignalCli.MainHaltedPrefixCore
import Computational.Proofs.LibsignalCli.MainHaltedPrefixEndpoints
import Computational.Proofs.LibsignalCli.MainHaltedPrefixFactor
import Computational.Proofs.LibsignalCli.MainHaltedPrefixStage2
import Computational.Proofs.LibsignalCli.MainHaltedPrefix
import Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge
import Computational.Proofs.GameHop.GlobalHybrid
import Computational.Proofs.GameHop.StateSim
import Computational.Proofs.CryptoGames.FSAEAD.CellForgery
import Computational.Proofs.E2E.ComposedPrefixHelpers
import VCVio.EvalDist.Monad.Basic

/-!
# Multi-Session HNDL Composition Theorem (Zero-DDH Pre-Compromise Sessions)

Proves the multi-session HNDL composition theorem for the tracker-halted model experiment
`bhE2EHndlExpWithKiSessionTracked`:

1. **Hop 1 (`boolBias_bhE2EHndlExpWithKiSessionTracked_true_le` &
   `queryBounded_bhHndlKindRedWithSessionTracked`):** Reduces `secb = true` to `secb = false` via
   `2 * KeyInd1KeyHndlAdvantage S P advK` where `advK` respects `keyIndReductionBudget S qStart b`
   and forwards `.revealDhSecrets` to the HNDL handshake oracle `pqxdhKeyIndImpl1KeyHndl S P`.
2. **Hop 2 (`boolBias_bhE2EHndlExpWithKiSessionTracked_false_le_sum`):** Telescopes the `secb = false`
   experiment across `qStart` promoted sessions using `HndlLazy1Key.evalDist_bhHndlPrefixLazyFullExp_eq_Exact`
   and Stage-1/Stage-2 prefix reductions `bhHndlPrefixRedWithSessionTracked`.
3. **Stage-2 SM Preservation (`makesAtMostQueries_bhHndlPrefixRed_eval2` &
   `smNoCorr_bhHndlPrefixRed_eval2`):** Proves every Stage-2 single-session adversary makes at most
   `qs k` SM queries AND zero `corr-P` queries (`SmNoCorr`) under `TargetNoSmCorr B`.
4. **Combined Multi-Session HNDL Composition (`bhE2EHndlExp_boolBias_le` &
   `bhE2EHndlExp_boolBias_le_scalar`):** Instantiates the single-session tracker with
   `kemFailCoreTracker Wp.C.F Wp.Q.K` and applies `ZeroDdhSession.boolBias_gameRTrackHalted_hndl_le`
   to bound the multi-session HNDL bias by `2 * KeyInd1KeyHndlAdvantage` (or `2 * ε_hndl advK`
   under `KeyInd1KeyHndlBoundAt`) plus the `qStart`-session zero-DDH symmetric-ratchet bound.
-/

public section

set_option autoImplicit false

open scoped ENNReal BigOperators
open OracleComp OracleSpec
open MeasureTheory (Measure)
open Computational.Proofs.GameHop.GlobalHybrid (slotStepOut slotStepWRed slotStepY0 slotStepY1
  slotStep_bool_le_false slotStep_bool_le_true)
open Computational.Proofs.GameHop.StateSim (isQueryBoundP_congr_pred)
open CryptoGames (Party SMSchemeR)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey ShaCompress)
open CryptoGames.Ratchet.LibsignalInst (X25519RealizesDh dummyKey)
open CryptoGames.SM (Adversary ConfigR GameState MakesAtMostQueries initState)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open ReductionDsl (Mid isGameQuery)
open CryptoVerification.E2E.Signed (evalDist_bind_apply_eq_add evalDist_bind_apply_lintegral)
open CryptoVerification.E2E (BHE2EDrvState BHE2ESmResp BHModelInst BHPrefixCtx BHTargetQuery
  BHTargetResp BhShallowRed BhShallowTwoStageRed Bytes DhKerUniform
  MlKemEncaps1SucceedsOn64ByteHeaderAndSeeds PEParams SampledSessionKey UnreachedPqxdhPrimitives
  bhDrvKiQueryOk bhBytesWord bhE2EDrvInstClean bhE2EDrvWon bhE2EFinishStartSpk bhE2EGuard bhE2EInstIkACorr
  bhE2EMirror bhFwdU bhIdKeyOf bhIsBobRecvSMQuery bhKeySOf bhKiRefusedByInstMeta bhLiftP
  bhNoOpkRespPromoted bhPackSmResp bhShallowCheckExtSm bhShallowCommitExtSm bhShallowImplOfHandle
  bhShallowRunFuel
  bhShallowRunFuel_query_inl bhShallowRunFuel_query_inr_succ bhTargetGameSpec bhTargetQenc
  bhTargetRdec bhUnpackSmResp boolBias_gameRTrackHalted_session_le
  boolDist_le_iSup_flip_of_beq_not_le configRefuseEarlyBobCorr
  deliverRM epMgmt_b evalDist_bind_congr_prob_of_support evalDist_bind_fst_or_not_fst
  evalDist_bind_mono_of_imp evalDist_bind_mono_prob evalDist_bind_mono_prob_of_support injectRM
  keyIndReductionBudget liftStateT modelPrims paramsIdsWithSpqr
  prob_bind_congr_of_support sessionAdvantageBound sessionSchemeFixedSpk
  stageOneAsProbComp v1SessionRedsHaltedClamped v1SessionRedsHaltedRaw)
open Computational.Proofs.LibsignalCli.MainHaltedDefs (TargetAdvPerInstanceBounded
  kemFailCoreTracker)
open Computational.Proofs.LibsignalCli.MainHaltedKeyInd (BHE2EDrvStateTracked
  bhE2EStepLocalSmTracked bhE2EStepLocalSmTracked_preserves_b bhE2EStepLocalSmTracked_with_st)
open Computational.Proofs.LibsignalCli.MainHaltedPrefixCore (BHDrvPrefixKeyBitGen
  ModelDriverKeyBitGen SessionHaltTracker bhClassifyTarget bhClassifyTargetOnly
  bhE2ELocalStartGenWithSessionTracked bhE2ELocalStartSessionTracked
  bhE2EStepLocalSmSessionTracked bhE2EStepLocalSmSessionTracked_eq_filter bhFilterSmQuery
  bhFinishStartSpkGen bhMkKeyBitConst bhMkPrefixExact bhMkPrefixExact_false_eq_bhMkPrefixHyb
  bhMkPrefixExact_true_eq_bhMkPrefixHyb_succ bhMkPrefixHyb bhMkPrefixLazy
  bhShallowStepPreCtlSessionTracked
  challRSessionTracked deliverRSessionTracked gameRSessionTracked oracleImplRSessionTracked
  runRSessionTracked smSchemeTrackState stateT_run_lift stateT_run_liftM
  transmitRSessionTracked)
open Computational.Proofs.LibsignalCli.MainHaltedPrefixEndpoints (BHAllInstsBit bhAllInstsBit_empty
  bhE2ELocalStartGenWithSessionTracked_const_eq bhE2EDrvWon_not_of_allInstsBit
  bhE2EStepLocalSmSessionTracked_insts_length_eq oracleImplRSessionTracked_preserves_b)
open Computational.Proofs.LibsignalCli.MainHaltedPrefixFactor (BHAllInstsSome ExtState
  bhAllInstsSome_empty bhDefaultPrefixCtx bhE2EStepLocalSmSessionTracked_preserves_allInstsSome
  bhE2EStepLocalSmSessionTracked_with_paused bhPlugExt bhPlugExtInst bhPlugExtInst_of_some
  bhPlugExtSessionTracked bhPlugExt_mapIdx_bhFinishStartSpkGen_eq bhStage1ToProb_bhFwdU
  bhStage1ToProb_bhLiftP bhStage1ToProb_bind bhStage1ToProb_pure)
open Computational.Proofs.LibsignalCli.MainHaltedPrefixStage2 (BHMidEval1PropsSessionTracked
  BHMidStage1PropsSessionTracked BHPrefixPlugInv BHPrefixPlugInvSessionTracked
  bhE2EDrvWon_bhPlugExt bhE2ELocalStartSessionTracked_false_bhPlugExtSessionTracked
  bhE2ELocalStartSessionTracked_preserves_allInstsSome bhE2EMirror_bhPlugExt
  bhPrefixHandlePostWithSessionTracked_plugExt_sm_bind_eq bhPrefixPlugInvSessionTracked_with_b
  bhPrefixPlugInv_bhE2EMirror bhPrefixPlugInv_init checkExtSm_eval_eq_filter
  implExtSessionTracked simulateQ_implExtSessionTracked_bhFwdU_run
  simulateQ_implExtSessionTracked_bhLiftP_run)
open Computational.Proofs.LibsignalCli.MainHaltedPrefix (bhShallowRunFuel_eq_simulateQ_with
  boolBias_mix_gameRSessionTracked_eq isSmTargetQuery)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge (challRTrackHalted
  deliverRTrackHalted gameRTrackHalted initKemFailSessionTrack initKemFailTrack
  oracleImplRTrackHalted sampledSessionPqrOf stepKemFailSend transmitRTrackHalted)
open Computational.Proofs.Hndl.CompCli.Defs (KeyInd1KeyHndlAdvantage KeyInd1KeyHndlBoundAt
  MultiSessHndlRedsInClasses SessHndlAdvClasses SessHndlInSecValues SessHndlPrimitiveBounds
  SmFsGuarded SmNoCorr TargetFsGuarded TargetNoSmCorr allTestedSessionsFreshHndl
  bhE2EHndlDrvImplWithSessionTracked bhE2EHndlExpWithKiSessionTracked bhHndlDrvKiQueryOk
  bhHndlKindHandleWithSessionTracked bhHndlKindRedWithSessionTracked
  bhHndlPrefixHandlePostWithSessionTracked bhHndlPrefixHandlePreWithSessionTracked
  bhHndlPrefixRedWithSessionTracked bhHndlShallowFinishPrefix
  bhHndlShallowStepPostLocalSessionTracked bhHndlShallowStepPreNonCtlSessionTracked
  isSmCorrQuery isTargetSmCorrQuery pqxdhKeyInd1KeyHndlExp pqxdhKeyInd1KeyHndlExpForHandshake
  pqxdhKeyIndImpl1KeyHndl sessionHndlAdvantageBound sessionHndlScalarBound)
open Computational.Proofs.Hndl.CompCli.ZeroDdhSession (SmFsGuardedWith
  boolBias_gameRTrackHalted_hndl_le sessionHndlAdvantageBound_le_scalar smFsGuardedWith_bind
  smFsGuardedWith_map smFsGuardedWith_mono smFsGuarded_iff_with)
open Computational.Proofs.Hndl.CompCli.HndlLazy1Key (bhHndlComposedPostObs
  bhHndlComposedPostObsSessionTracked bhHndlE2EDrvImplGenWithSessionTracked
  bhHndlE2EDrvImplPrefixWithSessionTracked bhHndlPrefixExactFullExpWithSessionTracked
  bhHndlPrefixHybExpWithSessionTracked bhHndlPrefixLazyFullExpWithSessionTracked
  evalDist_bhHndlPrefixLazyFullExp_eq_Exact)

namespace Computational.Proofs.Hndl.CompCli.Composition

attribute [local irreducible] spqrV1SessionUniformCoins

/-! ## 1. Hop 1: HNDL `KeyInd` Coupling and Query Budget -/

section Hop1

variable {τ : Type} {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
variable (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
variable (P : SignalPqxdh.Primitives)
variable (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
variable (C : Crypto) (K : MlKem) (qep : ℕ)
variable (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)

private abbrev bhKindDummySt (S : SignalPqxdh.Setup) : SignalPqxdh.KeyIndState S :=
  SignalPqxdh.KeyIndState.empty S false

private def keyIndFullImplWith (S : SignalPqxdh.Setup)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp)) :
    QueryImpl (unifSpec + SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (SignalPqxdh.KeyIndState S) ProbComp) + ki

private theorem simulateQ_keyIndFullImplWith_bhLiftP_run {α : Type}
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (mx : ProbComp α) (st : SignalPqxdh.KeyIndState S) :
    (simulateQ (keyIndFullImplWith S ki) (bhLiftP (G := SignalPqxdh.keyIndSpec S) mx)).run st =
      (mx >>= fun a => pure (a, st)) := by
  induction mx using OracleComp.inductionOn generalizing st with
  | pure _ => simp [bhLiftP, simulateQ_pure, StateT.run_pure]
  | query_bind t m ih =>
    simp only [bhLiftP, simulateQ_bind, StateT.run_bind]
    change ((query (spec := unifSpec) t >>= fun u => pure (u, st)) >>= fun y =>
        (simulateQ (keyIndFullImplWith S ki) (simulateQ (QueryImpl.mk (bhFwdU (G := SignalPqxdh.keyIndSpec S))) (m y.1))).run y.2) = _
    simp only [bind_assoc, pure_bind]
    exact bind_congr fun u => ih u st

private theorem bhE2EStepLocalSmSessionTracked_eq_tracked_comp :
    bhE2EStepLocalSmSessionTracked (S := S) T C K qep decT encT =
      bhE2EStepLocalSmTracked T.init
        (fun d => oracleImplRSessionTracked T
          (sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) d.idA d.idB) ℓ d.spkCoins)
          (2 + 1) qep (configRefuseEarlyBobCorr decT encT)) := by
  funext ⟨σ, tracks⟩ i q
  unfold bhE2EStepLocalSmSessionTracked bhE2EStepLocalSmTracked
  dsimp only
  split_ifs
  · rfl
  · cases σ.insts[i]? <;> cases σ.instMeta[i]? <;> rfl

private theorem bhE2EHndlDrvImpl_run_ki (kq : SignalPqxdh.KeyIndQuery S) (σH : BHE2EDrvStateTracked τ S ℓ) :
    (bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT (.inr (.inl (.inl kq)))).run σH =
      if !bhHndlDrvKiQueryOk P σH.1.toModelDriverBase kq then pure (.noneResp, σH)
      else if bhKiRefusedByInstMeta σH.1.instMeta kq then pure (.noneResp, σH)
      else ((ki kq).run σH.1.st >>= fun p => pure (p.1, (bhE2EMirror { σH.1 with st := p.2 } kq p.1, σH.2))) := by
  unfold bhE2EHndlDrvImplWithSessionTracked
  cases h : bhHndlDrvKiQueryOk P σH.1.toModelDriverBase kq
  · simp only [h, Bool.not_false, ↓reduceIte, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind]
  · cases hRef : bhKiRefusedByInstMeta σH.1.instMeta kq <;>
      simp only [h, hRef, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
        StateT.run_get, StateT.run_pure, stateT_run_liftM, StateT.run_set, bind_assoc, pure_bind]

private theorem bhHndlKindHandle_impl_run_ki (kq : SignalPqxdh.KeyIndQuery S) (σH : BHE2EDrvStateTracked τ S ℓ) :
    ((bhShallowImplOfHandle bhTargetQenc bhTargetRdec
      (bhHndlKindHandleWithSessionTracked T P C K qep decT encT) (.inr (.inl (.inl kq)))).run σH) =
      (if !bhHndlDrvKiQueryOk P σH.1.toModelDriverBase kq then pure (.noneResp, σH)
      else if bhKiRefusedByInstMeta σH.1.instMeta kq then pure (.noneResp, σH)
      else (liftM ((unifSpec + SignalPqxdh.keyIndSpec S).query (.inr kq)) :
        OracleComp (unifSpec + SignalPqxdh.keyIndSpec S) _) >>= fun kr =>
        pure (kr, (bhE2EMirror σH.1 kq kr, σH.2))) := by
  dsimp [bhShallowImplOfHandle, bhHndlKindHandleWithSessionTracked, bhTargetQenc, bhTargetRdec]
  cases bhHndlDrvKiQueryOk P σH.1.toModelDriverBase kq
  · simp only [Bool.not_false, ↓reduceIte, pure_bind]
  · cases bhKiRefusedByInstMeta σH.1.instMeta kq <;>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]

private theorem bhHndlKindHandle_impl_run_startDR (sid : SignalPqxdh.SessionId S) (σH : BHE2EDrvStateTracked τ S ℓ) :
    ((bhShallowImplOfHandle bhTargetQenc bhTargetRdec
      (bhHndlKindHandleWithSessionTracked T P C K qep decT encT) (.inr (.inl (.inr (.startDR sid))))).run σH) =
      match bhE2EGuard σH.1 sid with
      | none => pure (none, σH)
      | some (_, _, (u, j)) =>
        (liftM ((unifSpec + SignalPqxdh.keyIndSpec S).query (.inr (.testSession sid))) :
          OracleComp (unifSpec + SignalPqxdh.keyIndSpec S) _) >>= fun kr1 =>
        match kr1 with
        | .drKeyResp dk =>
          (liftM ((unifSpec + SignalPqxdh.keyIndSpec S).query (.inr (.revealSpkSk u j))) :
            OracleComp (unifSpec + SignalPqxdh.keyIndSpec S) _) >>= fun kr2 =>
          bhLiftP (G := SignalPqxdh.keyIndSpec S) ($ᵗ BitVec 256) >>= fun ac =>
          let (idx?, σ') := bhE2EFinishStartSpk C K (some σH.1.b) σH.1 sid (.drKeyResp dk) kr2 ac
          pure (idx?, (σ', match idx? with | some _ => σH.2 ++ [T.init (bhKeySOf dk ac)] | none => σH.2))
        | _ => pure (none, σH) := by
  dsimp [bhShallowImplOfHandle, bhHndlKindHandleWithSessionTracked, bhTargetQenc, bhTargetRdec]
  cases bhE2EGuard σH.1 sid with
  | none => simp only [pure_bind]
  | some val =>
    rcases val with ⟨_, _, ⟨u, j⟩⟩
    simp only [bind_assoc]
    refine bind_congr fun kr1 => ?_
    cases kr1 with
    | drKeyResp dk =>
      simp only [bind_assoc, pure_bind]; refine bind_congr fun kr2 => bind_congr fun ac => ?_
      cases (bhE2EFinishStartSpk C K (some σH.1.b) σH.1 sid (.drKeyResp dk) kr2 ac).1 <;> rfl
    | _ => simp only [pure_bind]

private theorem bhE2EMirror_with_st_comp (σ : BHE2EDrvState S ℓ) (st' : SignalPqxdh.KeyIndState S)
    (kq : SignalPqxdh.KeyIndQuery S) (kr : SignalPqxdh.KeyIndResponse) :
    bhE2EMirror { σ with st := st' } kq kr = { bhE2EMirror σ kq kr with st := st' } := by
  cases kq <;> cases kr <;> rfl

private theorem bhE2EFinishStartSpk_with_st_c (bMode? : Option Bool) (σ : BHE2EDrvState S ℓ)
    (st' : SignalPqxdh.KeyIndState S) (sid : SignalPqxdh.SessionId S)
    (kr1 kr2 : SignalPqxdh.KeyIndResponse) (ac : BitVec 256) :
    bhE2EFinishStartSpk C K bMode? { σ with st := st' } sid kr1 kr2 ac =
      let p := bhE2EFinishStartSpk C K bMode? σ sid kr1 kr2 ac
      (p.1, { p.2 with st := st' }) := by
  unfold bhE2EFinishStartSpk
  rw [show bhE2EGuard { σ with st := st' } sid = bhE2EGuard σ sid from rfl]
  cases bhE2EGuard σ sid with
  | none => rfl
  | some _ => cases kr1 <;> cases kr2 <;> try rfl
              dsimp only
              split_ifs <;> rfl

private theorem bhE2EFinishStartSpk_st_b_eq_c (bMode? : Option Bool) (σ : BHE2EDrvState S ℓ)
    (sid : SignalPqxdh.SessionId S) (kr1 kr2 : SignalPqxdh.KeyIndResponse) (ac : BitVec 256) :
    (bhE2EFinishStartSpk C K bMode? σ sid kr1 kr2 ac).2.st = σ.st ∧
    { (bhE2EFinishStartSpk C K bMode? σ sid kr1 kr2 ac).2 with b := σ.b } =
      (bhE2EFinishStartSpk C K bMode? σ sid kr1 kr2 ac).2 := by
  unfold bhE2EFinishStartSpk
  cases bhE2EGuard σ sid with | none => exact ⟨rfl, rfl⟩ | some _ =>
    cases kr1 <;> cases kr2 <;> try exact ⟨rfl, rfl⟩
    dsimp only
    split_ifs <;> exact ⟨rfl, rfl⟩

private theorem simulateQ_bhHndlKindRed_impl_step
    (q : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain) (σH : BHE2EDrvStateTracked τ S ℓ) :
    (simulateQ (keyIndFullImplWith S ki)
      ((bhShallowImplOfHandle bhTargetQenc bhTargetRdec
        (bhHndlKindHandleWithSessionTracked T P C K qep decT encT) q).run
        ({ σH.1 with st := bhKindDummySt S }, σH.2))).run σH.1.st =
    (fun p => ((p.1, ({ p.2.1 with st := bhKindDummySt S }, p.2.2)), p.2.1.st)) <$>
      ((bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT q).run σH) ∧
    (fun p => (p.1, ({ p.2.1 with b := σH.1.b }, p.2.2))) <$>
      ((bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT q).run σH) =
      ((bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT q).run σH) := by
  rcases σH with ⟨σ, logs⟩
  match q with
  | .inl n =>
    refine ⟨?_,
      by simp only [bhE2EHndlDrvImplWithSessionTracked, stateT_run_liftM, map_eq_bind_pure_comp,
          Function.comp_def, bind_assoc, pure_bind]⟩
    change (simulateQ (keyIndFullImplWith S ki)
      (bhFwdU (G := SignalPqxdh.keyIndSpec S) n >>=
        fun u => pure (u, ({ σ with st := bhKindDummySt S }, logs)))).run σ.st = _
    simp only [bhE2EHndlDrvImplWithSessionTracked, stateT_run_liftM, bhFwdU, simulateQ_bind,
      StateT.run_bind, simulateQ_pure, StateT.run_pure, map_eq_bind_pure_comp, Function.comp_def]
    rfl
  | .inr (.inl (.inl kq)) =>
    refine ⟨?_, ?_⟩
    · rw [bhHndlKindHandle_impl_run_ki, bhE2EHndlDrvImpl_run_ki]
      dsimp only
      cases bhHndlDrvKiQueryOk P σ.toModelDriverBase kq
      · simp only [Bool.not_false, ↓reduceIte, simulateQ_pure, StateT.run_pure, map_eq_bind_pure_comp,
          Function.comp_def, pure_bind]
      · cases bhKiRefusedByInstMeta σ.instMeta kq <;>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind, simulateQ_bind,
            StateT.run_bind,
            keyIndFullImplWith, QueryImpl.simulateQ_add_query_right, simulateQ_pure, StateT.run_pure,
              map_eq_bind_pure_comp, Function.comp_def, bhE2EMirror_with_st_comp]
        rfl
    · rw [bhE2EHndlDrvImpl_run_ki]
      dsimp only
      cases bhHndlDrvKiQueryOk P σ.toModelDriverBase kq
      · simp only [Bool.not_false, ↓reduceIte, map_eq_bind_pure_comp, Function.comp_def, pure_bind]
      · cases bhKiRefusedByInstMeta σ.instMeta kq <;>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, map_eq_bind_pure_comp,
            Function.comp_def, bind_assoc, pure_bind]
        rfl
  | .inr (.inl (.inr (.startDR sid))) =>
    have hStart :
      (bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT (.inr (.inl (.inr (.startDR sid))))).run (σ, logs) =
        bhE2ELocalStartSessionTracked T.init ki C K (some σ.b) (σ, logs) sid := by
      unfold bhE2EHndlDrvImplWithSessionTracked
      simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, stateT_run_liftM, StateT.run_set,
        bind_assoc, pure_bind, Prod.mk.eta, bind_pure]
    refine ⟨?_, ?_⟩
    · rw [bhHndlKindHandle_impl_run_startDR, hStart]
      unfold bhE2ELocalStartSessionTracked
      dsimp only
      rw [show bhE2EGuard { σ with st := bhKindDummySt S } sid = bhE2EGuard σ sid from rfl]
      cases bhE2EGuard σ sid with
      | none => simp only [simulateQ_pure, StateT.run_pure, map_eq_bind_pure_comp, Function.comp_def, pure_bind]
      | some val =>
        rcases val with ⟨_, _, ⟨u, j⟩⟩
        simp only [bind_assoc, simulateQ_bind, StateT.run_bind, keyIndFullImplWith,
          QueryImpl.simulateQ_add_query_right, map_eq_bind_pure_comp, Function.comp_def]
        refine bind_congr fun ⟨kr1, st1⟩ => ?_
        cases kr1 with
        | drKeyResp dk =>
          simp only [bind_assoc, pure_bind, simulateQ_bind, StateT.run_bind,
            QueryImpl.simulateQ_add_query_right, simulateQ_pure, StateT.run_pure]
          refine bind_congr fun p2 => ?_
          rw [show
            (QueryImpl.liftTarget (StateT (SignalPqxdh.KeyIndState S) ProbComp)
              (QueryImpl.ofLift unifSpec ProbComp) + ki) = keyIndFullImplWith S ki from rfl,
            simulateQ_keyIndFullImplWith_bhLiftP_run]
          simp only [bind_assoc, pure_bind]
          refine bind_congr fun ac => congrArg pure ?_
          have hFin :=
            bhE2EFinishStartSpk_with_st_c C K (some σ.b)
              { σ with st := p2.2 } (bhKindDummySt S) sid (.drKeyResp dk) p2.1 ac
          have hSt2 :=
            (bhE2EFinishStartSpk_st_b_eq_c C K (some σ.b) { σ with st := p2.2 } sid (.drKeyResp dk) p2.1 ac).1
          dsimp only at hFin hSt2 ⊢
          rw [hFin, hSt2]
          cases (bhE2EFinishStartSpk C K (some σ.b) { σ with st := p2.2 } sid (.drKeyResp dk) p2.1 ac).1 <;> rfl
        | _ => simp only [simulateQ_pure, StateT.run_pure, pure_bind]
    · rw [hStart]
      unfold bhE2ELocalStartSessionTracked
      dsimp only
      cases bhE2EGuard σ sid with
      | none => simp only [map_eq_bind_pure_comp, Function.comp_def, pure_bind]
      | some _ =>
        simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc]
        refine bind_congr fun ⟨kr1, _⟩ => ?_
        cases kr1 with
        | drKeyResp dk =>
          simp only [bind_assoc, pure_bind]
          refine bind_congr fun p2 => bind_congr fun ac => congrArg pure ?_
          exact Prod.ext rfl
            (Prod.ext
              (bhE2EFinishStartSpk_st_b_eq_c C K (some σ.b) { σ with st := p2.2 } sid (.drKeyResp dk) p2.1 ac).2 rfl)
        | _ => simp only [pure_bind]
  | .inr (.inr ⟨i, sq⟩) =>
    let f := fun d : BHModelInst S ℓ => oracleImplRSessionTracked T
      (sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) d.idA d.idB) ℓ d.spkCoins)
      (2 + 1) qep (configRefuseEarlyBobCorr decT encT)
    have hSm : (bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT (.inr (.inr ⟨i, sq⟩))).run (σ, logs) =
        (bhE2EStepLocalSmSessionTracked T C K qep decT encT (σ, logs) i sq >>=
          fun p => pure (bhUnpackSmResp sq p.1, p.2)) := by
      unfold bhE2EHndlDrvImplWithSessionTracked
      simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, stateT_run_liftM, StateT.run_set,
        bind_assoc, pure_bind]
    refine ⟨?_, ?_⟩
    · rw [hSm]
      dsimp [bhShallowImplOfHandle, bhHndlKindHandleWithSessionTracked, bhTargetQenc, bhTargetRdec]
      simp only [bind_assoc, pure_bind, simulateQ_bind, StateT.run_bind, simulateQ_keyIndFullImplWith_bhLiftP_run,
        simulateQ_pure, StateT.run_pure, bhE2EStepLocalSmSessionTracked_eq_tracked_comp]
      have hDummy := bhE2EStepLocalSmTracked_with_st T.init f (σ, logs) (bhKindDummySt S) i sq
      have hSelf := (bhE2EStepLocalSmTracked_with_st T.init f (σ, logs) σ.st i sq).symm
      dsimp only [f] at hDummy hSelf ⊢
      rw [hDummy, ← hSelf]
      simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    · rw [hSm, bhE2EStepLocalSmSessionTracked_eq_tracked_comp]
      conv_rhs => rw [← bhE2EStepLocalSmTracked_preserves_b T.init f (σ, logs) i sq]
      simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
      rfl

private theorem simulateQ_bhHndlKindRed_impl_run {α : Type}
    (oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) α) (σH : BHE2EDrvStateTracked τ S ℓ) :
    (simulateQ (keyIndFullImplWith S ki)
      ((simulateQ (bhShallowImplOfHandle bhTargetQenc bhTargetRdec
        (bhHndlKindHandleWithSessionTracked T P C K qep decT encT)) oa).run
        ({ σH.1 with st := bhKindDummySt S }, σH.2))).run σH.1.st =
    (fun p => ((p.1, ({ p.2.1 with st := bhKindDummySt S }, p.2.2)), p.2.1.st)) <$>
      ((simulateQ (bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT) oa).run σH) ∧
    (fun p => (p.1, ({ p.2.1 with b := σH.1.b }, p.2.2))) <$>
      ((simulateQ (bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT) oa).run σH) =
      ((simulateQ (bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT) oa).run σH) := by
  induction oa using OracleComp.inductionOn generalizing σH with
  | pure _ =>
    simp only [simulateQ_pure, StateT.run_pure, map_eq_bind_pure_comp, Function.comp_def, pure_bind]
    exact ⟨trivial, trivial⟩
  | query_bind q _ ih =>
    have ⟨hStep, hStepB⟩ := simulateQ_bhHndlKindRed_impl_step T P ki C K qep decT encT q σH
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map]
    refine ⟨?_, ?_⟩
    · rw [hStep]
      simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
      exact bind_congr fun ⟨r, σH'⟩ => by simpa only [map_eq_bind_pure_comp, Function.comp_def] using (ih r σH').1
    · conv_lhs => rw [← hStepB]
      conv_rhs => rw [← hStepB]
      simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
      exact bind_congr fun ⟨r, σH'⟩ =>
        by simpa only [map_eq_bind_pure_comp, Function.comp_def] using (ih r ({ σH'.1 with b := σH.1.b }, σH'.2)).2

private theorem evalDist_uniformBool_beq_hndl (b : Bool) :
    𝒟[($ᵗ Bool : ProbComp Bool) >>= fun z => pure (b == z)] = 𝒟[($ᵗ Bool : ProbComp Bool)] := by
  cases b
  · simpa using ProbComp.evalDist_bind_not_uniformBool (fun z => (pure z : ProbComp Bool))
  · simp

private theorem evalDist_bhHndlKindRed_branch (secb : Bool)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) :
    𝒟[do
      let (w, finalSt) ← (simulateQ (keyIndFullImplWith S ki)
        ((bhHndlKindRedWithSessionTracked T P C K qep decT encT).eval (fun _ => B) ())).run
        (SignalPqxdh.KeyIndState.empty S secb)
      if !allTestedSessionsFreshHndl P finalSt then let coin ← $ᵗ Bool; return coin else return (w == secb)] =
    𝒟[do let z ← bhE2EHndlExpWithKiSessionTracked T secb S P ki C K qep decT encT B; return (secb == z)] := by
  unfold bhE2EHndlExpWithKiSessionTracked
  dsimp only [BhShallowRed.eval, bhHndlKindRedWithSessionTracked]
  simp only [bind_assoc, pure_bind, simulateQ_bind, StateT.run_bind,
    simulateQ_keyIndFullImplWith_bhLiftP_run, simulateQ_pure, StateT.run_pure]
  refine evalDist_bind_congr ($ᵗ Bool) _ _ fun b => ?_
  let σH0 : BHE2EDrvStateTracked τ S ℓ := ({ b := b, st := SignalPqxdh.KeyIndState.empty S secb }, [])
  have ⟨hRun, hRunB⟩ := simulateQ_bhHndlKindRed_impl_run T P ki C K qep decT encT B σH0
  rw [show (({ b := b } : BHE2EDrvState S ℓ), ([] : List τ)) = ({ σH0.1 with st := bhKindDummySt S }, σH0.2) from rfl]
  change 𝒟[(simulateQ (keyIndFullImplWith S ki) ((simulateQ (bhShallowImplOfHandle bhTargetQenc bhTargetRdec
        (bhHndlKindHandleWithSessionTracked T P C K qep decT encT)) B).run
          ({ σH0.1 with st := bhKindDummySt S }, σH0.2))).run σH0.1.st >>=
      fun x => if !allTestedSessionsFreshHndl P x.2 then $ᵗ Bool >>=
        fun coin => pure coin else pure ((x.1.1 == x.1.2.1.b || bhE2EDrvWon x.1.2.1 x.1.2.1.b) == secb)] =
    𝒟[(simulateQ (bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT) B).run σH0 >>=
      fun x =>
        (if !allTestedSessionsFreshHndl P x.2.1.st then $ᵗ Bool else
          pure (x.1 == b || bhE2EDrvWon x.2.1 b)) >>= fun z => pure (secb == z)]
  rw [hRun, ← hRunB]
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  refine evalDist_bind_congr _ _ _ fun ⟨b', σH'⟩ => ?_
  dsimp only
  cases hClean : allTestedSessionsFreshHndl P σH'.1.st
  · simp only [Bool.not_false, ↓reduceIte, bind_pure]
    exact (evalDist_uniformBool_beq_hndl secb).symm
  · rw [show bhE2EDrvWon { σH'.1 with st := bhKindDummySt S, b := σH0.1.b } σH0.1.b = bhE2EDrvWon σH'.1 b from rfl,
        show bhE2EDrvWon { σH'.1 with b := σH0.1.b } b = bhE2EDrvWon σH'.1 b from rfl]
    simp [σH0, Bool.beq_comm]

/-- Hop 1: reduces `bhE2EHndlExpWithKiSessionTracked` at `secb = true` to `secb = false` via
`2 * KeyInd1KeyHndlAdvantage` on `bhHndlKindRedWithSessionTracked`. -/
theorem boolBias_bhE2EHndlExpWithKiSessionTracked_true_le
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) :
    𝒟[bhE2EHndlExpWithKiSessionTracked T true S P (pqxdhKeyIndImpl1KeyHndl S P)
        C K qep decT encT B].boolBias ≤
      2 * KeyInd1KeyHndlAdvantage S P
            ⟨(bhHndlKindRedWithSessionTracked T P C K qep decT encT).eval (fun _ => B) ()⟩ +
        𝒟[bhE2EHndlExpWithKiSessionTracked T false S P (pqxdhKeyIndImpl1KeyHndl S P)
          C K qep decT encT B].boolBias := by
  have hAdv :
    KeyInd1KeyHndlAdvantage S P ⟨(bhHndlKindRedWithSessionTracked T P C K qep decT encT).eval (fun _ => B) ()⟩ =
      𝒟[bhE2EHndlExpWithKiSessionTracked T true S P (pqxdhKeyIndImpl1KeyHndl S P) C K qep decT encT B].boolDist
        𝒟[bhE2EHndlExpWithKiSessionTracked T false S P (pqxdhKeyIndImpl1KeyHndl S P) C K qep decT encT B] := by
    have hExp : 𝒟[pqxdhKeyInd1KeyHndlExpForHandshake S P (pqxdhKeyIndImpl1KeyHndl S P)
            ⟨(bhHndlKindRedWithSessionTracked T P C K qep decT encT).eval (fun _ => B) ()⟩] =
        𝒟[do
            let secb ← $ᵗ Bool
            let z ←
              if secb then bhE2EHndlExpWithKiSessionTracked T true S P (pqxdhKeyIndImpl1KeyHndl S P) C K qep decT encT B
              else bhE2EHndlExpWithKiSessionTracked T false S P (pqxdhKeyIndImpl1KeyHndl S P) C K qep decT encT B
            return (secb == z)] := by
      unfold pqxdhKeyInd1KeyHndlExpForHandshake
      exact evalDist_bind_congr ($ᵗ Bool) _ _ fun secb =>
        by cases secb <;> exact evalDist_bhHndlKindRed_branch T P (pqxdhKeyIndImpl1KeyHndl S P) C K qep decT encT _ B
    show 𝒟[pqxdhKeyInd1KeyHndlExpForHandshake S P (pqxdhKeyIndImpl1KeyHndl S P) _].boolBias = _
    rw [hExp, evalDist_boolBias_bind_uniformBool]
  rw [hAdv, add_comm]
  exact CryptoGames.SM.Construction.boolBias_le_add_two_mul_boolDist _ _

/-! ### Query budget for `bhHndlKindRedWithSessionTracked` -/

private theorem isQueryBoundP_bhFwdU_gen {ι : Type} {G : OracleSpec ι}
    {P_tgt : (unifSpec + G).Domain → Prop} [DecidablePred P_tgt] (hInl : ∀ n, ¬ P_tgt (.inl n)) (n : ℕ) :
    (bhFwdU (G := G) n).IsQueryBoundP P_tgt 0 :=
  (isQueryBoundP_query_iff (spec := unifSpec + G) P_tgt (.inl n) 0).2 fun h => absurd h (hInl n)

private theorem isQueryBoundP_bhLiftP_gen {ι α : Type} {G : OracleSpec ι}
    {P_tgt : (unifSpec + G).Domain → Prop} [DecidablePred P_tgt] (hInl : ∀ n, ¬ P_tgt (.inl n)) (p : ProbComp α) :
    (bhLiftP (G := G) p).IsQueryBoundP P_tgt 0 := by
  unfold bhLiftP; induction p using OracleComp.inductionOn with
  | pure _ => simp [simulateQ_pure]
  | query_bind n _ ih =>
    rw [simulateQ_query_bind]
    exact (isQueryBoundP_bind (isQueryBoundP_bhFwdU_gen hInl n) fun u _ => ih u).mono (by omega)

private theorem isQueryBoundP_simulateQ_shallow_weighted
    {ι κ Q R St α : Type} {T_spec : OracleSpec ι} {G : OracleSpec κ}
    (qenc : G.Domain → Q) (rdec : (t : G.Domain) → R → G.Range t)
    (h : St → Q → OracleComp (unifSpec + T_spec) (R × St))
    {P_tgt : (unifSpec + T_spec).Domain → Prop} [DecidablePred P_tgt]
    (hInl : ∀ n, ¬ P_tgt (.inl n)) {p₁ p₂ : κ → Bool} {c₁ c₂ : ℕ}
    (hstep : ∀ t s, (h s (qenc t)).IsQueryBoundP P_tgt (c₁ * (if p₁ t then 1 else 0) + c₂ * (if p₂ t then 1 else 0))) :
    ∀ {oa : OracleComp (unifSpec + G) α} {n₁ n₂ : ℕ},
      oa.IsQueryBoundP (fun x => Sum.elim (fun _ => false) p₁ x = true) n₁ →
      oa.IsQueryBoundP (fun x => Sum.elim (fun _ => false) p₂ x = true) n₂ →
      ∀ s, ((simulateQ (bhShallowImplOfHandle qenc rdec h) oa).run s).IsQueryBoundP P_tgt (c₁ * n₁ + c₂ * n₂) := by
  intro oa; induction oa using OracleComp.inductionOn with
  | pure _ =>
    intro _ _ _ _ s
    simp [simulateQ_pure, StateT.run_pure]
  | query_bind q _ ih =>
    intro n₁ n₂ h1 h2 s; rw [isQueryBoundP_query_bind_iff] at h1 h2
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map]
    cases q with
    | inl n =>
      change (bhFwdU (G := T_spec) n >>=
        fun u => (simulateQ (bhShallowImplOfHandle qenc rdec h) _).run s).IsQueryBoundP _ _
      exact (isQueryBoundP_bind (isQueryBoundP_bhFwdU_gen hInl n) fun u _ =>
        ih u (by simpa using h1.2 u) (by simpa using h2.2 u) s).mono (by omega)
    | inr t =>
      change ((h s (qenc t) >>= fun p => pure (rdec t p.1, p.2)) >>=
        fun p => (simulateQ (bhShallowImplOfHandle qenc rdec h) _).run p.2).IsQueryBoundP _ _
      rw [bind_assoc]
      have hStepLe : ∀ (c n : ℕ) (b : Bool), (b = true → 0 < n) →
        c * (if b then 1 else 0) + c * (if b then n - 1 else n) ≤ c * n := fun c n b hp => by
        cases b
        · simp
        · have h0 := hp rfl
          simp only [ite_true]
          rw [← Nat.mul_add, show 1 + (n - 1) = n by omega]
      have h1_step := hStepLe c₁ n₁ (p₁ t) fun hp => h1.1.resolve_left (by simp [hp])
      have h2_step := hStepLe c₂ n₂ (p₂ t) fun hp => h2.1.resolve_left (by simp [hp])
      refine (isQueryBoundP_bind
        (m := c₁ * (if p₁ t then n₁ - 1 else n₁) + c₂ * (if p₂ t then n₂ - 1 else n₂)) (hstep t s) fun p _ =>
          ?_).mono (by omega)
      simp only [pure_bind]
      exact ih (rdec t p.1) (by cases hp1 : p₁ t <;> simpa [hp1] using h1.2 (rdec t p.1))
        (by cases hp2 : p₂ t <;> simpa [hp2] using h2.2 (rdec t p.1)) p.2

/-- The HNDL `KeyInd` reduction `bhHndlKindRedWithSessionTracked` respects
`keyIndReductionBudget S qStart b` whenever `B` satisfies `TargetAdvPerInstanceBounded B b qStart qs`. -/
theorem queryBounded_bhHndlKindRedWithSessionTracked
    (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (hB : TargetAdvPerInstanceBounded B b qStart qs) :
    SignalPqxdh.QueryBounded
      (⟨(bhHndlKindRedWithSessionTracked T P C K qep decT encT).eval (fun _ => B) ()⟩ :
        SignalPqxdh.KeyIndAdversary S)
      (keyIndReductionBudget S qStart b) := by
  rcases hB with ⟨hRo, hSend, hRecv, hTot, hOn, hStartN, hStartQ, _, _⟩
  have hStartMin :
    B.IsQueryBoundP (fun q => bhClassifyTarget (fun _ => false) (fun _ => true) (fun _ => false) q = true)
      (min qStart S.N_send_tot) := by
    by_cases hle : qStart ≤ S.N_send_tot
    · rwa [Nat.min_eq_left hle]
    · rwa [Nat.min_eq_right (Nat.le_of_not_le hle)]
  have hZero : B.IsQueryBoundP (fun x => Sum.elim (fun _ => false) (fun _ => false) x = true) 0 := by
    have hF : ∀ {α : Type} (oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) α),
      oa.IsQueryBoundP (fun _ => false = true) 0 := fun oa => by
      induction oa using OracleComp.inductionOn with
      | pure _ => exact isQueryBoundP_pure _ _ _
      | query_bind _ _ _ =>
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨Or.inl (by simp), fun _ => by simp⟩
    exact isQueryBoundP_congr_pred (fun q => by cases q <;> rfl) (hF B)
  have hEvalOf : ∀ (P_tgt : (unifSpec + SignalPqxdh.keyIndSpec S).Domain → Prop) [DecidablePred P_tgt]
      (hInl : ∀ n, ¬ P_tgt (.inl n)) (p₁ p₂ : (bhTargetGameSpec S ℓ (BitVec 512)).Domain → Bool) (c₁ c₂ n₁ n₂ : ℕ),
      B.IsQueryBoundP (fun x => Sum.elim (fun _ => false) p₁ x = true) n₁ →
      B.IsQueryBoundP (fun x => Sum.elim (fun _ => false) p₂ x = true) n₂ →
      (∀ kq, (if P_tgt (.inr kq) then 1 else 0) ≤
        c₁ * (if p₁ (.inl (.inl kq)) then 1 else 0) + c₂ * (if p₂ (.inl (.inl kq)) then 1 else 0)) →
      (∀ sid u j, (if P_tgt (.inr (.testSession sid)) then 1 else 0) +
        (if P_tgt (.inr (.revealSpkSk u j)) then 1 else 0) ≤
        c₁ * (if p₁ (.inl (.inr (.startDR sid))) then 1 else 0) +
          c₂ * (if p₂ (.inl (.inr (.startDR sid))) then 1 else 0)) →
      ((bhHndlKindRedWithSessionTracked T P C K qep decT encT).eval (fun _ => B) ()).IsQueryBoundP P_tgt
        (c₁ * n₁ + c₂ * n₂) := by
    intro P_tgt _ hInl p₁ p₂ c₁ c₂ n₁ n₂ h1 h2 hKi hSt
    have hq : ∀ kq : SignalPqxdh.KeyIndQuery S,
        (liftM ((unifSpec + SignalPqxdh.keyIndSpec S).query (.inr kq)) :
          OracleComp (unifSpec + SignalPqxdh.keyIndSpec S) _).IsQueryBoundP
          P_tgt (if P_tgt (.inr kq) then 1 else 0) :=
            fun kq => by rw [isQueryBoundP_query_iff]; by_cases hp : P_tgt (.inr kq) <;> simp [hp]
    have hstep : ∀ t s, (bhHndlKindHandleWithSessionTracked T P C K qep decT encT s (bhTargetQenc t)).IsQueryBoundP
        P_tgt (c₁ * (if p₁ t then 1 else 0) + c₂ * (if p₂ t then 1 else 0)) := fun t s => by
      rcases t with ((kq | ⟨⟨sid⟩⟩) | ⟨i, sq⟩) <;> dsimp only [bhHndlKindHandleWithSessionTracked, bhTargetQenc]
      · by_cases hok : (!bhHndlDrvKiQueryOk P s.1.toModelDriverBase kq) = true
        · simp only [hok, ↓reduceIte]
          exact isQueryBoundP_pure P_tgt _ _
        · by_cases href : bhKiRefusedByInstMeta s.1.instMeta kq = true
          · simp only [hok, href, Bool.false_eq_true, ↓reduceIte]
            exact isQueryBoundP_pure P_tgt _ _
          · simp only [hok, href, Bool.false_eq_true, ↓reduceIte]
            have := hKi kq
            exact (isQueryBoundP_bind (hq kq) fun _ _ => isQueryBoundP_pure P_tgt _ 0).mono (by omega)
      · cases bhE2EGuard s.1 sid with
        | none => exact isQueryBoundP_pure P_tgt _ _
        | some val =>
          rcases val with ⟨_, _, ⟨u, j⟩⟩
          refine (isQueryBoundP_bind (hq (.testSession sid))
            (m := (if P_tgt (.inr (.revealSpkSk u j)) then 1 else 0) + (0 + 0)) fun kr1 _ => ?_).mono
            (by have := hSt sid u j; omega)
          cases kr1 with
          | drKeyResp _ =>
            exact isQueryBoundP_bind (hq (.revealSpkSk u j)) fun _ _ =>
              isQueryBoundP_bind (isQueryBoundP_bhLiftP_gen (P_tgt := P_tgt) hInl _) fun _ _ =>
                isQueryBoundP_pure P_tgt _ 0
          | _ => exact isQueryBoundP_pure P_tgt _ _
      · exact (isQueryBoundP_bind (isQueryBoundP_bhLiftP_gen (P_tgt := P_tgt) hInl _) fun _ _ =>
          isQueryBoundP_pure P_tgt _ 0).mono (by omega)
    dsimp only [BhShallowRed.eval, bhHndlKindRedWithSessionTracked]
    exact (isQueryBoundP_bind (n := 0) (m := c₁ * n₁ + c₂ * n₂)
      ((isQueryBoundP_bind (n := 0) (m := 0) (isQueryBoundP_bhLiftP_gen hInl _) fun _ _ =>
        isQueryBoundP_pure P_tgt _ 0).mono (by omega))
      fun ⟨_, drvH⟩ _ =>
        (isQueryBoundP_bind (m := 0)
          (isQueryBoundP_simulateQ_shallow_weighted bhTargetQenc bhTargetRdec _ hInl hstep h1 h2 drvH)
        fun _ _ => isQueryBoundP_pure P_tgt _ 0).mono (by omega)).mono (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [keyIndReductionBudget] using hEvalOf SignalPqxdh.isKeyIndRoQuery (fun _ h => h)
      (bhClassifyTargetOnly (fun kq => kq matches .roQuery _) (fun _ => false) (fun _ => false))
        (fun _ => false) 1 0 b.q_ro 0
      (isQueryBoundP_congr_pred (fun q => by cases q <;> rfl) hRo) hZero
      (fun kq =>
        by cases kq <;> simp [SignalPqxdh.isKeyIndRoQuery, bhClassifyTargetOnly])
            (fun _ _ _ => by simp [SignalPqxdh.isKeyIndRoQuery])
  · simpa using hEvalOf SignalPqxdh.isKeyIndSendQuery (fun _ h => h)
      (bhClassifyTargetOnly (fun kq => kq matches .initiateOPK .. || kq matches .initiateNoOPK ..)
        (fun _ => false) (fun _ => false)) (fun _ => false) 1 0 S.N_send_tot 0
      (isQueryBoundP_congr_pred (fun q => by cases q <;> rfl) hSend) hZero
      (fun kq =>
        by cases kq <;> simp [SignalPqxdh.isKeyIndSendQuery, bhClassifyTargetOnly])
            (fun _ _ _ => by simp [SignalPqxdh.isKeyIndSendQuery])
  · simpa using hEvalOf SignalPqxdh.isKeyIndRecvQuery (fun _ h => h)
      (bhClassifyTargetOnly (fun kq => kq matches .acceptOPK .. || kq matches .acceptNoOPK ..)
        (fun _ => false) (fun _ => false)) (fun _ => false) 1 0 S.N_recv_tot 0
      (isQueryBoundP_congr_pred (fun q => by cases q <;> rfl) hRecv) hZero
      (fun kq =>
        by cases kq <;> simp [SignalPqxdh.isKeyIndRecvQuery, bhClassifyTargetOnly])
            (fun _ _ _ => by simp [SignalPqxdh.isKeyIndRecvQuery])
  · simpa [keyIndReductionBudget] using hEvalOf (fun q => SignalPqxdh.isGameQuery q = true)
      (fun _ h => by simp [SignalPqxdh.isGameQuery] at h)
      (bhClassifyTargetOnly (fun _ => true) (fun _ => false) (fun _ => false))
      (bhClassifyTargetOnly (fun _ => false) (fun _ => true) (fun _ => false)) 1 2 b.q_total (min qStart S.N_send_tot)
      (isQueryBoundP_congr_pred
        (fun q => by cases q <;> rfl) hTot) (isQueryBoundP_congr_pred (fun q => by cases q <;> rfl) hStartMin)
      (fun _ =>
        by simp [SignalPqxdh.isGameQuery, bhClassifyTargetOnly])
            (fun _ _ _ => by simp [SignalPqxdh.isGameQuery, bhClassifyTargetOnly])
  · simpa [keyIndReductionBudget] using hEvalOf SignalPqxdh.isKeyIndOnlineQuery (fun _ h => h)
      (bhClassifyTargetOnly (fun kq => !(kq matches .roQuery _)) (fun _ => false) (fun _ => false))
      (bhClassifyTargetOnly (fun _ => false) (fun _ => true) (fun _ => false)) 1 2 b.q_on (min qStart S.N_send_tot)
      (isQueryBoundP_congr_pred
        (fun q => by cases q <;> rfl) hOn) (isQueryBoundP_congr_pred (fun q => by cases q <;> rfl) hStartMin)
      (fun kq =>
        by cases kq <;> simp [SignalPqxdh.isKeyIndOnlineQuery, bhClassifyTargetOnly])
            (fun _ _ _ => by simp [SignalPqxdh.isKeyIndOnlineQuery, bhClassifyTargetOnly])

end Hop1

/-! ## 2. Hop 2: HNDL Prefix Endpoints, Factorization, Stage-2 Commutation & Telescope -/

section Hop2

variable {τ : Type} {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
variable (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
variable (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
variable (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
variable (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)

private def bhHndlModeExpWithSessionTracked (b : Bool)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) : ProbComp Bool := do
  let res ←
    (simulateQ (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT (bhMkKeyBitConst b))
      B).run ({}, [])
  bhHndlComposedPostObsSessionTracked P res

private theorem bhHndlPrefixExactFullExp_true_eq (k : ℕ)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) :
    bhHndlPrefixExactFullExpWithSessionTracked T S ki P C K qep decT encT k true B =
      bhHndlPrefixHybExpWithSessionTracked T S ki P C K qep decT encT (k + 1) B := by
  unfold bhHndlPrefixExactFullExpWithSessionTracked bhHndlPrefixHybExpWithSessionTracked
  rw [bhMkPrefixExact_true_eq_bhMkPrefixHyb_succ]

private theorem bhHndlPrefixExactFullExp_false_eq (k : ℕ)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) :
    bhHndlPrefixExactFullExpWithSessionTracked T S ki P C K qep decT encT k false B =
      bhHndlPrefixHybExpWithSessionTracked T S ki P C K qep decT encT k B := by
  unfold bhHndlPrefixExactFullExpWithSessionTracked bhHndlPrefixHybExpWithSessionTracked
  rw [bhMkPrefixExact_false_eq_bhMkPrefixHyb]

private theorem bhHndlDrvImplPrefix_run_eq_gen (mkP : BHDrvPrefixKeyBitGen)
    (q : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain)
    (σH : BHE2EDrvState S ℓ × List τ) :
    (bhHndlE2EDrvImplPrefixWithSessionTracked T ki P C K qep decT encT mkP q).run σH =
      (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT
        (mkP σH.1.insts.length) q).run σH := rfl

private theorem bhE2EMirror_fields {σ : BHE2EDrvState S ℓ}
    (kq : SignalPqxdh.KeyIndQuery S) (kr : SignalPqxdh.KeyIndResponse) :
    (bhE2EMirror σ kq kr).insts = σ.insts ∧ (bhE2EMirror σ kq kr).paused = σ.paused := by
  cases kq <;> cases kr <;> exact ⟨rfl, rfl⟩

private theorem bhHndlDrvImplGen_with_bp (mkKeyBit : ModelDriverKeyBitGen)
    (q : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain)
    (σH : BHE2EDrvState S ℓ × List τ) (b' paused' : Bool) :
    (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT mkKeyBit q).run
        ({ σH.1 with b := b', paused := paused' }, σH.2) =
      (fun (r, σH') => (r, ({ σH'.1 with b := b', paused := paused' }, σH'.2))) <$>
        (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT mkKeyBit q).run σH := by
  rcases q with n | ((kq | ⟨⟨sid⟩⟩) | ⟨i, sq⟩)
  · simp only [bhHndlE2EDrvImplGenWithSessionTracked, stateT_run_liftM, map_eq_bind_pure_comp,
      Function.comp_def, bind_assoc, pure_bind]
  · dsimp only [bhHndlE2EDrvImplGenWithSessionTracked]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    rw [show ({ σH.1 with b := b', paused := paused' } : BHE2EDrvState S ℓ).toModelDriverBase =
      σH.1.toModelDriverBase from rfl,
        show ({ σH.1 with b := b', paused := paused' } : BHE2EDrvState S ℓ).instMeta = σH.1.instMeta from rfl]
    split_ifs
    · simp [StateT.run_pure]
    · simp [StateT.run_pure]
    · simp only [stateT_run_liftM, StateT.run_bind, StateT.run_set, StateT.run_pure, bind_assoc,
        pure_bind, map_eq_bind_pure_comp, Function.comp_def]
      exact bind_congr fun ⟨kr, st'⟩ =>
        by rw [show bhE2EMirror { σH.1 with b := b', paused := paused', st := st' } kq kr =
            { bhE2EMirror
              { σH.1 with st := st' } kq kr with b := b', paused := paused' } by cases kq <;> cases kr <;> rfl]
  · dsimp only [bhHndlE2EDrvImplGenWithSessionTracked]
    simp only [StateT.run_bind, StateT.run_get, stateT_run_liftM, StateT.run_set, StateT.run_pure,
      bind_assoc, pure_bind, Prod.mk.eta, bind_pure]
    unfold bhE2ELocalStartGenWithSessionTracked
    rw [show bhE2EGuard { σH.1 with b := b', paused := paused' } sid = bhE2EGuard σH.1 sid from rfl]
    cases bhE2EGuard σH.1 sid with
    | none => simp
    | some _ =>
      simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc]
      refine bind_congr fun ⟨kr1, _⟩ => ?_
      cases kr1 with
      | drKeyResp dk =>
        simp only [bind_assoc, pure_bind]
        refine bind_congr fun ⟨kr2, st2⟩ => bind_congr fun kb => ?_
        rw [show bhFinishStartSpkGen C K
          { σH.1 with b := b', paused := paused', st := st2 } sid (.drKeyResp dk) kr2 kb =
            let p := bhFinishStartSpkGen C K
              { σH.1 with st := st2 } sid (.drKeyResp dk) kr2 kb; (p.1, { p.2 with b := b', paused := paused' }) by
          unfold bhFinishStartSpkGen
          rw [show bhE2EGuard { σH.1 with b := b', paused := paused', st := st2 } sid = bhE2EGuard σH.1 sid from rfl,
              show bhE2EGuard { σH.1 with st := st2 } sid = bhE2EGuard σH.1 sid from rfl]
          cases bhE2EGuard σH.1 sid with
          | none => rfl
          | some _ => cases kr2 <;> try rfl
                      dsimp only; split_ifs <;> rfl]
      | _ => simp only [pure_bind]
  · dsimp only [bhHndlE2EDrvImplGenWithSessionTracked]
    simp only [StateT.run_bind, StateT.run_get, stateT_run_liftM, StateT.run_set, StateT.run_pure,
      bind_assoc, pure_bind, map_eq_bind_pure_comp, Function.comp_def]
    have hSm :
      bhE2EStepLocalSmSessionTracked T C K qep decT encT ({ σH.1 with b := b', paused := paused' }, σH.2) i sq =
        (fun p =>
          (p.1, ({ p.2.1 with b := b', paused := paused' },
            p.2.2))) <$> bhE2EStepLocalSmSessionTracked T C K qep decT encT σH i sq := by
      rw [bhE2EStepLocalSmSessionTracked_eq_filter, bhE2EStepLocalSmSessionTracked_eq_filter]
      dsimp only
      rw [show bhE2EDrvInstClean { σH.1 with b := b', paused := paused' } i = bhE2EDrvInstClean σH.1 i from rfl]
      split_ifs
      · simp
      cases σH.1.insts[i]? with | none => simp | some d =>
      cases σH.1.instMeta[i]? with | none => simp | some im =>
      dsimp only; rw [show bhE2EInstIkACorr { σH.1 with b := b', paused := paused' } d =
        bhE2EInstIkACorr σH.1 d from rfl]
      split_ifs
      · simp
      cases d.gs with | none => simp | some gs =>
      cases bhFilterSmQuery d im sq with | none => simp | some _ => simp only [map_eq_bind_pure_comp,
                                                          Function.comp_def, bind_assoc, pure_bind]
    rw [hSm]
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]

private theorem simulateQ_bhHndlDrvImplGen_with_bp {α : Type} (mkKeyBit : ModelDriverKeyBitGen)
    (oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) α)
    (σH : BHE2EDrvState S ℓ × List τ) (b' paused' : Bool) :
    (simulateQ (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT mkKeyBit) oa).run
        ({ σH.1 with b := b', paused := paused' }, σH.2) =
      (fun (r, σH') => (r, ({ σH'.1 with b := b', paused := paused' }, σH'.2))) <$>
        (simulateQ (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT mkKeyBit) oa).run σH := by
  induction oa using OracleComp.inductionOn generalizing σH with
  | pure _ => rfl
  | query_bind q _ ih =>
    rw [run_simulateQ_query_bind, run_simulateQ_query_bind, bhHndlDrvImplGen_with_bp]
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    exact bind_congr fun ⟨r, σH'⟩ => by simpa only [map_eq_bind_pure_comp, Function.comp_def] using ih r σH'

private theorem bhHndlDrvImplGen_with_b (mkKeyBit : ModelDriverKeyBitGen)
    (q : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain) (σH : BHE2EDrvState S ℓ × List τ) (b' : Bool) :
    (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT mkKeyBit q).run ({ σH.1 with b := b' }, σH.2) =
      (fun (r, σH') =>
        (r, ({ σH'.1 with b := b' }, σH'.2))) <$>
          (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT mkKeyBit q).run σH := by
  have h1 := bhHndlDrvImplGen_with_bp T ki P C K qep decT encT mkKeyBit q σH b' σH.1.paused
  have h2 := bhHndlDrvImplGen_with_bp T ki P C K qep decT encT mkKeyBit q σH σH.1.b σH.1.paused
  rcases σH with ⟨σ, _⟩; cases σ; dsimp only at h1 h2 ⊢; rw [h1]; conv_rhs => rw [h2]; simp only [Functor.map_map]

private theorem simulateQ_bhHndlDrvImplGen_with_b {α : Type} (mkKeyBit : ModelDriverKeyBitGen)
    (oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) α) (σH : BHE2EDrvState S ℓ × List τ) (b' : Bool) :
    (simulateQ (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT mkKeyBit) oa).run
      ({ σH.1 with b := b' }, σH.2) =
      (fun (r, σH') =>
        (r, ({ σH'.1 with b := b' }, σH'.2))) <$>
          (simulateQ (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT mkKeyBit) oa).run σH := by
  have h1 := simulateQ_bhHndlDrvImplGen_with_bp T ki P C K qep decT encT mkKeyBit oa σH b' σH.1.paused
  have h2 := simulateQ_bhHndlDrvImplGen_with_bp T ki P C K qep decT encT mkKeyBit oa σH σH.1.b σH.1.paused
  rcases σH with ⟨σ, _⟩; cases σ; dsimp only at h1 h2 ⊢; rw [h1]; conv_rhs => rw [h2]; simp only [Functor.map_map]

private theorem simulateQ_bhHndlDrvImplGen_with_paused {α : Type} (mkKeyBit : ModelDriverKeyBitGen)
    (oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) α) (σH : BHE2EDrvState S ℓ × List τ)
      (paused' : Bool) :
    (simulateQ (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT mkKeyBit) oa).run
      ({ σH.1 with paused := paused' }, σH.2) =
      (fun (r, σH') =>
        (r, ({ σH'.1 with paused := paused' }, σH'.2))) <$>
          (simulateQ (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT mkKeyBit) oa).run σH := by
  have h1 := simulateQ_bhHndlDrvImplGen_with_bp T ki P C K qep decT encT mkKeyBit oa σH σH.1.b paused'
  have h2 := simulateQ_bhHndlDrvImplGen_with_bp T ki P C K qep decT encT mkKeyBit oa σH σH.1.b σH.1.paused
  rcases σH with ⟨σ, _⟩; cases σ; dsimp only at h1 h2 ⊢; rw [h1]; conv_rhs => rw [h2]; simp only [Functor.map_map]

private theorem bhHndlDrvImplGen_step_length (mkKeyBit : ModelDriverKeyBitGen)
    (q : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain) (σH : BHE2EDrvState S ℓ × List τ)
    {p : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Range q × (BHE2EDrvState S ℓ × List τ)}
    (hp : p ∈ support ((bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT mkKeyBit q).run σH)) :
    (bhClassifyTarget (fun _ => false) (fun _ => true) (fun _ => false) q = false → p.2.1.insts.length =
      σH.1.insts.length) ∧
    σH.1.insts.length ≤ p.2.1.insts.length ∧ p.2.1.insts.length ≤ σH.1.insts.length + 1 := by
  rcases q with n | ((kq | ⟨⟨sid⟩⟩) | ⟨i, sq⟩)
  · simp only [bhHndlE2EDrvImplGenWithSessionTracked, stateT_run_liftM, support_bind, support_pure,
      Set.mem_iUnion, Set.mem_singleton_iff] at hp
    rcases hp with ⟨_, _, rfl⟩; exact ⟨fun _ => rfl, le_rfl, Nat.le_succ _⟩
  · dsimp only [bhHndlE2EDrvImplGenWithSessionTracked] at hp
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
    split_ifs at hp <;> try
      (simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp; subst hp; exact
        ⟨fun _ => rfl, le_rfl, Nat.le_succ _⟩)
    simp only [stateT_run_liftM, StateT.run_bind, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind,
      support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hp
    rcases hp with ⟨⟨kr, st'⟩, _, rfl⟩; rw [(bhE2EMirror_fields kq kr).1]; exact ⟨fun _ => rfl, le_rfl, Nat.le_succ _⟩
  · dsimp only [bhHndlE2EDrvImplGenWithSessionTracked] at hp
    simp only [StateT.run_bind, StateT.run_get, stateT_run_liftM, StateT.run_set, StateT.run_pure,
      bind_assoc, pure_bind, Prod.mk.eta, bind_pure] at hp
    unfold bhE2ELocalStartGenWithSessionTracked at hp
    cases hG : bhE2EGuard σH.1 sid with
    | none =>
      simp only [hG, support_pure, Set.mem_singleton_iff] at hp
      subst hp
      exact ⟨fun _ => rfl, le_rfl, Nat.le_succ _⟩
    | some _ =>
      simp only [hG, support_bind, Set.mem_iUnion] at hp; rcases hp with ⟨⟨kr1, _⟩, _, hp⟩
      refine ⟨fun h => by simp [bhClassifyTarget, bhClassifyTargetOnly] at h, ?_⟩
      cases kr1 with
      | drKeyResp dk =>
        simp only [support_bind, support_pure, Set.mem_iUnion,
          Set.mem_singleton_iff] at hp; rcases hp with ⟨⟨kr2, st2⟩, _, _, _, rfl⟩
        unfold bhFinishStartSpkGen
        rw [show bhE2EGuard { σH.1 with st := st2 } sid = bhE2EGuard σH.1 sid from rfl, hG]
        cases kr2 <;> try exact ⟨le_rfl, Nat.le_succ _⟩
        dsimp only
        split_ifs <;> simp
      | _ =>
        simp only [support_pure, Set.mem_singleton_iff] at hp
        subst hp
        exact ⟨le_rfl, Nat.le_succ _⟩
  · dsimp only [bhHndlE2EDrvImplGenWithSessionTracked] at hp
    simp only [StateT.run_bind, StateT.run_get, stateT_run_liftM, StateT.run_set, StateT.run_pure,
      bind_assoc, pure_bind, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hp
    rcases hp with ⟨⟨_, _⟩, hsm, rfl⟩
    have hLen := (bhE2EStepLocalSmSessionTracked_insts_length_eq T C K qep decT encT σH i sq hsm).1
    dsimp only at hLen ⊢
    exact ⟨fun _ => hLen, by omega, by omega⟩

private theorem simulateQ_bhHndlDrvImpl_eq_gen_const {α : Type} (b : Bool)
    (oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) α) (σH : BHE2EDrvState S ℓ × List τ) :
    (simulateQ (bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT) oa).run ({ σH.1 with b := b }, σH.2) =
      (fun (r, σH') => (r, ({ σH'.1 with b := b }, σH'.2))) <$>
        (simulateQ (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT (bhMkKeyBitConst b)) oa).run σH := by
  have hStep : ∀ q σH0,
    (bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT q).run ({ σH0.1 with b := b }, σH0.2) =
      (fun (r, σH') => (r, ({ σH'.1 with b := b }, σH'.2))) <$>
        (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT (bhMkKeyBitConst b) q).run σH0 :=
          fun q σH0 => by
    rw [← bhHndlDrvImplGen_with_b T ki P C K qep decT encT (bhMkKeyBitConst b) q σH0 b]
    rcases q with _ | ((_ | ⟨⟨_⟩⟩) | ⟨_, _⟩)
    · rfl
    · rfl
    · unfold bhE2EHndlDrvImplWithSessionTracked bhHndlE2EDrvImplGenWithSessionTracked
      simp only [StateT.run_bind, StateT.run_get, stateT_run_liftM, StateT.run_set, StateT.run_pure,
        bind_assoc, pure_bind, bhE2ELocalStartGenWithSessionTracked_const_eq]
    · rfl
  induction oa using OracleComp.inductionOn generalizing σH with
  | pure _ => rfl
  | query_bind q _ ih =>
    rw [run_simulateQ_query_bind, run_simulateQ_query_bind, hStep q σH]
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    exact bind_congr fun ⟨r, σH'⟩ => by simpa only [map_eq_bind_pure_comp, Function.comp_def] using ih r σH'

private theorem bhE2EStepLocalSmSessionTracked_support_cases (σH : BHE2EDrvState S ℓ × List τ) (i : ℕ)
    (sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    {res} (hsm : res ∈ support (bhE2EStepLocalSmSessionTracked T C K qep decT encT σH i sq)) :
    res.2.1.insts = σH.1.insts ∨
    ∃ (d : BHModelInst S ℓ) (im : CryptoVerification.E2E.ModelDriverInstanceMeta S)
      (gs gs' : GameState (GhostState Bytes) (Plain ℓ) Bytes)
      (q' : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
      (r' : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Range q') (tr0 tr' : τ),
      σH.1.insts[i]? = some d ∧ d.gs = some gs ∧ bhFilterSmQuery d im sq = some q' ∧
      ((r', gs'), tr') ∈ support (((oracleImplRSessionTracked T
        (sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) d.idA d.idB) ℓ d.spkCoins)
        (2 + 1) qep (configRefuseEarlyBobCorr decT encT) q').run gs).run tr0) ∧
      res.2.1.insts = σH.1.insts.set i { d with gs := some gs' } := by
  rw [bhE2EStepLocalSmSessionTracked_eq_filter] at hsm
  dsimp only at hsm
  split_ifs at hsm
  · simp only [support_pure, Set.mem_singleton_iff] at hsm
    subst hsm
    exact Or.inl rfl
  cases hi : σH.1.insts[i]? with
  | none =>
    simp only [hi, support_pure, Set.mem_singleton_iff] at hsm
    subst hsm
    exact Or.inl rfl
  | some d =>
    cases him : σH.1.instMeta[i]? with
    | none =>
      simp only [hi, him, support_pure, Set.mem_singleton_iff] at hsm
      subst hsm
      exact Or.inl rfl
    | some im =>
      simp only [hi, him] at hsm
      split_ifs at hsm
      · simp only [support_pure, Set.mem_singleton_iff] at hsm
        subst hsm
        exact Or.inl rfl
      cases hd : d.gs with
      | none =>
        simp only [hd, support_pure, Set.mem_singleton_iff] at hsm
        subst hsm
        exact Or.inl rfl
      | some gs =>
        simp only [hd] at hsm
        cases hf : bhFilterSmQuery d im sq with
        | none =>
          simp only [hf, support_pure, Set.mem_singleton_iff] at hsm
          subst hsm
          exact Or.inl rfl
        | some q' =>
          simp only [hf, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hsm
          rcases hsm with ⟨⟨⟨r', gs'⟩, tr'⟩, hor, rfl⟩; exact Or.inr
                       ⟨d, im, gs, gs', q', r', _, tr', rfl, hd, hf, hor, rfl⟩

private theorem simulateQ_bhHndlDrvImplGen_const_preserves_allInstsBit {α : Type} (b : Bool)
    (oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) α)
    (σH : BHE2EDrvState S ℓ × List τ) (hBit : BHAllInstsBit b σH.1) {p}
    (hp : p ∈ support
      ((simulateQ (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT (bhMkKeyBitConst b)) oa).run σH)) :
    BHAllInstsBit b p.2.1 := by
  have hStep : ∀ q σH0, BHAllInstsBit b σH0.1 →
    ∀ r ∈ support
      ((bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT (bhMkKeyBitConst b) q).run σH0),
        BHAllInstsBit b r.2.1 := fun q σH0 h0 r hr => by
    rcases q with _ | ((kq | ⟨⟨sid⟩⟩) | ⟨i, sq⟩)
    · simp only [bhHndlE2EDrvImplGenWithSessionTracked, stateT_run_liftM, support_bind, support_pure,
        Set.mem_iUnion, Set.mem_singleton_iff] at hr; rcases hr with ⟨_, _, rfl⟩; exact h0
    · dsimp only [bhHndlE2EDrvImplGenWithSessionTracked] at hr
      simp only [StateT.run_bind, StateT.run_get, pure_bind] at hr
      split_ifs at hr <;> try
        (simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr; subst hr; exact h0)
      simp only [stateT_run_liftM, StateT.run_bind, StateT.run_set, StateT.run_pure, bind_assoc,
        pure_bind, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hr
      rcases hr with ⟨⟨kr, _⟩, _, rfl⟩; intro d hd gs hgs; rw [(bhE2EMirror_fields kq kr).1] at hd; exact h0 d hd gs hgs
    · dsimp only [bhHndlE2EDrvImplGenWithSessionTracked] at hr
      simp only [StateT.run_bind, StateT.run_get, stateT_run_liftM, StateT.run_set, StateT.run_pure,
        bind_assoc, pure_bind, Prod.mk.eta, bind_pure, bhE2ELocalStartGenWithSessionTracked_const_eq] at hr
      unfold bhE2ELocalStartSessionTracked at hr
      cases hG : bhE2EGuard σH0.1 sid with
      | none =>
        simp only [hG, support_pure, Set.mem_singleton_iff] at hr
        subst hr
        exact h0
      | some _ =>
        simp only [hG, support_bind, Set.mem_iUnion] at hr; rcases hr with ⟨⟨kr1, _⟩, _, hr⟩
        cases kr1 with
        | drKeyResp _ =>
          simp only [support_bind, support_pure, Set.mem_iUnion,
            Set.mem_singleton_iff] at hr; rcases hr with ⟨⟨kr2, st2⟩, _, _, _, rfl⟩
          unfold bhE2EFinishStartSpk
          rw [show bhE2EGuard { σH0.1 with st := st2 } sid = bhE2EGuard σH0.1 sid from rfl, hG]
          cases kr2 <;> try exact h0
          dsimp only
          split_ifs
          · intro d hd gs hgs; rcases List.mem_append.mp hd with hd | hd
            · exact h0 d hd gs hgs
            · rw [List.mem_singleton.mp hd] at hgs; injection hgs with hEq; rw [← hEq]; rfl
          · exact h0
        | _ =>
          simp only [support_pure, Set.mem_singleton_iff] at hr
          subst hr
          exact h0
    · dsimp only [bhHndlE2EDrvImplGenWithSessionTracked] at hr
      simp only [StateT.run_bind, StateT.run_get, stateT_run_liftM, StateT.run_set, StateT.run_pure,
        bind_assoc, pure_bind, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hr
      rcases hr with ⟨⟨_, _⟩, hsm, rfl⟩
      rcases bhE2EStepLocalSmSessionTracked_support_cases T C K qep decT encT σH0 i sq hsm
        with hEq | ⟨d, _, gs, gs', q', _, _, _, hi, hd, _, hor, hEq⟩
      · intro d' hd' gs'' hgs''
        exact h0 d' (hEq ▸ hd') gs'' hgs''
      · intro d' hd' gs'' hgs''; rcases List.mem_or_eq_of_mem_set (hEq ▸ hd') with hd'_old | rfl
        · exact h0 d' hd'_old gs'' hgs''
        · injection hgs'' with hgs_eq; rw [← hgs_eq]
          exact (oracleImplRSessionTracked_preserves_b T _ _ _ _ q' gs _ hor).trans
            (h0 d (List.mem_of_getElem? hi) gs hd)
  induction oa using OracleComp.inductionOn generalizing σH with
  | pure _ =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
    subst hp
    exact hBit
  | query_bind q _ ih =>
    rw [run_simulateQ_query_bind,
      mem_support_bind_iff] at hp; rcases hp with ⟨⟨r, σH'⟩, h1, h2⟩; exact ih r σH' (hStep q σH hBit (r, σH') h1) h2

private theorem simulateQ_bhHndlDrvImplPrefix_hyb_eq_const_true {α : Type}
    (qStart n : ℕ) (oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) α) (σH : BHE2EDrvState S ℓ × List τ)
    (hQ : oa.IsQueryBoundP (fun q => bhClassifyTarget (fun _ => false) (fun _ => true) (fun _ => false) q = true) n)
    (hlen : σH.1.insts.length + n ≤ qStart) :
    (simulateQ (bhHndlE2EDrvImplPrefixWithSessionTracked T ki P C K qep decT encT (bhMkPrefixHyb qStart)) oa).run σH =
      (simulateQ
        (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT (bhMkKeyBitConst true)) oa).run σH := by
  induction oa using OracleComp.inductionOn generalizing n σH with
  | pure _ => rfl
  | query_bind q _ ih =>
    rw [isQueryBoundP_query_bind_iff] at hQ; rw [run_simulateQ_query_bind, run_simulateQ_query_bind,
      bhHndlDrvImplPrefix_run_eq_gen]
    by_cases hCtl : bhClassifyTarget (fun _ => false) (fun _ => true) (fun _ => false) q = true
    · have hn : 0 < n := hQ.1.resolve_left (by simp [hCtl])
      rw [show bhMkPrefixHyb qStart σH.1.insts.length =
        bhMkKeyBitConst true by funext _ _; simp [bhMkPrefixHyb, bhMkKeyBitConst,
                                            show σH.1.insts.length < qStart by omega]]
      refine prob_bind_congr_of_support _ _ _ fun ⟨r, σH'⟩ hp => ?_
      have hStep := (bhHndlDrvImplGen_step_length T ki P C K qep decT encT (bhMkKeyBitConst true) q σH hp).2.2
      exact ih r (n - 1) σH' (by simpa [hCtl] using hQ.2 r) (by dsimp only at hStep; omega)
    · have hCtlF := Bool.eq_false_iff.mpr hCtl
      rw [show
        (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT
          (bhMkPrefixHyb qStart σH.1.insts.length) q).run σH =
          (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT (bhMkKeyBitConst true) q).run σH by
        rcases q with _ | ((_ | ⟨⟨_⟩⟩) | ⟨_, _⟩) <;> first | rfl
                                                           | simp [bhClassifyTarget, bhClassifyTargetOnly] at hCtlF]
      refine prob_bind_congr_of_support _ _ _ fun ⟨r, σH'⟩ hp => ?_
      have hLenEq := (bhHndlDrvImplGen_step_length T ki P C K qep decT encT (bhMkKeyBitConst true) q σH hp).1 hCtlF
      exact ih r n σH' (by simpa [hCtl] using hQ.2 r) (by dsimp only at hLenEq; omega)

private theorem boolBias_bhE2EHndlExp_false_eq_boolDist_prefixHyb_endpoints (qStart : ℕ)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (hStart :
      B.IsQueryBoundP (fun q => bhClassifyTarget (fun _ => false) (fun _ => true) (fun _ => false) q = true) qStart) :
    𝒟[bhE2EHndlExpWithKiSessionTracked T false S P ki C K qep decT encT B].boolBias =
      𝒟[bhHndlPrefixHybExpWithSessionTracked T S ki P C K qep decT encT qStart B].boolDist
        𝒟[bhHndlPrefixHybExpWithSessionTracked T S ki P C K qep decT encT 0 B] := by
  have hBranch : ∀ b : Bool,
      𝒟[do let (b', σH) ← (simulateQ (bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT) B).run
                          ({ b := b, st := SignalPqxdh.KeyIndState.empty S false }, [])
           if !allTestedSessionsFreshHndl P σH.1.st then $ᵗ Bool else return (b' == b || bhE2EDrvWon σH.1 b)] =
      𝒟[do let g ← bhHndlModeExpWithSessionTracked T ki P C K qep decT encT b B; return (b == g)] := fun b => by
    have hRun := simulateQ_bhHndlDrvImpl_eq_gen_const T ki P C K qep decT encT b B ({}, [])
    rw [show (({ b := b, st := SignalPqxdh.KeyIndState.empty S false } : BHE2EDrvState S ℓ), ([] : List τ)) =
      ({ ({} : BHE2EDrvState S ℓ) with b := b }, ([] : List τ)) from rfl,
      hRun]
    unfold bhHndlModeExpWithSessionTracked bhHndlComposedPostObsSessionTracked bhHndlComposedPostObs
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    refine evalDist_bind_congr_of_support _ _ _ fun ⟨b', σ, tracks⟩ hp => ?_
    have hnot : bhE2EDrvWon σ (!b) = false :=
      bhE2EDrvWon_not_of_allInstsBit
        (simulateQ_bhHndlDrvImplGen_const_preserves_allInstsBit T ki P C K qep decT encT b B ({}, [])
          (bhAllInstsBit_empty b) hp)
    simp only [show ∀ z, bhE2EDrvWon { σ with b := b } z = bhE2EDrvWon σ z from fun _ => rfl]
    cases allTestedSessionsFreshHndl P σ.st
    · simp only [Bool.not_false, ↓reduceIte]
      exact (evalDist_uniformBool_beq_hndl b).symm
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind]
      congr 1
      cases b <;> cases b' <;> cases h1 : bhE2EDrvWon σ true <;> cases h2 : bhE2EDrvWon σ false <;> simp_all
  have hExp : 𝒟[bhE2EHndlExpWithKiSessionTracked T false S P ki C K qep decT encT B] =
      𝒟[do
          let b ← ($ᵗ Bool : ProbComp Bool)
          let g ←
            if b then bhHndlModeExpWithSessionTracked T ki P C K qep decT encT true B
            else bhHndlModeExpWithSessionTracked T ki P C K qep decT encT false B
          return (b == g)] := by
    unfold bhE2EHndlExpWithKiSessionTracked
    exact evalDist_bind_congr ($ᵗ Bool) _ _ fun b =>
      by cases b <;> exact hBranch _
  have h0 : bhHndlPrefixHybExpWithSessionTracked T S ki P C K qep decT encT 0 B =
    bhHndlModeExpWithSessionTracked T ki P C K qep decT encT false B := by
    unfold bhHndlPrefixHybExpWithSessionTracked bhHndlModeExpWithSessionTracked
    rw [show bhHndlE2EDrvImplPrefixWithSessionTracked T ki P C K qep decT encT (bhMkPrefixHyb 0) =
      bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT (bhMkKeyBitConst false) by
      apply QueryImpl.ext; intro q; ext σH; rw [bhHndlDrvImplPrefix_run_eq_gen,
        show bhMkPrefixHyb 0 σH.1.insts.length =
          bhMkKeyBitConst false by funext _ _; simp [bhMkPrefixHyb, bhMkKeyBitConst]]]
  have hQ : bhHndlPrefixHybExpWithSessionTracked T S ki P C K qep decT encT qStart B =
    bhHndlModeExpWithSessionTracked T ki P C K qep decT encT true B := by
    unfold bhHndlPrefixHybExpWithSessionTracked bhHndlModeExpWithSessionTracked
    rw [simulateQ_bhHndlDrvImplPrefix_hyb_eq_const_true T ki P C K qep decT encT qStart qStart B
      ({}, []) hStart (by simp)]
  rw [hExp, evalDist_boolBias_bind_uniformBool, h0, hQ]

/-! ### Stage-1 factorization and support invariant -/

private def bhHndlPrefixPlugCont (k : ℕ) (b_k : Bool)
    (o : BHPrefixCtx × Mid (bhTargetGameSpec S ℓ (BitVec 512)) Bool (Option ℕ)
      (BHE2EDrvState S ℓ × List τ) BHPrefixCtx) :
    ProbComp (Bool × (BHE2EDrvState S ℓ × List τ)) :=
  match o.2 with
  | .done b' σH' => pure (b', σH')
  | .paused t _ p σH_p cont => do
    let k_fresh ← ($ᵗ SampledSessionKey : ProbComp SampledSessionKey)
    let sch :=
      sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) o.1.idA o.1.idB) ℓ o.1.spkCoins
    (simulateQ (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT (bhMkKeyBitConst false))
      (cont (bhTargetRdec t (.inl (.inr p))))).run
        (bhPlugExtSessionTracked k (initState sch.sendPart k_fresh b_k) (T.init k_fresh) σH_p)

private def bhHndlPrefixExtPairExp (k : ℕ) (b_k : Bool)
    (o : BHPrefixCtx × Mid (bhTargetGameSpec S ℓ (BitVec 512)) Bool (Option ℕ)
      (BHE2EDrvState S ℓ × List τ) BHPrefixCtx) :
    ProbComp (Bool × Bool) := do
  let x ← bhHndlPrefixPlugCont T ki P C K qep decT encT k b_k o
  let y ← bhHndlComposedPostObsSessionTracked P x
  return (match o.2 with | .done _ _ => false | .paused _ _ _ _ _ => true, y)

private def bhHndlPrefixExtExp (k : ℕ) (b_k : Bool)
    (o : BHPrefixCtx × Mid (bhTargetGameSpec S ℓ (BitVec 512)) Bool (Option ℕ)
      (BHE2EDrvState S ℓ × List τ) BHPrefixCtx) : ProbComp Bool :=
  Prod.snd <$> bhHndlPrefixExtPairExp T ki P C K qep decT encT k b_k o

private theorem bhHndlDrvImplGen_const_true_step_props
    (q : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain) (σH : BHE2EDrvState S ℓ × List τ)
    (hAll : BHAllInstsSome σH.1) (hLen : σH.2.length = σH.1.insts.length) {p}
    (hp : p ∈ support
      ((bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT (bhMkKeyBitConst true) q).run σH)) :
    BHAllInstsSome p.2.1 ∧ p.2.1.paused = σH.1.paused ∧ p.2.2.length = p.2.1.insts.length := by
  rcases q with _ | ((kq | ⟨⟨sid⟩⟩) | ⟨i, sq⟩)
  · simp only [bhHndlE2EDrvImplGenWithSessionTracked, stateT_run_liftM, support_bind, support_pure,
      Set.mem_iUnion, Set.mem_singleton_iff] at hp; rcases hp with ⟨_, _, rfl⟩; exact ⟨hAll, rfl, hLen⟩
  · dsimp only [bhHndlE2EDrvImplGenWithSessionTracked] at hp
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
    split_ifs at hp <;> try
      (simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp; subst hp; exact ⟨hAll, rfl, hLen⟩)
    simp only [stateT_run_liftM, StateT.run_bind, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind,
      support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hp
    rcases hp with ⟨⟨kr, st'⟩, _, rfl⟩; have hmf := bhE2EMirror_fields (σ := { σH.1 with st := st' }) kq kr
    exact ⟨fun d hd => hAll d (hmf.1 ▸ hd), hmf.2, by rw [hmf.1]; exact hLen⟩
  · dsimp only [bhHndlE2EDrvImplGenWithSessionTracked] at hp
    simp only [StateT.run_bind, StateT.run_get, stateT_run_liftM, StateT.run_set, StateT.run_pure,
      bind_assoc, pure_bind, Prod.mk.eta, bind_pure, bhE2ELocalStartGenWithSessionTracked_const_eq] at hp
    exact bhE2ELocalStartSessionTracked_preserves_allInstsSome T.init ki C K true σH hAll hLen sid hp
  · dsimp only [bhHndlE2EDrvImplGenWithSessionTracked] at hp
    simp only [StateT.run_bind, StateT.run_get, stateT_run_liftM, StateT.run_set, StateT.run_pure,
      bind_assoc, pure_bind, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hp
    rcases hp with ⟨⟨_, _⟩, hsm, rfl⟩
    obtain ⟨hA', hP'⟩ := bhE2EStepLocalSmSessionTracked_preserves_allInstsSome T C K qep decT encT σH hAll i sq hsm
    obtain ⟨hI', hT'⟩ := bhE2EStepLocalSmSessionTracked_insts_length_eq T C K qep decT encT σH i sq hsm
    dsimp only at hA' hP' hI' hT' ⊢
    exact ⟨hA', hP', by omega⟩

private theorem simulateQ_bhHndlDrvImplPrefix_mkPrefixLazy_of_gt {α : Type} (k : ℕ) (b_k : Bool)
    (oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) α) (σH : BHE2EDrvState S ℓ × List τ)
      (hgt : k < σH.1.insts.length) :
    (simulateQ (bhHndlE2EDrvImplPrefixWithSessionTracked T ki P C K qep decT encT (bhMkPrefixLazy k b_k)) oa).run σH =
      (simulateQ
        (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT (bhMkKeyBitConst false)) oa).run σH := by
  induction oa using OracleComp.inductionOn generalizing σH with
  | pure _ => rfl
  | query_bind q _ ih =>
    rw [run_simulateQ_query_bind, run_simulateQ_query_bind, bhHndlDrvImplPrefix_run_eq_gen,
        show bhMkPrefixLazy k b_k σH.1.insts.length = bhMkKeyBitConst false by
          funext kr1 kr2
          unfold bhMkPrefixLazy bhMkKeyBitConst
          cases kr1 <;> cases kr2 <;> simp [Nat.not_lt.mpr (Nat.le_of_lt hgt), Nat.ne_of_gt hgt, map_eq_bind_pure_comp]]
    refine prob_bind_congr_of_support _ _ _ fun ⟨r, σH'⟩ hp => ?_
    have hle := (bhHndlDrvImplGen_step_length T ki P C K qep decT encT (bhMkKeyBitConst false) q σH hp).2.1
    exact ih r σH' (by dsimp only at hle; omega)

private theorem bhFinishStartSpkGen_of_not_succ_h (σ : BHE2EDrvState S ℓ) (sid : SignalPqxdh.SessionId S)
    (kr1 kr2 : SignalPqxdh.KeyIndResponse) (kb : SampledSessionKey × Bool)
    (hNot : ¬ ∃ (dk : SignalPqxdh.DRKey) (spkSk : SignalPqxdh.Bytes), kr1 = .drKeyResp dk ∧ kr2 = .spkSkResp spkSk ∧
      (dk.rootKey.length == 32 && dk.chainKey.length == 32 && dk.pqrKey.length == 32 && spkSk.length == 32) = true) :
    bhFinishStartSpkGen C K σ sid kr1 kr2 kb = (none, σ) := by
  unfold bhFinishStartSpkGen
  cases bhE2EGuard σ sid with
  | none => rfl
  | some _ =>
    cases kr1 <;> cases kr2 <;> try rfl
    rename_i dk spkSk
    simp [Bool.eq_false_iff.mpr fun h => hNot ⟨dk, spkSk, rfl, rfl, h⟩]

private theorem bhE2EFinishStartSpk_of_not_succ_h (bMode? : Option Bool) (σ : BHE2EDrvState S ℓ)
    (sid : SignalPqxdh.SessionId S)
    (kr1 kr2 : SignalPqxdh.KeyIndResponse) (ac : BitVec 256)
    (hNot : ¬ ∃ (dk : SignalPqxdh.DRKey) (spkSk : SignalPqxdh.Bytes), kr1 = .drKeyResp dk ∧ kr2 = .spkSkResp spkSk ∧
      (dk.rootKey.length == 32 && dk.chainKey.length == 32 && dk.pqrKey.length == 32 && spkSk.length == 32) = true) :
    bhE2EFinishStartSpk C K bMode? σ sid kr1 kr2 ac = (none, σ) := by
  unfold bhE2EFinishStartSpk
  cases bhE2EGuard σ sid with
  | none => rfl
  | some _ =>
    cases kr1 <;> cases kr2 <;> try rfl
    rename_i dk spkSk
    simp [Bool.eq_false_iff.mpr fun h => hNot ⟨dk, spkSk, rfl, rfl, h⟩]

private theorem bhMkPrefixLazy_bind_of_not_succ_h {α : Type} (k : ℕ) (b_k : Bool)
    (kr1 kr2 : SignalPqxdh.KeyIndResponse) (f : ProbComp α)
    (hNot : ¬ ∃ (dk : SignalPqxdh.DRKey) (spkSk : SignalPqxdh.Bytes), kr1 = .drKeyResp dk ∧ kr2 = .spkSkResp spkSk ∧
      (dk.rootKey.length == 32 && dk.chainKey.length == 32 && dk.pqrKey.length == 32 && spkSk.length == 32) = true) :
    (bhMkPrefixLazy k b_k k kr1 kr2 >>= fun _ => f) = (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun _ => f) := by
  unfold bhMkPrefixLazy
  simp only [beq_self_eq_true, Bool.and_true, bind_assoc]
  refine bind_congr fun _ => ?_
  split
  · rename_i dk spkSk
    simp [Bool.eq_false_iff.mpr fun h => hNot ⟨dk, spkSk, rfl, rfl, h⟩]
  · simp
  · simp

private theorem bhHndlPrefixRedWithSessionTracked_run1_query_inr_succ (k : ℕ) (b : Bool)
    (t : (bhTargetGameSpec S ℓ (BitVec 512)).Domain)
    (mx : (bhTargetGameSpec S ℓ (BitVec 512)).Range t → OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (f : ℕ) (σH : BHE2EDrvState S ℓ × List τ) :
    (bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).run1 b
        (liftM (OracleSpec.query (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) (Sum.inr t)) >>=
          mx) (f + 1) σH =
      (bhHndlPrefixHandlePreWithSessionTracked T P ki C K qep decT encT k σH (bhTargetQenc t) >>=
        fun res => match res with
        | .inl (r, σH') =>
          (bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).run1 b (mx (bhTargetRdec t r)) f σH'
        | .inr (c, p, σH') => pure (.paused t c p σH' mx)) := by
  rw [BhShallowTwoStageRed.run1_query_inr_succ]
  exact bind_congr fun res =>
    by rcases res with ⟨_, _⟩ | ⟨_, _, _⟩ <;> rfl

set_option maxHeartbeats 1200000 in
private theorem simulateQ_bhHndlDrvImplPrefix_mkPrefixLazy_eq_run1_bind
    (k : ℕ) (b_k : Bool) (oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    {qB fuel : ℕ} (hQ : oa.IsQueryBoundP (isGameQuery (G := bhTargetGameSpec S ℓ (BitVec 512))) qB)
    (hfuel : qB ≤ fuel) (σH : BHE2EDrvState S ℓ × List τ) (hAll : BHAllInstsSome σH.1)
    (hle : σH.1.insts.length ≤ k) (hpaused : σH.1.paused = false) (hTrackLen : σH.2.length = σH.1.insts.length) :
    (simulateQ (bhHndlE2EDrvImplPrefixWithSessionTracked T ki P C K qep decT encT (bhMkPrefixLazy k b_k)) oa).run σH =
      ((fun (a, σH') => (a, ({ σH'.1 with paused := false }, σH'.2))) <$>
        (stageOneAsProbComp ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).run1 false oa fuel σH) >>=
          fun m => bhHndlPrefixPlugCont T ki P C K qep decT encT k b_k
            (match m with | .done _ _ => bhDefaultPrefixCtx | .paused _ c _ _ _ => c, m))) := by
  induction oa using OracleComp.inductionOn generalizing qB fuel σH with
  | pure x =>
    have hσH : ({ σH.1 with paused := false }, σH.2) = σH := by rcases σH with ⟨σ, _⟩; cases σ; simp_all
    simp [bhStage1ToProb_pure, bhHndlPrefixPlugCont, hσH]
  | query_bind q mx ih =>
    rw [isQueryBoundP_query_bind_iff] at hQ
    cases q with
    | inl n =>
      rw [run_simulateQ_query_bind, BhShallowTwoStageRed.run1_query_inl, bhStage1ToProb_bind, bhStage1ToProb_bhFwdU]
      simp only [bhHndlDrvImplPrefix_run_eq_gen, map_eq_bind_pure_comp, Function.comp_def, bind_assoc]
      change ((query (spec := unifSpec) n : ProbComp (Fin (n + 1))) >>= fun u =>
          (simulateQ
            (bhHndlE2EDrvImplPrefixWithSessionTracked T ki P C K qep decT encT (bhMkPrefixLazy k b_k))
              (mx u)).run σH) = _
      exact bind_congr fun u => by simpa only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc,
                                    pure_bind] using ih u (hQ.2 u) hfuel σH hAll hle hpaused hTrackLen
    | inr t =>
      have hpos : 0 < qB := hQ.1.resolve_left (by simp [isGameQuery])
      obtain ⟨m, rfl⟩ : ∃ m, qB = m + 1 := ⟨qB - 1, by omega⟩
      have hqm : ∀ v, (mx v).IsQueryBoundP (isGameQuery (G := bhTargetGameSpec S ℓ (BitVec 512))) m :=
        fun v => by simpa [isGameQuery] using hQ.2 v
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      have hle_f : m ≤ f := by omega
      rw [run_simulateQ_query_bind, bhHndlDrvImplPrefix_run_eq_gen]
      rcases t with (kq | ⟨⟨sid⟩⟩) | ⟨i, sq⟩
      · have hRun1 : stageOneAsProbComp ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).run1
            false (liftM
              (OracleSpec.query (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512))
                (Sum.inr (.inl (.inl kq)))) >>= mx) (f + 1) σH) =
            ((bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT (bhMkKeyBitConst true)
              (.inr (.inl (.inl kq)))).run σH >>= fun ⟨r, σH'⟩ =>
              stageOneAsProbComp
                ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).run1 false (mx r) f σH')) := by
          rw [bhHndlPrefixRedWithSessionTracked_run1_query_inr_succ]
          simp only [bhHndlPrefixHandlePreWithSessionTracked, bhTargetQenc, bhTargetRdec,
            bhHndlShallowStepPreNonCtlSessionTracked,
            bhStage1ToProb_bind, bhStage1ToProb_bhLiftP, bind_assoc, pure_bind]
          dsimp only [bhHndlE2EDrvImplGenWithSessionTracked]
          simp only [StateT.run_bind, StateT.run_get, pure_bind]
          split_ifs
          · simp only [StateT.run_pure, pure_bind]
          · simp only [StateT.run_pure, pure_bind]
          · simp only [stateT_run_liftM, StateT.run_bind, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
        rw [show
          (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT
            (bhMkPrefixLazy k b_k σH.1.insts.length) (.inr (.inl (.inl kq)))).run σH =
          (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT (bhMkKeyBitConst true)
            (.inr (.inl (.inl kq)))).run σH from rfl, hRun1]
        simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc]
        refine prob_bind_congr_of_support _ _ _ fun ⟨r, σH'⟩ hp => ?_
        obtain ⟨hAll', hpaused', hTrackLen'⟩ :=
          bhHndlDrvImplGen_const_true_step_props T ki P C K qep decT encT (.inr (.inl (.inl kq))) σH hAll hTrackLen hp
        have hlen' :=
          (bhHndlDrvImplGen_step_length T ki P C K qep decT encT (bhMkKeyBitConst true)
            (.inr (.inl (.inl kq))) σH hp).1 rfl
        simpa only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] using
          ih r (hqm r) hle_f σH' hAll' (by dsimp only at hlen'; omega) (hpaused'.trans hpaused) hTrackLen'
      · have hRun1 : stageOneAsProbComp ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).run1
            false (liftM
              (OracleSpec.query (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512))
                (Sum.inr (.inl (.inr (.startDR sid))))) >>= mx) (f + 1) σH) =
            (bhE2ELocalStartSessionTracked T.init ki C K (some true) σH sid >>= fun ⟨idx?, (σ', tracks')⟩ =>
              if k < σ'.insts.length then
                let ctx : BHPrefixCtx :=
                  match σ'.insts[k]? with
                    | some d => { idA := d.idA, idB := d.idB, spkCoins := d.spkCoins }
                      | none => { idA := bhIdKeyOf [], idB := bhIdKeyOf [], spkCoins := 0 }
                pure (.paused (.inl (.inr (.startDR sid))) ctx idx?
                  ({ σ' with insts := σ'.insts.mapIdx (fun i d => if i = k then { d with gs := none } else d), paused := true }, tracks') mx)
              else stageOneAsProbComp
                ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).run1 false (mx idx?) f
                  (σ', tracks'))) := by
          rw [bhHndlPrefixRedWithSessionTracked_run1_query_inr_succ]
          simp only [bhHndlPrefixHandlePreWithSessionTracked, bhTargetQenc, bhTargetRdec,
            bhShallowStepPreCtlSessionTracked, bhStage1ToProb_bind, bhStage1ToProb_bhLiftP, bind_assoc]
          refine bind_congr fun ⟨idx?, σ', tracks'⟩ => ?_
          split_ifs <;> simp [bhStage1ToProb_pure]
          cases σ'.insts[k]? <;> rfl
        rw [hRun1]
        by_cases hlt : σH.1.insts.length < k
        · have hmk : bhMkPrefixLazy k b_k σH.1.insts.length = bhMkKeyBitConst true := by
            funext kr1 kr2
            cases kr1 <;> cases kr2 <;> simp [bhMkPrefixLazy, bhMkKeyBitConst, hlt, Nat.ne_of_lt hlt,
              map_eq_bind_pure_comp]
          have hLHS_step :
            (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT
              (bhMkPrefixLazy k b_k σH.1.insts.length) (.inr (.inl (.inr (.startDR sid))))).run σH =
              bhE2ELocalStartSessionTracked T.init ki C K (some true) σH sid := by
            rw [hmk]
            dsimp only [bhHndlE2EDrvImplGenWithSessionTracked]
            simp only [StateT.run_bind, StateT.run_get, stateT_run_liftM, StateT.run_set,
              StateT.run_pure, bind_assoc, pure_bind, Prod.mk.eta, bind_pure,
              bhE2ELocalStartGenWithSessionTracked_const_eq]
          rw [hLHS_step]
          simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc]
          refine prob_bind_congr_of_support _ _ _ fun ⟨idx?, σ', tracks'⟩ hp => ?_
          have hp' :
            (idx?, σ',
              tracks') ∈ support
                ((bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT (bhMkKeyBitConst true)
                  (.inr (.inl (.inr (.startDR sid))))).run σH) := by
            dsimp only [bhHndlE2EDrvImplGenWithSessionTracked]
            simpa [StateT.run_bind, StateT.run_get, stateT_run_liftM, StateT.run_set, StateT.run_pure,
              bind_assoc, pure_bind, Prod.mk.eta, bind_pure,
              bhE2ELocalStartGenWithSessionTracked_const_eq] using hp
          obtain ⟨hAll', hpaused', hTrackLen'⟩ :=
            bhHndlDrvImplGen_const_true_step_props T ki P C K qep decT encT
              (.inr (.inl (.inr (.startDR sid)))) σH hAll hTrackLen hp'
          have hlen_le :=
            (bhHndlDrvImplGen_step_length T ki P C K qep decT encT (bhMkKeyBitConst true)
              (.inr (.inl (.inr (.startDR sid)))) σH hp').2.2
          dsimp only at hAll' hpaused' hTrackLen' hlen_le ⊢
          simp only [show ¬(k < σ'.insts.length) by omega, ↓reduceIte]
          simpa only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] using
            ih idx? (hqm idx?) hle_f (σ', tracks') hAll' (by dsimp only; omega) (hpaused'.trans hpaused) hTrackLen'
        · rcases σH with ⟨σ, tracks⟩; dsimp only at hAll hle hpaused hTrackLen hlt ⊢
          have hlen_eq : σ.insts.length = k := by omega
          subst hlen_eq
          dsimp only [bhHndlE2EDrvImplGenWithSessionTracked]
          simp only [StateT.run_bind, StateT.run_get, stateT_run_liftM, StateT.run_set, StateT.run_pure,
            bind_assoc, pure_bind, Prod.mk.eta, bind_pure]
          unfold bhE2ELocalStartGenWithSessionTracked bhE2ELocalStartSessionTracked
          dsimp only
          cases hG : bhE2EGuard σ sid with
          | none =>
            simp only [pure_bind, lt_irrefl, ↓reduceIte]
            exact ih none (hqm none) hle_f (σ, tracks) hAll le_rfl hpaused hTrackLen
          | some val =>
            rcases val with ⟨hdr, bnd, ⟨u, j⟩⟩
            simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc]
            refine bind_congr fun ⟨kr1, st1⟩ => ?_
            cases kr1 with
            | drKeyResp dk =>
              simp only [bind_assoc, pure_bind]; refine bind_congr fun ⟨kr2, st2⟩ => ?_; dsimp only
              by_cases hSucc : ∃ (dk' : SignalPqxdh.DRKey) (spkSk : SignalPqxdh.Bytes),
                  SignalPqxdh.KeyIndResponse.drKeyResp dk = .drKeyResp dk' ∧ kr2 = .spkSkResp spkSk ∧
                  (dk'.rootKey.length == 32 && dk'.chainKey.length == 32 && dk'.pqrKey.length == 32 &&
                    spkSk.length == 32) = true
              · rcases hSucc with ⟨dk', spkSk, hdk_eq, rfl, hLen⟩; cases hdk_eq
                rw [show bhMkPrefixLazy σ.insts.length b_k σ.insts.length (.drKeyResp dk) (.spkSkResp spkSk) =
                    (do let _ ← ($ᵗ BitVec 256 : ProbComp
                                (BitVec 256));
                                  let k_fresh ← ($ᵗ SampledSessionKey : ProbComp SampledSessionKey);
                                                return (k_fresh, b_k)) by
                  unfold bhMkPrefixLazy; simp [hLen]]
                simp only [bind_assoc, pure_bind]
                refine bind_congr fun ac => ?_
                let σ_true :=
                  (bhE2EFinishStartSpk C K (some true) { σ with st := st2 } sid (.drKeyResp dk) (.spkSkResp spkSk) ac).2
                have hG2 : bhE2EGuard { σ with st := st2 } sid = bhE2EGuard σ sid := rfl
                have hFinishTrue : bhE2EFinishStartSpk C K (some true)
                  { σ with st := st2 } sid (.drKeyResp dk) (.spkSkResp spkSk) ac = (some σ.insts.length, σ_true) :=
                  Prod.ext (by unfold bhE2EFinishStartSpk; rw [hG2, hG]; simp [hLen]) rfl
                have hLenTrue : σ.insts.length < σ_true.insts.length := by
                  dsimp only [σ_true, bhE2EFinishStartSpk]
                  rw [hG2, hG]
                  simp [hLen]
                have hGetK : σ_true.insts[σ.insts.length]? =
                    some { sid := sid, hdr := hdr, idA := bhIdKeyOf hdr.ikAPk, idB :=
                      bhIdKeyOf bnd.ikB, spkCoins := bhBytesWord spkSk,
                           gs := some
                             (initState
                               (sessionSchemeFixedSpk
                                 (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) (bhIdKeyOf hdr.ikAPk)
                                   (bhIdKeyOf bnd.ikB)) ℓ (bhBytesWord spkSk)).sendPart (bhKeySOf dk ac) true) } := by
                  dsimp only [σ_true, bhE2EFinishStartSpk]
                  rw [hG2, hG]
                  simp only [hLen, ↓reduceIte]
                  rw [List.getElem?_append_right (le_refl _), Nat.sub_self]
                  rfl
                simp only [hFinishTrue, hLenTrue, ↓reduceIte, hGetK, pure_bind]
                unfold bhHndlPrefixPlugCont
                dsimp only [bhTargetRdec]
                simp only [bind_assoc]
                refine bind_congr fun k_fresh => ?_
                let σ_lazy :=
                  (bhFinishStartSpkGen C K { σ with st := st2 } sid (.drKeyResp dk) (.spkSkResp spkSk) (k_fresh, b_k)).2
                have hIdxLazy :
                  (bhFinishStartSpkGen C K
                    { σ with st := st2 } sid (.drKeyResp dk) (.spkSkResp spkSk) (k_fresh, b_k)).1 =
                      some σ.insts.length := by
                  unfold bhFinishStartSpkGen
                  rw [hG2, hG]
                  simp [hLen]
                have hLenLazy : σ.insts.length < σ_lazy.insts.length := by
                  dsimp only [σ_lazy, bhFinishStartSpkGen]
                  rw [hG2, hG]
                  simp [hLen]
                have hLazyPaused : σ_lazy.paused = false := by
                  dsimp only [σ_lazy, bhFinishStartSpkGen]
                  rw [hG2, hG]
                  simp [hLen, hpaused]
                have hPlugTracked : bhPlugExtSessionTracked σ.insts.length
                      (initState
                        (sessionSchemeFixedSpk
                          (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) (bhIdKeyOf hdr.ikAPk)
                            (bhIdKeyOf bnd.ikB)) ℓ (bhBytesWord spkSk)).sendPart k_fresh b_k)
                      (T.init k_fresh)
                        ({ σ_true with insts := σ_true.insts.mapIdx (fun i d => if i = σ.insts.length then { d with gs := none } else d), paused := true }, tracks ++ [T.init (bhKeySOf dk ac)]) =
                    ({ σ_lazy with paused := true }, tracks ++ [T.init k_fresh]) := by
                  unfold bhPlugExtSessionTracked
                  exact Prod.ext
                    (bhPlugExt_mapIdx_bhFinishStartSpkGen_eq C K σ hAll st2 sid hG dk spkSk hLen ac k_fresh b_k)
                      (by simp [hTrackLen])
                simp only [hIdxLazy, Option.isSome_some, ↓reduceIte]
                rw [simulateQ_bhHndlDrvImplPrefix_mkPrefixLazy_of_gt T ki P C K qep decT encT σ.insts.length b_k
                  (mx (some σ.insts.length)) (σ_lazy, tracks ++ [T.init k_fresh]) hLenLazy,
                    hPlugTracked,
                      simulateQ_bhHndlDrvImplGen_with_paused T ki P C K qep decT encT (bhMkKeyBitConst false)
                        (mx (some σ.insts.length)) (σ_lazy, tracks ++ [T.init k_fresh]) true]
                have hPres :=
                  simulateQ_bhHndlDrvImplGen_with_paused T ki P C K qep decT encT (bhMkKeyBitConst false)
                    (mx (some σ.insts.length)) (σ_lazy, tracks ++ [T.init k_fresh]) false
                dsimp only at hPres
                rw [show ({ σ_lazy with paused := false } : BHE2EDrvState S ℓ) = σ_lazy by rw [← hLazyPaused]] at hPres
                simpa only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] using hPres
              · simp only [bhFinishStartSpkGen_of_not_succ_h C K { σ with st := st2 } sid (.drKeyResp dk) kr2 _ hSucc,
                  bhE2EFinishStartSpk_of_not_succ_h C K (some true)
                    { σ with st := st2 } sid (.drKeyResp dk) kr2 _ hSucc,
                  bhMkPrefixLazy_bind_of_not_succ_h σ.insts.length b_k (.drKeyResp dk) kr2 _ hSucc,
                    Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
                refine bind_congr fun _ => ?_
                simp only [show ¬(σ.insts.length <
                  ({ σ with st := st2 } : BHE2EDrvState S ℓ).insts.length) from Nat.lt_irrefl _,
                  ↓reduceIte]
                simpa only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] using ih none
                  (hqm none) hle_f ({ σ with st := st2 }, tracks) hAll le_rfl hpaused hTrackLen
            | _ =>
              simp only [pure_bind,
                show ¬(σ.insts.length < ({ σ with st := st1 } : BHE2EDrvState S ℓ).insts.length) from Nat.lt_irrefl _,
                ↓reduceIte]
              simpa only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] using ih none
                (hqm none) hle_f ({ σ with st := st1 }, tracks) hAll le_rfl hpaused hTrackLen
      · have hRun1 : stageOneAsProbComp ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).run1
            false (liftM
              (OracleSpec.query (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512))
                (Sum.inr (.inr ⟨i, sq⟩))) >>= mx) (f + 1) σH) =
            (bhE2EStepLocalSmSessionTracked T C K qep decT encT σH i sq >>= fun ⟨sr, σH'⟩ =>
              stageOneAsProbComp
                ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).run1 false
                  (mx (bhUnpackSmResp sq sr)) f σH')) := by
          rw [bhHndlPrefixRedWithSessionTracked_run1_query_inr_succ]
          simp only [bhHndlPrefixHandlePreWithSessionTracked, bhTargetQenc, bhTargetRdec,
            bhHndlShallowStepPreNonCtlSessionTracked, bhStage1ToProb_bind, bhStage1ToProb_bhLiftP,
            bind_assoc, pure_bind]
        have hLHS_step :
          (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT
            (bhMkPrefixLazy k b_k σH.1.insts.length) (.inr (.inr ⟨i, sq⟩))).run σH =
            (bhE2EStepLocalSmSessionTracked T C K qep decT encT σH i sq >>=
              fun ⟨sr, σH'⟩ => pure (bhUnpackSmResp sq sr, σH')) := by
          dsimp only [bhHndlE2EDrvImplGenWithSessionTracked]
          simp [StateT.run_bind, StateT.run_get, StateT.run_set, pure_bind]
        rw [hLHS_step, hRun1]
        simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
        refine prob_bind_congr_of_support _ _ _ fun ⟨sr, σH'⟩ hsm => ?_
        obtain ⟨hAll', hpaused'⟩ :=
          bhE2EStepLocalSmSessionTracked_preserves_allInstsSome T C K qep decT encT σH hAll i sq hsm
        obtain ⟨hInstsLen, hTrLen⟩ := bhE2EStepLocalSmSessionTracked_insts_length_eq T C K qep decT encT σH i sq hsm
        simpa only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] using
          ih (bhUnpackSmResp sq sr) (hqm _) hle_f σH' hAll'
            (by dsimp only at hInstsLen; omega) (hpaused'.trans hpaused) (by dsimp only at hInstsLen hTrLen; omega)

private theorem bhStage1ToProb_hndlEval1_eq_run1_bind (k qTot : ℕ)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) :
    stageOneAsProbComp
      ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval1 (fun _ => B) () qTot false) =
      (stageOneAsProbComp
        ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).run1 false B qTot ({}, [])) >>=
        fun m => pure (match m with | .done _ _ => bhDefaultPrefixCtx | .paused _ c _ _ _ => c, m)) := by
  unfold BhShallowTwoStageRed.eval1
  dsimp only [bhHndlPrefixRedWithSessionTracked, bhDefaultPrefixCtx]
  simp only [bhStage1ToProb_bind, pure_bind]; exact bind_congr fun m => by cases m <;> rfl

private theorem bhHndlPrefixLazyFullExp_eq_bind_extExp (k qTot : ℕ) (b_k : Bool)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (hQ : B.IsQueryBoundP (isGameQuery (G := bhTargetGameSpec S ℓ (BitVec 512))) qTot) :
    bhHndlPrefixLazyFullExpWithSessionTracked T S ki P C K qep decT encT k b_k B =
      (stageOneAsProbComp
        ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval1 (fun _ => B) () qTot false) >>=
        bhHndlPrefixExtExp T ki P C K qep decT encT k b_k) := by
  unfold bhHndlPrefixLazyFullExpWithSessionTracked
  rw [simulateQ_bhHndlDrvImplPrefix_mkPrefixLazy_eq_run1_bind T ki P C K qep decT encT k b_k B hQ le_rfl
    ({}, []) bhAllInstsSome_empty (Nat.zero_le k) rfl rfl,
      bhStage1ToProb_hndlEval1_eq_run1_bind]
  simp only [bhHndlPrefixExtExp, bhHndlPrefixExtPairExp, map_eq_bind_pure_comp, Function.comp_def,
    bind_assoc, pure_bind]
  congr 1
  funext m
  cases m <;> (congr 1; funext ⟨_, _⟩; simp only [bhHndlComposedPostObsSessionTracked,
                bhHndlComposedPostObs, bind_pure]; rfl)

set_option maxHeartbeats 800000 in
private theorem mem_support_bhStage1ToProb_hndlRun1_props (k : ℕ)
    {oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool} {q f : ℕ}
    (hQ : oa.IsQueryBoundP (isGameQuery (G := bhTargetGameSpec S ℓ (BitVec 512))) q)
    (σH : BHE2EDrvState S ℓ × List τ) (hAll : BHAllInstsSome σH.1) (hpaused : σH.1.paused = false)
    (hLen : σH.2.length = σH.1.insts.length) {m}
    (hm : m ∈ support
      (stageOneAsProbComp ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).run1 false oa f σH))) :
    BHMidStage1PropsSessionTracked k q m := by
  induction oa using OracleComp.inductionOn generalizing f σH with
  | pure _ =>
    rw [BhShallowTwoStageRed.run1_pure, bhStage1ToProb_pure, support_pure, Set.mem_singleton_iff] at hm
    subst hm
    exact hpaused
  | query_bind t mx ih =>
    rw [isQueryBoundP_query_bind_iff] at hQ
    rcases t with n | g
    · rw [BhShallowTwoStageRed.run1_query_inl, bhStage1ToProb_bind, bhStage1ToProb_bhFwdU, mem_support_bind_iff] at hm
      rcases hm with ⟨u, _, hm⟩; exact ih u (hQ.2 u) σH hAll hpaused hLen hm
    · have hqm : ∀ v, (mx v).IsQueryBoundP (isGameQuery (G := bhTargetGameSpec S ℓ (BitVec 512))) q :=
        fun v => (hQ.2 v).mono (by simp [isGameQuery])
      cases f with
      | zero =>
        simp [BhShallowTwoStageRed.run1, construct_query_bind, bhStage1ToProb_pure] at hm
        subst hm
        exact hpaused
      | succ f' =>
        rw [bhHndlPrefixRedWithSessionTracked_run1_query_inr_succ] at hm
        rcases g with (kq | ⟨⟨sid⟩⟩) | ⟨i, sq⟩
        · simp only [bhHndlPrefixHandlePreWithSessionTracked, bhTargetQenc, bhTargetRdec,
            bhHndlShallowStepPreNonCtlSessionTracked, bhStage1ToProb_bind, bhStage1ToProb_bhLiftP,
            bind_assoc, pure_bind] at hm
          split_ifs at hm <;> try (simp only [pure_bind] at hm; exact ih .noneResp (hqm _) σH hAll hpaused hLen hm)
          simp only [bind_assoc, pure_bind,
            mem_support_bind_iff] at hm; rcases hm with ⟨⟨kr, st'⟩, _, hm⟩; dsimp only at hm
          have hmf := bhE2EMirror_fields (σ := { σH.1 with st := st' }) kq kr
          exact ih kr (hqm _) (bhE2EMirror { σH.1 with st := st' } kq kr, σH.2)
            (fun d hd => hAll d (hmf.1 ▸ hd)) (hmf.2.trans hpaused) (by rw [hmf.1]; exact hLen) hm
        · simp only [bhHndlPrefixHandlePreWithSessionTracked, bhTargetQenc, bhTargetRdec,
            bhShallowStepPreCtlSessionTracked, bhStage1ToProb_bind, bhStage1ToProb_bhLiftP, bind_assoc,
            mem_support_bind_iff] at hm
          rcases hm with ⟨⟨idx?, σ', tracks'⟩, hstart, hm⟩; dsimp only at hm
          obtain ⟨hAll', hpaused', hLen'⟩ :=
            bhE2ELocalStartSessionTracked_preserves_allInstsSome T.init ki C K true σH hAll hLen sid hstart
          by_cases hlt : k < σ'.insts.length
          · simp only [hlt, ↓reduceIte, mem_support_pure_iff] at hm
            rcases hm with ⟨_, rfl, _, hx1, hm⟩
            simp only [bhStage1ToProb_pure, mem_support_pure_iff] at hx1
            subst hx1
            simp only [bhStage1ToProb_pure, mem_support_pure_iff] at hm
            subst hm
            exact ⟨⟨bhPrefixPlugInv_init k σ' hAll' hlt, by simpa using hLen'⟩, hqm⟩
          · simp only [hlt, ↓reduceIte, mem_support_pure_iff] at hm
            rcases hm with ⟨_, rfl, _, hx1, hm⟩
            simp only [bhStage1ToProb_pure, mem_support_pure_iff] at hx1
            subst hx1
            exact ih idx? (hqm _) (σ', tracks') hAll' (hpaused'.trans hpaused) hLen' hm
        · simp only [bhHndlPrefixHandlePreWithSessionTracked, bhTargetQenc, bhTargetRdec,
            bhHndlShallowStepPreNonCtlSessionTracked, bhStage1ToProb_bind, bhStage1ToProb_bhLiftP,
            bind_assoc, pure_bind, mem_support_bind_iff] at hm
          rcases hm with ⟨⟨sr, σH'⟩, hsm, hm⟩
          obtain ⟨hAll', hpaused'⟩ :=
            bhE2EStepLocalSmSessionTracked_preserves_allInstsSome T C K qep decT encT σH hAll i sq hsm
          obtain ⟨hInstLen, hTrLen⟩ := bhE2EStepLocalSmSessionTracked_insts_length_eq T C K qep decT encT σH i sq hsm
          exact ih (bhUnpackSmResp sq sr) (hqm _) σH' hAll' (hpaused'.trans hpaused)
            (by dsimp only at hInstLen hTrLen; rw [hTrLen, hInstLen]; exact hLen) hm

private theorem mem_support_bhStage1ToProb_hndlEval1_props (k qTot : ℕ)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (hQ : B.IsQueryBoundP (isGameQuery (G := bhTargetGameSpec S ℓ (BitVec 512))) qTot) {o}
    (ho : o ∈ support
      (stageOneAsProbComp
        ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval1 (fun _ => B) () qTot false))) :
    BHMidEval1PropsSessionTracked k qTot o := by
  rw [bhStage1ToProb_hndlEval1_eq_run1_bind] at ho
  simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at ho
  rcases ho with ⟨m, hm, rfl⟩
  have hprops :=
    mem_support_bhStage1ToProb_hndlRun1_props T ki P C K qep decT encT k hQ ({}, []) bhAllInstsSome_empty rfl rfl hm
  cases m with | done _ _ => exact hprops | paused _ _ _ _ _ => exact ⟨rfl, hprops.1, hprops.2⟩

/-! ### Stage-2 `bhPlugExtSessionTracked` commutation & telescope -/

private theorem bhHndlPrefixHandlePost_plugExt_step_bind_eq {α : Type}
    (k : ℕ) (idA idB : IdentityKey) (s : BitVec 256)
    (q : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain)
    (σH : BHE2EDrvState S ℓ × List τ) (gs_ext : ExtState ℓ) (tr_ext : τ)
    (h : BHPrefixPlugInvSessionTracked k idA idB s σH)
    (k1 : (((unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Range q ×
      (BHE2EDrvState S ℓ × List τ)) × ExtState ℓ) × τ → ProbComp α)
    (k2 : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Range q × (BHE2EDrvState S ℓ × List τ) → ProbComp α)
    (hk : ∀ r σH' gs_ext' tr_ext', BHPrefixPlugInvSessionTracked k idA idB s σH' → gs_ext'.b = gs_ext.b →
      k1 (((r, σH'), gs_ext'), tr_ext') = k2 (r, bhPlugExtSessionTracked k gs_ext' tr_ext' σH')) :
    (((simulateQ (implExtSessionTracked T C (spqrV1SessionUniformCoins C.F K) qep decT encT idA idB s)
        ((bhShallowImplOfHandle bhTargetQenc bhTargetRdec
          (bhHndlPrefixHandlePostWithSessionTracked T P ki C K qep decT encT k) q).run σH)).run gs_ext).run tr_ext
            >>= k1) =
    ((bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT (bhMkKeyBitConst false) q).run
      (bhPlugExtSessionTracked k gs_ext tr_ext σH) >>= k2) := by
  rcases q with n | ((kq | ⟨⟨sid⟩⟩) | ⟨i, sq⟩)
  · change (((simulateQ (implExtSessionTracked T C (spqrV1SessionUniformCoins C.F K) qep decT encT idA idB s)
        (bhFwdU (G := CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) n >>=
          fun u => pure (u, σH))).run gs_ext).run tr_ext >>= k1) =
      (((query (spec := unifSpec) n : ProbComp (Fin (n + 1))) >>=
        fun u => pure (u, bhPlugExtSessionTracked k gs_ext tr_ext σH)) >>= k2)
    rw [simulateQ_bind, StateT.run_bind, StateT.run_bind, simulateQ_implExtSessionTracked_bhFwdU_run]
    simp only [simulateQ_pure, StateT.run_pure, bind_assoc, pure_bind]
    exact bind_congr fun u => hk u σH gs_ext tr_ext h rfl
  · have hL : ((simulateQ (implExtSessionTracked T C (spqrV1SessionUniformCoins C.F K) qep decT encT idA idB s)
          ((bhShallowImplOfHandle bhTargetQenc bhTargetRdec
            (bhHndlPrefixHandlePostWithSessionTracked T P ki C K qep decT encT k)
              (.inr (.inl (.inl kq)))).run σH)).run gs_ext).run tr_ext =
        (if !bhHndlDrvKiQueryOk P σH.1.toModelDriverBase kq then pure (((.noneResp, σH), gs_ext), tr_ext)
        else if bhKiRefusedByInstMeta σH.1.instMeta kq then pure (((.noneResp, σH), gs_ext), tr_ext)
        else (ki kq).run σH.1.st >>=
          fun (kr, st') => pure (((kr, (bhE2EMirror { σH.1 with st := st' } kq kr, σH.2)), gs_ext), tr_ext)) := by
      simp only [bhShallowImplOfHandle, bhHndlPrefixHandlePostWithSessionTracked, bhTargetQenc, bhTargetRdec,
        bhHndlShallowStepPostLocalSessionTracked,
        StateT.run_mk, simulateQ_bind, StateT.run_bind, simulateQ_implExtSessionTracked_bhLiftP_run,
          simulateQ_pure, StateT.run_pure, bind_assoc, pure_bind]
      split_ifs <;> simp only [bind_assoc, pure_bind]
    have hR :
      (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT (bhMkKeyBitConst false)
        (.inr (.inl (.inl kq)))).run (bhPlugExtSessionTracked k gs_ext tr_ext σH) =
        (if !bhHndlDrvKiQueryOk P σH.1.toModelDriverBase kq then
          pure (.noneResp, bhPlugExtSessionTracked k gs_ext tr_ext σH)
        else if bhKiRefusedByInstMeta σH.1.instMeta kq then pure (.noneResp, bhPlugExtSessionTracked k gs_ext tr_ext σH)
        else (ki kq).run σH.1.st >>=
          fun (kr, st') =>
            pure (kr, bhPlugExtSessionTracked k gs_ext tr_ext (bhE2EMirror { σH.1 with st := st' } kq kr, σH.2))) := by
      have hBase : (bhPlugExt gs_ext σH.1).toModelDriverBase = σH.1.toModelDriverBase := rfl
      have hMeta : (bhPlugExt gs_ext σH.1).instMeta = σH.1.instMeta := rfl
      have hSt : (bhPlugExt gs_ext σH.1).st = σH.1.st := rfl
      dsimp only [bhHndlE2EDrvImplGenWithSessionTracked, bhPlugExtSessionTracked]
      rw [StateT.run_bind, StateT.run_get, pure_bind]
      cases kq <;>
        (dsimp only; rw [hBase];
          rw [hMeta]; split_ifs <;> first | rfl | (rw [hSt]; simp only [stateT_run_liftM,
                                                          StateT.run_bind, StateT.run_set,
                                                          StateT.run_pure, bind_assoc,
                                                            pure_bind]; exact bind_congr fun ⟨kr, st'⟩ =>
                                                              congrArg
                                                                (fun x =>
                                                                  pure (kr, x, σH.2.set k tr_ext))
                                                                    (bhE2EMirror_bhPlugExt gs_ext
                                                                      { σH.1 with st := st' } _ kr)))
    rw [hL, hR]
    split_ifs
    · simp only [pure_bind]
      exact hk .noneResp σH gs_ext tr_ext h rfl
    · simp only [pure_bind]
      exact hk .noneResp σH gs_ext tr_ext h rfl
    · simp only [bind_assoc, pure_bind]
      exact bind_congr fun ⟨kr, st'⟩ => hk kr (bhE2EMirror { σH.1 with st := st' } kq kr, σH.2) gs_ext tr_ext
        ⟨bhPrefixPlugInv_bhE2EMirror h.plug st' kq kr, by rw [(bhE2EMirror_fields kq kr).1]; exact h.tracks_len⟩ rfl
  · have hL : ((simulateQ (implExtSessionTracked T C (spqrV1SessionUniformCoins C.F K) qep decT encT idA idB s)
          ((bhShallowImplOfHandle bhTargetQenc bhTargetRdec
            (bhHndlPrefixHandlePostWithSessionTracked T P ki C K qep decT encT k)
              (.inr (.inl (.inr (.startDR sid))))).run σH)).run gs_ext).run tr_ext =
        (bhE2ELocalStartSessionTracked T.init ki C K (some false) σH sid >>=
          fun (idx?, σH1) => pure (((idx?, σH1), gs_ext), tr_ext)) := by
      simp only [bhShallowImplOfHandle, bhHndlPrefixHandlePostWithSessionTracked, bhTargetQenc, bhTargetRdec,
        bhHndlShallowStepPostLocalSessionTracked,
        StateT.run_mk, simulateQ_bind, StateT.run_bind, simulateQ_implExtSessionTracked_bhLiftP_run,
          simulateQ_pure, StateT.run_pure, bind_assoc, pure_bind]
    have hR :
      (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT (bhMkKeyBitConst false)
        (.inr (.inl (.inr (.startDR sid))))).run (bhPlugExtSessionTracked k gs_ext tr_ext σH) =
        bhE2ELocalStartSessionTracked T.init ki C K (some false) (bhPlugExtSessionTracked k gs_ext tr_ext σH) sid := by
      dsimp only [bhHndlE2EDrvImplGenWithSessionTracked]
      simp only [StateT.run_bind, StateT.run_get, stateT_run_liftM, StateT.run_set, StateT.run_pure,
        bind_assoc, pure_bind, Prod.mk.eta, bind_pure, bhE2ELocalStartGenWithSessionTracked_const_eq]
    obtain ⟨hStartPlug, hStartInv⟩ :=
      bhE2ELocalStartSessionTracked_false_bhPlugExtSessionTracked T.init ki C K σH gs_ext tr_ext h sid
    rw [hL, hR, hStartPlug]
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    exact prob_bind_congr_of_support _ _ _ fun ⟨idx?, σH1⟩ hp =>
      hk idx? σH1 gs_ext tr_ext (hStartInv (idx?, σH1) hp) rfl
  · exact bhPrefixHandlePostWithSessionTracked_plugExt_sm_bind_eq T ki P C K qep decT encT k idA idB s i sq σH
      gs_ext tr_ext h k1 k2 hk

private theorem bhHndlPrefixHandlePost_plugExt_simulateQ_bind_eq {α β : Type}
    (k : ℕ) (idA idB : IdentityKey) (s : BitVec 256)
    (mx : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) α)
    (σH : BHE2EDrvState S ℓ × List τ) (gs_ext : ExtState ℓ) (tr_ext : τ)
    (h : BHPrefixPlugInvSessionTracked k idA idB s σH)
    (k1 : ((α × (BHE2EDrvState S ℓ × List τ)) × ExtState ℓ) × τ → ProbComp β)
    (k2 : α × (BHE2EDrvState S ℓ × List τ) → ProbComp β)
    (hk : ∀ r σH' gs_ext' tr_ext', BHPrefixPlugInvSessionTracked k idA idB s σH' → gs_ext'.b = gs_ext.b →
      k1 (((r, σH'), gs_ext'), tr_ext') = k2 (r, bhPlugExtSessionTracked k gs_ext' tr_ext' σH')) :
    (((simulateQ (implExtSessionTracked T C (spqrV1SessionUniformCoins C.F K) qep decT encT idA idB s)
        ((simulateQ
          (bhShallowImplOfHandle bhTargetQenc bhTargetRdec
            (bhHndlPrefixHandlePostWithSessionTracked T P ki C K qep decT encT k)) mx).run σH)).run gs_ext).run
              tr_ext >>= k1) =
    ((simulateQ
      (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT (bhMkKeyBitConst false)) mx).run
        (bhPlugExtSessionTracked k gs_ext tr_ext σH) >>= k2) := by
  induction mx using OracleComp.inductionOn generalizing σH gs_ext tr_ext with
  | pure x =>
    simp only [simulateQ_pure, StateT.run_pure, pure_bind]
    exact hk x σH gs_ext tr_ext h rfl
  | query_bind q _ ih =>
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, bind_assoc]
    exact bhHndlPrefixHandlePost_plugExt_step_bind_eq T ki P C K qep decT encT k idA idB s q σH gs_ext tr_ext h _ _
      fun u σH' gs_ext' tr_ext' h' hb' => ih u σH' gs_ext' tr_ext' h' fun r σH'' gs_ext'' tr_ext'' h'' hb'' =>
        hk r σH'' gs_ext'' tr_ext'' h'' (hb''.trans hb')

private def bhHndlComposedPostObsPlug (b_k : Bool) : (Bool × BHE2EDrvState S ℓ) × ExtState ℓ → ProbComp Bool :=
  fun ⟨⟨b', σ⟩, gs_ext⟩ =>
    if !allTestedSessionsFreshHndl P σ.st then do let coin ← ($ᵗ Bool : ProbComp Bool); return coin
    else
      return (if bhE2EDrvWon σ true || ((b_k == true) && gs_ext.win) then true
        else if bhE2EDrvWon σ false || ((b_k == false) && gs_ext.win) then false else b')

private def bhHndlPrefixRedPost (flip b' : Bool) (σ : BHE2EDrvState S ℓ) : ProbComp Bool :=
  if !allTestedSessionsFreshHndl P σ.st then do let coin ← ($ᵗ Bool : ProbComp Bool); return (coin ^^ flip)
  else pure ((if bhE2EDrvWon σ true then true else if bhE2EDrvWon σ false then false else b') ^^ flip)

private theorem bhHndlPrefixHandlePost_plugExt_postObs_bind_eq {β : Type}
    (k : ℕ) (idA idB : IdentityKey) (s : BitVec 256)
    (mx : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (σH : BHE2EDrvState S ℓ × List τ) (gs_ext : ExtState ℓ) (tr_ext : τ)
    (h : BHPrefixPlugInvSessionTracked k idA idB s σH) (f : Bool → ProbComp β) :
    (((simulateQ (implExtSessionTracked T C (spqrV1SessionUniformCoins C.F K) qep decT encT idA idB s)
        ((simulateQ
          (bhShallowImplOfHandle bhTargetQenc bhTargetRdec
            (bhHndlPrefixHandlePostWithSessionTracked T P ki C K qep decT encT k)) mx).run σH)).run gs_ext).run
              tr_ext >>=
      fun x => bhHndlComposedPostObsPlug P gs_ext.b ((x.1.1.1, x.1.1.2.1), x.1.2) >>= f) =
    ((simulateQ
      (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT (bhMkKeyBitConst false)) mx).run
        (bhPlugExtSessionTracked k gs_ext tr_ext σH) >>=
      fun x => bhHndlComposedPostObsSessionTracked P x >>= f) :=
  bhHndlPrefixHandlePost_plugExt_simulateQ_bind_eq T ki P C K qep decT encT k idA idB s mx σH gs_ext tr_ext h _ _
    fun b' σH' gs_ext' tr_ext' h' hb' => by
    congr 1
    unfold bhHndlComposedPostObsPlug bhHndlComposedPostObsSessionTracked bhHndlComposedPostObs bhPlugExtSessionTracked
    simp [bhE2EDrvWon_bhPlugExt, h'.plug.any_isNone_true, hb', show (bhPlugExt gs_ext' σH'.1).st = σH'.1.st from rfl]

private theorem simulateQ_implExt_hndlEval2_paused
    (idA idB : IdentityKey) (s : BitVec 256) (k qTot : ℕ)
    (t : (bhTargetGameSpec S ℓ (BitVec 512)).Domain) (c : BHPrefixCtx) (p : Option ℕ)
      (σH_p : BHE2EDrvState S ℓ × List τ)
    (cont : (bhTargetGameSpec S ℓ (BitVec 512)).Range t →
      OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (hInv : BHPrefixPlugInvSessionTracked k idA idB s σH_p)
    (hQ : ∀ v, (cont v).IsQueryBoundP (isGameQuery (G := bhTargetGameSpec S ℓ (BitVec 512))) qTot)
    (flip : Bool) (gs0 : ExtState ℓ) (tr0 : τ) :
    let v := bhTargetRdec t (.inl (.inr p))
    ((simulateQ (implExtSessionTracked T C (spqrV1SessionUniformCoins C.F K) qep decT encT idA idB s)
      ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval2
        (.paused t c p σH_p cont) flip qTot false)).run gs0).run tr0 =
    (do let (((b', σH'), gs_ext),
          tr_ext) ← (((simulateQ (implExtSessionTracked T C (spqrV1SessionUniformCoins C.F K) qep decT encT idA idB s)
          ((simulateQ
            (bhShallowImplOfHandle bhTargetQenc bhTargetRdec
              (bhHndlPrefixHandlePostWithSessionTracked T P ki C K qep decT encT k)) (cont v)).run
                ({ σH_p.1 with b := flip }, σH_p.2))).run gs0).run tr0)
        let w ← bhHndlPrefixRedPost P flip b' σH'.1; return ((w, gs_ext), tr_ext)) := by
  intro v
  change ((simulateQ (implExtSessionTracked T C (spqrV1SessionUniformCoins C.F K) qep decT encT idA idB s)
      (bhShallowRunFuel bhTargetQenc bhTargetRdec
        (bhHndlPrefixHandlePostWithSessionTracked T P ki C K qep decT encT k) false (cont v) qTot
          ({ σH_p.1 with b := flip }, σH_p.2) >>=
        fun p0 =>
          (bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).finish p0.2 p0.1 flip)).run gs0).run tr0 = _
  rw [bhShallowRunFuel_eq_simulateQ_with bhTargetQenc bhTargetRdec
    (bhHndlPrefixHandlePostWithSessionTracked T P ki C K qep decT encT k) false (hQ v) le_rfl
      ({ σH_p.1 with b := flip }, σH_p.2)]
  simp only [simulateQ_bind, StateT.run_bind]
  refine prob_bind_congr_of_support _ _ _ fun ⟨⟨⟨b', σH'⟩, gs_ext⟩, tr_ext⟩ hmem => ?_
  have hpaused' : σH'.1.paused = true := by
    have h0 :=
      bhHndlPrefixHandlePost_plugExt_simulateQ_bind_eq T ki P C K qep decT encT k idA idB s (cont v)
        ({ σH_p.1 with b := flip }, σH_p.2) gs0 tr0
      (bhPrefixPlugInvSessionTracked_with_b hInv flip) (fun z => pure z.1.1.2.1.paused) (fun _ => pure true)
        (fun _ _ _ _ h'' _ => by rw [h''.plug.paused_true])
    have h2 :
      σH'.1.paused ∈ support
        (((((simulateQ (implExtSessionTracked T C (spqrV1SessionUniformCoins C.F K) qep decT encT idA idB s)
        ((simulateQ
          (bhShallowImplOfHandle bhTargetQenc bhTargetRdec
            (bhHndlPrefixHandlePostWithSessionTracked T P ki C K qep decT encT k)) (cont v)).run
              ({ σH_p.1 with b := flip }, σH_p.2))).run gs0).run tr0) >>= fun z => pure z.1.1.2.1.paused)) := by
      rw [support_bind]
      exact Set.mem_iUnion₂.mpr ⟨(((b', σH'), gs_ext), tr_ext), hmem, by simp⟩
    rw [h0] at h2; simp only [support_bind, support_pure, Set.mem_iUnion,
      Set.mem_singleton_iff] at h2; rcases h2 with ⟨_, _, hEq⟩; exact hEq
  dsimp only [bhHndlPrefixRedWithSessionTracked, bhHndlShallowFinishPrefix]
  rw [simulateQ_implExtSessionTracked_bhLiftP_run]
  unfold bhHndlPrefixRedPost
  simp only [hpaused', Bool.not_true, Bool.false_eq_true, ↓reduceIte]

private theorem evalDist_bind_pure_false_apply_true_h {α : Type} (c : ProbComp α) :
    𝒟[c >>= fun _ => (pure false : ProbComp Bool)] {true} = 0 := by
  rw [evalDist_bind_apply_lintegral]
  simp

private theorem evalDist_hndlExtPairExp_not_fst_eq (k : ℕ) (flip : Bool)
    (o : BHPrefixCtx × Mid (bhTargetGameSpec S ℓ (BitVec 512)) Bool (Option ℕ)
      (BHE2EDrvState S ℓ × List τ) BHPrefixCtx) :
    𝒟[(fun p : Bool × Bool =>
      !p.1 && (p.2 == !flip)) <$> bhHndlPrefixExtPairExp T ki P C K qep decT encT k true o] {true} =
    𝒟[(fun p : Bool × Bool =>
      !p.1 && (p.2 == !flip)) <$> bhHndlPrefixExtPairExp T ki P C K qep decT encT k false o] {true} := by
  rcases o with ⟨ctx, m⟩; cases m with
  | done _ _ => rfl
  | paused t c p σH_p cont =>
    unfold bhHndlPrefixExtPairExp
    have h (b_k : Bool) :
      ((fun p0 : Bool × Bool =>
        !p0.1 && (p0.2 == !flip)) <$>
          (bhHndlPrefixPlugCont T ki P C K qep decT encT k b_k (ctx, .paused t c p σH_p cont) >>=
            fun x => bhHndlComposedPostObsSessionTracked P x >>= fun y => pure (true, y))) =
        ((bhHndlPrefixPlugCont T ki P C K qep decT encT k b_k (ctx, .paused t c p σH_p cont) >>=
          bhHndlComposedPostObsSessionTracked P) >>= fun _ => pure false) := by
      simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, Bool.not_true, Bool.false_and]
    dsimp only
    rw [h true, h false, evalDist_bind_pure_false_apply_true_h, evalDist_bind_pure_false_apply_true_h]

set_option maxHeartbeats 800000 in
private theorem evalDist_hndlExtPairExp_paused_common (k qTot : ℕ) (flip b_k : Bool)
    (t : (bhTargetGameSpec S ℓ (BitVec 512)).Domain) (ctx : BHPrefixCtx) (p : Option ℕ)
      (σH_p : BHE2EDrvState S ℓ × List τ)
    (cont : (bhTargetGameSpec S ℓ (BitVec 512)).Range t →
      OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (hInv : BHPrefixPlugInvSessionTracked k ctx.idA ctx.idB ctx.spkCoins σH_p)
    (hQ_cont : ∀ v, (cont v).IsQueryBoundP (isGameQuery (G := bhTargetGameSpec S ℓ (BitVec 512))) qTot) :
    let spqr := spqrV1SessionUniformCoins C.F K
    let sch := sessionSchemeFixedSpk (paramsIdsWithSpqr C spqr ctx.idA ctx.idB) ℓ ctx.spkCoins
    let fPair :=
      fun (b' : Bool) (σH' : BHE2EDrvState S ℓ × List τ) (gs_ext : ExtState ℓ) =>
        bhHndlComposedPostObsPlug P b_k ((b', σH'.1), gs_ext) >>= fun y => pure (true && (y == !flip))
    let fRun :=
      fun (b' : Bool) (σH' : BHE2EDrvState S ℓ × List τ) (gs_ext : ExtState ℓ) =>
        bhHndlPrefixRedPost P flip b' σH'.1 >>= fun w => pure (if b_k then w || gs_ext.win else w && !gs_ext.win)
    let runBody := fun (k_fresh : SampledSessionKey) =>
      ((simulateQ (implExtSessionTracked T C spqr qep decT encT ctx.idA ctx.idB ctx.spkCoins)
        ((simulateQ
          (bhShallowImplOfHandle bhTargetQenc bhTargetRdec
            (bhHndlPrefixHandlePostWithSessionTracked T P ki C K qep decT encT k))
          (cont (bhTargetRdec t (.inl (.inr p))))).run ({ σH_p.1 with b := flip }, σH_p.2))).run
            (initState sch.sendPart k_fresh b_k)).run (T.init k_fresh)
    ((fun p0 : Bool × Bool =>
      p0.1 && (p0.2 == !flip)) <$> bhHndlPrefixExtPairExp T ki P C K qep decT encT k b_k
        (ctx, .paused t ctx p σH_p cont)) =
      (($ᵗ SampledSessionKey : ProbComp SampledSessionKey) >>= fun k_fresh => runBody k_fresh >>=
        fun x => fPair x.1.1.1 x.1.1.2 x.1.2) ∧
    (runRSessionTracked T sch (2 + 1) qep (configRefuseEarlyBobCorr decT encT) b_k
        ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval2
          (.paused t ctx p σH_p cont) flip qTot false) >>=
        fun q => pure (if b_k then q.1.1 || q.1.2.win else q.1.1 && !q.1.2.win)) =
      (($ᵗ SampledSessionKey : ProbComp SampledSessionKey) >>= fun k_fresh => runBody k_fresh >>=
        fun x => fRun x.1.1.1 x.1.1.2 x.1.2) := by
  intro spqr sch fPair fRun runBody
  refine ⟨?_, ?_⟩
  · unfold bhHndlPrefixExtPairExp bhHndlPrefixPlugCont
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    refine bind_congr fun k_fresh => ?_
    let gs0 := initState sch.sendPart k_fresh b_k; let tr0 := T.init k_fresh; let v := bhTargetRdec t (.inl (.inr p))
    have hWithB :
      ((simulateQ (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT (bhMkKeyBitConst false))
        (cont v)).run (bhPlugExtSessionTracked k gs0 tr0 σH_p) >>=
          fun x => bhHndlComposedPostObsSessionTracked P x >>= fun y => pure (true && (y == !flip))) =
        ((simulateQ (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT (bhMkKeyBitConst false))
          (cont v)).run (bhPlugExtSessionTracked k gs0 tr0 ({ σH_p.1 with b := flip }, σH_p.2)) >>=
            fun x => bhHndlComposedPostObsSessionTracked P x >>= fun y => pure (true && (y == !flip))) := by
      symm
      rw [show bhPlugExtSessionTracked k gs0 tr0 ({ σH_p.1 with b := flip }, σH_p.2) =
        ({ (bhPlugExtSessionTracked k gs0 tr0 σH_p).1 with b := flip },
          (bhPlugExtSessionTracked k gs0 tr0 σH_p).2) from rfl,
        simulateQ_bhHndlDrvImplGen_with_b]
      simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
      exact bind_congr fun ⟨_, _, _⟩ => rfl
    exact hWithB.trans
      (bhHndlPrefixHandlePost_plugExt_postObs_bind_eq T ki P C K qep decT encT k ctx.idA ctx.idB ctx.spkCoins
        (cont v) ({ σH_p.1 with b := flip }, σH_p.2) gs0 tr0 (bhPrefixPlugInvSessionTracked_with_b hInv flip)
          (fun y => pure (true && (y == !flip)))).symm
  · unfold runRSessionTracked
    simp only [bind_assoc]
    refine bind_congr fun k_fresh => ?_
    rw [simulateQ_implExt_hndlEval2_paused T ki P C K qep decT encT ctx.idA ctx.idB ctx.spkCoins k qTot t ctx p
      σH_p cont hInv hQ_cont flip _ _]
    simp only [bind_assoc, pure_bind]
    rfl

private theorem evalDist_hndlExtPairExp_fst_true_le (k qTot : ℕ) (flip : Bool)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (hQ : B.IsQueryBoundP (isGameQuery (G := bhTargetGameSpec S ℓ (BitVec 512))) qTot)
    (o : BHPrefixCtx × Mid (bhTargetGameSpec S ℓ (BitVec 512)) Bool (Option ℕ) (BHE2EDrvState S ℓ × List τ) BHPrefixCtx)
    (ho : o ∈ support
      (stageOneAsProbComp
        ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval1 (fun _ => B) () qTot false))) :
    𝒟[(fun p : Bool × Bool =>
      p.1 && (p.2 == !flip)) <$> bhHndlPrefixExtPairExp T ki P C K qep decT encT k true o] {true} ≤
    𝒟[runRSessionTracked T
      (sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) o.1.idA o.1.idB) ℓ o.1.spkCoins)
        (2 + 1) qep (configRefuseEarlyBobCorr decT encT) true
          ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval2 o.2 flip qTot false) >>=
        fun p => pure (p.1.1 || p.1.2.win)] {true} := by
  have hprops := mem_support_bhStage1ToProb_hndlEval1_props T ki P C K qep decT encT k qTot B hQ ho
  rcases o with ⟨ctx, m⟩; cases m with
  | done b' σH' =>
    have h :
      ((fun p : Bool × Bool =>
        p.1 && (p.2 == !flip)) <$> bhHndlPrefixExtPairExp T ki P C K qep decT encT k true (ctx, .done b' σH')) =
      ((bhHndlPrefixPlugCont T ki P C K qep decT encT k true (ctx, .done b' σH') >>=
        bhHndlComposedPostObsSessionTracked P) >>= fun _ => pure false) := by
      unfold bhHndlPrefixExtPairExp
      simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, Bool.false_and]
    rw [h, evalDist_bind_pure_false_apply_true_h]
    exact zero_le
  | paused t c p σH_p cont =>
    change ctx = c ∧ BHPrefixPlugInvSessionTracked k ctx.idA ctx.idB ctx.spkCoins σH_p ∧ _ at hprops
    rcases hprops with ⟨rfl, hInv, hQ_cont⟩
    obtain ⟨h1, h2⟩ :=
      evalDist_hndlExtPairExp_paused_common T ki P C K qep decT encT k qTot flip true t ctx p σH_p cont hInv hQ_cont
    dsimp only at h1 h2 ⊢
    simp only [↓reduceIte] at h2
    rw [h1, h2]
    refine evalDist_bind_mono_prob ($ᵗ SampledSessionKey) _ _ fun _ =>
      evalDist_bind_mono_prob_of_support _ _ _ fun ⟨⟨⟨b', σH'⟩, gs_ext⟩, _⟩ _ => ?_
    unfold bhHndlComposedPostObsPlug bhHndlPrefixRedPost
    simp only [beq_self_eq_true, Bool.true_and, show (true == false) = false from rfl, Bool.false_and, Bool.or_false]
    cases allTestedSessionsFreshHndl P σH'.1.st
    · simp only [Bool.not_false, ↓reduceIte, bind_assoc, pure_bind]
      exact evalDist_bind_mono_of_imp ($ᵗ Bool) _ _ fun coin => by
        have hle :=
          slotStep_bool_le_true true false coin (bhE2EDrvWon σH'.1 true) (bhE2EDrvWon σH'.1 false) gs_ext.win b' flip
        unfold slotStepY1 slotStepWRed at hle
        simpa using hle
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind]
      have hle :=
        slotStep_bool_le_true true true false (bhE2EDrvWon σH'.1 true) (bhE2EDrvWon σH'.1 false) gs_ext.win b' flip
      unfold slotStepY1 slotStepWRed slotStepOut at hle
      simpa using evalDist_bind_mono_of_imp (pure ()) (fun _ => _) (fun _ => _) fun _ => hle

private theorem evalDist_runRSessionTracked_le_hndlExtPairExp_fst_false (k qTot : ℕ) (flip : Bool)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (hQ : B.IsQueryBoundP (isGameQuery (G := bhTargetGameSpec S ℓ (BitVec 512))) qTot)
    (o : BHPrefixCtx × Mid (bhTargetGameSpec S ℓ (BitVec 512)) Bool (Option ℕ) (BHE2EDrvState S ℓ × List τ) BHPrefixCtx)
    (ho : o ∈ support
      (stageOneAsProbComp
        ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval1 (fun _ => B) () qTot false))) :
    𝒟[runRSessionTracked T
      (sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) o.1.idA o.1.idB) ℓ o.1.spkCoins)
        (2 + 1) qep (configRefuseEarlyBobCorr decT encT) false
          ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval2 o.2 flip qTot false) >>=
        fun p => pure (p.1.1 && !p.1.2.win)] {true} ≤
    𝒟[(fun p : Bool × Bool =>
      p.1 && (p.2 == !flip)) <$> bhHndlPrefixExtPairExp T ki P C K qep decT encT k false o] {true} := by
  have hprops := mem_support_bhStage1ToProb_hndlEval1_props T ki P C K qep decT encT k qTot B hQ ho
  rcases o with ⟨ctx, m⟩; cases m with
  | done b' σH' =>
    have hpaused : σH'.1.paused = false := hprops
    unfold runRSessionTracked
    have hDone : ∀ k_fresh : SampledSessionKey,
        (((simulateQ
          (implExtSessionTracked T C (spqrV1SessionUniformCoins C.F K) qep decT encT ctx.idA ctx.idB ctx.spkCoins)
          ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval2 (.done b' σH') flip qTot false)).run
          (initState
            (sessionSchemeFixedSpk
              (paramsIdsWithSpqr C
                (spqrV1SessionUniformCoins C.F K) ctx.idA ctx.idB) ℓ ctx.spkCoins).sendPart k_fresh false)).run
                  (T.init k_fresh) >>=
          fun p => pure (p.1.1 && !p.1.2.win)) = pure false := fun _ => by
      dsimp only [BhShallowTwoStageRed.eval2, bhHndlPrefixRedWithSessionTracked, bhHndlShallowFinishPrefix]
      simp only [pure_bind]
      rw [simulateQ_implExtSessionTracked_bhLiftP_run]
      simp [hpaused]
    simp only [bind_assoc, hDone, evalDist_bind_pure_false_apply_true_h]
    exact zero_le
  | paused t c p σH_p cont =>
    change ctx = c ∧ BHPrefixPlugInvSessionTracked k ctx.idA ctx.idB ctx.spkCoins σH_p ∧ _ at hprops
    rcases hprops with ⟨rfl, hInv, hQ_cont⟩
    obtain ⟨h1, h2⟩ :=
      evalDist_hndlExtPairExp_paused_common T ki P C K qep decT encT k qTot flip false t ctx p σH_p cont hInv hQ_cont
    dsimp only at h1 h2 ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at h2
    rw [h1, h2]
    refine evalDist_bind_mono_prob ($ᵗ SampledSessionKey) _ _ fun _ =>
      evalDist_bind_mono_prob_of_support _ _ _ fun ⟨⟨⟨b', σH'⟩, gs_ext⟩, _⟩ _ => ?_
    unfold bhHndlComposedPostObsPlug bhHndlPrefixRedPost
    simp only [beq_self_eq_true, Bool.true_and, show (false == true) = false from rfl, Bool.false_and, Bool.or_false]
    cases allTestedSessionsFreshHndl P σH'.1.st
    · simp only [Bool.not_false, ↓reduceIte, bind_assoc, pure_bind]
      exact evalDist_bind_mono_of_imp ($ᵗ Bool) _ _ fun coin => by
        have hle :=
          slotStep_bool_le_false true false coin (bhE2EDrvWon σH'.1 true) (bhE2EDrvWon σH'.1 false) gs_ext.win b' flip
        unfold slotStepY0 slotStepWRed at hle
        simpa using hle
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind]
      have hle :=
        slotStep_bool_le_false true true false (bhE2EDrvWon σH'.1 true) (bhE2EDrvWon σH'.1 false) gs_ext.win b' flip
      unfold slotStepY0 slotStepWRed slotStepOut at hle
      simpa using evalDist_bind_mono_of_imp (pure ()) (fun _ => _) (fun _ => _) fun _ => hle

/-- Hop 2: `qStart`-step HNDL prefix-hybrid telescope bounding `bhE2EHndlExpWithKiSessionTracked`
at `secb = false` by the sum of single-session `gameRSessionTracked` mixture biases. -/
theorem boolBias_bhE2EHndlExpWithKiSessionTracked_false_le_sum
    (qStart qTot : ℕ)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (hQStart : B.IsQueryBoundP
      (fun q => bhClassifyTarget (fun _ => false) (fun _ => true) (fun _ => false) q = true)
      qStart)
    (hQTot : B.IsQueryBoundP (isGameQuery (G := bhTargetGameSpec S ℓ (BitVec 512))) qTot) :
    let ki := pqxdhKeyIndImpl1KeyHndl S P
    𝒟[bhE2EHndlExpWithKiSessionTracked T false S P ki C K qep decT encT B].boolBias ≤
      ∑ k ∈ Finset.range qStart, ⨆ flip : Bool,
        𝒟[stageOneAsProbComp
            ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval1
              (fun _ => B) () qTot false) >>=
          fun o =>
            Prod.fst <$>
              gameRSessionTracked T
                (sessionSchemeFixedSpk
                  (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) o.1.idA o.1.idB)
                  ℓ o.1.spkCoins)
                (2 + 1) qep (configRefuseEarlyBobCorr decT encT)
                ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval2
                  o.2 flip qTot false)].boolBias := by
  intro ki
  rw [boolBias_bhE2EHndlExp_false_eq_boolDist_prefixHyb_endpoints T ki P C K qep decT encT qStart B hQStart,
    Measure.boolDist_comm]
  refine (Measure.boolDist_le_sum_range
    (fun k =>
      𝒟[bhHndlPrefixHybExpWithSessionTracked T S ki P C K qep decT encT k B]) qStart).trans
        (Finset.sum_le_sum fun k _ => ?_)
  rw [Measure.boolDist_comm,
    ← bhHndlPrefixExactFullExp_true_eq T ki P C K qep decT encT k B,
      ← bhHndlPrefixExactFullExp_false_eq T ki P C K qep decT encT k B,
      ← evalDist_bhHndlPrefixLazyFullExp_eq_Exact T P C K qep decT encT k true B,
        ← evalDist_bhHndlPrefixLazyFullExp_eq_Exact T P C K qep decT encT k false B,
      bhHndlPrefixLazyFullExp_eq_bind_extExp T ki P C K qep decT encT k qTot true B hQTot,
        bhHndlPrefixLazyFullExp_eq_bind_extExp T ki P C K qep decT encT k qTot false B hQTot]
  refine boolDist_le_iSup_flip_of_beq_not_le _ _ _ fun flip => ?_
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc]
  let oa :=
    stageOneAsProbComp ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval1 (fun _ => B) () qTot false)
  let sch :=
    fun o : BHPrefixCtx × Mid (bhTargetGameSpec S ℓ (BitVec 512)) Bool (Option ℕ)
      (BHE2EDrvState S ℓ × List τ) BHPrefixCtx =>
    sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) o.1.idA o.1.idB) ℓ o.1.spkCoins
  let ev2 :=
    fun o : BHPrefixCtx × Mid (bhTargetGameSpec S ℓ (BitVec 512)) Bool (Option ℕ)
      (BHE2EDrvState S ℓ × List τ) BHPrefixCtx =>
    (bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval2 o.2 flip qTot false
  have hdec : ∀ b : Bool,
    𝒟[oa >>= fun o => bhHndlPrefixExtExp T ki P C K qep decT encT k b o >>= fun x => pure (x == !flip)] {true} =
      𝒟[oa >>= fun o =>
        (fun p : Bool × Bool =>
          p.1 && (p.2 == !flip)) <$> bhHndlPrefixExtPairExp T ki P C K qep decT encT k b o] {true} +
      𝒟[oa >>= fun o =>
        (fun p : Bool × Bool =>
          !p.1 && (p.2 == !flip)) <$> bhHndlPrefixExtPairExp T ki P C K qep decT encT k b o] {true} :=
    fun b => evalDist_bind_apply_eq_add _ _ _ _ true fun o =>
      by unfold bhHndlPrefixExtExp; simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind,
                                    Function.comp_def]; exact evalDist_bind_fst_or_not_fst _ flip
  have h0 :
    𝒟[oa >>= fun o =>
      (fun p : Bool × Bool =>
        !p.1 && (p.2 == !flip)) <$> bhHndlPrefixExtPairExp T ki P C K qep decT encT k true o] {true} =
      𝒟[oa >>= fun o =>
        (fun p : Bool × Bool =>
          !p.1 && (p.2 == !flip)) <$> bhHndlPrefixExtPairExp T ki P C K qep decT encT k false o] {true} :=
    evalDist_bind_congr_prob_of_support _ _ _ fun o _ =>
      evalDist_hndlExtPairExp_not_fst_eq T ki P C K qep decT encT k flip o
  have h1 :=
    evalDist_bind_mono_prob_of_support oa _ _ fun o ho =>
      evalDist_hndlExtPairExp_fst_true_le T ki P C K qep decT encT k qTot flip B hQTot o ho
  have h2 :=
    evalDist_bind_mono_prob_of_support oa _ _ fun o ho =>
      evalDist_runRSessionTracked_le_hndlExtPairExp_fst_false T ki P C K qep decT encT k qTot flip B hQTot o ho
  have h3 := Measure.apply_true_le_add_boolDist
    𝒟[oa >>= fun o =>
      runRSessionTracked T (sch o) (2 + 1) qep (configRefuseEarlyBobCorr decT encT) true (ev2 o) >>=
        fun p => pure (p.1.1 || p.1.2.win)]
    𝒟[oa >>= fun o =>
      runRSessionTracked T (sch o) (2 + 1) qep (configRefuseEarlyBobCorr decT encT) false (ev2 o) >>=
        fun p => pure (p.1.1 && !p.1.2.win)]
  have hb := boolBias_mix_gameRSessionTracked_eq T oa sch (2 + 1) qep (configRefuseEarlyBobCorr decT encT) ev2
  beta_reduce at hb
  simp only [map_eq_bind_pure_comp, Function.comp_def] at hb
  change 𝒟[oa >>= fun o => bhHndlPrefixExtExp T ki P C K qep decT encT k true o >>= fun x => pure (x == !flip)] {true} ≤
    𝒟[oa >>= fun o => bhHndlPrefixExtExp T ki P C K qep decT encT k false o >>= fun x => pure (x == !flip)] {true} +
    𝒟[oa >>= fun o =>
      gameRSessionTracked T (sch o) (2 + 1) qep (configRefuseEarlyBobCorr decT encT) (ev2 o) >>=
        fun x => pure x.1].boolBias
  rw [hb, hdec true, hdec false, h0]
  exact (add_le_add (h1.trans (h3.trans (add_le_add h2 le_rfl))) le_rfl).trans_eq (by ac_rfl)

/-! ## 3. Stage-2 SM Query Bound and Pre-Compromise `SmNoCorr` Preservation -/

private theorem bhShallowRunFuel_queryBound_of_step_le_h
    {ι κ Q R St : Type} {T_spec : OracleSpec ι} {G : OracleSpec κ}
    (qenc : G.Domain → Q) (rdec : (t : G.Domain) → R → G.Range t)
    (h : St → Q → OracleComp (unifSpec + T_spec) (R × St))
    {p : κ → Bool} {P_tgt : (unifSpec + T_spec).Domain → Prop} [DecidablePred P_tgt]
    (hU : ∀ n, (bhFwdU (G := T_spec) n).IsQueryBoundP P_tgt 0)
    (hstep : ∀ t s, (h s (qenc t)).IsQueryBoundP P_tgt (if p t then 1 else 0)) {α : Type} (dflt : α) :
    ∀ {oa : OracleComp (unifSpec + G) α} {q : ℕ},
      oa.IsQueryBoundP (fun x => Sum.elim (fun _ => false) p x = true) q →
      ∀ (fuel : ℕ) (s : St), (bhShallowRunFuel qenc rdec h dflt oa fuel s).IsQueryBoundP P_tgt q := by
  intro oa; induction oa using OracleComp.inductionOn with
  | pure _ =>
    intro _ _ _ _
    simp [bhShallowRunFuel]
  | query_bind t _ ih =>
    intro q hq fuel s; rw [isQueryBoundP_query_bind_iff] at hq
    cases t with
    | inl n =>
      simpa [bhShallowRunFuel] using isQueryBoundP_bind (hU n) fun u _ => ih u (q := q) ((hq.2 u).mono (by simp)) fuel s
    | inr g =>
      cases fuel with
      | zero => simp [bhShallowRunFuel]
      | succ f =>
        simp only [bhShallowRunFuel_query_inr_succ]
        by_cases hpg : p g = true
        · have hpos : 0 < q := hq.1.resolve_left (by simp [hpg])
          exact (isQueryBoundP_bind
            (by simpa [hpg] using hstep g s) fun res _ =>
                 ih (rdec g res.1) (q := q - 1) ((hq.2 _).mono (by simp [hpg])) f res.2).mono (by omega)
        · exact (isQueryBoundP_bind
            (by simpa [hpg] using hstep g s) fun res _ =>
                 ih (rdec g res.1) (q := q) ((hq.2 _).mono (by simp [hpg])) f res.2).mono (by omega)

private theorem isQueryBoundP_paused_of_mem_support_shallow_run1_h
    {ι κ Q R rIn aIn aOut ch rIn2 out σ π : Type} {T_spec : OracleSpec ι} {G : OracleSpec κ}
    (Red : BhShallowTwoStageRed G T_spec Q R rIn aIn aOut ch rIn2 out σ π)
    {P_src : (unifSpec + G).Domain →
      Prop} [DecidablePred P_src] (impl : QueryImpl (unifSpec + T_spec) ProbComp) {α : Type} (dflt : α) :
    ∀ {oa : OracleComp (unifSpec + G) α} {q : ℕ}, oa.IsQueryBoundP P_src q →
      ∀ (fuel : ℕ) (s : σ) (t : κ) (c : ch) (p : π) (s' : σ) (cont : G t → OracleComp (unifSpec + G) α),
        Mid.paused t c p s' cont ∈ support (simulateQ impl (Red.run1 dflt oa fuel s)) →
          ∀ v, (cont v).IsQueryBoundP P_src q := by
  intro oa; induction oa using OracleComp.inductionOn with
  | pure _ =>
    intro _ _ _ _ _ _ _ _ _ hmem
    simp [BhShallowTwoStageRed.run1_pure, simulateQ_pure] at hmem
  | query_bind q_oa mx ih =>
    intro q hq fuel s t c p s' cont hmem; rw [isQueryBoundP_query_bind_iff] at hq
    have hmx : ∀ u, (mx u).IsQueryBoundP P_src q := fun u => (hq.2 u).mono (by split_ifs <;> omega)
    cases q_oa with
    | inl n =>
      simp only [BhShallowTwoStageRed.run1_query_inl, simulateQ_bind, support_bind,
        Set.mem_iUnion] at hmem; rcases hmem with ⟨u, _, hmem⟩; exact ih u (hmx u) fuel s t c p s' cont hmem
    | inr g =>
      cases fuel with
      | zero => simp [BhShallowTwoStageRed.run1, construct_query_bind, simulateQ_pure] at hmem
      | succ f =>
        simp only [BhShallowTwoStageRed.run1_query_inr_succ, simulateQ_bind, support_bind, Set.mem_iUnion] at hmem
        rcases hmem with ⟨res, _, hmem⟩; rcases res with ⟨v, s₁⟩ | ⟨_, _, _⟩
        · exact ih (Red.rdec g v) (hmx _) f s₁ t c p s' cont hmem
        · simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff,
            Mid.paused.injEq] at hmem; rcases hmem with ⟨rfl, _, _, _, hcont⟩; cases hcont; exact hmx

private theorem isQueryBoundP_paused_of_mem_support_shallow_eval1_h
    {ι κ Q R rIn aIn aOut ch rIn2 out σ π : Type} {T_spec : OracleSpec ι} {G : OracleSpec κ}
    (Red : BhShallowTwoStageRed G T_spec Q R rIn aIn aOut ch rIn2 out σ π)
    {P_src : (unifSpec + G).Domain → Prop} [DecidablePred P_src] (impl : QueryImpl (unifSpec + T_spec) ProbComp)
    (A : aIn →
      OracleComp (unifSpec + G) aOut) (x : rIn) (fuel : ℕ) (dflt : aOut) (q : ℕ) (hA : ∀ a, (A a).IsQueryBoundP P_src q)
    (c0 : ch) (t : κ) (c : ch) (p : π) (s' : σ) (cont : G t → OracleComp (unifSpec + G) aOut)
    (hmem : (c0, Mid.paused t c p s' cont) ∈ support (simulateQ impl (Red.eval1 A x fuel dflt))) :
    ∀ v, (cont v).IsQueryBoundP P_src q := by
  unfold BhShallowTwoStageRed.eval1 at hmem
  simp only [simulateQ_bind, support_bind, Set.mem_iUnion] at hmem
  rcases hmem with ⟨⟨a, s⟩, _, m, hm, hfin⟩
  cases m with
  | done _ _ =>
    simp only [simulateQ_bind, simulateQ_pure, support_bind, support_pure, Set.mem_iUnion,
      Set.mem_singleton_iff, Prod.mk.injEq, reduceCtorEq,
        and_false] at hfin; rcases hfin with ⟨_, _, hf⟩; exact False.elim hf
  | paused _ _ _ _ _ =>
    simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff,
      Prod.mk.injEq] at hfin; rcases hfin with ⟨_,
                                            hmid⟩; exact isQueryBoundP_paused_of_mem_support_shallow_run1_h Red
                                              impl dflt (hA a) fuel s t c p s' cont (hmid ▸ hm)

private theorem isSmCorr_of_bhFilterSmQuery {d : BHModelInst S ℓ}
    {im : CryptoVerification.E2E.ModelDriverInstanceMeta S}
    {q q' : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain}
      (h : bhFilterSmQuery d im q = some q') :
    isSmCorrQuery (St := GhostState Bytes) (.inr q') = isSmCorrQuery (St := GhostState Bytes) (.inr q) := by
  rcases q with (((_ | _) | ⟨p, c⟩) | ⟨p, c⟩) | _ <;> try (injection h with h'; subst h'; rfl)
  · cases p with
    | A => dsimp only [bhFilterSmQuery] at h; split_ifs at h; injection h with h'; subst h'; rfl
    | B =>
      dsimp only [bhFilterSmQuery] at h
      split_ifs at h
      · cases hdec : CryptoVerification.E2E.bhDecodePreKeyMsgE c <;> rw [hdec] at h
        · cases h
        · dsimp only at h; split_ifs at h; injection h with h'; subst h'; rfl
      · cases hdec : CryptoVerification.E2E.bhDecodePreKeyMsgE c <;> rw [hdec] at h
        · injection h with h'; subst h'; rfl
        · dsimp only at h; split_ifs at h; injection h with h'; subst h'; rfl
  · cases p with
    | A => dsimp only [bhFilterSmQuery] at h; split_ifs at h; injection h with h'; subst h'; rfl
    | B =>
      dsimp only [bhFilterSmQuery] at h; split_ifs at h
      cases hdec : CryptoVerification.E2E.bhDecodePreKeyMsgE c <;> rw [hdec] at h
      · injection h with h'; subst h'; rfl
      · dsimp only at h; split_ifs at h; injection h with h'; subst h'; rfl

private theorem bhShallowCheckExtSm_ne_k_is_inl (k : ℕ) (σ : BHE2EDrvState S ℓ) (i : ℕ)
    (sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain) (hne : i ≠ k) :
    ∃ r, bhShallowCheckExtSm k σ i sq = .inl r := by
  rw [checkExtSm_eval_eq_filter]
  simp [show (i != k || !bhE2EDrvInstClean σ k) = true by simp [bne_iff_ne.mpr hne]]

private theorem bhShallowCheckExtSm_not_corr_eq_inr_not_corr (k : ℕ) (σ : BHE2EDrvState S ℓ)
    (i : ℕ) (sq sq' : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    (h : bhShallowCheckExtSm k σ i sq = .inr sq') (hnc : isSmCorrQuery (St := GhostState Bytes) (.inr sq) = false) :
    isSmCorrQuery (St := GhostState Bytes) (.inr sq') = false := by
  rw [checkExtSm_eval_eq_filter] at h
  split_ifs at h
  cases h1 : σ.insts[k]? with | none => simp [h1] at h | some d =>
  cases h2 : σ.instMeta[k]? with | none => simp [h1, h2] at h | some im =>
  simp only [h1, h2] at h; split_ifs at h
  cases hf : bhFilterSmQuery d im sq with
  | none => simp [hf] at h
  | some q' =>
    simp only [hf, Sum.inr.injEq] at h
    subst h
    rw [isSmCorr_of_bhFilterSmQuery hf, hnc]

private theorem isQueryBoundP_bhHndlPrefixRed_eval2_of
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) (k qTot n : ℕ) (flip : Bool)
    (pSrc : (bhTargetGameSpec S ℓ (BitVec 512)).Domain → Bool)
    (P_tgt : (unifSpec + CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain →
      Prop) [DecidablePred P_tgt]
    (hInl : ∀ m, ¬ P_tgt (.inl m)) (hB : B.IsQueryBoundP (fun x => Sum.elim (fun _ => false) pSrc x = true) n)
    (hSm : ∀ (s : BHE2EDrvState S ℓ × List τ) (i : ℕ)
      (sq sq' : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain),
      bhShallowCheckExtSm k s.1 i sq = .inr sq' → P_tgt (.inr sq') → pSrc (.inr ⟨i, sq⟩) = true) {o}
    (ho : o ∈ support
      (stageOneAsProbComp
        ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval1 (fun _ => B) () qTot false))) :
    ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval2 o.2 flip qTot false).IsQueryBoundP P_tgt
      n := by
  rcases o with ⟨ctx, m⟩; cases m with
  | done _ _ =>
    dsimp only [BhShallowTwoStageRed.eval2, bhHndlPrefixRedWithSessionTracked]
    exact (isQueryBoundP_bhLiftP_gen (P_tgt := P_tgt) hInl _).mono (Nat.zero_le _)
  | paused t c p σH_p cont =>
    have hcont :=
      isQueryBoundP_paused_of_mem_support_shallow_eval1_h
        (bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k) _ (fun _ => B) () qTot false n
          (fun _ => hB) ctx t c p σH_p cont ho
    dsimp only [BhShallowTwoStageRed.eval2, bhHndlPrefixRedWithSessionTracked]
    have hStep : ∀ (g : (bhTargetGameSpec S ℓ (BitVec 512)).Domain) (s : BHE2EDrvState S ℓ × List τ),
        (bhHndlPrefixHandlePostWithSessionTracked T P ki C K qep decT encT k s
          (bhTargetQenc g)).IsQueryBoundP P_tgt (if pSrc g then 1 else 0) := fun g s => by
      rcases g with (_ | ⟨⟨_⟩⟩) | ⟨i, sq⟩ <;>
        try exact (isQueryBoundP_bhLiftP_gen (P_tgt := P_tgt) hInl _).mono (Nat.zero_le _)
      dsimp only [bhHndlPrefixHandlePostWithSessionTracked, bhTargetQenc]
      cases hChk : bhShallowCheckExtSm k s.1 i sq with
      | inl _ => exact (isQueryBoundP_bhLiftP_gen (P_tgt := P_tgt) hInl _).mono (Nat.zero_le _)
      | inr sq' =>
        cases hp : pSrc (.inr ⟨i, sq⟩)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact (isQueryBoundP_bind
                  ((isQueryBoundP_query_iff P_tgt (.inr sq') 0).2 fun h =>
                    by have :=
                        hSm s i sq sq' hChk h; simp [hp] at this) fun _ _ =>
                          isQueryBoundP_pure P_tgt _ 0).mono (by omega)
        · simp only [↓reduceIte]
          exact (isQueryBoundP_bind
            ((isQueryBoundP_query_iff P_tgt (.inr sq') 1).2 fun _ =>
              by omega) fun _ _ => isQueryBoundP_pure P_tgt _ 0).mono (by omega)
    have hRun :=
      bhShallowRunFuel_queryBound_of_step_le_h bhTargetQenc bhTargetRdec
        (bhHndlPrefixHandlePostWithSessionTracked T P ki C K qep decT encT k)
      (fun m =>
        isQueryBoundP_bhFwdU_gen (P_tgt := P_tgt) hInl m) hStep false
          (hcont (bhTargetRdec t (.inl (.inr p)))) qTot ({ σH_p.1 with b := flip }, σH_p.2)
    simp only [pure_bind]
    exact (isQueryBoundP_bind hRun fun _ _ => isQueryBoundP_bhLiftP_gen (P_tgt := P_tgt) hInl _).mono (by omega)

/-- Every Stage-2 adversary produced by `bhHndlPrefixRedWithSessionTracked` at slot `k < qStart`
makes at most `qs k` SM queries. -/
theorem makesAtMostQueries_bhHndlPrefixRed_eval2
    (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (hB : TargetAdvPerInstanceBounded B b qStart qs)
    (k : ℕ) (hk : k < qStart) (qTot : ℕ) (flip : Bool)
    {o}
    (ho : o ∈ support (stageOneAsProbComp
      ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval1
        (fun _ => B) () qTot false))) :
    MakesAtMostQueries
      ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval2 o.2 flip qTot false)
      (qs k) := by
  unfold MakesAtMostQueries
  refine isQueryBoundP_congr_pred (p := isSmTargetQuery ℓ) (fun q => by cases q <;> simp [isSmTargetQuery]) ?_
  refine isQueryBoundP_bhHndlPrefixRed_eval2_of T ki P C K qep decT encT B k qTot (qs k) flip
    (bhClassifyTargetOnly (fun _ => false) (fun _ => false) (fun i => i == k)) (isSmTargetQuery ℓ)
    (fun _ h =>
      by simp [isSmTargetQuery] at h)
          (isQueryBoundP_congr_pred (fun q => by cases q <;> rfl) (hB.2.2.2.2.2.2.2.2 k hk)) ?_ ho
  intro s i sq sq' hChk _
  by_cases hik : i = k
  · simp [bhClassifyTargetOnly, hik]
  · rcases bhShallowCheckExtSm_ne_k_is_inl k s.1 i sq hik with ⟨_, hr⟩; rw [hr] at hChk; cases hChk

/-- Pre-compromise (`SmNoCorr`) preservation across Stage 2: whenever the multi-session target
adversary `B` issues zero SM `corr-P` queries (`TargetNoSmCorr B`), every Stage-2 single-session
adversary produced by `bhHndlPrefixRedWithSessionTracked` issues zero `corr-P` queries (`SmNoCorr`). -/
theorem smNoCorr_bhHndlPrefixRed_eval2
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (hNoCorr : TargetNoSmCorr B)
    (k qTot : ℕ) (flip : Bool)
    {o}
    (ho : o ∈ support (stageOneAsProbComp
      ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval1
        (fun _ => B) () qTot false))) :
    SmNoCorr
      ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval2 o.2 flip qTot false) := by
  let isCorrDom : (bhTargetGameSpec S ℓ (BitVec 512)).Domain → Bool | .inr ⟨_, .inr _⟩ => true | _ => false
  refine isQueryBoundP_bhHndlPrefixRed_eval2_of T ki P C K qep decT encT B k qTot 0 flip isCorrDom
    (fun q => isSmCorrQuery (St := GhostState Bytes) q = true) (fun _ h => by simp [isSmCorrQuery] at h)
    (isQueryBoundP_congr_pred
      (fun q => by rcases q with _ | ((_ | _) | ⟨_, ((((_ | _) | _) | _) | _)⟩) <;> rfl) hNoCorr) ?_ ho
  intro s i sq sq' hChk hC; rcases sq with qn | P
  · have hnc := bhShallowCheckExtSm_not_corr_eq_inr_not_corr k s.1 i (.inl qn) sq' hChk rfl
    simp [hnc] at hC
  · rfl

private theorem smFsGuardedWith_bhFwdU {St Msg Coins C : Type} (n : unifSpec.Domain) (c : Bool) :
    SmFsGuardedWith (St := St) (Msg := Msg) (Coins := Coins) (C := C) (fun c' _ => c' = c) c
      (bhFwdU (G := CryptoGames.SM.spec St Msg Coins C) n) := fun _ => rfl

private theorem smFsGuardedWith_bhLiftP {St Msg Coins C α : Type} (p : ProbComp α) (c : Bool) :
    SmFsGuardedWith (St := St) (Msg := Msg) (Coins := Coins) (C := C) (fun c' a => c' = c ∧ a ∈ support p) c
      (bhLiftP (G := CryptoGames.SM.spec St Msg Coins C) p) := by
  induction p using OracleComp.inductionOn with
  | pure _ =>
    simp only [bhLiftP, simulateQ_pure, support_pure, Set.mem_singleton_iff]
    exact ⟨rfl, rfl⟩
  | query_bind q _ ih =>
    rw [bhLiftP, simulateQ_bind, simulateQ_spec_query]
    refine smFsGuardedWith_bind (smFsGuardedWith_bhFwdU q c) fun c' u hc => ?_
    subst hc
    exact smFsGuardedWith_mono
      (fun c'' a ⟨hc'', ha⟩ => ⟨hc'', by simp only [support_bind, Set.mem_iUnion]; exact ⟨u, by simp, ha⟩⟩) (ih u)

private theorem bhShallowCommitExtSm_insts (k : ℕ) (σ : BHE2EDrvState S ℓ)
    (sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain) (sr : BHE2ESmResp ℓ) :
    (bhShallowCommitExtSm k σ sq sr).2.insts = σ.insts := by
  unfold bhShallowCommitExtSm
  dsimp only
  split_ifs
  · rfl
  cases σ.insts[k]? with | none => rfl | some _ => cases σ.instMeta[k]? with | none => rfl
                                                                               | some _ =>
                                                                                 dsimp only
                                                                                 split_ifs <;> rfl

private theorem bhE2ELocalStartSessionTracked_preserves_getElem? (bMode? : Option Bool)
    (σH : BHE2EDrvState S ℓ × List τ) (sid : SignalPqxdh.SessionId S) (k : ℕ) {d : BHModelInst S ℓ}
    (hget : σH.1.insts[k]? =
      some d) {res} (hmem : res ∈ support (bhE2ELocalStartSessionTracked T.init ki C K bMode? σH sid)) :
    res.2.1.insts[k]? = some d := by
  unfold bhE2ELocalStartSessionTracked at hmem
  cases hG : bhE2EGuard σH.1 sid with
  | none =>
    simp only [hG, mem_support_pure_iff] at hmem
    subst hmem
    exact hget
  | some val =>
    rcases val with ⟨hdr, bnd, ⟨u, j⟩⟩
    simp only [hG, mem_support_bind_iff] at hmem; rcases hmem with ⟨⟨kr1, _⟩, _, hmem⟩
    cases kr1 with
    | drKeyResp _ =>
      simp only [mem_support_bind_iff, mem_support_pure_iff] at hmem; rcases hmem with ⟨⟨kr2, st2⟩, _, _, _, rfl⟩
      dsimp only [bhE2EFinishStartSpk]
      rw [show bhE2EGuard { σH.1 with st := st2 } sid = some (hdr, bnd, (u, j)) from hG]
      cases kr2 <;> try exact hget
      dsimp only
      split_ifs
      · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hget).1]
        exact hget
      · exact hget
    | _ =>
      simp only [mem_support_pure_iff] at hmem
      subst hmem
      exact hget

private theorem bhE2EStepLocalSmSessionTracked_none_of_inst_none_or_gs_none
    (σH : BHE2EDrvState S ℓ × List τ) (i : ℕ)
      (sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    (hNone : σH.1.insts[i]? = none ∨ ∃ d, σH.1.insts[i]? = some d ∧ d.gs = none)
    {res} (hmem : res ∈ support (bhE2EStepLocalSmSessionTracked T C K qep decT encT σH i sq)) :
    res.1 = (none, none, none) ∧ res.2.1.insts = σH.1.insts := by
  unfold bhE2EStepLocalSmSessionTracked at hmem
  dsimp only at hmem
  split_ifs at hmem
  · simp only [mem_support_pure_iff] at hmem
    subst hmem
    exact ⟨rfl, rfl⟩
  rcases hNone with hni | ⟨d, hgi, hgs⟩
  · simp only [hni, mem_support_pure_iff] at hmem
    subst hmem
    exact ⟨rfl, rfl⟩
  · simp only [hgi] at hmem
    cases him : σH.1.instMeta[i]? with
    | none =>
      simp only [him, mem_support_pure_iff] at hmem
      subst hmem
      exact ⟨rfl, rfl⟩
    | some _ =>
      simp only [him] at hmem
      split_ifs at hmem <;> (simp only [hgs, mem_support_pure_iff] at hmem; subst hmem; exact ⟨rfl, rfl⟩)

private theorem bhShallowCheckExtSm_eq_inr_props (k : ℕ) (σ : BHE2EDrvState S ℓ) (i : ℕ)
    (sq sq' :
      (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
        (h : bhShallowCheckExtSm k σ i sq = .inr sq') :
    i = k ∧ (∀ P, sq = .inr P → sq' = .inr P) ∧ (∀ qn, sq = .inl qn → ∃ qn', sq' = .inl qn') := by
  have hik : i = k := by
    by_contra hne; rcases bhShallowCheckExtSm_ne_k_is_inl k σ i sq hne with ⟨_, hr⟩; rw [hr] at h; cases h
  refine ⟨hik, fun P hsq => ?_, fun qn hsq => ?_⟩
  · subst hsq hik
    rw [checkExtSm_eval_eq_filter] at h
    split_ifs at h
    cases h1 : σ.insts[i]? with | none => simp [h1] at h | some _ =>
    cases h2 : σ.instMeta[i]? with | none => simp [h1, h2] at h | some _ =>
    simp only [h1, h2] at h; split_ifs at h; simp only [bhFilterSmQuery, Sum.inr.injEq] at h; exact h.symm
  · subst hsq
    have hnc := bhShallowCheckExtSm_not_corr_eq_inr_not_corr k σ i (.inl qn) sq' h rfl
    cases sq' with | inl qn' => exact ⟨qn', rfl⟩ | inr _ => simp [isSmCorrQuery] at hnc

private theorem targetFsGuarded_paused_of_mem_support_hndlPrefix_run1 (k : ℕ) :
    ∀ {oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool} (corr : ℕ → Bool)
      (_hFs : TargetFsGuarded corr oa) (_hck : corr k = false)
      (fuel : ℕ) (σH : BHE2EDrvState S ℓ × List τ) (_hle : σH.1.insts.length ≤ k)
      (t : (bhTargetGameSpec S ℓ (BitVec 512)).Domain) (c : BHPrefixCtx) (p : Option ℕ)
        (σH_p : BHE2EDrvState S ℓ × List τ)
      (cont : (bhTargetGameSpec S ℓ (BitVec 512)).Range t →
        OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool),
      Mid.paused t c p σH_p cont ∈ support
        (stageOneAsProbComp ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).run1 false oa fuel σH)) →
      (∃ d, σH_p.1.insts[k]? = some d ∧ d.gs = none) ∧ ∃ corr', corr' k =
        false ∧ TargetFsGuarded corr' (cont (bhTargetRdec t (.inl (.inr p)))) := by
  intro oa; induction oa using OracleComp.inductionOn with
  | pure _ =>
    intro _ _ _ _ _ _ _ _ _ _ _ hmem
    simp [BhShallowTwoStageRed.run1_pure, bhStage1ToProb_pure] at hmem
  | query_bind q _ ih =>
    intro corr hFs hck fuel σH hle t c p σH_p cont hmem
    cases q with
    | inl n =>
      simp only [BhShallowTwoStageRed.run1_query_inl, bhStage1ToProb_bind, bhStage1ToProb_bhFwdU,
        support_bind, Set.mem_iUnion] at hmem
      rcases hmem with ⟨u, _, hmem⟩; exact ih u corr (hFs u) hck fuel σH hle t c p σH_p cont hmem
    | inr g =>
      cases fuel with
      | zero => simp [BhShallowTwoStageRed.run1, construct_query_bind, bhStage1ToProb_pure] at hmem
      | succ f =>
        simp only [bhHndlPrefixRedWithSessionTracked_run1_query_inr_succ, bhStage1ToProb_bind,
          support_bind, Set.mem_iUnion] at hmem
        rcases hmem with ⟨res, hres, hmem⟩
        rcases g with (kq | ⟨⟨sid⟩⟩) | ⟨i, sq⟩
        · simp only [bhHndlPrefixHandlePreWithSessionTracked, bhTargetQenc, bhStage1ToProb_bind,
            bhStage1ToProb_bhLiftP, bhStage1ToProb_pure, support_bind, support_pure, Set.mem_iUnion,
            Set.mem_singleton_iff] at hres
          rcases hres with ⟨⟨r, σH'⟩, hstep, rfl⟩
          have hlen : σH'.1.insts.length ≤ k := by
            unfold bhHndlShallowStepPreNonCtlSessionTracked at hstep
            dsimp only at hstep
            split_ifs at hstep <;> try
              (simp only [support_pure, Set.mem_singleton_iff] at hstep; injection hstep with _ hσ; subst hσ; exact hle)
            simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hstep
            rcases hstep with ⟨⟨kr, _⟩, _,
                           hEq⟩; injection hEq with _ hσ; subst hσ; simpa [(bhE2EMirror_fields kq kr).1] using hle
          exact ih _ corr (hFs _) hck f σH' hlen t c p σH_p cont hmem
        · simp only [bhHndlPrefixHandlePreWithSessionTracked, bhTargetQenc, bhStage1ToProb_bind,
            bhStage1ToProb_bhLiftP, support_bind, Set.mem_iUnion] at hres
          rcases hres with ⟨ans, hans, hmatch⟩; unfold bhShallowStepPreCtlSessionTracked at hans
          simp only [support_bind, Set.mem_iUnion] at hans; rcases hans with ⟨⟨idx?, σ', tracks'⟩, _, hite⟩
          split_ifs at hite with hlt <;>
                              (simp only [support_pure,
                                Set.mem_singleton_iff] at hite; subst hite; simp only [bhStage1ToProb_pure,
                                           support_pure, Set.mem_singleton_iff] at hmatch; subst hmatch)
          · simp only [bhStage1ToProb_pure, support_pure, Set.mem_singleton_iff, Mid.paused.injEq] at hmem
            rcases hmem with ⟨rfl, rfl, rfl, hσeq, hcont⟩; cases hcont; rw [hσeq]
            exact ⟨⟨{ σ'.insts[k]'hlt with gs := none },
              by simp [List.getElem?_mapIdx, List.getElem?_eq_getElem hlt], rfl⟩, corr, hck, hFs _⟩
          · exact ih _ corr (hFs _) hck f (σ', tracks') (by dsimp only at hlt ⊢; omega) t c p σH_p cont hmem
        · simp only [bhHndlPrefixHandlePreWithSessionTracked, bhTargetQenc, bhStage1ToProb_bind,
            bhStage1ToProb_bhLiftP, bhStage1ToProb_pure, support_bind, support_pure, Set.mem_iUnion,
            Set.mem_singleton_iff] at hres
          rcases hres with ⟨⟨r, σH'⟩, hstep, rfl⟩
          unfold bhHndlShallowStepPreNonCtlSessionTracked at hstep
          simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hstep
          rcases hstep with ⟨⟨sr, _⟩, hsm, hEq⟩; injection hEq with hr hσ; subst hr; subst hσ
          have hlen : σH'.1.insts.length ≤ k := by
            have h1 := (bhE2EStepLocalSmSessionTracked_insts_length_eq T C K qep decT encT σH i sq hsm).1
            dsimp only at h1
            omega
          dsimp only at hmem; rcases sq with _ | P
          · exact ih _ corr (hFs.2 _) hck f σH' hlen t c p σH_p cont hmem
          · by_cases hik : i = k
            · subst hik
              obtain ⟨hsr, _⟩ :=
                bhE2EStepLocalSmSessionTracked_none_of_inst_none_or_gs_none T C K qep decT encT σH i (.inr P)
                  (Or.inl (List.getElem?_eq_none hle)) hsm
              subst hsr
              exact ih none corr hFs.1 hck f σH' hlen t c p σH_p cont hmem
            · cases hrdec : bhTargetRdec (.inr ⟨i, .inr P⟩) (.inr sr) with
              | none =>
                rw [hrdec] at hmem
                exact ih none corr hFs.1 hck f σH' hlen t c p σH_p cont hmem
              | some st =>
                rw [hrdec] at hmem
                exact ih (some st) (Function.update corr i true) (hFs.2 st)
                  (by rw [Function.update_of_ne (Ne.symm hik)]; exact hck) f σH' hlen t c p σH_p cont hmem

private theorem smFsGuardedWith_bhHndlPrefix_runPost (k : ℕ) :
    ∀ {oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool}
      (corr : ℕ → Bool) (c : Bool) (_hFs : TargetFsGuarded corr oa) (_hck : corr k = c)
      (fuel : ℕ) (σH : BHE2EDrvState S ℓ × List τ) (_hgsNone : ∃ d, σH.1.insts[k]? = some d ∧ d.gs = none),
      SmFsGuardedWith (St := GhostState Bytes) (Msg := Plain ℓ) (Coins := BitVec 512) (C := Bytes) (fun _ _ => True) c
        (bhShallowRunFuel bhTargetQenc bhTargetRdec
          (bhHndlPrefixHandlePostWithSessionTracked T P ki C K qep decT encT k) false oa fuel σH) := by
  intro oa; induction oa using OracleComp.inductionOn with
  | pure _ =>
    intro _ _ _ _ _ _ _
    simp only [bhShallowRunFuel]
    trivial
  | query_bind q _ ih =>
    intro corr c hFs hck fuel σH hgsNone
    cases q with
    | inl n =>
      rw [bhShallowRunFuel_query_inl]
      exact smFsGuardedWith_bind (smFsGuardedWith_bhFwdU n c) fun c' u hc' =>
        hc' ▸ ih u corr c (hFs u) hck fuel σH hgsNone
    | inr g =>
      cases fuel with
      | zero =>
        simp only [bhShallowRunFuel]
        trivial
      | succ f =>
        rw [bhShallowRunFuel_query_inr_succ]
        rcases g with (kq | ⟨⟨sid⟩⟩) | ⟨i, sq⟩
        · dsimp only [bhHndlPrefixHandlePostWithSessionTracked, bhTargetQenc]
          refine smFsGuardedWith_bind (smFsGuardedWith_bhLiftP _ c) fun c' ⟨r, σH'⟩ ⟨hc', hstep⟩ => ?_
          subst c'
          have hgs' : ∃ d, σH'.1.insts[k]? = some d ∧ d.gs = none := by
            unfold bhHndlShallowStepPostLocalSessionTracked at hstep
            dsimp only at hstep
            split_ifs at hstep <;> try
              (simp only [support_pure,
                Set.mem_singleton_iff] at hstep; injection hstep with _ hσ; subst hσ; exact hgsNone)
            simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hstep
            rcases hstep with ⟨⟨kr, _⟩, _,
                           hEq⟩; injection hEq with _ hσ; subst hσ; simpa [(bhE2EMirror_fields kq kr).1] using hgsNone
          exact ih _ corr c (hFs _) hck f σH' hgs'
        · dsimp only [bhHndlPrefixHandlePostWithSessionTracked, bhTargetQenc]
          refine smFsGuardedWith_bind (smFsGuardedWith_bhLiftP _ c) fun c' ⟨r, σH'⟩ ⟨hc', hstep⟩ => ?_
          subst c'
          unfold bhHndlShallowStepPostLocalSessionTracked at hstep
          simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hstep
          rcases hstep with ⟨⟨_, _⟩, hstart, hEq⟩; injection hEq with _ hσ; subst hσ; rcases hgsNone with ⟨d, hget, hgs⟩
          exact ih _ corr c (hFs _) hck f σH'
            ⟨d, bhE2ELocalStartSessionTracked_preserves_getElem? T ki C K (some false) σH sid k hget hstart, hgs⟩
        · dsimp only [bhHndlPrefixHandlePostWithSessionTracked, bhTargetQenc]
          cases hChk : bhShallowCheckExtSm k σH.1 i sq with
          | inl _ =>
            refine smFsGuardedWith_bind (smFsGuardedWith_bhLiftP _ c) fun c' ⟨r, σH'⟩ ⟨hc', hstep⟩ => ?_; subst c'
            unfold bhHndlShallowStepPostLocalSessionTracked at hstep
            simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hstep
            rcases hstep with ⟨⟨sr, _⟩, hsm, hEq⟩; injection hEq with hr hσ; subst hr; subst hσ
            by_cases hik : i = k
            · subst hik
              obtain ⟨hsr, hinsts⟩ :=
                bhE2EStepLocalSmSessionTracked_none_of_inst_none_or_gs_none T C K qep decT encT σH i sq
                  (Or.inr hgsNone) hsm
              subst hsr; rcases sq with _ | _
              · exact ih _ corr c (hFs.2 _) hck f σH' (hinsts ▸ hgsNone)
              · exact ih none corr c hFs.1 hck f σH' (hinsts ▸ hgsNone)
            · have hgs' : ∃ d, σH'.1.insts[k]? = some d ∧ d.gs = none := by
                rcases hgsNone with ⟨d, hget, hgs⟩
                rcases bhE2EStepLocalSmSessionTracked_support_cases T C K qep decT encT σH i sq hsm
                  with hEq' | ⟨_, _, _, _, _, _, _, _, _, _, _, _, hEq'⟩
                · exact ⟨d, hEq' ▸ hget, hgs⟩
                · exact ⟨d, by rw [hEq', List.getElem?_set_ne hik]; exact hget, hgs⟩
              rcases sq with _ | P
              · exact ih _ corr c (hFs.2 _) hck f σH' hgs'
              · cases bhTargetRdec (.inr ⟨i, .inr P⟩) (.inr sr) with
                | none => exact ih none corr c hFs.1 hck f σH' hgs'
                | some st =>
                  exact ih (some st) (Function.update corr i true) c (hFs.2 st)
                    (by rw [Function.update_of_ne (Ne.symm hik)]; exact hck) f σH' hgs'
          | inr sq' =>
            obtain ⟨hik, hcorrEq, hnonCorrEq⟩ := bhShallowCheckExtSm_eq_inr_props k σH.1 i sq sq' hChk; subst hik
            rcases sq with qn | P
            · obtain ⟨qn', rfl⟩ := hnonCorrEq qn rfl
              have hcFalse : c = false := hck.symm.trans hFs.1
              subst hcFalse
              have hq :
                SmFsGuardedWith (St := GhostState Bytes) (Msg := Plain ℓ) (Coins := BitVec 512) (C := Bytes)
                  (fun c' _ => c' = false) false
                  (liftM ((unifSpec + CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).query
                    (.inr (.inl qn')))) := ⟨rfl, fun _ => rfl⟩
              simp only [bind_assoc, pure_bind]
              exact smFsGuardedWith_bind hq fun c' r hc' =>
                hc' ▸ ih _ corr false (hFs.2 _) hck f _ (by rw [bhShallowCommitExtSm_insts]; exact hgsNone)
            · have hce := hcorrEq P rfl
              subst hce
              have hq : SmFsGuardedWith (St := GhostState Bytes) (Msg := Plain ℓ) (Coins := BitVec 512) (C := Bytes)
                  (fun c' r => (r = none ∧ c' = c) ∨ (∃ st, r = some st ∧ c' = true)) c
                  (liftM ((unifSpec + CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).query
                    (.inr (.inr P)))) := ⟨Or.inl ⟨rfl, rfl⟩, fun st => Or.inr ⟨st, rfl, rfl⟩⟩
              simp only [bind_assoc, pure_bind]
              refine smFsGuardedWith_bind hq fun c' r hrc' => ?_
              have hgs' : ∃ d,
                (bhShallowCommitExtSm i σH.1 (.inr P) (bhPackSmResp (PQC := Bytes) (.inr P) r)).2.insts[i]? =
                  some d ∧ d.gs = none := by
                rw [bhShallowCommitExtSm_insts]
                exact hgsNone
              rcases hrc' with ⟨rfl, hc'⟩ | ⟨st, rfl, rfl⟩
              · subst c'
                exact ih none corr c hFs.1 hck f _ hgs'
              · exact ih (some st) (Function.update corr i true) true (hFs.2 st) (by simp [Function.update]) f _ hgs'

/-- Forward-secrecy corruption-guard preservation across Stage 2: whenever the multi-session target
adversary `B` satisfies `TargetFsGuarded (fun _ => false) B` (permitting real `corr-P` queries on
every session while guarding post-compromise non-`corr` queries on already-corrupted instances),
every Stage-2 single-session adversary produced by `bhHndlPrefixRedWithSessionTracked` satisfies
`SmFsGuarded false`. -/
theorem smFsGuarded_bhHndlPrefixRed_eval2
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (hFs : TargetFsGuarded (fun _ => false) B)
    (k qTot : ℕ) (flip : Bool)
    {o}
    (ho : o ∈ support (stageOneAsProbComp
      ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval1
        (fun _ => B) () qTot false))) :
    SmFsGuarded false
      ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval2 o.2 flip qTot false) := by
  rw [smFsGuarded_iff_with]; rcases o with ⟨ctx, m⟩; cases m with
  | done _ _ =>
    dsimp only [BhShallowTwoStageRed.eval2, bhHndlPrefixRedWithSessionTracked]
    exact smFsGuardedWith_mono (fun _ _ _ => trivial) (smFsGuardedWith_bhLiftP _ false)
  | paused t c p σH_p cont =>
    unfold BhShallowTwoStageRed.eval1 at ho
    simp only [bhHndlPrefixRedWithSessionTracked, bhStage1ToProb_bind, bhStage1ToProb_pure, support_bind,
      support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at ho
    rcases ho with ⟨⟨_, s⟩, hs, m', hm', hfin⟩; injection hs with _ hseq; subst hseq
    cases m' with
    | done _ _ =>
      simp only [bhStage1ToProb_bind, bhStage1ToProb_pure, support_bind, support_pure, Set.mem_iUnion,
        Set.mem_singleton_iff, Prod.mk.injEq, reduceCtorEq,
          and_false] at hfin; rcases hfin with ⟨_, _, hf⟩; exact False.elim hf
    | paused _ _ _ _ _ =>
      simp only [bhStage1ToProb_pure, support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq] at hfin; rcases hfin with ⟨_, hmid⟩; rw [← hmid] at hm'
      obtain ⟨hgsNone, corr', hck', hFs'⟩ :=
        targetFsGuarded_paused_of_mem_support_hndlPrefix_run1 T ki P C K qep decT encT k
          (fun _ => false) hFs rfl qTot ({}, []) (Nat.zero_le k) t c p σH_p cont hm'
      dsimp only [BhShallowTwoStageRed.eval2, bhHndlPrefixRedWithSessionTracked]
      simp only [pure_bind]
      exact smFsGuardedWith_bind
        (smFsGuardedWith_bhHndlPrefix_runPost T ki P C K qep decT encT k corr' false hFs' hck' qTot
          ({ σH_p.1 with b := flip }, σH_p.2) hgsNone) fun c'' _ _ =>
            smFsGuardedWith_mono (fun _ _ _ => trivial) (smFsGuardedWith_bhLiftP _ c'')

end Hop2

/-! ## 4. Single-Session Tracker Bridge and Multi-Session HNDL Composition Theorems -/

section SessionBridge

private theorem liftM_state_run_c {τ α : Type} (p : ProbComp α) (tr : τ) :
    (liftM p : StateT τ ProbComp α).run tr = (fun a => (a, tr)) <$> p := by
  show (StateT.lift p).run tr = _; simp [StateT.run_lift, map_eq_bind_pure_comp]

private theorem liftStateT_run_state_c {σ τ α : Type} (m : StateT σ ProbComp α) (s : σ) (tr : τ) :
    ((liftStateT m : StateT σ (StateT τ ProbComp) α).run s).run tr = (fun x => (x, tr)) <$> m.run s :=
  liftM_state_run_c (m.run s) tr

private theorem stateT_lift_run2 {σ τ α : Type} (k : StateT τ ProbComp α) (s : σ) (tr : τ) :
    ((StateT.lift k : StateT σ (StateT τ ProbComp) α).run s).run tr = k.run tr >>=
      fun (a, tr') => pure ((a, s), tr') := by
  simp [StateT.run_lift, StateT.run_bind, StateT.run_pure, map_eq_bind_pure_comp]

private theorem stateT_run2_bind
    {σ τ α β : Type} (x : StateT σ (StateT τ ProbComp) α) (f : α → StateT σ (StateT τ ProbComp) β) (s : σ) (tr : τ) :
    ((x >>= f).run s).run tr = (x.run s).run tr >>= fun ((a, s'), tr') => ((f a).run s').run tr' := by
  simp [StateT.run_bind]

private theorem run2_set_pure_eq {σ τ α : Type} (s s' : σ) (tr : τ) (a : α) :
    ((do set s'; pure a : StateT σ (StateT τ ProbComp) α).run s).run tr =
                 (do set s'; pure a : StateT σ ProbComp α).run s >>= pure ∘ fun x => (x, tr) := by
  simp [StateT.run_set, StateT.run_pure]

private theorem run2_pure_eq {σ τ α : Type} (s : σ) (tr : τ) (a : α) :
    ((pure a : StateT σ (StateT τ ProbComp) α).run s).run tr = (pure a : StateT σ ProbComp α).run s >>=
      pure ∘ fun x => (x, tr) := by
  simp [StateT.run_pure]

private theorem deliverRM_smSchemeTrackState_eq_c {τ Key St Msg Coins RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (sm : SMSchemeR Key St Msg Coins RCoins C) (cfg : ConfigR St Msg C) (q : Party × C) :
    deliverRM (smSchemeTrackState (τ := τ) sm) cfg q = liftStateT (CryptoGames.SM.deliverR sm cfg q) := by
  rcases q with ⟨P, c⟩; ext s tr; rw [liftStateT_run_state_c]
  unfold deliverRM CryptoGames.SM.deliverR smSchemeTrackState
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases s.win <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, map_pure]
  cases s.inTransit P.other c with
  | none => simp
  | some _ =>
    dsimp only; simp only [StateT.run_bind, StateT.run_lift, liftM_state_run_c, map_eq_bind_pure_comp,
      bind_assoc, pure_bind, Function.comp_apply]
    congr 1
    funext rc
    rcases sm.receive
      (s.st P) c rc with _
                      | ⟨_, _, _,
                        _⟩ <;> (dsimp only; (repeat split_ifs) <;> first | exact run2_set_pure_eq ..
                                                                         | exact run2_pure_eq ..)

private theorem injectRM_smSchemeTrackState_eq_c {τ Key St Msg Coins RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C) :
    injectRM (smSchemeTrackState (τ := τ) sm) Δ qep cfg = QueryImpl.mk fun q =>
      liftStateT (CryptoGames.SM.injectR sm Δ qep cfg q) := by
  apply QueryImpl.ext
  rintro ⟨P, c⟩
  ext s tr
  rw [liftStateT_run_state_c]
  unfold injectRM CryptoGames.SM.injectR smSchemeTrackState
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases (s.win || (s.inTransit P.other c).isSome || !(s.safeInj Δ) || !(cfg.injOK c))
  swap
  · simp only [↓reduceIte, StateT.run_pure, map_pure]
  simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift, liftM_state_run_c,
    map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
  congr 1
  funext rc
  rcases sm.receive
    (s.st P) c rc with _
                    | ⟨_, _, _,
                      _⟩ <;> (dsimp only; (repeat split_ifs) <;> first | exact run2_set_pure_eq ..
                                                                       | exact run2_pure_eq ..)

private theorem gameRSessionTracked_kemFailCoreTracker_eq_trackHalted
    {St Msg RCoins C : Type} [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (F : ShaCompress) (K : MlKem) (sm : SMSchemeR SampledSessionKey St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) (A : Adversary St Msg (BitVec 512) C) :
    gameRSessionTracked (kemFailCoreTracker (St := St) (Msg := Msg) (C := C) F K) sm Δ qep cfg A =
      gameRTrackHalted sampledSessionPqrOf F K sm Δ qep cfg A := by
  have hT : transmitRSessionTracked (kemFailCoreTracker (St := St) (Msg := Msg) (C := C) F K) sm Δ qep cfg =
    transmitRTrackHalted F K sm Δ qep cfg := by
    apply QueryImpl.ext; rintro ⟨P, m, r⟩; funext s ⟨tr, hw⟩
    unfold transmitRSessionTracked transmitRTrackHalted kemFailCoreTracker
    dsimp only
    change StateT.run (StateT.run _ s) (tr, hw) = StateT.run (StateT.run _ s) (tr, hw)
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases !(cfg.sendOK s P) <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
    cases s.win <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
    simp only [StateT.run_bind, StateT.run_lift, liftM_state_run_c, map_eq_bind_pure_comp, bind_assoc,
      pure_bind, Function.comp_apply]
    congr 1; funext ⟨coins, bad⟩; rcases s.epMgmt Δ qep P bad with _ | s₁; · simp only [StateT.run_pure]
    rw [stateT_run2_bind, stateT_lift_run2, stateT_run2_bind, stateT_lift_run2]
    dsimp only [StateT.run, get, MonadState.get, getThe, MonadStateOf.get, StateT.get]
    simp only [pure_bind]
    cases (stepKemFailSend F K tr P coins).cand.isSome <;> rfl
  have hC : challRSessionTracked (kemFailCoreTracker (St := St) (Msg := Msg) (C := C) F K) sm Δ qep cfg =
    challRTrackHalted F K sm Δ qep cfg := by
    apply QueryImpl.ext; rintro ⟨P, m₀, m₁, r⟩; funext s ⟨tr, hw⟩
    unfold challRSessionTracked challRTrackHalted kemFailCoreTracker
    dsimp only
    change StateT.run (StateT.run _ s) (tr, hw) = StateT.run (StateT.run _ s) (tr, hw)
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases !(cfg.sendOK s P) <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
    cases s.win <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
    simp only [StateT.run_bind, StateT.run_lift, liftM_state_run_c, map_eq_bind_pure_comp, bind_assoc,
      pure_bind, Function.comp_apply]
    congr 1; funext ⟨coins, bad⟩; rcases s.epMgmt Δ qep P bad with _ | s₁; · simp only [StateT.run_pure]
    cases hch : (!s₁.safeCh Δ P || !cfg.base.challAllowedIn (s₁.epoch P))
    swap
    · simp only [hch, ↓reduceIte, StateT.run_pure]
    simp only [hch, Bool.false_eq_true, ↓reduceIte]
    rw [stateT_run2_bind, stateT_lift_run2, stateT_run2_bind, stateT_lift_run2]
    dsimp only [StateT.run, get, MonadState.get, getThe, MonadStateOf.get, StateT.get]
    simp only [pure_bind]
    cases (stepKemFailSend F K tr P coins).cand.isSome <;> rfl
  have hD : deliverRSessionTracked (kemFailCoreTracker (St := St) (Msg := Msg) (C := C) F K) sm cfg =
    deliverRTrackHalted F K sm cfg := by
    apply QueryImpl.ext; rintro ⟨Q, w⟩
    unfold deliverRSessionTracked deliverRTrackHalted kemFailCoreTracker
    simp only [deliverRM_smSchemeTrackState_eq_c]
    funext s ⟨tr, hw⟩
    change StateT.run (StateT.run _ s) (tr, hw) = StateT.run (StateT.run _ s) (tr, hw)
    simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_pure, liftStateT_run_state_c,
      map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    congr 1; funext ⟨res, _⟩; rcases res with _ | (_ | ⟨_, _, _⟩) <;> try rfl
    cases hidx :
      hw.reverse.findIdx? (fun wp => wp.1 == w && wp.2 == Q.other) <;>
        (dsimp only [StateT.run]; rw [hidx]; simp only [pure_bind]; rfl)
  have hImpl :
    oracleImplRSessionTracked (kemFailCoreTracker (St := St) (Msg := Msg) (C := C) F K) sm Δ qep cfg =
      oracleImplRTrackHalted F K sm Δ qep cfg := by
    unfold oracleImplRSessionTracked oracleImplRTrackHalted
    rw [hT, hC, hD, injectRM_smSchemeTrackState_eq_c]
  unfold gameRSessionTracked gameRTrackHalted
  refine congrArg (($ᵗ Bool : ProbComp Bool) >>= ·)
    (funext fun b => congrArg (($ᵗ SampledSessionKey : ProbComp SampledSessionKey) >>= ·) (funext fun k => ?_))
  dsimp only
  rw [hImpl]
  dsimp only [kemFailCoreTracker, initKemFailSessionTrack, sampledSessionPqrOf]
  rw [StateT.run_bind]
  generalize
    ((simulateQ
      ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (GameState St Msg C)
          (StateT (Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge.KemFailSessionTrack F C) ProbComp)) +
            oracleImplRTrackHalted F K sm Δ qep cfg) A).run (initState sm.sendPart k b)).run
              (initKemFailTrack F k.2.2, []) = p
  exact congrArg (p >>= ·) (funext fun ⟨⟨_, _⟩, _⟩ => rfl)

private theorem isQueryBoundP_or_add_c {ι : Type} {spec : OracleSpec ι} {α : Type}
    {p₁ p₂ p : ι → Prop} [DecidablePred p₁] [DecidablePred p₂] [DecidablePred p]
    (hsplit : ∀ t, p t → p₁ t ∨ p₂ t) {oa : OracleComp spec α} {n₁ n₂ : ℕ}
    (h₁ : oa.IsQueryBoundP p₁ n₁) (h₂ : oa.IsQueryBoundP p₂ n₂) : oa.IsQueryBoundP p (n₁ + n₂) := by
  induction oa using OracleComp.inductionOn generalizing n₁ n₂ with
  | pure _ => exact isQueryBoundP_pure _ _ _
  | query_bind t _ ih =>
    rw [isQueryBoundP_query_bind_iff] at h₁ h₂ ⊢
    refine ⟨?_, fun u => ?_⟩
    · by_cases hp : p t
      · rcases hsplit t hp with hp1 | hp2
        · exact Or.inr (by have := h₁.1.resolve_left (not_not.mpr hp1); omega)
        · exact Or.inr (by have := h₂.1.resolve_left (not_not.mpr hp2); omega)
      · exact Or.inl hp
    have k₁ := h₁.2 u
    have k₂ := h₂.2 u
    by_cases hp : p t
    · rcases hsplit t hp with hp1 | hp2
      · have _ := h₁.1.resolve_left (not_not.mpr hp1)
        simp only [hp1, ite_true] at k₁
        simpa only [hp, ite_true] using (ih u k₁ (k₂.mono (m := n₂) (by split <;> omega))).mono (by omega)
      · have _ := h₂.1.resolve_left (not_not.mpr hp2)
        simp only [hp2, ite_true] at k₂
        simpa only [hp, ite_true] using (ih u (k₁.mono (m := n₁) (by split <;> omega)) k₂).mono (by omega)
    · simp only [hp, ite_false]
      exact (ih u (k₁.mono (m := n₁) (by split <;> omega)) (k₂.mono (m := n₂) (by split <;> omega))).mono le_rfl

private theorem isGameQuery_bound_of_targetAdvPerInstanceBounded_c {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool} {b : SignalPqxdh.QueryBudget}
      {qStart : ℕ} {qs : ℕ → ℕ}
    (hB : TargetAdvPerInstanceBounded B b qStart qs) :
    B.IsQueryBoundP (isGameQuery (G := bhTargetGameSpec S ℓ (BitVec 512)))
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) := by
  rcases hB with ⟨_, _, _, hTot, _, _, hStart, hDr, _⟩
  exact isQueryBoundP_or_add_c
    (p₁ := fun q => bhClassifyTarget (fun _ => true) (fun _ => false) (fun _ => false) q =
      true ∨ bhClassifyTarget (fun _ => false) (fun _ => true) (fun _ => false) q = true)
    (p₂ := fun q => bhClassifyTarget (fun _ => false) (fun _ => false) (fun _ => true) q = true)
    (fun q hq => by
      rcases q with _ | ((_ | _) | ⟨_, _⟩)
      · exact absurd hq (by simp [isGameQuery])
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr rfl)
    (isQueryBoundP_or_add_c (fun _ hq => hq) hTot hStart) hDr

private theorem bhE2EHndlExp_boolBias_le_of_session
    {Pt : Type} (S : SignalPqxdh.Setup) (ℓ : ℕ) (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey →
      Option Pt) (encT : Pt → PublicKey) (qep : ℕ) (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
      (hB : TargetAdvPerInstanceBounded B b qStart qs) (bound : ℕ → Bool → ℝ≥0∞)
    (hSess : ∀ k < qStart, ∀ flip : Bool,
      let T := kemFailCoreTracker (St := GhostState Bytes) (Msg := Plain ℓ) (C := Bytes) C.F K
      let ki := pqxdhKeyIndImpl1KeyHndl S P
      let qTot := b.q_total + qStart + ∑ j ∈ Finset.range qStart, qs j
      𝒟[stageOneAsProbComp
        ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval1 (fun _ => B) () qTot false) >>=
        fun o => Prod.fst <$> gameRTrackHalted sampledSessionPqrOf C.F K
          (sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) o.1.idA o.1.idB) ℓ o.1.spkCoins)
          3 qep (configRefuseEarlyBobCorr decT encT)
            ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval2 o.2 flip qTot false)].boolBias ≤
              bound k flip) :
    let T := kemFailCoreTracker (St := GhostState Bytes) (Msg := Plain ℓ) (C := Bytes) C.F K
    let ki := pqxdhKeyIndImpl1KeyHndl S P
    let advK : SignalPqxdh.KeyIndAdversary S :=
      ⟨(bhHndlKindRedWithSessionTracked T P C K qep decT encT).eval (fun _ => B) ()⟩
    SignalPqxdh.QueryBounded advK (keyIndReductionBudget S qStart b) ∧
    𝒟[bhE2EHndlExpWithKiSessionTracked T true S P ki C K qep decT encT B].boolBias ≤
      2 * KeyInd1KeyHndlAdvantage S P advK + ∑ k ∈ Finset.range qStart, ⨆ flip : Bool, bound k flip := by
  intro T ki advK
  refine ⟨queryBounded_bhHndlKindRedWithSessionTracked T P C K qep decT encT b qStart qs B hB, ?_⟩
  let qTot := b.q_total + qStart + ∑ j ∈ Finset.range qStart, qs j
  refine (boolBias_bhE2EHndlExpWithKiSessionTracked_true_le T P C K qep decT encT B).trans
    (add_le_add le_rfl
      ((boolBias_bhE2EHndlExpWithKiSessionTracked_false_le_sum T P C K qep decT encT qStart qTot B hB.2.2.2.2.2.2.1
        (isGameQuery_bound_of_targetAdvPerInstanceBounded_c hB)).trans
      (Finset.sum_le_sum fun k hk => iSup_mono fun flip => ?_)))
  refine (congrArg (fun p => 𝒟[p].boolBias) (congrArg (_ >>= ·) (funext fun o => by
    rw [gameRSessionTracked_kemFailCoreTracker_eq_trackHalted]))).le.trans (hSess k (Finset.mem_range.mp hk) flip)

/-- **Multi-session HNDL composition theorem (adversary-explicit zero-DDH session bound with
real `corr-P` Forward Secrecy):**
For any FS-guarded model-target adversary `B` (`TargetFsGuarded (fun _ => false) B`,
`TargetAdvPerInstanceBounded B b qStart qs`) — permitting real `corr-P` corruptions on every
session under standard SM freshness rules while guarding post-compromise non-`corr` queries on
already-compromised instances — the tracker-halted HNDL model experiment bias is bounded by
`2 * KeyInd1KeyHndlAdvantage S P advK` (with `QueryBounded advK (keyIndReductionBudget S qStart b)`)
plus the `qStart`-session sum of `sessionHndlAdvantageBound` (using zero DDH / `CKA.advantage`
and zero `DeliverForge` / hidden-salt terms). -/
theorem bhE2EHndlExp_boolBias_le
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem)
    (hK_tot : MlKemEncaps1SucceedsOn64ByteHeaderAndSeeds K)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (qep : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hDh : Dh.Commutes) (hX : X25519RealizesDh C Dh encPt encT)
    (hdec : ∀ T, decT (encT T) = some T) (hdum : ∀ T, encT T ≠ dummyKey)
    (hz : ∀ x, Dh.dh x 0 = 0) (hD : ∀ k x, C.D k (C.E k x) = x) (hker : DhKerUniform Dh)
    (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32) (δ : ℝ≥0∞)
    (hδ : ∀ Q : Pt, 𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256))] {x | Dh.dh x Dh.base = Q} ≤ δ)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (hB : TargetAdvPerInstanceBounded B b qStart qs)
    (hFs : TargetFsGuarded (fun _ => false) B) :
    let T := kemFailCoreTracker (St := GhostState Bytes) (Msg := Plain ℓ) (C := Bytes) C.F K
    let ki := pqxdhKeyIndImpl1KeyHndl S P
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let advK : SignalPqxdh.KeyIndAdversary S :=
      ⟨(bhHndlKindRedWithSessionTracked T P C K qep decT encT).eval (fun _ => B) ()⟩
    SignalPqxdh.QueryBounded advK (keyIndReductionBudget S qStart b) ∧
    𝒟[bhE2EHndlExpWithKiSessionTracked T true S P ki C K qep decT encT B].boolBias ≤
      2 * KeyInd1KeyHndlAdvantage S P advK +
        ∑ k ∈ Finset.range qStart, ⨆ flip : Bool,
          sessionHndlAdvantageBound ℓ (v1SessionRedsHaltedRaw (Pt := Pt) ℓ)
            C K Dh encPt encT decT (min qep (qs k + 4)) (qs k) δ
            (stageOneAsProbComp
              ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval1
                (fun _ => B) () qTot false))
            (fun o => o.1.idA) (fun o => o.1.idB) (fun o => o.1.spkCoins)
            (fun o => (bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval2
              o.2 flip qTot false) :=
  by
  intro T ki qDR qTot advK
  exact bhE2EHndlExp_boolBias_le_of_session S ℓ P C K decT encT qep b qStart qs B hB
    (fun k flip => sessionHndlAdvantageBound ℓ (v1SessionRedsHaltedRaw (Pt := Pt) ℓ)
      C K Dh encPt encT decT (min qep (qs k + 4)) (qs k) δ
      (stageOneAsProbComp ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval1
        (fun _ => B) () qTot false))
      (fun o => o.1.idA) (fun o => o.1.idB) (fun o => o.1.spkCoins)
      (fun o => (bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval2 o.2 flip qTot false))
    fun k hk flip =>
      boolBias_gameRTrackHalted_hndl_le ℓ C K Dh encPt encT decT hK_tot.1 hD hℓ hDh hX hdec hdum
        hz hker qep (qs k) (hq32 k hk) δ hδ
        (stageOneAsProbComp ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval1
          (fun _ => B) () qTot false))
        (fun o => o.1.idA) (fun o => o.1.idB) (fun o => o.1.spkCoins)
        (fun o => (bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval2 o.2 flip qTot false)
        (fun _ ho =>
          makesAtMostQueries_bhHndlPrefixRed_eval2 T ki P C K qep decT encT b qStart qs B hB k hk qTot flip ho)
        (fun _ ho => smFsGuarded_bhHndlPrefixRed_eval2 T ki P C K qep decT encT B hFs k qTot flip ho)

/-- **Multi-session HNDL composition theorem (closed-form 7-primitive zero-DDH scalar bound,
parametric in `KeyInd1KeyHndlBoundAt` and adversary classes `cls`):**
Given any HNDL handshake bound `hHndlKi : KeyInd1KeyHndlBoundAt S P (keyIndReductionBudget S qStart b) ε_hndl`
(e.g. from `HNDL-PROOF-PQXDH`), symmetric/KDF primitive bounds
`SessHndlPrimitiveBounds C encPt ℓ cls E` over adversary classes `cls`, and membership of every
explicit multi-session reduction in `cls` (`MultiSessHndlRedsInClasses`), bounds
`bhE2EHndlExpWithKiSessionTracked` by `2 * ε_hndl advK + ∑ k < qStart, sessionHndlScalarBound ...`
with **zero DDH assumption** and **zero unbounded `∀ B` primitive quantifiers**, permitting real
`corr-P` Forward Secrecy (`TargetFsGuarded (fun _ => false) B`). -/
theorem bhE2EHndlExp_boolBias_le_scalar
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem)
    (hK_tot : MlKemEncaps1SucceedsOn64ByteHeaderAndSeeds K)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (qep : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hDh : Dh.Commutes) (hX : X25519RealizesDh C Dh encPt encT)
    (hdec : ∀ T, decT (encT T) = some T) (hdum : ∀ T, encT T ≠ dummyKey)
    (hz : ∀ x, Dh.dh x 0 = 0) (hD : ∀ k x, C.D k (C.E k x) = x) (hker : DhKerUniform Dh)
    (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32) (δ : ℝ≥0∞)
    (hδ : ∀ Q : Pt, 𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256))] {x | Dh.dh x Dh.base = Q} ≤ δ)
    (ε_hndl : SignalPqxdh.KeyIndAdversary S → ℝ≥0∞)
    (hHndlKi : KeyInd1KeyHndlBoundAt S P (keyIndReductionBudget S qStart b) ε_hndl)
    (cls : SessHndlAdvClasses Pt ℓ) (E : SessHndlInSecValues)
    (hE : SessHndlPrimitiveBounds C encPt ℓ cls E)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (hB : TargetAdvPerInstanceBounded B b qStart qs)
    (hFs : TargetFsGuarded (fun _ => false) B)
    (hCls : MultiSessHndlRedsInClasses ℓ (v1SessionRedsHaltedRaw (Pt := Pt) ℓ)
      S P C K Dh encPt encT decT qep b qStart qs B cls) :
    let T := kemFailCoreTracker (St := GhostState Bytes) (Msg := Plain ℓ) (C := Bytes) C.F K
    let ki := pqxdhKeyIndImpl1KeyHndl S P
    let advK : SignalPqxdh.KeyIndAdversary S :=
      ⟨(bhHndlKindRedWithSessionTracked T P C K qep decT encT).eval (fun _ => B) ()⟩
    𝒟[bhE2EHndlExpWithKiSessionTracked T true S P ki C K qep decT encT B].boolBias ≤
      2 * ε_hndl advK +
        ∑ k ∈ Finset.range qStart,
          sessionHndlScalarBound C Dh encPt (min qep (qs k + 4)) (qs k) δ E := by
  intro T ki advK
  obtain ⟨hQ, hLe⟩ := bhE2EHndlExp_boolBias_le S ℓ P C K hK_tot Dh encPt encT decT qep hℓ hDh hX
    hdec hdum hz hD hker b qStart qs hq32 δ hδ B hB hFs
  refine hLe.trans (add_le_add (mul_le_mul_of_nonneg_left (hHndlKi advK hQ) zero_le)
    (Finset.sum_le_sum fun k hk => iSup_le fun flip => ?_))
  exact sessionHndlAdvantageBound_le_scalar ℓ _ C K Dh encPt encT decT
    (min qep (qs k + 4)) (qs k) δ _ _ _ _ _ cls E hE (hCls k (Finset.mem_range.mp hk) flip)

/-- **Full-PCS Multi-Session HNDL-Handshake Composition Theorem:**
For an **arbitrary** model-target adversary `B` (`TargetAdvPerInstanceBounded B b qStart qs`, with
**zero** corruption restriction — unrestricted Double Ratchet `corr-P` with full FS and `Δ = 3`
PCS, while `.revealDhSecrets` remains enabled on the handshake phase!), bounds
`bhE2EHndlExpWithKiSessionTracked` by `2 * KeyInd1KeyHndlAdvantage S P advK` plus the
`qStart`-session full-PCS `sessionAdvantageBound`. -/
theorem bhE2EHndlFullPcsExp_boolBias_le
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem)
    (hK_tot : MlKemEncaps1SucceedsOn64ByteHeaderAndSeeds K)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (qep : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hDh : Dh.Commutes) (hX : X25519RealizesDh C Dh encPt encT)
    (hdec : ∀ T, decT (encT T) = some T) (hdum : ∀ T, encT T ≠ dummyKey)
    (hz : ∀ x, Dh.dh x 0 = 0) (hD : ∀ k x, C.D k (C.E k x) = x) (hker : DhKerUniform Dh)
    (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32) (δ : ℝ≥0∞)
    (hδ : ∀ Q : Pt, 𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256))] {x | Dh.dh x Dh.base = Q} ≤ δ)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (hB : TargetAdvPerInstanceBounded B b qStart qs) :
    let T := kemFailCoreTracker (St := GhostState Bytes) (Msg := Plain ℓ) (C := Bytes) C.F K
    let ki := pqxdhKeyIndImpl1KeyHndl S P
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let advK : SignalPqxdh.KeyIndAdversary S :=
      ⟨(bhHndlKindRedWithSessionTracked T P C K qep decT encT).eval (fun _ => B) ()⟩
    SignalPqxdh.QueryBounded advK (keyIndReductionBudget S qStart b) ∧
    𝒟[bhE2EHndlExpWithKiSessionTracked T true S P ki C K qep decT encT B].boolBias ≤
      2 * KeyInd1KeyHndlAdvantage S P advK +
        ∑ k ∈ Finset.range qStart, ⨆ flip : Bool,
          sessionAdvantageBound ℓ (v1SessionRedsHaltedClamped (Pt := Pt) ℓ)
            C K Dh encPt encT decT qep (qs k) δ
            (stageOneAsProbComp
              ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval1
                (fun _ => B) () qTot false))
            (fun o => o.1.idA) (fun o => o.1.idB) (fun o => o.1.spkCoins)
            (fun o => (bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval2
              o.2 flip qTot false) :=
  by
  intro T ki qDR qTot advK
  exact bhE2EHndlExp_boolBias_le_of_session S ℓ P C K decT encT qep b qStart qs B hB
    (fun k flip => sessionAdvantageBound ℓ (v1SessionRedsHaltedClamped (Pt := Pt) ℓ)
      C K Dh encPt encT decT qep (qs k) δ
      (stageOneAsProbComp ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval1
        (fun _ => B) () qTot false))
      (fun o => o.1.idA) (fun o => o.1.idB) (fun o => o.1.spkCoins)
      (fun o => (bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval2 o.2 flip qTot false))
    fun k hk flip =>
      boolBias_gameRTrackHalted_session_le ℓ C K Dh encPt encT decT hK_tot.1 hD hℓ hDh hX hdec hdum
        hz hker qep (qs k) (hq32 k hk) δ hδ
        (stageOneAsProbComp ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval1
          (fun _ => B) () qTot false))
        (fun o => o.1.idA) (fun o => o.1.idB) (fun o => o.1.spkCoins)
        (fun o => (bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval2 o.2 flip qTot false)
        (fun _ ho =>
          makesAtMostQueries_bhHndlPrefixRed_eval2 T ki P C K qep decT encT b qStart qs B hB k hk qTot flip ho)

end SessionBridge

end Computational.Proofs.Hndl.CompCli.Composition
