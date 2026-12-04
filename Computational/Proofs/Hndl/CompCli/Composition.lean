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
open CryptoGames.CellForgery (run_simulateQ_query_bind)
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

private def bhHndlKiNoOpkRefused (ims : List (CryptoVerification.E2E.ModelDriverInstanceMeta S))
    (kq : SignalPqxdh.KeyIndQuery S) : Bool :=
  bhKiRefusedByInstMeta ims kq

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
    show ((query (spec := unifSpec) t >>= fun u => pure (u, st)) >>= fun y =>
        (simulateQ (keyIndFullImplWith S ki)
          (simulateQ (bhFwdU (G := SignalPqxdh.keyIndSpec S)) (m y.1))).run y.2) =
      ((query (spec := unifSpec) t >>= m) >>= fun a => pure (a, st))
    simp only [bind_assoc, pure_bind]
    exact bind_congr fun u => ih u st

private theorem simulateQ_keyIndFullImplWith_query_inr
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (kq : SignalPqxdh.KeyIndQuery S) :
    simulateQ (keyIndFullImplWith S ki)
      (liftM ((unifSpec + SignalPqxdh.keyIndSpec S).query (.inr kq)) :
        OracleComp (unifSpec + SignalPqxdh.keyIndSpec S) _) =
    ki kq :=
  QueryImpl.simulateQ_add_query_right _ _ kq

private theorem bhE2EStepLocalSmSessionTracked_eq_tracked_comp :
    bhE2EStepLocalSmSessionTracked (S := S) T C K qep decT encT =
      bhE2EStepLocalSmTracked T.init
        (fun d => oracleImplRSessionTracked T
          (sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K)
            d.idA d.idB) ℓ d.spkCoins)
          (2 + 1) qep (configRefuseEarlyBobCorr decT encT)) := by
  funext σH i q
  unfold bhE2EStepLocalSmSessionTracked bhE2EStepLocalSmTracked
  rcases σH with ⟨σ, tracks⟩; dsimp only
  split_ifs
  · rfl
  · cases σ.insts[i]? <;> cases σ.instMeta[i]? <;> rfl

private theorem bhE2EHndlDrvImpl_run_inl (n : ℕ) (σH : BHE2EDrvStateTracked τ S ℓ) :
    (bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT (.inl n)).run σH =
      ((query (spec := unifSpec) n : ProbComp (Fin (n + 1))) >>= fun u => pure (u, σH)) := rfl

private theorem bhE2EHndlDrvImpl_run_ki (kq : SignalPqxdh.KeyIndQuery S)
    (σH : BHE2EDrvStateTracked τ S ℓ) :
    (bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT (.inr (.inl (.inl kq)))).run σH =
      if !bhHndlDrvKiQueryOk P σH.1.toModelDriverBase kq then pure (.noneResp, σH)
      else if bhHndlKiNoOpkRefused σH.1.instMeta kq then pure (.noneResp, σH)
      else ((ki kq).run σH.1.st >>= fun p =>
        pure (p.1, (bhE2EMirror { σH.1 with st := p.2 } kq p.1, σH.2))) := by
  unfold bhE2EHndlDrvImplWithSessionTracked bhHndlKiNoOpkRefused
  cases h : bhHndlDrvKiQueryOk P σH.1.toModelDriverBase kq
  · simp only [h, Bool.not_false, ↓reduceIte, StateT.run_bind, StateT.run_get, StateT.run_pure,
      pure_bind]
  · cases hRef : bhKiRefusedByInstMeta σH.1.instMeta kq <;>
      simp only [h, hRef, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
        StateT.run_get, StateT.run_pure, stateT_run_liftM, StateT.run_set, bind_assoc, pure_bind]

private theorem bhE2EHndlDrvImpl_run_startDR (sid : SignalPqxdh.SessionId S)
    (σH : BHE2EDrvStateTracked τ S ℓ) :
    (bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT
        (.inr (.inl (.inr (.startDR sid))))).run σH =
      bhE2ELocalStartSessionTracked T.init ki C K (some σH.1.b) σH sid := by
  unfold bhE2EHndlDrvImplWithSessionTracked
  simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, stateT_run_liftM, StateT.run_set,
    bind_assoc, pure_bind, Prod.mk.eta, bind_pure]

private theorem bhE2EHndlDrvImpl_run_sm (i : ℕ)
    (sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    (σH : BHE2EDrvStateTracked τ S ℓ) :
    (bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT (.inr (.inr ⟨i, sq⟩))).run σH =
      (bhE2EStepLocalSmSessionTracked T C K qep decT encT σH i sq >>= fun p =>
        pure (bhUnpackSmResp sq p.1, p.2)) := by
  unfold bhE2EHndlDrvImplWithSessionTracked
  simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, stateT_run_liftM, StateT.run_set,
    bind_assoc, pure_bind]

private theorem bhHndlKindHandle_impl_run_ki (kq : SignalPqxdh.KeyIndQuery S)
    (σH : BHE2EDrvStateTracked τ S ℓ) :
    ((bhShallowImplOfHandle bhTargetQenc bhTargetRdec
      (bhHndlKindHandleWithSessionTracked T P C K qep decT encT) (.inr (.inl (.inl kq)))).run σH) =
      (if !bhHndlDrvKiQueryOk P σH.1.toModelDriverBase kq then pure (.noneResp, σH)
      else if bhHndlKiNoOpkRefused σH.1.instMeta kq then pure (.noneResp, σH)
      else (liftM ((unifSpec + SignalPqxdh.keyIndSpec S).query (.inr kq)) :
        OracleComp (unifSpec + SignalPqxdh.keyIndSpec S) _) >>= fun kr =>
        pure (kr, (bhE2EMirror σH.1 kq kr, σH.2))) := by
  dsimp [bhShallowImplOfHandle, bhHndlKindHandleWithSessionTracked, bhTargetQenc, bhTargetRdec,
    bhHndlKiNoOpkRefused]
  cases bhHndlDrvKiQueryOk P σH.1.toModelDriverBase kq
  · simp only [Bool.not_false, ↓reduceIte, pure_bind]
  · by_cases hRef : bhKiRefusedByInstMeta σH.1.instMeta kq = true
    · simp only [hRef, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind]
    · simp only [Bool.eq_false_iff.mpr hRef, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        bind_assoc, pure_bind]

private theorem bhHndlKindHandle_impl_run_startDR (sid : SignalPqxdh.SessionId S)
    (σH : BHE2EDrvStateTracked τ S ℓ) :
    ((bhShallowImplOfHandle bhTargetQenc bhTargetRdec
      (bhHndlKindHandleWithSessionTracked T P C K qep decT encT)
      (.inr (.inl (.inr (.startDR sid))))).run σH) =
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
          let tracks' := match idx? with
            | some _ => σH.2 ++ [T.init (bhKeySOf dk ac)]
            | none => σH.2
          pure (idx?, (σ', tracks'))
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
      simp only [bind_assoc, pure_bind]
      refine bind_congr fun kr2 => bind_congr fun ac => ?_
      cases (bhE2EFinishStartSpk C K (some σH.1.b) σH.1 sid (.drKeyResp dk) kr2 ac).1 <;> rfl
    | _ => simp only [pure_bind]

private theorem bhHndlKindHandle_impl_run_sm (i : ℕ)
    (sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    (σH : BHE2EDrvStateTracked τ S ℓ) :
    ((bhShallowImplOfHandle bhTargetQenc bhTargetRdec
      (bhHndlKindHandleWithSessionTracked T P C K qep decT encT) (.inr (.inr ⟨i, sq⟩))).run σH) =
      (bhLiftP (G := SignalPqxdh.keyIndSpec S)
        (bhE2EStepLocalSmSessionTracked T C K qep decT encT σH i sq) >>=
        fun p => pure (bhUnpackSmResp sq p.1, p.2)) := by
  dsimp [bhShallowImplOfHandle, bhHndlKindHandleWithSessionTracked, bhTargetQenc, bhTargetRdec]
  simp only [bind_assoc, pure_bind]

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
  have hG : bhE2EGuard { σ with st := st' } sid = bhE2EGuard σ sid := rfl
  rw [hG]
  cases bhE2EGuard σ sid with
  | none => rfl
  | some val =>
    rcases val with ⟨_, _, ⟨_, _⟩⟩
    cases kr1 <;> cases kr2 <;> try rfl
    dsimp only; split_ifs <;> rfl

private theorem bhE2EFinishStartSpk_st_eq_c (bMode? : Option Bool) (σ : BHE2EDrvState S ℓ)
    (sid : SignalPqxdh.SessionId S) (kr1 kr2 : SignalPqxdh.KeyIndResponse) (ac : BitVec 256) :
    (bhE2EFinishStartSpk C K bMode? σ sid kr1 kr2 ac).2.st = σ.st := by
  unfold bhE2EFinishStartSpk
  cases bhE2EGuard σ sid with
  | none => rfl
  | some val =>
    rcases val with ⟨_, _, ⟨_, _⟩⟩
    cases kr1 <;> cases kr2 <;> try rfl
    dsimp only; split_ifs <;> rfl

private theorem bhE2EFinishStartSpk_b_eq_c (bMode? : Option Bool) (σ : BHE2EDrvState S ℓ)
    (sid : SignalPqxdh.SessionId S) (kr1 kr2 : SignalPqxdh.KeyIndResponse) (ac : BitVec 256) :
    { (bhE2EFinishStartSpk C K bMode? σ sid kr1 kr2 ac).2 with b := σ.b } =
      (bhE2EFinishStartSpk C K bMode? σ sid kr1 kr2 ac).2 := by
  unfold bhE2EFinishStartSpk
  cases bhE2EGuard σ sid with
  | none => rfl
  | some val =>
    rcases val with ⟨_, _, ⟨_, _⟩⟩
    cases kr1 <;> cases kr2 <;> try rfl
    dsimp only; split_ifs <;> rfl

private theorem simulateQ_bhHndlKindRed_impl_step
    (q : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain)
    (σH : BHE2EDrvStateTracked τ S ℓ) :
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
    refine ⟨?_, ?_⟩
    · change (simulateQ (keyIndFullImplWith S ki)
          (bhFwdU (G := SignalPqxdh.keyIndSpec S) n >>= fun u =>
            pure (u, ({ σ with st := bhKindDummySt S }, logs)))).run σ.st = _
      rw [bhE2EHndlDrvImpl_run_inl]
      simp only [bhFwdU, simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure,
        map_eq_bind_pure_comp, Function.comp_def]
      rfl
    · rw [bhE2EHndlDrvImpl_run_inl]
      simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  | .inr (.inl (.inl kq)) =>
    refine ⟨?_, ?_⟩
    · rw [bhHndlKindHandle_impl_run_ki, bhE2EHndlDrvImpl_run_ki]
      dsimp only
      cases bhHndlDrvKiQueryOk P σ.toModelDriverBase kq
      · simp only [Bool.not_false, ↓reduceIte, simulateQ_pure, StateT.run_pure,
          map_eq_bind_pure_comp, Function.comp_def, pure_bind]
      · cases bhHndlKiNoOpkRefused σ.instMeta kq
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            bind_assoc, pure_bind, simulateQ_bind, StateT.run_bind,
            simulateQ_keyIndFullImplWith_query_inr, simulateQ_pure, StateT.run_pure,
            map_eq_bind_pure_comp, Function.comp_def, bhE2EMirror_with_st_comp]
          rfl
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, simulateQ_pure, StateT.run_pure,
            map_eq_bind_pure_comp, Function.comp_def, pure_bind]
    · rw [bhE2EHndlDrvImpl_run_ki]
      dsimp only
      cases bhHndlDrvKiQueryOk P σ.toModelDriverBase kq
      · simp only [Bool.not_false, ↓reduceIte, map_eq_bind_pure_comp, Function.comp_def, pure_bind]
      · cases bhHndlKiNoOpkRefused σ.instMeta kq
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
          rfl
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            map_eq_bind_pure_comp, Function.comp_def, pure_bind]
  | .inr (.inl (.inr (.startDR sid))) =>
    refine ⟨?_, ?_⟩
    · rw [bhHndlKindHandle_impl_run_startDR, bhE2EHndlDrvImpl_run_startDR]
      unfold bhE2ELocalStartSessionTracked
      dsimp only
      have hG_st : bhE2EGuard { σ with st := bhKindDummySt S } sid = bhE2EGuard σ sid := rfl
      rw [hG_st]
      cases bhE2EGuard σ sid with
      | none =>
        simp only [simulateQ_pure, StateT.run_pure, map_eq_bind_pure_comp, Function.comp_def,
          pure_bind]
      | some val =>
        rcases val with ⟨hdr, bnd, ⟨u, j⟩⟩
        simp only [bind_assoc, simulateQ_bind, StateT.run_bind,
          simulateQ_keyIndFullImplWith_query_inr, map_eq_bind_pure_comp, Function.comp_def]
        refine bind_congr fun p1 => ?_
        cases p1 with
        | mk kr1 st1 =>
          cases kr1 with
          | drKeyResp dk =>
            simp only [bind_assoc, pure_bind, simulateQ_bind, StateT.run_bind,
              simulateQ_keyIndFullImplWith_query_inr, simulateQ_keyIndFullImplWith_bhLiftP_run,
              simulateQ_pure, StateT.run_pure]
            refine bind_congr fun p2 => bind_congr fun ac => congrArg pure ?_
            have hFin := bhE2EFinishStartSpk_with_st_c C K (some σ.b)
              { σ with st := p2.2 } (bhKindDummySt S) sid (.drKeyResp dk) p2.1 ac
            have hSt2 := bhE2EFinishStartSpk_st_eq_c C K (some σ.b)
              { σ with st := p2.2 } sid (.drKeyResp dk) p2.1 ac
            dsimp only at hFin hSt2 ⊢
            rw [hFin, hSt2]
            cases (bhE2EFinishStartSpk C K (some σ.b) { σ with st := p2.2 } sid (.drKeyResp dk) p2.1 ac).1 <;> rfl
          | _ =>
            simp only [simulateQ_pure, StateT.run_pure, pure_bind]
    · rw [bhE2EHndlDrvImpl_run_startDR]
      unfold bhE2ELocalStartSessionTracked
      dsimp only
      cases bhE2EGuard σ sid with
      | none =>
        simp only [map_eq_bind_pure_comp, Function.comp_def, pure_bind]
      | some val =>
        rcases val with ⟨hdr, bnd, ⟨u, j⟩⟩
        simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc]
        refine bind_congr fun p1 => ?_
        cases p1 with
        | mk kr1 st1 =>
          cases kr1 with
          | drKeyResp dk =>
            simp only [bind_assoc, pure_bind]
            refine bind_congr fun p2 => bind_congr fun ac => congrArg pure ?_
            have hB := bhE2EFinishStartSpk_b_eq_c C K (some σ.b)
              { σ with st := p2.2 } sid (.drKeyResp dk) p2.1 ac
            dsimp only at hB ⊢
            exact Prod.ext rfl (Prod.ext hB rfl)
          | _ => simp only [pure_bind]
  | .inr (.inr ⟨i, sq⟩) =>
    refine ⟨?_, ?_⟩
    · rw [bhHndlKindHandle_impl_run_sm, bhE2EHndlDrvImpl_run_sm]
      simp only [bind_assoc, pure_bind, simulateQ_bind, StateT.run_bind,
        simulateQ_keyIndFullImplWith_bhLiftP_run, simulateQ_pure, StateT.run_pure,
        bhE2EStepLocalSmSessionTracked_eq_tracked_comp]
      have hDummy := bhE2EStepLocalSmTracked_with_st T.init
        (fun d => oracleImplRSessionTracked T
          (sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K)
            d.idA d.idB) ℓ d.spkCoins) (2 + 1) qep (configRefuseEarlyBobCorr decT encT))
        (σ, logs) (bhKindDummySt S) i sq
      have hSelf := (bhE2EStepLocalSmTracked_with_st T.init
        (fun d => oracleImplRSessionTracked T
          (sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K)
            d.idA d.idB) ℓ d.spkCoins) (2 + 1) qep (configRefuseEarlyBobCorr decT encT))
        (σ, logs) σ.st i sq).symm
      dsimp only at hDummy hSelf ⊢
      rw [hDummy, ← hSelf]
      simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    · rw [bhE2EHndlDrvImpl_run_sm, bhE2EStepLocalSmSessionTracked_eq_tracked_comp]
      have hB := bhE2EStepLocalSmTracked_preserves_b T.init
        (fun d => oracleImplRSessionTracked T
          (sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K)
            d.idA d.idB) ℓ d.spkCoins) (2 + 1) qep (configRefuseEarlyBobCorr decT encT))
        (σ, logs) i sq
      conv_rhs => rw [← hB]
      simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]

private theorem simulateQ_bhHndlKindRed_impl_run {α : Type}
    (oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) α)
    (σH : BHE2EDrvStateTracked τ S ℓ) :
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
  | pure x =>
    simp only [simulateQ_pure, StateT.run_pure, map_eq_bind_pure_comp, Function.comp_def, pure_bind]
    exact ⟨trivial, trivial⟩
  | query_bind q mx ih =>
    have ⟨hStep, hStepB⟩ := simulateQ_bhHndlKindRed_impl_step T P ki C K qep decT encT q σH
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map]
    refine ⟨?_, ?_⟩
    · rw [hStep]
      simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
      refine bind_congr fun ⟨r, σH'⟩ => ?_
      simpa only [map_eq_bind_pure_comp, Function.comp_def] using (ih r σH').1
    · conv_lhs => rw [← hStepB]
      conv_rhs => rw [← hStepB]
      simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
      refine bind_congr fun ⟨r, σH'⟩ => ?_
      have hih := (ih r ({ σH'.1 with b := σH.1.b }, σH'.2)).2
      simpa only [map_eq_bind_pure_comp, Function.comp_def] using hih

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
      if !allTestedSessionsFreshHndl P finalSt then
        let coin ← $ᵗ Bool
        return coin
      else
        return (w == secb)] =
    𝒟[do
      let z ← bhE2EHndlExpWithKiSessionTracked T secb S P ki C K qep decT encT B
      return (secb == z)] := by
  unfold bhE2EHndlExpWithKiSessionTracked
  dsimp only [BhShallowRed.eval, bhHndlKindRedWithSessionTracked]
  simp only [bind_assoc, pure_bind, simulateQ_bind, StateT.run_bind,
    simulateQ_keyIndFullImplWith_bhLiftP_run, simulateQ_pure, StateT.run_pure]
  refine evalDist_bind_congr ($ᵗ Bool) _ _ fun b => ?_
  let σH0 : BHE2EDrvStateTracked τ S ℓ := ({ b := b, st := SignalPqxdh.KeyIndState.empty S secb }, [])
  have hInit : (({ b := b } : BHE2EDrvState S ℓ), ([] : List τ)) =
      ({ σH0.1 with st := bhKindDummySt S }, σH0.2) := rfl
  have ⟨hRun, hRunB⟩ := simulateQ_bhHndlKindRed_impl_run T P ki C K qep decT encT B σH0
  rw [hInit]
  change 𝒟[(simulateQ (keyIndFullImplWith S ki)
        ((simulateQ (bhShallowImplOfHandle bhTargetQenc bhTargetRdec
          (bhHndlKindHandleWithSessionTracked T P C K qep decT encT)) B).run
          ({ σH0.1 with st := bhKindDummySt S }, σH0.2))).run σH0.1.st >>=
      fun x =>
        if !allTestedSessionsFreshHndl P x.2 then $ᵗ Bool >>= fun coin => pure coin
        else pure ((x.1.1 == x.1.2.1.b || bhE2EDrvWon x.1.2.1 x.1.2.1.b) == secb)] =
    𝒟[(simulateQ (bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT) B).run σH0 >>=
      fun x =>
        (if !allTestedSessionsFreshHndl P x.2.1.st then $ᵗ Bool
          else pure (x.1 == b || bhE2EDrvWon x.2.1 b)) >>= fun z => pure (secb == z)]
  rw [hRun, ← hRunB]
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  refine evalDist_bind_congr
      ((simulateQ (bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT) B).run σH0)
      _ _ fun ⟨b', σH'⟩ => ?_
  have hSt : ({ σH'.1 with b := σH0.1.b } : BHE2EDrvState S ℓ).st = σH'.1.st := rfl
  have hB : ({ σH'.1 with b := σH0.1.b, st := bhKindDummySt S } : BHE2EDrvState S ℓ).b = b := rfl
  have hWon1 : bhE2EDrvWon ({ σH'.1 with b := σH0.1.b, st := bhKindDummySt S } : BHE2EDrvState S ℓ) b =
      bhE2EDrvWon σH'.1 b := rfl
  have hWon2 : bhE2EDrvWon ({ σH'.1 with b := σH0.1.b } : BHE2EDrvState S ℓ) b =
      bhE2EDrvWon σH'.1 b := rfl
  dsimp only
  rw [hSt, hB, hWon1, hWon2]
  by_cases hClean : allTestedSessionsFreshHndl P σH'.1.st = true
  · simp [hClean, Bool.beq_comm]
  · have hNotClean : (!allTestedSessionsFreshHndl P σH'.1.st) = true := by
      cases hc : allTestedSessionsFreshHndl P σH'.1.st <;> simp_all
    simp only [hNotClean, ↓reduceIte, bind_pure]
    exact (evalDist_uniformBool_beq_hndl secb).symm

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
      KeyInd1KeyHndlAdvantage S P
          ⟨(bhHndlKindRedWithSessionTracked T P C K qep decT encT).eval (fun _ => B) ()⟩ =
        𝒟[bhE2EHndlExpWithKiSessionTracked T true S P (pqxdhKeyIndImpl1KeyHndl S P)
            C K qep decT encT B].boolDist
          𝒟[bhE2EHndlExpWithKiSessionTracked T false S P (pqxdhKeyIndImpl1KeyHndl S P)
            C K qep decT encT B] := by
    show 𝒟[pqxdhKeyInd1KeyHndlExpForHandshake S P (pqxdhKeyIndImpl1KeyHndl S P)
        ⟨(bhHndlKindRedWithSessionTracked T P C K qep decT encT).eval (fun _ => B) ()⟩].boolBias = _
    have hExp :
        𝒟[pqxdhKeyInd1KeyHndlExpForHandshake S P (pqxdhKeyIndImpl1KeyHndl S P)
            ⟨(bhHndlKindRedWithSessionTracked T P C K qep decT encT).eval (fun _ => B) ()⟩] =
        𝒟[do
          let secb ← $ᵗ Bool
          let z ← if secb then
              bhE2EHndlExpWithKiSessionTracked T true S P (pqxdhKeyIndImpl1KeyHndl S P)
                C K qep decT encT B
            else
              bhE2EHndlExpWithKiSessionTracked T false S P (pqxdhKeyIndImpl1KeyHndl S P)
                C K qep decT encT B
          return (secb == z)] := by
      unfold pqxdhKeyInd1KeyHndlExpForHandshake
      refine evalDist_bind_congr ($ᵗ Bool) _ _ fun secb => ?_
      cases secb
      · exact evalDist_bhHndlKindRed_branch T P (pqxdhKeyIndImpl1KeyHndl S P) C K qep decT encT false B
      · exact evalDist_bhHndlKindRed_branch T P (pqxdhKeyIndImpl1KeyHndl S P) C K qep decT encT true B
    rw [hExp, evalDist_boolBias_bind_uniformBool]
  rw [hAdv, add_comm]
  exact CryptoGames.SM.Construction.boolBias_le_add_two_mul_boolDist _ _

/-! ### Query budget for `bhHndlKindRedWithSessionTracked` -/

private theorem isQueryBoundP_bhFwdU_gen {ι : Type} {G : OracleSpec ι}
    {P_tgt : (unifSpec + G).Domain → Prop} [DecidablePred P_tgt]
    (hInl : ∀ n, ¬ P_tgt (.inl n)) (n : ℕ) :
    (bhFwdU (G := G) n).IsQueryBoundP P_tgt 0 :=
  (isQueryBoundP_query_iff (spec := unifSpec + G) P_tgt (.inl n) 0).2 (fun h => absurd h (hInl n))

private theorem isQueryBoundP_bhLiftP_gen {ι α : Type} {G : OracleSpec ι}
    {P_tgt : (unifSpec + G).Domain → Prop} [DecidablePred P_tgt]
    (hInl : ∀ n, ¬ P_tgt (.inl n)) (p : ProbComp α) :
    (bhLiftP (G := G) p).IsQueryBoundP P_tgt 0 := by
  unfold bhLiftP
  induction p using OracleComp.inductionOn with
  | pure _ => simp [simulateQ_pure]
  | query_bind n mx ih =>
    rw [simulateQ_query_bind]
    exact (isQueryBoundP_bind (isQueryBoundP_bhFwdU_gen hInl n) (fun u _ => ih u)).mono (by omega)

private theorem isQueryBoundP_simulateQ_shallow_weighted
    {ι κ Q R St α : Type} {T_spec : OracleSpec ι} {G : OracleSpec κ}
    (qenc : G.Domain → Q) (rdec : (t : G.Domain) → R → G.Range t)
    (h : St → Q → OracleComp (unifSpec + T_spec) (R × St))
    {P_tgt : (unifSpec + T_spec).Domain → Prop} [DecidablePred P_tgt]
    (hInl : ∀ n, ¬ P_tgt (.inl n))
    {p₁ p₂ : κ → Bool} {c₁ c₂ : ℕ}
    (hstep : ∀ t s, (h s (qenc t)).IsQueryBoundP P_tgt
      (c₁ * (if p₁ t then 1 else 0) + c₂ * (if p₂ t then 1 else 0))) :
    ∀ {oa : OracleComp (unifSpec + G) α} {n₁ n₂ : ℕ},
      oa.IsQueryBoundP (fun x => Sum.elim (fun _ => false) p₁ x = true) n₁ →
      oa.IsQueryBoundP (fun x => Sum.elim (fun _ => false) p₂ x = true) n₂ →
      ∀ s, ((simulateQ (bhShallowImplOfHandle qenc rdec h) oa).run s).IsQueryBoundP
        P_tgt (c₁ * n₁ + c₂ * n₂) := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure _ =>
    intro n₁ n₂ _ _ s; simp [simulateQ_pure, StateT.run_pure]
  | query_bind q mx ih =>
    intro n₁ n₂ h1 h2 s
    rw [isQueryBoundP_query_bind_iff] at h1 h2
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map]
    cases q with
    | inl n =>
      change (bhFwdU (G := T_spec) n >>= fun u =>
        (simulateQ (bhShallowImplOfHandle qenc rdec h) (mx u)).run s).IsQueryBoundP
          P_tgt (c₁ * n₁ + c₂ * n₂)
      exact (isQueryBoundP_bind (isQueryBoundP_bhFwdU_gen hInl n) fun u _ =>
        ih u (by simpa using h1.2 u) (by simpa using h2.2 u) s).mono (by omega)
    | inr t =>
      change ((h s (qenc t) >>= fun p => pure (rdec t p.1, p.2)) >>= fun p =>
        (simulateQ (bhShallowImplOfHandle qenc rdec h) (mx p.1)).run p.2).IsQueryBoundP
          P_tgt (c₁ * n₁ + c₂ * n₂)
      rw [bind_assoc]
      have h1_step : c₁ * (if p₁ t then 1 else 0) + c₁ * (if p₁ t then n₁ - 1 else n₁) ≤ c₁ * n₁ := by
        cases hp1 : p₁ t
        · simp
        · have hpos : 0 < n₁ := h1.1.resolve_left (by simp [hp1])
          have : 1 + (n₁ - 1) = n₁ := by omega
          exact le_of_eq (calc c₁ * 1 + c₁ * (n₁ - 1) = c₁ * (1 + (n₁ - 1)) := (Nat.mul_add _ _ _).symm
            _ = c₁ * n₁ := by rw [this])
      have h2_step : c₂ * (if p₂ t then 1 else 0) + c₂ * (if p₂ t then n₂ - 1 else n₂) ≤ c₂ * n₂ := by
        cases hp2 : p₂ t
        · simp
        · have hpos : 0 < n₂ := h2.1.resolve_left (by simp [hp2])
          have : 1 + (n₂ - 1) = n₂ := by omega
          exact le_of_eq (calc c₂ * 1 + c₂ * (n₂ - 1) = c₂ * (1 + (n₂ - 1)) := (Nat.mul_add _ _ _).symm
            _ = c₂ * n₂ := by rw [this])
      have hSum_step :
          (c₁ * (if p₁ t then 1 else 0) + c₂ * (if p₂ t then 1 else 0)) +
          (c₁ * (if p₁ t then n₁ - 1 else n₁) + c₂ * (if p₂ t then n₂ - 1 else n₂)) ≤
          c₁ * n₁ + c₂ * n₂ := by omega
      refine (isQueryBoundP_bind (hstep t s) fun p _ => ?_).mono hSum_step
      simp only [pure_bind]
      have hk1 : (mx (rdec t p.1)).IsQueryBoundP
          (fun x => Sum.elim (fun _ => false) p₁ x = true)
          (if p₁ t then n₁ - 1 else n₁) := by
        cases hp1 : p₁ t <;> simpa [hp1] using h1.2 (rdec t p.1)
      have hk2 : (mx (rdec t p.1)).IsQueryBoundP
          (fun x => Sum.elim (fun _ => false) p₂ x = true)
          (if p₂ t then n₂ - 1 else n₂) := by
        cases hp2 : p₂ t <;> simpa [hp2] using h2.2 (rdec t p.1)
      exact ih (rdec t p.1) hk1 hk2 p.2

private theorem isQueryBoundP_min_local {ι α : Type} {spec : OracleSpec ι}
    {p : ι → Prop} [DecidablePred p] {oa : OracleComp spec α} {n₁ n₂ : ℕ}
    (h1 : oa.IsQueryBoundP p n₁) (h2 : oa.IsQueryBoundP p n₂) :
    oa.IsQueryBoundP p (min n₁ n₂) := by
  by_cases hle : n₁ ≤ n₂
  · rwa [Nat.min_eq_left hle]
  · rwa [Nat.min_eq_right (Nat.le_of_not_le hle)]

private theorem isQueryBoundP_false_zero {ι α : Type} {spec : OracleSpec ι}
    (oa : OracleComp spec α) :
    oa.IsQueryBoundP (fun _ => false = true) 0 := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind t mx ih =>
    rw [isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl (by simp), fun u => by simp⟩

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
  have hStartMin : B.IsQueryBoundP
      (fun q => bhClassifyTarget (fun _ => false) (fun _ => true) (fun _ => false) q = true)
      (min qStart S.N_send_tot) := isQueryBoundP_min_local hStartQ hStartN
  have hEvalOf : ∀ (P_tgt : (unifSpec + SignalPqxdh.keyIndSpec S).Domain → Prop)
      [DecidablePred P_tgt] (hInl : ∀ n, ¬ P_tgt (.inl n))
      (p₁ p₂ : (bhTargetGameSpec S ℓ (BitVec 512)).Domain → Bool) (c₁ c₂ n₁ n₂ : ℕ),
      B.IsQueryBoundP (fun x => Sum.elim (fun _ => false) p₁ x = true) n₁ →
      B.IsQueryBoundP (fun x => Sum.elim (fun _ => false) p₂ x = true) n₂ →
      (∀ t s, (bhHndlKindHandleWithSessionTracked T P C K qep decT encT s (bhTargetQenc t)).IsQueryBoundP
        P_tgt (c₁ * (if p₁ t then 1 else 0) + c₂ * (if p₂ t then 1 else 0))) →
      ((bhHndlKindRedWithSessionTracked T P C K qep decT encT).eval (fun _ => B) ()).IsQueryBoundP
        P_tgt (c₁ * n₁ + c₂ * n₂) := by
    intro P_tgt _ hInl p₁ p₂ c₁ c₂ n₁ n₂ h1 h2 hstep
    dsimp only [BhShallowRed.eval, bhHndlKindRedWithSessionTracked]
    have hInit : (bhLiftP (G := SignalPqxdh.keyIndSpec S)
        (do let b ← ($ᵗ Bool : ProbComp Bool)
            return (({ b := b } : BHE2EDrvState S ℓ), ([] : List τ))) >>=
        fun drvH => pure ((), drvH)).IsQueryBoundP P_tgt 0 :=
      (isQueryBoundP_bind (isQueryBoundP_bhLiftP_gen hInl _) fun _ _ =>
        isQueryBoundP_pure P_tgt _ 0).mono (by omega)
    have hBody : ∀ drvH : BHE2EDrvState S ℓ × List τ,
        ((simulateQ (bhShallowImplOfHandle bhTargetQenc bhTargetRdec
            (bhHndlKindHandleWithSessionTracked T P C K qep decT encT)) B).run drvH >>=
          fun x => pure (x.1 == x.2.1.b || bhE2EDrvWon x.2.1 x.2.1.b)).IsQueryBoundP
          P_tgt (c₁ * n₁ + c₂ * n₂) := fun drvH =>
      (isQueryBoundP_bind
        (isQueryBoundP_simulateQ_shallow_weighted bhTargetQenc bhTargetRdec
          (bhHndlKindHandleWithSessionTracked T P C K qep decT encT) hInl hstep h1 h2 drvH)
        fun _ _ => isQueryBoundP_pure P_tgt _ 0).mono (by omega)
    exact (isQueryBoundP_bind hInit fun ⟨_, drvH⟩ _ => hBody drvH).mono (by omega)
  have hq : ∀ (P_tgt : (unifSpec + SignalPqxdh.keyIndSpec S).Domain → Prop) [DecidablePred P_tgt]
      (kq : SignalPqxdh.KeyIndQuery S),
      ((liftM ((unifSpec + SignalPqxdh.keyIndSpec S).query (.inr kq)) :
          OracleComp (unifSpec + SignalPqxdh.keyIndSpec S) _)).IsQueryBoundP P_tgt
        (if P_tgt (.inr kq) then 1 else 0) := by
    intro P_tgt _ kq
    rw [isQueryBoundP_query_iff]
    by_cases hp : P_tgt (.inr kq) <;> simp [hp]
  have hZero : B.IsQueryBoundP
      (fun x => Sum.elim (fun _ => false) (fun _ => false) x = true) 0 :=
    isQueryBoundP_congr_pred (fun q => by cases q <;> rfl) (isQueryBoundP_false_zero B)
  have hStepOf : ∀ (P_tgt : (unifSpec + SignalPqxdh.keyIndSpec S).Domain → Prop)
      [DecidablePred P_tgt] (hInl : ∀ n, ¬ P_tgt (.inl n))
      (p₁ : (bhTargetGameSpec S ℓ (BitVec 512)).Domain → Bool)
      (p₂ : (bhTargetGameSpec S ℓ (BitVec 512)).Domain → Bool) (c₁ c₂ : ℕ),
      (∀ kq, (if P_tgt (.inr kq) then 1 else 0) ≤
        c₁ * (if p₁ (.inl (.inl kq)) then 1 else 0) + c₂ * (if p₂ (.inl (.inl kq)) then 1 else 0)) →
      (∀ sid u j, (if P_tgt (.inr (.testSession sid)) then 1 else 0) +
          (if P_tgt (.inr (.revealSpkSk u j)) then 1 else 0) ≤
        c₁ * (if p₁ (.inl (.inr (.startDR sid))) then 1 else 0) +
        c₂ * (if p₂ (.inl (.inr (.startDR sid))) then 1 else 0)) →
      ∀ t s, (bhHndlKindHandleWithSessionTracked T P C K qep decT encT s (bhTargetQenc t)).IsQueryBoundP
        P_tgt (c₁ * (if p₁ t then 1 else 0) + c₂ * (if p₂ t then 1 else 0)) := by
    intro P_tgt _ hInl p₁ p₂ c₁ c₂ hKi hSt t s
    rcases t with ((kq | ⟨⟨sid⟩⟩) | ⟨i, sq⟩)
    · dsimp only [bhHndlKindHandleWithSessionTracked, bhTargetQenc]
      by_cases h1 : (!bhHndlDrvKiQueryOk P s.1.toModelDriverBase kq) = true
      · simp only [h1, ↓reduceIte]; exact isQueryBoundP_pure P_tgt _ _
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        have hKi' := hKi kq
        by_cases h2 : bhKiRefusedByInstMeta s.1.instMeta kq = true
        · simp only [h2, ↓reduceIte]; exact isQueryBoundP_pure P_tgt _ _
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]
          exact (isQueryBoundP_bind (hq P_tgt kq) fun _ _ =>
            isQueryBoundP_pure P_tgt _ 0).mono (by omega)
    · dsimp only [bhHndlKindHandleWithSessionTracked, bhTargetQenc]
      cases bhE2EGuard s.1 sid with
      | none => exact isQueryBoundP_pure P_tgt _ _
      | some val =>
        rcases val with ⟨_, _, ⟨u, j⟩⟩
        refine (isQueryBoundP_bind (hq P_tgt (.testSession sid)) (m := (if P_tgt (.inr (.revealSpkSk u j)) then 1 else 0) + (0 + 0)) fun kr1 _ => ?_).mono
          (by have := hSt sid u j; omega)
        cases kr1 with
        | drKeyResp dk =>
          exact isQueryBoundP_bind (hq P_tgt (.revealSpkSk u j)) fun _ _ =>
            isQueryBoundP_bind (isQueryBoundP_bhLiftP_gen (P_tgt := P_tgt) hInl _) fun _ _ =>
              isQueryBoundP_pure P_tgt _ 0
        | _ => exact isQueryBoundP_pure P_tgt _ _
    · dsimp only [bhHndlKindHandleWithSessionTracked, bhTargetQenc]
      exact (isQueryBoundP_bind (isQueryBoundP_bhLiftP_gen (P_tgt := P_tgt) hInl _) fun _ _ =>
        isQueryBoundP_pure P_tgt _ 0).mono (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- q_ro
    have h0 := hEvalOf SignalPqxdh.isKeyIndRoQuery (fun _ h => h)
      (bhClassifyTargetOnly (fun kq => kq matches .roQuery _) (fun _ => false) (fun _ => false))
      (fun _ => false) 1 0 b.q_ro 0
      (isQueryBoundP_congr_pred (fun q => by cases q <;> rfl) hRo) hZero
      (hStepOf SignalPqxdh.isKeyIndRoQuery (fun _ h => h) _ _ 1 0
        (fun kq => by cases kq <;> simp [SignalPqxdh.isKeyIndRoQuery, bhClassifyTargetOnly])
        (fun _ _ _ => by simp [SignalPqxdh.isKeyIndRoQuery]))
    simpa [keyIndReductionBudget] using h0
  · -- N_send_tot
    have h0 := hEvalOf SignalPqxdh.isKeyIndSendQuery (fun _ h => h)
      (bhClassifyTargetOnly
        (fun kq => kq matches .initiateOPK .. || kq matches .initiateNoOPK ..)
        (fun _ => false) (fun _ => false))
      (fun _ => false) 1 0 S.N_send_tot 0
      (isQueryBoundP_congr_pred (fun q => by cases q <;> rfl) hSend) hZero
      (hStepOf SignalPqxdh.isKeyIndSendQuery (fun _ h => h) _ _ 1 0
        (fun kq => by cases kq <;> simp [SignalPqxdh.isKeyIndSendQuery, bhClassifyTargetOnly])
        (fun _ _ _ => by simp [SignalPqxdh.isKeyIndSendQuery]))
    simpa using h0
  · -- N_recv_tot
    have h0 := hEvalOf SignalPqxdh.isKeyIndRecvQuery (fun _ h => h)
      (bhClassifyTargetOnly
        (fun kq => kq matches .acceptOPK .. || kq matches .acceptNoOPK ..)
        (fun _ => false) (fun _ => false))
      (fun _ => false) 1 0 S.N_recv_tot 0
      (isQueryBoundP_congr_pred (fun q => by cases q <;> rfl) hRecv) hZero
      (hStepOf SignalPqxdh.isKeyIndRecvQuery (fun _ h => h) _ _ 1 0
        (fun kq => by cases kq <;> simp [SignalPqxdh.isKeyIndRecvQuery, bhClassifyTargetOnly])
        (fun _ _ _ => by simp [SignalPqxdh.isKeyIndRecvQuery]))
    simpa using h0
  · -- q_total + 2 * min qStart S.N_send_tot
    have h0 := hEvalOf (fun q => SignalPqxdh.isGameQuery q = true)
      (fun _ h => by simp [SignalPqxdh.isGameQuery] at h)
      (bhClassifyTargetOnly (fun _ => true) (fun _ => false) (fun _ => false))
      (bhClassifyTargetOnly (fun _ => false) (fun _ => true) (fun _ => false))
      1 2 b.q_total (min qStart S.N_send_tot)
      (isQueryBoundP_congr_pred (fun q => by cases q <;> rfl) hTot)
      (isQueryBoundP_congr_pred (fun q => by cases q <;> rfl) hStartMin)
      (hStepOf (fun q => SignalPqxdh.isGameQuery q = true)
        (fun _ h => by simp [SignalPqxdh.isGameQuery] at h) _ _ 1 2
        (fun _ => by simp [SignalPqxdh.isGameQuery, bhClassifyTargetOnly])
        (fun _ _ _ => by simp [SignalPqxdh.isGameQuery, bhClassifyTargetOnly]))
    simpa [keyIndReductionBudget] using h0
  · -- q_on + 2 * min qStart S.N_send_tot
    have h0 := hEvalOf SignalPqxdh.isKeyIndOnlineQuery (fun _ h => h)
      (bhClassifyTargetOnly (fun kq => !(kq matches .roQuery _)) (fun _ => false) (fun _ => false))
      (bhClassifyTargetOnly (fun _ => false) (fun _ => true) (fun _ => false))
      1 2 b.q_on (min qStart S.N_send_tot)
      (isQueryBoundP_congr_pred (fun q => by cases q <;> rfl) hOn)
      (isQueryBoundP_congr_pred (fun q => by cases q <;> rfl) hStartMin)
      (hStepOf SignalPqxdh.isKeyIndOnlineQuery (fun _ h => h) _ _ 1 2
        (fun kq => by cases kq <;> simp [SignalPqxdh.isKeyIndOnlineQuery, bhClassifyTargetOnly])
        (fun _ _ _ => by simp [SignalPqxdh.isKeyIndOnlineQuery, bhClassifyTargetOnly]))
    simpa [keyIndReductionBudget] using h0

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

private theorem bhHndlDrvImplGen_with_b (mkKeyBit : ModelDriverKeyBitGen)
    (q : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain)
    (σH : BHE2EDrvState S ℓ × List τ) (b' : Bool) :
    (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT mkKeyBit q).run
        ({ σH.1 with b := b' }, σH.2) =
      (fun (r, σH') => (r, ({ σH'.1 with b := b' }, σH'.2))) <$>
        (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT mkKeyBit q).run σH := by
  rcases q with n | ((kq | ⟨⟨sid⟩⟩) | ⟨i, sq⟩)
  · change ((query (spec := unifSpec) n : ProbComp (Fin (n + 1))) >>=
        fun u => pure (u, ({ σH.1 with b := b' }, σH.2))) =
      ((fun (r, σH') => (r, ({ σH'.1 with b := b' }, σH'.2))) <$>
        ((query (spec := unifSpec) n : ProbComp (Fin (n + 1))) >>= fun u => pure (u, σH)))
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  · dsimp only [bhHndlE2EDrvImplGenWithSessionTracked]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    have hBase : ({ σH.1 with b := b' } : BHE2EDrvState S ℓ).toModelDriverBase =
        σH.1.toModelDriverBase := rfl
    have hMeta : ({ σH.1 with b := b' } : BHE2EDrvState S ℓ).instMeta = σH.1.instMeta := rfl
    rw [hBase, hMeta]
    split_ifs
    · simp [StateT.run_pure]
    · simp [StateT.run_pure]
    · simp only [stateT_run_liftM, StateT.run_bind, StateT.run_set, StateT.run_pure,
        bind_assoc, pure_bind, map_eq_bind_pure_comp, Function.comp_def]
      refine bind_congr fun ⟨kr, st'⟩ => ?_
      have hMir : bhE2EMirror { σH.1 with b := b', st := st' } kq kr =
          { bhE2EMirror { σH.1 with st := st' } kq kr with b := b' } := by
        cases kq <;> cases kr <;> rfl
      rw [hMir]
  · dsimp only [bhHndlE2EDrvImplGenWithSessionTracked]
    simp only [StateT.run_bind, StateT.run_get, stateT_run_liftM, StateT.run_set,
      StateT.run_pure, bind_assoc, pure_bind, Prod.mk.eta, bind_pure]
    unfold bhE2ELocalStartGenWithSessionTracked
    have hG : bhE2EGuard { σH.1 with b := b' } sid = bhE2EGuard σH.1 sid := rfl
    rw [hG]
    cases bhE2EGuard σH.1 sid with
    | none => simp
    | some val =>
      rcases val with ⟨hdr, bnd, ⟨u, j⟩⟩
      simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc]
      refine bind_congr fun ⟨kr1, st1⟩ => ?_
      cases kr1 with
      | drKeyResp dk =>
        simp only [bind_assoc, pure_bind]
        refine bind_congr fun ⟨kr2, st2⟩ => bind_congr fun kb => ?_
        have hFin : bhFinishStartSpkGen C K { σH.1 with b := b', st := st2 } sid (.drKeyResp dk) kr2 kb =
            let p := bhFinishStartSpkGen C K { σH.1 with st := st2 } sid (.drKeyResp dk) kr2 kb
            (p.1, { p.2 with b := b' }) := by
          unfold bhFinishStartSpkGen
          have hG1 : bhE2EGuard { σH.1 with b := b', st := st2 } sid = bhE2EGuard σH.1 sid := rfl
          have hG2 : bhE2EGuard { σH.1 with st := st2 } sid = bhE2EGuard σH.1 sid := rfl
          rw [hG1, hG2]
          cases bhE2EGuard σH.1 sid with
          | none => rfl
          | some v =>
            rcases v with ⟨_, _, ⟨_, _⟩⟩
            cases kr2 <;> try rfl
            dsimp only; split_ifs <;> rfl
        rw [hFin]
      | _ => simp only [pure_bind]
  · dsimp only [bhHndlE2EDrvImplGenWithSessionTracked]
    simp only [StateT.run_bind, StateT.run_get, stateT_run_liftM, StateT.run_set,
      StateT.run_pure, bind_assoc, pure_bind, map_eq_bind_pure_comp, Function.comp_def]
    have hSmB : bhE2EStepLocalSmSessionTracked T C K qep decT encT ({ σH.1 with b := b' }, σH.2) i sq =
        (fun p => (p.1, ({ p.2.1 with b := b' }, p.2.2))) <$>
          bhE2EStepLocalSmSessionTracked T C K qep decT encT σH i sq := by
      rw [bhE2EStepLocalSmSessionTracked_eq_filter, bhE2EStepLocalSmSessionTracked_eq_filter]
      dsimp only
      have hC : bhE2EDrvInstClean { σH.1 with b := b' } i = bhE2EDrvInstClean σH.1 i := rfl
      rw [hC]
      by_cases hClean : (!bhE2EDrvInstClean σH.1 i) = true
      · simp [hClean]
      · simp only [hClean, Bool.false_eq_true, ↓reduceIte]
        have hI : ({ σH.1 with b := b' } : BHE2EDrvState S ℓ).insts = σH.1.insts := rfl
        have hM : ({ σH.1 with b := b' } : BHE2EDrvState S ℓ).instMeta = σH.1.instMeta := rfl
        rw [hI, hM]
        cases σH.1.insts[i]? with
        | none => simp
        | some d =>
          cases σH.1.instMeta[i]? with
          | none => simp
          | some im =>
            dsimp only
            have hK : bhE2EInstIkACorr { σH.1 with b := b' } d = bhE2EInstIkACorr σH.1 d := rfl
            rw [hK]
            by_cases hCorr : (!im.bobAccepted && bhIsBobRecvSMQuery sq && bhE2EInstIkACorr σH.1 d) = true
            · simp [hCorr]
            · simp only [hCorr, Bool.false_eq_true, ↓reduceIte]
              cases d.gs with
              | none => simp
              | some gs =>
                cases bhFilterSmQuery d im sq with
                | none => simp
                | some q' =>
                  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    rw [hSmB]
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]

private theorem simulateQ_bhHndlDrvImplGen_with_b {α : Type} (mkKeyBit : ModelDriverKeyBitGen)
    (oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) α)
    (σH : BHE2EDrvState S ℓ × List τ) (b' : Bool) :
    (simulateQ (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT mkKeyBit) oa).run
        ({ σH.1 with b := b' }, σH.2) =
      (fun (r, σH') => (r, ({ σH'.1 with b := b' }, σH'.2))) <$>
        (simulateQ (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT mkKeyBit)
          oa).run σH := by
  induction oa using OracleComp.inductionOn generalizing σH with
  | pure _ => rfl
  | query_bind q mx ih =>
    rw [run_simulateQ_query_bind, run_simulateQ_query_bind, bhHndlDrvImplGen_with_b]
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    exact bind_congr fun ⟨r, σH'⟩ => by
      simpa only [map_eq_bind_pure_comp, Function.comp_def] using ih r σH'

private theorem bhHndlDrvImplGen_with_paused (mkKeyBit : ModelDriverKeyBitGen)
    (q : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain)
    (σH : BHE2EDrvState S ℓ × List τ) (paused' : Bool) :
    (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT mkKeyBit q).run
        ({ σH.1 with paused := paused' }, σH.2) =
      (fun (r, σH') => (r, ({ σH'.1 with paused := paused' }, σH'.2))) <$>
        (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT mkKeyBit q).run σH := by
  rcases q with n | ((kq | ⟨⟨sid⟩⟩) | ⟨i, sq⟩)
  · change ((query (spec := unifSpec) n : ProbComp (Fin (n + 1))) >>=
        fun u => pure (u, ({ σH.1 with paused := paused' }, σH.2))) =
      ((fun (r, σH') => (r, ({ σH'.1 with paused := paused' }, σH'.2))) <$>
        ((query (spec := unifSpec) n : ProbComp (Fin (n + 1))) >>= fun u => pure (u, σH)))
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  · dsimp only [bhHndlE2EDrvImplGenWithSessionTracked]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    have hBase : ({ σH.1 with paused := paused' } : BHE2EDrvState S ℓ).toModelDriverBase =
        σH.1.toModelDriverBase := rfl
    have hMeta : ({ σH.1 with paused := paused' } : BHE2EDrvState S ℓ).instMeta = σH.1.instMeta := rfl
    rw [hBase, hMeta]
    split_ifs
    · simp [StateT.run_pure]
    · simp [StateT.run_pure]
    · simp only [stateT_run_liftM, StateT.run_bind, StateT.run_set, StateT.run_pure,
        bind_assoc, pure_bind, map_eq_bind_pure_comp, Function.comp_def]
      refine bind_congr fun ⟨kr, st'⟩ => ?_
      have hMir : bhE2EMirror { σH.1 with paused := paused', st := st' } kq kr =
          { bhE2EMirror { σH.1 with st := st' } kq kr with paused := paused' } := by
        cases kq <;> cases kr <;> rfl
      rw [hMir]
  · dsimp only [bhHndlE2EDrvImplGenWithSessionTracked]
    simp only [StateT.run_bind, StateT.run_get, stateT_run_liftM, StateT.run_set,
      StateT.run_pure, bind_assoc, pure_bind, Prod.mk.eta, bind_pure]
    unfold bhE2ELocalStartGenWithSessionTracked
    have hG : bhE2EGuard { σH.1 with paused := paused' } sid = bhE2EGuard σH.1 sid := rfl
    rw [hG]
    cases bhE2EGuard σH.1 sid with
    | none => simp
    | some val =>
      rcases val with ⟨hdr, bnd, ⟨u, j⟩⟩
      simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc]
      refine bind_congr fun ⟨kr1, st1⟩ => ?_
      cases kr1 with
      | drKeyResp dk =>
        simp only [bind_assoc, pure_bind]
        refine bind_congr fun ⟨kr2, st2⟩ => bind_congr fun kb => ?_
        have hFin : bhFinishStartSpkGen C K { σH.1 with paused := paused', st := st2 } sid (.drKeyResp dk) kr2 kb =
            let p := bhFinishStartSpkGen C K { σH.1 with st := st2 } sid (.drKeyResp dk) kr2 kb
            (p.1, { p.2 with paused := paused' }) := by
          unfold bhFinishStartSpkGen
          have hG1 : bhE2EGuard { σH.1 with paused := paused', st := st2 } sid = bhE2EGuard σH.1 sid := rfl
          have hG2 : bhE2EGuard { σH.1 with st := st2 } sid = bhE2EGuard σH.1 sid := rfl
          rw [hG1, hG2]
          cases bhE2EGuard σH.1 sid with
          | none => rfl
          | some v =>
            rcases v with ⟨_, _, ⟨_, _⟩⟩
            cases kr2 <;> try rfl
            dsimp only; split_ifs <;> rfl
        rw [hFin]
      | _ => simp only [pure_bind]
  · dsimp only [bhHndlE2EDrvImplGenWithSessionTracked]
    simp only [StateT.run_bind, StateT.run_get, stateT_run_liftM, StateT.run_set,
      StateT.run_pure, bind_assoc, pure_bind, bhE2EStepLocalSmSessionTracked_with_paused,
      map_eq_bind_pure_comp, Function.comp_def]

private theorem simulateQ_bhHndlDrvImplGen_with_paused {α : Type} (mkKeyBit : ModelDriverKeyBitGen)
    (oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) α)
    (σH : BHE2EDrvState S ℓ × List τ) (paused' : Bool) :
    (simulateQ (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT mkKeyBit) oa).run
        ({ σH.1 with paused := paused' }, σH.2) =
      (fun (r, σH') => (r, ({ σH'.1 with paused := paused' }, σH'.2))) <$>
        (simulateQ (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT mkKeyBit)
          oa).run σH := by
  induction oa using OracleComp.inductionOn generalizing σH with
  | pure _ => rfl
  | query_bind q mx ih =>
    rw [run_simulateQ_query_bind, run_simulateQ_query_bind, bhHndlDrvImplGen_with_paused]
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    exact bind_congr fun ⟨r, σH'⟩ => by
      simpa only [map_eq_bind_pure_comp, Function.comp_def] using ih r σH'

private theorem simulateQ_bhHndlDrvImplGen_preserves_paused {α : Type}
    (mkKeyBit : ModelDriverKeyBitGen)
    (oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) α)
    (σH : BHE2EDrvState S ℓ × List τ) :
    (fun (r, σH') => (r, ({ σH'.1 with paused := σH.1.paused }, σH'.2))) <$>
        (simulateQ (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT mkKeyBit)
          oa).run σH =
      (simulateQ (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT mkKeyBit)
        oa).run σH := by
  have h := simulateQ_bhHndlDrvImplGen_with_paused T ki P C K qep decT encT mkKeyBit oa σH σH.1.paused
  simpa using h.symm

private theorem bhHndlDrvImplGen_step_length (mkKeyBit : ModelDriverKeyBitGen)
    (q : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain)
    (σH : BHE2EDrvState S ℓ × List τ)
    {p : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Range q × (BHE2EDrvState S ℓ × List τ)}
    (hp : p ∈ support
      ((bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT mkKeyBit q).run σH)) :
    (bhClassifyTarget (fun _ => false) (fun _ => true) (fun _ => false) q = false →
      p.2.1.insts.length = σH.1.insts.length) ∧
    σH.1.insts.length ≤ p.2.1.insts.length ∧
    p.2.1.insts.length ≤ σH.1.insts.length + 1 := by
  rcases q with n | ((kq | ⟨⟨sid⟩⟩) | ⟨i, sq⟩)
  · simp only [bhHndlE2EDrvImplGenWithSessionTracked, stateT_run_liftM, support_bind, support_pure,
      Set.mem_iUnion, Set.mem_singleton_iff] at hp
    rcases hp with ⟨_, _, rfl⟩
    exact ⟨fun _ => rfl, le_rfl, Nat.le_succ _⟩
  · dsimp only [bhHndlE2EDrvImplGenWithSessionTracked] at hp
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
    split_ifs at hp
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
      subst hp; exact ⟨fun _ => rfl, le_rfl, Nat.le_succ _⟩
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
      subst hp; exact ⟨fun _ => rfl, le_rfl, Nat.le_succ _⟩
    · simp only [stateT_run_liftM, StateT.run_bind, StateT.run_set, StateT.run_pure,
        bind_assoc, pure_bind, support_bind, support_pure, Set.mem_iUnion,
        Set.mem_singleton_iff] at hp
      rcases hp with ⟨⟨kr, st'⟩, _, rfl⟩
      have hInsts : (bhE2EMirror { σH.1 with st := st' } kq kr).insts = σH.1.insts := by
        cases kq <;> cases kr <;> rfl
      exact ⟨fun _ => by simp [hInsts], by simp [hInsts], by simp [hInsts]⟩
  · dsimp only [bhHndlE2EDrvImplGenWithSessionTracked] at hp
    simp only [StateT.run_bind, StateT.run_get, stateT_run_liftM, StateT.run_set, StateT.run_pure,
      bind_assoc, pure_bind, Prod.mk.eta, bind_pure] at hp
    unfold bhE2ELocalStartGenWithSessionTracked at hp
    cases hG : bhE2EGuard σH.1 sid with
    | none =>
      simp only [hG, support_pure, Set.mem_singleton_iff] at hp
      subst hp; exact ⟨fun _ => rfl, le_rfl, Nat.le_succ _⟩
    | some val =>
      rcases val with ⟨hdr, bnd, ⟨u, j⟩⟩
      simp only [hG, support_bind, Set.mem_iUnion] at hp
      rcases hp with ⟨⟨kr1, st1⟩, _, hp⟩
      refine ⟨fun h => by simp [bhClassifyTarget, bhClassifyTargetOnly] at h, ?_⟩
      cases kr1 with
      | drKeyResp dk =>
        simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hp
        rcases hp with ⟨⟨kr2, st2⟩, _, kb, _, rfl⟩
        unfold bhFinishStartSpkGen
        have hG2 : bhE2EGuard { σH.1 with st := st2 } sid = bhE2EGuard σH.1 sid := rfl
        rw [hG2, hG]
        cases kr2 <;> try exact ⟨le_rfl, Nat.le_succ _⟩
        dsimp only
        split_ifs <;> simp
      | _ =>
        simp only [support_pure, Set.mem_singleton_iff] at hp
        subst hp; exact ⟨le_rfl, Nat.le_succ _⟩
  · dsimp only [bhHndlE2EDrvImplGenWithSessionTracked] at hp
    simp only [StateT.run_bind, StateT.run_get, stateT_run_liftM, StateT.run_set, StateT.run_pure,
      bind_assoc, pure_bind, support_bind, support_pure, Set.mem_iUnion,
      Set.mem_singleton_iff] at hp
    rcases hp with ⟨⟨sr, σH'⟩, hsm, rfl⟩
    have hLen := (bhE2EStepLocalSmSessionTracked_insts_length_eq T C K qep decT encT σH i sq hsm).1
    dsimp only at hLen ⊢
    exact ⟨fun _ => hLen, by omega, by omega⟩

private theorem simulateQ_bhHndlDrvImpl_eq_gen_const {α : Type} (b : Bool)
    (oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) α)
    (σH : BHE2EDrvState S ℓ × List τ) :
    (simulateQ (bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT) oa).run
        ({ σH.1 with b := b }, σH.2) =
      (fun (r, σH') => (r, ({ σH'.1 with b := b }, σH'.2))) <$>
        (simulateQ (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT
          (bhMkKeyBitConst b)) oa).run σH := by
  have hStep : ∀ (q : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain)
      (σH0 : BHE2EDrvState S ℓ × List τ),
      (bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT q).run
          ({ σH0.1 with b := b }, σH0.2) =
        (fun (r, σH') => (r, ({ σH'.1 with b := b }, σH'.2))) <$>
          (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT
            (bhMkKeyBitConst b) q).run σH0 := by
    intro q σH0
    rw [← bhHndlDrvImplGen_with_b T ki P C K qep decT encT (bhMkKeyBitConst b) q σH0 b]
    rcases q with n | ((kq | ⟨⟨sid⟩⟩) | ⟨i, sq⟩)
    · rfl
    · rfl
    · unfold bhE2EHndlDrvImplWithSessionTracked bhHndlE2EDrvImplGenWithSessionTracked
      simp only [StateT.run_bind, StateT.run_get, stateT_run_liftM, StateT.run_set,
        StateT.run_pure, bind_assoc, pure_bind, bhE2ELocalStartGenWithSessionTracked_const_eq]
    · rfl
  induction oa using OracleComp.inductionOn generalizing σH with
  | pure _ => rfl
  | query_bind q mx ih =>
    rw [run_simulateQ_query_bind, run_simulateQ_query_bind, hStep q σH]
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    exact bind_congr fun ⟨r, σH'⟩ => by
      simpa only [map_eq_bind_pure_comp, Function.comp_def] using ih r σH'

private theorem simulateQ_bhHndlDrvImplGen_const_preserves_allInstsBit {α : Type} (b : Bool)
    (oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) α)
    (σH : BHE2EDrvState S ℓ × List τ) (hBit : BHAllInstsBit b σH.1)
    {p : α × (BHE2EDrvState S ℓ × List τ)}
    (hp : p ∈ support ((simulateQ (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT
      (bhMkKeyBitConst b)) oa).run σH)) :
    BHAllInstsBit b p.2.1 := by
  have hStep : ∀ (q : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain)
      (σH0 : BHE2EDrvState S ℓ × List τ), BHAllInstsBit b σH0.1 →
      ∀ r ∈ support ((bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT
        (bhMkKeyBitConst b) q).run σH0), BHAllInstsBit b r.2.1 := by
    intro q σH0 h0 r hr
    rcases q with n | ((kq | ⟨⟨sid⟩⟩) | ⟨i, sq⟩)
    · simp only [bhHndlE2EDrvImplGenWithSessionTracked, stateT_run_liftM, support_bind, support_pure,
        Set.mem_iUnion, Set.mem_singleton_iff] at hr
      rcases hr with ⟨_, _, rfl⟩; exact h0
    · dsimp only [bhHndlE2EDrvImplGenWithSessionTracked] at hr
      simp only [StateT.run_bind, StateT.run_get, pure_bind] at hr
      split_ifs at hr
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
        subst hr; exact h0
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
        subst hr; exact h0
      · simp only [stateT_run_liftM, StateT.run_bind, StateT.run_set, StateT.run_pure,
          bind_assoc, pure_bind, support_bind, support_pure, Set.mem_iUnion,
          Set.mem_singleton_iff] at hr
        rcases hr with ⟨⟨kr, st'⟩, _, rfl⟩
        have hI : (bhE2EMirror { σH0.1 with st := st' } kq kr).insts = σH0.1.insts := by
          cases kq <;> cases kr <;> rfl
        intro d hd gs hgs; rw [hI] at hd; exact h0 d hd gs hgs
    · dsimp only [bhHndlE2EDrvImplGenWithSessionTracked] at hr
      simp only [StateT.run_bind, StateT.run_get, stateT_run_liftM, StateT.run_set, StateT.run_pure,
        bind_assoc, pure_bind, Prod.mk.eta, bind_pure,
        bhE2ELocalStartGenWithSessionTracked_const_eq] at hr
      unfold bhE2ELocalStartSessionTracked at hr
      cases hG : bhE2EGuard σH0.1 sid with
      | none =>
        simp only [hG, support_pure, Set.mem_singleton_iff] at hr; subst hr; exact h0
      | some val =>
        rcases val with ⟨hdr, bnd, ⟨u, j⟩⟩
        simp only [hG, support_bind, Set.mem_iUnion] at hr
        rcases hr with ⟨⟨kr1, st1⟩, _, hr⟩
        cases kr1 with
        | drKeyResp dk =>
          simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hr
          rcases hr with ⟨⟨kr2, st2⟩, _, ac, _, rfl⟩
          unfold bhE2EFinishStartSpk
          have hG2 : bhE2EGuard { σH0.1 with st := st2 } sid = bhE2EGuard σH0.1 sid := rfl
          rw [hG2, hG]
          cases kr2 <;> try exact h0
          dsimp only
          split_ifs
          · intro d hd gs hgs
            rcases List.mem_append.mp hd with hd | hd
            · exact h0 d hd gs hgs
            · rw [List.mem_singleton.mp hd] at hgs
              injection hgs with hEq; rw [← hEq]; rfl
          · exact h0
        | _ =>
          simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact h0
    · dsimp only [bhHndlE2EDrvImplGenWithSessionTracked] at hr
      simp only [StateT.run_bind, StateT.run_get, stateT_run_liftM, StateT.run_set, StateT.run_pure,
        bind_assoc, pure_bind, support_bind, support_pure, Set.mem_iUnion,
        Set.mem_singleton_iff] at hr
      rcases hr with ⟨⟨sr, σH'⟩, hsm, rfl⟩
      rw [bhE2EStepLocalSmSessionTracked_eq_filter] at hsm
      by_cases hClean : (!bhE2EDrvInstClean σH0.1 i) = true
      · simp only [hClean, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hsm
        injection hsm with _ hσ; subst hσ; exact h0
      · simp only [hClean, Bool.false_eq_true, ↓reduceIte] at hsm
        cases hi : σH0.1.insts[i]? with
        | none =>
          simp only [hi, support_pure, Set.mem_singleton_iff] at hsm
          injection hsm with _ hσ; subst hσ; exact h0
        | some d =>
          cases him : σH0.1.instMeta[i]? with
          | none =>
            simp only [hi, him, support_pure, Set.mem_singleton_iff] at hsm
            injection hsm with _ hσ; subst hσ; exact h0
          | some im =>
            simp only [hi, him] at hsm
            by_cases hCorr : (!im.bobAccepted && bhIsBobRecvSMQuery sq && bhE2EInstIkACorr σH0.1 d) = true
            · simp only [hCorr, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hsm
              injection hsm with _ hσ; subst hσ; exact h0
            · simp only [hCorr, Bool.false_eq_true, ↓reduceIte] at hsm
              cases hd : d.gs with
              | none =>
                simp only [hd, support_pure, Set.mem_singleton_iff] at hsm
                injection hsm with _ hσ; subst hσ; exact h0
              | some gs =>
                simp only [hd] at hsm
                cases hf : bhFilterSmQuery d im sq with
                | none =>
                  simp only [hf, support_pure, Set.mem_singleton_iff] at hsm
                  injection hsm with _ hσ; subst hσ; exact h0
                | some q' =>
                  simp only [hf, support_bind, support_pure, Set.mem_iUnion,
                    Set.mem_singleton_iff] at hsm
                  rcases hsm with ⟨⟨⟨r', gs'⟩, tr'⟩, hor, hEq⟩
                  injection hEq with _ hσ; subst hσ
                  intro d' hd' gs'' hgs''
                  rcases List.mem_or_eq_of_mem_set hd' with hd'_old | rfl
                  · exact h0 d' hd'_old gs'' hgs''
                  · injection hgs'' with hgs_eq; rw [← hgs_eq]
                    have hb_pres := oracleImplRSessionTracked_preserves_b T _ _ _ _ q' gs _ hor
                    exact hb_pres.trans (h0 d (List.mem_of_getElem? hi) gs hd)
  induction oa using OracleComp.inductionOn generalizing σH with
  | pure _ =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
    subst hp; exact hBit
  | query_bind q mx ih =>
    rw [CryptoGames.CellForgery.run_simulateQ_query_bind, support_bind, Set.mem_iUnion] at hp
    rcases hp with ⟨⟨r, σH'⟩, hp⟩
    rw [Set.mem_iUnion] at hp
    rcases hp with ⟨h1, h2⟩
    exact ih r σH' (hStep q σH hBit (r, σH') h1) h2

private theorem bhHndlPrefixHybExp_zero_eq
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) :
    bhHndlPrefixHybExpWithSessionTracked T S ki P C K qep decT encT 0 B =
      bhHndlModeExpWithSessionTracked T ki P C K qep decT encT false B := by
  unfold bhHndlPrefixHybExpWithSessionTracked bhHndlModeExpWithSessionTracked
  have hEq : bhHndlE2EDrvImplPrefixWithSessionTracked T ki P C K qep decT encT (bhMkPrefixHyb 0) =
      bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT (bhMkKeyBitConst false) := by
    funext q; ext σH
    rw [bhHndlDrvImplPrefix_run_eq_gen]
    have h0 : bhMkPrefixHyb 0 σH.1.insts.length = bhMkKeyBitConst false := by
      funext kr1 kr2; simp [bhMkPrefixHyb, bhMkKeyBitConst]
    rw [h0]
  rw [hEq]

private theorem simulateQ_bhHndlDrvImplPrefix_hyb_eq_const_true {α : Type}
    (qStart n : ℕ) (oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) α)
    (σH : BHE2EDrvState S ℓ × List τ)
    (hQ : oa.IsQueryBoundP
      (fun q => bhClassifyTarget (fun _ => false) (fun _ => true) (fun _ => false) q = true) n)
    (hlen : σH.1.insts.length + n ≤ qStart) :
    (simulateQ (bhHndlE2EDrvImplPrefixWithSessionTracked T ki P C K qep decT encT
        (bhMkPrefixHyb qStart)) oa).run σH =
      (simulateQ (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT
        (bhMkKeyBitConst true)) oa).run σH := by
  induction oa using OracleComp.inductionOn generalizing n σH with
  | pure _ => rfl
  | query_bind q mx ih =>
    rw [isQueryBoundP_query_bind_iff] at hQ
    rw [run_simulateQ_query_bind, run_simulateQ_query_bind, bhHndlDrvImplPrefix_run_eq_gen]
    by_cases hCtl : bhClassifyTarget (fun _ => false) (fun _ => true) (fun _ => false) q = true
    · have hn : 0 < n := hQ.1.resolve_left (by simp [hCtl])
      have hlt : σH.1.insts.length < qStart := by omega
      have hmk : bhMkPrefixHyb qStart σH.1.insts.length = bhMkKeyBitConst true := by
        funext kr1 kr2; simp [bhMkPrefixHyb, bhMkKeyBitConst, hlt]
      rw [hmk]
      refine prob_bind_congr_of_support _ _ _ (fun ⟨r, σH'⟩ hp => ?_)
      have hStep := (bhHndlDrvImplGen_step_length T ki P C K qep decT encT
        (bhMkKeyBitConst true) q σH hp).2.2
      dsimp only at hStep
      exact ih r (n - 1) σH' (by simpa [hCtl] using hQ.2 r) (by omega)
    · have hCtlF : bhClassifyTarget (fun _ => false) (fun _ => true) (fun _ => false) q = false :=
        Bool.eq_false_iff.mpr hCtl
      have hNonCtlEq :
          (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT
              (bhMkPrefixHyb qStart σH.1.insts.length) q).run σH =
            (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT
              (bhMkKeyBitConst true) q).run σH := by
        rcases q with m | ((kq | ⟨⟨sid⟩⟩) | ⟨i, sq⟩)
        · rfl
        · rfl
        · simp [bhClassifyTarget, bhClassifyTargetOnly] at hCtlF
        · rfl
      rw [hNonCtlEq]
      refine prob_bind_congr_of_support _ _ _ (fun ⟨r, σH'⟩ hp => ?_)
      have hLenEq := (bhHndlDrvImplGen_step_length T ki P C K qep decT encT
        (bhMkKeyBitConst true) q σH hp).1 hCtlF
      dsimp only at hLenEq
      exact ih r n σH' (by simpa [hCtl] using hQ.2 r) (by omega)

private theorem bhHndlPrefixHybExp_qStart_eq (qStart : ℕ)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (hStart : B.IsQueryBoundP
      (fun q => bhClassifyTarget (fun _ => false) (fun _ => true) (fun _ => false) q = true)
      qStart) :
    bhHndlPrefixHybExpWithSessionTracked T S ki P C K qep decT encT qStart B =
      bhHndlModeExpWithSessionTracked T ki P C K qep decT encT true B := by
  unfold bhHndlPrefixHybExpWithSessionTracked bhHndlModeExpWithSessionTracked
  rw [simulateQ_bhHndlDrvImplPrefix_hyb_eq_const_true T ki P C K qep decT encT qStart qStart B
    ({}, []) hStart (by simp)]

private theorem boolBias_bhE2EHndlExp_false_eq_boolDist_prefixHyb_endpoints (qStart : ℕ)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (hStart : B.IsQueryBoundP
      (fun q => bhClassifyTarget (fun _ => false) (fun _ => true) (fun _ => false) q = true)
      qStart) :
    𝒟[bhE2EHndlExpWithKiSessionTracked T false S P ki C K qep decT encT B].boolBias =
      𝒟[bhHndlPrefixHybExpWithSessionTracked T S ki P C K qep decT encT qStart B].boolDist
        𝒟[bhHndlPrefixHybExpWithSessionTracked T S ki P C K qep decT encT 0 B] := by
  have hBranch : ∀ b : Bool,
      𝒟[do
        let (b', σH) ← (simulateQ (bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT) B).run
          ({ b := b, st := SignalPqxdh.KeyIndState.empty S false }, [])
        if !allTestedSessionsFreshHndl P σH.1.st then $ᵗ Bool
        else return (b' == b || bhE2EDrvWon σH.1 b)] =
      𝒟[do
        let g ← bhHndlModeExpWithSessionTracked T ki P C K qep decT encT b B
        return (b == g)] := by
    intro b
    have hRun := simulateQ_bhHndlDrvImpl_eq_gen_const T ki P C K qep decT encT b B ({}, [])
    dsimp only at hRun
    have hInit : (({ b := b, st := SignalPqxdh.KeyIndState.empty S false } : BHE2EDrvState S ℓ),
        ([] : List τ)) = ({ ({} : BHE2EDrvState S ℓ) with b := b }, ([] : List τ)) := rfl
    rw [hInit, hRun]
    unfold bhHndlModeExpWithSessionTracked bhHndlComposedPostObsSessionTracked bhHndlComposedPostObs
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    refine evalDist_bind_congr_of_support _ _ _ fun ⟨b', σ, tracks⟩ hp => ?_
    have hbit : BHAllInstsBit b σ :=
      simulateQ_bhHndlDrvImplGen_const_preserves_allInstsBit T ki P C K qep decT encT b B
        ({}, []) (bhAllInstsBit_empty b) hp
    have hnot : bhE2EDrvWon σ (!b) = false := bhE2EDrvWon_not_of_allInstsBit hbit
    have hWonEq : ∀ z, bhE2EDrvWon { σ with b := b } z = bhE2EDrvWon σ z := fun _ => rfl
    simp only [hWonEq]
    cases allTestedSessionsFreshHndl P σ.st
    · simp only [Bool.not_false, ↓reduceIte]
      exact (evalDist_uniformBool_beq_hndl b).symm
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind]
      have hCond : (b' == b || bhE2EDrvWon σ b) =
          (b == (if bhE2EDrvWon σ true then true else if bhE2EDrvWon σ false then false else b')) := by
        cases b <;> cases b' <;> cases h1 : bhE2EDrvWon σ true <;> cases h2 : bhE2EDrvWon σ false <;>
          simp_all
      rw [hCond]
  have hExp :
      𝒟[bhE2EHndlExpWithKiSessionTracked T false S P ki C K qep decT encT B] =
        𝒟[do
          let b ← ($ᵗ Bool : ProbComp Bool)
          let g ← if b then bhHndlModeExpWithSessionTracked T ki P C K qep decT encT true B
                  else bhHndlModeExpWithSessionTracked T ki P C K qep decT encT false B
          return (b == g)] := by
    unfold bhE2EHndlExpWithKiSessionTracked
    refine evalDist_bind_congr ($ᵗ Bool) _ _ fun b => ?_
    cases b
    · exact hBranch false
    · exact hBranch true
  rw [hExp, evalDist_boolBias_bind_uniformBool, bhHndlPrefixHybExp_zero_eq,
    bhHndlPrefixHybExp_qStart_eq T ki P C K qep decT encT qStart B hStart]

/-! ### Stage-1 factorization and support invariant -/

private def bhHndlPrefixPlugCont (k : ℕ) (b_k : Bool)
    (o : BHPrefixCtx × Mid (bhTargetGameSpec S ℓ (BitVec 512)) Bool (Option ℕ)
      (BHE2EDrvState S ℓ × List τ) BHPrefixCtx) :
    ProbComp (Bool × (BHE2EDrvState S ℓ × List τ)) :=
  match o.2 with
  | .done b' σH' => pure (b', σH')
  | .paused t _ p σH_p cont => do
    let k_fresh ← ($ᵗ SampledSessionKey : ProbComp SampledSessionKey)
    let spqr := spqrV1SessionUniformCoins C.F K
    let sch := sessionSchemeFixedSpk (paramsIdsWithSpqr C spqr o.1.idA o.1.idB) ℓ o.1.spkCoins
    let gs0 := initState sch.sendPart k_fresh b_k
    let tr0 := T.init k_fresh
    (simulateQ (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT
        (bhMkKeyBitConst false)) (cont (bhTargetRdec t (.inl (.inr p))))).run
      (bhPlugExtSessionTracked k gs0 tr0 σH_p)

private def bhHndlPrefixExtPairExp (k : ℕ) (b_k : Bool)
    (o : BHPrefixCtx × Mid (bhTargetGameSpec S ℓ (BitVec 512)) Bool (Option ℕ)
      (BHE2EDrvState S ℓ × List τ) BHPrefixCtx) : ProbComp (Bool × Bool) := do
  let x ← bhHndlPrefixPlugCont T ki P C K qep decT encT k b_k o
  let y ← bhHndlComposedPostObsSessionTracked P x
  let isPaused := match o.2 with | .done _ _ => false | .paused _ _ _ _ _ => true
  return (isPaused, y)

private def bhHndlPrefixExtExp (k : ℕ) (b_k : Bool)
    (o : BHPrefixCtx × Mid (bhTargetGameSpec S ℓ (BitVec 512)) Bool (Option ℕ)
      (BHE2EDrvState S ℓ × List τ) BHPrefixCtx) : ProbComp Bool :=
  Prod.snd <$> bhHndlPrefixExtPairExp T ki P C K qep decT encT k b_k o

private theorem bhHndlDrvImplGen_const_true_step_props
    (q : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain)
    (σH : BHE2EDrvState S ℓ × List τ)
    (hAll : BHAllInstsSome σH.1) (hLen : σH.2.length = σH.1.insts.length)
    {p : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Range q × (BHE2EDrvState S ℓ × List τ)}
    (hp : p ∈ support
      ((bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT
        (bhMkKeyBitConst true) q).run σH)) :
    BHAllInstsSome p.2.1 ∧ p.2.1.paused = σH.1.paused ∧ p.2.2.length = p.2.1.insts.length := by
  rcases q with n | ((kq | ⟨⟨sid⟩⟩) | ⟨i, sq⟩)
  · simp only [bhHndlE2EDrvImplGenWithSessionTracked, stateT_run_liftM, support_bind, support_pure,
      Set.mem_iUnion, Set.mem_singleton_iff] at hp
    rcases hp with ⟨_, _, rfl⟩; exact ⟨hAll, rfl, hLen⟩
  · dsimp only [bhHndlE2EDrvImplGenWithSessionTracked] at hp
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
    split_ifs at hp
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
      subst hp; exact ⟨hAll, rfl, hLen⟩
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
      subst hp; exact ⟨hAll, rfl, hLen⟩
    · simp only [stateT_run_liftM, StateT.run_bind, StateT.run_set, StateT.run_pure,
        bind_assoc, pure_bind, support_bind, support_pure, Set.mem_iUnion,
        Set.mem_singleton_iff] at hp
      rcases hp with ⟨⟨kr, st'⟩, _, rfl⟩
      have hI : (bhE2EMirror { σH.1 with st := st' } kq kr).insts = σH.1.insts := by
        cases kq <;> cases kr <;> rfl
      have hP : (bhE2EMirror { σH.1 with st := st' } kq kr).paused = σH.1.paused := by
        cases kq <;> cases kr <;> rfl
      refine ⟨fun d hd => by rw [hI] at hd; exact hAll d hd, hP, by rw [hI]; exact hLen⟩
  · dsimp only [bhHndlE2EDrvImplGenWithSessionTracked] at hp
    simp only [StateT.run_bind, StateT.run_get, stateT_run_liftM, StateT.run_set, StateT.run_pure,
      bind_assoc, pure_bind, Prod.mk.eta, bind_pure,
      bhE2ELocalStartGenWithSessionTracked_const_eq] at hp
    exact bhE2ELocalStartSessionTracked_preserves_allInstsSome T.init ki C K true σH hAll hLen sid hp
  · dsimp only [bhHndlE2EDrvImplGenWithSessionTracked] at hp
    simp only [StateT.run_bind, StateT.run_get, stateT_run_liftM, StateT.run_set, StateT.run_pure,
      bind_assoc, pure_bind, support_bind, support_pure, Set.mem_iUnion,
      Set.mem_singleton_iff] at hp
    rcases hp with ⟨⟨sr, σH'⟩, hsm, rfl⟩
    obtain ⟨hA', hP'⟩ := bhE2EStepLocalSmSessionTracked_preserves_allInstsSome T C K qep decT encT
      σH hAll i sq hsm
    obtain ⟨hI', hT'⟩ := bhE2EStepLocalSmSessionTracked_insts_length_eq T C K qep decT encT
      σH i sq hsm
    dsimp only at hA' hP' hI' hT' ⊢
    exact ⟨hA', hP', by omega⟩

private theorem simulateQ_bhHndlDrvImplPrefix_mkPrefixLazy_of_gt {α : Type} (k : ℕ) (b_k : Bool)
    (oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) α)
    (σH : BHE2EDrvState S ℓ × List τ) (hgt : k < σH.1.insts.length) :
    (simulateQ (bhHndlE2EDrvImplPrefixWithSessionTracked T ki P C K qep decT encT
        (bhMkPrefixLazy k b_k)) oa).run σH =
      (simulateQ (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT
        (bhMkKeyBitConst false)) oa).run σH := by
  induction oa using OracleComp.inductionOn generalizing σH with
  | pure _ => rfl
  | query_bind q mx ih =>
    rw [CryptoGames.CellForgery.run_simulateQ_query_bind,
      CryptoGames.CellForgery.run_simulateQ_query_bind, bhHndlDrvImplPrefix_run_eq_gen]
    have hmk : bhMkPrefixLazy k b_k σH.1.insts.length = bhMkKeyBitConst false := by
      funext kr1 kr2
      unfold bhMkPrefixLazy bhMkKeyBitConst
      have h1 : ¬ (σH.1.insts.length < k) := Nat.not_lt.mpr (Nat.le_of_lt hgt)
      have h2 : ¬ (σH.1.insts.length = k) := Nat.ne_of_gt hgt
      cases kr1 <;> cases kr2 <;> simp [h1, h2, map_eq_bind_pure_comp]
    rw [hmk]
    refine prob_bind_congr_of_support _ _ _ (fun ⟨r, σH'⟩ hp => ?_)
    have hle := (bhHndlDrvImplGen_step_length T ki P C K qep decT encT
      (bhMkKeyBitConst false) q σH hp).2.1
    dsimp only at hle
    exact ih r σH' (by omega)

private theorem bhFinishStartSpkGen_of_not_succ_h (σ : BHE2EDrvState S ℓ)
    (sid : SignalPqxdh.SessionId S) (kr1 kr2 : SignalPqxdh.KeyIndResponse)
    (kb : SampledSessionKey × Bool)
    (hNot : ¬ ∃ (dk : SignalPqxdh.DRKey) (spkSk : SignalPqxdh.Bytes),
      kr1 = .drKeyResp dk ∧ kr2 = .spkSkResp spkSk ∧
      (dk.rootKey.length == 32 && dk.chainKey.length == 32 &&
        dk.pqrKey.length == 32 && spkSk.length == 32) = true) :
    bhFinishStartSpkGen C K σ sid kr1 kr2 kb = (none, σ) := by
  unfold bhFinishStartSpkGen
  cases bhE2EGuard σ sid with
  | none => rfl
  | some val =>
    rcases val with ⟨_, _, ⟨_, _⟩⟩
    cases kr1 <;> cases kr2 <;> try rfl
    rename_i dk spkSk
    have hF : (dk.rootKey.length == 32 && dk.chainKey.length == 32 &&
        dk.pqrKey.length == 32 && spkSk.length == 32) = false :=
      Bool.eq_false_iff.mpr fun h => hNot ⟨dk, spkSk, rfl, rfl, h⟩
    simp [hF]

private theorem bhE2EFinishStartSpk_of_not_succ_h (bMode? : Option Bool) (σ : BHE2EDrvState S ℓ)
    (sid : SignalPqxdh.SessionId S) (kr1 kr2 : SignalPqxdh.KeyIndResponse) (ac : BitVec 256)
    (hNot : ¬ ∃ (dk : SignalPqxdh.DRKey) (spkSk : SignalPqxdh.Bytes),
      kr1 = .drKeyResp dk ∧ kr2 = .spkSkResp spkSk ∧
      (dk.rootKey.length == 32 && dk.chainKey.length == 32 &&
        dk.pqrKey.length == 32 && spkSk.length == 32) = true) :
    bhE2EFinishStartSpk C K bMode? σ sid kr1 kr2 ac = (none, σ) := by
  unfold bhE2EFinishStartSpk
  cases bhE2EGuard σ sid with
  | none => rfl
  | some val =>
    rcases val with ⟨_, _, ⟨_, _⟩⟩
    cases kr1 <;> cases kr2 <;> try rfl
    rename_i dk spkSk
    have hF : (dk.rootKey.length == 32 && dk.chainKey.length == 32 &&
        dk.pqrKey.length == 32 && spkSk.length == 32) = false :=
      Bool.eq_false_iff.mpr fun h => hNot ⟨dk, spkSk, rfl, rfl, h⟩
    simp [hF]

private theorem bhMkPrefixLazy_bind_of_not_succ_h {α : Type} (k : ℕ) (b_k : Bool)
    (kr1 kr2 : SignalPqxdh.KeyIndResponse) (f : ProbComp α)
    (hNot : ¬ ∃ (dk : SignalPqxdh.DRKey) (spkSk : SignalPqxdh.Bytes),
      kr1 = .drKeyResp dk ∧ kr2 = .spkSkResp spkSk ∧
      (dk.rootKey.length == 32 && dk.chainKey.length == 32 &&
        dk.pqrKey.length == 32 && spkSk.length == 32) = true) :
    (bhMkPrefixLazy k b_k k kr1 kr2 >>= fun _ => f) =
      (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun _ => f) := by
  unfold bhMkPrefixLazy
  simp only [beq_self_eq_true, Bool.and_true, bind_assoc]
  refine bind_congr fun _ => ?_
  split
  · rename_i dk spkSk
    have hF : (dk.rootKey.length == 32 && dk.chainKey.length == 32 &&
        dk.pqrKey.length == 32 && spkSk.length == 32) = false :=
      Bool.eq_false_iff.mpr fun h => hNot ⟨dk, spkSk, rfl, rfl, h⟩
    simp [hF]
  · simp
  · simp

private theorem bhHndlPrefixRedWithSessionTracked_run1_pure (k : ℕ) (b : Bool) (a : Bool)
    (fuel : ℕ) (σH : BHE2EDrvState S ℓ × List τ) :
    (bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).run1 b (pure a) fuel σH =
      pure (.done a σH) :=
  BhShallowTwoStageRed.run1_pure _ b a fuel σH

private theorem bhHndlPrefixRedWithSessionTracked_run1_query_inl (k : ℕ) (b : Bool) (n : ℕ)
    (mx : Fin (n + 1) → OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (fuel : ℕ) (σH : BHE2EDrvState S ℓ × List τ) :
    (bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).run1 b
        (liftM (OracleSpec.query (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) (Sum.inl n)) >>= mx)
        fuel σH =
      (bhFwdU n >>= fun u =>
        (bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).run1 b (mx u) fuel σH) :=
  BhShallowTwoStageRed.run1_query_inl _ b n mx fuel σH

private theorem bhHndlPrefixRedWithSessionTracked_run1_query_inr_zero (k : ℕ) (b : Bool)
    (t : (bhTargetGameSpec S ℓ (BitVec 512)).Domain)
    (mx : (bhTargetGameSpec S ℓ (BitVec 512)).Range t →
      OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (σH : BHE2EDrvState S ℓ × List τ) :
    (bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).run1 b
        (liftM (OracleSpec.query (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) (Sum.inr t)) >>= mx)
        0 σH =
      pure (.done b σH) := by
  simp [BhShallowTwoStageRed.run1, construct_query_bind]

private theorem bhHndlPrefixRedWithSessionTracked_run1_query_inr_succ (k : ℕ) (b : Bool)
    (t : (bhTargetGameSpec S ℓ (BitVec 512)).Domain)
    (mx : (bhTargetGameSpec S ℓ (BitVec 512)).Range t →
      OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (f : ℕ) (σH : BHE2EDrvState S ℓ × List τ) :
    (bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).run1 b
        (liftM (OracleSpec.query (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) (Sum.inr t)) >>= mx)
        (f + 1) σH =
      (bhHndlPrefixHandlePreWithSessionTracked T P ki C K qep decT encT k σH (bhTargetQenc t) >>=
        fun res => match res with
        | .inl (r, σH') =>
          (bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).run1 b
            (mx (bhTargetRdec t r)) f σH'
        | .inr (c, p, σH') => pure (.paused t c p σH' mx)) := by
  rw [BhShallowTwoStageRed.run1_query_inr_succ]
  refine bind_congr fun res => ?_
  rcases res with ⟨r, σH'⟩ | ⟨c, p, σH'⟩ <;> rfl

set_option maxHeartbeats 1200000 in
private theorem simulateQ_bhHndlDrvImplPrefix_mkPrefixLazy_eq_run1_bind
    (k : ℕ) (b_k : Bool)
    (oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    {qB fuel : ℕ}
    (hQ : oa.IsQueryBoundP (isGameQuery (G := bhTargetGameSpec S ℓ (BitVec 512))) qB)
    (hfuel : qB ≤ fuel)
    (σH : BHE2EDrvState S ℓ × List τ) (hAll : BHAllInstsSome σH.1)
    (hle : σH.1.insts.length ≤ k) (hpaused : σH.1.paused = false)
    (hTrackLen : σH.2.length = σH.1.insts.length) :
    (simulateQ (bhHndlE2EDrvImplPrefixWithSessionTracked T ki P C K qep decT encT
        (bhMkPrefixLazy k b_k)) oa).run σH =
      ((fun (a, σH') => (a, ({ σH'.1 with paused := false }, σH'.2))) <$>
        (stageOneAsProbComp
            ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).run1 false oa fuel σH) >>=
          fun m => bhHndlPrefixPlugCont T ki P C K qep decT encT k b_k
            (match m with
             | .done _ _ => bhDefaultPrefixCtx
             | .paused _ c _ _ _ => c, m))) := by
  induction oa using OracleComp.inductionOn generalizing qB fuel σH with
  | pure x =>
    have hσH : ({ σH.1 with paused := false }, σH.2) = σH := by
      rcases σH with ⟨σ, tracks⟩; cases σ; simp_all
    simp [bhStage1ToProb_pure, bhHndlPrefixPlugCont, hσH]
  | query_bind q mx ih =>
    rw [isQueryBoundP_query_bind_iff] at hQ
    cases q with
    | inl n =>
      rw [CryptoGames.CellForgery.run_simulateQ_query_bind]
      have hRun1 :
          stageOneAsProbComp ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).run1
            false (liftM (OracleSpec.query (Sum.inl n)) >>= mx) fuel σH) =
          ((query (spec := unifSpec) n : ProbComp (Fin (n + 1))) >>= fun u =>
            stageOneAsProbComp
              ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).run1 false (mx u)
                fuel σH)) := by
        rw [bhHndlPrefixRedWithSessionTracked_run1_query_inl, bhStage1ToProb_bind,
          bhStage1ToProb_bhFwdU]
      rw [hRun1]
      simp only [bhHndlDrvImplPrefix_run_eq_gen, map_eq_bind_pure_comp,
        Function.comp_def, bind_assoc]
      change ((query (spec := unifSpec) n : ProbComp (Fin (n + 1))) >>= fun u =>
          (simulateQ (bhHndlE2EDrvImplPrefixWithSessionTracked T ki P C K qep decT encT
            (bhMkPrefixLazy k b_k)) (mx u)).run σH) = _
      refine bind_congr fun u => ?_
      simpa only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] using
        ih u (hQ.2 u) hfuel σH hAll hle hpaused hTrackLen
    | inr t =>
      have hpos : 0 < qB := hQ.1.resolve_left (by simp [isGameQuery])
      obtain ⟨m, rfl⟩ : ∃ m, qB = m + 1 := ⟨qB - 1, by omega⟩
      have hqm : ∀ v, (mx v).IsQueryBoundP
          (isGameQuery (G := bhTargetGameSpec S ℓ (BitVec 512))) m := by
        intro v; simpa [isGameQuery] using hQ.2 v
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      have hle_f : m ≤ f := by omega
      rw [CryptoGames.CellForgery.run_simulateQ_query_bind, bhHndlDrvImplPrefix_run_eq_gen]
      rcases t with (kq | ⟨⟨sid⟩⟩) | ⟨i, sq⟩
      · have hRun1 :
            stageOneAsProbComp ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).run1
              false (liftM (OracleSpec.query (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512))
                (Sum.inr (.inl (.inl kq)))) >>= mx) (f + 1) σH) =
            ((bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT (bhMkKeyBitConst true)
                (.inr (.inl (.inl kq)))).run σH >>= fun ⟨r, σH'⟩ =>
              stageOneAsProbComp
                ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).run1 false
                  (mx r) f σH')) := by
          rw [bhHndlPrefixRedWithSessionTracked_run1_query_inr_succ]
          simp only [bhHndlPrefixHandlePreWithSessionTracked, bhTargetQenc, bhTargetRdec,
            bhHndlShallowStepPreNonCtlSessionTracked, bhStage1ToProb_bind, bhStage1ToProb_bhLiftP,
            bind_assoc, pure_bind]
          dsimp only [bhHndlE2EDrvImplGenWithSessionTracked]
          simp only [StateT.run_bind, StateT.run_get, pure_bind]
          by_cases hOk : (!bhHndlDrvKiQueryOk P σH.1.toModelDriverBase kq) = true
          · simp only [hOk, ↓reduceIte, StateT.run_pure, pure_bind]
          · simp only [hOk, Bool.false_eq_true, ↓reduceIte]
            by_cases hRef : bhKiRefusedByInstMeta σH.1.instMeta kq = true
            · simp only [hRef, ↓reduceIte, StateT.run_pure, pure_bind]
            · simp only [hRef, Bool.false_eq_true, ↓reduceIte, stateT_run_liftM, StateT.run_bind,
                StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
        have hLHS_step :
            (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT
              (bhMkPrefixLazy k b_k σH.1.insts.length) (.inr (.inl (.inl kq)))).run σH =
            (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT (bhMkKeyBitConst true)
              (.inr (.inl (.inl kq)))).run σH := rfl
        rw [hLHS_step, hRun1]
        simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc]
        refine prob_bind_congr_of_support _ _ _ (fun ⟨r, σH'⟩ hp => ?_)
        obtain ⟨hAll', hpaused', hTrackLen'⟩ :=
          bhHndlDrvImplGen_const_true_step_props T ki P C K qep decT encT
            (.inr (.inl (.inl kq))) σH hAll hTrackLen hp
        have hlen' :=
          (bhHndlDrvImplGen_step_length T ki P C K qep decT encT (bhMkKeyBitConst true)
            (.inr (.inl (.inl kq))) σH hp).1 rfl
        dsimp only at hlen'
        simpa only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] using
          ih r (hqm r) hle_f σH' hAll' (by omega) (hpaused'.trans hpaused) hTrackLen'
      · have hRun1 :
            stageOneAsProbComp ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).run1
              false (liftM (OracleSpec.query (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512))
                (Sum.inr (.inl (.inr (.startDR sid))))) >>= mx) (f + 1) σH) =
            (bhE2ELocalStartSessionTracked T.init ki C K (some true) σH sid >>= fun ⟨idx?, (σ', tracks')⟩ =>
              if k < σ'.insts.length then
                let ctx : BHPrefixCtx := match σ'.insts[k]? with
                  | some d => { idA := d.idA, idB := d.idB, spkCoins := d.spkCoins }
                  | none => { idA := bhIdKeyOf [], idB := bhIdKeyOf [], spkCoins := 0 }
                let insts' := σ'.insts.mapIdx (fun i d => if i = k then { d with gs := none } else d)
                pure (.paused (.inl (.inr (.startDR sid))) ctx idx?
                  ({ σ' with insts := insts', paused := true }, tracks') mx)
              else
                stageOneAsProbComp
                  ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).run1 false
                    (mx idx?) f (σ', tracks'))) := by
          rw [bhHndlPrefixRedWithSessionTracked_run1_query_inr_succ]
          simp only [bhHndlPrefixHandlePreWithSessionTracked, bhTargetQenc, bhTargetRdec,
            bhShallowStepPreCtlSessionTracked, bhStage1ToProb_bind, bhStage1ToProb_bhLiftP,
            bind_assoc]
          refine bind_congr fun ⟨idx?, σ', tracks'⟩ => ?_
          split_ifs <;> simp [bhStage1ToProb_pure]
          cases σ'.insts[k]? <;> rfl
        rw [hRun1]
        by_cases hlt : σH.1.insts.length < k
        · have hmk : bhMkPrefixLazy k b_k σH.1.insts.length = bhMkKeyBitConst true := by
            funext kr1 kr2
            have hne : σH.1.insts.length ≠ k := Nat.ne_of_lt hlt
            cases kr1 <;> cases kr2 <;> simp [bhMkPrefixLazy, bhMkKeyBitConst, hlt, hne,
              map_eq_bind_pure_comp]
          have hLHS_step :
              (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT
                (bhMkPrefixLazy k b_k σH.1.insts.length) (.inr (.inl (.inr (.startDR sid))))).run σH =
              (bhE2ELocalStartSessionTracked T.init ki C K (some true) σH sid) := by
            rw [hmk]; dsimp only [bhHndlE2EDrvImplGenWithSessionTracked]
            simp only [StateT.run_bind, StateT.run_get, stateT_run_liftM, StateT.run_set,
              StateT.run_pure, bind_assoc, pure_bind, Prod.mk.eta, bind_pure,
              bhE2ELocalStartGenWithSessionTracked_const_eq]
          rw [hLHS_step]
          simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc]
          refine prob_bind_congr_of_support _ _ _ (fun ⟨idx?, σH'⟩ hp => ?_)
          have hp' : (idx?, σH') ∈ support ((bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep
              decT encT (bhMkKeyBitConst true) (.inr (.inl (.inr (.startDR sid))))).run σH) := by
            dsimp only [bhHndlE2EDrvImplGenWithSessionTracked]
            simpa [StateT.run_bind, StateT.run_get, stateT_run_liftM, StateT.run_set,
              StateT.run_pure, bind_assoc, pure_bind, Prod.mk.eta, bind_pure,
              bhE2ELocalStartGenWithSessionTracked_const_eq] using hp
          obtain ⟨hAll', hpaused', hTrackLen'⟩ :=
            bhHndlDrvImplGen_const_true_step_props T ki P C K qep decT encT
              (.inr (.inl (.inr (.startDR sid)))) σH hAll hTrackLen hp'
          have hlen_le := (bhHndlDrvImplGen_step_length T ki P C K qep decT encT
            (bhMkKeyBitConst true) (.inr (.inl (.inr (.startDR sid)))) σH hp').2.2
          dsimp only at hlen_le
          have hNotGt : ¬ (k < σH'.1.insts.length) := by omega
          rcases σH' with ⟨σ', tracks'⟩
          dsimp only at hNotGt hAll' hpaused' hTrackLen' hlen_le ⊢
          simp only [hNotGt, ↓reduceIte]
          simpa only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] using
            ih idx? (hqm idx?) hle_f (σ', tracks') hAll' (by dsimp only; omega)
              (hpaused'.trans hpaused) hTrackLen'
        · rcases σH with ⟨σ, tracks⟩
          dsimp only at hAll hle hpaused hTrackLen hlt ⊢
          have hlen_eq : σ.insts.length = k := by omega
          subst hlen_eq
          dsimp only [bhHndlE2EDrvImplGenWithSessionTracked]
          simp only [StateT.run_bind, StateT.run_get, stateT_run_liftM, StateT.run_set,
            StateT.run_pure, bind_assoc, pure_bind, Prod.mk.eta, bind_pure]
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
              simp only [bind_assoc, pure_bind]
              refine bind_congr fun ⟨kr2, st2⟩ => ?_
              dsimp only
              by_cases hSucc :
                  ∃ (dk' : SignalPqxdh.DRKey) (spkSk : SignalPqxdh.Bytes),
                    SignalPqxdh.KeyIndResponse.drKeyResp dk = .drKeyResp dk' ∧ kr2 = .spkSkResp spkSk ∧
                    (dk'.rootKey.length == 32 && dk'.chainKey.length == 32 &&
                      dk'.pqrKey.length == 32 && spkSk.length == 32) = true
              · rcases hSucc with ⟨dk', spkSk, hdk_eq, rfl, hLen⟩
                cases hdk_eq
                have hMkSucc :
                    bhMkPrefixLazy σ.insts.length b_k σ.insts.length
                      (.drKeyResp dk) (.spkSkResp spkSk) =
                    (do
                      let _ ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
                      let k_fresh ← ($ᵗ SampledSessionKey : ProbComp SampledSessionKey)
                      return (k_fresh, b_k)) := by
                  unfold bhMkPrefixLazy; simp [hLen]
                rw [hMkSucc]
                simp only [bind_assoc, pure_bind]
                refine bind_congr fun ac => ?_
                let σ_true := (bhE2EFinishStartSpk C K (some true) { σ with st := st2 } sid
                  (.drKeyResp dk) (.spkSkResp spkSk) ac).2
                have hG2 : bhE2EGuard { σ with st := st2 } sid = bhE2EGuard σ sid := rfl
                have hIdxTrue :
                    (bhE2EFinishStartSpk C K (some true) { σ with st := st2 } sid
                      (.drKeyResp dk) (.spkSkResp spkSk) ac).1 = some σ.insts.length := by
                  unfold bhE2EFinishStartSpk; rw [hG2, hG]; simp [hLen]
                have hFinishTrue :
                    bhE2EFinishStartSpk C K (some true) { σ with st := st2 } sid
                      (.drKeyResp dk) (.spkSkResp spkSk) ac = (some σ.insts.length, σ_true) :=
                  Prod.ext hIdxTrue rfl
                have hLenTrue : σ.insts.length < σ_true.insts.length := by
                  dsimp only [σ_true, bhE2EFinishStartSpk]; rw [hG2, hG]; simp [hLen]
                have hGetK : σ_true.insts[σ.insts.length]? =
                    some { sid := sid, hdr := hdr,
                           idA := bhIdKeyOf hdr.ikAPk, idB := bhIdKeyOf bnd.ikB,
                           spkCoins := bhBytesWord spkSk,
                           gs := some (initState (sessionSchemeFixedSpk
                             (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K)
                               (bhIdKeyOf hdr.ikAPk) (bhIdKeyOf bnd.ikB))
                             ℓ (bhBytesWord spkSk)).sendPart (bhKeySOf dk ac) true) } := by
                  dsimp only [σ_true, bhE2EFinishStartSpk]; rw [hG2, hG]
                  simp only [hLen, ↓reduceIte]
                  rw [List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
                simp only [hFinishTrue, hLenTrue, ↓reduceIte, hGetK, pure_bind]
                unfold bhHndlPrefixPlugCont
                dsimp only [bhTargetRdec]
                simp only [bind_assoc]
                refine bind_congr fun k_fresh => ?_
                let σ_lazy := (bhFinishStartSpkGen C K { σ with st := st2 } sid
                  (.drKeyResp dk) (.spkSkResp spkSk) (k_fresh, b_k)).2
                have hIdxLazy :
                    (bhFinishStartSpkGen C K { σ with st := st2 } sid
                      (.drKeyResp dk) (.spkSkResp spkSk) (k_fresh, b_k)).1 =
                      some σ.insts.length := by
                  unfold bhFinishStartSpkGen; rw [hG2, hG]; simp [hLen]
                have hLenLazy : σ.insts.length < σ_lazy.insts.length := by
                  dsimp only [σ_lazy, bhFinishStartSpkGen]; rw [hG2, hG]; simp [hLen]
                have hLazyPaused : σ_lazy.paused = false := by
                  dsimp only [σ_lazy, bhFinishStartSpkGen]; rw [hG2, hG]; simp [hLen, hpaused]
                have hTracksSet :
                    (tracks ++ [T.init (bhKeySOf dk ac)]).set σ.insts.length (T.init k_fresh) =
                      tracks ++ [T.init k_fresh] := by
                  simp [hTrackLen]
                have hPlugTracked :
                    bhPlugExtSessionTracked σ.insts.length
                      (initState (sessionSchemeFixedSpk
                        (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K)
                          (bhIdKeyOf hdr.ikAPk) (bhIdKeyOf bnd.ikB))
                        ℓ (bhBytesWord spkSk)).sendPart k_fresh b_k)
                      (T.init k_fresh)
                      ({ σ_true with
                         insts := σ_true.insts.mapIdx
                           (fun i d => if i = σ.insts.length then { d with gs := none } else d),
                         paused := true },
                       tracks ++ [T.init (bhKeySOf dk ac)]) =
                    ({ σ_lazy with paused := true }, tracks ++ [T.init k_fresh]) := by
                  unfold bhPlugExtSessionTracked
                  exact Prod.ext
                    (bhPlugExt_mapIdx_bhFinishStartSpkGen_eq C K σ hAll st2 sid hG dk spkSk
                      hLen ac k_fresh b_k)
                    hTracksSet
                simp only [hIdxLazy, Option.isSome_some, ↓reduceIte]
                rw [simulateQ_bhHndlDrvImplPrefix_mkPrefixLazy_of_gt T ki P C K qep decT encT
                    σ.insts.length b_k (mx (some σ.insts.length))
                    (σ_lazy, tracks ++ [T.init k_fresh]) hLenLazy,
                  hPlugTracked,
                  simulateQ_bhHndlDrvImplGen_with_paused T ki P C K qep decT encT
                    (bhMkKeyBitConst false) (mx (some σ.insts.length))
                    (σ_lazy, tracks ++ [T.init k_fresh]) true]
                have hPres := simulateQ_bhHndlDrvImplGen_preserves_paused T ki P C K qep decT encT
                  (bhMkKeyBitConst false) (mx (some σ.insts.length))
                  (σ_lazy, tracks ++ [T.init k_fresh])
                dsimp only at hPres
                rw [hLazyPaused] at hPres
                simpa only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] using
                  hPres.symm
              · simp only [bhFinishStartSpkGen_of_not_succ_h C K { σ with st := st2 } sid (.drKeyResp dk) kr2 _ hSucc,
                  bhE2EFinishStartSpk_of_not_succ_h C K (some true) { σ with st := st2 } sid (.drKeyResp dk) kr2 _ hSucc,
                  bhMkPrefixLazy_bind_of_not_succ_h σ.insts.length b_k (.drKeyResp dk) kr2 _ hSucc,
                  Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
                refine bind_congr fun _ => ?_
                have hlt_false :
                    ¬ (σ.insts.length < ({ σ with st := st2 } : BHE2EDrvState S ℓ).insts.length) :=
                  Nat.lt_irrefl _
                simp only [hlt_false, ↓reduceIte]
                simpa only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] using
                  ih none (hqm none) hle_f ({ σ with st := st2 }, tracks) hAll le_rfl hpaused hTrackLen
            | _ =>
              have hlt_false :
                  ¬ (σ.insts.length < ({ σ with st := st1 } : BHE2EDrvState S ℓ).insts.length) :=
                Nat.lt_irrefl _
              simp only [pure_bind, hlt_false, ↓reduceIte]
              simpa only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] using
                ih none (hqm none) hle_f ({ σ with st := st1 }, tracks) hAll le_rfl hpaused hTrackLen
      · have hRun1 :
            stageOneAsProbComp ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).run1
              false (liftM (OracleSpec.query (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512))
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
            (bhE2EStepLocalSmSessionTracked T C K qep decT encT σH i sq >>= fun ⟨sr, σH'⟩ =>
              pure (bhUnpackSmResp sq sr, σH')) := by
          dsimp only [bhHndlE2EDrvImplGenWithSessionTracked]
          simp [StateT.run_bind, StateT.run_get, StateT.run_set, pure_bind]
        rw [hLHS_step, hRun1]
        simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
        refine prob_bind_congr_of_support _ _ _ (fun ⟨sr, σH'⟩ hsm => ?_)
        obtain ⟨hAll', hpaused'⟩ :=
          bhE2EStepLocalSmSessionTracked_preserves_allInstsSome T C K qep decT encT σH hAll i sq hsm
        obtain ⟨hInstsLen, hTrLen⟩ :=
          bhE2EStepLocalSmSessionTracked_insts_length_eq T C K qep decT encT σH i sq hsm
        dsimp only at hInstsLen hTrLen
        simpa only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] using
          ih (bhUnpackSmResp sq sr) (hqm _) hle_f σH' hAll' (by omega) (hpaused'.trans hpaused)
            (by omega)

private theorem bhStage1ToProb_hndlEval1_eq_run1_bind (k qTot : ℕ)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) :
    stageOneAsProbComp
        ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval1
          (fun _ => B) () qTot false) =
      (stageOneAsProbComp
          ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).run1 false B qTot
            ({}, [])) >>=
        fun m =>
          pure (match m with
            | .done _ _ => bhDefaultPrefixCtx
            | .paused _ c _ _ _ => c, m)) := by
  unfold BhShallowTwoStageRed.eval1
  dsimp only [bhHndlPrefixRedWithSessionTracked, bhDefaultPrefixCtx]
  simp only [bhStage1ToProb_bind, pure_bind]
  refine bind_congr fun m => ?_
  cases m <;> rfl

private theorem bhHndlPrefixLazyFullExp_eq_bind_extExp (k qTot : ℕ) (b_k : Bool)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (hQ : B.IsQueryBoundP (isGameQuery (G := bhTargetGameSpec S ℓ (BitVec 512))) qTot) :
    bhHndlPrefixLazyFullExpWithSessionTracked T S ki P C K qep decT encT k b_k B =
      (stageOneAsProbComp
          ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval1
            (fun _ => B) () qTot false) >>=
        bhHndlPrefixExtExp T ki P C K qep decT encT k b_k) := by
  unfold bhHndlPrefixLazyFullExpWithSessionTracked
  rw [simulateQ_bhHndlDrvImplPrefix_mkPrefixLazy_eq_run1_bind T ki P C K qep decT encT k b_k B hQ
      le_rfl ({}, []) bhAllInstsSome_empty (Nat.zero_le k) rfl rfl,
    bhStage1ToProb_hndlEval1_eq_run1_bind]
  simp only [bhHndlPrefixExtExp, bhHndlPrefixExtPairExp, map_eq_bind_pure_comp, Function.comp_def,
    bind_assoc, pure_bind]
  congr 1; funext m
  cases m <;>
  · congr 1; funext p; rcases p with ⟨_, _⟩
    simp only [bhHndlComposedPostObsSessionTracked, bhHndlComposedPostObs, bind_pure]; rfl

set_option maxHeartbeats 800000 in
private theorem mem_support_bhStage1ToProb_hndlRun1_props (k : ℕ)
    {oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool} {q f : ℕ}
    (hQ : oa.IsQueryBoundP (isGameQuery (G := bhTargetGameSpec S ℓ (BitVec 512))) q)
    (σH : BHE2EDrvState S ℓ × List τ)
    (hAll : BHAllInstsSome σH.1) (hpaused : σH.1.paused = false)
    (hLen : σH.2.length = σH.1.insts.length) {m}
    (hm : m ∈ support (stageOneAsProbComp
      ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).run1 false oa f σH))) :
    BHMidStage1PropsSessionTracked k q m := by
  induction oa using OracleComp.inductionOn generalizing f σH with
  | pure _ =>
    rw [bhHndlPrefixRedWithSessionTracked_run1_pure, bhStage1ToProb_pure, support_pure,
      Set.mem_singleton_iff] at hm
    subst hm; exact hpaused
  | query_bind t mx ih =>
    rw [isQueryBoundP_query_bind_iff] at hQ
    rcases t with n | ((kq | ⟨⟨sid⟩⟩) | ⟨i, sq⟩)
    · rw [bhHndlPrefixRedWithSessionTracked_run1_query_inl, bhStage1ToProb_bind,
        bhStage1ToProb_bhFwdU, support_bind, Set.mem_iUnion] at hm
      rcases hm with ⟨u, hm⟩
      rw [Set.mem_iUnion] at hm
      exact ih u (hQ.2 u) σH hAll hpaused hLen hm.2
    · have hqm : ∀ v, (mx v).IsQueryBoundP
          (isGameQuery (G := bhTargetGameSpec S ℓ (BitVec 512))) q :=
        fun v => (hQ.2 v).mono (by simp [isGameQuery])
      cases f with
      | zero =>
        rw [bhHndlPrefixRedWithSessionTracked_run1_query_inr_zero, bhStage1ToProb_pure,
          support_pure, Set.mem_singleton_iff] at hm
        subst hm; exact hpaused
      | succ f' =>
        rw [bhHndlPrefixRedWithSessionTracked_run1_query_inr_succ] at hm
        simp only [bhHndlPrefixHandlePreWithSessionTracked, bhTargetQenc, bhTargetRdec,
          bhHndlShallowStepPreNonCtlSessionTracked, bhStage1ToProb_bind, bhStage1ToProb_bhLiftP,
          bind_assoc, pure_bind] at hm
        split_ifs at hm
        · simp only [pure_bind] at hm
          exact ih .noneResp (hqm _) σH hAll hpaused hLen hm
        · simp only [pure_bind] at hm
          exact ih .noneResp (hqm _) σH hAll hpaused hLen hm
        · simp only [bind_assoc, pure_bind, support_bind, Set.mem_iUnion, exists_prop] at hm
          rcases hm with ⟨⟨kr, st'⟩, _, hm⟩
          dsimp only at hm
          have hinsts : (bhE2EMirror { σH.1 with st := st' } kq kr).insts = σH.1.insts := by
            cases kq <;> cases kr <;> rfl
          have hP : (bhE2EMirror { σH.1 with st := st' } kq kr).paused = σH.1.paused := by
            cases kq <;> cases kr <;> rfl
          exact ih kr (hqm _) (bhE2EMirror { σH.1 with st := st' } kq kr, σH.2)
            (fun d hd => by rw [hinsts] at hd; exact hAll d hd)
            (hP.trans hpaused) (by rw [hinsts]; exact hLen) hm
    · have hqm : ∀ v, (mx v).IsQueryBoundP
          (isGameQuery (G := bhTargetGameSpec S ℓ (BitVec 512))) q :=
        fun v => (hQ.2 v).mono (by simp [isGameQuery])
      cases f with
      | zero =>
        rw [bhHndlPrefixRedWithSessionTracked_run1_query_inr_zero, bhStage1ToProb_pure,
          support_pure, Set.mem_singleton_iff] at hm
        subst hm; exact hpaused
      | succ f' =>
        rw [bhHndlPrefixRedWithSessionTracked_run1_query_inr_succ] at hm
        simp only [bhHndlPrefixHandlePreWithSessionTracked, bhTargetQenc, bhTargetRdec,
          bhShallowStepPreCtlSessionTracked, bhStage1ToProb_bind, bhStage1ToProb_bhLiftP,
          bind_assoc] at hm
        rw [support_bind, Set.mem_iUnion] at hm
        rcases hm with ⟨⟨idx?, σ', tracks'⟩, hm⟩
        rw [Set.mem_iUnion] at hm
        rcases hm with ⟨hstart, hm⟩
        dsimp only at hm
        obtain ⟨hAll', hpaused', hLen'⟩ :=
          bhE2ELocalStartSessionTracked_preserves_allInstsSome T.init ki C K true σH hAll hLen sid
            hstart
        by_cases hlt : k < σ'.insts.length
        · simp only [hlt, ↓reduceIte] at hm
          subst hm
          exact ⟨⟨bhPrefixPlugInv_init k σ' hAll' hlt, by simpa using hLen'⟩, hqm⟩
        · simp only [hlt, ↓reduceIte] at hm
          exact ih idx? (hqm _) (σ', tracks') hAll' (hpaused'.trans hpaused) hLen' hm
    · have hqm : ∀ v, (mx v).IsQueryBoundP
          (isGameQuery (G := bhTargetGameSpec S ℓ (BitVec 512))) q :=
        fun v => (hQ.2 v).mono (by simp [isGameQuery])
      cases f with
      | zero =>
        rw [bhHndlPrefixRedWithSessionTracked_run1_query_inr_zero, bhStage1ToProb_pure,
          support_pure, Set.mem_singleton_iff] at hm
        subst hm; exact hpaused
      | succ f' =>
        rw [bhHndlPrefixRedWithSessionTracked_run1_query_inr_succ] at hm
        simp only [bhHndlPrefixHandlePreWithSessionTracked, bhTargetQenc, bhTargetRdec,
          bhHndlShallowStepPreNonCtlSessionTracked, bhStage1ToProb_bind, bhStage1ToProb_bhLiftP,
          bind_assoc, pure_bind, support_bind, Set.mem_iUnion, exists_prop] at hm
        rcases hm with ⟨⟨sr, σH'⟩, hsm, hm⟩
        obtain ⟨hAll', hpaused'⟩ :=
          bhE2EStepLocalSmSessionTracked_preserves_allInstsSome T C K qep decT encT σH hAll i sq hsm
        obtain ⟨hInstLen, hTrLen⟩ :=
          bhE2EStepLocalSmSessionTracked_insts_length_eq T C K qep decT encT σH i sq hsm
        exact ih (bhUnpackSmResp sq sr) (hqm _) σH' hAll' (hpaused'.trans hpaused)
          (by dsimp only at hInstLen hTrLen; rw [hTrLen, hInstLen]; exact hLen) hm

private theorem mem_support_bhStage1ToProb_hndlEval1_props (k qTot : ℕ)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (hQ : B.IsQueryBoundP (isGameQuery (G := bhTargetGameSpec S ℓ (BitVec 512))) qTot)
    {o}
    (ho : o ∈ support (stageOneAsProbComp
      ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval1
        (fun _ => B) () qTot false))) :
    BHMidEval1PropsSessionTracked k qTot o := by
  rw [bhStage1ToProb_hndlEval1_eq_run1_bind] at ho
  simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at ho
  rcases ho with ⟨m, hm, rfl⟩
  have hprops := mem_support_bhStage1ToProb_hndlRun1_props T ki P C K qep decT encT k hQ
    ({}, []) bhAllInstsSome_empty rfl rfl hm
  cases m with
  | done _ _ => exact hprops
  | paused _ _ _ _ _ => exact ⟨rfl, hprops.1, hprops.2⟩

/-! ### Stage-2 `bhPlugExtSessionTracked` commutation & telescope -/

private theorem bhHndlPrefixHandlePost_plugExt_step_bind_eq {α : Type}
    (k : ℕ) (idA idB : IdentityKey) (s : BitVec 256)
    (q : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain)
    (σH : BHE2EDrvState S ℓ × List τ) (gs_ext : ExtState ℓ) (tr_ext : τ)
    (h : BHPrefixPlugInvSessionTracked k idA idB s σH)
    (k1 : (((unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Range q ×
        (BHE2EDrvState S ℓ × List τ)) × ExtState ℓ) × τ → ProbComp α)
    (k2 : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Range q ×
        (BHE2EDrvState S ℓ × List τ) → ProbComp α)
    (hk : ∀ r σH' gs_ext' tr_ext', BHPrefixPlugInvSessionTracked k idA idB s σH' →
      gs_ext'.b = gs_ext.b →
      k1 (((r, σH'), gs_ext'), tr_ext') =
        k2 (r, bhPlugExtSessionTracked k gs_ext' tr_ext' σH')) :
    (((simulateQ (implExtSessionTracked T C (spqrV1SessionUniformCoins C.F K) qep decT encT idA idB s)
        ((bhShallowImplOfHandle bhTargetQenc bhTargetRdec
          (bhHndlPrefixHandlePostWithSessionTracked T P ki C K qep decT encT k) q).run σH)).run
          gs_ext).run tr_ext >>= k1) =
    ((bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT (bhMkKeyBitConst false) q).run
        (bhPlugExtSessionTracked k gs_ext tr_ext σH) >>= k2) := by
  rcases q with n | ((kq | ⟨⟨sid⟩⟩) | ⟨i, sq⟩)
  · change (((simulateQ (implExtSessionTracked T C (spqrV1SessionUniformCoins C.F K) qep decT encT
          idA idB s)
        (bhFwdU (G := CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) n >>=
          fun u => pure (u, σH))).run gs_ext).run tr_ext >>= k1) =
      (((query (spec := unifSpec) n : ProbComp (Fin (n + 1))) >>=
        fun u => pure (u, bhPlugExtSessionTracked k gs_ext tr_ext σH)) >>= k2)
    rw [simulateQ_bind, StateT.run_bind, StateT.run_bind, simulateQ_implExtSessionTracked_bhFwdU_run]
    simp only [simulateQ_pure, StateT.run_pure, bind_assoc, pure_bind]
    exact bind_congr fun u => hk u σH gs_ext tr_ext h rfl
  · let isRef (kq' : SignalPqxdh.KeyIndQuery S) : Bool :=
      bhKiRefusedByInstMeta σH.1.instMeta kq'
    have hL :
        ((simulateQ (implExtSessionTracked T C (spqrV1SessionUniformCoins C.F K) qep decT encT
            idA idB s)
          ((bhShallowImplOfHandle bhTargetQenc bhTargetRdec
            (bhHndlPrefixHandlePostWithSessionTracked T P ki C K qep decT encT k)
            (.inr (.inl (.inl kq)))).run σH)).run gs_ext).run tr_ext =
        (if !bhHndlDrvKiQueryOk P σH.1.toModelDriverBase kq then
          pure (((.noneResp, σH), gs_ext), tr_ext)
        else if isRef kq then
          pure (((.noneResp, σH), gs_ext), tr_ext)
        else
          (ki kq).run σH.1.st >>= fun (kr, st') =>
            pure (((kr, (bhE2EMirror { σH.1 with st := st' } kq kr, σH.2)), gs_ext), tr_ext)) := by
      simp only [bhShallowImplOfHandle, bhHndlPrefixHandlePostWithSessionTracked, bhTargetQenc,
        bhTargetRdec, bhHndlShallowStepPostLocalSessionTracked, StateT.run_mk, simulateQ_bind,
        StateT.run_bind, simulateQ_implExtSessionTracked_bhLiftP_run, simulateQ_pure,
        StateT.run_pure, bind_assoc, pure_bind, isRef]
      split_ifs <;> simp only [bind_assoc, pure_bind]
    have hR :
        (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT (bhMkKeyBitConst false)
          (.inr (.inl (.inl kq)))).run (bhPlugExtSessionTracked k gs_ext tr_ext σH) =
        (if !bhHndlDrvKiQueryOk P σH.1.toModelDriverBase kq then
          pure (.noneResp, bhPlugExtSessionTracked k gs_ext tr_ext σH)
        else if isRef kq then
          pure (.noneResp, bhPlugExtSessionTracked k gs_ext tr_ext σH)
        else
          (ki kq).run σH.1.st >>= fun (kr, st') =>
            pure (kr, bhPlugExtSessionTracked k gs_ext tr_ext
              (bhE2EMirror { σH.1 with st := st' } kq kr, σH.2))) := by
      have hBase : (bhPlugExt gs_ext σH.1).toModelDriverBase = σH.1.toModelDriverBase := rfl
      have hMeta : (bhPlugExt gs_ext σH.1).instMeta = σH.1.instMeta := rfl
      have hSt : (bhPlugExt gs_ext σH.1).st = σH.1.st := rfl
      dsimp only [bhHndlE2EDrvImplGenWithSessionTracked, bhPlugExtSessionTracked, isRef]
      rw [StateT.run_bind, StateT.run_get, pure_bind]
      cases kq <;>
        (dsimp only
         try rw [hBase]
         try rw [hMeta]
         split_ifs <;> first
           | rfl
           | (try rw [hSt]
              simp only [stateT_run_liftM, StateT.run_bind, StateT.run_set, StateT.run_pure,
                bind_assoc, pure_bind]
              refine bind_congr fun ⟨kr, st'⟩ => ?_
              exact congrArg (fun x => pure (kr, x, σH.2.set k tr_ext))
                (bhE2EMirror_bhPlugExt gs_ext { σH.1 with st := st' } _ kr)))
    rw [hL, hR]
    split_ifs
    · simp only [pure_bind]; exact hk .noneResp σH gs_ext tr_ext h rfl
    · simp only [pure_bind]; exact hk .noneResp σH gs_ext tr_ext h rfl
    · simp only [bind_assoc, pure_bind]
      refine bind_congr fun ⟨kr, st'⟩ => ?_
      have hI : (bhE2EMirror { σH.1 with st := st' } kq kr).insts = σH.1.insts := by
        cases kq <;> cases kr <;> rfl
      exact hk kr (bhE2EMirror { σH.1 with st := st' } kq kr, σH.2) gs_ext tr_ext
        ⟨bhPrefixPlugInv_bhE2EMirror h.plug st' kq kr, by rw [hI]; exact h.tracks_len⟩ rfl
  · have hL :
        ((simulateQ (implExtSessionTracked T C (spqrV1SessionUniformCoins C.F K) qep decT encT
            idA idB s)
          ((bhShallowImplOfHandle bhTargetQenc bhTargetRdec
            (bhHndlPrefixHandlePostWithSessionTracked T P ki C K qep decT encT k)
            (.inr (.inl (.inr (.startDR sid))))).run σH)).run gs_ext).run tr_ext =
        (bhE2ELocalStartSessionTracked T.init ki C K (some false) σH sid >>= fun (idx?, σH1) =>
          pure (((idx?, σH1), gs_ext), tr_ext)) := by
      simp only [bhShallowImplOfHandle, bhHndlPrefixHandlePostWithSessionTracked, bhTargetQenc,
        bhTargetRdec, bhHndlShallowStepPostLocalSessionTracked, StateT.run_mk, simulateQ_bind,
        StateT.run_bind, simulateQ_implExtSessionTracked_bhLiftP_run, simulateQ_pure,
        StateT.run_pure, bind_assoc, pure_bind]
    have hR :
        (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT (bhMkKeyBitConst false)
          (.inr (.inl (.inr (.startDR sid))))).run (bhPlugExtSessionTracked k gs_ext tr_ext σH) =
        bhE2ELocalStartSessionTracked T.init ki C K (some false)
          (bhPlugExtSessionTracked k gs_ext tr_ext σH) sid := by
      dsimp only [bhHndlE2EDrvImplGenWithSessionTracked]
      simp only [StateT.run_bind, StateT.run_get, stateT_run_liftM, StateT.run_set, StateT.run_pure,
        bind_assoc, pure_bind, Prod.mk.eta, bind_pure, bhE2ELocalStartGenWithSessionTracked_const_eq]
    obtain ⟨hStartPlug, hStartInv⟩ :=
      bhE2ELocalStartSessionTracked_false_bhPlugExtSessionTracked T.init ki C K σH gs_ext tr_ext h sid
    rw [hL, hR, hStartPlug]
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    exact prob_bind_congr_of_support _ _ _ fun ⟨idx?, σH1⟩ hp =>
      hk idx? σH1 gs_ext tr_ext (hStartInv (idx?, σH1) hp) rfl
  · -- SM query: `bhHndlPrefixHandlePostWithSessionTracked` and `bhHndlE2EDrvImplGenWithSessionTracked`
    -- are definitionally equal on `.inr (.inr ⟨i, sq⟩)` to the non-HNDL versions!
    exact bhPrefixHandlePostWithSessionTracked_plugExt_sm_bind_eq T ki P C K qep decT encT k
      idA idB s i sq σH gs_ext tr_ext h k1 k2 hk

private theorem bhHndlPrefixHandlePost_plugExt_simulateQ_bind_eq {α β : Type}
    (k : ℕ) (idA idB : IdentityKey) (s : BitVec 256)
    (mx : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) α)
    (σH : BHE2EDrvState S ℓ × List τ) (gs_ext : ExtState ℓ) (tr_ext : τ)
    (h : BHPrefixPlugInvSessionTracked k idA idB s σH)
    (k1 : ((α × (BHE2EDrvState S ℓ × List τ)) × ExtState ℓ) × τ → ProbComp β)
    (k2 : α × (BHE2EDrvState S ℓ × List τ) → ProbComp β)
    (hk : ∀ r σH' gs_ext' tr_ext', BHPrefixPlugInvSessionTracked k idA idB s σH' →
      gs_ext'.b = gs_ext.b →
      k1 (((r, σH'), gs_ext'), tr_ext') =
        k2 (r, bhPlugExtSessionTracked k gs_ext' tr_ext' σH')) :
    (((simulateQ (implExtSessionTracked T C (spqrV1SessionUniformCoins C.F K) qep decT encT
          idA idB s)
        ((simulateQ (bhShallowImplOfHandle bhTargetQenc bhTargetRdec
          (bhHndlPrefixHandlePostWithSessionTracked T P ki C K qep decT encT k)) mx).run σH)).run
          gs_ext).run tr_ext >>= k1) =
    ((simulateQ (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT
        (bhMkKeyBitConst false)) mx).run (bhPlugExtSessionTracked k gs_ext tr_ext σH) >>= k2) := by
  induction mx using OracleComp.inductionOn generalizing σH gs_ext tr_ext with
  | pure x =>
    simp only [simulateQ_pure, StateT.run_pure, pure_bind]
    exact hk x σH gs_ext tr_ext h rfl
  | query_bind q m ih =>
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, bind_assoc]
    exact bhHndlPrefixHandlePost_plugExt_step_bind_eq T ki P C K qep decT encT k
      idA idB s q σH gs_ext tr_ext h _ _ (fun u σH' gs_ext' tr_ext' h' hb' =>
        ih u σH' gs_ext' tr_ext' h' (fun r σH'' gs_ext'' tr_ext'' h'' hb'' =>
          hk r σH'' gs_ext'' tr_ext'' h'' (hb''.trans hb')))

private def bhHndlComposedPostObsPlug (b_k : Bool) :
    (Bool × BHE2EDrvState S ℓ) × ExtState ℓ → ProbComp Bool :=
  fun ⟨⟨b', σ⟩, gs_ext⟩ =>
    if !allTestedSessionsFreshHndl P σ.st then do
      let coin ← ($ᵗ Bool : ProbComp Bool)
      return coin
    else
      let w1 := bhE2EDrvWon σ true || ((b_k == true) && gs_ext.win)
      let w0 := bhE2EDrvWon σ false || ((b_k == false) && gs_ext.win)
      return (if w1 then true else if w0 then false else b')

private def bhHndlPrefixRedPost (flip b' : Bool) (σ : BHE2EDrvState S ℓ) : ProbComp Bool :=
  if !allTestedSessionsFreshHndl P σ.st then do
    let coin ← ($ᵗ Bool : ProbComp Bool)
    return (coin ^^ flip)
  else
    let out := if bhE2EDrvWon σ true then true else if bhE2EDrvWon σ false then false else b'
    pure (out ^^ flip)

private theorem bhHndlPrefixHandlePost_plugExt_postObs_bind_eq {β : Type}
    (k : ℕ) (idA idB : IdentityKey) (s : BitVec 256)
    (mx : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (σH : BHE2EDrvState S ℓ × List τ) (gs_ext : ExtState ℓ) (tr_ext : τ)
    (h : BHPrefixPlugInvSessionTracked k idA idB s σH) (f : Bool → ProbComp β) :
    (((simulateQ (implExtSessionTracked T C (spqrV1SessionUniformCoins C.F K) qep decT encT
          idA idB s)
        ((simulateQ (bhShallowImplOfHandle bhTargetQenc bhTargetRdec
          (bhHndlPrefixHandlePostWithSessionTracked T P ki C K qep decT encT k)) mx).run σH)).run
          gs_ext).run tr_ext >>=
      fun x => bhHndlComposedPostObsPlug P gs_ext.b ((x.1.1.1, x.1.1.2.1), x.1.2) >>= f) =
    ((simulateQ (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT
        (bhMkKeyBitConst false)) mx).run (bhPlugExtSessionTracked k gs_ext tr_ext σH) >>=
      fun x => bhHndlComposedPostObsSessionTracked P x >>= f) :=
  bhHndlPrefixHandlePost_plugExt_simulateQ_bind_eq T ki P C K qep decT encT k idA idB s mx
    σH gs_ext tr_ext h _ _ (fun b' σH' gs_ext' tr_ext' h' hb' => by
      congr 1
      unfold bhHndlComposedPostObsPlug bhHndlComposedPostObsSessionTracked bhHndlComposedPostObs
        bhPlugExtSessionTracked
      have hAny : σH'.1.insts.any (fun d => d.gs.isNone) = true := h'.plug.any_isNone_true
      have hSt : (bhPlugExt gs_ext' σH'.1).st = σH'.1.st := rfl
      simp [bhE2EDrvWon_bhPlugExt, hAny, hb', hSt])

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
    ((simulateQ (implExtSessionTracked T C (spqrV1SessionUniformCoins C.F K) qep decT encT
        idA idB s)
      ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval2
        (.paused t c p σH_p cont) flip qTot false)).run gs0).run tr0 =
    (do
      let (((b', σH'), gs_ext), tr_ext) ←
        (((simulateQ (implExtSessionTracked T C (spqrV1SessionUniformCoins C.F K) qep decT encT
            idA idB s)
          ((simulateQ (bhShallowImplOfHandle bhTargetQenc bhTargetRdec
            (bhHndlPrefixHandlePostWithSessionTracked T P ki C K qep decT encT k))
            (cont v)).run ({ σH_p.1 with b := flip }, σH_p.2))).run gs0).run tr0)
      let w ← bhHndlPrefixRedPost P flip b' σH'.1
      return ((w, gs_ext), tr_ext)) := by
  intro v
  change ((simulateQ (implExtSessionTracked T C (spqrV1SessionUniformCoins C.F K) qep decT encT
        idA idB s)
      (bhShallowRunFuel bhTargetQenc bhTargetRdec
        (bhHndlPrefixHandlePostWithSessionTracked T P ki C K qep decT encT k) false (cont v) qTot
        ({ σH_p.1 with b := flip }, σH_p.2) >>= fun p0 =>
        (bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).finish p0.2 p0.1 flip)).run
        gs0).run tr0 = _
  rw [bhShallowRunFuel_eq_simulateQ_with bhTargetQenc bhTargetRdec
      (bhHndlPrefixHandlePostWithSessionTracked T P ki C K qep decT encT k) false (hQ v) le_rfl
      ({ σH_p.1 with b := flip }, σH_p.2)]
  simp only [simulateQ_bind, StateT.run_bind]
  refine prob_bind_congr_of_support _ _ _ (fun x hmem => ?_)
  rcases x with ⟨⟨⟨b', σH'⟩, gs_ext⟩, tr_ext⟩
  have hInv_flip := bhPrefixPlugInvSessionTracked_with_b hInv flip
  have hpaused' : σH'.1.paused = true := by
    have h0 := bhHndlPrefixHandlePost_plugExt_simulateQ_bind_eq T ki P C K qep decT encT k
      idA idB s (cont v) ({ σH_p.1 with b := flip }, σH_p.2) gs0 tr0 hInv_flip
      (fun z => pure z.1.1.2.1.paused) (fun _ => pure true)
      (fun _ σH'' _ _ h'' _ => by rw [h''.plug.paused_true])
    have h2 : σH'.1.paused ∈ support
        ((((simulateQ (implExtSessionTracked T C (spqrV1SessionUniformCoins C.F K) qep decT encT
            idA idB s)
          ((simulateQ (bhShallowImplOfHandle bhTargetQenc bhTargetRdec
            (bhHndlPrefixHandlePostWithSessionTracked T P ki C K qep decT encT k))
            (cont v)).run ({ σH_p.1 with b := flip }, σH_p.2))).run gs0).run tr0) >>=
          fun z => pure z.1.1.2.1.paused) := by
      rw [support_bind]; exact Set.mem_iUnion₂.mpr ⟨(((b', σH'), gs_ext), tr_ext), hmem, by simp⟩
    rw [h0] at h2
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at h2
    rcases h2 with ⟨_, _, hEq⟩; exact hEq
  dsimp only [bhHndlPrefixRedWithSessionTracked, bhHndlShallowFinishPrefix]
  rw [simulateQ_implExtSessionTracked_bhLiftP_run]
  unfold bhHndlPrefixRedPost
  simp only [hpaused', Bool.not_true, Bool.false_eq_true, ↓reduceIte]

private theorem evalDist_bind_pure_false_apply_true_h {α : Type} (c : ProbComp α) :
    𝒟[c >>= fun _ => (pure false : ProbComp Bool)] {true} = 0 := by
  rw [evalDist_bind_apply_lintegral]; simp

private theorem evalDist_hndlExtPairExp_not_fst_eq (k : ℕ) (flip : Bool)
    (o : BHPrefixCtx × Mid (bhTargetGameSpec S ℓ (BitVec 512)) Bool (Option ℕ)
      (BHE2EDrvState S ℓ × List τ) BHPrefixCtx) :
    𝒟[(fun p : Bool × Bool => !p.1 && (p.2 == !flip)) <$>
        bhHndlPrefixExtPairExp T ki P C K qep decT encT k true o] {true} =
    𝒟[(fun p : Bool × Bool => !p.1 && (p.2 == !flip)) <$>
        bhHndlPrefixExtPairExp T ki P C K qep decT encT k false o] {true} := by
  rcases o with ⟨ctx, m⟩
  cases m with
  | done _ _ => rfl
  | paused t c p σH_p cont =>
    unfold bhHndlPrefixExtPairExp
    have h (b_k : Bool) :
        ((fun p0 : Bool × Bool => !p0.1 && (p0.2 == !flip)) <$>
          (bhHndlPrefixPlugCont T ki P C K qep decT encT k b_k
            (ctx, .paused t c p σH_p cont) >>=
            fun x => bhHndlComposedPostObsSessionTracked P x >>= fun y => pure (true, y))) =
        ((bhHndlPrefixPlugCont T ki P C K qep decT encT k b_k
            (ctx, .paused t c p σH_p cont) >>=
            bhHndlComposedPostObsSessionTracked P) >>= fun _ => pure false) := by
      simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind,
        Bool.not_true, Bool.false_and]
    dsimp only
    rw [h true, h false, evalDist_bind_pure_false_apply_true_h, evalDist_bind_pure_false_apply_true_h]

set_option maxHeartbeats 800000 in
private theorem evalDist_hndlExtPairExp_fst_true_le (k qTot : ℕ) (flip : Bool)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (hQ : B.IsQueryBoundP (isGameQuery (G := bhTargetGameSpec S ℓ (BitVec 512))) qTot)
    (o : BHPrefixCtx × Mid (bhTargetGameSpec S ℓ (BitVec 512)) Bool (Option ℕ)
      (BHE2EDrvState S ℓ × List τ) BHPrefixCtx)
    (ho : o ∈ support (stageOneAsProbComp
      ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval1
        (fun _ => B) () qTot false))) :
    𝒟[(fun p : Bool × Bool => p.1 && (p.2 == !flip)) <$>
        bhHndlPrefixExtPairExp T ki P C K qep decT encT k true o] {true} ≤
    𝒟[runRSessionTracked T
        (sessionSchemeFixedSpk
          (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) o.1.idA o.1.idB)
          ℓ o.1.spkCoins)
        (2 + 1) qep (configRefuseEarlyBobCorr decT encT) true
        ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval2 o.2 flip qTot
          false) >>= fun p => pure (p.1.1 || p.1.2.win)] {true} := by
  have hprops := mem_support_bhStage1ToProb_hndlEval1_props T ki P C K qep decT encT k qTot B hQ ho
  rcases o with ⟨ctx, m⟩
  cases m with
  | done b' σH' =>
    unfold bhHndlPrefixExtPairExp
    have h :
        ((fun p : Bool × Bool => p.1 && (p.2 == !flip)) <$>
          (bhHndlPrefixPlugCont T ki P C K qep decT encT k true (ctx, .done b' σH') >>= fun x =>
            bhHndlComposedPostObsSessionTracked P x >>= fun y => pure (false, y))) =
        ((bhHndlPrefixPlugCont T ki P C K qep decT encT k true (ctx, .done b' σH') >>=
            bhHndlComposedPostObsSessionTracked P) >>= fun _ => pure false) := by
      simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, Bool.false_and]
    dsimp only
    rw [h, evalDist_bind_pure_false_apply_true_h]; exact zero_le
  | paused t c p σH_p cont =>
    change ctx = c ∧ BHPrefixPlugInvSessionTracked k ctx.idA ctx.idB ctx.spkCoins σH_p ∧ _ at hprops
    rcases hprops with ⟨rfl, hInv, hQ_cont⟩
    unfold runRSessionTracked bhHndlPrefixExtPairExp bhHndlPrefixPlugCont
    dsimp only
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    refine evalDist_bind_mono_prob ($ᵗ SampledSessionKey) _ _ (fun k_fresh => ?_)
    let spqr := spqrV1SessionUniformCoins C.F K
    let gs0 := initState
      (sessionSchemeFixedSpk (paramsIdsWithSpqr C spqr ctx.idA ctx.idB) ℓ ctx.spkCoins).sendPart
      k_fresh true
    let tr0 := T.init k_fresh
    let v := bhTargetRdec t (.inl (.inr p))
    have hPlugB :
        bhPlugExtSessionTracked k gs0 tr0 ({ σH_p.1 with b := flip }, σH_p.2) =
          ({ (bhPlugExtSessionTracked k gs0 tr0 σH_p).1 with b := flip },
            (bhPlugExtSessionTracked k gs0 tr0 σH_p).2) := rfl
    have hObsB : ∀ (b' : Bool) (σH' : BHE2EDrvState S ℓ × List τ),
        bhHndlComposedPostObsSessionTracked P (b', ({ σH'.1 with b := flip }, σH'.2)) =
        bhHndlComposedPostObsSessionTracked P (b', σH') := fun _ ⟨_, _⟩ => rfl
    have hWithB :
        ((simulateQ (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT
            (bhMkKeyBitConst false)) (cont v)).run (bhPlugExtSessionTracked k gs0 tr0 σH_p) >>=
          fun x => bhHndlComposedPostObsSessionTracked P x >>= fun y => pure (true && (y == !flip))) =
        ((simulateQ (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT
            (bhMkKeyBitConst false)) (cont v)).run
          (bhPlugExtSessionTracked k gs0 tr0 ({ σH_p.1 with b := flip }, σH_p.2)) >>=
          fun x => bhHndlComposedPostObsSessionTracked P x >>= fun y => pure (true && (y == !flip))) := by
      symm
      rw [hPlugB, simulateQ_bhHndlDrvImplGen_with_b]
      simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
      refine bind_congr fun ⟨b', σH'⟩ => by rw [hObsB]
    change 𝒟[((simulateQ (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT
            (bhMkKeyBitConst false)) (cont v)).run (bhPlugExtSessionTracked k gs0 tr0 σH_p) >>=
          fun x => bhHndlComposedPostObsSessionTracked P x >>=
            fun y => pure (true && (y == !flip)))] {true} ≤
      𝒟[((simulateQ (implExtSessionTracked T C spqr qep decT encT ctx.idA ctx.idB ctx.spkCoins)
          ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval2
            (.paused t ctx p σH_p cont) flip qTot false)).run gs0).run tr0 >>=
          fun p0 => pure (p0.1.1 || p0.1.2.win)] {true}
    rw [hWithB,
      simulateQ_implExt_hndlEval2_paused T ki P C K qep decT encT ctx.idA ctx.idB ctx.spkCoins
        k qTot t ctx p σH_p cont hInv hQ_cont flip gs0 tr0,
      ← bhHndlPrefixHandlePost_plugExt_postObs_bind_eq T ki P C K qep decT encT k ctx.idA ctx.idB
        ctx.spkCoins (cont v) ({ σH_p.1 with b := flip }, σH_p.2) gs0 tr0
        (bhPrefixPlugInvSessionTracked_with_b hInv flip)]
    simp only [bind_assoc, pure_bind]
    refine evalDist_bind_mono_prob_of_support _ _ _ (fun x _ => ?_)
    rcases x with ⟨⟨⟨b', σH'⟩, gs_ext⟩, _tr_ext⟩
    have hb0 : gs0.b = true := rfl
    unfold bhHndlComposedPostObsPlug bhHndlPrefixRedPost
    simp only [hb0, beq_self_eq_true, Bool.true_and]
    have hbf : (true == false) = false := rfl
    simp only [hbf, Bool.false_and, Bool.or_false]
    by_cases hC : allTestedSessionsFreshHndl P σH'.1.st = true
    · simp only [hC, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind]
      have hle := slotStep_bool_le_true true true false (bhE2EDrvWon σH'.1 true)
        (bhE2EDrvWon σH'.1 false) gs_ext.win b' flip
      unfold slotStepY1 slotStepWRed slotStepOut at hle
      simpa using evalDist_bind_mono_of_imp (pure ()) (fun _ => _) (fun _ => _) (fun _ => hle)
    · have hNC : (!allTestedSessionsFreshHndl P σH'.1.st) = true := by
        cases hc : allTestedSessionsFreshHndl P σH'.1.st <;> simp_all
      simp only [hNC, ↓reduceIte, bind_assoc, pure_bind]
      refine evalDist_bind_mono_of_imp ($ᵗ Bool) _ _ (fun coin => ?_)
      have hle := slotStep_bool_le_true true false coin (bhE2EDrvWon σH'.1 true)
        (bhE2EDrvWon σH'.1 false) gs_ext.win b' flip
      unfold slotStepY1 slotStepWRed at hle
      simpa using hle

set_option maxHeartbeats 800000 in
private theorem evalDist_runRSessionTracked_le_hndlExtPairExp_fst_false (k qTot : ℕ) (flip : Bool)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (hQ : B.IsQueryBoundP (isGameQuery (G := bhTargetGameSpec S ℓ (BitVec 512))) qTot)
    (o : BHPrefixCtx × Mid (bhTargetGameSpec S ℓ (BitVec 512)) Bool (Option ℕ)
      (BHE2EDrvState S ℓ × List τ) BHPrefixCtx)
    (ho : o ∈ support (stageOneAsProbComp
      ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval1
        (fun _ => B) () qTot false))) :
    𝒟[runRSessionTracked T
        (sessionSchemeFixedSpk
          (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) o.1.idA o.1.idB)
          ℓ o.1.spkCoins)
        (2 + 1) qep (configRefuseEarlyBobCorr decT encT) false
        ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval2 o.2 flip qTot
          false) >>= fun p => pure (p.1.1 && !p.1.2.win)] {true} ≤
    𝒟[(fun p : Bool × Bool => p.1 && (p.2 == !flip)) <$>
        bhHndlPrefixExtPairExp T ki P C K qep decT encT k false o] {true} := by
  have hprops := mem_support_bhStage1ToProb_hndlEval1_props T ki P C K qep decT encT k qTot B hQ ho
  rcases o with ⟨ctx, m⟩
  cases m with
  | done b' σH' =>
    have hpaused : σH'.1.paused = false := hprops
    unfold runRSessionTracked
    change 𝒟[($ᵗ SampledSessionKey : ProbComp SampledSessionKey) >>= fun k_fresh =>
        let gs0 := initState
          (sessionSchemeFixedSpk
            (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) ctx.idA ctx.idB)
            ℓ ctx.spkCoins).sendPart k_fresh false
        let tr0 := T.init k_fresh
        ((simulateQ (implExtSessionTracked T C (spqrV1SessionUniformCoins C.F K) qep decT encT
            ctx.idA ctx.idB ctx.spkCoins)
          (bhLiftP (G := CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
            (bhHndlShallowFinishPrefix P σH'.1 b' flip))).run gs0).run tr0 >>=
          fun p => pure (p.1.1 && !p.1.2.win)] {true} ≤ _
    have hDone : ∀ k_fresh : SampledSessionKey,
        (let gs0 := initState
          (sessionSchemeFixedSpk
            (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) ctx.idA ctx.idB)
            ℓ ctx.spkCoins).sendPart k_fresh false
         let tr0 := T.init k_fresh
         ((simulateQ (implExtSessionTracked T C (spqrV1SessionUniformCoins C.F K) qep decT encT
            ctx.idA ctx.idB ctx.spkCoins)
          (bhLiftP (G := CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
            (bhHndlShallowFinishPrefix P σH'.1 b' flip))).run gs0).run tr0 >>=
          fun p => pure (p.1.1 && !p.1.2.win)) = pure false := by
      intro k_fresh
      dsimp only [bhHndlShallowFinishPrefix]
      rw [simulateQ_implExtSessionTracked_bhLiftP_run]
      simp [hpaused]
    simp only [hDone, evalDist_bind_pure_false_apply_true_h]; exact zero_le
  | paused t c p σH_p cont =>
    change ctx = c ∧ BHPrefixPlugInvSessionTracked k ctx.idA ctx.idB ctx.spkCoins σH_p ∧ _ at hprops
    rcases hprops with ⟨rfl, hInv, hQ_cont⟩
    unfold runRSessionTracked bhHndlPrefixExtPairExp bhHndlPrefixPlugCont
    dsimp only
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    refine evalDist_bind_mono_prob ($ᵗ SampledSessionKey) _ _ (fun k_fresh => ?_)
    let spqr := spqrV1SessionUniformCoins C.F K
    let gs0 := initState
      (sessionSchemeFixedSpk (paramsIdsWithSpqr C spqr ctx.idA ctx.idB) ℓ ctx.spkCoins).sendPart
      k_fresh false
    let tr0 := T.init k_fresh
    let v := bhTargetRdec t (.inl (.inr p))
    have hPlugB :
        bhPlugExtSessionTracked k gs0 tr0 ({ σH_p.1 with b := flip }, σH_p.2) =
          ({ (bhPlugExtSessionTracked k gs0 tr0 σH_p).1 with b := flip },
            (bhPlugExtSessionTracked k gs0 tr0 σH_p).2) := rfl
    have hObsB : ∀ (b' : Bool) (σH' : BHE2EDrvState S ℓ × List τ),
        bhHndlComposedPostObsSessionTracked P (b', ({ σH'.1 with b := flip }, σH'.2)) =
        bhHndlComposedPostObsSessionTracked P (b', σH') := fun _ ⟨_, _⟩ => rfl
    have hWithB :
        ((simulateQ (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT
            (bhMkKeyBitConst false)) (cont v)).run (bhPlugExtSessionTracked k gs0 tr0 σH_p) >>=
          fun x => bhHndlComposedPostObsSessionTracked P x >>= fun y => pure (true && (y == !flip))) =
        ((simulateQ (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT
            (bhMkKeyBitConst false)) (cont v)).run
          (bhPlugExtSessionTracked k gs0 tr0 ({ σH_p.1 with b := flip }, σH_p.2)) >>=
          fun x => bhHndlComposedPostObsSessionTracked P x >>= fun y => pure (true && (y == !flip))) := by
      symm
      rw [hPlugB, simulateQ_bhHndlDrvImplGen_with_b]
      simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
      refine bind_congr fun ⟨b', σH'⟩ => by rw [hObsB]
    change 𝒟[((simulateQ (implExtSessionTracked T C spqr qep decT encT ctx.idA ctx.idB ctx.spkCoins)
          ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval2
            (.paused t ctx p σH_p cont) flip qTot false)).run gs0).run tr0 >>=
          fun p0 => pure (p0.1.1 && !p0.1.2.win)] {true} ≤
      𝒟[((simulateQ (bhHndlE2EDrvImplGenWithSessionTracked T ki P C K qep decT encT
            (bhMkKeyBitConst false)) (cont v)).run (bhPlugExtSessionTracked k gs0 tr0 σH_p) >>=
          fun x => bhHndlComposedPostObsSessionTracked P x >>=
            fun y => pure (true && (y == !flip)))] {true}
    rw [hWithB,
      simulateQ_implExt_hndlEval2_paused T ki P C K qep decT encT ctx.idA ctx.idB ctx.spkCoins
        k qTot t ctx p σH_p cont hInv hQ_cont flip gs0 tr0,
      ← bhHndlPrefixHandlePost_plugExt_postObs_bind_eq T ki P C K qep decT encT k ctx.idA ctx.idB
        ctx.spkCoins (cont v) ({ σH_p.1 with b := flip }, σH_p.2) gs0 tr0
        (bhPrefixPlugInvSessionTracked_with_b hInv flip)]
    simp only [bind_assoc, pure_bind]
    refine evalDist_bind_mono_prob_of_support _ _ _ (fun x _ => ?_)
    rcases x with ⟨⟨⟨b', σH'⟩, gs_ext⟩, _tr_ext⟩
    have hb0 : gs0.b = false := rfl
    unfold bhHndlComposedPostObsPlug bhHndlPrefixRedPost
    simp only [hb0, beq_self_eq_true, Bool.true_and]
    have hbf : (false == true) = false := rfl
    simp only [hbf, Bool.false_and, Bool.or_false]
    by_cases hC : allTestedSessionsFreshHndl P σH'.1.st = true
    · simp only [hC, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind]
      have hle := slotStep_bool_le_false true true false (bhE2EDrvWon σH'.1 true)
        (bhE2EDrvWon σH'.1 false) gs_ext.win b' flip
      unfold slotStepY0 slotStepWRed slotStepOut at hle
      simpa using evalDist_bind_mono_of_imp (pure ()) (fun _ => _) (fun _ => _) (fun _ => hle)
    · have hNC : (!allTestedSessionsFreshHndl P σH'.1.st) = true := by
        cases hc : allTestedSessionsFreshHndl P σH'.1.st <;> simp_all
      simp only [hNC, ↓reduceIte, bind_assoc, pure_bind]
      refine evalDist_bind_mono_of_imp ($ᵗ Bool) _ _ (fun coin => ?_)
      have hle := slotStep_bool_le_false true false coin (bhE2EDrvWon σH'.1 true)
        (bhE2EDrvWon σH'.1 false) gs_ext.win b' flip
      unfold slotStepY0 slotStepWRed at hle
      simpa using hle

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
  rw [boolBias_bhE2EHndlExp_false_eq_boolDist_prefixHyb_endpoints T ki P C K qep decT encT
      qStart B hQStart, Measure.boolDist_comm]
  refine (Measure.boolDist_le_sum_range
    (fun k => 𝒟[bhHndlPrefixHybExpWithSessionTracked T S ki P C K qep decT encT k B]) qStart).trans ?_
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Measure.boolDist_comm,
    ← bhHndlPrefixExactFullExp_true_eq T ki P C K qep decT encT k B,
    ← bhHndlPrefixExactFullExp_false_eq T ki P C K qep decT encT k B,
    ← evalDist_bhHndlPrefixLazyFullExp_eq_Exact T P C K qep decT encT k true B,
    ← evalDist_bhHndlPrefixLazyFullExp_eq_Exact T P C K qep decT encT k false B,
    bhHndlPrefixLazyFullExp_eq_bind_extExp T ki P C K qep decT encT k qTot true B hQTot,
    bhHndlPrefixLazyFullExp_eq_bind_extExp T ki P C K qep decT encT k qTot false B hQTot]
  refine boolDist_le_iSup_flip_of_beq_not_le _ _ _ (fun flip => ?_)
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc]
  let oa := stageOneAsProbComp
    ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval1
      (fun _ => B) () qTot false)
  have hdec : ∀ b : Bool,
      𝒟[oa >>= fun o => bhHndlPrefixExtExp T ki P C K qep decT encT k b o >>=
          fun x => pure (x == !flip)] {true} =
        𝒟[oa >>= fun o =>
          (fun p : Bool × Bool => p.1 && (p.2 == !flip)) <$>
            bhHndlPrefixExtPairExp T ki P C K qep decT encT k b o] {true} +
        𝒟[oa >>= fun o =>
          (fun p : Bool × Bool => !p.1 && (p.2 == !flip)) <$>
            bhHndlPrefixExtPairExp T ki P C K qep decT encT k b o] {true} :=
    fun b => evalDist_bind_apply_eq_add _ _ _ _ true fun o => by
      unfold bhHndlPrefixExtExp
      simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
      exact evalDist_bind_fst_or_not_fst _ flip
  have h0 :
      𝒟[oa >>= fun o => (fun p : Bool × Bool => !p.1 && (p.2 == !flip)) <$>
          bhHndlPrefixExtPairExp T ki P C K qep decT encT k true o] {true} =
        𝒟[oa >>= fun o => (fun p : Bool × Bool => !p.1 && (p.2 == !flip)) <$>
          bhHndlPrefixExtPairExp T ki P C K qep decT encT k false o] {true} :=
    evalDist_bind_congr_prob_of_support _ _ _ fun o _ =>
      evalDist_hndlExtPairExp_not_fst_eq T ki P C K qep decT encT k flip o
  have h1 :
      𝒟[oa >>= fun o => (fun p : Bool × Bool => p.1 && (p.2 == !flip)) <$>
          bhHndlPrefixExtPairExp T ki P C K qep decT encT k true o] {true} ≤
        𝒟[oa >>= fun o => runRSessionTracked T
            (sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K)
              o.1.idA o.1.idB) ℓ o.1.spkCoins)
            (2 + 1) qep (configRefuseEarlyBobCorr decT encT) true
            ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval2 o.2 flip qTot
              false) >>= fun p => pure (p.1.1 || p.1.2.win)] {true} :=
    evalDist_bind_mono_prob_of_support _ _ _ fun o ho =>
      evalDist_hndlExtPairExp_fst_true_le T ki P C K qep decT encT k qTot flip B hQTot o ho
  have h2 :
      𝒟[oa >>= fun o => runRSessionTracked T
            (sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K)
              o.1.idA o.1.idB) ℓ o.1.spkCoins)
            (2 + 1) qep (configRefuseEarlyBobCorr decT encT) false
            ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval2 o.2 flip qTot
              false) >>= fun p => pure (p.1.1 && !p.1.2.win)] {true} ≤
        𝒟[oa >>= fun o => (fun p : Bool × Bool => p.1 && (p.2 == !flip)) <$>
          bhHndlPrefixExtPairExp T ki P C K qep decT encT k false o] {true} :=
    evalDist_bind_mono_prob_of_support _ _ _ fun o ho =>
      evalDist_runRSessionTracked_le_hndlExtPairExp_fst_false T ki P C K qep decT encT k qTot flip B
        hQTot o ho
  have h3 := Measure.apply_true_le_add_boolDist
    𝒟[oa >>= fun o => runRSessionTracked T
        (sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K)
          o.1.idA o.1.idB) ℓ o.1.spkCoins) (2 + 1) qep (configRefuseEarlyBobCorr decT encT) true
        ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval2 o.2 flip qTot false) >>=
        fun p => pure (p.1.1 || p.1.2.win)]
    𝒟[oa >>= fun o => runRSessionTracked T
        (sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K)
          o.1.idA o.1.idB) ℓ o.1.spkCoins) (2 + 1) qep (configRefuseEarlyBobCorr decT encT) false
        ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval2 o.2 flip qTot false) >>=
        fun p => pure (p.1.1 && !p.1.2.win)]
  have hb := boolBias_mix_gameRSessionTracked_eq T oa
    (fun o => sessionSchemeFixedSpk
      (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) o.1.idA o.1.idB) ℓ o.1.spkCoins)
    (2 + 1) qep (configRefuseEarlyBobCorr decT encT)
    (fun o => (bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval2 o.2 flip qTot false)
  beta_reduce at hb
  simp only [map_eq_bind_pure_comp, Function.comp_def] at hb
  change 𝒟[oa >>= fun o => bhHndlPrefixExtExp T ki P C K qep decT encT k true o >>=
      fun x => pure (x == !flip)] {true} ≤
    𝒟[oa >>= fun o => bhHndlPrefixExtExp T ki P C K qep decT encT k false o >>=
      fun x => pure (x == !flip)] {true} +
    𝒟[oa >>= fun o => gameRSessionTracked T
        (sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K)
          o.1.idA o.1.idB) ℓ o.1.spkCoins)
        (2 + 1) qep (configRefuseEarlyBobCorr decT encT)
        ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval2 o.2 flip qTot false) >>=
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
    (hstep : ∀ t s, (h s (qenc t)).IsQueryBoundP P_tgt (if p t then 1 else 0))
    {α : Type} (dflt : α) :
    ∀ {oa : OracleComp (unifSpec + G) α} {q : ℕ},
      oa.IsQueryBoundP (fun x => Sum.elim (fun _ => false) p x = true) q →
      ∀ (fuel : ℕ) (s : St),
        (bhShallowRunFuel qenc rdec h dflt oa fuel s).IsQueryBoundP P_tgt q := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure _ => intro q _ fuel s; simp [bhShallowRunFuel]
  | query_bind t mx ih =>
    intro q hq fuel s
    rw [isQueryBoundP_query_bind_iff] at hq
    cases t with
    | inl n =>
      simpa [bhShallowRunFuel] using isQueryBoundP_bind (hU n)
        (fun u _ => ih u (q := q) ((hq.2 u).mono (by simp)) fuel s)
    | inr g =>
      cases fuel with
      | zero => simp [bhShallowRunFuel]
      | succ f =>
        simp only [bhShallowRunFuel_query_inr_succ]
        by_cases hpg : p g = true
        · have hpos : 0 < q := hq.1.resolve_left (by simp [hpg])
          have hh : (h s (qenc g)).IsQueryBoundP P_tgt 1 := by simpa [hpg] using hstep g s
          exact (isQueryBoundP_bind hh
            (fun res _ => ih (rdec g res.1) (q := q - 1)
              ((hq.2 _).mono (by simp [hpg])) f res.2)).mono (by omega)
        · have hh : (h s (qenc g)).IsQueryBoundP P_tgt 0 := by simpa [hpg] using hstep g s
          exact (isQueryBoundP_bind hh
            (fun res _ => ih (rdec g res.1) (q := q)
              ((hq.2 _).mono (by simp [hpg])) f res.2)).mono (by omega)

private theorem isQueryBoundP_paused_of_mem_support_shallow_run1_h
    {ι κ Q R rIn aIn aOut ch rIn2 out σ π : Type}
    {T_spec : OracleSpec ι} {G : OracleSpec κ}
    (Red : BhShallowTwoStageRed G T_spec Q R rIn aIn aOut ch rIn2 out σ π)
    {P_src : (unifSpec + G).Domain → Prop} [DecidablePred P_src]
    (impl : QueryImpl (unifSpec + T_spec) ProbComp)
    {α : Type} (dflt : α) :
    ∀ {oa : OracleComp (unifSpec + G) α} {q : ℕ},
      oa.IsQueryBoundP P_src q →
      ∀ (fuel : ℕ) (s : σ) (t : κ) (c : ch) (p : π)
        (s' : σ) (cont : G t → OracleComp (unifSpec + G) α),
        Mid.paused t c p s' cont ∈ support (simulateQ impl (Red.run1 dflt oa fuel s)) →
        ∀ v, (cont v).IsQueryBoundP P_src q := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure _ =>
    intro q _ fuel s t c p s' cont hmem
    simp [BhShallowTwoStageRed.run1_pure, simulateQ_pure] at hmem
  | query_bind q_oa mx ih =>
    intro q hq fuel s t c p s' cont hmem
    rw [isQueryBoundP_query_bind_iff] at hq
    have hmx : ∀ u, (mx u).IsQueryBoundP P_src q := fun u =>
      (hq.2 u).mono (by split_ifs <;> omega)
    cases q_oa with
    | inl n =>
      simp only [BhShallowTwoStageRed.run1_query_inl, simulateQ_bind, support_bind,
        Set.mem_iUnion] at hmem
      rcases hmem with ⟨u, _, hmem⟩
      exact ih u (hmx u) fuel s t c p s' cont hmem
    | inr g =>
      cases fuel with
      | zero =>
        simp [BhShallowTwoStageRed.run1, construct_query_bind, simulateQ_pure] at hmem
      | succ f =>
        simp only [BhShallowTwoStageRed.run1_query_inr_succ, simulateQ_bind, support_bind,
          Set.mem_iUnion] at hmem
        rcases hmem with ⟨res, _, hmem⟩
        rcases res with ⟨v, s₁⟩ | ⟨c₁, p₁, s₁⟩
        · exact ih (Red.rdec g v) (hmx _) f s₁ t c p s' cont hmem
        · simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff, Mid.paused.injEq] at hmem
          rcases hmem with ⟨rfl, _, _, _, hcont⟩
          cases hcont
          exact hmx

private theorem isQueryBoundP_paused_of_mem_support_shallow_eval1_h
    {ι κ Q R rIn aIn aOut ch rIn2 out σ π : Type}
    {T_spec : OracleSpec ι} {G : OracleSpec κ}
    (Red : BhShallowTwoStageRed G T_spec Q R rIn aIn aOut ch rIn2 out σ π)
    {P_src : (unifSpec + G).Domain → Prop} [DecidablePred P_src]
    (impl : QueryImpl (unifSpec + T_spec) ProbComp)
    (A : aIn → OracleComp (unifSpec + G) aOut)
    (x : rIn) (fuel : ℕ) (dflt : aOut) (q : ℕ)
    (hA : ∀ a, (A a).IsQueryBoundP P_src q)
    (c0 : ch) (t : κ) (c : ch) (p : π)
    (s' : σ) (cont : G t → OracleComp (unifSpec + G) aOut)
    (hmem : (c0, Mid.paused t c p s' cont) ∈ support (simulateQ impl (Red.eval1 A x fuel dflt))) :
    ∀ v, (cont v).IsQueryBoundP P_src q := by
  unfold BhShallowTwoStageRed.eval1 at hmem
  simp only [simulateQ_bind, support_bind, Set.mem_iUnion] at hmem
  rcases hmem with ⟨⟨a, s⟩, _, m, hm, hfin⟩
  cases m with
  | done _ _ =>
    simp only [simulateQ_bind, simulateQ_pure, support_bind, support_pure,
      Set.mem_iUnion, Set.mem_singleton_iff, Prod.mk.injEq, reduceCtorEq, and_false] at hfin
    rcases hfin with ⟨_, _, hfalse⟩; exact False.elim hfalse
  | paused t₁ c₁ p₁ s₁ cont₁ =>
    simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hfin
    rcases hfin with ⟨_, hmid⟩
    rw [← hmid] at hm
    exact isQueryBoundP_paused_of_mem_support_shallow_run1_h Red impl dflt (hA a)
      fuel s t c p s' cont hm

private theorem isSmCorr_of_bhFilterSmQuery {d : BHModelInst S ℓ}
    {im : CryptoVerification.E2E.ModelDriverInstanceMeta S}
    {q q' : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain}
    (h : bhFilterSmQuery d im q = some q') :
    isSmCorrQuery (St := GhostState Bytes) (.inr q') =
      isSmCorrQuery (St := GhostState Bytes) (.inr q) := by
  rcases q with (((_ | _) | ⟨p, c⟩) | ⟨p, c⟩) | _
  · injection h with h'; subst h'; rfl
  · injection h with h'; subst h'; rfl
  · cases p with
    | A =>
      dsimp only [bhFilterSmQuery] at h; split_ifs at h
      injection h with h'; subst h'; rfl
    | B =>
      dsimp only [bhFilterSmQuery] at h; split_ifs at h
      · cases hdec : CryptoVerification.E2E.bhDecodePreKeyMsgE c <;> rw [hdec] at h
        · nomatch h
        · dsimp only at h; split_ifs at h; injection h with h'; subst h'; rfl
      · cases hdec : CryptoVerification.E2E.bhDecodePreKeyMsgE c <;> rw [hdec] at h
        · injection h with h'; subst h'; rfl
        · dsimp only at h; split_ifs at h; injection h with h'; subst h'; rfl
  · cases p with
    | A =>
      dsimp only [bhFilterSmQuery] at h; split_ifs at h
      injection h with h'; subst h'; rfl
    | B =>
      dsimp only [bhFilterSmQuery] at h; split_ifs at h
      cases hdec : CryptoVerification.E2E.bhDecodePreKeyMsgE c <;> rw [hdec] at h
      · injection h with h'; subst h'; rfl
      · dsimp only at h; split_ifs at h; injection h with h'; subst h'; rfl
  · injection h with h'; subst h'; rfl

private theorem bhShallowCheckExtSm_ne_k_is_inl (k : ℕ) (σ : BHE2EDrvState S ℓ) (i : ℕ)
    (sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    (hne : i ≠ k) :
    ∃ r, bhShallowCheckExtSm k σ i sq = .inl r := by
  rw [checkExtSm_eval_eq_filter]
  have h1 : (i != k || !bhE2EDrvInstClean σ k) = true := by simp [bne_iff_ne.mpr hne]
  simp [h1]

private theorem bhShallowCheckExtSm_not_corr_eq_inr_not_corr (k : ℕ) (σ : BHE2EDrvState S ℓ)
    (i : ℕ) (sq sq' : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    (h : bhShallowCheckExtSm k σ i sq = .inr sq')
    (hnc : isSmCorrQuery (St := GhostState Bytes) (.inr sq) = false) :
    isSmCorrQuery (St := GhostState Bytes) (.inr sq') = false := by
  rw [checkExtSm_eval_eq_filter] at h
  split_ifs at h
  cases h1 : σ.insts[k]? with
  | none => simp [h1] at h
  | some d =>
    cases h2 : σ.instMeta[k]? with
    | none => simp [h1, h2] at h
    | some im =>
      simp only [h1, h2] at h
      split_ifs at h
      cases hf : bhFilterSmQuery d im sq with
      | none => simp [hf] at h
      | some q' =>
        simp only [hf, Sum.inr.injEq] at h; subst h
        rw [isSmCorr_of_bhFilterSmQuery hf, hnc]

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
  have hInstK : B.IsQueryBoundP
      (fun q => bhClassifyTarget (fun _ => false) (fun _ => false) (fun i => i == k) q = true)
      (qs k) := hB.2.2.2.2.2.2.2.2 k hk
  have hInlSm : ∀ n, ¬ isSmTargetQuery ℓ (.inl n) := fun _ h => by simp [isSmTargetQuery] at h
  rcases o with ⟨ctx, m⟩
  cases m with
  | done b' σH' =>
    dsimp only [BhShallowTwoStageRed.eval2, bhHndlPrefixRedWithSessionTracked, MakesAtMostQueries]
    simp only [pure_bind]
    refine Computational.Proofs.GameHop.StateSim.isQueryBoundP_congr_pred ?_
      ((isQueryBoundP_bhLiftP_gen (P_tgt := isSmTargetQuery ℓ) hInlSm _).mono (Nat.zero_le _))
    intro q; cases q <;> simp [isSmTargetQuery]
  | paused t c p σH_p cont =>
    have hcont : ∀ v, (cont v).IsQueryBoundP
        (fun x => Sum.elim (fun _ => false)
          (bhClassifyTargetOnly (fun _ => false) (fun _ => false) (fun i => i == k)) x = true)
        (qs k) :=
      isQueryBoundP_paused_of_mem_support_shallow_eval1_h
        (bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k) _
        (fun _ => B) () qTot false (qs k)
        (fun _ => isQueryBoundP_congr_pred (fun q => by cases q <;> rfl) hInstK)
        ctx t c p σH_p cont ho
    dsimp only [BhShallowTwoStageRed.eval2, bhHndlPrefixRedWithSessionTracked, MakesAtMostQueries]
    have hStep : ∀ (g : (bhTargetGameSpec S ℓ (BitVec 512)).Domain) (s : BHE2EDrvState S ℓ × List τ),
        (bhHndlPrefixHandlePostWithSessionTracked T P ki C K qep decT encT k s
          (bhTargetQenc g)).IsQueryBoundP (isSmTargetQuery ℓ)
          (if bhClassifyTargetOnly (fun _ => false) (fun _ => false) (fun i => i == k) g then 1 else 0) := by
      intro g s
      rcases g with ((kq | ⟨⟨sid⟩⟩) | ⟨i, sq⟩)
      · exact isQueryBoundP_bhLiftP_gen (P_tgt := isSmTargetQuery ℓ) hInlSm _
      · exact isQueryBoundP_bhLiftP_gen (P_tgt := isSmTargetQuery ℓ) hInlSm _
      · dsimp only [bhHndlPrefixHandlePostWithSessionTracked, bhTargetQenc, bhClassifyTargetOnly]
        by_cases hik : i = k
        · subst hik; simp only [beq_self_eq_true, ↓reduceIte]
          cases bhShallowCheckExtSm i s.1 i sq with
          | inl _ => exact (isQueryBoundP_bhLiftP_gen (P_tgt := isSmTargetQuery ℓ) hInlSm _).mono (by omega)
          | inr sq' =>
            exact (isQueryBoundP_bind
              ((isQueryBoundP_query_iff (isSmTargetQuery ℓ) (.inr sq') 1).2 (fun _ => by omega))
              fun _ _ => isQueryBoundP_pure (isSmTargetQuery ℓ) _ 0).mono (by omega)
        · rcases bhShallowCheckExtSm_ne_k_is_inl k s.1 i sq hik with ⟨r, hr⟩
          simp only [beq_false_of_ne hik, Bool.false_eq_true, ↓reduceIte, hr]
          exact isQueryBoundP_bhLiftP_gen (P_tgt := isSmTargetQuery ℓ) hInlSm _
    have hRun := bhShallowRunFuel_queryBound_of_step_le_h bhTargetQenc bhTargetRdec
      (bhHndlPrefixHandlePostWithSessionTracked T P ki C K qep decT encT k)
      (fun n => isQueryBoundP_bhFwdU_gen (P_tgt := isSmTargetQuery ℓ) hInlSm n) hStep false
      (hcont (bhTargetRdec t (.inl (.inr p)))) qTot
      ({ σH_p.1 with b := flip }, σH_p.2)
    have hRes : ((pure (.inl (.inr p), ({ σH_p.1 with b := flip }, σH_p.2)) :
        OracleComp (unifSpec + CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) _) >>=
        fun x => bhShallowRunFuel bhTargetQenc bhTargetRdec
          (bhHndlPrefixHandlePostWithSessionTracked T P ki C K qep decT encT k) false
          (cont (bhTargetRdec t x.1)) qTot x.2 >>= fun y =>
          bhLiftP (G := CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
            (bhHndlShallowFinishPrefix P y.2.1 y.1 flip)).IsQueryBoundP (isSmTargetQuery ℓ) (qs k) := by
      simp only [pure_bind]
      exact (isQueryBoundP_bind hRun fun y _ =>
        isQueryBoundP_bhLiftP_gen (P_tgt := isSmTargetQuery ℓ) hInlSm _).mono (by omega)
    refine Computational.Proofs.GameHop.StateSim.isQueryBoundP_congr_pred ?_ hRes
    intro q; cases q <;> simp [isSmTargetQuery]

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
  let isCorrDom : (bhTargetGameSpec S ℓ (BitVec 512)).Domain → Bool
    | .inr ⟨_, .inr _⟩ => true
    | _ => false
  have hNoCorr' : B.IsQueryBoundP
      (fun x => Sum.elim (fun _ => false) isCorrDom x = true) 0 :=
    isQueryBoundP_congr_pred (fun q => by
      rcases q with _ | ((_ | _) | ⟨_, ((((_ | _) | _) | _) | _)⟩) <;> rfl) hNoCorr
  have hInl : ∀ n, ¬ (isSmCorrQuery (St := GhostState Bytes) (Msg := Plain ℓ)
      (Coins := BitVec 512) (C := Bytes) (.inl n) = true) := fun _ h => by simp [isSmCorrQuery] at h
  rcases o with ⟨ctx, m⟩
  cases m with
  | done b' σH' =>
    dsimp only [BhShallowTwoStageRed.eval2, bhHndlPrefixRedWithSessionTracked, SmNoCorr]
    exact isQueryBoundP_bhLiftP_gen hInl _
  | paused t c p σH_p cont =>
    have hcont : ∀ v, (cont v).IsQueryBoundP
        (fun x => Sum.elim (fun _ => false) isCorrDom x = true) 0 :=
      isQueryBoundP_paused_of_mem_support_shallow_eval1_h
        (bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k) _
        (fun _ => B) () qTot false 0 (fun _ => hNoCorr') ctx t c p σH_p cont ho
    dsimp only [BhShallowTwoStageRed.eval2, bhHndlPrefixRedWithSessionTracked, SmNoCorr]
    have hStep : ∀ (g : (bhTargetGameSpec S ℓ (BitVec 512)).Domain) (s : BHE2EDrvState S ℓ × List τ),
        (bhHndlPrefixHandlePostWithSessionTracked T P ki C K qep decT encT k s
          (bhTargetQenc g)).IsQueryBoundP
          (fun q => isSmCorrQuery (St := GhostState Bytes) q = true)
          (if isCorrDom g then 1 else 0) := by
      intro g s
      rcases g with ((kq | ⟨⟨sid⟩⟩) | ⟨i, sq⟩)
      · exact isQueryBoundP_bhLiftP_gen hInl _
      · exact isQueryBoundP_bhLiftP_gen hInl _
      · dsimp only [bhHndlPrefixHandlePostWithSessionTracked, bhTargetQenc]
        cases hChk : bhShallowCheckExtSm k s.1 i sq with
        | inl _ => exact (isQueryBoundP_bhLiftP_gen hInl _).mono (Nat.zero_le _)
        | inr sq' =>
          cases hC : isCorrDom (.inr ⟨i, sq⟩) with
          | true =>
            simp only [↓reduceIte]
            exact (isQueryBoundP_bind
              ((isQueryBoundP_query_iff (fun q => isSmCorrQuery (St := GhostState Bytes) q = true)
                (.inr sq') 1).2 (fun _ => by omega))
              fun _ _ => isQueryBoundP_pure
                (fun q => isSmCorrQuery (St := GhostState Bytes) q = true) _ 0).mono (by omega)
          | false =>
            have hnc : isSmCorrQuery (St := GhostState Bytes) (.inr sq) = false := by
              rcases sq with ((((_ | _) | _) | _) | _) <;> simp [isCorrDom, isSmCorrQuery] at hC ⊢
            have hnc' := bhShallowCheckExtSm_not_corr_eq_inr_not_corr k s.1 i sq sq' hChk hnc
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact (isQueryBoundP_bind
              ((isQueryBoundP_query_iff (fun q => isSmCorrQuery (St := GhostState Bytes) q = true)
                (.inr sq') 0).2 (fun h => absurd h (by simp [hnc'])))
              fun _ _ => isQueryBoundP_pure
                (fun q => isSmCorrQuery (St := GhostState Bytes) q = true) _ 0).mono (by omega)
    have hRun := bhShallowRunFuel_queryBound_of_step_le_h bhTargetQenc bhTargetRdec
      (bhHndlPrefixHandlePostWithSessionTracked T P ki C K qep decT encT k)
      (fun n => isQueryBoundP_bhFwdU_gen hInl n) hStep false
      (hcont (bhTargetRdec t (.inl (.inr p)))) qTot
      ({ σH_p.1 with b := flip }, σH_p.2)
    simp only [pure_bind]
    exact (isQueryBoundP_bind hRun fun _ _ => isQueryBoundP_bhLiftP_gen hInl _).mono (by omega)

private theorem smFsGuardedWith_bhFwdU {St Msg Coins C : Type}
    (n : unifSpec.Domain) (c : Bool) :
    SmFsGuardedWith (St := St) (Msg := Msg) (Coins := Coins) (C := C)
      (fun c' _ => c' = c) c
      (bhFwdU (G := CryptoGames.SM.spec St Msg Coins C) n) := by
  change SmFsGuardedWith _ c (OracleComp.queryBind (.inl n) pure)
  intro _
  exact rfl

private theorem smFsGuardedWith_bhLiftP {St Msg Coins C α : Type}
    (p : ProbComp α) (c : Bool) :
    SmFsGuardedWith (St := St) (Msg := Msg) (Coins := Coins) (C := C)
      (fun c' a => c' = c ∧ a ∈ support p) c
      (bhLiftP (G := CryptoGames.SM.spec St Msg Coins C) p) := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    simp only [bhLiftP, simulateQ_pure, support_pure, Set.mem_singleton_iff]
    exact ⟨rfl, rfl⟩
  | query_bind q k ih =>
    rw [bhLiftP, simulateQ_bind, simulateQ_spec_query]
    refine smFsGuardedWith_bind (smFsGuardedWith_bhFwdU q c) fun c' u hc => ?_
    subst hc
    exact smFsGuardedWith_mono (fun c'' a ⟨hc'', ha⟩ =>
      ⟨hc'', by simp only [support_bind, Set.mem_iUnion]; exact ⟨u, by simp, ha⟩⟩) (ih u)

private theorem bhE2EMirror_insts {σ : BHE2EDrvState S ℓ}
    (kq : SignalPqxdh.KeyIndQuery S) (kr : SignalPqxdh.KeyIndResponse) :
    (bhE2EMirror σ kq kr).insts = σ.insts := by
  cases kq <;> cases kr <;> simp [bhE2EMirror]

private theorem bhShallowCommitExtSm_insts (k : ℕ) (σ : BHE2EDrvState S ℓ)
    (sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    (sr : BHE2ESmResp ℓ) :
    (bhShallowCommitExtSm k σ sq sr).2.insts = σ.insts := by
  unfold bhShallowCommitExtSm
  dsimp only
  split_ifs
  · rfl
  · cases σ.insts[k]? with
    | none => rfl
    | some d =>
      cases σ.instMeta[k]? with
      | none => rfl
      | some im =>
        dsimp only
        split_ifs <;> rfl

private theorem bhE2ELocalStartSessionTracked_preserves_getElem? (bMode? : Option Bool)
    (σH : BHE2EDrvState S ℓ × List τ) (sid : SignalPqxdh.SessionId S) (k : ℕ)
    {d : BHModelInst S ℓ} (hget : σH.1.insts[k]? = some d)
    {res} (hmem : res ∈ support (bhE2ELocalStartSessionTracked T.init ki C K bMode? σH sid)) :
    res.2.1.insts[k]? = some d := by
  unfold bhE2ELocalStartSessionTracked at hmem
  cases hG : bhE2EGuard σH.1 sid with
  | none =>
    simp only [hG, support_pure, Set.mem_singleton_iff] at hmem
    subst hmem; exact hget
  | some val =>
    rcases val with ⟨hdr, bnd, ⟨u, j⟩⟩
    simp only [hG, mem_support_bind_iff] at hmem
    rcases hmem with ⟨⟨kr1, st1⟩, _, hmem⟩
    cases kr1 with
    | drKeyResp dk =>
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hmem
      rcases hmem with ⟨⟨kr2, st2⟩, _, ac, _, hres⟩
      subst hres
      dsimp only [bhE2EFinishStartSpk]
      have hG' : bhE2EGuard { σH.1 with st := st2 } sid = some (hdr, bnd, (u, j)) := hG
      rw [hG']
      cases kr2 <;> try exact hget
      dsimp only
      split_ifs
      · have hlt : k < σH.1.insts.length := (List.getElem?_eq_some_iff.mp hget).1
        rw [List.getElem?_append_left hlt]
        exact hget
      · exact hget
    | _ =>
      simp only [support_pure, Set.mem_singleton_iff] at hmem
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
  by_cases hclean : (!bhE2EDrvInstClean σH.1 i) = true
  · simp only [hclean, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hmem
    subst hmem; exact ⟨rfl, rfl⟩
  · simp only [hclean, Bool.false_eq_true, ↓reduceIte] at hmem
    rcases hNone with hni | ⟨d, hgi, hgs⟩
    · simp only [hni, support_pure, Set.mem_singleton_iff] at hmem
      subst hmem; exact ⟨rfl, rfl⟩
    · simp only [hgi] at hmem
      cases him : σH.1.instMeta[i]? with
      | none =>
        simp only [him, support_pure, Set.mem_singleton_iff] at hmem
        subst hmem; exact ⟨rfl, rfl⟩
      | some im =>
        simp only [him] at hmem
        by_cases h1 : (!im.bobAccepted && bhIsBobRecvSMQuery sq && bhE2EInstIkACorr σH.1 d) = true
        · simp only [h1, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hmem
          subst hmem; exact ⟨rfl, rfl⟩
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, hgs, support_pure,
            Set.mem_singleton_iff] at hmem
          subst hmem; exact ⟨rfl, rfl⟩

private theorem bhE2EStepLocalSmSessionTracked_preserves_getElem?_ne
    (σH : BHE2EDrvState S ℓ × List τ) (i k : ℕ) (hne : i ≠ k)
    (sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    {res} (hmem : res ∈ support (bhE2EStepLocalSmSessionTracked T C K qep decT encT σH i sq)) :
    res.2.1.insts[k]? = σH.1.insts[k]? := by
  rw [bhE2EStepLocalSmSessionTracked_eq_filter] at hmem
  dsimp only at hmem
  split_ifs at hmem
  · simp only [support_pure, Set.mem_singleton_iff] at hmem; subst hmem; rfl
  · cases hi : σH.1.insts[i]? with
    | none =>
      simp only [hi, support_pure, Set.mem_singleton_iff] at hmem; subst hmem; rfl
    | some d =>
      cases him : σH.1.instMeta[i]? with
      | none =>
        simp only [hi, him, support_pure, Set.mem_singleton_iff] at hmem; subst hmem; rfl
      | some im =>
        simp only [hi, him] at hmem
        split_ifs at hmem
        · simp only [support_pure, Set.mem_singleton_iff] at hmem; subst hmem; rfl
        · cases hd : d.gs with
          | none =>
            simp only [hd, support_pure, Set.mem_singleton_iff] at hmem; subst hmem; rfl
          | some gs =>
            simp only [hd] at hmem
            cases hf : bhFilterSmQuery d im sq with
            | none =>
              simp only [hf, support_pure, Set.mem_singleton_iff] at hmem; subst hmem; rfl
            | some q' =>
              simp only [hf, support_bind, support_pure, Set.mem_iUnion,
                Set.mem_singleton_iff] at hmem
              rcases hmem with ⟨⟨⟨r', gs'⟩, tr'⟩, _, hEq⟩
              subst hEq
              exact List.getElem?_set_ne hne

private theorem bhShallowCheckExtSm_eq_inr_props (k : ℕ) (σ : BHE2EDrvState S ℓ) (i : ℕ)
    (sq sq' : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    (h : bhShallowCheckExtSm k σ i sq = .inr sq') :
    i = k ∧ (∀ P, sq = .inr P → sq' = .inr P) ∧ (∀ qn, sq = .inl qn → ∃ qn', sq' = .inl qn') := by
  have hik : i = k := by
    by_contra hne
    rcases bhShallowCheckExtSm_ne_k_is_inl k σ i sq hne with ⟨r, hr⟩
    rw [hr] at h
    cases h
  refine ⟨hik, ?_, ?_⟩
  · intro P hsq
    subst hsq
    have hcorr : isSmCorrQuery (St := GhostState Bytes) (.inr sq') = true := by
      rw [checkExtSm_eval_eq_filter] at h
      split_ifs at h
      cases h1 : σ.insts[k]? with
      | none => simp [h1] at h
      | some d =>
        cases h2 : σ.instMeta[k]? with
        | none => simp [h1, h2] at h
        | some im =>
          simp only [h1, h2] at h
          split_ifs at h
          cases hf : bhFilterSmQuery d im (.inr P) with
          | none => simp [hf] at h
          | some q' =>
            simp only [hf, Sum.inr.injEq] at h; subst h
            exact isSmCorr_of_bhFilterSmQuery hf
    subst hik
    rw [checkExtSm_eval_eq_filter] at h
    split_ifs at h
    cases h1 : σ.insts[i]? with
    | none => simp [h1] at h
    | some d =>
      cases h2 : σ.instMeta[i]? with
      | none => simp [h1, h2] at h
      | some im =>
        simp only [h1, h2] at h
        split_ifs at h
        simp only [bhFilterSmQuery, Sum.inr.injEq] at h
        exact h.symm
  · intro qn hsq
    subst hsq
    have hnc := bhShallowCheckExtSm_not_corr_eq_inr_not_corr k σ i (.inl qn) sq' h rfl
    cases sq' with
    | inl qn' => exact ⟨qn', rfl⟩
    | inr P => simp [isSmCorrQuery] at hnc

private theorem targetFsGuarded_paused_of_mem_support_hndlPrefix_run1 (k : ℕ) :
    ∀ {oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool}
      (corr : ℕ → Bool) (_hFs : TargetFsGuarded corr oa) (_hck : corr k = false)
      (fuel : ℕ) (σH : BHE2EDrvState S ℓ × List τ) (_hle : σH.1.insts.length ≤ k)
      (t : (bhTargetGameSpec S ℓ (BitVec 512)).Domain) (c : BHPrefixCtx) (p : Option ℕ)
      (σH_p : BHE2EDrvState S ℓ × List τ)
      (cont : (bhTargetGameSpec S ℓ (BitVec 512)).Range t →
        OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool),
      Mid.paused t c p σH_p cont ∈
        support (stageOneAsProbComp
          ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).run1 false oa fuel σH)) →
      (∃ d, σH_p.1.insts[k]? = some d ∧ d.gs = none) ∧
      ∃ corr', corr' k = false ∧ TargetFsGuarded corr' (cont (bhTargetRdec t (.inl (.inr p)))) := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure _ =>
    intro corr _ _ fuel σH _ t c p σH_p cont hmem
    simp [BhShallowTwoStageRed.run1_pure, bhStage1ToProb_pure] at hmem
  | query_bind q mx ih =>
    intro corr hFs hck fuel σH hle t c p σH_p cont hmem
    cases q with
    | inl n =>
      simp only [BhShallowTwoStageRed.run1_query_inl, bhStage1ToProb_bind, bhStage1ToProb_bhFwdU,
        support_bind, Set.mem_iUnion] at hmem
      rcases hmem with ⟨u, _, hmem⟩
      exact ih u corr (hFs u) hck fuel σH hle t c p σH_p cont hmem
    | inr g =>
      cases fuel with
      | zero =>
        simp [BhShallowTwoStageRed.run1, construct_query_bind, bhStage1ToProb_pure] at hmem
      | succ f =>
        simp only [bhHndlPrefixRedWithSessionTracked_run1_query_inr_succ, bhStage1ToProb_bind,
          support_bind, Set.mem_iUnion] at hmem
        rcases hmem with ⟨res, hres, hmem⟩
        rcases g with (kq | ⟨⟨sid⟩⟩) | ⟨i, sq⟩
        · simp only [bhHndlPrefixHandlePreWithSessionTracked, bhTargetQenc, bhStage1ToProb_bind,
            bhStage1ToProb_bhLiftP, bhStage1ToProb_pure, support_bind, support_pure,
            Set.mem_iUnion, Set.mem_singleton_iff] at hres
          rcases hres with ⟨⟨r, σH'⟩, hstep, rfl⟩
          have hlen : σH'.1.insts.length ≤ k := by
            unfold bhHndlShallowStepPreNonCtlSessionTracked at hstep
            dsimp only at hstep
            split_ifs at hstep
            · simp only [support_pure, Set.mem_singleton_iff] at hstep
              injection hstep with _ hσ; subst hσ; exact hle
            · simp only [support_pure, Set.mem_singleton_iff] at hstep
              injection hstep with _ hσ; subst hσ; exact hle
            · simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hstep
              rcases hstep with ⟨⟨kr, st'⟩, _, hEq⟩
              injection hEq with _ hσ; subst hσ
              simpa [bhE2EMirror_insts] using hle
          exact ih _ corr (hFs _) hck f σH' hlen t c p σH_p cont hmem
        · simp only [bhHndlPrefixHandlePreWithSessionTracked, bhTargetQenc, bhStage1ToProb_bind,
            bhStage1ToProb_bhLiftP, support_bind, Set.mem_iUnion] at hres
          rcases hres with ⟨ans, hans, hmatch⟩
          unfold bhShallowStepPreCtlSessionTracked at hans
          simp only [support_bind, Set.mem_iUnion] at hans
          rcases hans with ⟨⟨idx?, σ', tracks'⟩, _, hite⟩
          split_ifs at hite with hlt
          · simp only [support_pure, Set.mem_singleton_iff] at hite
            subst hite
            simp only [bhStage1ToProb_pure, support_pure, Set.mem_singleton_iff] at hmatch
            subst hmatch
            simp only [bhStage1ToProb_pure, support_pure, Set.mem_singleton_iff,
              Mid.paused.injEq] at hmem
            rcases hmem with ⟨rfl, rfl, rfl, hσeq, hcont⟩
            cases hcont
            rw [hσeq]
            refine ⟨?_, corr, hck, hFs _⟩
            have hgetk : ∃ d0, σ'.insts[k]? = some d0 := ⟨σ'.insts[k]'hlt, List.getElem?_eq_getElem hlt⟩
            rcases hgetk with ⟨d0, hd0⟩
            refine ⟨{ d0 with gs := none }, ?_, rfl⟩
            simp [List.getElem?_mapIdx, hd0]
          · simp only [support_pure, Set.mem_singleton_iff] at hite
            subst hite
            simp only [bhStage1ToProb_pure, support_pure, Set.mem_singleton_iff] at hmatch
            subst hmatch
            dsimp only at hlt
            exact ih _ corr (hFs _) hck f (σ', tracks') (by dsimp only; omega) t c p σH_p cont hmem
        · simp only [bhHndlPrefixHandlePreWithSessionTracked, bhTargetQenc, bhStage1ToProb_bind,
            bhStage1ToProb_bhLiftP, bhStage1ToProb_pure, support_bind, support_pure,
            Set.mem_iUnion, Set.mem_singleton_iff] at hres
          rcases hres with ⟨⟨r, σH'⟩, hstep, rfl⟩
          unfold bhHndlShallowStepPreNonCtlSessionTracked at hstep
          simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hstep
          rcases hstep with ⟨⟨sr, σH1⟩, hsm, hEq⟩
          injection hEq with hr hσ; subst hr; subst hσ
          have hlen : σH'.1.insts.length ≤ k := by
            have h1 := (bhE2EStepLocalSmSessionTracked_insts_length_eq T C K qep decT encT σH i sq hsm).1
            dsimp only at h1
            omega
          dsimp only at hmem
          rcases sq with qn | P
          · exact ih _ corr (hFs.2 _) hck f σH' hlen t c p σH_p cont hmem
          · by_cases hik : i = k
            · subst hik
              have hni : σH.1.insts[i]? = none := List.getElem?_eq_none hle
              obtain ⟨hsr, _⟩ := bhE2EStepLocalSmSessionTracked_none_of_inst_none_or_gs_none
                T C K qep decT encT σH i (.inr P) (Or.inl hni) hsm
              subst hsr
              exact ih none corr hFs.1 hck f σH' hlen t c p σH_p cont hmem
            · cases hrdec : bhTargetRdec (.inr ⟨i, .inr P⟩) (.inr sr) with
              | none =>
                rw [hrdec] at hmem
                exact ih none corr hFs.1 hck f σH' hlen t c p σH_p cont hmem
              | some st =>
                rw [hrdec] at hmem
                have hck' : Function.update corr i true k = false := by
                  rw [Function.update_of_ne (Ne.symm hik)]; exact hck
                exact ih (some st) (Function.update corr i true) (hFs.2 st) hck' f σH' hlen
                  t c p σH_p cont hmem

private theorem smFsGuardedWith_bhHndlPrefix_runPost (k : ℕ) :
    ∀ {oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool}
      (corr : ℕ → Bool) (c : Bool) (_hFs : TargetFsGuarded corr oa) (_hck : corr k = c)
      (fuel : ℕ) (σH : BHE2EDrvState S ℓ × List τ)
      (_hgsNone : ∃ d, σH.1.insts[k]? = some d ∧ d.gs = none),
      SmFsGuardedWith (St := GhostState Bytes) (Msg := Plain ℓ) (Coins := BitVec 512) (C := Bytes)
        (fun _ _ => True) c
        (bhShallowRunFuel bhTargetQenc bhTargetRdec
          (bhHndlPrefixHandlePostWithSessionTracked T P ki C K qep decT encT k) false oa fuel σH) := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure _ =>
    intro corr c _ _ fuel σH _
    simp only [bhShallowRunFuel]
    trivial
  | query_bind q mx ih =>
    intro corr c hFs hck fuel σH hgsNone
    cases q with
    | inl n =>
      rw [bhShallowRunFuel_query_inl]
      refine smFsGuardedWith_bind (smFsGuardedWith_bhFwdU n c) fun c' u hc' => ?_
      subst c'
      exact ih u corr c (hFs u) hck fuel σH hgsNone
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
            split_ifs at hstep
            · simp only [support_pure, Set.mem_singleton_iff] at hstep
              injection hstep with _ hσ; subst hσ; exact hgsNone
            · simp only [support_pure, Set.mem_singleton_iff] at hstep
              injection hstep with _ hσ; subst hσ; exact hgsNone
            · simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hstep
              rcases hstep with ⟨⟨kr, st'⟩, _, hEq⟩
              injection hEq with _ hσ; subst hσ
              simpa [bhE2EMirror_insts] using hgsNone
          exact ih _ corr c (hFs _) hck f σH' hgs'
        · dsimp only [bhHndlPrefixHandlePostWithSessionTracked, bhTargetQenc]
          refine smFsGuardedWith_bind (smFsGuardedWith_bhLiftP _ c) fun c' ⟨r, σH'⟩ ⟨hc', hstep⟩ => ?_
          subst c'
          unfold bhHndlShallowStepPostLocalSessionTracked at hstep
          simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hstep
          rcases hstep with ⟨⟨idx?, σH1⟩, hstart, hEq⟩
          injection hEq with _ hσ; subst hσ
          rcases hgsNone with ⟨d, hget, hgs⟩
          have hget' := bhE2ELocalStartSessionTracked_preserves_getElem? T ki C K (some false)
            σH sid k hget hstart
          exact ih _ corr c (hFs _) hck f σH' ⟨d, hget', hgs⟩
        · dsimp only [bhHndlPrefixHandlePostWithSessionTracked, bhTargetQenc]
          cases hChk : bhShallowCheckExtSm k σH.1 i sq with
          | inl _ =>
            refine smFsGuardedWith_bind (smFsGuardedWith_bhLiftP _ c) fun c' ⟨r, σH'⟩ ⟨hc', hstep⟩ => ?_
            subst c'
            unfold bhHndlShallowStepPostLocalSessionTracked at hstep
            simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hstep
            rcases hstep with ⟨⟨sr, σH1⟩, hsm, hEq⟩
            injection hEq with hr hσ; subst hr; subst hσ
            by_cases hik : i = k
            · subst hik
              obtain ⟨hsr, hinsts⟩ := bhE2EStepLocalSmSessionTracked_none_of_inst_none_or_gs_none
                T C K qep decT encT σH i sq (Or.inr hgsNone) hsm
              subst hsr
              have hgs' : ∃ d, σH'.1.insts[i]? = some d ∧ d.gs = none := by
                rw [hinsts]; exact hgsNone
              rcases sq with qn | P
              · exact ih _ corr c (hFs.2 _) hck f σH' hgs'
              · exact ih none corr c hFs.1 hck f σH' hgs'
            · have hgs' : ∃ d, σH'.1.insts[k]? = some d ∧ d.gs = none := by
                rcases hgsNone with ⟨d, hget, hgs⟩
                refine ⟨d, ?_, hgs⟩
                rw [bhE2EStepLocalSmSessionTracked_preserves_getElem?_ne T C K qep decT encT σH i k hik sq hsm]
                exact hget
              rcases sq with qn | P
              · exact ih _ corr c (hFs.2 _) hck f σH' hgs'
              · cases hrdec : bhTargetRdec (.inr ⟨i, .inr P⟩) (.inr sr) with
                | none =>
                  exact ih none corr c hFs.1 hck f σH' hgs'
                | some st =>
                  have hck' : Function.update corr i true k = c := by
                    rw [Function.update_of_ne (Ne.symm hik)]; exact hck
                  exact ih (some st) (Function.update corr i true) c (hFs.2 st) hck' f σH' hgs'
          | inr sq' =>
            obtain ⟨hik, hcorrEq, hnonCorrEq⟩ :=
              bhShallowCheckExtSm_eq_inr_props k σH.1 i sq sq' hChk
            subst hik
            rcases sq with qn | P
            · obtain ⟨qn', rfl⟩ := hnonCorrEq qn rfl
              have hcFalse : c = false := hck.symm.trans hFs.1
              subst hcFalse
              have hq : SmFsGuardedWith (St := GhostState Bytes) (Msg := Plain ℓ)
                  (Coins := BitVec 512) (C := Bytes) (fun c' _ => c' = false) false
                  (liftM ((unifSpec + CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).query
                    (.inr (.inl qn')))) := by
                change SmFsGuardedWith _ false (OracleComp.queryBind (.inr (.inl qn')) pure)
                exact ⟨rfl, fun _ => rfl⟩
              simp only [bind_assoc, pure_bind]
              refine smFsGuardedWith_bind hq fun c' r hc' => ?_
              subst hc'
              have hgs' : ∃ d, (bhShallowCommitExtSm i σH.1 (.inl qn')
                  (bhPackSmResp (.inl qn') r)).2.insts[i]? = some d ∧ d.gs = none := by
                rw [bhShallowCommitExtSm_insts]; exact hgsNone
              exact ih _ corr false (hFs.2 _) hck f _ hgs'
            · have hsq' := hcorrEq P rfl
              subst hsq'
              have hq : SmFsGuardedWith (St := GhostState Bytes) (Msg := Plain ℓ)
                  (Coins := BitVec 512) (C := Bytes)
                  (fun c' r => (r = none ∧ c' = c) ∨ (∃ st, r = some st ∧ c' = true)) c
                  (liftM ((unifSpec + CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).query
                    (.inr (.inr P)))) := by
                change SmFsGuardedWith _ c (OracleComp.queryBind (.inr (.inr P)) pure)
                exact ⟨Or.inl ⟨rfl, rfl⟩, fun st => Or.inr ⟨st, rfl, rfl⟩⟩
              simp only [bind_assoc, pure_bind]
              refine smFsGuardedWith_bind hq fun c' r hrc' => ?_
              let qCorr : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain :=
                .inr P
              have hgs' : ∃ d, (bhShallowCommitExtSm i σH.1 qCorr
                  (bhPackSmResp qCorr r)).2.insts[i]? = some d ∧ d.gs = none := by
                rw [bhShallowCommitExtSm_insts]; exact hgsNone
              rcases hrc' with ⟨rfl, hc'⟩ | ⟨st, rfl, rfl⟩
              · subst c'
                exact ih none corr c hFs.1 hck f _ hgs'
              · exact ih (some st) (Function.update corr i true) true (hFs.2 st)
                  (by simp [Function.update]) f _ hgs'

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
  rw [smFsGuarded_iff_with]
  rcases o with ⟨ctx, m⟩
  cases m with
  | done b' σH' =>
    dsimp only [BhShallowTwoStageRed.eval2, bhHndlPrefixRedWithSessionTracked]
    exact smFsGuardedWith_mono (fun _ _ _ => trivial) (smFsGuardedWith_bhLiftP _ false)
  | paused t c p σH_p cont =>
    unfold BhShallowTwoStageRed.eval1 at ho
    simp only [bhHndlPrefixRedWithSessionTracked, bhStage1ToProb_bind, bhStage1ToProb_pure,
      support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at ho
    rcases ho with ⟨⟨_, s⟩, hs, m', hm', hfin⟩
    injection hs with _ hseq
    subst hseq
    cases m' with
    | done _ _ =>
      simp only [bhStage1ToProb_bind, bhStage1ToProb_pure, support_bind, support_pure,
        Set.mem_iUnion, Set.mem_singleton_iff, Prod.mk.injEq, reduceCtorEq, and_false] at hfin
      rcases hfin with ⟨_, _, hfalse⟩; exact False.elim hfalse
    | paused t₁ c₁ p₁ s₁ cont₁ =>
      simp only [bhStage1ToProb_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hfin
      rcases hfin with ⟨_, hmid⟩
      rw [← hmid] at hm'
      obtain ⟨hgsNone, corr', hck', hFs'⟩ :=
        targetFsGuarded_paused_of_mem_support_hndlPrefix_run1 T ki P C K qep decT encT k
          (fun _ => false) hFs rfl qTot ({}, []) (Nat.zero_le k) t c p σH_p cont hm'
      dsimp only [BhShallowTwoStageRed.eval2, bhHndlPrefixRedWithSessionTracked]
      simp only [pure_bind]
      refine smFsGuardedWith_bind
        (smFsGuardedWith_bhHndlPrefix_runPost T ki P C K qep decT encT k corr' false hFs' hck'
          qTot ({ σH_p.1 with b := flip }, σH_p.2) hgsNone)
        fun c'' y _ =>
          smFsGuardedWith_mono (fun _ _ _ => trivial) (smFsGuardedWith_bhLiftP _ c'')

end Hop2

/-! ## 4. Single-Session Tracker Bridge and Multi-Session HNDL Composition Theorems -/

section SessionBridge

private theorem liftM_state_run_c {τ α : Type} (p : ProbComp α) (tr : τ) :
    (liftM p : StateT τ ProbComp α).run tr = (fun a => (a, tr)) <$> p := by
  show (StateT.lift p).run tr = _
  simp [StateT.run_lift, map_eq_bind_pure_comp]

private theorem liftStateT_run_state_c {σ τ α : Type}
    (m : StateT σ ProbComp α) (s : σ) (tr : τ) :
    ((liftStateT m : StateT σ (StateT τ ProbComp) α).run s).run tr =
      (fun x => (x, tr)) <$> m.run s :=
  liftM_state_run_c (m.run s) tr

private theorem rawState_run_c {τ α : Type} (f : τ → ProbComp (α × τ)) (tr : τ) :
    StateT.run f tr = f tr := rfl

private theorem raw_set_bind_c {τ β : Type} (x : τ) (f : PUnit → StateT τ ProbComp β) (tr : τ) :
    (set x >>= f) tr = (f ()).run x := rfl

private theorem raw_pure_comp_c {τ α β : Type} (g : α → β) (a : α) (tr : τ) :
    ((pure ∘ g) a : StateT τ ProbComp β).run tr = pure (g a, tr) := rfl

private theorem raw_pure_apply_c {τ α : Type} (a : α) (tr : τ) :
    (pure a : StateT τ ProbComp α) tr = pure (a, tr) := rfl

private theorem stateT_lift_run2 {σ τ α : Type} (k : StateT τ ProbComp α) (s : σ) (tr : τ) :
    ((StateT.lift k : StateT σ (StateT τ ProbComp) α).run s).run tr =
      k.run tr >>= fun (a, tr') => pure ((a, s), tr') := by
  simp [StateT.run_lift, StateT.run_bind, StateT.run_pure, map_eq_bind_pure_comp]

private theorem stateT_run2_bind {σ τ α β : Type}
    (m : StateT σ (StateT τ ProbComp) α) (f : α → StateT σ (StateT τ ProbComp) β)
    (s : σ) (tr : τ) :
    ((m >>= f).run s).run tr = (m.run s).run tr >>= fun ((a, s'), tr') => ((f a).run s').run tr' :=
  rfl

private theorem run2_set_pure_eq {σ τ α : Type} (s s' : σ) (tr : τ) (a : α) :
    ((do set s'; pure a : StateT σ (StateT τ ProbComp) α).run s).run tr =
      (do set s'; pure a : StateT σ ProbComp α).run s >>= pure ∘ fun x => (x, tr) := by
  simp [StateT.run_set, StateT.run_pure]

private theorem run2_pure_eq {σ τ α : Type} (s : σ) (tr : τ) (a : α) :
    ((pure a : StateT σ (StateT τ ProbComp) α).run s).run tr =
      (pure a : StateT σ ProbComp α).run s >>= pure ∘ fun x => (x, tr) := by
  simp [StateT.run_pure]

private theorem deliverRM_smSchemeTrackState_eq_c {τ Key St Msg Coins RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (sm : SMSchemeR Key St Msg Coins RCoins C) (cfg : ConfigR St Msg C) (q : Party × C) :
    deliverRM (smSchemeTrackState (τ := τ) sm) cfg q = liftStateT (CryptoGames.SM.deliverR sm cfg q) := by
  rcases q with ⟨P, c⟩; ext s tr
  rw [liftStateT_run_state_c]
  unfold deliverRM CryptoGames.SM.deliverR smSchemeTrackState
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases s.win <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, map_pure]
  cases s.inTransit P.other c with
  | none => simp
  | some _ =>
    dsimp only
    simp only [StateT.run_bind, StateT.run_lift, liftM_state_run_c, map_eq_bind_pure_comp,
      bind_assoc, pure_bind, Function.comp_apply]
    congr 1; funext rc
    rcases sm.receive (s.st P) c rc with _ | ⟨st', t', i', m'⟩
    · dsimp only; repeat split_ifs <;>
        first | exact run2_set_pure_eq .. | exact run2_pure_eq ..
    · dsimp only; repeat split_ifs <;>
        exact run2_set_pure_eq ..

private theorem injectRM_smSchemeTrackState_eq_c {τ Key St Msg Coins RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C) :
    injectRM (smSchemeTrackState (τ := τ) sm) Δ qep cfg =
      fun q => liftStateT (CryptoGames.SM.injectR sm Δ qep cfg q) := by
  funext ⟨P, c⟩; ext s tr
  rw [liftStateT_run_state_c]
  unfold injectRM CryptoGames.SM.injectR smSchemeTrackState
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases (s.win || (s.inTransit P.other c).isSome || !(s.safeInj Δ) || !(cfg.injOK c))
  · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
      StateT.run_lift, liftM_state_run_c, map_eq_bind_pure_comp, bind_assoc, pure_bind,
      Function.comp_apply]
    congr 1; funext rc
    rcases sm.receive (s.st P) c rc with _ | ⟨st', t', i', m'⟩
    · exact run2_pure_eq ..
    · dsimp only; repeat split_ifs <;>
        first | exact run2_set_pure_eq .. | exact run2_pure_eq ..
  · simp only [↓reduceIte, StateT.run_pure, map_pure]

private theorem transmitRSessionTracked_kemFailCoreTracker_eq_c
    {St Msg RCoins C : Type} [DecidableEq C]
    (F : ShaCompress) (K : MlKem)
    (sm : SMSchemeR SampledSessionKey St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) :
    transmitRSessionTracked (kemFailCoreTracker (St := St) (Msg := Msg) (C := C) F K)
        sm Δ qep cfg =
      transmitRTrackHalted F K sm Δ qep cfg := by
  funext ⟨P, m, r⟩; funext s ⟨tr, hw⟩
  unfold transmitRSessionTracked transmitRTrackHalted kemFailCoreTracker
  dsimp only
  change StateT.run (StateT.run _ s) (tr, hw) = StateT.run (StateT.run _ s) (tr, hw)
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases !(cfg.sendOK s P) <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
  cases s.win <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
  simp only [StateT.run_bind, StateT.run_lift, liftM_state_run_c,
    map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
  congr 1; funext ⟨coins, bad⟩
  rcases s.epMgmt Δ qep P bad with _ | s₁
  · simp only [StateT.run_pure]
  · rw [stateT_run2_bind, stateT_lift_run2, stateT_run2_bind, stateT_lift_run2]
    dsimp only [StateT.run, get, MonadState.get, getThe, MonadStateOf.get, StateT.get]
    simp only [pure_bind]
    cases hcand : (stepKemFailSend F K tr P coins).cand.isSome
    · simp only [Bool.false_eq_true, ↓reduceIte]; rfl
    · simp only [↓reduceIte]; rfl

private theorem challRSessionTracked_kemFailCoreTracker_eq_c
    {St Msg RCoins C : Type} [DecidableEq C]
    (F : ShaCompress) (K : MlKem)
    (sm : SMSchemeR SampledSessionKey St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) :
    challRSessionTracked (kemFailCoreTracker (St := St) (Msg := Msg) (C := C) F K)
        sm Δ qep cfg =
      challRTrackHalted F K sm Δ qep cfg := by
  funext ⟨P, m₀, m₁, r⟩; funext s ⟨tr, hw⟩
  unfold challRSessionTracked challRTrackHalted kemFailCoreTracker
  dsimp only
  change StateT.run (StateT.run _ s) (tr, hw) = StateT.run (StateT.run _ s) (tr, hw)
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases !(cfg.sendOK s P) <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
  cases s.win <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
  simp only [StateT.run_bind, StateT.run_lift, liftM_state_run_c,
    map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
  congr 1; funext ⟨coins, bad⟩
  rcases s.epMgmt Δ qep P bad with _ | s₁
  · simp only [StateT.run_pure]
  · by_cases hsafe : (!s₁.safeCh Δ P || !cfg.base.challAllowedIn (s₁.epoch P)) = true
    · simp only [hsafe, ↓reduceIte, StateT.run_pure]
    · simp only [hsafe, Bool.false_eq_true, ↓reduceIte]
      rw [stateT_run2_bind, stateT_lift_run2, stateT_run2_bind, stateT_lift_run2]
      dsimp only [StateT.run, get, MonadState.get, getThe, MonadStateOf.get, StateT.get]
      simp only [pure_bind]
      cases hcand : (stepKemFailSend F K tr P coins).cand.isSome
      · simp only [Bool.false_eq_true, ↓reduceIte]; rfl
      · simp only [↓reduceIte]; rfl

private theorem deliverRSessionTracked_kemFailCoreTracker_eq_c
    {St Msg RCoins C : Type} [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (F : ShaCompress) (K : MlKem)
    (sm : SMSchemeR SampledSessionKey St Msg (BitVec 512) RCoins C)
    (cfg : ConfigR St Msg C) :
    deliverRSessionTracked (kemFailCoreTracker (St := St) (Msg := Msg) (C := C) F K) sm cfg =
      deliverRTrackHalted F K sm cfg := by
  funext ⟨Q, w⟩
  unfold deliverRSessionTracked deliverRTrackHalted kemFailCoreTracker
  simp only [deliverRM_smSchemeTrackState_eq_c]
  funext s ⟨tr, hw⟩
  change StateT.run (StateT.run _ s) (tr, hw) = StateT.run (StateT.run _ s) (tr, hw)
  simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_pure,
    liftStateT_run_state_c, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
  congr 1; funext ⟨res, s'⟩
  cases res with
  | none => rfl
  | some r =>
    cases r with
    | rejected => rfl
    | accepted m t i =>
      cases hidx : hw.reverse.findIdx? (fun wp => wp.1 == w && wp.2 == Q.other)
      · dsimp only [StateT.run]
        rw [hidx]
        simp only [pure_bind]
        rfl
      · dsimp only [StateT.run]
        rw [hidx]
        simp only [pure_bind]
        rfl

private theorem gameRSessionTracked_kemFailCoreTracker_eq_trackHalted
    {St Msg RCoins C : Type} [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (F : ShaCompress) (K : MlKem)
    (sm : SMSchemeR SampledSessionKey St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (A : Adversary St Msg (BitVec 512) C) :
    gameRSessionTracked (kemFailCoreTracker (St := St) (Msg := Msg) (C := C) F K) sm Δ qep cfg A =
      gameRTrackHalted sampledSessionPqrOf F K sm Δ qep cfg A := by
  have hImpl :
      oracleImplRSessionTracked (kemFailCoreTracker (St := St) (Msg := Msg) (C := C) F K)
          sm Δ qep cfg =
        oracleImplRTrackHalted F K sm Δ qep cfg := by
    unfold oracleImplRSessionTracked oracleImplRTrackHalted
    rw [transmitRSessionTracked_kemFailCoreTracker_eq_c,
      challRSessionTracked_kemFailCoreTracker_eq_c,
      deliverRSessionTracked_kemFailCoreTracker_eq_c,
      injectRM_smSchemeTrackState_eq_c]
  unfold gameRSessionTracked gameRTrackHalted
  refine congrArg (($ᵗ Bool : ProbComp Bool) >>= ·) (funext fun b => ?_)
  refine congrArg (($ᵗ SampledSessionKey : ProbComp SampledSessionKey) >>= ·) (funext fun k => ?_)
  dsimp only
  rw [hImpl]
  dsimp only [kemFailCoreTracker, initKemFailSessionTrack, sampledSessionPqrOf]
  rw [StateT.run_bind]
  generalize
    ((simulateQ
        ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (GameState St Msg C)
              (StateT (Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge.KemFailSessionTrack F C)
                ProbComp)) +
          oracleImplRTrackHalted F K sm Δ qep cfg)
        A).run (initState sm.sendPart k b)).run (initKemFailTrack F k.2.2, []) = p
  exact congrArg (p >>= ·) (funext fun ⟨⟨_, _⟩, _⟩ => rfl)

private theorem isQueryBoundP_or_add_c {ι : Type} {spec : OracleSpec ι} {α : Type}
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
          simpa only [hp, ite_true] using (ih u k₁ k₂').mono (by omega)
        · have _hpos := h₂.1.resolve_left (not_not.mpr hp2)
          simp only [hp2, ite_true] at k₂
          have k₁' : (mx u).IsQueryBoundP p₁ n₁ := k₁.mono (by split <;> omega)
          simpa only [hp, ite_true] using (ih u k₁' k₂).mono (by omega)
      · simp only [hp, ite_false]
        exact (ih u (k₁.mono (by split <;> omega)) (k₂.mono (by split <;> omega))).mono le_rfl

private theorem isGameQuery_bound_of_targetAdvPerInstanceBounded_c {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool}
    {b : SignalPqxdh.QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
    (hB : TargetAdvPerInstanceBounded B b qStart qs) :
    B.IsQueryBoundP (isGameQuery (G := bhTargetGameSpec S ℓ (BitVec 512)))
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) := by
  rcases hB with ⟨_, _, _, hTot, _, _, hStart, hDr, _⟩
  refine isQueryBoundP_or_add_c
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
    (isQueryBoundP_or_add_c (fun _ hq => hq) hTot hStart) hDr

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
              o.2 flip qTot false) := by
  intro T ki qDR qTot advK
  refine ⟨queryBounded_bhHndlKindRedWithSessionTracked T P C K qep decT encT b qStart qs B hB, ?_⟩
  have hHop1 := boolBias_bhE2EHndlExpWithKiSessionTracked_true_le T P C K qep decT encT B
  have hStart : B.IsQueryBoundP
      (fun q => bhClassifyTarget (fun _ => false) (fun _ => true) (fun _ => false) q = true)
      qStart := hB.2.2.2.2.2.2.1
  have hQTot := isGameQuery_bound_of_targetAdvPerInstanceBounded_c hB
  have hHop2 := boolBias_bhE2EHndlExpWithKiSessionTracked_false_le_sum T P C K qep decT encT
    qStart qTot B hStart hQTot
  refine hHop1.trans (add_le_add le_rfl (hHop2.trans (Finset.sum_le_sum fun k hk => ?_)))
  have hk_lt : k < qStart := Finset.mem_range.mp hk
  refine iSup_mono fun flip => ?_
  let oa := stageOneAsProbComp
    ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval1
      (fun _ => B) () qTot false)
  have hTr :
      (oa >>= fun o =>
        Prod.fst <$> gameRSessionTracked T
          (sessionSchemeFixedSpk
            (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) o.1.idA o.1.idB)
            ℓ o.1.spkCoins)
          (2 + 1) qep (configRefuseEarlyBobCorr decT encT)
          ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval2
            o.2 flip qTot false)) =
      (oa >>= fun o =>
        Prod.fst <$> gameRTrackHalted sampledSessionPqrOf C.F K
          (sessionSchemeFixedSpk
            (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) o.1.idA o.1.idB)
            ℓ o.1.spkCoins)
          3 qep (configRefuseEarlyBobCorr decT encT)
          ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval2
            o.2 flip qTot false)) := by
    refine congrArg (oa >>= ·) (funext fun o => ?_)
    rw [gameRSessionTracked_kemFailCoreTracker_eq_trackHalted]
  rw [hTr]
  exact boolBias_gameRTrackHalted_hndl_le ℓ C K Dh encPt encT decT hK_tot.1 hD hℓ hDh hX hdec hdum
    hz hker qep (qs k) (hq32 k hk_lt) δ hδ oa
    (fun o => o.1.idA) (fun o => o.1.idB) (fun o => o.1.spkCoins)
    (fun o => (bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval2
      o.2 flip qTot false)
    (fun o ho => makesAtMostQueries_bhHndlPrefixRed_eval2 T ki P C K qep decT encT
      b qStart qs B hB k hk_lt qTot flip ho)
    (fun o ho => smFsGuarded_bhHndlPrefixRed_eval2 T ki P C K qep decT encT B hFs k qTot flip ho)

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
              o.2 flip qTot false) := by
  intro T ki qDR qTot advK
  refine ⟨queryBounded_bhHndlKindRedWithSessionTracked T P C K qep decT encT b qStart qs B hB, ?_⟩
  have hHop1 := boolBias_bhE2EHndlExpWithKiSessionTracked_true_le T P C K qep decT encT B
  have hStart : B.IsQueryBoundP
      (fun q => bhClassifyTarget (fun _ => false) (fun _ => true) (fun _ => false) q = true)
      qStart := hB.2.2.2.2.2.2.1
  have hQTot := isGameQuery_bound_of_targetAdvPerInstanceBounded_c hB
  have hHop2 := boolBias_bhE2EHndlExpWithKiSessionTracked_false_le_sum T P C K qep decT encT
    qStart qTot B hStart hQTot
  refine hHop1.trans (add_le_add le_rfl (hHop2.trans (Finset.sum_le_sum fun k hk => ?_)))
  have hk_lt : k < qStart := Finset.mem_range.mp hk
  refine iSup_mono fun flip => ?_
  let oa := stageOneAsProbComp
    ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval1
      (fun _ => B) () qTot false)
  have hTr :
      (oa >>= fun o =>
        Prod.fst <$> gameRSessionTracked T
          (sessionSchemeFixedSpk
            (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) o.1.idA o.1.idB)
            ℓ o.1.spkCoins)
          (2 + 1) qep (configRefuseEarlyBobCorr decT encT)
          ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval2
            o.2 flip qTot false)) =
      (oa >>= fun o =>
        Prod.fst <$> gameRTrackHalted sampledSessionPqrOf C.F K
          (sessionSchemeFixedSpk
            (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) o.1.idA o.1.idB)
            ℓ o.1.spkCoins)
          3 qep (configRefuseEarlyBobCorr decT encT)
          ((bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval2
            o.2 flip qTot false)) := by
    refine congrArg (oa >>= ·) (funext fun o => ?_)
    rw [gameRSessionTracked_kemFailCoreTracker_eq_trackHalted]
  rw [hTr]
  exact boolBias_gameRTrackHalted_session_le ℓ C K Dh encPt encT decT hK_tot.1 hD hℓ hDh hX hdec hdum
    hz hker qep (qs k) (hq32 k hk_lt) δ hδ oa
    (fun o => o.1.idA) (fun o => o.1.idB) (fun o => o.1.spkCoins)
    (fun o => (bhHndlPrefixRedWithSessionTracked T P ki C K qep decT encT k).eval2
      o.2 flip qTot false)
    (fun o ho => makesAtMostQueries_bhHndlPrefixRed_eval2 T ki P C K qep decT encT
      b qStart qs B hB k hk_lt qTot flip ho)

end SessionBridge

end Computational.Proofs.Hndl.CompCli.Composition
