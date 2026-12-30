/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase -- proof-setup: allow-public-import
public import Computational.Specifications.Pqxdh.Security.AbstractInSec -- proof-setup: allow-public-import
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.BudgetDom
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.KeyIndEquivLib
import VCVio.OracleComp.SimSemantics.SimulateQ

/-!
# FunVM SH-CR Two-Stage Equivalence, Query Bounds, Aggregate Cost & Averaging

Connects the 6 entry-function specifications from `ShcrEntryEval` to the shallow one-key active
SH-CR reduction `shcrReductionKeyInd1KeyActive` (`KeyInd1KeyActiveShallow`):

1. **Two-stage coroutine drivers & `shcrFunVMAdv`**: `runShcrStage1` / `runShcrStage2` mirroring
   the exact 6-entry-function protocol (`init`, `handle1`, `onHalt1`, `resume`, `handle2`, `finish`)
   and packaging it as a `KemShCrAdv`.
2. **Advantage equivalence (`kemShCr_shcrFunVMAdv_eq`)**:
   `KemShCr P (shcrFunVMAdv tb? sIdx S b A) = KemShCr P (shcrReductionKeyInd1KeyActiveAt tb? sIdx S b A)`.
3. **Primitive query budget (`shcrFunVMAdv_bounded`)**:
   `(shcrFunVMAdv tb? sIdx S b A).Bounded ∧ (shcrFunVMAdv tb? sIdx S b A).q_prim ≤ primQueryBudget S b`.
4. **Aggregate split-cost bounds & budget domination**: closed-form Stage 1 + Stage 2 `FCost`
   bounds across `≤ min b.q_on b.q_total` online queries and `≤ min b.q_ro b.q_total` RO queries
   at `maxB = nIO + 2 ^ 17`, plus generous parametric linear-combination domination into
   `2 * pqxdhTimeH S b b.q_ro T_A nIO` and `16 * pqxdhAddrBudget S b T_A nIO`.
5. **Averaging (`exists_best_tb_sIdx`)**:
   `∃ tb? sIdx, KemShCr P (shcrReductionKeyInd1KeyActive S b A) ≤ KemShCr P (shcrReductionKeyInd1KeyActiveAt tb? sIdx S b A)`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEquiv

open scoped ENNReal
open OracleComp OracleSpec
open _root_.SignalPqxdh
  (Setup Bytes DRKey PrincipalEntry SpkBundleEntry OpkEntry PreKeyBundleInput HandshakeHdr
   SessionId KeyIndQuery KeyIndResponse keyIndSpec KeyIndAdversary QueryBudget BoundedAdv
   isGameQuery PrimQuery primSpec Primitives PrimBaseSpec primBaseImpl isPrimQuery₀
   KemShCrAdv kemShCrExp KemShCr sampleKemKeyGen sampleCoins32 kyberCtLen kyberPkLen
   primQueryBudget authMaxWireLen activeSpkCount activeSendCount)
open _root_.SignalPqxdh.Security
  (embedUnif stepCostBudgetRAM stepCostBudgetSplitRAM)
open _root_.SignalPqxdh.Security.Abstract
  (pqxdhTimeH pqxdhAddrBudget)
open _root_.SignalPqxdh.Security.RoKem
  (KeyIndShCrState PausedShCrData ShCrFinishState tryPauseKeyIndQueryPrim postKemKeyIndPrim
   sampleIndexRange)
open MainSecurity (ramTime ramTimeK ramQueryIOK ramTime0 linkOverhead)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow
  (pqxdhKeyIndShCrActivePrimImpl1Key runWithFuelKeyInd1KeyActiveShCrPrim
   stepUntilShCrFuelKeyInd1KeyActivePrim resumePausedKeyInd1KeyActivePrim
   choosePkKeyInd1KeyActivePrimAt findCollisionKeyInd1KeyActivePrim
   shcrReductionKeyInd1KeyActiveAt shcrReductionKeyInd1KeyActiveCore
   shcrReductionKeyInd1KeyActive)
open Computational.Proofs.WordRAMVM.FunVM.Syntax
  (FStmt FProg FEnv FCost OracleHandler sampleBytes)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Avl (AvlTree)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto
  (primQueryOp primOracleHandlerWith handlesPrimOracle_with sampleDRKey96VM pow8EqSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase
  (ShcrVMState EvalOk PrimCostBounded sampleBoolVM)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers
  (primUnitStep primUnitBulk primUnitHeap sampleKemKeyGenSpec checkBundleSigsSpec
   findHonestPrinSpec anyPow8Spec isAdvRegSpec koskBundleOkSpec
   simulateQ_primBaseImpl_embedUnif)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPartnerRoHelpers
  (ShcrVMStructInv sessionPartnerSpec findPartnerSpec evalRoSpec extractCollidingSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrInitEval
  (stripProvHst finishInitiateSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrHandleInitEval
  (PausedFresh handleInitiateSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrAcceptPostRoEval
  (RespUsedInv acceptFinishSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrHandleAcceptEval
  (acceptKoskSenderSpec handleAcceptSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKeyHandlersEval
  (handleInitPrinSpec handleCorruptIKSpec handleGenSPKSpec handleGenOPKSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrSessHandlersEval
  (handleTestSessSpec handleRevealSessSpec handleRegisterKeySpec handleRevealSpkSkSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.BudgetDom
  (queryBind_eq_query_bind mem_support_map_iff')
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.KeyIndEquivLib
  (isRoStep_le isQB_queryBind_game_inl isQB_queryBind_game_inr evalOk_support_exists
   mem_support_of_simulateQ evalDistEq_of_eq evalDist_unifFin_bind_le_max)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval
  (isRoQuery ShcrPureState toPure shcrContApplyPure pauseUserIdx dispatchSpec
   shcrInitPureState shcrInitSpec shcrHandle1Spec shcrOnHalt1Spec shcrResumePausedSpec
   shcrEarlyFinishSpec shcrHandle2Spec shcrFinishSpec
   eval_initFn evalDistEq_shcrInitSpec eval_handle1Fn evalDistEq_shcrHandle1Spec
   eval_resumeFn_paused evalDistEq_shcrResumePausedSpec simulateQ_shcrEarlyFinishSpec
   eval_handle2Fn evalDistEq_shcrHandle2Spec simulateQ_shcrFinishSpec)

/-! ## 1. Two-Stage Coroutine Drivers, Support Invariants, and `shcrFunVMAdv` -/

/-- Adversary continuation state captured when Stage 1 of the FunVM SH-CR reduction pauses. -/
inductive ShcrPausedAdv (S : Setup) where
  | halted
  | paused (q : (keyIndSpec S).Domain)
      (k : (keyIndSpec S).Range q → OracleComp (unifSpec + keyIndSpec S) Bool)

/-- Stage-1 coroutine loop matching `FunVM.Driver` / `runStage1Loop` at
`shcrHandle1Spec` and `shcrOnHalt1Spec`. -/
@[expose] def runShcrStage1Loop {ι : Type} {W : OracleSpec ι} {S : Setup}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (tb? : Option Nat) (sIdx : Nat) (b : QueryBudget) :
    OracleComp (unifSpec + keyIndSpec S) Bool → ShcrPureState S →
    OracleComp (unifSpec + W) (Bytes × (ShcrPureState S × ShcrPausedAdv S))
  | .pure aOut, st => do
      let (ch, st') ← shcrOnHalt1Spec (W := W) st aOut
      pure (ch, (st', .halted))
  | .queryBind (.inl u) k, st =>
      (query (spec := unifSpec + W) (.inl u)) >>= fun v =>
        runShcrStage1Loop emitPrim tb? sIdx b (k v) st
  | .queryBind (.inr gq) k, st => do
      match ← shcrHandle1Spec emitPrim tb? sIdx b st gq with
      | .inl (resp, st') => runShcrStage1Loop emitPrim tb? sIdx b (k resp) st'
      | .inr (ch, st') => pure (ch, (st', .paused gq k))

/-- Stage-1 driver mirroring `runTransducer2Stage1` at `shcrInitSpec`, `shcrHandle1Spec`,
and `shcrOnHalt1Spec`. -/
@[expose] def runShcrStage1 {ι : Type} {W : OracleSpec ι} {S : Setup}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (tb? : Option Nat) (sIdx : Nat) (b : QueryBudget)
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool) (x1 : Bytes × Bytes) :
    OracleComp (unifSpec + W) (Bytes × (ShcrPureState S × ShcrPausedAdv S)) := do
  let st0 ← shcrInitSpec (W := W) S tb? x1
  runShcrStage1Loop emitPrim tb? sIdx b oa st0

/-- Stage-2 coroutine loop matching `(simulateQ (transducer1Impl (shcrHandle2Spec ...)) oa).run st`. -/
@[expose] def runShcrStage2Loop {ι : Type} {W : OracleSpec ι} {S : Setup}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (tb? : Option Nat) (sIdx : Nat) (b : QueryBudget) :
    OracleComp (unifSpec + keyIndSpec S) Bool → ShcrPureState S →
    OracleComp (unifSpec + W) (Bool × ShcrPureState S)
  | .pure aOut, st => pure (aOut, st)
  | .queryBind (.inl u) k, st =>
      (query (spec := unifSpec + W) (.inl u)) >>= fun v =>
        runShcrStage2Loop emitPrim tb? sIdx b (k v) st
  | .queryBind (.inr gq) k, st => do
      let (resp, st') ← shcrHandle2Spec emitPrim tb? sIdx b st gq
      runShcrStage2Loop emitPrim tb? sIdx b (k resp) st'

/-- Stage-2 driver mirroring `runTransducer2Stage2` at `shcrResumePausedSpec`, `shcrHandle2Spec`,
`shcrFinishSpec`, and `shcrEarlyFinishSpec`. -/
@[expose] def runShcrStage2 {ι : Type} {W : OracleSpec ι} {S : Setup}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (tb? : Option Nat) (sIdx : Nat) (b : QueryBudget)
    (pst : ShcrPureState S × ShcrPausedAdv S) (x2 : Bytes × Bytes) :
    OracleComp (unifSpec + W) Bytes :=
  match pst.2 with
  | .halted => shcrEarlyFinishSpec emitPrim b pst.1 x2
  | .paused _ k => do
      let (resp, st1) ← shcrResumePausedSpec emitPrim pst.1 x2
      let (aOut, st2) ← runShcrStage2Loop emitPrim tb? sIdx b (k resp) st1
      shcrFinishSpec emitPrim b st2 aOut

/-- Pure-state structural invariant: there exists a synchronized AVL tree `t` witnessing
`ShcrVMStructInv`, `RespUsedInv`, and `PausedFresh`. -/
@[expose] def ShcrPureInv (S : Setup) (mOn mOff : Nat) (st : ShcrPureState S) : Prop :=
  ∃ t : AvlTree, ShcrVMStructInv S mOn mOff (st.toVM t) ∧ RespUsedInv (st.toVM t) ∧ PausedFresh (st.toVM t)

/-- Reachable Stage-1 → Stage-2 state invariant carried in `shcrFunVMAdv.State`. -/
@[expose] def ShcrMidInv (S : Setup) (b : QueryBudget) (pst : ShcrPureState S × ShcrPausedAdv S) : Prop :=
  ∃ mOn mOff : Nat,
    ShcrPureInv S mOn mOff pst.1 ∧
    match pst.2 with
    | .halted => mOn + mOff ≤ b.q_total ∧ pst.1.paused? = none
    | .paused _ k =>
        mOn + mOff + 1 ≤ b.q_total ∧
        (∃ p, pst.1.paused? = some p) ∧
        ∀ resp, OracleComp.IsQueryBoundP (k resp) (fun q => isGameQuery q = true) (b.q_total - (mOn + mOff + 1))

/-- Subtype of Stage-1 → Stage-2 states satisfying `ShcrMidInv`. -/
abbrev ShcrMidState (S : Setup) (b : QueryBudget) : Type :=
  { pst : ShcrPureState S × ShcrPausedAdv S // ShcrMidInv S b pst }

/-- Attach membership-in-`support` proofs to every outcome of an `OracleComp`. -/
@[expose] noncomputable def attachSupport {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type} :
    (mx : OracleComp spec α) → OracleComp spec { a : α // a ∈ support mx }
  | .pure a => pure ⟨a, by simp⟩
  | .queryBind q k =>
      OracleComp.queryBind q fun r =>
        (fun x : { a : α // a ∈ support (k r) } =>
          (⟨x.1, PFunctor.FreeM.mem_support_liftBind.mpr ⟨r, x.2⟩⟩ :
            { a : α // a ∈ support (OracleComp.queryBind q k) })) <$>
          attachSupport (k r)

theorem map_val_attachSupport {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    (mx : OracleComp spec α) :
    Subtype.val <$> attachSupport mx = mx := by
  induction mx with
  | pure a => rfl
  | queryBind q k ih =>
      exact (PFunctor.FreeM.map_liftBind (P := spec.toPFunctor) Subtype.val q _).trans (by
        congr 1; funext r
        exact (PFunctor.FreeM.map_map _ _ _).trans (ih r))

private theorem runWithFuel_queryBind_inl {S : Setup}
    (u : unifSpec.Domain) (k : (unifSpec + keyIndSpec S).Range (.inl u) → OracleComp (unifSpec + keyIndSpec S) Bool)
    (hst : KeyIndShCrState S) (fuel : Nat) :
    runWithFuelKeyInd1KeyActiveShCrPrim S (OracleComp.queryBind (.inl u) k) hst fuel =
      (embedUnif (liftM (OracleSpec.query (spec := unifSpec) u)) >>= fun v =>
        runWithFuelKeyInd1KeyActiveShCrPrim S (k v) hst fuel) := by
  unfold runWithFuelKeyInd1KeyActiveShCrPrim
  rw [queryBind_eq_query_bind, OracleComp.construct_query_bind]

private theorem runWithFuel_queryBind_inr {S : Setup}
    (gq : (keyIndSpec S).Domain)
    (k : (unifSpec + keyIndSpec S).Range (.inr gq) → OracleComp (unifSpec + keyIndSpec S) Bool)
    (hst : KeyIndShCrState S) (f : Nat) :
    runWithFuelKeyInd1KeyActiveShCrPrim S (OracleComp.queryBind (.inr gq) k) hst (f + 1) =
      ((pqxdhKeyIndShCrActivePrimImpl1Key true S gq).run hst >>= fun p =>
        runWithFuelKeyInd1KeyActiveShCrPrim S (k p.1) p.2 f) := by
  unfold runWithFuelKeyInd1KeyActiveShCrPrim
  rw [queryBind_eq_query_bind, OracleComp.construct_query_bind]

private theorem stepUntil_queryBind_inl {S : Setup} (sIdx : Nat)
    (u : unifSpec.Domain) (k : (unifSpec + keyIndSpec S).Range (.inl u) → OracleComp (unifSpec + keyIndSpec S) Bool)
    (hst : KeyIndShCrState S) (fuel : Nat) :
    stepUntilShCrFuelKeyInd1KeyActivePrim S sIdx (OracleComp.queryBind (.inl u) k) hst fuel =
      (embedUnif (liftM (OracleSpec.query (spec := unifSpec) u)) >>= fun v =>
        stepUntilShCrFuelKeyInd1KeyActivePrim S sIdx (k v) hst fuel) := by
  unfold stepUntilShCrFuelKeyInd1KeyActivePrim
  rw [queryBind_eq_query_bind, OracleComp.construct_query_bind]

private theorem stepUntil_queryBind_inr {S : Setup} (sIdx : Nat)
    (gq : (keyIndSpec S).Domain)
    (k : (unifSpec + keyIndSpec S).Range (.inr gq) → OracleComp (unifSpec + keyIndSpec S) Bool)
    (hst : KeyIndShCrState S) (f : Nat) :
    stepUntilShCrFuelKeyInd1KeyActivePrim S sIdx (OracleComp.queryBind (.inr gq) k) hst (f + 1) =
      (tryPauseKeyIndQueryPrim S sIdx gq k hst >>= fun
        | some d => pure (Sum.inr d)
        | none => (pqxdhKeyIndShCrActivePrimImpl1Key true S gq).run hst >>= fun p =>
            stepUntilShCrFuelKeyInd1KeyActivePrim S sIdx (k p.1) p.2 f) := by
  unfold stepUntilShCrFuelKeyInd1KeyActivePrim
  rw [queryBind_eq_query_bind, OracleComp.construct_query_bind]; rfl

theorem isQueryBoundP_attachSupport_iff {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    (p : ι → Prop) [DecidablePred p] (mx : OracleComp spec α) (n : Nat) :
    OracleComp.IsQueryBoundP (attachSupport mx) p n ↔ OracleComp.IsQueryBoundP mx p n := by
  simpa only [map_val_attachSupport] using
    (OracleComp.isQueryBoundP_map_iff (attachSupport mx) Subtype.val n (p := p)).symm

private theorem primCostBounded_zero : PrimCostBounded (fun _ _ _ _ => ({} : FCost)) 0 0 0 :=
  fun _ _ _ _ => ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

private theorem shcr_fuel_le {S : Setup} (gq : KeyIndQuery S) (mOn mOff : Nat) :
    (if isRoQuery gq then 2 * Nat.log2 (mOff + mOn + 1) + 7
      else mOn + 2 * Nat.log2 (mOff + mOn + 1) + 11) ≤
      mOn + 2 * Nat.log2 (mOff + mOn + 1) + 11 := by
  split
  · exact Nat.add_le_add (Nat.le_add_left _ _) (by decide)
  · exact Nat.le_refl _

theorem shcrInitSpec_support_inv {S : Setup} (tb? : Option Nat) (x1 : Bytes × Bytes)
    {st : ShcrPureState S} (hMem : st ∈ support (shcrInitSpec (W := primSpec) S tb? x1)) :
    ShcrPureInv S 0 0 st ∧ st.paused? = none ∧ st.chosenPk = x1.1 ∧
      st.hst.targetPk = x1.1 ∧ st.hst.targetSk = x1.2 ∧ st.hst.targetBIdx? = tb? := by
  have hEv := eval_initFn (oracleSem := primOracleHandlerWith (fun _ _ _ _ => {}))
    tb? 0 S ⟨0, 0, 0, 0⟩ 0 x1
  rcases evalOk_support_exists hEv hMem with ⟨_, _, _, hSt, hRU, hPF, hP, hCh, hPk, hSk, hTb, _⟩
  exact ⟨⟨.empty, hSt, hRU, hPF⟩, hP, hCh, hPk, hSk, hTb⟩

private theorem shcrVMStructInv_pause_same {S : Setup} {mOn mOff : Nat}
    {vs : ShcrVMState S} {st' : ShcrPureState S} {t' : AvlTree}
    (hSt : ShcrVMStructInv S mOn mOff vs)
    (hSt' : ShcrVMStructInv S (mOn + 1) mOff (st'.toVM t'))
    (hHst : st'.hst = vs.hst) :
    ShcrVMStructInv S mOn mOff (st'.toVM vs.roTree) := by
  refine ⟨hSt.roWf, ?_, hSt.roSize, hSt.roAllDRKey, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (simpa only [ShcrPureState.toVM, hHst] using hSt.roSync)
  all_goals try (simpa only [ShcrPureState.toVM, hHst] using hSt.oneKey)
  all_goals try (simpa only [ShcrPureState.toVM, hHst] using hSt.prinKeys)
  all_goals try (simpa only [ShcrPureState.toVM, hHst] using hSt.spkKeys)
  all_goals try (simpa only [ShcrPureState.toVM, hHst] using hSt.opkKeys)
  all_goals try (simpa only [ShcrPureState.toVM, hHst] using hSt.sessKeys)
  all_goals try (simpa only [ShcrPureState.toVM, hHst] using hSt.respKeys)
  all_goals try (simpa only [ShcrPureState.toVM, hHst] using hSt.prinLen)
  all_goals try (simpa only [ShcrPureState.toVM, hHst] using hSt.spkLen)
  all_goals try (simpa only [ShcrPureState.toVM, hHst] using hSt.opkLen)
  all_goals try (simpa only [ShcrPureState.toVM, hHst] using hSt.sessLen)
  all_goals try (simpa only [ShcrPureState.toVM, hHst] using hSt.respLen)
  all_goals try (simpa only [ShcrPureState.toVM, hHst] using hSt.usedOpkLen)
  all_goals try (simpa only [ShcrPureState.toVM, hHst] using hSt.usedNoLen)
  all_goals try (simpa only [ShcrPureState.toVM, hHst] using hSt.seenLen)
  all_goals try (simpa only [ShcrPureState.toVM, hHst] using hSt.advLen)
  all_goals try (simpa only [ShcrPureState.toVM, hHst] using hSt.recvLen)
  all_goals try (simpa only [ShcrPureState.toVM, hHst] using hSt.sendLe)
  all_goals try (simpa only [ShcrPureState.toVM, hHst] using hSt.usedOpkKeys)
  all_goals try (simpa only [ShcrPureState.toVM, hHst] using hSt.usedNoKeys)
  all_goals try (simpa only [ShcrPureState.toVM, hHst] using hSt.seenKeys)
  exact hSt'.pausedStruct

theorem shcrHandle1Spec_support_inv {S : Setup} {mOn mOff : Nat}
    (tb? : Option Nat) (sIdx : Nat) (b : QueryBudget)
    {st : ShcrPureState S} (hInv : ShcrPureInv S mOn mOff st) (hNone : st.paused? = none)
    (gq : KeyIndQuery S)
    {res : (KeyIndResponse × ShcrPureState S) ⊕ (Bytes × ShcrPureState S)}
    (hMem : res ∈ support (shcrHandle1Spec primQueryOp tb? sIdx b st gq)) :
    match res with
    | .inl (_, st') =>
        let mOn' := if isRoQuery gq then mOn else mOn + 1
        let mOff' := if isRoQuery gq then mOff + 1 else mOff
        ShcrPureInv S mOn' mOff' st' ∧ st'.paused? = none ∧ st'.chosenPk = st.chosenPk ∧
          st'.hst.targetPk = st.hst.targetPk ∧ st'.hst.targetSk = st.hst.targetSk ∧
          st'.hst.targetBIdx? = st.hst.targetBIdx?
    | .inr (pk, st') =>
        isRoQuery gq = false ∧ ShcrPureInv S mOn mOff st' ∧
          (∃ p, st'.paused? = some p ∧ pk = p.2.1.pqspkB ∧ st'.chosenPk = pk) ∧
          st'.hst = st.hst := by
  rcases hInv with ⟨t, hSt, hRU, _⟩
  let vs := st.toVM t
  have hPure : toPure vs = st := rfl
  have hEv := eval_handle1Fn (handlesPrimOracle_with (fun _ _ _ _ => {}))
    primCostBounded_zero tb? sIdx S b vs hSt hRU gq (shcr_fuel_le gq mOn mOff)
  rw [hPure] at hEv
  rcases evalOk_support_exists hEv hMem with
    ⟨_, _, t', _, hSt', hRU', hPF', hInl, hInr, hPk, hSk, hTb, _⟩
  cases res with
  | inl p =>
      rcases p with ⟨resp, st'⟩
      have hP := hInl resp st' rfl
      exact ⟨⟨t', hSt', hRU', hPF' hNone⟩, hP.1.trans hNone, hP.2, hPk, hSk, hTb⟩
  | inr p =>
      rcases p with ⟨pk, st'⟩
      have hRoF : isRoQuery gq = false := by
        cases gq <;> simp only [isRoQuery] at *
        simp only [shcrHandle1Spec, dispatchSpec, mem_support_map_iff'] at hMem
        rcases hMem with ⟨x, ⟨y, _, rfl⟩, hEq⟩
        simp [shcrContApplyPure] at hEq
      have hHstEq : st'.hst = st.hst := by
        simp only [shcrHandle1Spec, mem_support_map_iff'] at hMem
        rcases hMem with ⟨out, _, hEq⟩
        cases out with
        | inl _ => simp [shcrContApplyPure] at hEq
        | inr q => simp [shcrContApplyPure] at hEq; rcases hEq with ⟨_, rfl⟩; rfl
      simp only [hRoF, Bool.false_eq_true, ↓reduceIte] at hSt'
      have hStSame : ShcrVMStructInv S mOn mOff (st'.toVM vs.roTree) :=
        shcrVMStructInv_pause_same hSt hSt' hHstEq
      have hRUSame : RespUsedInv (st'.toVM vs.roTree) := by
        simpa only [RespUsedInv, ShcrPureState.toVM, hHstEq] using hRU
      have hPFSame : PausedFresh (st'.toVM vs.roTree) := by
        intro q hq; exact hPF' hNone q hq
      exact ⟨hRoF, ⟨vs.roTree, hStSame, hRUSame, hPFSame⟩, hInr pk st' rfl, hHstEq⟩

theorem shcrResumePausedSpec_support_inv {S : Setup} {mOn mOff : Nat}
    {st : ShcrPureState S} (hInv : ShcrPureInv S mOn mOff st)
    {pData : SessionId S × PreKeyBundleInput × Nat × PrincipalEntry}
    (hPaused : st.paused? = some pData) (x2 : Bytes × Bytes)
    {res : KeyIndResponse × ShcrPureState S}
    (hMem : res ∈ support (shcrResumePausedSpec primQueryOp st x2)) :
    ShcrPureInv S (mOn + 1) mOff res.2 ∧ res.2.paused? = none ∧
      res.2.chosenPk = st.chosenPk ∧ res.2.hst.targetPk = st.hst.targetPk ∧
      res.2.hst.targetSk = st.hst.targetSk ∧ res.2.hst.targetBIdx? = st.hst.targetBIdx? ∧
      res.2.chalSs = x2.1 ∧ res.2.chalCt = x2.2 := by
  rcases hInv with ⟨t, hSt, hRU, hPF⟩
  let vs := st.toVM t
  have hEv := eval_resumeFn_paused (handlesPrimOracle_with (fun _ _ _ _ => {}))
    primCostBounded_zero none 0 S ⟨0, 0, 0, 0⟩ (Nat.le_refl _) vs hSt hRU hPF hPaused x2
  rcases evalOk_support_exists hEv hMem with
    ⟨_, _, t', _, hSt', hRU', hPF', hP, hCh, hPk, hSk, hTb, hSs, hCt, _⟩
  exact ⟨⟨t', hSt', hRU', hPF'⟩, hP, hCh, hPk, hSk, hTb, hSs, hCt⟩

theorem shcrHandle2Spec_support_inv {S : Setup} {mOn mOff : Nat}
    (tb? : Option Nat) (sIdx : Nat) (b : QueryBudget)
    {st : ShcrPureState S} (hInv : ShcrPureInv S mOn mOff st) (hNone : st.paused? = none)
    (gq : KeyIndQuery S) {res : KeyIndResponse × ShcrPureState S}
    (hMem : res ∈ support (shcrHandle2Spec primQueryOp tb? sIdx b st gq)) :
    let mOn' := if isRoQuery gq then mOn else mOn + 1
    let mOff' := if isRoQuery gq then mOff + 1 else mOff
    ShcrPureInv S mOn' mOff' res.2 ∧ res.2.paused? = none ∧
      res.2.chosenPk = st.chosenPk ∧ res.2.hst.targetPk = st.hst.targetPk ∧
      res.2.hst.targetSk = st.hst.targetSk ∧ res.2.hst.targetBIdx? = st.hst.targetBIdx? ∧
      res.2.chalSs = st.chalSs ∧ res.2.chalCt = st.chalCt := by
  rcases hInv with ⟨t, hSt, hRU, _⟩
  let vs := st.toVM t
  have hEv := eval_handle2Fn (handlesPrimOracle_with (fun _ _ _ _ => {}))
    primCostBounded_zero tb? sIdx S b vs hSt hRU gq (shcr_fuel_le gq mOn mOff)
  rcases evalOk_support_exists hEv hMem with
    ⟨_, _, t', _, hSt', hRU', hPF', hP, hCh, hPk, hSk, hTb, hSs, hCt, _⟩
  exact ⟨⟨t', hSt', hRU', hPF' hNone⟩, hP.trans hNone, hCh, hPk, hSk, hTb, hSs, hCt⟩

private theorem runShcrStage1Loop_mem_support_midInv {S : Setup}
    (tb? : Option Nat) (sIdx : Nat) (b : QueryBudget)
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool) :
    ∀ {mOn mOff rem : Nat} {st : ShcrPureState S},
      OracleComp.IsQueryBoundP oa (fun q => isGameQuery q = true) rem →
      mOn + mOff + rem ≤ b.q_total →
      ShcrPureInv S mOn mOff st → st.paused? = none →
      ∀ res ∈ support (runShcrStage1Loop primQueryOp tb? sIdx b oa st),
        ShcrMidInv S b res.2 := by
  induction oa with
  | pure aOut =>
      intro mOn mOff rem st _ hSum hInv hNone res hMem
      simp only [runShcrStage1Loop, shcrOnHalt1Spec, pure_bind, mem_support_pure_iff] at hMem
      subst hMem
      exact ⟨mOn, mOff, hInv, Nat.le_trans (Nat.le_add_right _ _) hSum, hNone⟩
  | queryBind q k ih =>
      intro mOn mOff rem st hQB hSum hInv hNone res hMem
      cases q with
      | inl u =>
          have hK := isQB_queryBind_game_inl u k hQB
          simp only [runShcrStage1Loop, mem_support_bind_iff] at hMem
          rcases hMem with ⟨v, _, hv⟩
          exact ih v (hK v) hSum hInv hNone res hv
      | inr gq =>
          rcases isQB_queryBind_game_inr gq k hQB with ⟨hPos, hK⟩
          simp only [runShcrStage1Loop, mem_support_bind_iff] at hMem
          rcases hMem with ⟨out, hOut, hNext⟩
          have hStep := shcrHandle1Spec_support_inv tb? sIdx b hInv hNone gq hOut
          cases out with
          | inl p =>
              rcases p with ⟨resp, st'⟩
              rcases hStep with ⟨hInv', hNone', _⟩
              exact ih resp (hK resp) (isRoStep_le gq hSum hPos) hInv' hNone' res hNext
          | inr p =>
              rcases p with ⟨pk, st'⟩
              rcases hStep with ⟨_, hInv', ⟨pData, hpEq, _, _⟩, _⟩
              simp only [mem_support_pure_iff] at hNext
              subst hNext
              have hSum1 : mOn + mOff + 1 ≤ b.q_total :=
                Nat.le_trans (Nat.add_le_add_left hPos _) hSum
              have hRemLe : rem - 1 ≤ b.q_total - (mOn + mOff + 1) :=
                Nat.le_sub_of_add_le (by
                  rw [Nat.add_comm (rem - 1), Nat.add_assoc, Nat.add_comm 1, Nat.sub_add_cancel hPos]
                  exact hSum)
              exact ⟨mOn, mOff, hInv', hSum1, ⟨pData, hpEq⟩, fun resp => (hK resp).mono hRemLe⟩

theorem runShcrStage1_mem_support_midInv {S : Setup}
    (tb? : Option Nat) (sIdx : Nat) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) (x1 : Bytes × Bytes)
    {res : Bytes × (ShcrPureState S × ShcrPausedAdv S)}
    (hMem : res ∈ support (runShcrStage1 primQueryOp tb? sIdx b A.1.run x1)) :
    ShcrMidInv S b res.2 := by
  simp only [runShcrStage1, mem_support_bind_iff] at hMem
  rcases hMem with ⟨st0, hInit, hLoop⟩
  rcases shcrInitSpec_support_inv tb? x1 hInit with ⟨hInv0, hNone0, _⟩
  exact runShcrStage1Loop_mem_support_midInv tb? sIdx b A.1.run A.2.2.2.2.1 (Nat.le_of_eq (Nat.zero_add _))
    hInv0 hNone0 res hLoop

/-- Concrete two-stage `KemShCrAdv` driven by the FunVM SH-CR 6-entry-function specs. -/
@[expose] noncomputable def shcrFunVMAdv (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) : KemShCrAdv where
  State := ShcrMidState S b
  choosePk := fun pk sk =>
    (fun ⟨res, hMem⟩ => (res.1, ⟨res.2, runShcrStage1_mem_support_midInv tb? sIdx b A (pk, sk) hMem⟩)) <$>
      attachSupport (runShcrStage1 primQueryOp tb? sIdx b A.1.run (pk, sk))
  findCollision := fun pst ss ct => runShcrStage2 primQueryOp tb? sIdx b pst.1 (ss, ct)
  q_prim := primQueryBudget S b

/-! ## 2. Exact `KemShCr` Equivalence (`kemShCr_shcrFunVMAdv_eq`) -/

private theorem tryPauseKeyIndQueryPrim_mem_support {S : Setup} (P : Primitives)
    (sIdx : Nat) (gq : KeyIndQuery S)
    (cont : (keyIndSpec S).Range gq → OracleComp (unifSpec + keyIndSpec S) Bool)
    (hst : KeyIndShCrState S) {pd : PausedShCrData S}
    (hMem : some pd ∈ support (simulateQ (primBaseImpl P) (tryPauseKeyIndQueryPrim S sIdx gq cont hst))) :
    pd.hst = hst ∧ pd.cont = cont := by
  have hM := mem_support_of_simulateQ (primBaseImpl P) _ hMem
  have hBody : ∀ {sid : SessionId S} {bundle : PreKeyBundleInput} {flag : Bool}
      {m1 : OracleComp PrimBaseSpec (Option PrincipalEntry)}
      {f2 : PrincipalEntry → OracleComp PrimBaseSpec Bool},
      some pd ∈ support (if flag = true then pure none else m1 >>= fun
        | none => pure none
        | some uEntry => f2 uEntry >>= fun sigOk =>
            if !sigOk then pure none
            else if hst.sendCount == sIdx then pure (some ⟨sid, bundle, uEntry, hst, cont⟩)
            else pure none) →
      pd.hst = hst ∧ pd.cont = cont := by
    intro sid bundle flag m1 f2 h
    cases flag with
    | true => simp only [↓reduceIte, mem_support_pure_iff, reduceCtorEq] at h
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, mem_support_bind_iff] at h
        rcases h with ⟨u?, _, hu⟩
        cases u? with
        | none => simp only [mem_support_pure_iff, reduceCtorEq] at hu
        | some uEntry =>
            simp only [mem_support_bind_iff] at hu
            rcases hu with ⟨sigOk, _, hs⟩
            cases sigOk with
            | false => simp only [Bool.not_false, ↓reduceIte, mem_support_pure_iff, reduceCtorEq] at hs
            | true =>
                cases hC : (hst.sendCount == sIdx) <;>
                  simp only [Bool.not_true, Bool.false_eq_true, hC, ↓reduceIte,
                    mem_support_pure_iff, reduceCtorEq, Option.some.injEq] at hs
                subst hs; exact ⟨rfl, rfl⟩
  cases gq with
  | initiateOPK u i bundle => exact hBody hM
  | initiateNoOPK u i bundle => exact hBody hM
  | _ => simp only [tryPauseKeyIndQueryPrim, mem_support_pure_iff, reduceCtorEq] at hM

private theorem stripProvHst_targetBIdx? {S : Setup} (h : KeyIndShCrState S) :
    (stripProvHst h).targetBIdx? = h.targetBIdx? := rfl

private theorem evalDistEq_runShcrStage2Loop {S : Setup} (P : Primitives)
    (tb? : Option Nat) (sIdx : Nat) (b : QueryBudget)
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool) :
    ∀ {mOn mOff rem fuel : Nat} {st : ShcrPureState S} {hst : KeyIndShCrState S},
      OracleComp.IsQueryBoundP oa (fun q => isGameQuery q = true) rem →
      mOn + mOff + rem ≤ b.q_total → rem ≤ fuel →
      ShcrPureInv S mOn mOff st → st.paused? = none →
      st.hst = stripProvHst hst → hst.targetBIdx? = tb? →
      EvalDistEq
        (simulateQ (primBaseImpl P) (runShcrStage2Loop primQueryOp tb? sIdx b oa st))
        ((fun p : Bool × KeyIndShCrState S => (p.1, { st with hst := stripProvHst p.2 })) <$>
          simulateQ (primBaseImpl P) (runWithFuelKeyInd1KeyActiveShCrPrim S oa hst fuel)) := by
  induction oa with
  | pure aOut =>
      intro mOn mOff rem fuel st hst _ _ _ _ _ hEq _
      apply evalDistEq_of_eq
      simp only [runShcrStage2Loop, runWithFuelKeyInd1KeyActiveShCrPrim, simulateQ_pure]
      congr 1; cases st; simp only at hEq; subst hEq; rfl
  | queryBind q k ih =>
      intro mOn mOff rem fuel st hst hQB hSum hFuel hInv hNone hEq hTb
      cases q with
      | inl u =>
          have hK := isQB_queryBind_game_inl u k hQB
          rw [runShcrStage2Loop, runWithFuel_queryBind_inl]
          simp only [simulateQ_bind, simulateQ_primBaseImpl_embedUnif, map_eq_bind_pure_comp,
            bind_assoc, Function.comp_def]
          have hL : simulateQ (primBaseImpl P) (query (spec := unifSpec + primSpec) (.inl u)) =
              liftM (OracleSpec.query (spec := unifSpec) u) := by
            simp [primBaseImpl]
          rw [hL]
          refine EvalDistEq.bind_right _ fun v => ?_
          simpa only [map_eq_bind_pure_comp, Function.comp_def] using
            ih v (hK v) hSum hFuel hInv hNone hEq hTb
      | inr gq =>
          rcases isQB_queryBind_game_inr gq k hQB with ⟨hPos, hK⟩
          obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 :=
            ⟨fuel - 1, (Nat.sub_add_cancel (Nat.lt_of_lt_of_le hPos hFuel)).symm⟩
          rcases hInv with ⟨t, hSt, hRU, hPF⟩
          have hLeB : mOn ≤ b.q_total :=
            Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hSum)
          have hH2 := evalDistEq_shcrHandle2Spec P tb? sIdx b hLeB (st.toVM t) hSt hst hEq hTb gq
          dsimp only [toPure, ShcrPureState.toVM] at hH2
          rw [runShcrStage2Loop, runWithFuel_queryBind_inr]
          simp only [simulateQ_bind]
          have hStep1 : EvalDistEq
              (simulateQ (primBaseImpl P) (shcrHandle2Spec primQueryOp tb? sIdx b st gq) >>=
                fun p => simulateQ (primBaseImpl P) (runShcrStage2Loop primQueryOp tb? sIdx b (k p.1) p.2))
              (((fun p : KeyIndResponse × KeyIndShCrState S => (p.1, { st with hst := stripProvHst p.2 })) <$>
                simulateQ (primBaseImpl P) ((pqxdhKeyIndShCrActivePrimImpl1Key true S gq).run hst)) >>=
                fun p => simulateQ (primBaseImpl P) (runShcrStage2Loop primQueryOp tb? sIdx b (k p.1) p.2)) :=
            EvalDistEq.bind_left hH2 _
          refine hStep1.trans ?_
          simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
          refine OracleComp.EvalDistEq.bind_congr_of_support _ fun ⟨resp, hst'⟩ hMemR => ?_
          have hMemMap : (resp, { st with hst := stripProvHst hst' }) ∈
              support ((fun p : KeyIndResponse × KeyIndShCrState S => (p.1, { st with hst := stripProvHst p.2 })) <$>
                simulateQ (primBaseImpl P) ((pqxdhKeyIndShCrActivePrimImpl1Key true S gq).run hst)) := by
            rw [mem_support_map_iff']; exact ⟨(resp, hst'), hMemR, rfl⟩
          rw [← OracleComp.support_eq_of_evalDistEq hH2] at hMemMap
          have hMemL := mem_support_of_simulateQ (primBaseImpl P) _ hMemMap
          have hSup := shcrHandle2Spec_support_inv tb? sIdx b ⟨t, hSt, hRU, hPF⟩ hNone gq hMemL
          rcases hSup with ⟨hInv', hNone', _, _, _, hTb', _, _⟩
          have hTbR : hst'.targetBIdx? = tb? := by
            have : (stripProvHst hst').targetBIdx? = st.hst.targetBIdx? := hTb'
            rw [stripProvHst_targetBIdx?, hEq, stripProvHst_targetBIdx?, hTb] at this
            exact this
          have hFuel' : rem - 1 ≤ f := by simpa only [Nat.add_sub_cancel] using Nat.sub_le_sub_right hFuel 1
          have hIH := ih resp (hK resp) (fuel := f) (isRoStep_le gq hSum hPos) hFuel' hInv' hNone' rfl hTbR
          simpa only [map_eq_bind_pure_comp, Function.comp_def] using hIH

/-- Stage-1 coupling relation between `runShcrStage1` and `choosePkKeyInd1KeyActivePrimAt`. -/
private def ShcrStage1Rel (S : Setup) (tb? : Option Nat) (b : QueryBudget) (pk sk : Bytes)
    (lhs : Bytes × (ShcrPureState S × ShcrPausedAdv S))
    (rhs : Bytes × ShCrFinishState S) : Prop :=
  lhs.1 = rhs.1 ∧
  rhs.2.1 = pk ∧ rhs.2.2.1 = sk ∧ rhs.2.2.2.1 = lhs.1 ∧
  lhs.2.1.chosenPk = lhs.1 ∧
  lhs.2.1.hst.targetPk = pk ∧ lhs.2.1.hst.targetSk = sk ∧
  lhs.2.1.hst.targetBIdx? = tb? ∧
  ∃ mOn mOff : Nat,
    ShcrPureInv S mOn mOff lhs.2.1 ∧
    match lhs.2.2, rhs.2.2.2.2 with
    | .halted, .inl (_, hst) =>
        mOn + mOff ≤ b.q_total ∧
        lhs.2.1.paused? = none ∧
        lhs.2.1.hst = stripProvHst hst ∧
        hst.targetBIdx? = tb?
    | .paused _ k, .inr d =>
        mOn + mOff + 1 ≤ b.q_total ∧
        (∀ resp, OracleComp.IsQueryBoundP (k resp) (fun q => isGameQuery q = true)
          (b.q_total - (mOn + mOff + 1))) ∧
        ∃ uIdx : Nat,
          lhs.2.1.paused? = some (d.sid, d.bundle, uIdx, d.uEntry) ∧
          lhs.2.1.hst = stripProvHst d.hst ∧
          d.hst.targetBIdx? = tb? ∧
          d.cont = k
    | _, _ => False

private theorem runShcrStage2Loop_support_meta {S : Setup}
    (tb? : Option Nat) (sIdx : Nat) (b : QueryBudget)
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool) :
    ∀ {mOn mOff : Nat} {st : ShcrPureState S},
      ShcrPureInv S mOn mOff st → st.paused? = none →
      ∀ p ∈ support (runShcrStage2Loop primQueryOp tb? sIdx b oa st),
        p.2.hst.targetPk = st.hst.targetPk ∧ p.2.hst.targetSk = st.hst.targetSk ∧
          p.2.chosenPk = st.chosenPk ∧ p.2.chalSs = st.chalSs ∧ p.2.chalCt = st.chalCt := by
  induction oa with
  | pure aOut =>
      intro _ _ _ _ _ p hp
      simp only [runShcrStage2Loop, mem_support_pure_iff] at hp
      subst hp; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | queryBind q k ih =>
      intro mOn mOff st hInv hNone p hp
      cases q with
      | inl u =>
          simp only [runShcrStage2Loop, mem_support_bind_iff] at hp
          rcases hp with ⟨v, _, hv⟩
          exact ih v hInv hNone p hv
      | inr gq =>
          simp only [runShcrStage2Loop, mem_support_bind_iff] at hp
          rcases hp with ⟨⟨resp, st'⟩, hOut, hNext⟩
          rcases shcrHandle2Spec_support_inv tb? sIdx b hInv hNone gq hOut with
            ⟨hInv', hNone', hCh', hPk', hSk', _, hSs', hCt'⟩
          rcases ih resp hInv' hNone' p hNext with ⟨h1, h2, h3, h4, h5⟩
          exact ⟨h1.trans hPk', h2.trans hSk', h3.trans hCh', h4.trans hSs', h5.trans hCt'⟩

private theorem evalDistEq_runShcrStage2_of_rel {S : Setup} (P : Primitives)
    (tb? : Option Nat) (sIdx : Nat) (b : QueryBudget) (pk sk ss ct : Bytes)
    {lhs : Bytes × (ShcrPureState S × ShcrPausedAdv S)} {rhs : Bytes × ShCrFinishState S}
    (hRel : ShcrStage1Rel S tb? b pk sk lhs rhs) :
    EvalDistEq
      (simulateQ (primBaseImpl P) (runShcrStage2 primQueryOp tb? sIdx b lhs.2 (ss, ct)))
      (simulateQ (primBaseImpl P) (findCollisionKeyInd1KeyActivePrim S b rhs.2 ss ct)) := by
  rcases hRel with ⟨hChEq, hRPk, hRSk, hRCh, hLCh, hLPk, hLSk, _, mOn, mOff, hInv, hMatch⟩
  rcases rhs with ⟨chR, ⟨pkR, skR, chosenR, resR⟩⟩
  rcases lhs with ⟨chL, ⟨stL, pAdv⟩⟩
  dsimp only at hChEq hRPk hRSk hRCh hLCh hLPk hLSk hInv hMatch
  subst hRPk hRSk hRCh hChEq
  cases pAdv with
  | halted =>
      cases resR with
      | inr _ => exact False.elim hMatch
      | inl done =>
          rcases hMatch with ⟨_, _, hHstEq, _⟩
          apply evalDistEq_of_eq
          simp only [runShcrStage2, findCollisionKeyInd1KeyActivePrim, pure_bind]
          rw [simulateQ_shcrEarlyFinishSpec]
          have hRecv : stL.hst.recvKemRecs = done.2.recvKemRecs := by rw [hHstEq]; rfl
          rw [hLPk, hLSk, hLCh, hRecv]
  | paused gq k =>
      cases resR with
      | inl _ => exact False.elim hMatch
      | inr d =>
          rcases hMatch with ⟨hSum, hK, uIdx, hPaused, hHstEq, hTb, hCont⟩
          rcases hInv with ⟨t, hSt, hRU, hPF⟩
          have hRes := evalDistEq_shcrResumePausedSpec P (stL.toVM t) hSt d.hst hHstEq hPaused ss ct
          dsimp only [toPure, ShcrPureState.toVM] at hRes
          simp only [runShcrStage2, findCollisionKeyInd1KeyActivePrim,
            resumePausedKeyInd1KeyActivePrim, simulateQ_bind]
          have hStep1 : EvalDistEq
              (simulateQ (primBaseImpl P) (shcrResumePausedSpec primQueryOp stL (ss, ct)) >>=
                fun p => simulateQ (primBaseImpl P) (runShcrStage2Loop primQueryOp tb? sIdx b (k p.1) p.2) >>=
                  fun p2 => simulateQ (primBaseImpl P) (shcrFinishSpec primQueryOp b p2.2 p2.1))
              (((fun p : KeyIndResponse × KeyIndShCrState S =>
                  (p.1, { stL with hst := stripProvHst p.2, paused? := none, chalSs := ss, chalCt := ct })) <$>
                simulateQ (primBaseImpl P) (postKemKeyIndPrim S d.sid d.bundle d.uEntry d.hst ss ct)) >>=
                fun p => simulateQ (primBaseImpl P) (runShcrStage2Loop primQueryOp tb? sIdx b (k p.1) p.2) >>=
                  fun p2 => simulateQ (primBaseImpl P) (shcrFinishSpec primQueryOp b p2.2 p2.1)) :=
            EvalDistEq.bind_left hRes _
          refine hStep1.trans ?_
          simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
          refine OracleComp.EvalDistEq.bind_congr_of_support _ fun ⟨resp, hst1⟩ hMem1 => ?_
          have hMemMap : (resp, { stL with hst := stripProvHst hst1, paused? := none, chalSs := ss, chalCt := ct }) ∈
              support ((fun p : KeyIndResponse × KeyIndShCrState S =>
                  (p.1, { stL with hst := stripProvHst p.2, paused? := none, chalSs := ss, chalCt := ct })) <$>
                simulateQ (primBaseImpl P) (postKemKeyIndPrim S d.sid d.bundle d.uEntry d.hst ss ct)) := by
            rw [mem_support_map_iff']; exact ⟨(resp, hst1), hMem1, rfl⟩
          rw [← OracleComp.support_eq_of_evalDistEq hRes] at hMemMap
          have hMemL := mem_support_of_simulateQ (primBaseImpl P) _ hMemMap
          rcases shcrResumePausedSpec_support_inv ⟨t, hSt, hRU, hPF⟩ hPaused (ss, ct) hMemL with
            ⟨hInv1, hNone1, _, hPk1, hSk1, hTb1, _, _⟩
          have hTb1R : hst1.targetBIdx? = tb? := by
            have : (stripProvHst hst1).targetBIdx? = stL.hst.targetBIdx? := hTb1
            rw [stripProvHst_targetBIdx?, hHstEq, stripProvHst_targetBIdx?, hTb] at this
            exact this
          let st1 : ShcrPureState S :=
            { stL with hst := stripProvHst hst1, paused? := none, chalSs := ss, chalCt := ct }
          have hSum1 : mOn + 1 + mOff + (b.q_total - (mOn + mOff + 1)) ≤ b.q_total := by
            rw [Nat.add_right_comm mOn 1 mOff, Nat.add_sub_of_le hSum]
          have hLoop := evalDistEq_runShcrStage2Loop P tb? sIdx b (k resp) (fuel := b.q_total) (hK resp)
            hSum1 (Nat.sub_le _ _) hInv1 hNone1 rfl hTb1R
          have hStep2 : EvalDistEq
              (simulateQ (primBaseImpl P) (runShcrStage2Loop primQueryOp tb? sIdx b (k resp) st1) >>=
                fun p2 => simulateQ (primBaseImpl P) (shcrFinishSpec primQueryOp b p2.2 p2.1))
              (((fun p : Bool × KeyIndShCrState S =>
                  (p.1, { st1 with hst := stripProvHst p.2 })) <$>
                simulateQ (primBaseImpl P) (runWithFuelKeyInd1KeyActiveShCrPrim S (k resp) hst1 b.q_total)) >>=
                fun p2 => simulateQ (primBaseImpl P) (shcrFinishSpec primQueryOp b p2.2 p2.1)) :=
            EvalDistEq.bind_left hLoop _
          refine hStep2.trans ?_
          rw [hCont]
          simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
          refine OracleComp.EvalDistEq.bind_congr_of_support _ fun ⟨aOut, finalHst⟩ hMemF => ?_
          have hMemMap2 : (aOut, { st1 with hst := stripProvHst finalHst }) ∈
              support ((fun p : Bool × KeyIndShCrState S => (p.1, { st1 with hst := stripProvHst p.2 })) <$>
                simulateQ (primBaseImpl P) (runWithFuelKeyInd1KeyActiveShCrPrim S (k resp) hst1 b.q_total)) := by
            rw [mem_support_map_iff']; exact ⟨(aOut, finalHst), hMemF, rfl⟩
          rw [← OracleComp.support_eq_of_evalDistEq hLoop] at hMemMap2
          have hMemL2 := mem_support_of_simulateQ (primBaseImpl P) _ hMemMap2
          rcases runShcrStage2Loop_support_meta tb? sIdx b (k resp) hInv1 hNone1 _ hMemL2 with
            ⟨hFPk, hFSk, _, _, _⟩
          apply evalDistEq_of_eq
          rw [simulateQ_shcrFinishSpec]
          have hRecv : (stripProvHst finalHst).recvKemRecs = finalHst.recvKemRecs := rfl
          have hPkEq : (stripProvHst finalHst).targetPk = pkR := hFPk.trans (hPk1.trans hLPk)
          have hSkEq : (stripProvHst finalHst).targetSk = skR := hFSk.trans (hSk1.trans hLSk)
          simp only [st1, hPkEq, hSkEq, hLCh, hRecv]

private theorem evalDistEq_runShcrStage1Loop_bind {S : Setup} (P : Primitives)
    (tb? : Option Nat) (sIdx : Nat) (b : QueryBudget) (pk sk : Bytes)
    (contL : Bytes × (ShcrPureState S × ShcrPausedAdv S) → ProbComp Bool)
    (contR : Bytes × ShCrFinishState S → ProbComp Bool)
    (hCont : ∀ lhs rhs, ShcrStage1Rel S tb? b pk sk lhs rhs → EvalDistEq (contL lhs) (contR rhs))
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool) :
    ∀ {mOn mOff rem fuel : Nat} {st : ShcrPureState S} {hst : KeyIndShCrState S},
      OracleComp.IsQueryBoundP oa (fun q => isGameQuery q = true) rem →
      mOn + mOff + rem ≤ b.q_total → rem ≤ fuel →
      ShcrPureInv S mOn mOff st → st.paused? = none →
      st.chosenPk = pk → st.hst.targetPk = pk → st.hst.targetSk = sk →
      st.hst = stripProvHst hst → hst.targetBIdx? = tb? →
      EvalDistEq
        (simulateQ (primBaseImpl P) (runShcrStage1Loop primQueryOp tb? sIdx b oa st) >>= contL)
        (simulateQ (primBaseImpl P) (stepUntilShCrFuelKeyInd1KeyActivePrim S sIdx oa hst fuel) >>= fun res =>
          let chosenPk := match res with | .inl _ => pk | .inr d => d.bundle.pqspkB
          contR (chosenPk, (pk, sk, chosenPk, res))) := by
  induction oa with
  | pure aOut =>
      intro mOn mOff rem fuel st hst _ hSum _ hInv hNone hCh hPk hSk hEq hTb
      simp only [runShcrStage1Loop, shcrOnHalt1Spec, stepUntilShCrFuelKeyInd1KeyActivePrim,
        simulateQ_pure, pure_bind]
      rw [hPk]
      have hTbS : st.hst.targetBIdx? = tb? := by rw [hEq, stripProvHst_targetBIdx?, hTb]
      exact hCont _ _ ⟨rfl, rfl, rfl, rfl, hCh, hPk, hSk, hTbS, mOn, mOff, hInv,
        Nat.le_trans (Nat.le_add_right _ _) hSum, hNone, hEq, hTb⟩
  | queryBind q k ih =>
      intro mOn mOff rem fuel st hst hQB hSum hFuel hInv hNone hCh hPk hSk hEq hTb
      cases q with
      | inl u =>
          have hK := isQB_queryBind_game_inl u k hQB
          rw [runShcrStage1Loop, stepUntil_queryBind_inl]
          simp only [simulateQ_bind, simulateQ_primBaseImpl_embedUnif, bind_assoc]
          have hL : simulateQ (primBaseImpl P) (query (spec := unifSpec + primSpec) (.inl u)) =
              liftM (OracleSpec.query (spec := unifSpec) u) := by
            simp [primBaseImpl]
          rw [hL]
          exact EvalDistEq.bind_right _ fun v =>
            ih v (hK v) hSum hFuel hInv hNone hCh hPk hSk hEq hTb
      | inr gq =>
          rcases isQB_queryBind_game_inr gq k hQB with ⟨hPos, hK⟩
          obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 :=
            ⟨fuel - 1, (Nat.sub_add_cancel (Nat.lt_of_lt_of_le hPos hFuel)).symm⟩
          rcases hInv with ⟨t, hSt, hRU, hPF⟩
          have hLeB : mOn ≤ b.q_total :=
            Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hSum)
          have hH1 := evalDistEq_shcrHandle1Spec P tb? sIdx b hLeB (st.toVM t) hSt hst hEq hTb gq k
          dsimp only [toPure, ShcrPureState.toVM] at hH1
          rw [runShcrStage1Loop, stepUntil_queryBind_inr]
          simp only [simulateQ_bind, bind_assoc]
          refine (EvalDistEq.bind_left hH1 _).trans ?_
          simp only [map_eq_bind_pure_comp, simulateQ_bind, bind_assoc, pure_bind, Function.comp_def]
          refine OracleComp.EvalDistEq.bind_congr_of_support _ fun optPd hMemPd => ?_
          cases optPd with
          | some pd =>
              rcases tryPauseKeyIndQueryPrim_mem_support P sIdx gq k hst hMemPd with ⟨hPdHst, hPdCont⟩
              have hMemMap : Sum.inr (pd.bundle.pqspkB,
                  { st with chosenPk := pd.bundle.pqspkB, paused? := some (pd.sid, pd.bundle, pauseUserIdx gq, pd.uEntry) }) ∈
                  support (simulateQ (primBaseImpl P) (shcrHandle1Spec primQueryOp tb? sIdx b st gq)) := by
                rw [OracleComp.support_eq_of_evalDistEq hH1, mem_support_map_iff']
                refine ⟨Sum.inr (pd.sid, pd.bundle, pauseUserIdx gq, pd.uEntry), ?_, rfl⟩
                simp only [simulateQ_bind, mem_support_bind_iff]
                exact ⟨some pd, hMemPd, by simp⟩
              have hMemL := mem_support_of_simulateQ (primBaseImpl P) _ hMemMap
              rcases shcrHandle1Spec_support_inv tb? sIdx b ⟨t, hSt, hRU, hPF⟩ hNone gq hMemL with
                ⟨_, hInvP, _, _⟩
              have hTbS : st.hst.targetBIdx? = tb? := by rw [hEq, stripProvHst_targetBIdx?, hTb]
              have hSum1 : mOn + mOff + 1 ≤ b.q_total :=
                Nat.le_trans (Nat.add_le_add_left hPos _) hSum
              have hRemLe : rem - 1 ≤ b.q_total - (mOn + mOff + 1) :=
                Nat.le_sub_of_add_le (by
                  rw [Nat.add_comm (rem - 1), Nat.add_assoc, Nat.add_comm 1, Nat.sub_add_cancel hPos]
                  exact hSum)
              refine hCont _ _ ⟨rfl, rfl, rfl, rfl, rfl, hPk, hSk, hTbS, mOn, mOff, hInvP, hSum1,
                fun resp => (hK resp).mono hRemLe, pauseUserIdx gq, rfl, ?_, ?_, hPdCont⟩
              · rw [hPdHst]; exact hEq
              · rw [hPdHst]; exact hTb
          | none =>
              simp only [simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind]
              refine OracleComp.EvalDistEq.bind_congr_of_support _ fun ⟨resp, hst'⟩ hMemStep => ?_
              have hMemMap : Sum.inl (resp, { st with hst := stripProvHst hst' }) ∈
                  support (simulateQ (primBaseImpl P) (shcrHandle1Spec primQueryOp tb? sIdx b st gq)) := by
                rw [OracleComp.support_eq_of_evalDistEq hH1, mem_support_map_iff']
                refine ⟨Sum.inl (resp, hst'), ?_, rfl⟩
                simp only [simulateQ_bind, mem_support_bind_iff]
                refine ⟨none, hMemPd, ?_⟩
                simp only [simulateQ_map, mem_support_map_iff']
                exact ⟨(resp, hst'), hMemStep, rfl⟩
              have hMemL := mem_support_of_simulateQ (primBaseImpl P) _ hMemMap
              rcases shcrHandle1Spec_support_inv tb? sIdx b ⟨t, hSt, hRU, hPF⟩ hNone gq hMemL with
                ⟨hInv', hNone', hCh', hPk', hSk', hTb'⟩
              have hTbR : hst'.targetBIdx? = tb? := by
                have : (stripProvHst hst').targetBIdx? = st.hst.targetBIdx? := hTb'
                rw [stripProvHst_targetBIdx?, hEq, stripProvHst_targetBIdx?, hTb] at this
                exact this
              have hFuel' : rem - 1 ≤ f := by simpa only [Nat.add_sub_cancel] using Nat.sub_le_sub_right hFuel 1
              exact ih resp (hK resp) (fuel := f) (isRoStep_le gq hSum hPos) hFuel' hInv' hNone' (hCh'.trans hCh)
                (hPk'.trans hPk) (hSk'.trans hSk) rfl hTbR

theorem evalDistEq_kemShCrExp_runShcr (P : Primitives) (tb? : Option Nat) (sIdx : Nat)
    (S : Setup) (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b) :
    EvalDistEq
      (do
        let (pk, sk) ← sampleKemKeyGen P
        let (pk', pst) ← simulateQ (primBaseImpl P) (runShcrStage1 primQueryOp tb? sIdx b A.1.run (pk, sk))
        let r ← sampleCoins32
        let some (ss, ct) := P.kemEncaps pk' r | return false
        let ct' ← simulateQ (primBaseImpl P) (runShcrStage2 primQueryOp tb? sIdx b pst (ss, ct))
        return (decide (P.kemDecaps sk ct' = some ss) && decide (ct' ≠ ct ∨ pk' ≠ pk) &&
                decide (ct'.length = kyberCtLen ∧ pk'.length = kyberPkLen)))
      (kemShCrExp P (shcrReductionKeyInd1KeyActiveAt tb? sIdx S b A)) := by
  unfold kemShCrExp shcrReductionKeyInd1KeyActiveAt choosePkKeyInd1KeyActivePrimAt
  dsimp only
  refine EvalDistEq.bind_right _ fun ⟨pk, sk⟩ => ?_
  let contL : Bytes × (ShcrPureState S × ShcrPausedAdv S) → ProbComp Bool := fun res => do
    let r ← sampleCoins32
    let some (ss, ct) := P.kemEncaps res.1 r | return false
    let ct' ← simulateQ (primBaseImpl P) (runShcrStage2 primQueryOp tb? sIdx b res.2 (ss, ct))
    return (decide (P.kemDecaps sk ct' = some ss) && decide (ct' ≠ ct ∨ res.1 ≠ pk) &&
            decide (ct'.length = kyberCtLen ∧ res.1.length = kyberPkLen))
  let contR : Bytes × ShCrFinishState S → ProbComp Bool := fun res => do
    let r ← sampleCoins32
    let some (ss, ct) := P.kemEncaps res.1 r | return false
    let ct' ← simulateQ (primBaseImpl P) (findCollisionKeyInd1KeyActivePrim S b res.2 ss ct)
    return (decide (P.kemDecaps sk ct' = some ss) && decide (ct' ≠ ct ∨ res.1 ≠ pk) &&
            decide (ct'.length = kyberCtLen ∧ res.1.length = kyberPkLen))
  have hCont : ∀ lhs rhs, ShcrStage1Rel S tb? b pk sk lhs rhs → EvalDistEq (contL lhs) (contR rhs) := by
    intro lhs rhs hRel
    have hEq1 : lhs.1 = rhs.1 := hRel.1
    refine EvalDistEq.bind_right _ fun r => ?_
    rw [hEq1]
    cases hEnc : P.kemEncaps rhs.1 r with
    | none => exact EvalDistEq.refl _
    | some p =>
        rcases p with ⟨ss, ct⟩
        exact EvalDistEq.bind_left (evalDistEq_runShcrStage2_of_rel P tb? sIdx b pk sk ss ct hRel) _
  simp only [runShcrStage1, simulateQ_bind, bind_assoc]
  have hInit := evalDistEq_shcrInitSpec S P tb? pk sk
  refine (EvalDistEq.bind_left hInit _).trans ?_
  simp only [map_eq_bind_pure_comp, simulateQ_bind, simulateQ_pure, simulateQ_primBaseImpl_embedUnif,
    bind_assoc, pure_bind, Function.comp_def]
  refine EvalDistEq.bind_right ($ᵗ Bool : ProbComp Bool) fun secb => ?_
  have hSt0 : ShcrPureInv S 0 0 (shcrInitPureState tb? pk sk secb) := by
    have hInv0 := ShcrEntryEval.shcrInitVMState_inv (S := S) (maxB := max (2 ^ 17) (max pk.length sk.length))
      tb? pk sk secb (Nat.le_max_left _ _)
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
    exact ⟨.empty, ShcrPartnerRoHelpers.ShcrVMInv.toStruct hInv0,
      fun _ h => (by cases h), fun _ h => (by cases h)⟩
  exact evalDistEq_runShcrStage1Loop_bind P tb? sIdx b pk sk contL contR hCont A.1.run
    A.2.2.2.2.1 (Nat.le_of_eq (Nat.zero_add _)) (Nat.le_refl _) hSt0 rfl rfl rfl rfl rfl rfl

/-- Exact advantage equivalence between the FunVM two-stage SH-CR adversary and the shallow
fixed-parameter SH-CR reduction `shcrReductionKeyInd1KeyActiveAt`. -/
theorem kemShCr_shcrFunVMAdv_eq (P : Primitives) (tb? : Option Nat) (sIdx : Nat)
    (S : Setup) (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b) :
    KemShCr P (shcrFunVMAdv tb? sIdx S b A) =
      KemShCr P (shcrReductionKeyInd1KeyActiveAt tb? sIdx S b A) := by
  have hExp : EvalDistEq (kemShCrExp P (shcrFunVMAdv tb? sIdx S b A))
      (kemShCrExp P (shcrReductionKeyInd1KeyActiveAt tb? sIdx S b A)) := by
    refine (evalDistEq_of_eq ?_).trans (evalDistEq_kemShCrExp_runShcr P tb? sIdx S b A)
    unfold kemShCrExp shcrFunVMAdv
    dsimp only
    congr 1; funext ⟨pk, sk⟩
    conv_rhs => rw [← map_val_attachSupport (runShcrStage1 primQueryOp tb? sIdx b A.1.run (pk, sk))]
    rw [simulateQ_map, simulateQ_map]
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    rfl
  unfold KemShCr
  rw [EvalDistEq.evalDist_eq hExp]

/-! ## 3. Primitive Query Budget (`shcrFunVMAdv_bounded`) -/

private abbrev IsPrimQ (q : PrimBaseSpec.Domain) : Prop := isPrimQuery₀ q = true

private theorem qb_pure {α : Type} (x : α) (n : Nat) :
    OracleComp.IsQueryBoundP (pure x : OracleComp PrimBaseSpec α) IsPrimQ n :=
  OracleComp.isQueryBoundP_pure (p := IsPrimQ) x n

private theorem qb_map_iff {α β : Type} (f : α → β) (oa : OracleComp PrimBaseSpec α) (n : Nat) :
    OracleComp.IsQueryBoundP (f <$> oa) IsPrimQ n ↔ OracleComp.IsQueryBoundP oa IsPrimQ n :=
  OracleComp.isQueryBoundP_map_iff (p := IsPrimQ) oa f n

private theorem qb_bind0 {α β : Type} {mx : OracleComp PrimBaseSpec α}
    {my : α → OracleComp PrimBaseSpec β} {n : Nat}
    (hx : mx.IsQueryBoundP IsPrimQ 0) (hy : ∀ a ∈ support mx, (my a).IsQueryBoundP IsPrimQ n) :
    (mx >>= my).IsQueryBoundP IsPrimQ n :=
  (OracleComp.isQueryBoundP_bind hx hy).mono (Nat.le_of_eq (Nat.zero_add n))

private theorem qb_unif (n : Nat) :
    (liftM (PrimBaseSpec.query (.inl n)) : OracleComp PrimBaseSpec (Fin (n + 1))).IsQueryBoundP IsPrimQ 0 := by
  rw [OracleComp.isQueryBoundP_query_iff]; intro h; simp [IsPrimQ, isPrimQuery₀] at h

private theorem qb_sampleBytes : ∀ n : Nat,
    OracleComp.IsQueryBoundP (sampleBytes (W := primSpec) n) IsPrimQ 0
  | 0 => qb_pure _ 0
  | k + 1 => qb_bind0 (qb_unif 255) fun _ _ => qb_bind0 (qb_sampleBytes k) fun _ _ => qb_pure _ 0

private theorem qb_sampleBoolVM :
    OracleComp.IsQueryBoundP (sampleBoolVM (W := primSpec)) IsPrimQ 0 :=
  (qb_map_iff _ _ 0).mpr (qb_sampleBytes 1)

private theorem qb_sampleDRKey96VM :
    OracleComp.IsQueryBoundP (sampleDRKey96VM (W := primSpec)) IsPrimQ 0 :=
  qb_bind0 (qb_sampleBytes 32) fun _ _ =>
    qb_bind0 (qb_sampleBytes 32) fun _ _ =>
      qb_bind0 (qb_sampleBytes 32) fun _ _ => qb_pure _ 0

private theorem qb_prim (q : PrimQuery) :
    OracleComp.IsQueryBoundP (primQueryOp q) IsPrimQ 1 := by
  show (liftM (PrimBaseSpec.query (.inr q)) : OracleComp PrimBaseSpec _).IsQueryBoundP IsPrimQ 1
  rw [OracleComp.isQueryBoundP_query_iff]; intro _; exact Nat.zero_lt_one

private theorem qb_evalRo (roCache : List (Bytes × DRKey)) (k : Bytes) :
    OracleComp.IsQueryBoundP (evalRoSpec (W := primSpec) roCache k) IsPrimQ 0 := by
  unfold evalRoSpec
  cases roCache.find? fun p => p.1 == k with
  | some _ => exact qb_pure _ 0
  | none => exact qb_bind0 qb_sampleDRKey96VM fun _ _ => qb_pure _ 0

private theorem qb_pow8Eq (a b : Bytes) :
    OracleComp.IsQueryBoundP (pow8EqSpec primQueryOp a b) IsPrimQ 2 :=
  OracleComp.isQueryBoundP_bind (n := 1) (m := 1) (qb_prim _) fun _ _ =>
    OracleComp.isQueryBoundP_bind (n := 1) (m := 0) (qb_prim _) fun _ _ => qb_pure _ 0

private theorem qb_sampleKemKeyGen :
    OracleComp.IsQueryBoundP (sampleKemKeyGenSpec primQueryOp) IsPrimQ 1 :=
  qb_bind0 (qb_sampleBytes 64) fun _ _ => qb_prim _

private theorem qb_checkBundleSigs (a b c d e : Bytes) :
    OracleComp.IsQueryBoundP (checkBundleSigsSpec primQueryOp a b c d e) IsPrimQ 2 :=
  OracleComp.isQueryBoundP_bind (n := 1) (m := 1) (qb_prim _) fun _ _ =>
    OracleComp.isQueryBoundP_bind (n := 1) (m := 0) (qb_prim _) fun _ _ => qb_pure _ 0

private theorem qb_findHonestPrin (ikB : Bytes) :
    ∀ ps : List (Nat × PrincipalEntry),
      OracleComp.IsQueryBoundP (findHonestPrinSpec primQueryOp ps ikB) IsPrimQ (2 * ps.length)
  | [] => qb_pure _ 0
  | p :: rest =>
      (OracleComp.isQueryBoundP_bind (m := 2 * rest.length) (qb_pow8Eq ikB p.2.ikAPk) fun eq _ => by
        cases eq <;> [exact qb_findHonestPrin ikB rest; exact qb_pure _ _]).mono
        (Nat.le_of_eq (by rw [List.length_cons, Nat.mul_succ, Nat.add_comm]))

private theorem qb_anyPow8 {α : Type} (keyOf : α → Bytes) (pk : Bytes) :
    ∀ xs : List α, OracleComp.IsQueryBoundP (anyPow8Spec primQueryOp keyOf xs pk) IsPrimQ (2 * xs.length)
  | [] => qb_pure _ 0
  | x :: rest =>
      (OracleComp.isQueryBoundP_bind (m := 2 * rest.length) (qb_pow8Eq (keyOf x) pk) fun eq _ => by
        cases eq <;> [exact qb_anyPow8 keyOf pk rest; exact qb_pure _ _]).mono
        (Nat.le_of_eq (by rw [List.length_cons, Nat.mul_succ, Nat.add_comm]))

private theorem qb_isAdvReg (advKeys : List (Bytes × Bytes)) (pk : Bytes) :
    OracleComp.IsQueryBoundP (isAdvRegSpec primQueryOp advKeys pk) IsPrimQ 1 :=
  OracleComp.isQueryBoundP_bind (n := 1) (m := 0) (qb_prim _) fun _ _ => qb_pure _ 0

private theorem qb_koskBundleOk (ps : List (Nat × PrincipalEntry))
    (spks : List ((Nat × Nat) × SpkBundleEntry)) (opks : List ((Nat × Nat × Nat) × OpkEntry))
    (advKeys : List (Bytes × Bytes)) (bundle : PreKeyBundleInput) :
    OracleComp.IsQueryBoundP (koskBundleOkSpec primQueryOp ps spks opks advKeys bundle) IsPrimQ
      (2 * ps.length + 2 * spks.length + 2 * opks.length + 3) := by
  have hOpk : ∀ spkOk : Bool,
      OracleComp.IsQueryBoundP
        (if (!spkOk) = true then pure false
         else match bundle.opkB? with
          | none => pure true
          | some (_, opkPk) => do
              let opkG ← ShcrKoskHelpers.isGameOpkSpec primQueryOp opks opkPk
              if opkG = true then pure true else isAdvRegSpec primQueryOp advKeys opkPk)
        IsPrimQ (2 * opks.length + 1) := fun spkOk => by
    cases spkOk with
    | false => exact qb_pure _ _
    | true =>
        cases bundle.opkB? with
        | none => exact qb_pure _ _
        | some p =>
            refine OracleComp.isQueryBoundP_bind (n := 2 * opks.length) (m := 1)
              (qb_anyPow8 _ p.2 opks) fun opkG _ => ?_
            cases opkG <;> [exact qb_isAdvReg advKeys p.2; exact qb_pure _ 1]
  have hSpk : ∀ idOk : Bool,
      OracleComp.IsQueryBoundP
        (if (!idOk) = true then pure false
         else do
           let spkG ← ShcrKoskHelpers.isGameSpkSpec primQueryOp spks bundle.spkB
           let spkOk ← if spkG = true then pure true else isAdvRegSpec primQueryOp advKeys bundle.spkB
           if (!spkOk) = true then pure false
           else match bundle.opkB? with
            | none => pure true
            | some (_, opkPk) => do
                let opkG ← ShcrKoskHelpers.isGameOpkSpec primQueryOp opks opkPk
                if opkG = true then pure true else isAdvRegSpec primQueryOp advKeys opkPk)
        IsPrimQ (2 * spks.length + 2 * opks.length + 2) := fun idOk => by
    cases idOk with
    | false => exact qb_pure _ _
    | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        refine (OracleComp.isQueryBoundP_bind (m := 1 + (2 * opks.length + 1))
          (qb_anyPow8 _ bundle.spkB spks) fun spkG _ => ?_).mono
          (Nat.le_of_eq (by rw [show (2 : Nat) = 1 + 1 from rfl]; simp only [Nat.add_assoc]; ac_rfl))
        cases spkG with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact OracleComp.isQueryBoundP_bind (n := 1) (m := 2 * opks.length + 1)
              (qb_isAdvReg advKeys bundle.spkB) fun spkOk _ => hOpk spkOk
        | true =>
            simp only [↓reduceIte, pure_bind]
            exact (hOpk true).mono (Nat.le_add_left _ 1)
  unfold koskBundleOkSpec
  refine (OracleComp.isQueryBoundP_bind (m := 1 + (2 * spks.length + 2 * opks.length + 2))
    (qb_findHonestPrin bundle.ikB ps) fun p? _ => ?_).mono
    (Nat.le_of_eq (by rw [show (3 : Nat) = 1 + 2 from rfl]; simp only [Nat.add_assoc]; ac_rfl))
  cases p? with
  | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      exact OracleComp.isQueryBoundP_bind (n := 1) (m := 2 * spks.length + 2 * opks.length + 2)
        (qb_isAdvReg advKeys bundle.ikB) fun idOk _ => hSpk idOk
  | some _ =>
      simp only [Option.isSome_some, ↓reduceIte, pure_bind]
      exact (hSpk true).mono (Nat.le_add_left _ 1)

private theorem qb_sessionPartner (a b : ShcrPartnerRoHelpers.PartnerFields) :
    OracleComp.IsQueryBoundP (sessionPartnerSpec primQueryOp a b) IsPrimQ 8 := by
  unfold sessionPartnerSpec
  repeat (split; · exact qb_pure _ _)
  refine OracleComp.isQueryBoundP_bind (n := 2) (m := 6) (qb_pow8Eq _ _) fun b1 _ => ?_
  cases b1 with
  | false => exact qb_pure _ 6
  | true =>
      refine OracleComp.isQueryBoundP_bind (n := 2) (m := 4) (qb_pow8Eq _ _) fun b2 _ => ?_
      cases b2 with
      | false => exact qb_pure _ 4
      | true =>
          refine OracleComp.isQueryBoundP_bind (n := 2) (m := 2) (qb_pow8Eq _ _) fun b3 _ => ?_
          cases b3 with
          | false => exact qb_pure _ 2
          | true => cases a.opkB? <;> cases b.opkB? <;> first | exact qb_pure _ 2 | exact qb_pow8Eq _ _

private theorem qb_findPartner {α : Type}
    (pfOf : α → ShcrPartnerRoHelpers.PartnerFields) (target : ShcrPartnerRoHelpers.PartnerFields) :
    ∀ xs : List α, OracleComp.IsQueryBoundP (findPartnerSpec primQueryOp pfOf xs target) IsPrimQ (8 * xs.length)
  | [] => qb_pure _ 0
  | x :: rest =>
      (OracleComp.isQueryBoundP_bind (m := 8 * rest.length) (qb_sessionPartner (pfOf x) target) fun eq _ => by
        cases eq <;> [exact qb_findPartner pfOf target rest; exact qb_pure _ _]).mono
        (Nat.le_of_eq (by rw [List.length_cons, Nat.mul_succ, Nat.add_comm]))

theorem extractCollidingSpec_isQueryBoundP (rem : Nat) (pk sk chosenPk ss ct : Bytes)
    (cands : List Bytes) :
    OracleComp.IsQueryBoundP (extractCollidingSpec primQueryOp rem pk sk chosenPk ss ct cands)
      (fun q => isPrimQuery₀ q = true) rem := by
  induction rem generalizing cands with
  | zero => exact qb_pure _ 0
  | succ r ih =>
      cases cands with
      | nil => exact qb_pure _ (r + 1)
      | cons c rest =>
          simp only [extractCollidingSpec]
          refine (OracleComp.isQueryBoundP_bind (m := r) (qb_prim _) fun dec _ => ?_).mono
            (Nat.le_of_eq (Nat.add_comm 1 r))
          split_ifs
          · exact qb_pure _ r
          · exact ih rest

private theorem qb_finishInitiate {S : Setup} {mOn mOff : Nat}
    {vs : ShcrVMState S} (hSt : ShcrVMStructInv S mOn mOff vs)
    (sid : SessionId S) (bundle : PreKeyBundleInput) (uEntry : PrincipalEntry)
    (ekASk ss kemCt : Bytes) :
    OracleComp.IsQueryBoundP (finishInitiateSpec primQueryOp vs sid bundle uEntry ekASk ss kemCt)
      IsPrimQ (2 * S.N_dh + 8 * S.N_sess_tot + 5) := by
  have hTail : ∀ (ekAPk dh1 dh2 dh3 : Bytes) (dh4? : Option Bytes),
      OracleComp.IsQueryBoundP
        (do
          let secrets := _root_.SignalPqxdh.buildSecrets dh1 dh2 dh3 dh4? ss
          let (drKeyReal, roCache') ← evalRoSpec (W := primSpec) vs.hst.base.roCache secrets
          let hdr : HandshakeHdr := {
            ikAPk := uEntry.ikAPk, ekAPk := ekAPk, spkId := bundle.spkId,
            opkId? := bundle.opkB?.map Prod.fst, pqspkId := bundle.pqspkId, kemCt := kemCt }
          let peerPrin? ← findHonestPrinSpec primQueryOp vs.hst.base.principals bundle.ikB
          let honestPeer := peerPrin?.bind fun (k, e) => if !e.corrupted then some k else none
          let sess0 : _root_.SignalPqxdh.KeyIndInitiatorEntry S := {
            sid := sid, honestPeer := honestPeer, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB,
            peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB,
            spkHonest := false, opkHonest := false, pqspkHonest := false, ekASk := ekASk,
            fresh := honestPeer.isSome, drKeyReal := drKeyReal, drKeyRand := drKeyReal,
            hdr := hdr, tested := false }
          let found ← findPartnerSpec primQueryOp ShcrPartnerRoHelpers.PartnerFields.ofResp vs.hst.base.respSessions (.ofInit sess0)
          let drKeyRand ← match found with | some r => pure r.drKeyRand | none => sampleDRKey96VM (W := primSpec)
          let base' : _root_.SignalPqxdh.KeyIndState S := { vs.hst.base with
            sessions := { sess0 with drKeyRand := drKeyRand } :: vs.hst.base.sessions
            roCache := roCache' }
          let resp : KeyIndResponse := match peerPrin? with
            | some _ => .hdrResp hdr | none => .initUnfreshResp drKeyReal hdr
          pure (_root_.SignalPqxdh.Security.RoKem.applyShCrFinish sid bundle.pqspkB ss kemCt vs.hst (resp, some base')))
        IsPrimQ (2 * S.N_dh + 8 * S.N_sess_tot) := fun ekAPk dh1 dh2 dh3 dh4? => by
    refine qb_bind0 (qb_evalRo _ _) fun _ _ =>
      OracleComp.isQueryBoundP_bind ((qb_findHonestPrin _ _).mono (Nat.mul_le_mul_left 2 hSt.prin_len_le_N_dh))
        fun _ _ =>
      (OracleComp.isQueryBoundP_bind ((qb_findPartner _ _ _).mono (Nat.mul_le_mul_left 8 hSt.resp_len_le_N_sess_tot))
        fun found _ => ?_).mono (Nat.le_of_eq (Nat.add_zero _))
    cases found with
    | some _ => simp only [pure_bind]; exact qb_pure _ 0
    | none => exact qb_bind0 qb_sampleDRKey96VM fun _ _ => qb_pure _ 0
  unfold finishInitiateSpec
  refine (OracleComp.isQueryBoundP_bind (m := 1 + (1 + (1 + (1 + (2 * S.N_dh + 8 * S.N_sess_tot))))) (qb_prim _) fun ekAPk _ =>
    OracleComp.isQueryBoundP_bind (qb_prim _) fun dh1 _ =>
    OracleComp.isQueryBoundP_bind (qb_prim _) fun dh2 _ =>
    OracleComp.isQueryBoundP_bind (qb_prim _) fun dh3 _ => ?_).mono
      (Nat.le_of_eq (by rw [show (5 : Nat) = 1 + (1 + (1 + (1 + 1))) from rfl]; simp only [Nat.add_assoc]; ac_rfl))
  cases hOpk : bundle.opkB? with
  | none =>
      have ht := hTail ekAPk dh1 dh2 dh3 none
      simp only [hOpk] at ht
      simp only [pure_bind]
      exact ht.mono (Nat.le_add_left _ 1)
  | some p =>
      dsimp only
      refine OracleComp.isQueryBoundP_bind (n := 1) (m := 2 * S.N_dh + 8 * S.N_sess_tot)
        ((qb_map_iff _ _ 1).mpr (qb_prim _)) fun dh4? _ => ?_
      have ht := hTail ekAPk dh1 dh2 dh3 dh4?
      simp only [hOpk] at ht; exact ht

private theorem qb_handleInitiate {S : Setup} {mOn mOff : Nat}
    {vs : ShcrVMState S} (hSt : ShcrVMStructInv S mOn mOff vs)
    (sIdxEff : Nat) (isOpk canPause : Bool) (sid : SessionId S) (u : Fin S.N_id)
    (bundle : PreKeyBundleInput) :
    OracleComp.IsQueryBoundP (handleInitiateSpec primQueryOp sIdxEff vs isOpk canPause sid u bundle)
      IsPrimQ (10 * S.N_dh + 8 * S.N_sess_tot + 11) := by
  unfold handleInitiateSpec
  by_cases h1 : (if isOpk then bundle.opkB?.isSome else !bundle.opkB?.isSome) = true
  · simp only [h1, ↓reduceIte]
    by_cases h2 : (vs.hst.base.sessions.find? fun s => s.sid == sid).isSome = true
    · simp only [h2, ↓reduceIte]; exact qb_pure _ _
    · simp only [h2]
      cases vs.hst.base.principals.find? fun p => p.1 == u.val with
      | none => exact qb_pure _ _
      | some ue =>
          rcases ue with ⟨uIdx, uEntry⟩
          have hKLe : 2 * vs.hst.base.principals.length + 2 * vs.hst.base.spkBundles.length +
              2 * vs.hst.base.opkEntries.length + 3 ≤ 6 * S.N_dh + 3 := by
            have h6 : 2 * S.N_dh + 2 * S.N_dh + 2 * S.N_dh = 6 * S.N_dh := by
              rw [← Nat.add_mul, ← Nat.add_mul]
            rw [← h6]
            exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
              (Nat.mul_le_mul_left 2 hSt.prin_len_le_N_dh)
              (Nat.mul_le_mul_left 2 hSt.spk_len_le_N_dh))
              (Nat.mul_le_mul_left 2 hSt.opk_len_le_N_dh)) 3
          refine (OracleComp.isQueryBoundP_bind (m := 4 * S.N_dh + 8 * S.N_sess_tot + 8)
            ((qb_koskBundleOk _ _ _ _ _).mono hKLe) fun koskOk _ => ?_).mono
            (Nat.le_of_eq (by
              rw [show 10 * S.N_dh = 6 * S.N_dh + 4 * S.N_dh from Nat.add_mul 6 4 S.N_dh,
                show (11 : Nat) = 3 + 8 from rfl]
              ac_rfl))
          cases koskOk with
          | false => exact qb_pure _ _
          | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              refine (OracleComp.isQueryBoundP_bind (m := 2 + (1 + (2 * S.N_dh + 8 * S.N_sess_tot + 5)))
                ((qb_findHonestPrin _ _).mono (Nat.mul_le_mul_left 2 hSt.prin_len_le_N_dh)) fun _ _ =>
                OracleComp.isQueryBoundP_bind (qb_checkBundleSigs _ _ _ _ _) fun sigOk _ => ?_).mono
                (Nat.le_of_eq (by
                  rw [show 4 * S.N_dh = 2 * S.N_dh + 2 * S.N_dh from Nat.add_mul 2 2 S.N_dh,
                    show (8 : Nat) = 2 + (1 + 5) from rfl]
                  ac_rfl))
              cases sigOk with
              | false => exact qb_pure _ _
              | true =>
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  split_ifs
                  · exact qb_pure _ _
                  · refine qb_bind0 (qb_sampleBytes 32) fun ekASk _ =>
                      qb_bind0 (qb_sampleBytes 32) fun _ _ =>
                      OracleComp.isQueryBoundP_bind (qb_prim _) fun kemOut _ => ?_
                    cases kemOut with
                    | none => exact qb_pure _ _
                    | some p => exact (qb_map_iff _ _ _).mpr (qb_finishInitiate hSt sid bundle uEntry ekASk p.1 p.2)
  · simp only [h1]; exact qb_pure _ _

private theorem qb_acceptFinish {S : Setup} {mOn mOff : Nat}
    {vs : ShcrVMState S} (hSt : ShcrVMStructInv S mOn mOff vs)
    (isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat)
    (sid : SessionId S) (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (oEntry? : Option OpkEntry) (hdr : HandshakeHdr) :
    OracleComp.IsQueryBoundP
      (acceptFinishSpec primQueryOp vs isOpk k j thirdVal sid kEntry bEntry oEntry? hdr)
      IsPrimQ (10 * S.N_dh + 6) := by
  unfold acceptFinishSpec
  refine (OracleComp.isQueryBoundP_bind (m := 1 + (1 + (1 + (1 + (1 + (2 * S.N_dh + 8 * S.N_dh))))))
    (qb_prim _) fun canon _ => ?_).mono
    (Nat.le_of_eq (by
      rw [show 10 * S.N_dh = 2 * S.N_dh + 8 * S.N_dh from Nat.add_mul 2 8 S.N_dh,
        show (6 : Nat) = 1 + (1 + (1 + (1 + (1 + 1)))) from rfl]
      ac_rfl))
  cases canon with
  | false => exact qb_pure _ _
  | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine OracleComp.isQueryBoundP_bind (qb_prim _) fun dh1 _ => ?_
      by_cases h1 : (dh1 == List.replicate 32 0) = true
      · simp only [h1, ↓reduceIte]; exact qb_pure _ _
      · simp only [h1]
        refine OracleComp.isQueryBoundP_bind (qb_prim _) fun dh2 _ => ?_
        by_cases h2 : (dh2 == List.replicate 32 0) = true
        · simp only [h2, ↓reduceIte]; exact qb_pure _ _
        · simp only [h2]
          refine OracleComp.isQueryBoundP_bind (qb_prim _) fun dh3 _ => ?_
          by_cases h3 : (dh3 == List.replicate 32 0) = true
          · simp only [h3, ↓reduceIte]; exact qb_pure _ _
          · simp only [h3]
            refine OracleComp.isQueryBoundP_bind (n := 1) (m := 1 + (2 * S.N_dh + 8 * S.N_dh))
              (by cases isOpk with
                | true =>
                    simp only [↓reduceIte]
                    exact OracleComp.isQueryBoundP_bind (n := 1) (m := 0) (qb_prim _) fun _ _ => qb_pure _ 0
                | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact qb_pure _ 1)
              fun p4 _ => ?_
            by_cases h4 : (!p4.1) = true
            · simp only [h4, ↓reduceIte]; exact qb_pure _ _
            · simp only [h4]
              refine OracleComp.isQueryBoundP_bind (qb_prim _) fun dec _ => ?_
              cases dec with
              | none => exact qb_pure _ _
              | some _ =>
                  refine qb_bind0 (qb_evalRo _ _) fun _ _ =>
                    OracleComp.isQueryBoundP_bind ((qb_findHonestPrin _ _).mono (Nat.mul_le_mul_left 2 hSt.prin_len_le_N_dh))
                      fun _ _ =>
                    (OracleComp.isQueryBoundP_bind ((qb_findPartner _ _ _).mono (Nat.mul_le_mul_left 8 hSt.sess_len_le_N_dh))
                      fun found _ => ?_).mono (Nat.le_of_eq (Nat.add_zero _))
                  exact qb_bind0 (by cases found with | some s => exact qb_pure s.drKeyRand 0 | none => exact qb_sampleDRKey96VM)
                    fun _ _ => qb_pure _ 0

private theorem qb_handleAccept {S : Setup} {mOn mOff : Nat}
    {vs : ShcrVMState S} (hSt : ShcrVMStructInv S mOn mOff vs)
    (isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat)
    (sid : SessionId S) (hdr : HandshakeHdr) :
    OracleComp.IsQueryBoundP (handleAcceptSpec primQueryOp vs isOpk k j thirdVal sid hdr)
      IsPrimQ (12 * S.N_dh + 7) := by
  unfold handleAcceptSpec
  by_cases h1 : (!ShcrHandleAcceptEval.acceptHdrOk isOpk j.val thirdVal hdr) = true
  · simp only [h1]; exact qb_pure _ _
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : ((if isOpk then vs.hst.base.usedRecvOPK else vs.hst.base.usedRecvNoOPK).contains
        (k.val, j.val, thirdVal)) = true
    · simp only [h2, ↓reduceIte]; exact qb_pure _ _
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      have hKosk : OracleComp.IsQueryBoundP (acceptKoskSenderSpec primQueryOp vs hdr.ikAPk)
          IsPrimQ (2 * S.N_dh + 1) := by
        unfold acceptKoskSenderSpec
        refine OracleComp.isQueryBoundP_bind ((qb_findHonestPrin _ _).mono (Nat.mul_le_mul_left 2 hSt.prin_len_le_N_dh))
          fun p? _ => ?_
        cases p? <;> [exact qb_isAdvReg _ _; exact qb_pure _ 1]
      refine (OracleComp.isQueryBoundP_bind (m := 10 * S.N_dh + 6) hKosk fun ok _ => ?_).mono
        (Nat.le_of_eq (by
          rw [show 12 * S.N_dh = 2 * S.N_dh + 10 * S.N_dh from Nat.add_mul 2 10 S.N_dh,
            show (7 : Nat) = 1 + 6 from rfl]
          ac_rfl))
      cases ok with
      | false => exact qb_pure _ _
      | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases vs.hst.base.principals.find? fun p => p.1 == k.val with
          | none => exact qb_pure _ _
          | some pkE =>
              cases vs.hst.base.spkBundles.find? fun p => p.1 == (k.val, j.val) with
              | none => exact qb_pure _ _
              | some pbE =>
                  cases ShcrHandleAcceptEval.acceptOpkLookup vs isOpk k.val j.val thirdVal with
                  | none => exact qb_pure _ _
                  | some oEntry? =>
                      split_ifs; · exact qb_pure _ _
                      exact qb_acceptFinish hSt isOpk k j thirdVal sid pkE.2 pbE.2 oEntry? hdr

private theorem qb_dispatch {S : Setup} {mOn mOff : Nat}
    (tb? : Option Nat) (sIdx : Nat) (b : QueryBudget)
    {vs : ShcrVMState S} (hSt : ShcrVMStructInv S mOn mOff vs)
    (gq : KeyIndQuery S) (canPause : Bool) :
    OracleComp.IsQueryBoundP (dispatchSpec primQueryOp tb? sIdx b vs gq canPause)
      IsPrimQ (12 * S.N_dh + 8 * S.N_sess_tot + 11) := by
  have hC : ∀ n, n ≤ 11 → n ≤ 12 * S.N_dh + 8 * S.N_sess_tot + 11 := fun n hn =>
    Nat.le_trans hn (Nat.le_add_left 11 _)
  have hInitLe : 10 * S.N_dh + 8 * S.N_sess_tot + 11 ≤ 12 * S.N_dh + 8 * S.N_sess_tot + 11 :=
    Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by decide)) _) _
  have hAccLe : 12 * S.N_dh + 7 ≤ 12 * S.N_dh + 8 * S.N_sess_tot + 11 :=
    Nat.add_le_add (Nat.le_add_right _ _) (by decide)
  cases gq with
  | roQuery s => exact ((qb_map_iff _ _ 0).mpr (qb_evalRo _ _)).mono (Nat.zero_le _)
  | initPrin u =>
      refine ((qb_map_iff _ _ 1).mpr ?_).mono (hC 1 (by decide))
      unfold handleInitPrinSpec
      cases vs.hst.base.principals.find? fun e => e.1 == u.val with
      | some _ => exact qb_pure _ 1
      | none =>
          exact qb_bind0 (qb_sampleBytes 32) fun _ _ =>
            OracleComp.isQueryBoundP_bind (n := 1) (m := 0) (qb_prim _) fun _ _ => qb_pure _ 0
  | corruptIK u =>
      refine ((qb_map_iff _ _ 0).mpr ?_).mono (Nat.zero_le _)
      unfold handleCorruptIKSpec; cases vs.hst.base.principals.find? _ <;> exact qb_pure _ 0
  | genSPK u j =>
      refine ((qb_map_iff _ _ 4).mpr ?_).mono (hC 4 (by decide))
      unfold handleGenSPKSpec
      cases vs.hst.base.spkBundles.find? _ with
      | some _ => exact qb_pure _ 4
      | none =>
          cases vs.hst.base.principals.find? _ with
          | none => exact qb_pure _ 4
          | some _ =>
              exact qb_bind0 (qb_sampleBytes 32) fun _ _ =>
                OracleComp.isQueryBoundP_bind (n := 1) (m := 3) (qb_prim _) fun _ _ =>
                qb_bind0 (qb_sampleBytes 64) fun _ _ =>
                OracleComp.isQueryBoundP_bind (n := 1) (m := 2) (qb_prim _) fun _ _ =>
                OracleComp.isQueryBoundP_bind (n := 1) (m := 1)
                  (by split_ifs <;> [exact qb_pure _ 1; exact qb_sampleKemKeyGen]) fun _ _ =>
                qb_bind0 (qb_sampleBytes 64) fun _ _ =>
                OracleComp.isQueryBoundP_bind (n := 1) (m := 0) (qb_prim _) fun _ _ => qb_pure _ 0
  | genOPK u j o =>
      refine ((qb_map_iff _ _ 1).mpr ?_).mono (hC 1 (by decide))
      unfold handleGenOPKSpec
      cases vs.hst.base.opkEntries.find? _ with
      | some _ => exact qb_pure _ 1
      | none =>
          exact qb_bind0 (qb_sampleBytes 32) fun _ _ =>
            OracleComp.isQueryBoundP_bind (n := 1) (m := 0) (qb_prim _) fun _ _ => qb_pure _ 0
  | initiateOPK u i bundle => exact (qb_handleInitiate hSt _ true canPause _ u bundle).mono hInitLe
  | initiateNoOPK u i bundle => exact (qb_handleInitiate hSt _ false canPause _ u bundle).mono hInitLe
  | acceptOPK k j o hdr => exact ((qb_map_iff _ _ _).mpr (qb_handleAccept hSt true k j o.val _ hdr)).mono hAccLe
  | acceptNoOPK k j l hdr => exact ((qb_map_iff _ _ _).mpr (qb_handleAccept hSt false k j l.val _ hdr)).mono hAccLe
  | testSession sid =>
      refine ((qb_map_iff _ _ 0).mpr ?_).mono (Nat.zero_le _)
      unfold handleTestSessSpec
      cases vs.hst.base.sessions.find? fun s => s.sid == sid with
      | some _ => dsimp only; split_ifs <;> exact qb_pure _ 0
      | none =>
          dsimp only
          cases vs.hst.base.respSessions.find? fun r => r.sid == sid with
          | none => exact qb_pure _ 0
          | some _ => dsimp only; split_ifs <;> exact qb_pure _ 0
  | revealDhSecrets => exact qb_pure _ _
  | revealSessionKey sid =>
      refine ((qb_map_iff _ _ 0).mpr ?_).mono (Nat.zero_le _)
      unfold handleRevealSessSpec
      cases vs.hst.base.sessions.find? fun s => s.sid == sid with
      | some _ => dsimp only; split_ifs <;> exact qb_pure _ 0
      | none =>
          dsimp only
          cases vs.hst.base.respSessions.find? fun r => r.sid == sid with
          | none => exact qb_pure _ 0
          | some _ => dsimp only; split_ifs <;> exact qb_pure _ 0
  | registerKey sk =>
      refine ((qb_map_iff _ _ 2).mpr ?_).mono (hC 2 (by decide))
      unfold handleRegisterKeySpec
      split_ifs
      · exact OracleComp.isQueryBoundP_bind (n := 1) (m := 1) (qb_prim _) fun _ _ =>
          OracleComp.isQueryBoundP_bind (n := 1) (m := 0) (qb_prim _) fun _ _ => qb_pure _ 0
      · exact qb_pure _ 2
  | revealSpkSk u j =>
      refine ((qb_map_iff _ _ 0).mpr ?_).mono (Nat.zero_le _)
      unfold handleRevealSpkSkSpec; cases vs.hst.base.spkBundles.find? _ <;> exact qb_pure _ 0

private theorem mul_step_rem {rem C : Nat} (hPos : 0 < rem) : C + (rem - 1) * C ≤ rem * C := by
  obtain ⟨r, rfl⟩ : ∃ r, rem = r + 1 := ⟨rem - 1, (Nat.sub_add_cancel hPos).symm⟩
  rw [Nat.add_sub_cancel, Nat.succ_mul, Nat.add_comm]

private theorem qb_runShcrStage1Loop {S : Setup}
    (tb? : Option Nat) (sIdx : Nat) (b : QueryBudget)
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool) :
    ∀ {mOn mOff rem : Nat} {st : ShcrPureState S},
      OracleComp.IsQueryBoundP oa (fun q => isGameQuery q = true) rem →
      ShcrPureInv S mOn mOff st → st.paused? = none →
      OracleComp.IsQueryBoundP (runShcrStage1Loop primQueryOp tb? sIdx b oa st) IsPrimQ
        (rem * (12 * S.N_dh + 8 * S.N_sess_tot + 11)) := by
  induction oa with
  | pure _ => intro _ _ _ _ _ _ _; exact qb_pure _ _
  | queryBind q k ih =>
      intro mOn mOff rem st hQB hInv hNone
      cases q with
      | inl u =>
          simp only [runShcrStage1Loop]
          exact qb_bind0 (qb_unif u) fun v _ => ih v (isQB_queryBind_game_inl u k hQB v) hInv hNone
      | inr gq =>
          rcases isQB_queryBind_game_inr gq k hQB with ⟨hPos, hK⟩
          rcases hInv with ⟨t, hSt, hRU, hPF⟩
          have hStepQ : OracleComp.IsQueryBoundP (shcrHandle1Spec primQueryOp tb? sIdx b st gq)
              IsPrimQ (12 * S.N_dh + 8 * S.N_sess_tot + 11) := by
            unfold shcrHandle1Spec
            rw [ShcrEntryEval.dispatchSpec_toPure_congr primQueryOp tb? sIdx b
              (vs1 := st.toVM .empty) (vs2 := st.toVM t) rfl]
            exact (qb_map_iff _ _ _).mpr (qb_dispatch tb? sIdx b hSt gq true)
          simp only [runShcrStage1Loop]
          refine (OracleComp.isQueryBoundP_bind hStepQ fun out hOut => ?_).mono (mul_step_rem hPos)
          have hSup := shcrHandle1Spec_support_inv tb? sIdx b ⟨t, hSt, hRU, hPF⟩ hNone gq hOut
          cases out with
          | inl p => exact ih p.1 (hK p.1) hSup.1 hSup.2.1
          | inr _ => exact qb_pure _ _

private theorem qb_runShcrStage2Loop {S : Setup}
    (tb? : Option Nat) (sIdx : Nat) (b : QueryBudget)
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool) :
    ∀ {mOn mOff rem : Nat} {st : ShcrPureState S},
      OracleComp.IsQueryBoundP oa (fun q => isGameQuery q = true) rem →
      ShcrPureInv S mOn mOff st → st.paused? = none →
      OracleComp.IsQueryBoundP (runShcrStage2Loop primQueryOp tb? sIdx b oa st) IsPrimQ
        (rem * (12 * S.N_dh + 8 * S.N_sess_tot + 11)) := by
  induction oa with
  | pure _ => intro _ _ _ _ _ _ _; exact qb_pure _ _
  | queryBind q k ih =>
      intro mOn mOff rem st hQB hInv hNone
      cases q with
      | inl u =>
          simp only [runShcrStage2Loop]
          exact qb_bind0 (qb_unif u) fun v _ => ih v (isQB_queryBind_game_inl u k hQB v) hInv hNone
      | inr gq =>
          rcases isQB_queryBind_game_inr gq k hQB with ⟨hPos, hK⟩
          rcases hInv with ⟨t, hSt, hRU, hPF⟩
          have hStepQ : OracleComp.IsQueryBoundP (shcrHandle2Spec primQueryOp tb? sIdx b st gq)
              IsPrimQ (12 * S.N_dh + 8 * S.N_sess_tot + 11) := by
            unfold shcrHandle2Spec
            rw [ShcrEntryEval.dispatchSpec_toPure_congr primQueryOp tb? sIdx b
              (vs1 := st.toVM .empty) (vs2 := st.toVM t) rfl]
            exact (qb_map_iff _ _ _).mpr (qb_dispatch tb? sIdx b hSt gq false)
          simp only [runShcrStage2Loop]
          refine (OracleComp.isQueryBoundP_bind hStepQ fun p hOut => ?_).mono (mul_step_rem hPos)
          have hSup := shcrHandle2Spec_support_inv tb? sIdx b ⟨t, hSt, hRU, hPF⟩ hNone gq hOut
          exact ih p.1 (hK p.1) hSup.1 hSup.2.1

private theorem step_le_primFactor (S : Setup) :
    12 * S.N_dh + 8 * S.N_sess_tot + 12 ≤ 16 * (5 * S.N_dh + S.N_sess_tot + 12) := by
  rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (by decide))
    (Nat.mul_le_mul_right _ (by decide))) (by decide)

/-- `shcrFunVMAdv` satisfies `KemShCrAdv.Bounded` within `primQueryBudget S b`. -/
theorem shcrFunVMAdv_bounded (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) :
    (shcrFunVMAdv tb? sIdx S b A).Bounded ∧
      (shcrFunVMAdv tb? sIdx S b A).q_prim ≤ primQueryBudget S b := by
  refine ⟨⟨?_, ?_⟩, Nat.le_refl _⟩
  · intro pk sk
    simp only [shcrFunVMAdv]
    rw [OracleComp.isQueryBoundP_map_iff, isQueryBoundP_attachSupport_iff]
    unfold runShcrStage1
    refine (qb_bind0 (n := b.q_total * (12 * S.N_dh + 8 * S.N_sess_tot + 11))
      ((OracleComp.isQueryBoundP_map_iff _ _ 0).mpr qb_sampleBoolVM) fun st0 h0 => ?_).mono ?_
    · rcases shcrInitSpec_support_inv tb? (pk, sk) h0 with ⟨hInv0, hNone0, _⟩
      exact qb_runShcrStage1Loop tb? sIdx b A.1.run A.2.2.2.2.1 hInv0 hNone0
    · unfold primQueryBudget
      have h1 : 12 * S.N_dh + 8 * S.N_sess_tot + 11 ≤ 16 * (5 * S.N_dh + S.N_sess_tot + 12) :=
        Nat.le_trans (Nat.add_le_add_left (by decide) _) (step_le_primFactor S)
      calc b.q_total * (12 * S.N_dh + 8 * S.N_sess_tot + 11)
          ≤ (b.q_total + 1) * (16 * (5 * S.N_dh + S.N_sess_tot + 12)) :=
            Nat.mul_le_mul (Nat.le_succ _) h1
        _ = 16 * (b.q_total + 1) * (5 * S.N_dh + S.N_sess_tot + 12) := by ac_rfl
  · intro ⟨pst, hMid⟩ ss ct
    rcases hMid with ⟨mOn, mOff, hInv, hMatch⟩
    simp only [shcrFunVMAdv, runShcrStage2]
    cases hPAdv : pst.2 with
    | halted =>
        unfold shcrEarlyFinishSpec
        refine (extractCollidingSpec_isQueryBoundP b.q_total _ _ _ _ _ _).mono ?_
        unfold primQueryBudget
        have h1 : 1 ≤ 16 * (5 * S.N_dh + S.N_sess_tot + 12) :=
          Nat.le_trans (by decide : 1 ≤ 12) (Nat.le_trans (Nat.le_add_left 12 _) (step_le_primFactor S))
        calc b.q_total ≤ (b.q_total + 1) * 1 := by rw [Nat.mul_one]; exact Nat.le_succ _
          _ ≤ (b.q_total + 1) * (16 * (5 * S.N_dh + S.N_sess_tot + 12)) := Nat.mul_le_mul_left _ h1
          _ = 16 * (b.q_total + 1) * (5 * S.N_dh + S.N_sess_tot + 12) := by ac_rfl
    | paused gq k =>
        rw [hPAdv] at hMatch
        rcases hMatch with ⟨hSum, ⟨pData, hPaused⟩, hK⟩
        rcases hInv with ⟨t, hSt, hRU, hPF⟩
        have hResQ : OracleComp.IsQueryBoundP (shcrResumePausedSpec primQueryOp pst.1 (ss, ct))
            IsPrimQ (2 * S.N_dh + 8 * S.N_sess_tot + 5) := by
          unfold shcrResumePausedSpec; rw [hPaused]
          rcases pData with ⟨sid, bundle, uIdx, uEntry⟩
          refine qb_bind0 (qb_sampleBytes 32) fun ekASk _ => ?_
          have hStMid : ShcrVMStructInv S mOn mOff ({ pst.1 with paused? := none, chalSs := ss, chalCt := ct }.toVM t) :=
            ⟨hSt.roWf, hSt.roSync, hSt.roSize, hSt.roAllDRKey, hSt.oneKey, hSt.prinKeys, hSt.spkKeys,
             hSt.opkKeys, hSt.sessKeys, hSt.respKeys, hSt.prinLen, hSt.spkLen, hSt.opkLen, hSt.sessLen,
             hSt.respLen, hSt.usedOpkLen, hSt.usedNoLen, hSt.seenLen, hSt.advLen, hSt.recvLen, hSt.sendLe,
             hSt.usedOpkKeys, hSt.usedNoKeys, hSt.seenKeys, fun _ h => by cases h⟩
          have hCongr : finishInitiateSpec primQueryOp
              ({ pst.1 with paused? := none, chalSs := ss, chalCt := ct }.toVM .empty)
              sid bundle uEntry ekASk ss ct =
              finishInitiateSpec primQueryOp
                ({ pst.1 with paused? := none, chalSs := ss, chalCt := ct }.toVM t)
                sid bundle uEntry ekASk ss ct := by
            simp only [finishInitiateSpec, ShcrPureState.toVM]
          dsimp only; rw [hCongr]
          exact (OracleComp.isQueryBoundP_bind (qb_finishInitiate hStMid sid bundle uEntry ekASk ss ct)
            fun _ _ => qb_pure _ 0).mono (Nat.le_of_eq (Nat.add_zero _))
        let rem := b.q_total - (mOn + mOff + 1)
        refine (OracleComp.isQueryBoundP_bind hResQ fun ⟨resp, st1⟩ hMem1 =>
          OracleComp.isQueryBoundP_bind
            (qb_runShcrStage2Loop tb? sIdx b (k resp) (hK resp)
              (shcrResumePausedSpec_support_inv ⟨t, hSt, hRU, hPF⟩ hPaused (ss, ct) hMem1).1
              (shcrResumePausedSpec_support_inv ⟨t, hSt, hRU, hPF⟩ hPaused (ss, ct) hMem1).2.1)
            fun ⟨aOut, st2⟩ _ => extractCollidingSpec_isQueryBoundP b.q_total _ _ _ _ _ _).mono ?_
        unfold primQueryBudget
        have hA : rem * (12 * S.N_dh + 8 * S.N_sess_tot + 11) ≤
            b.q_total * (12 * S.N_dh + 8 * S.N_sess_tot + 11) :=
          Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        have hR : 2 * S.N_dh + 8 * S.N_sess_tot + 5 ≤ 12 * S.N_dh + 8 * S.N_sess_tot + 12 :=
          Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by decide)) _) (by decide)
        calc (2 * S.N_dh + 8 * S.N_sess_tot + 5) +
              (rem * (12 * S.N_dh + 8 * S.N_sess_tot + 11) + b.q_total)
            ≤ (12 * S.N_dh + 8 * S.N_sess_tot + 12) +
              (b.q_total * (12 * S.N_dh + 8 * S.N_sess_tot + 11) + b.q_total) :=
              Nat.add_le_add hR (Nat.add_le_add_right hA _)
          _ = (b.q_total + 1) * (12 * S.N_dh + 8 * S.N_sess_tot + 12) := by
              set X := 12 * S.N_dh + 8 * S.N_sess_tot + 11
              rw [show 12 * S.N_dh + 8 * S.N_sess_tot + 12 = X + 1 from rfl,
                Nat.succ_mul b.q_total (X + 1), Nat.mul_succ b.q_total X, Nat.add_comm]
          _ ≤ (b.q_total + 1) * (16 * (5 * S.N_dh + S.N_sess_tot + 12)) :=
              Nat.mul_le_mul_left _ (step_le_primFactor S)
          _ = 16 * (b.q_total + 1) * (5 * S.N_dh + S.N_sess_tot + 12) := by ac_rfl

/-! ## 4. Aggregate Stage 1 + Stage 2 `FCost` Bounds and Budget Domination -/

/-- Per-call `FCost` upper bound for `initFn` (`eval_initFn`). -/
@[expose] def shcrInitMaxCost : FCost :=
  { steps := 50, bulk := 0, q := 0, heap := 65 }

/-- Per-RO-query `FCost` upper bound for `handle1Fn` / `handle2Fn` at AVL height `h` and byte cap `maxB`. -/
@[expose] def shcrRoMaxCost (h maxB : Nat) : FCost :=
  { steps := 200 * (h + 1) + 185, bulk := 4 * (h + 1) * maxB + 20, q := 0, heap := 140 * (h + 1) + 185 }

/-- Per-online-query `FCost` upper bound for `handle1Fn` / `handle2Fn` at online count `mOn`,
AVL height `h`, and byte cap `maxB`. -/
@[expose] def shcrOnMaxCost (cS cB cH mOn h maxB : Nat) : FCost :=
  { steps := (18 * mOn + 11) * primUnitStep cS maxB + 200 * (h + 1) + 310 * mOn + 1265
    bulk  := (18 * mOn + 11) * primUnitBulk cB maxB + (4 * (h + 1) + 15 * mOn + 30) * maxB + 550
    q     := 18 * mOn + 11
    heap  := (18 * mOn + 11) * primUnitHeap cH maxB + 140 * (h + 1) + 330 * mOn + 30 * maxB + 1510 }

/-- Per-call `FCost` upper bound for `onHalt1Fn` (`eval_onHalt1Fn`). -/
@[expose] def shcrOnHalt1MaxCost : FCost :=
  { steps := 10, bulk := 0, q := 0, heap := 10 }

/-- Per-call `FCost` upper bound for `resumeFn` in the paused branch (`eval_resumeFn_paused`). -/
@[expose] def shcrResumeMaxCost (cS cB cH mOn h maxB : Nat) : FCost :=
  { steps := (10 * mOn + 5) * primUnitStep cS maxB + 200 * (h + 1) + 120 * mOn + 670
    bulk  := (10 * mOn + 5) * primUnitBulk cB maxB + (4 * (h + 1) + 8 * mOn + 25) * maxB + 160
    q     := 10 * mOn + 5
    heap  := (10 * mOn + 5) * primUnitHeap cH maxB + 140 * (h + 1) + 120 * mOn + 25 * maxB + 720 }

/-- Per-call `FCost` upper bound for `finishFn` / halted `resumeFn` (`eval_finishFn`, `eval_resumeFn_halted`). -/
@[expose] def shcrFinishMaxCost (cS cB cH mOn maxB : Nat) : FCost :=
  { steps := mOn * (primUnitStep cS maxB + 25) + 60
    bulk  := mOn * (primUnitBulk cB maxB + 2 * maxB) + maxB
    q     := mOn
    heap  := mOn * (primUnitHeap cH maxB + 25) + 60 }

/-- Aggregate Stage 1 + Stage 2 `FCost` upper bound across `mOff` RO queries and `mOn` online queries
at byte cap `maxB`, covering `init` + `mOff` RO queries + `mOn` online queries + `onHalt1` +
`resumePaused` + `finish`/`earlyFinish` (at post-resume online count `mOn + 1`). -/
@[expose] def shcrTotalCost (cS cB cH mOn mOff maxB : Nat) : FCost :=
  let h := 2 * Nat.log2 (mOff + mOn + 1) + 1
  let cInit := shcrInitMaxCost
  let cRo := shcrRoMaxCost h maxB
  let cOn := shcrOnMaxCost cS cB cH mOn h maxB
  let cHalt := shcrOnHalt1MaxCost
  let cRes := shcrResumeMaxCost cS cB cH mOn h maxB
  let cFin := shcrFinishMaxCost cS cB cH (mOn + 1) maxB
  { steps := cInit.steps + mOff * cRo.steps + mOn * cOn.steps + cHalt.steps + cRes.steps + cFin.steps
    bulk  := cInit.bulk + mOff * cRo.bulk + mOn * cOn.bulk + cHalt.bulk + cRes.bulk + cFin.bulk
    q     := cInit.q + mOff * cRo.q + mOn * cOn.q + cHalt.q + cRes.q + cFin.q
    heap  := cInit.heap + mOff * cRo.heap + mOn * cOn.heap + cHalt.heap + cRes.heap + cFin.heap }

/-- Stage-2 challenger byte cap check at `maxB = nIO + 2 ^ 17`: any `ss` with `ss.length ≤ nIO`
(in particular `ss.length ≤ ramWireMin = 2 ^ 16`) satisfies `ss.length + 2 ^ 16 + 32 ≤ maxB`. -/
theorem shcrMaxB_ge_stage2_chal {nIO : Nat} {ss : Bytes} (hSs : ss.length ≤ nIO) :
    ss.length + 2 ^ 16 + 32 ≤ nIO + 2 ^ 17 := by
  rw [Nat.add_assoc]; exact Nat.add_le_add hSs (by decide)

private theorem quad_le_sq {m M a b c K : Nat} (hm : m ≤ M)
    (ha : a ≤ K) (hb : b ≤ 2 * K) (hc : c ≤ K) :
    a * (m * m) + b * m + c ≤ K * (M + 1) ^ 2 := by
  have hSq : K * (M + 1) ^ 2 = K * (M * M) + (2 * K) * M + K := by
    calc K * (M + 1) ^ 2 = K * ((M + 1) * (M + 1)) := by rw [Nat.pow_two]
      _ = K * (M * M + M + M + 1) := by
          rw [Nat.mul_add (M + 1) M 1, Nat.add_mul M 1 M, Nat.mul_one, Nat.one_mul, ← Nat.add_assoc]
      _ = K * (M * M) + (2 * K) * M + K := by
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one,
            show (2 * K) * M = K * M + K * M from by rw [Nat.succ_mul, Nat.one_mul, Nat.add_mul]]
          ac_rfl
  rw [hSq]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul ha (Nat.mul_le_mul hm hm))
    (Nat.mul_le_mul hb hm)) hc

private theorem one_le_sq_succ (M : Nat) : 1 ≤ (M + 1) ^ 2 := by
  rw [Nat.pow_two]; exact Nat.mul_pos (Nat.succ_pos M) (Nat.succ_pos M)

private theorem nat_log2_le_log_two (n : Nat) : Nat.log2 n ≤ Nat.log 2 n := by
  by_cases h0 : n = 0
  · subst h0; simp
  · rw [Nat.le_log_iff_pow_le (by decide) h0]
    exact Nat.log2_self_le h0

private theorem log_bound_step {mOn mOff M_on M_off : Nat}
    (hOn : mOn ≤ M_on) (hOff : mOff ≤ M_off) :
    2 * Nat.log2 (mOff + mOn + 1) + 2 ≤ 2 * (Nat.log 2 (M_off + 2 * M_on + 1) + 5) := by
  have hArg : mOff + mOn + 1 ≤ M_off + 2 * M_on + 1 :=
    Nat.add_le_add_right (Nat.add_le_add hOff (Nat.le_trans hOn (Nat.le_mul_of_pos_left _ (by decide)))) 1
  have hLog : Nat.log2 (mOff + mOn + 1) ≤ Nat.log 2 (M_off + 2 * M_on + 1) :=
    Nat.le_trans (nat_log2_le_log_two _) (Nat.log_mono_right hArg)
  rw [Nat.mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left 2 hLog) (by decide)

private theorem extraL_le {M_on M_off c : Nat} :
    let L := Nat.log 2 (M_off + 2 * M_on + 1) + 5
    c * L ≤ c * (M_off + M_on) * L + 5 * c := by
  intro L
  cases hS : M_off + M_on with
  | zero =>
      have hL : L = 5 := by
        simp [L, Nat.eq_zero_of_add_eq_zero_right hS, Nat.eq_zero_of_add_eq_zero_left hS]
      rw [hL, Nat.mul_comm c 5]; exact Nat.le_add_left _ _
  | succ k =>
      have h1 : c * L ≤ c * (k + 1) * L := by
        have hEq : c * L = c * 1 * L := by rw [Nat.mul_one]
        rw [hEq]; exact Nat.mul_le_mul_right L (Nat.mul_le_mul_left c (Nat.succ_pos k))
      exact Nat.le_trans h1 (Nat.le_add_right _ _)

private theorem q_poly_le {mOn M_on : Nat} (hOn : mOn ≤ M_on) :
    mOn * (18 * mOn + 11) + (10 * mOn + 5) + (mOn + 1) ≤ 18 * (M_on + 1) ^ 2 := by
  have hEq : mOn * (18 * mOn + 11) + (10 * mOn + 5) + (mOn + 1) =
      18 * (mOn * mOn) + 22 * mOn + 6 := by
    rw [Nat.mul_add, show mOn * (18 * mOn) = 18 * (mOn * mOn) from by ac_rfl,
      show 22 * mOn = mOn * 11 + 10 * mOn + mOn from by
        rw [Nat.mul_comm mOn 11, ← Nat.add_mul]; exact Nat.succ_mul 21 mOn,
      show (6 : Nat) = 5 + 1 from rfl]
    ac_rfl
  rw [hEq]
  exact quad_le_sq hOn (Nat.le_refl 18) (by decide) (by decide)

private theorem shcrTotalCost_q_le {cS cB cH mOn mOff M_on maxB : Nat} (hOn : mOn ≤ M_on) :
    (shcrTotalCost cS cB cH mOn mOff maxB).q ≤ 18 * (M_on + 1) ^ 2 := by
  simp only [shcrTotalCost, shcrInitMaxCost, shcrRoMaxCost, shcrOnMaxCost, shcrOnHalt1MaxCost,
    shcrResumeMaxCost, shcrFinishMaxCost, Nat.zero_add, Nat.mul_zero, Nat.add_zero]
  exact q_poly_le hOn

private theorem shcrTotalCost_steps_le {cS cB cH mOn mOff M_on M_off maxB : Nat}
    (hOn : mOn ≤ M_on) (hOff : mOff ≤ M_off) :
    let L := Nat.log 2 (M_off + 2 * M_on + 1) + 5
    (shcrTotalCost cS cB cH mOn mOff maxB).steps ≤
      (1152 * cS) * (M_on + 1) ^ 2 * maxB + 850 * (M_off + M_on) * L + 5000 * (M_on + 1) ^ 2 := by
  intro L
  set P := primUnitStep cS maxB
  set h2 := 2 * Nat.log2 (mOff + mOn + 1) + 1 + 1
  have hLog : h2 ≤ 2 * L := log_bound_step hOn hOff
  have hPrim : (mOn * (18 * mOn + 11) + (10 * mOn + 5) + (mOn + 1)) * P ≤
      (1152 * cS) * (M_on + 1) ^ 2 * maxB + 1152 * (M_on + 1) ^ 2 := by
    calc (mOn * (18 * mOn + 11) + (10 * mOn + 5) + (mOn + 1)) * P
        ≤ 18 * (M_on + 1) ^ 2 * (64 * cS * maxB + 64) := Nat.mul_le_mul_right P (q_poly_le hOn)
      _ = (1152 * cS) * (M_on + 1) ^ 2 * maxB + 1152 * (M_on + 1) ^ 2 := by
          rw [Nat.mul_add]
          have h1 : 18 * (M_on + 1) ^ 2 * (64 * cS * maxB) = (1152 * cS) * (M_on + 1) ^ 2 * maxB := by
            rw [show 1152 = 18 * 64 from rfl]; ac_rfl
          have h2' : 18 * (M_on + 1) ^ 2 * 64 = 1152 * (M_on + 1) ^ 2 := by
            rw [show 1152 = 18 * 64 from rfl]; ac_rfl
          rw [h1, h2']
  have hLogMul : (mOff + mOn + 1) * (200 * h2) ≤
      800 * (M_off + M_on) * L + 2000 * (M_on + 1) ^ 2 := by
    have hA : (mOff + mOn + 1) * (200 * h2) ≤ (M_off + M_on + 1) * (400 * L) :=
      Nat.mul_le_mul (Nat.add_le_add_right (Nat.add_le_add hOff hOn) 1)
        (Nat.le_trans (Nat.mul_le_mul_left 200 hLog) (Nat.le_of_eq (Nat.mul_assoc 200 2 L).symm))
    have hE : 400 * L ≤ 400 * (M_off + M_on) * L + 2000 := extraL_le (M_on := M_on) (M_off := M_off)
    calc (mOff + mOn + 1) * (200 * h2)
        ≤ (M_off + M_on + 1) * (400 * L) := hA
      _ = (M_off + M_on) * (400 * L) + 400 * L := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ (M_off + M_on) * (400 * L) + (400 * (M_off + M_on) * L + 2000) := Nat.add_le_add_left hE _
      _ = 800 * (M_off + M_on) * L + 2000 := by
          rw [show (M_off + M_on) * (400 * L) = 400 * (M_off + M_on) * L from by ac_rfl,
            ← Nat.add_assoc, ← Nat.add_mul, ← Nat.add_mul]
      _ ≤ 800 * (M_off + M_on) * L + 2000 * (M_on + 1) ^ 2 :=
          Nat.add_le_add_left (Nat.le_trans (Nat.le_of_eq (Nat.mul_one 2000).symm)
            (Nat.mul_le_mul_left 2000 (one_le_sq_succ M_on))) _
  have hOffL : 185 * mOff ≤ 50 * (M_off + M_on) * L := by
    calc 185 * mOff = mOff * 185 := Nat.mul_comm _ _
      _ ≤ (M_off + M_on) * (50 * L) :=
          Nat.mul_le_mul (Nat.le_trans hOff (Nat.le_add_right _ _))
            (Nat.le_trans (by decide : 185 ≤ 50 * 5) (Nat.mul_le_mul_left 50 (Nat.le_add_left 5 _)))
      _ = 50 * (M_off + M_on) * L := by ac_rfl
  have hRest : 310 * (mOn * mOn) + 1410 * mOn + 815 ≤ 1848 * (M_on + 1) ^ 2 :=
    quad_le_sq hOn (by decide) (by decide) (by decide)
  have hDist : (shcrTotalCost cS cB cH mOn mOff maxB).steps =
      (mOn * (18 * mOn + 11) + (10 * mOn + 5) + (mOn + 1)) * P +
      (mOff + mOn + 1) * (200 * h2) + 185 * mOff + (310 * (mOn * mOn) + 1410 * mOn + 815) := by
    simp only [shcrTotalCost, shcrInitMaxCost, shcrRoMaxCost, shcrOnMaxCost, shcrOnHalt1MaxCost,
      shcrResumeMaxCost, shcrFinishMaxCost, show primUnitStep cS maxB = P from rfl,
      show 2 * Nat.log2 (mOff + mOn + 1) + 1 + 1 = h2 from rfl]
    rw [Nat.mul_add mOff, Nat.mul_add mOn, Nat.mul_add mOn, Nat.mul_add mOn,
      Nat.mul_add (mOn + 1), Nat.add_mul (mOn * (18 * mOn + 11) + (10 * mOn + 5)),
      Nat.add_mul (mOn * (18 * mOn + 11)), Nat.add_mul (mOff + mOn), Nat.add_mul mOff,
      Nat.one_mul, Nat.add_mul mOn 1 25, Nat.one_mul,
      show mOn * (310 * mOn) = 310 * (mOn * mOn) from by ac_rfl,
      show mOn * ((18 * mOn + 11) * P) = mOn * (18 * mOn + 11) * P from (Nat.mul_assoc ..).symm,
      show mOff * 185 = 185 * mOff from Nat.mul_comm _ _,
      show 1410 * mOn = mOn * 1265 + 120 * mOn + mOn * 25 from by
        rw [Nat.mul_comm mOn 1265, Nat.mul_comm mOn 25, ← Nat.add_mul, ← Nat.add_mul],
      show (815 : Nat) = 50 + 10 + 670 + 25 + 60 from rfl]
    ac_rfl
  rw [hDist]
  calc _ ≤ ((1152 * cS) * (M_on + 1) ^ 2 * maxB + 1152 * (M_on + 1) ^ 2) +
           (800 * (M_off + M_on) * L + 2000 * (M_on + 1) ^ 2) +
           50 * (M_off + M_on) * L + 1848 * (M_on + 1) ^ 2 :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hPrim hLogMul) hOffL) hRest
    _ = (1152 * cS) * (M_on + 1) ^ 2 * maxB + 850 * (M_off + M_on) * L + 5000 * (M_on + 1) ^ 2 := by
        rw [show 850 * (M_off + M_on) * L = 800 * (M_off + M_on) * L + 50 * (M_off + M_on) * L from by
              rw [← Nat.add_mul, ← Nat.add_mul],
          show 5000 * (M_on + 1) ^ 2 = 1152 * (M_on + 1) ^ 2 + 2000 * (M_on + 1) ^ 2 + 1848 * (M_on + 1) ^ 2 from by
              rw [← Nat.add_mul, ← Nat.add_mul]]
        ac_rfl

private theorem shcrTotalCost_bulk_le {cS cB cH mOn mOff M_on M_off maxB : Nat}
    (hOn : mOn ≤ M_on) (hOff : mOff ≤ M_off) (hB : 2 ^ 17 ≤ maxB) :
    let L := Nat.log 2 (M_off + 2 * M_on + 1) + 5
    (shcrTotalCost cS cB cH mOn mOff maxB).bulk ≤
      (1152 * cB + 80) * (M_on + 1) ^ 2 * maxB + 17 * (M_off + M_on) * L * maxB := by
  intro L
  set P := primUnitBulk cB maxB
  set h2 := 2 * Nat.log2 (mOff + mOn + 1) + 1 + 1
  have hLog : h2 ≤ 2 * L := log_bound_step hOn hOff
  have hPrim : (mOn * (18 * mOn + 11) + (10 * mOn + 5) + (mOn + 1)) * P ≤
      1152 * cB * (M_on + 1) ^ 2 * maxB + 1152 * (M_on + 1) ^ 2 := by
    calc (mOn * (18 * mOn + 11) + (10 * mOn + 5) + (mOn + 1)) * P
        ≤ 18 * (M_on + 1) ^ 2 * (64 * cB * maxB + 64) := Nat.mul_le_mul_right P (q_poly_le hOn)
      _ = 1152 * cB * (M_on + 1) ^ 2 * maxB + 1152 * (M_on + 1) ^ 2 := by
          rw [Nat.mul_add,
            show 18 * (M_on + 1) ^ 2 * (64 * cB * maxB) = 1152 * cB * (M_on + 1) ^ 2 * maxB from by
              rw [show 1152 = 18 * 64 from rfl]; ac_rfl,
            show 18 * (M_on + 1) ^ 2 * 64 = 1152 * (M_on + 1) ^ 2 from by
              rw [show 1152 = 18 * 64 from rfl]; ac_rfl]
  have hLogB : (mOff + mOn + 1) * (4 * h2) * maxB ≤
      16 * (M_off + M_on) * L * maxB + 40 * (M_on + 1) ^ 2 * maxB := by
    have hA : (mOff + mOn + 1) * (4 * h2) ≤ (M_off + M_on + 1) * (8 * L) :=
      Nat.mul_le_mul (Nat.add_le_add_right (Nat.add_le_add hOff hOn) 1)
        (Nat.le_trans (Nat.mul_le_mul_left 4 hLog) (Nat.le_of_eq (Nat.mul_assoc 4 2 L).symm))
    have hE : 8 * L ≤ 8 * (M_off + M_on) * L + 40 := extraL_le (M_on := M_on) (M_off := M_off)
    have hInner : (mOff + mOn + 1) * (4 * h2) ≤ 16 * (M_off + M_on) * L + 40 * (M_on + 1) ^ 2 := by
      calc (mOff + mOn + 1) * (4 * h2)
          ≤ (M_off + M_on + 1) * (8 * L) := hA
        _ = (M_off + M_on) * (8 * L) + 8 * L := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ (M_off + M_on) * (8 * L) + (8 * (M_off + M_on) * L + 40) := Nat.add_le_add_left hE _
        _ = 16 * (M_off + M_on) * L + 40 := by
            rw [show (M_off + M_on) * (8 * L) = 8 * (M_off + M_on) * L from by ac_rfl,
              ← Nat.add_assoc, ← Nat.add_mul, ← Nat.add_mul]
        _ ≤ 16 * (M_off + M_on) * L + 40 * (M_on + 1) ^ 2 :=
            Nat.add_le_add_left (Nat.le_trans (Nat.le_of_eq (Nat.mul_one 40).symm)
              (Nat.mul_le_mul_left 40 (one_le_sq_succ M_on))) _
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right maxB hInner
  have hOnB : (15 * (mOn * mOn) + 40 * mOn + 28) * maxB ≤ 30 * (M_on + 1) ^ 2 * maxB :=
    Nat.mul_le_mul_right maxB (quad_le_sq hOn (by decide) (by decide) (by decide))
  have hOffC : 20 * mOff ≤ (M_off + M_on) * L * maxB := by
    have h20 : 20 ≤ L * maxB :=
      Nat.le_trans (by decide : 20 ≤ 5 * 2 ^ 17) (Nat.mul_le_mul (Nat.le_add_left 5 _) hB)
    calc 20 * mOff = mOff * 20 := Nat.mul_comm _ _
      _ ≤ (M_off + M_on) * (L * maxB) := Nat.mul_le_mul (Nat.le_trans hOff (Nat.le_add_right _ _)) h20
      _ = (M_off + M_on) * L * maxB := (Nat.mul_assoc ..).symm
  have hOnC : 1152 * (M_on + 1) ^ 2 + (550 * mOn + 160) ≤ 10 * (M_on + 1) ^ 2 * maxB := by
    have hLin : 550 * mOn + 160 ≤ 848 * (M_on + 1) ^ 2 := by
      simpa only [Nat.zero_mul, Nat.zero_add] using
        quad_le_sq (a := 0) (b := 550) (c := 160) (K := 848) hOn (by decide) (by decide) (by decide)
    have hSum : 1152 * (M_on + 1) ^ 2 + (550 * mOn + 160) ≤ 2000 * (M_on + 1) ^ 2 := by
      rw [show 2000 * (M_on + 1) ^ 2 = 1152 * (M_on + 1) ^ 2 + 848 * (M_on + 1) ^ 2 from by rw [← Nat.add_mul]]
      exact Nat.add_le_add_left hLin _
    calc _ ≤ (M_on + 1) ^ 2 * 2000 := by rw [Nat.mul_comm ((M_on + 1) ^ 2) 2000]; exact hSum
      _ ≤ (M_on + 1) ^ 2 * (10 * maxB) :=
          Nat.mul_le_mul_left _ (Nat.le_trans (by decide : 2000 ≤ 10 * 2 ^ 17) (Nat.mul_le_mul_left 10 hB))
      _ = 10 * (M_on + 1) ^ 2 * maxB := by ac_rfl
  have hDist : (shcrTotalCost cS cB cH mOn mOff maxB).bulk =
      (mOn * (18 * mOn + 11) + (10 * mOn + 5) + (mOn + 1)) * P +
      (mOff + mOn + 1) * (4 * h2) * maxB +
      (15 * (mOn * mOn) + 40 * mOn + 28) * maxB + 20 * mOff + (550 * mOn + 160) := by
    simp only [shcrTotalCost, shcrInitMaxCost, shcrRoMaxCost, shcrOnMaxCost, shcrOnHalt1MaxCost,
      shcrResumeMaxCost, shcrFinishMaxCost, show primUnitBulk cB maxB = P from rfl,
      show 2 * Nat.log2 (mOff + mOn + 1) + 1 + 1 = h2 from rfl, Nat.zero_add, Nat.add_zero]
    rw [Nat.mul_add mOff, Nat.mul_add mOn, Nat.mul_add mOn,
      Nat.add_mul (4 * h2 + 15 * mOn) 30, Nat.add_mul (4 * h2) (15 * mOn),
      Nat.add_mul (4 * h2 + 8 * mOn) 25, Nat.add_mul (4 * h2) (8 * mOn),
      Nat.mul_add mOn, Nat.mul_add mOn,
      Nat.mul_add (mOn + 1), Nat.add_mul (mOn * (18 * mOn + 11) + (10 * mOn + 5)),
      Nat.add_mul (mOn * (18 * mOn + 11)), Nat.add_mul (mOff + mOn), Nat.add_mul mOff,
      Nat.one_mul, Nat.add_mul (mOff * (4 * h2) + mOn * (4 * h2)), Nat.add_mul (mOff * (4 * h2)),
      Nat.add_mul (15 * (mOn * mOn) + 40 * mOn), Nat.add_mul (15 * (mOn * mOn)),
      Nat.add_mul mOn 1 (2 * maxB), Nat.one_mul,
      show mOn * ((18 * mOn + 11) * P) = mOn * (18 * mOn + 11) * P from (Nat.mul_assoc ..).symm,
      show mOff * (4 * h2 * maxB) = mOff * (4 * h2) * maxB from (Nat.mul_assoc ..).symm,
      show mOn * (4 * h2 * maxB) = mOn * (4 * h2) * maxB from (Nat.mul_assoc ..).symm,
      show mOn * (15 * mOn * maxB) = 15 * (mOn * mOn) * maxB from by ac_rfl,
      show mOn * (30 * maxB) = 30 * mOn * maxB from by ac_rfl,
      show mOn * (2 * maxB) = 2 * mOn * maxB from by ac_rfl,
      show 40 * mOn * maxB = 30 * mOn * maxB + 8 * mOn * maxB + 2 * mOn * maxB from by
        rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul],
      show 28 * maxB = 25 * maxB + 2 * maxB + maxB from by
        rw [Nat.succ_mul 27, ← Nat.add_mul],
      show mOff * 20 = 20 * mOff from Nat.mul_comm _ _,
      show mOn * 550 = 550 * mOn from Nat.mul_comm _ _]
    ac_rfl
  rw [hDist]
  calc _ ≤ (1152 * cB * (M_on + 1) ^ 2 * maxB + 1152 * (M_on + 1) ^ 2) +
           (16 * (M_off + M_on) * L * maxB + 40 * (M_on + 1) ^ 2 * maxB) +
           30 * (M_on + 1) ^ 2 * maxB + (M_off + M_on) * L * maxB + (550 * mOn + 160) :=
        Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hPrim hLogB) hOnB) hOffC) _
    _ = 1152 * cB * (M_on + 1) ^ 2 * maxB + 40 * (M_on + 1) ^ 2 * maxB +
        30 * (M_on + 1) ^ 2 * maxB + (1152 * (M_on + 1) ^ 2 + (550 * mOn + 160)) +
        (16 * (M_off + M_on) * L * maxB + (M_off + M_on) * L * maxB) := by ac_rfl
    _ ≤ 1152 * cB * (M_on + 1) ^ 2 * maxB + 40 * (M_on + 1) ^ 2 * maxB +
        30 * (M_on + 1) ^ 2 * maxB + 10 * (M_on + 1) ^ 2 * maxB +
        (16 * (M_off + M_on) * L * maxB + (M_off + M_on) * L * maxB) :=
        Nat.add_le_add_right (Nat.add_le_add_left hOnC _) _
    _ = (1152 * cB + 80) * (M_on + 1) ^ 2 * maxB + 17 * (M_off + M_on) * L * maxB := by
        rw [Nat.add_mul (1152 * cB) 80, Nat.add_mul (1152 * cB * (M_on + 1) ^ 2),
          show 80 * (M_on + 1) ^ 2 * maxB = 40 * (M_on + 1) ^ 2 * maxB + 30 * (M_on + 1) ^ 2 * maxB +
            10 * (M_on + 1) ^ 2 * maxB from by
            rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul],
          show 17 * (M_off + M_on) * L * maxB = 16 * (M_off + M_on) * L * maxB + (M_off + M_on) * L * maxB from by
            rw [show 17 * (M_off + M_on) = 16 * (M_off + M_on) + (M_off + M_on) from by
              rw [Nat.succ_mul], Nat.add_mul, Nat.add_mul]]
        ac_rfl

private theorem shcrTotalCost_heap_le {cS cB cH mOn mOff M_on M_off maxB : Nat}
    (hOn : mOn ≤ M_on) (hOff : mOff ≤ M_off) :
    let L := Nat.log 2 (M_off + 2 * M_on + 1) + 5
    (shcrTotalCost cS cB cH mOn mOff maxB).heap ≤
      (1152 * cH + 60) * (M_on + 1) ^ 2 * maxB + 600 * (M_off + M_on) * L + 5000 * (M_on + 1) ^ 2 := by
  intro L
  set P := primUnitHeap cH maxB
  set h2 := 2 * Nat.log2 (mOff + mOn + 1) + 1 + 1
  have hLog : h2 ≤ 2 * L := log_bound_step hOn hOff
  have hPrim : (mOn * (18 * mOn + 11) + (10 * mOn + 5) + (mOn + 1)) * P ≤
      1152 * cH * (M_on + 1) ^ 2 * maxB + 1152 * (M_on + 1) ^ 2 := by
    calc (mOn * (18 * mOn + 11) + (10 * mOn + 5) + (mOn + 1)) * P
        ≤ 18 * (M_on + 1) ^ 2 * (64 * cH * maxB + 64) := Nat.mul_le_mul_right P (q_poly_le hOn)
      _ = 1152 * cH * (M_on + 1) ^ 2 * maxB + 1152 * (M_on + 1) ^ 2 := by
          rw [Nat.mul_add,
            show 18 * (M_on + 1) ^ 2 * (64 * cH * maxB) = 1152 * cH * (M_on + 1) ^ 2 * maxB from by
              rw [show 1152 = 18 * 64 from rfl]; ac_rfl,
            show 18 * (M_on + 1) ^ 2 * 64 = 1152 * (M_on + 1) ^ 2 from by
              rw [show 1152 = 18 * 64 from rfl]; ac_rfl]
  have hLogMul : (mOff + mOn + 1) * (140 * h2) ≤
      560 * (M_off + M_on) * L + 1400 * (M_on + 1) ^ 2 := by
    have hA : (mOff + mOn + 1) * (140 * h2) ≤ (M_off + M_on + 1) * (280 * L) :=
      Nat.mul_le_mul (Nat.add_le_add_right (Nat.add_le_add hOff hOn) 1)
        (Nat.le_trans (Nat.mul_le_mul_left 140 hLog) (Nat.le_of_eq (Nat.mul_assoc 140 2 L).symm))
    have hE : 280 * L ≤ 280 * (M_off + M_on) * L + 1400 := extraL_le (M_on := M_on) (M_off := M_off)
    calc (mOff + mOn + 1) * (140 * h2)
        ≤ (M_off + M_on + 1) * (280 * L) := hA
      _ = (M_off + M_on) * (280 * L) + 280 * L := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ (M_off + M_on) * (280 * L) + (280 * (M_off + M_on) * L + 1400) := Nat.add_le_add_left hE _
      _ = 560 * (M_off + M_on) * L + 1400 := by
          rw [show (M_off + M_on) * (280 * L) = 280 * (M_off + M_on) * L from by ac_rfl,
            ← Nat.add_assoc, ← Nat.add_mul, ← Nat.add_mul]
      _ ≤ 560 * (M_off + M_on) * L + 1400 * (M_on + 1) ^ 2 :=
          Nat.add_le_add_left (Nat.le_trans (Nat.le_of_eq (Nat.mul_one 1400).symm)
            (Nat.mul_le_mul_left 1400 (one_le_sq_succ M_on))) _
  have hOffL : 185 * mOff ≤ 40 * (M_off + M_on) * L := by
    calc 185 * mOff = mOff * 185 := Nat.mul_comm _ _
      _ ≤ (M_off + M_on) * (40 * L) :=
          Nat.mul_le_mul (Nat.le_trans hOff (Nat.le_add_right _ _))
            (Nat.le_trans (by decide : 185 ≤ 40 * 5) (Nat.mul_le_mul_left 40 (Nat.le_add_left 5 _)))
      _ = 40 * (M_off + M_on) * L := by ac_rfl
  have hOnB : (30 * mOn + 25) * maxB ≤ 60 * (M_on + 1) ^ 2 * maxB :=
    Nat.mul_le_mul_right maxB (by
      simpa only [Nat.zero_mul, Nat.zero_add] using
        quad_le_sq (a := 0) (b := 30) (c := 25) (K := 60) hOn (by decide) (by decide) (by decide))
  have hRest : 330 * (mOn * mOn) + 1655 * mOn + 880 ≤ 2448 * (M_on + 1) ^ 2 :=
    quad_le_sq hOn (by decide) (by decide) (by decide)
  have hDist : (shcrTotalCost cS cB cH mOn mOff maxB).heap =
      (mOn * (18 * mOn + 11) + (10 * mOn + 5) + (mOn + 1)) * P +
      (mOff + mOn + 1) * (140 * h2) + 185 * mOff + (30 * mOn + 25) * maxB +
      (330 * (mOn * mOn) + 1655 * mOn + 880) := by
    simp only [shcrTotalCost, shcrInitMaxCost, shcrRoMaxCost, shcrOnMaxCost, shcrOnHalt1MaxCost,
      shcrResumeMaxCost, shcrFinishMaxCost, show primUnitHeap cH maxB = P from rfl,
      show 2 * Nat.log2 (mOff + mOn + 1) + 1 + 1 = h2 from rfl]
    rw [Nat.mul_add mOff, Nat.mul_add mOn, Nat.mul_add mOn, Nat.mul_add mOn, Nat.mul_add mOn,
      Nat.mul_add (mOn + 1), Nat.add_mul (mOn * (18 * mOn + 11) + (10 * mOn + 5)),
      Nat.add_mul (mOn * (18 * mOn + 11)), Nat.add_mul (mOff + mOn), Nat.add_mul mOff,
      Nat.one_mul, Nat.add_mul (30 * mOn), Nat.add_mul mOn 1 25, Nat.one_mul,
      show mOn * (330 * mOn) = 330 * (mOn * mOn) from by ac_rfl,
      show mOn * (30 * maxB) = 30 * mOn * maxB from by ac_rfl,
      show mOn * ((18 * mOn + 11) * P) = mOn * (18 * mOn + 11) * P from (Nat.mul_assoc ..).symm,
      show mOff * 185 = 185 * mOff from Nat.mul_comm _ _,
      show 1655 * mOn = mOn * 1510 + 120 * mOn + mOn * 25 from by
        rw [Nat.mul_comm mOn 1510, Nat.mul_comm mOn 25, ← Nat.add_mul, ← Nat.add_mul],
      show (880 : Nat) = 65 + 10 + 720 + 25 + 60 from rfl]
    ac_rfl
  rw [hDist]
  calc _ ≤ (1152 * cH * (M_on + 1) ^ 2 * maxB + 1152 * (M_on + 1) ^ 2) +
           (560 * (M_off + M_on) * L + 1400 * (M_on + 1) ^ 2) +
           40 * (M_off + M_on) * L + 60 * (M_on + 1) ^ 2 * maxB + 2448 * (M_on + 1) ^ 2 :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hPrim hLogMul) hOffL) hOnB) hRest
    _ = (1152 * cH + 60) * (M_on + 1) ^ 2 * maxB + 600 * (M_off + M_on) * L + 5000 * (M_on + 1) ^ 2 := by
        rw [Nat.add_mul (1152 * cH) 60, Nat.add_mul (1152 * cH * (M_on + 1) ^ 2),
          show 600 * (M_off + M_on) * L = 560 * (M_off + M_on) * L + 40 * (M_off + M_on) * L from by
            rw [← Nat.add_mul, ← Nat.add_mul],
          show 5000 * (M_on + 1) ^ 2 = 1152 * (M_on + 1) ^ 2 + 1400 * (M_on + 1) ^ 2 + 2448 * (M_on + 1) ^ 2 from by
            rw [← Nat.add_mul, ← Nat.add_mul]]
        ac_rfl

/-- Lower bound on the split-aware abstract cost `min (stepCostBudgetRAM S b) (stepCostBudgetSplitRAM S b q_off)`. -/
theorem stepCostBudget_split_ge (S : Setup) (b : QueryBudget) (q_off : Nat) :
    let M_on := min b.q_on b.q_total
    let M_off := min q_off b.q_total
    let L := Nat.log 2 (M_off + 2 * M_on + 1) + 5
    489000 * (M_on + 1) ^ 2 + 8192 * (M_off + M_on) * L ≤
      min (stepCostBudgetRAM S b) (stepCostBudgetSplitRAM S b q_off) :=
  Common.BudgetDom.stepCostBudget_split_ge S b q_off

/-- `pqxdhTimeH` is monotone in its offline random-oracle count `q_off`. -/
theorem pqxdhTimeH_mono_q_off (S : Setup) (b : QueryBudget) {q1 q2 : Nat} (hq : q1 ≤ q2)
    (T_A nIO : Nat) :
    pqxdhTimeH S b q1 T_A nIO ≤ pqxdhTimeH S b q2 T_A nIO :=
  Common.BudgetDom.pqxdhTimeH_mono_q_off S b hq T_A nIO

/-- `pqxdhTimeH` at `b.q_ro` is dominated by `pqxdhAddrBudget`. -/
theorem pqxdhTimeH_le_pqxdhAddrBudget (S : Setup) (b : QueryBudget) (T_A nIO : Nat) :
    pqxdhTimeH S b b.q_ro T_A nIO ≤ pqxdhAddrBudget S b T_A nIO :=
  Common.BudgetDom.pqxdhTimeH_le_pqxdhAddrBudget S b T_A nIO

private theorem shcrTotalCost_linear_le_scaled (k : Nat) (S : Setup) (b : QueryBudget) (T_A nIO : Nat)
    {cS cB cH mOn mOff K_step K_bulk K_heap K_q K_io K_const : Nat}
    (hOn : mOn ≤ min b.q_on b.q_total) (hOff : mOff ≤ min b.q_ro b.q_total)
    (hQuadB : K_step * (1152 * cS) + K_bulk * (1152 * cB + 80) + K_heap * (1152 * cH + 60) ≤ k * 978000)
    (hOffB : K_bulk * 17 ≤ k * 16384)
    (hOffNoB : K_step * 850 + K_heap * 600 ≤ k * 2000000000)
    (hQuadNoB : K_step * 5000 + K_heap * 5000 + K_q * 18 ≤ k * 128000000000)
    (hIO : K_io ≤ k * 10240) (hConst : K_const ≤ k * 8192) :
    let tc := shcrTotalCost cS cB cH mOn mOff (nIO + 2 ^ 17)
    (2 * k) * T_A + K_step * tc.steps + K_bulk * tc.bulk + K_heap * tc.heap + K_q * tc.q +
      K_io * ((b.q_total + 1) * (nIO + 1)) + K_const ≤
      (2 * k) * pqxdhTimeH S b b.q_ro T_A nIO := by
  dsimp only
  set M_on := min b.q_on b.q_total
  set M_off := min b.q_ro b.q_total
  set L := Nat.log 2 (M_off + 2 * M_on + 1) + 5
  set A := (M_on + 1) ^ 2
  set B := (M_off + M_on) * L
  set maxB := nIO + 2 ^ 17
  set c := min (stepCostBudgetRAM S b) (stepCostBudgetSplitRAM S b b.q_ro)
  have hc : 489000 * A + 8192 * B ≤ c := by
    simpa only [A, B, Nat.mul_assoc] using stepCostBudget_split_ge S b b.q_ro
  have hS := Nat.mul_le_mul_left K_step (shcrTotalCost_steps_le (cS := cS) (cB := cB) (cH := cH) (maxB := maxB) hOn hOff)
  have hB := Nat.mul_le_mul_left K_bulk
    (shcrTotalCost_bulk_le (cS := cS) (cB := cB) (cH := cH) (maxB := maxB) hOn hOff (Nat.le_add_left (2 ^ 17) nIO))
  have hH := Nat.mul_le_mul_left K_heap (shcrTotalCost_heap_le (cS := cS) (cB := cB) (cH := cH) (maxB := maxB) hOn hOff)
  have hQ := Nat.mul_le_mul_left K_q (shcrTotalCost_q_le (cS := cS) (cB := cB) (cH := cH) (mOff := mOff) (maxB := maxB) hOn)
  have hCore : K_step * (shcrTotalCost cS cB cH mOn mOff maxB).steps +
      K_bulk * (shcrTotalCost cS cB cH mOn mOff maxB).bulk +
      K_heap * (shcrTotalCost cS cB cH mOn mOff maxB).heap +
      K_q * (shcrTotalCost cS cB cH mOn mOff maxB).q ≤
      (2 * k * maxB) * c + (k * 262272) * c := by
    have hRegroup :
        K_step * ((1152 * cS) * A * maxB + 850 * B + 5000 * A) +
        K_bulk * ((1152 * cB + 80) * A * maxB + 17 * B * maxB) +
        K_heap * ((1152 * cH + 60) * A * maxB + 600 * B + 5000 * A) +
        K_q * (18 * A) =
        (K_step * (1152 * cS) + K_bulk * (1152 * cB + 80) + K_heap * (1152 * cH + 60)) * (A * maxB) +
        (K_bulk * 17) * (B * maxB) +
        (K_step * 850 + K_heap * 600) * B +
        (K_step * 5000 + K_heap * 5000 + K_q * 18) * A := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]; ac_rfl
    have hC1 : (k * 978000) * (A * maxB) + (k * 16384) * (B * maxB) ≤ (2 * k * maxB) * c := by
      have hEq : (2 * k * maxB) * (489000 * A + 8192 * B) =
          (k * 978000) * (A * maxB) + (k * 16384) * (B * maxB) := by
        rw [Nat.mul_add,
          show 2 * k * maxB * (489000 * A) = (k * 978000) * (A * maxB) from by
            rw [show 978000 = 2 * 489000 from rfl]; ac_rfl,
          show 2 * k * maxB * (8192 * B) = (k * 16384) * (B * maxB) from by
            rw [show 16384 = 2 * 8192 from rfl]; ac_rfl]
      rw [← hEq]; exact Nat.mul_le_mul_left _ hc
    have hC2 : (k * 2000000000) * B + (k * 128000000000) * A ≤ (k * 262272) * c := by
      have hEq : (k * 262272) * (489000 * A + 8192 * B) =
          (k * 2148532224) * B + (k * 128251008000) * A := by
        rw [Nat.mul_add,
          show k * 262272 * (489000 * A) = (k * 128251008000) * A from by
            rw [show 128251008000 = 262272 * 489000 from rfl]; ac_rfl,
          show k * 262272 * (8192 * B) = (k * 2148532224) * B from by
            rw [show 2148532224 = 262272 * 8192 from rfl]; ac_rfl]
        exact Nat.add_comm _ _
      calc (k * 2000000000) * B + (k * 128000000000) * A
          ≤ (k * 2148532224) * B + (k * 128251008000) * A :=
            Nat.add_le_add (Nat.mul_le_mul_right B (Nat.mul_le_mul_left k (by decide)))
              (Nat.mul_le_mul_right A (Nat.mul_le_mul_left k (by decide)))
        _ = (k * 262272) * (489000 * A + 8192 * B) := hEq.symm
        _ ≤ (k * 262272) * c := Nat.mul_le_mul_left _ hc
    have hSum : K_step * (shcrTotalCost cS cB cH mOn mOff maxB).steps +
        K_bulk * (shcrTotalCost cS cB cH mOn mOff maxB).bulk +
        K_heap * (shcrTotalCost cS cB cH mOn mOff maxB).heap +
        K_q * (shcrTotalCost cS cB cH mOn mOff maxB).q ≤
        K_step * ((1152 * cS) * A * maxB + 850 * B + 5000 * A) +
        K_bulk * ((1152 * cB + 80) * A * maxB + 17 * B * maxB) +
        K_heap * ((1152 * cH + 60) * A * maxB + 600 * B + 5000 * A) +
        K_q * (18 * A) := by
      simpa only [A, B, Nat.mul_assoc] using Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hS hB) hH) hQ
    calc _ ≤ _ := hSum
      _ = _ := hRegroup
      _ ≤ ((k * 978000) * (A * maxB) + (k * 16384) * (B * maxB)) +
          ((k * 2000000000) * B + (k * 128000000000) * A) := by
          rw [Nat.add_assoc ((K_step * (1152 * cS) + K_bulk * (1152 * cB + 80) + K_heap * (1152 * cH + 60)) * (A * maxB) + _)]
          exact Nat.add_le_add
            (Nat.add_le_add (Nat.mul_le_mul_right _ hQuadB) (Nat.mul_le_mul_right _ hOffB))
            (Nat.add_le_add (Nat.mul_le_mul_right _ hOffNoB) (Nat.mul_le_mul_right _ hQuadNoB))
      _ ≤ (2 * k * maxB) * c + (k * 262272) * c := Nat.add_le_add hC1 hC2
  have hTimeEq : (2 * k) * pqxdhTimeH S b b.q_ro T_A nIO =
      (2 * k) * T_A + ((2 * k * maxB) * c + (k * 262272) * c) +
        (k * 10240) * ((b.q_total + 1) * (nIO + 1)) + k * 8192 := by
    simp only [pqxdhTimeH, ramTime, ramTimeK, ramQueryIOK, ramTime0, linkOverhead, c, maxB]
    set IO := (b.q_total + 1) * (nIO + 1)
    have hInner : 4 * (2 ^ 16 * c + 1024 * IO + 1024) + 1024 * IO + c * (nIO + 64) =
        (262144 * c + c * (nIO + 64)) + 5120 * IO + 4096 := by
      rw [Nat.mul_add 4, Nat.mul_add 4,
        show 4 * (2 ^ 16 * c) = 262144 * c from by rw [← Nat.mul_assoc]; rfl,
        show 4 * (1024 * IO) = 4096 * IO from by rw [← Nat.mul_assoc],
        show 5120 * IO = 4096 * IO + 1024 * IO from Nat.add_mul 4096 1024 IO,
        show (4 * 1024 : Nat) = 4096 from rfl]
      ac_rfl
    have hC : 2 * k * (262144 * c + c * (nIO + 64)) = 2 * k * (nIO + 2 ^ 17) * c + k * 262272 * c := by
      rw [Nat.mul_add (2 * k), Nat.mul_add c nIO 64, Nat.mul_add (2 * k),
        Nat.mul_add (2 * k) nIO (2 ^ 17), Nat.add_mul (2 * k * nIO),
        show 2 * k * (262144 * c) = 524288 * (k * c) from by rw [show 524288 = 2 * 262144 from rfl]; ac_rfl,
        show 2 * k * (c * 64) = 128 * (k * c) from by rw [show 128 = 2 * 64 from rfl]; ac_rfl,
        show 2 * k * 2 ^ 17 * c = 262144 * (k * c) from by rw [show 262144 = 2 * 2 ^ 17 from rfl]; ac_rfl,
        show k * 262272 * c = 262272 * (k * c) from by ac_rfl,
        show 2 * k * (c * nIO) = 2 * k * nIO * c from by ac_rfl]
      have hSumC : 524288 * (k * c) + 128 * (k * c) = 262144 * (k * c) + 262272 * (k * c) := by
        rw [← Nat.add_mul, ← Nat.add_mul]
      calc 524288 * (k * c) + (2 * k * nIO * c + 128 * (k * c))
          = 2 * k * nIO * c + (524288 * (k * c) + 128 * (k * c)) := by ac_rfl
        _ = 2 * k * nIO * c + (262144 * (k * c) + 262272 * (k * c)) := by rw [hSumC]
        _ = 2 * k * nIO * c + 262144 * (k * c) + 262272 * (k * c) := by ac_rfl
    have hC0 : 2 * k * 4096 = k * 8192 := by rw [show 8192 = 2 * 4096 from rfl]; ac_rfl
    have hIOEq : 2 * k * (5120 * IO) = k * 10240 * IO := by rw [show 10240 = 2 * 5120 from rfl]; ac_rfl
    have hSplit : T_A + 4 * (2 ^ 16 * c + 1024 * IO + 1024) + 1024 * IO + c * (nIO + 64) =
        T_A + (262144 * c + c * (nIO + 64)) + 5120 * IO + 4096 := by
      rw [Nat.add_assoc T_A, Nat.add_assoc T_A, hInner]; ac_rfl
    rw [hSplit, Nat.mul_add, Nat.mul_add, Nat.mul_add, hC, hIOEq, hC0]
  rw [hTimeEq]
  have hAssoc :
      (2 * k) * T_A + K_step * (shcrTotalCost cS cB cH mOn mOff maxB).steps +
        K_bulk * (shcrTotalCost cS cB cH mOn mOff maxB).bulk +
        K_heap * (shcrTotalCost cS cB cH mOn mOff maxB).heap +
        K_q * (shcrTotalCost cS cB cH mOn mOff maxB).q +
        K_io * ((b.q_total + 1) * (nIO + 1)) + K_const =
      (2 * k) * T_A +
        (K_step * (shcrTotalCost cS cB cH mOn mOff maxB).steps +
         K_bulk * (shcrTotalCost cS cB cH mOn mOff maxB).bulk +
         K_heap * (shcrTotalCost cS cB cH mOn mOff maxB).heap +
         K_q * (shcrTotalCost cS cB cH mOn mOff maxB).q) +
        K_io * ((b.q_total + 1) * (nIO + 1)) + K_const := by ac_rfl
  rw [hAssoc]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hCore _)
    (Nat.mul_le_mul_right _ hIO)) hConst

/-- Generous parametric domination of any weighted linear combination of `shcrTotalCost`
(plus `2 * T_A`, query-I/O overhead, and additive constants) into `2 * pqxdhTimeH S b b.q_ro T_A nIO`. -/
theorem shcrTotalCost_linear_le_two_pqxdhTimeH (S : Setup) (b : QueryBudget) (T_A nIO : Nat)
    {cS cB cH mOn mOff K_step K_bulk K_heap K_q K_io K_const : Nat}
    (hOn : mOn ≤ min b.q_on b.q_total) (hOff : mOff ≤ min b.q_ro b.q_total)
    (hQuadB : K_step * (1152 * cS) + K_bulk * (1152 * cB + 80) + K_heap * (1152 * cH + 60) ≤ 978000)
    (hOffB : K_bulk * 17 ≤ 16384)
    (hOffNoB : K_step * 850 + K_heap * 600 ≤ 2000000000)
    (hQuadNoB : K_step * 5000 + K_heap * 5000 + K_q * 18 ≤ 128000000000)
    (hIO : K_io ≤ 10240) (hConst : K_const ≤ 8192) :
    let tc := shcrTotalCost cS cB cH mOn mOff (nIO + 2 ^ 17)
    2 * T_A + K_step * tc.steps + K_bulk * tc.bulk + K_heap * tc.heap + K_q * tc.q +
      K_io * ((b.q_total + 1) * (nIO + 1)) + K_const ≤
      2 * pqxdhTimeH S b b.q_ro T_A nIO :=
  shcrTotalCost_linear_le_scaled 1 S b T_A nIO hOn hOff hQuadB hOffB hOffNoB hQuadNoB hIO hConst

/-- Generous parametric domination into `16 * pqxdhAddrBudget S b T_A nIO` (8× the `2 * pqxdhTimeH`
headroom). -/
theorem shcrTotalCost_linear_le_16_pqxdhAddrBudget (S : Setup) (b : QueryBudget) (T_A nIO : Nat)
    {cS cB cH mOn mOff K_step K_bulk K_heap K_q K_io K_const : Nat}
    (hOn : mOn ≤ min b.q_on b.q_total) (hOff : mOff ≤ min b.q_ro b.q_total)
    (hQuadB : K_step * (1152 * cS) + K_bulk * (1152 * cB + 80) + K_heap * (1152 * cH + 60) ≤ 7824000)
    (hOffB : K_bulk * 17 ≤ 131072)
    (hOffNoB : K_step * 850 + K_heap * 600 ≤ 16000000000)
    (hQuadNoB : K_step * 5000 + K_heap * 5000 + K_q * 18 ≤ 1024000000000)
    (hIO : K_io ≤ 81920) (hConst : K_const ≤ 65536) :
    let tc := shcrTotalCost cS cB cH mOn mOff (nIO + 2 ^ 17)
    16 * T_A + K_step * tc.steps + K_bulk * tc.bulk + K_heap * tc.heap + K_q * tc.q +
      K_io * ((b.q_total + 1) * (nIO + 1)) + K_const ≤
      16 * pqxdhAddrBudget S b T_A nIO :=
  Nat.le_trans
    (shcrTotalCost_linear_le_scaled 8 S b T_A nIO hOn hOff hQuadB hOffB hOffNoB hQuadNoB hIO hConst)
    (Nat.mul_le_mul_left 16 (pqxdhTimeH_le_pqxdhAddrBudget S b T_A nIO))

/-- Default-constants specialization of `shcrTotalCost_linear_le_two_pqxdhTimeH`
(`cS = cB = cH = 1`, `K_step = 512`, `K_bulk = 128`, `K_heap = 128`, `K_q = 2 ^ 20`). -/
theorem shcrTotalCost_default_le_two_pqxdhTimeH (S : Setup) (b : QueryBudget) (T_A nIO : Nat)
    {mOn mOff : Nat} (hOn : mOn ≤ min b.q_on b.q_total) (hOff : mOff ≤ min b.q_ro b.q_total) :
    let tc := shcrTotalCost 1 1 1 mOn mOff (nIO + 2 ^ 17)
    2 * T_A + 512 * tc.steps + 128 * tc.bulk + 128 * tc.heap + 2 ^ 20 * tc.q +
      10240 * ((b.q_total + 1) * (nIO + 1)) + 8192 ≤
      2 * pqxdhTimeH S b b.q_ro T_A nIO :=
  shcrTotalCost_linear_le_two_pqxdhTimeH S b T_A nIO hOn hOff
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Default-constants specialization of `shcrTotalCost_linear_le_16_pqxdhAddrBudget`
(`cS = cB = cH = 1`, `K_step = 4096`, `K_bulk = 1024`, `K_heap = 1024`, `K_q = 2 ^ 23`). -/
theorem shcrTotalCost_default_le_16_pqxdhAddrBudget (S : Setup) (b : QueryBudget) (T_A nIO : Nat)
    {mOn mOff : Nat} (hOn : mOn ≤ min b.q_on b.q_total) (hOff : mOff ≤ min b.q_ro b.q_total) :
    let tc := shcrTotalCost 1 1 1 mOn mOff (nIO + 2 ^ 17)
    16 * T_A + 4096 * tc.steps + 1024 * tc.bulk + 1024 * tc.heap + 2 ^ 23 * tc.q +
      81920 * ((b.q_total + 1) * (nIO + 1)) + 65536 ≤
      16 * pqxdhAddrBudget S b T_A nIO :=
  shcrTotalCost_linear_le_16_pqxdhAddrBudget S b T_A nIO hOn hOff
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ## 5. Averaging Over `(tb?, sIdx)` (`exists_best_tb_sIdx`) -/

/-- Averaging lemma: there exist fixed parameters `(tb?, sIdx)` whose `KemShCr` advantage is at
least that of the randomized reduction `shcrReductionKeyInd1KeyActive`. -/
theorem exists_best_tb_sIdx (S : Setup) (P : Primitives) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) :
    ∃ (tb? : Option Nat) (sIdx : Nat),
      KemShCr P (shcrReductionKeyInd1KeyActive S b A) ≤
        KemShCr P (shcrReductionKeyInd1KeyActiveAt tb? sIdx S b A) := by
  let n_spk := activeSpkCount S b.q_on
  let n_send := activeSendCount S b.q_on
  let n_prod := n_spk * n_send
  by_cases h0 : n_prod = 0
  · refine ⟨none, b.q_total + 1, le_of_eq ?_⟩
    unfold KemShCr kemShCrExp shcrReductionKeyInd1KeyActive shcrReductionKeyInd1KeyActiveCore
      shcrReductionKeyInd1KeyActiveAt
    dsimp only
    congr 3; funext ⟨pk, sk⟩
    have hProd : activeSpkCount S b.q_on * activeSendCount S b.q_on = 0 := h0
    simp only [hProd, ↓reduceIte, sampleIndexRange, Nat.lt_irrefl, ↓reduceDIte, simulateQ_bind,
      simulateQ_primBaseImpl_embedUnif, pure_bind]
  · have hPos : 0 < n_prod := Nat.pos_of_ne_zero h0
    let _ : NeZero n_prod := ⟨h0⟩
    let expAt : Nat → ProbComp Bool := fun k =>
      kemShCrExp P (shcrReductionKeyInd1KeyActiveAt (some (k / n_send)) (k % n_send) S b A)
    obtain ⟨kMax, _, hkMax⟩ := Finset.exists_max_image Finset.univ
      (fun k : Fin n_prod => 𝒟[expAt k.val] {true}) Finset.univ_nonempty
    refine ⟨some (kMax.val / n_send), kMax.val % n_send, ?_⟩
    have hPull : EvalDistEq
        (kemShCrExp P (shcrReductionKeyInd1KeyActive S b A))
        (($ᵗ (Fin n_prod) : ProbComp (Fin n_prod)) >>= fun k => expAt k.val) := by
      unfold expAt kemShCrExp shcrReductionKeyInd1KeyActive shcrReductionKeyInd1KeyActiveCore
        shcrReductionKeyInd1KeyActiveAt
      dsimp only
      have hProd0 : ¬ (activeSpkCount S b.q_on * activeSendCount S b.q_on = 0) := h0
      have hPos' : 0 < activeSpkCount S b.q_on * activeSendCount S b.q_on := hPos
      have hSamp : simulateQ (primBaseImpl P)
          (embedUnif (sampleIndexRange (activeSpkCount S b.q_on * activeSendCount S b.q_on))) =
          ($ᵗ (Fin n_prod) : ProbComp (Fin n_prod)) >>= fun k => pure k.val := by
        rw [simulateQ_primBaseImpl_embedUnif]
        simp only [sampleIndexRange, hPos', ↓reduceDIte]; rfl
      simp only [simulateQ_bind, hSamp, hProd0, ↓reduceIte, bind_assoc, pure_bind]
      exact OracleComp.EvalDistEq.bind_bind_swap _ _ _
    unfold KemShCr
    rw [EvalDistEq.evalDist_eq hPull]
    exact evalDist_unifFin_bind_le_max expAt kMax fun k => hkMax k (Finset.mem_univ k)

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEquiv
