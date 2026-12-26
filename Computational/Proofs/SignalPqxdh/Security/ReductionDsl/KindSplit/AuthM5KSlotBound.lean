/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotSim -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotCost -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotFix -- proof-setup: allow-public-import
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.EvalDist.Measure

/-!
# Semantic Query Bounds and Clamped Advantage Transfers for `AuthM5KSlot`

Packages `prfCkRecv1KeyKindProg` and `prfMkRecv1KeyKindProg` into `PrfCkAdv` / `PrfMsgKeysAdv`
and proves:
- semantic query-budget compliance (`prfCkRecv1KeyKindAdv_bounded`, `prfMkRecv1KeyKindAdv_bounded`),
- dead-slot clamping advantage inequalities for ALL `P : Primitives`:
  - `prfCkRecv1KeyKind_le`:
    `PrfChainKey P (prfCkRecvReductionAuth1Key S b A) ≤ PrfChainKey P (prfCkRecv1KeyKindAdv S b A)`
  - `prfMkRecv1KeyKind_le`:
    `PrfMsgKeys P (prfMkRecvReductionAuth1Key S b A) ≤ PrfMsgKeys P (prfMkRecv1KeyKindAdv S b A)`
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotBound

open scoped ENNReal BigOperators
open OracleSpec OracleComp
open MeasureTheory (measure_ne_top)
open _root_.SignalPqxdh (Setup QueryBudget Bytes Primitives AuthQuery AuthResponse AuthAdversary
  BoundedAdv PrimBaseSpec prfMsgKeysSpec authSpec isAuthRecvQuery isGameQuery isPrimQuery
  sampleBytes32 PrfCkAdv PrfMsgKeysAdv PrfChainKey PrfMsgKeys prfCkExp prfMsgKeysExp primBaseImpl)
open _root_.SignalPqxdh.Security (primQueryBudget primQ embedUnif embedPrim
  PrimBounded primBounded_pure' primBounded_primQ primBounded_bind_le primBounded_embedUnif)
open _root_.SignalPqxdh.Security.RoKem (sampleIndexRange)
open _root_.Proofs.SignalPqxdh.Security (
  AuthM5SlotState PreparedAuthM5Recv mkChalQ
  runWithPrimStepM5 runWithPrimStepM5_pure runWithPrimStepM5_query_bind_inl runWithPrimStepM5_query_bind_inr
  runWithChalStepM5 runWithChalStepM5_pure runWithChalStepM5_query_bind_inl runWithChalStepM5_query_bind_inr
  primBounded_runWithPrimStepM5 isQueryBoundP_embedPrim_prim isQueryBoundP_embedPrim_right
  isQueryBoundP_runWithChalStepM5_prim isQueryBoundP_runWithChalStepM5_right_pred
  primBounded_stepAuthM5OtherPrim primBounded_prepareAuthM5SendPrim primBounded_finishUnifSendPrim
  primBounded_prepareAuthM5RecvOPKPrim primBounded_prepareAuthM5RecvNoOPKPrim
  primBounded_authM5RecvTag_finishPrim primQueryBudget_ge_m5
  evalSlotTargetForgedPrim evalAuthM5SlotHaltRecvSchedulePrim prfCkRecvStepPrim
  prfCkRecvReductionAuth1Key
  evalSlotTargetForgedChal evalAuthM5SlotHaltRecvScheduleChal prfMkRecvStepChal
  prfMkRecvReductionAuth1Key
  evalDist_bool_coin_eq_abs_sub evalDist_sampleIndexRange_bind_true)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot (
  prfCkRecv1KeyKindProg prfMkRecv1KeyKindProg)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotSim (
  prfCkRecv1KeyKindProg_eval_eq prfMkRecv1KeyKindProg_eval_eq)

/-! ## Section 1: Packaged Reduction Adversaries -/

private theorem isQueryBoundP_bind_le {ι α β : Type} {spec : OracleSpec.{0, 0} ι}
    {p : spec.Domain → Prop} [DecidablePred p]
    {oa : OracleComp spec α} {f : α → OracleComp spec β}
    {n1 n : Nat} (n2 : Nat)
    (h1 : OracleComp.IsQueryBoundP oa p n1)
    (h2 : ∀ x, OracleComp.IsQueryBoundP (f x) p n2)
    (hle : n1 + n2 ≤ n) :
    OracleComp.IsQueryBoundP (oa >>= f) p n :=
  (OracleComp.isQueryBoundP_bind h1 (fun x _ => h2 x)).mono hle

/-- Recv-side `PrfChainKey` adversary backed by `prfCkRecv1KeyKindProg S b`. -/
@[expose] def prfCkRecv1KeyKindAdv (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) : PrfCkAdv where
  dist := fun mkSeed ck1 => (prfCkRecv1KeyKindProg S b).eval (fun _ => A.1.run) (mkSeed, ck1)
  q_prf := 1
  q_prim := primQueryBudget S b

/-- Recv-side `PrfMsgKeys` adversary backed by `prfMkRecv1KeyKindProg S b`. -/
@[expose] def prfMkRecv1KeyKindAdv (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) : PrfMsgKeysAdv where
  run := (prfMkRecv1KeyKindProg S b).eval (fun _ => A.1.run) ()
  q_prf := S.N_recv_tot + 1
  q_prim := primQueryBudget S b

/-! ## Section 2: Semantic Query-Bound Compliance -/

private theorem primBounded_evalSlotTargetForgedPrim {S : Setup} (mkSeed : Bytes)
    (drKey : _root_.SignalPqxdh.DRKey) (p : PreparedAuthM5Recv S) :
    PrimBounded (evalSlotTargetForgedPrim mkSeed drKey p) 3 := by
  unfold evalSlotTargetForgedPrim
  refine primBounded_bind_le 2 (primBounded_primQ _) (fun sp? => ?_) (by omega)
  cases sp? with
  | none => exact (primBounded_pure' : PrimBounded _ 0).mono (by omega)
  | some sp =>
    rcases sp with ⟨_, _⟩; dsimp only
    refine primBounded_bind_le 1 (primBounded_primQ _) (fun _ => ?_) (by omega)
    exact primBounded_bind_le 0 (primBounded_primQ _) (fun _ => primBounded_pure') (by omega)

private theorem primBounded_evalAuthM5SlotHaltRecvSchedulePrim {S : Setup} (cSlot : ℕ)
    (mkSeedChal : Bytes) (sSt : AuthM5SlotState S) (p : PreparedAuthM5Recv S) :
    PrimBounded (evalAuthM5SlotHaltRecvSchedulePrim cSlot mkSeedChal sSt p) 5 := by
  unfold evalAuthM5SlotHaltRecvSchedulePrim; dsimp only
  cases p.matchedSess? with
  | some s =>
    dsimp only; cases p.sameEph
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · split
        · exact primBounded_bind_le 0 (primBounded_evalSlotTargetForgedPrim _ _ _)
            (fun _ => primBounded_pure') (by omega)
        · exact primBounded_bind_le 0 (primBounded_embedUnif _ 0) (fun _ => primBounded_pure') (by omega)
      · split
        · refine primBounded_bind_le 3 (primBounded_embedUnif _ 0) (fun _ => ?_) (by omega)
          exact primBounded_bind_le 0 (primBounded_evalSlotTargetForgedPrim _ _ _)
            (fun _ => primBounded_pure') (by omega)
        · exact primBounded_bind_le 0 (primBounded_embedUnif _ 0) (fun _ => primBounded_pure') (by omega)
    · simp only [↓reduceIte]
      refine primBounded_bind_le 0 (primBounded_primQ _) (fun sp? => ?_) (by omega)
      cases sp? with
      | none => exact primBounded_pure'
      | some sp => rcases sp with ⟨_, _⟩; dsimp only; split_ifs <;> exact primBounded_pure'
  | none =>
    dsimp only
    refine primBounded_bind_le 5 (primBounded_embedUnif _ 0) (fun dkp => ?_) (by omega)
    rcases dkp with ⟨drKey, roCache'⟩; dsimp only
    cases p.isUncorruptedHonestSender
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · exact (primBounded_pure' : PrimBounded _ 0).mono (by omega)
      · refine primBounded_bind_le 5 (primBounded_embedUnif _ 0) (fun rkp => ?_) (by omega)
        rcases rkp with ⟨⟨rk1, ck1_0⟩, rootRoCache'⟩; dsimp only
        refine primBounded_bind_le 4 (primBounded_primQ _) (fun _ => ?_) (by omega)
        refine primBounded_bind_le 3 (primBounded_primQ _) (fun _ => ?_) (by omega)
        refine primBounded_bind_le 2 (primBounded_primQ _) (fun sp? => ?_) (by omega)
        cases sp? with
        | none => exact (primBounded_pure' : PrimBounded _ 0).mono (by omega)
        | some sp =>
          rcases sp with ⟨_, _⟩; dsimp only
          refine primBounded_bind_le 1 (primBounded_primQ _) (fun _ => ?_) (by omega)
          exact primBounded_bind_le 0 (primBounded_primQ _)
            (fun r => by cases r <;> exact primBounded_pure') (by omega)
    · simp only [↓reduceIte]
      split
      · exact primBounded_bind_le 0 (primBounded_embedUnif _ 0) (fun _ => primBounded_pure') (by omega)
      · split
        · split
          · exact primBounded_bind_le 0 (primBounded_evalSlotTargetForgedPrim _ _ _)
              (fun _ => primBounded_pure') (by omega)
          · exact primBounded_bind_le 0 (primBounded_embedUnif _ 0) (fun _ => primBounded_pure') (by omega)
        · split
          · refine primBounded_bind_le 3 (primBounded_embedUnif _ 0) (fun _ => ?_) (by omega)
            exact primBounded_bind_le 0 (primBounded_evalSlotTargetForgedPrim _ _ _)
              (fun _ => primBounded_pure') (by omega)
          · exact primBounded_bind_le 0 (primBounded_embedUnif _ 0) (fun _ => primBounded_pure') (by omega)

private theorem primBounded_prfCkRecvStepPrim (S : Setup) (cSlot : ℕ) (mkSeedChal : Bytes)
    (q : AuthQuery S) (sSt : AuthM5SlotState S) :
    PrimBounded (prfCkRecvStepPrim S cSlot mkSeedChal q sSt) (S.N_dh * 26 + 18) := by
  unfold prfCkRecvStepPrim
  split; · exact primBounded_pure'
  cases q with
  | sendOPK u i bundle m0 m1 =>
    dsimp only; split; · exact primBounded_pure'
    refine primBounded_bind_le 5
      (primBounded_prepareAuthM5SendPrim false false S (.sendOPK u i) u bundle m0 m1 sSt.mst)
      (fun p? => ?_) (by omega)
    cases p? with
    | none => exact primBounded_pure'
    | some p =>
      dsimp only; split; · exact primBounded_pure'
      exact primBounded_bind_le 0 (primBounded_finishUnifSendPrim p sSt.mst sSt.nonB2RootKeys)
        (fun _ => primBounded_pure') (by omega)
  | sendNoOPK u i bundle m0 m1 =>
    dsimp only; split; · exact primBounded_pure'
    refine primBounded_bind_le 5
      (primBounded_prepareAuthM5SendPrim false false S (.sendNoOPK u i) u bundle m0 m1 sSt.mst)
      (fun p? => ?_) (by omega)
    cases p? with
    | none => exact primBounded_pure'
    | some p =>
      dsimp only; split; · exact primBounded_pure'
      exact primBounded_bind_le 0 (primBounded_finishUnifSendPrim p sSt.mst sSt.nonB2RootKeys)
        (fun _ => primBounded_pure') (by omega)
  | recvOPK k j o msg =>
    dsimp only
    refine primBounded_bind_le (S.N_dh * 12 + 5)
      (primBounded_prepareAuthM5RecvOPKPrim false S k j o msg sSt.mst) (fun p? => ?_) (by omega)
    cases p? with
    | none => exact primBounded_pure'
    | some p =>
      dsimp only
      refine primBounded_bind_le (S.N_dh * 12)
        (primBounded_evalAuthM5SlotHaltRecvSchedulePrim cSlot mkSeedChal sSt p)
        (fun res? => ?_) (by omega)
      cases res? with
      | none => exact primBounded_pure'
      | some r =>
        rcases r with ⟨schedRes, _, _, _, _, _, _⟩; dsimp only
        exact primBounded_bind_le 0 (primBounded_authM5RecvTag_finishPrim false p.tag schedRes)
          (fun _ => primBounded_pure') (by omega)
  | recvNoOPK k j l msg =>
    dsimp only
    refine primBounded_bind_le (S.N_dh * 12 + 5)
      (primBounded_prepareAuthM5RecvNoOPKPrim false S k j l msg sSt.mst) (fun p? => ?_) (by omega)
    cases p? with
    | none => exact primBounded_pure'
    | some p =>
      dsimp only
      refine primBounded_bind_le (S.N_dh * 12)
        (primBounded_evalAuthM5SlotHaltRecvSchedulePrim cSlot mkSeedChal sSt p)
        (fun res? => ?_) (by omega)
      cases res? with
      | none => exact primBounded_pure'
      | some r =>
        rcases r with ⟨schedRes, _, _, _, _, _, _⟩; dsimp only
        exact primBounded_bind_le 0 (primBounded_authM5RecvTag_finishPrim false p.tag schedRes)
          (fun _ => primBounded_pure') (by omega)
  | roRootQuery rk dh =>
    dsimp only; split; · exact primBounded_pure'
    exact primBounded_bind_le 0 (primBounded_stepAuthM5OtherPrim false S (.roRootQuery rk dh) sSt.mst)
      (fun _ => primBounded_pure') (by omega)
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | revealDhSecrets =>
    dsimp only
    exact primBounded_bind_le 0 (primBounded_stepAuthM5OtherPrim false S _ sSt.mst)
      (fun _ => primBounded_pure') (by omega)

/-- Semantic query-budget compliance for `prfCkRecv1KeyKindAdv S b A`. -/
theorem prfCkRecv1KeyKindAdv_bounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    (prfCkRecv1KeyKindAdv S b A).Bounded := by
  intro mkSeedChal ck1Chal
  change PrimBounded ((prfCkRecv1KeyKindProg S b).eval (fun _ => A.1.run) (mkSeedChal, ck1Chal))
    (primQueryBudget S b)
  rw [prfCkRecv1KeyKindProg_eval_eq S b A mkSeedChal ck1Chal]
  refine primBounded_bind_le (primQueryBudget S b) (primBounded_embedUnif _ 0) (fun cSlot => ?_) (by omega)
  refine primBounded_bind_le (primQueryBudget S b) (primBounded_embedUnif _ 0) (fun secb => ?_) (by omega)
  exact primBounded_bind_le 0
    (primBounded_runWithPrimStepM5 (prfCkRecvStepPrim S cSlot mkSeedChal)
      (S.N_dh * 26 + 18) (primBounded_prfCkRecvStepPrim S cSlot mkSeedChal)
      A.1.run b.q_total A.2.2.2.2.2.1 (AuthM5SlotState.empty S secb))
    (fun _ => primBounded_pure') (by have := primQueryBudget_ge_m5 S b; omega)

private theorem isQueryBoundP_mkChalQ_prim (salt : List.Vector UInt8 32) :
    OracleComp.IsQueryBoundP (mkChalQ salt) (fun q => isPrimQuery q = true) 0 := by
  unfold mkChalQ
  change OracleComp.IsQueryBoundP
    (liftM (OracleSpec.query (spec := PrimBaseSpec + prfMsgKeysSpec) (Sum.inr (.derive salt))) >>= pure)
    (fun q => isPrimQuery q = true) 0
  rw [isQueryBoundP_query_bind_iff]
  exact ⟨Or.inl (by simp [isPrimQuery]), fun _ => OracleComp.isQueryBoundP_pure _ _ 0⟩

private theorem isQueryBoundP_mkChalQ_right (salt : List.Vector UInt8 32) :
    OracleComp.IsQueryBoundP (mkChalQ salt) (fun q => q.isRight = true) 1 := by
  unfold mkChalQ
  change OracleComp.IsQueryBoundP
    (liftM (OracleSpec.query (spec := PrimBaseSpec + prfMsgKeysSpec) (Sum.inr (.derive salt))) >>= pure)
    (fun q => Sum.isRight q = true) 1
  rw [isQueryBoundP_query_bind_iff]
  exact ⟨Or.inr (by omega), fun _ => OracleComp.isQueryBoundP_pure _ _ 0⟩

private theorem isQueryBoundP_evalSlotTargetForgedChal_prim {S : Setup}
    (drKey : _root_.SignalPqxdh.DRKey) (p : PreparedAuthM5Recv S) :
    OracleComp.IsQueryBoundP (evalSlotTargetForgedChal drKey p)
      (fun q => isPrimQuery q = true) 2 := by
  unfold evalSlotTargetForgedChal
  refine isQueryBoundP_bind_le 1 (isQueryBoundP_embedPrim_prim (primBounded_primQ _)) (fun sp? => ?_) (by omega)
  cases sp? with
  | none => exact (OracleComp.isQueryBoundP_pure _ _ 0).mono (by omega)
  | some sp =>
    rcases sp with ⟨_, _⟩; dsimp only
    refine isQueryBoundP_bind_le 1 (isQueryBoundP_mkChalQ_prim _) (fun _ => ?_) (by omega)
    exact isQueryBoundP_bind_le 0 (isQueryBoundP_embedPrim_prim (primBounded_primQ _))
      (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega)

private theorem isQueryBoundP_evalSlotTargetForgedChal_right {S : Setup}
    (drKey : _root_.SignalPqxdh.DRKey) (p : PreparedAuthM5Recv S) :
    OracleComp.IsQueryBoundP (evalSlotTargetForgedChal drKey p)
      (fun q => q.isRight = true) 1 := by
  unfold evalSlotTargetForgedChal
  refine isQueryBoundP_bind_le 1 (isQueryBoundP_embedPrim_right _) (fun sp? => ?_) (by omega)
  cases sp? with
  | none => exact (OracleComp.isQueryBoundP_pure _ _ 0).mono (by omega)
  | some sp =>
    rcases sp with ⟨_, _⟩; dsimp only
    refine isQueryBoundP_bind_le 0 (isQueryBoundP_mkChalQ_right _) (fun _ => ?_) (by omega)
    exact isQueryBoundP_bind_le 0 (isQueryBoundP_embedPrim_right _)
      (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega)

private theorem isQueryBoundP_evalAuthM5SlotHaltRecvScheduleChal_prim {S : Setup} (cSlot : ℕ)
    (sSt : AuthM5SlotState S) (p : PreparedAuthM5Recv S) :
    OracleComp.IsQueryBoundP (evalAuthM5SlotHaltRecvScheduleChal cSlot sSt p)
      (fun q => isPrimQuery q = true) 5 := by
  unfold evalAuthM5SlotHaltRecvScheduleChal; dsimp only
  cases p.matchedSess? with
  | some s =>
    dsimp only; cases p.sameEph
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · split
        · exact isQueryBoundP_bind_le 0 (isQueryBoundP_evalSlotTargetForgedChal_prim _ _)
            (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega)
        · exact isQueryBoundP_bind_le 0 (isQueryBoundP_embedPrim_prim (primBounded_embedUnif _ 0))
            (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega)
      · split
        · refine isQueryBoundP_bind_le 2 (isQueryBoundP_embedPrim_prim (primBounded_embedUnif _ 0))
            (fun _ => ?_) (by omega)
          exact isQueryBoundP_bind_le 0 (isQueryBoundP_evalSlotTargetForgedChal_prim _ _)
            (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega)
        · exact isQueryBoundP_bind_le 0 (isQueryBoundP_embedPrim_prim (primBounded_embedUnif _ 0))
            (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega)
    · simp only [↓reduceIte]
      refine isQueryBoundP_bind_le 0 (isQueryBoundP_embedPrim_prim (primBounded_primQ _))
        (fun sp? => ?_) (by omega)
      cases sp? with
      | none => exact OracleComp.isQueryBoundP_pure _ _ 0
      | some sp => rcases sp with ⟨_, _⟩; dsimp only; split_ifs <;> exact OracleComp.isQueryBoundP_pure _ _ 0
  | none =>
    dsimp only
    refine isQueryBoundP_bind_le 5 (isQueryBoundP_embedPrim_prim (primBounded_embedUnif _ 0))
      (fun dkp => ?_) (by omega)
    rcases dkp with ⟨drKey, roCache'⟩; dsimp only
    cases p.isUncorruptedHonestSender
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · exact (OracleComp.isQueryBoundP_pure _ _ 0).mono (by omega)
      · refine isQueryBoundP_bind_le 5 (isQueryBoundP_embedPrim_prim (primBounded_embedUnif _ 0))
          (fun rkp => ?_) (by omega)
        rcases rkp with ⟨⟨rk1, ck1_0⟩, rootRoCache'⟩; dsimp only
        refine isQueryBoundP_bind_le 4 (isQueryBoundP_embedPrim_prim (primBounded_primQ _)) (fun _ => ?_) (by omega)
        refine isQueryBoundP_bind_le 3 (isQueryBoundP_embedPrim_prim (primBounded_primQ _)) (fun _ => ?_) (by omega)
        refine isQueryBoundP_bind_le 2 (isQueryBoundP_embedPrim_prim (primBounded_primQ _)) (fun sp? => ?_) (by omega)
        cases sp? with
        | none => exact (OracleComp.isQueryBoundP_pure _ _ 0).mono (by omega)
        | some sp =>
          rcases sp with ⟨_, _⟩; dsimp only
          refine isQueryBoundP_bind_le 1 (isQueryBoundP_embedPrim_prim (primBounded_primQ _)) (fun _ => ?_) (by omega)
          exact isQueryBoundP_bind_le 0 (isQueryBoundP_embedPrim_prim (primBounded_primQ _))
            (fun r => by cases r <;> exact OracleComp.isQueryBoundP_pure _ _ 0) (by omega)
    · simp only [↓reduceIte]
      split
      · exact isQueryBoundP_bind_le 0 (isQueryBoundP_embedPrim_prim (primBounded_embedUnif _ 0))
          (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega)
      · split
        · split
          · exact isQueryBoundP_bind_le 0 (isQueryBoundP_evalSlotTargetForgedChal_prim _ _)
              (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega)
          · exact isQueryBoundP_bind_le 0 (isQueryBoundP_embedPrim_prim (primBounded_embedUnif _ 0))
              (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega)
        · split
          · refine isQueryBoundP_bind_le 2 (isQueryBoundP_embedPrim_prim (primBounded_embedUnif _ 0))
              (fun _ => ?_) (by omega)
            exact isQueryBoundP_bind_le 0 (isQueryBoundP_evalSlotTargetForgedChal_prim _ _)
              (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega)
          · exact isQueryBoundP_bind_le 0 (isQueryBoundP_embedPrim_prim (primBounded_embedUnif _ 0))
              (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega)

private theorem isQueryBoundP_evalAuthM5SlotHaltRecvScheduleChal_right {S : Setup} (cSlot : ℕ)
    (sSt : AuthM5SlotState S) (p : PreparedAuthM5Recv S) :
    OracleComp.IsQueryBoundP (evalAuthM5SlotHaltRecvScheduleChal cSlot sSt p)
      (fun q => q.isRight = true) 1 := by
  unfold evalAuthM5SlotHaltRecvScheduleChal; dsimp only
  cases p.matchedSess? with
  | some s =>
    dsimp only; cases p.sameEph
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · split
        · exact isQueryBoundP_bind_le 0 (isQueryBoundP_evalSlotTargetForgedChal_right _ _)
            (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega)
        · exact isQueryBoundP_bind_le 0 (isQueryBoundP_embedPrim_right _)
            (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega)
      · split
        · refine isQueryBoundP_bind_le 1 (isQueryBoundP_embedPrim_right _) (fun _ => ?_) (by omega)
          exact isQueryBoundP_bind_le 0 (isQueryBoundP_evalSlotTargetForgedChal_right _ _)
            (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega)
        · exact isQueryBoundP_bind_le 0 (isQueryBoundP_embedPrim_right _)
            (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega)
    · simp only [↓reduceIte]
      refine isQueryBoundP_bind_le 0 (isQueryBoundP_embedPrim_right _) (fun sp? => ?_) (by omega)
      cases sp? with
      | none => exact OracleComp.isQueryBoundP_pure _ _ 0
      | some sp => rcases sp with ⟨_, _⟩; dsimp only; split_ifs <;> exact OracleComp.isQueryBoundP_pure _ _ 0
  | none =>
    dsimp only
    refine isQueryBoundP_bind_le 1 (isQueryBoundP_embedPrim_right _) (fun dkp => ?_) (by omega)
    rcases dkp with ⟨drKey, roCache'⟩; dsimp only
    cases p.isUncorruptedHonestSender
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · exact (OracleComp.isQueryBoundP_pure _ _ 0).mono (by omega)
      · refine isQueryBoundP_bind_le 0 (isQueryBoundP_embedPrim_right _) (fun rkp => ?_) (by omega)
        rcases rkp with ⟨⟨_, _⟩, _⟩; dsimp only
        refine isQueryBoundP_bind_le 0 (isQueryBoundP_embedPrim_right _) (fun _ => ?_) (by omega)
        refine isQueryBoundP_bind_le 0 (isQueryBoundP_embedPrim_right _) (fun _ => ?_) (by omega)
        refine isQueryBoundP_bind_le 0 (isQueryBoundP_embedPrim_right _) (fun sp? => ?_) (by omega)
        cases sp? with
        | none => exact OracleComp.isQueryBoundP_pure _ _ 0
        | some sp =>
          rcases sp with ⟨_, _⟩; dsimp only
          refine isQueryBoundP_bind_le 0 (isQueryBoundP_embedPrim_right _) (fun _ => ?_) (by omega)
          exact isQueryBoundP_bind_le 0 (isQueryBoundP_embedPrim_right _)
            (fun r => by cases r <;> exact OracleComp.isQueryBoundP_pure _ _ 0) (by omega)
    · simp only [↓reduceIte]
      split
      · exact isQueryBoundP_bind_le 0 (isQueryBoundP_embedPrim_right _)
          (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega)
      · split
        · split
          · exact isQueryBoundP_bind_le 0 (isQueryBoundP_evalSlotTargetForgedChal_right _ _)
              (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega)
          · exact isQueryBoundP_bind_le 0 (isQueryBoundP_embedPrim_right _)
              (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega)
        · split
          · refine isQueryBoundP_bind_le 1 (isQueryBoundP_embedPrim_right _) (fun _ => ?_) (by omega)
            exact isQueryBoundP_bind_le 0 (isQueryBoundP_evalSlotTargetForgedChal_right _ _)
              (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega)
          · exact isQueryBoundP_bind_le 0 (isQueryBoundP_embedPrim_right _)
              (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega)

private theorem isQueryBoundP_prfMkRecvStepChal_prim (S : Setup) (cSlot : ℕ)
    (q : AuthQuery S) (sSt : AuthM5SlotState S) :
    OracleComp.IsQueryBoundP (prfMkRecvStepChal S cSlot q sSt)
      (fun q => isPrimQuery q = true) (S.N_dh * 26 + 18) := by
  unfold prfMkRecvStepChal
  split; · exact (OracleComp.isQueryBoundP_pure _ _ 0).mono (by omega)
  cases q with
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    dsimp only; split; · exact (OracleComp.isQueryBoundP_pure _ _ 0).mono (by omega)
    refine isQueryBoundP_bind_le 5
      (isQueryBoundP_embedPrim_prim (primBounded_prepareAuthM5SendPrim false false S _ u bundle m0 m1 sSt.mst))
      (fun p? => ?_) (by omega)
    cases p? with
    | none => exact (OracleComp.isQueryBoundP_pure _ _ 0).mono (by omega)
    | some p =>
      dsimp only; split; · exact (OracleComp.isQueryBoundP_pure _ _ 0).mono (by omega)
      exact isQueryBoundP_bind_le 0
        (isQueryBoundP_embedPrim_prim (primBounded_finishUnifSendPrim p sSt.mst sSt.nonB2RootKeys))
        (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega)
  | recvOPK k j o msg =>
    dsimp only
    refine isQueryBoundP_bind_le (S.N_dh * 12 + 5)
      (isQueryBoundP_embedPrim_prim (primBounded_prepareAuthM5RecvOPKPrim false S k j o msg sSt.mst))
      (fun p? => ?_) (by omega)
    cases p? with
    | none => exact (OracleComp.isQueryBoundP_pure _ _ 0).mono (by omega)
    | some p =>
      dsimp only
      refine isQueryBoundP_bind_le (S.N_dh * 12)
        (isQueryBoundP_evalAuthM5SlotHaltRecvScheduleChal_prim cSlot sSt p) (fun res? => ?_) (by omega)
      cases res? with
      | none => exact (OracleComp.isQueryBoundP_pure _ _ 0).mono (by omega)
      | some r =>
        rcases r with ⟨schedRes, _, _, _, _, _, _⟩; dsimp only
        exact isQueryBoundP_bind_le 0
          (isQueryBoundP_embedPrim_prim (primBounded_authM5RecvTag_finishPrim false p.tag schedRes))
          (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega)
  | recvNoOPK k j l msg =>
    dsimp only
    refine isQueryBoundP_bind_le (S.N_dh * 12 + 5)
      (isQueryBoundP_embedPrim_prim (primBounded_prepareAuthM5RecvNoOPKPrim false S k j l msg sSt.mst))
      (fun p? => ?_) (by omega)
    cases p? with
    | none => exact (OracleComp.isQueryBoundP_pure _ _ 0).mono (by omega)
    | some p =>
      dsimp only
      refine isQueryBoundP_bind_le (S.N_dh * 12)
        (isQueryBoundP_evalAuthM5SlotHaltRecvScheduleChal_prim cSlot sSt p) (fun res? => ?_) (by omega)
      cases res? with
      | none => exact (OracleComp.isQueryBoundP_pure _ _ 0).mono (by omega)
      | some r =>
        rcases r with ⟨schedRes, _, _, _, _, _, _⟩; dsimp only
        exact isQueryBoundP_bind_le 0
          (isQueryBoundP_embedPrim_prim (primBounded_authM5RecvTag_finishPrim false p.tag schedRes))
          (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega)
  | roRootQuery rk dh =>
    dsimp only; split; · exact (OracleComp.isQueryBoundP_pure _ _ 0).mono (by omega)
    exact isQueryBoundP_bind_le 0
      (isQueryBoundP_embedPrim_prim (primBounded_stepAuthM5OtherPrim false S (.roRootQuery rk dh) sSt.mst))
      (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega)
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | revealDhSecrets =>
    dsimp only
    exact isQueryBoundP_bind_le 0
      (isQueryBoundP_embedPrim_prim (primBounded_stepAuthM5OtherPrim false S _ sSt.mst))
      (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega)

/-- Semantic query-budget compliance for `prfMkRecv1KeyKindAdv S b A`. -/
theorem prfMkRecv1KeyKindAdv_bounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    (prfMkRecv1KeyKindAdv S b A).Bounded := by
  unfold PrfMsgKeysAdv.Bounded prfMkRecv1KeyKindAdv; dsimp only
  rw [prfMkRecv1KeyKindProg_eval_eq S b A]
  constructor
  · refine isQueryBoundP_bind_le (S.N_recv_tot + 1) (isQueryBoundP_embedPrim_right _) (fun cSlot => ?_) (by omega)
    refine isQueryBoundP_bind_le (S.N_recv_tot + 1) (isQueryBoundP_embedPrim_right _) (fun secb => ?_) (by omega)
    refine isQueryBoundP_bind_le 0
      (isQueryBoundP_runWithChalStepM5_right_pred (prfMkRecvStepChal S cSlot) isAuthRecvQuery
        (fun q sSt hR => by
          unfold prfMkRecvStepChal; split; · exact (OracleComp.isQueryBoundP_pure _ _ 0).mono (by omega)
          cases q with
          | recvOPK k j o msg | recvNoOPK k j l msg =>
            dsimp only
            refine isQueryBoundP_bind_le 1 (isQueryBoundP_embedPrim_right _) (fun p? => ?_) (by omega)
            cases p? with
            | none => exact (OracleComp.isQueryBoundP_pure _ _ 0).mono (by omega)
            | some p =>
              refine isQueryBoundP_bind_le 0 (isQueryBoundP_evalAuthM5SlotHaltRecvScheduleChal_right cSlot sSt p)
                (fun res? => ?_) (by omega)
              cases res? with
              | none => exact OracleComp.isQueryBoundP_pure _ _ 0
              | some r =>
                rcases r with ⟨_, _, _, _, _, _, _⟩; dsimp only
                exact isQueryBoundP_bind_le 0 (isQueryBoundP_embedPrim_right _)
                  (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega)
          | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ | initPrin _ | corruptIK _ | genSPK _ _
          | genOPK _ _ _ | registerKey _ | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
            exact False.elim hR)
        (fun q sSt hNR => by
          unfold prfMkRecvStepChal; split; · exact OracleComp.isQueryBoundP_pure _ _ 0
          cases q with
          | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact False.elim (hNR trivial)
          | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
            dsimp only; split; · exact OracleComp.isQueryBoundP_pure _ _ 0
            refine isQueryBoundP_bind_le 0 (isQueryBoundP_embedPrim_right _) (fun p? => ?_) (by omega)
            cases p? with
            | none => exact OracleComp.isQueryBoundP_pure _ _ 0
            | some p =>
              dsimp only; split; · exact OracleComp.isQueryBoundP_pure _ _ 0
              exact isQueryBoundP_bind_le 0 (isQueryBoundP_embedPrim_right _)
                (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega)
          | roRootQuery _ _ =>
            dsimp only; split; · exact OracleComp.isQueryBoundP_pure _ _ 0
            exact isQueryBoundP_bind_le 0 (isQueryBoundP_embedPrim_right _)
              (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega)
          | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
          | roQuery _ | revealDhSecrets =>
            exact isQueryBoundP_bind_le 0 (isQueryBoundP_embedPrim_right _)
              (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega))
        A.1.run S.N_recv_tot A.2.2.2.1 (AuthM5SlotState.empty S secb))
      (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega)
  · refine isQueryBoundP_bind_le (primQueryBudget S b)
      (isQueryBoundP_embedPrim_prim (primBounded_embedUnif _ 0)) (fun cSlot => ?_) (by omega)
    refine isQueryBoundP_bind_le (primQueryBudget S b)
      (isQueryBoundP_embedPrim_prim (primBounded_embedUnif _ 0)) (fun secb => ?_) (by omega)
    exact isQueryBoundP_bind_le 0
      (isQueryBoundP_runWithChalStepM5_prim (prfMkRecvStepChal S cSlot) (S.N_dh * 26 + 18)
        (isQueryBoundP_prfMkRecvStepChal_prim S cSlot)
        A.1.run b.q_total A.2.2.2.2.2.1 (AuthM5SlotState.empty S secb))
      (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by have := primQueryBudget_ge_m5 S b; omega)

/-! ## Section 3: Dead-Slot Invariants (`cSlot ≥ b.q_total`) -/

private theorem evalAuthM5SlotHaltRecvSchedulePrim_dead_slot {S : Setup} (cSlot : ℕ)
    (mkSeedChal : Bytes) (sSt : AuthM5SlotState S) (p : PreparedAuthM5Recv S)
    (hLt : sSt.bornKeys.length < cSlot) (hTk : sSt.targetKey? = none)
    {r : _root_.Proofs.SignalPqxdh.Security.AuthM5RecvScheduleRes S × List Bytes ×
      List (_root_.Proofs.SignalPqxdh.Security.BKey S) ×
      Option (_root_.Proofs.SignalPqxdh.Security.BKey S) × Option Bytes ×
      List (List.Vector UInt8 32 × _root_.SignalPqxdh.MessageKeys) × Bool}
    (hr : some r ∈ support (evalAuthM5SlotHaltRecvSchedulePrim cSlot mkSeedChal sSt p)) :
    r.2.2.1.length ≤ sSt.bornKeys.length + 1 ∧ r.2.2.2.1 = none ∧ r.2.2.2.2.2.2 = false := by
  have hNeC : (sSt.bornKeys.length == cSlot) = false := beq_eq_false_iff_ne.mpr (by omega)
  have hNoneBeq : ∀ bk : _root_.Proofs.SignalPqxdh.Security.BKey S,
      ((none : Option (_root_.Proofs.SignalPqxdh.Security.BKey S)) == some bk) = false :=
    fun _ => rfl
  unfold evalAuthM5SlotHaltRecvSchedulePrim at hr; dsimp only at hr
  cases hM : p.matchedSess? with
  | some s =>
    rw [hM] at hr; dsimp only at hr
    cases hEph : p.sameEph with
    | true =>
      rw [hEph] at hr; simp only [↓reduceIte, mem_support_bind_iff] at hr
      rcases hr with ⟨sp?, _, hr⟩
      cases sp? with
      | none =>
        rw [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hr; subst hr
        exact ⟨Nat.le_succ _, hTk, rfl⟩
      | some sp =>
        rcases sp with ⟨_, _⟩; dsimp only at hr
        split_ifs at hr <;>
          (rw [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hr; subst hr;
           exact ⟨Nat.le_succ _, hTk, rfl⟩)
    | false =>
      rw [hEph] at hr
      simp only [Bool.false_eq_true, ↓reduceIte, hTk, hNoneBeq, hNeC] at hr
      split_ifs at hr
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Option.some.injEq] at hr
        rcases hr with ⟨_, _, rfl⟩; exact ⟨Nat.le_succ _, rfl, rfl⟩
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Option.some.injEq] at hr
        rcases hr with ⟨_, _, rfl⟩; exact ⟨le_refl _, rfl, rfl⟩
  | none =>
    rw [hM] at hr; dsimp only at hr
    rw [mem_support_bind_iff] at hr; rcases hr with ⟨⟨drKey, roCache'⟩, _, hr⟩
    cases hU : p.isUncorruptedHonestSender with
    | true =>
      rw [hU] at hr
      simp only [↓reduceIte, hTk, hNoneBeq, hNeC, Bool.false_eq_true] at hr
      split_ifs at hr
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Option.some.injEq] at hr
        rcases hr with ⟨_, _, rfl⟩; exact ⟨Nat.le_succ _, rfl, rfl⟩
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Option.some.injEq] at hr
        rcases hr with ⟨_, _, rfl⟩; exact ⟨Nat.le_succ _, rfl, rfl⟩
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Option.some.injEq] at hr
        rcases hr with ⟨_, _, rfl⟩; exact ⟨le_refl _, rfl, rfl⟩
    | false =>
      rw [hU] at hr
      simp only [Bool.false_eq_true, ↓reduceIte, hTk,
        _root_.Proofs.SignalPqxdh.Security.isTargetB2RootKey] at hr
      simp only [mem_support_bind_iff] at hr
      rcases hr with ⟨_, _, _, _, _, _, sp?, _, hr⟩
      cases sp? with
      | none =>
        rw [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hr; subst hr
        exact ⟨Nat.le_succ _, rfl, rfl⟩
      | some sp =>
        simp only [mem_support_bind_iff] at hr
        rcases hr with ⟨_, _, dec?, _, hr⟩
        cases dec? <;>
          (rw [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hr; subst hr;
           exact ⟨Nat.le_succ _, rfl, rfl⟩)

private theorem prfCkRecvStepPrim_dead_slot {S : Setup} (cSlot : ℕ) (mkSeedChal : Bytes)
    (q : AuthQuery S) (sSt : AuthM5SlotState S)
    (hLt : sSt.bornKeys.length < cSlot) (hTk : sSt.targetKey? = none) (hF : sSt.forgedSlot = false)
    {p : AuthResponse × AuthM5SlotState S}
    (hp : p ∈ support (prfCkRecvStepPrim S cSlot mkSeedChal q sSt)) :
    p.2.bornKeys.length ≤ sSt.bornKeys.length + 1 ∧ p.2.targetKey? = none ∧ p.2.forgedSlot = false := by
  unfold prfCkRecvStepPrim at hp
  split_ifs at hp
  · rw [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact ⟨Nat.le_succ _, hTk, hF⟩
  · cases q with
    | sendOPK u i bu m0 m1 | sendNoOPK u i bu m0 m1 =>
      dsimp only at hp; split_ifs at hp
      · rw [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact ⟨Nat.le_succ _, hTk, hF⟩
      · rw [mem_support_bind_iff] at hp; rcases hp with ⟨p?, _, hp⟩
        cases p? with
        | none => rw [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact ⟨Nat.le_succ _, hTk, hF⟩
        | some pv =>
          dsimp only at hp; split_ifs at hp
          · rw [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact ⟨Nat.le_succ _, hTk, hF⟩
          · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
            rcases hp with ⟨_, _, rfl⟩; exact ⟨Nat.le_succ _, hTk, hF⟩
    | recvOPK k j o msg | recvNoOPK k j l msg =>
      dsimp only at hp
      rw [mem_support_bind_iff] at hp; rcases hp with ⟨p?, _, hp⟩
      cases p? with
      | none => rw [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact ⟨Nat.le_succ _, hTk, hF⟩
      | some pv =>
        rw [mem_support_bind_iff] at hp; rcases hp with ⟨res?, hres?, hp⟩
        cases res? with
        | none => rw [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact ⟨Nat.le_succ _, hTk, hF⟩
        | some r =>
          rcases r with ⟨schedRes, nonB2', born', tk', ms', mkc', fS⟩
          obtain ⟨hBorn, hTk', hFS⟩ :=
            evalAuthM5SlotHaltRecvSchedulePrim_dead_slot cSlot mkSeedChal sSt pv hLt hTk hres?
          dsimp only at hBorn hTk' hFS
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
          rcases hp with ⟨_, _, rfl⟩
          exact ⟨hBorn, hTk', by simp [hF, hFS]⟩
    | roRootQuery rk dh =>
      dsimp only at hp; split_ifs at hp
      · rw [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact ⟨Nat.le_succ _, hTk, hF⟩
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
        rcases hp with ⟨_, _, rfl⟩; exact ⟨Nat.le_succ _, hTk, hF⟩
    | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
    | roQuery _ | revealDhSecrets =>
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
      rcases hp with ⟨_, _, rfl⟩; exact ⟨Nat.le_succ _, hTk, hF⟩

private theorem runWithPrimStepM5_prfCkRecv_dead_slot {S : Setup} {α : Type}
    (cSlot : ℕ) (mkSeedChal : Bytes) (oa : OracleComp (unifSpec + authSpec S) α) :
    ∀ (rem : ℕ) (sSt : AuthM5SlotState S),
      oa.IsQueryBoundP (fun q => isGameQuery q = true) rem →
      sSt.bornKeys.length + rem ≤ cSlot →
      sSt.targetKey? = none →
      sSt.forgedSlot = false →
      ∀ x ∈ support (runWithPrimStepM5 (prfCkRecvStepPrim S cSlot mkSeedChal) oa sSt),
        x.2.forgedSlot = false := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro rem sSt _ _ _ hF x hx
    rw [runWithPrimStepM5_pure, support_pure, Set.mem_singleton_iff] at hx
    subst hx; exact hF
  | query_bind q k ih =>
    intro rem sSt hBnd hSum hTk hF x hx
    rw [isQueryBoundP_query_bind_iff] at hBnd
    rcases q with uq | gq
    · rw [runWithPrimStepM5_query_bind_inl, mem_support_bind_iff] at hx
      rcases hx with ⟨u, _, hx⟩
      have hCont : (k u).IsQueryBoundP (fun q => isGameQuery q = true) rem := by
        have h := hBnd.2 u
        simp only [show ¬(isGameQuery (Sum.inl uq : ℕ ⊕ AuthQuery S) = true) by simp [isGameQuery]] at h
        exact h
      exact ih u rem sSt hCont hSum hTk hF x hx
    · have hPos : 0 < rem := hBnd.1.resolve_left (by simp [isGameQuery])
      have hCont : ∀ u, (k u).IsQueryBoundP (fun q => isGameQuery q = true) (rem - 1) := fun u => by
        have h := hBnd.2 u
        simp only [show isGameQuery (Sum.inr gq : ℕ ⊕ AuthQuery S) = true by simp [isGameQuery],
          ↓reduceIte] at h
        exact h
      rw [runWithPrimStepM5_query_bind_inr, mem_support_bind_iff] at hx
      rcases hx with ⟨p, hp, hx⟩
      obtain ⟨hBorn', hTk', hF'⟩ :=
        prfCkRecvStepPrim_dead_slot cSlot mkSeedChal gq sSt (by omega) hTk hF hp
      exact ih p.1 (rem - 1) p.2 (hCont p.1) (by omega) hTk' hF' x hx

private theorem evalAuthM5SlotHaltRecvScheduleChal_dead_slot {S : Setup} (cSlot : ℕ)
    (sSt : AuthM5SlotState S) (p : PreparedAuthM5Recv S)
    (hLt : sSt.bornKeys.length < cSlot) (hTk : sSt.targetKey? = none)
    {r : _root_.Proofs.SignalPqxdh.Security.AuthM5RecvScheduleRes S × List Bytes ×
      List (_root_.Proofs.SignalPqxdh.Security.BKey S) ×
      Option (_root_.Proofs.SignalPqxdh.Security.BKey S) × Option Bytes ×
      List (List.Vector UInt8 32 × _root_.SignalPqxdh.MessageKeys) × Bool}
    (hr : some r ∈ support (evalAuthM5SlotHaltRecvScheduleChal cSlot sSt p)) :
    r.2.2.1.length ≤ sSt.bornKeys.length + 1 ∧ r.2.2.2.1 = none ∧ r.2.2.2.2.2.2 = false := by
  have hNeC : (sSt.bornKeys.length == cSlot) = false := beq_eq_false_iff_ne.mpr (by omega)
  have hNoneBeq : ∀ bk : _root_.Proofs.SignalPqxdh.Security.BKey S,
      ((none : Option (_root_.Proofs.SignalPqxdh.Security.BKey S)) == some bk) = false :=
    fun _ => rfl
  unfold evalAuthM5SlotHaltRecvScheduleChal at hr; dsimp only at hr
  cases hM : p.matchedSess? with
  | some s =>
    rw [hM] at hr; dsimp only at hr
    cases hEph : p.sameEph with
    | true =>
      rw [hEph] at hr; simp only [↓reduceIte, mem_support_bind_iff] at hr
      rcases hr with ⟨sp?, _, hr⟩
      cases sp? with
      | none =>
        rw [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hr; subst hr
        exact ⟨Nat.le_succ _, hTk, rfl⟩
      | some sp =>
        rcases sp with ⟨_, _⟩; dsimp only at hr
        split_ifs at hr <;>
          (rw [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hr; subst hr;
           exact ⟨Nat.le_succ _, hTk, rfl⟩)
    | false =>
      rw [hEph] at hr
      simp only [Bool.false_eq_true, ↓reduceIte, hTk, hNoneBeq, hNeC] at hr
      split_ifs at hr
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Option.some.injEq] at hr
        rcases hr with ⟨_, _, rfl⟩; exact ⟨Nat.le_succ _, rfl, rfl⟩
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Option.some.injEq] at hr
        rcases hr with ⟨_, _, rfl⟩; exact ⟨le_refl _, rfl, rfl⟩
  | none =>
    rw [hM] at hr; dsimp only at hr
    rw [mem_support_bind_iff] at hr; rcases hr with ⟨⟨drKey, roCache'⟩, _, hr⟩
    cases hU : p.isUncorruptedHonestSender with
    | true =>
      rw [hU] at hr
      simp only [↓reduceIte, hTk, hNoneBeq, hNeC, Bool.false_eq_true] at hr
      split_ifs at hr
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Option.some.injEq] at hr
        rcases hr with ⟨_, _, rfl⟩; exact ⟨Nat.le_succ _, rfl, rfl⟩
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Option.some.injEq] at hr
        rcases hr with ⟨_, _, rfl⟩; exact ⟨Nat.le_succ _, rfl, rfl⟩
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Option.some.injEq] at hr
        rcases hr with ⟨_, _, rfl⟩; exact ⟨le_refl _, rfl, rfl⟩
    | false =>
      rw [hU] at hr
      simp only [Bool.false_eq_true, ↓reduceIte, hTk,
        _root_.Proofs.SignalPqxdh.Security.isTargetB2RootKey] at hr
      simp only [mem_support_bind_iff] at hr
      rcases hr with ⟨_, _, _, _, _, _, sp?, _, hr⟩
      cases sp? with
      | none =>
        rw [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hr; subst hr
        exact ⟨Nat.le_succ _, rfl, rfl⟩
      | some sp =>
        simp only [mem_support_bind_iff] at hr
        rcases hr with ⟨_, _, dec?, _, hr⟩
        cases dec? <;>
          (rw [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hr; subst hr;
           exact ⟨Nat.le_succ _, rfl, rfl⟩)

private theorem prfMkRecvStepChal_dead_slot {S : Setup} (cSlot : ℕ)
    (q : AuthQuery S) (sSt : AuthM5SlotState S)
    (hLt : sSt.bornKeys.length < cSlot) (hTk : sSt.targetKey? = none) (hF : sSt.forgedSlot = false)
    {p : AuthResponse × AuthM5SlotState S}
    (hp : p ∈ support (prfMkRecvStepChal S cSlot q sSt)) :
    p.2.bornKeys.length ≤ sSt.bornKeys.length + 1 ∧ p.2.targetKey? = none ∧ p.2.forgedSlot = false := by
  unfold prfMkRecvStepChal at hp
  split_ifs at hp
  · rw [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact ⟨Nat.le_succ _, hTk, hF⟩
  · cases q with
    | sendOPK u i bu m0 m1 | sendNoOPK u i bu m0 m1 =>
      dsimp only at hp; split_ifs at hp
      · rw [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact ⟨Nat.le_succ _, hTk, hF⟩
      · rw [mem_support_bind_iff] at hp; rcases hp with ⟨p?, _, hp⟩
        cases p? with
        | none => rw [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact ⟨Nat.le_succ _, hTk, hF⟩
        | some pv =>
          dsimp only at hp; split_ifs at hp
          · rw [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact ⟨Nat.le_succ _, hTk, hF⟩
          · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
            rcases hp with ⟨_, _, rfl⟩; exact ⟨Nat.le_succ _, hTk, hF⟩
    | recvOPK k j o msg | recvNoOPK k j l msg =>
      dsimp only at hp
      rw [mem_support_bind_iff] at hp; rcases hp with ⟨p?, _, hp⟩
      cases p? with
      | none => rw [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact ⟨Nat.le_succ _, hTk, hF⟩
      | some pv =>
        rw [mem_support_bind_iff] at hp; rcases hp with ⟨res?, hres?, hp⟩
        cases res? with
        | none => rw [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact ⟨Nat.le_succ _, hTk, hF⟩
        | some r =>
          rcases r with ⟨schedRes, nonB2', born', tk', ms', mkc', fS⟩
          obtain ⟨hBorn, hTk', hFS⟩ :=
            evalAuthM5SlotHaltRecvScheduleChal_dead_slot cSlot sSt pv hLt hTk hres?
          dsimp only at hBorn hTk' hFS
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
          rcases hp with ⟨_, _, rfl⟩
          exact ⟨hBorn, hTk', by simp [hF, hFS]⟩
    | roRootQuery rk dh =>
      dsimp only at hp; split_ifs at hp
      · rw [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact ⟨Nat.le_succ _, hTk, hF⟩
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
        rcases hp with ⟨_, _, rfl⟩; exact ⟨Nat.le_succ _, hTk, hF⟩
    | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
    | roQuery _ | revealDhSecrets =>
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
      rcases hp with ⟨_, _, rfl⟩; exact ⟨Nat.le_succ _, hTk, hF⟩

private theorem runWithChalStepM5_prfMkRecv_dead_slot {S : Setup} {α : Type}
    (cSlot : ℕ) (oa : OracleComp (unifSpec + authSpec S) α) :
    ∀ (rem : ℕ) (sSt : AuthM5SlotState S),
      oa.IsQueryBoundP (fun q => isGameQuery q = true) rem →
      sSt.bornKeys.length + rem ≤ cSlot →
      sSt.targetKey? = none →
      sSt.forgedSlot = false →
      ∀ x ∈ support (runWithChalStepM5 (prfMkRecvStepChal S cSlot) oa sSt),
        x.2.forgedSlot = false := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro rem sSt _ _ _ hF x hx
    rw [runWithChalStepM5_pure, support_pure, Set.mem_singleton_iff] at hx
    subst hx; exact hF
  | query_bind q k ih =>
    intro rem sSt hBnd hSum hTk hF x hx
    rw [isQueryBoundP_query_bind_iff] at hBnd
    rcases q with uq | gq
    · rw [runWithChalStepM5_query_bind_inl, mem_support_bind_iff] at hx
      rcases hx with ⟨u, _, hx⟩
      have hCont : (k u).IsQueryBoundP (fun q => isGameQuery q = true) rem := by
        have h := hBnd.2 u
        simp only [show ¬(isGameQuery (Sum.inl uq : ℕ ⊕ AuthQuery S) = true) by simp [isGameQuery]] at h
        exact h
      exact ih u rem sSt hCont hSum hTk hF x hx
    · have hPos : 0 < rem := hBnd.1.resolve_left (by simp [isGameQuery])
      have hCont : ∀ u, (k u).IsQueryBoundP (fun q => isGameQuery q = true) (rem - 1) := fun u => by
        have h := hBnd.2 u
        simp only [show isGameQuery (Sum.inr gq : ℕ ⊕ AuthQuery S) = true by simp [isGameQuery],
          ↓reduceIte] at h
        exact h
      rw [runWithChalStepM5_query_bind_inr, mem_support_bind_iff] at hx
      rcases hx with ⟨p, hp, hx⟩
      obtain ⟨hBorn', hTk', hF'⟩ :=
        prfMkRecvStepChal_dead_slot cSlot gq sSt (by omega) hTk hF hp
      exact ih p.1 (rem - 1) p.2 (hCont p.1) (by omega) hTk' hF' x hx

/-! ## Section 4: Support-Preserving Simulation & Clamped Bias Scaling -/

private theorem evalDist_true_eq_zero_of_forall_false (mx : ProbComp Bool)
    (h : ∀ x ∈ support mx, x = false) : 𝒟[mx] {true} = 0 := by
  have hEq : 𝒟[mx] = 𝒟[(pure false : ProbComp Bool)] := by
    have h1 : 𝒟[mx] = 𝒟[mx >>= fun x => pure x] := by simp
    rw [h1]
    have h2 : 𝒟[mx >>= fun x => pure x] = 𝒟[mx >>= fun _ => (pure false : ProbComp Bool)] :=
      OracleComp.evalDist_bind_congr_of_support mx _ _ (fun x hx => by rw [h x hx])
    rw [h2, OracleComp.evalDist_bind_const mx]
  rw [hEq]; simp

private theorem mem_support_simulateQ_probComp {ι α : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec ProbComp) (oa : OracleComp spec α) :
    ∀ x ∈ support (simulateQ impl oa), x ∈ support oa := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro x hx; simpa using hx
  | query_bind q k ih =>
    intro x hx
    rw [simulateQ_query_bind, mem_support_bind_iff] at hx
    rcases hx with ⟨u, _, hx⟩
    exact (mem_support_bind_iff ..).mpr ⟨u, mem_support_query .., ih u x hx⟩

private theorem mem_support_simulateQ_stateT {ι σ α : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec (StateT σ ProbComp)) (oa : OracleComp spec α) :
    ∀ (s0 : σ) (p : α × σ), p ∈ support ((simulateQ impl oa).run s0) → p.1 ∈ support oa := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s0 p hp
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
    subst hp; simp
  | query_bind q k ih =>
    intro s0 p hp
    rw [simulateQ_query_bind, StateT.run_bind, mem_support_bind_iff] at hp
    rcases hp with ⟨⟨u, s1⟩, _, hp⟩
    exact (mem_support_bind_iff ..).mpr ⟨u, mem_support_query .., ih u s1 p hp⟩

private theorem simulateQ_stateT_embedPrim_embedUnif {σ α : Type} (P : Primitives)
    (implC : QueryImpl prfMsgKeysSpec (StateT σ ProbComp)) (mx : ProbComp α) :
    ∀ s0 : σ,
      (simulateQ ((primBaseImpl P).liftTarget (StateT σ ProbComp) + implC)
        (embedPrim (spec := prfMsgKeysSpec) (embedUnif mx))).run s0 =
      (·, s0) <$> mx := by
  induction mx using OracleComp.inductionOn with
  | pure a =>
    intro s0
    simp [embedPrim, embedUnif]
  | query_bind q k ih =>
    intro s0
    change (simulateQ ((primBaseImpl P).liftTarget (StateT σ ProbComp) + implC)
      (liftM (OracleSpec.query (spec := PrimBaseSpec + prfMsgKeysSpec) (.inl (.inl q))) >>=
        fun u => embedPrim (spec := prfMsgKeysSpec) (embedUnif (k u)))).run s0 = _
    rw [simulateQ_bind, StateT.run_bind]
    have hQ : (simulateQ ((primBaseImpl P).liftTarget (StateT σ ProbComp) + implC)
        (liftM (OracleSpec.query (spec := PrimBaseSpec + prfMsgKeysSpec) (.inl (.inl q))))).run s0 =
        (·, s0) <$> liftM (OracleSpec.query (spec := unifSpec) q) := by
      simp [QueryImpl.liftTarget, primBaseImpl, map_eq_bind_pure_comp]
    rw [hQ, bind_map_left]
    simp only [map_eq_bind_pure_comp, bind_assoc]
    refine bind_congr fun u => ?_
    simpa [map_eq_bind_pure_comp] using ih u s0

private theorem simulateQ_primBase_embedUnif (P : Primitives) {α : Type} (mx : ProbComp α) :
    simulateQ (primBaseImpl P) (embedUnif mx) = mx := by
  induction mx using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind q k ih =>
    change simulateQ (primBaseImpl P)
      (liftM (OracleSpec.query (spec := PrimBaseSpec) (.inl q)) >>= fun u => embedUnif (k u)) = _
    rw [simulateQ_bind]
    have hQ : simulateQ (primBaseImpl P)
        (liftM (OracleSpec.query (spec := PrimBaseSpec) (.inl q))) =
        liftM (OracleSpec.query (spec := unifSpec) q) := by
      simp [primBaseImpl]
    rw [hQ]
    exact bind_congr fun u => ih u

private theorem boolBias_ne_top (mx : ProbComp Bool) : 𝒟[mx].boolBias ≠ ⊤ := by
  unfold MeasureTheory.Measure.boolBias ENNReal.absDiff
  exact ENNReal.add_ne_top.mpr
    ⟨ENNReal.sub_ne_top (measure_ne_top _ _), ENNReal.sub_ne_top (measure_ne_top _ _)⟩

private theorem boolBias_sampleIndexRange_le_clamped (N M : ℕ) (hMN : M ≤ N)
    (f : Bool → ℕ → ProbComp Bool)
    (hDead : ∀ bit i, M ≤ i → 𝒟[f bit i] {true} = 0) :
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
    have hSplit : ∀ bit,
        ∑ i ∈ Finset.range N, (𝒟[f bit i] {true}).toReal =
        ∑ i ∈ Finset.range M, (𝒟[f bit i] {true}).toReal := by
      intro bit
      rw [← Finset.sum_range_add_sum_Ico _ hMN]
      have hZero : ∑ i ∈ Finset.Ico M N, (𝒟[f bit i] {true}).toReal = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hDead bit i (Finset.mem_Ico.mp hi).1, ENNReal.toReal_zero]
      rw [hZero, add_zero]
    rw [hSplit true, hSplit false] at hL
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

/-! ## Section 5: Clamped Advantage Transfer Theorems -/

/-- Advantage transfer for `prfCkRecv1KeyKindProg` (holds for ALL `P : Primitives`). -/
theorem prfCkRecv1KeyKind_le (P : Primitives) (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    PrfChainKey P (prfCkRecvReductionAuth1Key S b A) ≤
      PrfChainKey P (prfCkRecv1KeyKindAdv S b A) := by
  let runAt (cSlot : ℕ) (mkSeed : Bytes) : OracleComp PrimBaseSpec Bool := do
    let secb ← embedUnif ($ᵗ Bool)
    let (_, finalSt) ← runWithPrimStepM5
      (prfCkRecvStepPrim S cSlot mkSeed) A.1.run (AuthM5SlotState.empty S secb)
    pure finalSt.forgedSlot
  let f (bit : Bool) (cSlot : ℕ) : ProbComp Bool :=
    if bit then do
      let ck ← sampleBytes32
      simulateQ (primBaseImpl P) (runAt cSlot (P.chainKdfSeed ck))
    else do
      let r1 ← sampleBytes32
      simulateQ (primBaseImpl P) (runAt cSlot r1)
  have hExpForm : ∀ (R : PrfCkAdv) (K : ℕ),
      (∀ mkSeed ck1, R.dist mkSeed ck1 = (embedUnif (sampleIndexRange K) >>= fun cSlot => runAt cSlot mkSeed)) →
      PrfChainKey P R =
        𝒟[do let bit ← $ᵗ Bool; let cSlot ← sampleIndexRange K; let b' ← f bit cSlot; return (b' == bit)].boolBias := by
    intro R K hR
    unfold PrfChainKey prfCkExp; congr 1
    apply OracleComp.evalDist_bind_congr_of_support ($ᵗ Bool); intro bit _
    cases bit with
    | true =>
      simp only [f, ↓reduceIte, bind_assoc, pure_bind]
      have h1 : 𝒟[sampleBytes32 >>= fun ck =>
            simulateQ (primBaseImpl P) (R.dist (P.chainKdfSeed ck) (P.chainKdfNext ck)) >>=
            fun b' => pure (b' == true)] =
          𝒟[sampleBytes32 >>= fun ck => sampleIndexRange K >>= fun cSlot =>
            simulateQ (primBaseImpl P) (runAt cSlot (P.chainKdfSeed ck)) >>=
            fun b' => pure (b' == true)] := by
        apply OracleComp.evalDist_bind_congr_of_support sampleBytes32; intro ck _
        rw [hR, simulateQ_bind, simulateQ_primBase_embedUnif, bind_assoc]
      rw [h1, OracleComp.evalDist_bind_bind_swap sampleBytes32 (sampleIndexRange K)]
    | false =>
      simp only [f, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
      rw [OracleComp.evalDist_bind_const sampleBytes32]
      have h1 : 𝒟[sampleBytes32 >>= fun r1 => sampleBytes32 >>= fun r2 =>
            simulateQ (primBaseImpl P) (R.dist r1 r2) >>= fun b' => pure (b' == false)] =
          𝒟[sampleBytes32 >>= fun r1 => sampleIndexRange K >>= fun cSlot =>
            simulateQ (primBaseImpl P) (runAt cSlot r1) >>= fun b' => pure (b' == false)] := by
        apply OracleComp.evalDist_bind_congr_of_support sampleBytes32; intro r1 _
        have h2 : 𝒟[sampleBytes32 >>= fun r2 =>
              simulateQ (primBaseImpl P) (R.dist r1 r2) >>= fun b' => pure (b' == false)] =
            𝒟[sampleBytes32 >>= fun _ => sampleIndexRange K >>= fun cSlot =>
              simulateQ (primBaseImpl P) (runAt cSlot r1) >>= fun b' => pure (b' == false)] := by
          apply OracleComp.evalDist_bind_congr_of_support sampleBytes32; intro r2 _
          rw [hR, simulateQ_bind, simulateQ_primBase_embedUnif, bind_assoc]
        rw [h2, OracleComp.evalDist_bind_const sampleBytes32]
      rw [h1, OracleComp.evalDist_bind_bind_swap sampleBytes32 (sampleIndexRange K)]
  rw [hExpForm (prfCkRecvReductionAuth1Key S b A) S.N_recv_tot (fun _ _ => rfl),
      hExpForm (prfCkRecv1KeyKindAdv S b A) (min b.q_total S.N_recv_tot)
        (fun mkSeed ck1 => prfCkRecv1KeyKindProg_eval_eq S b A mkSeed ck1)]
  by_cases hMin : S.N_recv_tot ≤ b.q_total
  · rw [Nat.min_eq_right hMin]
  · have hEqMin : min b.q_total S.N_recv_tot = b.q_total := Nat.min_eq_left (by omega)
    rw [hEqMin]
    refine boolBias_sampleIndexRange_le_clamped S.N_recv_tot b.q_total (by omega) f ?_
    intro bit cSlot hDeadSlot
    have hRunFalse : ∀ mkSeed, ∀ x ∈ support (simulateQ (primBaseImpl P) (runAt cSlot mkSeed)),
        x = false := by
      intro mkSeed x hx
      have hx' := mem_support_simulateQ_probComp (primBaseImpl P) (runAt cSlot mkSeed) x hx
      simp only [runAt, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hx'
      rcases hx' with ⟨secb, _, r, hr, rfl⟩
      exact runWithPrimStepM5_prfCkRecv_dead_slot cSlot mkSeed A.1.run b.q_total
        (AuthM5SlotState.empty S secb) A.2.2.2.2.2.1 (by simp [AuthM5SlotState.empty]; omega)
        rfl rfl r hr
    cases bit with
    | true =>
      refine evalDist_true_eq_zero_of_forall_false _ fun x hx => ?_
      simp only [f, ↓reduceIte, mem_support_bind_iff] at hx
      rcases hx with ⟨ck, _, hx⟩
      exact hRunFalse (P.chainKdfSeed ck) x hx
    | false =>
      refine evalDist_true_eq_zero_of_forall_false _ fun x hx => ?_
      simp only [f, Bool.false_eq_true, ↓reduceIte, mem_support_bind_iff] at hx
      rcases hx with ⟨r1, _, hx⟩
      exact hRunFalse r1 x hx

/-- Advantage transfer for `prfMkRecv1KeyKindProg` (holds for ALL `P : Primitives`). -/
theorem prfMkRecv1KeyKind_le (P : Primitives) (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    PrfMsgKeys P (prfMkRecvReductionAuth1Key S b A) ≤
      PrfMsgKeys P (prfMkRecv1KeyKindAdv S b A) := by
  let runAt (cSlot : ℕ) : OracleComp (PrimBaseSpec + prfMsgKeysSpec) Bool := do
    let secb ← embedPrim (embedUnif ($ᵗ Bool))
    let (_, finalSt) ← runWithChalStepM5
      (prfMkRecvStepChal S cSlot) A.1.run (AuthM5SlotState.empty S secb)
    pure finalSt.forgedSlot
  let randChal : QueryImpl prfMsgKeysSpec
      (StateT (List (List.Vector UInt8 32 × _root_.SignalPqxdh.MessageKeys)) ProbComp) :=
    QueryImpl.mk fun (.derive salt) => do
      let tbl ← get
      match tbl.find? (fun (k, _) => k == salt) with
      | some (_, mk) => pure mk
      | none =>
        let mk ← liftM _root_.SignalPqxdh.sampleMessageKeys80
        set ((salt, mk) :: tbl)
        pure mk
  let f (bit : Bool) (cSlot : ℕ) : ProbComp Bool :=
    if bit then do
      let mkSeed ← sampleBytes32
      let impl : QueryImpl prfMsgKeysSpec
          (StateT (List (List.Vector UInt8 32 × _root_.SignalPqxdh.MessageKeys)) ProbComp) :=
        QueryImpl.mk fun (.derive salt) => pure (P.deriveMsgKeys mkSeed (some salt.toList))
      let fullImpl := (primBaseImpl P).liftTarget
        (StateT (List (List.Vector UInt8 32 × _root_.SignalPqxdh.MessageKeys)) ProbComp) + impl
      let (b', _) ← (simulateQ fullImpl (runAt cSlot)).run []
      pure b'
    else do
      let fullImpl := (primBaseImpl P).liftTarget
        (StateT (List (List.Vector UInt8 32 × _root_.SignalPqxdh.MessageKeys)) ProbComp) + randChal
      let (b', _) ← (simulateQ fullImpl (runAt cSlot)).run []
      pure b'
  have hExpForm : ∀ (R : PrfMsgKeysAdv) (K : ℕ),
      R.run = (embedPrim (embedUnif (sampleIndexRange K)) >>= fun cSlot => runAt cSlot) →
      PrfMsgKeys P R =
        𝒟[do let bit ← $ᵗ Bool; let cSlot ← sampleIndexRange K; let b' ← f bit cSlot; return (b' == bit)].boolBias := by
    intro R K hR
    unfold PrfMsgKeys prfMsgKeysExp; congr 1
    apply OracleComp.evalDist_bind_congr_of_support ($ᵗ Bool); intro bit _
    cases bit with
    | true =>
      simp only [f, ↓reduceIte, bind_assoc, pure_bind]
      have h1 :
          𝒟[sampleBytes32 >>= fun mkSeed =>
              let impl : QueryImpl prfMsgKeysSpec
                  (StateT (List (List.Vector UInt8 32 × _root_.SignalPqxdh.MessageKeys)) ProbComp) :=
                QueryImpl.mk fun (.derive salt) => pure (P.deriveMsgKeys mkSeed (some salt.toList))
              let fullImpl := (primBaseImpl P).liftTarget
                (StateT (List (List.Vector UInt8 32 × _root_.SignalPqxdh.MessageKeys)) ProbComp) + impl
              (simulateQ fullImpl R.run).run [] >>= fun x => pure (x.1 == true)] =
          𝒟[sampleBytes32 >>= fun mkSeed => sampleIndexRange K >>= fun cSlot =>
              let impl : QueryImpl prfMsgKeysSpec
                  (StateT (List (List.Vector UInt8 32 × _root_.SignalPqxdh.MessageKeys)) ProbComp) :=
                QueryImpl.mk fun (.derive salt) => pure (P.deriveMsgKeys mkSeed (some salt.toList))
              let fullImpl := (primBaseImpl P).liftTarget
                (StateT (List (List.Vector UInt8 32 × _root_.SignalPqxdh.MessageKeys)) ProbComp) + impl
              (simulateQ fullImpl (runAt cSlot)).run [] >>= fun x => pure (x.1 == true)] := by
        apply OracleComp.evalDist_bind_congr_of_support sampleBytes32; intro mkSeed _
        dsimp only
        rw [hR, simulateQ_bind, StateT.run_bind, simulateQ_stateT_embedPrim_embedUnif,
          bind_map_left, bind_assoc]
      rw [h1, OracleComp.evalDist_bind_bind_swap sampleBytes32 (sampleIndexRange K)]
    | false =>
      simp only [f, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
      have h1 :
          𝒟[sampleBytes32 >>= fun _ =>
              let fullImpl := (primBaseImpl P).liftTarget
                (StateT (List (List.Vector UInt8 32 × _root_.SignalPqxdh.MessageKeys)) ProbComp) + randChal
              (simulateQ fullImpl R.run).run [] >>= fun x => pure (x.1 == false)] =
          𝒟[sampleIndexRange K >>= fun cSlot =>
              let fullImpl := (primBaseImpl P).liftTarget
                (StateT (List (List.Vector UInt8 32 × _root_.SignalPqxdh.MessageKeys)) ProbComp) + randChal
              (simulateQ fullImpl (runAt cSlot)).run [] >>= fun x => pure (x.1 == false)] := by
        rw [OracleComp.evalDist_bind_const sampleBytes32]
        dsimp only
        rw [hR, simulateQ_bind, StateT.run_bind, simulateQ_stateT_embedPrim_embedUnif,
          bind_map_left, bind_assoc]
      exact h1
  rw [hExpForm (prfMkRecvReductionAuth1Key S b A) S.N_recv_tot rfl,
      hExpForm (prfMkRecv1KeyKindAdv S b A) (min b.q_total S.N_recv_tot)
        (prfMkRecv1KeyKindProg_eval_eq S b A)]
  by_cases hMin : S.N_recv_tot ≤ b.q_total
  · rw [Nat.min_eq_right hMin]
  · have hEqMin : min b.q_total S.N_recv_tot = b.q_total := Nat.min_eq_left (by omega)
    rw [hEqMin]
    refine boolBias_sampleIndexRange_le_clamped S.N_recv_tot b.q_total (by omega) f ?_
    intro bit cSlot hDeadSlot
    have hRunFalse : ∀ (implC : QueryImpl prfMsgKeysSpec
          (StateT (List (List.Vector UInt8 32 × _root_.SignalPqxdh.MessageKeys)) ProbComp)),
        ∀ p ∈ support ((simulateQ ((primBaseImpl P).liftTarget
          (StateT (List (List.Vector UInt8 32 × _root_.SignalPqxdh.MessageKeys)) ProbComp) + implC)
          (runAt cSlot)).run []), p.1 = false := by
      intro implC p hp
      have hp' := mem_support_simulateQ_stateT _ (runAt cSlot) [] p hp
      simp only [runAt, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp'
      rcases hp' with ⟨secb, _, r, hr, hEqP⟩
      rw [hEqP]
      exact runWithChalStepM5_prfMkRecv_dead_slot cSlot A.1.run b.q_total
        (AuthM5SlotState.empty S secb) A.2.2.2.2.2.1 (by simp [AuthM5SlotState.empty]; omega)
        rfl rfl r hr
    cases bit with
    | true =>
      refine evalDist_true_eq_zero_of_forall_false _ fun x hx => ?_
      simp only [f, ↓reduceIte, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hx
      rcases hx with ⟨mkSeed, _, p, hp, rfl⟩
      exact hRunFalse _ p hp
    | false =>
      refine evalDist_true_eq_zero_of_forall_false _ fun x hx => ?_
      simp only [f, Bool.false_eq_true, ↓reduceIte, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hx
      rcases hx with ⟨p, hp, rfl⟩
      exact hRunFalse randChal p hp

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotBound
