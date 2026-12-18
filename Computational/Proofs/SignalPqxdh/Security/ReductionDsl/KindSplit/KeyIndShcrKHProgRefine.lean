/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKHHandlerRefine -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.StepSimUnder -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndHoistBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndSigKemBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKCost

/-!
# Program-Level Refinement and Primitive-Query Bound for `shcrKeyInd1KeyKindAtomicProgH`

Closes the pure-DSL hoisted refinement and syntactic `q_prim` query bound for the two-stage
`KemShCr` reduction `shcrKeyInd1KeyKindAtomicProgH`:

1. **`TwoStageForgetSimUnder (primElim0 P)` refinement (`shcrKeyInd1KeyKindAtomicProgH_forgetSim`,
   `shcrKeyInd1KeyKindAtomicProgH_eval1_elim`, `shcrKeyInd1KeyKindAtomicProgH_eval2_elim`,
   `shcrKeyInd1KeyKindAtomicProgH_simulateQ_eval_bind_eq`):**
   Relates `shcrKeyInd1KeyKindAtomicProg S b` (`R'`) and `shcrKeyInd1KeyKindAtomicProgH S b` (`R`)
   via `forgetπ := id` and `forgetσ := liftK P` (since hoisted `KeyInd` session entries store
   `P.pow8` of the peer keys `sePeerIk`, `sePeerSpk`, `sePeerOpk`):
   * `shcr1KeyKindInitC` initializes `emptyStE` (`stSess = []`), which is fixed by `liftK P`;
   * `handlePre`, `resume`, and `handlePost` refine via `KeyIndCoreKHHandlerRefine`;
   * `shcrKindChDoneC` and `shcrKindFinishC` read only the `KemShCr` metadata half of `shcrStTy`,
     which `liftK P` leaves untouched.
2. **Syntactic primitive-query bound (`shcrKeyInd1KeyKindAtomicProgH_q_prim`):**
   `(shcrKeyInd1KeyKindAtomicProgH S b).totalQueries primIfacePrimQueryWeight samplerZeroQueryWeight
     b.q_total ≤ primQueryBudget S b`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndShcrKHProgRefine

open OracleSpec OracleComp
open _root_.SignalPqxdh (Bytes PrimBaseSpec Primitives QueryBudget Setup keyIndSpec)
open _root_.SignalPqxdh.Security (primIfacePrimQueryWeight primQueryBudget samplerZeroQueryWeight)
open _root_.ReductionDsl (Comp Env Expr Iface Mid PB Ty Var bundleT hdrT pqAtomicOps pqAtomicSig
  pqKeyIndCodec pqPrimIface sidT)
open _root_.SignalPqxdh.LegacyCosted (B pqSig pqxdhOps)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename embedEnv embedTy embedVal
  embedVal_projVal finSidToNatExpr mapComp mapComp_eval mapComp_queries_le projVal projVal_embedVal
  tlPrimKeyInd tlPrimKeyInd_primW)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (aop avlEmptyE
  dfltB192E dfltDrKeyE)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (Ext PT SCS accQTy acceptKeysC
  acceptKeysC_queries bindV caseOptV corruptB corruptB_queries eCaseOpt eqB findMV genOpkB
  genOpkB_queries genSpkB genSpkB_queries initPrin1KeyB initQTy letV onBase
  onBase_queries optBytesEq orE pauseTy primW primWS qKemDecaps qKemEncaps qPow8 qSigVerify
  qX25519 qX25519Base queries_qKemDecaps queries_qKemEncaps queries_qPow8 queries_qSigVerify
  queries_qX25519 queries_qX25519Base queries_sBool queries_sBytes32 queries_sDrKey96
  queries_sIndex registerB registerB_queries revealB revealB_queries revealDhB revealDhB_queries
  revealSpkB revealSpkB_queries rrCt sBool sBytes32 sDrKey96 sIndex scChosen scRR scTPk scTSk
  shcrExtractC shcrExtractC_queries shcrStTy testB testB_queries v bundleP8C checkProvHC
  findHonestHC honestPeerHC isGameOpkHC isGameSpkHC partnerHC recordRespHC resolveSigPkHC)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh (bindV_queriesUB bundleP8C_primUB
  caseOptV_queriesUB checkProvHC_primUB findHonestHC_primUB findMV_queriesUB honestPeerHC_primUB
  isGameOpkHC_primUB isGameSpkHC_primUB letV_queriesUB partnerHC_primUB qKemDecaps_queriesUB
  qKemEncaps_queriesUB qPow8_queriesUB qSigVerify_queriesUB qX25519Base_queriesUB qX25519_queriesUB
  recordRespHC_primUB resolveSigPkHC_primUB sBytes32_queriesUB sDrKey96_queriesUB wPrimBase
  wsZeroBase)
open Computational.Proofs.ReductionDsl.StepSim (bind_congr_support)
open Computational.Proofs.ReductionDsl.StepSimTwoStage (MidSimInv forgetMid forgetPreOut)
open Computational.Proofs.ReductionDsl.StepSimUnder (TwoStageForgetSimUnder)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim (primElim0)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndHoistRefine (liftSt
  v_eval_cons' v_zero_eval')
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (dispatchKeyIndQ
  emptyRoAvlE finPairToNatE finTripleToNatE initFinishPreRoC keyIndCoreFuels roShadowQueryC runAt2
  runAt3 runAt4 runAt5 runAt6 shcrAccMidTy shcrActiveGenSpkLeg shcrChDoneLeg shcrCorruptLeg
  shcrExtractLeg shcrGenOpkLeg shcrInitMidTy shcrInitPrin1KeyLeg shcrKindChDoneC shcrKindFinishC
  shcrKindStTy shcrLiftLegArmK shcrRegKeyLeg shcrResumePreRoC shcrRevDhLeg shcrRevSessLeg
  shcrRevSpkLeg shcrRoArmK shcrRoListAtomicE shcrSetRoRespC shcrTestLeg)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKCost (
  roShadowQueryC_queries_zero)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH (checkSigsHC
  coreAcceptPreRoCH initFinishPostRoCH koskBundleOkHC koskSenderOkHC preCheckHC shcrAccArmPostKH
  shcrAcceptPostRoCH shcrAcceptPreRoCH shcrInitArmPostKH shcrInitArmPreKH shcrInitiatePostRoCH
  shcrInitiatePreRoCH shcrKindHandlePostCH shcrKindHandlePreCH shcrKindResumeCH shcrResumePostRoCH
  tryPauseHC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKHRefine (liftSc)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKHArmsRefine (liftK)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKHHandlerRefine (
  handlePost_ref handlePre_ref projVal_liftK resume_ref runAt2_mapComp_eval runAt3_mapComp_eval)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (shcr1KeyKindBaseInit
  shcr1KeyKindBaseInit_unsupported shcr1KeyKindInitC shcrChDoneLeg_unsupported
  shcrExtractLeg_unsupported shcrKeyInd1KeyKindAtomicProg)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (shcr1KeyKindHandlePostCH
  shcr1KeyKindHandlePreCH shcr1KeyKindResumeCH shcrKeyInd1KeyKindAtomicProgH)

/-! ## 1. Fixed-point lemmas for `init`, `chDone`, and `finish` under `liftK P` -/

section FixedPoints

variable (P : Primitives) (S : Setup)

private theorem embedVal_unit_prod {τ : PT} (r : (Ty.prod .unit τ).denote) :
    embedVal (.prod .unit τ) r = (r.1, embedVal τ r.2) := rfl

/-- `shcr1KeyKindInitC` initializes `emptyStE` (`stSess = []`), so its output is fixed by
`liftK P`. -/
theorem shcr1KeyKindInit_fixed (b : QueryBudget)
    (x : (Ty.prod (PB 1568) (PB 3168)).denote) :
    Prod.map id (liftK P) <$> (shcr1KeyKindInitC S b).eval (.cons x .nil) =
      (shcr1KeyKindInitC S b).eval (.cons x .nil) := by
  have hEnv :
      (Env.cons x .nil : Env [.prod (PB 1568) (PB 3168)]) =
        embedEnv (.cons (projVal (.prod (B 1568) (B 3168)) x) .nil :
          Env [.prod (B 1568) (B 3168)]) := by
    simp [embedEnv, embedVal_projVal]
  have hEvalK :
      (shcr1KeyKindInitC S b).eval (.cons x .nil) =
        (fun r => (r.1, (embedVal shcrStTy r.2, (emptyRoAvlE (Γ := [])).eval .nil))) <$>
          (shcr1KeyKindBaseInit S b).eval
            (.cons (projVal (.prod (B 1568) (B 3168)) x) .nil) := by
    simp only [shcr1KeyKindInitC, Comp.eval, hEnv]
    rw [mapComp_eval tlPrimKeyInd (shcr1KeyKindBaseInit S b)
      (shcr1KeyKindBaseInit_unsupported S b)]
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind,
      embedVal_unit_prod, emptyRoAvlE, avlEmptyE, dfltB192E, dfltDrKeyE, Expr.eval, Env.get]
  rw [hEvalK, Functor.map_map, map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  refine bind_congr_support _ _ _ fun r hr => ?_
  unfold shcr1KeyKindBaseInit at hr
  dsimp only at hr
  split_ifs at hr
  · simp only [bindV, Comp.eval, mem_support_bind_iff, mem_support_pure_iff] at hr
    obtain ⟨secb, _, rfl⟩ := hr
    simp only [Function.comp_apply, Prod.map_apply, id_eq, liftK, projVal_embedVal]
    rfl
  · simp only [bindV, Comp.eval, mem_support_bind_iff, mem_support_pure_iff] at hr
    obtain ⟨spkOrd, _, sIdx, _, secb, _, rfl⟩ := hr
    simp only [Function.comp_apply, Prod.map_apply, id_eq, liftK, projVal_embedVal]
    rfl

/-- `shcrKindChDoneC` projects `scTPk`, which `liftK P` leaves untouched. -/
theorem shcrKindChDone_fixed (sK : shcrKindStTy.denote) (aOut : Bool) :
    shcrKindChDoneC.eval (.cons (liftK P sK) (.cons aOut .nil)) =
      shcrKindChDoneC.eval (.cons sK (.cons aOut .nil)) := by
  dsimp only [shcrKindChDoneC]
  rw [runAt2_mapComp_eval (B := .bool) (.fst .v0) .v1 shcrChDoneLeg shcrChDoneLeg_unsupported,
    runAt2_mapComp_eval (B := .bool) (.fst .v0) .v1 shcrChDoneLeg shcrChDoneLeg_unsupported]
  simp only [Expr.eval, Env.get, Expr.v0, Expr.v1, projVal_liftK, shcrChDoneLeg, Comp.eval,
    liftSc]

private theorem findM_eval_congr {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List PT} {a : PT} (k : ℕ) (xs : Expr pqxdhOps Γ (.list a))
    (p : Comp pqxdhOps I (a :: Γ) .bool) (env₁ env₂ : Env Γ)
    (hxs : xs.eval env₁ = xs.eval env₂)
    (hp : ∀ x, p.eval (.cons x env₁) = p.eval (.cons x env₂)) :
    (Comp.findM k xs p).eval env₁ = (Comp.findM k xs p).eval env₂ := by
  dsimp only [Comp.eval]; rw [hxs]; congr 1; funext x; exact hp x

private theorem bind_eval_congr {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List PT} {a b : PT} (c : Comp pqxdhOps I Γ a) (k : Comp pqxdhOps I (a :: Γ) b)
    (env₁ env₂ : Env Γ)
    (hc : c.eval env₁ = c.eval env₂)
    (hk : ∀ x, k.eval (.cons x env₁) = k.eval (.cons x env₂)) :
    (Comp.bind c k).eval env₁ = (Comp.bind c k).eval env₂ := by
  dsimp only [Comp.eval]; rw [hc]; congr 1; funext x; exact hk x

private theorem query_eval_congr {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List PT} (g : I.Tag) (e : Expr pqxdhOps Γ (I.dom g)) (env₁ env₂ : Env Γ)
    (he : e.eval env₁ = e.eval env₂) :
    (Comp.query g e).eval env₁ = (Comp.query g e).eval env₂ := by
  dsimp only [Comp.eval]; rw [he]

private theorem ret_eval_congr {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List PT} {a : PT} (e : Expr pqxdhOps Γ a) (env₁ env₂ : Env Γ)
    (he : e.eval env₁ = e.eval env₂) :
    (Comp.ret (I := I) e).eval env₁ = (Comp.ret (I := I) e).eval env₂ := by
  dsimp only [Comp.eval]; rw [he]

private theorem eqB_eval_congr {Γ : List PT} {n : PNat}
    (a b : Expr pqxdhOps Γ (B n)) (env₁ env₂ : Env Γ)
    (ha : a.eval env₁ = a.eval env₂) (hb : b.eval env₁ = b.eval env₂) :
    (eqB a b).eval env₁ = (eqB a b).eval env₂ := by
  dsimp only [eqB, Expr.eval]; rw [ha, hb]

private theorem eCaseOpt_eval_congr {Γ : List PT} {a b : PT}
    (e : Expr pqxdhOps Γ (.opt a)) (d : Expr pqxdhOps Γ b)
    (f : Var (a :: Γ) a → Expr pqxdhOps (a :: Γ) b) (env₁ env₂ : Env Γ)
    (he : e.eval env₁ = e.eval env₂)
    (hd : d.eval env₁ = d.eval env₂)
    (hf : ∀ x, (f .zero).eval (.cons x env₁) = (f .zero).eval (.cons x env₂)) :
    (eCaseOpt e d f).eval env₁ = (eCaseOpt e d f).eval env₂ := by
  dsimp only [eCaseOpt, Expr.eval]; rw [he]
  cases e.eval env₂ with
  | none => exact hd
  | some x => exact hf x

private theorem optBytesEq_eval_congr {Γ : List PT} {n : PNat}
    (a b : Expr pqxdhOps Γ (.opt (B n))) (env₁ env₂ : Env Γ)
    (ha : a.eval env₁ = a.eval env₂) (hb : b.eval env₁ = b.eval env₂) :
    (optBytesEq a b).eval env₁ = (optBytesEq a b).eval env₂ := by
  dsimp only [optBytesEq]
  refine eCaseOpt_eval_congr _ _ _ _ _ ha
    (eCaseOpt_eval_congr _ _ _ _ _ hb rfl fun _ => rfl) fun x =>
    eCaseOpt_eval_congr _ _ _ _ _
      (by dsimp only [Expr.eval, Env.get, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.v]; exact hb)
      rfl fun y =>
      eqB_eval_congr _ _ _ _ rfl rfl

private theorem shcrExtractLeg_liftSc (K_on : ℕ) (s : shcrStTy.denote) (aOut : Bool)
    (sc : (Ty.prod (B 32) (B 1568)).denote) :
    (shcrExtractLeg K_on).eval (.cons (liftSc P s) (.cons aOut (.cons sc .nil))) =
      (shcrExtractLeg K_on).eval (.cons s (.cons aOut (.cons sc .nil))) := by
  rcases s with ⟨s1, s2⟩
  dsimp only [shcrExtractLeg, shcrExtractC, bindV, findMV]
  refine bind_eval_congr _ _ _ _ ?_ (fun f => ?_)
  · refine findM_eval_congr _ _ _ _ _ rfl (fun r => ?_)
    refine bind_eval_congr _ _ _ _
      (query_eval_congr _ _ _ _ rfl) (fun dec => ?_)
    refine ret_eval_congr _ _ _ ?_
    dsimp only [Expr.eval, orE]
    refine congrArg₂ and
      (optBytesEq_eval_congr _ _ _ _ rfl rfl) ?_
    refine congrArg₂ (fun b₁ b₂ => if b₁ = true then true else b₂)
      (congrArg not (eqB_eval_congr _ _ _ _ rfl rfl))
      (congrArg not (eqB_eval_congr _ _ _ _ rfl rfl))
  · exact ret_eval_congr _ _ _ (eCaseOpt_eval_congr _ _ _ _ _ rfl rfl fun _ => rfl)

/-- `shcrKindFinishC` runs `shcrExtractLeg`, which reads only `scRR`, `scTSk`, `scChosen`, and
`scTPk` (all in `.2` of `shcrStTy`), so it is invariant under `liftK P`. -/
theorem shcrKindFinish_fixed (K_on : ℕ) (sK : shcrKindStTy.denote) (aOut : Bool)
    (y : (Ty.prod (PB 32) (PB 1568)).denote) :
    (shcrKindFinishC K_on).eval (.cons (liftK P sK) (.cons aOut (.cons y .nil))) =
      (shcrKindFinishC K_on).eval (.cons sK (.cons aOut (.cons y .nil))) := by
  dsimp only [shcrKindFinishC]
  rw [runAt3_mapComp_eval (B := .bool) (C := .prod (B 32) (B 1568))
      (.fst .v0) .v1 .v2 (shcrExtractLeg K_on) (shcrExtractLeg_unsupported K_on),
    runAt3_mapComp_eval (B := .bool) (C := .prod (B 32) (B 1568))
      (.fst .v0) .v1 .v2 (shcrExtractLeg K_on) (shcrExtractLeg_unsupported K_on)]
  simp only [Expr.eval, Env.get, Expr.v0, Expr.v1, Expr.v2, projVal_liftK]
  rw [shcrExtractLeg_liftSc]

end FixedPoints

/-! ## 2. Two-stage `primElim0` refinement (`eval1`, `eval2`, and 2-stage bind) -/

section ProgramRefine

/-- Two-stage step simulation modulo `primElim0 P` from `shcrKeyInd1KeyKindAtomicProg S b` (`R'`)
to `shcrKeyInd1KeyKindAtomicProgH S b` (`R`) via `forgetπ := id` and `forgetσ := liftK P`. -/
theorem shcrKeyInd1KeyKindAtomicProgH_forgetSim (S : Setup) (b : QueryBudget) (P : Primitives)
    (x : Bytes × Bytes) :
    TwoStageForgetSimUnder (primElim0 P)
      (shcrKeyInd1KeyKindAtomicProg S b) (shcrKeyInd1KeyKindAtomicProgH S b)
      id (liftK P) (m := 0) (fun _ _ => False) (fun _ => 0) x
      (fun _ _ => True) (fun _ _ _ => True) where
  hInit := ⟨congrArg (simulateQ (primElim0 P)) (shcr1KeyKindInit_fixed P S b x),
    fun _ _ => trivial⟩
  hPre _ s' t _ _ _ :=
    ⟨by
      rw [simulateQ_map]
      exact (handlePre_ref P S true (keyIndCoreFuels S b).M_on (keyIndCoreFuels S b).roCap s' t).symm,
     fun _ _ _ => trivial, fun _ _ _ _ => trivial⟩
  hChDone _ s' aOut _ _ :=
    congrArg (simulateQ (primElim0 P)) (shcrKindChDone_fixed P s' aOut).symm
  hResume _ p' s' y _ _ :=
    ⟨by
      rw [simulateQ_map]
      exact (resume_ref P S (keyIndCoreFuels S b).M_on (keyIndCoreFuels S b).roCap s' p' y).symm,
     fun _ _ => trivial⟩
  hPost _ s' t _ _ _ :=
    ⟨by
      rw [simulateQ_map]
      exact (handlePost_ref P S true (keyIndCoreFuels S b).M_on (keyIndCoreFuels S b).roCap s' t).symm,
     fun _ _ => trivial⟩
  hFinish _ s' aOut y _ _ :=
    congrArg (simulateQ (primElim0 P))
      (shcrKindFinish_fixed P (keyIndCoreFuels S b).M_on s' aOut y).symm

/-- Common intermediate stage-1 outcome type (`Mid`) shared definitionally by
`shcrKeyInd1KeyKindAtomicProgH S b` and `shcrKeyInd1KeyKindAtomicProg S b`. -/
abbrev KeyIndShcrMid (S : Setup) : Type :=
  Mid (keyIndSpec S) (Ty.bool : Ty pqAtomicSig).denote (embedTy pauseTy).denote
    shcrKindStTy.denote (PB 1568 : Ty pqAtomicSig).denote

/-- Stage-1 `primElim0 P` refinement: `shcrKeyInd1KeyKindAtomicProgH.eval1` agrees with
`shcrKeyInd1KeyKindAtomicProg.eval1` up to `forgetMid id (liftK P)` on the intermediate state. -/
theorem shcrKeyInd1KeyKindAtomicProgH_eval1_elim (S : Setup) (b : QueryBudget) (P : Primitives)
    (Adv : Unit → OracleComp (unifSpec + keyIndSpec S) Bool)
    (x : Bytes × Bytes) (fuel : Nat) (dflt : Bool) :
    simulateQ (primElim0 P) ((shcrKeyInd1KeyKindAtomicProgH S b).eval1 Adv x fuel dflt) =
      Prod.map id (forgetMid (G := keyIndSpec S) id (liftK P)) <$>
        simulateQ (primElim0 P) ((shcrKeyInd1KeyKindAtomicProg S b).eval1 Adv x fuel dflt) := by
  have h := ((shcrKeyInd1KeyKindAtomicProgH_forgetSim S b P x).eval1_eq Adv
    (fun _ j => j.elim0) fuel dflt).1
  exact h.symm.trans (simulateQ_map (primElim0 P) _ _)

/-- Stage-2 `primElim0 P` refinement: from any stage-1 outcome `m`, running
`shcrKeyInd1KeyKindAtomicProgH.eval2` on `forgetMid id (liftK P) m` agrees with running
`shcrKeyInd1KeyKindAtomicProg.eval2` on `m`. -/
theorem shcrKeyInd1KeyKindAtomicProgH_eval2_elim (S : Setup) (b : QueryBudget) (P : Primitives)
    (m : KeyIndShcrMid S)
    (y : Bytes × Bytes) (fuel : Nat) (dflt : Bool) :
    simulateQ (primElim0 P)
        ((shcrKeyInd1KeyKindAtomicProgH S b).eval2
          (forgetMid (G := keyIndSpec S) id (liftK P) m) y fuel dflt) =
      simulateQ (primElim0 P) ((shcrKeyInd1KeyKindAtomicProg S b).eval2 m y fuel dflt) := by
  have hm : MidSimInv (G := keyIndSpec S) (m := 0) (fun _ _ => False) (fun _ => 0)
      (fun _ _ => True) (fun _ _ _ => True) m := by
    cases m with
    | done _ _ => exact ⟨fun j => j.elim0, fun j => j.elim0, trivial⟩
    | paused _ _ _ _ _ =>
      exact ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, trivial,
        fun _ j => j.elim0⟩
  exact ((shcrKeyInd1KeyKindAtomicProgH_forgetSim S b P
    (([], []) : Bytes × Bytes)).eval2_eq m hm y fuel dflt).symm

/-- Full two-stage experiment equality for any challenger `impl` absorbing `primElim0 P`
(`forgetMid id (liftK P)` cancels across stage 1 → stage 2). -/
theorem shcrKeyInd1KeyKindAtomicProgH_simulateQ_eval_bind_eq (S : Setup) (b : QueryBudget)
    (P : Primitives) {ι'' : Type} {T'' : OracleSpec ι''} {β : Type}
    (impl : QueryImpl PrimBaseSpec (OracleComp T''))
    (hAbs : ∀ q, simulateQ impl (primElim0 P q) = impl q)
    (Adv : Unit → OracleComp (unifSpec + keyIndSpec S) Bool)
    (x : Bytes × Bytes) (fuel1 fuel2 : Nat) (dflt : Bool)
    (chall : Bytes → (Bytes × Bytes → OracleComp T'' Bytes) → OracleComp T'' β) :
    (simulateQ impl ((shcrKeyInd1KeyKindAtomicProgH S b).eval1 Adv x fuel1 dflt) >>= fun cm =>
      chall cm.1 (fun y =>
        simulateQ impl ((shcrKeyInd1KeyKindAtomicProgH S b).eval2 cm.2 y fuel2 dflt))) =
    (simulateQ impl ((shcrKeyInd1KeyKindAtomicProg S b).eval1 Adv x fuel1 dflt) >>= fun cm =>
      chall cm.1 (fun y =>
        simulateQ impl ((shcrKeyInd1KeyKindAtomicProg S b).eval2 cm.2 y fuel2 dflt))) :=
  ((shcrKeyInd1KeyKindAtomicProgH_forgetSim S b P x).simulateQ_eval_bind_eq impl hAbs Adv
    (fun _ j => j.elim0) fuel1 fuel2 dflt chall).symm

end ProgramRefine

/-! ## 3. Syntactic primitive-query bound (`shcrKeyInd1KeyKindAtomicProgH_q_prim`) -/

section QueryBound

set_option linter.unusedSimpArgs false

private theorem mapPrim_queries_le {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t) :
    (mapComp tlPrimKeyInd c).queries primIfacePrimQueryWeight samplerZeroQueryWeight ≤
      c.queries primW primWS :=
  mapComp_queries_le tlPrimKeyInd primW primWS primIfacePrimQueryWeight tlPrimKeyInd_primW c

private theorem runAt2_queries {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {w : I.Tag → ℕ} {ws : I.smp.Samp → ℕ} {Γ : List (Ty pqAtomicSig)} {A B R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (c : Comp pqAtomicOps I [A, B] R) :
    (runAt2 aE bE c).queries w ws = c.queries w ws := by simp [runAt2, Comp.queries]

private theorem runAt3_queries {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {w : I.Tag → ℕ} {ws : I.smp.Samp → ℕ} {Γ : List (Ty pqAtomicSig)} {A B C R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (cE : Expr pqAtomicOps Γ C)
    (m : Comp pqAtomicOps I [A, B, C] R) :
    (runAt3 aE bE cE m).queries w ws = m.queries w ws := by simp [runAt3, Comp.queries]

private theorem runAt4_queries {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {w : I.Tag → ℕ} {ws : I.smp.Samp → ℕ} {Γ : List (Ty pqAtomicSig)} {A B C D R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (cE : Expr pqAtomicOps Γ C)
    (dE : Expr pqAtomicOps Γ D) (m : Comp pqAtomicOps I [A, B, C, D] R) :
    (runAt4 aE bE cE dE m).queries w ws = m.queries w ws := by simp [runAt4, Comp.queries]

private theorem runAt5_queries {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {w : I.Tag → ℕ} {ws : I.smp.Samp → ℕ} {Γ : List (Ty pqAtomicSig)} {A B C D E R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (cE : Expr pqAtomicOps Γ C)
    (dE : Expr pqAtomicOps Γ D) (eE : Expr pqAtomicOps Γ E) (m : Comp pqAtomicOps I [A, B, C, D, E] R) :
    (runAt5 aE bE cE dE eE m).queries w ws = m.queries w ws := by simp [runAt5, Comp.queries]

private theorem runAt6_queries {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {w : I.Tag → ℕ} {ws : I.smp.Samp → ℕ} {Γ : List (Ty pqAtomicSig)}
    {A B C D E F R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (cE : Expr pqAtomicOps Γ C)
    (dE : Expr pqAtomicOps Γ D) (eE : Expr pqAtomicOps Γ E) (fE : Expr pqAtomicOps Γ F)
    (m : Comp pqAtomicOps I [A, B, C, D, E, F] R) :
    (runAt6 aE bE cE dE eE fE m).queries w ws = m.queries w ws := by simp [runAt6, Comp.queries]

private theorem caseSum_queries_le {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {w : I.Tag → ℕ} {ws : I.smp.Samp → ℕ} {Γ : List (Ty pqAtomicSig)} {A B R : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ (.sum A B)) (c1 : Comp pqAtomicOps I (A :: Γ) R)
    (c2 : Comp pqAtomicOps I (B :: Γ) R) {M : ℕ} (h1 : c1.queries w ws ≤ M) (h2 : c2.queries w ws ≤ M) :
    (Comp.caseSum e c1 c2).queries w ws ≤ M := by
  simp only [Comp.queries]; exact Nat.max_le.mpr ⟨h1, h2⟩

private theorem compRename_queries_eq {S : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops S}
    {ι : Type} {T : OracleSpec ι} {I : Iface S T} {w : I.Tag → ℕ} {ws : I.smp.Samp → ℕ} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ {a}, Var Γ a → Var Δ a) (c : Comp O I Γ t),
      (compRename ξ c).queries w ws = c.queries w ws
  | _, _, _, _, .ret _ | _, _, _, _, .sample _ _ | _, _, _, _, .query _ _ => rfl
  | _, _, _, _, .bind c k => by
    simp only [compRename, Comp.queries, compRename_queries_eq _ c, compRename_queries_eq _ k]
  | _, _, _, _, .ite _ c d | _, _, _, _, .caseOpt _ c d | _, _, _, _, .caseSum _ c d => by
    simp only [compRename, Comp.queries, compRename_queries_eq _ c, compRename_queries_eq _ d]
  | _, _, _, _, .iter _ _ body | _, _, _, _, .findM _ _ body
  | _, _, _, _, .anyM _ _ body | _, _, _, _, .mapM _ _ body => by
    simp only [compRename, Comp.queries, compRename_queries_eq _ body]
  | _, _, _, _, .consumeFirstM _ _ p _ => by
    simp only [compRename, Comp.queries, compRename_queries_eq _ p]
  | _, _, _, _, .foldM _ _ _ f => by
    simp only [compRename, Comp.queries, compRename_queries_eq _ f]

private theorem dispatchKeyIndQ_queries_le {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {w : I.Tag → ℕ} {ws : I.smp.Samp → ℕ} (S : Setup) {Γ : List (Ty pqAtomicSig)} {R : Ty pqAtomicSig}
    (qE : Expr pqAtomicOps Γ ((pqKeyIndCodec S).Q)) (M : ℕ)
    (a1 a2 : Comp pqAtomicOps I (.base (.fin S.N_id) :: Γ) R)
    (a3 : Comp pqAtomicOps I (.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)) :: Γ) R)
    (a4 : Comp pqAtomicOps I
      (.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.base (.fin S.N_opk))) :: Γ) R)
    (a5 : Comp pqAtomicOps I
      (.prod (.base (.fin S.N_id))
        (.prod (.base (.fin S.N_send_opk)) (bundleT (ℓ := 0) (Pt := Empty))) :: Γ) R)
    (a6 : Comp pqAtomicOps I
      (.prod (.base (.fin S.N_id))
        (.prod (.base (.fin S.N_send_no_opk)) (bundleT (ℓ := 0) (Pt := Empty))) :: Γ) R)
    (a7 : Comp pqAtomicOps I
      (.prod (.base (.fin S.N_id))
        (.prod (.base (.fin S.N_recv))
          (.prod (.base (.fin S.N_opk)) (hdrT (ℓ := 0) (Pt := Empty)))) :: Γ) R)
    (a8 : Comp pqAtomicOps I
      (.prod (.base (.fin S.N_id))
        (.prod (.base (.fin S.N_recv))
          (.prod (.base (.fin S.N_no_opk)) (hdrT (ℓ := 0) (Pt := Empty)))) :: Γ) R)
    (a9 : Comp pqAtomicOps I (sidT (ℓ := 0) (Pt := Empty) S :: Γ) R)
    (a10 : Comp pqAtomicOps I (PB 192 :: Γ) R)
    (a11 : Comp pqAtomicOps I (.unit :: Γ) R)
    (a12 : Comp pqAtomicOps I (sidT (ℓ := 0) (Pt := Empty) S :: Γ) R)
    (a13 : Comp pqAtomicOps I (PB 32 :: Γ) R)
    (a14 : Comp pqAtomicOps I (.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)) :: Γ) R)
    (h1 : a1.queries w ws ≤ M) (h2 : a2.queries w ws ≤ M) (h3 : a3.queries w ws ≤ M)
    (h4 : a4.queries w ws ≤ M) (h5 : a5.queries w ws ≤ M) (h6 : a6.queries w ws ≤ M)
    (h7 : a7.queries w ws ≤ M) (h8 : a8.queries w ws ≤ M) (h9 : a9.queries w ws ≤ M)
    (h10 : a10.queries w ws ≤ M) (h11 : a11.queries w ws ≤ M) (h12 : a12.queries w ws ≤ M)
    (h13 : a13.queries w ws ≤ M) (h14 : a14.queries w ws ≤ M) :
    (dispatchKeyIndQ S qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14).queries w ws ≤ M := by
  dsimp only [dispatchKeyIndQ]
  refine caseSum_queries_le _ _ _ h1 <| caseSum_queries_le _ _ _ (by simpa [compRename_queries_eq]) <|
    caseSum_queries_le _ _ _ (by simpa [compRename_queries_eq]) <|
    caseSum_queries_le _ _ _ (by simpa [compRename_queries_eq]) <|
    caseSum_queries_le _ _ _ (by simpa [compRename_queries_eq]) <|
    caseSum_queries_le _ _ _ (by simpa [compRename_queries_eq]) <|
    caseSum_queries_le _ _ _ (by simpa [compRename_queries_eq]) <|
    caseSum_queries_le _ _ _ (by simpa [compRename_queries_eq]) <|
    caseSum_queries_le _ _ _ (by simpa [compRename_queries_eq]) <|
    caseSum_queries_le _ _ _ (by simpa [compRename_queries_eq]) <|
    caseSum_queries_le _ _ _ (by simpa [compRename_queries_eq]) <|
    caseSum_queries_le _ _ _ (by simpa [compRename_queries_eq]) <|
    caseSum_queries_le _ _ _ (by simpa [compRename_queries_eq]) (by simpa [compRename_queries_eq])

private theorem shcrNonSessionLegs_queries_le (S : Setup) (K : ℕ) :
    (shcrInitPrin1KeyLeg K).queries primW primWS ≤ 4 ∧
    (shcrCorruptLeg K).queries primW primWS ≤ 4 ∧
    (shcrActiveGenSpkLeg S K).queries primW primWS ≤ 4 ∧
    (shcrGenOpkLeg K).queries primW primWS ≤ 4 ∧
    (shcrTestLeg K).queries primW primWS ≤ 4 ∧
    (shcrRevDhLeg K).queries primW primWS ≤ 4 ∧
    (shcrRevSessLeg K).queries primW primWS ≤ 4 ∧
    shcrRegKeyLeg.queries primW primWS ≤ 4 ∧
    (shcrRevSpkLeg K).queries primW primWS ≤ 4 := by
  refine ⟨by simp [shcrInitPrin1KeyLeg, initPrin1KeyB, onBase_queries, bindV, Comp.queries],
    by simp [shcrCorruptLeg, onBase_queries, corruptB_queries],
    by simp [shcrActiveGenSpkLeg, caseOptV, bindV, onBase_queries, genSpkB_queries, Comp.queries],
    by simp [shcrGenOpkLeg, onBase_queries, genOpkB_queries],
    by simp [shcrTestLeg, onBase_queries, testB_queries],
    by simp [shcrRevDhLeg, onBase_queries, revealDhB_queries],
    by simp [shcrRevSessLeg, onBase_queries, revealB_queries],
    by simp [shcrRegKeyLeg, onBase_queries, registerB_queries],
    by simp [shcrRevSpkLeg, onBase_queries, revealSpkB_queries]⟩

private theorem shcrLiftLegArmK_queries_le (S : Setup) {A : Ty pqAtomicSig} {P : Ty pqSig}
    (payE : Expr pqAtomicOps [A, shcrKindStTy, (pqKeyIndCodec S).Q] (embedTy P))
    (leg : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface [shcrStTy, P] SCS)
    {Q : ℕ} (hLeg : leg.queries primW primWS ≤ Q) :
    (shcrLiftLegArmK S payE leg).queries primIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q := by
  have hMap := mapPrim_queries_le leg
  simp only [shcrLiftLegArmK, runAt2_queries, Comp.queries]; omega

private theorem primW_eq_wPrimBase : primW = wPrimBase := rfl
private theorem primWS_eq_wsZeroBase : primWS = wsZeroBase := rfl

private theorem shcrInitiatePreRoCH_queries_le (S : Setup) (K : ℕ) (opk : Bool) :
    (shcrInitiatePreRoCH S K opk).queries primW primWS ≤ 11 + 8 * S.N_dh := by
  rw [primW_eq_wPrimBase, primWS_eq_wsZeroBase]
  refine (Comp.queries_le_queriesUB wPrimBase wsZeroBase _).trans ?_
  have hM : min K S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
  simp only [shcrInitiatePreRoCH, initFinishPreRoC, preCheckHC, koskBundleOkHC, checkSigsHC,
    letV_queriesUB, bindV_queriesUB, caseOptV_queriesUB, bundleP8C_primUB, findHonestHC_primUB,
    isGameSpkHC_primUB, isGameOpkHC_primUB, resolveSigPkHC_primUB, sBytes32_queriesUB,
    qSigVerify_queriesUB, qKemEncaps_queriesUB, qX25519Base_queriesUB, qX25519_queriesUB,
    Comp.queriesUB]
  omega

private theorem shcrInitiatePostRoCH_queries_le (S : Setup) (K : ℕ) :
    (shcrInitiatePostRoCH S K).queries primW primWS ≤ 3 + 10 * S.N_dh + 8 * S.N_sess_tot := by
  rw [primW_eq_wPrimBase, primWS_eq_wsZeroBase]
  refine (Comp.queries_le_queriesUB wPrimBase wsZeroBase _).trans ?_
  have hM : min K S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
  have hMs : min K S.N_sess_tot ≤ S.N_sess_tot := Nat.min_le_right _ _
  simp only [shcrInitiatePostRoCH, initFinishPostRoCH, letV_queriesUB, bindV_queriesUB,
    caseOptV_queriesUB, findMV_queriesUB, bundleP8C_primUB, honestPeerHC_primUB,
    checkProvHC_primUB, partnerHC_primUB, sDrKey96_queriesUB, findHonestHC_primUB,
    Comp.queriesUB]
  omega

private theorem shcrResumePostRoCH_queries_le (S : Setup) (K : ℕ) :
    (shcrResumePostRoCH S K).queries primW primWS ≤ 3 + 10 * S.N_dh + 8 * S.N_sess_tot := by
  rw [primW_eq_wPrimBase, primWS_eq_wsZeroBase]
  refine (Comp.queries_le_queriesUB wPrimBase wsZeroBase _).trans ?_
  have hM : min K S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
  have hMs : min K S.N_sess_tot ≤ S.N_sess_tot := Nat.min_le_right _ _
  simp only [shcrResumePostRoCH, initFinishPostRoCH, letV_queriesUB, bindV_queriesUB,
    caseOptV_queriesUB, findMV_queriesUB, bundleP8C_primUB, honestPeerHC_primUB,
    checkProvHC_primUB, partnerHC_primUB, sDrKey96_queriesUB, findHonestHC_primUB,
    Comp.queriesUB]
  omega

private theorem tryPauseHC_queries_le (S : Setup) (K : ℕ) (opk : Bool) :
    (tryPauseHC S K opk (Γ₁ := [shcrStTy, initQTy]) (Γ₂ := [initQTy]) (Δ := [shcrStTy, initQTy])
      .zero .zero).queries primW primWS ≤ 5 + 8 * S.N_dh := by
  rw [primW_eq_wPrimBase, primWS_eq_wsZeroBase]
  refine (Comp.queries_le_queriesUB wPrimBase wsZeroBase _).trans ?_
  have hM : min K S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
  simp only [tryPauseHC, preCheckHC, koskBundleOkHC, checkSigsHC, letV_queriesUB, bindV_queriesUB,
    caseOptV_queriesUB, bundleP8C_primUB, findHonestHC_primUB, isGameSpkHC_primUB,
    isGameOpkHC_primUB, resolveSigPkHC_primUB, qSigVerify_queriesUB, Comp.queriesUB]
  omega

private theorem koskSenderOkHC_queries (S : Setup) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (st : Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndStateTy)
    (ikP8 : Var Γ₂ (B 32)) :
    (koskSenderOkHC (Δ := Δ) S K st ikP8).queries primW primWS ≤ min K S.N_dh := by
  rw [primW_eq_wPrimBase, primWS_eq_wsZeroBase]
  refine (Comp.queries_le_queriesUB wPrimBase wsZeroBase _).trans ?_
  simp only [koskSenderOkHC, bindV_queriesUB, findHonestHC_primUB, Comp.queriesUB]
  omega

private theorem shcrAcceptPreRoCH_queries_le (S : Setup) (K : ℕ) (opk : Bool) :
    (shcrAcceptPreRoCH S K opk).queries primW primWS ≤ 14 + 2 * S.N_dh := by
  have hM : min K S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
  cases opk <;> {
    have hK := koskSenderOkHC_queries S K
      (Γ₁ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndStateTy, shcrStTy, accQTy])
      (Γ₂ := [B 32, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndStateTy, shcrStTy, accQTy])
      (Δ := [B 32, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndStateTy, shcrStTy, accQTy])
      .zero .zero
    simp only [shcrAcceptPreRoCH, coreAcceptPreRoCH, letV, bindV, caseOptV, acceptKeysC_queries,
      queries_qPow8, queries_qKemDecaps, queries_qX25519, Comp.queries, ↓reduceIte,
      Bool.false_eq_true] at hK ⊢
    omega
  }

private theorem shcrAcceptPostRoCH_queries_le (S : Setup) (K : ℕ) (opk : Bool) :
    (shcrAcceptPostRoCH S K opk).queries primW primWS ≤ 2 + 12 * S.N_dh := by
  rw [primW_eq_wPrimBase, primWS_eq_wsZeroBase]
  refine (Comp.queries_le_queriesUB wPrimBase wsZeroBase _).trans ?_
  have hM : min K S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
  simp only [shcrAcceptPostRoCH, letV_queriesUB, bindV_queriesUB, caseOptV_queriesUB,
    qPow8_queriesUB, findHonestHC_primUB, recordRespHC_primUB, qKemDecaps_queriesUB,
    Comp.queriesUB]
  omega

private theorem shcrInitArmPostKH_queries_le (S : Setup) (K_on capRo N_s : ℕ) (opk : Bool) :
    (shcrInitArmPostKH S K_on capRo N_s opk).queries
        primIfacePrimQueryWeight samplerZeroQueryWeight ≤
      14 + 18 * S.N_dh + 8 * S.N_sess_tot := by
  have hPreM := Nat.le_trans (mapPrim_queries_le (shcrInitiatePreRoCH S K_on opk))
    (shcrInitiatePreRoCH_queries_le S K_on opk)
  have hPostM := Nat.le_trans (mapPrim_queries_le (shcrInitiatePostRoCH S K_on))
    (shcrInitiatePostRoCH_queries_le S K_on)
  have hRo : (roShadowQueryC tlPrimKeyInd capRo
      (Γ := embedTy shcrInitMidTy :: embedTy (.sum SCS shcrInitMidTy) ::
            .prod (.base (.fin S.N_id)) (.prod (.base (.fin N_s)) (bundleT (ℓ := 0) (Pt := Empty))) ::
            shcrKindStTy :: (pqKeyIndCodec S).Q :: [])
      (shcrRoListAtomicE (.fst .v3)) (.snd .v3) (.fst .v0)).queries
      primIfacePrimQueryWeight samplerZeroQueryWeight = 0 :=
    roShadowQueryC_queries_zero tlPrimKeyInd primIfacePrimQueryWeight capRo _ _ _
  simp only [shcrInitArmPostKH, runAt2_queries, runAt4_queries, Comp.queries]; rw [hRo]; omega

private theorem shcrInitArmPreKH_queries_le (S : Setup) (K_on capRo N_s : ℕ) (opk : Bool) :
    (shcrInitArmPreKH S K_on capRo N_s opk).queries
        primIfacePrimQueryWeight samplerZeroQueryWeight ≤
      80 * S.N_dh + 16 * S.N_sess_tot + 184 := by
  let tp := tryPauseHC S K_on opk (Γ₁ := [shcrStTy, initQTy]) (Γ₂ := [initQTy])
    (Δ := [shcrStTy, initQTy]) .zero .zero
  have hTpM := Nat.le_trans (mapPrim_queries_le tp) (tryPauseHC_queries_le S K_on opk)
  have hPost := shcrInitArmPostKH_queries_le S K_on capRo N_s opk
  dsimp only [tp] at hTpM
  simp only [shcrInitArmPreKH, runAt2_queries, compRename_queries_eq, Comp.queries]; omega

private theorem shcrAccArmPostKH_queries_le (S : Setup) (K_on capRo N_o : ℕ) (opk : Bool) :
    (shcrAccArmPostKH S K_on capRo N_o opk).queries
        primIfacePrimQueryWeight samplerZeroQueryWeight ≤
      80 * S.N_dh + 16 * S.N_sess_tot + 184 := by
  have hPreM := Nat.le_trans (mapPrim_queries_le (shcrAcceptPreRoCH S K_on opk))
    (shcrAcceptPreRoCH_queries_le S K_on opk)
  have hPostM := Nat.le_trans (mapPrim_queries_le (shcrAcceptPostRoCH S K_on opk))
    (shcrAcceptPostRoCH_queries_le S K_on opk)
  have hRo : (roShadowQueryC tlPrimKeyInd capRo
      (Γ := embedTy shcrAccMidTy :: embedTy (.opt shcrAccMidTy) ::
            .prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv))
              (.prod (.base (.fin N_o)) (hdrT (ℓ := 0) (Pt := Empty)))) ::
            shcrKindStTy :: (pqKeyIndCodec S).Q :: [])
      (shcrRoListAtomicE (.fst .v3)) (.snd .v3) (.fst .v0)).queries
      primIfacePrimQueryWeight samplerZeroQueryWeight = 0 :=
    roShadowQueryC_queries_zero tlPrimKeyInd primIfacePrimQueryWeight capRo _ _ _
  simp only [shcrAccArmPostKH, runAt2_queries, runAt5_queries, Comp.queries]; rw [hRo]; omega

private theorem shcrRoArmK_queries_zero (S : Setup) (capRo : ℕ) :
    (shcrRoArmK S capRo).queries primIfacePrimQueryWeight samplerZeroQueryWeight = 0 := by
  have hRo : (roShadowQueryC tlPrimKeyInd capRo (Γ := [PB 192, shcrKindStTy, (pqKeyIndCodec S).Q])
      (shcrRoListAtomicE (.fst .v1)) (.snd .v1) .v0).queries
      primIfacePrimQueryWeight samplerZeroQueryWeight = 0 :=
    roShadowQueryC_queries_zero tlPrimKeyInd primIfacePrimQueryWeight capRo _ _ _
  have hSet := mapPrim_queries_le shcrSetRoRespC
  have hSet0 : shcrSetRoRespC.queries primW primWS = 0 := rfl
  simp only [shcrRoArmK, runAt3_queries, Comp.queries]; omega

/-- Syntactic primitive-query bound for `shcrKeyInd1KeyKindAtomicProgH`. -/
theorem shcrKeyInd1KeyKindAtomicProgH_q_prim (S : Setup) (b : QueryBudget) :
    (shcrKeyInd1KeyKindAtomicProgH S b).totalQueries
        primIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤
      primQueryBudget S b := by
  let f := keyIndCoreFuels S b
  let Q := 80 * S.N_dh + 16 * S.N_sess_tot + 184
  have hInit : (shcr1KeyKindInitC S b).queries primIfacePrimQueryWeight samplerZeroQueryWeight = 0 := by
    have hB : (shcr1KeyKindBaseInit S b).queries primW primWS = 0 := by
      dsimp only [shcr1KeyKindBaseInit]
      split <;> simp [bindV, queries_sBool, queries_sIndex, Comp.queries]
    have hM := mapPrim_queries_le (shcr1KeyKindBaseInit S b)
    simp only [shcr1KeyKindInitC, Comp.queries]; omega
  have hChDone : shcrKindChDoneC.queries primIfacePrimQueryWeight samplerZeroQueryWeight = 0 := by
    have hM := mapPrim_queries_le shcrChDoneLeg
    have h0 : shcrChDoneLeg.queries primW primWS = 0 := rfl
    simp only [shcrKindChDoneC, runAt2_queries]; omega
  have hFinish : (shcrKindFinishC f.M_on).queries primIfacePrimQueryWeight samplerZeroQueryWeight ≤
      b.q_total := by
    have hM := mapPrim_queries_le (shcrExtractLeg f.M_on)
    have hE : (shcrExtractLeg f.M_on).queries primW primWS = f.M_on := by
      simp [shcrExtractLeg, shcrExtractC_queries]
    have hMon : f.M_on ≤ b.q_total := Nat.min_le_right _ _
    simp only [shcrKindFinishC, runAt3_queries]; omega
  have hResume : (shcr1KeyKindResumeCH S b).queries
      primIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q := by
    have hPre : shcrResumePreRoC.queries primW primWS = 5 := by
      simp [shcrResumePreRoC, initFinishPreRoC, letV, bindV, queries_sBytes32,
        queries_qX25519Base, queries_qX25519, Comp.queries]
    have hPost := shcrResumePostRoCH_queries_le S f.M_on
    have hPreM := mapPrim_queries_le shcrResumePreRoC
    have hPostM := Nat.le_trans (mapPrim_queries_le (shcrResumePostRoCH S f.M_on)) hPost
    have hRo : (roShadowQueryC tlPrimKeyInd f.roCap
        (Γ := [embedTy (.prod (B 192) (.prod (B 32) (B 32))),
               shcrKindStTy, embedTy pauseTy, .prod (PB 32) (PB 1568)])
        (shcrRoListAtomicE (.fst .v1)) (.snd .v1) (.fst .v0)).queries
        primIfacePrimQueryWeight samplerZeroQueryWeight = 0 :=
      roShadowQueryC_queries_zero tlPrimKeyInd primIfacePrimQueryWeight f.roCap _ _ _
    dsimp only [shcr1KeyKindResumeCH, shcrKindResumeCH, f] at hRo hPostM ⊢
    simp only [runAt3_queries, runAt6_queries, Comp.queries, Q]; rw [hRo]; omega
  rcases shcrNonSessionLegs_queries_le S f.M_on with ⟨hL1, hL2, hL3, hL4, hL9, hL11, hL12, hL13, hL14⟩
  have hRo0 := shcrRoArmK_queries_zero S f.roCap
  have hPreQ : (shcrKeyInd1KeyKindAtomicProgH S b).handlePre.queries
      primIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q := by
    dsimp only [shcrKeyInd1KeyKindAtomicProgH, shcr1KeyKindHandlePreCH, shcrKindHandlePreCH]
    simp only [↓reduceIte]
    refine dispatchKeyIndQ_queries_le S .v1 Q _ _ _ _ _ _ _ _ _ _ _ _ _ _
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · have := shcrLiftLegArmK_queries_le S (aop (.finVal S.N_id) .v0) _ hL1
      dsimp only [f] at this; simp only [Comp.queries]; omega
    · have := shcrLiftLegArmK_queries_le S (aop (.finVal S.N_id) .v0) _ hL2
      dsimp only [f] at this; simp only [Comp.queries]; omega
    · have := shcrLiftLegArmK_queries_le S (finPairToNatE S.N_id S.N_recv .v0) _ hL3
      dsimp only [f] at this; simp only [Comp.queries]; omega
    · have := shcrLiftLegArmK_queries_le S (finTripleToNatE S.N_id S.N_recv S.N_opk .v0) _ hL4
      dsimp only [f] at this; simp only [Comp.queries]; omega
    · exact shcrInitArmPreKH_queries_le S _ _ S.N_send_opk true
    · exact shcrInitArmPreKH_queries_le S _ _ S.N_send_no_opk false
    · have := shcrAccArmPostKH_queries_le S (keyIndCoreFuels S b).M_on (keyIndCoreFuels S b).roCap
        S.N_opk true
      simp only [Comp.queries, Q] at this ⊢; omega
    · have := shcrAccArmPostKH_queries_le S (keyIndCoreFuels S b).M_on (keyIndCoreFuels S b).roCap
        S.N_no_opk false
      simp only [Comp.queries, Q] at this ⊢; omega
    · have := shcrLiftLegArmK_queries_le S (finSidToNatExpr S .v0) _ hL9
      dsimp only [f] at this; simp only [Comp.queries]; omega
    · dsimp only [f] at hRo0; simp only [Comp.queries]; omega
    · have := shcrLiftLegArmK_queries_le S (A := .unit) .unit _ hL11
      dsimp only [f] at this; simp only [Comp.queries]; omega
    · have := shcrLiftLegArmK_queries_le S (finSidToNatExpr S .v0) _ hL12
      dsimp only [f] at this; simp only [Comp.queries]; omega
    · have := shcrLiftLegArmK_queries_le S .v0 _ hL13; simp only [Comp.queries]; omega
    · have := shcrLiftLegArmK_queries_le S (finPairToNatE S.N_id S.N_recv .v0) _ hL14
      dsimp only [f] at this; simp only [Comp.queries]; omega
  have hPostQ : (shcrKeyInd1KeyKindAtomicProgH S b).handlePost.queries
      primIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q := by
    dsimp only [shcrKeyInd1KeyKindAtomicProgH, shcr1KeyKindHandlePostCH, shcrKindHandlePostCH]
    simp only [↓reduceIte]
    refine dispatchKeyIndQ_queries_le S .v1 Q _ _ _ _ _ _ _ _ _ _ _ _ _ _
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact Nat.le_trans (shcrLiftLegArmK_queries_le S _ _ hL1) (by omega)
    · exact Nat.le_trans (shcrLiftLegArmK_queries_le S _ _ hL2) (by omega)
    · exact Nat.le_trans (shcrLiftLegArmK_queries_le S _ _ hL3) (by omega)
    · exact Nat.le_trans (shcrLiftLegArmK_queries_le S _ _ hL4) (by omega)
    · exact Nat.le_trans (shcrInitArmPostKH_queries_le S _ _ S.N_send_opk true)
        (by dsimp only [Q]; omega)
    · exact Nat.le_trans (shcrInitArmPostKH_queries_le S _ _ S.N_send_no_opk false)
        (by dsimp only [Q]; omega)
    · exact shcrAccArmPostKH_queries_le S _ _ S.N_opk true
    · exact shcrAccArmPostKH_queries_le S _ _ S.N_no_opk false
    · exact Nat.le_trans (shcrLiftLegArmK_queries_le S _ _ hL9) (by omega)
    · dsimp only [f] at hRo0; omega
    · exact Nat.le_trans (shcrLiftLegArmK_queries_le S (A := .unit) _ _ hL11) (by omega)
    · exact Nat.le_trans (shcrLiftLegArmK_queries_le S _ _ hL12) (by omega)
    · exact Nat.le_trans (shcrLiftLegArmK_queries_le S _ _ hL13) (by omega)
    · exact Nat.le_trans (shcrLiftLegArmK_queries_le S _ _ hL14) (by omega)
  have hJoinQ {qInit qPre qPost qDone qRes qFin : ℕ}
      (hi : qInit = 0) (hPre : qPre ≤ Q) (hPost : qPost ≤ Q)
      (hd : qDone = 0) (hr : qRes ≤ Q) (hf : qFin ≤ b.q_total) :
      qInit + b.q_total * max qPre qPost + max qDone qRes + qFin ≤
        (b.q_total + 1) * Q + b.q_total := by
    have hmH : max qPre qPost ≤ Q := Nat.max_le.mpr ⟨hPre, hPost⟩
    have hmCR : max qDone qRes ≤ Q := Nat.max_le.mpr ⟨by omega, hr⟩
    have hMul := Nat.mul_le_mul_left b.q_total hmH
    nlinarith
  refine Nat.le_trans (hJoinQ hInit hPreQ hPostQ hChDone hResume hFinish) ?_
  unfold primQueryBudget
  dsimp only [Q]
  nlinarith

end QueryBound

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndShcrKHProgRefine
