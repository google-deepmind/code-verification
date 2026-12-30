/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Pqxdh.Security.Headline -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.KindedDispatch
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.PqAstSpecs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableCost
meta import Computational.Proofs.WordRAM.Compile.Auto.AstTactic

/-!
# Per-Query-Kind Cost Bounds for `KeyIndCoreK`

Proves syntactic `cost`, `costAt`, and `queries` bounds for the shadow-indexed `KeyIndCoreK` and
`KemShCr` handlers via `PqAstSpecs` and `auto_ast`, establishing logarithmic `.roQuery` step cost
(`O(bits roCap)`) and clamped online arm bounds (`shcrOnlineArmBudget`) for `KindedDispatch`.
Also exports shared `runAt*` and payload-expression cost helpers reused by `KeyIndGapDhKCost`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKCost

open OracleSpec OracleComp
open _root_.SignalPqxdh (Setup QueryBudget KeyIndQuery)
open _root_.SignalPqxdh.Security (keyIndQueryKind)
open _root_.ReductionDsl (
  Ty Var Expr Comp Env Iface
  pqAtomicSig pqAtomicOps pqKeyIndCodec
  B PB drKeyT bits
)
open _root_.Computational.Proofs.ReductionDsl.KindedDispatch (
  DispatchesTo costAt_le_arm_cost_of_dispatchesTo
)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  TagLift tlPrimKeyInd embedTy finSidToNatExpr
  exprRename_cost compRename_cost mapExpr mapComp_cost_eleven_mul_le
)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (
  aop avlSearchResTy sampleDrKey96AtomicC
)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableCost (
  avlSearchB192C_queries avlInsertAtPathC_queries samplePbytes32C_queries_zero
  sampleDrKey96AtomicC_cost_eq avlSearchB192C_cost_le avlInsertAtPathC_cost_le
)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (
  Ext accQTy keyIndStateTy shcrStTy stRo scBase scTPk
)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (
  KeyIndCoreFuels keyIndCoreFuels roAvlTy roListAtomicTy shcrKindStTy
  shcrGetRoE shcrSetRoRespC shcrInitMidTy shcrAccMidTy
  roShadowQueryC shcrInitiatePreRoC shcrInitiatePostRoC
  coreAcceptPreRoC shcrAcceptPreRoC shcrAcceptPostRoC
  shcrResumePreRoC shcrResumePostRoC
  shcrInitPrin1KeyLeg shcrInitPrin2KeyLeg shcrCorruptLeg
  shcrGenSpkLeg shcrActiveGenSpkLeg shcrGenOpkLeg
  shcrTestLeg shcrRevDhLeg shcrRevSessLeg shcrRegKeyLeg shcrRevSpkLeg
  shcrChDoneLeg shcrExtractLeg
  atomicRNoneE finPairToNatE finTripleToNatE initPayToNatE accPayToNatE
  dispatchKeyIndQ runAt2 runAt3 runAt4 runAt5 runAt6
  shcrRoListAtomicE shcrLiftLegArmK shcrRoArmK
  shcrInitArmPostK shcrInitArmPreK shcrAccArmPostK
  shcrKindHandlePreC shcrKindHandlePostC
  shcrKindChDoneC shcrKindResumeC shcrKindFinishC
)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.PqAstSpecs (
  comp_cost_eq_astW
)

/-! ## Section 1: Shared Atomic Combinator & Payload Cost Helpers -/

/-- Exact syntactic step cost of `runAt2`. -/
theorem runAt2_cost {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {A B R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B)
    (c : Comp pqAtomicOps I [A, B] R) :
    (runAt2 aE bE c).cost = c.cost + aE.cost + bE.cost + 4 := by
  simp only [runAt2, Comp.cost, exprRename_cost, compRename_cost]
  omega

/-- Exact syntactic step cost of `runAt3`. -/
theorem runAt3_cost {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {A B C R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (cE : Expr pqAtomicOps Γ C)
    (m : Comp pqAtomicOps I [A, B, C] R) :
    (runAt3 aE bE cE m).cost = m.cost + aE.cost + bE.cost + cE.cost + 6 := by
  simp only [runAt3, Comp.cost, exprRename_cost, compRename_cost]
  omega

/-- Exact syntactic step cost of `runAt4`. -/
theorem runAt4_cost {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {A B C D R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B)
    (cE : Expr pqAtomicOps Γ C) (dE : Expr pqAtomicOps Γ D)
    (m : Comp pqAtomicOps I [A, B, C, D] R) :
    (runAt4 aE bE cE dE m).cost = m.cost + aE.cost + bE.cost + cE.cost + dE.cost + 8 := by
  simp only [runAt4, Comp.cost, exprRename_cost, compRename_cost]
  omega

private theorem runAt5_cost {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {A B C D E R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B)
    (cE : Expr pqAtomicOps Γ C) (dE : Expr pqAtomicOps Γ D) (eE : Expr pqAtomicOps Γ E)
    (m : Comp pqAtomicOps I [A, B, C, D, E] R) :
    (runAt5 aE bE cE dE eE m).cost =
      m.cost + aE.cost + bE.cost + cE.cost + dE.cost + eE.cost + 10 := by
  simp only [runAt5, Comp.cost, exprRename_cost, compRename_cost]
  omega

private theorem runAt6_cost {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {A B C D E F R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (cE : Expr pqAtomicOps Γ C)
    (dE : Expr pqAtomicOps Γ D) (eE : Expr pqAtomicOps Γ E) (fE : Expr pqAtomicOps Γ F)
    (m : Comp pqAtomicOps I [A, B, C, D, E, F] R) :
    (runAt6 aE bE cE dE eE fE m).cost =
      m.cost + aE.cost + bE.cost + cE.cost + dE.cost + eE.cost + fE.cost + 12 := by
  simp only [runAt6, Comp.cost, exprRename_cost, compRename_cost]
  omega

/-- Uniform `≤ 40` cost bounds for all eight `KeyInd` atomic query-payload conversion expressions. -/
theorem keyIndPayExprs_cost_le (S : Setup) {A : Ty pqAtomicSig} (N_s N_o : ℕ) :
    (aop (.finVal S.N_id)
      (.v0 : Expr pqAtomicOps [.base (.fin S.N_id), A, (pqKeyIndCodec S).Q] _)).cost ≤ 40 ∧
    (finPairToNatE S.N_id S.N_recv
      (.v0 : Expr pqAtomicOps [.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)),
        A, (pqKeyIndCodec S).Q] _)).cost ≤ 40 ∧
    (finTripleToNatE S.N_id S.N_recv S.N_opk
      (.v0 : Expr pqAtomicOps [.prod (.base (.fin S.N_id))
        (.prod (.base (.fin S.N_recv)) (.base (.fin S.N_opk))),
        A, (pqKeyIndCodec S).Q] _)).cost ≤ 40 ∧
    (finSidToNatExpr S
      (.v0 : Expr pqAtomicOps [_root_.ReductionDsl.sidT S, A, (pqKeyIndCodec S).Q] _)).cost ≤ 40 ∧
    (initPayToNatE N_s S
      (.v0 : Expr pqAtomicOps [.prod (.base (.fin S.N_id)) (.prod (.base (.fin N_s))
        (_root_.ReductionDsl.bundleT (ℓ := 0) (Pt := Empty))),
        A, (pqKeyIndCodec S).Q] _)).cost ≤ 40 ∧
    (accPayToNatE N_o S
      (.v0 : Expr pqAtomicOps [.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv))
        (.prod (.base (.fin N_o)) (_root_.ReductionDsl.hdrT (ℓ := 0) (Pt := Empty)))),
        A, (pqKeyIndCodec S).Q] _)).cost ≤ 40 ∧
    (.unit : Expr pqAtomicOps [.unit, A, (pqKeyIndCodec S).Q] .unit).cost ≤ 40 ∧
    (.v0 : Expr pqAtomicOps [PB 32, A, (pqKeyIndCodec S).Q] (PB 32)).cost ≤ 40 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [finPairToNatE, finTripleToNatE, finSidToNatExpr, initPayToNatE, accPayToNatE,
      aop, Expr.cost, Expr.v0, pqAtomicOps, _root_.ReductionDsl.atomicPureOps,
      _root_.ReductionDsl.AtomicPureOp.cost]
    omega

/-! ## Section 2: `roShadowQueryC` and Legacy `pqxdhOps` Sub-Computations -/

theorem roShadowQueryC_queries_zero {ι : Type} {T : OracleSpec ι}
    {I₁ : _root_.ReductionDsl.Iface pqSig T}
    {A : _root_.Computational.Proofs.SignalPqxdh.AtomicLift.AtomicIface T}
    (tl : TagLift I₁ A) (w : A.toIface.Tag → ℕ)
    (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (roListE : Expr pqAtomicOps Γ roListAtomicTy)
    (tblE : Expr pqAtomicOps Γ roAvlTy)
    (secE : Expr pqAtomicOps Γ (PB 192)) :
    (roShadowQueryC tl cap roListE tblE secE).queries w (fun _ => 0) = 0 := by
  simp [roShadowQueryC, sampleDrKey96AtomicC,
    samplePbytes32C_queries_zero (I := A.toIface) rfl w (fun _ => 0) (fun _ => rfl),
    avlSearchB192C_queries, avlInsertAtPathC_queries, Comp.queries]

theorem roShadowQueryC_cost_le {ι : Type} {T : OracleSpec ι}
    {I₁ : _root_.ReductionDsl.Iface pqSig T}
    {A : _root_.Computational.Proofs.SignalPqxdh.AtomicLift.AtomicIface T}
    (tl : TagLift I₁ A) (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (roListE : Expr pqAtomicOps Γ roListAtomicTy)
    (tblE : Expr pqAtomicOps Γ roAvlTy)
    (secE : Expr pqAtomicOps Γ (PB 192)) :
    (roShadowQueryC tl cap roListE tblE secE).cost ≤
      4420 * bits cap + 1290 + roListE.cost + tblE.cost + 2 * secE.cost := by
  let Δ1 := .prod roListAtomicTy (.prod roAvlTy (.prod (PB 192) (B 192))) :: Γ
  let Δ2 := avlSearchResTy (drKeyT (ℓ := 0) (Pt := Empty)) :: Δ1
  have hSmpCost := sampleDrKey96AtomicC_cost_eq (I := A.toIface) rfl (Γ := Δ2)
  have hSrch := avlSearchB192C_cost_le (I := A.toIface) cap (Γ := Δ1)
    (V := drKeyT (ℓ := 0) (Pt := Empty)) (.fst (.snd .v0)) (.snd (.snd (.snd .v0)))
  have hIns := avlInsertAtPathC_cost_le (I := A.toIface) cap
    (Γ := drKeyT (ℓ := 0) (Pt := Empty) :: Δ2)
    (.fst (.snd .v2)) (.snd .v1) (.snd (.snd (.snd .v2))) .v0
  simp only [roShadowQueryC, aop, Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
    pqAtomicOps, _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.cost,
    PNat.val_ofNat] at hSrch hIns ⊢
  omega

theorem shcrInitiatePreRoC_cost_le (S : Setup) (K : ℕ) (opk : Bool) :
    (shcrInitiatePreRoC S K opk).cost ≤ 8600 + 860 * min K S.N_dh + 260 * K := by
  rw [comp_cost_eq_astW]
  auto_ast

theorem shcrInitiatePostRoC_cost_le (S : Setup) (K : ℕ) :
    (shcrInitiatePostRoC S K).cost ≤
      5600 + 1050 * min K S.N_dh + 7362 * min K S.N_sess_tot + 3200 * K := by
  rw [comp_cost_eq_astW]
  auto_ast

theorem coreAcceptPreRoC_cost_le (S : Setup) (K : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (st : Var Γ₁ keyIndStateTy)
    (x : Var Γ₂ accQTy) :
    (coreAcceptPreRoC (Δ := Δ) S K opk st x).cost ≤ 13500 + 206 * min K S.N_dh + 400 * K := by
  rw [comp_cost_eq_astW]
  auto_ast

theorem shcrAcceptPreRoC_cost_le (S : Setup) (K : ℕ) (opk : Bool) :
    (shcrAcceptPreRoC S K opk).cost ≤ 13600 + 206 * min K S.N_dh + 400 * K := by
  rw [comp_cost_eq_astW]
  auto_ast

theorem shcrAcceptPostRoC_cost_le (S : Setup) (K : ℕ) (opk : Bool) :
    (shcrAcceptPostRoC S K opk).cost ≤ 5800 + 7774 * min K S.N_dh + 50 * K := by
  rw [comp_cost_eq_astW]
  auto_ast

theorem shcrResumePreRoC_cost_le :
    shcrResumePreRoC.cost ≤ 2200 := by
  rw [comp_cost_eq_astW]
  auto_ast

theorem shcrResumePostRoC_cost_le (S : Setup) (K : ℕ) :
    (shcrResumePostRoC S K).cost ≤
      5800 + 1050 * min K S.N_dh + 7362 * min K S.N_sess_tot + 3200 * K := by
  rw [comp_cost_eq_astW]
  auto_ast

theorem shcrActiveGenSpkLeg_cost_le (S : Setup) (K : ℕ) :
    (shcrActiveGenSpkLeg S K).cost ≤ 8900 + 50 * K := by
  rw [comp_cost_eq_astW]
  auto_ast

/-! ## Section 3: 14-Way Query-Dispatch `costAt` Bounds -/

theorem dispatchKeyIndQ_ro_costAt_le {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (S : Setup) {A R : Ty pqAtomicSig}
    (st : A.denote) (sec : List UInt8)
    (onInitPrin  : Comp pqAtomicOps I (.base (.fin S.N_id) :: [A, (pqKeyIndCodec S).Q]) R)
    (onCorrupt   : Comp pqAtomicOps I (.base (.fin S.N_id) :: [A, (pqKeyIndCodec S).Q]) R)
    (onGenSpk    : Comp pqAtomicOps I
      (.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)) :: [A, (pqKeyIndCodec S).Q]) R)
    (onGenOpk    : Comp pqAtomicOps I
      (.prod (.base (.fin S.N_id))
        (.prod (.base (.fin S.N_recv)) (.base (.fin S.N_opk))) :: [A, (pqKeyIndCodec S).Q]) R)
    (onInitOpk   : Comp pqAtomicOps I
      (.prod (.base (.fin S.N_id))
        (.prod (.base (.fin S.N_send_opk)) (_root_.ReductionDsl.bundleT (ℓ := 0) (Pt := Empty))) ::
          [A, (pqKeyIndCodec S).Q]) R)
    (onInitNoOpk : Comp pqAtomicOps I
      (.prod (.base (.fin S.N_id))
        (.prod (.base (.fin S.N_send_no_opk)) (_root_.ReductionDsl.bundleT (ℓ := 0) (Pt := Empty))) ::
          [A, (pqKeyIndCodec S).Q]) R)
    (onAccOpk    : Comp pqAtomicOps I
      (.prod (.base (.fin S.N_id))
        (.prod (.base (.fin S.N_recv))
          (.prod (.base (.fin S.N_opk)) (_root_.ReductionDsl.hdrT (ℓ := 0) (Pt := Empty)))) ::
          [A, (pqKeyIndCodec S).Q]) R)
    (onAccNoOpk  : Comp pqAtomicOps I
      (.prod (.base (.fin S.N_id))
        (.prod (.base (.fin S.N_recv))
          (.prod (.base (.fin S.N_no_opk)) (_root_.ReductionDsl.hdrT (ℓ := 0) (Pt := Empty)))) ::
          [A, (pqKeyIndCodec S).Q]) R)
    (onTest      : Comp pqAtomicOps I (_root_.ReductionDsl.sidT (ℓ := 0) (Pt := Empty) S ::
      [A, (pqKeyIndCodec S).Q]) R)
    (onRo        : Comp pqAtomicOps I (PB 192 :: [A, (pqKeyIndCodec S).Q]) R)
    (onRevDh     : Comp pqAtomicOps I (.unit :: [A, (pqKeyIndCodec S).Q]) R)
    (onRevSess   : Comp pqAtomicOps I (_root_.ReductionDsl.sidT (ℓ := 0) (Pt := Empty) S ::
      [A, (pqKeyIndCodec S).Q]) R)
    (onRegKey    : Comp pqAtomicOps I (PB 32 :: [A, (pqKeyIndCodec S).Q]) R)
    (onRevSpk    : Comp pqAtomicOps I
      (.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)) :: [A, (pqKeyIndCodec S).Q]) R) :
    (dispatchKeyIndQ S .v1 onInitPrin onCorrupt onGenSpk onGenOpk onInitOpk onInitNoOpk
      onAccOpk onAccNoOpk onTest onRo onRevDh onRevSess onRegKey onRevSpk).costAt
        (.cons st (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil)) ≤
      onRo.cost + 20 := by
  have hDisp : DispatchesTo
      (dispatchKeyIndQ S .v1 onInitPrin onCorrupt onGenSpk onGenOpk onInitOpk onInitNoOpk
        onAccOpk onAccNoOpk onTest onRo onRevDh onRevSess onRegKey onRevSpk)
      (.cons st (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil))
      20 _ _ :=
    DispatchesTo.caseSum_inr rfl <|
    DispatchesTo.caseSum_inr rfl <|
    DispatchesTo.caseSum_inr rfl <|
    DispatchesTo.caseSum_inr rfl <|
    DispatchesTo.caseSum_inr rfl <|
    DispatchesTo.caseSum_inr rfl <|
    DispatchesTo.caseSum_inr rfl <|
    DispatchesTo.caseSum_inr rfl <|
    DispatchesTo.caseSum_inr rfl <|
    DispatchesTo.caseSum_inl rfl (DispatchesTo.refl _ _)
  have hLe := costAt_le_arm_cost_of_dispatchesTo hDisp (Nat.le_refl 20)
  simpa only [compRename_cost] using hLe

theorem dispatchKeyIndQ_online_costAt_le {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (S : Setup) {A R : Ty pqAtomicSig} (B : ℕ)
    (st : A.denote) (q : KeyIndQuery S)
    (hq : keyIndQueryKind q = ⟨0, by decide⟩)
    (onInitPrin  : Comp pqAtomicOps I (.base (.fin S.N_id) :: [A, (pqKeyIndCodec S).Q]) R)
    (onCorrupt   : Comp pqAtomicOps I (.base (.fin S.N_id) :: [A, (pqKeyIndCodec S).Q]) R)
    (onGenSpk    : Comp pqAtomicOps I
      (.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)) :: [A, (pqKeyIndCodec S).Q]) R)
    (onGenOpk    : Comp pqAtomicOps I
      (.prod (.base (.fin S.N_id))
        (.prod (.base (.fin S.N_recv)) (.base (.fin S.N_opk))) :: [A, (pqKeyIndCodec S).Q]) R)
    (onInitOpk   : Comp pqAtomicOps I
      (.prod (.base (.fin S.N_id))
        (.prod (.base (.fin S.N_send_opk)) (_root_.ReductionDsl.bundleT (ℓ := 0) (Pt := Empty))) ::
          [A, (pqKeyIndCodec S).Q]) R)
    (onInitNoOpk : Comp pqAtomicOps I
      (.prod (.base (.fin S.N_id))
        (.prod (.base (.fin S.N_send_no_opk)) (_root_.ReductionDsl.bundleT (ℓ := 0) (Pt := Empty))) ::
          [A, (pqKeyIndCodec S).Q]) R)
    (onAccOpk    : Comp pqAtomicOps I
      (.prod (.base (.fin S.N_id))
        (.prod (.base (.fin S.N_recv))
          (.prod (.base (.fin S.N_opk)) (_root_.ReductionDsl.hdrT (ℓ := 0) (Pt := Empty)))) ::
          [A, (pqKeyIndCodec S).Q]) R)
    (onAccNoOpk  : Comp pqAtomicOps I
      (.prod (.base (.fin S.N_id))
        (.prod (.base (.fin S.N_recv))
          (.prod (.base (.fin S.N_no_opk)) (_root_.ReductionDsl.hdrT (ℓ := 0) (Pt := Empty)))) ::
          [A, (pqKeyIndCodec S).Q]) R)
    (onTest      : Comp pqAtomicOps I (_root_.ReductionDsl.sidT (ℓ := 0) (Pt := Empty) S ::
      [A, (pqKeyIndCodec S).Q]) R)
    (onRo        : Comp pqAtomicOps I (PB 192 :: [A, (pqKeyIndCodec S).Q]) R)
    (onRevDh     : Comp pqAtomicOps I (.unit :: [A, (pqKeyIndCodec S).Q]) R)
    (onRevSess   : Comp pqAtomicOps I (_root_.ReductionDsl.sidT (ℓ := 0) (Pt := Empty) S ::
      [A, (pqKeyIndCodec S).Q]) R)
    (onRegKey    : Comp pqAtomicOps I (PB 32 :: [A, (pqKeyIndCodec S).Q]) R)
    (onRevSpk    : Comp pqAtomicOps I
      (.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)) :: [A, (pqKeyIndCodec S).Q]) R)
    (h1  : onInitPrin.cost ≤ B)
    (h2  : onCorrupt.cost ≤ B)
    (h3  : onGenSpk.cost ≤ B)
    (h4  : onGenOpk.cost ≤ B)
    (h5  : onInitOpk.cost ≤ B)
    (h6  : onInitNoOpk.cost ≤ B)
    (h7  : onAccOpk.cost ≤ B)
    (h8  : onAccNoOpk.cost ≤ B)
    (h9  : onTest.cost ≤ B)
    (h11 : onRevDh.cost ≤ B)
    (h12 : onRevSess.cost ≤ B)
    (h13 : onRegKey.cost ≤ B)
    (h14 : onRevSpk.cost ≤ B) :
    (dispatchKeyIndQ S .v1 onInitPrin onCorrupt onGenSpk onGenOpk onInitOpk onInitNoOpk
      onAccOpk onAccNoOpk onTest onRo onRevDh onRevSess onRegKey onRevSpk).costAt
        (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil)) ≤
      B + 26 := by
  let prog := dispatchKeyIndQ S .v1 onInitPrin onCorrupt onGenSpk onGenOpk onInitOpk onInitNoOpk
    onAccOpk onAccNoOpk onTest onRo onRevDh onRevSess onRegKey onRevSpk
  have hStep : ∀ {Δ} {arm : Comp pqAtomicOps I Δ R} {ρ' : Env Δ} {d : ℕ}
      (hD : DispatchesTo prog (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil)) d arm ρ'),
      d ≤ 26 → arm.cost ≤ B → prog.costAt (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil)) ≤ B + 26 :=
    fun hD hd ha => Nat.le_trans (costAt_le_arm_cost_of_dispatchesTo hD hd) (Nat.add_le_add_right ha 26)
  change prog.costAt _ ≤ _
  cases q with
  | roQuery _ => simp [keyIndQueryKind] at hq
  | _ =>
    apply hStep
    · dsimp only [prog, dispatchKeyIndQ]
      repeat (first
        | exact DispatchesTo.caseSum_inl rfl (DispatchesTo.refl _ _)
        | apply DispatchesTo.caseSum_inr rfl)
      try exact DispatchesTo.refl _ _
    · simp only [Expr.costAt, Expr.v0, Expr.v1]
      omega
    · try simp only [compRename_cost]
      assumption

/-! ## Section 4: `KemShCr` Atomic Arms, Handlers, and Stages -/

private theorem wrapInl_cost {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {A B : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ A) :
    (Comp.bind c (.ret (.inl .v0 : Expr pqAtomicOps (A :: Γ) (.sum A B)))).cost = c.cost + 4 := by
  simp only [Comp.cost, Expr.cost, Expr.v0]

private theorem wrapInl_cost_le {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {A B : Ty pqAtomicSig} {k M : ℕ}
    {c : Comp pqAtomicOps I Γ A} (hc : c.cost ≤ k) (hM : k + 4 ≤ M) :
    (Comp.bind c (.ret (.inl .v0 : Expr pqAtomicOps (A :: Γ) (.sum A B)))).cost ≤ M := by
  simp only [wrapInl_cost]
  omega

private theorem shcrRoShadow_cost_le (capRo : ℕ) {Γ : List (Ty pqAtomicSig)}
    (stE : Expr pqAtomicOps Γ shcrKindStTy) (secE : Expr pqAtomicOps Γ (PB 192)) :
    (roShadowQueryC tlPrimKeyInd capRo (shcrRoListAtomicE (.fst stE)) (.snd stE) secE).cost ≤
      4420 * bits capRo + 1312 + 2 * stE.cost + 2 * secE.cost := by
  have hRo := roShadowQueryC_cost_le tlPrimKeyInd capRo
    (shcrRoListAtomicE (.fst stE)) (.snd stE) secE
  have hList : (shcrRoListAtomicE (.fst stE)).cost ≤ stE.cost + 21 := by
    simp only [shcrRoListAtomicE, shcrGetRoE, stRo, scBase, exprRename_cost, mapExpr, Expr.cost]
    omega
  simp only [Expr.cost] at hRo ⊢
  omega

private theorem shcrLiftLegArmK_cost_le_of (S : Setup) (K_on : ℕ)
    {A : Ty pqAtomicSig} {P : Ty pqSig}
    (payE : Expr pqAtomicOps [A, shcrKindStTy, (pqKeyIndCodec S).Q] (embedTy P))
    (leg : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface [shcrStTy, P]
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.SCS)
    (hPay : payE.cost ≤ 40)
    (hLeg : leg.cost ≤ 8900 + 350 * K_on) :
    (shcrLiftLegArmK S payE leg).cost ≤ 19000 + 750 * K_on := by
  have hMap := mapComp_cost_eleven_mul_le tlPrimKeyInd leg
  simp only [shcrLiftLegArmK, runAt2_cost, Comp.cost, Expr.cost,
    Expr.v0, Expr.v1, Expr.v2]
  omega

private theorem shcrInitArmPostK_cost_le (S : Setup) (K_on capRo N_s : ℕ) (opk : Bool) :
    (shcrInitArmPostK S K_on capRo N_s opk).cost ≤
      29800 + 4000 * min K_on S.N_dh + 15400 * min K_on S.N_sess_tot + 7250 * K_on +
        (4420 * bits capRo + 1400) := by
  have hPre := shcrInitiatePreRoC_cost_le S K_on opk
  have hPreMap := mapComp_cost_eleven_mul_le tlPrimKeyInd (shcrInitiatePreRoC S K_on opk)
  have hPost := shcrInitiatePostRoC_cost_le S K_on
  have hPostMap := mapComp_cost_eleven_mul_le tlPrimKeyInd (shcrInitiatePostRoC S K_on)
  have hRo := shcrRoShadow_cost_le capRo (Γ := embedTy shcrInitMidTy ::
    embedTy (.sum _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.SCS shcrInitMidTy) ::
    .prod (.base (.fin S.N_id))
      (.prod (.base (.fin N_s)) (_root_.ReductionDsl.bundleT (ℓ := 0) (Pt := Empty))) ::
    shcrKindStTy :: (pqKeyIndCodec S).Q :: []) .v3 (.fst .v0)
  simp only [shcrInitArmPostK, initPayToNatE, aop, runAt2_cost, runAt4_cost,
    Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v3, Expr.v4,
    pqAtomicOps, _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.cost] at hRo ⊢
  omega

private theorem shcrInitArmPreK_cost_le (S : Setup) (K_on capRo N_s : ℕ) (opk : Bool) :
    (shcrInitArmPreK S K_on capRo N_s opk).cost ≤
      37900 + 5750 * min K_on S.N_dh + 15400 * min K_on S.N_sess_tot + 7800 * K_on +
        (4420 * bits capRo + 1400) := by
  let tp := _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.tryPauseC S K_on opk
    (Γ₁ := [shcrStTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy])
    (Γ₂ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy])
    (Δ := [shcrStTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy]) .zero .zero
  have hTp : tp.cost ≤ 3844 + min K_on S.N_dh * 824 + K_on * 257 := by
    dsimp only [tp]
    rw [comp_cost_eq_astW]
    auto_ast
  have hTpMap := mapComp_cost_eleven_mul_le tlPrimKeyInd tp
  have hPost := shcrInitArmPostK_cost_le S K_on capRo N_s opk
  dsimp only [tp] at hTp hTpMap
  simp only [shcrInitArmPreK, initPayToNatE, aop, runAt2_cost, compRename_cost,
    Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v3,
    pqAtomicOps, _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.cost]
  omega

private theorem shcrAccArmPostK_cost_le (S : Setup) (K_on capRo N_o : ℕ) (opk : Bool) :
    (shcrAccArmPostK S K_on capRo N_o opk).cost ≤
      40700 + 16700 * min K_on S.N_dh + 960 * K_on + (4420 * bits capRo + 1400) := by
  have hPre := shcrAcceptPreRoC_cost_le S K_on opk
  have hPreMap := mapComp_cost_eleven_mul_le tlPrimKeyInd (shcrAcceptPreRoC S K_on opk)
  have hPost := shcrAcceptPostRoC_cost_le S K_on opk
  have hPostMap := mapComp_cost_eleven_mul_le tlPrimKeyInd (shcrAcceptPostRoC S K_on opk)
  have hRo := shcrRoShadow_cost_le capRo (Γ := embedTy shcrAccMidTy :: embedTy (.opt shcrAccMidTy) ::
    .prod (.base (.fin S.N_id))
      (.prod (.base (.fin S.N_recv))
        (.prod (.base (.fin N_o)) (_root_.ReductionDsl.hdrT (ℓ := 0) (Pt := Empty)))) ::
    shcrKindStTy :: (pqKeyIndCodec S).Q :: []) .v3 (.fst .v0)
  simp only [shcrAccArmPostK, accPayToNatE, atomicRNoneE, aop, runAt2_cost, runAt5_cost,
    Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
    pqAtomicOps, _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.cost] at hRo ⊢
  omega

theorem shcrRoArmK_cost_le (S : Setup) (capRo : ℕ) :
    (shcrRoArmK S capRo).cost ≤ 4420 * bits capRo + 1760 := by
  have hRo := shcrRoShadow_cost_le capRo
    (Γ := [PB 192, shcrKindStTy, (pqKeyIndCodec S).Q]) .v1 .v0
  have hSet : shcrSetRoRespC.cost ≤ 200 := by decide
  have hSetMap := mapComp_cost_eleven_mul_le tlPrimKeyInd shcrSetRoRespC
  simp only [shcrRoArmK, runAt3_cost, Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2] at hRo ⊢
  omega

/-- Pointwise `costAt` bound for `shcrKindHandlePreC` on offline `.roQuery` inputs. -/
theorem shcrKindHandlePreC_costAt_ro_le
    (oneKey : Bool) (S : Setup) (K_on capRo : ℕ)
    (st : shcrKindStTy.denote) (sec : List UInt8) :
    (shcrKindHandlePreC oneKey S K_on capRo).costAt
        (.cons st (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil)) +
      (pqKeyIndCodec S).codecCost ≤
      4420 * bits capRo + 1850 := by
  dsimp only [shcrKindHandlePreC]
  have hRo := shcrRoArmK_cost_le S capRo
  have hCodec : (pqKeyIndCodec S).codecCost = 64 := rfl
  refine Nat.le_trans (Nat.add_le_add_right (dispatchKeyIndQ_ro_costAt_le S st sec ..) _) ?_
  simp only [wrapInl_cost]
  omega

/-- Pointwise `costAt` bound for `shcrKindHandlePostC` on offline `.roQuery` inputs. -/
theorem shcrKindHandlePostC_costAt_ro_le
    (oneKey : Bool) (S : Setup) (K_on capRo : ℕ)
    (st : shcrKindStTy.denote) (sec : List UInt8) :
    (shcrKindHandlePostC oneKey S K_on capRo).costAt
        (.cons st (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil)) +
      (pqKeyIndCodec S).codecCost ≤
      4420 * bits capRo + 1850 := by
  dsimp only [shcrKindHandlePostC]
  have hRo := shcrRoArmK_cost_le S capRo
  have hCodec : (pqKeyIndCodec S).codecCost = 64 := rfl
  refine Nat.le_trans (Nat.add_le_add_right (dispatchKeyIndQ_ro_costAt_le S st sec ..) _) ?_
  omega

/-- Per-step `costAt` budget for online (`kind 0`) arms at clamped fuels `f`. -/
@[expose] def shcrOnlineArmBudget (f : KeyIndCoreFuels) : ℕ :=
  42000 + 8000 * f.M_on + 16700 * f.M_dh + 15400 * f.M_sess + (4420 * bits f.roCap + 1850)

private theorem shcrNonSessionArms_cost_le (oneKey : Bool) (S : Setup) (K : ℕ) :
    (shcrLiftLegArmK S (P := .nat) (aop (.finVal S.N_id) .v0)
      (if oneKey then shcrInitPrin1KeyLeg K else shcrInitPrin2KeyLeg K)).cost ≤ 19000 + 750 * K ∧
    (shcrLiftLegArmK S (P := .nat) (aop (.finVal S.N_id) .v0) (shcrCorruptLeg K)).cost ≤ 19000 + 750 * K ∧
    (shcrLiftLegArmK S (P := .prod .nat .nat) (finPairToNatE S.N_id S.N_recv .v0)
      (if oneKey then shcrActiveGenSpkLeg S K else shcrGenSpkLeg S K)).cost ≤ 19000 + 750 * K ∧
    (shcrLiftLegArmK S (P := .prod .nat (.prod .nat .nat))
      (finTripleToNatE S.N_id S.N_recv S.N_opk .v0) (shcrGenOpkLeg K)).cost ≤ 19000 + 750 * K ∧
    (shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.sidT)
      (finSidToNatExpr S .v0) (shcrTestLeg K)).cost ≤ 19000 + 750 * K ∧
    (shcrLiftLegArmK S (A := .unit) (P := .unit) .unit (shcrRevDhLeg K)).cost ≤ 19000 + 750 * K ∧
    (shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.sidT)
      (finSidToNatExpr S .v0) (shcrRevSessLeg K)).cost ≤ 19000 + 750 * K ∧
    (shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.B 32) .v0 shcrRegKeyLeg).cost ≤ 19000 + 750 * K ∧
    (shcrLiftLegArmK S (P := .prod .nat .nat)
      (finPairToNatE S.N_id S.N_recv .v0) (shcrRevSpkLeg K)).cost ≤ 19000 + 750 * K := by
  rcases keyIndPayExprs_cost_le S (A := shcrKindStTy) 0 0 with ⟨hP1, hP2, hP3, hPSid, _, _, hPU, hPV⟩
  refine ⟨
    shcrLiftLegArmK_cost_le_of S K _ _ hP1 ?_,
    shcrLiftLegArmK_cost_le_of S K _ _ hP1 ?_,
    shcrLiftLegArmK_cost_le_of S K _ _ hP2 ?_,
    shcrLiftLegArmK_cost_le_of S K _ _ hP3 ?_,
    shcrLiftLegArmK_cost_le_of S K _ _ hPSid ?_,
    shcrLiftLegArmK_cost_le_of S K _ _ hPU ?_,
    shcrLiftLegArmK_cost_le_of S K _ _ hPSid ?_,
    shcrLiftLegArmK_cost_le_of S K _ _ hPV ?_,
    shcrLiftLegArmK_cost_le_of S K _ _ hP2 ?_⟩
  all_goals
    rw [comp_cost_eq_astW]
    auto_ast

private theorem shcrOnlineBudget_arms (f : KeyIndCoreFuels) :
    19000 + 750 * f.M_on + 4 ≤ shcrOnlineArmBudget f - 90 ∧
    19000 + 750 * f.M_on ≤ shcrOnlineArmBudget f - 90 ∧
    37900 + 5750 * f.M_dh + 15400 * f.M_sess + 7800 * f.M_on +
      (4420 * bits f.roCap + 1400) ≤ shcrOnlineArmBudget f - 90 ∧
    29800 + 4000 * f.M_dh + 15400 * f.M_sess + 7250 * f.M_on +
      (4420 * bits f.roCap + 1400) ≤ shcrOnlineArmBudget f - 90 ∧
    40700 + 16700 * f.M_dh + 960 * f.M_on +
      (4420 * bits f.roCap + 1400) + 4 ≤ shcrOnlineArmBudget f - 90 ∧
    40700 + 16700 * f.M_dh + 960 * f.M_on +
      (4420 * bits f.roCap + 1400) ≤ shcrOnlineArmBudget f - 90 ∧
    (shcrOnlineArmBudget f - 90) + 26 + 64 ≤ shcrOnlineArmBudget f := by
  dsimp only [shcrOnlineArmBudget]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Pointwise `costAt` bound for `shcrKindHandlePreC` on online (`kind 0`) queries. -/
theorem shcrKindHandlePreC_costAt_online_le
    (oneKey : Bool) (S : Setup) (b : QueryBudget)
    (st : shcrKindStTy.denote) (q : KeyIndQuery S)
    (hq : keyIndQueryKind q = ⟨0, by decide⟩) :
    let f := keyIndCoreFuels S b
    (shcrKindHandlePreC oneKey S f.M_on f.roCap).costAt
        (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil)) +
      (pqKeyIndCodec S).codecCost ≤
      shcrOnlineArmBudget f := by
  intro f
  have hMdh : min f.M_on S.N_dh = f.M_dh := rfl
  have hMsess : min f.M_on S.N_sess_tot = f.M_sess := rfl
  rcases shcrOnlineBudget_arms f with ⟨hBNon, _, hBInit, _, hBAcc, _, hBFin⟩
  rcases shcrNonSessionArms_cost_le oneKey S f.M_on with ⟨h1, h2, h3, h4, h9, h11, h12, h13, h14⟩
  have h5 := shcrInitArmPreK_cost_le S f.M_on f.roCap S.N_send_opk true
  have h6 := shcrInitArmPreK_cost_le S f.M_on f.roCap S.N_send_no_opk false
  have h7 := shcrAccArmPostK_cost_le S f.M_on f.roCap S.N_opk true
  have h8 := shcrAccArmPostK_cost_le S f.M_on f.roCap S.N_no_opk false
  rw [hMdh, hMsess] at h5 h6
  rw [hMdh] at h7 h8
  dsimp only [shcrKindHandlePreC]
  exact Nat.le_trans (Nat.add_le_add_right
    (dispatchKeyIndQ_online_costAt_le S (shcrOnlineArmBudget f - 90) st q hq
      _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (wrapInl_cost_le h1 hBNon) (wrapInl_cost_le h2 hBNon)
      (wrapInl_cost_le h3 hBNon) (wrapInl_cost_le h4 hBNon)
      (h5.trans hBInit) (h6.trans hBInit)
      (wrapInl_cost_le h7 hBAcc) (wrapInl_cost_le h8 hBAcc)
      (wrapInl_cost_le h9 hBNon) (wrapInl_cost_le h11 hBNon)
      (wrapInl_cost_le h12 hBNon) (wrapInl_cost_le h13 hBNon)
      (wrapInl_cost_le h14 hBNon)) _) hBFin

/-- Pointwise `costAt` bound for `shcrKindHandlePostC` on online (`kind 0`) queries. -/
theorem shcrKindHandlePostC_costAt_online_le
    (oneKey : Bool) (S : Setup) (b : QueryBudget)
    (st : shcrKindStTy.denote) (q : KeyIndQuery S)
    (hq : keyIndQueryKind q = ⟨0, by decide⟩) :
    let f := keyIndCoreFuels S b
    (shcrKindHandlePostC oneKey S f.M_on f.roCap).costAt
        (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil)) +
      (pqKeyIndCodec S).codecCost ≤
      shcrOnlineArmBudget f := by
  intro f
  have hMdh : min f.M_on S.N_dh = f.M_dh := rfl
  have hMsess : min f.M_on S.N_sess_tot = f.M_sess := rfl
  rcases shcrOnlineBudget_arms f with ⟨_, hBNon, _, hBInit, _, hBAcc, hBFin⟩
  rcases shcrNonSessionArms_cost_le oneKey S f.M_on with ⟨h1, h2, h3, h4, h9, h11, h12, h13, h14⟩
  have h5 := shcrInitArmPostK_cost_le S f.M_on f.roCap S.N_send_opk true
  have h6 := shcrInitArmPostK_cost_le S f.M_on f.roCap S.N_send_no_opk false
  have h7 := shcrAccArmPostK_cost_le S f.M_on f.roCap S.N_opk true
  have h8 := shcrAccArmPostK_cost_le S f.M_on f.roCap S.N_no_opk false
  rw [hMdh, hMsess] at h5 h6
  rw [hMdh] at h7 h8
  dsimp only [shcrKindHandlePostC]
  exact Nat.le_trans (Nat.add_le_add_right
    (dispatchKeyIndQ_online_costAt_le S (shcrOnlineArmBudget f - 90) st q hq
      _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (h1.trans hBNon) (h2.trans hBNon) (h3.trans hBNon) (h4.trans hBNon)
      (h5.trans hBInit) (h6.trans hBInit) (h7.trans hBAcc) (h8.trans hBAcc)
      (h9.trans hBNon) (h11.trans hBNon) (h12.trans hBNon)
      (h13.trans hBNon) (h14.trans hBNon)) _) hBFin

theorem shcrKindResumeC_cost_le_of (S : Setup) (K_on capRo : ℕ) :
    (shcrKindResumeC S K_on capRo).cost ≤
      17000 + 2200 * min K_on S.N_dh + 15400 * min K_on S.N_sess_tot + 6700 * K_on +
        (4420 * bits capRo + 1400) := by
  have hPre := shcrResumePreRoC_cost_le
  have hPreMap := mapComp_cost_eleven_mul_le tlPrimKeyInd shcrResumePreRoC
  have hPost := shcrResumePostRoC_cost_le S K_on
  have hPostMap := mapComp_cost_eleven_mul_le tlPrimKeyInd (shcrResumePostRoC S K_on)
  have hRo := shcrRoShadow_cost_le capRo
    (Γ := [embedTy (.prod (_root_.SignalPqxdh.LegacyCosted.B 192)
        (.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32))),
      shcrKindStTy,
      embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy,
      .prod (PB 32) (PB 1568)]) .v1 (.fst .v0)
  simp only [shcrKindResumeC, runAt3_cost, runAt6_cost,
    Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4] at hRo ⊢
  omega

theorem shcrKindResumeC_cost_le (S : Setup) (b : QueryBudget) :
    let f := keyIndCoreFuels S b
    (shcrKindResumeC S f.M_on f.roCap).cost ≤ shcrOnlineArmBudget f := by
  intro f
  have hMdh : min f.M_on S.N_dh = f.M_dh := rfl
  have hMsess : min f.M_on S.N_sess_tot = f.M_sess := rfl
  refine Nat.le_trans (shcrKindResumeC_cost_le_of S f.M_on f.roCap) ?_
  rw [hMdh, hMsess]
  clear_value f
  clear hMdh hMsess
  simp only [shcrOnlineArmBudget]
  omega

theorem shcrKindChDoneC_cost_le :
    shcrKindChDoneC.cost ≤ 50 := by
  have hLeg : shcrChDoneLeg.cost ≤ 15 := by
    simp only [shcrChDoneLeg, scTPk, Comp.cost, Expr.cost]
    omega
  have hMap := mapComp_cost_eleven_mul_le tlPrimKeyInd shcrChDoneLeg
  simp only [shcrKindChDoneC, runAt2_cost, Expr.cost, Expr.v0, Expr.v1]
  omega

theorem shcrKindFinishC_cost_le (K_on : ℕ) :
    (shcrKindFinishC K_on).cost ≤ 100 + 23400 * K_on := by
  have hLeg : (shcrExtractLeg K_on).cost ≤ 20 + K_on * 11168 := by
    rw [comp_cost_eq_astW]
    auto_ast
  have hMap := mapComp_cost_eleven_mul_le tlPrimKeyInd (shcrExtractLeg K_on)
  simp only [shcrKindFinishC, runAt3_cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2]
  omega

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKCost
