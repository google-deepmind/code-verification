/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHCostOn
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.PqAstSpecs
import Computational.Proofs.WordRAM.Compile.Auto.AstMetric
meta import Computational.Proofs.WordRAM.Compile.Auto.AstTactic

/-!
# `totalCost ≤ stepCostBudget` for the Hoisted `a1g2KindProgH` / `a1s2KindProgH` (E8 lane A2)

`a1g2KindProgH` / `a1s2KindProgH` share `init` and `finish` with `a1g2KindProg` / `a1s2KindProg`
and differ only in the hoisted `genSPK`, `send`, and `roRootQuery` arms. Reuses the `auto_ast`
bridges from `AuthGapDhKCostRo` and the unsplit assembly lemmas from `AuthGapDhKCost`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHCost

open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open _root_.SignalPqxdh.Security (stepCostBudget)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (fgSimTy)
open _root_.ReductionDsl (Ty Expr PB bits pqAtomicSig pqAtomicOps)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (embedTy)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels authQueryAtomicTy aRootKdfAtomicE)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (
  fgAuthShadowAuxTy a1g2ShadowStTy a1s2ShadowStTy a1sSimAtomicE a1sSigBAtomicE)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (
  fgCoreArm_roRootQueryH a1gArm_roRootQueryH a1sArm_roRootQueryH
  a1g2KindHandleH a1g2KindProgH a1s2KindHandleH a1s2KindProgH)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo (
  authKind1ArmCostBound astW_cost_liftExpr1 astW_cost_liftExpr2
  astW_cost_liftGdh0 astW_cost_liftGdh1
  astW_cost_avlSearchPair32C astW_cost_avlInsertAtPathC
  a1gWrapCoreArm_cost_le a1sWrapNonSendArm_cost_le
  a1gArm_roQuery_cost_le a1sArm_roQuery_cost_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn (
  a1g2Kind0ArmCostBound a1s2Kind0ArmCostBound
  a1gArm_initPrin_cost_le a1gArm_corrupt_cost_le a1gArm_genOPK_cost_le
  a1gArm_recv_cost_le a1gArm_revealDh_cost_le a1gArm_registerKey_cost_le
  a1sArm_initPrin_cost_le a1sArm_corrupt_cost_le a1sArm_genOPK_cost_le
  a1sArm_recv_cost_le a1sArm_revealDh_cost_le a1sArm_registerKey_cost_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHCostOn (
  a1g2Kind0ArmCostBoundH a1s2Kind0ArmCostBoundH
  a1gArm_genSPKH_cost_le a1sArm_genSPKH_cost_le a1gArm_sendH_cost_le a1sArm_sendH_cost_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCost (
  a1g2KindInit_cost_le a1s2KindInit_cost_le a1g2KindFinish_cost_le a1s2KindFinish_cost_le
  dispatchAuthQ_cost_le_unsplit_of totalCost_le_stepCostBudget_of_parts)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.PqAstSpecs (
  dslCostSpec expr_cost_eq_astW comp_cost_eq_astW)
open Computational.Proofs.WordRAM.Compile.Auto.AstMetric (astExprW)

set_option allowUnsafeReducibility true in
attribute [local implicit_reducible]
  _root_.SignalPqxdh.LegacyCosted.sigAndDdhOracle
  _root_.SignalPqxdh.LegacyCosted.gapDhDdhOracle
  _root_.SignalPqxdh.LegacyCosted.pqChalIface
  _root_.SignalPqxdh.LegacyCosted.pqPrimIface
  _root_.SignalPqxdh.LegacyCosted.pqGapDhIface
  _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
  _root_.SignalPqxdh.LegacyCosted.pqSamplers

theorem fgCoreArm_roRootQueryH_cost_le (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy)) (sigBE : Expr pqAtomicOps Γ .nat)
    (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) :
    (fgCoreArm_roRootQueryH F simE sigBE auxE inpE).cost ≤
      4080 * bits F.K_cap + 389 * F.K_on + 1900 +
        simE.cost + sigBE.cost + auxE.cost + 3 * inpE.cost := by
  rw [comp_cost_eq_astW, expr_cost_eq_astW pqAuthSigAndDdhIface simE,
    expr_cost_eq_astW pqAuthSigAndDdhIface sigBE,
    expr_cost_eq_astW pqAuthSigAndDdhIface auxE,
    expr_cost_eq_astW pqAuthSigAndDdhIface inpE]
  have _h0 := @astW_cost_liftGdh0
  have _h1 := @astW_cost_liftGdh1
  have _h2 := @astW_cost_avlSearchPair32C
  have _h3 := @astW_cost_avlInsertAtPathC
  have _he1 := @astW_cost_liftExpr1
  have _he2 := @astW_cost_liftExpr2
  have _hKdf : ∀ {Δ} (e : Expr pqAtomicOps Δ (.prod (PB 32) (PB 32))),
      astExprW (dslCostSpec pqAuthSigAndDdhIface) (aRootKdfAtomicE e) ≤
        20 + astExprW (dslCostSpec pqAuthSigAndDdhIface) e := fun e => by
    dsimp only [aRootKdfAtomicE]
    rw [astW_cost_liftExpr1]
    auto_ast
  auto_ast

theorem a1gArm_roRootQueryH_cost_le (F : AuthKindFuels) :
    (a1gArm_roRootQueryH F).cost ≤ authKind1ArmCostBound F := by
  let Γ0 : List (Ty pqAtomicSig) := [.prod (PB 32) (PB 32), a1g2ShadowStTy, authQueryAtomicTy]
  dsimp only [a1gArm_roRootQueryH]
  refine (a1gWrapCoreArm_cost_le F (Γ := Γ0) .v1 _).trans ?_
  have hC := fgCoreArm_roRootQueryH_cost_le F (Γ := Γ0)
    (.snd (.fst (.fst .v1))) (.snd (.fst .v1)) (.snd .v1) .v0
  dsimp only [authKind1ArmCostBound, Expr.cost, Expr.v0, Expr.v1] at hC ⊢
  omega

theorem a1sArm_roRootQueryH_cost_le (F : AuthKindFuels) :
    (a1sArm_roRootQueryH F).cost ≤ authKind1ArmCostBound F := by
  let Γ0 : List (Ty pqAtomicSig) := [.prod (PB 32) (PB 32), a1s2ShadowStTy, authQueryAtomicTy]
  dsimp only [a1sArm_roRootQueryH]
  refine (a1sWrapNonSendArm_cost_le F (Γ := Γ0) .v1 _).trans ?_
  have hC := fgCoreArm_roRootQueryH_cost_le F (Γ := Γ0)
    (a1sSimAtomicE (.fst .v1)) (a1sSigBAtomicE (.fst .v1)) (.snd .v1) .v0
  dsimp only [a1sSimAtomicE, a1sSigBAtomicE, authKind1ArmCostBound,
    Expr.cost, Expr.v0, Expr.v1] at hC ⊢
  omega

/-- Unsplit handle cost of the hoisted `a1g` program. -/
theorem a1g2KindHandleH_cost_le (S : Setup) (b : QueryBudget) :
    (a1g2KindHandleH S b).cost ≤ 42000 * b.q_total + 30000 * min b.q_total S.N_dh + 209026 := by
  let F := AuthKindFuels.ofBudget S b
  have h0 : a1g2Kind0ArmCostBound S F ≤ a1g2Kind0ArmCostBoundH S F := by
    dsimp only [a1g2Kind0ArmCostBound, a1g2Kind0ArmCostBoundH]
    omega
  exact dispatchAuthQ_cost_le_unsplit_of (S := S) (b := b)
    (B₀ := a1g2Kind0ArmCostBoundH S F) (B₁ := authKind1ArmCostBound F)
    (by
      dsimp only [a1g2Kind0ArmCostBoundH, F]
      omega)
    (by
      dsimp only [authKind1ArmCostBound, F]
      omega)
    ((a1gArm_initPrin_cost_le S F).trans h0) ((a1gArm_corrupt_cost_le S F).trans h0)
    (a1gArm_genSPKH_cost_le S F) ((a1gArm_genOPK_cost_le S F).trans h0)
    (a1gArm_sendH_cost_le S F true) (a1gArm_sendH_cost_le S F false)
    ((a1gArm_recv_cost_le S F true).trans h0) ((a1gArm_recv_cost_le S F false).trans h0)
    (a1gArm_roQuery_cost_le F) (a1gArm_roRootQueryH_cost_le F)
    ((a1gArm_revealDh_cost_le S F).trans h0) ((a1gArm_registerKey_cost_le S F).trans h0)

/-- Unsplit handle cost of the hoisted `a1s` program. -/
theorem a1s2KindHandleH_cost_le (S : Setup) (b : QueryBudget) :
    (a1s2KindHandleH S b).cost ≤ 42000 * b.q_total + 30000 * min b.q_total S.N_dh + 209026 := by
  let F := AuthKindFuels.ofBudget S b
  have h0 : a1s2Kind0ArmCostBound S F ≤ a1s2Kind0ArmCostBoundH S F := by
    dsimp only [a1s2Kind0ArmCostBound, a1s2Kind0ArmCostBoundH]
    omega
  exact dispatchAuthQ_cost_le_unsplit_of (S := S) (b := b)
    (B₀ := a1s2Kind0ArmCostBoundH S F) (B₁ := authKind1ArmCostBound F)
    (by
      dsimp only [a1s2Kind0ArmCostBoundH, F]
      omega)
    (by
      dsimp only [authKind1ArmCostBound, F]
      omega)
    ((a1sArm_initPrin_cost_le S F).trans h0) ((a1sArm_corrupt_cost_le S F).trans h0)
    (a1sArm_genSPKH_cost_le S F) ((a1sArm_genOPK_cost_le S F).trans h0)
    (a1sArm_sendH_cost_le S F true) (a1sArm_sendH_cost_le S F false)
    ((a1sArm_recv_cost_le S F true).trans h0) ((a1sArm_recv_cost_le S F false).trans h0)
    (a1sArm_roQuery_cost_le F) (a1sArm_roRootQueryH_cost_le F)
    ((a1sArm_revealDh_cost_le S F).trans h0) ((a1sArm_registerKey_cost_le S F).trans h0)

/-- `totalCost ≤ stepCostBudget` for the hoisted `a1g` program (same budget as `a1g2KindProg`). -/
theorem a1g2KindProgH_totalCost_le_stepCostBudget (S : Setup) (b : QueryBudget) :
    (a1g2KindProgH S b).totalCost b.q_total ≤ stepCostBudget S b := by
  refine totalCost_le_stepCostBudget_of_parts S b (a1g2KindInit_cost_le S b)
    (a1g2KindHandleH_cost_le S b) ?_
  have hF := a1g2KindFinish_cost_le S b
  dsimp only [a1g2KindProgH] at hF ⊢
  omega

/-- `totalCost ≤ stepCostBudget` for the hoisted `a1s` program (same budget as `a1s2KindProg`). -/
theorem a1s2KindProgH_totalCost_le_stepCostBudget (S : Setup) (b : QueryBudget) :
    (a1s2KindProgH S b).totalCost b.q_total ≤ stepCostBudget S b := by
  refine totalCost_le_stepCostBudget_of_parts S b (a1s2KindInit_cost_le S b)
    (a1s2KindHandleH_cost_le S b) ?_
  have hF := a1s2KindFinish_cost_le
  dsimp only [a1s2KindProgH]
  omega

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHCost
