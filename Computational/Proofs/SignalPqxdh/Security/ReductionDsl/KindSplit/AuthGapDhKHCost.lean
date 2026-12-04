/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHCostOn
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableCost

/-!
# `totalCost ≤ stepCostBudget` for the Hoisted `a1g2KindProgH` / `a1s2KindProgH` (E8 lane A2)

`a1g2KindProgH` / `a1s2KindProgH` share `init` and `finish` with `a1g2KindProg` / `a1s2KindProg`
and differ only in the two send arms. The hoisted send arms fit the same kind-0 arm budgets
(`AuthGapDhKHCostOn`), so the unsplit handle bound `handle_cost_le_unsplit_of_bounds` and the
`totalCost` assembly of `AuthGapDhKCost` go through unchanged.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHCost

open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open _root_.SignalPqxdh.Security (stepCostBudget)
open _root_.SignalPqxdh.Security.ReductionDsl (fgPosTy)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (
  v bindV fgSimTy rootEntryTy aRootKdf mkSecretPosC fsUpd fsBase fsL fsRootL fsRaw fsLog fsResp fsPows)
open _root_.ReductionDsl (Ty Expr Comp PB bits pqAtomicSig pqAtomicOps atomicPureOps AtomicPureOp
  pqAtomicSamplers atomicBaseSamplers unifSamplers AtomicBaseUnif)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  embedTy compRename mapExpr mapComp mapSamp mapSampH mapSampCast castLegacySamp
  aiAuthSigDdh aiOfIface AtomicIface tlAuthSigDdh exprRename_cost compRename_cost)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (
  aop avlSearchResTy avlSearchPair32C avlInsertAtPathC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableCost (
  avlSearchPair32C_cost_le avlInsertAtPathC_cost_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels dispatchAuthQ liftExpr1 liftExpr2 authQueryAtomicTy aNoneAtomicE aRootKdfAtomicE)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase (
  dispatchAuthQ_cost_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (
  seqRootEntryTy fgRootRoAvlTy fgAuthShadowAuxTy a1g2ShadowStTy a1s2ShadowStTy fgCoreOutTy
  auxFgSessE auxFgCtrE auxFgRoAvlE auxFgRootSessE auxFgRootCtrE auxFgRootRoAvlE auxRawAvlE fgAuxMkE
  wk0 liftCs0 liftGdh0 liftGdh1 sampleRootPair64LegC rootSessScanC simPrependRootE
  a1gWrapCoreArm a1sCaseAPa2AtomicE a1sSimAtomicE a1sSigBAtomicE a1sDelegateCoreArm a1sWrapNonSendArm
  a1gHaltGuard2E_cost_le a1sIsFrozenE_cost_le a1sCaseAPa2AtomicE_cost_le a1sPutSimSigBE_cost_le
  a1gArm_initPrin a1gArm_corrupt a1gArm_genOPK a1gArm_recv a1gArm_roQuery
  a1gArm_revealDh a1gArm_registerKey a1sArm_initPrin a1sArm_corrupt a1sArm_genOPK
  a1sArm_recv a1sArm_roQuery a1sArm_revealDh a1sArm_registerKey
  a1g2KindInit a1g2KindFinish a1s2KindInit a1s2KindFinish)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (
  roRootBoth32E fgCoreArm_roRootQueryH a1gArm_roRootQueryH a1sArm_roRootQueryH
  a1gArm_genSPKH a1sArm_genSPKH a1gArm_sendH a1sArm_sendH a1g2KindHandleH a1g2KindProgH a1s2KindHandleH a1s2KindProgH)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo (
  authKind1ArmCostBound mkSecretPosAtomic_cost_le rootSessScanAtomic_cost_le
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
  handle_cost_le_unsplit_of_bounds a1g2KindInit_cost_le a1s2KindInit_cost_le a1g2KindFinish_cost_le
  a1s2KindFinish_cost_le auth_kind_totalCost_budget_le)

private abbrev RoRootTup0Ty : Ty pqAtomicSig :=
  .prod (embedTy fgSimTy)
    (.prod .nat (.prod fgAuthShadowAuxTy
      (.prod (.prod (PB 32) (PB 32))
        (.prod (_root_.ReductionDsl.B 32) (_root_.ReductionDsl.B 32)))))
private abbrev PosTy : Ty pqAtomicSig := embedTy fgPosTy
private abbrev RootValTy : Ty pqAtomicSig := .prod (.prod (PB 32) (PB 32)) .nat

private theorem aRootKdfAtomicE_cost_le {Γ : List (Ty pqAtomicSig)}
    (rkCkE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) :
    (aRootKdfAtomicE rkCkE).cost ≤ rkCkE.cost + 20 := by
  simp only [aRootKdfAtomicE, liftExpr1, aRootKdf, exprRename_cost, mapExpr, Expr.cost]; omega

private theorem simPrependRootE_cost_le {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (newReE : Expr pqAtomicOps Γ (embedTy rootEntryTy)) :
    (simPrependRootE simE newReE).cost ≤ simE.cost + newReE.cost + 60 := by
  simp only [simPrependRootE, liftExpr2, exprRename_cost, mapExpr, Expr.cost]; omega

private theorem castLegacySamp_eq (s : SignalPqxdh.LegacyCosted.PSamp) :
    castLegacySamp tlAuthSigDdh.hsmp s = s := rfl

private theorem liftGdh0_sampleRootPair64LegC_cost_le {Γ : List (Ty pqAtomicSig)} :
    (liftGdh0 (Γ := Γ) sampleRootPair64LegC).cost ≤ 90 := by
  have hc : (liftCs0 (Γ := Γ) (liftGdhComp sampleRootPair64LegC)).cost =
      (mapComp tlAuthSigDdh (liftGdhComp sampleRootPair64LegC)).cost :=
    compRename_cost wk0 _
  rw [liftGdh0, hc]
  simp [sampleRootPair64LegC, liftGdhComp, bindV, Comp.sampleBytes32C, v, mapComp, tlAuthSigDdh,
    mapSampCast, mapSampH, castLegacySamp_eq, mapSamp, mapExpr,
    _root_.Computational.Proofs.SignalPqxdh.AtomicLift.aop, aiAuthSigDdh, aiOfIface,
    AtomicIface.toIface, pqAuthSigAndDdhIface, pqAtomicOps, atomicPureOps, AtomicPureOp.cost,
    pqAtomicSamplers, atomicBaseSamplers, unifSamplers, AtomicBaseUnif.cost, Comp.cost, Expr.cost,
    Expr.v0]

theorem fgCoreArm_roRootQueryH_cost_le (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy)) (sigBE : Expr pqAtomicOps Γ .nat)
    (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) :
    (fgCoreArm_roRootQueryH F simE sigBE auxE inpE).cost ≤
      4080 * bits F.K_cap + 389 * F.K_on + 1900 +
        simE.cost + sigBE.cost + auxE.cost + 3 * inpE.cost := by
  let R0 := RoRootTup0Ty :: Γ; let R1 := PosTy :: R0; let R2 := avlSearchResTy RootValTy :: R1
  let R3 := embedTy (.opt seqRootEntryTy) :: R2; let R4 := .prod (PB 32) (PB 32) :: R3
  have hPos := mkSecretPosAtomic_cost_le (Γ := R0)
    (aop (.pbytesTakeK 32 32) (.snd (.fst (.snd (.snd (.snd .v0))))))
  have hSrch := avlSearchPair32C_cost_le (I := pqAuthSigAndDdhIface) F.K_cap (Γ := R1) (V := RootValTy)
    (auxFgRootRoAvlE (.fst (.snd (.snd .v1)))) (.snd (.snd (.snd (.snd .v1))))
  have hScan := rootSessScanAtomic_cost_le F.K_on (Γ := R2)
    (.pair (.pair (aop (.pbytesTakeK 32 32) (.fst (.fst (.snd (.snd (.snd .v2)))))) .v1)
      (.pair (.caseOpt (.fst .v0) (.nat 0) (.add (.snd .v0) (.nat 1)))
        (auxFgRootSessE (.fst (.snd (.snd .v2))))))
  have hSamp := liftGdh0_sampleRootPair64LegC_cost_le (Γ := R3)
  have hIns := avlInsertAtPathC_cost_le (I := pqAuthSigAndDdhIface) F.K_cap (Γ := R4)
    (auxFgRootRoAvlE (.fst (.snd (.snd .v4)))) (.snd .v2) (.snd (.snd (.snd (.snd .v4))))
    (.pair .v0 (auxFgRootCtrE (.fst (.snd (.snd .v4)))))
  have hMissResp := aRootKdfAtomicE_cost_le (Γ := fgRootRoAvlTy :: R4) .v1
  have hMissSim := simPrependRootE_cost_le (Γ := fgRootRoAvlTy :: R4) (.fst .v5)
    (.pair
      (.ite (roRootBoth32E (.fst (.snd (.snd (.snd .v5)))))
        (aop (.pbytesTakeK 32 32) (.fst (.fst (.snd (.snd (.snd .v5))))))
        (aop (.pbytesLit 32 []) .unit))
      (.pair .v4 .v1))
  have hAvlHitResp := aRootKdfAtomicE_cost_le (Γ := RootValTy :: R3) (.fst .v0)
  have hSessHitResp := aRootKdfAtomicE_cost_le (Γ := embedTy seqRootEntryTy :: R3) (.snd (.snd (.snd .v0)))
  dsimp only [fgCoreArm_roRootQueryH, roRootBoth32E, auxFgSessE, auxFgCtrE, auxFgRoAvlE,
    auxFgRootSessE, auxFgRootCtrE, auxFgRootRoAvlE, auxRawAvlE, fgAuxMkE, aop,
    Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
    pqAtomicOps, atomicPureOps, AtomicPureOp.cost, List.length_nil] at *
  simp only [show bits 0 = 1 from rfl, show bits 1 = 1 from rfl, show bits 32 = 6 from rfl,
    PNat.val_ofNat] at *
  omega

theorem a1gArm_roRootQueryH_cost_le (F : AuthKindFuels) :
    (a1gArm_roRootQueryH F).cost ≤ authKind1ArmCostBound F := by
  let Γ0 : List (Ty pqAtomicSig) := [.prod (PB 32) (PB 32), a1g2ShadowStTy, authQueryAtomicTy]
  have hHalt := a1gHaltGuard2E_cost_le F.K_on (Γ := Γ0)
    (.fst (.fst (.fst .v1))) (.snd (.fst (.fst .v1)))
  have hC := fgCoreArm_roRootQueryH_cost_le F (Γ := Γ0)
    (.snd (.fst (.fst .v1))) (.snd (.fst .v1)) (.snd .v1) .v0
  dsimp only [authKind1ArmCostBound]
  simp only [a1gArm_roRootQueryH, a1gWrapCoreArm, aNoneAtomicE,
    compRename_cost, Comp.cost, Expr.cost, Expr.v0, Expr.v1] at hHalt hC ⊢
  omega

theorem a1sArm_roRootQueryH_cost_le (F : AuthKindFuels) :
    (a1sArm_roRootQueryH F).cost ≤ authKind1ArmCostBound F := by
  let Γ0 : List (Ty pqAtomicSig) := [.prod (PB 32) (PB 32), a1s2ShadowStTy, authQueryAtomicTy]
  have hFrz := a1sIsFrozenE_cost_le (Γ := Γ0) (.fst .v1)
  have hPa := a1sCaseAPa2AtomicE_cost_le (Γ := Γ0) (.fst .v1)
  have hHalt := a1gHaltGuard2E_cost_le F.K_on (Γ := Γ0)
    (a1sCaseAPa2AtomicE (.fst .v1)) (a1sSimAtomicE (.fst .v1))
  have hPut := a1sPutSimSigBE_cost_le (Γ := fgCoreOutTy :: .prod a1s2ShadowStTy .unit :: Γ0)
    (.fst (.fst .v1)) (.fst (.snd .v0))
  have hC := fgCoreArm_roRootQueryH_cost_le F (Γ := Γ0)
    (a1sSimAtomicE (.fst .v1)) (a1sSigBAtomicE (.fst .v1)) (.snd .v1) .v0
  dsimp only [authKind1ArmCostBound]
  simp only [a1sArm_roRootQueryH, a1sWrapNonSendArm, a1sDelegateCoreArm, a1sSimAtomicE,
    a1sSigBAtomicE, aNoneAtomicE, compRename_cost, Comp.cost, Expr.cost,
    Expr.v0, Expr.v1] at hFrz hPa hHalt hPut hC ⊢
  omega

/-- Unsplit handle cost of the hoisted `a1g` program. -/
theorem a1g2KindHandleH_cost_le (S : Setup) (b : QueryBudget) :
    (a1g2KindHandleH S b).cost ≤ 42000 * b.q_total + 30000 * min b.q_total S.N_dh + 209026 := by
  refine handle_cost_le_unsplit_of_bounds S b ?_
  let F := AuthKindFuels.ofBudget S b
  let B₀ := 1800 * F.K_ro + 40000 * F.K_on + 30000 * min F.K_on S.N_dh + 200000
  let B₁ := 4500 * bits F.K_cap + 1375 * F.K_on + 6000
  have h0 : a1g2Kind0ArmCostBound S F ≤ max B₀ B₁ :=
    le_trans (by dsimp only [a1g2Kind0ArmCostBound, B₀]; omega) (Nat.le_max_left _ _)
  have h0H : a1g2Kind0ArmCostBoundH S F ≤ max B₀ B₁ :=
    le_trans (by dsimp only [a1g2Kind0ArmCostBoundH, B₀]; omega) (Nat.le_max_left _ _)
  have h1 : authKind1ArmCostBound F ≤ max B₀ B₁ :=
    le_trans (by dsimp only [authKind1ArmCostBound, B₁]; omega) (Nat.le_max_right _ _)
  have h := dispatchAuthQ_cost_le (qE := .v1) (a1gArm_initPrin F) (a1gArm_corrupt F) (a1gArm_genSPKH F)
    (a1gArm_genOPK F) (a1gArm_sendH S F true) (a1gArm_sendH S F false) (a1gArm_recv S F true)
    (a1gArm_recv S F false) (a1gArm_roQuery F) (a1gArm_roRootQueryH F) (a1gArm_revealDh F)
    (a1gArm_registerKey F) (B := max B₀ B₁)
    ((a1gArm_initPrin_cost_le S F).trans h0) ((a1gArm_corrupt_cost_le S F).trans h0)
    ((a1gArm_genSPKH_cost_le S F).trans h0H) ((a1gArm_genOPK_cost_le S F).trans h0)
    ((a1gArm_sendH_cost_le S F true).trans h0H) ((a1gArm_sendH_cost_le S F false).trans h0H)
    ((a1gArm_recv_cost_le S F true).trans h0) ((a1gArm_recv_cost_le S F false).trans h0)
    ((a1gArm_roQuery_cost_le F).trans h1) ((a1gArm_roRootQueryH_cost_le F).trans h1)
    ((a1gArm_revealDh_cost_le S F).trans h0) ((a1gArm_registerKey_cost_le S F).trans h0)
  change _ ≤ max B₀ B₁ + 26; dsimp only [Expr.v1, Expr.cost] at h ⊢; exact h.trans (by omega)

/-- Unsplit handle cost of the hoisted `a1s` program. -/
theorem a1s2KindHandleH_cost_le (S : Setup) (b : QueryBudget) :
    (a1s2KindHandleH S b).cost ≤ 42000 * b.q_total + 30000 * min b.q_total S.N_dh + 209026 := by
  refine handle_cost_le_unsplit_of_bounds S b ?_
  let F := AuthKindFuels.ofBudget S b
  let B₀ := 1800 * F.K_ro + 40000 * F.K_on + 30000 * min F.K_on S.N_dh + 200000
  let B₁ := 4500 * bits F.K_cap + 1375 * F.K_on + 6000
  have h0 : a1s2Kind0ArmCostBound S F ≤ max B₀ B₁ :=
    le_trans (by dsimp only [a1s2Kind0ArmCostBound, B₀]; omega) (Nat.le_max_left _ _)
  have h0H : a1s2Kind0ArmCostBoundH S F ≤ max B₀ B₁ :=
    le_trans (by dsimp only [a1s2Kind0ArmCostBoundH, B₀]; omega) (Nat.le_max_left _ _)
  have h1 : authKind1ArmCostBound F ≤ max B₀ B₁ :=
    le_trans (by dsimp only [authKind1ArmCostBound, B₁]; omega) (Nat.le_max_right _ _)
  have h := dispatchAuthQ_cost_le (qE := .v1) (a1sArm_initPrin F) (a1sArm_corrupt F) (a1sArm_genSPKH F)
    (a1sArm_genOPK F) (a1sArm_sendH S F true) (a1sArm_sendH S F false) (a1sArm_recv S F true)
    (a1sArm_recv S F false) (a1sArm_roQuery F) (a1sArm_roRootQueryH F) (a1sArm_revealDh F)
    (a1sArm_registerKey F) (B := max B₀ B₁)
    ((a1sArm_initPrin_cost_le S F).trans h0) ((a1sArm_corrupt_cost_le S F).trans h0)
    ((a1sArm_genSPKH_cost_le S F).trans h0H) ((a1sArm_genOPK_cost_le S F).trans h0)
    ((a1sArm_sendH_cost_le S F true).trans h0H) ((a1sArm_sendH_cost_le S F false).trans h0H)
    ((a1sArm_recv_cost_le S F true).trans h0) ((a1sArm_recv_cost_le S F false).trans h0)
    ((a1sArm_roQuery_cost_le F).trans h1) ((a1sArm_roRootQueryH_cost_le F).trans h1)
    ((a1sArm_revealDh_cost_le S F).trans h0) ((a1sArm_registerKey_cost_le S F).trans h0)
  change _ ≤ max B₀ B₁ + 26; dsimp only [Expr.v1, Expr.cost] at h ⊢; exact h.trans (by omega)

/-- `totalCost ≤ stepCostBudget` for the hoisted `a1g` program (same budget as `a1g2KindProg`). -/
theorem a1g2KindProgH_totalCost_le_stepCostBudget (S : Setup) (b : QueryBudget) :
    (a1g2KindProgH S b).totalCost b.q_total ≤ stepCostBudget S b := by
  have hH := a1g2KindHandleH_cost_le S b
  have hI := a1g2KindInit_cost_le S b; have hF := a1g2KindFinish_cost_le S b
  have hB := auth_kind_totalCost_budget_le S b
  have hMax : max 1 ((a1g2KindHandleH S b).cost + 32) ≤
      42000 * b.q_total + 30000 * min b.q_total S.N_dh + 209058 := by
    rw [Nat.max_eq_right (Nat.le_add_left 1 _)]; omega
  have hMul := Nat.mul_le_mul_left b.q_total hMax
  change (a1g2KindInit S b).cost + b.q_total * max 1 ((a1g2KindHandleH S b).cost + 32) +
      (a1g2KindFinish S b).cost ≤ stepCostBudget S b
  dsimp only at hF hB; omega

/-- `totalCost ≤ stepCostBudget` for the hoisted `a1s` program (same budget as `a1s2KindProg`). -/
theorem a1s2KindProgH_totalCost_le_stepCostBudget (S : Setup) (b : QueryBudget) :
    (a1s2KindProgH S b).totalCost b.q_total ≤ stepCostBudget S b := by
  have hH := a1s2KindHandleH_cost_le S b
  have hI := a1s2KindInit_cost_le S b; have hF := a1s2KindFinish_cost_le
  have hB := auth_kind_totalCost_budget_le S b
  have hMax : max 1 ((a1s2KindHandleH S b).cost + 32) ≤
      42000 * b.q_total + 30000 * min b.q_total S.N_dh + 209058 := by
    rw [Nat.max_eq_right (Nat.le_add_left 1 _)]; omega
  have hMul := Nat.mul_le_mul_left b.q_total hMax
  change (a1s2KindInit S b).cost + b.q_total * max 1 ((a1s2KindHandleH S b).cost + 32) +
      a1s2KindFinish.cost ≤ stepCostBudget S b
  dsimp only at hB; generalize AuthKindFuels.ofBudget S b = F at hB
  omega

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHCost
