/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LegacySpec.Pqxdh.Security.Auth.Headline  -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Pqxdh.Security.CostedBudgets  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.AtomicLift -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo
meta import Computational.Proofs.WordRAM.Compile.Auto.AstTactic

/-!
# Kind-0 Send-Arm Cost Bounds for the Hoisted `a1g2KindProgH` / `a1s2KindProgH` (E8 lane A2)

Proves `.cost` bounds for the hoisted `genSPK` and `send` arms (`a1gArm_genSPKH`, `a1sArm_genSPKH`,
`a1gArm_sendH`, `a1sArm_sendH`) of `AuthGapDhKH`, reusing the exact `AstCostSpec` atomic-lift
bridges from `AuthGapDhKCostRo` and core/send wrappers from `AuthGapDhKCostOn`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHCostOn

open _root_.SignalPqxdh (Setup)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps)
open _root_.SignalPqxdh.Security.ReductionDsl (fgPosTy fgPatchEntryTy)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (
  Ext rootEntryTy fgSimTy patchKeyTy a1gParams2Ty a1sRS)
open _root_.ReductionDsl (Ty Var Expr Comp pqAtomicSig pqAtomicOps)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  embedTy mapExpr mapComp tlAuthSigDdh exprRename_cost)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels authQueryAtomicTy authSendQAtomicTy)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (
  seqFgEntryTy seqRootEntryTy fgAuthShadowAuxTy a1g2ShadowStTy a1s2ShadowStTy
  auxFgSessE auxFgCtrE auxFgRootSessE auxFgRootCtrE auxSessSliceE
  patchWithShadowC rootPatchWithShadowC a1gWrapCoreArm
  a1sCaseAPa2AtomicE a1sSimAtomicE a1sSigBAtomicE a1sWrapNonSendArm a1sCaseAPa2AtomicE_cost_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (
  a1gGenSpk2LegCH fgCoreArm_genSPKH a1gArm_genSPKH a1sArm_genSPKH
  fgSend2ShadowCH a1sSendCheckLegCH fgCoreArm_sendH a1gArm_sendH a1sArm_sendH)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo (
  mapComp_tlAuthSigDdh_cost_le_astW astW_sigDdhAtomic_liftGdhComp
  astW_atomicLift_liftBase_gen astW_atomicLift_liftChal_gen mapComp_liftGdhComp_cost_le_astW
  liftCs1_cost a1gWrapCoreArm_cost_le a1sWrapNonSendArm_cost_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn (
  fgCore_liftGdh_sessSlice_cost_le a1s_send_wrap_cost_le)

set_option allowUnsafeReducibility true in
attribute [local implicit_reducible]
  _root_.SignalPqxdh.LegacyCosted.sigAndDdhOracle
  _root_.SignalPqxdh.LegacyCosted.gapDhDdhOracle
  _root_.SignalPqxdh.LegacyCosted.pqChalIface
  _root_.SignalPqxdh.LegacyCosted.pqPrimIface
  _root_.SignalPqxdh.LegacyCosted.pqGapDhIface
  _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
  _root_.SignalPqxdh.LegacyCosted.pqSamplers

theorem patchWithShadowC_atomic_cost_le (K_ro : ℕ) {Γ₁ Δ : List (Ty pqSig)}
    (k : Var Γ₁ patchKeyTy) [Ext Γ₁ Δ] (fgL : Expr pqxdhOps Δ (.list fgPatchEntryTy))
    (fgSess : Expr pqxdhOps Δ (.list seqFgEntryTy)) (fgCtr : Expr pqxdhOps Δ .nat) :
    (mapComp tlAuthSigDdh (liftGdhComp (patchWithShadowC K_ro k fgL fgSess fgCtr))).cost ≤
      400 + 1350 * K_ro + (mapExpr fgL).cost + (mapExpr fgSess).cost + (mapExpr fgCtr).cost :=
  AuthGapDhKCostOn.patchWithShadowC_atomic_cost_le K_ro k fgL fgSess fgCtr

theorem rootPatchWithShadowC_atomic_cost_le (K_ro : ℕ) {Δ : List (Ty pqSig)}
    (rk : Expr pqxdhOps Δ (SignalPqxdh.LegacyCosted.B 32)) (pos : Expr pqxdhOps Δ fgPosTy)
    (rootL : Expr pqxdhOps Δ (.list rootEntryTy)) (rootSess : Expr pqxdhOps Δ (.list seqRootEntryTy))
    (rootCtr : Expr pqxdhOps Δ .nat) :
    (mapComp tlAuthSigDdh (liftGdhComp (rootPatchWithShadowC K_ro rk pos rootL rootSess rootCtr))).cost ≤
      350 + 383 * K_ro + (mapExpr rk).cost + (mapExpr pos).cost +
        (mapExpr rootL).cost + (mapExpr rootSess).cost + (mapExpr rootCtr).cost :=
  AuthGapDhKCostOn.rootPatchWithShadowC_atomic_cost_le K_ro rk pos rootL rootSess rootCtr

@[expose] def a1g2Kind0ArmCostBoundH (S : Setup) (F : AuthKindFuels) : ℕ :=
  1733 * F.K_ro + 9000 * F.K_on + 12000 * min F.K_on S.N_dh + 180000
@[expose] def a1s2Kind0ArmCostBoundH (S : Setup) (F : AuthKindFuels) : ℕ :=
  1733 * F.K_ro + 16000 * F.K_on + 13000 * min F.K_on S.N_dh + 199800

private theorem a1gGenSpk2LegCH_atomic_cost_le (F : AuthKindFuels) :
    (mapComp tlAuthSigDdh (a1gGenSpk2LegCH F)).cost ≤ 25500 + 100 * F.K_on := by
  refine (mapComp_tlAuthSigDdh_cost_le_astW _).trans ?_
  have _h1 := @astW_atomicLift_liftBase_gen
  have _h2 := @astW_atomicLift_liftChal_gen
  have _h3 := @astW_sigDdhAtomic_liftGdhComp
  auto_ast

private theorem fgCore_genSPKH_cost_le (F : AuthKindFuels) {Γ}
    (paE : Expr pqAtomicOps Γ (embedTy a1gParams2Ty))
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (sigBE : Expr pqAtomicOps Γ .nat)
    (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (xE : Expr pqAtomicOps Γ (.prod .nat .nat)) :
    (fgCoreArm_genSPKH F paE simE sigBE auxE xE).cost ≤
      paE.cost + simE.cost + sigBE.cost + auxE.cost + xE.cost + 25550 + 100 * F.K_on := by
  have hc := a1gGenSpk2LegCH_atomic_cost_le F
  simp only [fgCoreArm_genSPKH, liftCs1_cost, exprRename_cost, Expr.v0, Expr.v1,
    Comp.cost, Expr.cost]
  omega

theorem a1gArm_genSPKH_cost_le (S : Setup) (F : AuthKindFuels) :
    (a1gArm_genSPKH F).cost ≤ a1g2Kind0ArmCostBoundH S F := by
  let Γ0 : List (Ty pqAtomicSig) := [.prod .nat .nat, a1g2ShadowStTy, authQueryAtomicTy]
  have hW := a1gWrapCoreArm_cost_le F (Γ := Γ0) .v1
    (fgCoreArm_genSPKH F (.fst (.fst (.fst .v1))) (.snd (.fst (.fst .v1)))
      (.snd (.fst .v1)) (.snd .v1) .v0)
  have hK := fgCore_genSPKH_cost_le F (Γ := Γ0)
    (.fst (.fst (.fst .v1))) (.snd (.fst (.fst .v1))) (.snd (.fst .v1)) (.snd .v1) .v0
  change (a1gWrapCoreArm F .v1 _).cost ≤ _
  dsimp only [a1g2Kind0ArmCostBoundH, Expr.v0, Expr.v1, Expr.cost] at hW hK ⊢
  omega

theorem a1sArm_genSPKH_cost_le (S : Setup) (F : AuthKindFuels) :
    (a1sArm_genSPKH F).cost ≤ a1s2Kind0ArmCostBoundH S F := by
  let Γ0 : List (Ty pqAtomicSig) := [.prod .nat .nat, a1s2ShadowStTy, authQueryAtomicTy]
  have hPaC := a1sCaseAPa2AtomicE_cost_le (Γ := Γ0) (.fst .v1)
  have hW := a1sWrapNonSendArm_cost_le F (Γ := Γ0) .v1
    (fgCoreArm_genSPKH F (a1sCaseAPa2AtomicE (.fst .v1)) (a1sSimAtomicE (.fst .v1))
      (a1sSigBAtomicE (.fst .v1)) (.snd .v1) .v0)
  have hK := fgCore_genSPKH_cost_le F (Γ := Γ0)
    (a1sCaseAPa2AtomicE (.fst .v1)) (a1sSimAtomicE (.fst .v1))
    (a1sSigBAtomicE (.fst .v1)) (.snd .v1) .v0
  change (a1sWrapNonSendArm F .v1 _).cost ≤ _
  dsimp only [a1s2Kind0ArmCostBoundH, a1sSimAtomicE, a1sSigBAtomicE,
    Expr.v0, Expr.v1, Expr.cost] at hPaC hW hK ⊢
  omega

/-- Atomic cost of the hoisted `a1s` send-side extraction leg. -/
theorem a1sSendCheckLegCH_atomic_cost_le (S : Setup) (F : AuthKindFuels) :
    (mapComp tlAuthSigDdh (a1sSendCheckLegCH S F)).cost ≤
      25000 + 7000 * F.K_on + 420 * min F.K_on S.N_dh := by
  refine (mapComp_tlAuthSigDdh_cost_le_astW _).trans ?_
  have _h1 := @astW_atomicLift_liftBase_gen
  have _h2 := @astW_atomicLift_liftChal_gen
  have _h3 := @astW_sigDdhAtomic_liftGdhComp
  have _hm : F.K_on.min S.N_dh = min F.K_on S.N_dh := rfl
  auto_ast

/-- Atomic cost of the hoisted send leg `fgSend2ShadowCH`. -/
theorem fgSend2ShadowCH_cost_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (mapComp tlAuthSigDdh (liftGdhComp (fgSend2ShadowCH S F opk))).cost ≤
      1733 * F.K_ro + 8000 * F.K_on + 10000 * min F.K_on S.N_dh + 174000 := by
  refine (mapComp_liftGdhComp_cost_le_astW _).trans ?_
  have _h1 := @astW_atomicLift_liftBase_gen
  have _h2 := @astW_atomicLift_liftChal_gen
  have _hm : F.K_on.min S.N_dh = min F.K_on S.N_dh := rfl
  cases opk
  · auto_ast
  · auto_ast

private theorem fgCore_sendH_cost_le (S : Setup) (F : AuthKindFuels) (opk : Bool) {Γ}
    (paE : Expr pqAtomicOps Γ (embedTy a1gParams2Ty)) (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (sigBE : Expr pqAtomicOps Γ .nat) (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (xE : Expr pqAtomicOps Γ authSendQAtomicTy) :
    (fgCoreArm_sendH S F opk paE simE sigBE auxE xE).cost ≤
      paE.cost + simE.cost + sigBE.cost + auxE.cost + xE.cost +
        1733 * F.K_ro + 8000 * F.K_on + 10000 * min F.K_on S.N_dh + 174150 := by
  refine (fgCore_liftGdh_sessSlice_cost_le (fgSend2ShadowCH S F opk) sigBE auxE _
    (fgSend2ShadowCH_cost_le S F opk)).trans ?_
  simp only [auxSessSliceE, auxFgSessE, auxFgCtrE, auxFgRootSessE, auxFgRootCtrE,
    exprRename_cost, Expr.v0, Expr.cost]
  omega

/-- The hoisted `a1g` send arm fits `a1g2Kind0ArmCostBoundH`. -/
theorem a1gArm_sendH_cost_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (a1gArm_sendH S F opk).cost ≤ a1g2Kind0ArmCostBoundH S F := by
  let Γ0 : List (Ty pqAtomicSig) := [authSendQAtomicTy, a1g2ShadowStTy, authQueryAtomicTy]
  have hW := a1gWrapCoreArm_cost_le F (Γ := Γ0) .v1
    (fgCoreArm_sendH S F opk (.fst (.fst (.fst .v1))) (.snd (.fst (.fst .v1)))
      (.snd (.fst .v1)) (.snd .v1) .v0)
  have hK := fgCore_sendH_cost_le S F opk (Γ := Γ0)
    (.fst (.fst (.fst .v1))) (.snd (.fst (.fst .v1))) (.snd (.fst .v1)) (.snd .v1) .v0
  change (a1gWrapCoreArm F .v1 _).cost ≤ _
  dsimp only [a1g2Kind0ArmCostBoundH, Expr.v0, Expr.v1, Expr.cost] at hW hK ⊢
  omega

/-- The hoisted `a1s` send arm fits `a1s2Kind0ArmCostBoundH`. -/
theorem a1sArm_sendH_cost_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (a1sArm_sendH S F opk).cost ≤ a1s2Kind0ArmCostBoundH S F := by
  let Γ0 : List (Ty pqAtomicSig) := [authSendQAtomicTy, a1s2ShadowStTy, authQueryAtomicTy]
  let Γ2 : List (Ty pqAtomicSig) := embedTy .unit :: embedTy (.sum a1sRS .unit) :: Γ0
  have hPaC := a1sCaseAPa2AtomicE_cost_le (Γ := Γ2) (.fst .v3)
  have hcC := fgCore_sendH_cost_le S F opk (Γ := Γ2) (a1sCaseAPa2AtomicE (.fst .v3))
    (a1sSimAtomicE (.fst .v3)) (a1sSigBAtomicE (.fst .v3)) (.snd .v3) .v2
  refine (a1s_send_wrap_cost_le F (a1sSendCheckLegCH S F) _
    (a1sSendCheckLegCH_atomic_cost_le S F) hcC).trans ?_
  dsimp only [a1s2Kind0ArmCostBoundH, a1sSimAtomicE, a1sSigBAtomicE,
    Expr.v2, Expr.v3, Expr.cost] at hPaC ⊢
  omega

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHCostOn
