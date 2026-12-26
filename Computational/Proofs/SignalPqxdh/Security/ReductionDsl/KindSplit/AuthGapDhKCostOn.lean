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
-- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKCost
import Computational.Proofs.WordRAM.Compile.Auto.AstMetric
meta import Computational.Proofs.WordRAM.Compile.Auto.AstTactic

/-!
# Kind-0 Online Arm Cost, Query, and Size Bounds

Proves per-arm syntactic `.cost`, `.queries`, and `.size` upper bounds for the ten
online `AuthQuery` constructors of `a1g2KindProg` and `a1s2KindProg`, using the exact
`AstCostSpec` atomic-lift bridges from `AuthGapDhKCostRo`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn

open _root_.SignalPqxdh (Setup)
open _root_.SignalPqxdh.LegacyCosted (
  pqSig pqxdhOps pqGapDhIface pqSigAndDdhIface)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open _root_.SignalPqxdh.Security (
  authChalIfaceDdhQueryWeight authChalIfaceSigQueryWeight
  authChalIfacePrimQueryWeight samplerZeroQueryWeight)
open _root_.SignalPqxdh.Security.ReductionDsl (authRespTy fgPosTy fgPatchEntryTy)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (
  Ext rootEntryTy fgSimTy patchKeyTy sendQTy a1gParams2Ty a1sStTy a1sRS)
open _root_.ReductionDsl (Ty Var Expr Comp bits pqAtomicSig pqAtomicOps)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  embedTy mapExpr mapComp tlAuthSigDdh exprRename exprRename_cost exprRename_size)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels authQueryAtomicTy authSendQAtomicTy authRecvQAtomicTy aNoneAtomicE)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (
  seqFgEntryTy seqRootEntryTy fgAuthShadowAuxTy a1g2ShadowStTy a1s2ShadowStTy fgCoreOutTy
  auxFgSessE auxFgCtrE auxFgRoAvlE auxFgRootSessE auxFgRootCtrE auxFgRootRoAvlE auxRawAvlE
  fgAuxMkE auxSessSliceE auxPutSessSliceE liftCs1 liftGdh1
  patchWithShadowC rootPatchWithShadowC fgSend2ShadowC fgRecvShadowB
  a1gInitPrin2LegC fgCorruptLegC a1gGenSpk2LegC fgGenOpkLegC fgRegisterLegC a1sSendCheckLegC
  fgCoreArm_send fgCoreArm_recv fgCoreArm_revealDh
  a1gWrapCoreArm a1gArm_initPrin a1gArm_corrupt a1gArm_genSPK a1gArm_genOPK
  a1gArm_send a1gArm_recv a1gArm_revealDh a1gArm_registerKey
  a1sIsFrozenE a1sCaseAPa2AtomicE a1sSimAtomicE a1sSigBAtomicE
  a1sDelegateCoreArm a1sWrapNonSendArm
  a1sArm_initPrin a1sArm_corrupt a1sArm_genSPK a1sArm_genOPK
  a1sArm_send a1sArm_recv a1sArm_revealDh a1sArm_registerKey
  a1sIsFrozenE_cost_le a1sIsFrozenE_size_le
  a1sCaseAPa2AtomicE_cost_le a1sCaseAPa2AtomicE_size_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKCost (
  pqSampAtomicCost gdhAtomicSpec mapExpr_cost_eq_astW)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo (
  ArmBnd GdhLegBnd SigDdhLegBnd liftGdh_bounds_of sigDdh_bounds_of
  astW_sigDdhAtomic_liftGdhComp astW_atomicLift_liftBase_gen astW_atomicLift_liftChal_gen
  mapComp_liftGdhComp_cost_le_astW
  astM_atomicSize_liftGdhComp astM_atomicSize_liftBase astM_atomicSize_liftChal
  astW_q_liftBase astW_q_liftChal astW_q_liftGdhComp
  liftCs1_cost liftCs1_queries liftCs1_size liftGdh1_cost liftGdh1_queries liftGdh1_size
  a1gWrap_bnd a1sWrap_bnd
  a1sDelegateCoreArm_cost_le a1sDelegateCoreArm_queries a1sDelegateCoreArm_size_le)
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

/-! ## §1. Patch-Shadow & Legacy Leg Atomic Bounds -/

private theorem mapExpr_cost_gdh {Δ : List (Ty pqSig)} {u : Ty pqSig} (e : Expr pqxdhOps Δ u) :
    (mapExpr e).cost = astExprW gdhAtomicSpec e :=
  mapExpr_cost_eq_astW pqGapDhIface pqSampAtomicCost e

theorem patchWithShadowC_atomic_cost_le (K_ro : ℕ) {Γ₁ Δ : List (Ty pqSig)}
    (k : Var Γ₁ patchKeyTy) [Ext Γ₁ Δ] (fgL : Expr pqxdhOps Δ (.list fgPatchEntryTy))
    (fgSess : Expr pqxdhOps Δ (.list seqFgEntryTy)) (fgCtr : Expr pqxdhOps Δ .nat) :
    (mapComp tlAuthSigDdh (liftGdhComp (patchWithShadowC K_ro k fgL fgSess fgCtr))).cost ≤
      400 + 1350 * K_ro + (mapExpr fgL).cost + (mapExpr fgSess).cost + (mapExpr fgCtr).cost := by
  refine (mapComp_liftGdhComp_cost_le_astW _).trans ?_
  rw [mapExpr_cost_gdh fgL, mapExpr_cost_gdh fgSess, mapExpr_cost_gdh fgCtr]
  auto_ast

theorem rootPatchWithShadowC_atomic_cost_le (K_ro : ℕ) {Δ : List (Ty pqSig)}
    (rk : Expr pqxdhOps Δ (SignalPqxdh.LegacyCosted.B 32)) (pos : Expr pqxdhOps Δ fgPosTy)
    (rootL : Expr pqxdhOps Δ (.list rootEntryTy)) (rootSess : Expr pqxdhOps Δ (.list seqRootEntryTy))
    (rootCtr : Expr pqxdhOps Δ .nat) :
    (mapComp tlAuthSigDdh (liftGdhComp (rootPatchWithShadowC K_ro rk pos rootL rootSess rootCtr))).cost ≤
      350 + 383 * K_ro + (mapExpr rk).cost + (mapExpr pos).cost +
        (mapExpr rootL).cost + (mapExpr rootSess).cost + (mapExpr rootCtr).cost := by
  refine (mapComp_liftGdhComp_cost_le_astW _).trans ?_
  rw [mapExpr_cost_gdh rk, mapExpr_cost_gdh pos, mapExpr_cost_gdh rootL,
    mapExpr_cost_gdh rootSess, mapExpr_cost_gdh rootCtr]
  auto_ast

private theorem base_legs_atomic_bounds (F : AuthKindFuels) :
    GdhLegBnd (a1gInitPrin2LegC F) (1000 + 30 * F.K_on) 0 1 (4500 + 10 * bits F.K_on) ∧
    GdhLegBnd (fgCorruptLegC F) (1200 + 100 * F.K_on) 0 0 (4500 + 20 * bits F.K_on) ∧
    GdhLegBnd (fgGenOpkLegC F) (1200 + 50 * F.K_on) 0 1 (4000 + 10 * bits F.K_on) ∧
    GdhLegBnd fgRegisterLegC 1000 0 2 3500 ∧
    SigDdhLegBnd (a1gGenSpk2LegC F) (14500 + 100 * F.K_on) 0 2 4 (13000 + 40 * bits F.K_on) := by
  have _h1 := @astW_atomicLift_liftBase_gen
  have _h2 := @astW_atomicLift_liftChal_gen
  have _h3 := @astW_sigDdhAtomic_liftGdhComp
  have _h4 := @astW_q_liftBase
  have _h5 := @astW_q_liftChal
  have _h6 := @astW_q_liftGdhComp
  have _h7 := @astM_atomicSize_liftBase
  have _h8 := @astM_atomicSize_liftChal
  have _h9 := @astM_atomicSize_liftGdhComp
  exact
    ⟨liftGdh_bounds_of _ (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast),
     liftGdh_bounds_of _ (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast),
     liftGdh_bounds_of _ (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast),
     liftGdh_bounds_of _ (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast),
     sigDdh_bounds_of _ (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast)⟩

theorem a1sSendCheckLegC_atomic_bounds (S : Setup) (F : AuthKindFuels) :
    (mapComp tlAuthSigDdh (a1sSendCheckLegC S F)).cost ≤
      11500 + 5500 * F.K_on + 320 * min F.K_on S.N_dh ∧
    (mapComp tlAuthSigDdh (a1sSendCheckLegC S F)).queries authChalIfaceDdhQueryWeight (fun _ => 0) = 0 ∧
    (mapComp tlAuthSigDdh (a1sSendCheckLegC S F)).queries authChalIfaceSigQueryWeight (fun _ => 0) = 0 ∧
    (mapComp tlAuthSigDdh (a1sSendCheckLegC S F)).queries authChalIfacePrimQueryWeight (fun _ => 0) ≤
      2 + 2 * min F.K_on S.N_dh ∧
    (mapComp tlAuthSigDdh (a1sSendCheckLegC S F)).size ≤
      9500 + 20 * bits F.K_on + 10 * bits (min F.K_on S.N_dh) := by
  have _hm : F.K_on.min S.N_dh = min F.K_on S.N_dh := rfl
  have _h1 := @astW_atomicLift_liftBase_gen
  have _h2 := @astW_atomicLift_liftChal_gen
  have _h3 := @astW_sigDdhAtomic_liftGdhComp
  have _h4 := @astW_q_liftBase
  have _h5 := @astW_q_liftChal
  have _h6 := @astW_q_liftGdhComp
  have _h7 := @astM_atomicSize_liftBase
  have _h8 := @astM_atomicSize_liftChal
  have _h9 := @astM_atomicSize_liftGdhComp
  rcases sigDdh_bounds_of (a1sSendCheckLegC S F)
    (Bc := 11500 + 5500 * F.K_on + 320 * min F.K_on S.N_dh) (Bd := 0) (Bs := 0)
    (Bp := 2 + 2 * min F.K_on S.N_dh)
    (Bsz := 9500 + 20 * bits F.K_on + 10 * bits (min F.K_on S.N_dh))
    (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast) with
    ⟨hc, hd, hs, hp, hsz⟩
  exact ⟨hc, Nat.eq_zero_of_le_zero hd, Nat.eq_zero_of_le_zero hs, hp, hsz⟩

private theorem sess_legs_atomic_bounds (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    GdhLegBnd (fgSend2ShadowC S F opk)
      (1733 * F.K_ro + 8000 * F.K_on + 10000 * min F.K_on S.N_dh + 166000)
      (5 * F.K_ro) (26 + 12 * min F.K_on S.N_dh)
      (46000 + 80 * bits F.K_on + 20 * bits F.K_ro + 60 * bits (min F.K_on S.N_dh)) ∧
    GdhLegBnd (fgRecvShadowB S F opk)
      (1733 * F.K_ro + 5000 * F.K_on + 8000 * min F.K_on S.N_dh + 137000)
      (5 * F.K_ro) (22 + 4 * min F.K_on S.N_dh)
      (46000 + 80 * bits F.K_on + 20 * bits F.K_ro + 20 * bits (min F.K_on S.N_dh)) := by
  have _hm : F.K_on.min S.N_dh = min F.K_on S.N_dh := rfl
  have _h1 := @astW_atomicLift_liftBase_gen
  have _h2 := @astW_atomicLift_liftChal_gen
  have _h3 := @astW_q_liftBase
  have _h4 := @astW_q_liftChal
  have _h5 := @astM_atomicSize_liftBase
  have _h6 := @astM_atomicSize_liftChal
  cases opk
  all_goals
    exact
      ⟨liftGdh_bounds_of _ (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast),
       liftGdh_bounds_of _ (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast)⟩

/-! ## §2. Kind-0 Envelopes, Shared Core/Arm Wrappers & Top-Level Projections -/

@[expose] def a1g2Kind0ArmCostBound (S : Setup) (F : AuthKindFuels) : ℕ :=
  1733 * F.K_ro + 9000 * F.K_on + 12000 * min F.K_on S.N_dh + 171000
@[expose] def a1s2Kind0ArmCostBound (S : Setup) (F : AuthKindFuels) : ℕ :=
  1733 * F.K_ro + 15000 * F.K_on + 13000 * min F.K_on S.N_dh + 181000
@[expose] def authKind0ArmSizeBound (S : Setup) (F : AuthKindFuels) : ℕ :=
  105 * bits F.K_on + 25 * bits F.K_ro + 75 * bits (min F.K_on S.N_dh) + 60000

private theorem fgCore_liftGdh1_bnd {a : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqGapDhIface [a] (.prod authRespTy fgSimTy))
    (sigBE : Expr pqAtomicOps Γ .nat) (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (argE : Expr pqAtomicOps (.prod .nat fgAuthShadowAuxTy :: Γ) (embedTy a))
    {cb db pb szb : ℕ} (hBnd : GdhLegBnd c cb db pb szb) :
    ArmBnd (.bind (.ret (.pair sigBE auxE))
      (.bind (liftGdh1 c argE)
        (.ret (.pair (.fst .v0) (.pair (.pair (.snd .v0) (.fst .v1)) (.snd .v1))))))
      (sigBE.cost + auxE.cost + argE.cost + cb + 25) db 0 pb
      (sigBE.size + auxE.size + argE.size + szb + 25) := by
  rcases hBnd with ⟨hc, hd, hs, hp, hsz⟩
  simp only [ArmBnd, liftGdh1_cost, liftGdh1_size, Expr.v0, Expr.v1,
    Comp.cost, Expr.cost, Comp.size, Expr.size, Comp.queries, Nat.zero_add, Nat.add_zero]
  exact ⟨by omega, (liftGdh1_queries c argE _).trans_le hd,
    (liftGdh1_queries c argE _).trans_le hs.le,
    (liftGdh1_queries c argE _).trans_le hp, by omega⟩

private theorem fgCore_liftCs1_bnd {a : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqSigAndDdhIface [a] (.prod authRespTy (.prod fgSimTy .nat)))
    (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (argE : Expr pqAtomicOps (fgAuthShadowAuxTy :: Γ) (embedTy a))
    {cb db sb pb szb : ℕ} (hBnd : SigDdhLegBnd c cb db sb pb szb) :
    ArmBnd (.bind (.ret auxE)
      (.bind (liftCs1 c argE)
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v1)))))
      (auxE.cost + argE.cost + cb + 20) db sb pb
      (auxE.size + argE.size + szb + 20) := by
  rcases hBnd with ⟨hc, hd, hs, hp, hsz⟩
  simp only [ArmBnd, liftCs1_cost, liftCs1_size, Expr.v0, Expr.v1,
    Comp.cost, Expr.cost, Comp.size, Expr.size, Comp.queries, Nat.zero_add, Nat.add_zero]
  exact ⟨by omega, (liftCs1_queries c argE _).trans_le hd,
    (liftCs1_queries c argE _).trans_le hs,
    (liftCs1_queries c argE _).trans_le hp, by omega⟩

/-- Cost bound for the shared `liftGdh1` + `auxPutSessSliceE` core-arm wrapper (reused by `AuthGapDhKHCostOn`). -/
theorem fgCore_liftGdh_sessSlice_cost_le {a : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqGapDhIface [a]
      (.prod authRespTy (.prod fgSimTy
        (.prod (.list seqFgEntryTy) (.prod .nat (.prod (.list seqRootEntryTy) .nat))))))
    (sigBE : Expr pqAtomicOps Γ .nat) (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (argE : Expr pqAtomicOps (.prod .nat fgAuthShadowAuxTy :: Γ) (embedTy a)) {cb : ℕ}
    (hc : (mapComp tlAuthSigDdh (liftGdhComp c)).cost ≤ cb) :
    (Comp.bind (I := pqAuthSigAndDdhIface) (.ret (.pair sigBE auxE))
      (.bind (liftGdh1 c argE)
        (.ret (.pair (.fst .v0) (.pair (.pair (.fst (.snd .v0)) (.fst .v1))
          (auxPutSessSliceE (.snd .v1) (.snd (.snd .v0)))))))).cost ≤
      sigBE.cost + auxE.cost + argE.cost + cb + 95 := by
  simp only [auxPutSessSliceE, fgAuxMkE, auxFgRoAvlE, auxFgRootRoAvlE, auxRawAvlE,
    liftGdh1_cost, Expr.v0, Expr.v1, Comp.cost, Expr.cost]
  omega

private theorem fgCore_liftGdh_sessSlice_bnd {a : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqGapDhIface [a]
      (.prod authRespTy (.prod fgSimTy
        (.prod (.list seqFgEntryTy) (.prod .nat (.prod (.list seqRootEntryTy) .nat))))))
    (sigBE : Expr pqAtomicOps Γ .nat) (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (argE : Expr pqAtomicOps (.prod .nat fgAuthShadowAuxTy :: Γ) (embedTy a))
    {cb db pb szb : ℕ} (hBnd : GdhLegBnd c cb db pb szb) :
    ArmBnd (.bind (.ret (.pair sigBE auxE))
      (.bind (liftGdh1 c argE)
        (.ret (.pair (.fst .v0) (.pair (.pair (.fst (.snd .v0)) (.fst .v1))
          (auxPutSessSliceE (.snd .v1) (.snd (.snd .v0))))))))
      (sigBE.cost + auxE.cost + argE.cost + cb + 95) db 0 pb
      (sigBE.size + auxE.size + argE.size + szb + 100) := by
  rcases hBnd with ⟨hc, hd, hs, hp, hsz⟩
  refine ⟨fgCore_liftGdh_sessSlice_cost_le c sigBE auxE argE hc, ?_, ?_, ?_, ?_⟩
  · simp only [Comp.queries, Nat.zero_add, Nat.add_zero]
    exact (liftGdh1_queries c argE _).trans_le hd
  · simp only [Comp.queries, Nat.zero_add, Nat.add_zero]
    exact (liftGdh1_queries c argE _).trans_le hs.le
  · simp only [Comp.queries, Nat.zero_add, Nat.add_zero]
    exact (liftGdh1_queries c argE _).trans_le hp
  · simp only [auxPutSessSliceE, fgAuxMkE, auxFgRoAvlE, auxFgRootRoAvlE, auxRawAvlE,
      liftGdh1_size, Expr.v0, Expr.v1, Comp.size, Expr.size]
    omega

private theorem armBnd_mono {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    {c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ out} {cb db sb pb szb cb' db' sb' pb' szb' : ℕ}
    (h : ArmBnd c cb db sb pb szb)
    (h1 : cb ≤ cb') (h2 : db ≤ db') (h3 : sb ≤ sb') (h4 : pb ≤ pb') (h5 : szb ≤ szb') :
    ArmBnd c cb' db' sb' pb' szb' :=
  ⟨h.1.trans h1, h.2.1.trans h2, h.2.2.1.trans h3, h.2.2.2.1.trans h4, h.2.2.2.2.trans h5⟩

private theorem fgCore_send_bnd (S : Setup) (F : AuthKindFuels) (opk : Bool) {Γ}
    (paE : Expr pqAtomicOps Γ (embedTy a1gParams2Ty)) (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (sigBE : Expr pqAtomicOps Γ .nat) (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (xE : Expr pqAtomicOps Γ authSendQAtomicTy) :
    ArmBnd (fgCoreArm_send S F opk paE simE sigBE auxE xE)
      (paE.cost + simE.cost + sigBE.cost + auxE.cost + xE.cost +
        1733 * F.K_ro + 8000 * F.K_on + 10000 * min F.K_on S.N_dh + 166150)
      (5 * F.K_ro) 0 (26 + 12 * min F.K_on S.N_dh)
      (paE.size + simE.size + sigBE.size + auxE.size + xE.size +
        46150 + 80 * bits F.K_on + 20 * bits F.K_ro + 60 * bits (min F.K_on S.N_dh)) := by
  refine armBnd_mono
    (fgCore_liftGdh_sessSlice_bnd (fgSend2ShadowC S F opk) sigBE auxE _
      (sess_legs_atomic_bounds S F opk).1) ?_ le_rfl le_rfl le_rfl ?_
  · simp only [auxSessSliceE, auxFgSessE, auxFgCtrE, auxFgRootSessE, auxFgRootCtrE,
      exprRename_cost, Expr.v0, Expr.cost]
    omega
  · simp only [auxSessSliceE, auxFgSessE, auxFgCtrE, auxFgRootSessE, auxFgRootCtrE,
      exprRename_size, Expr.v0, Expr.size]
    omega

private theorem fgCore_recv_bnd (S : Setup) (F : AuthKindFuels) (opk : Bool) {Γ}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy)) (sigBE : Expr pqAtomicOps Γ .nat)
    (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy) (xE : Expr pqAtomicOps Γ authRecvQAtomicTy) :
    ArmBnd (fgCoreArm_recv S F opk simE sigBE auxE xE)
      (simE.cost + sigBE.cost + auxE.cost + xE.cost +
        1733 * F.K_ro + 5000 * F.K_on + 8000 * min F.K_on S.N_dh + 137150)
      (5 * F.K_ro) 0 (22 + 4 * min F.K_on S.N_dh)
      (simE.size + sigBE.size + auxE.size + xE.size +
        46150 + 80 * bits F.K_on + 20 * bits F.K_ro + 20 * bits (min F.K_on S.N_dh)) := by
  refine armBnd_mono
    (fgCore_liftGdh_sessSlice_bnd (fgRecvShadowB S F opk) sigBE auxE _
      (sess_legs_atomic_bounds S F opk).2) ?_ le_rfl le_rfl le_rfl ?_
  · simp only [auxSessSliceE, auxFgSessE, auxFgCtrE, auxFgRootSessE, auxFgRootCtrE,
      exprRename_cost, Expr.v0, Expr.cost]
    omega
  · simp only [auxSessSliceE, auxFgSessE, auxFgCtrE, auxFgRootSessE, auxFgRootCtrE,
      exprRename_size, Expr.v0, Expr.size]
    omega

/-- Cost bound for the `a1s` send-arm frozen-guard + check + delegate wrapper (reused by `AuthGapDhKHCostOn`). -/
theorem a1s_send_wrap_cost_le (F : AuthKindFuels)
    (cChk : Comp pqxdhOps pqSigAndDdhIface [.prod a1sStTy sendQTy] (.sum a1sRS .unit))
    (core : Comp pqAtomicOps pqAuthSigAndDdhIface
      (embedTy .unit :: embedTy (.sum a1sRS .unit) ::
        [authSendQAtomicTy, a1s2ShadowStTy, authQueryAtomicTy]) fgCoreOutTy)
    {chkC cC : ℕ}
    (hChkC : (mapComp tlAuthSigDdh cChk).cost ≤ chkC) (hcC : core.cost ≤ cC) :
    (Comp.ite (I := pqAuthSigAndDdhIface)
      (a1sIsFrozenE (.fst (.v1 : Expr pqAtomicOps
        [authSendQAtomicTy, a1s2ShadowStTy, authQueryAtomicTy] _)))
      (.ret (.pair aNoneAtomicE .v1))
      (.bind (liftCs1 cChk (.pair (.fst .v1) .v0))
        (.caseSum .v0 (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v3))))
          (a1sDelegateCoreArm F .v3 core)))).cost ≤ chkC + cC + 5 * F.K_on + 260 := by
  let Γ0 : List (Ty pqAtomicSig) := [authSendQAtomicTy, a1s2ShadowStTy, authQueryAtomicTy]
  let Γ2 : List (Ty pqAtomicSig) := embedTy .unit :: embedTy (.sum a1sRS .unit) :: Γ0
  have hFrzC := a1sIsFrozenE_cost_le (Γ := Γ0) (.fst .v1)
  have hDelC := a1sDelegateCoreArm_cost_le F (Γ := Γ2) .v3 core
  simp only [aNoneAtomicE, liftCs1_cost, Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v3]
    at hFrzC hDelC ⊢
  omega

private theorem a1s_send_bnd (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    ArmBnd (a1sArm_send S F opk) (a1s2Kind0ArmCostBound S F) (5 * F.K_ro) 2
      (176 + 32 * min F.K_on S.N_dh) (authKind0ArmSizeBound S F) := by
  let Γ0 : List (Ty pqAtomicSig) := [authSendQAtomicTy, a1s2ShadowStTy, authQueryAtomicTy]
  let Γ2 : List (Ty pqAtomicSig) := embedTy .unit :: embedTy (.sum a1sRS .unit) :: Γ0
  rcases a1sSendCheckLegC_atomic_bounds S F with ⟨hChkC, hChkD, hChkSg, hChkP, hChkS⟩
  have hFrzS := a1sIsFrozenE_size_le (Γ := Γ0) (.fst .v1)
  have hPaC := a1sCaseAPa2AtomicE_cost_le (Γ := Γ2) (.fst .v3)
  have hPaS := a1sCaseAPa2AtomicE_size_le (Γ := Γ2) (.fst .v3)
  let core := fgCoreArm_send S F opk (Γ := Γ2) (a1sCaseAPa2AtomicE (.fst .v3))
    (a1sSimAtomicE (.fst .v3)) (a1sSigBAtomicE (.fst .v3)) (.snd .v3) .v2
  rcases fgCore_send_bnd S F opk (Γ := Γ2) (a1sCaseAPa2AtomicE (.fst .v3))
    (a1sSimAtomicE (.fst .v3)) (a1sSigBAtomicE (.fst .v3)) (.snd .v3) .v2 with
    ⟨hcC, hcD, hcSg, hcP, hcS⟩
  have hDelS := a1sDelegateCoreArm_size_le F (Γ := Γ2) .v3 core
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine (a1s_send_wrap_cost_le F (a1sSendCheckLegC S F) core hChkC hcC).trans ?_
    simp only [a1s2Kind0ArmCostBound, a1sSimAtomicE, a1sSigBAtomicE, Expr.v2, Expr.v3, Expr.cost]
      at hPaC ⊢
    omega
  · simp only [a1sArm_send, Comp.queries, Nat.zero_max]
    exact (Nat.add_le_add ((liftCs1_queries _ _ _).trans_le hChkD.le)
      ((a1sDelegateCoreArm_queries F .v3 core _).trans_le hcD)).trans (by omega)
  · simp only [a1sArm_send, Comp.queries, Nat.zero_max]
    exact (Nat.add_le_add ((liftCs1_queries _ _ _).trans_le hChkSg.le)
      ((a1sDelegateCoreArm_queries F .v3 core _).trans_le hcSg)).trans (by omega)
  · simp only [a1sArm_send, Comp.queries, Nat.zero_max]
    exact (Nat.add_le_add ((liftCs1_queries _ _ _).trans_le hChkP)
      ((a1sDelegateCoreArm_queries F .v3 core _).trans_le hcP)).trans (by omega)
  · dsimp only [core] at hDelS
    simp only [a1sArm_send, authKind0ArmSizeBound, aNoneAtomicE, liftCs1_size,
      a1sSimAtomicE, a1sSigBAtomicE, Comp.size, Expr.size, Expr.v0, Expr.v1, Expr.v2, Expr.v3]
      at hFrzS hPaS hcS hDelS ⊢
    omega

private theorem a1g_simArm_bnd (F : AuthKindFuels) {q : Ty pqSig}
    (c : Comp pqxdhOps pqGapDhIface [.prod fgSimTy q] (.prod authRespTy fgSimTy))
    {cb pb szb cb' : ℕ} (hLeg : GdhLegBnd c cb 0 pb szb)
    (hC : 5 * F.K_on + cb + 101 ≤ cb') (hP : pb ≤ 4)
    (hS : bits F.K_on + szb + 117 ≤ 22 * bits F.K_on + 15000) :
    ArmBnd (Γ := [embedTy q, a1g2ShadowStTy, authQueryAtomicTy])
      (a1gWrapCoreArm F .v1 (.bind (.ret (.pair (.snd (.fst .v1)) (.snd .v1)))
        (.bind (liftGdh1 c (.pair (exprRename Var.succ (.snd (.fst (.fst .v1))))
          (exprRename Var.succ .v0)))
          (.ret (.pair (.fst .v0) (.pair (.pair (.snd .v0) (.fst .v1)) (.snd .v1)))))))
      cb' (5 * F.K_ro) 2 4 (22 * bits F.K_on + 15000) := by
  refine a1gWrap_bnd F _ (fgCore_liftGdh1_bnd c _ _ _ hLeg) ?_ (Nat.zero_le _) (Nat.zero_le _) hP ?_
  · simp only [exprRename_cost, Expr.v0, Expr.v1, Expr.cost]
    omega
  · simp only [exprRename_size, Expr.v0, Expr.v1, Expr.size]
    omega

private theorem a1s_simArm_bnd (F : AuthKindFuels) {q : Ty pqSig}
    (c : Comp pqxdhOps pqGapDhIface [.prod fgSimTy q] (.prod authRespTy fgSimTy))
    {cb pb szb cb' : ℕ} (hLeg : GdhLegBnd c cb 0 pb szb)
    (hC : 5 * F.K_on + cb + 185 ≤ cb') (hP : pb ≤ 4)
    (hS : bits F.K_on + szb + 205 ≤ 22 * bits F.K_on + 15000) :
    ArmBnd (Γ := [embedTy q, a1s2ShadowStTy, authQueryAtomicTy])
      (a1sWrapNonSendArm F .v1 (.bind (.ret (.pair (a1sSigBAtomicE (.fst .v1)) (.snd .v1)))
        (.bind (liftGdh1 c (.pair (exprRename Var.succ (a1sSimAtomicE (.fst .v1)))
          (exprRename Var.succ .v0)))
          (.ret (.pair (.fst .v0) (.pair (.pair (.snd .v0) (.fst .v1)) (.snd .v1)))))))
      cb' (5 * F.K_ro) 2 4 (22 * bits F.K_on + 15000) := by
  refine a1sWrap_bnd F _ (fgCore_liftGdh1_bnd c _ _ _ hLeg) ?_ (Nat.zero_le _) (Nat.zero_le _) hP ?_
  · simp only [a1sSimAtomicE, a1sSigBAtomicE, exprRename_cost, Expr.v0, Expr.v1, Expr.cost]
    omega
  · simp only [a1sSimAtomicE, a1sSigBAtomicE, exprRename_size, Expr.v0, Expr.v1, Expr.size]
    omega

private theorem a1g_initPrin (F : AuthKindFuels) :
    ArmBnd (a1gArm_initPrin F) (1200 + 35 * F.K_on) (5 * F.K_ro) 2 4 (22 * bits F.K_on + 15000) := by
  refine a1gWrap_bnd F _
    (fgCore_liftGdh1_bnd (a1gInitPrin2LegC F) _ _ _ (base_legs_atomic_bounds F).1)
    ?_ (Nat.zero_le _) (Nat.zero_le _) (by omega) ?_
  · simp only [exprRename_cost, Expr.v0, Expr.v1, Expr.cost]
    omega
  · simp only [exprRename_size, Expr.v0, Expr.v1, Expr.size]
    omega

private theorem a1g_corrupt (F : AuthKindFuels) :
    ArmBnd (a1gArm_corrupt F) (1400 + 105 * F.K_on) (5 * F.K_ro) 2 4 (22 * bits F.K_on + 15000) :=
  a1g_simArm_bnd F (fgCorruptLegC F) (base_legs_atomic_bounds F).2.1
    (by omega) (Nat.zero_le _) (by omega)

private theorem a1g_genSPK (F : AuthKindFuels) :
    ArmBnd (a1gArm_genSPK F) (14700 + 105 * F.K_on) (5 * F.K_ro) 2 4 (42 * bits F.K_on + 15000) := by
  refine a1gWrap_bnd F _
    (fgCore_liftCs1_bnd (a1gGenSpk2LegC F) _ _ (base_legs_atomic_bounds F).2.2.2.2)
    ?_ (Nat.zero_le _) le_rfl le_rfl ?_
  · simp only [exprRename_cost, Expr.v0, Expr.v1, Expr.cost]
    omega
  · simp only [exprRename_size, Expr.v0, Expr.v1, Expr.size]
    omega

private theorem a1g_genOPK (F : AuthKindFuels) :
    ArmBnd (a1gArm_genOPK F) (1400 + 55 * F.K_on) (5 * F.K_ro) 2 4 (22 * bits F.K_on + 15000) :=
  a1g_simArm_bnd F (fgGenOpkLegC F) (base_legs_atomic_bounds F).2.2.1
    (by omega) (by omega) (by omega)

private theorem a1g_revealDh (F : AuthKindFuels) :
    ArmBnd (a1gArm_revealDh F) (200 + 5 * F.K_on) (5 * F.K_ro) 2 4 (22 * bits F.K_on + 15000) := by
  have hCore : ArmBnd (fgCoreArm_revealDh
      (Γ := [.unit, a1g2ShadowStTy, authQueryAtomicTy])
      (.snd (.fst (.fst .v1))) (.snd (.fst .v1)) (.snd .v1)) 30 0 0 0 30 := by
    simp only [ArmBnd, fgCoreArm_revealDh, aNoneAtomicE, Comp.cost, Comp.size, Comp.queries,
      Expr.cost, Expr.size, Expr.v1]
    exact ⟨by omega, le_rfl, le_rfl, le_rfl, by omega⟩
  exact a1gWrap_bnd (qTy := .unit) F _ hCore
    (by omega) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (by omega)

private theorem a1g_registerKey (F : AuthKindFuels) :
    ArmBnd (a1gArm_registerKey F) (1200 + 5 * F.K_on) (5 * F.K_ro) 2 4 (22 * bits F.K_on + 15000) :=
  a1g_simArm_bnd F fgRegisterLegC (base_legs_atomic_bounds F).2.2.2.1
    (by omega) (by omega) (by omega)

private theorem a1g_send (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    ArmBnd (a1gArm_send S F opk) (a1g2Kind0ArmCostBound S F) (5 * F.K_ro) 2
      (174 + 30 * min F.K_on S.N_dh) (authKind0ArmSizeBound S F) := by
  refine a1gWrap_bnd F _ (fgCore_send_bnd S F opk _ _ _ _ _)
    ?_ le_rfl (Nat.zero_le _) (by omega) ?_
  · dsimp only [a1g2Kind0ArmCostBound, Expr.v0, Expr.v1, Expr.cost]
    omega
  · dsimp only [authKind0ArmSizeBound, Expr.v0, Expr.v1, Expr.size]
    omega

private theorem a1g_recv (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    ArmBnd (a1gArm_recv S F opk) (a1g2Kind0ArmCostBound S F) (5 * F.K_ro) 2
      (174 + 30 * min F.K_on S.N_dh) (authKind0ArmSizeBound S F) := by
  refine a1gWrap_bnd F _ (fgCore_recv_bnd S F opk _ _ _ _)
    ?_ le_rfl (Nat.zero_le _) (by omega) ?_
  · dsimp only [a1g2Kind0ArmCostBound, Expr.v0, Expr.v1, Expr.cost]
    omega
  · dsimp only [authKind0ArmSizeBound, Expr.v0, Expr.v1, Expr.size]
    omega

private theorem a1s_initPrin (F : AuthKindFuels) :
    ArmBnd (a1sArm_initPrin F) (1300 + 35 * F.K_on) (5 * F.K_ro) 2 4 (22 * bits F.K_on + 15000) := by
  have hPaC := a1sCaseAPa2AtomicE_cost_le (Γ := [.nat, a1s2ShadowStTy, authQueryAtomicTy]) (.fst .v1)
  have hPaS := a1sCaseAPa2AtomicE_size_le (Γ := [.nat, a1s2ShadowStTy, authQueryAtomicTy]) (.fst .v1)
  refine a1sWrap_bnd F _
    (fgCore_liftGdh1_bnd (a1gInitPrin2LegC F) _ _ _ (base_legs_atomic_bounds F).1)
    ?_ (Nat.zero_le _) (Nat.zero_le _) (by omega) ?_
  · simp only [a1sSimAtomicE, a1sSigBAtomicE, exprRename_cost, Expr.v0, Expr.v1, Expr.cost]
      at hPaC ⊢
    omega
  · simp only [a1sSimAtomicE, a1sSigBAtomicE, exprRename_size, Expr.v0, Expr.v1, Expr.size]
      at hPaS ⊢
    omega

private theorem a1s_corrupt (F : AuthKindFuels) :
    ArmBnd (a1sArm_corrupt F) (1500 + 105 * F.K_on) (5 * F.K_ro) 2 4 (22 * bits F.K_on + 15000) :=
  a1s_simArm_bnd F (fgCorruptLegC F) (base_legs_atomic_bounds F).2.1
    (by omega) (Nat.zero_le _) (by omega)

private theorem a1s_genSPK (F : AuthKindFuels) :
    ArmBnd (a1sArm_genSPK F) (14800 + 105 * F.K_on) (5 * F.K_ro) 2 4 (42 * bits F.K_on + 15000) := by
  have hPaC := a1sCaseAPa2AtomicE_cost_le
    (Γ := [.prod .nat .nat, a1s2ShadowStTy, authQueryAtomicTy]) (.fst .v1)
  have hPaS := a1sCaseAPa2AtomicE_size_le
    (Γ := [.prod .nat .nat, a1s2ShadowStTy, authQueryAtomicTy]) (.fst .v1)
  refine a1sWrap_bnd F _
    (fgCore_liftCs1_bnd (a1gGenSpk2LegC F) _ _ (base_legs_atomic_bounds F).2.2.2.2)
    ?_ (Nat.zero_le _) le_rfl le_rfl ?_
  · simp only [a1sSimAtomicE, a1sSigBAtomicE, exprRename_cost, Expr.v0, Expr.v1, Expr.cost]
      at hPaC ⊢
    omega
  · simp only [a1sSimAtomicE, a1sSigBAtomicE, exprRename_size, Expr.v0, Expr.v1, Expr.size]
      at hPaS ⊢
    omega

private theorem a1s_genOPK (F : AuthKindFuels) :
    ArmBnd (a1sArm_genOPK F) (1500 + 55 * F.K_on) (5 * F.K_ro) 2 4 (22 * bits F.K_on + 15000) :=
  a1s_simArm_bnd F (fgGenOpkLegC F) (base_legs_atomic_bounds F).2.2.1
    (by omega) (by omega) (by omega)

private theorem a1s_revealDh (F : AuthKindFuels) :
    ArmBnd (a1sArm_revealDh F) (250 + 5 * F.K_on) (5 * F.K_ro) 2 4 (22 * bits F.K_on + 15000) := by
  have hCore : ArmBnd (fgCoreArm_revealDh
      (Γ := [.unit, a1s2ShadowStTy, authQueryAtomicTy])
      (a1sSimAtomicE (.fst .v1)) (a1sSigBAtomicE (.fst .v1)) (.snd .v1)) 40 0 0 0 40 := by
    simp only [ArmBnd, fgCoreArm_revealDh, aNoneAtomicE, a1sSimAtomicE, a1sSigBAtomicE,
      Comp.cost, Comp.size, Comp.queries, Expr.cost, Expr.size, Expr.v1]
    exact ⟨by omega, le_rfl, le_rfl, le_rfl, by omega⟩
  exact a1sWrap_bnd (qTy := .unit) F _ hCore
    (by omega) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (by omega)

private theorem a1s_registerKey (F : AuthKindFuels) :
    ArmBnd (a1sArm_registerKey F) (1300 + 5 * F.K_on) (5 * F.K_ro) 2 4 (22 * bits F.K_on + 15000) :=
  a1s_simArm_bnd F fgRegisterLegC (base_legs_atomic_bounds F).2.2.2.1
    (by omega) (by omega) (by omega)

private theorem a1s_recv (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    ArmBnd (a1sArm_recv S F opk) (a1s2Kind0ArmCostBound S F) (5 * F.K_ro) 2
      (176 + 32 * min F.K_on S.N_dh) (authKind0ArmSizeBound S F) := by
  refine a1sWrap_bnd F _ (fgCore_recv_bnd S F opk _ _ _ _)
    ?_ le_rfl (Nat.zero_le _) (by omega) ?_
  · dsimp only [a1s2Kind0ArmCostBound, a1sSimAtomicE, a1sSigBAtomicE, Expr.v0, Expr.v1, Expr.cost]
    omega
  · dsimp only [authKind0ArmSizeBound, a1sSimAtomicE, a1sSigBAtomicE, Expr.v0, Expr.v1, Expr.size]
    omega

/-- Bundled `ArmBnd` certificates for all 10 online arms of `a1g2KindProg`
(reused by `AuthGapDhKCost`). -/
theorem a1gOnlineArmBnds (S : Setup) (F : AuthKindFuels) :
    ArmBnd (a1gArm_initPrin F) (1200 + 35 * F.K_on) (5 * F.K_ro) 2 4 (22 * bits F.K_on + 15000) ∧
    ArmBnd (a1gArm_corrupt F) (1400 + 105 * F.K_on) (5 * F.K_ro) 2 4 (22 * bits F.K_on + 15000) ∧
    ArmBnd (a1gArm_genSPK F) (14700 + 105 * F.K_on) (5 * F.K_ro) 2 4 (42 * bits F.K_on + 15000) ∧
    ArmBnd (a1gArm_genOPK F) (1400 + 55 * F.K_on) (5 * F.K_ro) 2 4 (22 * bits F.K_on + 15000) ∧
    ArmBnd (a1gArm_send S F true) (a1g2Kind0ArmCostBound S F) (5 * F.K_ro) 2
      (174 + 30 * min F.K_on S.N_dh) (authKind0ArmSizeBound S F) ∧
    ArmBnd (a1gArm_send S F false) (a1g2Kind0ArmCostBound S F) (5 * F.K_ro) 2
      (174 + 30 * min F.K_on S.N_dh) (authKind0ArmSizeBound S F) ∧
    ArmBnd (a1gArm_recv S F true) (a1g2Kind0ArmCostBound S F) (5 * F.K_ro) 2
      (174 + 30 * min F.K_on S.N_dh) (authKind0ArmSizeBound S F) ∧
    ArmBnd (a1gArm_recv S F false) (a1g2Kind0ArmCostBound S F) (5 * F.K_ro) 2
      (174 + 30 * min F.K_on S.N_dh) (authKind0ArmSizeBound S F) ∧
    ArmBnd (a1gArm_revealDh F) (200 + 5 * F.K_on) (5 * F.K_ro) 2 4 (22 * bits F.K_on + 15000) ∧
    ArmBnd (a1gArm_registerKey F) (1200 + 5 * F.K_on) (5 * F.K_ro) 2 4 (22 * bits F.K_on + 15000) :=
  ⟨a1g_initPrin F, a1g_corrupt F, a1g_genSPK F, a1g_genOPK F,
   a1g_send S F true, a1g_send S F false, a1g_recv S F true, a1g_recv S F false,
   a1g_revealDh F, a1g_registerKey F⟩

/-- Bundled `ArmBnd` certificates for all 10 online arms of `a1s2KindProg`
(reused by `AuthGapDhKCost`). -/
theorem a1sOnlineArmBnds (S : Setup) (F : AuthKindFuels) :
    ArmBnd (a1sArm_initPrin F) (1300 + 35 * F.K_on) (5 * F.K_ro) 2 4 (22 * bits F.K_on + 15000) ∧
    ArmBnd (a1sArm_corrupt F) (1500 + 105 * F.K_on) (5 * F.K_ro) 2 4 (22 * bits F.K_on + 15000) ∧
    ArmBnd (a1sArm_genSPK F) (14800 + 105 * F.K_on) (5 * F.K_ro) 2 4 (42 * bits F.K_on + 15000) ∧
    ArmBnd (a1sArm_genOPK F) (1500 + 55 * F.K_on) (5 * F.K_ro) 2 4 (22 * bits F.K_on + 15000) ∧
    ArmBnd (a1sArm_send S F true) (a1s2Kind0ArmCostBound S F) (5 * F.K_ro) 2
      (176 + 32 * min F.K_on S.N_dh) (authKind0ArmSizeBound S F) ∧
    ArmBnd (a1sArm_send S F false) (a1s2Kind0ArmCostBound S F) (5 * F.K_ro) 2
      (176 + 32 * min F.K_on S.N_dh) (authKind0ArmSizeBound S F) ∧
    ArmBnd (a1sArm_recv S F true) (a1s2Kind0ArmCostBound S F) (5 * F.K_ro) 2
      (176 + 32 * min F.K_on S.N_dh) (authKind0ArmSizeBound S F) ∧
    ArmBnd (a1sArm_recv S F false) (a1s2Kind0ArmCostBound S F) (5 * F.K_ro) 2
      (176 + 32 * min F.K_on S.N_dh) (authKind0ArmSizeBound S F) ∧
    ArmBnd (a1sArm_revealDh F) (250 + 5 * F.K_on) (5 * F.K_ro) 2 4 (22 * bits F.K_on + 15000) ∧
    ArmBnd (a1sArm_registerKey F) (1300 + 5 * F.K_on) (5 * F.K_ro) 2 4 (22 * bits F.K_on + 15000) :=
  ⟨a1s_initPrin F, a1s_corrupt F, a1s_genSPK F, a1s_genOPK F,
   a1s_send_bnd S F true, a1s_send_bnd S F false, a1s_recv S F true, a1s_recv S F false,
   a1s_revealDh F, a1s_registerKey F⟩

theorem a1gArm_initPrin_cost_le (S : Setup) (F : AuthKindFuels) : (a1gArm_initPrin F).cost ≤ a1g2Kind0ArmCostBound S F := (a1g_initPrin F).1.trans (by dsimp [a1g2Kind0ArmCostBound]; omega)
theorem a1gArm_initPrin_ddh_le (F : AuthKindFuels) : (a1gArm_initPrin F).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 5 * F.K_ro := (a1g_initPrin F).2.1
theorem a1gArm_initPrin_sig_le (F : AuthKindFuels) : (a1gArm_initPrin F).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight ≤ 2 := (a1g_initPrin F).2.2.1
theorem a1gArm_initPrin_prim_le (S : Setup) (F : AuthKindFuels) : (a1gArm_initPrin F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 174 + 30 * min F.K_on S.N_dh := (a1g_initPrin F).2.2.2.1.trans (by omega)
theorem a1gArm_initPrin_size_sharp_le (F : AuthKindFuels) : (a1gArm_initPrin F).size ≤ 22 * bits F.K_on + 15000 := (a1g_initPrin F).2.2.2.2
theorem a1gArm_initPrin_size_le (S : Setup) (F : AuthKindFuels) : (a1gArm_initPrin F).size ≤ authKind0ArmSizeBound S F := (a1g_initPrin F).2.2.2.2.trans (by dsimp [authKind0ArmSizeBound]; omega)
theorem a1gArm_corrupt_cost_le (S : Setup) (F : AuthKindFuels) : (a1gArm_corrupt F).cost ≤ a1g2Kind0ArmCostBound S F := (a1g_corrupt F).1.trans (by dsimp [a1g2Kind0ArmCostBound]; omega)
theorem a1gArm_corrupt_ddh_le (F : AuthKindFuels) : (a1gArm_corrupt F).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 5 * F.K_ro := (a1g_corrupt F).2.1
theorem a1gArm_corrupt_sig_le (F : AuthKindFuels) : (a1gArm_corrupt F).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight ≤ 2 := (a1g_corrupt F).2.2.1
theorem a1gArm_corrupt_prim_le (S : Setup) (F : AuthKindFuels) : (a1gArm_corrupt F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 174 + 30 * min F.K_on S.N_dh := (a1g_corrupt F).2.2.2.1.trans (by omega)
theorem a1gArm_corrupt_size_sharp_le (F : AuthKindFuels) : (a1gArm_corrupt F).size ≤ 22 * bits F.K_on + 15000 := (a1g_corrupt F).2.2.2.2
theorem a1gArm_corrupt_size_le (S : Setup) (F : AuthKindFuels) : (a1gArm_corrupt F).size ≤ authKind0ArmSizeBound S F := (a1g_corrupt F).2.2.2.2.trans (by dsimp [authKind0ArmSizeBound]; omega)
theorem a1gArm_genSPK_cost_le (S : Setup) (F : AuthKindFuels) : (a1gArm_genSPK F).cost ≤ a1g2Kind0ArmCostBound S F := (a1g_genSPK F).1.trans (by dsimp [a1g2Kind0ArmCostBound]; omega)
theorem a1gArm_genSPK_ddh_le (F : AuthKindFuels) : (a1gArm_genSPK F).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 5 * F.K_ro := (a1g_genSPK F).2.1
theorem a1gArm_genSPK_sig_le (F : AuthKindFuels) : (a1gArm_genSPK F).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight ≤ 2 := (a1g_genSPK F).2.2.1
theorem a1gArm_genSPK_prim_le (S : Setup) (F : AuthKindFuels) : (a1gArm_genSPK F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 174 + 30 * min F.K_on S.N_dh := (a1g_genSPK F).2.2.2.1.trans (by omega)
theorem a1gArm_genSPK_size_sharp_le (F : AuthKindFuels) : (a1gArm_genSPK F).size ≤ 42 * bits F.K_on + 15000 := (a1g_genSPK F).2.2.2.2
theorem a1gArm_genSPK_size_le (S : Setup) (F : AuthKindFuels) : (a1gArm_genSPK F).size ≤ authKind0ArmSizeBound S F := (a1g_genSPK F).2.2.2.2.trans (by dsimp [authKind0ArmSizeBound]; omega)
theorem a1gArm_genOPK_cost_le (S : Setup) (F : AuthKindFuels) : (a1gArm_genOPK F).cost ≤ a1g2Kind0ArmCostBound S F := (a1g_genOPK F).1.trans (by dsimp [a1g2Kind0ArmCostBound]; omega)
theorem a1gArm_genOPK_ddh_le (F : AuthKindFuels) : (a1gArm_genOPK F).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 5 * F.K_ro := (a1g_genOPK F).2.1
theorem a1gArm_genOPK_sig_le (F : AuthKindFuels) : (a1gArm_genOPK F).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight ≤ 2 := (a1g_genOPK F).2.2.1
theorem a1gArm_genOPK_prim_le (S : Setup) (F : AuthKindFuels) : (a1gArm_genOPK F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 174 + 30 * min F.K_on S.N_dh := (a1g_genOPK F).2.2.2.1.trans (by omega)
theorem a1gArm_genOPK_size_sharp_le (F : AuthKindFuels) : (a1gArm_genOPK F).size ≤ 22 * bits F.K_on + 15000 := (a1g_genOPK F).2.2.2.2
theorem a1gArm_genOPK_size_le (S : Setup) (F : AuthKindFuels) : (a1gArm_genOPK F).size ≤ authKind0ArmSizeBound S F := (a1g_genOPK F).2.2.2.2.trans (by dsimp [authKind0ArmSizeBound]; omega)
theorem a1gArm_send_cost_le (S : Setup) (F : AuthKindFuels) (opk : Bool) : (a1gArm_send S F opk).cost ≤ a1g2Kind0ArmCostBound S F := (a1g_send S F opk).1
theorem a1gArm_send_ddh_le (S : Setup) (F : AuthKindFuels) (opk : Bool) : (a1gArm_send S F opk).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 5 * F.K_ro := (a1g_send S F opk).2.1
theorem a1gArm_send_sig_le (S : Setup) (F : AuthKindFuels) (opk : Bool) : (a1gArm_send S F opk).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight ≤ 2 := (a1g_send S F opk).2.2.1
theorem a1gArm_send_prim_le (S : Setup) (F : AuthKindFuels) (opk : Bool) : (a1gArm_send S F opk).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 174 + 30 * min F.K_on S.N_dh := (a1g_send S F opk).2.2.2.1
theorem a1gArm_send_size_le (S : Setup) (F : AuthKindFuels) (opk : Bool) : (a1gArm_send S F opk).size ≤ authKind0ArmSizeBound S F := (a1g_send S F opk).2.2.2.2
theorem a1gArm_recv_cost_le (S : Setup) (F : AuthKindFuels) (opk : Bool) : (a1gArm_recv S F opk).cost ≤ a1g2Kind0ArmCostBound S F := (a1g_recv S F opk).1
theorem a1gArm_recv_ddh_le (S : Setup) (F : AuthKindFuels) (opk : Bool) : (a1gArm_recv S F opk).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 5 * F.K_ro := (a1g_recv S F opk).2.1
theorem a1gArm_recv_sig_le (S : Setup) (F : AuthKindFuels) (opk : Bool) : (a1gArm_recv S F opk).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight ≤ 2 := (a1g_recv S F opk).2.2.1
theorem a1gArm_recv_prim_le (S : Setup) (F : AuthKindFuels) (opk : Bool) : (a1gArm_recv S F opk).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 174 + 30 * min F.K_on S.N_dh := (a1g_recv S F opk).2.2.2.1
theorem a1gArm_recv_size_le (S : Setup) (F : AuthKindFuels) (opk : Bool) : (a1gArm_recv S F opk).size ≤ authKind0ArmSizeBound S F := (a1g_recv S F opk).2.2.2.2
theorem a1gArm_revealDh_cost_le (S : Setup) (F : AuthKindFuels) : (a1gArm_revealDh F).cost ≤ a1g2Kind0ArmCostBound S F := (a1g_revealDh F).1.trans (by dsimp [a1g2Kind0ArmCostBound]; omega)
theorem a1gArm_revealDh_ddh_le (F : AuthKindFuels) : (a1gArm_revealDh F).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 5 * F.K_ro := (a1g_revealDh F).2.1
theorem a1gArm_revealDh_sig_le (F : AuthKindFuels) : (a1gArm_revealDh F).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight ≤ 2 := (a1g_revealDh F).2.2.1
theorem a1gArm_revealDh_prim_le (S : Setup) (F : AuthKindFuels) : (a1gArm_revealDh F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 174 + 30 * min F.K_on S.N_dh := (a1g_revealDh F).2.2.2.1.trans (by omega)
theorem a1gArm_revealDh_size_sharp_le (F : AuthKindFuels) : (a1gArm_revealDh F).size ≤ 22 * bits F.K_on + 15000 := (a1g_revealDh F).2.2.2.2
theorem a1gArm_revealDh_size_le (S : Setup) (F : AuthKindFuels) : (a1gArm_revealDh F).size ≤ authKind0ArmSizeBound S F := (a1g_revealDh F).2.2.2.2.trans (by dsimp [authKind0ArmSizeBound]; omega)
theorem a1gArm_registerKey_cost_le (S : Setup) (F : AuthKindFuels) : (a1gArm_registerKey F).cost ≤ a1g2Kind0ArmCostBound S F := (a1g_registerKey F).1.trans (by dsimp [a1g2Kind0ArmCostBound]; omega)
theorem a1gArm_registerKey_ddh_le (F : AuthKindFuels) : (a1gArm_registerKey F).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 5 * F.K_ro := (a1g_registerKey F).2.1
theorem a1gArm_registerKey_sig_le (F : AuthKindFuels) : (a1gArm_registerKey F).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight ≤ 2 := (a1g_registerKey F).2.2.1
theorem a1gArm_registerKey_prim_le (S : Setup) (F : AuthKindFuels) : (a1gArm_registerKey F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 174 + 30 * min F.K_on S.N_dh := (a1g_registerKey F).2.2.2.1.trans (by omega)
theorem a1gArm_registerKey_size_sharp_le (F : AuthKindFuels) : (a1gArm_registerKey F).size ≤ 22 * bits F.K_on + 15000 := (a1g_registerKey F).2.2.2.2
theorem a1gArm_registerKey_size_le (S : Setup) (F : AuthKindFuels) : (a1gArm_registerKey F).size ≤ authKind0ArmSizeBound S F := (a1g_registerKey F).2.2.2.2.trans (by dsimp [authKind0ArmSizeBound]; omega)

theorem a1sArm_initPrin_cost_le (S : Setup) (F : AuthKindFuels) : (a1sArm_initPrin F).cost ≤ a1s2Kind0ArmCostBound S F := (a1s_initPrin F).1.trans (by dsimp [a1s2Kind0ArmCostBound]; omega)
theorem a1sArm_initPrin_ddh_le (F : AuthKindFuels) : (a1sArm_initPrin F).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 5 * F.K_ro := (a1s_initPrin F).2.1
theorem a1sArm_initPrin_sig_le (F : AuthKindFuels) : (a1sArm_initPrin F).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight ≤ 2 := (a1s_initPrin F).2.2.1
theorem a1sArm_initPrin_prim_le (S : Setup) (F : AuthKindFuels) : (a1sArm_initPrin F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 176 + 32 * min F.K_on S.N_dh := (a1s_initPrin F).2.2.2.1.trans (by omega)
theorem a1sArm_initPrin_size_sharp_le (F : AuthKindFuels) : (a1sArm_initPrin F).size ≤ 22 * bits F.K_on + 15000 := (a1s_initPrin F).2.2.2.2
theorem a1sArm_initPrin_size_le (S : Setup) (F : AuthKindFuels) : (a1sArm_initPrin F).size ≤ authKind0ArmSizeBound S F := (a1s_initPrin F).2.2.2.2.trans (by dsimp [authKind0ArmSizeBound]; omega)
theorem a1sArm_corrupt_cost_le (S : Setup) (F : AuthKindFuels) : (a1sArm_corrupt F).cost ≤ a1s2Kind0ArmCostBound S F := (a1s_corrupt F).1.trans (by dsimp [a1s2Kind0ArmCostBound]; omega)
theorem a1sArm_corrupt_ddh_le (F : AuthKindFuels) : (a1sArm_corrupt F).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 5 * F.K_ro := (a1s_corrupt F).2.1
theorem a1sArm_corrupt_sig_le (F : AuthKindFuels) : (a1sArm_corrupt F).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight ≤ 2 := (a1s_corrupt F).2.2.1
theorem a1sArm_corrupt_prim_le (S : Setup) (F : AuthKindFuels) : (a1sArm_corrupt F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 176 + 32 * min F.K_on S.N_dh := (a1s_corrupt F).2.2.2.1.trans (by omega)
theorem a1sArm_corrupt_size_sharp_le (F : AuthKindFuels) : (a1sArm_corrupt F).size ≤ 22 * bits F.K_on + 15000 := (a1s_corrupt F).2.2.2.2
theorem a1sArm_corrupt_size_le (S : Setup) (F : AuthKindFuels) : (a1sArm_corrupt F).size ≤ authKind0ArmSizeBound S F := (a1s_corrupt F).2.2.2.2.trans (by dsimp [authKind0ArmSizeBound]; omega)
theorem a1sArm_genSPK_cost_le (S : Setup) (F : AuthKindFuels) : (a1sArm_genSPK F).cost ≤ a1s2Kind0ArmCostBound S F := (a1s_genSPK F).1.trans (by dsimp [a1s2Kind0ArmCostBound]; omega)
theorem a1sArm_genSPK_ddh_le (F : AuthKindFuels) : (a1sArm_genSPK F).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 5 * F.K_ro := (a1s_genSPK F).2.1
theorem a1sArm_genSPK_sig_le (F : AuthKindFuels) : (a1sArm_genSPK F).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight ≤ 2 := (a1s_genSPK F).2.2.1
theorem a1sArm_genSPK_prim_le (S : Setup) (F : AuthKindFuels) : (a1sArm_genSPK F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 176 + 32 * min F.K_on S.N_dh := (a1s_genSPK F).2.2.2.1.trans (by omega)
theorem a1sArm_genSPK_size_sharp_le (F : AuthKindFuels) : (a1sArm_genSPK F).size ≤ 42 * bits F.K_on + 15000 := (a1s_genSPK F).2.2.2.2
theorem a1sArm_genSPK_size_le (S : Setup) (F : AuthKindFuels) : (a1sArm_genSPK F).size ≤ authKind0ArmSizeBound S F := (a1s_genSPK F).2.2.2.2.trans (by dsimp [authKind0ArmSizeBound]; omega)
theorem a1sArm_genOPK_cost_le (S : Setup) (F : AuthKindFuels) : (a1sArm_genOPK F).cost ≤ a1s2Kind0ArmCostBound S F := (a1s_genOPK F).1.trans (by dsimp [a1s2Kind0ArmCostBound]; omega)
theorem a1sArm_genOPK_ddh_le (F : AuthKindFuels) : (a1sArm_genOPK F).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 5 * F.K_ro := (a1s_genOPK F).2.1
theorem a1sArm_genOPK_sig_le (F : AuthKindFuels) : (a1sArm_genOPK F).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight ≤ 2 := (a1s_genOPK F).2.2.1
theorem a1sArm_genOPK_prim_le (S : Setup) (F : AuthKindFuels) : (a1sArm_genOPK F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 176 + 32 * min F.K_on S.N_dh := (a1s_genOPK F).2.2.2.1.trans (by omega)
theorem a1sArm_genOPK_size_sharp_le (F : AuthKindFuels) : (a1sArm_genOPK F).size ≤ 22 * bits F.K_on + 15000 := (a1s_genOPK F).2.2.2.2
theorem a1sArm_genOPK_size_le (S : Setup) (F : AuthKindFuels) : (a1sArm_genOPK F).size ≤ authKind0ArmSizeBound S F := (a1s_genOPK F).2.2.2.2.trans (by dsimp [authKind0ArmSizeBound]; omega)
theorem a1sArm_send_cost_le (S : Setup) (F : AuthKindFuels) (opk : Bool) : (a1sArm_send S F opk).cost ≤ a1s2Kind0ArmCostBound S F := (a1s_send_bnd S F opk).1
theorem a1sArm_send_ddh_le (S : Setup) (F : AuthKindFuels) (opk : Bool) : (a1sArm_send S F opk).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 5 * F.K_ro := (a1s_send_bnd S F opk).2.1
theorem a1sArm_send_sig_le (S : Setup) (F : AuthKindFuels) (opk : Bool) : (a1sArm_send S F opk).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight ≤ 2 := (a1s_send_bnd S F opk).2.2.1
theorem a1sArm_send_prim_le (S : Setup) (F : AuthKindFuels) (opk : Bool) : (a1sArm_send S F opk).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 176 + 32 * min F.K_on S.N_dh := (a1s_send_bnd S F opk).2.2.2.1
theorem a1sArm_send_size_le (S : Setup) (F : AuthKindFuels) (opk : Bool) : (a1sArm_send S F opk).size ≤ authKind0ArmSizeBound S F := (a1s_send_bnd S F opk).2.2.2.2
theorem a1sArm_recv_cost_le (S : Setup) (F : AuthKindFuels) (opk : Bool) : (a1sArm_recv S F opk).cost ≤ a1s2Kind0ArmCostBound S F := (a1s_recv S F opk).1
theorem a1sArm_recv_ddh_le (S : Setup) (F : AuthKindFuels) (opk : Bool) : (a1sArm_recv S F opk).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 5 * F.K_ro := (a1s_recv S F opk).2.1
theorem a1sArm_recv_sig_le (S : Setup) (F : AuthKindFuels) (opk : Bool) : (a1sArm_recv S F opk).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight ≤ 2 := (a1s_recv S F opk).2.2.1
theorem a1sArm_recv_prim_le (S : Setup) (F : AuthKindFuels) (opk : Bool) : (a1sArm_recv S F opk).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 176 + 32 * min F.K_on S.N_dh := (a1s_recv S F opk).2.2.2.1
theorem a1sArm_recv_size_le (S : Setup) (F : AuthKindFuels) (opk : Bool) : (a1sArm_recv S F opk).size ≤ authKind0ArmSizeBound S F := (a1s_recv S F opk).2.2.2.2
theorem a1sArm_revealDh_cost_le (S : Setup) (F : AuthKindFuels) : (a1sArm_revealDh F).cost ≤ a1s2Kind0ArmCostBound S F := (a1s_revealDh F).1.trans (by dsimp [a1s2Kind0ArmCostBound]; omega)
theorem a1sArm_revealDh_ddh_le (F : AuthKindFuels) : (a1sArm_revealDh F).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 5 * F.K_ro := (a1s_revealDh F).2.1
theorem a1sArm_revealDh_sig_le (F : AuthKindFuels) : (a1sArm_revealDh F).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight ≤ 2 := (a1s_revealDh F).2.2.1
theorem a1sArm_revealDh_prim_le (S : Setup) (F : AuthKindFuels) : (a1sArm_revealDh F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 176 + 32 * min F.K_on S.N_dh := (a1s_revealDh F).2.2.2.1.trans (by omega)
theorem a1sArm_revealDh_size_sharp_le (F : AuthKindFuels) : (a1sArm_revealDh F).size ≤ 22 * bits F.K_on + 15000 := (a1s_revealDh F).2.2.2.2
theorem a1sArm_revealDh_size_le (S : Setup) (F : AuthKindFuels) : (a1sArm_revealDh F).size ≤ authKind0ArmSizeBound S F := (a1s_revealDh F).2.2.2.2.trans (by dsimp [authKind0ArmSizeBound]; omega)
theorem a1sArm_registerKey_cost_le (S : Setup) (F : AuthKindFuels) : (a1sArm_registerKey F).cost ≤ a1s2Kind0ArmCostBound S F := (a1s_registerKey F).1.trans (by dsimp [a1s2Kind0ArmCostBound]; omega)
theorem a1sArm_registerKey_ddh_le (F : AuthKindFuels) : (a1sArm_registerKey F).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 5 * F.K_ro := (a1s_registerKey F).2.1
theorem a1sArm_registerKey_sig_le (F : AuthKindFuels) : (a1sArm_registerKey F).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight ≤ 2 := (a1s_registerKey F).2.2.1
theorem a1sArm_registerKey_prim_le (S : Setup) (F : AuthKindFuels) : (a1sArm_registerKey F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 176 + 32 * min F.K_on S.N_dh := (a1s_registerKey F).2.2.2.1.trans (by omega)
theorem a1sArm_registerKey_size_sharp_le (F : AuthKindFuels) : (a1sArm_registerKey F).size ≤ 22 * bits F.K_on + 15000 := (a1s_registerKey F).2.2.2.2
theorem a1sArm_registerKey_size_le (S : Setup) (F : AuthKindFuels) : (a1sArm_registerKey F).size ≤ authKind0ArmSizeBound S F := (a1s_registerKey F).2.2.2.2.trans (by dsimp [authKind0ArmSizeBound]; omega)

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn
