/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.RoTableBudget -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKH -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKCost -- proof-setup: allow-public-import
meta import Computational.Proofs.WordRAM.Compile.Auto.AstTactic

/-!
# Cost Bounds for Hoisted Shadow-Indexed `KeyInd` Gap-DH Session Legs (E8 lane A1)

Atomic `Comp.cost` bounds for the hoisted session legs and stage-1 finisher of `KeyIndGapDhKH`,
proved via the shared `atomicLiftCostSpec` bridge and quadratic finisher helper exported by
`KeyIndGapDhKCost` together with `auto_ast`. The bounds coincide with those of the unhoisted legs
in `KeyIndGapDhKCost`, so every downstream per-arm budget is unchanged.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHCost

open OracleSpec
open _root_.SignalPqxdh (Setup)
open _root_.ReductionDsl (Var Expr)
open _root_.SignalPqxdh.LegacyCosted (B pqxdhOps)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (
  PT Ext simTy keyIndStateTy keyIndSessionEntryTy paramsTy params2Ty initQTy accQTy
  findMapStepC initDh1CandHC
)
open Computational.Proofs.SignalPqxdh.AtomicLift (AtomicIface)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (
  KeyIndKFuels fgSessCtrTy GdhAtomicLift liftGdhAtomic
)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKH (
  gdhFinishKH initiateGdh2ShadowBH initiateGdhActiveShadowInnerBH
  acceptOpkGdhCoreShadowBH acceptOpkGdh2ShadowBH acceptNoOpkGdhShadowBH
)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKCost (
  StdGdhLift liftGdhAtomic_cost_le_astW astW_atomicLift_liftBase
  astW_foldMV_none_sq_le respDh1Fold_astW_le
)

set_option allowUnsafeReducibility true in
attribute [local implicit_reducible]
  _root_.SignalPqxdh.LegacyCosted.pqChalIface
  _root_.SignalPqxdh.LegacyCosted.pqPrimIface
  _root_.SignalPqxdh.LegacyCosted.pqGapDhIface
  _root_.SignalPqxdh.LegacyCosted.pqSamplers

theorem initiateGdh2ShadowBH_atomic_cost_le {ι : Type} {T : OracleSpec ι} {A : AtomicIface T}
    (gl : GdhAtomicLift A) [StdGdhLift gl] (S : Setup) (f : KeyIndKFuels)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₅ fgSessCtrTy) (hasOpk : Bool) (x : Var Γ₄ initQTy) :
    (liftGdhAtomic gl (initiateGdh2ShadowBH S f (Δ := Δ) pa sm bSt fgSh hasOpk x)).cost ≤
      1336 * f.kFg + 12000 * f.kOn + 7000 * min f.kOn S.N_dh +
        23000 * min f.kOn S.N_sess_tot + 55000 := by
  have _hG := @astW_atomicLift_liftBase
  refine (liftGdhAtomic_cost_le_astW gl _).trans ?_
  auto_ast

theorem initiateGdhActiveShadowInnerBH_atomic_cost_le {ι : Type} {T : OracleSpec ι}
    {A : AtomicIface T} (gl : GdhAtomicLift A) [StdGdhLift gl] (S : Setup) (f : KeyIndKFuels)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] [Ext Γ₆ Δ]
    (pa : Var Γ₁ paramsTy) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₆ fgSessCtrTy) (sendOpkCnt : Var Γ₅ .nat)
    (hasOpk : Bool) (x : Var Γ₄ initQTy) :
    (liftGdhAtomic gl (initiateGdhActiveShadowInnerBH S f (Δ := Δ)
        pa sm bSt fgSh sendOpkCnt hasOpk x)).cost ≤
      1336 * f.kFg + 12000 * f.kOn + 7000 * min f.kOn S.N_dh +
        23000 * min f.kOn S.N_sess_tot + 55000 := by
  have _hG := @astW_atomicLift_liftBase
  refine (liftGdhAtomic_cost_le_astW gl _).trans ?_
  auto_ast

theorem acceptOpkGdhCoreShadowBH_atomic_cost_le {ι : Type} {T : OracleSpec ι}
    {A : AtomicIface T} (gl : GdhAtomicLift A) [StdGdhLift gl] (S : Setup) (f : KeyIndKFuels)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (opkModeB : Var Γ₁ .bool) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₅ fgSessCtrTy) (x : Var Γ₄ accQTy) :
    (liftGdhAtomic gl (acceptOpkGdhCoreShadowBH S f (Δ := Δ) opkModeB sm bSt fgSh x)).cost ≤
      1336 * f.kFg + 3000 * f.kOn + 25000 * min f.kOn S.N_dh + 35000 := by
  have _hG := @astW_atomicLift_liftBase
  refine (liftGdhAtomic_cost_le_astW gl _).trans ?_
  auto_ast

theorem acceptOpkGdh2ShadowBH_atomic_cost_le {ι : Type} {T : OracleSpec ι}
    {A : AtomicIface T} (gl : GdhAtomicLift A) [StdGdhLift gl] (S : Setup) (f : KeyIndKFuels)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₅ fgSessCtrTy) (x : Var Γ₄ accQTy) :
    (liftGdhAtomic gl (acceptOpkGdh2ShadowBH S f (Δ := Δ) pa sm bSt fgSh x)).cost ≤
      1336 * f.kFg + 3000 * f.kOn + 25000 * min f.kOn S.N_dh + 35050 := by
  have _hG := @astW_atomicLift_liftBase
  refine (liftGdhAtomic_cost_le_astW gl _).trans ?_
  auto_ast

theorem acceptNoOpkGdhShadowBH_atomic_cost_le {ι : Type} {T : OracleSpec ι}
    {A : AtomicIface T} (gl : GdhAtomicLift A) [StdGdhLift gl] (S : Setup) (f : KeyIndKFuels)
    {Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT} [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₅ fgSessCtrTy) (x : Var Γ₄ accQTy) :
    (liftGdhAtomic gl (acceptNoOpkGdhShadowBH S f (Δ := Δ) sm bSt fgSh x)).cost ≤
      1336 * f.kFg + 3000 * f.kOn + 25000 * min f.kOn S.N_dh + 35000 := by
  have _hG := @astW_atomicLift_liftBase
  refine (liftGdhAtomic_cost_le_astW gl _).trans ?_
  auto_ast

/-- Hoisted stage-1 finisher: same bound as the unhoisted `gdhFinishK_atomic_cost_le`. -/
theorem gdhFinishKH_atomic_cost_le {ι : Type} {T : OracleSpec ι} {A : AtomicIface T}
    (gl : GdhAtomicLift A) [StdGdhLift gl] (S : Setup) (f : KeyIndKFuels) :
    (liftGdhAtomic gl (gdhFinishKH S f)).cost ≤
      207 * (min f.kOn S.N_dh) ^ 2 + 207 * f.kOn * min f.kOn S.N_dh +
        198 * min f.kOn S.N_dh * min f.kOn S.N_sess_tot +
        1269 * min f.kOn S.N_dh + 789 * min f.kOn S.N_sess_tot + 6396 * f.kOff + 1230 := by
  have _hG := @astW_atomicLift_liftBase
  have _hF1 := fun {Γ₁ Γ₂ Γ₃ Δ : List PT}
      [Ext Γ₁ (keyIndSessionEntryTy :: .opt (B 32) :: Δ)]
      [Ext Γ₂ (keyIndSessionEntryTy :: .opt (B 32) :: Δ)]
      [Ext Γ₃ (keyIndSessionEntryTy :: .opt (B 32) :: Δ)]
      (pa : Var Γ₁ paramsTy) (sp : Var Γ₂ (.list (.prod (B 32) (B 32))))
      (ap : Var Γ₃ (.list (.prod (B 32) (B 32))))
      (l : Expr pqxdhOps Δ (.list keyIndSessionEntryTy)) =>
    astW_foldMV_none_sq_le (min f.kOn S.N_dh) f.kOn 207 207 800 l
      (fun s acc => findMapStepC pa acc (initDh1CandHC S f.kOn sp ap s)) (by auto_ast)
  have _hF2 := @respDh1Fold_astW_le S f
  refine (liftGdhAtomic_cost_le_astW gl _).trans ?_
  auto_ast

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHCost
