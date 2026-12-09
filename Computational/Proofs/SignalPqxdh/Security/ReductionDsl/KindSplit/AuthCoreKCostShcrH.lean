/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LegacySpec.Pqxdh.Security.Auth.Headline  -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Pqxdh.Security.CostedBudgets  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.KindedCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKBranchCostShcrH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcrBase

/-!
# `shcrAuth1KeyKindProgH` Cost, Query, and Size Bounds

Instantiates `AuthCoreKCostShcrBase` with the hoisted `AuthCoreKArmsH.shcrSendKC` hooks.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcrH

open _root_.ReductionDsl (Ty Comp bits reductionSizeBudget TwoStageCostedReduction)
open _root_.SignalPqxdh (Setup QueryBudget AuthQuery)
open _root_.SignalPqxdh.Costed (authCodec)
open _root_.SignalPqxdh.Security
  (stepCostBudget authQueryKind authPrimIfacePrimQueryWeight samplerZeroQueryWeight)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (embedTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (shcrStTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
  (AuthKindFuels roBothAvlTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (shcrKindInitC shcrKindHandlePreC shcrKindChDoneC shcrKindFinishC shcrAuth1KeyKindProgH)

private abbrev hoistSendFn (S : Setup) (F : AuthKindFuels) : AuthCoreKCostShcrBase.ShcrSendFn :=
  fun opk {_ _ _} _ _ s x => AuthCoreKArmsH.shcrSendKC S F.K_on F.K_ro opk s x

private abbrev hoistSendHooks (S : Setup) (F : AuthKindFuels) :
    AuthCoreKCostShcrBase.ShcrSendHooks S F (hoistSendFn S F) where
  costBase := 92000
  queryBase := 25
  hQueryBase := by omega
  cost_le := fun opk {_ _ _} _ _ s x =>
    AuthCoreKBranchCostShcrH.shcrSendKC_cost_le S F.K_on F.K_ro opk s x
  r64_le := fun opk {_ _ _} _ _ s x =>
    AuthCoreKBranchCostShcrH.shcrSendKC_r64_le S F.K_on F.K_ro opk s x
  queries_prim_le := fun opk {_ _ _} _ _ s x =>
    AuthCoreKBranchCostShcrH.shcrSendKC_queries_prim_le S F.K_on F.K_ro opk s x
  size_le := fun opk {_ _ _} _ _ s x =>
    AuthCoreKBranchCostShcrH.shcrSendKC_size_le S F.K_on F.K_ro opk s x
  litSize_le := fun opk {_ _ _} _ _ s x =>
    AuthCoreKBranchCostShcrH.shcrSendKC_litSize_le S F.K_on F.K_ro opk s x

private theorem shcrKindHandlePreC_eq_gen (S : Setup) (F : AuthKindFuels) :
    shcrKindHandlePreC S F =
      AuthCoreKCostShcrBase.shcrKindHandlePreC_gen S F (hoistSendFn S F) :=
  rfl

private theorem shcrAuth1KeyKindProgH_eq_gen (S : Setup) (b : QueryBudget) :
    shcrAuth1KeyKindProgH S b =
      AuthCoreKCostShcrBase.shcrAuth1KeyKindProg_gen S b
        (hoistSendFn S (AuthKindFuels.ofBudget S b)) :=
  rfl

theorem shcrKindInitC_cost_le (S : Setup) (b : QueryBudget) :
    (shcrKindInitC S b).cost ≤
      1200 + 8 * Nat.log 2 S.N_dh + 8 * Nat.log 2 S.N_sess_tot :=
  AuthCoreKCostShcrBase.shcrKindInitC_cost_le S b

theorem shcrKindHandlePreC_costAt_kind1_le (S : Setup) (F : AuthKindFuels)
    (s : (Ty.prod (embedTy shcrStTy) roBothAvlTy).denote) (q : AuthQuery S) (hk : authQueryKind q = 1) :
    (shcrKindHandlePreC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      4420 * bits F.K_cap + 1650 := by
  rw [shcrKindHandlePreC_eq_gen]
  exact AuthCoreKCostShcrBase.shcrKindHandlePreC_gen_costAt_kind1_le S F
    (hoistSendFn S F) s q hk

theorem shcrKindHandlePreC_cost_le (S : Setup) (F : AuthKindFuels) :
    (shcrKindHandlePreC S F).cost ≤
      164522 + 6000 * F.K_on + 3200 * min F.K_on S.N_dh + 797 * F.K_ro +
        (8500 * bits F.K_cap + 2080) := by
  rw [shcrKindHandlePreC_eq_gen]
  exact AuthCoreKCostShcrBase.shcrKindHandlePreC_gen_cost_le S F (hoistSendHooks S F)
    (Bsnd := 138200) (by dsimp only [hoistSendHooks]; omega) (by omega) (by omega)

theorem shcrKindHandlePreC_costAt_kind0_le (S : Setup) (F : AuthKindFuels)
    (s : (Ty.prod (embedTy shcrStTy) roBothAvlTy).denote) (q : AuthQuery S)
    (_hk : authQueryKind q = 0) :
    (shcrKindHandlePreC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      164522 + 6000 * F.K_on + 3200 * min F.K_on S.N_dh + 797 * F.K_ro +
        (8500 * bits F.K_cap + 2080) :=
  le_trans (Comp.costAt_le_cost (shcrKindHandlePreC S F) _) (shcrKindHandlePreC_cost_le S F)

theorem shcrKindChDoneC_cost_le (S : Setup) (F : AuthKindFuels) :
    (shcrKindChDoneC S F).cost ≤ 100 :=
  AuthCoreKCostShcrBase.shcrKindChDoneC_cost_le S F

theorem shcrKindFinishC_cost_le (S : Setup) (F : AuthKindFuels) :
    (shcrKindFinishC S F).cost ≤ 200 + 18000 * F.K_on :=
  AuthCoreKCostShcrBase.shcrKindFinishC_cost_le S F

theorem shcrKindInitC_queries_prim_le (S : Setup) (b : QueryBudget) :
    (shcrKindInitC S b).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight = 0 :=
  AuthCoreKCostShcrBase.shcrKindInitC_queries_prim_le S b

theorem shcrKindHandlePreC_queries_prim_le (S : Setup) (F : AuthKindFuels) :
    (shcrKindHandlePreC S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      40 + 30 * S.N_dh := by
  rw [shcrKindHandlePreC_eq_gen]
  exact AuthCoreKCostShcrBase.shcrKindHandlePreC_gen_queries_prim_le S F (hoistSendHooks S F)

theorem shcrKindChDoneC_queries_prim_le (S : Setup) (F : AuthKindFuels) :
    (shcrKindChDoneC S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight = 0 :=
  AuthCoreKCostShcrBase.shcrKindChDoneC_queries_prim_le S F

theorem shcrKindFinishC_queries_prim_le (S : Setup) (F : AuthKindFuels) :
    (shcrKindFinishC S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      F.K_on :=
  AuthCoreKCostShcrBase.shcrKindFinishC_queries_prim_le S F

theorem shcrAuth1KeyKindProgH_size_le (S : Setup) (b : QueryBudget) :
    (shcrAuth1KeyKindProgH S b).size ≤
      reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) := by
  rw [shcrAuth1KeyKindProgH_eq_gen]
  exact AuthCoreKCostShcrBase.shcrAuth1KeyKindProg_gen_size_le S b
    (hoistSendHooks S (AuthKindFuels.ofBudget S b))

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcrH
