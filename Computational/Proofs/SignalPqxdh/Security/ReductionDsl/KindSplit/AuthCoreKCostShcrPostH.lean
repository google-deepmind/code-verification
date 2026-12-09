/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LegacySpec.Pqxdh.Security.Auth.Headline  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.KindedCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKBranchCostShcrH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcrBase

/-!
# `shcrAuth1KeyKindProgH` Post-Stage Handle and Resume Cost and Query Bounds

Instantiates `AuthCoreKCostShcrBase` with the hoisted `AuthCoreKArmsH.shcrSendKC` hooks.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcrPostH

open _root_.ReductionDsl (Ty Comp bits)
open _root_.SignalPqxdh (Setup AuthQuery)
open _root_.SignalPqxdh.Costed (authCodec)
open _root_.SignalPqxdh.Security (authQueryKind authPrimIfacePrimQueryWeight samplerZeroQueryWeight)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (embedTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (shcrStTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
  (AuthKindFuels roBothAvlTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (shcrKindHandlePostC shcrKindResumeC)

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

private theorem shcrKindHandlePostC_eq_gen (S : Setup) (F : AuthKindFuels) :
    shcrKindHandlePostC S F =
      AuthCoreKCostShcrBase.shcrKindHandlePostC_gen S F (hoistSendFn S F) :=
  rfl

theorem shcrKindHandlePostC_costAt_kind1_le (S : Setup) (F : AuthKindFuels)
    (s : (Ty.prod (embedTy shcrStTy) roBothAvlTy).denote) (q : AuthQuery S)
    (hk : authQueryKind q = 1) :
    (shcrKindHandlePostC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      4420 * bits F.K_cap + 1650 := by
  rw [shcrKindHandlePostC_eq_gen]
  exact AuthCoreKCostShcrBase.shcrKindHandlePostC_gen_costAt_kind1_le S F
    (hoistSendFn S F) s q hk

theorem shcrKindHandlePostC_cost_le (S : Setup) (F : AuthKindFuels) :
    (shcrKindHandlePostC S F).cost ≤
      162800 + 6000 * F.K_on + 3200 * min F.K_on S.N_dh + 797 * F.K_ro +
        (8500 * bits F.K_cap + 2080) := by
  rw [shcrKindHandlePostC_eq_gen]
  exact AuthCoreKCostShcrBase.shcrKindHandlePostC_gen_cost_le S F (hoistSendHooks S F)
    (Bsnd := 138200) (by dsimp only [hoistSendHooks]; omega) (by omega) (by omega)

set_option linter.unusedVariables false in
theorem shcrKindHandlePostC_costAt_kind0_le (S : Setup) (F : AuthKindFuels)
    (s : (Ty.prod (embedTy shcrStTy) roBothAvlTy).denote) (q : AuthQuery S)
    (hk : authQueryKind q = 0) :
    (shcrKindHandlePostC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      162800 + 6000 * F.K_on + 3200 * min F.K_on S.N_dh + 797 * F.K_ro +
        (8500 * bits F.K_cap + 2080) :=
  le_trans (Comp.costAt_le_cost _ _) (shcrKindHandlePostC_cost_le S F)

theorem shcrKindResumeC_cost_le (S : Setup) (F : AuthKindFuels) :
    (shcrKindResumeC S F).cost ≤
      121500 + 6000 * F.K_on1 + 797 * F.K_ro + (8500 * bits F.K_cap + 2100) :=
  le_trans (AuthCoreKCostShcrBase.shcrKindResumeC_cost_le S F) (by omega)

theorem shcrKindResumeC_queries_prim_le (S : Setup) (F : AuthKindFuels) :
    (shcrKindResumeC S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ 20 :=
  AuthCoreKCostShcrBase.shcrKindResumeC_queries_prim_le S F

theorem shcrKindHandlePostC_queries_prim_le (S : Setup) (F : AuthKindFuels) :
    (shcrKindHandlePostC S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      40 + 30 * S.N_dh := by
  rw [shcrKindHandlePostC_eq_gen]
  exact AuthCoreKCostShcrBase.shcrKindHandlePostC_gen_queries_prim_le S F (hoistSendHooks S F)

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcrPostH
