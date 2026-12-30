/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.AtomicLift -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKBranchCost
meta import Computational.Proofs.WordRAM.Compile.Auto.AstTactic

/-!
# Two-Fuel `AuthHs` ShCr Branch Bounds for the Hoisted Arms (E8 lane A2)

Step-cost, `.random64`-coin, primitive-query, AST-size, and byte-literal-size bounds over
`pqxdhOps` for the `AuthCoreKArmsH` ShCr arms `shcrFinishSendKC`, `shcrSendKC`, `shcrAcceptKB`, and
`shcrResumeKC`. Only `shcrSendKC` differs from `AuthCoreKArms` (proved via `PqAstSpecs` and
`auto_ast`); the other three arms are definitionally equal to `AuthCoreKArms` and delegate directly
to `AuthCoreKBranchCost`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKBranchCostShcrH

open _root_.ReductionDsl (Ty Var bits bits_mono)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (sampR64W compLitSize)
open _root_.SignalPqxdh (Setup)
open _root_.SignalPqxdh.LegacyCosted (
  pqSig B primIfacePrimQueryWeight samplerZeroQueryWeight)
open _root_.SignalPqxdh.Security.ReductionDsl (authStateTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (
  Ext sendQTy recvQTy shcrStTy pauseTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (
  shcrFinishSendKC shcrSendKC shcrAcceptKB shcrResumeKC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKBranchCost (
  HsBranchBounds hsBranchBounds_of_ast)

/-! ### Delegated bounds for unchanged arms (`shcrFinishSendKC`, `shcrAcceptKB`, `shcrResumeKC`) -/

theorem shcrFinishSendKC_cost_le (K_on K_ro : ℕ) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (d : Var Γ₂ pauseTy)
    (ks : Var Γ₃ (.prod (B 32) (.prod (B 32) (B 32))))
    (sc : Var Γ₄ (.prod (B 32) (B 1568)))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (shcrFinishSendKC K_on K_ro (Δ := Δ) st d ks sc).cost ≤
      75000 + 3250 * K_on + 531 * K_ro :=
  le_trans (AuthCoreKBranchCost.shcrFinishSendKC_cost_le K_on K_ro st d ks sc) (by omega)

theorem shcrFinishSendKC_r64_le (K_on K_ro : ℕ) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (d : Var Γ₂ pauseTy)
    (ks : Var Γ₃ (.prod (B 32) (.prod (B 32) (B 32))))
    (sc : Var Γ₄ (.prod (B 32) (B 1568)))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (shcrFinishSendKC K_on K_ro (Δ := Δ) st d ks sc).queries (fun _ => 0) (sampR64W rfl) ≤ 2 :=
  AuthCoreKBranchCost.shcrFinishSendKC_r64_le K_on K_ro st d ks sc

theorem shcrFinishSendKC_queries_prim_le (K_on K_ro : ℕ) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (d : Var Γ₂ pauseTy)
    (ks : Var Γ₃ (.prod (B 32) (.prod (B 32) (B 32))))
    (sc : Var Γ₄ (.prod (B 32) (B 1568)))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (shcrFinishSendKC K_on K_ro (Δ := Δ) st d ks sc).queries
        primIfacePrimQueryWeight samplerZeroQueryWeight ≤ 12 :=
  AuthCoreKBranchCost.shcrFinishSendKC_queries_prim_le K_on K_ro st d ks sc

theorem shcrFinishSendKC_size_le (K_on K_ro : ℕ) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (d : Var Γ₂ pauseTy)
    (ks : Var Γ₃ (.prod (B 32) (.prod (B 32) (B 32))))
    (sc : Var Γ₄ (.prod (B 32) (B 1568)))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (shcrFinishSendKC K_on K_ro (Δ := Δ) st d ks sc).size ≤
      5000 + 20 * bits K_on + 10 * bits K_ro :=
  AuthCoreKBranchCost.shcrFinishSendKC_size_le K_on K_ro st d ks sc

theorem shcrFinishSendKC_litSize_le (K_on K_ro : ℕ) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (d : Var Γ₂ pauseTy)
    (ks : Var Γ₃ (.prod (B 32) (.prod (B 32) (B 32))))
    (sc : Var Γ₄ (.prod (B 32) (B 1568)))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    compLitSize (shcrFinishSendKC K_on K_ro (Δ := Δ) st d ks sc) ≤ 2500 :=
  AuthCoreKBranchCost.shcrFinishSendKC_litSize_le K_on K_ro st d ks sc

/-! ### Hoisted `shcrSendKC` bounds -/

private theorem shcrSendKC_bounds (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)} (s : Var Γ₁ shcrStTy) (x : Var Γ₂ sendQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    HsBranchBounds (shcrSendKC S K_on K_ro opk (Δ := Δ) s x)
      (92000 + 3570 * K_on + 1030 * min K_on S.N_dh + 531 * K_ro)
      2
      (25 + 10 * min K_on S.N_dh)
      (9000 + 20 * bits K_on + 10 * bits K_ro)
      3000 := by
  have _ : bits (min K_on S.N_dh) ≤ bits K_on := bits_mono (Nat.min_le_left _ _)
  exact hsBranchBounds_of_ast _
    (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast)

theorem shcrSendKC_cost_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (s : Var Γ₁ shcrStTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (shcrSendKC S K_on K_ro opk (Δ := Δ) s x).cost ≤
      92000 + 3570 * K_on + 1030 * min K_on S.N_dh + 531 * K_ro :=
  (shcrSendKC_bounds S K_on K_ro opk s x).1

theorem shcrSendKC_r64_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (s : Var Γ₁ shcrStTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (shcrSendKC S K_on K_ro opk (Δ := Δ) s x).queries (fun _ => 0) (sampR64W rfl) ≤ 2 :=
  (shcrSendKC_bounds S K_on K_ro opk s x).2.1

theorem shcrSendKC_queries_prim_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)} (s : Var Γ₁ shcrStTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (shcrSendKC S K_on K_ro opk (Δ := Δ) s x).queries
        primIfacePrimQueryWeight samplerZeroQueryWeight ≤ 25 + 10 * min K_on S.N_dh :=
  (shcrSendKC_bounds S K_on K_ro opk s x).2.2.1

theorem shcrSendKC_size_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (s : Var Γ₁ shcrStTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (shcrSendKC S K_on K_ro opk (Δ := Δ) s x).size ≤
      9000 + 20 * bits K_on + 10 * bits K_ro :=
  (shcrSendKC_bounds S K_on K_ro opk s x).2.2.2.1

theorem shcrSendKC_litSize_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (s : Var Γ₁ shcrStTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    compLitSize (shcrSendKC S K_on K_ro opk (Δ := Δ) s x) ≤ 3000 :=
  (shcrSendKC_bounds S K_on K_ro opk s x).2.2.2.2

theorem shcrAcceptKB_cost_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (s : Var Γ₁ shcrStTy) (x : Var Γ₂ recvQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (shcrAcceptKB S K_on K_ro opk (Δ := Δ) s x).cost ≤
      83000 + 370 * K_on + 412 * min K_on S.N_dh + 531 * K_ro :=
  le_trans (AuthCoreKBranchCost.shcrAcceptKB_cost_le S K_on K_ro opk s x) (by omega)

theorem shcrAcceptKB_r64_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (s : Var Γ₁ shcrStTy) (x : Var Γ₂ recvQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (shcrAcceptKB S K_on K_ro opk (Δ := Δ) s x).queries (fun _ => 0) (sampR64W rfl) ≤ 2 :=
  AuthCoreKBranchCost.shcrAcceptKB_r64_le S K_on K_ro opk s x

theorem shcrAcceptKB_queries_prim_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)} (s : Var Γ₁ shcrStTy) (x : Var Γ₂ recvQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (shcrAcceptKB S K_on K_ro opk (Δ := Δ) s x).queries
        primIfacePrimQueryWeight samplerZeroQueryWeight ≤ 22 + 4 * min K_on S.N_dh :=
  AuthCoreKBranchCost.shcrAcceptKB_queries_prim_le S K_on K_ro opk s x

theorem shcrAcceptKB_size_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (s : Var Γ₁ shcrStTy) (x : Var Γ₂ recvQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (shcrAcceptKB S K_on K_ro opk (Δ := Δ) s x).size ≤
      9000 + 20 * bits K_on + 10 * bits K_ro :=
  AuthCoreKBranchCost.shcrAcceptKB_size_le S K_on K_ro opk s x

theorem shcrAcceptKB_litSize_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (s : Var Γ₁ shcrStTy) (x : Var Γ₂ recvQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    compLitSize (shcrAcceptKB S K_on K_ro opk (Δ := Δ) s x) ≤ 3000 :=
  AuthCoreKBranchCost.shcrAcceptKB_litSize_le S K_on K_ro opk s x

theorem shcrResumeKC_cost_le (K_on1 K_ro : ℕ) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    (sc : Var Γ₁ (.prod (B 32) (B 1568))) (d : Var Γ₂ pauseTy) (s : Var Γ₃ shcrStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (shcrResumeKC K_on1 K_ro (Δ := Δ) sc d s).cost ≤
      81000 + 3970 * K_on1 + 531 * K_ro :=
  le_trans (AuthCoreKBranchCost.shcrResumeKC_cost_le K_on1 K_ro sc d s) (by omega)

theorem shcrResumeKC_r64_le (K_on1 K_ro : ℕ) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    (sc : Var Γ₁ (.prod (B 32) (B 1568))) (d : Var Γ₂ pauseTy) (s : Var Γ₃ shcrStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (shcrResumeKC K_on1 K_ro (Δ := Δ) sc d s).queries (fun _ => 0) (sampR64W rfl) ≤ 2 :=
  AuthCoreKBranchCost.shcrResumeKC_r64_le K_on1 K_ro sc d s

theorem shcrResumeKC_queries_prim_le (K_on1 K_ro : ℕ) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    (sc : Var Γ₁ (.prod (B 32) (B 1568))) (d : Var Γ₂ pauseTy) (s : Var Γ₃ shcrStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (shcrResumeKC K_on1 K_ro (Δ := Δ) sc d s).queries
        primIfacePrimQueryWeight samplerZeroQueryWeight ≤ 14 :=
  AuthCoreKBranchCost.shcrResumeKC_queries_prim_le K_on1 K_ro sc d s

theorem shcrResumeKC_size_le (K_on1 K_ro : ℕ) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    (sc : Var Γ₁ (.prod (B 32) (B 1568))) (d : Var Γ₂ pauseTy) (s : Var Γ₃ shcrStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (shcrResumeKC K_on1 K_ro (Δ := Δ) sc d s).size ≤
      6000 + 20 * bits K_on1 + 10 * bits K_ro :=
  AuthCoreKBranchCost.shcrResumeKC_size_le K_on1 K_ro sc d s

theorem shcrResumeKC_litSize_le (K_on1 K_ro : ℕ) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    (sc : Var Γ₁ (.prod (B 32) (B 1568))) (d : Var Γ₂ pauseTy) (s : Var Γ₃ shcrStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    compLitSize (shcrResumeKC K_on1 K_ro (Δ := Δ) sc d s) ≤ 3000 :=
  AuthCoreKBranchCost.shcrResumeKC_litSize_le K_on1 K_ro sc d s

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKBranchCostShcrH
