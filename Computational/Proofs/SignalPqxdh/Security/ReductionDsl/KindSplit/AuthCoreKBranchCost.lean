/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.AtomicLift -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.PqAstSpecs
meta import Computational.Proofs.WordRAM.Compile.Auto.AstTactic

/-!
# Two-Fuel `AuthHs` Handshake Branch Bounds

Step-cost, `.random64`-coin, primitive-query, AST-size, and byte-literal-size bounds over
`pqxdhOps` for the two-fuel `(K_on, K_ro)` handshake arms `sendKC`, `recvKB`, `shcrFinishSendKC`,
`shcrSendKC`, `shcrAcceptKB`, and `shcrResumeKC`, proved via `PqAstSpecs` and `auto_ast`.
Exports `HsBranchBounds` and `hsBranchBounds_of_ast` for reuse in `AuthCoreKBranchCostShcrH`
and `AuthCoreKCostShcrBase`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKBranchCost

open _root_.ReductionDsl (Ty Var Comp bits bits_mono)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (sampR64W compLitSize)
open _root_.SignalPqxdh (Setup)
open _root_.SignalPqxdh.LegacyCosted (
  pqSig pqxdhOps pqPrimIface B primIfacePrimQueryWeight samplerZeroQueryWeight)
open _root_.SignalPqxdh.Security.ReductionDsl (authStateTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (
  Ext sendQTy recvQTy shcrStTy pauseTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms (
  sendKC recvKB shcrFinishSendKC shcrSendKC shcrAcceptKB shcrResumeKC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.PqAstSpecs (
  dslSizeSpec dslCostSpec litSpec
  comp_cost_eq_astW comp_queries_eq_astW comp_size_eq_astM comp_lit_le_astM)
open Computational.Proofs.WordRAM.Compile.Auto.AstMetric (
  astCompM astCompW sqWeightSpec)

/-- Bundled step-cost, `.random64`-sample, primitive-query, AST-size, and byte-literal-size
    bounds for a legacy `pqxdhOps` / `pqPrimIface` computation. -/
abbrev HsBranchBounds {Γ : List (Ty pqSig)} {r : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ r) (C R Q Z L : ℕ) : Prop :=
  c.cost ≤ C ∧
    c.queries (fun _ => 0) (sampR64W rfl) ≤ R ∧
    c.queries primIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q ∧
    c.size ≤ Z ∧
    compLitSize c ≤ L

/-- Proves `HsBranchBounds` from the five corresponding `AstMetric` bounds. -/
theorem hsBranchBounds_of_ast {Γ : List (Ty pqSig)} {r : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ r) {C R Q Z L : ℕ}
    (hC : astCompW (dslCostSpec pqPrimIface) c ≤ C)
    (hR : astCompW (sqWeightSpec pqPrimIface (sampR64W rfl) (fun _ => 0)) c ≤ R)
    (hQ : astCompW (sqWeightSpec pqPrimIface samplerZeroQueryWeight primIfacePrimQueryWeight) c ≤ Q)
    (hZ : astCompM (dslSizeSpec pqPrimIface) c ≤ Z)
    (hL : astCompM (litSpec pqPrimIface) c ≤ L) :
    HsBranchBounds c C R Q Z L :=
  ⟨(comp_cost_eq_astW c).le.trans hC,
   (comp_queries_eq_astW (fun _ => 0) (sampR64W rfl) c).le.trans hR,
   (comp_queries_eq_astW primIfacePrimQueryWeight samplerZeroQueryWeight c).le.trans hQ,
   (comp_size_eq_astM c).le.trans hZ,
   (comp_lit_le_astM c).trans hL⟩

/-! ## `sendKC` Bounds -/

private theorem sendKC_bounds (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)} (st : Var Γ₁ authStateTy) (x : Var Γ₂ sendQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    HsBranchBounds (sendKC S K_on K_ro opk (Δ := Δ) st x)
      (90400 + 3570 * K_on + 1030 * min K_on S.N_dh + 531 * K_ro)
      2
      (20 + 10 * min K_on S.N_dh)
      (8000 + 20 * bits K_on + 10 * bits K_ro)
      3000 := by
  have _ : bits (min K_on S.N_dh) ≤ bits K_on := bits_mono (Nat.min_le_left _ _)
  exact hsBranchBounds_of_ast _
    (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast)

theorem sendKC_cost_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (sendKC S K_on K_ro opk (Δ := Δ) st x).cost ≤
      90400 + 3570 * K_on + 1030 * min K_on S.N_dh + 531 * K_ro :=
  (sendKC_bounds S K_on K_ro opk st x).1

theorem sendKC_r64_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (sendKC S K_on K_ro opk (Δ := Δ) st x).queries (fun _ => 0) (sampR64W rfl) ≤ 2 :=
  (sendKC_bounds S K_on K_ro opk st x).2.1

theorem sendKC_queries_prim_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (sendKC S K_on K_ro opk (Δ := Δ) st x).queries primIfacePrimQueryWeight samplerZeroQueryWeight ≤
      20 + 10 * min K_on S.N_dh :=
  (sendKC_bounds S K_on K_ro opk st x).2.2.1

theorem sendKC_size_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (sendKC S K_on K_ro opk (Δ := Δ) st x).size ≤
      8000 + 20 * bits K_on + 10 * bits K_ro :=
  (sendKC_bounds S K_on K_ro opk st x).2.2.2.1

theorem sendKC_litSize_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    compLitSize (sendKC S K_on K_ro opk (Δ := Δ) st x) ≤ 3000 :=
  (sendKC_bounds S K_on K_ro opk st x).2.2.2.2

/-! ## `recvKB` Bounds -/

private theorem recvKB_bounds (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)} (st : Var Γ₁ authStateTy) (x : Var Γ₂ recvQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    HsBranchBounds (recvKB S K_on K_ro opk (Δ := Δ) st x)
      (75700 + 300 * K_on + 412 * min K_on S.N_dh + 531 * K_ro)
      2
      (20 + 4 * min K_on S.N_dh)
      (8000 + 20 * bits K_on + 10 * bits K_ro)
      3000 := by
  have _ : bits (min K_on S.N_dh) ≤ bits K_on := bits_mono (Nat.min_le_left _ _)
  exact hsBranchBounds_of_ast _
    (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast)

theorem recvKB_cost_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (x : Var Γ₂ recvQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (recvKB S K_on K_ro opk (Δ := Δ) st x).cost ≤
      75700 + 300 * K_on + 412 * min K_on S.N_dh + 531 * K_ro :=
  (recvKB_bounds S K_on K_ro opk st x).1

theorem recvKB_r64_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (x : Var Γ₂ recvQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (recvKB S K_on K_ro opk (Δ := Δ) st x).queries (fun _ => 0) (sampR64W rfl) ≤ 2 :=
  (recvKB_bounds S K_on K_ro opk st x).2.1

theorem recvKB_queries_prim_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (x : Var Γ₂ recvQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (recvKB S K_on K_ro opk (Δ := Δ) st x).queries primIfacePrimQueryWeight samplerZeroQueryWeight ≤
      20 + 4 * min K_on S.N_dh :=
  (recvKB_bounds S K_on K_ro opk st x).2.2.1

theorem recvKB_size_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (x : Var Γ₂ recvQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (recvKB S K_on K_ro opk (Δ := Δ) st x).size ≤
      8000 + 20 * bits K_on + 10 * bits K_ro :=
  (recvKB_bounds S K_on K_ro opk st x).2.2.2.1

theorem recvKB_litSize_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (x : Var Γ₂ recvQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    compLitSize (recvKB S K_on K_ro opk (Δ := Δ) st x) ≤ 3000 :=
  (recvKB_bounds S K_on K_ro opk st x).2.2.2.2

/-! ## `shcrFinishSendKC` Bounds -/

private theorem shcrFinishSendKC_bounds (K_on K_ro : ℕ) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (d : Var Γ₂ pauseTy)
    (ks : Var Γ₃ (.prod (B 32) (.prod (B 32) (B 32))))
    (sc : Var Γ₄ (.prod (B 32) (B 1568)))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    HsBranchBounds (shcrFinishSendKC K_on K_ro (Δ := Δ) st d ks sc)
      (74500 + 3250 * K_on + 531 * K_ro)
      2
      12
      (5000 + 20 * bits K_on + 10 * bits K_ro)
      2500 :=
  hsBranchBounds_of_ast _
    (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast)

theorem shcrFinishSendKC_cost_le (K_on K_ro : ℕ) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (d : Var Γ₂ pauseTy)
    (ks : Var Γ₃ (.prod (B 32) (.prod (B 32) (B 32))))
    (sc : Var Γ₄ (.prod (B 32) (B 1568)))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (shcrFinishSendKC K_on K_ro (Δ := Δ) st d ks sc).cost ≤
      74500 + 3250 * K_on + 531 * K_ro :=
  (shcrFinishSendKC_bounds K_on K_ro st d ks sc).1

theorem shcrFinishSendKC_r64_le (K_on K_ro : ℕ) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (d : Var Γ₂ pauseTy)
    (ks : Var Γ₃ (.prod (B 32) (.prod (B 32) (B 32))))
    (sc : Var Γ₄ (.prod (B 32) (B 1568)))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (shcrFinishSendKC K_on K_ro (Δ := Δ) st d ks sc).queries (fun _ => 0) (sampR64W rfl) ≤ 2 :=
  (shcrFinishSendKC_bounds K_on K_ro st d ks sc).2.1

theorem shcrFinishSendKC_queries_prim_le (K_on K_ro : ℕ) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (d : Var Γ₂ pauseTy)
    (ks : Var Γ₃ (.prod (B 32) (.prod (B 32) (B 32))))
    (sc : Var Γ₄ (.prod (B 32) (B 1568)))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (shcrFinishSendKC K_on K_ro (Δ := Δ) st d ks sc).queries
        primIfacePrimQueryWeight samplerZeroQueryWeight ≤ 12 :=
  (shcrFinishSendKC_bounds K_on K_ro st d ks sc).2.2.1

theorem shcrFinishSendKC_size_le (K_on K_ro : ℕ) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (d : Var Γ₂ pauseTy)
    (ks : Var Γ₃ (.prod (B 32) (.prod (B 32) (B 32))))
    (sc : Var Γ₄ (.prod (B 32) (B 1568)))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (shcrFinishSendKC K_on K_ro (Δ := Δ) st d ks sc).size ≤
      5000 + 20 * bits K_on + 10 * bits K_ro :=
  (shcrFinishSendKC_bounds K_on K_ro st d ks sc).2.2.2.1

theorem shcrFinishSendKC_litSize_le (K_on K_ro : ℕ) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (d : Var Γ₂ pauseTy)
    (ks : Var Γ₃ (.prod (B 32) (.prod (B 32) (B 32))))
    (sc : Var Γ₄ (.prod (B 32) (B 1568)))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    compLitSize (shcrFinishSendKC K_on K_ro (Δ := Δ) st d ks sc) ≤ 2500 :=
  (shcrFinishSendKC_bounds K_on K_ro st d ks sc).2.2.2.2

/-! ## `shcrSendKC`, `shcrAcceptKB`, and `shcrResumeKC` Bounds -/

private theorem shcrSendKC_bounds (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)} (s : Var Γ₁ shcrStTy) (x : Var Γ₂ sendQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    HsBranchBounds (shcrSendKC S K_on K_ro opk (Δ := Δ) s x)
      (90500 + 3570 * K_on + 1030 * min K_on S.N_dh + 531 * K_ro)
      2
      (20 + 10 * min K_on S.N_dh)
      (9000 + 20 * bits K_on + 10 * bits K_ro)
      3000 := by
  have _ : bits (min K_on S.N_dh) ≤ bits K_on := bits_mono (Nat.min_le_left _ _)
  exact hsBranchBounds_of_ast _
    (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast)

theorem shcrSendKC_cost_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (s : Var Γ₁ shcrStTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (shcrSendKC S K_on K_ro opk (Δ := Δ) s x).cost ≤
      90500 + 3570 * K_on + 1030 * min K_on S.N_dh + 531 * K_ro :=
  (shcrSendKC_bounds S K_on K_ro opk s x).1

theorem shcrSendKC_r64_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (s : Var Γ₁ shcrStTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (shcrSendKC S K_on K_ro opk (Δ := Δ) s x).queries (fun _ => 0) (sampR64W rfl) ≤ 2 :=
  (shcrSendKC_bounds S K_on K_ro opk s x).2.1

theorem shcrSendKC_queries_prim_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)} (s : Var Γ₁ shcrStTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (shcrSendKC S K_on K_ro opk (Δ := Δ) s x).queries
        primIfacePrimQueryWeight samplerZeroQueryWeight ≤ 20 + 10 * min K_on S.N_dh :=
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

private theorem shcrAcceptKB_bounds (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)} (s : Var Γ₁ shcrStTy) (x : Var Γ₂ recvQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    HsBranchBounds (shcrAcceptKB S K_on K_ro opk (Δ := Δ) s x)
      (80700 + 370 * K_on + 412 * min K_on S.N_dh + 531 * K_ro)
      2
      (22 + 4 * min K_on S.N_dh)
      (9000 + 20 * bits K_on + 10 * bits K_ro)
      3000 := by
  have _ : bits (min K_on S.N_dh) ≤ bits K_on := bits_mono (Nat.min_le_left _ _)
  exact hsBranchBounds_of_ast _
    (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast)

theorem shcrAcceptKB_cost_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (s : Var Γ₁ shcrStTy) (x : Var Γ₂ recvQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (shcrAcceptKB S K_on K_ro opk (Δ := Δ) s x).cost ≤
      80700 + 370 * K_on + 412 * min K_on S.N_dh + 531 * K_ro :=
  (shcrAcceptKB_bounds S K_on K_ro opk s x).1

theorem shcrAcceptKB_r64_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (s : Var Γ₁ shcrStTy) (x : Var Γ₂ recvQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (shcrAcceptKB S K_on K_ro opk (Δ := Δ) s x).queries (fun _ => 0) (sampR64W rfl) ≤ 2 :=
  (shcrAcceptKB_bounds S K_on K_ro opk s x).2.1

theorem shcrAcceptKB_queries_prim_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)} (s : Var Γ₁ shcrStTy) (x : Var Γ₂ recvQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (shcrAcceptKB S K_on K_ro opk (Δ := Δ) s x).queries
        primIfacePrimQueryWeight samplerZeroQueryWeight ≤ 22 + 4 * min K_on S.N_dh :=
  (shcrAcceptKB_bounds S K_on K_ro opk s x).2.2.1

theorem shcrAcceptKB_size_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (s : Var Γ₁ shcrStTy) (x : Var Γ₂ recvQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (shcrAcceptKB S K_on K_ro opk (Δ := Δ) s x).size ≤
      9000 + 20 * bits K_on + 10 * bits K_ro :=
  (shcrAcceptKB_bounds S K_on K_ro opk s x).2.2.2.1

theorem shcrAcceptKB_litSize_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (s : Var Γ₁ shcrStTy) (x : Var Γ₂ recvQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    compLitSize (shcrAcceptKB S K_on K_ro opk (Δ := Δ) s x) ≤ 3000 :=
  (shcrAcceptKB_bounds S K_on K_ro opk s x).2.2.2.2

private theorem shcrResumeKC_bounds (K_on1 K_ro : ℕ) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    (sc : Var Γ₁ (.prod (B 32) (B 1568))) (d : Var Γ₂ pauseTy) (s : Var Γ₃ shcrStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    HsBranchBounds (shcrResumeKC K_on1 K_ro (Δ := Δ) sc d s)
      (75000 + 3970 * K_on1 + 531 * K_ro)
      2
      14
      (6000 + 20 * bits K_on1 + 10 * bits K_ro)
      3000 :=
  hsBranchBounds_of_ast _
    (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast)

theorem shcrResumeKC_cost_le (K_on1 K_ro : ℕ) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    (sc : Var Γ₁ (.prod (B 32) (B 1568))) (d : Var Γ₂ pauseTy) (s : Var Γ₃ shcrStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (shcrResumeKC K_on1 K_ro (Δ := Δ) sc d s).cost ≤
      75000 + 3970 * K_on1 + 531 * K_ro :=
  (shcrResumeKC_bounds K_on1 K_ro sc d s).1

theorem shcrResumeKC_r64_le (K_on1 K_ro : ℕ) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    (sc : Var Γ₁ (.prod (B 32) (B 1568))) (d : Var Γ₂ pauseTy) (s : Var Γ₃ shcrStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (shcrResumeKC K_on1 K_ro (Δ := Δ) sc d s).queries (fun _ => 0) (sampR64W rfl) ≤ 2 :=
  (shcrResumeKC_bounds K_on1 K_ro sc d s).2.1

theorem shcrResumeKC_queries_prim_le (K_on1 K_ro : ℕ) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    (sc : Var Γ₁ (.prod (B 32) (B 1568))) (d : Var Γ₂ pauseTy) (s : Var Γ₃ shcrStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (shcrResumeKC K_on1 K_ro (Δ := Δ) sc d s).queries
        primIfacePrimQueryWeight samplerZeroQueryWeight ≤ 14 :=
  (shcrResumeKC_bounds K_on1 K_ro sc d s).2.2.1

theorem shcrResumeKC_size_le (K_on1 K_ro : ℕ) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    (sc : Var Γ₁ (.prod (B 32) (B 1568))) (d : Var Γ₂ pauseTy) (s : Var Γ₃ shcrStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (shcrResumeKC K_on1 K_ro (Δ := Δ) sc d s).size ≤
      6000 + 20 * bits K_on1 + 10 * bits K_ro :=
  (shcrResumeKC_bounds K_on1 K_ro sc d s).2.2.2.1

theorem shcrResumeKC_litSize_le (K_on1 K_ro : ℕ) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    (sc : Var Γ₁ (.prod (B 32) (B 1568))) (d : Var Γ₂ pauseTy) (s : Var Γ₃ shcrStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    compLitSize (shcrResumeKC K_on1 K_ro (Δ := Δ) sc d s) ≤ 3000 :=
  (shcrResumeKC_bounds K_on1 K_ro sc d s).2.2.2.2

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKBranchCost
