/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.AtomicLift -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKBranchCostHm
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.PqAstSpecs
import Computational.Proofs.WordRAM.Compile.Auto.AstMetric
meta import Computational.Proofs.WordRAM.Compile.Auto.AstTactic

/-!
# Two-Fuel `AuthPrfHmac` Branch Bounds for the Hoisted Arms (E8 lane A2)

Step-cost, `.random64`-coin, primitive-query, AST-size, and byte-literal-size bounds over
`pqxdhOps` for the two-fuel `(K_on, K_ro)` `AuthPrfHmac` arms `intSendPrepKC`, `hmSendKC`,
`hmSchedPrepKC`, `hmSchedKC`, `hmRecvTailKC`, and `hmRecvKC` of `AuthCoreKArmsH`, proved via
`PqAstSpecs` and `auto_ast` with compositional `astCompW`/`astCompM` caching.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKBranchCostHmH

open _root_.SignalPqxdh (Setup)
open _root_.ReductionDsl (Ty Var Expr Comp bits bits_mono)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (sampR64W compLitSize)
open _root_.SignalPqxdh.LegacyCosted (
  pqSig pqxdhOps pqPrimIface primIfacePrimQueryWeight samplerZeroQueryWeight)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  PT Ext sendQTy recvQTy authHybridStateFixedTy idealShadowTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac (
  muStTy schedPrepArgsTy schedArgsTy hmRecvDataTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (
  intSendPrepKC hmSendKC hmSchedPrepKC hmSchedKC hmRecvTailKC hmRecvKC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKBranchCostHm (
  bits_four_min_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.PqAstSpecs (
  dslCostSpec dslSizeSpec litSpec
  comp_cost_eq_astW comp_queries_eq_astW comp_size_eq_astM comp_lit_le_astM expr_cost_eq_astW)
open Computational.Proofs.WordRAM.Compile.Auto.AstMetric (
  astCompW astCompM astExprW astExprM sqWeightSpec)

set_option allowUnsafeReducibility true in
attribute [local implicit_reducible]
  _root_.SignalPqxdh.LegacyCosted.pqChalIface
  _root_.SignalPqxdh.LegacyCosted.pqPrimIface
  _root_.SignalPqxdh.LegacyCosted.pqSamplers

private structure Hm5Ast {Γ : List PT} {r : PT} (c : Comp pqxdhOps pqPrimIface Γ r)
    (C R Q Z L : ℕ) : Prop where
  cost_ast : astCompW (dslCostSpec pqPrimIface) c ≤ C
  r64_ast : astCompW (sqWeightSpec pqPrimIface (sampR64W (I := pqPrimIface) rfl) (fun _ => 0)) c ≤ R
  queries_ast : astCompW (sqWeightSpec pqPrimIface samplerZeroQueryWeight primIfacePrimQueryWeight) c ≤ Q
  size_ast : astCompM (dslSizeSpec pqPrimIface) c ≤ Z
  lit_ast : astCompM (litSpec pqPrimIface) c ≤ L

private theorem Hm5Ast.cost {Γ : List PT} {r : PT} {c : Comp pqxdhOps pqPrimIface Γ r}
    {C R Q Z L : ℕ} (h : Hm5Ast c C R Q Z L) : c.cost ≤ C :=
  (comp_cost_eq_astW c).le.trans h.cost_ast

private theorem Hm5Ast.r64 {Γ : List PT} {r : PT} {c : Comp pqxdhOps pqPrimIface Γ r}
    {C R Q Z L : ℕ} (h : Hm5Ast c C R Q Z L) :
    c.queries (fun _ => 0) (sampR64W (I := pqPrimIface) rfl) ≤ R :=
  (comp_queries_eq_astW (fun _ => 0) (sampR64W (I := pqPrimIface) rfl) c).le.trans h.r64_ast

private theorem Hm5Ast.queries {Γ : List PT} {r : PT} {c : Comp pqxdhOps pqPrimIface Γ r}
    {C R Q Z L : ℕ} (h : Hm5Ast c C R Q Z L) :
    c.queries primIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q :=
  (comp_queries_eq_astW primIfacePrimQueryWeight samplerZeroQueryWeight c).le.trans h.queries_ast

private theorem Hm5Ast.size {Γ : List PT} {r : PT} {c : Comp pqxdhOps pqPrimIface Γ r}
    {C R Q Z L : ℕ} (h : Hm5Ast c C R Q Z L) : c.size ≤ Z :=
  (comp_size_eq_astM c).le.trans h.size_ast

private theorem Hm5Ast.litSize {Γ : List PT} {r : PT} {c : Comp pqxdhOps pqPrimIface Γ r}
    {C R Q Z L : ℕ} (h : Hm5Ast c C R Q Z L) : compLitSize c ≤ L :=
  (comp_lit_le_astM c).trans h.lit_ast

/-! ## §1. Hoisted Send Arms (`intSendPrepKC`, `hmSendKC`) -/

private theorem intSendPrepKC_ast (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT} (fhst : Var Γ₁ authHybridStateFixedTy) (x : Var Γ₂ sendQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    Hm5Ast (AuthCoreKArmsBaseH.intSendPrepKC S K_on K_ro opk (Δ := Δ) fhst x)
      (52410 + 3569 * K_on + 1540 * min K_on S.N_dh + 531 * K_ro)
      0 (25 + 20 * min K_on S.N_dh) (12000 + 30 * bits K_on + 10 * bits K_ro) 4000 := by
  have _ : bits (min K_on S.N_dh) ≤ bits K_on := bits_mono (Nat.min_le_left _ _)
  have _ := bits_four_min_le K_on S.N_dh
  exact ⟨by auto_ast, by auto_ast, by auto_ast, by auto_ast, by auto_ast⟩

theorem intSendPrepKC_cost_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)} (fhst : Var Γ₁ authHybridStateFixedTy) (x : Var Γ₂ sendQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (intSendPrepKC S K_on K_ro opk (Δ := Δ) fhst x).cost ≤
      52410 + 3569 * K_on + 1540 * min K_on S.N_dh + 531 * K_ro :=
  (intSendPrepKC_ast S K_on K_ro opk fhst x).cost

theorem intSendPrepKC_queries_prim_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)} (fhst : Var Γ₁ authHybridStateFixedTy) (x : Var Γ₂ sendQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (intSendPrepKC S K_on K_ro opk (Δ := Δ) fhst x).queries
        primIfacePrimQueryWeight samplerZeroQueryWeight ≤ 25 + 20 * min K_on S.N_dh :=
  (intSendPrepKC_ast S K_on K_ro opk fhst x).queries

theorem intSendPrepKC_size_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)} (fhst : Var Γ₁ authHybridStateFixedTy) (x : Var Γ₂ sendQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (intSendPrepKC S K_on K_ro opk (Δ := Δ) fhst x).size ≤
      12000 + 30 * bits K_on + 10 * bits K_ro :=
  (intSendPrepKC_ast S K_on K_ro opk fhst x).size

theorem intSendPrepKC_litSize_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)} (fhst : Var Γ₁ authHybridStateFixedTy) (x : Var Γ₂ sendQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    compLitSize (intSendPrepKC S K_on K_ro opk (Δ := Δ) fhst x) ≤ 4000 :=
  (intSendPrepKC_ast S K_on K_ro opk fhst x).litSize

private theorem hmSendKC_ast (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT} (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy)
    (mst : Var Γ₃ muStTy) (x : Var Γ₄ sendQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    {Γsh : List PT} (sh : Var Γsh idealShadowTy) [Ext Γsh Δ] :
    Hm5Ast (AuthCoreKArmsBaseH.hmSendKC S K_on K_ro opk (Δ := Δ) jt fhst mst x sh)
      (107300 + 5319 * K_on + 1540 * min K_on S.N_dh + 531 * K_ro)
      2 (30 + 20 * min K_on S.N_dh) (15000 + 40 * bits K_on + 10 * bits K_ro) 5000 := by
  rcases intSendPrepKC_ast S K_on K_ro opk (Δ := Δ) fhst x with ⟨_, _, _, _, _⟩
  exact ⟨by auto_ast, by auto_ast, by auto_ast, by auto_ast, by auto_ast⟩

theorem hmSendKC_cost_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy)
    (mst : Var Γ₃ muStTy) (x : Var Γ₄ sendQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    {Γsh : List (Ty pqSig)} (sh : Var Γsh idealShadowTy) [Ext Γsh Δ] :
    (hmSendKC S K_on K_ro opk (Δ := Δ) jt fhst mst x sh).cost ≤
      107300 + 5319 * K_on + 1540 * min K_on S.N_dh + 531 * K_ro :=
  (hmSendKC_ast S K_on K_ro opk jt fhst mst x sh).cost

theorem hmSendKC_r64_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy)
    (mst : Var Γ₃ muStTy) (x : Var Γ₄ sendQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    {Γsh : List (Ty pqSig)} (sh : Var Γsh idealShadowTy) [Ext Γsh Δ] :
    (hmSendKC S K_on K_ro opk (Δ := Δ) jt fhst mst x sh).queries (fun _ => 0) (sampR64W rfl) ≤ 2 :=
  (hmSendKC_ast S K_on K_ro opk jt fhst mst x sh).r64

theorem hmSendKC_queries_prim_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy)
    (mst : Var Γ₃ muStTy) (x : Var Γ₄ sendQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    {Γsh : List (Ty pqSig)} (sh : Var Γsh idealShadowTy) [Ext Γsh Δ] :
    (hmSendKC S K_on K_ro opk (Δ := Δ) jt fhst mst x sh).queries
        primIfacePrimQueryWeight samplerZeroQueryWeight ≤ 30 + 20 * min K_on S.N_dh :=
  (hmSendKC_ast S K_on K_ro opk jt fhst mst x sh).queries

theorem hmSendKC_size_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy)
    (mst : Var Γ₃ muStTy) (x : Var Γ₄ sendQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    {Γsh : List (Ty pqSig)} (sh : Var Γsh idealShadowTy) [Ext Γsh Δ] :
    (hmSendKC S K_on K_ro opk (Δ := Δ) jt fhst mst x sh).size ≤
      15000 + 40 * bits K_on + 10 * bits K_ro :=
  (hmSendKC_ast S K_on K_ro opk jt fhst mst x sh).size

theorem hmSendKC_litSize_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy)
    (mst : Var Γ₃ muStTy) (x : Var Γ₄ sendQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    {Γsh : List (Ty pqSig)} (sh : Var Γsh idealShadowTy) [Ext Γsh Δ] :
    compLitSize (hmSendKC S K_on K_ro opk (Δ := Δ) jt fhst mst x sh) ≤ 5000 :=
  (hmSendKC_ast S K_on K_ro opk jt fhst mst x sh).litSize

/-! ## §2. Hoisted Schedule & Receive Arms (`hmSchedPrepKC`..`hmRecvKC`) -/

private theorem hmSchedPrepKC_ast (S : Setup) (K_on K_ro : ℕ) {Δ Γsh : List PT}
    (sh : Var Γsh idealShadowTy) [Ext Γsh Δ] (a : Expr pqxdhOps Δ schedPrepArgsTy) :
    Hm5Ast (AuthCoreKArmsBaseH.hmSchedPrepKC S K_on K_ro sh a)
      (astExprW (dslCostSpec pqPrimIface) a + 9200 + 69 * K_on + 210 * min K_on S.N_dh +
        7350 * min K_on S.N_sess_tot + 531 * K_ro)
      0 (6 + 2 * min K_on S.N_dh + 10 * min K_on S.N_sess_tot)
      (astExprM (dslSizeSpec pqPrimIface) a + 2500 + 3 * bits K_on + 3 * bits K_ro)
      (astExprM (litSpec pqPrimIface) a + 500) := by
  have _ : bits (min K_on S.N_dh) ≤ bits K_on := bits_mono (Nat.min_le_left _ _)
  have _ : bits (min K_on S.N_sess_tot) ≤ bits K_on := bits_mono (Nat.min_le_left _ _)
  exact ⟨by auto_ast, by auto_ast, by auto_ast, by auto_ast, by auto_ast⟩

theorem hmSchedPrepKC_cost_le (S : Setup) (K_on K_ro : ℕ) {Δ : List (Ty pqSig)}
    {Γsh : List (Ty pqSig)} (sh : Var Γsh idealShadowTy) [Ext Γsh Δ]
    (a : Expr pqxdhOps Δ schedPrepArgsTy) :
    (hmSchedPrepKC S K_on K_ro sh a).cost ≤
      a.cost + 9200 + 69 * K_on + 210 * min K_on S.N_dh + 7350 * min K_on S.N_sess_tot +
        531 * K_ro := by
  rw [expr_cost_eq_astW pqPrimIface a]
  exact (hmSchedPrepKC_ast S K_on K_ro sh a).cost

private theorem hmSchedKC_ast (S : Setup) (K_on K_ro : ℕ) {Δ Γsh : List PT}
    (sh : Var Γsh idealShadowTy) [Ext Γsh Δ] (a : Expr pqxdhOps Δ schedArgsTy) :
    Hm5Ast (AuthCoreKArmsBaseH.hmSchedKC S K_on K_ro sh a)
      (astExprW (dslCostSpec pqPrimIface) a + 360300 + 969 * K_on + 210 * min K_on S.N_dh +
        7350 * min K_on S.N_sess_tot + 531 * K_ro)
      0 (8 + 2 * min K_on S.N_dh + 10 * min K_on S.N_sess_tot)
      (astExprM (dslSizeSpec pqPrimIface) a + 7200 + 20 * bits K_on + 3 * bits K_ro)
      (astExprM (litSpec pqPrimIface) a + 1100) := by
  have _ := fun {Δ'} [Ext Γsh Δ'] b => (hmSchedPrepKC_ast S K_on K_ro (Δ := Δ') sh b).cost_ast
  have _ := fun {Δ'} [Ext Γsh Δ'] b => (hmSchedPrepKC_ast S K_on K_ro (Δ := Δ') sh b).r64_ast
  have _ := fun {Δ'} [Ext Γsh Δ'] b => (hmSchedPrepKC_ast S K_on K_ro (Δ := Δ') sh b).queries_ast
  have _ := fun {Δ'} [Ext Γsh Δ'] b => (hmSchedPrepKC_ast S K_on K_ro (Δ := Δ') sh b).size_ast
  have _ := fun {Δ'} [Ext Γsh Δ'] b => (hmSchedPrepKC_ast S K_on K_ro (Δ := Δ') sh b).lit_ast
  exact ⟨by auto_ast, by auto_ast, by auto_ast, by auto_ast, by auto_ast⟩

theorem hmSchedKC_cost_le (S : Setup) (K_on K_ro : ℕ) {Δ : List (Ty pqSig)}
    {Γsh : List (Ty pqSig)} (sh : Var Γsh idealShadowTy) [Ext Γsh Δ]
    (a : Expr pqxdhOps Δ schedArgsTy) :
    (hmSchedKC S K_on K_ro sh a).cost ≤
      a.cost + 360300 + 969 * K_on + 210 * min K_on S.N_dh + 7350 * min K_on S.N_sess_tot +
        531 * K_ro := by
  rw [expr_cost_eq_astW pqPrimIface a]
  exact (hmSchedKC_ast S K_on K_ro sh a).cost

private theorem hmRecvTailKC_ast (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy)
    (mst : Var Γ₃ muStTy) (x : Var Γ₄ recvQTy) (d : Var Γ₅ hmRecvDataTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    {Γsh : List PT} (sh : Var Γsh idealShadowTy) [Ext Γsh Δ] :
    Hm5Ast (AuthCoreKArmsBaseH.hmRecvTailKC S K_on K_ro opk (Δ := Δ) jt fhst mst x d sh)
      (361200 + 1119 * K_on + 210 * min K_on S.N_dh + 7350 * min K_on S.N_sess_tot + 531 * K_ro)
      0 (8 + 2 * min K_on S.N_dh + 10 * min K_on S.N_sess_tot)
      (8000 + 22 * bits K_on + 3 * bits K_ro) 1100 := by
  have _ := fun {Δ'} [Ext Γsh Δ'] b => (hmSchedKC_ast S K_on K_ro (Δ := Δ') sh b).cost_ast
  have _ := fun {Δ'} [Ext Γsh Δ'] b => (hmSchedKC_ast S K_on K_ro (Δ := Δ') sh b).r64_ast
  have _ := fun {Δ'} [Ext Γsh Δ'] b => (hmSchedKC_ast S K_on K_ro (Δ := Δ') sh b).queries_ast
  have _ := fun {Δ'} [Ext Γsh Δ'] b => (hmSchedKC_ast S K_on K_ro (Δ := Δ') sh b).size_ast
  have _ := fun {Δ'} [Ext Γsh Δ'] b => (hmSchedKC_ast S K_on K_ro (Δ := Δ') sh b).lit_ast
  exact ⟨by auto_ast, by auto_ast, by auto_ast, by auto_ast, by auto_ast⟩

theorem hmRecvTailKC_cost_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List (Ty pqSig)}
    (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy)
    (mst : Var Γ₃ muStTy) (x : Var Γ₄ recvQTy) (d : Var Γ₅ hmRecvDataTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    {Γsh : List (Ty pqSig)} (sh : Var Γsh idealShadowTy) [Ext Γsh Δ] :
    (hmRecvTailKC S K_on K_ro opk (Δ := Δ) jt fhst mst x d sh).cost ≤
      361200 + 1119 * K_on + 210 * min K_on S.N_dh + 7350 * min K_on S.N_sess_tot + 531 * K_ro :=
  (hmRecvTailKC_ast S K_on K_ro opk jt fhst mst x d sh).cost

private theorem hmRecvKC_ast (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy)
    (mst : Var Γ₃ muStTy) (x : Var Γ₄ recvQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    {Γsh : List PT} (sh : Var Γsh idealShadowTy) [Ext Γsh Δ] :
    Hm5Ast (AuthCoreKArmsBaseH.hmRecvKC S K_on K_ro opk (Δ := Δ) jt fhst mst x sh)
      (368400 + 1469 * K_on + 630 * min K_on S.N_dh + 7350 * min K_on S.N_sess_tot + 531 * K_ro)
      2 (30 + 10 * min K_on S.N_dh + 10 * min K_on S.N_sess_tot)
      (16000 + 40 * bits K_on + 10 * bits K_ro) 5000 := by
  have _ : bits (min K_on S.N_dh) ≤ bits K_on := bits_mono (Nat.min_le_left _ _)
  let Δ' := hmRecvDataTy :: .opt hmRecvDataTy :: Δ
  have _ := fun (d : Var Δ' hmRecvDataTy) =>
    (hmRecvTailKC_ast S K_on K_ro opk (Δ := Δ') jt fhst mst x d sh).cost_ast
  have _ := fun (d : Var Δ' hmRecvDataTy) =>
    (hmRecvTailKC_ast S K_on K_ro opk (Δ := Δ') jt fhst mst x d sh).r64_ast
  have _ := fun (d : Var Δ' hmRecvDataTy) =>
    (hmRecvTailKC_ast S K_on K_ro opk (Δ := Δ') jt fhst mst x d sh).queries_ast
  have _ := fun (d : Var Δ' hmRecvDataTy) =>
    (hmRecvTailKC_ast S K_on K_ro opk (Δ := Δ') jt fhst mst x d sh).size_ast
  have _ := fun (d : Var Δ' hmRecvDataTy) =>
    (hmRecvTailKC_ast S K_on K_ro opk (Δ := Δ') jt fhst mst x d sh).lit_ast
  exact ⟨by auto_ast, by auto_ast, by auto_ast, by auto_ast, by auto_ast⟩

theorem hmRecvKC_cost_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy)
    (mst : Var Γ₃ muStTy) (x : Var Γ₄ recvQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    {Γsh : List (Ty pqSig)} (sh : Var Γsh idealShadowTy) [Ext Γsh Δ] :
    (hmRecvKC S K_on K_ro opk (Δ := Δ) jt fhst mst x sh).cost ≤
      368400 + 1469 * K_on + 630 * min K_on S.N_dh + 7350 * min K_on S.N_sess_tot + 531 * K_ro :=
  (hmRecvKC_ast S K_on K_ro opk jt fhst mst x sh).cost

theorem hmRecvKC_r64_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy)
    (mst : Var Γ₃ muStTy) (x : Var Γ₄ recvQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    {Γsh : List (Ty pqSig)} (sh : Var Γsh idealShadowTy) [Ext Γsh Δ] :
    (hmRecvKC S K_on K_ro opk (Δ := Δ) jt fhst mst x sh).queries (fun _ => 0) (sampR64W rfl) ≤ 2 :=
  (hmRecvKC_ast S K_on K_ro opk jt fhst mst x sh).r64

theorem hmRecvKC_queries_prim_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy)
    (mst : Var Γ₃ muStTy) (x : Var Γ₄ recvQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    {Γsh : List (Ty pqSig)} (sh : Var Γsh idealShadowTy) [Ext Γsh Δ] :
    (hmRecvKC S K_on K_ro opk (Δ := Δ) jt fhst mst x sh).queries
        primIfacePrimQueryWeight samplerZeroQueryWeight ≤
      30 + 10 * min K_on S.N_dh + 10 * min K_on S.N_sess_tot :=
  (hmRecvKC_ast S K_on K_ro opk jt fhst mst x sh).queries

theorem hmRecvKC_size_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy)
    (mst : Var Γ₃ muStTy) (x : Var Γ₄ recvQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    {Γsh : List (Ty pqSig)} (sh : Var Γsh idealShadowTy) [Ext Γsh Δ] :
    (hmRecvKC S K_on K_ro opk (Δ := Δ) jt fhst mst x sh).size ≤
      16000 + 40 * bits K_on + 10 * bits K_ro :=
  (hmRecvKC_ast S K_on K_ro opk jt fhst mst x sh).size

theorem hmRecvKC_litSize_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy)
    (mst : Var Γ₃ muStTy) (x : Var Γ₄ recvQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    {Γsh : List (Ty pqSig)} (sh : Var Γsh idealShadowTy) [Ext Γsh Δ] :
    compLitSize (hmRecvKC S K_on K_ro opk (Δ := Δ) jt fhst mst x sh) ≤ 5000 :=
  (hmRecvKC_ast S K_on K_ro opk jt fhst mst x sh).litSize

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKBranchCostHmH
