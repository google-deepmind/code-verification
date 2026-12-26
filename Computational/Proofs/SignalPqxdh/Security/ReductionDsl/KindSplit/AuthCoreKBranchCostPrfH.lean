/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.AtomicLift -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfHoistCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKBranchCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKBranchCostPrf
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.PqAstSpecs
meta import Computational.Proofs.WordRAM.Compile.Auto.AstTactic

/-!
# Two-Fuel `AuthPrf` and `AuthAead` Branch Bounds for the Hoisted Arms (E8 lane A2)

Step-cost, `.random64`-coin, primitive-query, AST-size, and byte-literal-size bounds over
`pqxdhOps` for the two-fuel `(K_on, K_ro)` handshake arms `authCkSendKB`, `authCkRecvKB`,
`authMkSendPreKB`, `authMkRecvPreKB`, `cpaSendSlotKB`, and `cpaRecvKC` of `AuthCoreKArmsH`
(the `pow8`-hoisted counterparts of `AuthCoreKBranchCostPrf`), proved via
`AuthCoreKBranchCost.HsBranchBounds`, shared `AuthCoreKBranchCostPrf.brPrf_*_ast` caches, and
`auto_ast`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKBranchCostPrfH

open _root_.ReductionDsl (Ty Var Expr bits bits_mono)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (sampR64W compLitSize)
open _root_.SignalPqxdh (Setup)
open _root_.SignalPqxdh.LegacyCosted (
  pqSig pqxdhOps pqPrimIface B primIfacePrimQueryWeight samplerZeroQueryWeight)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  PT authHybridStateFixedTy prfMkCoreTy Ext sendQTy recvQTy idealShadowTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthAead (
  cpaPayloadTy finishCpaHC finishCpaHC_cost finishCpaHC_queries)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (
  authCkSendKB authCkRecvKB authMkSendPreKB authMkRecvPreKB cpaSendSlotKB cpaRecvKC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKBranchCost (
  HsBranchBounds hsBranchBounds_of_ast)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKBranchCostPrf (
  Prf5Ast brPrf_recvFinishTagRunC_ast brPrf_finishAuthRecvMkC_ast
  brPrf_finishRecvUnmatchedMkPreC_ast)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.PqAstSpecs (
  dslCostSpec dslSizeSpec litSpec expr_cost_eq_astW comp_cost_eq_astW comp_queries_eq_astW)
open Computational.Proofs.WordRAM.Compile.Auto.AstMetric (astExprW astExprM)

section PrfBranchBounds

set_option allowUnsafeReducibility true in
attribute [local implicit_reducible]
  _root_.SignalPqxdh.LegacyCosted.pqChalIface
  _root_.SignalPqxdh.LegacyCosted.pqPrimIface
  _root_.SignalPqxdh.LegacyCosted.pqSamplers

private theorem finishCpaHC_ast {Γ₁ Γ₂ Δ : List PT}
    (fhst : Var Γ₁ authHybridStateFixedTy) (sh : Var Γ₂ idealShadowTy)
    (fresh isIdeal : Expr pqxdhOps Δ .bool)
    (p : Expr pqxdhOps Δ cpaPayloadTy) (aeadCt : Expr pqxdhOps Δ (B _root_.SignalPqxdh.authMaxWireLen))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    Prf5Ast (finishCpaHC fhst sh fresh isIdeal p aeadCt)
      (astExprW (dslCostSpec pqPrimIface) fresh + astExprW (dslCostSpec pqPrimIface) isIdeal +
        astExprW (dslCostSpec pqPrimIface) p + astExprW (dslCostSpec pqPrimIface) aeadCt + 17478)
      0
      3
      (astExprM (dslSizeSpec pqPrimIface) fresh + astExprM (dslSizeSpec pqPrimIface) isIdeal +
        astExprM (dslSizeSpec pqPrimIface) p + astExprM (dslSizeSpec pqPrimIface) aeadCt + 1800)
      (astExprM (litSpec pqPrimIface) fresh + astExprM (litSpec pqPrimIface) isIdeal +
        astExprM (litSpec pqPrimIface) p + astExprM (litSpec pqPrimIface) aeadCt + 100) where
  cost_ast := by
    rw [← comp_cost_eq_astW, ← expr_cost_eq_astW pqPrimIface, ← expr_cost_eq_astW pqPrimIface,
      ← expr_cost_eq_astW pqPrimIface, ← expr_cost_eq_astW pqPrimIface]
    exact (finishCpaHC_cost fhst sh fresh isIdeal p aeadCt).le
  r64_ast := by auto_ast
  queries_ast := by
    rw [← comp_queries_eq_astW]
    exact (finishCpaHC_queries fhst sh fresh isIdeal p aeadCt).le
  size_ast := by auto_ast
  lit_ast := by auto_ast

/-! ### Public hoisted branch bounds -/

section AuthCkSendKB
variable (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
  (idx : Var Γ₁ .nat) (chalP : Var Γ₂ (.prod (B 32) (B 32)))
  (fhst : Var Γ₃ authHybridStateFixedTy) (x : Var Γ₄ sendQTy)
  [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
  {Γsh : List (Ty pqSig)} (sh : Var Γsh idealShadowTy) [Ext Γsh Δ]

private theorem authCkSendKB_bounds :
    HsBranchBounds (authCkSendKB S K_on K_ro opk (Δ := Δ) idx chalP fhst x sh)
      (82800 + 13469 * K_on + 16000 * min K_on S.N_dh + 531 * K_ro)
      2 (32 + 26 * min K_on S.N_dh) (12000 + 30 * bits K_on + 10 * bits K_ro) 4000 := by
  have _ : bits (min K_on S.N_dh) ≤ bits K_on := bits_mono (Nat.min_le_left _ _)
  exact hsBranchBounds_of_ast _
    (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast)

theorem authCkSendKB_cost_le :
    (authCkSendKB S K_on K_ro opk (Δ := Δ) idx chalP fhst x sh).cost ≤
      82800 + 13469 * K_on + 16000 * min K_on S.N_dh + 531 * K_ro :=
  (authCkSendKB_bounds S K_on K_ro opk idx chalP fhst x sh).1

theorem authCkSendKB_r64_le :
    (authCkSendKB S K_on K_ro opk (Δ := Δ) idx chalP fhst x sh).queries (fun _ => 0) (sampR64W rfl) ≤ 2 :=
  (authCkSendKB_bounds S K_on K_ro opk idx chalP fhst x sh).2.1

theorem authCkSendKB_queries_prim_le :
    (authCkSendKB S K_on K_ro opk (Δ := Δ) idx chalP fhst x sh).queries
        primIfacePrimQueryWeight samplerZeroQueryWeight ≤ 32 + 26 * min K_on S.N_dh :=
  (authCkSendKB_bounds S K_on K_ro opk idx chalP fhst x sh).2.2.1

theorem authCkSendKB_size_le :
    (authCkSendKB S K_on K_ro opk (Δ := Δ) idx chalP fhst x sh).size ≤ 12000 + 30 * bits K_on + 10 * bits K_ro :=
  (authCkSendKB_bounds S K_on K_ro opk idx chalP fhst x sh).2.2.2.1

theorem authCkSendKB_litSize_le :
    compLitSize (authCkSendKB S K_on K_ro opk (Δ := Δ) idx chalP fhst x sh) ≤ 4000 :=
  (authCkSendKB_bounds S K_on K_ro opk idx chalP fhst x sh).2.2.2.2

end AuthCkSendKB

section AuthCkRecvKB
variable (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
  (idx : Var Γ₁ .nat) (chalP : Var Γ₂ (.prod (B 32) (B 32)))
  (fhst : Var Γ₃ authHybridStateFixedTy) (x : Var Γ₄ recvQTy)
  [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
  {Γsh : List (Ty pqSig)} (sh : Var Γsh idealShadowTy) [Ext Γsh Δ]

private theorem authCkRecvKB_bounds :
    HsBranchBounds (authCkRecvKB S K_on K_ro opk (Δ := Δ) idx chalP fhst x sh)
      (67200 + 13469 * K_on + 28000 * min K_on S.N_dh + 531 * K_ro)
      2 (20 + 26 * min K_on S.N_dh) (20000 + 64 * bits K_on + 10 * bits K_ro) 4000 := by
  have _ : bits (min K_on S.N_dh) ≤ bits K_on := bits_mono (Nat.min_le_left _ _)
  exact hsBranchBounds_of_ast _
    (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast)

theorem authCkRecvKB_cost_le :
    (authCkRecvKB S K_on K_ro opk (Δ := Δ) idx chalP fhst x sh).cost ≤
      67200 + 13469 * K_on + 28000 * min K_on S.N_dh + 531 * K_ro :=
  (authCkRecvKB_bounds S K_on K_ro opk idx chalP fhst x sh).1

theorem authCkRecvKB_r64_le :
    (authCkRecvKB S K_on K_ro opk (Δ := Δ) idx chalP fhst x sh).queries (fun _ => 0) (sampR64W rfl) ≤ 2 :=
  (authCkRecvKB_bounds S K_on K_ro opk idx chalP fhst x sh).2.1

theorem authCkRecvKB_queries_prim_le :
    (authCkRecvKB S K_on K_ro opk (Δ := Δ) idx chalP fhst x sh).queries
        primIfacePrimQueryWeight samplerZeroQueryWeight ≤ 20 + 26 * min K_on S.N_dh :=
  (authCkRecvKB_bounds S K_on K_ro opk idx chalP fhst x sh).2.2.1

theorem authCkRecvKB_size_le :
    (authCkRecvKB S K_on K_ro opk (Δ := Δ) idx chalP fhst x sh).size ≤ 20000 + 64 * bits K_on + 10 * bits K_ro :=
  (authCkRecvKB_bounds S K_on K_ro opk idx chalP fhst x sh).2.2.2.1

theorem authCkRecvKB_litSize_le :
    compLitSize (authCkRecvKB S K_on K_ro opk (Δ := Δ) idx chalP fhst x sh) ≤ 4000 :=
  (authCkRecvKB_bounds S K_on K_ro opk idx chalP fhst x sh).2.2.2.2

end AuthCkRecvKB

section AuthMkSendPreKB
variable (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
  (core : Var Γ₁ prfMkCoreTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ]
  {Γsh : List (Ty pqSig)} (sh : Var Γsh idealShadowTy) [Ext Γsh Δ]

private theorem authMkSendPreKB_bounds :
    HsBranchBounds (authMkSendPreKB S K_on K_ro opk (Δ := Δ) core x sh)
      (82800 + 9469 * K_on + 16000 * min K_on S.N_dh + 531 * K_ro)
      2 (32 + 26 * min K_on S.N_dh) (12000 + 50 * bits K_on + 10 * bits K_ro) 4000 := by
  have _ : bits (min K_on S.N_dh) ≤ bits K_on := bits_mono (Nat.min_le_left _ _)
  refine hsBranchBounds_of_ast _ ?_ (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast)
  cases opk
  all_goals auto_ast

theorem authMkSendPreKB_cost_le :
    (authMkSendPreKB S K_on K_ro opk (Δ := Δ) core x sh).cost ≤
      82800 + 9469 * K_on + 16000 * min K_on S.N_dh + 531 * K_ro :=
  (authMkSendPreKB_bounds S K_on K_ro opk core x sh).1

theorem authMkSendPreKB_r64_le :
    (authMkSendPreKB S K_on K_ro opk (Δ := Δ) core x sh).queries (fun _ => 0) (sampR64W rfl) ≤ 2 :=
  (authMkSendPreKB_bounds S K_on K_ro opk core x sh).2.1

theorem authMkSendPreKB_queries_prim_le :
    (authMkSendPreKB S K_on K_ro opk (Δ := Δ) core x sh).queries
        primIfacePrimQueryWeight samplerZeroQueryWeight ≤ 32 + 26 * min K_on S.N_dh :=
  (authMkSendPreKB_bounds S K_on K_ro opk core x sh).2.2.1

theorem authMkSendPreKB_size_le :
    (authMkSendPreKB S K_on K_ro opk (Δ := Δ) core x sh).size ≤ 12000 + 50 * bits K_on + 10 * bits K_ro :=
  (authMkSendPreKB_bounds S K_on K_ro opk core x sh).2.2.2.1

theorem authMkSendPreKB_litSize_le :
    compLitSize (authMkSendPreKB S K_on K_ro opk (Δ := Δ) core x sh) ≤ 4000 :=
  (authMkSendPreKB_bounds S K_on K_ro opk core x sh).2.2.2.2

end AuthMkSendPreKB

section AuthMkRecvPreKB
variable (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
  (core : Var Γ₁ prfMkCoreTy) (x : Var Γ₂ recvQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ]
  {Γsh : List (Ty pqSig)} (sh : Var Γsh idealShadowTy) [Ext Γsh Δ]

private theorem authMkRecvPreKB_bounds :
    HsBranchBounds (authMkRecvPreKB S K_on K_ro opk (Δ := Δ) core x sh)
      (67400 + 9469 * K_on + 28000 * min K_on S.N_dh + 531 * K_ro)
      2 (20 + 26 * min K_on S.N_dh) (38600 + 96 * bits K_on + 2 * bits K_ro) 4000 := by
  have _ : bits (min K_on S.N_dh) ≤ bits K_on := bits_mono (Nat.min_le_left _ _)
  have _ := fun {Γt Δ'} (t : Var Γt _) r [Ext Γt Δ'] =>
    (brPrf_recvFinishTagRunC_ast S K_on (Δ := Δ') t r).cost_ast
  have _ := fun {Γt Δ'} (t : Var Γt _) r [Ext Γt Δ'] =>
    (brPrf_recvFinishTagRunC_ast S K_on (Δ := Δ') t r).r64_ast
  have _ := fun {Γt Δ'} (t : Var Γt _) r [Ext Γt Δ'] =>
    (brPrf_recvFinishTagRunC_ast S K_on (Δ := Δ') t r).queries_ast
  have _ := fun {Γt Δ'} (t : Var Γt _) r [Ext Γt Δ'] =>
    (brPrf_recvFinishTagRunC_ast S K_on (Δ := Δ') t r).size_ast
  have _ := fun {Γt Δ'} (t : Var Γt _) r [Ext Γt Δ'] =>
    (brPrf_recvFinishTagRunC_ast S K_on (Δ := Δ') t r).lit_ast
  have _ := fun {Γm Γp Δ'} (m : Var Γm _) (p : Var Γp _) d r1 c1 rc ca mk [Ext Γm Δ'] [Ext Γp Δ'] =>
    (brPrf_finishAuthRecvMkC_ast S K_on (Δ := Δ') m p d r1 c1 rc ca mk).cost_ast
  have _ := fun {Γm Γp Δ'} (m : Var Γm _) (p : Var Γp _) d r1 c1 rc ca mk [Ext Γm Δ'] [Ext Γp Δ'] =>
    (brPrf_finishAuthRecvMkC_ast S K_on (Δ := Δ') m p d r1 c1 rc ca mk).r64_ast
  have _ := fun {Γm Γp Δ'} (m : Var Γm _) (p : Var Γp _) d r1 c1 rc ca mk [Ext Γm Δ'] [Ext Γp Δ'] =>
    (brPrf_finishAuthRecvMkC_ast S K_on (Δ := Δ') m p d r1 c1 rc ca mk).queries_ast
  have _ := fun {Γm Γp Δ'} (m : Var Γm _) (p : Var Γp _) d r1 c1 rc ca mk [Ext Γm Δ'] [Ext Γp Δ'] =>
    (brPrf_finishAuthRecvMkC_ast S K_on (Δ := Δ') m p d r1 c1 rc ca mk).size_ast
  have _ := fun {Γm Γp Δ'} (m : Var Γm _) (p : Var Γp _) d r1 c1 rc ca mk [Ext Γm Δ'] [Ext Γp Δ'] =>
    (brPrf_finishAuthRecvMkC_ast S K_on (Δ := Δ') m p d r1 c1 rc ca mk).lit_ast
  have _ := fun {Γc Γm Γp Δ'} (co : Var Γc _) (m : Var Γm _) (p : Var Γp _) d r1 s? rs rc
      [Ext Γc Δ'] [Ext Γm Δ'] [Ext Γp Δ'] =>
    (brPrf_finishRecvUnmatchedMkPreC_ast S K_on (Δ := Δ') co m p d r1 s? rs rc).cost_ast
  have _ := fun {Γc Γm Γp Δ'} (co : Var Γc _) (m : Var Γm _) (p : Var Γp _) d r1 s? rs rc
      [Ext Γc Δ'] [Ext Γm Δ'] [Ext Γp Δ'] =>
    (brPrf_finishRecvUnmatchedMkPreC_ast S K_on (Δ := Δ') co m p d r1 s? rs rc).r64_ast
  have _ := fun {Γc Γm Γp Δ'} (co : Var Γc _) (m : Var Γm _) (p : Var Γp _) d r1 s? rs rc
      [Ext Γc Δ'] [Ext Γm Δ'] [Ext Γp Δ'] =>
    (brPrf_finishRecvUnmatchedMkPreC_ast S K_on (Δ := Δ') co m p d r1 s? rs rc).queries_ast
  have _ := fun {Γc Γm Γp Δ'} (co : Var Γc _) (m : Var Γm _) (p : Var Γp _) d r1 s? rs rc
      [Ext Γc Δ'] [Ext Γm Δ'] [Ext Γp Δ'] =>
    (brPrf_finishRecvUnmatchedMkPreC_ast S K_on (Δ := Δ') co m p d r1 s? rs rc).size_ast
  have _ := fun {Γc Γm Γp Δ'} (co : Var Γc _) (m : Var Γm _) (p : Var Γp _) d r1 s? rs rc
      [Ext Γc Δ'] [Ext Γm Δ'] [Ext Γp Δ'] =>
    (brPrf_finishRecvUnmatchedMkPreC_ast S K_on (Δ := Δ') co m p d r1 s? rs rc).lit_ast
  exact hsBranchBounds_of_ast _
    (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast)

theorem authMkRecvPreKB_cost_le :
    (authMkRecvPreKB S K_on K_ro opk (Δ := Δ) core x sh).cost ≤
      67400 + 9469 * K_on + 28000 * min K_on S.N_dh + 531 * K_ro :=
  (authMkRecvPreKB_bounds S K_on K_ro opk core x sh).1

theorem authMkRecvPreKB_r64_le :
    (authMkRecvPreKB S K_on K_ro opk (Δ := Δ) core x sh).queries (fun _ => 0) (sampR64W rfl) ≤ 2 :=
  (authMkRecvPreKB_bounds S K_on K_ro opk core x sh).2.1

theorem authMkRecvPreKB_queries_prim_le :
    (authMkRecvPreKB S K_on K_ro opk (Δ := Δ) core x sh).queries
        primIfacePrimQueryWeight samplerZeroQueryWeight ≤ 20 + 26 * min K_on S.N_dh :=
  (authMkRecvPreKB_bounds S K_on K_ro opk core x sh).2.2.1

/-- Tighter `K_ro` coefficient than `authMkRecvPreKB_size_le`; used by the
`prfMsgKeys1KeyKindProgH` program-size budget. -/
theorem authMkRecvPreKB_size_tight_le :
    (authMkRecvPreKB S K_on K_ro opk (Δ := Δ) core x sh).size ≤ 38600 + 96 * bits K_on + 2 * bits K_ro :=
  (authMkRecvPreKB_bounds S K_on K_ro opk core x sh).2.2.2.1

theorem authMkRecvPreKB_size_le :
    (authMkRecvPreKB S K_on K_ro opk (Δ := Δ) core x sh).size ≤ 40000 + 100 * bits K_on + 10 * bits K_ro :=
  (authMkRecvPreKB_size_tight_le S K_on K_ro opk core x sh).trans (by omega)

theorem authMkRecvPreKB_litSize_le :
    compLitSize (authMkRecvPreKB S K_on K_ro opk (Δ := Δ) core x sh) ≤ 4000 :=
  (authMkRecvPreKB_bounds S K_on K_ro opk core x sh).2.2.2.2

end AuthMkRecvPreKB

section CpaSendSlotKB
variable (S : Setup) (K_on K_ro : ℕ) (opk allowPause : Bool)
  {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)} (idx : Var Γ₁ .nat) (ns : Var Γ₂ .nat)
  (fhst : Var Γ₃ authHybridStateFixedTy) (x : Var Γ₄ sendQTy)
  [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
  {Γsh : List (Ty pqSig)} (sh : Var Γsh idealShadowTy) [Ext Γsh Δ]

private theorem cpaSendSlotKB_bounds :
    HsBranchBounds (cpaSendSlotKB S K_on K_ro opk allowPause (Δ := Δ) idx ns fhst x sh)
      (90800 + 3969 * K_on + 1540 * min K_on S.N_dh + 531 * K_ro)
      2 (28 + 20 * min K_on S.N_dh) (12000 + 30 * bits K_on + 10 * bits K_ro) 4000 := by
  have _ : bits (min K_on S.N_dh) ≤ bits K_on := bits_mono (Nat.min_le_left _ _)
  have _ := fun {Γf Γs Δ'} (fh : Var Γf _) (s : Var Γs _) fr id p ct [Ext Γf Δ'] [Ext Γs Δ'] =>
    (finishCpaHC_ast (Δ := Δ') fh s fr id p ct).cost_ast
  have _ := fun {Γf Γs Δ'} (fh : Var Γf _) (s : Var Γs _) fr id p ct [Ext Γf Δ'] [Ext Γs Δ'] =>
    (finishCpaHC_ast (Δ := Δ') fh s fr id p ct).r64_ast
  have _ := fun {Γf Γs Δ'} (fh : Var Γf _) (s : Var Γs _) fr id p ct [Ext Γf Δ'] [Ext Γs Δ'] =>
    (finishCpaHC_ast (Δ := Δ') fh s fr id p ct).queries_ast
  have _ := fun {Γf Γs Δ'} (fh : Var Γf _) (s : Var Γs _) fr id p ct [Ext Γf Δ'] [Ext Γs Δ'] =>
    (finishCpaHC_ast (Δ := Δ') fh s fr id p ct).size_ast
  have _ := fun {Γf Γs Δ'} (fh : Var Γf _) (s : Var Γs _) fr id p ct [Ext Γf Δ'] [Ext Γs Δ'] =>
    (finishCpaHC_ast (Δ := Δ') fh s fr id p ct).lit_ast
  cases allowPause
  · simp only [cpaSendSlotKB, AuthCoreKArmsBaseH.cpaSendSlotKB,
      Bool.false_eq_true, ↓reduceIte, id_eq]
    exact hsBranchBounds_of_ast _
      (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast)
  · simp only [cpaSendSlotKB, AuthCoreKArmsBaseH.cpaSendSlotKB, ↓reduceIte]
    exact hsBranchBounds_of_ast _
      (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast)

theorem cpaSendSlotKB_cost_le :
    (cpaSendSlotKB S K_on K_ro opk allowPause (Δ := Δ) idx ns fhst x sh).cost ≤
      90800 + 3969 * K_on + 1540 * min K_on S.N_dh + 531 * K_ro :=
  (cpaSendSlotKB_bounds S K_on K_ro opk allowPause idx ns fhst x sh).1

theorem cpaSendSlotKB_r64_le :
    (cpaSendSlotKB S K_on K_ro opk allowPause (Δ := Δ) idx ns fhst x sh).queries (fun _ => 0) (sampR64W rfl) ≤ 2 :=
  (cpaSendSlotKB_bounds S K_on K_ro opk allowPause idx ns fhst x sh).2.1

theorem cpaSendSlotKB_queries_prim_le :
    (cpaSendSlotKB S K_on K_ro opk allowPause (Δ := Δ) idx ns fhst x sh).queries
        primIfacePrimQueryWeight samplerZeroQueryWeight ≤ 28 + 20 * min K_on S.N_dh :=
  (cpaSendSlotKB_bounds S K_on K_ro opk allowPause idx ns fhst x sh).2.2.1

theorem cpaSendSlotKB_size_le :
    (cpaSendSlotKB S K_on K_ro opk allowPause (Δ := Δ) idx ns fhst x sh).size ≤
      12000 + 30 * bits K_on + 10 * bits K_ro :=
  (cpaSendSlotKB_bounds S K_on K_ro opk allowPause idx ns fhst x sh).2.2.2.1

theorem cpaSendSlotKB_litSize_le :
    compLitSize (cpaSendSlotKB S K_on K_ro opk allowPause (Δ := Δ) idx ns fhst x sh) ≤ 4000 :=
  (cpaSendSlotKB_bounds S K_on K_ro opk allowPause idx ns fhst x sh).2.2.2.2

end CpaSendSlotKB

section CpaRecvKC
variable (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
  (fhst : Var Γ₁ authHybridStateFixedTy) (x : Var Γ₂ recvQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ]
  {Γsh : List (Ty pqSig)} (sh : Var Γsh idealShadowTy) [Ext Γsh Δ]

private theorem cpaRecvKC_bounds :
    HsBranchBounds (cpaRecvKC S K_on K_ro opk (Δ := Δ) fhst x sh)
      (83800 + 3969 * K_on + 1540 * min K_on S.N_dh + 7450 * min K_on S.N_sess_tot + 531 * K_ro)
      2 (25 + 20 * min K_on S.N_dh + 10 * min K_on S.N_sess_tot)
      (12000 + 30 * bits K_on + 10 * bits K_ro) 4000 := by
  have _ : bits (min K_on S.N_dh) ≤ bits K_on := bits_mono (Nat.min_le_left _ _)
  have _ : bits (min K_on S.N_sess_tot) ≤ bits K_on := bits_mono (Nat.min_le_left _ _)
  exact hsBranchBounds_of_ast _
    (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast)

theorem cpaRecvKC_cost_le :
    (cpaRecvKC S K_on K_ro opk (Δ := Δ) fhst x sh).cost ≤
      83800 + 3969 * K_on + 1540 * min K_on S.N_dh + 7450 * min K_on S.N_sess_tot + 531 * K_ro :=
  (cpaRecvKC_bounds S K_on K_ro opk fhst x sh).1

theorem cpaRecvKC_r64_le :
    (cpaRecvKC S K_on K_ro opk (Δ := Δ) fhst x sh).queries (fun _ => 0) (sampR64W rfl) ≤ 2 :=
  (cpaRecvKC_bounds S K_on K_ro opk fhst x sh).2.1

theorem cpaRecvKC_queries_prim_le :
    (cpaRecvKC S K_on K_ro opk (Δ := Δ) fhst x sh).queries
        primIfacePrimQueryWeight samplerZeroQueryWeight ≤
      25 + 20 * min K_on S.N_dh + 10 * min K_on S.N_sess_tot :=
  (cpaRecvKC_bounds S K_on K_ro opk fhst x sh).2.2.1

theorem cpaRecvKC_size_le :
    (cpaRecvKC S K_on K_ro opk (Δ := Δ) fhst x sh).size ≤ 12000 + 30 * bits K_on + 10 * bits K_ro :=
  (cpaRecvKC_bounds S K_on K_ro opk fhst x sh).2.2.2.1

theorem cpaRecvKC_litSize_le :
    compLitSize (cpaRecvKC S K_on K_ro opk (Δ := Δ) fhst x sh) ≤ 4000 :=
  (cpaRecvKC_bounds S K_on K_ro opk fhst x sh).2.2.2.2

end CpaRecvKC

end PrfBranchBounds

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKBranchCostPrfH
