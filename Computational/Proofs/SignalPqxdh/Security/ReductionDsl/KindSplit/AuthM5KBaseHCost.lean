/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfHoistCost -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapHCost -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.PqAstSpecs
import Computational.Proofs.WordRAM.Compile.Auto.AstMetric
meta import Computational.Proofs.WordRAM.Compile.Auto.AstTactic

/-!
# Cost, Size, `.random64`, and Query Bounds for `AuthM5KBaseH`

Provides modular step-cost, syntax-tree size, literal-size, `.random64`-coin, and primitive-query
bounds for all five hoisted Audit M5 building blocks in `AuthM5KBaseH`:
`prepareAuthM5SendHC`, `finishAuthM5SendNoPHC`, `finishNonIdealSendHC`, `finishUnifSendHC`, and
`prepareAuthM5RecvHC`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseHCost

open _root_.SignalPqxdh (Setup authMaxMsgLen authMaxWireLen)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface PSamp B)
open _root_.ReductionDsl (Ty Var Expr Comp Iface bits)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  exprLitSize compLitSize pqOpLitSize sampR64W r64W)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  PT Ext v bindV letV caseOptV eCaseOpt optSnd
  samplePrim queryPrim primW primWS
  msgKeysTy idealShadowTy sendQTy recvQTy
  peIkAPk pkbIkB pkbSpkB pkbOpkB? pkbPqspkB iasMk
  aNone queries_letC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (
  authM5StateTy preparedM5SendTy
  pmsSid pmsUEntry pmsFlags pmsIsIdeal pmsBundle pmsKeys7
  pmsEkAPk pmsKemCt pmsEphAPk pmsDrKey pmsRkCk pmsRk1 pmsCk1_0
  finishAuthM5SendNoPE)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost (
  finishAuthM5SendNoPE_size_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH (
  prepareAuthM5SendHC finishAuthM5SendNoPHC finishNonIdealSendHC finishUnifSendHC
  prepareAuthM5RecvHC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.PqAstSpecs (
  dslSizeSpec expr_size_eq_astM comp_size_eq_astM dslCostSpec expr_cost_eq_astW comp_cost_eq_astW
  comp_queries_eq_astW litSpec expr_lit_eq_astM comp_lit_le_astM
  astM_let2_guard_le astW_let2_guard_le)

/-! ## Section 1: `prepareAuthM5SendHC` -/

theorem prepareAuthM5SendHC_cost_le (checkAuth : Bool) (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT} (idealFreshAead : Expr pqxdhOps Δ .bool)
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (prepareAuthM5SendHC checkAuth S K_on K_ro opk idealFreshAead mst x).cost ≤
      idealFreshAead.cost + 36000 + K_on * 3600 + min K_on S.N_dh * 1400 + K_ro * 550 := by
  rw [comp_cost_eq_astW, expr_cost_eq_astW pqPrimIface idealFreshAead]
  refine (astW_let2_guard_le _ _ _ _ _ _ _).trans ?_
  cases opk
  · simp only [Bool.false_eq_true, ↓reduceIte]
    auto_ast
  · simp only [↓reduceIte]
    auto_ast

theorem prepareAuthM5SendHC_r64_eq (checkAuth : Bool) (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT} (idealFreshAead : Expr pqxdhOps Δ .bool)
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (prepareAuthM5SendHC checkAuth S K_on K_ro opk idealFreshAead mst x).queries
      (fun _ => 0) (sampR64W rfl) = 0 := by
  rw [comp_queries_eq_astW]
  refine Nat.eq_zero_of_le_zero ((astW_let2_guard_le _ _ _ _ _ _ _).trans ?_)
  cases opk
  · simp only [Bool.false_eq_true, ↓reduceIte]
    auto_ast
  · simp only [↓reduceIte]
    auto_ast

theorem prepareAuthM5SendHC_prim_le (checkAuth : Bool) (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT} (idealFreshAead : Expr pqxdhOps Δ .bool)
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (prepareAuthM5SendHC checkAuth S K_on K_ro opk idealFreshAead mst x).queries primW primWS ≤
      min K_on S.N_dh * 9 + 25 := by
  rw [comp_queries_eq_astW]
  refine (astW_let2_guard_le _ _ _ _ _ _ _).trans ?_
  cases opk
  · simp only [Bool.false_eq_true, ↓reduceIte]
    auto_ast
  · simp only [↓reduceIte]
    auto_ast

theorem prepareAuthM5SendHC_size_le (checkAuth : Bool) (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT} (idealFreshAead : Expr pqxdhOps Δ .bool)
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (prepareAuthM5SendHC checkAuth S K_on K_ro opk idealFreshAead mst x).size ≤
      idealFreshAead.size + 1500 + 8 * bits K_on + 12 * bits (min K_on S.N_dh) + 2 * bits K_ro ∧
    compLitSize (prepareAuthM5SendHC checkAuth S K_on K_ro opk idealFreshAead mst x) ≤
      exprLitSize idealFreshAead + 100 := by
  constructor
  · rw [comp_size_eq_astM, expr_size_eq_astM pqPrimIface idealFreshAead]
    refine (astM_let2_guard_le _ _ _ _ _ _ _).trans ?_
    cases opk
    · simp only [Bool.false_eq_true, ↓reduceIte]
      auto_ast
    · simp only [↓reduceIte]
      auto_ast
  · rw [expr_lit_eq_astM pqPrimIface idealFreshAead]
    refine (comp_lit_le_astM _).trans ((astM_let2_guard_le _ _ _ _ _ _ _).trans ?_)
    cases opk
    · simp only [Bool.false_eq_true, ↓reduceIte]
      auto_ast
    · simp only [↓reduceIte]
      auto_ast

/-! ## Section 2: `finishAuthM5SendNoPHC`, `finishNonIdealSendHC`, `finishUnifSendHC` -/

theorem finishAuthM5SendNoPHC_cost_le {Γ : List PT}
    (p : Expr pqxdhOps Γ preparedM5SendTy)
    (mkSeed ck1_1 : Expr pqxdhOps Γ (B 32))
    (spqrSalt? : Expr pqxdhOps Γ (.opt (B 32)))
    (pqMsg : Expr pqxdhOps Γ (B authMaxWireLen))
    (mk : Expr pqxdhOps Γ msgKeysTy)
    (ad : Expr pqxdhOps Γ (B 8318))
    (aeadCt : Expr pqxdhOps Γ (B authMaxWireLen))
    (msgPlain : Expr pqxdhOps Γ (B authMaxMsgLen))
    (mst : Expr pqxdhOps Γ authM5StateTy)
    (sh : Expr pqxdhOps Γ idealShadowTy) :
    (finishAuthM5SendNoPHC p mkSeed ck1_1 spqrSalt? pqMsg mk ad aeadCt msgPlain mst sh).cost ≤
      p.cost + mst.cost + sh.cost + mkSeed.cost + ck1_1.cost + spqrSalt?.cost + pqMsg.cost +
      mk.cost + ad.cost + aeadCt.cost + msgPlain.cost + 12500 := by
  rw [comp_cost_eq_astW, expr_cost_eq_astW pqPrimIface p, expr_cost_eq_astW pqPrimIface mst,
    expr_cost_eq_astW pqPrimIface sh, expr_cost_eq_astW pqPrimIface mkSeed,
    expr_cost_eq_astW pqPrimIface ck1_1, expr_cost_eq_astW pqPrimIface spqrSalt?,
    expr_cost_eq_astW pqPrimIface pqMsg, expr_cost_eq_astW pqPrimIface mk,
    expr_cost_eq_astW pqPrimIface ad, expr_cost_eq_astW pqPrimIface aeadCt,
    expr_cost_eq_astW pqPrimIface msgPlain]
  auto_ast

theorem finishAuthM5SendNoPHC_r64_eq {Γ : List PT}
    (p : Expr pqxdhOps Γ preparedM5SendTy)
    (mkSeed ck1_1 : Expr pqxdhOps Γ (B 32))
    (spqrSalt? : Expr pqxdhOps Γ (.opt (B 32)))
    (pqMsg : Expr pqxdhOps Γ (B authMaxWireLen))
    (mk : Expr pqxdhOps Γ msgKeysTy)
    (ad : Expr pqxdhOps Γ (B 8318))
    (aeadCt : Expr pqxdhOps Γ (B authMaxWireLen))
    (msgPlain : Expr pqxdhOps Γ (B authMaxMsgLen))
    (mst : Expr pqxdhOps Γ authM5StateTy)
    (sh : Expr pqxdhOps Γ idealShadowTy) :
    (finishAuthM5SendNoPHC p mkSeed ck1_1 spqrSalt? pqMsg mk ad aeadCt msgPlain mst sh).queries
      (fun _ => 0) (sampR64W rfl) = 0 := by
  rw [comp_queries_eq_astW]
  exact Nat.eq_zero_of_le_zero (by auto_ast)

theorem finishAuthM5SendNoPHC_prim_le {Γ : List PT}
    (p : Expr pqxdhOps Γ preparedM5SendTy)
    (mkSeed ck1_1 : Expr pqxdhOps Γ (B 32))
    (spqrSalt? : Expr pqxdhOps Γ (.opt (B 32)))
    (pqMsg : Expr pqxdhOps Γ (B authMaxWireLen))
    (mk : Expr pqxdhOps Γ msgKeysTy)
    (ad : Expr pqxdhOps Γ (B 8318))
    (aeadCt : Expr pqxdhOps Γ (B authMaxWireLen))
    (msgPlain : Expr pqxdhOps Γ (B authMaxMsgLen))
    (mst : Expr pqxdhOps Γ authM5StateTy)
    (sh : Expr pqxdhOps Γ idealShadowTy) :
    (finishAuthM5SendNoPHC p mkSeed ck1_1 spqrSalt? pqMsg mk ad aeadCt msgPlain mst sh).queries
      primW primWS ≤ 3 := by
  rw [comp_queries_eq_astW]
  auto_ast

theorem finishAuthM5SendNoPHC_size_le {Γ : List PT}
    (p : Expr pqxdhOps Γ preparedM5SendTy)
    (mkSeed ck1_1 : Expr pqxdhOps Γ (B 32))
    (spqrSalt? : Expr pqxdhOps Γ (.opt (B 32)))
    (pqMsg : Expr pqxdhOps Γ (B authMaxWireLen))
    (mk : Expr pqxdhOps Γ msgKeysTy)
    (ad : Expr pqxdhOps Γ (B 8318))
    (aeadCt : Expr pqxdhOps Γ (B authMaxWireLen))
    (msgPlain : Expr pqxdhOps Γ (B authMaxMsgLen))
    (mst : Expr pqxdhOps Γ authM5StateTy)
    (sh : Expr pqxdhOps Γ idealShadowTy) :
    (finishAuthM5SendNoPHC p mkSeed ck1_1 spqrSalt? pqMsg mk ad aeadCt msgPlain mst sh).size ≤
      p.size + mst.size + sh.size + mkSeed.size + ck1_1.size + spqrSalt?.size + pqMsg.size +
      mk.size + ad.size + aeadCt.size + msgPlain.size + 1600 ∧
    compLitSize
      (finishAuthM5SendNoPHC p mkSeed ck1_1 spqrSalt? pqMsg mk ad aeadCt msgPlain mst sh) =
      exprLitSize p + exprLitSize mst + exprLitSize sh + exprLitSize mkSeed + exprLitSize ck1_1 +
      exprLitSize spqrSalt? + exprLitSize pqMsg + exprLitSize mk + exprLitSize ad +
      exprLitSize aeadCt + exprLitSize msgPlain := by
  constructor
  · rw [comp_size_eq_astM, expr_size_eq_astM pqPrimIface p, expr_size_eq_astM pqPrimIface mst,
      expr_size_eq_astM pqPrimIface sh, expr_size_eq_astM pqPrimIface mkSeed,
      expr_size_eq_astM pqPrimIface ck1_1, expr_size_eq_astM pqPrimIface spqrSalt?,
      expr_size_eq_astM pqPrimIface pqMsg, expr_size_eq_astM pqPrimIface mk,
      expr_size_eq_astM pqPrimIface ad, expr_size_eq_astM pqPrimIface aeadCt,
      expr_size_eq_astM pqPrimIface msgPlain]
    auto_ast
  · simp only [finishAuthM5SendNoPHC, letV, bindV, caseOptV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      pmsSid, pmsUEntry, pmsFlags, pmsIsIdeal, pmsBundle, pmsKeys7, pmsEkAPk, pmsKemCt, pmsEphAPk,
      pmsDrKey, pmsRkCk, pmsRk1, pmsCk1_0,
      peIkAPk, pkbIkB, pkbSpkB, pkbOpkB?, pkbPqspkB, optSnd, eCaseOpt, iasMk, queryPrim,
      compLitSize, exprLitSize, finishAuthM5SendNoPE_size_le, v, Ext.wk]
    omega

theorem finishNonIdealSendHC_cost_le {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) (sh : Var Γ₃ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (finishNonIdealSendHC p mst sh (Δ := Δ)).cost ≤ 72000 := by
  rw [comp_cost_eq_astW]
  auto_ast

theorem finishNonIdealSendHC_r64_eq {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) (sh : Var Γ₃ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (finishNonIdealSendHC p mst sh (Δ := Δ)).queries (fun _ => 0) (sampR64W rfl) = 0 := by
  rw [comp_queries_eq_astW]
  exact Nat.eq_zero_of_le_zero (by auto_ast)

theorem finishNonIdealSendHC_prim_le {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) (sh : Var Γ₃ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (finishNonIdealSendHC p mst sh (Δ := Δ)).queries primW primWS ≤ 8 := by
  rw [comp_queries_eq_astW]
  auto_ast

theorem finishNonIdealSendHC_size_le {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) (sh : Var Γ₃ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (finishNonIdealSendHC p mst sh (Δ := Δ)).size ≤ 2300 ∧
    compLitSize (finishNonIdealSendHC p mst sh (Δ := Δ)) ≤ 50 := by
  constructor
  · rw [comp_size_eq_astM]
    auto_ast
  · exact (comp_lit_le_astM _).trans (by auto_ast)

theorem finishUnifSendHC_cost_le {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy)
    (nonB2 : Var Γ₃ (.list (B 32))) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (finishUnifSendHC p mst nonB2 sh (Δ := Δ)).cost ≤ 102000 := by
  rw [comp_cost_eq_astW]
  auto_ast

theorem finishUnifSendHC_r64_eq {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy)
    (nonB2 : Var Γ₃ (.list (B 32))) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (finishUnifSendHC p mst nonB2 sh (Δ := Δ)).queries (fun _ => 0) (sampR64W rfl) = 0 := by
  rw [comp_queries_eq_astW]
  exact Nat.eq_zero_of_le_zero (by auto_ast)

theorem finishUnifSendHC_prim_le {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy)
    (nonB2 : Var Γ₃ (.list (B 32))) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (finishUnifSendHC p mst nonB2 sh (Δ := Δ)).queries primW primWS ≤ 8 := by
  rw [comp_queries_eq_astW]
  auto_ast

theorem finishUnifSendHC_size_le {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy)
    (nonB2 : Var Γ₃ (.list (B 32))) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (finishUnifSendHC p mst nonB2 sh (Δ := Δ)).size ≤ 4100 ∧
    compLitSize (finishUnifSendHC p mst nonB2 sh (Δ := Δ)) ≤ 60 := by
  constructor
  · rw [comp_size_eq_astM]
    auto_ast
  · exact (comp_lit_le_astM _).trans (by auto_ast)

/-! ## Section 3: `prepareAuthM5RecvHC` -/

theorem prepareAuthM5RecvHC_cost_le (checkAuth : Bool) (S : Setup) (K_on : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy) (sh : Var Γ₃ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (prepareAuthM5RecvHC checkAuth S K_on opk mst x sh (Δ := Δ)).cost ≤
      34000 + K_on * 260 + min K_on S.N_dh * 8100 := by
  rw [comp_cost_eq_astW]
  refine (astW_let2_guard_le _ _ _ _ _ _ _).trans ?_
  cases opk
  · simp only [Bool.false_eq_true, ↓reduceIte]
    auto_ast
  · simp only [↓reduceIte]
    auto_ast

theorem prepareAuthM5RecvHC_r64_eq (checkAuth : Bool) (S : Setup) (K_on : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy) (sh : Var Γ₃ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (prepareAuthM5RecvHC checkAuth S K_on opk mst x sh (Δ := Δ)).queries
      (fun _ => 0) (sampR64W rfl) = 0 := by
  rw [comp_queries_eq_astW]
  refine Nat.eq_zero_of_le_zero ((astW_let2_guard_le _ _ _ _ _ _ _).trans ?_)
  cases opk
  · simp only [Bool.false_eq_true, ↓reduceIte]
    auto_ast
  · simp only [↓reduceIte]
    auto_ast

theorem prepareAuthM5RecvHC_prim_le (checkAuth : Bool) (S : Setup) (K_on : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy) (sh : Var Γ₃ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (prepareAuthM5RecvHC checkAuth S K_on opk mst x sh (Δ := Δ)).queries primW primWS ≤
      min K_on S.N_dh * 11 + 11 := by
  rw [comp_queries_eq_astW]
  refine (astW_let2_guard_le _ _ _ _ _ _ _).trans ?_
  cases opk
  · simp only [Bool.false_eq_true, ↓reduceIte]
    auto_ast
  · simp only [↓reduceIte]
    auto_ast

theorem prepareAuthM5RecvHC_size_le (checkAuth : Bool) (S : Setup) (K_on : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy) (sh : Var Γ₃ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (prepareAuthM5RecvHC checkAuth S K_on opk mst x sh (Δ := Δ)).size ≤
      2200 + 8 * bits K_on + 4 * bits (min K_on S.N_dh) ∧
    compLitSize (prepareAuthM5RecvHC checkAuth S K_on opk mst x sh (Δ := Δ)) ≤ 100 := by
  constructor
  · rw [comp_size_eq_astM]
    refine (astM_let2_guard_le _ _ _ _ _ _ _).trans ?_
    cases opk
    · simp only [Bool.false_eq_true, ↓reduceIte]
      auto_ast
    · simp only [↓reduceIte]
      auto_ast
  · refine (comp_lit_le_astM _).trans ((astM_let2_guard_le _ _ _ _ _ _ _).trans ?_)
    cases opk
    · simp only [Bool.false_eq_true, ↓reduceIte]
      auto_ast
    · simp only [↓reduceIte]
      auto_ast

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseHCost
