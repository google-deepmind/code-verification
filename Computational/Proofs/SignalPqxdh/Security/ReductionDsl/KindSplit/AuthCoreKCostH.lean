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
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKBranchCostPrfH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKBranchCostHmH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.PqAstSpecs
import Computational.Proofs.SignalPqxdh.AtomicLift
import Computational.Proofs.ReductionDsl.KindedCost
import Computational.Proofs.ReductionDsl.Size
import Computational.Proofs.WordRAM.Compile.Auto.AstMetric
meta import Computational.Proofs.WordRAM.Compile.Auto.AstTactic

/-!
# Per-Reduction `pqAtomicOps` PRF Bounds and Fuel Fold Lemmas (`H` Hoisted Programs)

Delegates all budget-fuel, init, finish, base-arm, RO-arm, and dispatch bounds to
`AuthCoreKCost`, retaining only the shadow-wrapped hoisted send/recv/post proofs for
`prfCk1KeyKindProgH`, `prfMsgKeys1KeyKindProgH`, and `prfHmac1KeyKindProgH`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostH

open _root_.ReductionDsl (Ty Var Comp Expr Iface pqAtomicSig pqAtomicOps bits bits_mono reductionSizeBudget)
open _root_.SignalPqxdh (Setup QueryBudget AuthQuery)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface pqPrfMkIface pqPrfHmacIface)
open _root_.SignalPqxdh.LegacyCosted (
  pqSig pqxdhOps msgKeyPrfOracle hmacPrfOracle chalIfacePrimQueryWeight)
open _root_.SignalPqxdh.Security (
  stepCostBudget authQueryKind authPrimIfacePrimQueryWeight authChalIfacePrimQueryWeight
  samplerZeroQueryWeight)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  embedTy compLitSize exprLitSize tlPrfMk tlPrfHmac tlPrfMk_sizeLe tlPrfHmac_sizeLe sampR64W)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (
  avlHeightCap)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  PT RSF bindV liftPrimComp prfCkStTy prfMkStTy prfMkCoreTy prfMkStepPreTy idealShadowTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac (hmStTy hmPreHTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels roBothAvlTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (
  prfCkKindInitC prfCkKindHandleC prfCkKindFinishC prfCk1KeyKindProgH
  prfMkKindInitC prfMkKindHandleC prfMkKindFinishC prfMsgKeys1KeyKindProgH mkPostRunC
  prfHmacKindInitC prfHmacKindHandleC prfHmacKindFinishC prfHmac1KeyKindProgH hmPostRunC shA)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (
  shadowArmC shadowFstC shadowInitC shadowBindC shadowBind2C
  shadowArmC_cost shadowArmC_size shadowArmC_queries shadowFstC_size shadowInitC_size
  shadowBindC_cost shadowBindC_size shadowBindC_queries
  shadowBind2C_cost shadowBind2C_size shadowBind2C_queries)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKBranchCostPrfH (
  authCkSendKB_cost_le authCkSendKB_r64_le authCkSendKB_queries_prim_le
  authCkSendKB_size_le authCkSendKB_litSize_le
  authCkRecvKB_cost_le authCkRecvKB_r64_le authCkRecvKB_queries_prim_le
  authCkRecvKB_size_le authCkRecvKB_litSize_le
  authMkSendPreKB_cost_le authMkSendPreKB_r64_le authMkSendPreKB_queries_prim_le
  authMkSendPreKB_size_le authMkSendPreKB_litSize_le
  authMkRecvPreKB_cost_le authMkRecvPreKB_r64_le authMkRecvPreKB_queries_prim_le
  authMkRecvPreKB_size_tight_le authMkRecvPreKB_litSize_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKBranchCostHmH (
  hmSendKC_cost_le hmSendKC_r64_le hmSendKC_queries_prim_le
  hmSendKC_size_le hmSendKC_litSize_le
  hmRecvKC_cost_le hmRecvKC_r64_le hmRecvKC_queries_prim_le
  hmRecvKC_size_le hmRecvKC_litSize_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCost (
  AtomicCsq Leg5 leg5_letV_p leg5_bindV leg5_liftPrimComp
  coreDispatch_csq liftSync_csq ckOnline_csq coreProg_size_le
  tlPrfMk_chalW tlPrfHmac_chalW ckBaseRo_csq mkBaseRo_csq hmBaseRo_csq)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.PqAstSpecs (
  comp_cost_eq_astW comp_queries_eq_astW comp_size_eq_astM comp_lit_le_astM
  v_cost v_size v_litSize)

set_option allowUnsafeReducibility true in
attribute [local implicit_reducible]
  _root_.SignalPqxdh.LegacyCosted.pqChalIface
  _root_.SignalPqxdh.LegacyCosted.pqPrimIface
  _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface
  _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface
  _root_.SignalPqxdh.LegacyCosted.pqSamplers

/-! ## §1. `AuthKindFuels.ofBudget`, `AuthCoreKArmsH` Bridges, & Shadow Combinators -/

section BudgetFuels

theorem ofBudget_K_cap_le (S : Setup) (b : QueryBudget) :
    (AuthKindFuels.ofBudget S b).K_cap ≤ 3 * b.q_total + 1 :=
  AuthCoreKCost.ofBudget_K_cap_le S b

theorem ofBudget_bits_K_cap_le_bits (S : Setup) (b : QueryBudget) :
    bits (AuthKindFuels.ofBudget S b).K_cap ≤ bits b.q_total + 2 :=
  AuthCoreKCost.ofBudget_bits_K_cap_le_bits S b

theorem ofBudget_bits_K_cap_le (S : Setup) (b : QueryBudget) :
    bits (AuthKindFuels.ofBudget S b).K_cap ≤ b.q_total + 3 :=
  AuthCoreKCost.ofBudget_bits_K_cap_le S b

theorem ofBudget_K_on_le (S : Setup) (b : QueryBudget) :
    (AuthKindFuels.ofBudget S b).K_on ≤ b.q_total :=
  AuthCoreKCost.ofBudget_K_on_le S b

theorem ofBudget_K_on1_le (S : Setup) (b : QueryBudget) :
    (AuthKindFuels.ofBudget S b).K_on1 ≤ b.q_total :=
  AuthCoreKCost.ofBudget_K_on1_le S b

theorem ofBudget_M_dh_le_M_on (S : Setup) (b : QueryBudget) :
    (AuthKindFuels.ofBudget S b).M_dh ≤ (AuthKindFuels.ofBudget S b).M_on :=
  AuthCoreKCost.ofBudget_M_dh_le_M_on S b

theorem ofBudget_M_sess_le_M_on (S : Setup) (b : QueryBudget) :
    (AuthKindFuels.ofBudget S b).M_sess ≤ (AuthKindFuels.ofBudget S b).M_on :=
  AuthCoreKCost.ofBudget_M_sess_le_M_on S b

theorem min_K_on_N_dh_le_K_on (S : Setup) (F : AuthKindFuels) :
    min F.K_on S.N_dh ≤ F.K_on :=
  AuthCoreKCost.min_K_on_N_dh_le_K_on S F

end BudgetFuels

private theorem leg5_bind_ret_p {ι : Type} {T : _root_.OracleSpec ι} {I : Iface pqSig T}
    {Γ : List PT} {a r : PT} {w : I.Tag → ℕ} {ws wsR : I.smp.Samp → ℕ}
    {m : Comp pqxdhOps I Γ a} {e : Var (a :: Γ) a → Expr pqxdhOps (a :: Γ) r}
    {C R Q Z L : ℕ} (hm : Leg5 m w ws wsR C R Q Z L)
    (he : (e .zero).cost ≤ 8 ∧ (e .zero).size ≤ 8 ∧ exprLitSize (e .zero) = 0 := by
      simp [Expr.cost, Expr.size, exprLitSize, v_cost, v_size, v_litSize]) :
    Leg5 (bindV m fun r => .ret (e r)) w ws wsR (C + 10) R Q (Z + 10) L := by
  have hr : Leg5 (.ret (e .zero) : Comp pqxdhOps I (a :: Γ) r) w ws wsR 9 0 0 9 0 := by
    refine ⟨?_, by simp [Comp.queries], by simp [Comp.queries], ?_, ?_⟩
    · simp only [Comp.cost]
      omega
    · simp only [Comp.size]
      omega
    · simp only [compLitSize]
      omega
  simpa only [Nat.add_zero, Nat.add_assoc] using leg5_bindV (k := fun r => .ret (e r)) hm hr

private theorem shadowArmC_csq {ι : Type} {T : _root_.OracleSpec ι}
    {I : Iface pqAtomicSig T} {a σR r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {w : I.Tag → ℕ} {m : Comp pqAtomicOps I (a :: σR :: Γ) (.prod r σR)} {BC BQ BS : ℕ}
    (h : AtomicCsq w m BC BQ BS) :
    AtomicCsq w (shadowArmC (sh := shA) m) (BC + 14) BQ (BS + 14) :=
  ⟨(shadowArmC_cost (sh := shA) m).le.trans (Nat.add_le_add_right h.cost_le 14),
   (shadowArmC_queries (sh := shA) w samplerZeroQueryWeight m).le.trans h.queries_le,
   (shadowArmC_size (sh := shA) m).le.trans (Nat.add_le_add_right h.size_le 14)⟩

private theorem shadowBindC_csq {ι : Type} {T : _root_.OracleSpec ι}
    {I : Iface pqAtomicSig T} {a σR sh t r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {w : I.Tag → ℕ} {m1 : Comp pqAtomicOps I (a :: σR :: sh :: Γ) (.prod t sh)}
    {m2 : Comp pqAtomicOps I (t :: a :: σR :: Γ) (.prod r σR)} {c1 q1 s1 c2 q2 s2 : ℕ}
    (h1 : AtomicCsq w m1 c1 q1 s1) (h2 : AtomicCsq w m2 c2 q2 s2) :
    AtomicCsq w (shadowBindC m1 m2) (c1 + c2 + 23) (q1 + q2) (s1 + s2 + 23) :=
  ⟨(shadowBindC_cost m1 m2).le.trans (Nat.add_le_add_right (Nat.add_le_add h1.cost_le h2.cost_le) 23),
   (shadowBindC_queries w samplerZeroQueryWeight m1 m2).le.trans
     (Nat.add_le_add h1.queries_le h2.queries_le),
   (shadowBindC_size m1 m2).le.trans (Nat.add_le_add_right (Nat.add_le_add h1.size_le h2.size_le) 23)⟩

private theorem shadowBind2C_csq {ι : Type} {T : _root_.OracleSpec ι}
    {I : Iface pqAtomicSig T} {a σR sh t r₁ r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {w : I.Tag → ℕ} {m1 : Comp pqAtomicOps I (a :: σR :: sh :: Γ) (.prod t sh)}
    {m2 : Comp pqAtomicOps I (t :: a :: σR :: Γ) r₁}
    {m3 : Comp pqAtomicOps I (r₁ :: a :: σR :: Γ) (.prod r σR)} {c1 q1 s1 c2 q2 s2 c3 q3 s3 : ℕ}
    (h1 : AtomicCsq w m1 c1 q1 s1) (h2 : AtomicCsq w m2 c2 q2 s2) (h3 : AtomicCsq w m3 c3 q3 s3) :
    AtomicCsq w (shadowBind2C m1 m2 m3) (c1 + c2 + c3 + 24) (q1 + q2 + q3) (s1 + s2 + s3 + 24) :=
  ⟨(shadowBind2C_cost m1 m2 m3).le.trans
     (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add h1.cost_le h2.cost_le) h3.cost_le) 24),
   (shadowBind2C_queries w samplerZeroQueryWeight m1 m2 m3).le.trans
     (Nat.add_le_add (Nat.add_le_add h1.queries_le h2.queries_le) h3.queries_le),
   (shadowBind2C_size m1 m2 m3).le.trans
     (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add h1.size_le h2.size_le) h3.size_le) 24)⟩

private theorem shadowProg_size_le {ι : Type} {T : _root_.OracleSpec ι}
    {I : Iface pqAtomicSig T} {a b σ0 c d : Ty pqAtomicSig} (S : Setup) (bQ : QueryBudget)
    (initC : Comp pqAtomicOps I [a] (.prod b σ0))
    (handleC : Comp pqAtomicOps I [.prod σ0 shA, (authCodec S).Q] (.prod (authCodec S).R (.prod σ0 shA)))
    (finishC : Comp pqAtomicOps I [σ0, c] d)
    (hi : initC.size + 10 ≤ 10000 + 40 * bits (stepCostBudget S bQ))
    (hh : handleC.size ≤ 1800000 + 3800 * bits (stepCostBudget S bQ))
    (hf : finishC.size + 10 ≤ 10000 + 200 * bits (stepCostBudget S bQ)) :
    (shadowInitC (sh := shA) initC .nil).size + handleC.size +
      (shadowFstC (sh := shA) finishC).size ≤
      reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S bQ) := by
  rw [shadowInitC_size, shadowFstC_size]
  simp only [Expr.size]
  exact coreProg_size_le S bQ (by omega) hh (by omega)

/-! ## §2. `prfCk1KeyKindProgH` Bounds -/

section PrfCkBoundsH

theorem prfCkKindInitC_cost_le (S : Setup) (b : QueryBudget) :
    (prfCkKindInitC S b).cost ≤ 1000 + 2 * Nat.log 2 S.N_sess_tot :=
  AuthCoreKCost.prfCkKindInitC_cost_le S b

theorem prfCkKindInitC_queries_prim_le (S : Setup) (b : QueryBudget) :
    (prfCkKindInitC S b).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight = 0 :=
  AuthCoreKCost.prfCkKindInitC_queries_prim_le S b

theorem prfCkKindFinishC_cost_le (S : Setup) (F : AuthKindFuels) :
    (prfCkKindFinishC S F).cost ≤
      200 + 620 * min F.K_on S.N_dh + 1632 * (min F.K_on S.N_dh) ^ 2 +
        150 * F.K_on + 14267 * F.K_on ^ 2 :=
  AuthCoreKCost.prfCkKindFinishC_cost_le S F

theorem prfCkKindFinishC_queries_prim_le (S : Setup) (F : AuthKindFuels) :
    (prfCkKindFinishC S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      20 + 20 * S.N_dh :=
  AuthCoreKCost.prfCkKindFinishC_queries_prim_le S F

private theorem prfCkHandleH_all (S : Setup) (F : AuthKindFuels) :
    AtomicCsq authPrimIfacePrimQueryWeight (prfCkKindHandleC S F)
      (125000 + 20300 * F.K_on + 42000 * min F.K_on S.N_dh + 797 * F.K_ro +
        (8500 * bits F.K_cap + 2162))
      (40 + 30 * S.N_dh)
      (880000 + 2660 * bits F.K_on + 400 * bits F.K_ro + 20 * bits (avlHeightCap F.K_cap)) ∧
    (∀ (s : (Ty.prod (Ty.prod (embedTy prfCkStTy) roBothAvlTy) shA).denote) (q : AuthQuery S),
      authQueryKind q = 1 →
      (prfCkKindHandleC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
        4420 * bits F.K_cap + 1664) := by
  have hmin : min F.K_on S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
  let MC := 124650 + 20300 * F.K_on + 42000 * min F.K_on S.N_dh + 797 * F.K_ro
  let MS := 205100 + 640 * bits F.K_on + 100 * bits F.K_ro
  let oS := 209500 + 640 * bits F.K_on + 100 * bits F.K_ro + 4 * bits (avlHeightCap F.K_cap)
  refine coreDispatch_csq pqAuthPrimIface authPrimIfacePrimQueryWeight (fun m => shadowArmC (sh := shA) m)
    (ΔC := 14) (ΔS := 14) shadowArmC_csq (ckBaseRo_csq S F)
    (oC := 125000 + 20300 * F.K_on + 42000 * min F.K_on S.N_dh + 797 * F.K_ro +
      (8500 * bits F.K_cap + 2140))
    (oQ := 40 + 30 * S.N_dh) (oS1 := oS) (oS2 := oS) rfl
    ?_ ?_ (by omega) (by omega) (by omega) (by omega)
  · constructor
    all_goals
      apply ckOnline_csq (S := S) (F := F) (argIn := .prod (.prod _ _) idealShadowTy)
        (outIn := .prod RSF idealShadowTy)
        (shadowBind2C (t := embedTy RSF)) shadowBind2C_csq (MC := MC) (MS := MS)
      · exact leg5_letV_p <| leg5_letV_p <| leg5_letV_p <| leg5_letV_p <| leg5_letV_p <| leg5_letV_p
          ⟨authCkSendKB_cost_le _ _ _ _ _ _ _ _ _, authCkSendKB_r64_le _ _ _ _ _ _ _ _ _,
           authCkSendKB_queries_prim_le _ _ _ _ _ _ _ _ _, authCkSendKB_size_le _ _ _ _ _ _ _ _ _,
           authCkSendKB_litSize_le _ _ _ _ _ _ _ _ _⟩
      · simp [Expr.cost, Expr.size, Expr.v0, Expr.v1, Expr.v2]
      all_goals omega
  · constructor
    all_goals
      apply ckOnline_csq (S := S) (F := F) (argIn := .prod (.prod _ _) idealShadowTy)
        (outIn := .prod RSF idealShadowTy)
        (shadowBind2C (t := embedTy RSF)) shadowBind2C_csq (MC := MC) (MS := MS)
      · exact leg5_letV_p <| leg5_letV_p <| leg5_letV_p <| leg5_letV_p <| leg5_letV_p <| leg5_letV_p <|
          leg5_bind_ret_p ⟨authCkRecvKB_cost_le _ _ _ _ _ _ _ _ _, authCkRecvKB_r64_le _ _ _ _ _ _ _ _ _,
           authCkRecvKB_queries_prim_le _ _ _ _ _ _ _ _ _, authCkRecvKB_size_le _ _ _ _ _ _ _ _ _,
           authCkRecvKB_litSize_le _ _ _ _ _ _ _ _ _⟩
      · simp [Expr.cost, Expr.size, Expr.v0, Expr.v1, Expr.v2]
      all_goals omega

theorem prfCkKindHandleC_costAt_kind1_le (S : Setup) (F : AuthKindFuels)
    (s : (Ty.prod (Ty.prod (embedTy prfCkStTy) roBothAvlTy) shA).denote) (q : AuthQuery S)
    (hk : authQueryKind q = 1) :
    (prfCkKindHandleC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      4420 * bits F.K_cap + 1664 :=
  (prfCkHandleH_all S F).2 s q hk

theorem prfCkKindHandleC_costAt_kind0_le (S : Setup) (F : AuthKindFuels)
    (s : (Ty.prod (Ty.prod (embedTy prfCkStTy) roBothAvlTy) shA).denote) (q : AuthQuery S)
    (_hk : authQueryKind q = 0) :
    (prfCkKindHandleC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      125000 + 20300 * F.K_on + 42000 * min F.K_on S.N_dh + 797 * F.K_ro +
        (8500 * bits F.K_cap + 2162) :=
  (Comp.costAt_le_cost _ _).trans (prfCkHandleH_all S F).1.cost_le

theorem prfCkKindHandleC_cost_le (S : Setup) (F : AuthKindFuels) :
    (prfCkKindHandleC S F).cost ≤
      125000 + 20300 * F.K_on + 42000 * min F.K_on S.N_dh + 797 * F.K_ro +
        (8500 * bits F.K_cap + 2162) :=
  (prfCkHandleH_all S F).1.cost_le

theorem prfCkKindHandleC_queries_prim_le (S : Setup) (F : AuthKindFuels) :
    (prfCkKindHandleC S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      40 + 30 * S.N_dh :=
  (prfCkHandleH_all S F).1.queries_le

theorem prfCk1KeyKindProgH_size_le (S : Setup) (b : QueryBudget) :
    (prfCk1KeyKindProgH S b).size ≤
      reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) := by
  rcases AuthCoreKCost.ofBudget_size_bits S b with ⟨hkon, hkro, hsess, _, hmdh, h4mdh, havl⟩
  have ⟨hI, hF, _⟩ := AuthCoreKCost.ckShared_size_le S b (AuthKindFuels.ofBudget S b)
  have hH := (prfCkHandleH_all S (AuthKindFuels.ofBudget S b)).1.size_le
  exact shadowProg_size_le S b (AuthCoreKArms.prfCkKindInitC S b)
    (prfCkKindHandleC S (AuthKindFuels.ofBudget S b))
    (AuthCoreKArms.prfCkKindFinishC S (AuthKindFuels.ofBudget S b))
    (by omega) (by omega) (by omega)

end PrfCkBoundsH

/-! ## §3. `prfMsgKeys1KeyKindProgH` Bounds -/

section PrfMkBoundsH

theorem prfMkKindInitC_cost_le (S : Setup) (b : QueryBudget) :
    (prfMkKindInitC S b).cost ≤ 1000 + 4 * Nat.log 2 S.N_sess_tot :=
  AuthCoreKCost.prfMkKindInitC_cost_le S b

theorem prfMkKindInitC_queries_prim_le (S : Setup) (b : QueryBudget) :
    (prfMkKindInitC S b).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight = 0 :=
  AuthCoreKCost.prfMkKindInitC_queries_prim_le S b

theorem prfMkKindFinishC_cost_le (S : Setup) (F : AuthKindFuels) :
    (prfMkKindFinishC S F).cost ≤
      200 + 620 * min F.K_on S.N_dh + 1632 * (min F.K_on S.N_dh) ^ 2 +
        150 * F.K_on + 14267 * F.K_on ^ 2 :=
  AuthCoreKCost.prfMkKindFinishC_cost_le S F

theorem prfMkKindFinishC_queries_prim_le (S : Setup) (F : AuthKindFuels) :
    (prfMkKindFinishC S F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      20 + 20 * S.N_dh :=
  AuthCoreKCost.prfMkKindFinishC_queries_prim_le S F

private theorem mkPostRunHC_leg5 (S : Setup) (K_on : ℕ) {Δ : List PT}
    (bud : Var Δ .nat) (core : Var Δ prfMkCoreTy) (pre : Var Δ prfMkStepPreTy)
    (sh : Var Δ idealShadowTy) :
    Leg5 (mkPostRunC S K_on bud core pre sh)
      chalIfacePrimQueryWeight (fun _ => 0) (sampR64W tlPrfMk.hsmp)
      (56900 + 4000 * K_on + 21000 * min K_on S.N_dh) 0 (8 + S.N_dh * 12)
      (12400 + 12 * bits K_on) 2100 := by
  have _ : min K_on S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
  have _ : bits (min K_on S.N_dh) ≤ bits K_on := bits_mono (Nat.min_le_left _ _)
  have _ := @PqAstSpecs.astW_cost_liftPrimComp msgKeyPrfOracle
  have _ := @PqAstSpecs.astW_q_liftPrimComp msgKeyPrfOracle (fun _ => 0) (sampR64W tlPrfMk.hsmp)
  have _ := @PqAstSpecs.astW_q_liftPrimComp_chalPrim msgKeyPrfOracle
  have _ := @PqAstSpecs.astM_size_liftPrimComp msgKeyPrfOracle
  have _ := @PqAstSpecs.astM_lit_liftPrimComp msgKeyPrfOracle
  exact ⟨(comp_cost_eq_astW _).le.trans (by auto_ast),
    (comp_queries_eq_astW _ _ _).le.trans (by auto_ast),
    (comp_queries_eq_astW _ _ _).le.trans (by auto_ast),
    (comp_size_eq_astM _).le.trans (by auto_ast),
    (comp_lit_le_astM _).trans (by auto_ast)⟩

private theorem prfMkHandleH_all (S : Setup) (F : AuthKindFuels) :
    AtomicCsq authChalIfacePrimQueryWeight (prfMkKindHandleC S F)
      (209500 + 20300 * F.K_on + 73500 * min F.K_on S.N_dh + 797 * F.K_ro +
        (8500 * bits F.K_cap + 2375))
      (40 + 40 * S.N_dh)
      (1700000 + 3500 * bits F.K_on + 240 * bits F.K_ro + 20 * bits (avlHeightCap F.K_cap)) ∧
    (∀ (s : (Ty.prod (Ty.prod (embedTy prfMkStTy) roBothAvlTy) shA).denote) (q : AuthQuery S),
      authQueryKind q = 1 →
      (prfMkKindHandleC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
        4420 * bits F.K_cap + 1664) := by
  have hmin : min F.K_on S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
  let MC := 209900 + 20300 * F.K_on + 73500 * min F.K_on S.N_dh + 797 * F.K_ro
  let MS1 := 252190 + 620 * bits F.K_on + 100 * bits F.K_ro
  let MS2 := 519190 + 1080 * bits F.K_on + 20 * bits F.K_ro
  refine coreDispatch_csq pqPrfMkIface authChalIfacePrimQueryWeight (fun m => shadowArmC (sh := shA) m)
    (ΔC := 14) (ΔS := 14) shadowArmC_csq (mkBaseRo_csq S F)
    (oC := 209500 + 20300 * F.K_on + 73500 * min F.K_on S.N_dh + 797 * F.K_ro +
      (8500 * bits F.K_cap + 2353))
    (oQ := 40 + 40 * S.N_dh)
    (oS1 := MS1 + 3810 + 4 * bits (avlHeightCap F.K_cap))
    (oS2 := MS2 + 3810 + 4 * bits (avlHeightCap F.K_cap))
    rfl ?_ ?_ (by omega) (by omega) (by omega) (by omega)
  · constructor
    all_goals
      apply liftSync_csq tlPrfMk tlPrfMk_sizeLe authChalIfacePrimQueryWeight tlPrfMk_chalW
        F.K_cap (argIn := .prod (.prod _ _) idealShadowTy)
        (outIn := .prod (.prod _ _) idealShadowTy) shadowBindC shadowBindC_csq
        (MC := MC) (MS := MS1)
      · exact leg5_letV_p <| leg5_letV_p <| leg5_letV_p <| leg5_letV_p <| leg5_letV_p <|
          leg5_bindV (leg5_liftPrimComp (C := msgKeyPrfOracle) (wsR' := sampR64W tlPrfMk.hsmp)
            ⟨authMkSendPreKB_cost_le _ _ _ _ _ _ _, authMkSendPreKB_r64_le _ _ _ _ _ _ _,
             authMkSendPreKB_queries_prim_le _ _ _ _ _ _ _, authMkSendPreKB_size_le _ _ _ _ _ _ _,
             authMkSendPreKB_litSize_le _ _ _ _ _ _ _⟩)
          (leg5_letV_p <| leg5_letV_p <|
            mkPostRunHC_leg5 S F.K_on (.succ (.succ (.succ (.succ .zero))))
              (.succ (.succ (.succ .zero))) (.succ .zero) .zero)
      · simp [Expr.cost, Expr.size, Expr.v0, Expr.v1, Expr.v2]
      all_goals omega
  · constructor
    all_goals
      apply liftSync_csq tlPrfMk tlPrfMk_sizeLe authChalIfacePrimQueryWeight tlPrfMk_chalW
        F.K_cap (argIn := .prod (.prod _ _) idealShadowTy)
        (outIn := .prod (.prod _ _) idealShadowTy) shadowBindC shadowBindC_csq
        (MC := MC) (MS := MS2)
      · exact leg5_letV_p <| leg5_letV_p <| leg5_letV_p <| leg5_letV_p <| leg5_letV_p <|
          leg5_bindV (leg5_liftPrimComp (C := msgKeyPrfOracle) (wsR' := sampR64W tlPrfMk.hsmp)
            (leg5_bind_ret_p ⟨authMkRecvPreKB_cost_le _ _ _ _ _ _ _, authMkRecvPreKB_r64_le _ _ _ _ _ _ _,
             authMkRecvPreKB_queries_prim_le _ _ _ _ _ _ _, authMkRecvPreKB_size_tight_le _ _ _ _ _ _ _,
             authMkRecvPreKB_litSize_le _ _ _ _ _ _ _⟩))
          (leg5_letV_p <| leg5_letV_p <|
            mkPostRunHC_leg5 S F.K_on (.succ (.succ (.succ (.succ .zero))))
              (.succ (.succ (.succ .zero))) (.succ .zero) .zero)
      · simp [Expr.cost, Expr.size, Expr.v0, Expr.v1, Expr.v2]
      all_goals omega

theorem prfMkKindHandleC_costAt_kind1_le (S : Setup) (F : AuthKindFuels)
    (s : (Ty.prod (Ty.prod (embedTy prfMkStTy) roBothAvlTy) shA).denote) (q : AuthQuery S)
    (hk : authQueryKind q = 1) :
    (prfMkKindHandleC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      4420 * bits F.K_cap + 1664 :=
  (prfMkHandleH_all S F).2 s q hk

theorem prfMkKindHandleC_costAt_kind0_le (S : Setup) (F : AuthKindFuels)
    (s : (Ty.prod (Ty.prod (embedTy prfMkStTy) roBothAvlTy) shA).denote) (q : AuthQuery S)
    (_hk : authQueryKind q = 0) :
    (prfMkKindHandleC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      209500 + 20300 * F.K_on + 73500 * min F.K_on S.N_dh + 797 * F.K_ro +
        (8500 * bits F.K_cap + 2375) :=
  (Comp.costAt_le_cost _ _).trans (prfMkHandleH_all S F).1.cost_le

theorem prfMkKindHandleC_cost_le (S : Setup) (F : AuthKindFuels) :
    (prfMkKindHandleC S F).cost ≤
      209500 + 20300 * F.K_on + 73500 * min F.K_on S.N_dh + 797 * F.K_ro +
        (8500 * bits F.K_cap + 2375) :=
  (prfMkHandleH_all S F).1.cost_le

theorem prfMkKindHandleC_queries_prim_le (S : Setup) (F : AuthKindFuels) :
    (prfMkKindHandleC S F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      40 + 40 * S.N_dh :=
  (prfMkHandleH_all S F).1.queries_le

theorem prfMsgKeys1KeyKindProgH_size_le (S : Setup) (b : QueryBudget) :
    (prfMsgKeys1KeyKindProgH S b).size ≤
      reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) := by
  rcases AuthCoreKCost.ofBudget_size_bits S b with ⟨hkon, hkro, hsess, hrecv, hmdh, h4mdh, havl⟩
  have ⟨hI, hF, _⟩ := AuthCoreKCost.mkShared_size_le S b (AuthKindFuels.ofBudget S b)
  have hH := (prfMkHandleH_all S (AuthKindFuels.ofBudget S b)).1.size_le
  exact shadowProg_size_le S b (AuthCoreKArms.prfMkKindInitC S b)
    (prfMkKindHandleC S (AuthKindFuels.ofBudget S b))
    (AuthCoreKArms.prfMkKindFinishC S (AuthKindFuels.ofBudget S b))
    (by omega) (by omega) (by omega)

end PrfMkBoundsH

/-! ## §4. `prfHmac1KeyKindProgH` Bounds -/

section PrfHmacBoundsH

theorem prfHmacKindInitC_cost_le (S : Setup) (b : QueryBudget) :
    (prfHmacKindInitC S b).cost ≤ 1000 + 4 * Nat.log 2 S.N_sess_tot :=
  AuthCoreKCost.prfHmacKindInitC_cost_le S b

theorem prfHmacKindInitC_queries_prim_le (S : Setup) (b : QueryBudget) :
    (prfHmacKindInitC S b).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight = 0 :=
  AuthCoreKCost.prfHmacKindInitC_queries_prim_le S b

theorem prfHmacKindFinishC_cost_le (F : AuthKindFuels) :
    (prfHmacKindFinishC F).cost ≤ 100 + 52090 * F.K_on + 208035 * F.K_on ^ 2 :=
  AuthCoreKCost.prfHmacKindFinishC_cost_le F

theorem prfHmacKindFinishC_queries_prim_le (F : AuthKindFuels) :
    (prfHmacKindFinishC F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight = 0 :=
  AuthCoreKCost.prfHmacKindFinishC_queries_prim_le F

private theorem hmPostRunHC_leg5 (K_on : ℕ) {Δ : List PT}
    (jt : Var Δ .nat) (pre : Var Δ hmPreHTy) (sh : Var Δ idealShadowTy) :
    Leg5 (hmPostRunC K_on jt pre sh)
      chalIfacePrimQueryWeight (fun _ => 0) (sampR64W tlPrfHmac.hsmp)
      (308105 + 99502 * K_on) 0 3 (2400 + 10 * bits K_on) 1000 := by
  have _ := @PqAstSpecs.astW_cost_liftPrimComp hmacPrfOracle
  have _ := @PqAstSpecs.astW_q_liftPrimComp hmacPrfOracle (fun _ => 0) (sampR64W tlPrfHmac.hsmp)
  have _ := @PqAstSpecs.astW_q_liftPrimComp_chalPrim hmacPrfOracle
  have _ := @PqAstSpecs.astM_size_liftPrimComp hmacPrfOracle
  have _ := @PqAstSpecs.astM_lit_liftPrimComp hmacPrfOracle
  exact ⟨(comp_cost_eq_astW _).le.trans (by auto_ast),
    (comp_queries_eq_astW _ _ _).le.trans (by auto_ast),
    (comp_queries_eq_astW _ _ _).le.trans (by auto_ast),
    (comp_size_eq_astM _).le.trans (by auto_ast),
    (comp_lit_le_astM _).trans (by auto_ast)⟩

private theorem prfHmacHandleH_all (S : Setup) (F : AuthKindFuels) :
    AtomicCsq authChalIfacePrimQueryWeight (prfHmacKindHandleC S F)
      (1024000 + 162000 * F.K_on + 3300 * min F.K_on S.N_dh + 15500 * min F.K_on S.N_sess_tot +
        1111 * F.K_ro + (8500 * bits F.K_cap + 2080))
      (40 + 30 * S.N_dh + 12 * S.N_sess_tot)
      (920000 + 2500 * bits F.K_on + 400 * bits F.K_ro + 20 * bits (avlHeightCap F.K_cap)) ∧
    (∀ (s : (Ty.prod (Ty.prod (embedTy hmStTy) roBothAvlTy) shA).denote) (q : AuthQuery S),
      authQueryKind q = 1 →
      (prfHmacKindHandleC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
        4420 * bits F.K_cap + 1664) := by
  have hmin1 : min F.K_on S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
  have hmin2 : min F.K_on S.N_sess_tot ≤ S.N_sess_tot := Nat.min_le_right _ _
  let MC := 1024000 + 162000 * F.K_on + 3300 * min F.K_on S.N_dh +
    15500 * min F.K_on S.N_sess_tot + 1111 * F.K_ro
  let MS := 196190 + 500 * bits F.K_on + 100 * bits F.K_ro
  refine coreDispatch_csq pqPrfHmacIface authChalIfacePrimQueryWeight (fun m => shadowArmC (sh := shA) m)
    (ΔC := 14) (ΔS := 14) shadowArmC_csq (hmBaseRo_csq S F)
    (oC := MC + (8500 * bits F.K_cap + 2058)) (oQ := 40 + 30 * S.N_dh + 12 * S.N_sess_tot)
    (oS1 := MS + 3810 + 4 * bits (avlHeightCap F.K_cap))
    (oS2 := MS + 3810 + 4 * bits (avlHeightCap F.K_cap))
    rfl ?_ ?_ (by omega) (by omega) (by omega) (by omega)
  · constructor
    all_goals
      apply liftSync_csq tlPrfHmac tlPrfHmac_sizeLe authChalIfacePrimQueryWeight tlPrfHmac_chalW
        F.K_cap (argIn := .prod (.prod _ _) idealShadowTy)
        (outIn := .prod (.prod _ _) idealShadowTy) shadowBindC shadowBindC_csq
        (MC := MC) (MS := MS)
      · exact leg5_letV_p <| leg5_letV_p <| leg5_letV_p <| leg5_letV_p <| leg5_letV_p <| leg5_letV_p <|
          leg5_bindV (leg5_liftPrimComp (C := hmacPrfOracle) (wsR' := sampR64W tlPrfHmac.hsmp)
            ⟨hmSendKC_cost_le _ _ _ _ _ _ _ _ _, hmSendKC_r64_le _ _ _ _ _ _ _ _ _,
             hmSendKC_queries_prim_le _ _ _ _ _ _ _ _ _, hmSendKC_size_le _ _ _ _ _ _ _ _ _,
             hmSendKC_litSize_le _ _ _ _ _ _ _ _ _⟩)
          (hmPostRunHC_leg5 F.K_on (.succ (.succ (.succ .zero))) .zero
            (.succ (.succ (.succ (.succ .zero)))))
      · simp [Expr.cost, Expr.size, Expr.v0, Expr.v1, Expr.v2]
      all_goals omega
  · constructor
    all_goals
      apply liftSync_csq tlPrfHmac tlPrfHmac_sizeLe authChalIfacePrimQueryWeight tlPrfHmac_chalW
        F.K_cap (argIn := .prod (.prod _ _) idealShadowTy)
        (outIn := .prod (.prod _ _) idealShadowTy) shadowBindC shadowBindC_csq
        (MC := MC) (MS := MS)
      · exact leg5_letV_p <| leg5_letV_p <| leg5_letV_p <| leg5_letV_p <| leg5_letV_p <| leg5_letV_p <|
          leg5_bindV (leg5_liftPrimComp (C := hmacPrfOracle) (wsR' := sampR64W tlPrfHmac.hsmp)
            ⟨hmRecvKC_cost_le _ _ _ _ _ _ _ _ _, hmRecvKC_r64_le _ _ _ _ _ _ _ _ _,
             hmRecvKC_queries_prim_le _ _ _ _ _ _ _ _ _, hmRecvKC_size_le _ _ _ _ _ _ _ _ _,
             hmRecvKC_litSize_le _ _ _ _ _ _ _ _ _⟩)
          (hmPostRunHC_leg5 F.K_on (.succ (.succ (.succ .zero))) .zero
            (.succ (.succ (.succ (.succ .zero)))))
      · simp [Expr.cost, Expr.size, Expr.v0, Expr.v1, Expr.v2]
      all_goals omega

theorem prfHmacKindHandleC_costAt_kind1_le (S : Setup) (F : AuthKindFuels)
    (s : (Ty.prod (Ty.prod (embedTy hmStTy) roBothAvlTy) shA).denote) (q : AuthQuery S)
    (hk : authQueryKind q = 1) :
    (prfHmacKindHandleC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      4420 * bits F.K_cap + 1664 :=
  (prfHmacHandleH_all S F).2 s q hk

theorem prfHmacKindHandleC_costAt_kind0_le (S : Setup) (F : AuthKindFuels)
    (s : (Ty.prod (Ty.prod (embedTy hmStTy) roBothAvlTy) shA).denote) (q : AuthQuery S)
    (hk : authQueryKind q = 0) :
    (prfHmacKindHandleC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      1024000 + 162000 * F.K_on + 3300 * min F.K_on S.N_dh + 15500 * min F.K_on S.N_sess_tot +
        1111 * F.K_ro + (8500 * bits F.K_cap + 2080) := by
  let _ := hk
  exact (Comp.costAt_le_cost _ _).trans (prfHmacHandleH_all S F).1.cost_le

theorem prfHmacKindHandleC_cost_le (S : Setup) (F : AuthKindFuels) :
    (prfHmacKindHandleC S F).cost ≤
      1024000 + 162000 * F.K_on + 3300 * min F.K_on S.N_dh + 15500 * min F.K_on S.N_sess_tot +
        1111 * F.K_ro + (8500 * bits F.K_cap + 2080) :=
  (prfHmacHandleH_all S F).1.cost_le

theorem prfHmacKindHandleC_queries_prim_le (S : Setup) (F : AuthKindFuels) :
    (prfHmacKindHandleC S F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      40 + 30 * S.N_dh + 12 * S.N_sess_tot :=
  (prfHmacHandleH_all S F).1.queries_le

theorem prfHmac1KeyKindProgH_size_le (S : Setup) (b : QueryBudget) :
    (prfHmac1KeyKindProgH S b).size ≤
      reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) := by
  rcases AuthCoreKCost.ofBudget_size_bits S b with ⟨hkon, hkro, _, _, _, _, havl⟩
  have ⟨hI, hF, _⟩ := AuthCoreKCost.hmShared_size_le S b (AuthKindFuels.ofBudget S b)
  have hH := (prfHmacHandleH_all S (AuthKindFuels.ofBudget S b)).1.size_le
  exact shadowProg_size_le S b (AuthCoreKArms.prfHmacKindInitC S b)
    (prfHmacKindHandleC S (AuthKindFuels.ofBudget S b))
    (AuthCoreKArms.prfHmacKindFinishC (AuthKindFuels.ofBudget S b))
    (by omega) (by omega) (by omega)

end PrfHmacBoundsH

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostH
