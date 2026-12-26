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
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostCpa
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.PqAstSpecs
import Computational.Proofs.SignalPqxdh.AtomicLift
import Computational.Proofs.ReductionDsl.KindedCost
meta import Computational.Proofs.WordRAM.Compile.Auto.AstTactic

/-!
# `aeadCpa1KeyKindProgH` Cost, Query, and Size Bounds

Kind-split `costAt`, static `cost`, primitive `queries`, and `TwoStageCostedReduction.size` bounds
for `aeadCpa1KeyKindProgH`, delegating all shared base/RO/sync/dispatch/stage-size machinery to
`AuthCoreKCostCpa`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostCpaH

open _root_.ReductionDsl (Ty Var Comp Expr pqAtomicSig pqAtomicOps bits reductionSizeBudget)
open _root_.SignalPqxdh (Setup QueryBudget AuthQuery)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface)
open _root_.SignalPqxdh.Security
  (stepCostBudget authQueryKind authPrimIfacePrimQueryWeight samplerZeroQueryWeight)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift
  (embedTy compRename_cost compRename_queries compRename_size compLitSize exprLitSize)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthAead (cpaStTy cpaResumeHC)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf
  (sendQTy idealShadowTy v bindV letV caseSumV aNone)
open AuthCoreK (AuthKindFuels roBothAvlTy aNoneAtomicE)
open AuthCoreKArmsH (cpaSendSlotKB cpaKindInitC cpaRecvArmC cpaKindHandlePreC
  cpaKindChDoneC cpaKindResumeC cpaKindHandlePostC cpaKindFinishC aeadCpa1KeyKindProgH shA)
open AuthShadowWrapH (shadowArmC shadowBindC shadowBind2C)
open AuthShadowWrapHCost (shadowArmC_cost shadowArmC_size shadowArmC_queries shadowFstC_size
  shadowInitC_size shadowBindC_cost shadowBindC_size shadowBindC_queries
  shadowBind2C_cost shadowBind2C_size shadowBind2C_queries)
open AuthCoreKBranchCostPrfH (cpaSendSlotKB_cost_le cpaSendSlotKB_r64_le
  cpaSendSlotKB_queries_prim_le cpaSendSlotKB_size_le cpaSendSlotKB_litSize_le
  cpaRecvKC_cost_le cpaRecvKC_r64_le cpaRecvKC_queries_prim_le cpaRecvKC_size_le
  cpaRecvKC_litSize_le)
open AuthCoreKCostCpa (cpaSRT AtomBounds LegBounds cpaArmB cpaArmB_add_le cpaArmQ0
  cpaOnlineArmSize cpaHandleSize cpa_mapComp_bounds cpaWrapInl_atomBounds cpaRevArm_bounds
  cpaOnlineLift_bounds cpaRecvPost_bounds cpaSendPostSync_bounds cpaCaseSumSync_bounds
  cpaDispatch_bounds cpaTwoStage_size_le cpaSharedArms_size_le)
open PqAstSpecs (comp_size_eq_astM comp_cost_eq_astW comp_queries_eq_astW comp_lit_le_astM)

/-! ## Section 1: Hoisted Resume and Handler Bounds -/

private abbrev cpaSHT : Ty pqAtomicSig := .prod cpaSRT shA

private theorem liftAuthPrim1_eq {a r : Ty pqSig} (c : Comp pqxdhOps pqPrimIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) :
    AuthCoreKArmsH.liftAuthPrim1 c e = AuthCoreKArms.liftAuthPrim1 c e := rfl

private theorem bindRet2_add {a b r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (e1 : Expr pqAtomicOps Γ a) (e2 : Expr pqAtomicOps (a :: Γ) b)
    (m : Comp pqAtomicOps pqAuthPrimIface (b :: a :: Γ) r) {B Q Z : ℕ}
    (hm : AtomBounds m B Q Z) :
    AtomBounds (.bind (.ret e1) (.bind (.ret e2) m))
      (e1.cost + e2.cost + B + 4) Q (e1.size + e2.size + Z + 4) := by
  simp only [AtomBounds, Comp.cost, Comp.queries, Comp.size, Nat.zero_add] at hm ⊢
  omega

private theorem shadowBindC_add {a t σ r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {m₁ : Comp pqAtomicOps pqAuthPrimIface (a :: σ :: shA :: Γ) (.prod t shA)}
    {m₂ : Comp pqAtomicOps pqAuthPrimIface (t :: a :: σ :: Γ) (.prod r σ)}
    {B₁ Q₁ Z₁ B₂ Q₂ Z₂ : ℕ} (h₁ : AtomBounds m₁ B₁ Q₁ Z₁) (h₂ : AtomBounds m₂ B₂ Q₂ Z₂) :
    AtomBounds (shadowBindC (sh := shA) m₁ m₂) (B₁ + B₂ + 23) (Q₁ + Q₂) (Z₁ + Z₂ + 23) := by
  simp only [AtomBounds, shadowBindC_cost, shadowBindC_queries, shadowBindC_size] at h₁ h₂ ⊢
  omega

private theorem shadowBind2C_add {a t₁ t₂ σ r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {m₁ : Comp pqAtomicOps pqAuthPrimIface (a :: σ :: shA :: Γ) (.prod t₁ shA)}
    {m₂ : Comp pqAtomicOps pqAuthPrimIface (t₁ :: a :: σ :: Γ) t₂}
    {m₃ : Comp pqAtomicOps pqAuthPrimIface (t₂ :: a :: σ :: Γ) (.prod r σ)}
    {B₁ Q₁ Z₁ B₂ Q₂ Z₂ B₃ Q₃ Z₃ : ℕ}
    (h₁ : AtomBounds m₁ B₁ Q₁ Z₁) (h₂ : AtomBounds m₂ B₂ Q₂ Z₂) (h₃ : AtomBounds m₃ B₃ Q₃ Z₃) :
    AtomBounds (shadowBind2C (sh := shA) m₁ m₂ m₃)
      (B₁ + B₂ + B₃ + 24) (Q₁ + Q₂ + Q₃) (Z₁ + Z₂ + Z₃ + 24) := by
  simp only [AtomBounds, shadowBind2C_cost, shadowBind2C_queries, shadowBind2C_size] at h₁ h₂ h₃ ⊢
  omega

private theorem cpaKindResumeHC_bounds (S : Setup) :
    AtomBounds (cpaKindResumeC S) 38800 3 21000 := by
  have hM := cpa_mapComp_bounds cpaResumeHC (C := 25800) (R := 0) (Q := 3) (Z := 2000) (L := 200)
    (B := 38700) (Q' := 3) (Z' := 20200)
    (by
      rw [LegBounds, comp_cost_eq_astW, comp_queries_eq_astW, comp_queries_eq_astW,
        comp_size_eq_astM]
      exact ⟨by auto_ast, by auto_ast, by auto_ast, by auto_ast,
        (comp_lit_le_astM _).trans (by auto_ast)⟩)
    (by omega) le_rfl (by omega)
  unfold cpaKindResumeC
  simp only [AtomBounds, Comp.cost, Comp.queries, Comp.size, Expr.cost, Expr.size,
    Expr.v0, Expr.v1, compRename_cost, compRename_queries, compRename_size,
    Nat.zero_add, Nat.add_zero] at hM ⊢
  omega

private theorem cpaSendSlotH_leg (S : Setup) (F : AuthKindFuels) (opk pre : Bool) {r : Ty pqSig}
    (k : Comp pqxdhOps pqPrimIface _ r) (hk : LegBounds k 30 0 0 40 0) :
    LegBounds (Γ := [.prod (.prod cpaStTy sendQTy) idealShadowTy])
      (letV (.fst (.fst (.var .zero))) fun s =>
       letV (.snd (.fst (.var (.succ .zero)))) fun x =>
       letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
       letV (.fst (v s)) fun idx =>
       letV (.fst (.snd (v s))) fun ns =>
       letV (.snd (.snd (v s))) fun fhst =>
       Comp.bind (cpaSendSlotKB S F.K_on F.K_ro opk pre idx ns fhst x sh) k)
      (90860 + 3969 * F.K_on + 1540 * min F.K_on S.N_dh +
        0 * min F.K_on S.N_sess_tot + 531 * F.K_ro) 2 (cpaArmQ0 S)
      (12070 + 30 * bits F.K_on + 10 * bits F.K_ro) 4000 := by
  have hdh : min F.K_on S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
  simp only [LegBounds, letV, v, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    Comp.cost, Comp.queries, Comp.size, compLitSize, Expr.cost, Expr.size, exprLitSize, Nat.zero_add]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · grw [cpaSendSlotKB_cost_le]
    omega
  · grw [cpaSendSlotKB_r64_le]
    omega
  · refine (Nat.add_le_add (cpaSendSlotKB_queries_prim_le ..) hk.2.2.1).trans ?_
    dsimp only [cpaArmQ0]
    omega
  · grw [cpaSendSlotKB_size_le]
    omega
  · grw [cpaSendSlotKB_litSize_le]
    omega

private theorem cpaKindHandlesHC_bounds (S : Setup) (F : AuthKindFuels) :
    (AtomBounds (cpaKindHandlePreC S F) (cpaArmB S F 137100 2430) (cpaArmQ0 S) (cpaHandleSize F) ∧
      ∀ (s : cpaSHT.denote) (q : AuthQuery S), authQueryKind q = 1 →
        (cpaKindHandlePreC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
          4420 * bits F.K_cap + 1668) ∧
    (AtomBounds (cpaKindHandlePostC S F) (cpaArmB S F 137100 2430) (cpaArmQ0 S) (cpaHandleSize F) ∧
      ∀ (s : cpaSHT.denote) (q : AuthQuery S), authQueryKind q = 1 →
        (cpaKindHandlePostC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
          4420 * bits F.K_cap + 1664) := by
  have hdh : min F.K_on S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
  have hsess : min F.K_on S.N_sess_tot ≤ S.N_sess_tot := Nat.min_le_right _ _
  have hRcv : ∀ opk : Bool,
      AtomBounds (cpaRecvArmC S F opk (Γ := [(authCodec S).Q]))
        (cpaArmB S F 137414 2055) (cpaArmQ0 S) (cpaOnlineArmSize F) := by
    intro opk
    obtain ⟨hS1, hS2⟩ := cpaRecvPost_bounds S F.K_cap (Γ := [(authCodec S).Q])
    unfold cpaRecvArmC
    rw [liftAuthPrim1_eq]
    refine (shadowBind2C_add
      (cpaOnlineLift_bounds S F 83830 7450 125840 11300 8 _ _ ?_ (by decide) (by decide) (by decide))
      hS1 hS2).mono ?_
    · simp only [LegBounds, letV, bindV, v,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.cost, Comp.queries,
        Comp.size, compLitSize, Expr.cost, Expr.size, exprLitSize, Nat.zero_add, Nat.add_zero]
      refine ⟨?_, cpaRecvKC_r64_le .., ?_, ?_, cpaRecvKC_litSize_le ..⟩
      · grw [cpaRecvKC_cost_le]
        omega
      · refine (cpaRecvKC_queries_prim_le ..).trans ?_
        dsimp only [cpaArmQ0]
        omega
      · grw [cpaRecvKC_size_le]
        omega
    · clear * -
      dsimp only [cpaArmB, cpaOnlineArmSize]
      omega
  have hSh : ∀ {a Bm Qm Zm}
      {m : Comp pqAtomicOps pqAuthPrimIface [a, cpaSRT, (authCodec S).Q] (.prod (authCodec S).R cpaSRT)},
      AtomBounds m Bm Qm Zm → AtomBounds (shadowArmC (sh := shA) m) (Bm + 14) Qm (Zm + 14) := by
    intro a Bm Qm Zm m hm
    simp only [AtomBounds, shadowArmC_cost, shadowArmC_queries, shadowArmC_size] at hm ⊢
    omega
  have hRevPost : AtomBounds (shadowArmC (sh := shA) (.ret (.pair aNoneAtomicE .v1) :
      Comp pqAtomicOps pqAuthPrimIface [.unit, cpaSRT, (authCodec S).Q]
        (.prod (authCodec S).R cpaSRT))) (cpaArmB S F 137414 2055) (cpaArmQ0 S) 39 :=
    (hSh (cpaRevArm_bounds (B := 25) (Z := 25) le_rfl)).mono ⟨by
      clear * -
      dsimp only [cpaArmB]
      omega, le_rfl, le_rfl⟩
  refine ⟨?_, ?_⟩
  · unfold cpaKindHandlePreC
    refine cpaDispatch_bounds S F
      (fun m => Comp.bind (shadowArmC (sh := shA) m) (.ret (.inl .v0)))
      18 137418 137100 2430 1668
      (fun hm => cpaWrapInl_atomBounds (hSh hm) (Nat.add_assoc _ 14 4).le (Nat.add_assoc _ 14 4).le)
      ?_ ?_
      (cpaWrapInl_atomBounds (hRcv true) (cpaArmB_add_le S F (by decide)) le_rfl)
      (cpaWrapInl_atomBounds (hRcv false) (cpaArmB_add_le S F (by decide)) le_rfl)
      (cpaWrapInl_atomBounds hRevPost (cpaArmB_add_le S F (by decide)) (by decide))
      (by decide) (by decide) (by decide) (by decide)
    all_goals
      dsimp only
      rw [liftAuthPrim1_eq]
      refine (bindRet2_add _ _ _
        (cpaCaseSumSync_bounds S F 136376 137410 8 _ _ _ _ _
          (cpaOnlineLift_bounds S F 90860 0 136376 0 6 _ _ (cpaSendSlotH_leg S F _ true _ ?_)
            (by decide) (by decide) (by decide))
          (by decide) (by decide))).mono ?_
      · simp only [LegBounds, letV, caseSumV, v,
          _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.cost, Comp.queries,
          Comp.size, compLitSize, Expr.cost, Expr.size, exprLitSize]
        omega
      · clear * -
        simp only [Expr.cost, Expr.size, Expr.v1, Expr.v2, cpaArmB, cpaOnlineArmSize]
        omega
  · unfold cpaKindHandlePostC
    refine cpaDispatch_bounds S F (fun m => shadowArmC (sh := shA) m)
      14 137414 137100 2430 1664 hSh ?_ ?_
      ((hRcv true).mono ⟨le_rfl, le_rfl, Nat.le_add_right _ _⟩)
      ((hRcv false).mono ⟨le_rfl, le_rfl, Nat.le_add_right _ _⟩)
      (hRevPost.mono ⟨le_rfl, le_rfl, by decide⟩)
      (by decide) (by decide) (by decide) (by decide)
    all_goals
      dsimp only
      rw [liftAuthPrim1_eq]
      refine (shadowBindC_add
        (cpaOnlineLift_bounds S F 90860 0 136376 0 6 _ _ (cpaSendSlotH_leg S F _ false _ ?_)
          (by decide) (by decide) (by decide))
        (cpaSendPostSync_bounds S F.K_cap (Γ := [(authCodec S).Q]))).mono ?_
      · simp only [LegBounds, letV, caseSumV, v, aNone,
          _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.cost, Comp.queries,
          Comp.size, compLitSize, Expr.cost, Expr.size, exprLitSize]
        omega
      · clear * -
        dsimp only [cpaArmB, cpaOnlineArmSize]
        omega

/-! ## Section 2: Exported Hoisted Stage, Handler, and Program Bounds -/

theorem cpaKindInitC_cost_le (S : Setup) (b : QueryBudget) :
    (cpaKindInitC S b).cost ≤ 1000 + 2 * Nat.log 2 S.N_sess_tot :=
  AuthCoreKCostCpa.cpaKindInitC_cost_le S b

theorem cpaKindHandlePreC_costAt_kind1_le (S : Setup) (F : AuthKindFuels)
    (s : (Ty.prod (Ty.prod (embedTy cpaStTy) roBothAvlTy) shA).denote) (q : AuthQuery S)
    (hk : authQueryKind q = 1) :
    (cpaKindHandlePreC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      4420 * bits F.K_cap + 1668 :=
  (cpaKindHandlesHC_bounds S F).1.2 s q hk

theorem cpaKindHandlePreC_cost_le (S : Setup) (F : AuthKindFuels) :
    (cpaKindHandlePreC S F).cost ≤
      137100 + 6100 * F.K_on + 2400 * min F.K_on S.N_dh + 11300 * min F.K_on S.N_sess_tot +
        797 * F.K_ro + (8500 * bits F.K_cap + 2430) :=
  (cpaKindHandlesHC_bounds S F).1.1.1

theorem cpaKindHandlePreC_costAt_kind0_le (S : Setup) (F : AuthKindFuels)
    (s : (Ty.prod (Ty.prod (embedTy cpaStTy) roBothAvlTy) shA).denote) (q : AuthQuery S)
    (hk : authQueryKind q = 0) :
    (cpaKindHandlePreC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      137100 + 6100 * F.K_on + 2400 * min F.K_on S.N_dh + 11300 * min F.K_on S.N_sess_tot +
        797 * F.K_ro + (8500 * bits F.K_cap + 2430) := by
  let _ := hk
  exact (Comp.costAt_le_cost _ _).trans (cpaKindHandlePreC_cost_le S F)

theorem cpaKindChDoneC_cost_le :
    cpaKindChDoneC.cost ≤ 25000 :=
  AuthCoreKCostCpa.cpaKindChDoneC_cost_le

theorem cpaKindResumeC_cost_le (S : Setup) :
    (cpaKindResumeC S).cost ≤ 38800 :=
  (cpaKindResumeHC_bounds S).1

theorem cpaKindHandlePostC_costAt_kind1_le (S : Setup) (F : AuthKindFuels)
    (s : (Ty.prod (Ty.prod (embedTy cpaStTy) roBothAvlTy) shA).denote) (q : AuthQuery S)
    (hk : authQueryKind q = 1) :
    (cpaKindHandlePostC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      4420 * bits F.K_cap + 1664 :=
  (cpaKindHandlesHC_bounds S F).2.2 s q hk

theorem cpaKindHandlePostC_cost_le (S : Setup) (F : AuthKindFuels) :
    (cpaKindHandlePostC S F).cost ≤
      137100 + 6100 * F.K_on + 2400 * min F.K_on S.N_dh + 11300 * min F.K_on S.N_sess_tot +
        797 * F.K_ro + (8500 * bits F.K_cap + 2430) :=
  (cpaKindHandlesHC_bounds S F).2.1.1

theorem cpaKindHandlePostC_costAt_kind0_le (S : Setup) (F : AuthKindFuels)
    (s : (Ty.prod (Ty.prod (embedTy cpaStTy) roBothAvlTy) shA).denote) (q : AuthQuery S)
    (hk : authQueryKind q = 0) :
    (cpaKindHandlePostC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      137100 + 6100 * F.K_on + 2400 * min F.K_on S.N_dh + 11300 * min F.K_on S.N_sess_tot +
        797 * F.K_ro + (8500 * bits F.K_cap + 2430) := by
  let _ := hk
  exact (Comp.costAt_le_cost _ _).trans (cpaKindHandlePostC_cost_le S F)

theorem cpaKindFinishC_cost_le (S : Setup) (F : AuthKindFuels) :
    (cpaKindFinishC S F).cost ≤
      200 + 620 * min F.K_on S.N_dh + 1632 * (min F.K_on S.N_dh) ^ 2 +
        150 * F.K_on + 14267 * F.K_on ^ 2 :=
  AuthCoreKCostCpa.cpaKindFinishC_cost_le S F

theorem cpaKindInitC_queries_prim_le (S : Setup) (b : QueryBudget) :
    (cpaKindInitC S b).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight = 0 :=
  AuthCoreKCostCpa.cpaKindInitC_queries_prim_le S b

theorem cpaKindHandlePreC_queries_prim_le (S : Setup) (F : AuthKindFuels) :
    (cpaKindHandlePreC S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      40 + 30 * S.N_dh + 12 * S.N_sess_tot :=
  (cpaKindHandlesHC_bounds S F).1.1.2.1

theorem cpaKindChDoneC_queries_prim_le :
    cpaKindChDoneC.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight = 0 :=
  AuthCoreKCostCpa.cpaKindChDoneC_queries_prim_le

theorem cpaKindResumeC_queries_prim_le (S : Setup) :
    (cpaKindResumeC S).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ 3 :=
  (cpaKindResumeHC_bounds S).2.1

theorem cpaKindHandlePostC_queries_prim_le (S : Setup) (F : AuthKindFuels) :
    (cpaKindHandlePostC S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      40 + 30 * S.N_dh + 12 * S.N_sess_tot :=
  (cpaKindHandlesHC_bounds S F).2.1.2.1

theorem cpaKindFinishC_queries_prim_le (S : Setup) (F : AuthKindFuels) :
    (cpaKindFinishC S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      20 + 20 * S.N_dh :=
  AuthCoreKCostCpa.cpaKindFinishC_queries_prim_le S F

theorem aeadCpa1KeyKindProgH_size_le (S : Setup) (b : QueryBudget) :
    (aeadCpa1KeyKindProgH S b).size ≤
      reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) := by
  let F := AuthKindFuels.ofBudget S b
  obtain ⟨hInit0, hCh0, hFin0, _, _, _, _, _, _, _⟩ := cpaSharedArms_size_le S b F
  obtain ⟨hPre, hPost⟩ := cpaKindHandlesHC_bounds S F
  refine cpaTwoStage_size_le S b (aeadCpa1KeyKindProgH S b) ?_ hPre.1.2.2 ?_
    (cpaKindResumeHC_bounds S).2.2 hPost.1.2.2 ?_
  · dsimp only [aeadCpa1KeyKindProgH]
    rw [shadowInitC_size]
    simp only [Expr.size]
    exact (Nat.add_le_add_right (Nat.add_le_add_right hInit0 1) 8).trans (by omega)
  · dsimp only [aeadCpa1KeyKindProgH]
    rw [shadowFstC_size]
    exact (Nat.add_le_add_right hCh0 4).trans (by omega)
  · dsimp only [aeadCpa1KeyKindProgH]
    rw [shadowFstC_size]
    dsimp only [F] at hFin0
    exact (Nat.add_le_add_right hFin0 4).trans (by omega)

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostCpaH
