/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaH -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Pqxdh.Security.Auth.Headline -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaHFix
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfCost
import Computational.Proofs.SignalPqxdh.AtomicLift
import Computational.Proofs.SignalPqxdh.PqFixFacts
import Computational.Proofs.ReductionDsl.AtomicTablesHonest
import Computational.Proofs.ReductionDsl.KindedCost
meta import Computational.Proofs.WordRAM.Compile.Auto.AstTactic

/-!
# Cost, Query, Size, Block, and Per-Kind Bounds for `aeadCpaM5_1KeyKindProgH`

Proves all syntactic two-stage cost, query, size, block-boundedness, and per-kind cost bounds for
the `pow8`-hoisted Audit M5 `AeadIndCpa` reduction `aeadCpaM5_1KeyKindProgH`:
- per-phase `cost`, `queries`, and `size` bounds for all 6 stages,
- `aeadCpaM5_1KeyKindProgH_size_le`,
- `aeadCpaM5_1KeyKindProgH_totalCost_le_stepCostBudget`,
- `aeadCpaM5_1KeyKindProgH_q_prim`,
- `aeadCpaM5_1KeyKindProgH_blocks` (`GRed2BlockBounded`),
- `aeadCpaM5_1KeyKindProgH_costByKind` (`CostBoundedByKind`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaHCost

open _root_.SignalPqxdh (Setup QueryBudget AuthQuery authMaxWireLen)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface)
open _root_.SignalPqxdh.LegacyCosted (pqxdhOps pqPrimIface)
open _root_.SignalPqxdh.Security (
  stepCostBudget stepCostBudgetSplit primQueryBudget GRed2BlockBounded
  authQueryKind authKindCounts authPrimIfacePrimQueryWeight samplerZeroQueryWeight)
open _root_.ReductionDsl (Ty Var Expr Comp pqAtomicSig pqAtomicOps pqAtomicSamplers_sizeHonest
  PB bits reductionSizeBudget)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  exprLitSize compLitSize gred2BlockBounded_atomic_of_totalCost_le
  one_le_authPTag_qCost one_le_pqAtomicSamplers_sCost)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  PT v letV natLt preKeyBundleTy idealShadowTy sendQTy recvQTy)
open AuthCoreK (AuthKindFuels authQueryAtomicTy authRespAtomicTy)
open AuthShadowWrapH (shadowArmC shadowBindC)
open AuthShadowWrapHCost (shadowArmC_cost shadowArmC_size shadowArmC_queries
  shadowFstC_cost shadowFstC_size shadowFstC_queries
  shadowInitC_cost shadowInitC_size shadowInitC_queries
  shadowBindC_cost shadowBindC_size shadowBindC_queries)
open AuthM5KBase (authM5StateTy preparedM5SendTy)
open AuthM5KBaseH (shA prepareAuthM5SendHC prepareAuthM5RecvHC)
open AuthM5KCpa (m5CpaMetaTy m5CpaShadowStTy m5CpaPayloadAtomTy cmIdx cmSendCount
  cpaM5RoArmC cpaM5RoRootArmC)
open AuthM5KCpaCost (LegBounds AtomBounds CpaM5HandleSizeTail legBounds_of_ast cpaM5_lift_bounds
  cpaM5_syncPost_bounds cpaM5_caseSumSyncLift_bounds cpaM5_wrapInl_atomBounds
  cpaM5_revArm_bounds cpaM5_revInlArm_bounds cpaM5_recvBody_bounds cpaM5_sendWrap_bounds
  cpaM5_idealFreshFlag_bounds cpaM5RoArmC_cost_le cpaM5RoRootArmC_cost_le
  cpaM5_dispatch_bounds cpaM5_twoStage_all_bounds
  cpaM5KindInitC_cost_le cpaM5KindInitC_queries_eq cpaM5KindInitC_size_le
  cpaM5KindChDoneC_cost_le cpaM5KindChDoneC_queries_eq cpaM5KindChDoneC_size_le
  cpaM5KindFinishC_cost_le cpaM5KindFinishC_queries_le cpaM5KindFinishC_size_le)
open AuthM5KCpaH (m5CpaShadowStHTy m5CpaRecvHC m5CpaRecvClosedHC
  m5CpaFinishNormalSendHC m5CpaFinishPreSendHC m5CpaSendPreHC m5CpaSendPostHC m5CpaResumeLegHC
  cpaM5WrapInlH cpaM5RecvArmHC cpaM5SendPostArmHC cpaM5SendPreArmHC cpaM5KindInitHC
  cpaM5KindHandlePreHC cpaM5KindChDoneHC cpaM5KindResumeHC cpaM5KindHandlePostHC
  cpaM5KindFinishHC aeadCpaM5_1KeyKindProgH)

/-! ## Section 1: Hoisted Atomic Arm Bounds -/

theorem cpaM5RoArmHC_cost_le (cap : ℕ) {Γ : List (Ty pqAtomicSig)} :
    (shadowArmC (sh := shA) (cpaM5RoArmC cap (Γ := Γ))).cost ≤ 4420 * bits cap + 1590 := by
  rw [shadowArmC_cost]
  linarith [cpaM5RoArmC_cost_le cap (Γ := Γ)]

theorem cpaM5RoRootArmHC_cost_le (cap : ℕ) {Γ : List (Ty pqAtomicSig)} :
    (shadowArmC (sh := shA) (cpaM5RoRootArmC cap (Γ := Γ))).cost ≤ 4420 * bits cap + 1590 := by
  rw [shadowArmC_cost]
  linarith [cpaM5RoRootArmC_cost_le cap (Γ := Γ)]

private theorem cpaM5_shadowBind_bounds {a t : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (cap : ℕ)
    (m₁ : Comp pqAtomicOps pqAuthPrimIface (a :: m5CpaShadowStTy :: shA :: Γ) (.prod t shA))
    (m₂ : Comp pqAtomicOps pqAuthPrimIface (t :: a :: m5CpaShadowStTy :: Γ)
      (.prod authRespAtomicTy m5CpaShadowStTy))
    {B₁ Q Z₁ B Z' : ℕ} (h₁ : AtomBounds m₁ B₁ Q Z₁)
    (h₂ : AtomBounds m₂ (8500 * bits cap + 2076) 0 (3886 + 4 * bits (avlHeightCap cap)))
    (hB : B₁ + 8500 * bits cap + 2099 ≤ B) (hZ : Z₁ + 4 * bits (avlHeightCap cap) + 3909 ≤ Z') :
    AtomBounds (shadowBindC (t := t) m₁ m₂) B Q Z' := by
  simp only [AtomBounds, shadowBindC_cost, shadowBindC_queries, shadowBindC_size] at h₁ h₂ ⊢
  omega

private theorem cpaM5ArmsHC_bounds (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)} :
    let B := 178000 + 5400 * F.K_on + 42500 * min F.K_on S.N_dh + 825 * F.K_ro + (8500 * bits F.K_cap + 2100)
    let Q := 23 * min F.K_on S.N_dh + 33
    let ZS := 80 * bits F.K_on + 120 * bits (min F.K_on S.N_dh) + 20 * bits F.K_ro +
      4 * bits (avlHeightCap F.K_cap)
    AtomBounds (cpaM5RecvArmHC S F opk (Γ := Γ)) B Q
      (67000 + 110 * bits F.K_on + 100 * bits (min F.K_on S.N_dh) + 20 * bits F.K_ro +
        4 * bits (avlHeightCap F.K_cap)) ∧
    AtomBounds (cpaM5SendPreArmHC S F opk (Γ := Γ)) (B + 4) Q (49000 + ZS) ∧
    AtomBounds (cpaM5SendPostArmHC S F opk (Γ := Γ)) B Q (48000 + ZS) := by
  dsimp only
  let ΔBase : List PT := [.prod (.prod (.prod authM5StateTy m5CpaMetaTy) sendQTy) idealShadowTy]
  let Δm := authM5StateTy :: ΔBase
  let Δmt := m5CpaMetaTy :: Δm
  let Δx := sendQTy :: Δmt
  let Δ0 := idealShadowTy :: Δx
  let Δp := preparedM5SendTy :: .opt preparedM5SendTy :: preKeyBundleTy :: Δ0
  let flag : Expr pqxdhOps (preKeyBundleTy :: Δ0) .bool :=
    natLt (cmSendCount (v (.zero : Var Δmt _))) (cmIdx (v (.zero : Var Δmt _)))
  have hFlag : flag.cost ≤ 10 ∧ flag.size ≤ 10 ∧ exprLitSize flag = 0 :=
    cpaM5_idealFreshFlag_bounds (Δ := preKeyBundleTy :: Δ0) (.zero : Var Δmt _)
  have hPrep : LegBounds (prepareAuthM5SendHC false S F.K_on F.K_ro opk flag (.zero : Var Δm _) (.zero : Var Δx _))
      (36010 + F.K_on * 3600 + min F.K_on S.N_dh * 1400 + F.K_ro * 550) (min F.K_on S.N_dh * 9 + 25)
      (1510 + 8 * bits F.K_on + 12 * bits (min F.K_on S.N_dh) + 2 * bits F.K_ro) 100 :=
    ⟨(AuthM5KBaseHCost.prepareAuthM5SendHC_cost_le false S F.K_on F.K_ro opk flag (.zero : Var Δm _) (.zero : Var Δx _)).trans (by omega),
     AuthM5KBaseHCost.prepareAuthM5SendHC_r64_eq false S F.K_on F.K_ro opk flag (.zero : Var Δm _) (.zero : Var Δx _),
     AuthM5KBaseHCost.prepareAuthM5SendHC_prim_le false S F.K_on F.K_ro opk flag (.zero : Var Δm _) (.zero : Var Δx _),
     (AuthM5KBaseHCost.prepareAuthM5SendHC_size_le false S F.K_on F.K_ro opk flag (.zero : Var Δm _) (.zero : Var Δx _)).1.trans (by omega),
     (AuthM5KBaseHCost.prepareAuthM5SendHC_size_le false S F.K_on F.K_ro opk flag (.zero : Var Δm _) (.zero : Var Δx _)).2.trans (by omega)⟩
  have hLet4 : ∀ {out : PT} (body : Comp pqxdhOps pqPrimIface Δ0 out) {C Q Z L : ℕ},
      LegBounds body C Q Z L →
      LegBounds (letV (.fst (.fst (.fst (.var .zero)))) fun _ =>
        letV (.snd (.fst (.fst (.var (.succ .zero))))) fun _ =>
        letV (.snd (.fst (.var (.succ (.succ .zero))))) fun _ =>
        letV (.snd (.var (.succ (.succ (.succ .zero))))) fun _ => body) (C + 30) Q (Z + 30) L := by
    intro out body C Q Z L hB
    simp only [LegBounds, letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      Comp.cost, Comp.queries, Comp.size, compLitSize, Expr.cost, Expr.size, exprLitSize] at hB ⊢
    omega
  refine ⟨?_, ?_, ?_⟩
  · let ΔR : List PT := [.prod (.prod authM5StateTy recvQTy) idealShadowTy]
    let ΔR1 := authM5StateTy :: ΔR
    let ΔR2 := recvQTy :: ΔR1
    let ΔR3 := idealShadowTy :: ΔR2
    have hB : LegBounds (m5CpaRecvHC S F.K_on F.K_ro opk (.zero : Var ΔR1 _) (.zero : Var ΔR2 _) (.zero : Var ΔR3 _))
        _ _ _ _ :=
      cpaM5_recvBody_bounds S F.K_on F.K_ro (.zero : Var ΔR1 _) (Δ := ΔR3)
        (prepareAuthM5RecvHC false S F.K_on opk (.zero : Var ΔR1 _) (.zero : Var ΔR2 _) (.zero : Var ΔR3 _))
        ⟨AuthM5KBaseHCost.prepareAuthM5RecvHC_cost_le false S F.K_on opk _ _ _,
         AuthM5KBaseHCost.prepareAuthM5RecvHC_r64_eq false S F.K_on opk _ _ _,
         AuthM5KBaseHCost.prepareAuthM5RecvHC_prim_le false S F.K_on opk _ _ _,
         AuthM5KBaseHCost.prepareAuthM5RecvHC_size_le false S F.K_on opk _ _ _⟩
    have hCl : LegBounds (m5CpaRecvClosedHC S F.K_on F.K_ro opk)
        (88500 + F.K_on * 480 + min F.K_on S.N_dh * 28250 + F.K_ro * 550) (23 * min F.K_on S.N_dh + 33)
        (6200 + 11 * bits F.K_on + 10 * bits (min F.K_on S.N_dh) + 2 * bits F.K_ro) 320 := by
      unfold m5CpaRecvClosedHC
      simp only [LegBounds, letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
        Comp.cost, Comp.queries, Comp.size, compLitSize, Expr.cost, Expr.size, exprLitSize] at hB ⊢
      omega
    unfold cpaM5RecvArmHC
    refine cpaM5_shadowBind_bounds F.K_cap _ _
      (B₁ := 133010 + 720 * F.K_on + 42400 * min F.K_on S.N_dh + 825 * F.K_ro)
      (Z₁ := 62410 + 110 * bits F.K_on + 100 * bits (min F.K_on S.N_dh) + 20 * bits F.K_ro)
      ?_ ?_ ?_ ?_
    · have hL := cpaM5_lift_bounds _
        (.pair (.pair (.fst (.fst .v1)) .v0) .v2 :
          Expr pqAtomicOps (AuthCoreK.authRecvQAtomicTy :: m5CpaShadowStTy :: shA :: Γ) _) 7 hCl
        (B := 133000 + 720 * F.K_on + 42400 * min F.K_on S.N_dh + 825 * F.K_ro)
        (Q' := 23 * min F.K_on S.N_dh + 33)
        (Z' := 62400 + 110 * bits F.K_on + 100 * bits (min F.K_on S.N_dh) + 20 * bits F.K_ro)
        (by omega) le_rfl (by omega)
        (he := by
          simp only [Expr.cost, Expr.size, Expr.v0, Expr.v1, Expr.v2]
          omega)
      simp only [AtomBounds, Comp.cost, Comp.queries, Comp.size, Expr.cost, Expr.size, Expr.v0, Expr.v3] at hL ⊢
      omega
    · exact cpaM5_syncPost_bounds F.K_cap _ _ _
    all_goals omega
  · have hCl := hLet4 (m5CpaSendPreHC S F.K_on F.K_ro opk (.zero : Var Δm _) (.zero : Var Δmt _)
        (.zero : Var Δx _) (.zero : Var Δ0 _))
      (cpaM5_sendWrap_bounds opk (.zero : Var Δx _) (Δ := Δ0) _ _ _
        (m5CpaFinishPreSendHC (.zero : Var Δp _) (.zero : Var Δm _) (.zero : Var Δmt _) (.zero : Var Δ0 _))
        hPrep (legBounds_of_ast _ (C := 81000) (Q := 8) (Z := 2700) (L := 80)
          (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast)))
    unfold cpaM5SendPreArmHC
    refine cpaM5_caseSumSyncLift_bounds F.K_cap _ _ 13 _ _ hCl ?_ ?_ ?_ ?_
    · exact cpaM5_syncPost_bounds F.K_cap _ _ _
    all_goals omega
  · have hCl := hLet4 (m5CpaSendPostHC S F.K_on F.K_ro opk (.zero : Var Δm _) (.zero : Var Δmt _)
        (.zero : Var Δx _) (.zero : Var Δ0 _))
      (cpaM5_sendWrap_bounds opk (.zero : Var Δx _) (Δ := Δ0) _ _ _
        (m5CpaFinishNormalSendHC (.zero : Var Δp _) (.zero : Var Δm _) (.zero : Var Δmt _) (.zero : Var Δ0 _))
        hPrep (legBounds_of_ast _ (C := 81000) (Q := 8) (Z := 2600) (L := 80)
          (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast)))
    unfold cpaM5SendPostArmHC
    refine cpaM5_shadowBind_bounds F.K_cap _ _
      (B₁ := 175900 + 5400 * F.K_on + 2100 * min F.K_on S.N_dh + 825 * F.K_ro)
      (Z₁ := 43300 + 80 * bits F.K_on + 120 * bits (min F.K_on S.N_dh) + 20 * bits F.K_ro)
      ?_ ?_ ?_ ?_
    · refine cpaM5_lift_bounds _ _ 10 hCl ?_ ?_ ?_
      all_goals omega
    · exact cpaM5_syncPost_bounds F.K_cap _ _ _
    all_goals omega

/-! ## Section 2: Hoisted Stage-Level Cost, Query, and Size Bounds -/

theorem cpaM5KindInitHC_cost_le (S : Setup) (b : QueryBudget) :
    (cpaM5KindInitHC S b).cost ≤ 820 + 2 * Nat.log 2 S.N_sess_tot := by
  rw [cpaM5KindInitHC, shadowInitC_cost]
  simp only [Expr.cost]
  linarith [cpaM5KindInitC_cost_le S b]

theorem cpaM5KindInitHC_queries_eq (S : Setup) (b : QueryBudget) :
    (cpaM5KindInitHC S b).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight = 0 :=
  (shadowInitC_queries _ _ _ _).trans (cpaM5KindInitC_queries_eq S b)

theorem cpaM5KindInitHC_size_le (S : Setup) (b : QueryBudget) :
    (cpaM5KindInitHC S b).size ≤ 1820 + 10 * bits (min b.q_total S.N_send_tot) := by
  rw [cpaM5KindInitHC, shadowInitC_size]
  simp only [Expr.size]
  linarith [cpaM5KindInitC_size_le S b]

theorem cpaM5KindChDoneHC_cost_le : cpaM5KindChDoneHC.cost ≤ 25010 := by
  rw [cpaM5KindChDoneHC, shadowFstC_cost]
  linarith [cpaM5KindChDoneC_cost_le]

theorem cpaM5KindChDoneHC_queries_eq :
    cpaM5KindChDoneHC.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight = 0 :=
  (shadowFstC_queries _ _ _).trans cpaM5KindChDoneC_queries_eq

theorem cpaM5KindChDoneHC_size_le : cpaM5KindChDoneHC.size ≤ 410 := by
  rw [cpaM5KindChDoneHC, shadowFstC_size]
  linarith [cpaM5KindChDoneC_size_le]

private theorem cpaM5KindResumeHC_bounds (S : Setup) : AtomBounds (cpaM5KindResumeHC S) 43000 3 22000 := by
  have hL := cpaM5_lift_bounds m5CpaResumeLegHC
    (.pair (.pair (.pair (.fst (.fst (.fst .v0))) (.snd (.fst .v0))) (.pair .v1 .v2)) (.snd .v0) :
      Expr pqAtomicOps [m5CpaShadowStHTy, m5CpaPayloadAtomTy, .opt (PB authMaxWireLen)] _) 15
    (legBounds_of_ast _ (C := 28000) (Q := 3) (Z := 2100) (L := 50)
      (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast))
    (B := 42030) (Q' := 3) (Z' := 21100) (by omega) le_rfl (by omega)
  unfold cpaM5KindResumeHC
  simp only [AtomBounds, Comp.cost, Comp.queries, Comp.size, Expr.cost, Expr.size, Expr.v0, Expr.v1] at hL ⊢
  omega

theorem cpaM5KindResumeHC_cost_le (S : Setup) : (cpaM5KindResumeHC S).cost ≤ 43000 :=
  (cpaM5KindResumeHC_bounds S).1

theorem cpaM5KindResumeHC_queries_le (S : Setup) :
    (cpaM5KindResumeHC S).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ 3 :=
  (cpaM5KindResumeHC_bounds S).2.1

theorem cpaM5KindResumeHC_size_le (S : Setup) : (cpaM5KindResumeHC S).size ≤ 22000 :=
  (cpaM5KindResumeHC_bounds S).2.2

theorem cpaM5KindFinishHC_cost_le (S : Setup) (F : AuthKindFuels) :
    (cpaM5KindFinishHC S F).cost ≤
      310 + 630 * min F.K_on S.N_dh + 1632 * (min F.K_on S.N_dh) ^ 2 +
        150 * F.K_on + 14267 * F.K_on ^ 2 := by
  rw [cpaM5KindFinishHC, shadowFstC_cost]
  linarith [cpaM5KindFinishC_cost_le S F]

theorem cpaM5KindFinishHC_queries_le (S : Setup) (F : AuthKindFuels) :
    (cpaM5KindFinishHC S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      min F.K_on S.N_dh * 5 :=
  (shadowFstC_queries _ _ _).le.trans (cpaM5KindFinishC_queries_le S F)

theorem cpaM5KindFinishHC_size_le (S : Setup) (F : AuthKindFuels) :
    (cpaM5KindFinishHC S F).size ≤
      6610 + 80 * bits F.K_on + 100 * bits (min F.K_on S.N_dh) := by
  rw [cpaM5KindFinishHC, shadowFstC_size]
  linarith [cpaM5KindFinishC_size_le S F]

private theorem cpaM5KindHandlesHC_bounds (S : Setup) (F : AuthKindFuels) :
    let B := 178050 + 5400 * F.K_on + 42500 * min F.K_on S.N_dh + 825 * F.K_ro + (8500 * bits F.K_cap + 2100)
    let Q := 23 * min F.K_on S.N_dh + 33
    (AtomBounds (cpaM5KindHandlePreHC S F) B Q (268000 + CpaM5HandleSizeTail S F) ∧
      ∀ (s : m5CpaShadowStHTy.denote) (q : AuthQuery S), authQueryKind q = 1 →
        (cpaM5KindHandlePreHC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
          4420 * bits F.K_cap + 1680) ∧
    (AtomBounds (cpaM5KindHandlePostHC S F) B Q (266000 + CpaM5HandleSizeTail S F) ∧
      ∀ (s : m5CpaShadowStHTy.denote) (q : AuthQuery S), authQueryKind q = 1 →
        (cpaM5KindHandlePostHC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
          4420 * bits F.K_cap + 1680) := by
  dsimp only [CpaM5HandleSizeTail]
  have hT := cpaM5ArmsHC_bounds S F true (Γ := [authQueryAtomicTy])
  have hF := cpaM5ArmsHC_bounds S F false (Γ := [authQueryAtomicTy])
  refine ⟨?_, ?_⟩
  · unfold cpaM5KindHandlePreHC
    exact cpaM5_dispatch_bounds S F (fun m => cpaM5WrapInlH (shadowArmC (sh := shA) m)) 18
      (fun m => by
        simp only [cpaM5WrapInlH, Comp.cost, Comp.queries, Comp.size, Expr.cost, Expr.size, Expr.v0,
          Nat.add_zero, shadowArmC_cost, shadowArmC_queries, shadowArmC_size]
        omega)
      hT.2.1 hF.2.1
      (cpaM5_wrapInl_atomBounds hT.1 (by omega) (le_refl _))
      (cpaM5_wrapInl_atomBounds hF.1 (by omega) (le_refl _))
      (cpaM5_revInlArm_bounds (by omega))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · unfold cpaM5KindHandlePostHC
    exact cpaM5_dispatch_bounds S F (fun m => shadowArmC (sh := shA) m) 14
      (fun m => by
        rw [shadowArmC_cost, shadowArmC_queries, shadowArmC_size]
        omega)
      hT.2.2 hF.2.2 hT.1 hF.1 (cpaM5_revArm_bounds (by omega))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem cpaM5KindHandlePreHC_costAt_kind1_le (S : Setup) (F : AuthKindFuels)
    (s : m5CpaShadowStHTy.denote) (q : AuthQuery S) (hk : authQueryKind q = 1) :
    (cpaM5KindHandlePreHC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      4420 * bits F.K_cap + 1680 :=
  (cpaM5KindHandlesHC_bounds S F).1.2 s q hk

theorem cpaM5KindHandlePreHC_cost_le (S : Setup) (F : AuthKindFuels) :
    (cpaM5KindHandlePreHC S F).cost ≤
      178050 + 5400 * F.K_on + 42500 * min F.K_on S.N_dh + 825 * F.K_ro +
        (8500 * bits F.K_cap + 2100) :=
  (cpaM5KindHandlesHC_bounds S F).1.1.1

theorem cpaM5KindHandlePreHC_costAt_kind0_le (S : Setup) (F : AuthKindFuels)
    (s : m5CpaShadowStHTy.denote) (q : AuthQuery S) (hk : authQueryKind q = 0) :
    (cpaM5KindHandlePreHC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      178050 + 5400 * F.K_on + 42500 * min F.K_on S.N_dh + 825 * F.K_ro +
        (8500 * bits F.K_cap + 2100) := by
  let _ := hk
  exact (Comp.costAt_le_cost _ _).trans (cpaM5KindHandlePreHC_cost_le S F)

theorem cpaM5KindHandlePreHC_queries_le (S : Setup) (F : AuthKindFuels) :
    (cpaM5KindHandlePreHC S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      23 * min F.K_on S.N_dh + 33 :=
  (cpaM5KindHandlesHC_bounds S F).1.1.2.1

theorem cpaM5KindHandlePostHC_costAt_kind1_le (S : Setup) (F : AuthKindFuels)
    (s : m5CpaShadowStHTy.denote) (q : AuthQuery S) (hk : authQueryKind q = 1) :
    (cpaM5KindHandlePostHC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      4420 * bits F.K_cap + 1680 :=
  (cpaM5KindHandlesHC_bounds S F).2.2 s q hk

theorem cpaM5KindHandlePostHC_cost_le (S : Setup) (F : AuthKindFuels) :
    (cpaM5KindHandlePostHC S F).cost ≤
      178050 + 5400 * F.K_on + 42500 * min F.K_on S.N_dh + 825 * F.K_ro +
        (8500 * bits F.K_cap + 2100) :=
  (cpaM5KindHandlesHC_bounds S F).2.1.1

theorem cpaM5KindHandlePostHC_costAt_kind0_le (S : Setup) (F : AuthKindFuels)
    (s : m5CpaShadowStHTy.denote) (q : AuthQuery S) (hk : authQueryKind q = 0) :
    (cpaM5KindHandlePostHC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      178050 + 5400 * F.K_on + 42500 * min F.K_on S.N_dh + 825 * F.K_ro +
        (8500 * bits F.K_cap + 2100) := by
  let _ := hk
  exact (Comp.costAt_le_cost _ _).trans (cpaM5KindHandlePostHC_cost_le S F)

theorem cpaM5KindHandlePostHC_queries_le (S : Setup) (F : AuthKindFuels) :
    (cpaM5KindHandlePostHC S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      23 * min F.K_on S.N_dh + 33 :=
  (cpaM5KindHandlesHC_bounds S F).2.1.2.1

/-! ## Section 3: Top-Level `aeadCpaM5_1KeyKindProgH` Exported Theorems -/

private theorem aeadCpaM5_1KeyKindProgH_all_bounds (S : Setup) (b : QueryBudget) :
    (aeadCpaM5_1KeyKindProgH S b).size ≤ reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) ∧
    (aeadCpaM5_1KeyKindProgH S b).totalCost b.q_total ≤ stepCostBudget S b ∧
    (aeadCpaM5_1KeyKindProgH S b).totalQueries authPrimIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤
      primQueryBudget S b ∧
    (aeadCpaM5_1KeyKindProgH S b).CostBoundedByKind authQueryKind (authKindCounts b)
      (stepCostBudgetSplit S b (b.q_ro + b.q_roRoot)) := by
  have hH := cpaM5KindHandlesHC_bounds S (AuthKindFuels.ofBudget S b)
  exact cpaM5_twoStage_all_bounds S b (AuthKindFuels.ofBudget S b) rfl (aeadCpaM5_1KeyKindProgH S b)
    ⟨cpaM5KindInitHC_cost_le S b, (cpaM5KindInitHC_queries_eq S b).le, cpaM5KindInitHC_size_le S b⟩
    ⟨cpaM5KindChDoneHC_cost_le, cpaM5KindChDoneHC_queries_eq.le, cpaM5KindChDoneHC_size_le⟩
    (cpaM5KindResumeHC_bounds S)
    ⟨cpaM5KindFinishHC_cost_le S _, cpaM5KindFinishHC_queries_le S _, cpaM5KindFinishHC_size_le S _⟩
    ⟨hH.1.1.1, hH.1.1.2.1.trans (by omega), hH.1.1.2.2⟩
    ⟨hH.2.1.1, hH.2.1.2.1.trans (by omega), hH.2.1.2.2⟩
    hH.1.2 hH.2.2

theorem aeadCpaM5_1KeyKindProgH_size_le (S : Setup) (b : QueryBudget) :
    (aeadCpaM5_1KeyKindProgH S b).size ≤
      reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) :=
  (aeadCpaM5_1KeyKindProgH_all_bounds S b).1

theorem aeadCpaM5_1KeyKindProgH_totalCost_le_stepCostBudget (S : Setup) (b : QueryBudget) :
    (aeadCpaM5_1KeyKindProgH S b).totalCost b.q_total ≤ stepCostBudget S b :=
  (aeadCpaM5_1KeyKindProgH_all_bounds S b).2.1

theorem aeadCpaM5_1KeyKindProgH_q_prim (S : Setup) (b : QueryBudget) :
    (aeadCpaM5_1KeyKindProgH S b).totalQueries authPrimIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤
      primQueryBudget S b :=
  (aeadCpaM5_1KeyKindProgH_all_bounds S b).2.2.1

theorem aeadCpaM5_1KeyKindProgH_blocks (S : Setup) (b : QueryBudget) (ℓ : Nat) :
    GRed2BlockBounded S b ℓ (aeadCpaM5_1KeyKindProgH S b) :=
  gred2BlockBounded_atomic_of_totalCost_le pqAtomicSamplers_sizeHonest
    one_le_authPTag_qCost one_le_pqAtomicSamplers_sCost S b ℓ (aeadCpaM5_1KeyKindProgH S b)
    (aeadCpaM5_1KeyKindProgH_totalCost_le_stepCostBudget S b)
    (aeadCpaM5_1KeyKindProgH_size_le S b)
    (Computational.Proofs.SignalPqxdh.PqFixFacts.pqIoF_auth_prim S)
    (Computational.Proofs.SignalPqxdh.PqFixFacts.pqAtomicSamplers_fixHonest S b)
    (AuthM5KCpaHFix.aeadCpaM5_1KeyKindProgH_fix S b)

theorem aeadCpaM5_1KeyKindProgH_costByKind (S : Setup) (b : QueryBudget) :
    (aeadCpaM5_1KeyKindProgH S b).CostBoundedByKind authQueryKind (authKindCounts b)
      (stepCostBudgetSplit S b (b.q_ro + b.q_roRoot)) :=
  (aeadCpaM5_1KeyKindProgH_all_bounds S b).2.2.2

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaHCost
