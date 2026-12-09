/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.StepSim -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSimBase -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.AtomicSizeHonest
import Computational.Proofs.SignalPqxdh.LegFixOkBase
import Computational.Proofs.SignalPqxdh.PqFixLift
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhEvalEq
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKFixG
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSimA
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoCacheRefine
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs

/-!
# Kind-Split One-Key `Auth` Case-C (`DH3`-Only) Gap-DH Reduction `a1g2SendKindProg`

**Checked by Lean.** Packages the Case-C (`DH3`-only) send-mixture initializer `a1g2SendInitDsl`
with the shared shadow-indexed handler `a1g2KindHandle` and extractor `a1g2KindFinish` from
`AuthGapDhK`. Proves all six `Auth1KeyCostedReductionBounds` obligations (`totalCost`, `q_sig`,
`q_ddh`, `q_prim`, `GRedBlockBounded`, `CostBoundedByKind`) by init monotonicity from
`a1g2KindProg`, and constructs the `ForgetSim` bridge `a1g2SendKindProg_forgetSim` to the lifted
legacy program `gdhSendOldAtomicProg`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSend

open OracleSpec OracleComp
open _root_.SignalPqxdh (Setup QueryBudget AuthQuery authSpec primQueryBudget)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqGapDhIface pqSigAndDdhIface
  chalIfaceSigQueryWeight chalIfaceDdhQueryWeight chalIfacePrimQueryWeight B)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface authCodec)
open _root_.SignalPqxdh.Security (stepCostBudget stepCostBudgetSplit GRedBlockBounded
  authQueryKind authKindCounts authChalIfaceSigQueryWeight authChalIfaceDdhQueryWeight
  authChalIfacePrimQueryWeight samplerZeroQueryWeight)
open _root_.ReductionDsl (Ty Var Expr Comp Env CostedReduction pqAtomicSig pqAtomicOps PB
  bits drKeyT reductionSizeBudget)
open _root_.Computational.Proofs.ReductionDsl.AtomicSizeHonest (pqAtomicSamplers_sizeHonest)
open _root_.Computational.Proofs.ReductionDsl.StepSim (ForgetSim)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (embedTy embedCtx embedVal embedEnv projVal
  embedVal_projVal mapComp mapComp_eval mapComp_queries_le comp_queries_zero_of_zero
  tlAuthSigDdh tlAuthSigDdh_sigW tlAuthSigDdh_ddhW tlAuthSigDdh_primW liftAuth1Stage
  one_le_pqAuthChalIface_qCost one_le_sigAndDdhOracle_qCost one_le_pqAtomicSamplers_sCost
  gredBlockBounded_atomic_of_totalCost_le)
open _root_.Computational.Proofs.SignalPqxdh.LegFixOkBase (allOpsE_bind_of)
open _root_.Computational.Proofs.SignalPqxdh.PqFixFacts (pqFixOkE pqIoF_auth_sigAndDdh
  pqAtomicSamplers_fixHonest)
open _root_.Computational.Proofs.SignalPqxdh.PqFixLift (QueryFixOk mapComp_allOpsE)
open _root_.SignalPqxdh.Security.ReductionDsl (authStateTy fgPatchEntryTy)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp liftGdhToSign_bind
  liftGdhToSign_pure liftGdhComp_eval)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (bindV v fgSimTy rootEntryTy a1g2StTy
  emptyAuthStE emptySimE bernoulliRatioC sampleRole2C sampleRoleSend2C sampleSpkPair2C
  fgInit2Dsl fgInitSend2Dsl a1g2InitDsl a1g2SendInitDsl fgAuth1KeyGapDhSendProg)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs
  (dfltDrKeyE dfltPbytesPair32E)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoCacheRefine
  (ShadowRelB192 ShadowRelPair32 RoCacheRelB192)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
  (AuthKindFuels)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase
  (authSimPred authSimBounds AuthCounterInv AuthBaseAtomOnlineBounded)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK
  (a1g2ShadowStTy emptyFgAuthShadowAuxE a1g2KindInit a1g2KindHandle a1g2KindFinish a1g2KindProg)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCost
  (a1g2KindProg_costBoundedByKind a1g2KindProg_totalCost_le_stepCostBudget
   a1g2KindProg_totalSigQueries_le a1g2KindProg_totalDdhQueries_le
   a1g2KindProg_totalPrimQueries_le a1g2KindProg_size_le_budget
   a1g2KindInit_sig_eq a1g2KindInit_ddh_eq a1g2KindInit_prim_eq)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKFixG
  (a1g2KindProg_fix)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSimBase
  (forgetGdh FgSimShadowInv GdhAuthInv AuthSigDdhSpec)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSimA
  (a1g2KindProg_forgetSim)

set_option allowUnsafeReducibility true in
attribute [local implicit_reducible]
  _root_.SignalPqxdh.LegacyCosted.sigAndDdhOracle
  _root_.SignalPqxdh.LegacyCosted.gapDhDdhOracle

/-- Atomic shadow-indexed initializer for Case-C (`DH3`-only) one-key `Auth` Gap-DH. -/
@[expose] def a1g2SendKindInit (S : Setup) (b : QueryBudget) :
    Comp pqAtomicOps pqAuthSigAndDdhIface [.prod (PB 32) (PB 32)] (.prod .unit a1g2ShadowStTy) :=
  Comp.bind (mapComp tlAuthSigDdh (a1g2SendInitDsl S b.q_total))
    (.ret (.pair (.fst .v0) (.pair (.snd .v0) emptyFgAuthShadowAuxE)))

/-- Kind-split one-key `Auth` Case-C (`DH3`-only) Gap-DH reduction `CostedReduction`, reusing
    `a1g2KindHandle` and `a1g2KindFinish` verbatim. -/
@[expose] def a1g2SendKindProg (S : Setup) (b : QueryBudget) :
    CostedReduction pqAtomicOps pqAuthSigAndDdhIface (authSpec S) (authCodec S)
      (.prod (PB 32) (PB 32)) .unit .bool (PB 32) where
  σ      := a1g2ShadowStTy
  init   := a1g2SendKindInit S b
  handle := a1g2KindHandle S b
  finish := a1g2KindFinish S b

/-- Atomic lift of the legacy `fgAuth1KeyGapDhSendProg` program. -/
@[expose] def gdhSendOldAtomicProg (S : Setup) (b : QueryBudget) :
    CostedReduction pqAtomicOps pqAuthSigAndDdhIface (authSpec S) (authCodec S)
      (.prod (PB 32) (PB 32)) .unit .bool (PB 32) :=
  liftAuth1Stage tlAuthSigDdh S (fgAuth1KeyGapDhSendProg S b.q_total)

/-! ## Init Cost, Size, Query, and `pqFixOkE` Bounds -/

private theorem bernoulliRatioC_map_cost_eq {Δ₁ Δ₂ : List (Ty pqSig)} (A B : ℕ) :
    (mapComp tlAuthSigDdh (liftGdhComp (bernoulliRatioC (Δ := Δ₁) A B))).cost =
      (mapComp tlAuthSigDdh (liftGdhComp (bernoulliRatioC (Δ := Δ₂) A B))).cost := by
  unfold bernoulliRatioC
  split_ifs <;> rfl

private theorem bernoulliRatioC_map_size_eq {Δ₁ Δ₂ : List (Ty pqSig)} (A B : ℕ) :
    (mapComp tlAuthSigDdh (liftGdhComp (bernoulliRatioC (Δ := Δ₁) A B))).size =
      (mapComp tlAuthSigDdh (liftGdhComp (bernoulliRatioC (Δ := Δ₂) A B))).size := by
  unfold bernoulliRatioC
  split_ifs <;> rfl

private theorem mapComp_sampleIndex_cost {Δ : List (Ty pqSig)} (N : ℕ) :
    (mapComp tlAuthSigDdh (liftGdhComp (Comp.sampleIndexC (Γ := Δ) N))).cost =
      (mapComp tlAuthSigDdh (liftGdhComp (Comp.sampleIndexC (Γ := []) N))).cost := rfl

private theorem mapComp_sampleIndex_size {Δ : List (Ty pqSig)} (N : ℕ) :
    (mapComp tlAuthSigDdh (liftGdhComp (Comp.sampleIndexC (Γ := Δ) N))).size =
      (mapComp tlAuthSigDdh (liftGdhComp (Comp.sampleIndexC (Γ := []) N))).size := rfl

private theorem sampleRoleSend2C_map_cost_le (S : Setup) {Δ : List (Ty pqSig)} :
    (mapComp tlAuthSigDdh (liftGdhComp (sampleRoleSend2C S (Δ := Δ)))).cost ≤
      (mapComp tlAuthSigDdh (liftGdhComp (sampleRole2C S (Δ := Δ)))).cost := by
  unfold sampleRoleSend2C sampleRole2C
  split_ifs <;>
    simp only [bindV, Comp.iteC, liftGdhComp, mapComp,
      _root_.Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr,
      Comp.cost, Expr.cost, Expr.litNat, v, mapComp_sampleIndex_cost]
  all_goals try omega
  have hB := bernoulliRatioC_map_cost_eq (Δ₁ := .nat :: Δ) (Δ₂ := .nat :: .nat :: Δ)
    S.N_send_opk S.N_send_no_opk
  omega

private theorem sampleRoleSend2C_map_size_le (S : Setup) {Δ : List (Ty pqSig)} :
    (mapComp tlAuthSigDdh (liftGdhComp (sampleRoleSend2C S (Δ := Δ)))).size ≤
      (mapComp tlAuthSigDdh (liftGdhComp (sampleRole2C S (Δ := Δ)))).size := by
  unfold sampleRoleSend2C sampleRole2C
  split_ifs <;>
    simp only [bindV, Comp.iteC, liftGdhComp, mapComp,
      _root_.Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr,
      Comp.size, Expr.size, Expr.litNat, v, mapComp_sampleIndex_size]
  all_goals try omega
  have hB := bernoulliRatioC_map_size_eq (Δ₁ := .nat :: Δ) (Δ₂ := .nat :: .nat :: Δ)
    S.N_send_opk S.N_send_no_opk
  omega

private theorem comp_cost_ai_eq {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (x : Comp pqAtomicOps AtomicLift.aiAuthSigDdh.toIface Γ t) :
    Comp.cost (I := pqAuthSigAndDdhIface) x = Comp.cost (I := AtomicLift.aiAuthSigDdh.toIface) x := rfl

private theorem comp_size_ai_eq {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (x : Comp pqAtomicOps AtomicLift.aiAuthSigDdh.toIface Γ t) :
    Comp.size (I := pqAuthSigAndDdhIface) x = Comp.size (I := AtomicLift.aiAuthSigDdh.toIface) x := rfl

theorem a1g2SendKindInit_cost_le_kindInit (S : Setup) (b : QueryBudget) :
    (a1g2SendKindInit S b).cost ≤ (a1g2KindInit S b).cost := by
  have hR := sampleRoleSend2C_map_cost_le S (Δ := [.prod (B 32) (B 32)])
  simp only [a1g2SendKindInit, a1g2KindInit, a1g2SendInitDsl, a1g2InitDsl, fgInitSend2Dsl,
    fgInit2Dsl, bindV, liftGdhComp, mapComp, Comp.cost, comp_cost_ai_eq] at hR ⊢
  omega

theorem a1g2SendKindInit_size_le_kindInit (S : Setup) (b : QueryBudget) :
    (a1g2SendKindInit S b).size ≤ (a1g2KindInit S b).size := by
  have hR := sampleRoleSend2C_map_size_le S (Δ := [.prod (B 32) (B 32)])
  simp only [a1g2SendKindInit, a1g2KindInit, a1g2SendInitDsl, a1g2InitDsl, fgInitSend2Dsl,
    fgInit2Dsl, bindV, liftGdhComp, mapComp, Comp.size, comp_size_ai_eq] at hR ⊢
  omega

private theorem a1g2SendInitDsl_queries_zero (S : Setup) (K : ℕ) (w : pqSigAndDdhIface.Tag → ℕ) :
    (a1g2SendInitDsl S K).queries w _root_.SignalPqxdh.LegacyCosted.samplerZeroQueryWeight = 0 := by
  unfold a1g2SendInitDsl fgInitSend2Dsl sampleRoleSend2C sampleSpkPair2C bernoulliRatioC
  by_cases h0 : S.N_id = 0 <;> split_ifs <;>
    simp [liftGdhComp, bindV, Comp.iteC, Comp.sampleIndexC, Comp.sampleBoolC,
      _root_.SignalPqxdh.LegacyCosted.samplerZeroQueryWeight, Comp.queries]

private theorem bind_ret_queries_ai_eq {Γ : List (Ty pqAtomicSig)} {a b_ty : Ty pqAtomicSig}
    (x : Comp pqAtomicOps AtomicLift.aiAuthSigDdh.toIface Γ a) (e : Expr pqAtomicOps (a :: Γ) b_ty)
    (wq : pqAuthSigAndDdhIface.Tag → ℕ) :
    (Comp.bind (I := pqAuthSigAndDdhIface) x (.ret e)).queries wq samplerZeroQueryWeight =
      x.queries wq (fun _ => 0) :=
  Nat.add_zero _

private theorem a1g2SendKindInit_queries_eq (S : Setup) (b : QueryBudget)
    (wLeg : pqSigAndDdhIface.Tag → ℕ) (w : pqAuthSigAndDdhIface.Tag → ℕ)
    (hw : ∀ {Γ : List (Ty pqAtomicSig)} (g : pqSigAndDdhIface.Tag)
      (e : Expr pqAtomicOps Γ (embedTy (pqSigAndDdhIface.dom g))),
      (tlAuthSigDdh.mapQuery g e).queries w (fun _ => 0) ≤ wLeg g) :
    (a1g2SendKindInit S b).queries w samplerZeroQueryWeight = 0 := by
  have h0 := mapComp_queries_le tlAuthSigDdh wLeg
    _root_.SignalPqxdh.LegacyCosted.samplerZeroQueryWeight w hw (a1g2SendInitDsl S b.q_total)
  rw [a1g2SendInitDsl_queries_zero S b.q_total wLeg] at h0
  exact Nat.eq_zero_of_le_zero
    ((bind_ret_queries_ai_eq (mapComp tlAuthSigDdh (a1g2SendInitDsl S b.q_total)) _ _).le.trans h0)

theorem a1g2SendKindInit_sig_eq (S : Setup) (b : QueryBudget) :
    (a1g2SendKindInit S b).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight = 0 :=
  a1g2SendKindInit_queries_eq S b chalIfaceSigQueryWeight authChalIfaceSigQueryWeight tlAuthSigDdh_sigW

theorem a1g2SendKindInit_ddh_eq (S : Setup) (b : QueryBudget) :
    (a1g2SendKindInit S b).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight = 0 :=
  a1g2SendKindInit_queries_eq S b chalIfaceDdhQueryWeight authChalIfaceDdhQueryWeight tlAuthSigDdh_ddhW

theorem a1g2SendKindInit_prim_eq (S : Setup) (b : QueryBudget) :
    (a1g2SendKindInit S b).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight = 0 :=
  a1g2SendKindInit_queries_eq S b chalIfacePrimQueryWeight authChalIfacePrimQueryWeight tlAuthSigDdh_primW

private theorem queryFixOk_tlAuthSigDdh : QueryFixOk tlAuthSigDdh := by
  intro Γ g e he
  rcases g with t | (m | u) <;> (try cases t) <;> exact he

theorem a1g2SendKindProg_fix (S : Setup) (b : QueryBudget) :
    (a1g2SendKindProg S b).allOpsE pqFixOkE = true := by
  have hInit : (a1g2SendKindInit S b).allOpsE pqFixOkE = true := by
    refine allOpsE_bind_of (mapComp_allOpsE queryFixOk_tlAuthSigDdh _ ?_) rfl
    simp only [a1g2SendInitDsl, fgInitSend2Dsl, sampleRoleSend2C, sampleSpkPair2C,
      bernoulliRatioC, bindV]
    repeat' split
    all_goals rfl
  have hG := a1g2KindProg_fix S b
  simp only [CostedReduction.allOpsE, a1g2KindProg, a1g2SendKindProg, Bool.and_eq_true] at hG ⊢
  exact ⟨hInit, hG.2.1, hG.2.2⟩

/-! ## Six `Auth1KeyCostedReductionBounds` Obligations for `a1g2SendKindProg` -/

theorem a1g2SendKindProg_totalCost_le_stepCostBudget (S : Setup) (b : QueryBudget) :
    (a1g2SendKindProg S b).totalCost b.q_total ≤ stepCostBudget S b := by
  have hI := a1g2SendKindInit_cost_le_kindInit S b
  have hG := a1g2KindProg_totalCost_le_stepCostBudget S b
  dsimp only [CostedReduction.totalCost, a1g2SendKindProg, a1g2KindProg] at hG ⊢
  omega

theorem a1g2SendKindProg_totalSigQueries_le (S : Setup) (b : QueryBudget) :
    (a1g2SendKindProg S b).totalQueries authChalIfaceSigQueryWeight samplerZeroQueryWeight
      b.q_total ≤ 2 * b.q_total := by
  have hI := a1g2SendKindInit_sig_eq S b
  have hI0 := a1g2KindInit_sig_eq S b
  have hG := a1g2KindProg_totalSigQueries_le S b
  dsimp only [CostedReduction.totalQueries, a1g2SendKindProg, a1g2KindProg] at hG ⊢
  omega

theorem a1g2SendKindProg_totalDdhQueries_le (S : Setup) (b : QueryBudget) :
    (a1g2SendKindProg S b).totalQueries authChalIfaceDdhQueryWeight samplerZeroQueryWeight
      b.q_total ≤ 5 * b.q_total ^ 2 + b.q_total + S.N_dh + S.N_sess_tot := by
  have hI := a1g2SendKindInit_ddh_eq S b
  have hI0 := a1g2KindInit_ddh_eq S b
  have hG := a1g2KindProg_totalDdhQueries_le S b
  dsimp only [CostedReduction.totalQueries, a1g2SendKindProg, a1g2KindProg] at hG ⊢
  omega

theorem a1g2SendKindProg_totalPrimQueries_le (S : Setup) (b : QueryBudget) :
    (a1g2SendKindProg S b).totalQueries authChalIfacePrimQueryWeight samplerZeroQueryWeight
      b.q_total ≤ primQueryBudget S b := by
  have hI := a1g2SendKindInit_prim_eq S b
  have hI0 := a1g2KindInit_prim_eq S b
  have hG := a1g2KindProg_totalPrimQueries_le S b
  dsimp only [CostedReduction.totalQueries, a1g2SendKindProg, a1g2KindProg] at hG ⊢
  omega

theorem a1g2SendKindProg_size_le_budget (S : Setup) (b : QueryBudget) :
    (a1g2SendKindProg S b).size ≤ reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) := by
  have hI := a1g2SendKindInit_size_le_kindInit S b
  have hG := a1g2KindProg_size_le_budget S b
  dsimp only [CostedReduction.size, a1g2SendKindProg, a1g2KindProg] at hG ⊢
  omega

theorem a1g2SendKindProg_blockBounded (S : Setup) (b : QueryBudget) (ℓ : ℕ) :
    GRedBlockBounded S b ℓ (a1g2SendKindProg S b) :=
  gredBlockBounded_atomic_of_totalCost_le
    ((rfl : pqAuthSigAndDdhIface.smp = _root_.ReductionDsl.pqAtomicSamplers) ▸
      pqAtomicSamplers_sizeHonest)
    (one_le_pqAuthChalIface_qCost one_le_sigAndDdhOracle_qCost)
    one_le_pqAtomicSamplers_sCost S b ℓ (a1g2SendKindProg S b)
    (a1g2SendKindProg_totalCost_le_stepCostBudget S b)
    (a1g2SendKindProg_size_le_budget S b)
    (pqIoF_auth_sigAndDdh S)
    (pqAtomicSamplers_fixHonest S b)
    (a1g2SendKindProg_fix S b)

theorem a1g2SendKindProg_costBoundedByKind (S : Setup) (b : QueryBudget) :
    (a1g2SendKindProg S b).CostBoundedByKind authQueryKind (authKindCounts b)
      (stepCostBudgetSplit S b (b.q_ro + b.q_roRoot)) := by
  obtain ⟨hCost, hValid, hTot⟩ := a1g2KindProg_costBoundedByKind S b
  have hI := a1g2SendKindInit_cost_le_kindInit S b
  refine ⟨hCost, hValid, ?_⟩
  dsimp only [CostedReduction.totalCostByKind, a1g2SendKindProg, a1g2KindProg] at hTot ⊢
  omega

/-! ## Forgetful Simulation `a1g2SendKindProg_forgetSim` -/

private theorem mapComp_auth_eval {Γ : List (Ty pqSig)} {out : Ty pqSig}
    (c : Comp pqxdhOps pqSigAndDdhIface Γ out) (ρ : Env Γ) :
    ((mapComp tlAuthSigDdh c : Comp pqAtomicOps pqAuthSigAndDdhIface (embedCtx Γ) (embedTy out)).eval
      (embedEnv ρ) : OracleComp AuthSigDdhSpec (embedTy out).denote) =
      (embedVal out <$> c.eval ρ : OracleComp AuthSigDdhSpec (embedTy out).denote) :=
  mapComp_eval tlAuthSigDdh c (comp_queries_zero_of_zero (fun _ => rfl) c) ρ

private theorem fgSimShadowInv_empty (S : Setup) (b : QueryBudget)
    {Γ : List (Ty pqSig)} (secbE : Expr pqxdhOps Γ .bool) (env : Env Γ)
    {Γ' : List (Ty pqAtomicSig)} (ρ : Env Γ') :
    FgSimShadowInv S b 0 (embedVal fgSimTy ((emptySimE secbE).eval env))
      ((emptyFgAuthShadowAuxE (Γ := Γ')).eval ρ) where
  counter_inv := AuthCounterInv.zero b
  base_online := by
    change AuthBaseAtomOnlineBounded 0 (embedVal authStateTy ((emptyAuthStE secbE).eval env))
    rw [AuthBaseAtomOnlineBounded.iff_embedVal]
    exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
      Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  pows_len := Nat.zero_le _; resp_len := Nat.zero_le _; log_len := Nat.zero_le _
  fg_shadow := ⟨[], ShadowRelB192.empty (drKeyT (ℓ := 0) (Pt := Empty)) (0 + 0)
    (AuthKindFuels.ofBudget S b).K_cap (fun (e : (embedTy fgPatchEntryTy).denote) => e.2.2.2.2.2)
    (.pair dfltDrKeyE (.nat 0)) ρ, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, fun _ h => nomatch h⟩
  root_shadow := ⟨[], ShadowRelPair32.empty (.prod (PB 32) (PB 32)) (0 + 0)
    (AuthKindFuels.ofBudget S b).K_cap (fun (e : (embedTy rootEntryTy).denote) => e.2.2)
    (.pair dfltPbytesPair32E (.nat 0)) ρ, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, fun _ h => nomatch h⟩
  raw_rel := RoCacheRelB192.empty (drKeyT (ℓ := 0) (Pt := Empty)) b.q_total
    (AuthKindFuels.ofBudget S b).K_cap dfltDrKeyE ρ
  raw_len := Nat.zero_le _

theorem a1g2SendKindProg_init_sim (S : Setup) (b : QueryBudget)
    (uv : (Ty.prod (PB 32) (PB 32)).denote) :
    Prod.map id forgetGdh <$> (a1g2SendKindProg S b).init.eval (.cons uv .nil) =
      (gdhSendOldAtomicProg S b).init.eval (.cons uv .nil) ∧
    ∀ p ∈ support ((a1g2SendKindProg S b).init.eval (.cons uv .nil)), GdhAuthInv S b 0 p.2 := by
  refine ⟨by simp [a1g2SendKindProg, a1g2SendKindInit, gdhSendOldAtomicProg, liftAuth1Stage,
    fgAuth1KeyGapDhSendProg, forgetGdh, Comp.eval, Expr.eval, Expr.v0, Env.get], ?_⟩
  intro p hp
  have hEnv : (Env.cons uv .nil : Env (embedCtx [.prod (B 32) (B 32)])) =
      embedEnv (.cons (projVal (.prod (B 32) (B 32)) uv) .nil) := by simp [embedEnv, embedVal_projVal]
  have hMap : ((mapComp tlAuthSigDdh (a1g2SendInitDsl S b.q_total) :
        Comp pqAtomicOps pqAuthSigAndDdhIface [.prod (PB 32) (PB 32)] _).eval (.cons uv .nil)) =
      (embedVal (.prod .unit a1g2StTy) <$> (a1g2SendInitDsl S b.q_total).eval
        (.cons (projVal (.prod (B 32) (B 32)) uv) .nil) : OracleComp AuthSigDdhSpec _) := by
    rw [hEnv, mapComp_auth_eval]
  rw [show (a1g2SendKindProg S b).init = a1g2SendKindInit S b from rfl] at hp
  simp only [a1g2SendKindInit, Comp.eval, mem_support_bind_iff, mem_support_pure_iff] at hp
  rcases hp with ⟨r₀, hr₀, rfl⟩
  have hr₀' : r₀ ∈ support (embedVal (.prod .unit a1g2StTy) <$>
      (a1g2SendInitDsl S b.q_total).eval (.cons (projVal (.prod (B 32) (B 32)) uv) .nil)) :=
    hMap ▸ hr₀
  simp only [map_eq_bind_pure_comp, Function.comp_apply, a1g2SendInitDsl, bindV, Comp.eval,
    liftGdhComp_eval, mem_support_bind_iff, mem_support_pure_iff] at hr₀'
  rcases hr₀' with ⟨_, ⟨r₁, hr₁, rfl⟩, rfl⟩
  simp only [fgInitSend2Dsl, bindV, Comp.eval, liftGdhToSign_bind, liftGdhToSign_pure,
    mem_support_bind_iff, mem_support_pure_iff] at hr₁
  rcases hr₁ with ⟨role, _, spk?, _, secb, _, rfl⟩
  exact fgSimShadowInv_empty S b (Expr.var .zero)
    (.cons secb (.cons spk? (.cons role (.cons (projVal (.prod (B 32) (B 32)) uv) .nil)))) _

/-- Forgetful simulation between `a1g2SendKindProg` and `gdhSendOldAtomicProg`. -/
theorem a1g2SendKindProg_forgetSim (S : Setup) (b : QueryBudget)
    (uv : (Ty.prod (PB 32) (PB 32)).denote) :
    ForgetSim (a1g2SendKindProg S b) (gdhSendOldAtomicProg S b) forgetGdh
      (authSimPred S) (authSimBounds b) uv (GdhAuthInv S b) where
  hInit   := a1g2SendKindProg_init_sim S b uv
  hHandle := (a1g2KindProg_forgetSim S b uv).hHandle
  hFinish := (a1g2KindProg_forgetSim S b uv).hFinish

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSend
