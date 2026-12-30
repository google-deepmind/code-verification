/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LegacySpec.Pqxdh.Security.Auth.Headline -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Pqxdh.Security.CostedBudgets -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.AtomicLift -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK -- proof-setup: allow-public-import
-- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKCost
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.PqAstSpecs
import Computational.Proofs.ReductionDsl.Size
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableCost
meta import Computational.Proofs.WordRAM.Compile.Auto.AstTactic

/-!
# Kind-1 Random-Oracle Arm Cost, Query, and Size Bounds

Provides the shared `tlAuthSigDdh` / `liftGdhComp` exact `AstCostSpec` cost, size, and query-weight
bridges and `a1g` / `a1s` arm-wrapper bounds reused across `AuthGapDhK*Cost*`, and proves per-arm
syntactic `.cost`, `.queries`, and `.size` upper bounds for the `.roQuery` and `.roRootQuery` arms
of `a1g2KindProg` and `a1s2KindProg`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo

open _root_.SignalPqxdh.LegacyCosted (
  B PSamp ChallengerOracle pqSig pqxdhOps pqPrimIface pqChalIface pqGapDhIface pqSigAndDdhIface
  chalIfaceSigQueryWeight)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open _root_.SignalPqxdh.Security (
  authChalIfaceDdhQueryWeight authChalIfaceSigQueryWeight
  authChalIfacePrimQueryWeight samplerZeroQueryWeight)
open _root_.SignalPqxdh.Security.ReductionDsl (fgPosTy)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (liftBase)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (
  fgSimTy patchKeyTy mkSecretPosC)
open _root_.ReductionDsl (
  Ty Expr Comp Iface pqAtomicSig pqAtomicOps PB bits bits_mul bits_le_succ)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  embedTy embedCtx mapExpr mapComp mapSamp mapSampH
  aiAuthSigDdh tlAuthSigDdh
  exprRename_cost exprRename_size compRename_cost compRename_queries compRename_size
  mapExpr_size exprLitSize pqOpLitSize mapSampH_size_le mapSampH_queries_zero
  mapComp_queries_le tlAuthSigDdh_sigW samplerZeroQueryWeight_eq)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (
  avlHeightCap avlTy avlPathItemTy avlSearchB192C avlSearchPair32C avlInsertAtPathC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableCost (
  avlSearchB192C_cost_le avlSearchPair32C_cost_le avlInsertAtPathC_cost_le
  avlSearchB192C_queries avlSearchPair32C_queries avlInsertAtPathC_queries
  avlSearchB192C_size_le avlSearchPair32C_size_le avlInsertAtPathC_size_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels liftExpr1 liftExpr2 authQueryAtomicTy aNoneAtomicE)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (
  seqFgEntryTy seqRootEntryTy fgAuthShadowAuxTy a1g2ShadowStTy a1s2ShadowStTy fgCoreOutTy
  liftCs0 liftCs1 liftGdh0 liftGdh1
  roParsedPrePosC fgSessScanC rootSessScanC
  fgCoreArm_roQuery fgCoreArm_roRootQuery
  a1gWrapCoreArm a1gArm_roQuery a1gArm_roRootQuery
  a1sCaseAPa2AtomicE a1sSimAtomicE a1sSigBAtomicE a1sDelegateCoreArm a1sWrapNonSendArm
  a1sArm_roQuery a1sArm_roRootQuery
  a1gHaltGuard2E_cost_le a1gHaltGuard2E_size_le
  a1sIsFrozenE_cost_le a1sIsFrozenE_size_le
  a1sCaseAPa2AtomicE_cost_le a1sCaseAPa2AtomicE_size_le
  a1sPutSimSigBE_cost_le a1sPutSimSigBE_size_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKCost (
  pqSampAtomicCost atomicLiftCostSpec gdhAtomicSpec primAtomicSpec
  mapExpr_cost_eq_astW)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.PqAstSpecs (
  dslSizeSpec dslCostSpec expr_size_eq_astM comp_size_eq_astM
  expr_cost_eq_astW comp_cost_eq_astW expr_sqWeight_zero comp_queries_eq_astW)
open Computational.Proofs.WordRAM.Compile.Auto.AstMetric (
  AstCostSpec astExprM astCompM astExprW astCompW sqWeightSpec)

set_option allowUnsafeReducibility true in
attribute [local implicit_reducible]
  _root_.SignalPqxdh.LegacyCosted.sigAndDdhOracle
  _root_.SignalPqxdh.LegacyCosted.gapDhDdhOracle
  _root_.SignalPqxdh.LegacyCosted.pqChalIface
  _root_.SignalPqxdh.LegacyCosted.pqPrimIface
  _root_.SignalPqxdh.LegacyCosted.pqGapDhIface
  _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
  _root_.SignalPqxdh.LegacyCosted.pqSamplers
  _root_.SignalPqxdh.Costed.pqAuthSigAndDdhIface
  _root_.SignalPqxdh.Costed.pqAuthChalIface
  _root_.SignalPqxdh.Costed.sigAndDdhOracle

/-! ## §1. Shared `tlAuthSigDdh` / `liftGdhComp` `AstMetric` Bridges & Arm Wrappers -/

/-- Canonical atomic-lift cost `AstCostSpec` for `pqSigAndDdhIface` (reused across `AuthGapDhK*Cost*`). -/
abbrev sigDdhAtomicSpec : AstCostSpec pqSig pqxdhOps pqSigAndDdhIface :=
  atomicLiftCostSpec pqSigAndDdhIface pqSampAtomicCost

/-- Exact atomic-lift syntax-tree size `AstCostSpec` for `mapExpr` / `mapComp tlAuthSigDdh`. -/
@[expose] def atomicLiftSizeSpec {ι : Type} {T : OracleSpec ι} (I : Iface pqSig T) :
    AstCostSpec pqSig pqxdhOps I :=
  { dslSizeSpec (O := pqxdhOps) I with
    cOp := fun o => pqOpLitSize o + 1
    cSample := fun _ => 19 }

/-- Pulls a `pqAuthSigAndDdhIface` query weight back along `tlAuthSigDdh.mapQuery`. -/
@[expose] def pullSigDdhW (w : pqAuthSigAndDdhIface.Tag → ℕ) (g : pqSigAndDdhIface.Tag) : ℕ :=
  (tlAuthSigDdh.mapQuery g
    (Expr.var (Γ := [embedTy (pqSigAndDdhIface.dom g)]) .zero)).queries w (fun _ => 0)

/-- Pulls a `pqAuthSigAndDdhIface` query weight back along `tlAuthSigDdh ∘ liftGdhComp`. -/
@[expose] def pullGdhW (w : pqAuthSigAndDdhIface.Tag → ℕ) : pqGapDhIface.Tag → ℕ
  | .inl t => pullSigDdhW w (.inl t)
  | .inr () => pullSigDdhW w (.inr (.inr ()))

private theorem mapSamp_aiAuthSigDdh_cost {Γ : List (Ty pqAtomicSig)} (s : PSamp) :
    (mapSamp aiAuthSigDdh (Γ := Γ) s).cost = pqSampAtomicCost s := by
  cases s
  all_goals rfl

private theorem tlAuthSigDdh_mapQuery_size {Γ : List (Ty pqAtomicSig)}
    (g : pqSigAndDdhIface.Tag) (e : Expr pqAtomicOps Γ (embedTy (pqSigAndDdhIface.dom g))) :
    (tlAuthSigDdh.mapQuery g e).size = e.size + 1 := by
  rcases g with t | (m | ⟨⟩)
  · cases t
    all_goals rfl
  · rfl
  · rfl

private theorem tlAuthSigDdh_mapQuery_queries {Γ : List (Ty pqAtomicSig)}
    (w : pqAuthSigAndDdhIface.Tag → ℕ) (g : pqSigAndDdhIface.Tag)
    (e : Expr pqAtomicOps Γ (embedTy (pqSigAndDdhIface.dom g))) :
    (tlAuthSigDdh.mapQuery g e).queries w (fun _ => 0) = pullSigDdhW w g := by
  rcases g with t | (m | ⟨⟩)
  · cases t
    all_goals rfl
  · rfl
  · rfl

/-- Tight atomic step-cost upper bound `(mapComp tlAuthSigDdh c).cost ≤ astCompW sigDdhAtomicSpec c`. -/
theorem mapComp_tlAuthSigDdh_cost_le_astW {Γ : List (Ty pqSig)} {τ : Ty pqSig}
    (c : Comp pqxdhOps pqSigAndDdhIface Γ τ) :
    (mapComp tlAuthSigDdh c).cost ≤ astCompW sigDdhAtomicSpec c := by
  have he : ∀ {Δ u} (e : Expr pqxdhOps Δ u), (mapExpr e).cost = astExprW sigDdhAtomicSpec e :=
    fun e => mapExpr_cost_eq_astW pqSigAndDdhIface pqSampAtomicCost e
  induction c with
  | sample s e =>
    change (mapSamp aiAuthSigDdh s).cost ≤ pqSampAtomicCost s + astExprW sigDdhAtomicSpec e
    rw [mapSamp_aiAuthSigDdh_cost]
    exact Nat.le_add_right _ _
  | query g e =>
    have hq := tlAuthSigDdh.cost_le g (mapExpr e)
    rw [he e] at hq
    change (tlAuthSigDdh.mapQuery g (mapExpr e)).cost ≤
      pqSigAndDdhIface.qCost g + astExprW sigDdhAtomicSpec e
    omega
  | iter n e _ ih | findM n e _ ih | anyM n e _ ih | mapM n e _ ih =>
    change (mapExpr e).cost + n * (_ + 1) + 1 ≤ (n + 1) + astExprW sigDdhAtomicSpec e + n * _
    rw [he, Nat.mul_add, Nat.mul_one]
    have hmul := Nat.mul_le_mul_left n ih
    omega
  | consumeFirstM n l _ mk ih =>
    change (mapExpr l).cost + n * (_ + (mapExpr mk).cost + 1) + 1 ≤
      (n + 1) + astExprW sigDdhAtomicSpec l + n * (_ + astExprW sigDdhAtomicSpec mk)
    rw [he l, he mk, Nat.mul_add, Nat.mul_one]
    have hmul := Nat.mul_le_mul_left n (Nat.add_le_add_right ih (astExprW sigDdhAtomicSpec mk))
    omega
  | foldM n l z _ ih =>
    change (mapExpr l).cost + (mapExpr z).cost + n * (_ + 1) + 1 ≤
      (n + 1) + astExprW sigDdhAtomicSpec l + astExprW sigDdhAtomicSpec z + n * _
    rw [he l, he z, Nat.mul_add, Nat.mul_one]
    have hmul := Nat.mul_le_mul_left n ih
    omega
  | bind _ _ ih1 ih2 =>
    change _ + _ + 1 ≤ 1 + _ + _
    omega
  | _ =>
    simp only [mapComp, Comp.cost, astCompW, he]
    dsimp only [sigDdhAtomicSpec, atomicLiftCostSpec, dslCostSpec] at *
    omega

private theorem liftChal_eq_liftBase {C : ChallengerOracle} {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    Comp.liftChal (C := C) c = liftBase (C := C) c := by
  induction c
  all_goals simp only [Comp.liftChal, liftBase, *]

/-- `liftGdhComp` preserves `astCompW` from `sigDdhAtomicSpec` to `gdhAtomicSpec`. -/
theorem astW_sigDdhAtomic_liftGdhComp {Γ : List (Ty pqSig)} {τ : Ty pqSig}
    (c : Comp pqxdhOps pqGapDhIface Γ τ) :
    astCompW sigDdhAtomicSpec (liftGdhComp c) = astCompW gdhAtomicSpec c := by
  have he : ∀ {Δ u} (e : Expr pqxdhOps Δ u),
      astExprW sigDdhAtomicSpec e = astExprW gdhAtomicSpec e := fun e =>
    (mapExpr_cost_eq_astW pqSigAndDdhIface pqSampAtomicCost e).symm.trans
      (mapExpr_cost_eq_astW pqGapDhIface pqSampAtomicCost e)
  induction c with
  | query g _ =>
    rcases g with _ | u
    · simp only [liftGdhComp, astCompW, *]
      rfl
    · cases u
      simp only [liftGdhComp, astCompW, *]
      rfl
  | _ =>
    simp only [liftGdhComp, astCompW, *]
    rfl

/-- Polymorphic `liftBase` transport for `atomicLiftCostSpec` across any challenger oracle `C`. -/
theorem astW_atomicLift_liftBase_gen {C : ChallengerOracle} {Γ : List (Ty pqSig)} {τ : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ τ) :
    astCompW (atomicLiftCostSpec (pqChalIface C) pqSampAtomicCost) (liftBase (C := C) c) =
      astCompW primAtomicSpec c := by
  have he : ∀ {Δ u} (e : Expr pqxdhOps Δ u),
      astExprW (atomicLiftCostSpec (pqChalIface C) pqSampAtomicCost) e =
        astExprW primAtomicSpec e := fun e =>
    (mapExpr_cost_eq_astW (pqChalIface C) pqSampAtomicCost e).symm.trans
      (mapExpr_cost_eq_astW pqPrimIface pqSampAtomicCost e)
  induction c
  all_goals
    simp only [liftBase, astCompW, *]
    rfl

/-- Polymorphic `Comp.liftChal` transport for `atomicLiftCostSpec` across any challenger oracle `C`. -/
theorem astW_atomicLift_liftChal_gen {C : ChallengerOracle} {Γ : List (Ty pqSig)} {τ : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ τ) :
    astCompW (atomicLiftCostSpec (pqChalIface C) pqSampAtomicCost) (Comp.liftChal (C := C) c) =
      astCompW primAtomicSpec c :=
  liftChal_eq_liftBase c ▸ astW_atomicLift_liftBase_gen c

/-- Tight atomic step-cost upper bound for `mapComp tlAuthSigDdh (liftGdhComp c)`. -/
theorem mapComp_liftGdhComp_cost_le_astW {Γ : List (Ty pqSig)} {τ : Ty pqSig}
    (c : Comp pqxdhOps pqGapDhIface Γ τ) :
    (mapComp tlAuthSigDdh (liftGdhComp c)).cost ≤ astCompW gdhAtomicSpec c := by
  rw [← astW_sigDdhAtomic_liftGdhComp]
  exact mapComp_tlAuthSigDdh_cost_le_astW (liftGdhComp c)

private theorem mapExpr_size_eq_astM {ι : Type} {T : OracleSpec ι} (I : Iface pqSig T)
    {Γ : List (Ty pqSig)} {τ : Ty pqSig} (e : Expr pqxdhOps Γ τ) :
    (mapExpr e).size = astExprM (atomicLiftSizeSpec I) e := by
  rw [mapExpr_size]
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a ih =>
    have ho : pqxdhOps.opSize o = 0 := by
      rcases o with o | o
      · rfl
      · rfl
    change a.size + pqxdhOps.opSize o + 1 + (exprLitSize a + pqOpLitSize o) =
      (pqOpLitSize o + 1) + astExprM (atomicLiftSizeSpec I) a
    omega
  | _ =>
    simp only [Expr.size, exprLitSize, astExprM, *]
    dsimp only [atomicLiftSizeSpec, dslSizeSpec] at *
    omega

/-- Tight atomic syntax-tree size upper bound `(mapComp tlAuthSigDdh c).size ≤ astCompM (atomicLiftSizeSpec ...) c`. -/
private theorem mapComp_tlAuthSigDdh_size_le_astM {Γ : List (Ty pqSig)} {τ : Ty pqSig}
    (c : Comp pqxdhOps pqSigAndDdhIface Γ τ) :
    (mapComp tlAuthSigDdh c).size ≤ astCompM (atomicLiftSizeSpec pqSigAndDdhIface) c := by
  have he : ∀ {Δ u} (e : Expr pqxdhOps Δ u),
      (mapExpr e).size = astExprM (atomicLiftSizeSpec pqSigAndDdhIface) e :=
    fun e => mapExpr_size_eq_astM pqSigAndDdhIface e
  induction c with
  | @sample Γ' s e =>
    have hs := mapSampH_size_le (Γ := embedCtx Γ') aiAuthSigDdh tlAuthSigDdh.hsmp s
    change (mapSampH aiAuthSigDdh tlAuthSigDdh.hsmp s).size ≤
      19 + astExprM (atomicLiftSizeSpec pqSigAndDdhIface) e
    omega
  | query g e =>
    have hq := tlAuthSigDdh_mapQuery_size g (mapExpr e)
    change (tlAuthSigDdh.mapQuery g (mapExpr e)).size ≤
      1 + astExprM (atomicLiftSizeSpec pqSigAndDdhIface) e
    rw [hq, he]
    omega
  | bind _ _ ih1 ih2 =>
    change _ + _ + 1 ≤ 1 + _ + _
    omega
  | _ =>
    simp only [mapComp, Comp.size, astCompM, he]
    dsimp only [atomicLiftSizeSpec, dslSizeSpec] at *
    omega

/-- `liftGdhComp` preserves `astCompM (atomicLiftSizeSpec ...)`. -/
theorem astM_atomicSize_liftGdhComp {Γ : List (Ty pqSig)} {τ : Ty pqSig}
    (c : Comp pqxdhOps pqGapDhIface Γ τ) :
    astCompM (atomicLiftSizeSpec pqSigAndDdhIface) (liftGdhComp c) =
      astCompM (atomicLiftSizeSpec pqGapDhIface) c := by
  have he : ∀ {Δ u} (e : Expr pqxdhOps Δ u),
      astExprM (atomicLiftSizeSpec pqSigAndDdhIface) e =
        astExprM (atomicLiftSizeSpec pqGapDhIface) e := fun e =>
    (mapExpr_size_eq_astM pqSigAndDdhIface e).symm.trans (mapExpr_size_eq_astM pqGapDhIface e)
  induction c with
  | query g _ =>
    rcases g with _ | u
    · simp only [liftGdhComp, astCompM, *]
      rfl
    · cases u
      simp only [liftGdhComp, astCompM, *]
      rfl
  | _ =>
    simp only [liftGdhComp, astCompM, *]
    rfl

/-- `liftBase` preserves `astCompM (atomicLiftSizeSpec ...)`. -/
theorem astM_atomicSize_liftBase {C : ChallengerOracle} {Γ : List (Ty pqSig)} {τ : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ τ) :
    astCompM (atomicLiftSizeSpec (pqChalIface C)) (liftBase (C := C) c) =
      astCompM (atomicLiftSizeSpec pqPrimIface) c := by
  have he : ∀ {Δ u} (e : Expr pqxdhOps Δ u),
      astExprM (atomicLiftSizeSpec (pqChalIface C)) e =
        astExprM (atomicLiftSizeSpec pqPrimIface) e := fun e =>
    (mapExpr_size_eq_astM (pqChalIface C) e).symm.trans (mapExpr_size_eq_astM pqPrimIface e)
  induction c
  all_goals
    simp only [liftBase, astCompM, *]
    rfl

/-- `Comp.liftChal` preserves `astCompM (atomicLiftSizeSpec ...)`. -/
theorem astM_atomicSize_liftChal {C : ChallengerOracle} {Γ : List (Ty pqSig)} {τ : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ τ) :
    astCompM (atomicLiftSizeSpec (pqChalIface C)) (Comp.liftChal (C := C) c) =
      astCompM (atomicLiftSizeSpec pqPrimIface) c :=
  liftChal_eq_liftBase c ▸ astM_atomicSize_liftBase c

/-- Tight atomic syntax-tree size upper bound for `mapComp tlAuthSigDdh (liftGdhComp c)`. -/
theorem mapComp_liftGdhComp_size_le_astM {Γ : List (Ty pqSig)} {τ : Ty pqSig}
    (c : Comp pqxdhOps pqGapDhIface Γ τ) :
    (mapComp tlAuthSigDdh (liftGdhComp c)).size ≤ astCompM (atomicLiftSizeSpec pqGapDhIface) c := by
  rw [← astM_atomicSize_liftGdhComp]
  exact mapComp_tlAuthSigDdh_size_le_astM (liftGdhComp c)

/-- Polymorphic `liftBase` query-weight transport under `sqWeightSpec`. -/
theorem astW_q_liftBase {C : ChallengerOracle}
    (w : (pqChalIface C).Tag → ℕ) (ws : PSamp → ℕ) {Γ : List (Ty pqSig)} {τ : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ τ) :
    astCompW (sqWeightSpec (pqChalIface C) ws w) (liftBase (C := C) c) =
      astCompW (sqWeightSpec pqPrimIface ws (fun g => w (.inl g))) c := by
  induction c
  all_goals
    simp only [liftBase, astCompW, expr_sqWeight_zero, *]
    rfl

/-- Polymorphic `Comp.liftChal` query-weight transport under `sqWeightSpec`. -/
theorem astW_q_liftChal {C : ChallengerOracle}
    (w : (pqChalIface C).Tag → ℕ) (ws : PSamp → ℕ) {Γ : List (Ty pqSig)} {τ : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ τ) :
    astCompW (sqWeightSpec (pqChalIface C) ws w) (Comp.liftChal (C := C) c) =
      astCompW (sqWeightSpec pqPrimIface ws (fun g => w (.inl g))) c :=
  liftChal_eq_liftBase c ▸ astW_q_liftBase w ws c

/-- Polymorphic `liftGdhComp` query-weight transport under `sqWeightSpec`. -/
theorem astW_q_liftGdhComp (w : pqSigAndDdhIface.Tag → ℕ) (ws : PSamp → ℕ)
    {Γ : List (Ty pqSig)} {τ : Ty pqSig} (c : Comp pqxdhOps pqGapDhIface Γ τ) :
    astCompW (sqWeightSpec pqSigAndDdhIface ws w) (liftGdhComp c) =
      astCompW (sqWeightSpec pqGapDhIface ws
        (fun g => match g with | .inl t => w (.inl t) | .inr () => w (.inr (.inr ())))) c := by
  induction c with
  | query g _ =>
    rcases g with _ | u
    · simp only [liftGdhComp, astCompW, expr_sqWeight_zero]
      rfl
    · cases u
      simp only [liftGdhComp, astCompW, expr_sqWeight_zero]
      rfl
  | _ =>
    simp only [liftGdhComp, astCompW, expr_sqWeight_zero, *]
    rfl

/-- Exact query-weight identity for `mapComp tlAuthSigDdh` under any weight `w`. -/
private theorem mapComp_tlAuthSigDdh_queries_eq_astW (w : pqAuthSigAndDdhIface.Tag → ℕ)
    {Γ : List (Ty pqSig)} {τ : Ty pqSig} (c : Comp pqxdhOps pqSigAndDdhIface Γ τ) :
    (mapComp tlAuthSigDdh c).queries w (fun _ => 0) =
      astCompW (sqWeightSpec pqSigAndDdhIface (fun _ => 0) (pullSigDdhW w)) c := by
  induction c with
  | ret e =>
    simp only [mapComp, Comp.queries, astCompW, expr_sqWeight_zero]
    rfl
  | @sample Γ' s e =>
    have hs := mapSampH_queries_zero (Γ := embedCtx Γ') aiAuthSigDdh tlAuthSigDdh.hsmp w s
    change (mapSampH aiAuthSigDdh tlAuthSigDdh.hsmp (Γ := embedCtx Γ') s).queries w (fun _ => 0) =
      0 + astExprW (sqWeightSpec pqSigAndDdhIface (fun _ => 0) (pullSigDdhW w)) e
    rw [expr_sqWeight_zero]
    exact hs
  | query g e =>
    change (tlAuthSigDdh.mapQuery g (mapExpr e)).queries w (fun _ => 0) =
      pullSigDdhW w g + astExprW (sqWeightSpec pqSigAndDdhIface (fun _ => 0) (pullSigDdhW w)) e
    rw [tlAuthSigDdh_mapQuery_queries, expr_sqWeight_zero, Nat.add_zero]
  | _ =>
    simp only [mapComp, Comp.queries, astCompW, expr_sqWeight_zero, *]
    dsimp only [sqWeightSpec]
    simp only [Nat.zero_add, Nat.add_zero]

/-- Exact query-weight identity for `mapComp tlAuthSigDdh (liftGdhComp c)` under any weight `w`. -/
theorem mapComp_liftGdhComp_queries_eq_astW (w : pqAuthSigAndDdhIface.Tag → ℕ)
    {Γ : List (Ty pqSig)} {τ : Ty pqSig} (c : Comp pqxdhOps pqGapDhIface Γ τ) :
    (mapComp tlAuthSigDdh (liftGdhComp c)).queries w (fun _ => 0) =
      astCompW (sqWeightSpec pqGapDhIface (fun _ => 0) (pullGdhW w)) c := by
  rw [mapComp_tlAuthSigDdh_queries_eq_astW, astW_q_liftGdhComp]
  have hw : (fun g : pqGapDhIface.Tag => match g with
      | .inl t => pullSigDdhW w (.inl t)
      | .inr () => pullSigDdhW w (.inr (.inr ()))) = pullGdhW w := by
    funext g
    rcases g with _ | u
    · rfl
    · cases u
      rfl
  exact congrArg (fun f => astCompW (sqWeightSpec pqGapDhIface (fun _ => 0) f) c) hw

/-- `liftGdhComp` makes `0` signature oracle queries after atomic lifting via `tlAuthSigDdh`. -/
theorem liftGdhComp_atomic_sig_zero {Γ : List (Ty pqSig)} {τ : Ty pqSig}
    (c : Comp pqxdhOps pqGapDhIface Γ τ) :
    (mapComp tlAuthSigDdh (liftGdhComp c)).queries authChalIfaceSigQueryWeight (fun _ => 0) = 0 := by
  have h2 : (liftGdhComp c).queries chalIfaceSigQueryWeight (fun _ => 0) = 0 := by
    induction c with
    | query g _ =>
      rcases g with _ | u
      · rfl
      · cases u
        rfl
    | _ => simp [liftGdhComp, Comp.queries, *]
  have h1 := mapComp_queries_le tlAuthSigDdh chalIfaceSigQueryWeight (fun _ => 0)
    authChalIfaceSigQueryWeight tlAuthSigDdh_sigW (liftGdhComp c)
  omega

/-- Bundled atomic cost, query, and size bounds for a `pqGapDhIface` leg lifted via `tlAuthSigDdh ∘ liftGdhComp`. -/
@[expose] def GdhLegBnd {Δ : List (Ty pqSig)} {out : Ty pqSig}
    (c : Comp pqxdhOps pqGapDhIface Δ out) (Bc Bd Bp Bsz : ℕ) : Prop :=
  (mapComp tlAuthSigDdh (liftGdhComp c)).cost ≤ Bc ∧
  (mapComp tlAuthSigDdh (liftGdhComp c)).queries authChalIfaceDdhQueryWeight (fun _ => 0) ≤ Bd ∧
  (mapComp tlAuthSigDdh (liftGdhComp c)).queries authChalIfaceSigQueryWeight (fun _ => 0) = 0 ∧
  (mapComp tlAuthSigDdh (liftGdhComp c)).queries authChalIfacePrimQueryWeight (fun _ => 0) ≤ Bp ∧
  (mapComp tlAuthSigDdh (liftGdhComp c)).size ≤ Bsz

/-- Bundled atomic cost, query, and size bounds for a `pqSigAndDdhIface` leg lifted via `tlAuthSigDdh`. -/
@[expose] def SigDdhLegBnd {Δ : List (Ty pqSig)} {out : Ty pqSig}
    (c : Comp pqxdhOps pqSigAndDdhIface Δ out) (Bc Bd Bs Bp Bsz : ℕ) : Prop :=
  (mapComp tlAuthSigDdh c).cost ≤ Bc ∧
  (mapComp tlAuthSigDdh c).queries authChalIfaceDdhQueryWeight (fun _ => 0) ≤ Bd ∧
  (mapComp tlAuthSigDdh c).queries authChalIfaceSigQueryWeight (fun _ => 0) ≤ Bs ∧
  (mapComp tlAuthSigDdh c).queries authChalIfacePrimQueryWeight (fun _ => 0) ≤ Bp ∧
  (mapComp tlAuthSigDdh c).size ≤ Bsz

/-- Proves `GdhLegBnd c Bc Bd Bp Bsz` from the four `astCompW`/`astCompM` bounds (for `auto_ast`). -/
theorem liftGdh_bounds_of {Δ : List (Ty pqSig)} {out : Ty pqSig}
    (c : Comp pqxdhOps pqGapDhIface Δ out) {Bc Bd Bp Bsz : ℕ}
    (hc : astCompW gdhAtomicSpec c ≤ Bc)
    (hd : astCompW (sqWeightSpec pqGapDhIface (fun _ => 0)
      (pullGdhW authChalIfaceDdhQueryWeight)) c ≤ Bd)
    (hp : astCompW (sqWeightSpec pqGapDhIface (fun _ => 0)
      (pullGdhW authChalIfacePrimQueryWeight)) c ≤ Bp)
    (hsz : astCompM (atomicLiftSizeSpec pqGapDhIface) c ≤ Bsz) :
    GdhLegBnd c Bc Bd Bp Bsz :=
  ⟨(mapComp_liftGdhComp_cost_le_astW c).trans hc,
   (mapComp_liftGdhComp_queries_eq_astW _ c).le.trans hd,
   liftGdhComp_atomic_sig_zero c,
   (mapComp_liftGdhComp_queries_eq_astW _ c).le.trans hp,
   (mapComp_liftGdhComp_size_le_astM c).trans hsz⟩

/-- Proves `SigDdhLegBnd c Bc Bd Bs Bp Bsz` from the five `astCompW`/`astCompM` bounds (for `auto_ast`). -/
theorem sigDdh_bounds_of {Δ : List (Ty pqSig)} {out : Ty pqSig}
    (c : Comp pqxdhOps pqSigAndDdhIface Δ out) {Bc Bd Bs Bp Bsz : ℕ}
    (hc : astCompW sigDdhAtomicSpec c ≤ Bc)
    (hd : astCompW (sqWeightSpec pqSigAndDdhIface (fun _ => 0)
      (pullSigDdhW authChalIfaceDdhQueryWeight)) c ≤ Bd)
    (hs : astCompW (sqWeightSpec pqSigAndDdhIface (fun _ => 0)
      (pullSigDdhW authChalIfaceSigQueryWeight)) c ≤ Bs)
    (hp : astCompW (sqWeightSpec pqSigAndDdhIface (fun _ => 0)
      (pullSigDdhW authChalIfacePrimQueryWeight)) c ≤ Bp)
    (hsz : astCompM (atomicLiftSizeSpec pqSigAndDdhIface) c ≤ Bsz) :
    SigDdhLegBnd c Bc Bd Bs Bp Bsz :=
  ⟨(mapComp_tlAuthSigDdh_cost_le_astW c).trans hc,
   (mapComp_tlAuthSigDdh_queries_eq_astW _ c).le.trans hd,
   (mapComp_tlAuthSigDdh_queries_eq_astW _ c).le.trans hs,
   (mapComp_tlAuthSigDdh_queries_eq_astW _ c).le.trans hp,
   (mapComp_tlAuthSigDdh_size_le_astM c).trans hsz⟩

section LiftAndAvlBridges

variable {a b c out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}

/-- Exact cost equation for `liftCs1`. -/
theorem liftCs1_cost (p : Comp pqxdhOps pqSigAndDdhIface [a] out)
    (argE : Expr pqAtomicOps Γ (embedTy a)) :
    (liftCs1 p argE).cost = 2 + argE.cost + (mapComp tlAuthSigDdh p).cost := by
  simp only [liftCs1, Comp.cost, compRename_cost]
  omega

/-- Exact query-count equation for `liftCs1`. -/
theorem liftCs1_queries (p : Comp pqxdhOps pqSigAndDdhIface [a] out)
    (argE : Expr pqAtomicOps Γ (embedTy a)) (w : pqAuthSigAndDdhIface.Tag → ℕ) :
    (liftCs1 p argE).queries w samplerZeroQueryWeight =
      (mapComp tlAuthSigDdh p).queries w (fun _ => 0) := by
  simp only [liftCs1, Comp.queries, samplerZeroQueryWeight_eq, compRename_queries]
  omega

/-- Exact size equation for `liftCs1`. -/
theorem liftCs1_size (p : Comp pqxdhOps pqSigAndDdhIface [a] out)
    (argE : Expr pqAtomicOps Γ (embedTy a)) :
    (liftCs1 p argE).size = 2 + argE.size + (mapComp tlAuthSigDdh p).size := by
  simp only [liftCs1, Comp.size, compRename_size]
  omega

/-- Exact cost equation for `liftGdh1`. -/
theorem liftGdh1_cost (p : Comp pqxdhOps pqGapDhIface [a] out)
    (argE : Expr pqAtomicOps Γ (embedTy a)) :
    (liftGdh1 p argE).cost = 2 + argE.cost + (mapComp tlAuthSigDdh (liftGdhComp p)).cost :=
  liftCs1_cost (liftGdhComp p) argE

/-- Exact query-count equation for `liftGdh1`. -/
theorem liftGdh1_queries (p : Comp pqxdhOps pqGapDhIface [a] out)
    (argE : Expr pqAtomicOps Γ (embedTy a)) (w : pqAuthSigAndDdhIface.Tag → ℕ) :
    (liftGdh1 p argE).queries w samplerZeroQueryWeight =
      (mapComp tlAuthSigDdh (liftGdhComp p)).queries w (fun _ => 0) :=
  liftCs1_queries (liftGdhComp p) argE w

/-- Exact size equation for `liftGdh1`. -/
theorem liftGdh1_size (p : Comp pqxdhOps pqGapDhIface [a] out)
    (argE : Expr pqAtomicOps Γ (embedTy a)) :
    (liftGdh1 p argE).size = 2 + argE.size + (mapComp tlAuthSigDdh (liftGdhComp p)).size :=
  liftCs1_size (liftGdhComp p) argE

/-- `astExprW` cost bridge for `liftExpr1` (keeps `auto_ast` from unfolding `mapExpr`). -/
theorem astW_cost_liftExpr1 (e : Expr pqxdhOps [a] b) (argE : Expr pqAtomicOps Γ (embedTy a)) :
    astExprW (dslCostSpec pqAuthSigAndDdhIface) (liftExpr1 e argE) =
      1 + astExprW (dslCostSpec pqAuthSigAndDdhIface) argE + astExprW gdhAtomicSpec e := by
  rw [← expr_cost_eq_astW, ← expr_cost_eq_astW, ← mapExpr_cost_eq_astW]
  simp only [liftExpr1, Expr.cost, exprRename_cost]
  omega

/-- `astExprW` cost bridge for `liftExpr2` (keeps `auto_ast` from unfolding `mapExpr`). -/
theorem astW_cost_liftExpr2 (e : Expr pqxdhOps [a, b] c) (a0 : Expr pqAtomicOps Γ (embedTy a))
    (a1 : Expr pqAtomicOps Γ (embedTy b)) :
    astExprW (dslCostSpec pqAuthSigAndDdhIface) (liftExpr2 e a0 a1) =
      2 + astExprW (dslCostSpec pqAuthSigAndDdhIface) a0 +
        astExprW (dslCostSpec pqAuthSigAndDdhIface) a1 + astExprW gdhAtomicSpec e := by
  rw [← expr_cost_eq_astW, ← expr_cost_eq_astW, ← expr_cost_eq_astW, ← mapExpr_cost_eq_astW]
  simp only [liftExpr2, Expr.cost, exprRename_cost]
  omega

private theorem astM_size_liftExpr1 (e : Expr pqxdhOps [a] b)
    (argE : Expr pqAtomicOps Γ (embedTy a)) :
    astExprM (dslSizeSpec pqAuthSigAndDdhIface) (liftExpr1 e argE) =
      1 + astExprM (dslSizeSpec pqAuthSigAndDdhIface) argE +
        astExprM (atomicLiftSizeSpec pqGapDhIface) e := by
  rw [← expr_size_eq_astM, ← expr_size_eq_astM, ← mapExpr_size_eq_astM]
  simp only [liftExpr1, Expr.size, exprRename_size]
  omega

private theorem astM_size_liftExpr2 (e : Expr pqxdhOps [a, b] c)
    (a0 : Expr pqAtomicOps Γ (embedTy a)) (a1 : Expr pqAtomicOps Γ (embedTy b)) :
    astExprM (dslSizeSpec pqAuthSigAndDdhIface) (liftExpr2 e a0 a1) =
      2 + astExprM (dslSizeSpec pqAuthSigAndDdhIface) a0 +
        astExprM (dslSizeSpec pqAuthSigAndDdhIface) a1 +
        astExprM (atomicLiftSizeSpec pqGapDhIface) e := by
  rw [← expr_size_eq_astM, ← expr_size_eq_astM, ← expr_size_eq_astM, ← mapExpr_size_eq_astM]
  simp only [liftExpr2, Expr.size, exprRename_size]
  omega

/-- `astCompW` cost bridge for `liftGdh0` (used by `auto_ast` on atomic RO arms). -/
theorem astW_cost_liftGdh0 (p : Comp pqxdhOps pqGapDhIface [] out) :
    astCompW (dslCostSpec pqAuthSigAndDdhIface) (liftGdh0 (Γ := Γ) p) ≤
      astCompW gdhAtomicSpec p := by
  rw [← comp_cost_eq_astW, liftGdh0, liftCs0, compRename_cost]
  exact mapComp_liftGdhComp_cost_le_astW p

/-- `astCompW` cost bridge for `liftGdh1` (used by `auto_ast` on atomic RO arms). -/
theorem astW_cost_liftGdh1 (p : Comp pqxdhOps pqGapDhIface [a] out)
    (argE : Expr pqAtomicOps Γ (embedTy a)) :
    astCompW (dslCostSpec pqAuthSigAndDdhIface) (liftGdh1 p argE) ≤
      2 + astExprW (dslCostSpec pqAuthSigAndDdhIface) argE + astCompW gdhAtomicSpec p := by
  rw [← comp_cost_eq_astW, ← expr_cost_eq_astW, liftGdh1_cost]
  have hc := mapComp_liftGdhComp_cost_le_astW p
  omega

private theorem astM_size_liftGdh0 (p : Comp pqxdhOps pqGapDhIface [] out) :
    astCompM (dslSizeSpec pqAuthSigAndDdhIface) (liftGdh0 (Γ := Γ) p) ≤
      astCompM (atomicLiftSizeSpec pqGapDhIface) p := by
  rw [← comp_size_eq_astM, liftGdh0, liftCs0, compRename_size]
  exact mapComp_liftGdhComp_size_le_astM p

private theorem astM_size_liftGdh1 (p : Comp pqxdhOps pqGapDhIface [a] out)
    (argE : Expr pqAtomicOps Γ (embedTy a)) :
    astCompM (dslSizeSpec pqAuthSigAndDdhIface) (liftGdh1 p argE) ≤
      2 + astExprM (dslSizeSpec pqAuthSigAndDdhIface) argE +
        astCompM (atomicLiftSizeSpec pqGapDhIface) p := by
  rw [← comp_size_eq_astM, ← expr_size_eq_astM, liftGdh1_size]
  have hs := mapComp_liftGdhComp_size_le_astM p
  omega

private theorem astW_q_liftGdh0 (w : pqAuthSigAndDdhIface.Tag → ℕ)
    (p : Comp pqxdhOps pqGapDhIface [] out) :
    astCompW (sqWeightSpec pqAuthSigAndDdhIface samplerZeroQueryWeight w) (liftGdh0 (Γ := Γ) p) =
      astCompW (sqWeightSpec pqGapDhIface (fun _ => 0) (pullGdhW w)) p := by
  rw [← comp_queries_eq_astW, liftGdh0, liftCs0, samplerZeroQueryWeight_eq,
    compRename_queries, mapComp_liftGdhComp_queries_eq_astW]

private theorem astW_q_liftGdh1 (w : pqAuthSigAndDdhIface.Tag → ℕ)
    (p : Comp pqxdhOps pqGapDhIface [a] out) (argE : Expr pqAtomicOps Γ (embedTy a)) :
    astCompW (sqWeightSpec pqAuthSigAndDdhIface samplerZeroQueryWeight w) (liftGdh1 p argE) =
      astCompW (sqWeightSpec pqGapDhIface (fun _ => 0) (pullGdhW w)) p := by
  rw [← comp_queries_eq_astW, liftGdh1_queries, mapComp_liftGdhComp_queries_eq_astW]

private theorem bits_avlHeightCap_le (cap : ℕ) : bits (avlHeightCap cap) ≤ bits cap + 3 := by
  have hm := bits_mul 2 (bits cap)
  have hb2 : bits 2 = 2 := rfl
  have hs := bits_le_succ (bits cap)
  dsimp only [avlHeightCap]
  omega

section AvlBridges

variable (cap : ℕ) {K V : Ty pqAtomicSig}

private theorem astW_cost_avlSearchB192C
    (tblE : Expr pqAtomicOps Γ (avlTy (_root_.ReductionDsl.B 192) V))
    (keyE : Expr pqAtomicOps Γ (_root_.ReductionDsl.B 192)) :
    astCompW (dslCostSpec pqAuthSigAndDdhIface)
        (avlSearchB192C (I := pqAuthSigAndDdhIface) cap tblE keyE) ≤
      1108 * bits cap + 489 +
        astExprW (dslCostSpec pqAuthSigAndDdhIface) tblE +
        astExprW (dslCostSpec pqAuthSigAndDdhIface) keyE := by
  rw [← comp_cost_eq_astW, ← expr_cost_eq_astW, ← expr_cost_eq_astW]
  exact avlSearchB192C_cost_le cap tblE keyE

/-- `astCompW` cost bridge for `avlSearchPair32C` on `pqAuthSigAndDdhIface`. -/
theorem astW_cost_avlSearchPair32C
    (tblE : Expr pqAtomicOps Γ
      (avlTy (.prod (_root_.ReductionDsl.B 32) (_root_.ReductionDsl.B 32)) V))
    (keyE : Expr pqAtomicOps Γ (.prod (_root_.ReductionDsl.B 32) (_root_.ReductionDsl.B 32))) :
    astCompW (dslCostSpec pqAuthSigAndDdhIface)
        (avlSearchPair32C (I := pqAuthSigAndDdhIface) cap tblE keyE) ≤
      768 * bits cap + 243 +
        astExprW (dslCostSpec pqAuthSigAndDdhIface) tblE +
        astExprW (dslCostSpec pqAuthSigAndDdhIface) keyE := by
  rw [← comp_cost_eq_astW, ← expr_cost_eq_astW, ← expr_cost_eq_astW]
  exact avlSearchPair32C_cost_le cap tblE keyE

/-- `astCompW` cost bridge for `avlInsertAtPathC` on `pqAuthSigAndDdhIface`. -/
theorem astW_cost_avlInsertAtPathC
    (tblE : Expr pqAtomicOps Γ (avlTy K V)) (pathE : Expr pqAtomicOps Γ (.list avlPathItemTy))
    (keyE : Expr pqAtomicOps Γ K) (valE : Expr pqAtomicOps Γ V) :
    astCompW (dslCostSpec pqAuthSigAndDdhIface)
        (avlInsertAtPathC (I := pqAuthSigAndDdhIface) cap tblE pathE keyE valE) ≤
      3312 * bits cap + 340 +
        astExprW (dslCostSpec pqAuthSigAndDdhIface) tblE +
        astExprW (dslCostSpec pqAuthSigAndDdhIface) pathE +
        astExprW (dslCostSpec pqAuthSigAndDdhIface) keyE +
        astExprW (dslCostSpec pqAuthSigAndDdhIface) valE := by
  rw [← comp_cost_eq_astW, ← expr_cost_eq_astW, ← expr_cost_eq_astW, ← expr_cost_eq_astW,
    ← expr_cost_eq_astW]
  exact avlInsertAtPathC_cost_le cap tblE pathE keyE valE

private theorem astM_size_avlSearchB192C
    (tblE : Expr pqAtomicOps Γ (avlTy (_root_.ReductionDsl.B 192) V))
    (keyE : Expr pqAtomicOps Γ (_root_.ReductionDsl.B 192)) :
    astCompM (dslSizeSpec pqAuthSigAndDdhIface)
        (avlSearchB192C (I := pqAuthSigAndDdhIface) cap tblE keyE) ≤
      203 + bits cap +
        astExprM (dslSizeSpec pqAuthSigAndDdhIface) tblE +
        astExprM (dslSizeSpec pqAuthSigAndDdhIface) keyE := by
  rw [← comp_size_eq_astM, ← expr_size_eq_astM, ← expr_size_eq_astM]
  have h1 := avlSearchB192C_size_le (I := pqAuthSigAndDdhIface) cap tblE keyE
  have h2 := bits_avlHeightCap_le cap
  omega

private theorem astM_size_avlSearchPair32C
    (tblE : Expr pqAtomicOps Γ
      (avlTy (.prod (_root_.ReductionDsl.B 32) (_root_.ReductionDsl.B 32)) V))
    (keyE : Expr pqAtomicOps Γ (.prod (_root_.ReductionDsl.B 32) (_root_.ReductionDsl.B 32))) :
    astCompM (dslSizeSpec pqAuthSigAndDdhIface)
        (avlSearchPair32C (I := pqAuthSigAndDdhIface) cap tblE keyE) ≤
      253 + bits cap +
        astExprM (dslSizeSpec pqAuthSigAndDdhIface) tblE +
        astExprM (dslSizeSpec pqAuthSigAndDdhIface) keyE := by
  rw [← comp_size_eq_astM, ← expr_size_eq_astM, ← expr_size_eq_astM]
  have h1 := avlSearchPair32C_size_le (I := pqAuthSigAndDdhIface) cap tblE keyE
  have h2 := bits_avlHeightCap_le cap
  omega

private theorem astM_size_avlInsertAtPathC
    (tblE : Expr pqAtomicOps Γ (avlTy K V)) (pathE : Expr pqAtomicOps Γ (.list avlPathItemTy))
    (keyE : Expr pqAtomicOps Γ K) (valE : Expr pqAtomicOps Γ V) :
    astCompM (dslSizeSpec pqAuthSigAndDdhIface)
        (avlInsertAtPathC (I := pqAuthSigAndDdhIface) cap tblE pathE keyE valE) ≤
      1503 + bits cap +
        astExprM (dslSizeSpec pqAuthSigAndDdhIface) tblE +
        astExprM (dslSizeSpec pqAuthSigAndDdhIface) pathE +
        astExprM (dslSizeSpec pqAuthSigAndDdhIface) keyE +
        astExprM (dslSizeSpec pqAuthSigAndDdhIface) valE := by
  rw [← comp_size_eq_astM, ← expr_size_eq_astM, ← expr_size_eq_astM, ← expr_size_eq_astM,
    ← expr_size_eq_astM]
  have h1 := avlInsertAtPathC_size_le (I := pqAuthSigAndDdhIface) cap tblE pathE keyE valE
  have h2 := bits_avlHeightCap_le cap
  omega

private theorem astW_q_eq_zero_of (w : pqAuthSigAndDdhIface.Tag → ℕ)
    {τ : Ty pqAtomicSig} (p : Comp pqAtomicOps pqAuthSigAndDdhIface Γ τ)
    (h : p.queries w samplerZeroQueryWeight = 0) :
    astCompW (sqWeightSpec pqAuthSigAndDdhIface samplerZeroQueryWeight w) p = 0 :=
  (comp_queries_eq_astW w samplerZeroQueryWeight p).symm.trans h

end AvlBridges

end LiftAndAvlBridges

/-- Cost bound for the `a1gWrapCoreArm` halt-guard wrapper. -/
theorem a1gWrapCoreArm_cost_le (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (stE : Expr pqAtomicOps Γ a1g2ShadowStTy)
    (core : Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy) :
    (a1gWrapCoreArm F stE core).cost ≤ 3 * stE.cost + 5 * F.K_on + 60 + core.cost := by
  have hHalt := a1gHaltGuard2E_cost_le F.K_on (.fst (.fst (.fst stE))) (.snd (.fst (.fst stE)))
  simp only [Expr.cost] at hHalt
  simp only [a1gWrapCoreArm, aNoneAtomicE, Expr.v0, Expr.v1, Comp.cost, Expr.cost, compRename_cost]
  omega

/-- Cost bound for the `a1sDelegateCoreArm` wrapper. -/
theorem a1sDelegateCoreArm_cost_le (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (stE : Expr pqAtomicOps Γ a1s2ShadowStTy)
    (core : Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy) :
    (a1sDelegateCoreArm F stE core).cost ≤ 3 * stE.cost + 5 * F.K_on + 110 + core.cost := by
  have hPa := a1sCaseAPa2AtomicE_cost_le (.fst stE)
  have hHalt := a1gHaltGuard2E_cost_le F.K_on (a1sCaseAPa2AtomicE (.fst stE))
    (a1sSimAtomicE (.fst stE))
  have hPut := a1sPutSimSigBE_cost_le (Γ := fgCoreOutTy :: .prod a1s2ShadowStTy .unit :: Γ)
    (.fst (.fst .v1)) (.fst (.snd .v0))
  simp only [a1sSimAtomicE, Expr.v0, Expr.v1, Expr.cost] at hPa hHalt hPut
  simp only [a1sDelegateCoreArm, a1sSimAtomicE, aNoneAtomicE, Expr.v0, Expr.v1,
    Comp.cost, Expr.cost, compRename_cost]
  omega

/-- Query-count preservation for `a1sDelegateCoreArm`. -/
theorem a1sDelegateCoreArm_queries (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (stE : Expr pqAtomicOps Γ a1s2ShadowStTy)
    (core : Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy)
    (w : pqAuthSigAndDdhIface.Tag → ℕ) :
    (a1sDelegateCoreArm F stE core).queries w samplerZeroQueryWeight =
      core.queries w samplerZeroQueryWeight := by
  simp [a1sDelegateCoreArm, Comp.queries, compRename_queries]

/-- Size bound for the `a1sDelegateCoreArm` wrapper. -/
theorem a1sDelegateCoreArm_size_le (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (stE : Expr pqAtomicOps Γ a1s2ShadowStTy)
    (core : Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy) :
    (a1sDelegateCoreArm F stE core).size ≤ 4 * stE.size + bits F.K_on + 120 + core.size := by
  have hPa := a1sCaseAPa2AtomicE_size_le (.fst stE)
  have hHalt := a1gHaltGuard2E_size_le F.K_on (a1sCaseAPa2AtomicE (.fst stE))
    (a1sSimAtomicE (.fst stE))
  have hPut := a1sPutSimSigBE_size_le (Γ := fgCoreOutTy :: .prod a1s2ShadowStTy .unit :: Γ)
    (.fst (.fst .v1)) (.fst (.snd .v0))
  simp only [a1sSimAtomicE, Expr.v0, Expr.v1, Expr.size] at hPa hHalt hPut
  simp only [a1sDelegateCoreArm, a1sSimAtomicE, aNoneAtomicE, Expr.v0, Expr.v1,
    Comp.size, Expr.size, compRename_size]
  omega

/-- Cost bound for the `a1sWrapNonSendArm` frozen-guard wrapper. -/
theorem a1sWrapNonSendArm_cost_le (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (stE : Expr pqAtomicOps Γ a1s2ShadowStTy)
    (core : Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy) :
    (a1sWrapNonSendArm F stE core).cost ≤ 4 * stE.cost + 5 * F.K_on + 130 + core.cost := by
  have hFrz := a1sIsFrozenE_cost_le (.fst stE)
  have hDel := a1sDelegateCoreArm_cost_le F stE core
  simp only [Expr.cost] at hFrz
  simp only [a1sWrapNonSendArm, aNoneAtomicE, Comp.cost, Expr.cost]
  omega

/-- Bundled syntactic cost, DDH/Sig/Prim query, and size bounds for an atomic `Auth` arm
(shared across `AuthGapDhKCostRo`, `AuthGapDhKCostOn`, `AuthGapDhKCost`, `AuthGapDhKRecvCost`). -/
@[expose] def ArmBnd {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ out) (cb db sb pb szb : ℕ) : Prop :=
  c.cost ≤ cb ∧ c.queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ db ∧
  c.queries authChalIfaceSigQueryWeight samplerZeroQueryWeight ≤ sb ∧
  c.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ pb ∧ c.size ≤ szb

/-- Lifts a core-arm `ArmBnd` through `a1gWrapCoreArm F .v1` (reused by `AuthGapDhKCostOn`). -/
theorem a1gWrap_bnd (F : AuthKindFuels) {qTy : Ty pqAtomicSig}
    (core : Comp pqAtomicOps pqAuthSigAndDdhIface [qTy, a1g2ShadowStTy, authQueryAtomicTy]
      fgCoreOutTy)
    {cb db sb pb szb cb' db' sb' pb' szb' : ℕ} (hc : ArmBnd core cb db sb pb szb)
    (h1 : 5 * F.K_on + 63 + cb ≤ cb') (h2 : db ≤ db') (h3 : sb ≤ sb') (h4 : pb ≤ pb')
    (h5 : bits F.K_on + 79 + szb ≤ szb') :
    ArmBnd (a1gWrapCoreArm F .v1 core) cb' db' sb' pb' szb' := by
  let Γ0 : List (Ty pqAtomicSig) := [qTy, a1g2ShadowStTy, authQueryAtomicTy]
  have hC := a1gWrapCoreArm_cost_le F (Γ := Γ0) .v1 core
  have hHaltS := a1gHaltGuard2E_size_le F.K_on (Γ := Γ0)
    (.fst (.fst (.fst .v1))) (.snd (.fst (.fst .v1)))
  have hQ : ∀ w, (a1gWrapCoreArm F .v1 core).queries w samplerZeroQueryWeight =
      core.queries w samplerZeroQueryWeight := fun w => by
    simp [a1gWrapCoreArm, compRename_queries, Comp.queries]
  rcases hc with ⟨hc1, hc2, hc3, hc4, hc5⟩
  refine ⟨?_, (hQ _).trans_le (hc2.trans h2), (hQ _).trans_le (hc3.trans h3),
    (hQ _).trans_le (hc4.trans h4), ?_⟩
  · dsimp only [Expr.v1, Expr.cost] at hC ⊢
    omega
  · simp only [a1gWrapCoreArm, aNoneAtomicE, Expr.v0, Expr.v1,
      Comp.size, Expr.size, compRename_size] at hHaltS ⊢
    omega

/-- Lifts a core-arm `ArmBnd` through `a1sWrapNonSendArm F .v1` (reused by `AuthGapDhKCostOn`). -/
theorem a1sWrap_bnd (F : AuthKindFuels) {qTy : Ty pqAtomicSig}
    (core : Comp pqAtomicOps pqAuthSigAndDdhIface [qTy, a1s2ShadowStTy, authQueryAtomicTy]
      fgCoreOutTy)
    {cb db sb pb szb cb' db' sb' pb' szb' : ℕ} (hc : ArmBnd core cb db sb pb szb)
    (h1 : 5 * F.K_on + 134 + cb ≤ cb') (h2 : db ≤ db') (h3 : sb ≤ sb') (h4 : pb ≤ pb')
    (h5 : bits F.K_on + 151 + szb ≤ szb') :
    ArmBnd (a1sWrapNonSendArm F .v1 core) cb' db' sb' pb' szb' := by
  let Γ0 : List (Ty pqAtomicSig) := [qTy, a1s2ShadowStTy, authQueryAtomicTy]
  have hC := a1sWrapNonSendArm_cost_le F (Γ := Γ0) .v1 core
  have hFrzS := a1sIsFrozenE_size_le (Γ := Γ0) (.fst .v1)
  have hDelS := a1sDelegateCoreArm_size_le F (Γ := Γ0) .v1 core
  have hQ : ∀ w, (a1sWrapNonSendArm F .v1 core).queries w samplerZeroQueryWeight =
      core.queries w samplerZeroQueryWeight := fun w => by
    simp [a1sWrapNonSendArm, a1sDelegateCoreArm, Comp.queries, compRename_queries]
  rcases hc with ⟨hc1, hc2, hc3, hc4, hc5⟩
  refine ⟨?_, (hQ _).trans_le (hc2.trans h2), (hQ _).trans_le (hc3.trans h3),
    (hQ _).trans_le (hc4.trans h4), ?_⟩
  · dsimp only [Expr.v1, Expr.cost] at hC ⊢
    omega
  · simp only [a1sWrapNonSendArm, aNoneAtomicE, Expr.v1, Comp.size, Expr.size] at hFrzS hDelS ⊢
    omega

/-! ## §2. Kind-1 Envelopes & Subroutine Atomic Bounds -/

/-- Unified per-step `Comp.cost` upper-bound envelope for all four kind-1 `Auth` arms. -/
@[expose] def authKind1ArmCostBound (F : AuthKindFuels) : ℕ :=
  4420 * bits F.K_cap + 1364 * F.K_on + 5150

/-- Tight per-step `Comp.cost` upper-bound envelope for kind-1 `.roRootQuery` arms. -/
@[expose] def authKind1RoRootArmCostBound (F : AuthKindFuels) : ℕ :=
  4080 * bits F.K_cap + 394 * F.K_on + 1850

/-- Unified static syntax-tree `Comp.size` upper-bound envelope for all four kind-1 `Auth` arms. -/
@[expose] def authKind1ArmSizeBound (F : AuthKindFuels) : ℕ :=
  4 * bits F.K_cap + 4 * bits F.K_on + 7300

theorem authKind1RoRootArmCostBound_le (F : AuthKindFuels) :
    authKind1RoRootArmCostBound F ≤ authKind1ArmCostBound F := by
  dsimp only [authKind1RoRootArmCostBound, authKind1ArmCostBound]
  omega

private theorem liftGdh1_cost_le_of {a out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqGapDhIface [a] out) (argE : Expr pqAtomicOps Γ (embedTy a)) {B : ℕ}
    (h : astCompW gdhAtomicSpec c ≤ B) : (liftGdh1 c argE).cost ≤ argE.cost + (B + 2) := by
  rw [liftGdh1_cost]
  have hc := (mapComp_liftGdhComp_cost_le_astW c).trans h
  omega

private theorem liftGdh1_size_le_of {a out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqGapDhIface [a] out) (argE : Expr pqAtomicOps Γ (embedTy a)) {B : ℕ}
    (h : astCompM (atomicLiftSizeSpec pqGapDhIface) c ≤ B) :
    (liftGdh1 c argE).size ≤ argE.size + (B + 2) := by
  rw [liftGdh1_size]
  have hs := (mapComp_liftGdhComp_size_le_astM c).trans h
  omega

private theorem liftGdh1_q_le_of {a out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (w : pqAuthSigAndDdhIface.Tag → ℕ) (c : Comp pqxdhOps pqGapDhIface [a] out)
    (argE : Expr pqAtomicOps Γ (embedTy a)) {B : ℕ}
    (h : astCompW (sqWeightSpec pqGapDhIface (fun _ => 0) (pullGdhW w)) c ≤ B) :
    (liftGdh1 c argE).queries w samplerZeroQueryWeight ≤ B := by
  rw [liftGdh1_queries, mapComp_liftGdhComp_queries_eq_astW]
  exact h

private theorem liftGdh1_q_zero_of {a out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (w : pqAuthSigAndDdhIface.Tag → ℕ) (c : Comp pqxdhOps pqGapDhIface [a] out)
    (argE : Expr pqAtomicOps Γ (embedTy a))
    (h : astCompW (sqWeightSpec pqGapDhIface (fun _ => 0) (pullGdhW w)) c ≤ 0) :
    (liftGdh1 c argE).queries w samplerZeroQueryWeight = 0 :=
  Nat.eq_zero_of_le_zero (liftGdh1_q_le_of w c argE h)

theorem mkSecretPosAtomic_cost_le {Γ : List (Ty pqAtomicSig)}
    (argE : Expr pqAtomicOps Γ (PB 32)) :
    (liftGdh1 (mkSecretPosC (Δ := [B 32]) (.var .vz)) argE).cost ≤ argE.cost + 60 :=
  liftGdh1_cost_le_of (mkSecretPosC (Δ := [B 32]) (.var .vz)) argE (B := 58) (by auto_ast)

theorem mkSecretPosAtomic_ddh_eq {Γ : List (Ty pqAtomicSig)}
    (argE : Expr pqAtomicOps Γ (PB 32)) :
    (liftGdh1 (mkSecretPosC (Δ := [B 32])
        (.var .vz)) argE).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight = 0 :=
  liftGdh1_q_zero_of _ (mkSecretPosC (Δ := [B 32]) (.var .vz)) argE (by auto_ast)

theorem mkSecretPosAtomic_sig_eq {Γ : List (Ty pqAtomicSig)}
    (argE : Expr pqAtomicOps Γ (PB 32)) :
    (liftGdh1 (mkSecretPosC (Δ := [B 32])
        (.var .vz)) argE).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight = 0 :=
  (liftGdh1_queries (mkSecretPosC (Δ := [B 32]) (.var .vz)) argE _).trans
    (liftGdhComp_atomic_sig_zero _)

theorem mkSecretPosAtomic_prim_le {Γ : List (Ty pqAtomicSig)}
    (argE : Expr pqAtomicOps Γ (PB 32)) :
    (liftGdh1 (mkSecretPosC (Δ := [B 32])
        (.var .vz)) argE).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 1 :=
  liftGdh1_q_le_of _ (mkSecretPosC (Δ := [B 32]) (.var .vz)) argE (by auto_ast)

theorem mkSecretPosAtomic_size_le {Γ : List (Ty pqAtomicSig)}
    (argE : Expr pqAtomicOps Γ (PB 32)) :
    (liftGdh1 (mkSecretPosC (Δ := [B 32]) (.var .vz)) argE).size ≤ argE.size + 150 :=
  liftGdh1_size_le_of (mkSecretPosC (Δ := [B 32]) (.var .vz)) argE (B := 148) (by auto_ast)

theorem roParsedPrePosAtomic_cost_le {Γ : List (Ty pqAtomicSig)}
    (secE : Expr pqAtomicOps Γ (PB 192)) :
    (liftGdh1 roParsedPrePosC secE).cost ≤ secE.cost + 3200 :=
  liftGdh1_cost_le_of roParsedPrePosC secE (B := 3198) (by auto_ast)

theorem roParsedPrePosAtomic_ddh_eq {Γ : List (Ty pqAtomicSig)}
    (secE : Expr pqAtomicOps Γ (PB 192)) :
    (liftGdh1 roParsedPrePosC secE).queries
      authChalIfaceDdhQueryWeight samplerZeroQueryWeight = 0 :=
  liftGdh1_q_zero_of _ roParsedPrePosC secE (by auto_ast)

theorem roParsedPrePosAtomic_sig_eq {Γ : List (Ty pqAtomicSig)}
    (secE : Expr pqAtomicOps Γ (PB 192)) :
    (liftGdh1 roParsedPrePosC secE).queries
      authChalIfaceSigQueryWeight samplerZeroQueryWeight = 0 :=
  (liftGdh1_queries roParsedPrePosC secE _).trans (liftGdhComp_atomic_sig_zero _)

theorem roParsedPrePosAtomic_prim_le {Γ : List (Ty pqAtomicSig)}
    (secE : Expr pqAtomicOps Γ (PB 192)) :
    (liftGdh1 roParsedPrePosC secE).queries
      authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 4 :=
  liftGdh1_q_le_of _ roParsedPrePosC secE (by auto_ast)

theorem roParsedPrePosAtomic_size_le {Γ : List (Ty pqAtomicSig)}
    (secE : Expr pqAtomicOps Γ (PB 192)) :
    (liftGdh1 roParsedPrePosC secE).size ≤ secE.size + 1500 :=
  liftGdh1_size_le_of roParsedPrePosC secE (B := 1498) (by auto_ast)

theorem fgSessScanAtomic_cost_le (K_on : ℕ) {Γ : List (Ty pqAtomicSig)}
    (argE : Expr pqAtomicOps Γ (embedTy (.prod patchKeyTy (.prod .nat (.list seqFgEntryTy))))) :
    (liftGdh1 (fgSessScanC K_on) argE).cost ≤ argE.cost + 20 + 1359 * K_on :=
  (liftGdh1_cost_le_of (fgSessScanC K_on) argE (B := 18 + 1359 * K_on) (by auto_ast)).trans
    (by omega)

theorem fgSessScanAtomic_ddh_le (K_on : ℕ) {Γ : List (Ty pqAtomicSig)}
    (argE : Expr pqAtomicOps Γ (embedTy (.prod patchKeyTy (.prod .nat (.list seqFgEntryTy))))) :
    (liftGdh1 (fgSessScanC K_on) argE).queries
      authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 4 * K_on :=
  liftGdh1_q_le_of _ (fgSessScanC K_on) argE (by auto_ast)

theorem fgSessScanAtomic_sig_eq (K_on : ℕ) {Γ : List (Ty pqAtomicSig)}
    (argE : Expr pqAtomicOps Γ (embedTy (.prod patchKeyTy (.prod .nat (.list seqFgEntryTy))))) :
    (liftGdh1 (fgSessScanC K_on) argE).queries
      authChalIfaceSigQueryWeight samplerZeroQueryWeight = 0 :=
  (liftGdh1_queries (fgSessScanC K_on) argE _).trans (liftGdhComp_atomic_sig_zero _)

theorem fgSessScanAtomic_prim_eq (K_on : ℕ) {Γ : List (Ty pqAtomicSig)}
    (argE : Expr pqAtomicOps Γ (embedTy (.prod patchKeyTy (.prod .nat (.list seqFgEntryTy))))) :
    (liftGdh1 (fgSessScanC K_on) argE).queries
      authChalIfacePrimQueryWeight samplerZeroQueryWeight = 0 :=
  liftGdh1_q_zero_of _ (fgSessScanC K_on) argE (by auto_ast)

theorem fgSessScanAtomic_size_le (K_on : ℕ) {Γ : List (Ty pqAtomicSig)}
    (argE : Expr pqAtomicOps Γ (embedTy (.prod patchKeyTy (.prod .nat (.list seqFgEntryTy))))) :
    (liftGdh1 (fgSessScanC K_on) argE).size ≤ argE.size + bits K_on + 700 :=
  (liftGdh1_size_le_of (fgSessScanC K_on) argE (B := bits K_on + 698) (by auto_ast)).trans
    (by omega)

theorem rootSessScanAtomic_cost_le (K_on : ℕ) {Γ : List (Ty pqAtomicSig)}
    (argE : Expr pqAtomicOps Γ
      (embedTy (.prod (.prod (B 32) fgPosTy) (.prod .nat (.list seqRootEntryTy))))) :
    (liftGdh1 (rootSessScanC K_on) argE).cost ≤ argE.cost + 24 + 389 * K_on :=
  (liftGdh1_cost_le_of (rootSessScanC K_on) argE (B := 22 + 389 * K_on) (by auto_ast)).trans
    (by omega)

theorem rootSessScanAtomic_ddh_le (K_on : ℕ) {Γ : List (Ty pqAtomicSig)}
    (argE : Expr pqAtomicOps Γ
      (embedTy (.prod (.prod (B 32) fgPosTy) (.prod .nat (.list seqRootEntryTy))))) :
    (liftGdh1 (rootSessScanC K_on) argE).queries
      authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ K_on :=
  liftGdh1_q_le_of _ (rootSessScanC K_on) argE (by auto_ast)

theorem rootSessScanAtomic_sig_eq (K_on : ℕ) {Γ : List (Ty pqAtomicSig)}
    (argE : Expr pqAtomicOps Γ
      (embedTy (.prod (.prod (B 32) fgPosTy) (.prod .nat (.list seqRootEntryTy))))) :
    (liftGdh1 (rootSessScanC K_on) argE).queries
      authChalIfaceSigQueryWeight samplerZeroQueryWeight = 0 :=
  (liftGdh1_queries (rootSessScanC K_on) argE _).trans (liftGdhComp_atomic_sig_zero _)

theorem rootSessScanAtomic_prim_eq (K_on : ℕ) {Γ : List (Ty pqAtomicSig)}
    (argE : Expr pqAtomicOps Γ
      (embedTy (.prod (.prod (B 32) fgPosTy) (.prod .nat (.list seqRootEntryTy))))) :
    (liftGdh1 (rootSessScanC K_on) argE).queries
      authChalIfacePrimQueryWeight samplerZeroQueryWeight = 0 :=
  liftGdh1_q_zero_of _ (rootSessScanC K_on) argE (by auto_ast)

theorem rootSessScanAtomic_size_le (K_on : ℕ) {Γ : List (Ty pqAtomicSig)}
    (argE : Expr pqAtomicOps Γ
      (embedTy (.prod (.prod (B 32) fgPosTy) (.prod .nat (.list seqRootEntryTy))))) :
    (liftGdh1 (rootSessScanC K_on) argE).size ≤ argE.size + bits K_on + 160 :=
  (liftGdh1_size_le_of (rootSessScanC K_on) argE (B := bits K_on + 158) (by auto_ast)).trans
    (by omega)

/-! ## §3. Core RO Arms (`fgCoreArm_roQuery`, `fgCoreArm_roRootQuery`) -/

private theorem cost_bind_ret_bind_caseOpt_le {Γ : List (Ty pqAtomicSig)} {a b c : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ a} {m : Comp pqAtomicOps pqAuthSigAndDdhIface (a :: Γ) (.opt b)}
    {t1 : Comp pqAtomicOps pqAuthSigAndDdhIface (.opt b :: a :: Γ) c}
    {t2 : Comp pqAtomicOps pqAuthSigAndDdhIface (b :: .opt b :: a :: Γ) c}
    {Be Bm B1 B2 : ℕ}
    (he : e.cost ≤ Be) (hm : m.cost ≤ Bm) (h1 : t1.cost ≤ B1) (h2 : t2.cost ≤ B2) :
    (Comp.bind (.ret e) (.bind m (.caseOpt .v0 t1 t2))).cost ≤ Be + Bm + max B1 B2 + 5 := by
  simp only [Comp.cost, Expr.cost, Expr.v0]
  omega

theorem fgCoreArm_roQuery_cost_le (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy)) (sigBE : Expr pqAtomicOps Γ .nat)
    (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy) (secE : Expr pqAtomicOps Γ (PB 192)) :
    (fgCoreArm_roQuery F simE sigBE auxE secE).cost ≤
      4420 * bits F.K_cap + 1359 * F.K_on + 4800 +
        simE.cost + sigBE.cost + auxE.cost + 2 * secE.cost := by
  dsimp only [fgCoreArm_roQuery]
  refine (cost_bind_ret_bind_caseOpt_le
    (Be := simE.cost + sigBE.cost + auxE.cost + 2 * secE.cost + 205)
    (Bm := 3210)
    (B1 := 4420 * bits F.K_cap + 1200)
    (B2 := 4420 * bits F.K_cap + 1359 * F.K_on + 1350) ?_ ?_ ?_ ?_).trans (by omega)
  · simp only [Expr.cost, pqAtomicOps, _root_.ReductionDsl.atomicPureOps,
      _root_.ReductionDsl.AtomicPureOp.cost, PNat.val_ofNat]
    omega
  · refine (roParsedPrePosAtomic_cost_le (.fst (.snd (.snd (.snd .v0))))).trans ?_
    dsimp only [Expr.cost, Expr.v0]
    omega
  · rw [comp_cost_eq_astW]
    have _h0 := @astW_cost_liftGdh0
    have _h2 := @astW_cost_avlSearchB192C
    have _h3 := @astW_cost_avlInsertAtPathC
    have _he1 := @astW_cost_liftExpr1
    have _he2 := @astW_cost_liftExpr2
    auto_ast
  · rw [comp_cost_eq_astW]
    have _h0 := @astW_cost_liftGdh0
    have _h1 := @astW_cost_liftGdh1
    have _h2 := @astW_cost_avlSearchB192C
    have _h3 := @astW_cost_avlInsertAtPathC
    have _he1 := @astW_cost_liftExpr1
    have _he2 := @astW_cost_liftExpr2
    auto_ast

private theorem fgCoreArm_roQuery_q_bounds (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy)) (sigBE : Expr pqAtomicOps Γ .nat)
    (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy) (secE : Expr pqAtomicOps Γ (PB 192)) :
    (fgCoreArm_roQuery F simE sigBE auxE secE).queries
      authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 4 * F.K_on ∧
    (fgCoreArm_roQuery F simE sigBE auxE secE).queries
      authChalIfaceSigQueryWeight samplerZeroQueryWeight = 0 ∧
    (fgCoreArm_roQuery F simE sigBE auxE secE).queries
      authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 4 := by
  have _h0 := @astW_q_liftGdh0
  have _h1 := @astW_q_liftGdh1
  have _h2 := fun {Δ V} w cap tbl key =>
    astW_q_eq_zero_of (Γ := Δ) w _ (avlSearchB192C_queries (V := V) w samplerZeroQueryWeight cap tbl key)
  have _h3 := fun {Δ K V} w cap tbl path key val =>
    astW_q_eq_zero_of (Γ := Δ) w _
      (avlInsertAtPathC_queries (K := K) (V := V) w samplerZeroQueryWeight cap tbl path key val)
  refine ⟨?_, Nat.eq_zero_of_le_zero ?_, ?_⟩
  · rw [comp_queries_eq_astW]
    auto_ast
  · rw [comp_queries_eq_astW]
    auto_ast
  · rw [comp_queries_eq_astW]
    auto_ast

theorem fgCoreArm_roQuery_ddh_le (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy)) (sigBE : Expr pqAtomicOps Γ .nat)
    (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy) (secE : Expr pqAtomicOps Γ (PB 192)) :
    (fgCoreArm_roQuery F simE sigBE auxE secE).queries
      authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 4 * F.K_on :=
  (fgCoreArm_roQuery_q_bounds F simE sigBE auxE secE).1

theorem fgCoreArm_roQuery_sig_eq (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy)) (sigBE : Expr pqAtomicOps Γ .nat)
    (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy) (secE : Expr pqAtomicOps Γ (PB 192)) :
    (fgCoreArm_roQuery F simE sigBE auxE secE).queries
      authChalIfaceSigQueryWeight samplerZeroQueryWeight = 0 :=
  (fgCoreArm_roQuery_q_bounds F simE sigBE auxE secE).2.1

theorem fgCoreArm_roQuery_prim_le (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy)) (sigBE : Expr pqAtomicOps Γ .nat)
    (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy) (secE : Expr pqAtomicOps Γ (PB 192)) :
    (fgCoreArm_roQuery F simE sigBE auxE secE).queries
      authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 4 :=
  (fgCoreArm_roQuery_q_bounds F simE sigBE auxE secE).2.2

theorem fgCoreArm_roQuery_size_le (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy)) (sigBE : Expr pqAtomicOps Γ .nat)
    (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy) (secE : Expr pqAtomicOps Γ (PB 192)) :
    (fgCoreArm_roQuery F simE sigBE auxE secE).size ≤
      4 * bits F.K_cap + bits F.K_on + 6900 +
        simE.size + sigBE.size + auxE.size + 2 * secE.size := by
  rw [comp_size_eq_astM, expr_size_eq_astM pqAuthSigAndDdhIface simE,
    expr_size_eq_astM pqAuthSigAndDdhIface sigBE,
    expr_size_eq_astM pqAuthSigAndDdhIface auxE,
    expr_size_eq_astM pqAuthSigAndDdhIface secE]
  have _h0 := @astM_size_liftGdh0
  have _h1 := @astM_size_liftGdh1
  have _h2 := @astM_size_avlSearchB192C
  have _h3 := @astM_size_avlInsertAtPathC
  have _he1 := @astM_size_liftExpr1
  have _he2 := @astM_size_liftExpr2
  auto_ast

theorem fgCoreArm_roRootQuery_cost_le (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy)) (sigBE : Expr pqAtomicOps Γ .nat)
    (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) :
    (fgCoreArm_roRootQuery F simE sigBE auxE inpE).cost ≤
      4080 * bits F.K_cap + 389 * F.K_on + 1450 +
        simE.cost + sigBE.cost + auxE.cost + 2 * inpE.cost := by
  rw [comp_cost_eq_astW, expr_cost_eq_astW pqAuthSigAndDdhIface simE,
    expr_cost_eq_astW pqAuthSigAndDdhIface sigBE,
    expr_cost_eq_astW pqAuthSigAndDdhIface auxE,
    expr_cost_eq_astW pqAuthSigAndDdhIface inpE]
  have _h0 := @astW_cost_liftGdh0
  have _h1 := @astW_cost_liftGdh1
  have _h2 := @astW_cost_avlSearchPair32C
  have _h3 := @astW_cost_avlInsertAtPathC
  have _he1 := @astW_cost_liftExpr1
  have _he2 := @astW_cost_liftExpr2
  auto_ast

private theorem fgCoreArm_roRootQuery_q_bounds (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy)) (sigBE : Expr pqAtomicOps Γ .nat)
    (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) :
    (fgCoreArm_roRootQuery F simE sigBE auxE inpE).queries
      authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ F.K_on ∧
    (fgCoreArm_roRootQuery F simE sigBE auxE inpE).queries
      authChalIfaceSigQueryWeight samplerZeroQueryWeight = 0 ∧
    (fgCoreArm_roRootQuery F simE sigBE auxE inpE).queries
      authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 1 := by
  have _h0 := @astW_q_liftGdh0
  have _h1 := @astW_q_liftGdh1
  have _h2 := fun {Δ V} w cap tbl key =>
    astW_q_eq_zero_of (Γ := Δ) w _
      (avlSearchPair32C_queries (V := V) w samplerZeroQueryWeight cap tbl key)
  have _h3 := fun {Δ K V} w cap tbl path key val =>
    astW_q_eq_zero_of (Γ := Δ) w _
      (avlInsertAtPathC_queries (K := K) (V := V) w samplerZeroQueryWeight cap tbl path key val)
  refine ⟨?_, Nat.eq_zero_of_le_zero ?_, ?_⟩
  · rw [comp_queries_eq_astW]
    auto_ast
  · rw [comp_queries_eq_astW]
    auto_ast
  · rw [comp_queries_eq_astW]
    auto_ast

theorem fgCoreArm_roRootQuery_ddh_le (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy)) (sigBE : Expr pqAtomicOps Γ .nat)
    (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) :
    (fgCoreArm_roRootQuery F simE sigBE auxE inpE).queries
      authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ F.K_on :=
  (fgCoreArm_roRootQuery_q_bounds F simE sigBE auxE inpE).1

theorem fgCoreArm_roRootQuery_sig_eq (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy)) (sigBE : Expr pqAtomicOps Γ .nat)
    (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) :
    (fgCoreArm_roRootQuery F simE sigBE auxE inpE).queries
      authChalIfaceSigQueryWeight samplerZeroQueryWeight = 0 :=
  (fgCoreArm_roRootQuery_q_bounds F simE sigBE auxE inpE).2.1

theorem fgCoreArm_roRootQuery_prim_le (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy)) (sigBE : Expr pqAtomicOps Γ .nat)
    (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) :
    (fgCoreArm_roRootQuery F simE sigBE auxE inpE).queries
      authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 1 :=
  (fgCoreArm_roRootQuery_q_bounds F simE sigBE auxE inpE).2.2

theorem fgCoreArm_roRootQuery_size_le (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy)) (sigBE : Expr pqAtomicOps Γ .nat)
    (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) :
    (fgCoreArm_roRootQuery F simE sigBE auxE inpE).size ≤
      2 * bits F.K_cap + bits F.K_on + 2700 +
        simE.size + sigBE.size + auxE.size + 2 * inpE.size := by
  rw [comp_size_eq_astM, expr_size_eq_astM pqAuthSigAndDdhIface simE,
    expr_size_eq_astM pqAuthSigAndDdhIface sigBE,
    expr_size_eq_astM pqAuthSigAndDdhIface auxE,
    expr_size_eq_astM pqAuthSigAndDdhIface inpE]
  have _h0 := @astM_size_liftGdh0
  have _h1 := @astM_size_liftGdh1
  have _h2 := @astM_size_avlSearchPair32C
  have _h3 := @astM_size_avlInsertAtPathC
  have _he1 := @astM_size_liftExpr1
  have _he2 := @astM_size_liftExpr2
  auto_ast

/-! ## §4. Top-Level `a1g` and `a1s` Kind-1 Arms -/

/-- Bundled `ArmBnd` certificates for the two `a1g` kind-1 RO arms (reused by `AuthGapDhKCost`). -/
theorem a1gRoArmBnds (F : AuthKindFuels) :
    ArmBnd (a1gArm_roQuery F) (authKind1ArmCostBound F) (4 * F.K_on) 0 4
      (authKind1ArmSizeBound F) ∧
    ArmBnd (a1gArm_roRootQuery F) (authKind1RoRootArmCostBound F) F.K_on 0 1
      (authKind1ArmSizeBound F) := by
  refine ⟨a1gWrap_bnd F _
      ⟨fgCoreArm_roQuery_cost_le F _ _ _ _, fgCoreArm_roQuery_ddh_le F _ _ _ _,
       (fgCoreArm_roQuery_sig_eq F _ _ _ _).le, fgCoreArm_roQuery_prim_le F _ _ _ _,
       fgCoreArm_roQuery_size_le F _ _ _ _⟩ ?_ le_rfl le_rfl le_rfl ?_,
    a1gWrap_bnd F _
      ⟨fgCoreArm_roRootQuery_cost_le F _ _ _ _, fgCoreArm_roRootQuery_ddh_le F _ _ _ _,
       (fgCoreArm_roRootQuery_sig_eq F _ _ _ _).le, fgCoreArm_roRootQuery_prim_le F _ _ _ _,
       fgCoreArm_roRootQuery_size_le F _ _ _ _⟩ ?_ le_rfl le_rfl le_rfl ?_⟩
  · dsimp only [authKind1ArmCostBound, Expr.cost, Expr.v0, Expr.v1]
    omega
  · dsimp only [authKind1ArmSizeBound, Expr.size, Expr.v0, Expr.v1]
    omega
  · dsimp only [authKind1RoRootArmCostBound, Expr.cost, Expr.v0, Expr.v1]
    omega
  · dsimp only [authKind1ArmSizeBound, Expr.size, Expr.v0, Expr.v1]
    omega

/-- Bundled `ArmBnd` certificates for the two `a1s` kind-1 RO arms (reused by `AuthGapDhKCost`). -/
theorem a1sRoArmBnds (F : AuthKindFuels) :
    ArmBnd (a1sArm_roQuery F) (authKind1ArmCostBound F) (4 * F.K_on) 0 4
      (authKind1ArmSizeBound F) ∧
    ArmBnd (a1sArm_roRootQuery F) (authKind1RoRootArmCostBound F) F.K_on 0 1
      (authKind1ArmSizeBound F) := by
  refine ⟨a1sWrap_bnd F _
      ⟨fgCoreArm_roQuery_cost_le F _ _ _ _, fgCoreArm_roQuery_ddh_le F _ _ _ _,
       (fgCoreArm_roQuery_sig_eq F _ _ _ _).le, fgCoreArm_roQuery_prim_le F _ _ _ _,
       fgCoreArm_roQuery_size_le F _ _ _ _⟩ ?_ le_rfl le_rfl le_rfl ?_,
    a1sWrap_bnd F _
      ⟨fgCoreArm_roRootQuery_cost_le F _ _ _ _, fgCoreArm_roRootQuery_ddh_le F _ _ _ _,
       (fgCoreArm_roRootQuery_sig_eq F _ _ _ _).le, fgCoreArm_roRootQuery_prim_le F _ _ _ _,
       fgCoreArm_roRootQuery_size_le F _ _ _ _⟩ ?_ le_rfl le_rfl le_rfl ?_⟩
  · dsimp only [a1sSimAtomicE, a1sSigBAtomicE, authKind1ArmCostBound, Expr.cost, Expr.v0, Expr.v1]
    omega
  · dsimp only [a1sSimAtomicE, a1sSigBAtomicE, authKind1ArmSizeBound, Expr.size, Expr.v0, Expr.v1]
    omega
  · dsimp only [a1sSimAtomicE, a1sSigBAtomicE, authKind1RoRootArmCostBound,
      Expr.cost, Expr.v0, Expr.v1]
    omega
  · dsimp only [a1sSimAtomicE, a1sSigBAtomicE, authKind1ArmSizeBound, Expr.size, Expr.v0, Expr.v1]
    omega

theorem a1gArm_roQuery_cost_le (F : AuthKindFuels) :
    (a1gArm_roQuery F).cost ≤ authKind1ArmCostBound F :=
  (a1gRoArmBnds F).1.1

theorem a1gArm_roQuery_ddh_le (F : AuthKindFuels) :
    (a1gArm_roQuery F).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 4 * F.K_on :=
  (a1gRoArmBnds F).1.2.1

theorem a1gArm_roQuery_sig_eq (F : AuthKindFuels) :
    (a1gArm_roQuery F).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight = 0 :=
  Nat.eq_zero_of_le_zero (a1gRoArmBnds F).1.2.2.1

theorem a1gArm_roQuery_prim_le (F : AuthKindFuels) :
    (a1gArm_roQuery F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 4 :=
  (a1gRoArmBnds F).1.2.2.2.1

theorem a1gArm_roQuery_size_le (F : AuthKindFuels) :
    (a1gArm_roQuery F).size ≤ authKind1ArmSizeBound F :=
  (a1gRoArmBnds F).1.2.2.2.2

theorem a1gArm_roRootQuery_cost_sharp_le (F : AuthKindFuels) :
    (a1gArm_roRootQuery F).cost ≤ authKind1RoRootArmCostBound F :=
  (a1gRoArmBnds F).2.1

theorem a1gArm_roRootQuery_cost_le (F : AuthKindFuels) :
    (a1gArm_roRootQuery F).cost ≤ authKind1ArmCostBound F :=
  Nat.le_trans (a1gArm_roRootQuery_cost_sharp_le F) (authKind1RoRootArmCostBound_le F)

theorem a1gArm_roRootQuery_ddh_le (F : AuthKindFuels) :
    (a1gArm_roRootQuery F).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ F.K_on :=
  (a1gRoArmBnds F).2.2.1

theorem a1gArm_roRootQuery_sig_eq (F : AuthKindFuels) :
    (a1gArm_roRootQuery F).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight = 0 :=
  Nat.eq_zero_of_le_zero (a1gRoArmBnds F).2.2.2.1

theorem a1gArm_roRootQuery_prim_le (F : AuthKindFuels) :
    (a1gArm_roRootQuery F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 1 :=
  (a1gRoArmBnds F).2.2.2.2.1

theorem a1gArm_roRootQuery_size_le (F : AuthKindFuels) :
    (a1gArm_roRootQuery F).size ≤ authKind1ArmSizeBound F :=
  (a1gRoArmBnds F).2.2.2.2.2

theorem a1sArm_roQuery_cost_le (F : AuthKindFuels) :
    (a1sArm_roQuery F).cost ≤ authKind1ArmCostBound F :=
  (a1sRoArmBnds F).1.1

theorem a1sArm_roQuery_ddh_le (F : AuthKindFuels) :
    (a1sArm_roQuery F).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 4 * F.K_on :=
  (a1sRoArmBnds F).1.2.1

theorem a1sArm_roQuery_sig_eq (F : AuthKindFuels) :
    (a1sArm_roQuery F).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight = 0 :=
  Nat.eq_zero_of_le_zero (a1sRoArmBnds F).1.2.2.1

theorem a1sArm_roQuery_prim_le (F : AuthKindFuels) :
    (a1sArm_roQuery F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 4 :=
  (a1sRoArmBnds F).1.2.2.2.1

theorem a1sArm_roQuery_size_le (F : AuthKindFuels) :
    (a1sArm_roQuery F).size ≤ authKind1ArmSizeBound F :=
  (a1sRoArmBnds F).1.2.2.2.2

theorem a1sArm_roRootQuery_cost_sharp_le (F : AuthKindFuels) :
    (a1sArm_roRootQuery F).cost ≤ authKind1RoRootArmCostBound F :=
  (a1sRoArmBnds F).2.1

theorem a1sArm_roRootQuery_cost_le (F : AuthKindFuels) :
    (a1sArm_roRootQuery F).cost ≤ authKind1ArmCostBound F :=
  Nat.le_trans (a1sArm_roRootQuery_cost_sharp_le F) (authKind1RoRootArmCostBound_le F)

theorem a1sArm_roRootQuery_ddh_le (F : AuthKindFuels) :
    (a1sArm_roRootQuery F).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ F.K_on :=
  (a1sRoArmBnds F).2.2.1

theorem a1sArm_roRootQuery_sig_eq (F : AuthKindFuels) :
    (a1sArm_roRootQuery F).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight = 0 :=
  Nat.eq_zero_of_le_zero (a1sRoArmBnds F).2.2.2.1

theorem a1sArm_roRootQuery_prim_le (F : AuthKindFuels) :
    (a1sArm_roRootQuery F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 1 :=
  (a1sRoArmBnds F).2.2.2.2.1

theorem a1sArm_roRootQuery_size_le (F : AuthKindFuels) :
    (a1sArm_roRootQuery F).size ≤ authKind1ArmSizeBound F :=
  (a1sRoArmBnds F).2.2.2.2.2

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo
