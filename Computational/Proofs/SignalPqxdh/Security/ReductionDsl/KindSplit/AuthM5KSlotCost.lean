/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Pqxdh.Security.Auth.Headline -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotFix
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.PqAstSpecs
import Computational.Proofs.SignalPqxdh.PqFixFacts
import Computational.Proofs.ReductionDsl.AtomicTablesHonest
import Computational.Proofs.ReductionDsl.KindedDispatch
meta import Computational.Proofs.WordRAM.Compile.Auto.AstTactic

/-!
# Cost, Query, Size, Block, and Per-Kind Bounds for `AuthM5KSlot`

Proves all syntactic `Auth1KeyCostedReductionBounds` obligations for both recv-side slot-PRF
reductions `prfCkRecv1KeyKindProg` (`ckRecv`) and `prfMkRecv1KeyKindProg` (`mkRecv`), and
exports shared helpers for `AuthM5KSlotHCost`:
- `totalCost ≤ stepCostBudget S b`,
- `totalQueries ≤ primQueryBudget S b`,
- `CostedReduction.size ≤ reductionSizeBudget + 2^12 * bits (stepCostBudget S b)`,
- `GRedBlockBounded S b ℓ`,
- `CostBoundedByKind authQueryKind (authKindCounts b) (stepCostBudgetSplit S b (b.q_ro + b.q_roRoot))`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotCost

open _root_.SignalPqxdh (Setup QueryBudget AuthQuery)
open _root_.SignalPqxdh.Costed (authCodec)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface msgKeyPrfOracle PSamp B)
open _root_.SignalPqxdh.Security (stepCostBudget stepCostBudgetSplit primQueryBudget GRedBlockBounded
  authQueryKind authKindCounts authPrimIfacePrimQueryWeight authChalIfacePrimQueryWeight samplerZeroQueryWeight)
open _root_.ReductionDsl (Ty Var Expr Comp Iface CostedReduction pqAtomicSig pqAtomicOps
  pqAtomicSamplers_sizeHonest PB bits reductionSizeBudget)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (AtomicIface aiAuthPrim aiPrfMk embedTy
  exprLitSize compLitSize samplerZeroQueryWeight_eq tlAuthPrim tlPrfMk sampR64W r64W)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open AuthCoreK (AuthKindFuels aNoneAtomicE authQueryAtomicTy authRecvQAtomicTy authRespAtomicTy authSendQAtomicTy roBothAvlTy)
open AuthM5KBase (RSM5 authM5StateTy m5RecvSchedResTy preparedM5RecvTy)
open AuthM5KSlot (evalSlotRecvSchedPreKC evalSlotTargetForgedPrimKC m5SlotMetaTy m5SlotResLegTy
  m5SlotShadowStTy prfCkRecv1KeyKindProg prfCkRecvKindFinishC prfCkRecvKindHandleC prfCkRecvKindInitC
  prfMkRecv1KeyKindProg prfMkRecvKindFinishC prfMkRecvKindHandleC prfMkRecvKindInitC slotBaseArmChalC
  slotBaseArmPrimC slotRoArmC slotRoRootArmC slotSyncMetaC smUpd)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (PT Ext v boolOr bindV letV caseOptV
  liftPrimComp primW primWS mkPrimW mkWS drKeyTy sendQTy recvQTy aNone cost_letC queries_letC)
open PqAstSpecs (comp_cost_eq_astW comp_queries_eq_astW comp_size_eq_astM comp_lit_le_astM v_cost v_size v_litSize)

set_option allowUnsafeReducibility true in
attribute [local implicit_reducible]
  _root_.SignalPqxdh.LegacyCosted.pqChalIface
  _root_.SignalPqxdh.LegacyCosted.pqPrimIface
  _root_.SignalPqxdh.LegacyCosted.pqSamplers

/-! ## Section 1: Shared Re-exports & Budget Helpers -/

theorem tlPrfMk_mkPrimW {Γ : List (Ty pqAtomicSig)}
    (g : _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface.Tag)
    (e : Expr pqAtomicOps Γ (embedTy (_root_.SignalPqxdh.LegacyCosted.pqPrfMkIface.dom g))) :
    (tlPrfMk.mapQuery g e).queries authChalIfacePrimQueryWeight (fun _ => 0) ≤ (fun | .inl _ => 1 | .inr _ => 0) g :=
  PqAstSpecs.tlPrfMk_mkPrimW g e

theorem sampR64W_tlPrfMk (s : PSamp) : sampR64W tlPrfMk.hsmp s = r64W s := by
  cases s <;> rfl

/-- Unwrapped payload type of `m5SlotRecvPreTy`: `(schedRes, (meta', targetDrKey?))`. -/
abbrev slotPreTy : PT := .prod m5RecvSchedResTy (.prod m5SlotMetaTy (.opt drKeyTy))

theorem stepCostBudget_ge_lead (S : Setup) (b : QueryBudget) :
    498016 * b.q_total ^ 2 + 996032 * b.q_total + 498016 +
        32768 * (b.q_total * min b.q_total S.N_dh) + 32768 * min b.q_total S.N_dh +
        1024 * Nat.log 2 S.N_sess_tot + 2048 * (min b.q_total S.N_dh) ^ 2 ≤
      stepCostBudget S b :=
  PqAstSpecs.stepCostBudget_ge_lead S b

theorem ofBudget_slot_size_bits (S : Setup) (b : QueryBudget) :
    let F := AuthKindFuels.ofBudget S b
    let B := bits (stepCostBudget S b)
    bits F.K_on ≤ B ∧ bits F.K_ro ≤ B ∧ bits (min b.q_total S.N_recv_tot) ≤ B ∧
      bits (min F.K_on S.N_dh) ≤ B ∧ bits (avlHeightCap F.K_cap) ≤ B := by
  rcases PqAstSpecs.ofBudget_size_bits_m5 S b with ⟨hkon, hkro, _, hmdh, havl⟩
  exact ⟨hkon, hkro, (_root_.ReductionDsl.bits_mono (Nat.min_le_left b.q_total S.N_recv_tot)).trans
    (PqAstSpecs.bits_le_bits_stepCostBudget S b (by omega)), hmdh, havl⟩

/-! ## Section 2: `pqxdhOps` Block Bounds via `PqAstSpecs` + `auto_ast` -/

theorem evalSlotRecvSchedPreKC_bounds (K_on K_ro : ℕ)
    {Γ₁ Γ₂ Γ₃ Δ : List PT} (mst : Var Γ₁ authM5StateTy) (metaV : Var Γ₂ m5SlotMetaTy) (p : Var Γ₃ preparedM5RecvTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (evalSlotRecvSchedPreKC K_on K_ro mst metaV p (Δ := Δ)).cost ≤ 68500 + K_on * 400 + K_ro * 650 ∧
    (evalSlotRecvSchedPreKC K_on K_ro mst metaV p (Δ := Δ)).queries (fun _ => 0) (sampR64W rfl) = 0 ∧
    (evalSlotRecvSchedPreKC K_on K_ro mst metaV p (Δ := Δ)).queries (fun _ => 1) (fun _ => 0) ≤ 5 ∧
    (evalSlotRecvSchedPreKC K_on K_ro mst metaV p (Δ := Δ)).size ≤ 3600 + 4 * bits K_on + 6 * bits K_ro ∧
    compLitSize (evalSlotRecvSchedPreKC K_on K_ro mst metaV p (Δ := Δ)) ≤ 150 := by
  refine ⟨?_, ?_, ?_, ?_, (comp_lit_le_astM _).trans (by auto_ast)⟩
  · rw [comp_cost_eq_astW]
    auto_ast
  · rw [comp_queries_eq_astW]
    auto_ast
  · rw [comp_queries_eq_astW]
    auto_ast
  · rw [comp_size_eq_astM]
    auto_ast

theorem evalSlotTargetForgedPrimKC_bounds {Γ : List PT}
    (mkSeed : Expr pqxdhOps Γ (B 32)) (drKey : Expr pqxdhOps Γ drKeyTy)
    (p : Expr pqxdhOps Γ preparedM5RecvTy) :
    (evalSlotTargetForgedPrimKC mkSeed drKey p).cost ≤ mkSeed.cost + drKey.cost + p.cost + 50000 ∧
    (evalSlotTargetForgedPrimKC mkSeed drKey p).queries (fun _ => 0) (sampR64W rfl) = 0 ∧
    (evalSlotTargetForgedPrimKC mkSeed drKey p).queries (fun _ => 1) (fun _ => 0) ≤ 3 ∧
    (evalSlotTargetForgedPrimKC mkSeed drKey p).size ≤ mkSeed.size + drKey.size + p.size + 100 ∧
    compLitSize (evalSlotTargetForgedPrimKC mkSeed drKey p) =
      exprLitSize mkSeed + exprLitSize drKey + exprLitSize p := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [comp_cost_eq_astW, PqAstSpecs.expr_cost_eq_astW pqPrimIface mkSeed,
      PqAstSpecs.expr_cost_eq_astW pqPrimIface drKey, PqAstSpecs.expr_cost_eq_astW pqPrimIface p]
    auto_ast
  · rw [comp_queries_eq_astW]
    auto_ast
  · rw [comp_queries_eq_astW]
    auto_ast
  · rw [comp_size_eq_astM, PqAstSpecs.expr_size_eq_astM pqPrimIface mkSeed,
      PqAstSpecs.expr_size_eq_astM pqPrimIface drKey, PqAstSpecs.expr_size_eq_astM pqPrimIface p]
    auto_ast
  · simp [evalSlotTargetForgedPrimKC, letV, bindV, caseOptV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.isSomeE,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim, AuthM5KBase.pmrAd, AuthM5KBase.pmrMsg,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkmPqRatchetMsg, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkmAeadCt,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, compLitSize, exprLitSize, v]
    omega

/-- Bounds for `evalSlotTargetForgedPrimKC` applied to context variables (shared with `AuthM5KSlotHCost`). -/
theorem evalSlotTargetForgedPrimKC_var_bounds {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (meta' : Var Γ₁ m5SlotMetaTy) (dk : Var Γ₂ drKeyTy) (p : Var Γ₃ preparedM5RecvTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    let c := evalSlotTargetForgedPrimKC (Γ := Δ) (AuthM5KSlot.smMkSeed (v meta')) (v dk) (v p)
    c.cost ≤ 50020 ∧ c.queries (fun _ => 0) (sampR64W rfl) = 0 ∧
    c.queries (fun _ => 1) (fun _ => 0) ≤ 3 ∧ c.size ≤ 120 ∧ compLitSize c ≤ 10 := by
  rcases evalSlotTargetForgedPrimKC_bounds (Γ := Δ) (AuthM5KSlot.smMkSeed (v meta')) (v dk) (v p) with ⟨hC, hR, hP, hS, hL⟩
  have hE : (AuthM5KSlot.smMkSeed (v meta') : Expr pqxdhOps Δ _).cost + (v dk : Expr pqxdhOps Δ _).cost + (v p : Expr pqxdhOps Δ _).cost ≤ 20 ∧
      (AuthM5KSlot.smMkSeed (v meta') : Expr pqxdhOps Δ _).size + (v dk : Expr pqxdhOps Δ _).size + (v p : Expr pqxdhOps Δ _).size ≤ 20 ∧
      exprLitSize (AuthM5KSlot.smMkSeed (v meta') : Expr pqxdhOps Δ _) + exprLitSize (v dk : Expr pqxdhOps Δ _) + exprLitSize (v p : Expr pqxdhOps Δ _) = 0 := by
    simp only [Expr.cost, Expr.size, exprLitSize, v_cost, v_size, v_litSize]
    decide
  exact ⟨by omega, hR, hP, by omega, by omega⟩

/-- Bounds for `evalSlotTargetForgedChalKC` applied to context variables (shared with `AuthM5KSlotHCost`). -/
theorem evalSlotTargetForgedChalKC_var_bounds {Γ₁ Γ₂ Δ : List PT}
    (dk : Var Γ₁ drKeyTy) (p : Var Γ₂ preparedM5RecvTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    let c := AuthM5KSlot.evalSlotTargetForgedChalKC (Γ := Δ) (v dk) (v p)
    c.cost ≤ 50020 ∧ c.queries (fun _ => 0) (sampR64W tlPrfMk.hsmp) = 0 ∧
    c.queries (fun (g : _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface.Tag) => match g with | .inl _ => 1 | .inr _ => 0) (fun _ => 0) ≤ 2 ∧
    c.size ≤ 120 ∧ compLitSize c ≤ 10 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have _hL := @PqAstSpecs.astW_cost_liftPrimComp msgKeyPrfOracle
    rw [comp_cost_eq_astW]
    auto_ast
  · have _hL := @PqAstSpecs.astW_q_liftPrimComp msgKeyPrfOracle (fun _ => 0) (sampR64W tlPrfMk.hsmp)
    rw [comp_queries_eq_astW]
    auto_ast
  · have _hL := @PqAstSpecs.astW_q_liftPrimComp msgKeyPrfOracle mkPrimW mkWS
    rw [comp_queries_eq_astW]
    auto_ast
  · have _hL := @PqAstSpecs.astM_size_liftPrimComp msgKeyPrfOracle
    rw [comp_size_eq_astM]
    auto_ast
  · have _hL := @PqAstSpecs.astM_lit_liftPrimComp msgKeyPrfOracle
    exact (comp_lit_le_astM _).trans (by auto_ast)

/-! ## Section 3: Atomic Wrapper Bounds (Exported for `AuthM5KSlotHCost`) -/

theorem slotSyncMetaC_cost_le {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (resE : Expr pqAtomicOps Γ (embedTy m5SlotResLegTy)) (roBothE : Expr pqAtomicOps Γ roBothAvlTy) :
    (slotSyncMetaC (I := I) cap resE roBothE).cost ≤ 8500 * bits cap + 2070 + resE.cost + roBothE.cost := by
  unfold slotSyncMetaC
  have h := AuthM5KBaseCost.syncM5ShadowRespC_cost_le (I := I) cap
    (Γ := .prod (embedTy m5SlotResLegTy) roBothAvlTy :: Γ) (.fst (.fst .v0)) (.snd .v0)
  simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v1] at h ⊢
  omega

theorem slotSyncMetaC_queries_zero {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (resE : Expr pqAtomicOps Γ (embedTy m5SlotResLegTy)) (roBothE : Expr pqAtomicOps Γ roBothAvlTy) :
    (slotSyncMetaC (I := I) cap resE roBothE).queries w ws = 0 := by
  simp [slotSyncMetaC, Comp.queries, AuthM5KBaseCost.syncM5ShadowRespC_queries_zero]

theorem slotSyncMetaC_size_le {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (resE : Expr pqAtomicOps Γ (embedTy m5SlotResLegTy)) (roBothE : Expr pqAtomicOps Γ roBothAvlTy) :
    (slotSyncMetaC (I := I) cap resE roBothE).size ≤ 3900 + 4 * bits (avlHeightCap cap) + resE.size + roBothE.size := by
  unfold slotSyncMetaC
  have h := AuthM5KBaseCost.syncM5ShadowRespC_size_le (I := I) cap
    (Γ := .prod (embedTy m5SlotResLegTy) roBothAvlTy :: Γ) (.fst (.fst .v0)) (.snd .v0)
  simp only [Comp.size, Expr.size, Expr.v0, Expr.v1] at h ⊢
  omega

theorem slotRoArmC_cost_le {ι : Type} {T : OracleSpec ι} (A : AtomicIface T) (cap : ℕ)
    {Γ : List (Ty pqAtomicSig)} :
    (slotRoArmC A cap (Γ := Γ)).cost ≤ 4420 * bits cap + 1570 := by
  unfold slotRoArmC
  have h := AuthM5KBaseCost.roM5ShadowArmC_cost_le A false cap (Γ := PB 192 :: m5SlotShadowStTy :: Γ) (.fst .v1) .v0
  simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2] at h ⊢
  omega

theorem slotRoArmC_queries_zero {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (w : A.toIface.Tag → ℕ) (cap : ℕ) {Γ : List (Ty pqAtomicSig)} :
    (slotRoArmC A cap (Γ := Γ)).queries w (fun _ => 0) = 0 := by
  simp [slotRoArmC, Comp.queries, AuthM5KBaseCost.roM5ShadowArmC_queries_zero]

theorem slotRoArmC_size_le {ι : Type} {T : OracleSpec ι} (A : AtomicIface T) (cap : ℕ)
    {Γ : List (Ty pqAtomicSig)} :
    (slotRoArmC A cap (Γ := Γ)).size ≤ 2400 + 2 * bits (avlHeightCap cap) := by
  unfold slotRoArmC
  have h := AuthM5KBaseCost.roM5ShadowArmC_size_le A false cap (Γ := PB 192 :: m5SlotShadowStTy :: Γ) (.fst .v1) .v0
  simp only [Comp.size, Expr.size, Expr.v0, Expr.v1, Expr.v2] at h ⊢
  omega

theorem slotRoRootArmC_cost_le {ι : Type} {T : OracleSpec ι} (A : AtomicIface T) (cap : ℕ)
    {Γ : List (Ty pqAtomicSig)} :
    (slotRoRootArmC A cap (Γ := Γ)).cost ≤ 4420 * bits cap + 1570 := by
  unfold slotRoRootArmC
  have hInner : (AtomicLift.mapExpr (AuthM5KBase.isTargetB2RootKeyE (Γ := [.opt AuthM5KBase.bKeyTy, B 32]) (.var .zero) (.var (.succ .zero)))).cost + 2 ≤ 140 := by
    decide
  have hR := AuthM5KBaseCost.roRootM5ShadowArmC_cost_le A false cap
    (Γ := .prod (PB 32) (PB 32) :: m5SlotShadowStTy :: Γ) (.fst .v1) .v0
  have hBits := _root_.ReductionDsl.one_le_bits cap
  simp only [AuthM5KSlot.isTargetB2RootKeyAtomE, AuthCoreK.liftExpr2, AuthM5KSlot.slotTargetKeyAtomE, AuthM5KSlot.slotConsNonB2AtomE,
    aNoneAtomicE, Comp.cost, Expr.cost, AtomicLift.exprRename_cost, Expr.v0, Expr.v1, Expr.v2] at hR ⊢
  omega

theorem slotRoRootArmC_queries_zero {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (w : A.toIface.Tag → ℕ) (cap : ℕ) {Γ : List (Ty pqAtomicSig)} :
    (slotRoRootArmC A cap (Γ := Γ)).queries w (fun _ => 0) = 0 := by
  simp [slotRoRootArmC, Comp.queries, AuthM5KBaseCost.roRootM5ShadowArmC_queries_zero]

theorem slotRoRootArmC_size_le {ι : Type} {T : OracleSpec ι} (A : AtomicIface T) (cap : ℕ)
    {Γ : List (Ty pqAtomicSig)} :
    (slotRoRootArmC A cap (Γ := Γ)).size ≤ 2600 + 2 * bits (avlHeightCap cap) := by
  unfold slotRoRootArmC
  have hInner : (AuthM5KBase.isTargetB2RootKeyE (Γ := [.opt AuthM5KBase.bKeyTy, B 32]) (.var .zero) (.var (.succ .zero))).size +
      exprLitSize (AuthM5KBase.isTargetB2RootKeyE (Γ := [.opt AuthM5KBase.bKeyTy, B 32]) (.var .zero) (.var (.succ .zero))) + 2 ≤ 60 := by
    decide
  have hR := AuthM5KBaseCost.roRootM5ShadowArmC_size_le A false cap
    (Γ := .prod (PB 32) (PB 32) :: m5SlotShadowStTy :: Γ) (.fst .v1) .v0
  simp only [AuthM5KSlot.isTargetB2RootKeyAtomE, AuthCoreK.liftExpr2, AuthM5KSlot.slotTargetKeyAtomE, AuthM5KSlot.slotConsNonB2AtomE,
    aNoneAtomicE, Comp.size, Expr.size, AtomicLift.exprRename_size, AtomicLift.mapExpr_size, Expr.v0, Expr.v1, Expr.v2] at hR ⊢
  omega

theorem slotBaseArmPrimC_bounds {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
    {Γ : List (Ty pqAtomicSig)} {B R Q S0 L0 : ℕ}
    (hc : (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] _)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] _)).cost ≤ B)
    (hr : (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] _)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] _)).queries (fun _ => 0) (sampR64W rfl) ≤ R)
    (hq : (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] _)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] _)).queries (fun _ => 1) (fun _ => 0) ≤ Q)
    (hs : (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] _)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] _)).size ≤ S0 ∧
      compLitSize (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] _)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] _)) ≤ L0) :
    (slotBaseArmPrimC step (Γ := Γ)).cost ≤ (3 * B + 78 * R + 80) / 2 ∧
    (slotBaseArmPrimC step (Γ := Γ)).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q ∧
    (slotBaseArmPrimC step (Γ := Γ)).size ≤ 10 * S0 + L0 + 160 := by
  let body := letV (I := pqPrimIface) (Γ := [.prod authM5StateTy arg])
    (.fst (.var .zero)) fun mst => letV (.snd (.var (.succ .zero))) fun x => step mst x
  have hmC := AuthM5KBaseCost.liftM5Comp1_cost_two_mul_le tlAuthPrim body (Γ := embedTy arg :: m5SlotShadowStTy :: Γ) (.pair (.fst (.fst .v1)) .v0)
  have hmQ := AuthM5KBaseCost.liftM5Comp1_queries_le tlAuthPrim primW primWS authPrimIfacePrimQueryWeight AtomicLift.tlAuthPrim_primW body
    (Γ := embedTy arg :: m5SlotShadowStTy :: Γ) (.pair (.fst (.fst .v1)) .v0)
  have hmS := AuthM5KBaseCost.liftM5Comp1_size_le tlAuthPrim AtomicLift.tlAuthPrim_sizeLe body (Γ := embedTy arg :: m5SlotShadowStTy :: Γ) (.pair (.fst (.fst .v1)) .v0)
  unfold slotBaseArmPrimC
  refine ⟨?_, ?_, ?_⟩
  · simp only [body, letV, cost_letC, queries_letC, Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2] at hmC ⊢
    omega
  · simp only [body, letV, queries_letC, Comp.queries, Nat.add_zero] at hmQ ⊢
    exact hmQ.trans hq
  · simp only [body, letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      Comp.size, Expr.size, compLitSize, exprLitSize, Expr.v0, Expr.v1, Expr.v2] at hmS ⊢
    omega

theorem slotBaseArmChalC_bounds {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
    {Γ : List (Ty pqAtomicSig)} {B R Q S0 L0 : ℕ}
    (hc : (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] _)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] _)).cost ≤ B)
    (hr : (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] _)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] _)).queries (fun _ => 0) (sampR64W rfl) ≤ R)
    (hq : (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] _)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] _)).queries (fun _ => 1) (fun _ => 0) ≤ Q)
    (hs : (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] _)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] _)).size ≤ S0 ∧
      compLitSize (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] _)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] _)) ≤ L0) :
    (slotBaseArmChalC step (Γ := Γ)).cost ≤ (3 * B + 78 * R + 80) / 2 ∧
    (slotBaseArmChalC step (Γ := Γ)).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q ∧
    (slotBaseArmChalC step (Γ := Γ)).size ≤ 10 * S0 + L0 + 180 := by
  let body := letV (I := pqPrimIface) (Γ := [.prod authM5StateTy arg])
    (.fst (.var .zero)) fun mst => letV (.snd (.var (.succ .zero))) fun x => step mst x
  have hmC := AuthM5KBaseCost.liftM5PrimChal1_cost_two_mul_le tlPrfMk body (Γ := embedTy arg :: m5SlotShadowStTy :: Γ) (.pair (.fst (.fst .v1)) .v0)
  have hmQ := AuthM5KBaseCost.liftM5PrimChal1_queries_le tlPrfMk mkPrimW mkWS authChalIfacePrimQueryWeight tlPrfMk_mkPrimW body
    (Γ := embedTy arg :: m5SlotShadowStTy :: Γ) (.pair (.fst (.fst .v1)) .v0)
  have hmS := AuthM5KBaseCost.liftM5PrimChal1_size_le tlPrfMk AtomicLift.tlPrfMk_sizeLe body (Γ := embedTy arg :: m5SlotShadowStTy :: Γ) (.pair (.fst (.fst .v1)) .v0)
  let retC : Comp pqAtomicOps aiPrfMk.toIface (embedTy RSM5 :: embedTy arg :: m5SlotShadowStTy :: Γ) _ :=
    .ret (.pair (.fst .v0) (.pair (.pair (.snd .v0) (.snd (.fst .v2))) (.snd .v2)))
  refine ⟨?_, ?_, ?_⟩
  · rw [show (slotBaseArmChalC step (Γ := Γ)).cost = (AuthM5KBase.liftM5PrimChal1 tlPrfMk body (.pair (.fst (.fst .v1)) .v0)).cost + retC.cost + 1 from rfl]
    simp only [body, retC, letV, cost_letC, queries_letC, Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2] at hmC ⊢
    omega
  · unfold slotBaseArmChalC
    simp only [body, letV, queries_letC, Comp.queries, Nat.add_zero] at hmQ ⊢
    exact hmQ.trans hq
  · rw [show (slotBaseArmChalC step (Γ := Γ)).size = (AuthM5KBase.liftM5PrimChal1 tlPrfMk body (.pair (.fst (.fst .v1)) .v0)).size + retC.size + 1 from rfl]
    simp only [body, retC, letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      Comp.size, Expr.size, compLitSize, exprLitSize, Expr.v0, Expr.v1, Expr.v2] at hmS ⊢
    omega

/-! ## Section 4: Unified Cross-File Helpers (Shared with `AuthM5KSlotHCost`) -/

/-- One-step `letV` transport for 5-tuple bounds (shared across KC & HC closures). -/
theorem letV_five_bounds {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {Γ : List PT} {a r : PT}
    {e : Expr pqxdhOps Γ a} {body : Comp pqxdhOps I (a :: Γ) r} {w : I.Tag → ℕ} {ws wsR : I.smp.Samp → ℕ}
    {BC Q S0 L0 : ℕ} (he : e.cost ≤ 5 ∧ e.size ≤ 5 ∧ exprLitSize e = 0)
    (h : body.cost ≤ BC ∧ body.queries (fun _ => 0) wsR = 0 ∧ body.queries w ws ≤ Q ∧ body.size ≤ S0 ∧ compLitSize body ≤ L0) :
    (letV e fun _ => body).cost ≤ BC + 7 ∧ (letV e fun _ => body).queries (fun _ => 0) wsR = 0 ∧
    (letV e fun _ => body).queries w ws ≤ Q ∧ (letV e fun _ => body).size ≤ S0 + 7 ∧ compLitSize (letV e fun _ => body) ≤ L0 := by
  refine ⟨?_, by simp only [letV, queries_letC, h.2.1], by simp only [letV, queries_letC, h.2.2.1], ?_, ?_⟩
  · simp only [letV, cost_letC]
    omega
  · simp only [letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.size]
    omega
  · simp only [letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, compLitSize]
    omega

/-- Shared send-skeleton bounds covering both `m5SlotSendKC` and hoisted `m5SlotSendHC`. -/
theorem slotSendBody_bounds {Γ₁ Γ₂ Γ₃ Δ : List PT} {outTy finTy : PT}
    (mst : Var Γ₁ authM5StateTy) (metaV : Var Γ₂ m5SlotMetaTy) (x : Var Γ₃ sendQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] (opk : Bool)
    (wrapRet : ∀ {Γ : List PT} [Ext Δ Γ], Expr pqxdhOps Γ m5SlotResLegTy → Expr pqxdhOps Γ outTy)
    (hWrapRet : ∀ {Γ : List PT} [Ext Δ Γ] (e : Expr pqxdhOps Γ m5SlotResLegTy),
      (wrapRet e).cost ≤ e.cost + 4 ∧ (wrapRet e).size ≤ e.size + 4 ∧ exprLitSize (wrapRet e) = exprLitSize e)
    (cPrep : Comp pqxdhOps pqPrimIface (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy :: Δ) (.opt AuthM5KBase.preparedM5SendTy))
    (cFin : Var (AuthM5KBase.preparedM5SendTy :: .opt AuthM5KBase.preparedM5SendTy :: _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy :: Δ) AuthM5KBase.preparedM5SendTy →
      Var (.list (B 32) :: AuthM5KBase.preparedM5SendTy :: .opt AuthM5KBase.preparedM5SendTy :: _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy :: Δ) (.list (B 32)) →
      Comp pqxdhOps pqPrimIface (.list (B 32) :: AuthM5KBase.preparedM5SendTy :: .opt AuthM5KBase.preparedM5SendTy :: _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy :: Δ) finTy)
    (ret4 : Var (finTy :: .list (B 32) :: AuthM5KBase.preparedM5SendTy :: .opt AuthM5KBase.preparedM5SendTy :: _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy :: Δ) finTy →
      Expr pqxdhOps (finTy :: .list (B 32) :: AuthM5KBase.preparedM5SendTy :: .opt AuthM5KBase.preparedM5SendTy :: _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy :: Δ) outTy)
    {B1 Q1 S1 L1 B2 Q2 S2 L2 : ℕ}
    (hP : cPrep.cost ≤ B1 ∧
      cPrep.queries (fun _ => 0) (sampR64W rfl) = 0 ∧
      cPrep.queries (fun _ => 1) (fun _ => 0) ≤ Q1 ∧
      cPrep.size ≤ S1 ∧
      compLitSize cPrep ≤ L1)
    (hF : (cFin .zero .zero).cost ≤ B2 ∧
      (cFin .zero .zero).queries (fun _ => 0) (sampR64W rfl) = 0 ∧
      (cFin .zero .zero).queries (fun _ => 1) (fun _ => 0) ≤ Q2 ∧
      (cFin .zero .zero).size ≤ S2 ∧
      compLitSize (cFin .zero .zero) ≤ L2)
    (hR4 : (ret4 .zero).cost ≤ 80 ∧ (ret4 .zero).size ≤ 80 ∧ exprLitSize (ret4 .zero) = 0) :
    let body : Comp pqxdhOps pqPrimIface Δ outTy :=
      letV (.fst (.snd (.snd (v x)))) fun bu =>
      .ite (if opk
        then .not (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.isSomeE
          (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbOpkB? (v bu)))
        else _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.isSomeE
          (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbOpkB? (v bu)))
        (.ret (wrapRet (.pair (.pair aNone (v mst)) (v metaV)))) <|
      bindV cPrep fun p? =>
      caseOptV (v p?) (.ret (wrapRet (.pair (.pair aNone (v mst)) (v metaV)))) fun p =>
      .ite (.and (.not (AuthM5KBase.pmsIsIdeal (v p)))
          (AuthM5KBase.isTargetB2RootKeyE (AuthM5KSlot.smTargetKey? (v metaV))
            (.fst (AuthM5KBase.pmsDrKey (v p)))))
        (.ret (wrapRet (.pair (.pair aNone (v mst)) (smUpd (v metaV) (halted := .bool true))))) <|
      letV (AuthM5KSlot.smNonB2 (v metaV)) fun nonB2 =>
      bindV (cFin p nonB2) fun r => .ret (ret4 r)
    body.cost ≤ B1 + B2 + 300 ∧
    body.queries (fun _ => 0) (sampR64W rfl) = 0 ∧
    body.queries (fun _ => 1) (fun _ => 0) ≤ Q1 + Q2 ∧
    body.size ≤ S1 + S2 + 300 ∧
    compLitSize body ≤ L1 + L2 + 10 := by
  intro body
  let Δp : List PT :=
    AuthM5KBase.preparedM5SendTy :: .opt AuthM5KBase.preparedM5SendTy ::
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy :: Δ
  have hW := fun {Γ : List PT} [Ext Δ Γ] (B : ℕ) (e : Expr pqxdhOps Γ m5SlotResLegTy)
      (he : e.cost ≤ B ∧ e.size ≤ B ∧ exprLitSize e = 0) =>
    (⟨(hWrapRet e).1.trans (by omega), (hWrapRet e).2.1.trans (by omega),
      (hWrapRet e).2.2.trans he.2.2⟩ :
      (wrapRet e).cost ≤ B + 4 ∧ (wrapRet e).size ≤ B + 4 ∧ exprLitSize (wrapRet e) = 0)
  have hW1 := hW (Γ := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy :: Δ)
    15 (.pair (.pair aNone (v mst)) (v metaV))
    (by simp [aNone, Expr.cost, Expr.size, exprLitSize, v_cost, v_size, v_litSize])
  have hW2 := hW
    (Γ := .opt AuthM5KBase.preparedM5SendTy ::
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy :: Δ)
    15 (.pair (.pair aNone (v mst)) (v metaV))
    (by simp [aNone, Expr.cost, Expr.size, exprLitSize, v_cost, v_size, v_litSize])
  have hW3 := hW (Γ := Δp) 65
    (.pair (.pair aNone (v mst)) (smUpd (v metaV) (halted := .bool true)))
    (by simp [aNone, Expr.cost, Expr.size, exprLitSize, v_cost, v_size, v_litSize])
  have hTkC := AuthM5KBaseCost.isTargetB2RootKeyE_cost (Γ := Δp)
    (AuthM5KSlot.smTargetKey? (v metaV)) (.fst (AuthM5KBase.pmsDrKey (v (.zero : Var Δp _))))
  have hTkS := AuthM5KBaseCost.isTargetB2RootKeyE_size_le (Γ := Δp)
    (AuthM5KSlot.smTargetKey? (v metaV)) (.fst (AuthM5KBase.pmsDrKey (v (.zero : Var Δp _))))
  have hMeta :
      (AuthM5KSlot.smNonB2 (v metaV) : Expr pqxdhOps Δp _).cost ≤ 10 ∧
      (AuthM5KSlot.smNonB2 (v metaV) : Expr pqxdhOps Δp _).size ≤ 10 ∧
      exprLitSize (AuthM5KSlot.smNonB2 (v metaV) : Expr pqxdhOps Δp _) = 0 ∧
      (AuthM5KSlot.smTargetKey? (v metaV) : Expr pqxdhOps Δp _).cost ≤ 10 ∧
      (AuthM5KSlot.smTargetKey? (v metaV) : Expr pqxdhOps Δp _).size ≤ 10 ∧
      exprLitSize (AuthM5KSlot.smTargetKey? (v metaV) : Expr pqxdhOps Δp _) = 0 := by
    simp [Expr.cost, Expr.size, exprLitSize, v_cost, v_size, v_litSize]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases opk <;> (
      simp only [body, Bool.false_eq_true, ↓reduceIte, letV, bindV, caseOptV, cost_letC,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.isSomeE,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbOpkB?,
        AuthM5KBase.pmsIsIdeal, AuthM5KBase.pmsDrKey, v_cost, Comp.cost, Expr.cost] at hTkC ⊢
      simp only [Nat.reduceAdd, add_max, max_add, max_le_iff]
      and_intros <;> omega)
  · cases opk <;> simp only [body, Bool.false_eq_true, ↓reduceIte, letV, bindV, caseOptV,
      queries_letC, Comp.queries, hP.2.1, hF.2.1, Nat.max_self, Nat.add_zero]
  · cases opk <;> (
      simp only [body, Bool.false_eq_true, ↓reduceIte, letV, bindV, caseOptV,
        queries_letC, Comp.queries]
      omega)
  · cases opk <;> (
      simp only [body, Bool.false_eq_true, ↓reduceIte, letV, bindV, caseOptV,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.isSomeE,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbOpkB?,
        AuthM5KBase.pmsIsIdeal, AuthM5KBase.pmsDrKey, v_size, Comp.size, Expr.size] at hTkS ⊢
      omega)
  · cases opk <;> (
      simp only [body, Bool.false_eq_true, ↓reduceIte, letV, bindV, caseOptV,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.isSomeE,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbOpkB?,
        AuthM5KBase.pmsIsIdeal, AuthM5KBase.pmsDrKey, v_litSize, compLitSize, exprLitSize] at hTkS ⊢
      omega)

/-- Shared `liftPrimComp` transport facts for `msgKeyPrfOracle` recv arms (shared with `AuthM5KSlotHCost`). -/
theorem slotRecvChalLift_facts :
    (∀ {Γ t} (c : Comp pqxdhOps pqPrimIface Γ t),
      (liftPrimComp (C := msgKeyPrfOracle) c).cost = c.cost) ∧
    (∀ {Γ t} (c : Comp pqxdhOps pqPrimIface Γ t),
      (liftPrimComp (C := msgKeyPrfOracle) c).queries (fun _ => 0) (sampR64W tlPrfMk.hsmp) =
        c.queries (fun _ => 0) (sampR64W rfl)) ∧
    (∀ {Γ t} (c : Comp pqxdhOps pqPrimIface Γ t),
      (liftPrimComp (C := msgKeyPrfOracle) c).queries
        (fun (g : _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface.Tag) =>
          match g with | .inl _ => 1 | .inr _ => 0) (fun _ => 0) =
        c.queries (fun _ => 1) (fun _ => 0)) ∧
    (∀ {Γ t} (c : Comp pqxdhOps pqPrimIface Γ t),
      (liftPrimComp (C := msgKeyPrfOracle) c).size = c.size) ∧
    (∀ {Γ t} (c : Comp pqxdhOps pqPrimIface Γ t),
      compLitSize (liftPrimComp (C := msgKeyPrfOracle) c) = compLitSize c) :=
  ⟨fun c => _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.cost_liftPrimComp c,
   fun c =>
     (AuthM5KBaseCost.liftPrimComp_queries (C := msgKeyPrfOracle)
       (fun _ => 0) (sampR64W tlPrfMk.hsmp) c).trans
       (congrArg (fun ws => c.queries (fun _ => 0) ws) (funext sampR64W_tlPrfMk)),
   fun c => (AuthM5KBaseCost.liftPrimComp_queries (C := msgKeyPrfOracle) mkPrimW mkWS c).trans rfl,
   fun c => AuthM5KBaseCost.liftPrimComp_size (C := msgKeyPrfOracle) c,
   fun c => AuthM5KBaseCost.liftPrimComp_litSize (C := msgKeyPrfOracle) c⟩

/-- Shared recv-skeleton bounds covering all four of `m5SlotRecv{Prim,Chal}{KC,HC}`. -/
theorem slotRecvBody_bounds {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    (w : I.Tag → ℕ) (ws wsR : I.smp.Samp → ℕ)
    (lift : ∀ {Γ : List PT} {t : PT}, Comp pqxdhOps pqPrimIface Γ t → Comp pqxdhOps I Γ t)
    (hLift :
      (∀ {Γ t} (c : Comp pqxdhOps pqPrimIface Γ t), (lift c).cost = c.cost) ∧
      (∀ {Γ t} (c : Comp pqxdhOps pqPrimIface Γ t),
        (lift c).queries (fun _ => 0) wsR = c.queries (fun _ => 0) (sampR64W rfl)) ∧
      (∀ {Γ t} (c : Comp pqxdhOps pqPrimIface Γ t),
        (lift c).queries w ws = c.queries (fun _ => 1) (fun _ => 0)) ∧
      (∀ {Γ t} (c : Comp pqxdhOps pqPrimIface Γ t), (lift c).size = c.size) ∧
      (∀ {Γ t} (c : Comp pqxdhOps pqPrimIface Γ t), compLitSize (lift c) = compLitSize c))
    (S : Setup) (K_on K_ro : ℕ) {Γ₁ Γ₂ Δ : List PT} {outTy : PT}
    (mst : Var Γ₁ authM5StateTy) (metaV : Var Γ₂ m5SlotMetaTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (wrapRet : ∀ {Γ : List PT} [Ext Δ Γ], Expr pqxdhOps Γ m5SlotResLegTy → Expr pqxdhOps Γ outTy)
    (hWrapRet : ∀ {Γ : List PT} [Ext Δ Γ] (e : Expr pqxdhOps Γ m5SlotResLegTy),
      (wrapRet e).cost ≤ e.cost + 4 ∧
      (wrapRet e).size ≤ e.size + 4 ∧
      exprLitSize (wrapRet e) = exprLitSize e)
    (c1 : Comp pqxdhOps pqPrimIface Δ (.opt preparedM5RecvTy))
    (c3 : Var (preparedM5RecvTy :: .opt preparedM5RecvTy :: Δ) preparedM5RecvTy →
      Var (m5SlotMetaTy :: m5RecvSchedResTy :: slotPreTy :: .opt slotPreTy ::
        preparedM5RecvTy :: .opt preparedM5RecvTy :: Δ) m5SlotMetaTy →
      Var (drKeyTy :: .opt drKeyTy :: m5SlotMetaTy :: m5RecvSchedResTy ::
        slotPreTy :: .opt slotPreTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: Δ) drKeyTy →
      Comp pqxdhOps I (drKeyTy :: .opt drKeyTy :: m5SlotMetaTy :: m5RecvSchedResTy ::
        slotPreTy :: .opt slotPreTy :: preparedM5RecvTy :: .opt preparedM5RecvTy :: Δ) .bool)
    {B1 Q1 S1 L1 Q3 : ℕ}
    (h1 : c1.cost ≤ B1 ∧
      c1.queries (fun _ => 0) (sampR64W rfl) = 0 ∧
      c1.queries (fun _ => 1) (fun _ => 0) ≤ Q1 ∧
      c1.size ≤ S1 ∧
      compLitSize c1 ≤ L1)
    (h3 : (c3 .zero .zero .zero).cost ≤ 50020 ∧
      (c3 .zero .zero .zero).queries (fun _ => 0) wsR = 0 ∧
      (c3 .zero .zero .zero).queries w ws ≤ Q3 ∧
      (c3 .zero .zero .zero).size ≤ 120 ∧
      compLitSize (c3 .zero .zero .zero) ≤ 10) :
    let body : Comp pqxdhOps I Δ outTy :=
      bindV (lift c1) fun p? =>
      caseOptV (v p?) (.ret (wrapRet (.pair (.pair aNone (v mst)) (v metaV)))) fun p =>
      bindV (lift (evalSlotRecvSchedPreKC K_on K_ro mst metaV p)) fun pre? =>
      caseOptV (v pre?)
        (.ret (wrapRet (.pair (.pair aNone (v mst)) (smUpd (v metaV) (halted := .bool true)))))
        fun pre =>
      letV (.fst (v pre)) fun schedRes =>
      letV (.fst (.snd (v pre))) fun meta' =>
      letV (.snd (.snd (v pre))) fun targetDk? =>
      bindV (caseOptV (v targetDk?) (.ret (.bool false)) fun dk => c3 p meta' dk) fun fS =>
      letV (AuthM5KBase.pmrTag (v p)) fun tag =>
      bindV (lift (AuthM5KBase.finishAuthM5RecvKC false S K_on tag (v schedRes))) fun fin =>
      .ret (wrapRet (.pair (v fin)
        (smUpd (v meta') (forged := boolOr (AuthM5KSlot.smForged (v meta')) (v fS)))))
    body.cost ≤ B1 + 119600 + K_on * 450 + min K_on S.N_dh * 20100 + K_ro * 650 ∧
    body.queries (fun _ => 0) wsR = 0 ∧
    body.queries w ws ≤ Q1 + 5 + Q3 + min K_on S.N_dh * 12 ∧
    body.size ≤ S1 + 6300 + 6 * bits K_on + 6 * bits (min K_on S.N_dh) + 6 * bits K_ro ∧
    compLitSize body ≤ L1 + 185 := by
  intro body
  rcases hLift with ⟨hLC, hLR, hLQ, hLS, hLL⟩
  let Δp : List PT := preparedM5RecvTy :: .opt preparedM5RecvTy :: Δ
  let Δm : List PT := m5SlotMetaTy :: m5RecvSchedResTy :: slotPreTy :: .opt slotPreTy :: Δp
  let Δt : List PT :=
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvFinishTagTy :: .bool :: .opt drKeyTy :: Δm
  have hW := fun {Γ : List PT} [Ext Δ Γ] (B : ℕ) (e : Expr pqxdhOps Γ m5SlotResLegTy)
      (he : e.cost ≤ B ∧ e.size ≤ B ∧ exprLitSize e = 0) =>
    (⟨(hWrapRet e).1.trans (by omega), (hWrapRet e).2.1.trans (by omega),
      (hWrapRet e).2.2.trans he.2.2⟩ :
      (wrapRet e).cost ≤ B + 4 ∧ (wrapRet e).size ≤ B + 4 ∧ exprLitSize (wrapRet e) = 0)
  have hW1 := hW (Γ := .opt preparedM5RecvTy :: Δ) 15 (.pair (.pair aNone (v mst)) (v metaV))
    (by simp [aNone, Expr.cost, Expr.size, exprLitSize, v_cost, v_size, v_litSize])
  have hW2 := hW (Γ := .opt slotPreTy :: Δp) 65
    (.pair (.pair aNone (v mst)) (smUpd (v metaV) (halted := .bool true)))
    (by simp [aNone, Expr.cost, Expr.size, exprLitSize, v_cost, v_size, v_litSize])
  have hW3 := hW (Γ := RSM5 :: Δt) 75
    (.pair (v (.zero : Var (RSM5 :: Δt) _))
      (smUpd (v (.zero : Var Δm _))
        (forged := boolOr (AuthM5KSlot.smForged (v (.zero : Var Δm _)))
          (v (.zero : Var (.bool :: .opt drKeyTy :: Δm) _)))))
    (by simp [AuthM5KSlot.smForged, boolOr, Expr.cost, Expr.size, exprLitSize,
      v_cost, v_size, v_litSize])
  rcases evalSlotRecvSchedPreKC_bounds K_on K_ro mst metaV (.zero : Var Δp _) (Δ := Δp) with
    ⟨h2C, h2R, h2P, h2S, h2L⟩
  have h4C := AuthM5KBaseCost.finishAuthM5RecvKC_cost_le false S K_on (Δ := Δt)
    (.zero : Var Δt _) (v (.zero : Var (m5RecvSchedResTy :: slotPreTy :: .opt slotPreTy :: Δp) _))
  have h4R := AuthM5KBaseCost.finishAuthM5RecvKC_r64_eq false S K_on (Δ := Δt)
    (.zero : Var Δt _) (v (.zero : Var (m5RecvSchedResTy :: slotPreTy :: .opt slotPreTy :: Δp) _))
  have h4P :
      (AuthM5KBase.finishAuthM5RecvKC false S K_on (Δ := Δt) (.zero : Var Δt _)
        (v (.zero : Var (m5RecvSchedResTy :: slotPreTy :: .opt slotPreTy :: Δp) _))).queries
        (fun _ => 1) (fun _ => 0) ≤ min K_on S.N_dh * 12 :=
    AuthM5KBaseCost.finishAuthM5RecvKC_prim_le false S K_on _ _
  have h4S := AuthM5KBaseCost.finishAuthM5RecvKC_size_le false S K_on (Δ := Δt)
    (.zero : Var Δt _) (v (.zero : Var (m5RecvSchedResTy :: slotPreTy :: .opt slotPreTy :: Δp) _))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [body, letV, bindV, caseOptV, cost_letC, hLC, AuthM5KBase.pmrTag,
      v_cost, Comp.cost, Expr.cost] at h2C h4C ⊢
    simp only [Nat.reduceAdd, add_max, max_add, max_le_iff]
    and_intros <;> omega
  · simp only [body, letV, bindV, caseOptV, queries_letC, Comp.queries,
      hLR, h1.2.1, h2R, h3.2.1, h4R, Nat.max_self, Nat.add_zero]
  · simp only [body, letV, bindV, caseOptV, queries_letC, Comp.queries, hLQ] at h1 h2P h3 h4P ⊢
    omega
  · simp only [body, letV, bindV, caseOptV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      hLS, AuthM5KBase.pmrTag, v_size, Comp.size, Expr.size] at h2S h4S ⊢
    omega
  · simp only [body, letV, bindV, caseOptV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      hLL, AuthM5KBase.pmrTag, v_litSize, compLitSize, exprLitSize] at h2L h4S ⊢
    omega

/-- Shared cost/query/size bounds for the `slotSyncMetaC cap .v0 (.snd (.fst .v2))` continuation. -/
theorem slotSyncMetaC_v0_v2_bounds {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} (w : I.Tag → ℕ) (S : Setup) (cap : ℕ) (qT : Ty pqAtomicSig) :
    let c := slotSyncMetaC (I := I) cap (Γ := [embedTy m5SlotResLegTy, qT, m5SlotShadowStTy, (authCodec S).Q]) .v0 (.snd (.fst .v2))
    c.cost ≤ 8500 * bits cap + 2074 ∧ c.queries w samplerZeroQueryWeight = 0 ∧ c.size ≤ 3904 + 4 * bits (avlHeightCap cap) := by
  refine ⟨(slotSyncMetaC_cost_le cap .v0 (.snd (.fst .v2))).trans ?_,
    slotSyncMetaC_queries_zero w samplerZeroQueryWeight cap .v0 (.snd (.fst .v2)),
    (slotSyncMetaC_size_le cap .v0 (.snd (.fst .v2))).trans ?_⟩
  · simp only [Expr.cost, Expr.v0, Expr.v2]
    omega
  · simp only [Expr.size, Expr.v0, Expr.v2]
    omega

/-- Unified pair-handler bounds covering BOTH `(prfCkRecvKindHandleC, prfMkRecvKindHandleC)`
    and hoisted `(prfCkRecvKindHandleCH, prfMkRecvKindHandleCH)` in one parametric proof. -/
theorem slotHandlePair_bounds (S : Setup) (F : AuthKindFuels) (stTy : Ty pqAtomicSig)
    (liftCtx : Ty pqAtomicSig → List (Ty pqAtomicSig)) (inS inR outTy : PT)
    (condE : Expr pqAtomicOps [stTy, (authCodec S).Q] .bool)
    (hCond : condE.cost ≤ 4 ∧ condE.size ≤ 4 ∧ ∀ s q, condE.costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤ 4)
    (wrapArm : ∀ {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} {a : Ty pqAtomicSig},
      Comp pqAtomicOps I [a, m5SlotShadowStTy, (authCodec S).Q] (.prod authRespAtomicTy m5SlotShadowStTy) →
      Comp pqAtomicOps I [a, stTy, (authCodec S).Q] (.prod authRespAtomicTy stTy))
    {ΔC : ℕ} (hΔ : ΔC ≤ 20)
    (hWrap : ∀ {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} {a : Ty pqAtomicSig}
      {arm : Comp pqAtomicOps I [a, m5SlotShadowStTy, (authCodec S).Q] (.prod authRespAtomicTy m5SlotShadowStTy)}
      {w : I.Tag → ℕ} {BC BQ BS : ℕ},
      arm.cost ≤ BC ∧ arm.queries w samplerZeroQueryWeight ≤ BQ ∧ arm.size ≤ BS →
      (wrapArm arm).cost ≤ BC + ΔC ∧ (wrapArm arm).queries w samplerZeroQueryWeight ≤ BQ ∧ (wrapArm arm).size ≤ BS + 20)
    (wrapSync : ∀ {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} {qT : Ty pqAtomicSig},
      Comp pqAtomicOps I (liftCtx qT) (embedTy outTy) →
      Comp pqAtomicOps I [qT, stTy, (authCodec S).Q] (.prod authRespAtomicTy stTy))
    (hSync : ∀ {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} {qT : Ty pqAtomicSig}
      {body : Comp pqAtomicOps I (liftCtx qT) (embedTy outTy)} {w : I.Tag → ℕ} {BC BQ BS : ℕ},
      body.cost ≤ BC ∧ body.queries w samplerZeroQueryWeight ≤ BQ ∧ body.size ≤ BS →
      (wrapSync body).cost ≤ BC + (8500 * bits F.K_cap + 2100) ∧
      (wrapSync body).queries w samplerZeroQueryWeight ≤ BQ ∧ (wrapSync body).size ≤ BS + (3950 + 4 * bits (avlHeightCap F.K_cap)))
    (argS : Expr pqAtomicOps (liftCtx authSendQAtomicTy) (embedTy inS))
    (argR : Expr pqAtomicOps (liftCtx authRecvQAtomicTy) (embedTy inR))
    (hArg : argS.cost ≤ 10 ∧ argS.size ≤ 10 ∧ argR.cost ≤ 10 ∧ argR.size ≤ 10)
    (cSend : Bool → Comp pqxdhOps pqPrimIface [inS] outTy) (cRecvP : Bool → Comp pqxdhOps pqPrimIface [inR] outTy)
    (cRecvC : Bool → Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface [inR] outTy)
    {BS0 QS0 SS0 LS0 BR0 QRP QRC SR0 LR0 B0 : ℕ}
    (hClosed : ∀ opk,
      ((cSend opk).cost ≤ BS0 ∧ (cSend opk).queries (fun _ => 0) (sampR64W rfl) = 0 ∧
        (cSend opk).queries (fun _ => 1) (fun _ => 0) ≤ QS0 ∧ (cSend opk).size ≤ SS0 ∧ compLitSize (cSend opk) ≤ LS0) ∧
      ((cRecvP opk).cost ≤ BR0 ∧ (cRecvP opk).queries (fun _ => 0) (sampR64W rfl) = 0 ∧
        (cRecvP opk).queries (fun _ => 1) (fun _ => 0) ≤ QRP ∧ (cRecvP opk).size ≤ SR0 ∧ compLitSize (cRecvP opk) ≤ LR0) ∧
      ((cRecvC opk).cost ≤ BR0 ∧ (cRecvC opk).queries (fun _ => 0) (sampR64W tlPrfMk.hsmp) = 0 ∧
        (cRecvC opk).queries (fun (g : _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface.Tag) => match g with | .inl _ => 1 | .inr _ => 0) (fun _ => 0) ≤ QRC ∧
        (cRecvC opk).size ≤ SR0 ∧ compLitSize (cRecvC opk) ≤ LR0))
    (hB0 : 20000 + 90 * F.K_on + (4420 * bits F.K_cap + 1600) ≤ B0 ∧
      (3 * BS0 + 24) / 2 + (8500 * bits F.K_cap + 2100) ≤ B0 ∧ (3 * BR0 + 24) / 2 + (8500 * bits F.K_cap + 2100) ≤ B0)
    (hQ : 4 ≤ QRP ∧ QS0 ≤ QRP ∧ 4 ≤ QRC ∧ QS0 ≤ QRC) :
    let BaseStep (arg : PT) := ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ], Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5
    let mkHdl {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
        (baseArm : ∀ {arg}, BaseStep arg → Comp pqAtomicOps A.toIface [embedTy arg, m5SlotShadowStTy, (authCodec S).Q] (.prod authRespAtomicTy m5SlotShadowStTy))
        (sendArm : Bool → Comp pqAtomicOps A.toIface [authSendQAtomicTy, stTy, (authCodec S).Q] (.prod authRespAtomicTy stTy))
        (recvArm : Bool → Comp pqAtomicOps A.toIface [authRecvQAtomicTy, stTy, (authCodec S).Q] (.prod authRespAtomicTy stTy)) :
        Comp pqAtomicOps A.toIface [stTy, (authCodec S).Q] (.prod authRespAtomicTy stTy) :=
      .ite condE (.ret (.pair aNoneAtomicE .v0))
        (AuthCoreK.dispatchAuthQ .v1
          (wrapArm (baseArm (fun mst u => AuthM5KBase.m5InitPrin1KeyB false F.K_on mst u)))
          (wrapArm (baseArm (fun mst u => AuthM5KBase.m5CorruptB false F.K_on mst u)))
          (wrapArm (baseArm (fun mst x => AuthM5KBase.m5GenSpkB false F.K_on mst x)))
          (wrapArm (baseArm (fun mst x => AuthM5KBase.m5GenOpkB false F.K_on mst x)))
          (sendArm true) (sendArm false) (recvArm true) (recvArm false)
          (wrapArm (slotRoArmC A F.K_cap)) (wrapArm (slotRoRootArmC A F.K_cap))
          (wrapArm (.ret (.pair aNoneAtomicE .v1)))
          (wrapArm (baseArm (fun mst sk => AuthM5KBase.m5RegisterB false mst sk))))
    let HdlBounds {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} (w : I.Tag → ℕ) (Q0 : ℕ)
        (hdl : Comp pqAtomicOps I [stTy, (authCodec S).Q] (.prod authRespAtomicTy stTy)) : Prop :=
      (∀ s q, authQueryKind q = 1 → hdl.costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤ 4420 * bits F.K_cap + 1650 + ΔC) ∧
      (∀ s q, authQueryKind q = 0 → hdl.costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤ B0 + 50) ∧
      hdl.cost ≤ B0 + 50 ∧ hdl.queries w samplerZeroQueryWeight ≤ Q0 ∧
      hdl.size ≤ 20 * SS0 + 2 * LS0 + 20 * SR0 + 2 * LR0 + 39550 + 60 * bits F.K_on + 20 * bits (avlHeightCap F.K_cap)
    HdlBounds authPrimIfacePrimQueryWeight QRP
      (mkHdl aiAuthPrim (fun step => slotBaseArmPrimC step) (fun opk => wrapSync (AuthM5KBase.liftM5Comp1 tlAuthPrim (cSend opk) argS))
        (fun opk => wrapSync (AuthM5KBase.liftM5Comp1 tlAuthPrim (cRecvP opk) argR))) ∧
    HdlBounds authChalIfacePrimQueryWeight QRC
      (mkHdl aiPrfMk (fun step => slotBaseArmChalC step) (fun opk => wrapSync (AuthM5KBase.liftM5PrimChal1 tlPrfMk (cSend opk) argS))
        (fun opk => wrapSync (AuthM5KBase.liftM5Comp1 tlPrfMk (cRecvC opk) argR))) := by
  intro BaseStep mkHdl HdlBounds
  rcases hCond with ⟨hCondC, hCondS, hCondAt⟩
  have hOne : ∀ {ι : Type} {T : OracleSpec ι} (A : AtomicIface T) (w : A.toIface.Tag → ℕ)
      (baseArm : ∀ {arg}, BaseStep arg → Comp pqAtomicOps A.toIface [embedTy arg, m5SlotShadowStTy, (authCodec S).Q] (.prod authRespAtomicTy m5SlotShadowStTy))
      (_ : ∀ {arg} (step : BaseStep arg) {B R Q S0 L0 : ℕ},
        let c := step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
          (.zero : Var [authM5StateTy, .prod authM5StateTy arg] _)
          (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] _)
        c.cost ≤ B →
        c.queries (fun _ => 0) (sampR64W rfl) ≤ R →
        c.queries (fun _ => 1) (fun _ => 0) ≤ Q →
        c.size ≤ S0 ∧ compLitSize c ≤ L0 →
        (baseArm step).cost ≤ (3 * B + 78 * R + 80) / 2 ∧
        (baseArm step).queries w samplerZeroQueryWeight ≤ Q ∧
        (baseArm step).size ≤ 10 * S0 + L0 + 180)
      (sendArm : Bool → Comp pqAtomicOps A.toIface [authSendQAtomicTy, stTy, (authCodec S).Q] (.prod authRespAtomicTy stTy))
      (recvArm : Bool → Comp pqAtomicOps A.toIface [authRecvQAtomicTy, stTy, (authCodec S).Q] (.prod authRespAtomicTy stTy)) {Q0 : ℕ},
      4 ≤ Q0 →
      (∀ opk, (sendArm opk).cost ≤ B0 ∧
        (sendArm opk).queries w samplerZeroQueryWeight ≤ Q0 ∧
        (sendArm opk).size ≤ 10 * SS0 + LS0 + 12 + (3950 + 4 * bits (avlHeightCap F.K_cap))) →
      (∀ opk, (recvArm opk).cost ≤ B0 ∧
        (recvArm opk).queries w samplerZeroQueryWeight ≤ Q0 ∧
        (recvArm opk).size ≤ 10 * SR0 + LR0 + 12 + (3950 + 4 * bits (avlHeightCap F.K_cap))) →
      HdlBounds w Q0 (mkHdl A baseArm sendArm recvArm) := by
    intro _ _ A w baseArm hBase sendArm recvArm Q0 hQ0 hSend hRecv
    have hB := fun {arg} (step : BaseStep arg) {B R Q S0 L0} hc hr hq hs =>
      hWrap (hBase (arg := arg) step (B := B) (R := R) (Q := Q) (S0 := S0) (L0 := L0) hc hr hq hs)
    rcases hB (fun mst u => AuthM5KBase.m5InitPrin1KeyB false F.K_on mst u)
      (AuthM5KBaseCost.m5InitPrin1KeyB_cost_le false F.K_on _ _)
      (by rw [AuthM5KBaseCost.m5InitPrin1KeyB_r64_eq])
      (AuthM5KBaseCost.m5InitPrin1KeyB_prim_le false F.K_on _ _)
      (AuthM5KBaseCost.m5InitPrin1KeyB_size_le false F.K_on _ _) with ⟨h1C, h1Q, h1S⟩
    rcases hB (fun mst u => AuthM5KBase.m5CorruptB false F.K_on mst u)
      (AuthM5KBaseCost.m5CorruptB_cost_le false F.K_on _ _)
      (by rw [AuthM5KBaseCost.m5CorruptB_r64_eq])
      (AuthM5KBaseCost.m5CorruptB_prim_eq false F.K_on _ _).le
      (AuthM5KBaseCost.m5CorruptB_size_le false F.K_on _ _) with ⟨h2C, h2Q, h2S⟩
    rcases hB (fun mst x => AuthM5KBase.m5GenSpkB false F.K_on mst x)
      (AuthM5KBaseCost.m5GenSpkB_cost_le false F.K_on _ _)
      (AuthM5KBaseCost.m5GenSpkB_r64_le false F.K_on _ _)
      (AuthM5KBaseCost.m5GenSpkB_prim_le false F.K_on _ _)
      (AuthM5KBaseCost.m5GenSpkB_size_le false F.K_on _ _) with ⟨h3C, h3Q, h3S⟩
    rcases hB (fun mst x => AuthM5KBase.m5GenOpkB false F.K_on mst x)
      (AuthM5KBaseCost.m5GenOpkB_cost_le false F.K_on _ _)
      (by rw [AuthM5KBaseCost.m5GenOpkB_r64_eq])
      (AuthM5KBaseCost.m5GenOpkB_prim_le false F.K_on _ _)
      (AuthM5KBaseCost.m5GenOpkB_size_le false F.K_on _ _) with ⟨h4C, h4Q, h4S⟩
    rcases hB (fun mst sk => AuthM5KBase.m5RegisterB false mst sk)
      (AuthM5KBaseCost.m5RegisterB_cost_le false _ _)
      (by rw [AuthM5KBaseCost.m5RegisterB_r64_eq])
      (AuthM5KBaseCost.m5RegisterB_prim_le false _ _)
      (AuthM5KBaseCost.m5RegisterB_size_le false _ _) with ⟨h12C, h12Q, h12S⟩
    rcases hWrap (arm := slotRoArmC A F.K_cap (Γ := [(authCodec S).Q])) (BQ := 0)
      ⟨slotRoArmC_cost_le A F.K_cap,
        samplerZeroQueryWeight_eq.symm ▸ (slotRoArmC_queries_zero A w F.K_cap).le,
        slotRoArmC_size_le A F.K_cap⟩ with ⟨hRoC, hRoQ, hRoS⟩
    rcases hWrap (arm := slotRoRootArmC A F.K_cap (Γ := [(authCodec S).Q])) (BQ := 0)
      ⟨slotRoRootArmC_cost_le A F.K_cap,
        samplerZeroQueryWeight_eq.symm ▸ (slotRoRootArmC_queries_zero A w F.K_cap).le,
        slotRoRootArmC_size_le A F.K_cap⟩ with ⟨hRtC, hRtQ, hRtS⟩
    rcases hWrap (arm := Comp.ret (I := A.toIface) (.pair aNoneAtomicE (Expr.v1 : Expr pqAtomicOps [.unit, m5SlotShadowStTy, (authCodec S).Q] _)))
      (BC := 20) (BQ := 0) (BS := 20) ⟨by simp [aNoneAtomicE, Comp.cost, Expr.cost, Expr.v1], by simp [Comp.queries], by simp [aNoneAtomicE, Comp.size, Expr.size, Expr.v1]⟩ with ⟨hRevC, hRevQ, hRevS⟩
    rcases And.intro (And.intro (hSend true) (hSend false)) (And.intro (hRecv true) (hRecv false)) with
      ⟨⟨⟨hSTC, hSTQ, hSTS⟩, ⟨hSFC, hSFQ, hSFS⟩⟩, ⟨⟨hRTC, hRTQ, hRTS⟩, ⟨hRFC, hRFQ, hRFS⟩⟩⟩
    have hHalt : (Comp.ret (I := A.toIface) (.pair aNoneAtomicE (Expr.v0 : Expr pqAtomicOps [stTy, (authCodec S).Q] _))).cost ≤ 20 ∧
        (Comp.ret (I := A.toIface) (.pair aNoneAtomicE (Expr.v0 : Expr pqAtomicOps [stTy, (authCodec S).Q] _))).size ≤ 20 := by
      simp [aNoneAtomicE, Comp.cost, Comp.size, Expr.cost, Expr.size, Expr.v0]
    have hCostAt : ∀ s q B (d : Comp pqAtomicOps A.toIface [stTy, (authCodec S).Q] (.prod authRespAtomicTy stTy)),
        20 ≤ B → d.costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤ B →
        (Comp.ite condE (.ret (.pair aNoneAtomicE .v0)) d).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤ B + 5 := fun s q B d hB hd => by
      simp only [Comp.costAt]
      have hCA := hCondAt s q
      split_ifs
      · simp only [aNoneAtomicE, Expr.costAt, Expr.v0]
        omega
      · omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro s q hk
      exact (hCostAt s q _ _ (by omega) (AuthCoreKCostBase.dispatchAuthQ_v1_costAt_kind1_le _ _ _ _ _ _ _ _ _ _ _ _ s q .nil
        (B₁ := 4420 * bits F.K_cap + 1570 + ΔC) hk hRoC hRtC)).trans (by omega)
    · intro s q hk
      exact (hCostAt s q _ _ (by omega) (AuthCoreKCostBase.dispatchAuthQ_v1_costAt_kind0_le _ _ _ _ _ _ _ _ _ _ _ _ s q .nil (B₀ := B0) hk
        (h1C.trans (by omega)) (h2C.trans (by omega)) (h3C.trans (by omega)) (h4C.trans (by omega))
        hSTC hSFC hRTC hRFC (hRevC.trans (by omega)) (h12C.trans (by omega)))).trans (by omega)
    · dsimp only [mkHdl]
      have hD := AuthCoreKCostBase.dispatchAuthQ_cost_le (I := A.toIface) (Expr.v1 : Expr pqAtomicOps [stTy, (authCodec S).Q] authQueryAtomicTy)
        _ _ _ _ (sendArm true) (sendArm false) (recvArm true) (recvArm false) _ _ _ _ (B := B0)
        (h1C.trans (by omega)) (h2C.trans (by omega)) (h3C.trans (by omega)) (h4C.trans (by omega))
        hSTC hSFC hRTC hRFC (hRoC.trans (by omega)) (hRtC.trans (by omega)) (hRevC.trans (by omega)) (h12C.trans (by omega))
      dsimp only [Expr.v1, Expr.cost] at hD
      exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add hCondC (Nat.max_le.mpr ⟨hHalt.1.trans (by omega), hD⟩)) 1) (by omega)
    · simp only [mkHdl, Comp.queries, Nat.zero_max]
      exact AuthCoreKCostBase.dispatchAuthQ_queries_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (h1Q.trans (by omega)) (h2Q.trans (by omega)) (h3Q.trans (by omega)) (h4Q.trans (by omega))
        hSTQ hSFQ hRTQ hRFQ (hRoQ.trans (Nat.zero_le _)) (hRtQ.trans (Nat.zero_le _)) (hRevQ.trans (Nat.zero_le _)) (h12Q.trans (by omega))
    · dsimp only [mkHdl]
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hCondS hHalt.2)
        (AuthCoreKCostBase.dispatchAuthQ_size_le (I := A.toIface) (qE := (Expr.v1 : Expr pqAtomicOps [stTy, (authCodec S).Q] authQueryAtomicTy))
          _ _ _ _ _ _ _ _ _ _ _ _)) 1) ?_
      dsimp only [Expr.v1, Expr.size] at hRevS ⊢
      omega
  have hL := fun {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} {qT : Ty pqAtomicSig}
      {body : Comp pqAtomicOps I (liftCtx qT) (embedTy outTy)} {w : I.Tag → ℕ} (B Q S0 L0 : ℕ)
      (hC : 2 * body.cost ≤ 3 * B + 24) (hQ' : body.queries w (fun _ => 0) ≤ Q) (hS : body.size ≤ 10 * S0 + L0 + 12)
      (hB : (3 * B + 24) / 2 + (8500 * bits F.K_cap + 2100) ≤ B0) =>
    let r := hSync (BC := (3 * B + 24) / 2) (BQ := Q) (BS := 10 * S0 + L0 + 12) ⟨by omega, samplerZeroQueryWeight_eq.symm ▸ hQ', hS⟩
    And.intro (r.1.trans hB) (And.intro r.2.1 r.2.2)
  constructor
  · refine hOne aiAuthPrim authPrimIfacePrimQueryWeight (fun step => slotBaseArmPrimC step)
      (fun {arg} step {_ _ _ _ _} hc hr hq hs => by
        rcases slotBaseArmPrimC_bounds step hc hr hq hs with ⟨h1, h2, h3⟩
        exact ⟨h1, h2, h3.trans (by omega)⟩) _ _ hQ.1
      (fun opk =>
        let h0 := (hClosed opk).1
        hL BS0 QRP SS0 LS0
          ((AuthM5KBaseCost.liftM5Comp1_cost_two_mul_le tlAuthPrim (cSend opk) argS).trans
            (by omega))
          ((AuthM5KBaseCost.liftM5Comp1_queries_le tlAuthPrim primW primWS
              authPrimIfacePrimQueryWeight AtomicLift.tlAuthPrim_primW (cSend opk) argS).trans
            (h0.2.2.1.trans hQ.2.1))
          ((AuthM5KBaseCost.liftM5Comp1_size_le tlAuthPrim AtomicLift.tlAuthPrim_sizeLe
              (cSend opk) argS).trans (by omega))
          hB0.2.1)
      (fun opk =>
        let h0 := (hClosed opk).2.1
        hL BR0 QRP SR0 LR0
          ((AuthM5KBaseCost.liftM5Comp1_cost_two_mul_le tlAuthPrim (cRecvP opk) argR).trans
            (by omega))
          ((AuthM5KBaseCost.liftM5Comp1_queries_le tlAuthPrim primW primWS
              authPrimIfacePrimQueryWeight AtomicLift.tlAuthPrim_primW (cRecvP opk) argR).trans
            h0.2.2.1)
          ((AuthM5KBaseCost.liftM5Comp1_size_le tlAuthPrim AtomicLift.tlAuthPrim_sizeLe
              (cRecvP opk) argR).trans (by omega))
          hB0.2.2)
  · refine hOne aiPrfMk authChalIfacePrimQueryWeight (fun step => slotBaseArmChalC step)
      (fun {arg} step {_ _ _ _ _} hc hr hq hs => slotBaseArmChalC_bounds step hc hr hq hs) _ _ hQ.2.2.1
      (fun opk =>
        let h0 := (hClosed opk).1
        hL BS0 QRC SS0 LS0
          ((AuthM5KBaseCost.liftM5PrimChal1_cost_two_mul_le tlPrfMk (cSend opk) argS).trans
            (by omega))
          ((AuthM5KBaseCost.liftM5PrimChal1_queries_le tlPrfMk mkPrimW mkWS
              authChalIfacePrimQueryWeight tlPrfMk_mkPrimW (cSend opk) argS).trans
            (h0.2.2.1.trans hQ.2.2.2))
          ((AuthM5KBaseCost.liftM5PrimChal1_size_le tlPrfMk AtomicLift.tlPrfMk_sizeLe
              (cSend opk) argS).trans (by omega))
          hB0.2.1)
      (fun opk =>
        let h0 := (hClosed opk).2.2
        hL BR0 QRC SR0 LR0
          ((AuthM5KBaseCost.liftM5Comp1_cost_two_mul_le tlPrfMk (cRecvC opk) argR).trans
            (by omega))
          ((AuthM5KBaseCost.liftM5Comp1_queries_le tlPrfMk mkPrimW mkWS
              authChalIfacePrimQueryWeight tlPrfMk_mkPrimW (cRecvC opk) argR).trans
            h0.2.2.1)
          ((AuthM5KBaseCost.liftM5Comp1_size_le tlPrfMk AtomicLift.tlPrfMk_sizeLe
              (cRecvC opk) argR).trans (by omega))
          hB0.2.2)

/-- Shared program-level budget bounds (`handle.cost`, `totalCost`, `totalQueries`, `size`)
    covering all four of `prf{Ck,Mk}Recv1KeyKindProg{,H}`. -/
theorem slotProg_core_bounds {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (S : Setup) (b : QueryBudget) {rIn aIn aOut out : Ty pqAtomicSig}
    (P : CostedReduction pqAtomicOps I (_root_.SignalPqxdh.authSpec S) (authCodec S) rIn aIn aOut out)
    (hU : I.uCost = 1) (w : I.Tag → ℕ)
    (hInitC : P.init.cost ≤ 1050 + 2 * Nat.log 2 S.N_sess_tot) (hInitQ : P.init.queries w samplerZeroQueryWeight = 0)
    (hInitS : P.init.size ≤ 2050 + 20 * bits (min b.q_total S.N_recv_tot))
    (hHandleC : let F := AuthKindFuels.ofBudget S b
      P.handle.cost ≤ 249000 + 5400 * F.K_on + 42300 * min F.K_on S.N_dh + 975 * F.K_ro + (8500 * bits F.K_cap + 2100))
    (hHandleQ : P.handle.queries w samplerZeroQueryWeight ≤ min (AuthKindFuels.ofBudget S b).K_on S.N_dh * 26 + 33)
    (hHandleS : let F := AuthKindFuels.ofBudget S b
      P.handle.size ≤ 352000 + 500 * bits F.K_on + 460 * bits (min F.K_on S.N_dh) + 160 * bits F.K_ro + 20 * bits (avlHeightCap F.K_cap))
    (hFinC : P.finish.cost ≤ 20) (hFinQ : P.finish.queries w samplerZeroQueryWeight = 0) (hFinS : P.finish.size ≤ 20) :
    P.handle.cost ≤ stepCostBudget S b ∧ P.totalCost b.q_total ≤ stepCostBudget S b ∧
    P.totalQueries w samplerZeroQueryWeight b.q_total ≤ primQueryBudget S b ∧
    P.size ≤ reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) := by
  rcases ofBudget_slot_size_bits S b with ⟨hkon, hkro, hrecv, hmdh, havl⟩
  set F := AuthKindFuels.ofBudget S b
  have hKon : F.K_on ≤ b.q_total := AuthKindFuels.K_on_le_q_total S b
  have hKro : F.K_ro ≤ b.q_total := AuthKindFuels.K_ro_le_q_total S b
  have hKdh : min F.K_on S.N_dh ≤ min b.q_total S.N_dh := by omega
  have hMinQ : min b.q_total S.N_dh ≤ b.q_total := Nat.min_le_left _ _
  have hCap : bits F.K_cap ≤ b.q_total + 3 := AuthCoreKCost.ofBudget_bits_K_cap_le S b
  have hq2 : b.q_total ≤ b.q_total ^ 2 := by nlinarith
  refine ⟨le_trans (by omega) (stepCostBudget_ge_lead S b), ?_, ?_, ?_⟩
  · dsimp only [CostedReduction.totalCost]
    have hCodec : (authCodec S).codecCost = 32 := rfl
    rw [hU, hCodec, Nat.max_eq_right (by omega)]
    have hStep : P.handle.cost + 32 ≤ 276700 + 57175 * b.q_total := by omega
    have hMul : b.q_total * (P.handle.cost + 32) ≤ 276700 * b.q_total + 57175 * b.q_total ^ 2 := by nlinarith only [hStep]
    exact le_trans (by omega) (stepCostBudget_ge_lead S b)
  · have hMin : min F.K_on S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
    dsimp only [CostedReduction.totalQueries]
    unfold primQueryBudget
    nlinarith only [hInitQ, hHandleQ, hFinQ, hMin]
  · refine AtomicLift.atomicSize_le_budget (C₀ := 360000) (C₁ := 1200) S b (by decide) (by decide) ?_
    dsimp only [CostedReduction.size]
    omega

/-! ## Section 5: Local Helpers for `ckRecv` and `mkRecv` -/

private theorem slotInitC_all (S : Setup) (b : QueryBudget) :
    let cCk := prfCkRecvKindInitC S b
    let cMk := prfMkRecvKindInitC S b
    (cCk.cost ≤ 1000 + 2 * Nat.log 2 S.N_sess_tot ∧ cCk.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight = 0 ∧
      cCk.size ≤ 2000 + 20 * bits (min b.q_total S.N_recv_tot)) ∧
    (cMk.cost ≤ 1000 + 2 * Nat.log 2 S.N_sess_tot ∧ cMk.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight = 0 ∧
      cMk.size ≤ 2000 + 20 * bits (min b.q_total S.N_recv_tot)) := by
  have hLog : bits (min b.q_total S.N_recv_tot) ≤ Nat.log 2 S.N_sess_tot + 1 := by
    refine Nat.add_le_add_right (Nat.log_mono_right ((Nat.min_le_right _ _).trans ?_)) 1
    unfold Setup.N_sess_tot
    omega
  have hInit : ∀ {ι : Type} {T : OracleSpec ι} {I₁ : Iface pqSig T} {A₂ : AtomicIface T}
      (tl : AtomicLift.TagLift I₁ A₂) (_ : tl.QuerySizeLe) (w₁ : I₁.Tag → ℕ) (ws₁ : I₁.smp.Samp → ℕ) (w₂ : A₂.Tag → ℕ)
      (_ : ∀ {Γ} (g : I₁.Tag) (e : Expr pqAtomicOps Γ (embedTy (I₁.dom g))), (tl.mapQuery g e).queries w₂ (fun _ => 0) ≤ w₁ g)
      {a : PT} (leg : Comp pqxdhOps I₁ [a] (.prod authM5StateTy m5SlotMetaTy)),
      (leg.cost ≤ 120 + bits (min b.q_total S.N_recv_tot) ∧ leg.queries (fun _ => 0) (sampR64W tl.hsmp) = 0 ∧
        leg.queries w₁ ws₁ = 0 ∧ leg.size ≤ 120 + 2 * bits (min b.q_total S.N_recv_tot) ∧ compLitSize leg = 0) →
      let c : Comp pqAtomicOps A₂.toIface [embedTy a] (.prod .unit m5SlotShadowStTy) :=
        .bind (AtomicLift.mapComp tl leg) (.ret (.pair .unit (.pair (.pair (.fst .v0) AuthCoreK.emptyRoBothAvlE) (.snd .v0))))
      c.cost ≤ 1000 + 2 * Nat.log 2 S.N_sess_tot ∧ c.queries w₂ samplerZeroQueryWeight = 0 ∧
      c.size ≤ 2000 + 20 * bits (min b.q_total S.N_recv_tot) := by
    intro _ _ _ _ tl htl w₁ ws₁ w₂ hPrim a leg ⟨hc, hr, hq, hs, hl⟩
    have hmC := AtomicLift.mapComp_cost_two_mul_le tl leg
    have hmS := AtomicLift.mapComp_size_le tl htl leg
    have heC := PqAstSpecs.emptyRoBothAvlE_cost_le (Γ := [embedTy (.prod authM5StateTy m5SlotMetaTy), embedTy a])
    have heS := PqAstSpecs.emptyRoBothAvlE_size_le (Γ := [embedTy (.prod authM5StateTy m5SlotMetaTy), embedTy a])
    refine ⟨?_, ?_, ?_⟩
    · simp only [Comp.cost, Expr.cost, Expr.v0]
      omega
    · simp only [Comp.queries, Nat.add_zero]
      rw [samplerZeroQueryWeight_eq]
      exact Nat.le_zero.mp ((AtomicLift.mapComp_queries_le tl w₁ ws₁ w₂ hPrim leg).trans (by omega))
    · simp only [Comp.size, Expr.size, Expr.v0]
      omega
  constructor
  · refine hInit tlAuthPrim AtomicLift.tlAuthPrim_sizeLe primW primWS authPrimIfacePrimQueryWeight AtomicLift.tlAuthPrim_primW
      (AuthM5KSlot.prfCkRecvInitLegC S b) ⟨?_, ?_, ?_, ?_, Nat.eq_zero_of_le_zero ((comp_lit_le_astM _).trans (by auto_ast))⟩
    · rw [comp_cost_eq_astW]
      auto_ast
    · rw [comp_queries_eq_astW]
      auto_ast
    · rw [comp_queries_eq_astW]
      auto_ast
    · rw [comp_size_eq_astM]
      auto_ast
  · refine hInit tlPrfMk AtomicLift.tlPrfMk_sizeLe mkPrimW mkWS authChalIfacePrimQueryWeight tlPrfMk_mkPrimW
      (AuthM5KSlot.prfMkRecvInitLegC S b) ⟨?_, ?_, ?_, ?_, Nat.eq_zero_of_le_zero ((comp_lit_le_astM _).trans (by auto_ast))⟩
    · rw [comp_cost_eq_astW]
      auto_ast
    · rw [comp_queries_eq_astW]
      auto_ast
    · rw [comp_queries_eq_astW]
      auto_ast
    · rw [comp_size_eq_astM]
      auto_ast

private theorem m5SlotClosedKC_bounds (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    let cS := AuthM5KSlot.m5SlotSendClosedKC S K_on K_ro opk
    let cP := AuthM5KSlot.m5SlotRecvPrimClosedKC S K_on K_ro opk
    let cC := AuthM5KSlot.m5SlotRecvChalClosedKC S K_on K_ro opk
    let BR := 153630 + K_on * 710 + min K_on S.N_dh * 28200 + K_ro * 650
    let SR := 7730 + 14 * bits K_on + 10 * bits (min K_on S.N_dh) + 6 * bits K_ro
    (cS.cost ≤ 130330 + K_on * 3600 + min K_on S.N_dh * 1900 + K_ro * 550 ∧
      cS.queries (fun _ => 0) (sampR64W rfl) = 0 ∧
      cS.queries (fun _ => 1) (fun _ => 0) ≤ min K_on S.N_dh * 20 + 18 ∧
      cS.size ≤ 4400 + 8 * bits K_on + 12 * bits (min K_on S.N_dh) + 2 * bits K_ro ∧
      compLitSize cS ≤ 170) ∧
    (cP.cost ≤ BR ∧
      cP.queries (fun _ => 0) (sampR64W rfl) = 0 ∧
      cP.queries (fun _ => 1) (fun _ => 0) ≤ min K_on S.N_dh * 26 + 19 ∧
      cP.size ≤ SR ∧
      compLitSize cP ≤ 285) ∧
    (cC.cost ≤ BR ∧
      cC.queries (fun _ => 0) (sampR64W tlPrfMk.hsmp) = 0 ∧
      cC.queries mkPrimW mkWS ≤ min K_on S.N_dh * 26 + 18 ∧
      cC.size ≤ SR ∧
      compLitSize cC ≤ 285) := by
  have hL3 := fun {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {a b c r : PT}
      {body : Comp pqxdhOps I [c, b, a, .prod (.prod a b) c] r}
      {w : I.Tag → ℕ} {ws wsR : I.smp.Samp → ℕ} {BC Q S0 L0 : ℕ}
      (h : body.cost ≤ BC ∧ body.queries (fun _ => 0) wsR = 0 ∧ body.queries w ws ≤ Q ∧
        body.size ≤ S0 ∧ compLitSize body ≤ L0) =>
    letV_five_bounds (e := .fst (.fst (.var .zero)))
        (by simp [Expr.cost, Expr.size, exprLitSize])
      (letV_five_bounds (e := .snd (.fst (.var (.succ .zero))))
          (by simp [Expr.cost, Expr.size, exprLitSize])
        (letV_five_bounds (e := .snd (.var (.succ (.succ .zero))))
            (by simp [Expr.cost, Expr.size, exprLitSize]) h))
  let inpT (c : PT) : PT := .prod (.prod authM5StateTy m5SlotMetaTy) c
  let Δc (c : PT) : List PT := [c, m5SlotMetaTy, authM5StateTy, inpT c]
  let vMst (c : PT) : Var [authM5StateTy, inpT c] authM5StateTy := .zero
  let vMeta (c : PT) : Var [m5SlotMetaTy, authM5StateTy, inpT c] m5SlotMetaTy := .zero
  let vQ (c : PT) : Var (Δc c) c := .zero
  rcases hL3 (slotSendBody_bounds (Δ := Δc sendQTy)
      (L1 := exprLitSize (.bool false : Expr pqxdhOps
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy :: Δc sendQTy) .bool) + 100)
      (L2 := 60)
      (vMst sendQTy) (vMeta sendQTy) (vQ sendQTy) opk
      (fun e => e) (fun _ => ⟨by omega, by omega, rfl⟩)
      (AuthM5KBase.prepareAuthM5SendKC false S K_on K_ro opk (.bool false)
        (vMst sendQTy) (vQ sendQTy))
      (fun p nonB2 => AuthM5KBase.finishUnifSendKC p (vMst sendQTy) nonB2)
      (fun r => .pair (.fst (v r)) (smUpd (v (vMeta sendQTy)) (nonB2 := .snd (v r))))
      ⟨AuthM5KBaseCost.prepareAuthM5SendKC_cost_le false S K_on K_ro opk _ (vMst sendQTy) (vQ sendQTy),
       AuthM5KBaseCost.prepareAuthM5SendKC_r64_eq false S K_on K_ro opk _ (vMst sendQTy) (vQ sendQTy),
       AuthM5KBaseCost.prepareAuthM5SendKC_prim_le false S K_on K_ro opk _ (vMst sendQTy) (vQ sendQTy),
       AuthM5KBaseCost.prepareAuthM5SendKC_size_le false S K_on K_ro opk _ (vMst sendQTy) (vQ sendQTy)⟩
      ⟨AuthM5KBaseCost.finishUnifSendKC_cost_le _ (vMst sendQTy) _,
       AuthM5KBaseCost.finishUnifSendKC_r64_eq _ (vMst sendQTy) _,
       AuthM5KBaseCost.finishUnifSendKC_prim_le _ (vMst sendQTy) _,
       AuthM5KBaseCost.finishUnifSendKC_size_le _ (vMst sendQTy) _⟩
      (by simp [Expr.cost, Expr.size, exprLitSize, v_cost, v_size, v_litSize])) with
    ⟨s1, s2, s3, s4, s5⟩
  simp only [Expr.cost, Expr.size, exprLitSize] at s1 s4 s5
  have h1R :=
    (⟨AuthM5KBaseCost.prepareAuthM5RecvKC_cost_le false S K_on opk (Δ := Δc recvQTy)
        (vMst recvQTy) (vQ recvQTy),
      AuthM5KBaseCost.prepareAuthM5RecvKC_r64_eq false S K_on opk (Δ := Δc recvQTy)
        (vMst recvQTy) (vQ recvQTy),
      AuthM5KBaseCost.prepareAuthM5RecvKC_prim_le false S K_on opk (Δ := Δc recvQTy)
        (vMst recvQTy) (vQ recvQTy),
      AuthM5KBaseCost.prepareAuthM5RecvKC_size_le false S K_on opk (Δ := Δc recvQTy)
        (vMst recvQTy) (vQ recvQTy)⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _)
  rcases hL3 (slotRecvBody_bounds primW primWS (sampR64W rfl) (fun c => c)
      ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
      S K_on K_ro (Δ := Δc recvQTy) (vMst recvQTy) (vMeta recvQTy)
      (fun e => e) (fun _ => ⟨by omega, by omega, rfl⟩)
      (AuthM5KBase.prepareAuthM5RecvKC false S K_on opk (vMst recvQTy) (vQ recvQTy))
      (fun p meta' dk =>
        evalSlotTargetForgedPrimKC (AuthM5KSlot.smMkSeed (v meta')) (v dk) (v p))
      h1R (evalSlotTargetForgedPrimKC_var_bounds .zero .zero .zero)) with ⟨p1, p2, p3, p4, p5⟩
  rcases hL3 (slotRecvBody_bounds mkPrimW mkWS (sampR64W tlPrfMk.hsmp)
      (liftPrimComp (C := msgKeyPrfOracle)) slotRecvChalLift_facts
      S K_on K_ro (Δ := Δc recvQTy) (vMst recvQTy) (vMeta recvQTy)
      (fun e => e) (fun _ => ⟨by omega, by omega, rfl⟩)
      (AuthM5KBase.prepareAuthM5RecvKC false S K_on opk (vMst recvQTy) (vQ recvQTy))
      (fun p _ dk => AuthM5KSlot.evalSlotTargetForgedChalKC (v dk) (v p))
      h1R (evalSlotTargetForgedChalKC_var_bounds .zero .zero)) with ⟨c1, c2, c3, c4, c5⟩
  exact ⟨⟨s1.trans (by omega), s2, s3.trans (by omega), s4.trans (by omega), s5.trans (by omega)⟩,
    ⟨p1.trans (by omega), p2, p3.trans (by omega), p4.trans (by omega), p5.trans (by omega)⟩,
    ⟨c1.trans (by omega), c2, c3.trans (by omega), c4.trans (by omega), c5.trans (by omega)⟩⟩

private theorem slotHandleKC_all (S : Setup) (F : AuthKindFuels) :
    let B :=
      232000 + 5400 * F.K_on + 42300 * min F.K_on S.N_dh + 975 * F.K_ro +
        (8500 * bits F.K_cap + 2100)
    let BS :=
      290000 + 500 * bits F.K_on + 440 * bits (min F.K_on S.N_dh) +
        160 * bits F.K_ro + 20 * bits (avlHeightCap F.K_cap)
    ((∀ s q, authQueryKind q = 1 →
        (prfCkRecvKindHandleC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
          4420 * bits F.K_cap + 1650) ∧
      (∀ s q, authQueryKind q = 0 →
        (prfCkRecvKindHandleC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤ B) ∧
      (prfCkRecvKindHandleC S F).cost ≤ B ∧
      (prfCkRecvKindHandleC S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
        min F.K_on S.N_dh * 26 + 19 ∧
      (prfCkRecvKindHandleC S F).size ≤ BS) ∧
    ((∀ s q, authQueryKind q = 1 →
        (prfMkRecvKindHandleC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
          4420 * bits F.K_cap + 1650) ∧
      (∀ s q, authQueryKind q = 0 →
        (prfMkRecvKindHandleC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤ B) ∧
      (prfMkRecvKindHandleC S F).cost ≤ B ∧
      (prfMkRecvKindHandleC S F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
        min F.K_on S.N_dh * 26 + 18 ∧
      (prfMkRecvKindHandleC S F).size ≤ BS) := by
  let B0 :=
    231950 + 5400 * F.K_on + 42300 * min F.K_on S.N_dh + 975 * F.K_ro +
      (8500 * bits F.K_cap + 2100)
  unfold prfCkRecvKindHandleC prfMkRecvKindHandleC
  rcases slotHandlePair_bounds S F m5SlotShadowStTy
      (fun qT => [qT, m5SlotShadowStTy, (authCodec S).Q])
      (.prod (.prod authM5StateTy m5SlotMetaTy) sendQTy)
      (.prod (.prod authM5StateTy m5SlotMetaTy) recvQTy)
      m5SlotResLegTy
      (AuthM5KSlot.slotHaltedAtomE .v0)
      ⟨by simp [Expr.cost, Expr.v0], by simp [Expr.size, Expr.v0],
        fun _ _ => by simp [Expr.costAt, Expr.v0]⟩
      (fun c => c) (ΔC := 0) (by omega) (fun h => ⟨h.1, h.2.1, h.2.2.trans (by omega)⟩)
      (fun body => .bind body (slotSyncMetaC F.K_cap .v0 (.snd (.fst .v2))))
      (fun {ι T I qT body w BC BQ BS} h => by
        rcases slotSyncMetaC_v0_v2_bounds (I := I) w S F.K_cap qT with ⟨hyC, hyQ, hyS⟩
        simp only [Comp.cost, Comp.queries, Comp.size]
        exact ⟨by omega, by omega, by omega⟩)
      (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0)
      (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0)
      (by simp [Expr.cost, Expr.size, Expr.v0, Expr.v1])
      (AuthM5KSlot.m5SlotSendClosedKC S F.K_on F.K_ro)
      (AuthM5KSlot.m5SlotRecvPrimClosedKC S F.K_on F.K_ro)
      (AuthM5KSlot.m5SlotRecvChalClosedKC S F.K_on F.K_ro)
      (B0 := B0) (m5SlotClosedKC_bounds S F.K_on F.K_ro) (by omega) (by omega)
    with ⟨⟨a1, a0, aC, aQ, aS⟩, ⟨b1, b0, bC, bQ, bS⟩⟩
  exact ⟨⟨a1, fun s q hk => (a0 s q hk).trans (by omega), aC.trans (by omega), aQ,
      aS.trans (by omega)⟩,
    ⟨b1, fun s q hk => (b0 s q hk).trans (by omega), bC.trans (by omega), bQ,
      bS.trans (by omega)⟩⟩

/-! ## Section 6: `prfCkRecv1KeyKindProg` & `prfMkRecv1KeyKindProg` Resource Bounds -/

theorem prfCkRecvKindInitC_cost_le (S : Setup) (b : QueryBudget) :
    (prfCkRecvKindInitC S b).cost ≤ 1000 + 2 * Nat.log 2 S.N_sess_tot :=
  (slotInitC_all S b).1.1

theorem prfCkRecvKindInitC_queries_prim_eq (S : Setup) (b : QueryBudget) :
    (prfCkRecvKindInitC S b).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight = 0 :=
  (slotInitC_all S b).1.2.1

theorem prfCkRecvKindInitC_size_le (S : Setup) (b : QueryBudget) :
    (prfCkRecvKindInitC S b).size ≤ 2000 + 20 * bits (min b.q_total S.N_recv_tot) :=
  (slotInitC_all S b).1.2.2

theorem prfCkRecvKindFinishC_cost_le : prfCkRecvKindFinishC.cost ≤ 10 := by
  simp [prfCkRecvKindFinishC, AuthM5KSlot.slotForgedAtomE, Comp.cost, Expr.cost, Expr.v0]

theorem prfCkRecvKindFinishC_queries_eq :
    prfCkRecvKindFinishC.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight = 0 := rfl

theorem prfCkRecvKindFinishC_size_le : prfCkRecvKindFinishC.size ≤ 10 := by
  simp [prfCkRecvKindFinishC, AuthM5KSlot.slotForgedAtomE, Comp.size, Expr.size, Expr.v0]

theorem prfCkRecvKindHandleC_costAt_kind1_le (S : Setup) (F : AuthKindFuels)
    (s : m5SlotShadowStTy.denote) (q : AuthQuery S) (hk : authQueryKind q = 1) :
    (prfCkRecvKindHandleC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤ 4420 * bits F.K_cap + 1650 :=
  (slotHandleKC_all S F).1.1 s q hk

theorem prfCkRecvKindHandleC_costAt_kind0_le (S : Setup) (F : AuthKindFuels)
    (s : m5SlotShadowStTy.denote) (q : AuthQuery S) (hk : authQueryKind q = 0) :
    (prfCkRecvKindHandleC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      232000 + 5400 * F.K_on + 42300 * min F.K_on S.N_dh + 975 * F.K_ro + (8500 * bits F.K_cap + 2100) :=
  (slotHandleKC_all S F).1.2.1 s q hk

theorem prfCkRecvKindHandleC_cost_le (S : Setup) (F : AuthKindFuels) :
    (prfCkRecvKindHandleC S F).cost ≤
      232000 + 5400 * F.K_on + 42300 * min F.K_on S.N_dh + 975 * F.K_ro + (8500 * bits F.K_cap + 2100) :=
  (slotHandleKC_all S F).1.2.2.1

theorem prfCkRecvKindHandleC_queries_prim_le (S : Setup) (F : AuthKindFuels) :
    (prfCkRecvKindHandleC S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ min F.K_on S.N_dh * 26 + 19 :=
  (slotHandleKC_all S F).1.2.2.2.1

theorem prfMkRecvKindInitC_cost_le (S : Setup) (b : QueryBudget) :
    (prfMkRecvKindInitC S b).cost ≤ 1000 + 2 * Nat.log 2 S.N_sess_tot :=
  (slotInitC_all S b).2.1

theorem prfMkRecvKindInitC_queries_prim_eq (S : Setup) (b : QueryBudget) :
    (prfMkRecvKindInitC S b).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight = 0 :=
  (slotInitC_all S b).2.2.1

theorem prfMkRecvKindInitC_size_le (S : Setup) (b : QueryBudget) :
    (prfMkRecvKindInitC S b).size ≤ 2000 + 20 * bits (min b.q_total S.N_recv_tot) :=
  (slotInitC_all S b).2.2.2

theorem prfMkRecvKindFinishC_cost_le : prfMkRecvKindFinishC.cost ≤ 10 := by
  simp [prfMkRecvKindFinishC, AuthM5KSlot.slotForgedAtomE, Comp.cost, Expr.cost, Expr.v0]

theorem prfMkRecvKindFinishC_queries_eq :
    prfMkRecvKindFinishC.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight = 0 := rfl

theorem prfMkRecvKindFinishC_size_le : prfMkRecvKindFinishC.size ≤ 10 := by
  simp [prfMkRecvKindFinishC, AuthM5KSlot.slotForgedAtomE, Comp.size, Expr.size, Expr.v0]

theorem prfMkRecvKindHandleC_costAt_kind1_le (S : Setup) (F : AuthKindFuels)
    (s : m5SlotShadowStTy.denote) (q : AuthQuery S) (hk : authQueryKind q = 1) :
    (prfMkRecvKindHandleC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤ 4420 * bits F.K_cap + 1650 :=
  (slotHandleKC_all S F).2.1 s q hk

theorem prfMkRecvKindHandleC_costAt_kind0_le (S : Setup) (F : AuthKindFuels)
    (s : m5SlotShadowStTy.denote) (q : AuthQuery S) (hk : authQueryKind q = 0) :
    (prfMkRecvKindHandleC S F).costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
      232000 + 5400 * F.K_on + 42300 * min F.K_on S.N_dh + 975 * F.K_ro + (8500 * bits F.K_cap + 2100) :=
  (slotHandleKC_all S F).2.2.1 s q hk

theorem prfMkRecvKindHandleC_cost_le (S : Setup) (F : AuthKindFuels) :
    (prfMkRecvKindHandleC S F).cost ≤
      232000 + 5400 * F.K_on + 42300 * min F.K_on S.N_dh + 975 * F.K_ro + (8500 * bits F.K_cap + 2100) :=
  (slotHandleKC_all S F).2.2.2.1

theorem prfMkRecvKindHandleC_queries_prim_le (S : Setup) (F : AuthKindFuels) :
    (prfMkRecvKindHandleC S F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ min F.K_on S.N_dh * 26 + 18 :=
  (slotHandleKC_all S F).2.2.2.2.1

private theorem slotProgKC_all (S : Setup) (b : QueryBudget) :
    let ck := prfCkRecv1KeyKindProg S b
    let mk := prfMkRecv1KeyKindProg S b
    let Smax := reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b)
    let splitB := stepCostBudgetSplit S b (b.q_ro + b.q_roRoot)
    (ck.size ≤ Smax ∧ ck.totalCost b.q_total ≤ stepCostBudget S b ∧
      ck.totalQueries authPrimIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤ primQueryBudget S b ∧
      ck.CostBoundedByKind authQueryKind (authKindCounts b) splitB) ∧
    (mk.size ≤ Smax ∧ mk.totalCost b.q_total ≤ stepCostBudget S b ∧
      mk.totalQueries authChalIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤ primQueryBudget S b ∧
      mk.CostBoundedByKind authQueryKind (authKindCounts b) splitB) := by
  let F := AuthKindFuels.ofBudget S b
  let B := 232000 + 5400 * F.K_on + 42300 * min F.K_on S.N_dh + 975 * F.K_ro + (8500 * bits F.K_cap + 2100)
  have hProg : ∀ {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
      {rIn aIn aOut out : Ty pqAtomicSig}
      (P : CostedReduction pqAtomicOps I (_root_.SignalPqxdh.authSpec S) (authCodec S) rIn aIn aOut out)
      (w : I.Tag → ℕ), I.uCost = 1 →
      (P.init.cost ≤ 1000 + 2 * Nat.log 2 S.N_sess_tot ∧
        P.init.queries w samplerZeroQueryWeight = 0 ∧
        P.init.size ≤ 2000 + 20 * bits (min b.q_total S.N_recv_tot)) →
      ((∀ s q, authQueryKind q = 1 →
          P.handle.costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤
            4420 * bits F.K_cap + 1650) ∧
        (∀ s q, authQueryKind q = 0 →
          P.handle.costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤ B) ∧
        P.handle.cost ≤ B ∧
        P.handle.queries w samplerZeroQueryWeight ≤ min F.K_on S.N_dh * 26 + 19 ∧
        P.handle.size ≤
          290000 + 500 * bits F.K_on + 440 * bits (min F.K_on S.N_dh) +
            160 * bits F.K_ro + 20 * bits (avlHeightCap F.K_cap)) →
      (P.finish.cost ≤ 10 ∧
        P.finish.queries w samplerZeroQueryWeight = 0 ∧
        P.finish.size ≤ 10) →
      P.size ≤ reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) ∧
      P.totalCost b.q_total ≤ stepCostBudget S b ∧
      P.totalQueries w samplerZeroQueryWeight b.q_total ≤ primQueryBudget S b ∧
      P.CostBoundedByKind authQueryKind (authKindCounts b)
        (stepCostBudgetSplit S b (b.q_ro + b.q_roRoot)) := by
    intro _ _ _ _ _ _ _ P w hU ⟨hIC, hIQ, hIS⟩ ⟨hK1, hK0, hHC, hHQ, hHS⟩ ⟨hFC, hFQ, hFS⟩
    dsimp only [B, F] at hHC hHQ hHS
    rcases slotProg_core_bounds S b P hU w (hIC.trans (by omega)) hIQ (hIS.trans (by omega))
      (hHC.trans (by omega)) (hHQ.trans (by omega)) (hHS.trans (by omega))
      (hFC.trans (by omega)) hFQ (hFS.trans (by omega)) with ⟨_, hTC, hQ, hS⟩
    refine ⟨hS, hTC, hQ, _root_.Computational.Proofs.ReductionDsl.KindedDispatch.costBoundedByKind_fin2_of_armCosts P authQueryKind (authKindCounts b) hK0 hK1 ?_⟩
    have hMdhOn : F.M_dh ≤ F.M_on := AuthCoreKCost.ofBudget_M_dh_le_M_on S b
    have hKro : F.K_ro ≤ F.M_off + F.M_on := AuthKindFuels.K_ro_le_sum S b
    have hAvl : F.M_off * (4420 * bits F.K_cap + 1750) + F.M_on * (8500 * bits F.K_cap + 2100) ≤
        2 ^ 13 * (F.M_off + F.M_on) * (bits F.K_cap + 4) + 924 * F.M_on ^ 2 + 308 * F.M_on :=
      AuthCoreKCostBase.avl_split_budget_le F.M_on F.M_off
    have hQ0 : authKindCounts b 0 = F.M_on := rfl
    have hQ1 : authKindCounts b 1 = F.M_off := rfl
    have hCodec : (authCodec S).codecCost = 32 := rfl
    dsimp only [B]
    rw [hQ0, hQ1, hU, hCodec, Nat.max_eq_right (by omega), Nat.max_eq_right (by omega),
      AuthKindFuels.min_K_on_N_dh S b, AuthKindFuels.K_on_eq_M_on S b]
    have hOn : F.M_on * (232000 + 5400 * F.M_on + 42300 * F.M_dh + 975 * F.K_ro + (8500 * bits F.K_cap + 2100) + 32) ≤
        F.M_on * (232032 + 15907 * F.M_on + 32768 * F.M_dh + 975 * F.M_off + (8500 * bits F.K_cap + 2100)) :=
      Nat.mul_le_mul_left F.M_on (by omega)
    have hOff : F.M_off * (4420 * bits F.K_cap + 1650 + 32) ≤ F.M_off * (4420 * bits F.K_cap + 1750) :=
      Nat.mul_le_mul_left F.M_off (by omega)
    refine le_trans ?_ (_root_.SignalPqxdh.Security.le_stepCostBudgetSplit_of_lead_le
      _root_.SignalPqxdh.Security.stepCostLead_floor_le _ _ _)
    change P.init.cost + F.M_on * (232000 + 5400 * F.M_on + 42300 * F.M_dh + 975 * F.K_ro + (8500 * bits F.K_cap + 2100) + 32) +
        F.M_off * (4420 * bits F.K_cap + 1650 + 32) + P.finish.cost ≤
      498016 * (F.M_on + 1) * (F.M_on + 1) + 2 ^ 15 * (F.M_on + 1) * (F.M_dh + F.M_sess) +
        2 ^ 10 * (F.M_on + F.M_off + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) +
        2 ^ 13 * (F.M_off + F.M_on) * (bits F.K_cap + 4) + 2 ^ 13 * F.M_off * F.M_on +
        2 ^ 11 * F.M_dh ^ 2 + 2 ^ 8 * F.M_dh * F.M_sess
    nlinarith only [hIC, hFC, hAvl, hOn, hOff, hMdhOn]
  rcases slotHandleKC_all S F with ⟨hCkH, hMk1, hMk0, hMkHC, hMkHQ, hMkHS⟩
  exact ⟨hProg (prfCkRecv1KeyKindProg S b) authPrimIfacePrimQueryWeight rfl (slotInitC_all S b).1 hCkH
      ⟨prfCkRecvKindFinishC_cost_le, prfCkRecvKindFinishC_queries_eq, prfCkRecvKindFinishC_size_le⟩,
    hProg (prfMkRecv1KeyKindProg S b) authChalIfacePrimQueryWeight rfl (slotInitC_all S b).2
      ⟨hMk1, hMk0, hMkHC, hMkHQ.trans (by omega), hMkHS⟩
      ⟨prfMkRecvKindFinishC_cost_le, prfMkRecvKindFinishC_queries_eq, prfMkRecvKindFinishC_size_le⟩⟩

theorem prfCkRecv1KeyKindProg_size_le (S : Setup) (b : QueryBudget) :
    (prfCkRecv1KeyKindProg S b).size ≤ reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) :=
  (slotProgKC_all S b).1.1

theorem prfCkRecv1KeyKindProg_totalCost_le_stepCostBudget (S : Setup) (b : QueryBudget) :
    (prfCkRecv1KeyKindProg S b).totalCost b.q_total ≤ stepCostBudget S b :=
  (slotProgKC_all S b).1.2.1

theorem prfCkRecv1KeyKindProg_q_prim (S : Setup) (b : QueryBudget) :
    (prfCkRecv1KeyKindProg S b).totalQueries authPrimIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤ primQueryBudget S b :=
  (slotProgKC_all S b).1.2.2.1

theorem prfCkRecv1KeyKindProg_blocks (S : Setup) (b : QueryBudget) (ℓ : Nat) :
    GRedBlockBounded S b ℓ (prfCkRecv1KeyKindProg S b) :=
  AtomicLift.gredBlockBounded_atomic_of_totalCost_le pqAtomicSamplers_sizeHonest
    AtomicLift.one_le_pqAuthPrimIface_qCost AtomicLift.one_le_pqAtomicSamplers_sCost S b ℓ (prfCkRecv1KeyKindProg S b)
    (prfCkRecv1KeyKindProg_totalCost_le_stepCostBudget S b) (prfCkRecv1KeyKindProg_size_le S b)
    (Computational.Proofs.SignalPqxdh.PqFixFacts.pqIoF_auth_prim S)
    (Computational.Proofs.SignalPqxdh.PqFixFacts.pqAtomicSamplers_fixHonest S b)
    (AuthM5KSlotFix.prfCkRecv1KeyKindProg_fix S b)

theorem prfCkRecv1KeyKindProg_costByKind (S : Setup) (b : QueryBudget) :
    (prfCkRecv1KeyKindProg S b).CostBoundedByKind authQueryKind (authKindCounts b)
      (stepCostBudgetSplit S b (b.q_ro + b.q_roRoot)) :=
  (slotProgKC_all S b).1.2.2.2

theorem prfMkRecv1KeyKindProg_size_le (S : Setup) (b : QueryBudget) :
    (prfMkRecv1KeyKindProg S b).size ≤ reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) :=
  (slotProgKC_all S b).2.1

theorem prfMkRecv1KeyKindProg_totalCost_le_stepCostBudget (S : Setup) (b : QueryBudget) :
    (prfMkRecv1KeyKindProg S b).totalCost b.q_total ≤ stepCostBudget S b :=
  (slotProgKC_all S b).2.2.1

theorem prfMkRecv1KeyKindProg_q_prim (S : Setup) (b : QueryBudget) :
    (prfMkRecv1KeyKindProg S b).totalQueries authChalIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤ primQueryBudget S b :=
  (slotProgKC_all S b).2.2.2.1

theorem prfMkRecv1KeyKindProg_blocks (S : Setup) (b : QueryBudget) (ℓ : Nat) :
    GRedBlockBounded S b ℓ (prfMkRecv1KeyKindProg S b) :=
  AtomicLift.gredBlockBounded_atomic_of_totalCost_le pqAtomicSamplers_sizeHonest
    (AtomicLift.one_le_pqAuthChalIface_qCost AtomicLift.one_le_msgKeyPrfOracle_qCost) AtomicLift.one_le_pqAtomicSamplers_sCost
    S b ℓ (prfMkRecv1KeyKindProg S b)
    (prfMkRecv1KeyKindProg_totalCost_le_stepCostBudget S b) (prfMkRecv1KeyKindProg_size_le S b)
    (Computational.Proofs.SignalPqxdh.PqFixFacts.pqIoF_auth_msgKeyPrf S)
    (Computational.Proofs.SignalPqxdh.PqFixFacts.pqAtomicSamplers_fixHonest S b)
    (AuthM5KSlotFix.prfMkRecv1KeyKindProg_fix S b)

theorem prfMkRecv1KeyKindProg_costByKind (S : Setup) (b : QueryBudget) :
    (prfMkRecv1KeyKindProg S b).CostBoundedByKind authQueryKind (authKindCounts b)
      (stepCostBudgetSplit S b (b.q_ro + b.q_roRoot)) :=
  (slotProgKC_all S b).2.2.2.2

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotCost
