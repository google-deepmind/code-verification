/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotH -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotCost -- proof-setup: allow-public-import
public import Computational.Specifications.Pqxdh.Security.BoundsNative -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.PqAstSpecs

/-!
# Cost, Query, and Size Bounds for Hoisted `ckRecv` and `mkRecv` (`AuthM5KSlotHCost`)

Exports step-cost, `stepCostBudgetRAM`, `primQueryBudget`, and `reductionSizeBudget` bounds for
both hoisted recv-side slot-PRF reductions `prfCkRecv1KeyKindProgH` and `prfMkRecv1KeyKindProgH`,
plus the per-arm RO cost bounds consumed by `SplitCost1Cert` and `PqMFAuthM5Prf*`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotHCost

open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.SignalPqxdh.Costed (authCodec)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps msgKeyPrfOracle)
open _root_.SignalPqxdh.Security (stepCostBudget stepCostBudgetRAM primQueryBudget
  authPrimIfacePrimQueryWeight authChalIfacePrimQueryWeight samplerZeroQueryWeight)
open _root_.ReductionDsl (Ty Var Expr Comp Iface pqAtomicSig bits reductionSizeBudget)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (AtomicIface tlPrfMk exprLitSize compLitSize sampR64W)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open AuthCoreK (AuthKindFuels)
open AuthM5KBase (authM5StateTy)
open AuthM5KBaseH (shA prepareAuthM5SendHC finishUnifSendHC prepareAuthM5RecvHC)
open AuthM5KSlot (m5SlotMetaTy m5SlotResLegTy m5SlotShadowStTy slotRoArmC slotRoRootArmC)
open AuthM5KSlotH (prfCkRecv1KeyKindProgH prfCkRecvKindFinishCH prfCkRecvKindHandleCH prfCkRecvKindInitCH
  prfMkRecv1KeyKindProgH prfMkRecvKindFinishCH prfMkRecvKindHandleCH prfMkRecvKindInitCH)
open AuthM5KSlotCost (letV_five_bounds slotProg_core_bounds slotRecvBody_bounds)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  PT v letV liftPrimComp primW primWS mkPrimW mkWS sendQTy recvQTy preKeyBundleTy idealShadowTy)
open PqAstSpecs (v_cost v_size v_litSize)

/-! ## Section 1: Re-exported Per-Arm RO Bounds -/

theorem slotRoArmC_cost_le {ι : Type} {T : OracleSpec ι} (A : AtomicIface T) (cap : ℕ)
    {Γ : List (Ty pqAtomicSig)} :
    (slotRoArmC A cap (Γ := Γ)).cost ≤ 4420 * bits cap + 1570 :=
  AuthM5KSlotCost.slotRoArmC_cost_le A cap

theorem slotRoRootArmC_cost_le {ι : Type} {T : OracleSpec ι} (A : AtomicIface T) (cap : ℕ)
    {Γ : List (Ty pqAtomicSig)} :
    (slotRoRootArmC A cap (Γ := Γ)).cost ≤ 4420 * bits cap + 1570 :=
  AuthM5KSlotCost.slotRoRootArmC_cost_le A cap

/-! ## Section 2: Shared Hoisted Block & Handler Helpers -/

private theorem m5SlotClosedHC_bounds (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    let cS := AuthM5KSlotH.m5SlotSendClosedHC S K_on K_ro opk
    let cP := AuthM5KSlotH.m5SlotRecvPrimClosedHC S K_on K_ro opk
    let cC := AuthM5KSlotH.m5SlotRecvChalClosedHC S K_on K_ro opk
    let BR := 153630 + K_on * 710 + min K_on S.N_dh * 28200 + K_ro * 650
    let SR := 8535 + 14 * bits K_on + 10 * bits (min K_on S.N_dh) + 6 * bits K_ro
    (cS.cost ≤ 138350 + K_on * 3600 + min K_on S.N_dh * 1400 + K_ro * 550 ∧
      cS.queries (fun _ => 0) (sampR64W rfl) = 0 ∧
      cS.queries (fun _ => 1) (fun _ => 0) ≤ min K_on S.N_dh * 9 + 33 ∧
      cS.size ≤ 6000 + 8 * bits K_on + 12 * bits (min K_on S.N_dh) + 2 * bits K_ro ∧
      compLitSize cS ≤ 170) ∧
    (cP.cost ≤ BR ∧
      cP.queries (fun _ => 0) (sampR64W rfl) = 0 ∧
      cP.queries (fun _ => 1) (fun _ => 0) ≤ min K_on S.N_dh * 23 + 33 ∧
      cP.size ≤ SR ∧
      compLitSize cP ≤ 285) ∧
    (cC.cost ≤ BR ∧
      cC.queries (fun _ => 0) (sampR64W tlPrfMk.hsmp) = 0 ∧
      cC.queries mkPrimW mkWS ≤ min K_on S.N_dh * 23 + 33 ∧
      cC.size ≤ SR ∧
      compLitSize cC ≤ 285) := by
  have hL4 : ∀ {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {a b c d r : PT}
      (body : let inp := .prod (.prod (.prod a b) c) d
        Var [a, inp] a → Var [b, a, inp] b → Var [c, b, a, inp] c → Var [d, c, b, a, inp] d →
        Comp pqxdhOps I [d, c, b, a, inp] r)
      {w : I.Tag → ℕ} {ws wsR : I.smp.Samp → ℕ} {BC Q S0 L0 : ℕ},
      let b0 := body .zero .zero .zero .zero
      (b0.cost ≤ BC ∧ b0.queries (fun _ => 0) wsR = 0 ∧ b0.queries w ws ≤ Q ∧
        b0.size ≤ S0 ∧ compLitSize b0 ≤ L0) →
      let t :=
        letV (.fst (.fst (.fst (.var .zero)))) fun v1 =>
        letV (.snd (.fst (.fst (.var (.succ .zero))))) fun v2 =>
        letV (.snd (.fst (.var (.succ (.succ .zero))))) fun v3 =>
        letV (.snd (.var (.succ (.succ (.succ .zero))))) fun v4 => body v1 v2 v3 v4
      t.cost ≤ BC + 28 ∧ t.queries (fun _ => 0) wsR = 0 ∧ t.queries w ws ≤ Q ∧
        t.size ≤ S0 + 28 ∧ compLitSize t ≤ L0 := by
    intro _ _ _ _ _ _ _ _ body _ _ _ _ _ _ _ b0 h
    exact letV_five_bounds (e := .fst (.fst (.fst (.var .zero))))
        (by simp [Expr.cost, Expr.size, exprLitSize])
      (letV_five_bounds (e := .snd (.fst (.fst (.var (.succ .zero)))))
          (by simp [Expr.cost, Expr.size, exprLitSize])
        (letV_five_bounds (e := .snd (.fst (.var (.succ (.succ .zero)))))
            (by simp [Expr.cost, Expr.size, exprLitSize])
          (letV_five_bounds (e := .snd (.var (.succ (.succ (.succ .zero)))))
              (by simp [Expr.cost, Expr.size, exprLitSize]) h)))
  let inpT (c : PT) : PT := .prod (.prod (.prod authM5StateTy m5SlotMetaTy) c) idealShadowTy
  let Δc (c : PT) : List PT := [idealShadowTy, c, m5SlotMetaTy, authM5StateTy, inpT c]
  let vMst (c : PT) : Var [authM5StateTy, inpT c] authM5StateTy := .zero
  let vMeta (c : PT) : Var [m5SlotMetaTy, authM5StateTy, inpT c] m5SlotMetaTy := .zero
  let vQ (c : PT) : Var [c, m5SlotMetaTy, authM5StateTy, inpT c] c := .zero
  let vSh (c : PT) : Var (Δc c) idealShadowTy := .zero
  rcases hL4 (fun mst metaV x sh => AuthM5KSlotH.m5SlotSendHC S K_on K_ro opk mst metaV x sh)
    (AuthM5KSlotCost.slotSendBody_bounds (Δ := Δc sendQTy)
      (L1 := exprLitSize (.bool false : Expr pqxdhOps (preKeyBundleTy :: Δc sendQTy) .bool) + 100)
      (L2 := 60)
      (vMst sendQTy) (vMeta sendQTy) (vQ sendQTy) opk
      (fun e => .pair e (v (vSh sendQTy)))
      (fun e => by simp [Expr.cost, Expr.size, exprLitSize, v_cost, v_size, v_litSize])
      (prepareAuthM5SendHC false S K_on K_ro opk (.bool false) (vMst sendQTy) (vQ sendQTy))
      (fun p nonB2 => finishUnifSendHC p (vMst sendQTy) nonB2 (vSh sendQTy))
      (fun r => .pair (.pair (.fst (.fst (v r)))
        (AuthM5KSlot.smUpd (v (vMeta sendQTy)) (nonB2 := .snd (.fst (v r))))) (.snd (v r)))
      ⟨AuthM5KBaseHCost.prepareAuthM5SendHC_cost_le false S K_on K_ro opk _ (vMst sendQTy) (vQ sendQTy),
       AuthM5KBaseHCost.prepareAuthM5SendHC_r64_eq false S K_on K_ro opk _ (vMst sendQTy) (vQ sendQTy),
       AuthM5KBaseHCost.prepareAuthM5SendHC_prim_le false S K_on K_ro opk _ (vMst sendQTy) (vQ sendQTy),
       AuthM5KBaseHCost.prepareAuthM5SendHC_size_le false S K_on K_ro opk _ (vMst sendQTy) (vQ sendQTy)⟩
      ⟨AuthM5KBaseHCost.finishUnifSendHC_cost_le _ (vMst sendQTy) _ (vSh sendQTy),
       AuthM5KBaseHCost.finishUnifSendHC_r64_eq _ (vMst sendQTy) _ (vSh sendQTy),
       AuthM5KBaseHCost.finishUnifSendHC_prim_le _ (vMst sendQTy) _ (vSh sendQTy),
       AuthM5KBaseHCost.finishUnifSendHC_size_le _ (vMst sendQTy) _ (vSh sendQTy)⟩
      (by simp [Expr.cost, Expr.size, exprLitSize, v_cost, v_size, v_litSize])) with
    ⟨s1, s2, s3, s4, s5⟩
  simp only [Expr.cost, Expr.size, exprLitSize] at s1 s4 s5
  have h1R :=
    (⟨AuthM5KBaseHCost.prepareAuthM5RecvHC_cost_le false S K_on opk (Δ := Δc recvQTy)
        (vMst recvQTy) (vQ recvQTy) (vSh recvQTy),
      AuthM5KBaseHCost.prepareAuthM5RecvHC_r64_eq false S K_on opk (Δ := Δc recvQTy)
        (vMst recvQTy) (vQ recvQTy) (vSh recvQTy),
      AuthM5KBaseHCost.prepareAuthM5RecvHC_prim_le false S K_on opk (Δ := Δc recvQTy)
        (vMst recvQTy) (vQ recvQTy) (vSh recvQTy),
      AuthM5KBaseHCost.prepareAuthM5RecvHC_size_le false S K_on opk (Δ := Δc recvQTy)
        (vMst recvQTy) (vQ recvQTy) (vSh recvQTy)⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _)
  rcases hL4 (fun mst metaV x sh => AuthM5KSlotH.m5SlotRecvPrimHC S K_on K_ro opk mst metaV x sh)
    (slotRecvBody_bounds primW primWS (sampR64W rfl) (fun c => c)
      ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
      S K_on K_ro (Δ := Δc recvQTy) (vMst recvQTy) (vMeta recvQTy)
      (fun e => .pair e (v (vSh recvQTy)))
      (fun e => by simp [Expr.cost, Expr.size, exprLitSize, v_cost, v_size, v_litSize])
      (prepareAuthM5RecvHC false S K_on opk (vMst recvQTy) (vQ recvQTy) (vSh recvQTy))
      (fun p meta' dk =>
        AuthM5KSlot.evalSlotTargetForgedPrimKC (AuthM5KSlot.smMkSeed (v meta')) (v dk) (v p))
      h1R (AuthM5KSlotCost.evalSlotTargetForgedPrimKC_var_bounds .zero .zero .zero)) with
    ⟨p1, p2, p3, p4, p5⟩
  rcases hL4 (fun mst metaV x sh => AuthM5KSlotH.m5SlotRecvChalHC S K_on K_ro opk mst metaV x sh)
    (slotRecvBody_bounds mkPrimW mkWS (sampR64W tlPrfMk.hsmp)
      (liftPrimComp (C := msgKeyPrfOracle)) AuthM5KSlotCost.slotRecvChalLift_facts
      S K_on K_ro (Δ := Δc recvQTy) (vMst recvQTy) (vMeta recvQTy)
      (fun e => .pair e (v (vSh recvQTy)))
      (fun e => by simp [Expr.cost, Expr.size, exprLitSize, v_cost, v_size, v_litSize])
      (prepareAuthM5RecvHC false S K_on opk (vMst recvQTy) (vQ recvQTy) (vSh recvQTy))
      (fun p _ dk => AuthM5KSlot.evalSlotTargetForgedChalKC (v dk) (v p))
      h1R (AuthM5KSlotCost.evalSlotTargetForgedChalKC_var_bounds .zero .zero)) with
    ⟨c1, c2, c3, c4, c5⟩
  exact ⟨⟨s1.trans (by omega), s2, s3.trans (by omega), s4.trans (by omega), s5.trans (by omega)⟩,
    ⟨p1.trans (by omega), p2, p3.trans (by omega), p4.trans (by omega), p5.trans (by omega)⟩,
    ⟨c1.trans (by omega), c2, c3.trans (by omega), c4.trans (by omega), c5.trans (by omega)⟩⟩

private theorem slotHandleHC_all (S : Setup) (F : AuthKindFuels) :
    let B :=
      249000 + 5400 * F.K_on + 42300 * min F.K_on S.N_dh + 975 * F.K_ro +
        (8500 * bits F.K_cap + 2100)
    let BS :=
      352000 + 500 * bits F.K_on + 460 * bits (min F.K_on S.N_dh) +
        160 * bits F.K_ro + 20 * bits (avlHeightCap F.K_cap)
    ((prfCkRecvKindHandleCH S F).cost ≤ B ∧
      (prfCkRecvKindHandleCH S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
        min F.K_on S.N_dh * 23 + 33 ∧
      (prfCkRecvKindHandleCH S F).size ≤ BS) ∧
    ((prfMkRecvKindHandleCH S F).cost ≤ B ∧
      (prfMkRecvKindHandleCH S F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
        min F.K_on S.N_dh * 23 + 33 ∧
      (prfMkRecvKindHandleCH S F).size ≤ BS) := by
  let B0 :=
    248950 + 5400 * F.K_on + 42300 * min F.K_on S.N_dh + 975 * F.K_ro +
      (8500 * bits F.K_cap + 2100)
  unfold prfCkRecvKindHandleCH prfMkRecvKindHandleCH
    AuthM5KSlotH.ckRecvArm_sendH AuthM5KSlotH.ckRecvArm_recvH
    AuthM5KSlotH.mkRecvArm_sendH AuthM5KSlotH.mkRecvArm_recvH
  rcases AuthM5KSlotCost.slotHandlePair_bounds S F AuthM5KSlotH.m5SlotShadowStHTy
      (fun qT => [qT, m5SlotShadowStTy, shA, (authCodec S).Q])
      (.prod (.prod (.prod authM5StateTy m5SlotMetaTy) sendQTy) idealShadowTy)
      (.prod (.prod (.prod authM5StateTy m5SlotMetaTy) recvQTy) idealShadowTy)
      (.prod m5SlotResLegTy idealShadowTy)
      (AuthM5KSlot.slotHaltedAtomE (.fst .v0))
      ⟨by simp [Expr.cost, Expr.v0], by simp [Expr.size, Expr.v0],
        fun _ _ => by simp [Expr.costAt, Expr.v0]⟩
      (fun c => AuthShadowWrapH.shadowArmC (sh := shA) c) (ΔC := 20) (by omega)
      (fun h => by
        rw [AuthShadowWrapHCost.shadowArmC_cost, AuthShadowWrapHCost.shadowArmC_queries,
          AuthShadowWrapHCost.shadowArmC_size]
        exact ⟨by omega, h.2.1, by omega⟩)
      (fun body =>
        AuthShadowWrapH.shadowBindC body (AuthM5KSlot.slotSyncMetaC F.K_cap .v0 (.snd (.fst .v2))))
      (fun {ι T I qT body w BC BQ BS} h => by
        rcases AuthM5KSlotCost.slotSyncMetaC_v0_v2_bounds (I := I) w S F.K_cap qT with
          ⟨hyC, hyQ, hyS⟩
        rw [AuthShadowWrapHCost.shadowBindC_cost, AuthShadowWrapHCost.shadowBindC_queries,
          AuthShadowWrapHCost.shadowBindC_size]
        exact ⟨by omega, by omega, by omega⟩)
      (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2)
      (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2)
      (by simp [Expr.cost, Expr.size, Expr.v0, Expr.v1, Expr.v2])
      (AuthM5KSlotH.m5SlotSendClosedHC S F.K_on F.K_ro)
      (AuthM5KSlotH.m5SlotRecvPrimClosedHC S F.K_on F.K_ro)
      (AuthM5KSlotH.m5SlotRecvChalClosedHC S F.K_on F.K_ro)
      (B0 := B0) (m5SlotClosedHC_bounds S F.K_on F.K_ro) (by omega) (by omega)
    with ⟨⟨_, _, aC, aQ, aS⟩, ⟨_, _, bC, bQ, bS⟩⟩
  exact ⟨⟨aC.trans (by omega), aQ, aS.trans (by omega)⟩,
    ⟨bC.trans (by omega), bQ, bS.trans (by omega)⟩⟩

/-! ## Section 3: `prfCkRecv1KeyKindProgH` & `prfMkRecv1KeyKindProgH` Bounds -/

theorem prfCkRecvKindInitCH_cost_le (S : Setup) (b : QueryBudget) :
    (prfCkRecvKindInitCH S b).cost ≤ 1050 + 2 * Nat.log 2 S.N_sess_tot := by
  simp only [prfCkRecvKindInitCH, AuthShadowWrapHCost.shadowInitC_cost, Expr.cost]
  linarith [AuthM5KSlotCost.prfCkRecvKindInitC_cost_le S b]

theorem prfCkRecvKindInitCH_queries_prim_eq (S : Setup) (b : QueryBudget) :
    (prfCkRecvKindInitCH S b).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight = 0 := by
  rw [prfCkRecvKindInitCH, AuthShadowWrapHCost.shadowInitC_queries, AuthM5KSlotCost.prfCkRecvKindInitC_queries_prim_eq]

theorem prfCkRecvKindInitCH_size_le (S : Setup) (b : QueryBudget) :
    (prfCkRecvKindInitCH S b).size ≤ 2050 + 20 * bits (min b.q_total S.N_recv_tot) := by
  simp only [prfCkRecvKindInitCH, AuthShadowWrapHCost.shadowInitC_size, Expr.size]
  linarith [AuthM5KSlotCost.prfCkRecvKindInitC_size_le S b]

theorem prfCkRecvKindFinishCH_cost_le : prfCkRecvKindFinishCH.cost ≤ 20 := by
  simp only [prfCkRecvKindFinishCH, AuthShadowWrapHCost.shadowFstC_cost]
  linarith [AuthM5KSlotCost.prfCkRecvKindFinishC_cost_le]

theorem prfCkRecvKindFinishCH_queries_eq :
    prfCkRecvKindFinishCH.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight = 0 := by
  rw [prfCkRecvKindFinishCH, AuthShadowWrapHCost.shadowFstC_queries, AuthM5KSlotCost.prfCkRecvKindFinishC_queries_eq]

theorem prfCkRecvKindFinishCH_size_le : prfCkRecvKindFinishCH.size ≤ 20 := by
  simp only [prfCkRecvKindFinishCH, AuthShadowWrapHCost.shadowFstC_size]
  linarith [AuthM5KSlotCost.prfCkRecvKindFinishC_size_le]

theorem prfCkRecvKindHandleCH_bounds (S : Setup) (F : AuthKindFuels) :
    (prfCkRecvKindHandleCH S F).cost ≤
      249000 + 5400 * F.K_on + 42300 * min F.K_on S.N_dh + 975 * F.K_ro + (8500 * bits F.K_cap + 2100) ∧
    (prfCkRecvKindHandleCH S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      min F.K_on S.N_dh * 23 + 33 ∧
    (prfCkRecvKindHandleCH S F).size ≤
      352000 + 500 * bits F.K_on + 460 * bits (min F.K_on S.N_dh) + 160 * bits F.K_ro +
        20 * bits (avlHeightCap F.K_cap) :=
  (slotHandleHC_all S F).1

theorem prfMkRecvKindInitCH_cost_le (S : Setup) (b : QueryBudget) :
    (prfMkRecvKindInitCH S b).cost ≤ 1050 + 2 * Nat.log 2 S.N_sess_tot := by
  simp only [prfMkRecvKindInitCH, AuthShadowWrapHCost.shadowInitC_cost, Expr.cost]
  linarith [AuthM5KSlotCost.prfMkRecvKindInitC_cost_le S b]

theorem prfMkRecvKindInitCH_queries_prim_eq (S : Setup) (b : QueryBudget) :
    (prfMkRecvKindInitCH S b).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight = 0 := by
  rw [prfMkRecvKindInitCH, AuthShadowWrapHCost.shadowInitC_queries, AuthM5KSlotCost.prfMkRecvKindInitC_queries_prim_eq]

theorem prfMkRecvKindInitCH_size_le (S : Setup) (b : QueryBudget) :
    (prfMkRecvKindInitCH S b).size ≤ 2050 + 20 * bits (min b.q_total S.N_recv_tot) := by
  simp only [prfMkRecvKindInitCH, AuthShadowWrapHCost.shadowInitC_size, Expr.size]
  linarith [AuthM5KSlotCost.prfMkRecvKindInitC_size_le S b]

theorem prfMkRecvKindFinishCH_cost_le : prfMkRecvKindFinishCH.cost ≤ 20 := by
  simp only [prfMkRecvKindFinishCH, AuthShadowWrapHCost.shadowFstC_cost]
  linarith [AuthM5KSlotCost.prfMkRecvKindFinishC_cost_le]

theorem prfMkRecvKindFinishCH_queries_eq :
    prfMkRecvKindFinishCH.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight = 0 := by
  rw [prfMkRecvKindFinishCH, AuthShadowWrapHCost.shadowFstC_queries, AuthM5KSlotCost.prfMkRecvKindFinishC_queries_eq]

theorem prfMkRecvKindFinishCH_size_le : prfMkRecvKindFinishCH.size ≤ 20 := by
  simp only [prfMkRecvKindFinishCH, AuthShadowWrapHCost.shadowFstC_size]
  linarith [AuthM5KSlotCost.prfMkRecvKindFinishC_size_le]

theorem prfMkRecvKindHandleCH_bounds (S : Setup) (F : AuthKindFuels) :
    (prfMkRecvKindHandleCH S F).cost ≤
      249000 + 5400 * F.K_on + 42300 * min F.K_on S.N_dh + 975 * F.K_ro + (8500 * bits F.K_cap + 2100) ∧
    (prfMkRecvKindHandleCH S F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      min F.K_on S.N_dh * 23 + 33 ∧
    (prfMkRecvKindHandleCH S F).size ≤
      352000 + 500 * bits F.K_on + 460 * bits (min F.K_on S.N_dh) + 160 * bits F.K_ro +
        20 * bits (avlHeightCap F.K_cap) :=
  (slotHandleHC_all S F).2

private theorem slotProgH_all (S : Setup) (b : QueryBudget) :
    let ck := prfCkRecv1KeyKindProgH S b
    let mk := prfMkRecv1KeyKindProgH S b
    let Smax := reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b)
    (ck.handle.cost ≤ stepCostBudgetRAM S b ∧ ck.totalCost b.q_total ≤ stepCostBudgetRAM S b ∧
      ck.totalQueries authPrimIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤ primQueryBudget S b ∧ ck.size ≤ Smax) ∧
    (mk.handle.cost ≤ stepCostBudgetRAM S b ∧ mk.totalCost b.q_total ≤ stepCostBudgetRAM S b ∧
      mk.totalQueries authChalIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤ primQueryBudget S b ∧ mk.size ≤ Smax) := by
  rcases slotHandleHC_all S (AuthKindFuels.ofBudget S b) with ⟨⟨hCkHC, hCkHQ, hCkHS⟩, ⟨hMkHC, hMkHQ, hMkHS⟩⟩
  exact ⟨slotProg_core_bounds S b (prfCkRecv1KeyKindProgH S b) rfl authPrimIfacePrimQueryWeight
      (prfCkRecvKindInitCH_cost_le S b) (prfCkRecvKindInitCH_queries_prim_eq S b) (prfCkRecvKindInitCH_size_le S b)
      hCkHC (hCkHQ.trans (by omega)) hCkHS
      prfCkRecvKindFinishCH_cost_le prfCkRecvKindFinishCH_queries_eq prfCkRecvKindFinishCH_size_le,
    slotProg_core_bounds S b (prfMkRecv1KeyKindProgH S b) rfl authChalIfacePrimQueryWeight
      (prfMkRecvKindInitCH_cost_le S b) (prfMkRecvKindInitCH_queries_prim_eq S b) (prfMkRecvKindInitCH_size_le S b)
      hMkHC (hMkHQ.trans (by omega)) hMkHS
      prfMkRecvKindFinishCH_cost_le prfMkRecvKindFinishCH_queries_eq prfMkRecvKindFinishCH_size_le⟩

theorem prfCkRecv1KeyKindProgH_handleCost_le_RAM (S : Setup) (b : QueryBudget) :
    (prfCkRecv1KeyKindProgH S b).handle.cost ≤ stepCostBudgetRAM S b :=
  (slotProgH_all S b).1.1

theorem prfCkRecv1KeyKindProgH_totalCost_le_RAM (S : Setup) (b : QueryBudget) :
    (prfCkRecv1KeyKindProgH S b).totalCost b.q_total ≤ stepCostBudgetRAM S b :=
  (slotProgH_all S b).1.2.1

theorem prfCkRecv1KeyKindProgH_q_prim (S : Setup) (b : QueryBudget) :
    (prfCkRecv1KeyKindProgH S b).totalQueries authPrimIfacePrimQueryWeight
      samplerZeroQueryWeight b.q_total ≤ primQueryBudget S b :=
  (slotProgH_all S b).1.2.2.1

theorem prfCkRecv1KeyKindProgH_size_le (S : Setup) (b : QueryBudget) :
    (prfCkRecv1KeyKindProgH S b).size ≤
      reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) :=
  (slotProgH_all S b).1.2.2.2

theorem prfMkRecv1KeyKindProgH_handleCost_le_RAM (S : Setup) (b : QueryBudget) :
    (prfMkRecv1KeyKindProgH S b).handle.cost ≤ stepCostBudgetRAM S b :=
  (slotProgH_all S b).2.1

theorem prfMkRecv1KeyKindProgH_totalCost_le_RAM (S : Setup) (b : QueryBudget) :
    (prfMkRecv1KeyKindProgH S b).totalCost b.q_total ≤ stepCostBudgetRAM S b :=
  (slotProgH_all S b).2.2.1

theorem prfMkRecv1KeyKindProgH_q_prim (S : Setup) (b : QueryBudget) :
    (prfMkRecv1KeyKindProgH S b).totalQueries authChalIfacePrimQueryWeight
      samplerZeroQueryWeight b.q_total ≤ primQueryBudget S b :=
  (slotProgH_all S b).2.2.2.1

theorem prfMkRecv1KeyKindProgH_size_le (S : Setup) (b : QueryBudget) :
    (prfMkRecv1KeyKindProgH S b).size ≤
      reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) :=
  (slotProgH_all S b).2.2.2.2

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotHCost
