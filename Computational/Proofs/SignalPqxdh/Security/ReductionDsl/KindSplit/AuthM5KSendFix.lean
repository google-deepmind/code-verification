/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.PqFixFacts -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.PqFixLift
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseFix
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvFix
import Computational.Proofs.WordRAM.Compile.LenAIRfl

/-!
# `allOpsE pqFixOkE` Closure for `prfCkSend1KeyKindProg` and `prfMkSend1KeyKindProg`

Proves `CostedReduction.allOpsE pqFixOkE = true` for both send-side Audit M5 reductions
(`prfCkSend1KeyKindProg_fix`, `prfMkSend1KeyKindProg_fix`), reusing `AuthM5KBaseFix`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendFix

open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.SignalPqxdh.LegacyCosted (pqxdhOps pqPrimIface)
open _root_.ReductionDsl (Ty Expr Comp CostedReduction pqAtomicSig pqAtomicOps)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (tlAuthPrim tlPrfMk aiAuthPrim aiPrfMk)
open _root_.Computational.Proofs.SignalPqxdh.PqFixFacts (pqFixOkE)
open _root_.Computational.Proofs.SignalPqxdh.PqFixLift (
  legFixOkE mapComp_allOpsE queryFixOk_tlAuthPrim queryFixOk_tlPrfMk)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels roBothAvlTy)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvFix (
  dispatchAuthQ_allOpsE_iff)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseFix (
  liftPrimComp_allOpsE_legFixOkE
  liftM5Comp1_allOpsE liftM5PrimChal1_allOpsE
  m5RoCacheE_allOpsE m5RootRoCacheE_allOpsE
  roM5ShadowArmC_allOpsE roRootM5ShadowArmC_allOpsE syncM5ShadowRespC_allOpsE syncRoBothC_allOpsE
  m5PersistPreparedSendE_legFixOkE finishAuthM5SendNoPE_legFixOkE
  prepareAuthM5SendKC_legFixOkE prepareAuthM5RecvKC_legFixOkE finishAuthM5RecvKC_legFixOkE
  evalMkSaltCacheKC_legFixOkE evalRecvScheduleG3_7KC_legFixOkE
  m5InitPrin1KeyB_legFixOkE m5CorruptB_legFixOkE m5GenSpkB_legFixOkE m5GenOpkB_legFixOkE
  m5RegisterB_legFixOkE finalizeAuthM5ClosedKC_legFixOkE)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend (
  sampleCkSendKC finishPreparedSendCkKC
  ckSendLegSendC ckSendLegRecvC ckSendInitDslK
  ckSendKindInitC syncCkSendShadowRespC ckSendBaseArmC
  ckSendArm_send ckSendArm_recv ckSendArm_roQuery ckSendArm_roRootQuery
  ckSendKindHandleC ckSendKindFinishC prfCkSend1KeyKindProg
  sampleCkG3_7KC sampleMkSendChalKC finishPreparedSendMkChalKC
  evalTypeAMkChalKC evalTypeARecvMkChalKC evalRecvScheduleMkChalKC
  mkSendLegSendC mkSendLegRecvC mkSendInitDslK
  mkSendKindInitC syncMkSendShadowRespC mkSendBaseArmC
  mkSendArm_send mkSendArm_recv mkSendArm_roQuery mkSendArm_roRootQuery
  mkSendKindHandleC mkSendKindFinishC prfMkSend1KeyKindProg)

local macro "close_sync_send" : tactic => `(tactic| (
  simp only [Comp.allOpsE, Expr.allOpsE, Expr.v0, Expr.v1, Expr.v2, Bool.and_eq_true]
  exact ⟨⟨trivial, trivial⟩, syncRoBothC_allOpsE _ _ _ _ (m5RoCacheE_allOpsE _ rfl) (m5RootRoCacheE_allOpsE _ rfl) rfl,
    ⟨trivial, trivial, trivial⟩⟩))

private theorem finishPreparedSendCkKC_legFixOkE {Γ₁ Γ₂ Γ₃ Δ : List _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.PT}
    (p : _root_.ReductionDsl.Var Γ₁ _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.preparedM5SendTy)
    (ckPair : _root_.ReductionDsl.Var Γ₂ (.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32)))
    (mst : _root_.ReductionDsl.Var Γ₃ _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.authM5StateTy)
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₃ Δ] :
    (finishPreparedSendCkKC p ckPair mst (Δ := Δ)).allOpsE legFixOkE = true := by
  unfold finishPreparedSendCkKC
  simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim,
    Comp.allOpsE, Expr.allOpsE, Bool.and_eq_true]
  and_intros
  all_goals first
    | exact m5PersistPreparedSendE_legFixOkE _ _ rfl rfl
    | exact finishAuthM5SendNoPE_legFixOkE _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    | rfl

private theorem ckSendLegSendC_legFixOkE (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    (ckSendLegSendC S K_on K_ro opk).allOpsE legFixOkE = true := by
  unfold ckSendLegSendC
  simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    Comp.allOpsE, Bool.and_eq_true]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl,
    prepareAuthM5SendKC_legFixOkE true S K_on K_ro opk _ _ _ rfl,
    rfl, rfl, rfl, finishPreparedSendCkKC_legFixOkE _ _ _, rfl⟩
  cases opk <;> rfl

private theorem ckSendLegRecvC_legFixOkE (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    (ckSendLegRecvC S K_on K_ro opk).allOpsE legFixOkE = true := by
  unfold ckSendLegRecvC
  simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    Comp.allOpsE, Bool.and_eq_true]
  exact ⟨rfl, rfl, prepareAuthM5RecvKC_legFixOkE true S K_on opk _ _, rfl, rfl,
    rfl, evalRecvScheduleG3_7KC_legFixOkE K_on K_ro _ _, rfl,
    finishAuthM5RecvKC_legFixOkE true S K_on _ _ rfl⟩

private theorem finishPreparedSendMkChalKC_legFixOkE {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.PT}
    (s : _root_.ReductionDsl.Var Γ₁ _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend.mkSendStTy)
    (p : _root_.ReductionDsl.Var Γ₂ _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.preparedM5SendTy)
    (mkSeed : _root_.ReductionDsl.Var Γ₃ (_root_.SignalPqxdh.LegacyCosted.B 32))
    (ck1_1 : _root_.ReductionDsl.Var Γ₄ (_root_.SignalPqxdh.LegacyCosted.B 32))
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₃ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₄ Δ] :
    (finishPreparedSendMkChalKC s p mkSeed ck1_1 (Δ := Δ)).allOpsE legFixOkE = true := by
  unfold finishPreparedSendMkChalKC
  simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp,
    Comp.allOpsE, Expr.allOpsE, Bool.and_eq_true]
  and_intros
  all_goals first
    | exact m5PersistPreparedSendE_legFixOkE _ _ rfl rfl
    | exact finishAuthM5SendNoPE_legFixOkE _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    | trivial

private theorem evalTypeAMkChalKC_legFixOkE (K_on : ℕ)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.PT}
    (idx : _root_.ReductionDsl.Var Γ₁ .nat)
    (slots : _root_.ReductionDsl.Var Γ₂ _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend.slotOfSidTy)
    (mst : _root_.ReductionDsl.Var Γ₃ _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.authM5StateTy)
    (sess : _root_.ReductionDsl.Var Γ₄ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealAuthSessionTy)
    (salt? : _root_.ReductionDsl.Var Γ₅ (.opt (_root_.SignalPqxdh.LegacyCosted.B 32)))
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₃ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₄ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₅ Δ] :
    (evalTypeAMkChalKC K_on idx slots mst sess salt? (Δ := Δ)).allOpsE legFixOkE = true := by
  unfold evalTypeAMkChalKC
  simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    Comp.allOpsE, Bool.and_eq_true]
  exact ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl, ⟨rfl, rfl,
    liftPrimComp_allOpsE_legFixOkE _ (evalMkSaltCacheKC_legFixOkE K_on _ _ _ rfl rfl rfl)⟩,
    rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

private theorem evalTypeARecvMkChalKC_legFixOkE (K_on : ℕ)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.PT}
    (idx : _root_.ReductionDsl.Var Γ₁ .nat)
    (slots : _root_.ReductionDsl.Var Γ₂ _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend.slotOfSidTy)
    (mst : _root_.ReductionDsl.Var Γ₃ _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.authM5StateTy)
    (p : _root_.ReductionDsl.Var Γ₄ _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.preparedM5RecvTy)
    (sess : _root_.ReductionDsl.Var Γ₅ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealAuthSessionTy)
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₃ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₄ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₅ Δ] :
    (evalTypeARecvMkChalKC K_on idx slots mst p sess (Δ := Δ)).allOpsE legFixOkE = true := by
  unfold evalTypeARecvMkChalKC
  simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    Comp.allOpsE, Bool.and_eq_true]
  exact ⟨rfl, rfl, rfl, rfl, rfl, evalTypeAMkChalKC_legFixOkE K_on _ _ _ _ _, rfl, rfl, rfl, rfl⟩

private theorem evalRecvScheduleMkChalKC_legFixOkE (K_on K_ro : ℕ)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.PT}
    (idx : _root_.ReductionDsl.Var Γ₁ .nat)
    (slots : _root_.ReductionDsl.Var Γ₂ _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend.slotOfSidTy)
    (mst : _root_.ReductionDsl.Var Γ₃ _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.authM5StateTy)
    (p : _root_.ReductionDsl.Var Γ₄ _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.preparedM5RecvTy)
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₃ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₄ Δ] :
    (evalRecvScheduleMkChalKC K_on K_ro idx slots mst p (Δ := Δ)).allOpsE legFixOkE = true := by
  unfold evalRecvScheduleMkChalKC
  simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    Comp.allOpsE, Bool.and_eq_true]
  exact ⟨rfl, rfl, liftPrimComp_allOpsE_legFixOkE _ (evalRecvScheduleG3_7KC_legFixOkE K_on K_ro _ _),
    rfl, evalTypeARecvMkChalKC_legFixOkE K_on _ _ _ _ _,
    liftPrimComp_allOpsE_legFixOkE _ (evalRecvScheduleG3_7KC_legFixOkE K_on K_ro _ _)⟩

private theorem mkSendLegSendC_legFixOkE (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    (mkSendLegSendC S K_on K_ro opk).allOpsE legFixOkE = true := by
  unfold mkSendLegSendC
  simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    Comp.allOpsE, Bool.and_eq_true]
  and_intros
  all_goals first
    | exact liftPrimComp_allOpsE_legFixOkE _ (prepareAuthM5SendKC_legFixOkE true S K_on K_ro opk _ _ _ rfl)
    | exact finishPreparedSendMkChalKC_legFixOkE _ _ _ _
    | (cases opk <;> rfl)

private theorem mkSendLegRecvC_legFixOkE (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    (mkSendLegRecvC S K_on K_ro opk).allOpsE legFixOkE = true := by
  unfold mkSendLegRecvC
  simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    Comp.allOpsE, Bool.and_eq_true]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    liftPrimComp_allOpsE_legFixOkE _ (prepareAuthM5RecvKC_legFixOkE true S K_on opk _ _),
    rfl, rfl, evalRecvScheduleMkChalKC_legFixOkE K_on K_ro _ _ _ _, rfl,
    liftPrimComp_allOpsE_legFixOkE _ (finishAuthM5RecvKC_legFixOkE true S K_on _ _ rfl), rfl⟩

private theorem ckSendBaseArmC_allOpsE (S : Setup)
    {arg : _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.PT}
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ],
      _root_.ReductionDsl.Var Γ₁ _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.authM5StateTy →
      _root_.ReductionDsl.Var Γ₂ arg →
      Comp pqxdhOps pqPrimIface Δ _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.RSM5)
    (hStep : ∀ {Γ₁ Γ₂ Δ} [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ] (mst : _root_.ReductionDsl.Var Γ₁ _)
      (x : _root_.ReductionDsl.Var Γ₂ arg), (step mst x (Δ := Δ)).allOpsE legFixOkE = true) :
    (ckSendBaseArmC S step).allOpsE pqFixOkE = true := by
  unfold ckSendBaseArmC
  simp only [Comp.allOpsE, Expr.allOpsE, Expr.v0, Expr.v1, Expr.v2, Bool.and_eq_true]
  refine ⟨liftM5Comp1_allOpsE queryFixOk_tlAuthPrim _ _ rfl ?_, by simp⟩
  simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.allOpsE, Expr.allOpsE, Bool.and_eq_true]
  exact ⟨trivial, trivial, hStep _ _⟩

private theorem mkSendBaseArmC_allOpsE (S : Setup)
    {arg : _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.PT}
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ],
      _root_.ReductionDsl.Var Γ₁ _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.authM5StateTy →
      _root_.ReductionDsl.Var Γ₂ arg →
      Comp pqxdhOps pqPrimIface Δ _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.RSM5)
    (hStep : ∀ {Γ₁ Γ₂ Δ} [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ] (mst : _root_.ReductionDsl.Var Γ₁ _)
      (x : _root_.ReductionDsl.Var Γ₂ arg), (step mst x (Δ := Δ)).allOpsE legFixOkE = true) :
    (mkSendBaseArmC S step).allOpsE pqFixOkE = true := by
  unfold mkSendBaseArmC
  simp only [Comp.allOpsE, Expr.allOpsE, Expr.v0, Expr.v1, Expr.v2, Bool.and_eq_true]
  refine ⟨liftM5PrimChal1_allOpsE queryFixOk_tlPrfMk _ _ rfl ?_, by simp⟩
  simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.allOpsE, Expr.allOpsE, Bool.and_eq_true]
  exact ⟨trivial, trivial, hStep _ _⟩

theorem prfCkSend1KeyKindProg_fix (S : Setup) (b : QueryBudget) :
    (prfCkSend1KeyKindProg S b).allOpsE pqFixOkE = true := by
  simp only [CostedReduction.allOpsE, prfCkSend1KeyKindProg, ckSendKindInitC, ckSendKindHandleC,
    ckSendKindFinishC, Bool.and_eq_true]
  refine ⟨?_, ?_, liftM5Comp1_allOpsE queryFixOk_tlAuthPrim _ _ rfl (finalizeAuthM5ClosedKC_legFixOkE true S _)⟩
  · simp only [Comp.allOpsE, Expr.allOpsE, Expr.v0, Bool.and_eq_true]
    exact ⟨mapComp_allOpsE queryFixOk_tlAuthPrim _ (by as_aux_lemma => kernel_rfl), trivial, trivial,
      by as_aux_lemma => kernel_rfl⟩
  · refine (dispatchAuthQ_allOpsE_iff _ _ _ _ _ _ _ _ _ _ _ _ _).mpr ⟨rfl,
      ckSendBaseArmC_allOpsE S _ (fun mst u => m5InitPrin1KeyB_legFixOkE true _ mst u),
      ckSendBaseArmC_allOpsE S _ (fun mst u => m5CorruptB_legFixOkE true _ mst u),
      ckSendBaseArmC_allOpsE S _ (fun mst x => m5GenSpkB_legFixOkE true _ mst x),
      ckSendBaseArmC_allOpsE S _ (fun mst x => m5GenOpkB_legFixOkE true _ mst x),
      ?_, ?_, ?_, ?_,
      by simp only [ckSendArm_roQuery, Comp.allOpsE, Bool.and_eq_true]; exact ⟨roM5ShadowArmC_allOpsE aiAuthPrim true _ _ _ rfl rfl, rfl⟩,
      by simp only [ckSendArm_roRootQuery, Comp.allOpsE, Bool.and_eq_true]; exact ⟨roRootM5ShadowArmC_allOpsE aiAuthPrim true _ _ _ rfl rfl, rfl⟩,
      by as_aux_lemma => kernel_rfl,
      ckSendBaseArmC_allOpsE S _ (fun mst sk => m5RegisterB_legFixOkE true mst sk)⟩
    · simp only [ckSendArm_send, Comp.allOpsE, Bool.and_eq_true]
      exact ⟨liftM5Comp1_allOpsE queryFixOk_tlAuthPrim _ _ rfl (ckSendLegSendC_legFixOkE S _ _ true),
        by unfold syncCkSendShadowRespC; close_sync_send⟩
    · simp only [ckSendArm_send, Comp.allOpsE, Bool.and_eq_true]
      exact ⟨liftM5Comp1_allOpsE queryFixOk_tlAuthPrim _ _ rfl (ckSendLegSendC_legFixOkE S _ _ false),
        by unfold syncCkSendShadowRespC; close_sync_send⟩
    · simp only [ckSendArm_recv, Comp.allOpsE, Bool.and_eq_true]
      exact ⟨liftM5Comp1_allOpsE queryFixOk_tlAuthPrim _ _ rfl (ckSendLegRecvC_legFixOkE S _ _ true),
        syncM5ShadowRespC_allOpsE _ _ _ rfl rfl, rfl⟩
    · simp only [ckSendArm_recv, Comp.allOpsE, Bool.and_eq_true]
      exact ⟨liftM5Comp1_allOpsE queryFixOk_tlAuthPrim _ _ rfl (ckSendLegRecvC_legFixOkE S _ _ false),
        syncM5ShadowRespC_allOpsE _ _ _ rfl rfl, rfl⟩

theorem prfMkSend1KeyKindProg_fix (S : Setup) (b : QueryBudget) :
    (prfMkSend1KeyKindProg S b).allOpsE pqFixOkE = true := by
  simp only [CostedReduction.allOpsE, prfMkSend1KeyKindProg, mkSendKindInitC, mkSendKindHandleC,
    mkSendKindFinishC, Bool.and_eq_true]
  refine ⟨?_, ?_, liftM5PrimChal1_allOpsE queryFixOk_tlPrfMk _ _ rfl (finalizeAuthM5ClosedKC_legFixOkE true S _)⟩
  · simp only [Comp.allOpsE, Expr.allOpsE, Expr.v0, Bool.and_eq_true]
    exact ⟨mapComp_allOpsE queryFixOk_tlPrfMk _ (by as_aux_lemma => kernel_rfl), trivial, trivial,
      by as_aux_lemma => kernel_rfl⟩
  · refine (dispatchAuthQ_allOpsE_iff _ _ _ _ _ _ _ _ _ _ _ _ _).mpr ⟨rfl,
      mkSendBaseArmC_allOpsE S _ (fun mst u => m5InitPrin1KeyB_legFixOkE true _ mst u),
      mkSendBaseArmC_allOpsE S _ (fun mst u => m5CorruptB_legFixOkE true _ mst u),
      mkSendBaseArmC_allOpsE S _ (fun mst x => m5GenSpkB_legFixOkE true _ mst x),
      mkSendBaseArmC_allOpsE S _ (fun mst x => m5GenOpkB_legFixOkE true _ mst x),
      ?_, ?_, ?_, ?_,
      by simp only [mkSendArm_roQuery, Comp.allOpsE, Bool.and_eq_true]; exact ⟨roM5ShadowArmC_allOpsE aiPrfMk true _ _ _ rfl rfl, rfl⟩,
      by simp only [mkSendArm_roRootQuery, Comp.allOpsE, Bool.and_eq_true]; exact ⟨roRootM5ShadowArmC_allOpsE aiPrfMk true _ _ _ rfl rfl, rfl⟩,
      by as_aux_lemma => kernel_rfl,
      mkSendBaseArmC_allOpsE S _ (fun mst sk => m5RegisterB_legFixOkE true mst sk)⟩
    · simp only [mkSendArm_send, Comp.allOpsE, Bool.and_eq_true]
      exact ⟨liftM5Comp1_allOpsE queryFixOk_tlPrfMk _ _ rfl (mkSendLegSendC_legFixOkE S _ _ true),
        by unfold syncMkSendShadowRespC; close_sync_send⟩
    · simp only [mkSendArm_send, Comp.allOpsE, Bool.and_eq_true]
      exact ⟨liftM5Comp1_allOpsE queryFixOk_tlPrfMk _ _ rfl (mkSendLegSendC_legFixOkE S _ _ false),
        by unfold syncMkSendShadowRespC; close_sync_send⟩
    · simp only [mkSendArm_recv, Comp.allOpsE, Bool.and_eq_true]
      exact ⟨liftM5Comp1_allOpsE queryFixOk_tlPrfMk _ _ rfl (mkSendLegRecvC_legFixOkE S _ _ true),
        by unfold syncMkSendShadowRespC; close_sync_send⟩
    · simp only [mkSendArm_recv, Comp.allOpsE, Bool.and_eq_true]
      exact ⟨liftM5Comp1_allOpsE queryFixOk_tlPrfMk _ _ rfl (mkSendLegRecvC_legFixOkE S _ _ false),
        by unfold syncMkSendShadowRespC; close_sync_send⟩

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendFix
