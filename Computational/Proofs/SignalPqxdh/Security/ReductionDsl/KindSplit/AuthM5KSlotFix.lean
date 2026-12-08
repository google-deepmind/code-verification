/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.PqFixFacts -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.PqFixLift -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseFix
import Computational.Proofs.SignalPqxdh.PqFixRename
import Computational.Proofs.SignalPqxdh.LegFixOkBase
import Computational.Proofs.WordRAM.Compile.LenAIRfl

/-!
# `allOpsE pqFixOkE` Proofs for `prfCkRecv1KeyKindProg` and `prfMkRecv1KeyKindProg`

Composes `AuthM5KBaseFix` with per-block `legFixOkE` proofs for the slot-specific `pqxdhOps`
subroutines to prove `(prfCkRecv1KeyKindProg S b).allOpsE pqFixOkE = true` and
`(prfMkRecv1KeyKindProg S b).allOpsE pqFixOkE = true`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotFix

open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface pqPrfMkIface msgKeyPrfOracle B)
open _root_.ReductionDsl (Ty Var Expr Comp Iface CostedReduction pqAtomicSig pqAtomicOps PB)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  AtomicIface embedTy mapExpr mapComp tlAuthPrim tlPrfMk aiAuthPrim aiPrfMk)
open _root_.Computational.Proofs.SignalPqxdh.PqFixFacts (pqFixOkE)
open _root_.Computational.Proofs.SignalPqxdh.PqFixLift (
  legFixOkE mapExpr_allOpsE mapComp_allOpsE queryFixOk_tlAuthPrim queryFixOk_tlPrfMk)
open _root_.Computational.Proofs.SignalPqxdh.PqFixRename (
  exprRename_allOpsE_pqFixOkE compRename_allOpsE_pqFixOkE)
open _root_.Computational.Proofs.SignalPqxdh.LegFixOkBase (
  allOpsE_bind_of allOpsE_cite_of allOpsE_caseSum_of)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  PT Ext drKeyTy sendQTy recvQTy liftPrimComp)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels roBothAvlTy liftExpr2 dispatchAuthQ authQueryAtomicTy authSendQAtomicTy
  authRecvQAtomicTy)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (
  authM5StateTy bKeyTy preparedM5RecvTy isTargetB2RootKeyE
  m5InitPrin1KeyB m5CorruptB m5GenSpkB m5GenOpkB m5RegisterB)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseFix (
  liftPrimComp_allOpsE_legFixOkE liftM5Comp1_allOpsE liftM5PrimChal1_allOpsE
  roM5ShadowArmC_allOpsE roRootM5ShadowArmC_allOpsE syncM5ShadowRespC_allOpsE
  bKeyEq_legFixOkE isTargetB2RootKeyE_legFixOkE
  m5InitPrin1KeyB_legFixOkE m5CorruptB_legFixOkE m5GenSpkB_legFixOkE
  m5GenOpkB_legFixOkE m5RegisterB_legFixOkE
  prepareAuthM5SendKC_legFixOkE finishUnifSendKC_legFixOkE
  prepareAuthM5RecvKC_legFixOkE finishAuthM5RecvKC_legFixOkE evalIdealRootCacheKC_legFixOkE)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot (
  m5SlotMetaTy m5SlotResLegTy m5SlotShadowStTy
  isTargetB2RootKeyAtomE optBKeyEqSomeE
  m5SlotSendKC evalSlotRecvSchedPreKC evalSlotTargetForgedPrimKC evalSlotTargetForgedChalKC
  m5SlotRecvPrimKC m5SlotRecvChalKC
  slotSyncMetaC slotRoArmC slotRoRootArmC slotBaseArmPrimC slotBaseArmChalC
  m5SlotSendClosedKC m5SlotRecvPrimClosedKC m5SlotRecvChalClosedKC
  prfCkRecvInitLegC prfCkRecvKindInitC prfCkRecvKindHandleC prfCkRecvKindFinishC
  prfCkRecv1KeyKindProg
  prfMkRecvInitLegC prfMkRecvKindInitC prfMkRecvKindHandleC prfMkRecvKindFinishC
  prfMkRecv1KeyKindProg)

/-! ## Local Congruence Helpers -/

private theorem allOpsE_caseOpt_of {S : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops S}
    {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {pe : _root_.Computational.Proofs.ReductionDsl.RunFixFits.OpArgPred O}
    {Γ : List (Ty S)} {a t : Ty S}
    {e : Expr O Γ (.opt a)} {n : Comp O I Γ t} {s : Comp O I (a :: Γ) t}
    (he : e.allOpsE pe = true) (hn : n.allOpsE pe = true) (hs : s.allOpsE pe = true) :
    (Comp.caseOpt e n s).allOpsE pe = true := by
  simp only [Comp.allOpsE, he, hn, hs, Bool.and_self]

private theorem dispatchAuthQ_allOpsE_of {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    {qE : Expr pqAtomicOps Γ authQueryAtomicTy}
    {a1 : Comp pqAtomicOps I (.nat :: Γ) out}
    {a2 : Comp pqAtomicOps I (.nat :: Γ) out}
    {a3 : Comp pqAtomicOps I (.prod .nat .nat :: Γ) out}
    {a4 : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: Γ) out}
    {a5 : Comp pqAtomicOps I (authSendQAtomicTy :: Γ) out}
    {a6 : Comp pqAtomicOps I (authSendQAtomicTy :: Γ) out}
    {a7 : Comp pqAtomicOps I (authRecvQAtomicTy :: Γ) out}
    {a8 : Comp pqAtomicOps I (authRecvQAtomicTy :: Γ) out}
    {a9 : Comp pqAtomicOps I (PB 192 :: Γ) out}
    {a10 : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: Γ) out}
    {a11 : Comp pqAtomicOps I (.unit :: Γ) out}
    {a12 : Comp pqAtomicOps I (PB 32 :: Γ) out}
    (hq : qE.allOpsE pqFixOkE = true)
    (h1 : a1.allOpsE pqFixOkE = true) (h2 : a2.allOpsE pqFixOkE = true)
    (h3 : a3.allOpsE pqFixOkE = true) (h4 : a4.allOpsE pqFixOkE = true)
    (h5 : a5.allOpsE pqFixOkE = true) (h6 : a6.allOpsE pqFixOkE = true)
    (h7 : a7.allOpsE pqFixOkE = true) (h8 : a8.allOpsE pqFixOkE = true)
    (h9 : a9.allOpsE pqFixOkE = true) (h10 : a10.allOpsE pqFixOkE = true)
    (h11 : a11.allOpsE pqFixOkE = true) (h12 : a12.allOpsE pqFixOkE = true) :
    (dispatchAuthQ qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12).allOpsE pqFixOkE = true := by
  simp only [dispatchAuthQ, Comp.allOpsE, Expr.allOpsE, Expr.v0, compRename_allOpsE_pqFixOkE,
    hq, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, Bool.and_self]

/-! ## `pqxdhOps` Subroutines (`legFixOkE`) -/

theorem optBKeyEqSomeE_legFixOkE {Γ : List PT}
    (tk? : Expr pqxdhOps Γ (.opt bKeyTy)) (bk : Expr pqxdhOps Γ bKeyTy)
    (h1 : tk?.allOpsE legFixOkE = true) (h2 : bk.allOpsE legFixOkE = true) :
    (optBKeyEqSomeE tk? bk).allOpsE legFixOkE = true := by
  unfold optBKeyEqSomeE
  simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eCaseOpt,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v,
    Expr.allOpsE, h1, h2, Bool.and_true, Bool.true_and]
  exact bKeyEq_legFixOkE _ _ rfl rfl

theorem m5SlotSendKC_legFixOkE (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (metaV : Var Γ₂ m5SlotMetaTy) (x : Var Γ₃ sendQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5SlotSendKC S K_on K_ro opk mst metaV x (Δ := Δ)).allOpsE legFixOkE = true := by
  unfold m5SlotSendKC
  refine allOpsE_bind_of rfl ?_
  refine allOpsE_cite_of (by cases opk <;> rfl) rfl ?_
  refine allOpsE_bind_of (prepareAuthM5SendKC_legFixOkE false S K_on K_ro opk (.bool false) mst x rfl) ?_
  refine allOpsE_caseOpt_of rfl rfl ?_
  refine allOpsE_cite_of ?_ rfl ?_
  · simp only [Expr.allOpsE, Bool.and_eq_true]
    exact ⟨rfl, isTargetB2RootKeyE_legFixOkE _ _ rfl rfl⟩
  · refine allOpsE_bind_of rfl ?_
    refine allOpsE_bind_of (finishUnifSendKC_legFixOkE _ _ _) rfl

theorem evalSlotRecvSchedPreKC_legFixOkE (K_on K_ro : ℕ)
    {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (metaV : Var Γ₂ m5SlotMetaTy) (p : Var Γ₃ preparedM5RecvTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (evalSlotRecvSchedPreKC K_on K_ro mst metaV p (Δ := Δ)).allOpsE legFixOkE = true := by
  unfold evalSlotRecvSchedPreKC
  refine allOpsE_bind_of rfl ?_
  refine allOpsE_caseOpt_of rfl ?_ ?_
  · refine allOpsE_bind_of (by as_aux_lemma => kernel_rfl) ?_
    refine allOpsE_bind_of rfl (allOpsE_bind_of rfl ?_)
    refine allOpsE_cite_of rfl ?_ ?_
    · refine allOpsE_cite_of (by as_aux_lemma => kernel_rfl)
        (allOpsE_bind_of (by as_aux_lemma => kernel_rfl) rfl) ?_
      refine allOpsE_bind_of rfl ?_
      refine allOpsE_cite_of ?_ ?_ ?_
      · simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eAny, Expr.allOpsE,
          Bool.and_eq_true]
        exact ⟨rfl, bKeyEq_legFixOkE _ _ rfl rfl⟩
      · refine allOpsE_cite_of (optBKeyEqSomeE_legFixOkE _ _ rfl rfl) rfl
          (allOpsE_bind_of (by as_aux_lemma => kernel_rfl) rfl)
      · refine allOpsE_bind_of rfl (allOpsE_bind_of rfl ?_)
        refine allOpsE_cite_of rfl
          (allOpsE_bind_of rfl (allOpsE_bind_of (by as_aux_lemma => kernel_rfl) rfl))
          (allOpsE_bind_of (by as_aux_lemma => kernel_rfl) rfl)
    · refine allOpsE_cite_of (isTargetB2RootKeyE_legFixOkE _ _ rfl rfl) rfl ?_
      refine allOpsE_bind_of (by as_aux_lemma => kernel_rfl) ?_
      as_aux_lemma => kernel_rfl
  · refine allOpsE_bind_of rfl ?_
    refine allOpsE_cite_of rfl (by as_aux_lemma => kernel_rfl) ?_
    refine allOpsE_bind_of rfl ?_
    refine allOpsE_cite_of ?_ ?_ ?_
    · simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eAny, Expr.allOpsE,
        Bool.and_eq_true]
      exact ⟨rfl, bKeyEq_legFixOkE _ _ rfl rfl⟩
    · refine allOpsE_cite_of (optBKeyEqSomeE_legFixOkE _ _ rfl rfl) rfl
        (allOpsE_bind_of (evalIdealRootCacheKC_legFixOkE K_on _ _ _ rfl rfl rfl) rfl)
    · refine allOpsE_bind_of rfl (allOpsE_bind_of rfl ?_)
      refine allOpsE_cite_of rfl
        (allOpsE_bind_of rfl (allOpsE_bind_of (by as_aux_lemma => kernel_rfl) rfl))
        (allOpsE_bind_of (evalIdealRootCacheKC_legFixOkE K_on _ _ _ rfl rfl rfl) rfl)

theorem evalSlotTargetForgedPrimKC_legFixOkE {Γ : List PT}
    (mkSeed : Expr pqxdhOps Γ (B 32))
    (drKey : Expr pqxdhOps Γ drKeyTy)
    (p : Expr pqxdhOps Γ preparedM5RecvTy)
    (h1 : mkSeed.allOpsE legFixOkE = true)
    (h2 : drKey.allOpsE legFixOkE = true)
    (h3 : p.allOpsE legFixOkE = true) :
    (evalSlotTargetForgedPrimKC mkSeed drKey p).allOpsE legFixOkE = true := by
  unfold evalSlotTargetForgedPrimKC
  refine allOpsE_bind_of (by simp only [Comp.allOpsE, Expr.allOpsE, h1, h2, h3, Bool.and_self]) ?_
  as_aux_lemma => kernel_rfl

theorem evalSlotTargetForgedChalKC_legFixOkE {Γ : List PT}
    (drKey : Expr pqxdhOps Γ drKeyTy)
    (p : Expr pqxdhOps Γ preparedM5RecvTy)
    (h1 : drKey.allOpsE legFixOkE = true)
    (h2 : p.allOpsE legFixOkE = true) :
    (evalSlotTargetForgedChalKC drKey p).allOpsE legFixOkE = true := by
  unfold evalSlotTargetForgedChalKC
  refine allOpsE_bind_of (by simp only [Comp.allOpsE, Expr.allOpsE, h1, h2, Bool.and_self]) ?_
  as_aux_lemma => kernel_rfl

theorem m5SlotRecvPrimKC_legFixOkE (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (metaV : Var Γ₂ m5SlotMetaTy) (x : Var Γ₃ recvQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5SlotRecvPrimKC S K_on K_ro opk mst metaV x (Δ := Δ)).allOpsE legFixOkE = true := by
  unfold m5SlotRecvPrimKC
  refine allOpsE_bind_of (prepareAuthM5RecvKC_legFixOkE false S K_on opk mst x) ?_
  refine allOpsE_caseOpt_of rfl rfl ?_
  refine allOpsE_bind_of (evalSlotRecvSchedPreKC_legFixOkE K_on K_ro mst metaV _) ?_
  refine allOpsE_caseOpt_of rfl rfl ?_
  refine allOpsE_bind_of rfl (allOpsE_bind_of rfl (allOpsE_bind_of rfl ?_))
  refine allOpsE_bind_of
    (allOpsE_caseOpt_of rfl rfl (evalSlotTargetForgedPrimKC_legFixOkE _ _ _ rfl rfl rfl)) ?_
  refine allOpsE_bind_of rfl ?_
  refine allOpsE_bind_of (finishAuthM5RecvKC_legFixOkE false S K_on _ _ rfl) rfl

theorem m5SlotRecvChalKC_legFixOkE (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (metaV : Var Γ₂ m5SlotMetaTy) (x : Var Γ₃ recvQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5SlotRecvChalKC S K_on K_ro opk mst metaV x (Δ := Δ)).allOpsE legFixOkE = true := by
  unfold m5SlotRecvChalKC
  refine allOpsE_bind_of
    (liftPrimComp_allOpsE_legFixOkE _ (prepareAuthM5RecvKC_legFixOkE false S K_on opk mst x)) ?_
  refine allOpsE_caseOpt_of rfl rfl ?_
  refine allOpsE_bind_of
    (liftPrimComp_allOpsE_legFixOkE _ (evalSlotRecvSchedPreKC_legFixOkE K_on K_ro mst metaV _)) ?_
  refine allOpsE_caseOpt_of rfl rfl ?_
  refine allOpsE_bind_of rfl (allOpsE_bind_of rfl (allOpsE_bind_of rfl ?_))
  refine allOpsE_bind_of
    (allOpsE_caseOpt_of rfl rfl (evalSlotTargetForgedChalKC_legFixOkE _ _ rfl rfl)) ?_
  refine allOpsE_bind_of rfl ?_
  refine allOpsE_bind_of
    (liftPrimComp_allOpsE_legFixOkE _ (finishAuthM5RecvKC_legFixOkE false S K_on _ _ rfl)) rfl

/-! ## Atomic Wrappers and Reduction-Level `pqFixOkE` Proofs -/

theorem isTargetB2RootKeyAtomE_allOpsE {Γ : List (Ty pqAtomicSig)}
    (tkE : Expr pqAtomicOps Γ (embedTy (.opt bKeyTy)))
    (rkE : Expr pqAtomicOps Γ (PB 32))
    (h1 : tkE.allOpsE pqFixOkE = true) (h2 : rkE.allOpsE pqFixOkE = true) :
    (isTargetB2RootKeyAtomE tkE rkE).allOpsE pqFixOkE = true := by
  have hInner :
      (isTargetB2RootKeyE (Γ := [.opt bKeyTy, B 32]) (.var .zero) (.var (.succ .zero))).allOpsE
        legFixOkE = true :=
    isTargetB2RootKeyE_legFixOkE _ _ rfl rfl
  simp only [isTargetB2RootKeyAtomE, liftExpr2, Expr.allOpsE,
    exprRename_allOpsE_pqFixOkE, mapExpr_allOpsE, hInner, h1, h2, Bool.and_self]

theorem slotSyncMetaC_allOpsE {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (resE : Expr pqAtomicOps Γ (embedTy m5SlotResLegTy))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy)
    (h1 : resE.allOpsE pqFixOkE = true) (h2 : roBothE.allOpsE pqFixOkE = true) :
    (slotSyncMetaC (I := I) cap resE roBothE).allOpsE pqFixOkE = true := by
  unfold slotSyncMetaC
  refine allOpsE_bind_of (by simp only [Comp.allOpsE, Expr.allOpsE, h1, h2, Bool.and_self]) ?_
  exact allOpsE_bind_of (syncM5ShadowRespC_allOpsE cap _ _ rfl rfl) rfl

theorem slotRoArmC_allOpsE {ι : Type} {T : OracleSpec ι} (A : AtomicIface T) (cap : ℕ)
    {Γ : List (Ty pqAtomicSig)} :
    (slotRoArmC A cap (Γ := Γ)).allOpsE pqFixOkE = true := by
  unfold slotRoArmC
  exact allOpsE_bind_of (roM5ShadowArmC_allOpsE A false cap _ _ rfl rfl) rfl

theorem slotRoRootArmC_allOpsE {ι : Type} {T : OracleSpec ι} (A : AtomicIface T) (cap : ℕ)
    {Γ : List (Ty pqAtomicSig)} :
    (slotRoRootArmC A cap (Γ := Γ)).allOpsE pqFixOkE = true := by
  unfold slotRoRootArmC
  refine allOpsE_cite_of (isTargetB2RootKeyAtomE_allOpsE _ _ rfl rfl) rfl ?_
  exact allOpsE_bind_of (roRootM5ShadowArmC_allOpsE A false cap _ _ rfl rfl) rfl

theorem slotBaseArmPrimC_allOpsE {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ
        _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.RSM5)
    (hStep : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
      (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ arg),
      (step mst x (Δ := Δ)).allOpsE legFixOkE = true)
    {Γ : List (Ty pqAtomicSig)} :
    (slotBaseArmPrimC step (Γ := Γ)).allOpsE pqFixOkE = true := by
  unfold slotBaseArmPrimC
  refine allOpsE_bind_of (liftM5Comp1_allOpsE queryFixOk_tlAuthPrim _ _ rfl ?_) rfl
  exact allOpsE_bind_of rfl (allOpsE_bind_of rfl (hStep _ _))

theorem slotBaseArmChalC_allOpsE {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ
        _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.RSM5)
    (hStep : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
      (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ arg),
      (step mst x (Δ := Δ)).allOpsE legFixOkE = true)
    {Γ : List (Ty pqAtomicSig)} :
    (slotBaseArmChalC step (Γ := Γ)).allOpsE pqFixOkE = true := by
  unfold slotBaseArmChalC
  refine allOpsE_bind_of (liftM5PrimChal1_allOpsE queryFixOk_tlPrfMk _ _ rfl ?_) rfl
  exact allOpsE_bind_of rfl (allOpsE_bind_of rfl (hStep _ _))

theorem prfCkRecv1KeyKindProg_fix (S : Setup) (b : QueryBudget) :
    (prfCkRecv1KeyKindProg S b).allOpsE pqFixOkE = true := by
  refine _root_.Computational.Proofs.SignalPqxdh.LegFixOkBase.CostedReduction.allOpsE_of ?_ ?_ rfl
  · unfold prfCkRecv1KeyKindProg prfCkRecvKindInitC
    refine allOpsE_bind_of (mapComp_allOpsE queryFixOk_tlAuthPrim _ ?_) (by as_aux_lemma => kernel_rfl)
    as_aux_lemma => kernel_rfl
  · unfold prfCkRecv1KeyKindProg prfCkRecvKindHandleC
    dsimp only
    refine allOpsE_cite_of rfl rfl ?_
    refine dispatchAuthQ_allOpsE_of rfl
      (slotBaseArmPrimC_allOpsE _ fun {_ _ _} _ _ mst u => m5InitPrin1KeyB_legFixOkE false _ mst u)
      (slotBaseArmPrimC_allOpsE _ fun {_ _ _} _ _ mst u => m5CorruptB_legFixOkE false _ mst u)
      (slotBaseArmPrimC_allOpsE _ fun {_ _ _} _ _ mst x => m5GenSpkB_legFixOkE false _ mst x)
      (slotBaseArmPrimC_allOpsE _ fun {_ _ _} _ _ mst x => m5GenOpkB_legFixOkE false _ mst x)
      ?_ ?_ ?_ ?_
      (slotRoArmC_allOpsE aiAuthPrim _)
      (slotRoRootArmC_allOpsE aiAuthPrim _)
      rfl
      (slotBaseArmPrimC_allOpsE _ fun {_ _ _} _ _ mst sk => m5RegisterB_legFixOkE false mst sk)
    · exact allOpsE_bind_of (liftM5Comp1_allOpsE queryFixOk_tlAuthPrim _ _ rfl
        (allOpsE_bind_of rfl (allOpsE_bind_of rfl (allOpsE_bind_of rfl
          (m5SlotSendKC_legFixOkE S _ _ true _ _ _)))))
        (slotSyncMetaC_allOpsE _ _ _ rfl rfl)
    · exact allOpsE_bind_of (liftM5Comp1_allOpsE queryFixOk_tlAuthPrim _ _ rfl
        (allOpsE_bind_of rfl (allOpsE_bind_of rfl (allOpsE_bind_of rfl
          (m5SlotSendKC_legFixOkE S _ _ false _ _ _)))))
        (slotSyncMetaC_allOpsE _ _ _ rfl rfl)
    · exact allOpsE_bind_of (liftM5Comp1_allOpsE queryFixOk_tlAuthPrim _ _ rfl
        (allOpsE_bind_of rfl (allOpsE_bind_of rfl (allOpsE_bind_of rfl
          (m5SlotRecvPrimKC_legFixOkE S _ _ true _ _ _)))))
        (slotSyncMetaC_allOpsE _ _ _ rfl rfl)
    · exact allOpsE_bind_of (liftM5Comp1_allOpsE queryFixOk_tlAuthPrim _ _ rfl
        (allOpsE_bind_of rfl (allOpsE_bind_of rfl (allOpsE_bind_of rfl
          (m5SlotRecvPrimKC_legFixOkE S _ _ false _ _ _)))))
        (slotSyncMetaC_allOpsE _ _ _ rfl rfl)

theorem prfMkRecv1KeyKindProg_fix (S : Setup) (b : QueryBudget) :
    (prfMkRecv1KeyKindProg S b).allOpsE pqFixOkE = true := by
  refine _root_.Computational.Proofs.SignalPqxdh.LegFixOkBase.CostedReduction.allOpsE_of ?_ ?_ rfl
  · unfold prfMkRecv1KeyKindProg prfMkRecvKindInitC
    refine allOpsE_bind_of (mapComp_allOpsE queryFixOk_tlPrfMk _ ?_) (by as_aux_lemma => kernel_rfl)
    as_aux_lemma => kernel_rfl
  · unfold prfMkRecv1KeyKindProg prfMkRecvKindHandleC
    dsimp only
    refine allOpsE_cite_of rfl rfl ?_
    refine dispatchAuthQ_allOpsE_of rfl
      (slotBaseArmChalC_allOpsE _ fun {_ _ _} _ _ mst u => m5InitPrin1KeyB_legFixOkE false _ mst u)
      (slotBaseArmChalC_allOpsE _ fun {_ _ _} _ _ mst u => m5CorruptB_legFixOkE false _ mst u)
      (slotBaseArmChalC_allOpsE _ fun {_ _ _} _ _ mst x => m5GenSpkB_legFixOkE false _ mst x)
      (slotBaseArmChalC_allOpsE _ fun {_ _ _} _ _ mst x => m5GenOpkB_legFixOkE false _ mst x)
      ?_ ?_ ?_ ?_
      (slotRoArmC_allOpsE aiPrfMk _)
      (slotRoRootArmC_allOpsE aiPrfMk _)
      rfl
      (slotBaseArmChalC_allOpsE _ fun {_ _ _} _ _ mst sk => m5RegisterB_legFixOkE false mst sk)
    · exact allOpsE_bind_of (liftM5PrimChal1_allOpsE queryFixOk_tlPrfMk _ _ rfl
        (allOpsE_bind_of rfl (allOpsE_bind_of rfl (allOpsE_bind_of rfl
          (m5SlotSendKC_legFixOkE S _ _ true _ _ _)))))
        (slotSyncMetaC_allOpsE _ _ _ rfl rfl)
    · exact allOpsE_bind_of (liftM5PrimChal1_allOpsE queryFixOk_tlPrfMk _ _ rfl
        (allOpsE_bind_of rfl (allOpsE_bind_of rfl (allOpsE_bind_of rfl
          (m5SlotSendKC_legFixOkE S _ _ false _ _ _)))))
        (slotSyncMetaC_allOpsE _ _ _ rfl rfl)
    · exact allOpsE_bind_of (liftM5Comp1_allOpsE queryFixOk_tlPrfMk _ _ rfl
        (allOpsE_bind_of rfl (allOpsE_bind_of rfl (allOpsE_bind_of rfl
          (m5SlotRecvChalKC_legFixOkE S _ _ true _ _ _)))))
        (slotSyncMetaC_allOpsE _ _ _ rfl rfl)
    · exact allOpsE_bind_of (liftM5Comp1_allOpsE queryFixOk_tlPrfMk _ _ rfl
        (allOpsE_bind_of rfl (allOpsE_bind_of rfl (allOpsE_bind_of rfl
          (m5SlotRecvChalKC_legFixOkE S _ _ false _ _ _)))))
        (slotSyncMetaC_allOpsE _ _ _ rfl rfl)

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotFix
