/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaH -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.PqFixFacts -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.PqFixLift -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseFix
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseHFix
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaFix
import Computational.Proofs.SignalPqxdh.PqFixRename
import Computational.Proofs.SignalPqxdh.LegFixOkBase
import Computational.Proofs.WordRAM.Compile.LenAIRfl

/-!
# `allOpsE pqFixOkE` Proofs for `aeadCpaM5_1KeyKindProgH`

Proves `(aeadCpaM5_1KeyKindProgH S b).allOpsE pqFixOkE = true` from `AuthM5KBaseHFix` and
`AuthM5KCpaFix`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaHFix

open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface)
open _root_.ReductionDsl (Ty Var Expr Comp Iface pqAtomicSig pqAtomicOps PB)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (embedTy tlAuthPrim aiAuthPrim)
open _root_.Computational.Proofs.SignalPqxdh.PqFixFacts (pqFixOkE)
open _root_.Computational.Proofs.SignalPqxdh.PqFixLift (legFixOkE queryFixOk_tlAuthPrim)
open _root_.Computational.Proofs.SignalPqxdh.PqFixRename (compRename_allOpsE_pqFixOkE)
open _root_.Computational.Proofs.SignalPqxdh.LegFixOkBase (
  allOpsE_bind_of allOpsE_cite_of allOpsE_caseSum_of)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (PT Ext idealShadowTy sendQTy recvQTy)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels dispatchAuthQ authQueryAtomicTy authSendQAtomicTy authRecvQAtomicTy)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (
  authM5StateTy preparedM5SendTy m5InitPrin1KeyB m5CorruptB m5GenSpkB m5GenOpkB m5RegisterB)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseFix (
  liftM5Comp1_allOpsE roM5ShadowArmC_allOpsE roRootM5ShadowArmC_allOpsE syncM5ShadowRespC_allOpsE
  m5PersistPreparedSendE_legFixOkE finishAuthM5RecvKC_legFixOkE
  m5InitPrin1KeyB_legFixOkE m5CorruptB_legFixOkE m5GenSpkB_legFixOkE
  m5GenOpkB_legFixOkE m5RegisterB_legFixOkE)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseHFix (
  shadowArmC_allOpsE shadowFstC_allOpsE shadowInitC_allOpsE shadowBindC_allOpsE
  prepareAuthM5SendHC_legFixOkE finishAuthM5SendNoPHC_legFixOkE prepareAuthM5RecvHC_legFixOkE)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpa (
  m5CpaMetaTy m5CpaShadowStTy cpaM5BaseArmC cpaM5RoArmC cpaM5RoRootArmC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaFix (
  m5CpaEraseEventsE_legFixOkE m5GetDBytesE_legFixOkE m5CpaSampleCkKC_legFixOkE
  evalRecvScheduleForcedNoneKC_legFixOkE cpaM5KindInitC_allOpsE cpaM5KindChDoneC_allOpsE
  cpaM5KindFinishC_allOpsE)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaH (
  m5CpaShadowStHTy m5CpaPreAtomHTy
  m5CpaRecvHC m5CpaRecvClosedHC m5CpaFinishNormalSendHC m5CpaFinishPreSendHC
  m5CpaSendPreHC m5CpaSendPostHC m5CpaSendPreClosedHC m5CpaSendPostClosedHC m5CpaResumeLegHC
  cpaM5WrapInlH cpaM5RecvArmHC cpaM5SendPostArmHC cpaM5SendPreArmHC
  cpaM5KindInitHC cpaM5KindHandlePreHC cpaM5KindChDoneHC cpaM5KindResumeHC
  cpaM5KindHandlePostHC cpaM5KindFinishHC aeadCpaM5_1KeyKindProgH)

private theorem allOpsE_caseOpt_of {S : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops S}
    {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {pe : _root_.Computational.Proofs.ReductionDsl.RunFixFits.OpArgPred O}
    {Γ : List (Ty S)} {a t : Ty S} {e : Expr O Γ (.opt a)} {n : Comp O I Γ t} {s : Comp O I (a :: Γ) t}
    (he : e.allOpsE pe = true) (hn : n.allOpsE pe = true) (hs : s.allOpsE pe = true) :
    (Comp.caseOpt e n s).allOpsE pe = true := by simp only [Comp.allOpsE, he, hn, hs, Bool.and_self]

private theorem dispatchAuthQ_allOpsE_of {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig} {qE : Expr pqAtomicOps Γ authQueryAtomicTy}
    {a1 a2 : Comp pqAtomicOps I (.nat :: Γ) out} {a3 : Comp pqAtomicOps I (.prod .nat .nat :: Γ) out}
    {a4 : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: Γ) out}
    {a5 a6 : Comp pqAtomicOps I (authSendQAtomicTy :: Γ) out}
    {a7 a8 : Comp pqAtomicOps I (authRecvQAtomicTy :: Γ) out}
    {a9 : Comp pqAtomicOps I (PB 192 :: Γ) out} {a10 : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: Γ) out}
    {a11 : Comp pqAtomicOps I (.unit :: Γ) out} {a12 : Comp pqAtomicOps I (PB 32 :: Γ) out}
    (hq : qE.allOpsE pqFixOkE = true)
    (h1 : a1.allOpsE pqFixOkE = true) (h2 : a2.allOpsE pqFixOkE = true) (h3 : a3.allOpsE pqFixOkE = true)
    (h4 : a4.allOpsE pqFixOkE = true) (h5 : a5.allOpsE pqFixOkE = true) (h6 : a6.allOpsE pqFixOkE = true)
    (h7 : a7.allOpsE pqFixOkE = true) (h8 : a8.allOpsE pqFixOkE = true) (h9 : a9.allOpsE pqFixOkE = true)
    (h10 : a10.allOpsE pqFixOkE = true) (h11 : a11.allOpsE pqFixOkE = true) (h12 : a12.allOpsE pqFixOkE = true) :
    (dispatchAuthQ qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12).allOpsE pqFixOkE = true := by
  simp only [dispatchAuthQ, Comp.allOpsE, Expr.allOpsE, Expr.v0, compRename_allOpsE_pqFixOkE,
    hq, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, Bool.and_self]

theorem m5CpaRecvClosedHC_legFixOkE (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    (m5CpaRecvClosedHC S K_on K_ro opk).allOpsE legFixOkE = true := by
  unfold m5CpaRecvClosedHC m5CpaRecvHC
  refine allOpsE_bind_of rfl (allOpsE_bind_of rfl (allOpsE_bind_of rfl ?_))
  refine allOpsE_bind_of (prepareAuthM5RecvHC_legFixOkE false S K_on opk _ _ _) (allOpsE_caseOpt_of rfl rfl ?_)
  refine allOpsE_bind_of rfl (allOpsE_bind_of (evalRecvScheduleForcedNoneKC_legFixOkE K_on K_ro _ _) ?_)
  refine allOpsE_bind_of rfl (allOpsE_bind_of (finishAuthM5RecvKC_legFixOkE false S K_on _ _ rfl) ?_)
  simp only [Comp.allOpsE, Expr.allOpsE, Bool.and_eq_true]; exact ⟨rfl, m5CpaEraseEventsE_legFixOkE _ rfl⟩

local macro "close_cpa_finish_tail" : tactic => `(tactic| (
  refine allOpsE_bind_of (by as_aux_lemma => kernel_rfl) (allOpsE_bind_of rfl ?_)
  refine allOpsE_bind_of (finishAuthM5SendNoPHC_legFixOkE _ _ _ _ _ _ _ _ _ _ _
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_
  simp only [Comp.allOpsE, Expr.allOpsE, Bool.and_eq_true]
  exact ⟨⟨⟨rfl, m5CpaEraseEventsE_legFixOkE _ rfl⟩, rfl, ⟨rfl, trivial⟩, rfl⟩, rfl⟩))

local macro "close_cpa_persist" : tactic => `(tactic| (
  simp only [Comp.allOpsE, Expr.allOpsE, Bool.and_eq_true]
  exact ⟨⟨⟨rfl, m5PersistPreparedSendE_legFixOkE _ _ rfl rfl⟩, rfl, ⟨rfl, trivial⟩, rfl⟩, rfl⟩))

theorem m5CpaFinishNormalSendHC_legFixOkE {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy)
    (metaV : Var Γ₃ m5CpaMetaTy) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (m5CpaFinishNormalSendHC p mst metaV sh (Δ := Δ)).allOpsE legFixOkE = true := by
  unfold m5CpaFinishNormalSendHC
  refine allOpsE_bind_of (m5CpaSampleCkKC_legFixOkE _ _ rfl rfl)
    (allOpsE_bind_of rfl (allOpsE_caseOpt_of rfl ?_ ?_))
  · close_cpa_persist
  · refine allOpsE_bind_of (by as_aux_lemma => kernel_rfl) ?_; close_cpa_finish_tail

theorem m5CpaFinishPreSendHC_legFixOkE {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy)
    (metaV : Var Γ₃ m5CpaMetaTy) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (m5CpaFinishPreSendHC p mst metaV sh (Δ := Δ)).allOpsE legFixOkE = true := by
  unfold m5CpaFinishPreSendHC
  refine allOpsE_bind_of (m5CpaSampleCkKC_legFixOkE _ _ rfl rfl)
    (allOpsE_bind_of rfl (allOpsE_caseOpt_of rfl ?_ ?_))
  · close_cpa_persist
  · refine allOpsE_bind_of (by as_aux_lemma => kernel_rfl) (allOpsE_cite_of rfl rfl ?_)
    close_cpa_finish_tail

theorem m5CpaSendPreClosedHC_legFixOkE (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    (m5CpaSendPreClosedHC S K_on K_ro opk).allOpsE legFixOkE = true := by
  unfold m5CpaSendPreClosedHC m5CpaSendPreHC
  refine allOpsE_bind_of rfl (allOpsE_bind_of rfl (allOpsE_bind_of rfl (allOpsE_bind_of rfl (allOpsE_bind_of rfl ?_))))
  refine allOpsE_cite_of (by cases opk <;> rfl) rfl
    (allOpsE_bind_of (prepareAuthM5SendHC_legFixOkE false S K_on K_ro opk _ _ _ rfl)
      (allOpsE_caseOpt_of rfl rfl (m5CpaFinishPreSendHC_legFixOkE _ _ _ _)))

theorem m5CpaSendPostClosedHC_legFixOkE (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    (m5CpaSendPostClosedHC S K_on K_ro opk).allOpsE legFixOkE = true := by
  unfold m5CpaSendPostClosedHC m5CpaSendPostHC
  refine allOpsE_bind_of rfl (allOpsE_bind_of rfl (allOpsE_bind_of rfl (allOpsE_bind_of rfl (allOpsE_bind_of rfl ?_))))
  refine allOpsE_cite_of (by cases opk <;> rfl) rfl
    (allOpsE_bind_of (prepareAuthM5SendHC_legFixOkE false S K_on K_ro opk _ _ _ rfl)
      (allOpsE_caseOpt_of rfl rfl (m5CpaFinishNormalSendHC_legFixOkE _ _ _ _)))

theorem m5CpaResumeLegHC_legFixOkE :
    m5CpaResumeLegHC.allOpsE legFixOkE = true := by
  unfold m5CpaResumeLegHC
  refine allOpsE_bind_of rfl (allOpsE_bind_of rfl (allOpsE_bind_of rfl
    (allOpsE_bind_of rfl (allOpsE_bind_of rfl ?_))))
  refine allOpsE_bind_of (by simp only [Comp.allOpsE]; exact m5GetDBytesE_legFixOkE _ rfl) ?_
  refine allOpsE_bind_of rfl (allOpsE_bind_of rfl (allOpsE_bind_of rfl
    (allOpsE_bind_of rfl (allOpsE_bind_of rfl (allOpsE_bind_of rfl ?_)))))
  refine allOpsE_bind_of (finishAuthM5SendNoPHC_legFixOkE _ _ _ _ _ _ _ _ _ _ _
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_
  simp only [Comp.allOpsE, Expr.allOpsE, Bool.and_eq_true]
  exact ⟨⟨⟨rfl, m5CpaEraseEventsE_legFixOkE _ rfl⟩, rfl, ⟨rfl, trivial⟩, rfl⟩, rfl⟩

private theorem cpaM5BaseArmC_allOpsE {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ
        _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.RSM5)
    (hStep : (step (Γ₁ := [authM5StateTy, .prod authM5StateTy arg])
      (Γ₂ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (Δ := [arg, authM5StateTy, .prod authM5StateTy arg]) .zero .zero).allOpsE legFixOkE = true)
    {Γ : List (Ty pqAtomicSig)} :
    (cpaM5BaseArmC step (Γ := Γ)).allOpsE pqFixOkE = true := by
  unfold cpaM5BaseArmC
  exact allOpsE_bind_of (liftM5Comp1_allOpsE queryFixOk_tlAuthPrim _ _ rfl
    (allOpsE_bind_of rfl (allOpsE_bind_of rfl hStep))) rfl

private theorem cpaM5RecvArmHC_allOpsE (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)} :
    (cpaM5RecvArmHC S F opk (Γ := Γ)).allOpsE pqFixOkE = true := by
  unfold cpaM5RecvArmHC
  exact shadowBindC_allOpsE _ _
    (allOpsE_bind_of (liftM5Comp1_allOpsE queryFixOk_tlAuthPrim _ _ rfl
      (m5CpaRecvClosedHC_legFixOkE S F.K_on F.K_ro opk)) rfl)
    (allOpsE_bind_of (syncM5ShadowRespC_allOpsE F.K_cap _ _ rfl rfl) rfl)

private theorem cpaM5SendPostArmHC_allOpsE (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)} :
    (cpaM5SendPostArmHC S F opk (Γ := Γ)).allOpsE pqFixOkE = true := by
  unfold cpaM5SendPostArmHC
  exact shadowBindC_allOpsE _ _
    (liftM5Comp1_allOpsE queryFixOk_tlAuthPrim _ _ rfl
      (m5CpaSendPostClosedHC_legFixOkE S F.K_on F.K_ro opk))
    (allOpsE_bind_of (syncM5ShadowRespC_allOpsE F.K_cap _ _ rfl rfl) rfl)

private theorem cpaM5SendPreArmHC_allOpsE (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)} :
    (cpaM5SendPreArmHC S F opk (Γ := Γ)).allOpsE pqFixOkE = true := by
  unfold cpaM5SendPreArmHC
  exact allOpsE_bind_of
    (liftM5Comp1_allOpsE queryFixOk_tlAuthPrim _ _ rfl
      (m5CpaSendPreClosedHC_legFixOkE S F.K_on F.K_ro opk))
    (allOpsE_caseSum_of rfl (allOpsE_bind_of (syncM5ShadowRespC_allOpsE F.K_cap _ _ rfl rfl) rfl) rfl)

theorem cpaM5KindInitHC_allOpsE (S : Setup) (b : QueryBudget) :
    (cpaM5KindInitHC S b).allOpsE pqFixOkE = true :=
  shadowInitC_allOpsE _ _ (cpaM5KindInitC_allOpsE S b) rfl

theorem cpaM5KindHandlePreHC_allOpsE (S : Setup) (F : AuthKindFuels) :
    (cpaM5KindHandlePreHC S F).allOpsE pqFixOkE = true := by
  unfold cpaM5KindHandlePreHC cpaM5WrapInlH
  exact dispatchAuthQ_allOpsE_of rfl
    (allOpsE_bind_of (shadowArmC_allOpsE _ (cpaM5BaseArmC_allOpsE _ (m5InitPrin1KeyB_legFixOkE false F.K_on _ _))) rfl)
    (allOpsE_bind_of (shadowArmC_allOpsE _ (cpaM5BaseArmC_allOpsE _ (m5CorruptB_legFixOkE false F.K_on _ _))) rfl)
    (allOpsE_bind_of (shadowArmC_allOpsE _ (cpaM5BaseArmC_allOpsE _ (m5GenSpkB_legFixOkE false F.K_on _ _))) rfl)
    (allOpsE_bind_of (shadowArmC_allOpsE _ (cpaM5BaseArmC_allOpsE _ (m5GenOpkB_legFixOkE false F.K_on _ _))) rfl)
    (cpaM5SendPreArmHC_allOpsE S F true) (cpaM5SendPreArmHC_allOpsE S F false)
    (allOpsE_bind_of (cpaM5RecvArmHC_allOpsE S F true) rfl) (allOpsE_bind_of (cpaM5RecvArmHC_allOpsE S F false) rfl)
    (allOpsE_bind_of (shadowArmC_allOpsE _ (allOpsE_bind_of
        (roM5ShadowArmC_allOpsE aiAuthPrim false F.K_cap _ _ rfl rfl) rfl)) rfl)
    (allOpsE_bind_of (shadowArmC_allOpsE _ (allOpsE_bind_of
        (roRootM5ShadowArmC_allOpsE aiAuthPrim false F.K_cap _ _ rfl rfl) rfl)) rfl)
    rfl (allOpsE_bind_of (shadowArmC_allOpsE _ (cpaM5BaseArmC_allOpsE _ (m5RegisterB_legFixOkE false _ _))) rfl)

theorem cpaM5KindChDoneHC_allOpsE :
    cpaM5KindChDoneHC.allOpsE pqFixOkE = true :=
  shadowFstC_allOpsE _ cpaM5KindChDoneC_allOpsE

theorem cpaM5KindResumeHC_allOpsE (S : Setup) :
    (cpaM5KindResumeHC S).allOpsE pqFixOkE = true :=
  allOpsE_bind_of (liftM5Comp1_allOpsE queryFixOk_tlAuthPrim _ _ rfl m5CpaResumeLegHC_legFixOkE) rfl

theorem cpaM5KindHandlePostHC_allOpsE (S : Setup) (F : AuthKindFuels) :
    (cpaM5KindHandlePostHC S F).allOpsE pqFixOkE = true := by
  unfold cpaM5KindHandlePostHC
  exact dispatchAuthQ_allOpsE_of rfl
    (shadowArmC_allOpsE _ (cpaM5BaseArmC_allOpsE _ (m5InitPrin1KeyB_legFixOkE false F.K_on _ _)))
    (shadowArmC_allOpsE _ (cpaM5BaseArmC_allOpsE _ (m5CorruptB_legFixOkE false F.K_on _ _)))
    (shadowArmC_allOpsE _ (cpaM5BaseArmC_allOpsE _ (m5GenSpkB_legFixOkE false F.K_on _ _)))
    (shadowArmC_allOpsE _ (cpaM5BaseArmC_allOpsE _ (m5GenOpkB_legFixOkE false F.K_on _ _)))
    (cpaM5SendPostArmHC_allOpsE S F true) (cpaM5SendPostArmHC_allOpsE S F false)
    (cpaM5RecvArmHC_allOpsE S F true) (cpaM5RecvArmHC_allOpsE S F false)
    (shadowArmC_allOpsE _ (allOpsE_bind_of (roM5ShadowArmC_allOpsE aiAuthPrim false F.K_cap _ _ rfl rfl) rfl))
    (shadowArmC_allOpsE _ (allOpsE_bind_of (roRootM5ShadowArmC_allOpsE aiAuthPrim false F.K_cap _ _ rfl rfl) rfl))
    rfl (shadowArmC_allOpsE _ (cpaM5BaseArmC_allOpsE _ (m5RegisterB_legFixOkE false _ _)))

theorem cpaM5KindFinishHC_allOpsE (S : Setup) (F : AuthKindFuels) :
    (cpaM5KindFinishHC S F).allOpsE pqFixOkE = true :=
  shadowFstC_allOpsE _ (cpaM5KindFinishC_allOpsE S F)

theorem aeadCpaM5_1KeyKindProgH_fix (S : Setup) (b : QueryBudget) :
    (aeadCpaM5_1KeyKindProgH S b).allOpsE pqFixOkE = true :=
  Computational.Proofs.SignalPqxdh.LegFixOkBase.TwoStageCostedReduction.allOpsE_of
    (cpaM5KindInitHC_allOpsE S b) (cpaM5KindHandlePreHC_allOpsE S _)
    (cpaM5KindHandlePostHC_allOpsE S _) cpaM5KindChDoneHC_allOpsE
    (cpaM5KindResumeHC_allOpsE S) (cpaM5KindFinishHC_allOpsE S _)

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaHFix
