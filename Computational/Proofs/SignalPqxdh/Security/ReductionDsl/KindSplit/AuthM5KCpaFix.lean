/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpa -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.PqFixFacts -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.PqFixLift -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseFix
import Computational.Proofs.SignalPqxdh.PqFixRename
import Computational.Proofs.SignalPqxdh.LegFixOkBase
import Computational.Proofs.WordRAM.Compile.LenAIRfl

/-!
# `allOpsE pqFixOkE` Proofs for `aeadCpaM5_1KeyKindProg`

Composes `AuthM5KBaseFix` with per-block `legFixOkE` proofs for the CPA-specific `pqxdhOps`
subroutines to prove `(aeadCpaM5_1KeyKindProg S b).allOpsE pqFixOkE = true`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaFix

open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface B)
open _root_.ReductionDsl (Ty Var Expr Comp Iface TwoStageCostedReduction pqAtomicSig pqAtomicOps PB)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  embedTy tlAuthPrim aiAuthPrim)
open _root_.Computational.Proofs.SignalPqxdh.PqFixFacts (pqFixOkE)
open _root_.Computational.Proofs.SignalPqxdh.PqFixLift (
  legFixOkE queryFixOk_tlAuthPrim)
open _root_.Computational.Proofs.SignalPqxdh.PqFixRename (
  compRename_allOpsE_pqFixOkE)
open _root_.Computational.Proofs.SignalPqxdh.LegFixOkBase (
  allOpsE_bind_of allOpsE_cite_of allOpsE_caseSum_of)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  PT Ext sendQTy recvQTy)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels dispatchAuthQ authQueryAtomicTy authSendQAtomicTy authRecvQAtomicTy)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (
  authM5StateTy preparedM5SendTy preparedM5RecvTy
  m5InitPrin1KeyB m5CorruptB m5GenSpkB m5GenOpkB m5RegisterB)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseFix (
  liftM5Comp1_allOpsE roM5ShadowArmC_allOpsE roRootM5ShadowArmC_allOpsE syncM5ShadowRespC_allOpsE
  m5PersistPreparedSendE_legFixOkE finishAuthM5SendNoPE_legFixOkE
  m5InitPrin1KeyB_legFixOkE m5CorruptB_legFixOkE m5GenSpkB_legFixOkE
  m5GenOpkB_legFixOkE m5RegisterB_legFixOkE
  prepareAuthM5SendKC_legFixOkE prepareAuthM5RecvKC_legFixOkE finishAuthM5RecvKC_legFixOkE
  evalIdealRootCacheKC_legFixOkE finishRecvG3_7TailKC_legFixOkE finalizeAuthM5ClosedKC_legFixOkE)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpa (
  m5CpaMetaTy m5CpaShadowStTy m5CpaPreAtomTy m5CpaEraseEventsE m5GetDBytesE
  m5CpaSampleCkKC evalRecvScheduleForcedNoneKC m5CpaRecvKC m5CpaRecvClosedKC
  m5CpaFinishNormalSendKC m5CpaFinishPreSendKC m5CpaSendPreKC m5CpaSendPostKC
  m5CpaSendPreClosedKC m5CpaSendPostClosedKC
  m5CpaInitLegC m5CpaChDoneLegC m5CpaResumeLegC
  cpaM5WrapInl cpaM5BaseArmC cpaM5RoArmC cpaM5RoRootArmC cpaM5RecvArmC
  cpaM5SendPreArmC cpaM5SendPostArmC
  cpaM5KindInitC cpaM5KindHandlePreC cpaM5KindChDoneC cpaM5KindResumeC
  cpaM5KindHandlePostC cpaM5KindFinishC aeadCpaM5_1KeyKindProg)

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

theorem m5CpaEraseEventsE_legFixOkE {Γ : List PT} (m : Expr pqxdhOps Γ authM5StateTy)
    (hm : m.allOpsE legFixOkE = true) :
    (m5CpaEraseEventsE m).allOpsE legFixOkE = true := by
  simp only [m5CpaEraseEventsE, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet,
    Expr.allOpsE, hm, Bool.true_and]
  as_aux_lemma => kernel_rfl

theorem m5GetDBytesE_legFixOkE {w : ℕ+} {Γ : List PT} (o : Expr pqxdhOps Γ (.opt (B w)))
    (ho : o.allOpsE legFixOkE = true) :
    (m5GetDBytesE o).allOpsE legFixOkE = true := by
  simp only [m5GetDBytesE, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eCaseOpt,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.litB,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v,
    Expr.allOpsE, ho, Bool.true_and, Bool.and_true]
  rfl

theorem m5CpaSampleCkKC_legFixOkE {Γ : List PT}
    (isIdeal : Expr pqxdhOps Γ .bool) (ck1_0 : Expr pqxdhOps Γ (B 32))
    (h1 : isIdeal.allOpsE legFixOkE = true) (h2 : ck1_0.allOpsE legFixOkE = true) :
    (m5CpaSampleCkKC isIdeal ck1_0).allOpsE legFixOkE = true := by
  unfold m5CpaSampleCkKC
  refine allOpsE_bind_of (by simp only [Comp.allOpsE, Expr.allOpsE, h1, h2, Bool.and_self]) ?_
  as_aux_lemma => kernel_rfl

theorem evalRecvScheduleForcedNoneKC_legFixOkE (K_on K_ro : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (p : Var Γ₂ preparedM5RecvTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (evalRecvScheduleForcedNoneKC K_on K_ro mst p (Δ := Δ)).allOpsE legFixOkE = true := by
  unfold evalRecvScheduleForcedNoneKC
  refine allOpsE_bind_of rfl ?_
  refine allOpsE_caseOpt_of rfl ?_ ?_
  · refine allOpsE_bind_of (by as_aux_lemma => kernel_rfl) ?_
    refine allOpsE_bind_of (by as_aux_lemma => kernel_rfl) ?_
    refine allOpsE_cite_of rfl rfl ?_
    refine allOpsE_bind_of rfl (allOpsE_bind_of rfl ?_)
    exact finishRecvG3_7TailKC_legFixOkE _ _ _ _ _ _ _ _ _ _ _
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · refine allOpsE_cite_of rfl ?_ ?_
    · refine allOpsE_bind_of rfl ?_
      refine allOpsE_caseOpt_of rfl rfl ?_
      refine allOpsE_cite_of (by as_aux_lemma => kernel_rfl) (by as_aux_lemma => kernel_rfl) rfl
    · refine allOpsE_bind_of (evalIdealRootCacheKC_legFixOkE K_on _ _ _ rfl rfl rfl) rfl

theorem m5CpaRecvClosedKC_legFixOkE (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    (m5CpaRecvClosedKC S K_on K_ro opk).allOpsE legFixOkE = true := by
  unfold m5CpaRecvClosedKC m5CpaRecvKC
  refine allOpsE_bind_of rfl (allOpsE_bind_of rfl ?_)
  refine allOpsE_bind_of (prepareAuthM5RecvKC_legFixOkE false S K_on opk _ _) ?_
  refine allOpsE_caseOpt_of rfl rfl ?_
  refine allOpsE_bind_of rfl ?_
  refine allOpsE_bind_of (evalRecvScheduleForcedNoneKC_legFixOkE K_on K_ro _ _) ?_
  refine allOpsE_bind_of rfl ?_
  refine allOpsE_bind_of (finishAuthM5RecvKC_legFixOkE false S K_on _ _ rfl) ?_
  simp only [Comp.allOpsE, Expr.allOpsE, Bool.and_eq_true]
  exact ⟨rfl, m5CpaEraseEventsE_legFixOkE _ rfl⟩

theorem m5CpaFinishNormalSendKC_legFixOkE {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) (metaV : Var Γ₃ m5CpaMetaTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5CpaFinishNormalSendKC p mst metaV (Δ := Δ)).allOpsE legFixOkE = true := by
  unfold m5CpaFinishNormalSendKC
  refine allOpsE_bind_of (m5CpaSampleCkKC_legFixOkE _ _ rfl rfl) ?_
  refine allOpsE_bind_of rfl ?_
  refine allOpsE_caseOpt_of rfl ?_ ?_
  · simp only [Comp.allOpsE, Expr.allOpsE, Bool.and_eq_true]
    exact ⟨⟨rfl, m5PersistPreparedSendE_legFixOkE _ _ rfl rfl⟩, rfl, ⟨rfl, trivial⟩, rfl⟩
  · refine allOpsE_bind_of (by as_aux_lemma => kernel_rfl) ?_
    refine allOpsE_bind_of (by as_aux_lemma => kernel_rfl) ?_
    refine allOpsE_bind_of rfl ?_
    refine allOpsE_bind_of ?_ ?_
    · exact finishAuthM5SendNoPE_legFixOkE _ _ _ _ _ _ _ _ _ _
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · simp only [Comp.allOpsE, Expr.allOpsE, Bool.and_eq_true]
      exact ⟨⟨rfl, m5CpaEraseEventsE_legFixOkE _ rfl⟩, rfl, ⟨rfl, trivial⟩, rfl⟩

theorem m5CpaFinishPreSendKC_legFixOkE {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) (metaV : Var Γ₃ m5CpaMetaTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5CpaFinishPreSendKC p mst metaV (Δ := Δ)).allOpsE legFixOkE = true := by
  unfold m5CpaFinishPreSendKC
  refine allOpsE_bind_of (m5CpaSampleCkKC_legFixOkE _ _ rfl rfl) ?_
  refine allOpsE_bind_of rfl ?_
  refine allOpsE_caseOpt_of rfl ?_ ?_
  · simp only [Comp.allOpsE, Expr.allOpsE, Bool.and_eq_true]
    exact ⟨⟨rfl, m5PersistPreparedSendE_legFixOkE _ _ rfl rfl⟩, rfl, ⟨rfl, trivial⟩, rfl⟩
  · refine allOpsE_bind_of (by as_aux_lemma => kernel_rfl) ?_
    refine allOpsE_cite_of rfl rfl ?_
    refine allOpsE_bind_of (by as_aux_lemma => kernel_rfl) ?_
    refine allOpsE_bind_of rfl ?_
    refine allOpsE_bind_of ?_ ?_
    · exact finishAuthM5SendNoPE_legFixOkE _ _ _ _ _ _ _ _ _ _
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · simp only [Comp.allOpsE, Expr.allOpsE, Bool.and_eq_true]
      exact ⟨⟨rfl, m5CpaEraseEventsE_legFixOkE _ rfl⟩, rfl, ⟨rfl, trivial⟩, rfl⟩

theorem m5CpaSendPreClosedKC_legFixOkE (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    (m5CpaSendPreClosedKC S K_on K_ro opk).allOpsE legFixOkE = true := by
  unfold m5CpaSendPreClosedKC m5CpaSendPreKC
  refine allOpsE_bind_of rfl (allOpsE_bind_of rfl (allOpsE_bind_of rfl ?_))
  refine allOpsE_bind_of rfl ?_
  refine allOpsE_cite_of (by cases opk <;> rfl) rfl ?_
  refine allOpsE_bind_of (prepareAuthM5SendKC_legFixOkE false S K_on K_ro opk _ _ _ rfl) ?_
  refine allOpsE_caseOpt_of rfl rfl ?_
  exact m5CpaFinishPreSendKC_legFixOkE _ _ _

theorem m5CpaSendPostClosedKC_legFixOkE (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    (m5CpaSendPostClosedKC S K_on K_ro opk).allOpsE legFixOkE = true := by
  unfold m5CpaSendPostClosedKC m5CpaSendPostKC
  refine allOpsE_bind_of rfl (allOpsE_bind_of rfl (allOpsE_bind_of rfl ?_))
  refine allOpsE_bind_of rfl ?_
  refine allOpsE_cite_of (by cases opk <;> rfl) rfl ?_
  refine allOpsE_bind_of (prepareAuthM5SendKC_legFixOkE false S K_on K_ro opk _ _ _ rfl) ?_
  refine allOpsE_caseOpt_of rfl rfl ?_
  exact m5CpaFinishNormalSendKC_legFixOkE _ _ _

theorem m5CpaInitLegC_legFixOkE (S : Setup) (qTot : ℕ) :
    (m5CpaInitLegC S qTot).allOpsE legFixOkE = true := by
  as_aux_lemma => kernel_rfl

theorem m5CpaChDoneLegC_legFixOkE :
    m5CpaChDoneLegC.allOpsE legFixOkE = true := by
  as_aux_lemma => kernel_rfl

theorem m5CpaResumeLegC_legFixOkE :
    m5CpaResumeLegC.allOpsE legFixOkE = true := by
  unfold m5CpaResumeLegC
  refine allOpsE_bind_of rfl (allOpsE_bind_of rfl (allOpsE_bind_of rfl (allOpsE_bind_of rfl ?_)))
  refine allOpsE_bind_of (by simp only [Comp.allOpsE]; exact m5GetDBytesE_legFixOkE _ rfl) ?_
  refine allOpsE_bind_of rfl (allOpsE_bind_of rfl (allOpsE_bind_of rfl
    (allOpsE_bind_of rfl (allOpsE_bind_of rfl (allOpsE_bind_of rfl ?_)))))
  refine allOpsE_bind_of ?_ ?_
  · exact finishAuthM5SendNoPE_legFixOkE _ _ _ _ _ _ _ _ _ _
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · simp only [Comp.allOpsE, Expr.allOpsE, Bool.and_eq_true]
    exact ⟨⟨rfl, m5CpaEraseEventsE_legFixOkE _ rfl⟩, rfl, ⟨rfl, trivial⟩, rfl⟩

/-! ## Atomic Stage Components & `aeadCpaM5_1KeyKindProg_fix` -/

private theorem cpaM5WrapInl_allOpsE {a : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {m : Comp pqAtomicOps _root_.SignalPqxdh.Costed.pqAuthPrimIface (a :: m5CpaShadowStTy :: Γ)
      (.prod _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authRespAtomicTy
        m5CpaShadowStTy)}
    (hm : m.allOpsE pqFixOkE = true) :
    (cpaM5WrapInl m).allOpsE pqFixOkE = true :=
  allOpsE_bind_of hm rfl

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
  refine allOpsE_bind_of ?_ rfl
  refine liftM5Comp1_allOpsE queryFixOk_tlAuthPrim _ _ rfl ?_
  exact allOpsE_bind_of rfl (allOpsE_bind_of rfl hStep)

private theorem cpaM5RoArmC_allOpsE (cap : ℕ) {Γ : List (Ty pqAtomicSig)} :
    (cpaM5RoArmC cap (Γ := Γ)).allOpsE pqFixOkE = true :=
  allOpsE_bind_of (roM5ShadowArmC_allOpsE aiAuthPrim false cap _ _ rfl rfl) rfl

private theorem cpaM5RoRootArmC_allOpsE (cap : ℕ) {Γ : List (Ty pqAtomicSig)} :
    (cpaM5RoRootArmC cap (Γ := Γ)).allOpsE pqFixOkE = true :=
  allOpsE_bind_of (roRootM5ShadowArmC_allOpsE aiAuthPrim false cap _ _ rfl rfl) rfl

private theorem cpaM5RecvArmC_allOpsE (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)} :
    (cpaM5RecvArmC S F opk (Γ := Γ)).allOpsE pqFixOkE = true := by
  unfold cpaM5RecvArmC
  refine allOpsE_bind_of
    (liftM5Comp1_allOpsE queryFixOk_tlAuthPrim _ _ rfl (m5CpaRecvClosedKC_legFixOkE S F.K_on F.K_ro opk)) ?_
  exact allOpsE_bind_of (syncM5ShadowRespC_allOpsE F.K_cap _ _ rfl rfl) rfl

private theorem cpaM5SendPreArmC_allOpsE (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)} :
    (cpaM5SendPreArmC S F opk (Γ := Γ)).allOpsE pqFixOkE = true := by
  unfold cpaM5SendPreArmC
  refine allOpsE_bind_of
    (liftM5Comp1_allOpsE queryFixOk_tlAuthPrim _ _ rfl (m5CpaSendPreClosedKC_legFixOkE S F.K_on F.K_ro opk)) ?_
  exact allOpsE_caseSum_of rfl
    (allOpsE_bind_of (syncM5ShadowRespC_allOpsE F.K_cap _ _ rfl rfl) rfl) rfl

private theorem cpaM5SendPostArmC_allOpsE (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)} :
    (cpaM5SendPostArmC S F opk (Γ := Γ)).allOpsE pqFixOkE = true := by
  unfold cpaM5SendPostArmC
  refine allOpsE_bind_of
    (liftM5Comp1_allOpsE queryFixOk_tlAuthPrim _ _ rfl (m5CpaSendPostClosedKC_legFixOkE S F.K_on F.K_ro opk)) ?_
  exact allOpsE_bind_of (syncM5ShadowRespC_allOpsE F.K_cap _ _ rfl rfl) rfl

theorem cpaM5KindInitC_allOpsE (S : Setup) (b : QueryBudget) :
    (cpaM5KindInitC S b).allOpsE pqFixOkE = true := by
  unfold cpaM5KindInitC
  refine allOpsE_bind_of
    (liftM5Comp1_allOpsE queryFixOk_tlAuthPrim _ _ rfl (m5CpaInitLegC_legFixOkE S b.q_total)) ?_
  as_aux_lemma => kernel_rfl

theorem cpaM5KindHandlePreC_allOpsE (S : Setup) (F : AuthKindFuels) :
    (cpaM5KindHandlePreC S F).allOpsE pqFixOkE = true := by
  unfold cpaM5KindHandlePreC
  exact dispatchAuthQ_allOpsE_of rfl
    (cpaM5WrapInl_allOpsE (cpaM5BaseArmC_allOpsE _ (m5InitPrin1KeyB_legFixOkE false F.K_on _ _)))
    (cpaM5WrapInl_allOpsE (cpaM5BaseArmC_allOpsE _ (m5CorruptB_legFixOkE false F.K_on _ _)))
    (cpaM5WrapInl_allOpsE (cpaM5BaseArmC_allOpsE _ (m5GenSpkB_legFixOkE false F.K_on _ _)))
    (cpaM5WrapInl_allOpsE (cpaM5BaseArmC_allOpsE _ (m5GenOpkB_legFixOkE false F.K_on _ _)))
    (cpaM5SendPreArmC_allOpsE S F true)
    (cpaM5SendPreArmC_allOpsE S F false)
    (cpaM5WrapInl_allOpsE (cpaM5RecvArmC_allOpsE S F true))
    (cpaM5WrapInl_allOpsE (cpaM5RecvArmC_allOpsE S F false))
    (cpaM5WrapInl_allOpsE (cpaM5RoArmC_allOpsE F.K_cap))
    (cpaM5WrapInl_allOpsE (cpaM5RoRootArmC_allOpsE F.K_cap))
    rfl
    (cpaM5WrapInl_allOpsE (cpaM5BaseArmC_allOpsE _ (m5RegisterB_legFixOkE false _ _)))

theorem cpaM5KindChDoneC_allOpsE :
    cpaM5KindChDoneC.allOpsE pqFixOkE = true :=
  liftM5Comp1_allOpsE queryFixOk_tlAuthPrim _ _ rfl m5CpaChDoneLegC_legFixOkE

theorem cpaM5KindResumeC_allOpsE (S : Setup) :
    (cpaM5KindResumeC S).allOpsE pqFixOkE = true :=
  allOpsE_bind_of (liftM5Comp1_allOpsE queryFixOk_tlAuthPrim _ _ rfl m5CpaResumeLegC_legFixOkE) rfl

theorem cpaM5KindHandlePostC_allOpsE (S : Setup) (F : AuthKindFuels) :
    (cpaM5KindHandlePostC S F).allOpsE pqFixOkE = true := by
  unfold cpaM5KindHandlePostC
  exact dispatchAuthQ_allOpsE_of rfl
    (cpaM5BaseArmC_allOpsE _ (m5InitPrin1KeyB_legFixOkE false F.K_on _ _))
    (cpaM5BaseArmC_allOpsE _ (m5CorruptB_legFixOkE false F.K_on _ _))
    (cpaM5BaseArmC_allOpsE _ (m5GenSpkB_legFixOkE false F.K_on _ _))
    (cpaM5BaseArmC_allOpsE _ (m5GenOpkB_legFixOkE false F.K_on _ _))
    (cpaM5SendPostArmC_allOpsE S F true)
    (cpaM5SendPostArmC_allOpsE S F false)
    (cpaM5RecvArmC_allOpsE S F true)
    (cpaM5RecvArmC_allOpsE S F false)
    (cpaM5RoArmC_allOpsE F.K_cap)
    (cpaM5RoRootArmC_allOpsE F.K_cap)
    rfl
    (cpaM5BaseArmC_allOpsE _ (m5RegisterB_legFixOkE false _ _))

theorem cpaM5KindFinishC_allOpsE (S : Setup) (F : AuthKindFuels) :
    (cpaM5KindFinishC S F).allOpsE pqFixOkE = true :=
  liftM5Comp1_allOpsE queryFixOk_tlAuthPrim _ _ rfl (finalizeAuthM5ClosedKC_legFixOkE false S F.K_on)

theorem aeadCpaM5_1KeyKindProg_fix (S : Setup) (b : QueryBudget) :
    (aeadCpaM5_1KeyKindProg S b).allOpsE pqFixOkE = true :=
  Computational.Proofs.SignalPqxdh.LegFixOkBase.TwoStageCostedReduction.allOpsE_of
    (cpaM5KindInitC_allOpsE S b)
    (cpaM5KindHandlePreC_allOpsE S _)
    (cpaM5KindHandlePostC_allOpsE S _)
    cpaM5KindChDoneC_allOpsE
    (cpaM5KindResumeC_allOpsE S)
    (cpaM5KindFinishC_allOpsE S _)

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaFix
