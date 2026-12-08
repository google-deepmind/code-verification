/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntH -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.PqFixFacts -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.PqFixLift
import Computational.Proofs.SignalPqxdh.PqFixRename
import Computational.Proofs.SignalPqxdh.LegFixOkBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseFix
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseHFix
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntFix
import Computational.Proofs.WordRAM.Compile.LenAIRfl

/-!
# `allOpsE pqFixOkE` Proof for `prfHmacM5_1KeyKindProgH`

Proves fixed-width operator side conditions (`legFixOkE` on each hoisted `pqxdhOps` component and
`pqFixOkE` on the hoisted atomic program `prfHmacM5_1KeyKindProgH S b`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntHFix

open _root_.SignalPqxdh (Setup QueryBudget authMaxWireLen)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface B)
open _root_.ReductionDsl (Ty Var Expr Comp CostedReduction pqAtomicSig pqAtomicOps PB)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (tlPrfHmac aiPrfHmac)
open _root_.Computational.Proofs.SignalPqxdh.PqFixFacts (pqFixOkE)
open _root_.Computational.Proofs.SignalPqxdh.PqFixLift (
  legFixOkE mapExpr_allOpsE queryFixOk_tlPrfHmac)
open _root_.Computational.Proofs.SignalPqxdh.PqFixRename (
  exprRename_allOpsE_pqFixOkE compRename_allOpsE_pqFixOkE)
open _root_.Computational.Proofs.SignalPqxdh.LegFixOkBase (
  allOpsE_bind_of allOpsE_cite_of allOpsE_caseSum_of)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (PT Ext idealShadowTy)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels dispatchAuthQ liftExpr2 authQueryAtomicTy authSendQAtomicTy authRecvQAtomicTy)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (
  authM5StateTy preparedM5SendTy preparedM5RecvTy mkKeyTy
  m5InitPrin1KeyB m5CorruptB m5GenSpkB m5GenOpkB m5RegisterB)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseFix (
  liftPrimComp_allOpsE_legFixOkE liftM5Comp1_allOpsE liftM5PrimChal1_allOpsE
  roM5ShadowArmC_allOpsE roRootM5ShadowArmC_allOpsE syncM5ShadowRespC_allOpsE
  m5InitPrin1KeyB_legFixOkE m5CorruptB_legFixOkE m5GenSpkB_legFixOkE m5GenOpkB_legFixOkE
  m5RegisterB_legFixOkE finishAuthM5RecvKC_legFixOkE)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseHFix (
  shadowArmC_allOpsE shadowFstC_allOpsE shadowInitC_allOpsE shadowBindC_allOpsE
  prepareAuthM5SendHC_legFixOkE finishNonIdealSendHC_legFixOkE finishUnifSendHC_legFixOkE
  prepareAuthM5RecvHC_legFixOkE)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt (
  armAStTy armSStTy armBStTy intArmAtomicTy addNonB2IfSBAtomicE
  m5IntARecvSchedC m5IntSRecvSchedC m5IntBTagChalC m5IntBRecvPreC m5IntBRecvSchedC
  m5IntBaseArmC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntFix (
  prfHmacM5InitC_fix prfHmacM5FinishC_fix)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntH (
  m5IntASendTailHC m5IntSSendTailHC m5IntBSendTailHC
  m5IntSendHC m5IntRecvHC
  prfHmacM5InitHC m5IntSendArmHC m5IntRecvArmHC prfHmacM5HandleHC prfHmacM5FinishHC
  prfHmacM5_1KeyKindProgH)

private theorem allOpsE_caseOpt_of {S : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops S}
    {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface S T}
    {pe : Computational.Proofs.ReductionDsl.RunFixFits.OpArgPred O}
    {Γ : List (Ty S)} {a t : Ty S} {e : Expr O Γ (.opt a)}
    {n : Comp O I Γ t} {s : Comp O I (a :: Γ) t}
    (he : e.allOpsE pe = true) (hn : n.allOpsE pe = true) (hs : s.allOpsE pe = true) :
    (Comp.caseOpt e n s).allOpsE pe = true := by
  simp only [Comp.allOpsE, he, hn, hs, Bool.and_self]

/-! ## Hoisted `pqxdhOps` Arm `legFixOkE` Lemmas -/

private theorem addNonB2IfSBAtomicE_allOpsE {Γ : List (Ty pqAtomicSig)}
    (armE : Expr pqAtomicOps Γ intArmAtomicTy) (rkE : Expr pqAtomicOps Γ (PB 32))
    (h1 : armE.allOpsE pqFixOkE = true) (h2 : rkE.allOpsE pqFixOkE = true) :
    (addNonB2IfSBAtomicE armE rkE).allOpsE pqFixOkE = true := by
  unfold addNonB2IfSBAtomicE liftExpr2
  simp only [Expr.allOpsE, Bool.and_eq_true]
  refine ⟨h2, (exprRename_allOpsE_pqFixOkE _ _).trans h1,
    (exprRename_allOpsE_pqFixOkE _ _).trans ((mapExpr_allOpsE _).trans ?_)⟩
  as_aux_lemma => kernel_rfl

private theorem m5IntASendTailHC_legFixOkE (K_on : ℕ) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy)
    (aSt : Var Γ₃ armAStTy) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (m5IntASendTailHC K_on p mst aSt sh (Δ := Δ)).allOpsE legFixOkE = true := by
  unfold m5IntASendTailHC
  refine allOpsE_cite_of rfl ?_ ?_
  · as_aux_lemma => kernel_rfl
  · refine allOpsE_bind_of (liftPrimComp_allOpsE_legFixOkE _ (finishNonIdealSendHC_legFixOkE p mst sh)) ?_
    rfl

private theorem m5IntSSendTailHC_legFixOkE {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy)
    (sSt : Var Γ₃ armSStTy) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (m5IntSSendTailHC p mst sSt sh (Δ := Δ)).allOpsE legFixOkE = true := by
  as_aux_lemma => kernel_rfl

private theorem m5IntBSendTailHC_legFixOkE {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy)
    (bSt : Var Γ₃ armBStTy) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (m5IntBSendTailHC p mst bSt sh (Δ := Δ)).allOpsE legFixOkE = true := by
  unfold m5IntBSendTailHC
  refine allOpsE_bind_of rfl ?_
  refine allOpsE_bind_of (finishUnifSendHC_legFixOkE p mst _ sh) ?_
  rfl

private theorem m5IntARecvSchedC_legFixOkE (K_on K_ro : ℕ) {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (p : Var Γ₂ preparedM5RecvTy) (aSt : Var Γ₃ armAStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5IntARecvSchedC K_on K_ro mst p aSt (Δ := Δ)).allOpsE legFixOkE = true := by
  as_aux_lemma => kernel_rfl

private theorem m5IntSRecvSchedC_legFixOkE (K_on K_ro : ℕ) {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (p : Var Γ₂ preparedM5RecvTy) (sSt : Var Γ₃ armSStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5IntSRecvSchedC K_on K_ro mst p sSt (Δ := Δ)).allOpsE legFixOkE = true := by
  as_aux_lemma => kernel_rfl

private theorem m5IntBTagChalC_legFixOkE (K_on : ℕ) {Γ₁ Δ : List PT}
    (bSt : Var Γ₁ armBStTy) (mkKey : Expr pqxdhOps Δ mkKeyTy)
    (ad : Expr pqxdhOps Δ (B 8318)) (aeadCt : Expr pqxdhOps Δ (B authMaxWireLen))
    [Ext Γ₁ Δ]
    (h1 : mkKey.allOpsE legFixOkE = true) (h2 : ad.allOpsE legFixOkE = true)
    (h3 : aeadCt.allOpsE legFixOkE = true) :
    (m5IntBTagChalC K_on bSt mkKey ad aeadCt).allOpsE legFixOkE = true := by
  unfold m5IntBTagChalC
  refine allOpsE_bind_of (by simp only [Comp.allOpsE, Expr.allOpsE, h1, h2, h3, Bool.and_self]) ?_
  as_aux_lemma => kernel_rfl

private theorem m5IntBRecvPreC_legFixOkE (K_on K_ro : ℕ) {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (p : Var Γ₂ preparedM5RecvTy) (bSt : Var Γ₃ armBStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5IntBRecvPreC K_on K_ro mst p bSt (Δ := Δ)).allOpsE legFixOkE = true := by
  as_aux_lemma => kernel_rfl

private theorem m5IntBRecvSchedC_legFixOkE (K_on K_ro : ℕ) {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (p : Var Γ₂ preparedM5RecvTy) (bSt : Var Γ₃ armBStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (m5IntBRecvSchedC K_on K_ro mst p bSt (Δ := Δ)).allOpsE legFixOkE = true := by
  unfold m5IntBRecvSchedC
  refine allOpsE_bind_of (liftPrimComp_allOpsE_legFixOkE _ (m5IntBRecvPreC_legFixOkE K_on K_ro mst p bSt)) ?_
  refine allOpsE_caseOpt_of rfl rfl ?_
  refine allOpsE_bind_of (m5IntBTagChalC_legFixOkE K_on bSt _ _ _ rfl rfl rfl) ?_
  rfl

private theorem m5IntSendHC_legFixOkE (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (m5IntSendHC S F opk).allOpsE legFixOkE = true := by
  unfold m5IntSendHC
  refine allOpsE_bind_of rfl (allOpsE_bind_of rfl (allOpsE_bind_of rfl
    (allOpsE_bind_of rfl (allOpsE_bind_of rfl ?_))))
  refine allOpsE_cite_of (by cases opk <;> rfl) (by as_aux_lemma => kernel_rfl) ?_
  refine allOpsE_bind_of (liftPrimComp_allOpsE_legFixOkE _
      (prepareAuthM5SendHC_legFixOkE false S F.K_on F.K_ro opk _ _ _ rfl)) ?_
  refine allOpsE_caseOpt_of rfl (by as_aux_lemma => kernel_rfl) ?_
  refine allOpsE_caseSum_of rfl ?_ ?_
  · exact allOpsE_bind_of (m5IntASendTailHC_legFixOkE F.K_on _ _ _ _) rfl
  · refine allOpsE_caseSum_of rfl ?_ ?_
    · exact allOpsE_bind_of (m5IntSSendTailHC_legFixOkE _ _ _ _) rfl
    · exact allOpsE_bind_of (liftPrimComp_allOpsE_legFixOkE _
        (m5IntBSendTailHC_legFixOkE _ _ _ _)) rfl

private theorem m5IntRecvHC_legFixOkE (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (m5IntRecvHC S F opk).allOpsE legFixOkE = true := by
  unfold m5IntRecvHC
  refine allOpsE_bind_of rfl (allOpsE_bind_of rfl (allOpsE_bind_of rfl (allOpsE_bind_of rfl ?_)))
  refine allOpsE_bind_of (liftPrimComp_allOpsE_legFixOkE _
      (prepareAuthM5RecvHC_legFixOkE false S F.K_on opk _ _ _)) ?_
  refine allOpsE_caseOpt_of rfl rfl ?_
  refine allOpsE_bind_of ?_ ?_
  · refine allOpsE_caseSum_of rfl ?_ ?_
    · exact allOpsE_bind_of (liftPrimComp_allOpsE_legFixOkE _
        (m5IntARecvSchedC_legFixOkE F.K_on F.K_ro _ _ _)) rfl
    · refine allOpsE_caseSum_of rfl ?_ ?_
      · exact allOpsE_bind_of (liftPrimComp_allOpsE_legFixOkE _
          (m5IntSRecvSchedC_legFixOkE F.K_on F.K_ro _ _ _)) rfl
      · exact allOpsE_bind_of (m5IntBRecvSchedC_legFixOkE F.K_on F.K_ro _ _ _) rfl
  · refine allOpsE_bind_of rfl ?_
    exact allOpsE_bind_of (liftPrimComp_allOpsE_legFixOkE _
      (finishAuthM5RecvKC_legFixOkE false S F.K_on _ _ rfl)) rfl

/-! ## Atomic `allOpsE pqFixOkE` Theorems -/

private theorem m5IntBaseArmC_fix (S : Setup) {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ _)
    (hStep : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
      (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ arg),
      (step mst x (Δ := Δ)).allOpsE legFixOkE = true)
    {Γ : List (Ty pqAtomicSig)} :
    (m5IntBaseArmC S step (Γ := Γ)).allOpsE pqFixOkE = true := by
  unfold m5IntBaseArmC
  refine allOpsE_bind_of ?_ rfl
  refine liftM5PrimChal1_allOpsE queryFixOk_tlPrfHmac _ _ rfl ?_
  exact allOpsE_bind_of rfl (allOpsE_bind_of rfl (hStep _ _))

private theorem dispatchAuthQ_allOpsE {ι : Type} {T : OracleSpec ι}
    {I : _root_.ReductionDsl.Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    (qE : Expr pqAtomicOps Γ authQueryAtomicTy)
    (a1 : Comp pqAtomicOps I (.nat :: Γ) out)
    (a2 : Comp pqAtomicOps I (.nat :: Γ) out)
    (a3 : Comp pqAtomicOps I (.prod .nat .nat :: Γ) out)
    (a4 : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: Γ) out)
    (a5 : Comp pqAtomicOps I (authSendQAtomicTy :: Γ) out)
    (a6 : Comp pqAtomicOps I (authSendQAtomicTy :: Γ) out)
    (a7 : Comp pqAtomicOps I (authRecvQAtomicTy :: Γ) out)
    (a8 : Comp pqAtomicOps I (authRecvQAtomicTy :: Γ) out)
    (a9 : Comp pqAtomicOps I (PB 192 :: Γ) out)
    (a10 : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: Γ) out)
    (a11 : Comp pqAtomicOps I (.unit :: Γ) out)
    (a12 : Comp pqAtomicOps I (PB 32 :: Γ) out)
    (hq : qE.allOpsE pqFixOkE = true)
    (h1 : a1.allOpsE pqFixOkE = true) (h2 : a2.allOpsE pqFixOkE = true)
    (h3 : a3.allOpsE pqFixOkE = true) (h4 : a4.allOpsE pqFixOkE = true)
    (h5 : a5.allOpsE pqFixOkE = true) (h6 : a6.allOpsE pqFixOkE = true)
    (h7 : a7.allOpsE pqFixOkE = true) (h8 : a8.allOpsE pqFixOkE = true)
    (h9 : a9.allOpsE pqFixOkE = true) (h10 : a10.allOpsE pqFixOkE = true)
    (h11 : a11.allOpsE pqFixOkE = true) (h12 : a12.allOpsE pqFixOkE = true) :
    (dispatchAuthQ (I := I) qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12).allOpsE pqFixOkE = true := by
  unfold dispatchAuthQ
  simp only [Comp.allOpsE, Expr.allOpsE, Expr.v0, compRename_allOpsE_pqFixOkE,
    hq, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, Bool.and_self]

theorem prfHmacM5InitHC_fix (S : Setup) (b : QueryBudget) :
    (prfHmacM5InitHC S b).allOpsE pqFixOkE = true :=
  shadowInitC_allOpsE _ _ (prfHmacM5InitC_fix S b) rfl

private theorem m5IntSendArmHC_fix (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (m5IntSendArmHC S F opk).allOpsE pqFixOkE = true := by
  unfold m5IntSendArmHC
  refine shadowBindC_allOpsE _ _ ?_ ?_
  · exact liftM5Comp1_allOpsE queryFixOk_tlPrfHmac _ _ rfl (m5IntSendHC_legFixOkE S F opk)
  · exact allOpsE_bind_of (syncM5ShadowRespC_allOpsE F.K_cap _ _ rfl rfl) rfl

private theorem m5IntRecvArmHC_fix (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (m5IntRecvArmHC S F opk).allOpsE pqFixOkE = true := by
  unfold m5IntRecvArmHC
  refine shadowBindC_allOpsE _ _ ?_ ?_
  · exact allOpsE_bind_of
      (liftM5Comp1_allOpsE queryFixOk_tlPrfHmac _ _ rfl (m5IntRecvHC_legFixOkE S F opk)) rfl
  · exact allOpsE_bind_of (syncM5ShadowRespC_allOpsE F.K_cap _ _ rfl rfl) rfl

theorem prfHmacM5HandleHC_fix (S : Setup) (F : AuthKindFuels) :
    (prfHmacM5HandleHC S F).allOpsE pqFixOkE = true := by
  unfold prfHmacM5HandleHC
  exact dispatchAuthQ_allOpsE _ _ _ _ _ _ _ _ _ _ _ _ _ rfl
    (shadowArmC_allOpsE _ (m5IntBaseArmC_fix S _ (fun mst u => m5InitPrin1KeyB_legFixOkE false F.K_on mst u)))
    (shadowArmC_allOpsE _ (m5IntBaseArmC_fix S _ (fun mst u => m5CorruptB_legFixOkE false F.K_on mst u)))
    (shadowArmC_allOpsE _ (m5IntBaseArmC_fix S _ (fun mst x => m5GenSpkB_legFixOkE false F.K_on mst x)))
    (shadowArmC_allOpsE _ (m5IntBaseArmC_fix S _ (fun mst x => m5GenOpkB_legFixOkE false F.K_on mst x)))
    (m5IntSendArmHC_fix S F true)
    (m5IntSendArmHC_fix S F false)
    (m5IntRecvArmHC_fix S F true)
    (m5IntRecvArmHC_fix S F false)
    (shadowArmC_allOpsE _ (allOpsE_bind_of (roM5ShadowArmC_allOpsE aiPrfHmac false F.K_cap _ _ rfl rfl) rfl))
    (shadowArmC_allOpsE _ (allOpsE_bind_of (roRootM5ShadowArmC_allOpsE aiPrfHmac false F.K_cap _ _ rfl rfl)
      (by simp only [Comp.allOpsE, Expr.allOpsE]
          exact addNonB2IfSBAtomicE_allOpsE _ _ rfl rfl)))
    (by as_aux_lemma => kernel_rfl)
    (shadowArmC_allOpsE _ (m5IntBaseArmC_fix S _ (fun mst sk => m5RegisterB_legFixOkE false mst sk)))

theorem prfHmacM5FinishHC_fix (F : AuthKindFuels) :
    (prfHmacM5FinishHC F).allOpsE pqFixOkE = true :=
  shadowFstC_allOpsE _ (prfHmacM5FinishC_fix F)

/-- Fixed-width operator side condition for `prfHmacM5_1KeyKindProgH S b`. -/
theorem prfHmacM5_1KeyKindProgH_fix (S : Setup) (b : QueryBudget) :
    (prfHmacM5_1KeyKindProgH S b).allOpsE pqFixOkE = true := by
  simp only [CostedReduction.allOpsE, prfHmacM5_1KeyKindProgH,
    prfHmacM5InitHC_fix, prfHmacM5HandleHC_fix, prfHmacM5FinishHC_fix, Bool.and_self]

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntHFix
