/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendH -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseHFix -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.PqFixLift
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvFix
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendFix
import Computational.Proofs.WordRAM.Compile.LenAIRfl

/-!
# `allOpsE pqFixOkE` Closure for `prfCkSend1KeyKindProgH` and `prfMkSend1KeyKindProgH`

Proves `CostedReduction.allOpsE pqFixOkE = true` for both hoisted send-side Audit M5 PRF
reductions (`prfCkSend1KeyKindProgH_fix`, `prfMkSend1KeyKindProgH_fix`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendHFix

open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.ReductionDsl (Comp CostedReduction)
open _root_.Computational.Proofs.SignalPqxdh.PqFixFacts (pqFixOkE)
open _root_.Computational.Proofs.SignalPqxdh.PqFixLift (
  legFixOkE queryFixOk_tlAuthPrim queryFixOk_tlPrfMk)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvFix (
  dispatchAuthQ_allOpsE_iff)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseFix (
  liftM5Comp1_allOpsE syncM5ShadowRespC_allOpsE)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseHFix (
  shadowArmC_allOpsE shadowFstC_allOpsE shadowInitC_allOpsE shadowBindC_allOpsE)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendFix (
  prfCkSend1KeyKindProg_fix prfMkSend1KeyKindProg_fix)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend (
  ckSendKindHandleC mkSendKindHandleC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendH (
  ckSendLegSendHC ckSendLegRecvHC ckSendArm_recvH
  ckSendKindInitCH ckSendKindHandleCH ckSendKindFinishCH prfCkSend1KeyKindProgH
  mkSendLegSendHC mkSendLegRecvHC
  mkSendKindInitCH mkSendKindHandleCH mkSendKindFinishCH prfMkSend1KeyKindProgH)

private theorem ckSendLegSendHC_legFixOkE (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    (ckSendLegSendHC S K_on K_ro opk).allOpsE legFixOkE = true := by cases opk <;> (as_aux_lemma => kernel_rfl)
private theorem ckSendLegRecvHC_legFixOkE (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    (ckSendLegRecvHC S K_on K_ro opk).allOpsE legFixOkE = true := by cases opk <;> (as_aux_lemma => kernel_rfl)
private theorem mkSendLegSendHC_legFixOkE (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    (mkSendLegSendHC S K_on K_ro opk).allOpsE legFixOkE = true := by cases opk <;> (as_aux_lemma => kernel_rfl)
private theorem mkSendLegRecvHC_legFixOkE (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    (mkSendLegRecvHC S K_on K_ro opk).allOpsE legFixOkE = true := by cases opk <;> (as_aux_lemma => kernel_rfl)

theorem prfCkSend1KeyKindProgH_fix (S : Setup) (b : QueryBudget) :
    (prfCkSend1KeyKindProgH S b).allOpsE pqFixOkE = true := by
  have hBase := prfCkSend1KeyKindProg_fix S b
  simp only [CostedReduction.allOpsE, AuthM5KSend.prfCkSend1KeyKindProg, Bool.and_eq_true] at hBase
  obtain ⟨hInit, hHandle, hFin⟩ := hBase; unfold ckSendKindHandleC at hHandle
  obtain ⟨_, h1, h2, h3, h4, h5, _, _, _, h9, h10, h11, h12⟩ :=
    (dispatchAuthQ_allOpsE_iff _ _ _ _ _ _ _ _ _ _ _ _ _).mp hHandle
  simp only [AuthM5KSend.ckSendArm_send, Comp.allOpsE, Bool.and_eq_true] at h5
  simp only [CostedReduction.allOpsE, prfCkSend1KeyKindProgH, ckSendKindInitCH,
    ckSendKindHandleCH, ckSendKindFinishCH, ckSendArm_recvH, Bool.and_eq_true]
  refine ⟨shadowInitC_allOpsE _ _ hInit rfl,
    (dispatchAuthQ_allOpsE_iff _ _ _ _ _ _ _ _ _ _ _ _ _).mpr ⟨rfl,
      shadowArmC_allOpsE _ h1, shadowArmC_allOpsE _ h2, shadowArmC_allOpsE _ h3, shadowArmC_allOpsE _ h4,
      shadowBindC_allOpsE _ _ (liftM5Comp1_allOpsE queryFixOk_tlAuthPrim _ _ rfl
          (ckSendLegSendHC_legFixOkE S _ _ true)) h5.2,
      shadowBindC_allOpsE _ _ (liftM5Comp1_allOpsE queryFixOk_tlAuthPrim _ _ rfl
          (ckSendLegSendHC_legFixOkE S _ _ false)) h5.2,
      shadowBindC_allOpsE _ _ (liftM5Comp1_allOpsE queryFixOk_tlAuthPrim _ _ rfl (ckSendLegRecvHC_legFixOkE S _ _ true))
        (by simp only [Comp.allOpsE, Bool.and_eq_true]; exact ⟨syncM5ShadowRespC_allOpsE _ _ _ rfl rfl, rfl⟩),
      shadowBindC_allOpsE _ _ (liftM5Comp1_allOpsE queryFixOk_tlAuthPrim _ _ rfl
          (ckSendLegRecvHC_legFixOkE S _ _ false))
        (by simp only [Comp.allOpsE, Bool.and_eq_true]; exact ⟨syncM5ShadowRespC_allOpsE _ _ _ rfl rfl, rfl⟩),
      shadowArmC_allOpsE _ h9, shadowArmC_allOpsE _ h10, shadowArmC_allOpsE _ h11, shadowArmC_allOpsE _ h12⟩,
    shadowFstC_allOpsE _ hFin⟩

theorem prfMkSend1KeyKindProgH_fix (S : Setup) (b : QueryBudget) :
    (prfMkSend1KeyKindProgH S b).allOpsE pqFixOkE = true := by
  have hBase := prfMkSend1KeyKindProg_fix S b
  simp only [CostedReduction.allOpsE, AuthM5KSend.prfMkSend1KeyKindProg, Bool.and_eq_true] at hBase
  obtain ⟨hInit, hHandle, hFin⟩ := hBase; unfold mkSendKindHandleC at hHandle
  obtain ⟨_, h1, h2, h3, h4, h5, _, h7, _, h9, h10, h11, h12⟩ :=
    (dispatchAuthQ_allOpsE_iff _ _ _ _ _ _ _ _ _ _ _ _ _).mp hHandle
  simp only [AuthM5KSend.mkSendArm_send, Comp.allOpsE, Bool.and_eq_true] at h5
  simp only [AuthM5KSend.mkSendArm_recv, Comp.allOpsE, Bool.and_eq_true] at h7
  simp only [CostedReduction.allOpsE, prfMkSend1KeyKindProgH, mkSendKindInitCH,
    mkSendKindHandleCH, mkSendKindFinishCH, Bool.and_eq_true]
  refine ⟨shadowInitC_allOpsE _ _ hInit rfl,
    (dispatchAuthQ_allOpsE_iff _ _ _ _ _ _ _ _ _ _ _ _ _).mpr ⟨rfl,
      shadowArmC_allOpsE _ h1, shadowArmC_allOpsE _ h2, shadowArmC_allOpsE _ h3, shadowArmC_allOpsE _ h4,
      shadowBindC_allOpsE _ _ (liftM5Comp1_allOpsE queryFixOk_tlPrfMk _ _ rfl
          (mkSendLegSendHC_legFixOkE S _ _ true)) h5.2,
      shadowBindC_allOpsE _ _ (liftM5Comp1_allOpsE queryFixOk_tlPrfMk _ _ rfl
          (mkSendLegSendHC_legFixOkE S _ _ false)) h5.2,
      shadowBindC_allOpsE _ _ (liftM5Comp1_allOpsE queryFixOk_tlPrfMk _ _ rfl
          (mkSendLegRecvHC_legFixOkE S _ _ true)) h7.2,
      shadowBindC_allOpsE _ _ (liftM5Comp1_allOpsE queryFixOk_tlPrfMk _ _ rfl
          (mkSendLegRecvHC_legFixOkE S _ _ false)) h7.2,
      shadowArmC_allOpsE _ h9, shadowArmC_allOpsE _ h10, shadowArmC_allOpsE _ h11, shadowArmC_allOpsE _ h12⟩,
    shadowFstC_allOpsE _ hFin⟩

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendHFix
