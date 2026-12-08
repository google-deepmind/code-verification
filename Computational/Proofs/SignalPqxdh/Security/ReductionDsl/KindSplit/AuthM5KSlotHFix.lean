/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotH -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseHFix -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.PqFixLift
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvFix
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotFix
import Computational.Proofs.WordRAM.Compile.LenAIRfl

/-!
# `allOpsE pqFixOkE` Closure for `prfCkRecv1KeyKindProgH` and `prfMkRecv1KeyKindProgH`

Proves `CostedReduction.allOpsE pqFixOkE = true` for both hoisted recv-side Audit M5 slot-PRF
reductions (`prfCkRecv1KeyKindProgH_fix`, `prfMkRecv1KeyKindProgH_fix`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotHFix

open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.ReductionDsl (Comp Expr CostedReduction)
open _root_.Computational.Proofs.SignalPqxdh.PqFixFacts (pqFixOkE)
open _root_.Computational.Proofs.SignalPqxdh.PqFixLift (
  legFixOkE queryFixOk_tlAuthPrim queryFixOk_tlPrfMk)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvFix (
  dispatchAuthQ_allOpsE_iff)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseFix (
  liftM5Comp1_allOpsE liftM5PrimChal1_allOpsE)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseHFix (
  shadowArmC_allOpsE shadowFstC_allOpsE shadowInitC_allOpsE shadowBindC_allOpsE)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotFix (
  prfCkRecv1KeyKindProg_fix prfMkRecv1KeyKindProg_fix)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot (
  prfCkRecvKindHandleC prfMkRecvKindHandleC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotH (
  m5SlotSendClosedHC m5SlotRecvPrimClosedHC m5SlotRecvChalClosedHC
  prfCkRecvKindInitCH prfCkRecvKindHandleCH prfCkRecvKindFinishCH prfCkRecv1KeyKindProgH
  prfMkRecvKindInitCH prfMkRecvKindHandleCH prfMkRecvKindFinishCH prfMkRecv1KeyKindProgH)

private theorem m5SlotSendClosedHC_legFixOkE (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    (m5SlotSendClosedHC S K_on K_ro opk).allOpsE legFixOkE = true := by cases opk <;> (as_aux_lemma => kernel_rfl)
private theorem m5SlotRecvPrimClosedHC_legFixOkE (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    (m5SlotRecvPrimClosedHC S K_on K_ro opk).allOpsE legFixOkE = true := by cases opk <;> (as_aux_lemma => kernel_rfl)
private theorem m5SlotRecvChalClosedHC_legFixOkE (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    (m5SlotRecvChalClosedHC S K_on K_ro opk).allOpsE legFixOkE = true := by cases opk <;> (as_aux_lemma => kernel_rfl)

theorem prfCkRecv1KeyKindProgH_fix (S : Setup) (b : QueryBudget) :
    (prfCkRecv1KeyKindProgH S b).allOpsE pqFixOkE = true := by
  have hBase := prfCkRecv1KeyKindProg_fix S b
  simp only [CostedReduction.allOpsE, AuthM5KSlot.prfCkRecv1KeyKindProg, Bool.and_eq_true] at hBase
  obtain ⟨hInit, hHandle, hFin⟩ := hBase
  unfold prfCkRecvKindHandleC at hHandle; simp only [Comp.allOpsE, Bool.and_eq_true] at hHandle
  obtain ⟨_, h1, h2, h3, h4, h5, _, h7, _, h9, h10, h11, h12⟩ :=
    (dispatchAuthQ_allOpsE_iff _ _ _ _ _ _ _ _ _ _ _ _ _).mp hHandle.2.2
  simp only [Comp.allOpsE, Bool.and_eq_true] at h5 h7
  simp only [CostedReduction.allOpsE, prfCkRecv1KeyKindProgH, prfCkRecvKindInitCH,
    prfCkRecvKindHandleCH, prfCkRecvKindFinishCH, Bool.and_eq_true]
  refine ⟨shadowInitC_allOpsE _ _ hInit rfl, ?_, shadowFstC_allOpsE _ hFin⟩
  simp only [Comp.allOpsE, Bool.and_eq_true]
  exact ⟨rfl, rfl,
    (dispatchAuthQ_allOpsE_iff _ _ _ _ _ _ _ _ _ _ _ _ _).mpr ⟨rfl,
      shadowArmC_allOpsE _ h1, shadowArmC_allOpsE _ h2, shadowArmC_allOpsE _ h3, shadowArmC_allOpsE _ h4,
      shadowBindC_allOpsE _ _ (liftM5Comp1_allOpsE queryFixOk_tlAuthPrim _ _ rfl
          (m5SlotSendClosedHC_legFixOkE S _ _ true)) h5.2,
      shadowBindC_allOpsE _ _ (liftM5Comp1_allOpsE queryFixOk_tlAuthPrim _ _ rfl
          (m5SlotSendClosedHC_legFixOkE S _ _ false)) h5.2,
      shadowBindC_allOpsE _ _ (liftM5Comp1_allOpsE queryFixOk_tlAuthPrim _ _ rfl
          (m5SlotRecvPrimClosedHC_legFixOkE S _ _ true)) h7.2,
      shadowBindC_allOpsE _ _ (liftM5Comp1_allOpsE queryFixOk_tlAuthPrim _ _ rfl
          (m5SlotRecvPrimClosedHC_legFixOkE S _ _ false)) h7.2,
      shadowArmC_allOpsE _ h9, shadowArmC_allOpsE _ h10, shadowArmC_allOpsE _ h11, shadowArmC_allOpsE _ h12⟩⟩

theorem prfMkRecv1KeyKindProgH_fix (S : Setup) (b : QueryBudget) :
    (prfMkRecv1KeyKindProgH S b).allOpsE pqFixOkE = true := by
  have hBase := prfMkRecv1KeyKindProg_fix S b
  simp only [CostedReduction.allOpsE, AuthM5KSlot.prfMkRecv1KeyKindProg, Bool.and_eq_true] at hBase
  obtain ⟨hInit, hHandle, hFin⟩ := hBase
  unfold prfMkRecvKindHandleC at hHandle; simp only [Comp.allOpsE, Bool.and_eq_true] at hHandle
  obtain ⟨_, h1, h2, h3, h4, h5, _, h7, _, h9, h10, h11, h12⟩ :=
    (dispatchAuthQ_allOpsE_iff _ _ _ _ _ _ _ _ _ _ _ _ _).mp hHandle.2.2
  simp only [Comp.allOpsE, Bool.and_eq_true] at h5 h7
  simp only [CostedReduction.allOpsE, prfMkRecv1KeyKindProgH, prfMkRecvKindInitCH,
    prfMkRecvKindHandleCH, prfMkRecvKindFinishCH, Bool.and_eq_true]
  refine ⟨shadowInitC_allOpsE _ _ hInit rfl, ?_, shadowFstC_allOpsE _ hFin⟩
  simp only [Comp.allOpsE, Bool.and_eq_true]
  exact ⟨rfl, rfl,
    (dispatchAuthQ_allOpsE_iff _ _ _ _ _ _ _ _ _ _ _ _ _).mpr ⟨rfl,
      shadowArmC_allOpsE _ h1, shadowArmC_allOpsE _ h2, shadowArmC_allOpsE _ h3, shadowArmC_allOpsE _ h4,
      shadowBindC_allOpsE _ _ (liftM5PrimChal1_allOpsE queryFixOk_tlPrfMk _ _ rfl
          (m5SlotSendClosedHC_legFixOkE S _ _ true)) h5.2,
      shadowBindC_allOpsE _ _ (liftM5PrimChal1_allOpsE queryFixOk_tlPrfMk _ _ rfl
          (m5SlotSendClosedHC_legFixOkE S _ _ false)) h5.2,
      shadowBindC_allOpsE _ _ (liftM5Comp1_allOpsE queryFixOk_tlPrfMk _ _ rfl
          (m5SlotRecvChalClosedHC_legFixOkE S _ _ true)) h7.2,
      shadowBindC_allOpsE _ _ (liftM5Comp1_allOpsE queryFixOk_tlPrfMk _ _ rfl
          (m5SlotRecvChalClosedHC_legFixOkE S _ _ false)) h7.2,
      shadowArmC_allOpsE _ h9, shadowArmC_allOpsE _ h10, shadowArmC_allOpsE _ h11, shadowArmC_allOpsE _ h12⟩⟩

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotHFix
