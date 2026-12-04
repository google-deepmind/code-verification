/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.LegFixOkBase -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.PqFixRename
import Computational.Proofs.SignalPqxdh.PqFixLift
import Computational.Proofs.WordRAM.Compile.LenAIRfl

/-!
# `allOpsE pqFixOkE` for `prfCk1KeyKindProg`

**Checked by Lean.** Kept in its own module because the per-arm `kernel_rfl` checks of the handler
are memory-heavy and Lean checks the theorems of one file in parallel. The handler is split per
`dispatchAuthQ` arm (and the heaviest arms further through `compRename`, the `bind`s and
`liftAuthPrim1`), each closed by `kernel_rfl` (kernel-checked `Eq.refl`).
-/
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms (liftAuthPrim1 prfCk1KeyKindProg prfCkKindFinishC prfCkKindHandleC prfCkKindInitC)
open SignalPqxdh (QueryBudget Setup)

public section

namespace Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindPrfFixCk

open Computational.Proofs.SignalPqxdh.LegFixOkBase (allOpsE_bind_of
  allOpsE_caseSum_of)
open Computational.Proofs.SignalPqxdh.PqFixFacts (pqFixOkE)

set_option autoImplicit false

open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.ReductionDsl (Ty Comp CostedReduction)
open Computational.Proofs.SignalPqxdh.PqFixRename (compRename_allOpsE_pqFixOkE)
open Computational.Proofs.SignalPqxdh.PqFixLift (mapComp_allOpsE queryFixOk_tlAuthPrim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  dispatchAuthQ)

variable (S : Setup) (b : QueryBudget) (F : AuthKindFuels)

private theorem ck_init : (prfCkKindInitC S b).allOpsE pqFixOkE = true := by
  simp only [prfCkKindInitC, _root_.ReductionDsl.Comp.allOpsE, Bool.and_eq_true]
  exact ⟨mapComp_allOpsE queryFixOk_tlAuthPrim _ rfl, rfl⟩

private theorem ck_finish : (prfCkKindFinishC S F).allOpsE pqFixOkE = true := by
  simp only [prfCkKindFinishC, _root_.ReductionDsl.Comp.allOpsE, compRename_allOpsE_pqFixOkE, Bool.and_eq_true]
  exact ⟨rfl, mapComp_allOpsE queryFixOk_tlAuthPrim _ rfl⟩

private theorem ck_handle : (prfCkKindHandleC S F).allOpsE pqFixOkE = true := by
  simp only [prfCkKindHandleC, dispatchAuthQ]
  repeat' with_reducible refine allOpsE_caseSum_of ?_ ?_ ?_
  on_goal 16 =>
    refine (compRename_allOpsE_pqFixOkE _ _).trans ?_
    refine allOpsE_bind_of (allOpsE_bind_of ?_ (by as_aux_lemma => kernel_rfl))
      (by as_aux_lemma => kernel_rfl)
    unfold liftAuthPrim1
    refine allOpsE_bind_of (by as_aux_lemma => kernel_rfl) ?_
    refine (compRename_allOpsE_pqFixOkE _ _).trans ?_
    as_aux_lemma => kernel_rfl
  on_goal 14 =>
    refine (compRename_allOpsE_pqFixOkE _ _).trans ?_
    refine allOpsE_bind_of (allOpsE_bind_of ?_ (by as_aux_lemma => kernel_rfl))
      (by as_aux_lemma => kernel_rfl)
    unfold liftAuthPrim1
    refine allOpsE_bind_of (by as_aux_lemma => kernel_rfl) ?_
    refine (compRename_allOpsE_pqFixOkE _ _).trans ?_
    as_aux_lemma => kernel_rfl
  all_goals as_aux_lemma => kernel_rfl

theorem prfCk1KeyKindProg_fix : (prfCk1KeyKindProg S b).allOpsE pqFixOkE = true := by
  simp only [_root_.ReductionDsl.CostedReduction.allOpsE, prfCk1KeyKindProg, ck_init, ck_handle, ck_finish,
    Bool.and_self]

end Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindPrfFixCk
