/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindPrfFixMkS1 -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindPrfFixMkS0
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindPrfFixMkR1
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindPrfFixMkR0
import Computational.Proofs.SignalPqxdh.PqFixRename
import Computational.Proofs.SignalPqxdh.PqFixLift
import Computational.Proofs.WordRAM.Compile.LenAIRfl

/-!
# `allOpsE pqFixOkE` for `prfMsgKeys1KeyKindProg`

**Checked by Lean.** Kept in its own module because the per-arm `kernel_rfl` checks of the handler
are memory-heavy and Lean checks the theorems of one file in parallel. The handler is split per
`dispatchAuthQ` arm (and the four online arms further through `compRename`, the `bind`s and
`liftPrfMk1`), each closed by `kernel_rfl` (kernel-checked `Eq.refl`); the pre-lift body of each
online arm is checked in its own module `Auth1KeyKindPrfFixMk{S1,S0,R1,R0}`.
-/
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms (liftPrfMk1 prfMkKindFinishC prfMkKindHandleC prfMkKindInitC prfMsgKeys1KeyKindProg)
open SignalPqxdh (QueryBudget Setup)

public section

namespace Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindPrfFixMk

open Computational.Proofs.SignalPqxdh.LegFixOkBase (allOpsE_bind_of
  allOpsE_caseSum_of)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindPrfFixMkR0 (mkInnerR0_fix)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindPrfFixMkR1 (mkInnerR1_fix)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindPrfFixMkS0 (mkInnerS0_fix)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindPrfFixMkS1 (mkInnerS1_fix)
open Computational.Proofs.SignalPqxdh.PqFixFacts (pqFixOkE)

set_option autoImplicit false

open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.ReductionDsl (Ty Comp CostedReduction)
open Computational.Proofs.SignalPqxdh.PqFixRename (compRename_allOpsE_pqFixOkE)
open Computational.Proofs.SignalPqxdh.PqFixLift (mapComp_allOpsE queryFixOk_tlPrfMk)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  dispatchAuthQ)

variable (S : Setup) (b : QueryBudget) (F : AuthKindFuels)

private theorem mk_init : (prfMkKindInitC S b).allOpsE pqFixOkE = true := by
  simp only [prfMkKindInitC, _root_.ReductionDsl.Comp.allOpsE, Bool.and_eq_true]
  exact ⟨mapComp_allOpsE queryFixOk_tlPrfMk _ rfl, rfl⟩

private theorem mk_finish : (prfMkKindFinishC S F).allOpsE pqFixOkE = true := by
  simp only [prfMkKindFinishC, _root_.ReductionDsl.Comp.allOpsE, Bool.and_eq_true]
  exact ⟨rfl, (compRename_allOpsE_pqFixOkE _ _).trans (mapComp_allOpsE queryFixOk_tlPrfMk _ rfl)⟩

private theorem mk_handle : (prfMkKindHandleC S F).allOpsE pqFixOkE = true := by
  simp only [prfMkKindHandleC, dispatchAuthQ]
  repeat' with_reducible refine allOpsE_caseSum_of ?_ ?_ ?_
  on_goal 16 =>
    refine (compRename_allOpsE_pqFixOkE _ _).trans ?_
    refine allOpsE_bind_of ?_ (by as_aux_lemma => kernel_rfl)
    unfold liftPrfMk1
    refine allOpsE_bind_of (by as_aux_lemma => kernel_rfl) ?_
    refine (compRename_allOpsE_pqFixOkE _ _).trans ?_
    exact mkInnerR0_fix S F
  on_goal 14 =>
    refine (compRename_allOpsE_pqFixOkE _ _).trans ?_
    refine allOpsE_bind_of ?_ (by as_aux_lemma => kernel_rfl)
    unfold liftPrfMk1
    refine allOpsE_bind_of (by as_aux_lemma => kernel_rfl) ?_
    refine (compRename_allOpsE_pqFixOkE _ _).trans ?_
    exact mkInnerR1_fix S F
  on_goal 12 =>
    refine (compRename_allOpsE_pqFixOkE _ _).trans ?_
    refine allOpsE_bind_of ?_ (by as_aux_lemma => kernel_rfl)
    unfold liftPrfMk1
    refine allOpsE_bind_of (by as_aux_lemma => kernel_rfl) ?_
    refine (compRename_allOpsE_pqFixOkE _ _).trans ?_
    exact mkInnerS0_fix S F
  on_goal 10 =>
    refine (compRename_allOpsE_pqFixOkE _ _).trans ?_
    refine allOpsE_bind_of ?_ (by as_aux_lemma => kernel_rfl)
    unfold liftPrfMk1
    refine allOpsE_bind_of (by as_aux_lemma => kernel_rfl) ?_
    refine (compRename_allOpsE_pqFixOkE _ _).trans ?_
    exact mkInnerS1_fix S F
  all_goals as_aux_lemma => kernel_rfl

theorem prfMsgKeys1KeyKindProg_fix : (prfMsgKeys1KeyKindProg S b).allOpsE pqFixOkE = true := by
  simp only [_root_.ReductionDsl.CostedReduction.allOpsE, prfMsgKeys1KeyKindProg, mk_init, mk_handle, mk_finish,
    Bool.and_self]

end Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindPrfFixMk
