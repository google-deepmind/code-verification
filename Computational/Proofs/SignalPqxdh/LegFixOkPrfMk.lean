/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.LegFixOkBase -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.LegFixOkPrfMkPre
import Computational.Proofs.SignalPqxdh.LegFixOkPrfMkPost
import Computational.Proofs.WordRAM.Compile.LenAIRfl
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfBase -- proof-setup: allow-public-import

/-!
# LegFixOkPrfMk

**Checked by Lean.** Per-field `allOpsE legFixOkE` checks for the legacy `prfMsgKeys` program.
Split out of `LegFixOk` (which re-exports it) to keep each module under the 10G build cap.
-/
open Computational.Proofs.SignalPqxdh.PqFixLift (legFixOkE)
open ReductionDsl (Comp Expr Iface Ty)
open SignalPqxdh (QueryBudget Setup)

public section

namespace Computational.Proofs.SignalPqxdh.LegFixOkPrfMk

open Computational.Proofs.ReductionDsl.RunFixFits (OpArgPred)
open Computational.Proofs.SignalPqxdh.LegFixOkBase (allOpsE_bind_of allOpsE_cite_of)
open Computational.Proofs.SignalPqxdh.LegFixOkPrfMkPost (prfMkStepPostC_legFix)
open Computational.Proofs.SignalPqxdh.LegFixOkPrfMkPre (prfMkStepPreC_legFix)

set_option autoImplicit false

open _root_.ReductionDsl (Comp Expr Var Ty Iface CostedReduction TwoStageCostedReduction)
open SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqGapDhIface B)

theorem prfMsgKeys_init_legFix (S : Setup) (b : QueryBudget) :
    (SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMsgKeysRedProg S b.q_total).init.allOpsE legFixOkE = true := by
  rfl
private theorem allOpsE_caseSum_of' {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List (Ty pqSig)} {a b t : Ty pqSig}
    {e : Expr pqxdhOps Γ (.sum a b)} {l : Comp pqxdhOps I (a :: Γ) t} {r : Comp pqxdhOps I (b :: Γ) t}
    (he : e.allOpsE legFixOkE = true) (hl : l.allOpsE legFixOkE = true)
    (hr : r.allOpsE legFixOkE = true) :
    (ReductionDsl.Comp.caseSum e l r).allOpsE legFixOkE = true := by
  simp only [_root_.ReductionDsl.Comp.allOpsE, he, hl, hr, Bool.and_self]

/-- `liftPrimComp` does not change `allOpsE` (it only re-tags queries). -/
private theorem liftPrimComp_allOpsE {C} {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps SignalPqxdh.LegacyCosted.pqPrimIface Γ t) :
    (SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp (C := C) c).allOpsE legFixOkE = c.allOpsE legFixOkE := by
  induction c <;> first | rfl | simp_all [SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp, _root_.ReductionDsl.Comp.allOpsE]

theorem prfMsgKeys_handle_legFix (S : Setup) (b : QueryBudget) :
    (SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMsgKeysRedProg S b.q_total).handle.allOpsE legFixOkE = true := by
  show (SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMsgKeysHandleDsl S b.q_total).allOpsE legFixOkE = true
  simp only [SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMsgKeysHandleDsl, SignalPqxdh.Security.ReductionDsl.AuthPrf.letV, SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV, SignalPqxdh.Security.ReductionDsl.AuthPrf.caseSumV,
    SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC]
  refine allOpsE_bind_of rfl (allOpsE_bind_of rfl (allOpsE_bind_of rfl (allOpsE_bind_of ?_ ?_)))
  · rw [liftPrimComp_allOpsE]; exact prfMkStepPreC_legFix ..
  refine allOpsE_caseSum_of' rfl rfl (allOpsE_cite_of rfl rfl ?_)
  refine allOpsE_bind_of rfl (allOpsE_bind_of rfl (allOpsE_bind_of rfl (allOpsE_bind_of ?_ rfl)))
  rw [liftPrimComp_allOpsE]; exact prfMkStepPostC_legFix ..
theorem prfMsgKeys_finish_legFix (S : Setup) (b : QueryBudget) :
    (SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMsgKeysRedProg S b.q_total).finish.allOpsE legFixOkE = true := by
  rfl

/-- `allOpsE legFixOkE` for the legacy `prfMsgKeys` reduction program. -/
theorem prfMsgKeys_legFix (S : Setup) (b : QueryBudget) :
    (SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMsgKeysRedProg S b.q_total).allOpsE legFixOkE = true :=
  Computational.Proofs.SignalPqxdh.LegFixOkBase.CostedReduction.allOpsE_of
    (prfMsgKeys_init_legFix S b) (prfMsgKeys_handle_legFix S b) (prfMsgKeys_finish_legFix S b)

end Computational.Proofs.SignalPqxdh.LegFixOkPrfMk
