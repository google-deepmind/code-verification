/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.LegFixOkBase -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.LegFixOkPrfMkPreSend
import Computational.Proofs.SignalPqxdh.LegFixOkPrfMkPreRecv
import Computational.Proofs.WordRAM.Compile.LenAIRfl
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfBase -- proof-setup: allow-public-import

/-!
# LegFixOkPrfMkPre

**Checked by Lean.** `allOpsE legFixOkE` for the pre-challenge step of the legacy `prfMsgKeys` handler.
Split out of `LegFixOkPrfMk` to keep each module under the 10G build cap.
-/
open Computational.Proofs.SignalPqxdh.PqFixLift (legFixOkE)
open ReductionDsl (Comp Expr Iface Ty Var)
open SignalPqxdh (Setup)

public section

namespace Computational.Proofs.SignalPqxdh.LegFixOkPrfMkPre

open Computational.Proofs.ReductionDsl.RunFixFits (OpArgPred)
open Computational.Proofs.SignalPqxdh.LegFixOkBase (allOpsE_bind_of)
open Computational.Proofs.SignalPqxdh.LegFixOkPrfMkPreRecv (authMkRecvPreB_false_legFix
  authMkRecvPreB_true_legFix)
open Computational.Proofs.SignalPqxdh.LegFixOkPrfMkPreSend (authMkSendPreB_false_legFix
  authMkSendPreB_true_legFix)

set_option autoImplicit false

open _root_.ReductionDsl (Comp Expr Var Ty Iface CostedReduction TwoStageCostedReduction)
open SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqGapDhIface B)

private theorem allOpsE_caseSum_of' {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List (Ty pqSig)} {a b t : Ty pqSig}
    {e : Expr pqxdhOps Γ (.sum a b)} {l : Comp pqxdhOps I (a :: Γ) t} {r : Comp pqxdhOps I (b :: Γ) t}
    (he : e.allOpsE legFixOkE = true) (hl : l.allOpsE legFixOkE = true)
    (hr : r.allOpsE legFixOkE = true) :
    (ReductionDsl.Comp.caseSum e l r).allOpsE legFixOkE = true := by
  simp only [_root_.ReductionDsl.Comp.allOpsE, he, hl, hr, Bool.and_self]

/-- The pre-challenge step of the `prfMsgKeys` handler (generic in the context extension). -/
theorem prfMkStepPreC_legFix (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    [SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ] [SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ]
    (core : Var Γ₁ SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMkCoreTy) (q : Var Γ₂ SignalPqxdh.Security.ReductionDsl.AuthPrf.authQueryTy) :
    (SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMkStepPreC S K (Δ := Δ) core q).allOpsE legFixOkE = true := by
  simp only [SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMkStepPreC, SignalPqxdh.Security.ReductionDsl.AuthPrf.letV, SignalPqxdh.Security.ReductionDsl.AuthPrf.caseSumV, SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC]
  refine allOpsE_bind_of rfl ?_
  refine allOpsE_caseSum_of' rfl (by kernel_rfl) ?_
  refine allOpsE_caseSum_of' rfl (by kernel_rfl) ?_
  refine allOpsE_caseSum_of' rfl (by kernel_rfl) ?_
  refine allOpsE_caseSum_of' rfl (by kernel_rfl) ?_
  refine allOpsE_caseSum_of' rfl (authMkSendPreB_true_legFix ..) ?_
  refine allOpsE_caseSum_of' rfl (authMkSendPreB_false_legFix ..) ?_
  refine allOpsE_caseSum_of' rfl (authMkRecvPreB_true_legFix ..) ?_
  refine allOpsE_caseSum_of' rfl (authMkRecvPreB_false_legFix ..) ?_
  refine allOpsE_caseSum_of' rfl (by kernel_rfl) ?_
  refine allOpsE_caseSum_of' rfl (by kernel_rfl) ?_
  refine allOpsE_caseSum_of' rfl rfl ?_
  kernel_rfl

end Computational.Proofs.SignalPqxdh.LegFixOkPrfMkPre
