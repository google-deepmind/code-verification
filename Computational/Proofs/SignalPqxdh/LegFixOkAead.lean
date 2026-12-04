/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.LegFixOkBase -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.LenAIRfl
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthAeadCpaWire -- proof-setup: allow-public-import

/-!
# LegFixOkAead

**Checked by Lean.** Per-field `allOpsE legFixOkE` checks for the legacy `aeadCpa` program.
Split out of `LegFixOk` (which re-exports it) to keep each module under the 10G build cap.
-/
open Computational.Proofs.SignalPqxdh.PqFixLift (legFixOkE)
open SignalPqxdh (QueryBudget Setup)

public section

namespace Computational.Proofs.SignalPqxdh.LegFixOkAead

open Computational.Proofs.ReductionDsl.RunFixFits (OpArgPred)

set_option autoImplicit false

open _root_.ReductionDsl (Comp Expr Var Ty Iface CostedReduction TwoStageCostedReduction)
open SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqGapDhIface B)

theorem aeadCpa_init_legFix (S : Setup) (b : QueryBudget) :
    (SignalPqxdh.Security.ReductionDsl.AuthAead.aeadCpaDslProg S b).init.allOpsE legFixOkE = true := by
  rfl
theorem aeadCpa_handlePre_legFix (S : Setup) (b : QueryBudget) :
    (SignalPqxdh.Security.ReductionDsl.AuthAead.aeadCpaDslProg S b).handlePre.allOpsE legFixOkE = true := by
  kernel_rfl
theorem aeadCpa_handlePost_legFix (S : Setup) (b : QueryBudget) :
    (SignalPqxdh.Security.ReductionDsl.AuthAead.aeadCpaDslProg S b).handlePost.allOpsE legFixOkE = true := by
  kernel_rfl
theorem aeadCpa_chDone_legFix (S : Setup) (b : QueryBudget) :
    (SignalPqxdh.Security.ReductionDsl.AuthAead.aeadCpaDslProg S b).chDone.allOpsE legFixOkE = true := by
  rfl
theorem aeadCpa_resume_legFix (S : Setup) (b : QueryBudget) :
    (SignalPqxdh.Security.ReductionDsl.AuthAead.aeadCpaDslProg S b).resume.allOpsE legFixOkE = true := by
  rfl
theorem aeadCpa_finish_legFix (S : Setup) (b : QueryBudget) :
    (SignalPqxdh.Security.ReductionDsl.AuthAead.aeadCpaDslProg S b).finish.allOpsE legFixOkE = true := by
  rfl

/-- `allOpsE legFixOkE` for the legacy `aeadCpa` reduction program. -/
theorem aeadCpa_legFix (S : Setup) (b : QueryBudget) :
    (SignalPqxdh.Security.ReductionDsl.AuthAead.aeadCpaDslProg S b).allOpsE legFixOkE = true :=
  Computational.Proofs.SignalPqxdh.LegFixOkBase.TwoStageCostedReduction.allOpsE_of
    (aeadCpa_init_legFix S b) (aeadCpa_handlePre_legFix S b) (aeadCpa_handlePost_legFix S b)
    (aeadCpa_chDone_legFix S b) (aeadCpa_resume_legFix S b) (aeadCpa_finish_legFix S b)

end Computational.Proofs.SignalPqxdh.LegFixOkAead
