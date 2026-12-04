/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.LegFixOkBase -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeSigWire -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeShCrWire -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeGapDhWire -- proof-setup: allow-public-import

/-!
# LegFixOkAuth

**Checked by Lean.** Per-field `allOpsE legFixOkE` checks for the legacy Auth handshake programs.
Split out of `LegFixOk` (which re-exports it) to keep each module under the 10G build cap.
-/
open Computational.Proofs.SignalPqxdh.PqFixLift (legFixOkE)
open SignalPqxdh (QueryBudget Setup)

public section

namespace Computational.Proofs.SignalPqxdh.LegFixOkAuth

open Computational.Proofs.ReductionDsl.RunFixFits (OpArgPred)
open Computational.Proofs.SignalPqxdh.LegFixOkBase (allOpsE_bind_of allOpsE_cite_of allOpsE_ite_of)

set_option autoImplicit false

open _root_.ReductionDsl (Comp Expr Var Ty Iface CostedReduction TwoStageCostedReduction)
open SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqGapDhIface B)

theorem sigRedAuth_init_legFix (S : Setup) (b : QueryBudget) :
    (SignalPqxdh.Security.ReductionDsl.AuthHs.sigReductionAuthDslProg2 S b).init.allOpsE legFixOkE = true := by
  repeat' first | apply allOpsE_ite_of | apply allOpsE_bind_of | apply allOpsE_cite_of | rfl
theorem sigRedAuth_handle_legFix (S : Setup) (b : QueryBudget) :
    (SignalPqxdh.Security.ReductionDsl.AuthHs.sigReductionAuthDslProg2 S b).handle.allOpsE legFixOkE = true := by
  rfl
theorem sigRedAuth_finish_legFix (S : Setup) (b : QueryBudget) :
    (SignalPqxdh.Security.ReductionDsl.AuthHs.sigReductionAuthDslProg2 S b).finish.allOpsE legFixOkE = true := by
  repeat' first | apply allOpsE_ite_of | apply allOpsE_bind_of | apply allOpsE_cite_of | rfl

/-- `allOpsE legFixOkE` for the legacy `sigRedAuth` reduction program. -/
theorem sigRedAuth_legFix (S : Setup) (b : QueryBudget) :
    (SignalPqxdh.Security.ReductionDsl.AuthHs.sigReductionAuthDslProg2 S b).allOpsE legFixOkE = true :=
  Computational.Proofs.SignalPqxdh.LegFixOkBase.CostedReduction.allOpsE_of
    (sigRedAuth_init_legFix S b) (sigRedAuth_handle_legFix S b) (sigRedAuth_finish_legFix S b)

theorem shcrAuth_init_legFix (S : Setup) (b : QueryBudget) :
    (SignalPqxdh.Security.ReductionDsl.AuthHs.shcrAuthDslProg S b).init.allOpsE legFixOkE = true := by
  repeat' first | apply allOpsE_ite_of | apply allOpsE_bind_of | apply allOpsE_cite_of | rfl
theorem shcrAuth_handlePre_legFix (S : Setup) (b : QueryBudget) :
    (SignalPqxdh.Security.ReductionDsl.AuthHs.shcrAuthDslProg S b).handlePre.allOpsE legFixOkE = true := by
  rfl
theorem shcrAuth_handlePost_legFix (S : Setup) (b : QueryBudget) :
    (SignalPqxdh.Security.ReductionDsl.AuthHs.shcrAuthDslProg S b).handlePost.allOpsE legFixOkE = true := by
  rfl
theorem shcrAuth_chDone_legFix (S : Setup) (b : QueryBudget) :
    (SignalPqxdh.Security.ReductionDsl.AuthHs.shcrAuthDslProg S b).chDone.allOpsE legFixOkE = true := by
  rfl
theorem shcrAuth_resume_legFix (S : Setup) (b : QueryBudget) :
    (SignalPqxdh.Security.ReductionDsl.AuthHs.shcrAuthDslProg S b).resume.allOpsE legFixOkE = true := by
  rfl
theorem shcrAuth_finish_legFix (S : Setup) (b : QueryBudget) :
    (SignalPqxdh.Security.ReductionDsl.AuthHs.shcrAuthDslProg S b).finish.allOpsE legFixOkE = true := by
  rfl

/-- `allOpsE legFixOkE` for the legacy `shcrAuth` reduction program. -/
theorem shcrAuth_legFix (S : Setup) (b : QueryBudget) :
    (SignalPqxdh.Security.ReductionDsl.AuthHs.shcrAuthDslProg S b).allOpsE legFixOkE = true :=
  Computational.Proofs.SignalPqxdh.LegFixOkBase.TwoStageCostedReduction.allOpsE_of
    (shcrAuth_init_legFix S b) (shcrAuth_handlePre_legFix S b) (shcrAuth_handlePost_legFix S b)
    (shcrAuth_chDone_legFix S b) (shcrAuth_resume_legFix S b) (shcrAuth_finish_legFix S b)

theorem fgAuthGapDh_init_legFix (S : Setup) (b : QueryBudget) :
    (SignalPqxdh.Security.ReductionDsl.AuthHs.fgAuthGapDhDslProg S b).init.allOpsE legFixOkE = true := by
  repeat' first | apply allOpsE_ite_of | apply allOpsE_bind_of | apply allOpsE_cite_of | rfl
theorem fgAuthGapDh_handle_legFix (S : Setup) (b : QueryBudget) :
    (SignalPqxdh.Security.ReductionDsl.AuthHs.fgAuthGapDhDslProg S b).handle.allOpsE legFixOkE = true := by
  rfl
theorem fgAuthGapDh_finish_legFix (S : Setup) (b : QueryBudget) :
    (SignalPqxdh.Security.ReductionDsl.AuthHs.fgAuthGapDhDslProg S b).finish.allOpsE legFixOkE = true := by
  rfl

/-- `allOpsE legFixOkE` for the legacy `fgAuthGapDh` reduction program. -/
theorem fgAuthGapDh_legFix (S : Setup) (b : QueryBudget) :
    (SignalPqxdh.Security.ReductionDsl.AuthHs.fgAuthGapDhDslProg S b).allOpsE legFixOkE = true :=
  Computational.Proofs.SignalPqxdh.LegFixOkBase.CostedReduction.allOpsE_of
    (fgAuthGapDh_init_legFix S b) (fgAuthGapDh_handle_legFix S b) (fgAuthGapDh_finish_legFix S b)

end Computational.Proofs.SignalPqxdh.LegFixOkAuth
