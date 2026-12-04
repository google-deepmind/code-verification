/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.LegFixOkBase -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.LenAIRfl
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfBase -- proof-setup: allow-public-import

/-!
# LegFixOkPrfMkPreRecv

**Checked by Lean.** `allOpsE legFixOkE` for the receive arms of the pre-challenge step of the legacy `prfMsgKeys` handler.
Split out of `LegFixOkPrfMkPre` to keep each module under the 10G build cap.
-/
open Computational.Proofs.SignalPqxdh.PqFixLift (legFixOkE)
open ReductionDsl (Ty Var)
open SignalPqxdh (Setup)

public section

namespace Computational.Proofs.SignalPqxdh.LegFixOkPrfMkPreRecv

open Computational.Proofs.ReductionDsl.RunFixFits (OpArgPred)

set_option autoImplicit false

open _root_.ReductionDsl (Comp Expr Var Ty Iface CostedReduction TwoStageCostedReduction)
open SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqGapDhIface B)

/-- The `authMkRecvPreB true` arm of `prfMkStepPreC` (generic in the context extension). -/
theorem authMkRecvPreB_true_legFix (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    [SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ] [SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ]
    (core : Var Γ₁ SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMkCoreTy) (x : Var Γ₂ SignalPqxdh.Security.ReductionDsl.AuthPrf.recvQTy) :
    (SignalPqxdh.Security.ReductionDsl.AuthPrf.authMkRecvPreB S K true (Δ := Δ) core x).allOpsE legFixOkE = true := by
  kernel_rfl

/-- The `authMkRecvPreB false` arm of `prfMkStepPreC` (generic in the context extension). -/
theorem authMkRecvPreB_false_legFix (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    [SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ] [SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ]
    (core : Var Γ₁ SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMkCoreTy) (x : Var Γ₂ SignalPqxdh.Security.ReductionDsl.AuthPrf.recvQTy) :
    (SignalPqxdh.Security.ReductionDsl.AuthPrf.authMkRecvPreB S K false (Δ := Δ) core x).allOpsE legFixOkE = true := by
  kernel_rfl

end Computational.Proofs.SignalPqxdh.LegFixOkPrfMkPreRecv
