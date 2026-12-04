/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindPrfFixMkArm -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.PqFixLift
import Computational.Proofs.WordRAM.Compile.LenAIRfl

/-!
# `allOpsE pqFixOkE` for the `authMkRecvPreKB … false` online arm of `prfMkKindHandleC`

**Checked by Lean.** One heavy arm per module (the arm's `kernel_rfl` check is memory-heavy, and
Lean checks the theorems of one file in parallel). Reduced by `mapComp_allOpsE` to the
pre-lift `legFixOkE` check, closed by `kernel_rfl` (kernel-checked `Eq.refl`).
-/
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms (authMkRecvPreKB)
open SignalPqxdh (Setup)

public section

namespace Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindPrfFixMkR0

open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindPrfFixMkArm (mkOnlineInnerC)
open Computational.Proofs.SignalPqxdh.PqFixFacts (pqFixOkE)

set_option autoImplicit false

open _root_.SignalPqxdh (Setup)
open _root_.ReductionDsl (Comp)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.SignalPqxdh.AtomicLift (mapComp tlPrfMk)
open Computational.Proofs.SignalPqxdh.PqFixLift (mapComp_allOpsE queryFixOk_tlPrfMk)

theorem mkInnerR0_fix (S : Setup) (F : AuthKindFuels) :
    (mapComp tlPrfMk (mkOnlineInnerC S F.K_on
      (fun core x => authMkRecvPreKB S F.K_on F.K_ro false core x))).allOpsE pqFixOkE = true :=
  mapComp_allOpsE queryFixOk_tlPrfMk _ (by kernel_rfl)

end Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindPrfFixMkR0
