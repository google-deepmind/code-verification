/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOnDefs  -- proof-setup: allow-public-import

/-!
# `send` (`opk = false`) arm certificate of `canonAuMkR.handle` (`AuthMkSimStepDynXOnSendF`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).

One `kernel_rfl` certificate per module, so that no two large kernel evaluations share a
`lean` process (see `AuthMkSimStepDynXOnDefs` for the `polyB` form).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOnSendF

open _root_.SignalPqxdh (Setup)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (evalCompDXG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXHooks (auMkOpH auMkRawCH)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonPrfMkC tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOn (armSend onEnvShp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOnDefs (sendTags sendPoly
  cert_of_polyB)

theorem armSend_cert_false (S : Setup) (F : AuthKindFuels) :
    (evalCompDXG auMkOpH auMkRawCH sendTags (onEnvShp S _)
      (canonPrfMkC tightWidths (armSend S F false))).map (·.1) = some sendPoly :=
  cert_of_polyB _ _ _ _ (by kernel_rfl)

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOnSendF
