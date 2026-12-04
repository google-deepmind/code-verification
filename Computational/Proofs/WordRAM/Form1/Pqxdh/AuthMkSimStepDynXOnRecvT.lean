/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimRecvTWalk  -- proof-setup: allow-public-import

/-!
# `recv` (`opk = true`) arm certificate of `canonAuMkR.handle` (`AuthMkSimStepDynXOnRecvT`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).

`armRecv_cert_true` with the certified fuel polynomial `recvPolyT`, from the split `dxwalk`
certificate `AuthMkSimRecvTWalk.recvT.cert` (via `canonPrfMkC_eq_X`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOnRecvT

open _root_.SignalPqxdh (Setup)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (FuelPoly evalCompDXG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXHooks (auMkOpH auMkRawCH)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonPrfMkC tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonPrfMkWidenX (canonPrfMkC_eq_X)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOn (armRecv onEnvShp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOnDefs (recvTagsT)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimRecvTWalk (recvT.r recvT.cert)

/-- The certified fuel polynomial of the `recv` arm with a one-time prekey. -/
@[expose] def recvPolyT : FuelPoly := ⟨2613484019, 1049380618, 0, 0, 0, 190569, 38234911, 23357, 192, 6621, 0⟩

theorem recvT_r_fst (S : Setup) (F : AuthKindFuels) : (recvT.r S F).1 = recvPolyT := by
  rfl

theorem armRecv_cert_true (S : Setup) (F : AuthKindFuels) :
    (evalCompDXG auMkOpH auMkRawCH recvTagsT (onEnvShp S _)
      (canonPrfMkC tightWidths (armRecv S F true))).map (·.1) = some recvPolyT := by
  rw [canonPrfMkC_eq_X, recvT.cert S F, Option.map_some, recvT_r_fst]

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOnRecvT
