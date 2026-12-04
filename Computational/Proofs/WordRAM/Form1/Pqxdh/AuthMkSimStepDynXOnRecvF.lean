/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXWalk  -- proof-setup: allow-public-import
meta import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXWalk
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkRecvBound  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOnRecvFE  -- proof-setup: allow-public-import

/-!
# `recv` (`opk = false`) arm certificate of `canonAuMkR.handle` (`AuthMkSimStepDynXOnRecvF`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).

Glue module: `#dxhyb` over the whole `armRecv S F false` program, closing the seven large subtrees
by the cut certificates `AuthMkSimStepDynXOnRecvF{A,B0b,B0,B1,D,C,E}.cut` (one module each) as plain
lemmas. `recvPolyF` is the certified literal fuel polynomial; `recvPolyF_small` is its
`RecvPolySmall` check (consumed by `AuthMkRecvBound.mkRecvArmBound_of_certs`).
-/

set_option autoImplicit false
set_option Elab.async false

public section

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOnRecvF

open _root_.SignalPqxdh (Setup)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (FuelPoly evalCompDXG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXHooks (auMkOpH auMkRawCH)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonPrfMkC mapQueryComp tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonPrfMkWidenX (canonPrfMkQueryX canonPrfMkC_eq_X)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOn (armRecv onEnvShp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOnDefs (recvTagsF)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkRecvBound (RecvPolySmall)

#dxhyb recvF 200
    (Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOnRecvFA.cut [1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0])
    (Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOnRecvFB0b.cut [1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1])
    (Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOnRecvFB0.cut [1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0])
    (Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOnRecvFB1.cut [1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1])
    (Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOnRecvFD.cut [1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1])
    (Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOnRecvFC.cut [1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 1])
    (Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOnRecvFE.cut [1, 1, 0, 1, 1, 1, 1, 1, 1, 1])
  fun (S : Setup) (F : AuthKindFuels) => evalCompDXG auMkOpH auMkRawCH recvTagsF (onEnvShp S _)
    (mapQueryComp (fun g e => canonPrfMkQueryX tightWidths g e) (armRecv S F false))

/-- Certified fuel polynomial of the `recv` (`opk = false`) arm (literal value of `(recvF.r S F).1`). -/
@[expose] def recvPolyF : FuelPoly :=
  { c := 2597026362, kOn := 817936464, kOn2 := 0, kDh := 0, kDh2 := 0, kRo := 158877,
    kH := 38234911, kL := 22916, kHL := 192, kOnL := 5739, kDhL := 0 }

theorem armRecv_cert_false (S : Setup) (F : AuthKindFuels) :
    (evalCompDXG auMkOpH auMkRawCH recvTagsF (onEnvShp S _)
      (canonPrfMkC tightWidths (armRecv S F false))).map (·.1) = some recvPolyF := by
  rw [canonPrfMkC_eq_X, recvF.cert S F]; rfl

theorem recvPolyF_small : RecvPolySmall recvPolyF = true := by decide
end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOnRecvF
