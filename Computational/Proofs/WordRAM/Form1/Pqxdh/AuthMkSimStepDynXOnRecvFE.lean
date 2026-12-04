/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXWalk  -- proof-setup: allow-public-import
meta import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXWalk
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOnDefs  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonPrfMkWidenX  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOnRecvFC  -- proof-setup: allow-public-import

/-!
# `recv` (`opk = false`) arm certificate, cut `E` (`AuthMkSimStepDynXOnRecvFE`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).

`#dxhyb` cut of the sub-program at path `[1, 1, 0, 1, 1, 1, 1, 1, 1, 1]` of `armRecv S F false` (see
`AuthMkSimStepDynXOnRecvF` for the composition). Split into its own module to keep each module's
kernel check well under 10 minutes; earlier sibling cuts are imported because the walk threads loop
caps left to right.
-/

set_option autoImplicit false
set_option Elab.async false

public section

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOnRecvFE

open _root_.SignalPqxdh (Setup)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (evalCompDXG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXHooks (auMkOpH auMkRawCH)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (mapQueryComp tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonPrfMkWidenX (canonPrfMkQueryX)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOn (armRecv onEnvShp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOnDefs (recvTagsF)

#dxhyb cut 200 [1, 1, 0, 1, 1, 1, 1, 1, 1, 1]
    (Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOnRecvFA.cut [1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0])
    (Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOnRecvFB0b.cut [1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1])
    (Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOnRecvFB0.cut [1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0])
    (Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOnRecvFB1.cut [1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1])
    (Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOnRecvFD.cut [1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1])
    (Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOnRecvFC.cut [1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 1])
  fun (S : Setup) (F : AuthKindFuels) => evalCompDXG auMkOpH auMkRawCH recvTagsF (onEnvShp S _)
    (mapQueryComp (fun g e => canonPrfMkQueryX tightWidths g e) (armRecv S F false))

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOnRecvFE
