/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimRecvTWalkE1  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXWalk  -- proof-setup: allow-public-import
meta import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXWalk

/-!
# `armRecv … true` walk certificate, part E (E2 subtree; `recvTE1` is in `AuthMkSimRecvTWalkE1`) (`AuthMkSimRecvTWalkE`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).

One of the per-subtree `#dxcut` certificates of
`evalCompDXG auMkOpH auMkRawCH recvTagsT (onEnvShp S _) (mapQueryComp canonPrfMkQueryX (armRecv S F true))`,
composed in `AuthMkSimRecvTWalk`. Paths `[1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 1]`, `[1, 1, 0, 1, 1, 1, 1, 1, 1, 1]` and `[1, 1, 1]` are the
continuations of the three enclosing `bind`s after the `recv` block.
-/

public section

set_option autoImplicit false
set_option Elab.async false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimRecvTWalkE

open _root_.SignalPqxdh (Setup)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (evalCompDXG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXHooks (auMkOpH auMkRawCH)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (mapQueryComp tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonPrfMkWidenX (canonPrfMkQueryX)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOn (armRecv onEnvShp)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOnDefs (recvTagsT)

#dxcut recvTE2 [1, 1, 0, 1, 1, 1, 1, 1, 1, 1]
  (Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimRecvTWalkA.recvTA [1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0])
  (Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimRecvTWalkB.recvTB [1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0])
  (Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimRecvTWalkC1b.recvTC1b [1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 0])
  (Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimRecvTWalkC1a0.recvTC1a0 [1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0])
  (Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimRecvTWalkC1a1.recvTC1a1 [1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 0, 1])
  (Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimRecvTWalkC1a2.recvTC1a2 [1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1])
  (Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimRecvTWalkC2.recvTC2 [1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1])
  (Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimRecvTWalkD.recvTD [1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1])
  (Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimRecvTWalkE1.recvTE1 [1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 1])
  fun (S : Setup) (F : AuthKindFuels) => evalCompDXG auMkOpH auMkRawCH recvTagsT (onEnvShp S _)
  (mapQueryComp (fun g e => canonPrfMkQueryX tightWidths g e) (armRecv S F true))

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimRecvTWalkE
