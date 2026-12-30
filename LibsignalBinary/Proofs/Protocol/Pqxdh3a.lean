/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng

/-!
# `<Pqxdh as Handshake>::accept` Stack & Heap Budgets (`LibsignalBinary.Proofs.Protocol.Pqxdh3a`)

Public heap and stack budget definitions (`pqxdhAcceptPhysNeed`, `pqxdhAcceptSlotsNeed`,
`pqxdhAcceptSubStack`) for `<Pqxdh as Handshake>::accept` (`P122`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.Pqxdh3a

open Arm64.Process (ProcessOutcome)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)

@[expose] def pqxdhAcceptPhysNeed : Nat := mallocPhysCost 192 + 5 * mallocPhysCost 32

@[expose] def pqxdhAcceptSlotsNeed : Nat := mallocSlotsCost 192 + 5 * mallocSlotsCost 32

@[expose] def pqxdhAcceptSubStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  max 65536 (max (4256 + m.mallocStackNeed) (max (160 + m.reallocStackNeed) m.freeStackNeed))

end LibsignalBinary.Proofs.Protocol.Pqxdh3a
