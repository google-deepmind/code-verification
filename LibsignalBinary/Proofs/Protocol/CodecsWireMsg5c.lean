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
# `SignalMessage::new` Stack Budget (`Protocol.CodecsWireMsg5c`)

Defines `smNewStackNeed` (`6144 + max mallocStackNeed freeStackNeed`) for `P032`
(`SignalMessage::new`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsWireMsg5c

open Arm64.Process (ProcessOutcome)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)

/-- Concrete stack budget for `P032` `SignalMessage::new` (`416`-byte frame + `compute_mac`'s
`496 + max 4640 (max (32 + mallocStackNeed) freeStackNeed)` ≤ `6144 + max mallocStackNeed freeStackNeed`). -/
@[expose] def smNewStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  6144 + Nat.max m.mallocStackNeed m.freeStackNeed

end LibsignalBinary.Proofs.Protocol.CodecsWireMsg5c
