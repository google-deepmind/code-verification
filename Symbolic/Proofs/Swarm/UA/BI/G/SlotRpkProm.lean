/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.UA.BI.RAB.Defs
import Symbolic.Proofs.Swarm.UA.SlotRpkProm

/-!
# Bob Session-Promotion Pre-Key Receive Slot

Instantiates `Symbolic.Proofs.Swarm.UA.SlotRpkProm` at `UAMode.full`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Swarm.UA.BI.G.SlotRpkProm

open Symbolic.Proofs.Swarm.UA.BI.RAB.Defs (UASlotRpkPromSpecB XlateInvSpecB XlateExcWSpecB)

/-- Bob's matching-session promotion `recv` slot preserves `PqTurnSim1A` and `UAInvB`, given
`XlateInvSpecB` and `XlateExcWSpecB`. -/
theorem uab_slot_rpk_prom_of (hInv : XlateInvSpecB) (hExcW : XlateExcWSpecB) :
    UASlotRpkPromSpecB :=
  Symbolic.Proofs.Swarm.UA.SlotRpkProm.slot_rpk_prom_ua_of_xlateM (mode := .full) hInv hExcW

end Symbolic.Proofs.Swarm.UA.BI.G.SlotRpkProm
