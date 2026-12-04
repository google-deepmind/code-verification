/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.UA.BI.RAB.Defs
import Symbolic.Proofs.Swarm.UA.BI.G.XlateMovesToCli
import Symbolic.Proofs.Swarm.UA.XlateExcW

/-!
# Whisper and Promoted-Session Collision Translation

Instantiates `Symbolic.Proofs.Swarm.UA.XlateExcW.xlate_exc_w_m` at `UAMode.full`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Swarm.UA.BI.G.XlateExcW

open Symbolic.Proofs.Swarm.UA.BI.RAB.Defs (XlateInvSpecB XlateExcWSpecB)

/-- Absence of `CollisionAfterExplainedPrefix` refutes `SignalMsgAcceptedOnlyViaCollisionMoves` at
the call's cut, given `XlateInvSpecB`. -/
theorem xlate_exc_w_b_of (hXI : XlateInvSpecB) : XlateExcWSpecB :=
  Symbolic.Proofs.Swarm.UA.XlateExcW.xlate_exc_w_m (mode := .full) hXI
    Symbolic.Proofs.Swarm.UA.BI.G.XlateMovesToCli.acceptsViaCliMoves_to_acceptsViaCli

end Symbolic.Proofs.Swarm.UA.BI.G.XlateExcW
