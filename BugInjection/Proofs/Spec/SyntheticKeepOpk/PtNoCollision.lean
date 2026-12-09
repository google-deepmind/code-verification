/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticKeepOpk.RealSetup
import BugInjection.Proofs.Spec.SyntheticKeepOpk.NoFullExplains.PtSend

/-!
# Plaintext Collision Absence on All `.send` Events of `KeepOpkCli`
-/

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticKeepOpk.PtNoCollision

open DY.Libsignal.HwEvents (RunEvent CliEvent)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup OpaqueSymbolSemantics Ghost Step VisEntry Explains)
open DY.Libsignal.Composed.Refinement.Cli (NextEventCollides)
open Symbolic.BugInjection (cliCompShape)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RealSetup (keepOpkCompFitsRealPinned)

public theorem not_nextEventCollides_send_real
    (iw : cliCompShape.Interp)
    (r : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ss : List Step) (vis : List VisEntry)
    (evs₁ : List CliEvent) (ev : RunEvent) (evs₂ : List CliEvent)
    (hfit : keepOpkCompFitsRealPinned iw r)
    (hsplit : Symbolic.BugInjection.Synthetic.Witnesses.KeepOpkCli.trace = evs₁ ++ .run ev :: evs₂)
    (hex : Explains iw.1 r S g ss vis evs₁)
    (hsend : ∃ peer, ev.cmd = .send peer) :
    ¬ NextEventCollides iw.1 r S g ss vis evs₁ ev :=
  Symbolic.BugInjection.Proofs.SyntheticKeepOpk.NoFullExplains.PtSend.not_nextEventCollides_send_real
    iw r S g ss vis evs₁ ev evs₂ hfit hsplit hex hsend

end Symbolic.BugInjection.Proofs.SyntheticKeepOpk.PtNoCollision
