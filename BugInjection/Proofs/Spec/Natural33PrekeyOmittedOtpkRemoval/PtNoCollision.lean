/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Natural33PrekeyOmittedOtpkRemoval.RealSetup
import BugInjection.Proofs.Spec.Natural33PrekeyOmittedOtpkRemoval.NoFullExplains.PtSend

/-!
# Real-Primitive Plaintext Collision Absence on `.send` Events of `N33PrekeyOmittedOtpkRemovalCli`

Proves `not_nextEventCollides_send_real`: no `.send` run event in
`N33PrekeyOmittedOtpkRemovalCli.trace` can satisfy `NextEventCollides` after an explained prefix
under `n33CompFitsRealPinned`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.Natural33PrekeyOmittedOtpkRemoval.PtNoCollision

open DY.Libsignal.HwEvents (RunEvent CliEvent)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup OpaqueSymbolSemantics Ghost Step VisEntry Explains)
open DY.Libsignal.Composed.Refinement.Cli (NextEventCollides)
open Symbolic.BugInjection (cliCompShape)
open Symbolic.BugInjection.Proofs.Natural33PrekeyOmittedOtpkRemoval.RealSetup
  (n33CompFitsRealPinned)

theorem not_nextEventCollides_send_real
    (iw : cliCompShape.Interp)
    (r : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ss : List Step) (vis : List VisEntry)
    (evs₁ : List CliEvent) (ev : RunEvent) (evs₂ : List CliEvent)
    (hfit : n33CompFitsRealPinned iw r)
    (hsplit :
      Symbolic.BugInjection.NaturalMutants.Witnesses.N33PrekeyOmittedOtpkRemovalCli.trace =
        evs₁ ++ .run ev :: evs₂)
    (hex : Explains iw.1 r S g ss vis evs₁)
    (hsend : ∃ peer, ev.cmd = .send peer) :
    ¬ NextEventCollides iw.1 r S g ss vis evs₁ ev :=
  Symbolic.BugInjection.Proofs.Natural33PrekeyOmittedOtpkRemoval.NoFullExplains.PtSend.not_nextEventCollides_send_real
    iw r S g ss vis evs₁ ev evs₂ hfit hsplit hex hsend

end Symbolic.BugInjection.Proofs.Natural33PrekeyOmittedOtpkRemoval.PtNoCollision
