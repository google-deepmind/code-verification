/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.DefsI0
import BugInjection.Proofs.Spec.Common.PtSymKemShared

/-!
# Plaintext Collision Absence on All `.send` Events of `rcprTrace`
-/

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.PtNoCollision

open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.HwEvents (RunEvent CliEvent)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup OpaqueSymbolSemantics Ghost Step VisEntry Explains)
open DY.Libsignal.Composed.Refinement.Cli (NextEventCollides)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.DefsI0
  (rcprSetup rcprTrace CliSetupMatchesRealPinned)

private theorem rcprSendInputsValid_eq_true :
    Symbolic.BugInjection.Proofs.Common.PtSymKemShared.sendInputsValid rcprTrace = true := by
  decide +kernel

public theorem not_nextEventCollides_send_real
    (iw : ExternInterpretation × CryptoVerification.SignalSession.CliHooks)
    (r : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ss : List Step) (vis : List VisEntry)
    (evs₁ : List CliEvent) (ev : RunEvent) (evs₂ : List CliEvent)
    (hfit : CliSetupMatchesRealPinned rcprSetup iw r)
    (hsplit : rcprTrace = evs₁ ++ .run ev :: evs₂)
    (hex : Explains iw.1 r S g ss vis evs₁)
    (hsend : ∃ peer, ev.cmd = .send peer) :
    ¬ NextEventCollides iw.1 r S g ss vis evs₁ ev :=
  Symbolic.BugInjection.Proofs.Common.PtSymKemShared.not_nextEventCollides_send_real_of
    hfit.1.1.1 hfit.1.2.1.1 hfit.1.2.2 rcprSendInputsValid_eq_true hsplit hex hsend

end Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.PtNoCollision
