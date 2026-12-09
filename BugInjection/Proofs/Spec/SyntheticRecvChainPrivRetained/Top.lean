/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.DefsI0
public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.PtNoCollision
public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.LeakStepAnalysis
public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RealRecvNoCollision

/-!
# Top-Level Real-Primitive Spec-Half Disproof for `synthetic-recv-chain-priv-retained`

Exports `spec_half_real` for `RecvChainPrivRetainedCli`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.Top

open DY.Libsignal.Composed.Refinement.Cli (NextEventCollides)
open Symbolic.BugInjection (cliCompShapeRealSpec)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.DefsI0
  (rcprSetup rcprTrace CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.PtNoCollision
  (not_nextEventCollides_send_real)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.LeakStepAnalysis
  (not_explains_full_real)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RealRecvNoCollision
  (not_nextEventCollides_recv_real)

theorem spec_half_real :
    cliCompShapeRealSpec.SpecHalf (CliSetupMatchesRealPinned rcprSetup) rcprTrace := by
  intro iw r hfit
  refine ⟨hfit.1.1.1, ?_⟩
  intro S hSpqr hor
  rcases hor with ⟨g, ss, vis, hex⟩ | ⟨evs₁, ev, evs₂, g, ss, vis, hsplit, hex, hcol⟩
  · exact not_explains_full_real iw r S g ss vis hfit hex
  · cases hcmd : ev.cmd with
    | init _ _ | keygen _ _ =>
      unfold NextEventCollides at hcol
      rw [hcmd] at hcol
      exact hcol
    | send peer =>
      exact not_nextEventCollides_send_real iw r S g ss vis evs₁ ev evs₂ hfit hsplit hex ⟨peer, hcmd⟩ hcol
    | recv peer =>
      rcases iw with ⟨interp, W⟩
      exact not_nextEventCollides_recv_real r S g ss vis evs₁ ev evs₂ hfit hSpqr hsplit hex ⟨peer, hcmd⟩ hcol

end Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.Top
