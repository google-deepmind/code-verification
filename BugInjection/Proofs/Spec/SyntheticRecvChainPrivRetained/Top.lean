/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.Common.CoinsFresh
public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.DefsI0
public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.I0Laws
public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.PtNoCollision
public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.LeakStepAnalysis
public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision
public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RealRecvNoCollision

/-!
# Top-Level Spec-Half Disproof for `synthetic-recv-chain-priv-retained`

Exports `rcprCompFitsPinned`, `rcprCompFitsPinned_sub_fits`,
`rcprCompFitsPinned_satisfiable`, `spec_half_pinned`, and
`not_signalSessionSecurePlaced_of_implHalf` for `RecvChainPrivRetainedCli`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.Top

open DY.Libsignal.Composed.Refinement (ProtocolSetup)
open DY.Libsignal.Composed.Refinement.Cli (NextEventCollides)
open Symbolic.BugInjection
  (cliCompShape cliCompShapeRealSpec)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.DefsI0
  (rcprSetup rcprI0 rcprHooks0 rcprTrace CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.I0Laws
  (rcprI0_externContractsHoldCli rcprI0_hooksAgree)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.PtNoCollision
  (not_nextEventCollides_send not_nextEventCollides_send_real)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.LeakStepAnalysis
  (not_explains_full not_explains_full_real)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision
  (not_nextEventCollides_recv)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RealRecvNoCollision
  (not_nextEventCollides_recv_real)

abbrev rcprCompFitsPinned : cliCompShape.Interp → ProtocolSetup → Prop :=
  Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.DefsI0.rcprCompFitsPinned

theorem rcprCompFitsPinned_sub_fits :
    ∀ iw r, rcprCompFitsPinned iw r →
      Symbolic.BugInjection.Synthetic.Witnesses.RecvChainPrivRetainedCli.fits iw r :=
  Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.I0Laws.rcprCompFitsPinned_sub_fits

theorem rcprCompFitsPinned_satisfiable :
    ∃ iw r, rcprCompFitsPinned iw r :=
  Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.I0Laws.rcprCompFitsPinned_satisfiable

theorem spec_half_pinned :
    cliCompShape.SpecHalf rcprCompFitsPinned rcprTrace := by
  intro ⟨interp, W⟩ r hfit
  have hbase := hfit.1
  have hc := hbase.1
  have hi_eq := hbase.2.1
  subst hi_eq
  refine ⟨hc.1, ?_⟩
  intro S _ hor
  have hfit0 : rcprCompFitsPinned (rcprI0, rcprHooks0) r :=
    ⟨hbase, rcprI0_externContractsHoldCli, rcprI0_hooksAgree⟩
  rcases hor with ⟨g, ss, vis, hex⟩ | ⟨evs₁, ev, evs₂, g, ss, vis, hsplit, hex, hcol⟩
  · exact not_explains_full r S g ss vis hfit0 hex
  · cases hcmd : ev.cmd with
    | init _ _ | keygen _ _ =>
      unfold NextEventCollides at hcol
      rw [hcmd] at hcol
      exact hcol
    | send peer =>
      exact not_nextEventCollides_send r S g ss vis evs₁ ev evs₂ hfit0 hsplit hex ⟨peer, hcmd⟩ hcol
    | recv peer =>
      exact not_nextEventCollides_recv r S g ss vis evs₁ ev evs₂ hfit0
        (fun g' ss' vis' => not_explains_full r S g' ss' vis' hfit0) hsplit hex ⟨peer, hcmd⟩ hcol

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
