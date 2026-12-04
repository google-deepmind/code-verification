/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.Common.CoinsFresh
public import BugInjection.Proofs.Spec.SyntheticDhRatchetNoSendStep.DefsI0
public import BugInjection.Proofs.Spec.SyntheticDhRatchetNoSendStep.I0Laws
public import BugInjection.Proofs.Spec.SyntheticDhRatchetNoSendStep.PtNoCollision
public import BugInjection.Proofs.Spec.SyntheticDhRatchetNoSendStep.NoPrefixExplains
public import BugInjection.Proofs.Spec.SyntheticDhRatchetNoSendStep.RecvMemoBobStart
import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
import Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RealPrimsWitness

/-!
# Top-Level Spec-Half Disproof for `synthetic-dh-ratchet-no-send-step`

Exports the real-primitive + real-SPQR specification-half disproof
(`spec_half_real_spqr`, `not_signalSessionSecureReal_of_implHalf`,
`not_explains_trace_real`, `not_kyberMismatchOn_clean2_real`,
`coinsFresh_real_dhRatchetNoSendStepCli`, `cliSetupMatchesRealPinned_satisfiable`)
alongside the legacy `cliCompFitsPinned`, `spec_half_pinned`, and
`not_signalSessionSecurePlaced_of_implHalf` exports for `DhRatchetNoSendStepCli`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.Top

open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.Composed.Refinement (ProtocolSetup ProtocolSetupWF secretBytes)
open DY.Libsignal.Composed.Refinement.Cli
  (CliTraces CliTurn CoinsFresh ExternContractsHoldCli InvertsGuarded NextEventCollides
   RealPrimsMatch elfRel initDirs realCliHooks)
open Symbolic.BugInjection
  (CliSetupMatchesReal PQXDHSpqrSetup cliCompShape cliCompShapeReal fillFresh)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf
  (cliSetupMatchesReal_of_plausible compRecordsReal compRecordsReal_randomsAt)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.DefsI0
  (dhRatchetI0 dhRatchetHooks0)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.I0Laws
  (dhRatchetI0_externContractsHoldCli dhRatchetI0_hooksAgree)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.PtNoCollision
  (not_nextEventCollides_send not_nextEventCollides_send_real)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.NoPrefixExplains
  (dhEv0 dhEv1 dhEv2 dhEv3 not_explains_prefix4 not_explains_prefix4_real)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvCleanExplain (gClean xClean)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvMemoBobStart
  (KyberMismatchOn not_nextEventCollides_ev2 not_nextEventCollides_ev2_real)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvPeelPins (dhP0)

abbrev cliCompFitsPinned : cliCompShape.Interp → ProtocolSetup → Prop :=
  Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.DefsI0.cliCompFitsPinned

theorem cliCompFitsPinned_sub_fits :
    ∀ iw r, cliCompFitsPinned iw r →
      Symbolic.BugInjection.Synthetic.Witnesses.DhRatchetNoSendStepCli.fits iw r :=
  Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.I0Laws.cliCompFitsPinned_sub_fits

theorem cliCompFitsPinned_satisfiable :
    ∃ iw r, cliCompFitsPinned iw r :=
  Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.I0Laws.cliCompFitsPinned_satisfiable

private theorem trace_eq_prefix4 :
    ∃ e4, Symbolic.BugInjection.Synthetic.Witnesses.DhRatchetNoSendStepCli.trace =
      [.run dhEv0, .run dhEv1, .run dhEv2, .run dhEv3, e4] :=
  ⟨_, rfl⟩

theorem spec_half_pinned :
    cliCompShape.SpecHalf cliCompFitsPinned
      Symbolic.BugInjection.Synthetic.Witnesses.DhRatchetNoSendStepCli.trace := by
  intro ⟨interp, W⟩ r hfit
  have hbase := hfit.1
  obtain ⟨⟨hc, hi_eq, _, ⟨ha, _⟩, _, _⟩, _, _⟩ := hfit
  subst hi_eq
  refine ⟨hc.1, ?_⟩
  intro S _ hor
  have hfit0 : cliCompFitsPinned (dhRatchetI0, dhRatchetHooks0) r :=
    ⟨hbase, dhRatchetI0_externContractsHoldCli, dhRatchetI0_hooksAgree⟩
  obtain ⟨e4, htr_eq⟩ := trace_eq_prefix4
  rcases hor with ⟨g, ss, vis, hex⟩ | ⟨evs₁, ev, evs₂, g, ss, vis, hsplit, hex, hcol⟩
  · rw [htr_eq] at hex
    exact not_explains_prefix4 r S g ss vis [e4] ha hex
  · have hsp := htr_eq.symm.trans hsplit
    rcases evs₁ with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, rest⟩⟩⟩⟩
    · simp only [List.nil_append, List.cons.injEq, CliEvent.run.injEq] at hsp
      rcases hsp with ⟨rfl, _⟩
      have hcmd0 : dhEv0.cmd = .init ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ "bundle" := rfl
      unfold NextEventCollides at hcol
      rw [hcmd0] at hcol
      exact hcol
    · simp only [List.cons_append, List.nil_append, List.cons.injEq, CliEvent.run.injEq] at hsp
      rcases hsp with ⟨rfl, rfl, _⟩
      have hcmd1 : dhEv1.cmd = .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ := rfl
      exact not_nextEventCollides_send r S g ss vis [.run dhEv0] dhEv1 evs₂
        hfit0 hsplit hex ⟨_, hcmd1⟩ hcol
    · simp only [List.cons_append, List.nil_append, List.cons.injEq, CliEvent.run.injEq] at hsp
      rcases hsp with ⟨rfl, rfl, rfl, _⟩
      exact not_nextEventCollides_ev2 hfit0 hex hcol
    · simp only [List.cons_append, List.nil_append, List.cons.injEq, CliEvent.run.injEq] at hsp
      rcases hsp with ⟨rfl, rfl, rfl, rfl, _⟩
      have hcmd3 : dhEv3.cmd = .send ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩ := rfl
      exact not_nextEventCollides_send r S g ss vis
        [.run dhEv0, .run dhEv1, .run dhEv2] dhEv3 evs₂
        hfit0 hsplit hex ⟨_, hcmd3⟩ hcol
    · rcases rest with _ | ⟨x4, rest'⟩
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hsp
        rcases hsp with ⟨rfl, rfl, rfl, rfl, _⟩
        exact not_explains_prefix4 r S g ss vis [] ha hex
      · have hlen := congrArg List.length hsp
        simp at hlen

theorem coinsFresh_dhRatchetNoSendStepCli :
    ∀ iw r, cliCompFitsPinned iw r →
      DY.Libsignal.Composed.Refinement.Cli.CoinsFresh r
        Symbolic.BugInjection.Synthetic.Witnesses.DhRatchetNoSendStepCli.trace :=
  fun _ _ hf => Symbolic.BugInjection.Proofs.Common.CoinsFresh.coinsFresh_of_compFits hf.1.1 (by decide +kernel)

/-! ## Real-Primitive + Real-SPQR Stage-5 Disproof -/

abbrev CliSetupMatchesRealPinned :
    PQXDHSpqrSetup → cliCompShape.Interp → ProtocolSetup → Prop :=
  Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.DefsI0.CliSetupMatchesRealPinned

/-- Alias for `Symbolic.BugInjection.cliCompShapeRealSpec` (`RealSpqrMatch S`). -/
abbrev cliCompShapeRealSpec : Symbolic.BugInjection.RefinementShape :=
  Symbolic.BugInjection.cliCompShapeRealSpec

theorem cliSetupMatchesRealPinned_satisfiable :
    ∃ iw r,
      CliSetupMatchesRealPinned
        Symbolic.BugInjection.Synthetic.Witnesses.DhRatchetNoSendStepCli.setup iw r := by
  let w := Symbolic.BugInjection.Synthetic.Witnesses.DhRatchetNoSendStepCli.setup
  obtain ⟨interp, hc, hReal⟩ :=
    Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RealPrimsWitness.real_prims_admissible_witness
  have hPlaus : w.Plausible := by decide +kernel
  let r := compRecordsReal interp w
  have hSec345 :
      secretBytes r 3 = fillFresh 11 64 ∧
      secretBytes r 4 = fillFresh 16 64 ∧
      secretBytes r 5 = fillFresh 17 64 := by
    have hR := compRecordsReal_randomsAt interp w
    refine ⟨?_, ?_, ?_⟩ <;>
      (dsimp only [r]; rw [secretBytes, hR];
       simp [compRecordsReal, PQXDHSpqrSetup.fresh, show w.withOpk = false from rfl])
  exact ⟨(interp, realCliHooks), r,
    cliSetupMatchesReal_of_plausible w hPlaus hc hReal, hSec345, rfl, rfl⟩

theorem coinsFresh_real_dhRatchetNoSendStepCli :
    ∀ iw r,
      CliSetupMatchesRealPinned
        Symbolic.BugInjection.Synthetic.Witnesses.DhRatchetNoSendStepCli.setup iw r →
      CoinsFresh r Symbolic.BugInjection.Synthetic.Witnesses.DhRatchetNoSendStepCli.trace :=
  fun _ _ hf =>
    Symbolic.BugInjection.Proofs.Common.CoinsFresh.coinsFresh_of_compFits hf.1.1 (by decide +kernel)

theorem not_explains_trace_real (iw : cliCompShape.Interp) (r : ProtocolSetup)
    (S : DY.Libsignal.Composed.Refinement.OpaqueSymbolSemantics)
    (g : DY.Libsignal.Composed.Refinement.Ghost)
    (ss : List DY.Libsignal.Composed.Refinement.Step)
    (vis : List DY.Libsignal.Composed.Refinement.VisEntry)
    (hfit : CliSetupMatchesRealPinned
      Symbolic.BugInjection.Synthetic.Witnesses.DhRatchetNoSendStepCli.setup iw r) :
    ¬ DY.Libsignal.Composed.Refinement.Explains iw.1 r S g ss vis
        Symbolic.BugInjection.Synthetic.Witnesses.DhRatchetNoSendStepCli.trace := by
  intro hex
  obtain ⟨e4, htr_eq⟩ := trace_eq_prefix4
  rw [htr_eq] at hex
  exact not_explains_prefix4_real r S g ss vis [e4] hfit.1.2.2 hfit.2.2.1 hex

/-- Unconditional refutation of scoped `KyberMismatchOn` at Call 2 (`dhEv2`) under
`CliSetupMatchesRealPinned`, discharging the scoped Kyber-mismatch disjunct. -/
theorem not_kyberMismatchOn_clean2_real {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {S : DY.Libsignal.Composed.Refinement.OpaqueSymbolSemantics}
    (hfit : CliSetupMatchesRealPinned
      Symbolic.BugInjection.Synthetic.Witnesses.DhRatchetNoSendStepCli.setup iw r) :
    ¬ KyberMismatchOn iw.1 r S (gClean 64) dhP0 (xClean 64) :=
  Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvMemoBobStart.not_kyberMismatchOn_clean2_real
    hfit

/-- Unconditional real-primitive + real-SPQR specification-half disproof for
`DhRatchetNoSendStepCli.trace`. -/
theorem spec_half_real_spqr :
    cliCompShapeRealSpec.SpecHalf
      (CliSetupMatchesRealPinned
        Symbolic.BugInjection.Synthetic.Witnesses.DhRatchetNoSendStepCli.setup)
      Symbolic.BugInjection.Synthetic.Witnesses.DhRatchetNoSendStepCli.trace := by
  intro iw r hfit
  refine ⟨hfit.1.1.1, ?_⟩
  intro S hSpqr hor
  obtain ⟨e4, htr_eq⟩ := trace_eq_prefix4
  rcases hor with ⟨g, ss, vis, hex⟩ | ⟨evs₁, ev, evs₂, g, ss, vis, hsplit, hex, hcol⟩
  · exact not_explains_trace_real iw r S g ss vis hfit hex
  · have hsp := htr_eq.symm.trans hsplit
    rcases evs₁ with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, rest⟩⟩⟩⟩
    · simp only [List.nil_append, List.cons.injEq, CliEvent.run.injEq] at hsp
      rcases hsp with ⟨rfl, _⟩
      have hcmd0 : dhEv0.cmd = .init ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ "bundle" := rfl
      unfold NextEventCollides at hcol
      rw [hcmd0] at hcol
      exact hcol
    · simp only [List.cons_append, List.nil_append, List.cons.injEq, CliEvent.run.injEq] at hsp
      rcases hsp with ⟨rfl, rfl, _⟩
      have hcmd1 : dhEv1.cmd = .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ := rfl
      exact not_nextEventCollides_send_real iw r S g ss vis [.run dhEv0] dhEv1 evs₂
        hfit hsplit hex ⟨_, hcmd1⟩ hcol
    · simp only [List.cons_append, List.nil_append, List.cons.injEq, CliEvent.run.injEq] at hsp
      rcases hsp with ⟨rfl, rfl, rfl, _⟩
      exact not_nextEventCollides_ev2_real hfit hSpqr hex hcol
    · simp only [List.cons_append, List.nil_append, List.cons.injEq, CliEvent.run.injEq] at hsp
      rcases hsp with ⟨rfl, rfl, rfl, rfl, _⟩
      have hcmd3 : dhEv3.cmd = .send ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩ := rfl
      exact not_nextEventCollides_send_real iw r S g ss vis
        [.run dhEv0, .run dhEv1, .run dhEv2] dhEv3 evs₂
        hfit hsplit hex ⟨_, hcmd3⟩ hcol
    · rcases rest with _ | ⟨x4, rest'⟩
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hsp
        rcases hsp with ⟨rfl, rfl, rfl, rfl, _⟩
        exact not_explains_prefix4_real r S g ss vis [] hfit.1.2.2 hfit.2.2.1 hex
      · have hlen := congrArg List.length hsp
        simp at hlen

/-- Refutes `SignalSessionSecureLegacy bytes` from a real-primitive direct-ELF implementation half
for `DhRatchetNoSendStepCli`. -/
theorem not_signalSessionSecureReal_of_implHalf {bytes : List (BitVec 8)}
    (hi : ∀ (elf : Arm64.Process.ElfImage) (addrs : CryptoVerification.SignalSession.CliElfAddrs),
      Arm64.Process.ElfImage.parse bytes = .ok elf →
      CryptoVerification.SignalSession.resolveCliElfAddrs bytes elf = .ok addrs →
      (cliCompShapeReal addrs).ImplHalf
        (CliSetupMatchesRealPinned
          Symbolic.BugInjection.Synthetic.Witnesses.DhRatchetNoSendStepCli.setup)
        elf Symbolic.BugInjection.Synthetic.Witnesses.DhRatchetNoSendStepCli.trace) :
    ¬ DY.Libsignal.Composed.Security.SignalSessionSecureLegacy bytes :=
  Symbolic.BugInjection.not_signalSessionSecureReal_of_realSpec_witness
    spec_half_real_spqr hi coinsFresh_real_dhRatchetNoSendStepCli

end Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.Top
