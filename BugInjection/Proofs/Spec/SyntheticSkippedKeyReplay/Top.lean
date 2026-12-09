/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.Defs
public import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealFits
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealNoFullExplains
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealStep1
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealStep2

/-!
# Machine-Checked Real-Primitive Spec-Half Disproof for `synthetic-skipped-key-replay`

Proves `spec_half_real`, `cliSetupMatchesRealPinned_satisfiable_skr`,
`coinsFresh_realPinned_skippedKeyReplayCli`, and `not_signalSessionSecureReal_of_implHalf`
for `Symbolic.BugInjection.Synthetic.Witnesses.SkippedKeyReplayCli`.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.Top

open Arm64.Process (ElfImage)
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.Composed.Refinement (ProtocolSetup OpaqueSymbolSemantics Ghost Step VisEntry Explains)
open DY.Libsignal.Composed.Refinement.Cli (CollisionAfterExplainedPrefix NextEventCollides CoinsFresh RealSpqrMatch)
open DY.Libsignal.Composed.Security (SignalSessionSecureLegacy)
open Symbolic.BugInjection
open Symbolic.BugInjection.Synthetic
open Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay

@[expose] public section

attribute [local irreducible] Symbolic.BugInjection.hexBytes

private def NoCollisionFrom (interp : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (evs₁ rest : List CliEvent) : Prop :=
  ∀ δ ev evs₂ g ss vis,
    rest = δ ++ (.run ev :: evs₂) →
    Explains interp r S g ss vis (evs₁ ++ δ) →
    ¬ NextEventCollides interp r S g ss vis (evs₁ ++ δ) ev

private theorem not_collisionAfterExplainedPrefix_of_from {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {evs : List CliEvent}
    (h : NoCollisionFrom interp r S [] evs) :
    ¬ CollisionAfterExplainedPrefix interp r S evs := by
  rintro ⟨evs₁, ev, evs₂, g, ss, vis, rfl, hExp, hCol⟩
  exact h evs₁ ev evs₂ g ss vis rfl (by simpa using hExp) (by simpa using hCol)

private theorem not_collision_nil {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {evs₁ : List CliEvent} :
    NoCollisionFrom interp r S evs₁ [] := by
  intro δ _ _ _ _ _ heq
  cases δ <;> cases heq

private theorem not_collision_step_env {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {evs₁ : List CliEvent} {e : DY.Libsignal.HwEvents.EnvEvent}
    {rest : List CliEvent}
    (h_tail : NoCollisionFrom interp r S (evs₁ ++ [.env e]) rest) :
    NoCollisionFrom interp r S evs₁ (.env e :: rest) := by
  intro δ ev evs₂ g ss vis heq hExp
  cases δ with
  | nil => cases heq
  | cons d δ' =>
    simp only [List.cons_append, List.cons.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    have hassoc : evs₁ ++ (.env e :: δ') = (evs₁ ++ [.env e]) ++ δ' := by simp [List.append_assoc]
    rw [hassoc] at hExp ⊢
    exact h_tail δ' ev evs₂ g ss vis rfl hExp

private theorem not_collision_step_run {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {evs₁ : List CliEvent} {ev : RunEvent} {rest : List CliEvent}
    (h_here : ∀ g ss vis, Explains interp r S g ss vis evs₁ →
      ¬ NextEventCollides interp r S g ss vis evs₁ ev)
    (h_tail : NoCollisionFrom interp r S (evs₁ ++ [.run ev]) rest) :
    NoCollisionFrom interp r S evs₁ (.run ev :: rest) := by
  intro δ ev' evs₂ g ss vis heq hExp
  cases δ with
  | nil =>
    simp only [List.nil_append, List.cons.injEq, CliEvent.run.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    rw [List.append_nil] at hExp ⊢
    exact h_here g ss vis hExp
  | cons d δ' =>
    simp only [List.cons_append, List.cons.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    have hassoc : evs₁ ++ (.run ev :: δ') = (evs₁ ++ [.run ev]) ++ δ' := by simp [List.append_assoc]
    rw [hassoc] at hExp ⊢
    exact h_tail δ' ev' evs₂ g ss vis rfl hExp

private def isIrrelevantCliEvent : CliEvent → Bool
  | .env _ => true
  | .run ev =>
    match ev.cmd with
    | .keygen _ _ => true
    | .init _ _ => true
    | .recv _ =>
      match ev.exit with
      | some (0, _) => ev.input.isEmpty
      | _ => true
    | .send _ => false

private theorem nextEventCollides_AutoFalse {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    {evs₁ : List CliEvent} {ev : RunEvent}
    (hirr : isIrrelevantCliEvent (.run ev) = true := by rfl) :
    ¬ NextEventCollides interp r S g ss vis evs₁ ev := by
  dsimp only [isIrrelevantCliEvent] at hirr
  unfold NextEventCollides
  cases hcmd : ev.cmd with
  | keygen _ _ => simp
  | init _ _ => simp
  | send _ => simp [hcmd] at hirr
  | recv _ =>
    rw [hcmd] at hirr
    dsimp only at hirr ⊢
    rintro ⟨⟨out, hexit⟩, hbody⟩
    rw [hexit] at hirr
    cases hin : ev.input with
    | nil => rw [hin] at hbody; exact hbody
    | cons _ _ => rw [hin] at hirr; cases hirr

private theorem not_collision_step_irrelevant {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {evs₁ : List CliEvent} {e : CliEvent} {rest : List CliEvent}
    (hirr : isIrrelevantCliEvent e = true := by rfl)
    (h_tail : NoCollisionFrom interp r S (evs₁ ++ [e]) rest) :
    NoCollisionFrom interp r S evs₁ (e :: rest) := by
  cases e with
  | env _ => exact not_collision_step_env h_tail
  | run _ => exact not_collision_step_run (fun _ _ _ _ => nextEventCollides_AutoFalse hirr) h_tail

/-- Real-primitive collision refutation across all prefixes of `SkippedKeyReplayCli.trace`. -/
theorem not_collisionAfterExplainedPrefix_trace_real {iw : cliCompShape.Interp} {r : ProtocolSetup}
    (hf : CliSetupMatchesRealPinned Witnesses.SkippedKeyReplayCli.setup iw r) :
    ∀ S, RealSpqrMatch S → ¬ CollisionAfterExplainedPrefix iw.1 r S trace := by
  intro S hSpqr
  have hp := fitsPins_of_realPinned hf
  have hc := hf.1.2.1
  have hReal := hf.1.2.2
  rw [trace_eq]
  apply not_collisionAfterExplainedPrefix_of_from
  apply not_collision_step_irrelevant rfl
  apply not_collision_step_run
  · intro g ss vis hex; exact not_nextEventCollides_ev1_real hc hReal hp.hwf hex
  apply not_collision_step_run
  · intro g ss vis hex; exact not_nextEventCollides_ev2_real hc hReal hp.hwf hex
  apply not_collision_step_run
  · intro g ss vis hex; exact not_nextEventCollides_ev3_real hf hSpqr hex
  apply not_collision_step_run
  · intro g ss vis hex; exact not_nextEventCollides_ev4_real hf hSpqr hex
  apply not_collision_step_run
  · intro g ss vis hex; exact not_nextEventCollides_ev5_real hf hSpqr hex
  exact not_collision_nil

/-- **Real-primitive `SpecHalf` disproof** (`cliCompShapeRealSpec`) for `synthetic-skipped-key-replay`. -/
theorem spec_half_real :
    cliCompShapeRealSpec.SpecHalf
      (CliSetupMatchesRealPinned Witnesses.SkippedKeyReplayCli.setup)
      Witnesses.SkippedKeyReplayCli.trace := by
  intro iw r hf
  have hp := fitsPins_of_realPinned hf
  refine ⟨hp.hwf, ?_⟩
  intro S hSpqr hOr
  rcases hOr with ⟨g, ss, vis, hExp⟩ | hCol
  · exact not_explains_trace_real hp.ha hp.hb S g ss vis hExp
  · exact not_collisionAfterExplainedPrefix_trace_real hf S hSpqr hCol

/-- **Non-vacuity** of `CliSetupMatchesRealPinned` on `SkippedKeyReplayCli.setup`. -/
theorem cliSetupMatchesRealPinned_satisfiable_skr :
    ∃ iw r, CliSetupMatchesRealPinned Witnesses.SkippedKeyReplayCli.setup iw r :=
  Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf.cliSetupMatchesRealPinned_satisfiable
    Witnesses.SkippedKeyReplayCli.setup (by decide +kernel)

/-- `CoinsFresh` under `CliSetupMatchesRealPinned` on `SkippedKeyReplayCli`. -/
theorem coinsFresh_realPinned_skippedKeyReplayCli :
    ∀ iw r, CliSetupMatchesRealPinned Witnesses.SkippedKeyReplayCli.setup iw r →
      CoinsFresh r Witnesses.SkippedKeyReplayCli.trace :=
  fun _ _ hf =>
    Symbolic.BugInjection.Proofs.Common.CoinsFresh.coinsFresh_of_compFits
      hf.1.1 (by decide +kernel)

/-- `SignalSessionSecureLegacy` disproof for `synthetic-skipped-key-replay`. -/
theorem not_signalSessionSecureReal_of_implHalf {bytes : List (BitVec 8)}
    (hi : ∀ (elf : ElfImage) (addrs : CryptoVerification.SignalSession.CliElfAddrs),
      ElfImage.parse bytes = .ok elf →
      CryptoVerification.SignalSession.resolveCliElfAddrs bytes elf = .ok addrs →
      (cliCompShapeReal addrs).ImplHalf
        (CliSetupMatchesRealPinned Witnesses.SkippedKeyReplayCli.setup)
        elf Witnesses.SkippedKeyReplayCli.trace) :
    ¬ SignalSessionSecureLegacy bytes :=
  Symbolic.BugInjection.not_signalSessionSecureReal_of_realSpec_witness
    spec_half_real
    hi
    coinsFresh_realPinned_skippedKeyReplayCli

end
end Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.Top
