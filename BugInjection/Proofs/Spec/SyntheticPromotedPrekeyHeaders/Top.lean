/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Proofs.Spec.Common.CoinsFresh
public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
public import BugInjection.Mutants.Synthetic.Bug06.Witness
public import BugInjection.Proofs.Spec.SyntheticPromotedPrekeyHeaders.PphSendNoCollision
public import BugInjection.Proofs.Spec.SyntheticPromotedPrekeyHeaders.PphRealClean

/-!
# Machine-Checked Real-Primitive Spec-Half Disproof for `synthetic-promoted-prekey-headers-cli`

Proves `coinsFresh_promotedPrekeyHeadersCli_real`, `cliSetupMatchesRealPinned_satisfiable_pph`,
`spec_half_real`, `not_signalSessionSecureForReal_of_implHalf`, and
`not_signalSessionSecureReal_of_implHalf` under real SHA-256, X25519, AES-256-CBC, Kyber-1024,
and real SPQR V1 semantics (`RealSpqrMatch`).
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticPromotedPrekeyHeaders.Top

open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup ProtocolSetupWF OpaqueSymbolSemantics Explains)
open DY.Libsignal.Composed.Refinement.Cli
  (CoinsFresh RealSpqrMatch NextEventCollides CollisionAfterExplainedPrefix elfRel)
open Symbolic.BugInjection
  (cliCompShapeRealSpec cliCompShapeReal
   not_signalSessionSecureForReal_of_realSpec_witness
   not_signalSessionSecureReal_of_realSpec_witness)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf
  (CliSetupMatchesRealPinned cliSetupMatchesRealPinned_satisfiable)
open Symbolic.BugInjection.Synthetic.Witnesses
open Symbolic.BugInjection.Proofs.SyntheticPromotedPrekeyHeaders
  (pphTrace_eq not_explains_promoEvents_real
   not_nextEventCollides_ev0_real not_nextEventCollides_ev1_real
   not_nextEventCollides_ev2_real not_nextEventCollides_ev3_real
   not_nextEventCollides_ev4Pph_real)

theorem coinsFresh_promotedPrekeyHeadersCli_real :
    ∀ iw r, CliSetupMatchesRealPinned PromotedPrekeyHeadersCli.setup iw r →
      CoinsFresh r PromotedPrekeyHeadersCli.trace :=
  fun _ _ hf =>
    Symbolic.BugInjection.Proofs.Common.CoinsFresh.coinsFresh_of_compFits hf.1.1 (by decide +kernel)

theorem cliSetupMatchesRealPinned_satisfiable_pph :
    ∃ iw r, CliSetupMatchesRealPinned PromotedPrekeyHeadersCli.setup iw r :=
  cliSetupMatchesRealPinned_satisfiable PromotedPrekeyHeadersCli.setup (by decide +kernel)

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

/-- Machine-checked real-primitive spec half for `PromotedPrekeyHeadersCli` under
`CliSetupMatchesRealPinned` and `RealSpqrMatch`. -/
theorem spec_half_real :
    cliCompShapeRealSpec.SpecHalf
      (CliSetupMatchesRealPinned PromotedPrekeyHeadersCli.setup)
      PromotedPrekeyHeadersCli.trace := by
  intro (iw : cliCompShapeRealSpec.Interp) (r : ProtocolSetup) hfits
  have hwf : ProtocolSetupWF r := hfits.1.1.1
  refine ⟨hwf, fun (S : OpaqueSymbolSemantics) (hSpqr : RealSpqrMatch S) hdisj => ?_⟩
  change (∃ g ss vis, Explains iw.1 r S g ss vis PromotedPrekeyHeadersCli.trace) ∨
    CollisionAfterExplainedPrefix iw.1 r S PromotedPrekeyHeadersCli.trace at hdisj
  rcases hdisj with ⟨g, ss, vis, hex⟩ | hcol
  · exact not_explains_promoEvents_real (W := iw.2) hfits hex
  · rw [pphTrace_eq] at hcol
    refine not_collisionAfterExplainedPrefix_of_from ?_ hcol
    apply not_collision_step_run (fun _ _ _ _ => not_nextEventCollides_ev0_real)
    dsimp only [List.nil_append]
    apply not_collision_step_run
      (fun _ _ _ hex => not_nextEventCollides_ev1_real hfits.1.2.1 hfits.1.2.2 hwf hex)
    dsimp only [List.cons_append, List.nil_append]
    apply not_collision_step_run
      (fun _ _ _ hex => not_nextEventCollides_ev2_real hfits.1.2.1 hfits.1.2.2 hwf hex)
    dsimp only [List.cons_append, List.nil_append]
    apply not_collision_step_run
      (fun _ _ _ hex => not_nextEventCollides_ev3_real (W := iw.2) hfits hSpqr hex)
    dsimp only [List.cons_append, List.nil_append]
    apply not_collision_step_run
      (fun _ _ _ hex => not_nextEventCollides_ev4Pph_real (W := iw.2) hfits hex)
    exact not_collision_nil

/-- Disproof of `SignalSessionSecureForLegacy` from a real-primitive
implementation half on `bytes`. -/
theorem not_signalSessionSecureForReal_of_implHalf {bytes : List (BitVec 8)}
    (hi : ∀ (elf : Arm64.Process.ElfImage) (addrs : CryptoVerification.SignalSession.CliElfAddrs),
      Arm64.Process.ElfImage.parse bytes = .ok elf →
      CryptoVerification.SignalSession.resolveCliElfAddrs bytes elf = .ok addrs →
      (cliCompShapeReal addrs).ImplHalf
        (CliSetupMatchesRealPinned PromotedPrekeyHeadersCli.setup)
        elf PromotedPrekeyHeadersCli.trace) :
    ∀ (elf : Arm64.Process.ElfImage) (addrs : CryptoVerification.SignalSession.CliElfAddrs),
      Arm64.Process.ElfImage.parse bytes = .ok elf →
      CryptoVerification.SignalSession.resolveCliElfAddrs bytes elf = .ok addrs →
      ¬ DY.Libsignal.Composed.Security.SignalSessionSecureForLegacy (elfRel elf) :=
  not_signalSessionSecureForReal_of_realSpec_witness spec_half_real hi
    coinsFresh_promotedPrekeyHeadersCli_real

/-- Disproof of `SignalSessionSecureLegacy` from a real-primitive
implementation half on `bytes`. -/
theorem not_signalSessionSecureReal_of_implHalf {bytes : List (BitVec 8)}
    (hi : ∀ (elf : Arm64.Process.ElfImage) (addrs : CryptoVerification.SignalSession.CliElfAddrs),
      Arm64.Process.ElfImage.parse bytes = .ok elf →
      CryptoVerification.SignalSession.resolveCliElfAddrs bytes elf = .ok addrs →
      (cliCompShapeReal addrs).ImplHalf
        (CliSetupMatchesRealPinned PromotedPrekeyHeadersCli.setup)
        elf PromotedPrekeyHeadersCli.trace) :
    ¬ DY.Libsignal.Composed.Security.SignalSessionSecureLegacy bytes :=
  not_signalSessionSecureReal_of_realSpec_witness spec_half_real hi
    coinsFresh_promotedPrekeyHeadersCli_real

end Symbolic.BugInjection.Proofs.SyntheticPromotedPrekeyHeaders.Top
