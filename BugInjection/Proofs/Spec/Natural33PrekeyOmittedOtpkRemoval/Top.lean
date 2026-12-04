/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common.CoinsFresh
public import BugInjection.Proofs.Spec.Natural33PrekeyOmittedOtpkRemoval.RealSetup
public import BugInjection.Proofs.Spec.Natural33PrekeyOmittedOtpkRemoval.PtNoCollision
public import BugInjection.Proofs.Spec.Natural33PrekeyOmittedOtpkRemoval.NoFullExplains
public import BugInjection.Proofs.Spec.Natural33PrekeyOmittedOtpkRemoval.RecvNoCollision

/-!
# Top-Level Real-Primitive + Real-SPQR Spec-Half Disproof for `natural-33-prekey-omitted-otpk-removal`

Exports `CliSetupMatchesRealPinned` / `n33CompFitsRealPinned`, `cliSetupMatchesRealPinned_satisfiable`,
`coinsFresh_real`, `not_kyberMismatchOn_2_real`, `not_kyberMismatchOn_5_real`, `spec_half_real`,
and `not_signalSessionSecureReal_of_implHalf` for `N33PrekeyOmittedOtpkRemovalCli`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.Natural33PrekeyOmittedOtpkRemoval.Top

open DY.Libsignal.Composed.Refinement
  (ProtocolSetup OpaqueSymbolSemantics)
open DY.Libsignal.Composed.Refinement.Cli
  (CoinsFresh NextEventCollides realCliHooks)
open Symbolic.BugInjection
  (cliCompShape cliCompShapeReal cliCompShapeRealSpec
   not_signalSessionSecureReal_of_realSpec_witness)
open Symbolic.BugInjection.Proofs.Natural33PrekeyOmittedOtpkRemoval.RealSetup
  (CliSetupMatchesRealPinned n33CompFitsRealPinned)
open Symbolic.BugInjection.Proofs.Natural33PrekeyOmittedOtpkRemoval.RecvNoCollision.RealTableBridge
  (KyberMismatchOn)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.WitnessParse (p2 p5)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanTrace (cleanPreKeyRep)
open Symbolic.BugInjection.Proofs.Natural33PrekeyOmittedOtpkRemoval.RecvNoCollision.CleanGhost
  (gClean not_kyberMismatchOn_2 not_kyberMismatchOn_5)
open Symbolic.BugInjection.Proofs.Natural33PrekeyOmittedOtpkRemoval.PtNoCollision
  (not_nextEventCollides_send_real)
open Symbolic.BugInjection.Proofs.Natural33PrekeyOmittedOtpkRemoval.NoFullExplains
  (not_explains_full_real)
open Symbolic.BugInjection.Proofs.Natural33PrekeyOmittedOtpkRemoval.RecvNoCollision
  (not_nextEventCollides_recv_real_c2)

/-- Satisfiability of `n33CompFitsRealPinned`
(`CliSetupMatchesRealPinned N33PrekeyOmittedOtpkRemovalCli.setup`). -/
theorem cliSetupMatchesRealPinned_satisfiable :
    ∃ iw r, n33CompFitsRealPinned iw r := by
  obtain ⟨interp, _, _, hfit⟩ :=
    Symbolic.BugInjection.Proofs.Natural33PrekeyOmittedOtpkRemoval.RealSetup.n33CompFitsRealPinned_satisfiable
  exact ⟨(interp, realCliHooks), _, hfit⟩

/-- `CoinsFresh` for `N33PrekeyOmittedOtpkRemovalCli.trace` under `n33CompFitsRealPinned`
(`withOpk = true`). -/
theorem coinsFresh_real :
    ∀ iw r, n33CompFitsRealPinned iw r →
      CoinsFresh r
        Symbolic.BugInjection.NaturalMutants.Witnesses.N33PrekeyOmittedOtpkRemovalCli.trace :=
  fun _ _ hf =>
    Symbolic.BugInjection.Proofs.Common.CoinsFresh.coinsFresh_of_compFits_withOpk
      hf.1.1 (by decide +kernel)

/-- Unconditional refutation of scoped `KyberMismatchOn` at Call 2 (`ev 2`, `p2`). -/
theorem not_kyberMismatchOn_2_real {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} (cls : Nat → Nat)
    (hfit : n33CompFitsRealPinned iw r) :
    ¬ KyberMismatchOn iw.1 r S (gClean r cls) p2 (cleanPreKeyRep cls 2) :=
  not_kyberMismatchOn_2 p2 hfit

/-- Unconditional refutation of scoped `KyberMismatchOn` at Call 5 (`ev 5`, `p5`). -/
theorem not_kyberMismatchOn_5_real {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} (cls : Nat → Nat)
    (hfit : n33CompFitsRealPinned iw r) :
    ¬ KyberMismatchOn iw.1 r S (gClean r cls) p5 (cleanPreKeyRep cls 5) :=
  not_kyberMismatchOn_5 p5 hfit

/-- Unconditional real-primitive + real-SPQR specification-half disproof for
`N33PrekeyOmittedOtpkRemovalCli.trace`. -/
theorem spec_half_real :
    cliCompShapeRealSpec.SpecHalf n33CompFitsRealPinned
      Symbolic.BugInjection.NaturalMutants.Witnesses.N33PrekeyOmittedOtpkRemovalCli.trace := by
  intro iw r hfit
  refine ⟨hfit.1.1.1, ?_⟩
  intro S hSpqr hor
  rcases hor with ⟨g, ss, vis, hex⟩ | ⟨evs₁, ev, evs₂, g, ss, vis, hsplit, hex, hcol⟩
  · exact not_explains_full_real hfit.1 g ss vis hex
  · cases hcmd : ev.cmd with
    | init _ _ | keygen _ _ =>
      unfold NextEventCollides at hcol
      rw [hcmd] at hcol
      exact hcol
    | send peer =>
      exact not_nextEventCollides_send_real iw r S g ss vis evs₁ ev evs₂
        hfit hsplit hex ⟨peer, hcmd⟩ hcol
    | recv peer =>
      exact not_nextEventCollides_recv_real_c2 iw r S g ss vis evs₁ ev evs₂
        hfit hSpqr hsplit hex ⟨peer, hcmd⟩ hcol

/-- Refutes `SignalSessionSecureLegacy` on `bytes` from a real-primitive direct-ELF `ImplHalf` for
`N33PrekeyOmittedOtpkRemovalCli.trace`. -/
theorem not_signalSessionSecureReal_of_implHalf {bytes : List (BitVec 8)}
    (hi : ∀ (elf : Arm64.Process.ElfImage) (addrs : CryptoVerification.SignalSession.CliElfAddrs),
      Arm64.Process.ElfImage.parse bytes = .ok elf →
      CryptoVerification.SignalSession.resolveCliElfAddrs bytes elf = .ok addrs →
      (cliCompShapeReal addrs).ImplHalf n33CompFitsRealPinned elf
        Symbolic.BugInjection.NaturalMutants.Witnesses.N33PrekeyOmittedOtpkRemovalCli.trace) :
    ¬ DY.Libsignal.Composed.Security.SignalSessionSecureLegacy bytes :=
  not_signalSessionSecureReal_of_realSpec_witness spec_half_real hi coinsFresh_real

end Symbolic.BugInjection.Proofs.Natural33PrekeyOmittedOtpkRemoval.Top
