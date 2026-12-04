/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Mutants.Natural.Bug31.Witness
public import BugInjection.Proofs.Spec.Common.CoinsFresh
public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
public import BugInjection.Proofs.Spec.Natural31PqxdhOtpkIdentityKeyDh.ImplTraceReal
public import BugInjection.Proofs.Spec.Natural31PqxdhOtpkIdentityKeyDh.NoFullExplainsReal
public import BugInjection.Proofs.Spec.Natural31PqxdhOtpkIdentityKeyDh.PtNoCollisionReal

/-!
# Real-Primitive Top-Level Spec-Half Disproof for `natural-31-pqxdh-otpk-identity-key-dh`

Proves `cliSetupMatchesRealPinned_satisfiable`, `coinsFresh_real`, `spec_half_real`,
`not_signalSessionSecureReal_of_implHalf`, and `not_signalSessionSecureReal_of_runs` for
`N31PqxdhOtpkIdentityKeyDhCli`.
-/

public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.Natural31PqxdhOtpkIdentityKeyDh.Top

open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (CliElfAddrs cliRunElf)
open DY.Libsignal.HwEvents (CliEvent)
open DY.Libsignal.Composed.Refinement (ProtocolSetup ProtocolSetupWF)
open DY.Libsignal.Composed.Refinement.Cli (CoinsFresh NextEventCollides)
open Symbolic.BugInjection
  (cliCompShapeReal cliCompShapeSpqr not_signalSessionSecureReal_of_spqr_witness)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.Natural31PqxdhOtpkIdentityKeyDh.ImplTraceReal
  (FileList ValidN31RealCall0Files impl_half_real_of_two_calls_validReal n31Ev0 n31Ev1 n31Inp0
   n31Inp1 n31Out0 n31Out1 n31Setup n31Trace n31Trace_eq)
open Symbolic.BugInjection.Proofs.Natural31PqxdhOtpkIdentityKeyDh.NoFullExplainsReal
  (not_explains_n31_real)
open Symbolic.BugInjection.Proofs.Natural31PqxdhOtpkIdentityKeyDh.PtNoCollisionReal
  (not_nextEventCollides_send_n31_real)

theorem cliSetupMatchesRealPinned_satisfiable :
    ∃ iw r, CliSetupMatchesRealPinned n31Setup iw r :=
  Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf.cliSetupMatchesRealPinned_satisfiable
    n31Setup (by decide +kernel)

theorem coinsFresh_real :
    ∀ iw r, CliSetupMatchesRealPinned n31Setup iw r → CoinsFresh r n31Trace :=
  fun _ _ hf =>
    Symbolic.BugInjection.Proofs.Common.CoinsFresh.coinsFresh_of_compFits_withOpk
      hf.1.1 (by decide +kernel)

/-- Real-primitive specification half (`cliCompShapeSpqr.SpecHalf`) for
`N31PqxdhOtpkIdentityKeyDhCli`. -/
theorem spec_half_real :
    cliCompShapeSpqr.SpecHalf (CliSetupMatchesRealPinned n31Setup) n31Trace := by
  intro ⟨interp, W⟩ r hfit
  have hwf : ProtocolSetupWF r := hfit.1.1.1
  refine ⟨hwf, fun S hSpqr hor => ?_⟩
  rcases hor with ⟨g, ss, vis, hex⟩ | ⟨evs₁, ev, evs₂, g, ss, vis, hsplit, hex, hcol⟩
  · exact not_explains_n31_real hfit hSpqr hex
  · cases hcmd : ev.cmd with
    | init _ _ | keygen _ _ =>
      unfold NextEventCollides at hcol
      rw [hcmd] at hcol
      exact hcol
    | send peer =>
      exact not_nextEventCollides_send_n31_real (interp, W) r S g ss vis evs₁ ev evs₂
        hfit hsplit hex ⟨peer, hcmd⟩ hcol
    | recv peer =>
      have hmem : CliEvent.run ev ∈ [.run n31Ev0, .run n31Ev1] := by
        rw [← n31Trace_eq, hsplit]
        exact List.mem_append_right _ List.mem_cons_self
      simp only [List.mem_cons, List.not_mem_nil, or_false, CliEvent.run.injEq] at hmem
      rcases hmem with rfl | rfl <;> nomatch hcmd

/-- Refutes `SignalSessionSecureLegacy` from a direct-ELF real-primitive `ImplHalf` on `n31Trace`. -/
theorem not_signalSessionSecureReal_of_implHalf {bytes : List (BitVec 8)}
    (hi : ∀ (elf : ElfImage) (addrs : CliElfAddrs),
      ElfImage.parse bytes = .ok elf →
      CryptoVerification.SignalSession.resolveCliElfAddrs bytes elf = .ok addrs →
      (cliCompShapeReal addrs).ImplHalf (CliSetupMatchesRealPinned n31Setup) elf n31Trace) :
    ¬ DY.Libsignal.Composed.Security.SignalSessionSecureLegacy bytes :=
  not_signalSessionSecureReal_of_spqr_witness spec_half_real hi coinsFresh_real

/-- Refutes `SignalSessionSecureLegacy` from two concrete `cliRunElf` call outcomes on `bytes`. -/
theorem not_signalSessionSecureReal_of_runs {bytes : List (BitVec 8)}
    (hRuns : ∀ (elf : ElfImage) (addrs : CliElfAddrs),
      ElfImage.parse bytes = .ok elf →
      CryptoVerification.SignalSession.resolveCliElfAddrs bytes elf = .ok addrs →
      ∃ (files0 files1 : FileList),
        ValidN31RealCall0Files files0 = true ∧
        cliRunElf elf addrs n31Inp0 = some (n31Out0 files0) ∧
        cliRunElf elf addrs (n31Inp1 files0) = some (n31Out1 files1)) :
    ¬ DY.Libsignal.Composed.Security.SignalSessionSecureLegacy bytes :=
  not_signalSessionSecureReal_of_implHalf fun elf addrs hp hr => by
    obtain ⟨files0, files1, hv0, hr0, hr1⟩ := hRuns elf addrs hp hr
    exact impl_half_real_of_two_calls_validReal elf addrs files0 files1 hv0 hr0 hr1

end Symbolic.BugInjection.Proofs.Natural31PqxdhOtpkIdentityKeyDh.Top
