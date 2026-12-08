/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Mutants.Natural.Bug33.Witness
public import BugInjection.Proofs.Spec.SyntheticKeepOpk.Top

/-!
# Top-Level Real-Primitive + Real-SPQR Spec-Half Disproof for `natural-33-prekey-omitted-otpk-removal`

Transports `CliSetupMatchesRealPinned` / `n33CompFitsRealPinned`,
`cliSetupMatchesRealPinned_satisfiable`, `coinsFresh_real`, `not_kyberMismatchOn_2_real`,
`not_kyberMismatchOn_5_real`, `spec_half_real`, and `not_signalSessionSecureReal_of_implHalf`
directly from `Symbolic.BugInjection.Proofs.SyntheticKeepOpk.Top`, whose `setup` and `trace` are
byte-for-byte identical.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.Natural33PrekeyOmittedOtpkRemoval.Top

open scoped LibsignalBinary.Proofs.Common.RflKernel
open DY.Libsignal.Composed.Refinement (ProtocolSetup OpaqueSymbolSemantics)
open DY.Libsignal.Composed.Refinement.Cli (CoinsFresh)
open Symbolic.BugInjection
  (PQXDHSpqrSetup cliCompShape cliCompShapeReal cliCompShapeRealSpec
   not_signalSessionSecureReal_of_realSpec_witness)
open Symbolic.BugInjection.NaturalMutants.Witnesses.N33PrekeyOmittedOtpkRemovalCli (setup trace)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.RealTableBridge
  (KyberMismatchOn)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.WitnessParse (p2 p5)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanTrace (cleanPreKeyRep)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanGhost (gClean)

abbrev CliSetupMatchesRealPinned (w : PQXDHSpqrSetup) :
    cliCompShape.Interp → ProtocolSetup → Prop :=
  Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RealSetup.CliSetupMatchesRealPinned w

abbrev n33CompFitsRealPinned : cliCompShape.Interp → ProtocolSetup → Prop :=
  CliSetupMatchesRealPinned setup

private theorem n33_setup_eq :
    setup = Symbolic.BugInjection.Synthetic.Witnesses.KeepOpkCli.setup := by
  rfl_kernel

private theorem n33_trace_eq :
    trace = Symbolic.BugInjection.Synthetic.Witnesses.KeepOpkCli.trace := by
  rfl_kernel

/-- Satisfiability of `n33CompFitsRealPinned`
(`CliSetupMatchesRealPinned N33PrekeyOmittedOtpkRemovalCli.setup`). -/
theorem cliSetupMatchesRealPinned_satisfiable :
    ∃ iw r, n33CompFitsRealPinned iw r := by
  unfold n33CompFitsRealPinned
  rw [n33_setup_eq]
  exact Symbolic.BugInjection.Proofs.SyntheticKeepOpk.Top.cliSetupMatchesRealPinned_satisfiable

/-- `CoinsFresh` for `N33PrekeyOmittedOtpkRemovalCli.trace` under `n33CompFitsRealPinned`
(`withOpk = true`). -/
theorem coinsFresh_real :
    ∀ iw r, n33CompFitsRealPinned iw r → CoinsFresh r trace := by
  unfold n33CompFitsRealPinned
  rw [n33_setup_eq, n33_trace_eq]
  exact Symbolic.BugInjection.Proofs.SyntheticKeepOpk.Top.coinsFresh_keepOpkCli_real

/-- Unconditional refutation of scoped `KyberMismatchOn` at Call 2 (`ev 2`, `p2`). -/
theorem not_kyberMismatchOn_2_real {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} (cls : Nat → Nat)
    (hfit : n33CompFitsRealPinned iw r) :
    ¬ KyberMismatchOn iw.1 r S (gClean r cls) p2 (cleanPreKeyRep cls 2) := by
  unfold n33CompFitsRealPinned at hfit
  rw [n33_setup_eq] at hfit
  exact Symbolic.BugInjection.Proofs.SyntheticKeepOpk.Top.not_kyberMismatchOn_2_real cls hfit

/-- Unconditional refutation of scoped `KyberMismatchOn` at Call 5 (`ev 5`, `p5`). -/
theorem not_kyberMismatchOn_5_real {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} (cls : Nat → Nat)
    (hfit : n33CompFitsRealPinned iw r) :
    ¬ KyberMismatchOn iw.1 r S (gClean r cls) p5 (cleanPreKeyRep cls 5) := by
  unfold n33CompFitsRealPinned at hfit
  rw [n33_setup_eq] at hfit
  exact Symbolic.BugInjection.Proofs.SyntheticKeepOpk.Top.not_kyberMismatchOn_5_real cls hfit

/-- Unconditional real-primitive + real-SPQR specification-half disproof for
`N33PrekeyOmittedOtpkRemovalCli.trace`. -/
theorem spec_half_real :
    cliCompShapeRealSpec.SpecHalf n33CompFitsRealPinned trace := by
  unfold n33CompFitsRealPinned
  rw [n33_setup_eq, n33_trace_eq]
  exact Symbolic.BugInjection.Proofs.SyntheticKeepOpk.Top.spec_half_real_c2

/-- Refutes `SignalSessionSecureLegacy` on `bytes` from a real-primitive direct-ELF `ImplHalf` for
`N33PrekeyOmittedOtpkRemovalCli.trace`. -/
theorem not_signalSessionSecureReal_of_implHalf {bytes : List (BitVec 8)}
    (hi : ∀ (elf : Arm64.Process.ElfImage) (addrs : CryptoVerification.SignalSession.CliElfAddrs),
      Arm64.Process.ElfImage.parse bytes = .ok elf →
      CryptoVerification.SignalSession.resolveCliElfAddrs bytes elf = .ok addrs →
      (cliCompShapeReal addrs).ImplHalf n33CompFitsRealPinned elf trace) :
    ¬ DY.Libsignal.Composed.Security.SignalSessionSecureLegacy bytes :=
  not_signalSessionSecureReal_of_realSpec_witness spec_half_real hi coinsFresh_real

end Symbolic.BugInjection.Proofs.Natural33PrekeyOmittedOtpkRemoval.Top
