/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Mutants.Natural.Bug08.Witness
public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
public import BugInjection.Proofs.Spec.Natural08PrekeyVersionLtBound.ImplTraceReal
import BugInjection.Proofs.Spec.Common.CoinsFresh
import BugInjection.Proofs.Spec.Common.RealPrimsMemoInjGt
import BugInjection.Proofs.Spec.Common443.CliCoinSplitClose
import BugInjection.Proofs.Spec.Common443.CompRX0SS38
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.CliBridge
import BugInjection.Proofs.Spec.SyntheticPrekeyStartV3Accept.Defs
import BugInjection.Proofs.Spec.SyntheticPrekeyStartV3Accept.Top

/-!
# Real-Primitive `SpecHalf`, `CoinsFresh`, and `SignalSessionSecureLegacy` Disproof for `natural-08-prekey-version-lt-bound`

Proves `spec_half_real`, `spec_half_spqr_real`, `coinsFresh_real`,
`cliSetupMatchesRealPinned_satisfiable`, and `not_signalSessionSecureReal_of_implHalf` for
`Symbolic.BugInjection.NaturalMutants.Witnesses.N08PrekeyVersionLtBoundCli` (`setup_seed = 23209`,
`rng_seed = 41`, outer `PreKeySignalMessage` version byte downgraded from `0x44` to `0x33`).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.Natural08PrekeyVersionLtBound.Top

open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (CliElfAddrs cliRunElf)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (Explains OpaqueSymbolSemantics ProtocolSetup ProtocolSetupWF)
open DY.Libsignal.Composed.Refinement.Cli
  (CoinsFresh CollisionAfterExplainedPrefix ExternContractsHoldCli RealPrimsMatch)
open Symbolic.BugInjection
  (CliSetupMatches CliSetupMatchesReal cliCompShape cliCompShapeReal cliCompShapeSpqr
   not_signalSessionSecureReal_of_spqr_witness)
open Symbolic.BugInjection.NaturalMutants.Witnesses.N08PrekeyVersionLtBoundCli
  (setup trace)
open Symbolic.BugInjection.Proofs.Common.CoinsFresh
  (coinsFresh_of_compFits coinsFresh_unpinned_prekeyStartV3AcceptCli)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf
  (CliSetupMatchesRealPinned ValidRealCall0Files)
open Symbolic.BugInjection.Proofs.Common.RealPrimsMemoInjGt
  (not_collisionAfterExplainedPrefix_init_send_lt32_real)
open Symbolic.BugInjection.Proofs.Natural08PrekeyVersionLtBound.ImplTraceReal
  (impl_half_real_of_three_calls_validReal n08Inp0 n08Inp1 n08Inp2 n08Out0 n08Out1 n08Out2
   setup_eq_v3 trace_eq_v3)
open Symbolic.BugInjection.Proofs.SyntheticPrekeyStartV3Accept
  (ev0 ev1 ev1_input_len list_eq_three_splits not_explains_trace trace_eq_evs)
open Symbolic.BugInjection.Proofs.SyntheticPrekeyStartV3Accept.Top
  (not_nextEventCollides_ev2)

/-- Non-vacuity of `CliSetupMatchesRealPinned setup`. -/
theorem cliSetupMatchesRealPinned_satisfiable :
    ∃ iw r, CliSetupMatchesRealPinned setup iw r :=
  Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf.cliSetupMatchesRealPinned_satisfiable
    setup (by decide +kernel)

/-- Non-vacuity of `CliSetupMatchesReal setup`. -/
theorem cliSetupMatchesReal_satisfiable :
    ∃ iw r, CliSetupMatchesReal setup iw r :=
  Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf.cliSetupMatchesReal_satisfiable
    setup (by decide +kernel)

/-- `CoinsFresh` holds on `trace` under `CliSetupMatchesRealPinned setup`. -/
theorem coinsFresh_real :
    ∀ iw r, CliSetupMatchesRealPinned setup iw r → CoinsFresh r trace :=
  fun _ _ hf => coinsFresh_of_compFits hf.1.1 (by decide +kernel)

/-- `CoinsFresh` holds on `trace` under unpinned `CliSetupMatches setup`. -/
theorem coinsFresh_unpinned :
    ∀ iw r, CliSetupMatches setup iw r → CoinsFresh r trace := by
  intro iw r hf
  rw [trace_eq_v3]
  rw [setup_eq_v3] at hf
  exact coinsFresh_unpinned_prekeyStartV3AcceptCli iw r hf

attribute [local irreducible] Symbolic.BugInjection.hexBytes in
private theorem ev0_eq_evInit :
    ev0 = Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge.evInit := by
  unfold ev0 Symbolic.BugInjection.Synthetic.Witnesses.PrekeyStartV3AcceptCli.trace
    Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge.evInit
    Symbolic.BugInjection.Proofs.Common443.CliCoinSplitClose.cliCoins0
  dsimp only
  rw [Symbolic.BugInjection.Proofs.Common443.CompRX0SS38.bunBytes_eq_hex,
    Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge.nil_eq_hexBytes]

/-- Real-primitive `SpecHalf` disproof for `natural-08-prekey-version-lt-bound` at
`CliSetupMatchesRealPinned setup`. -/
theorem spec_half_real :
    cliCompShape.SpecHalf (CliSetupMatchesRealPinned setup) trace := by
  intro (iw : cliCompShape.Interp) (r : ProtocolSetup) hfits
  have hwf : ProtocolSetupWF r := hfits.1.1.1
  have hc : ExternContractsHoldCli iw.1 := hfits.1.2.1
  have hReal : RealPrimsMatch iw.1 := hfits.1.2.2
  refine ⟨hwf, fun (S : OpaqueSymbolSemantics) _ hdisj => ?_⟩
  change (∃ g ss vis, Explains iw.1 r S g ss vis trace) ∨
    CollisionAfterExplainedPrefix iw.1 r S trace at hdisj
  rw [trace_eq_v3] at hdisj
  rcases hdisj with ⟨g, ss, vis, hex⟩ | ⟨evs₁, ev, evs₂, g, ss, vis, hevs, hex, hcol⟩
  · exact not_explains_trace hex
  · change Symbolic.BugInjection.Proofs.SyntheticPrekeyStartV3Accept.trace = _ at hevs
    rw [trace_eq_evs] at hevs
    rcases list_eq_three_splits hevs with ⟨rfl, hev, _⟩ | ⟨rfl, hev, _⟩ | ⟨rfl, hev, _⟩
    · injection hev with hev'; subst hev'
      exact hcol
    · injection hev with hev'; subst hev'
      exact not_collisionAfterExplainedPrefix_init_send_lt32_real
        hc hReal hwf ev0_eq_evInit rfl (by rw [ev1_input_len]; decide)
        ⟨[.run ev0], ev1, [], g, ss, vis, rfl, hex, hcol⟩
    · injection hev with hev'; subst hev'
      exact not_nextEventCollides_ev2 hcol

/-- Real-primitive SPQR `SpecHalf` disproof (`cliCompShapeSpqr.SpecHalf`) for
`natural-08-prekey-version-lt-bound`. -/
theorem spec_half_spqr_real :
    cliCompShapeSpqr.SpecHalf (CliSetupMatchesRealPinned setup) trace :=
  fun iw r hfits =>
    ⟨(spec_half_real iw r hfits).1, fun S _ => (spec_half_real iw r hfits).2 S trivial⟩

/-- Top-level `SignalSessionSecureLegacy` disproof bridge for `natural-08-prekey-version-lt-bound`. -/
theorem not_signalSessionSecureReal_of_implHalf {bytes : List (BitVec 8)}
    (hi : ∀ (elf : ElfImage) (addrs : CliElfAddrs),
      ElfImage.parse bytes = .ok elf →
      CryptoVerification.SignalSession.resolveCliElfAddrs bytes elf = .ok addrs →
      (cliCompShapeReal addrs).ImplHalf (CliSetupMatchesRealPinned setup) elf trace) :
    ¬ DY.Libsignal.Composed.Security.SignalSessionSecureLegacy bytes :=
  not_signalSessionSecureReal_of_spqr_witness spec_half_spqr_real hi coinsFresh_real

/-- Direct 3-call run wrapper refuting `SignalSessionSecureLegacy bytes` for
`natural-08-prekey-version-lt-bound`. -/
theorem not_signalSessionSecureReal_of_runs {bytes : List (BitVec 8)}
    (hRuns : ∀ (elf : ElfImage) (addrs : CliElfAddrs),
      ElfImage.parse bytes = .ok elf →
      CryptoVerification.SignalSession.resolveCliElfAddrs bytes elf = .ok addrs →
      ∃ files0 files1 files2,
        ValidRealCall0Files files0 = true ∧
        cliRunElf elf addrs n08Inp0 = some (n08Out0 files0) ∧
        cliRunElf elf addrs (n08Inp1 files0) = some (n08Out1 files1) ∧
        cliRunElf elf addrs n08Inp2 = some (n08Out2 files2)) :
    ¬ DY.Libsignal.Composed.Security.SignalSessionSecureLegacy bytes :=
  not_signalSessionSecureReal_of_implHalf fun elf addrs hp hr => by
    obtain ⟨files0, files1, files2, hv0, hr0, hr1, hr2⟩ := hRuns elf addrs hp hr
    exact impl_half_real_of_three_calls_validReal elf addrs files0 files1 files2 hv0 hr0 hr1 hr2

end Symbolic.BugInjection.Proofs.Natural08PrekeyVersionLtBound.Top
