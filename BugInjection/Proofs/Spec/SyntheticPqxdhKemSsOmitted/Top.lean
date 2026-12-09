/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticPqxdhKemSsOmitted.RealDisproof

/-!
# Top-Level Spec-Half Disproof for `synthetic-pqxdh-kem-ss-omitted`

Exports `spec_half_real` and `not_signalSessionSecureReal_of_implHalf` for
`PqxdhKemSsOmittedCli`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticPqxdhKemSsOmitted.Top

open Symbolic.BugInjection
  (cliCompShapeReal cliCompShapeSpqr not_signalSessionSecureReal_of_spqr_witness)
open Symbolic.BugInjection.Proofs.SyntheticPqxdhKemSsOmitted.RealDisproof
  (CliSetupMatchesRealPinned)

theorem spec_half_real :
    cliCompShapeSpqr.SpecHalf
      (CliSetupMatchesRealPinned Symbolic.BugInjection.Synthetic.Witnesses.PqxdhKemSsOmittedCli.setup)
      Symbolic.BugInjection.Synthetic.Witnesses.PqxdhKemSsOmittedCli.trace :=
  Symbolic.BugInjection.Proofs.SyntheticPqxdhKemSsOmitted.RealDisproof.spec_half_real

theorem not_signalSessionSecureReal_of_implHalf {bytes : List (BitVec 8)}
    (hi : ∀ (elf : Arm64.Process.ElfImage) (addrs : CryptoVerification.SignalSession.CliElfAddrs),
      Arm64.Process.ElfImage.parse bytes = .ok elf →
      CryptoVerification.SignalSession.resolveCliElfAddrs bytes elf = .ok addrs →
      (cliCompShapeReal addrs).ImplHalf
        (CliSetupMatchesRealPinned Symbolic.BugInjection.Synthetic.Witnesses.PqxdhKemSsOmittedCli.setup)
        elf Symbolic.BugInjection.Synthetic.Witnesses.PqxdhKemSsOmittedCli.trace) :
    ¬ DY.Libsignal.Composed.Security.SignalSessionSecureLegacy bytes :=
  not_signalSessionSecureReal_of_spqr_witness spec_half_real hi
    Symbolic.BugInjection.Proofs.SyntheticPqxdhKemSsOmitted.RealDisproof.coinsFresh_real_pqxdhKemSsOmittedCli

end Symbolic.BugInjection.Proofs.SyntheticPqxdhKemSsOmitted.Top
