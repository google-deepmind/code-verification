/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticZeroBaseKeyPqxdh.RealDisproof

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Top

open DY.Libsignal.Composed.Refinement.Cli (CoinsFresh)
open Symbolic.BugInjection (cliCompShapeReal cliCompShapeRealSpec)
open Symbolic.BugInjection.Synthetic

theorem spec_half_real :
    cliCompShapeRealSpec.SpecHalf
      (Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf.CliSetupMatchesRealPinned
        Witnesses.ZeroBaseKeyPqxdhCli.setup)
      Witnesses.ZeroBaseKeyPqxdhCli.trace :=
  Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.RealDisproof.spec_half_real

theorem coinsFresh_zeroBaseKeyPqxdhCli_real :
    ∀ iw r,
      Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf.CliSetupMatchesRealPinned
        Witnesses.ZeroBaseKeyPqxdhCli.setup iw r →
      CoinsFresh r Witnesses.ZeroBaseKeyPqxdhCli.trace :=
  Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.RealDisproof.coinsFresh_zeroBaseKeyPqxdhCli_real

theorem cliSetupMatchesRealPinned_satisfiable :
    ∃ iw r,
      Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf.CliSetupMatchesRealPinned
        Witnesses.ZeroBaseKeyPqxdhCli.setup iw r :=
  Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.RealDisproof.cliSetupMatchesRealPinned_satisfiable

theorem not_signalSessionSecureForReal_of_implHalf {bytes : List (BitVec 8)}
    (hi : ∀ (elf : Arm64.Process.ElfImage) (addrs : CryptoVerification.SignalSession.CliElfAddrs),
      Arm64.Process.ElfImage.parse bytes = .ok elf →
      CryptoVerification.SignalSession.resolveCliElfAddrs bytes elf = .ok addrs →
      (cliCompShapeReal addrs).ImplHalf
        (Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf.CliSetupMatchesRealPinned
          Witnesses.ZeroBaseKeyPqxdhCli.setup) elf
        Witnesses.ZeroBaseKeyPqxdhCli.trace) :
    ∀ (elf : Arm64.Process.ElfImage) (addrs : CryptoVerification.SignalSession.CliElfAddrs),
      Arm64.Process.ElfImage.parse bytes = .ok elf →
      CryptoVerification.SignalSession.resolveCliElfAddrs bytes elf = .ok addrs →
      ¬ DY.Libsignal.Composed.Security.SignalSessionSecureForLegacy
          (DY.Libsignal.Composed.Refinement.Cli.elfRel elf) :=
  Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.RealDisproof.not_signalSessionSecureForReal_of_implHalf hi

theorem not_signalSessionSecureReal_of_implHalf {bytes : List (BitVec 8)}
    (hi : ∀ (elf : Arm64.Process.ElfImage) (addrs : CryptoVerification.SignalSession.CliElfAddrs),
      Arm64.Process.ElfImage.parse bytes = .ok elf →
      CryptoVerification.SignalSession.resolveCliElfAddrs bytes elf = .ok addrs →
      (cliCompShapeReal addrs).ImplHalf
        (Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf.CliSetupMatchesRealPinned
          Witnesses.ZeroBaseKeyPqxdhCli.setup) elf
        Witnesses.ZeroBaseKeyPqxdhCli.trace) :
    ¬ DY.Libsignal.Composed.Security.SignalSessionSecureLegacy bytes :=
  Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.RealDisproof.not_signalSessionSecureReal_of_implHalf hi

end Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Top
