/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.KeygenShape
public import BugInjection.Proofs.Binary.MutantParse
public import BugInjection.Proofs.Binary.VerifyMacSkip.Nodes
public import BugInjection.Proofs.Binary.VerifyMacSkip.NodesPlaced

/-!
# Directory-Opaque `keygen` Disproof Carrier for `synthetic-verify-mac-skip`

Proves `¬ SignalSessionSecure mutantCliElfBytes` (and `disproof_secureKeygenFor`) for the
`synthetic-verify-mac-skip` mutant from the `vmsEventsKg` carrier trace (using
`Witnesses.VerifyMacSkipCli.keygenSetup`), combining `MutantParse.mutantCliElf_eq_of_parse`, the
lifted directory-opaque symbolic specification half (`VerifyMacSkip.Nodes.spec_half_keygen`), the
direct-ELF implementation half (`VerifyMacSkip.NodesPlaced.impl_half_elf`), and `CoinsFreshKeygen`.
-/

public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.VerifyMacSkipCli

open CryptoVerification.BugInjection (mutantCliElfBytes mutantCliElfImage)
open CryptoVerification.SignalSession (filesOf)
open DY.Libsignal.Composed.Refinement.Keygen (CoinsFreshKeygen elfRelKg)
open DY.Libsignal.Composed.Security (SignalSessionSecure SignalSessionSecureFor)
open Symbolic.BugInjection
  (KeygenFitsPinned not_signalSessionSecureKeygenFor_of_witness
   not_signalSessionSecureKeygen_of_witness)
open Symbolic.BugInjection.Synthetic.Witnesses.VerifyMacSkipCli (keygenSetup)
open Symbolic.BugInjection.Disproofs.Impl.VerifyMacSkip.Files (vmsKgFilesA vmsKgFilesB)
open Symbolic.BugInjection.Disproofs.Impl.VerifyMacSkip.ImplPlaced (vmsEventsKg)

private theorem coinsFresh_verifyMacSkipCli_keygen :
    ∀ interp r,
      KeygenFitsPinned keygenSetup (filesOf vmsKgFilesA) (filesOf vmsKgFilesB) mutantCliElfImage
        interp r →
      CoinsFreshKeygen r.ks vmsEventsKg := by
  intro _ r hfit
  rw [hfit.2.1]
  decide +kernel

/-- Refutes `SignalSessionSecureFor` on the `synthetic-verify-mac-skip` mutant ELF image. -/
theorem disproof_secureKeygenFor :
    ¬ SignalSessionSecureFor (elfRelKg mutantCliElfImage) :=
  not_signalSessionSecureKeygenFor_of_witness
    (VerifyMacSkip.Nodes.spec_half_keygen mutantCliElfImage)
    VerifyMacSkip.NodesPlaced.impl_half_elf
    coinsFresh_verifyMacSkipCli_keygen

/-- Refutes `SignalSessionSecure` on the `synthetic-verify-mac-skip` mutant ELF bytes. -/
theorem disproof : ¬ SignalSessionSecure mutantCliElfBytes :=
  not_signalSessionSecureKeygen_of_witness fun elf hparse => by
    have helf : elf = mutantCliElfImage := MutantParse.mutantCliElf_eq_of_parse hparse
    subst helf
    exact ⟨KeygenFitsPinned keygenSetup (filesOf vmsKgFilesA) (filesOf vmsKgFilesB) mutantCliElfImage,
      VerifyMacSkip.Nodes.spec_half_keygen mutantCliElfImage,
      VerifyMacSkip.NodesPlaced.impl_half_elf,
      coinsFresh_verifyMacSkipCli_keygen⟩

end Symbolic.BugInjection.Disproofs.Impl.VerifyMacSkipCli
