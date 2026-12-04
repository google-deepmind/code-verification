/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.KeygenShape
public import BugInjection.Proofs.Binary.MutantParse
public import BugInjection.Proofs.Binary.N05KemCiphertextPrefixSlice.Nodes
public import BugInjection.Proofs.Binary.N05KemCiphertextPrefixSlice.NodesPlaced

/-!
# Directory-Opaque `keygen` Disproof Carrier for `natural-05-kem-ciphertext-prefix-slice`

Proves `¬ SignalSessionSecure mutantCliElfBytes` (and `disproof_secureFor`) for the
`natural-05-kem-ciphertext-prefix-slice` mutant from the
`natural-05-kem-ciphertext-prefix-slice-cli` witness (`keygenSetup` and `traceKg`), combining
`mutantCliElf_eq_of_parse`, the specification half
(`N05KemCiphertextPrefixSlice.Nodes.spec_half_keygen`), the direct-ELF implementation half
(`N05KemCiphertextPrefixSlice.NodesPlaced.impl_half_elf`), and dual-list coin freshness
(`N05KemCiphertextPrefixSlice.Nodes.coinsFresh_keygen`).
-/

public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.N05KemCiphertextPrefixSliceCli

open CryptoVerification.BugInjection (mutantCliElfBytes mutantCliElfImage)
open CryptoVerification.SignalSession (filesOf)
open DY.Libsignal.Composed.Refinement.Keygen (elfRelKg)
open DY.Libsignal.Composed.Security (SignalSessionSecure SignalSessionSecureFor)
open Symbolic.BugInjection (
  KeygenFitsPinned not_signalSessionSecureKeygenFor_of_witness
  not_signalSessionSecureKeygen_of_witness
)
open Symbolic.BugInjection.NaturalMutants.Witnesses.N05KemCiphertextPrefixSliceCli (keygenSetup)
open Symbolic.BugInjection.Disproofs.Impl.N05KemCiphertextPrefixSlice.Files (
  n05KgFilesA n05KgFilesB
)

/-- Refutes `SignalSessionSecureFor` on the `natural-05-kem-ciphertext-prefix-slice` mutant
ELF image. -/
theorem disproof_secureFor :
    ¬ SignalSessionSecureFor (elfRelKg mutantCliElfImage) :=
  not_signalSessionSecureKeygenFor_of_witness
    (N05KemCiphertextPrefixSlice.Nodes.spec_half_keygen mutantCliElfImage)
    N05KemCiphertextPrefixSlice.NodesPlaced.impl_half_elf
    (fun _ _ hf => by
      rw [hf.2.1]
      exact N05KemCiphertextPrefixSlice.Nodes.coinsFresh_keygen)

/-- Refutes `SignalSessionSecure` on the `natural-05-kem-ciphertext-prefix-slice` mutant ELF
bytes. -/
theorem disproof : ¬ SignalSessionSecure mutantCliElfBytes :=
  not_signalSessionSecureKeygen_of_witness fun elf hparse => by
    have he := MutantParse.mutantCliElf_eq_of_parse hparse
    subst he
    exact ⟨KeygenFitsPinned keygenSetup (filesOf n05KgFilesA) (filesOf n05KgFilesB)
        mutantCliElfImage,
      N05KemCiphertextPrefixSlice.Nodes.spec_half_keygen mutantCliElfImage,
      N05KemCiphertextPrefixSlice.NodesPlaced.impl_half_elf,
      fun _ _ hf => by
        rw [hf.2.1]
        exact N05KemCiphertextPrefixSlice.Nodes.coinsFresh_keygen⟩

end Symbolic.BugInjection.Disproofs.Impl.N05KemCiphertextPrefixSliceCli
