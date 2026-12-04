/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.KeygenShape
public import BugInjection.Proofs.Binary.MutantParse
public import BugInjection.Proofs.Binary.RecvChainPrivRetained.Nodes
public import BugInjection.Proofs.Binary.RecvChainPrivRetained.NodesPlaced

/-!
# Directory-Opaque `keygen` Disproof Carrier for `synthetic-recv-chain-priv-retained`

Proves `¬ SignalSessionSecure mutantCliElfBytes` (and `disproof_secureFor` for
`SignalSessionSecureFor`) for the `synthetic-recv-chain-priv-retained` mutant from the
`RecvChainPrivRetainedCli` witness (`keygenSetup` and `rcprEventsKg`), combining
`mutantCliElf_eq_of_parse`, the specification half (`RecvChainPrivRetained.Nodes.spec_half_keygen`),
the direct-ELF implementation half (`RecvChainPrivRetained.NodesPlaced.impl_half_elf`), and
dual-list coin freshness (`RecvChainPrivRetained.Nodes.coinsFresh_keygen`).
-/

public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.RecvChainPrivRetainedCli

open CryptoVerification.BugInjection (mutantCliElfBytes mutantCliElfImage)
open CryptoVerification.SignalSession (filesOf)
open DY.Libsignal.Composed.Refinement.Keygen (elfRelKg)
open DY.Libsignal.Composed.Security (SignalSessionSecure SignalSessionSecureFor)
open Symbolic.BugInjection (
  KeygenFitsPinned not_signalSessionSecureKeygenFor_of_witness
  not_signalSessionSecureKeygen_of_witness
)
open Symbolic.BugInjection.Synthetic.Witnesses.RecvChainPrivRetainedCli (keygenSetup)
open Symbolic.BugInjection.Disproofs.Impl.RecvChainPrivRetained.Files (rcprKgFilesA rcprKgFilesB)

/-- Refutes `SignalSessionSecureFor` on the `synthetic-recv-chain-priv-retained` mutant ELF
image. -/
theorem disproof_secureFor :
    ¬ SignalSessionSecureFor (elfRelKg mutantCliElfImage) :=
  not_signalSessionSecureKeygenFor_of_witness
    (RecvChainPrivRetained.Nodes.spec_half_keygen mutantCliElfImage)
    RecvChainPrivRetained.NodesPlaced.impl_half_elf
    (fun _ _ hf => by
      rw [hf.2.1]
      exact RecvChainPrivRetained.Nodes.coinsFresh_keygen)

/-- Refutes `SignalSessionSecure` on the `synthetic-recv-chain-priv-retained` mutant ELF
bytes. -/
theorem disproof : ¬ SignalSessionSecure mutantCliElfBytes :=
  not_signalSessionSecureKeygen_of_witness fun elf hparse => by
    have he := MutantParse.mutantCliElf_eq_of_parse hparse
    subst he
    exact ⟨KeygenFitsPinned keygenSetup (filesOf rcprKgFilesA) (filesOf rcprKgFilesB)
        mutantCliElfImage,
      RecvChainPrivRetained.Nodes.spec_half_keygen mutantCliElfImage,
      RecvChainPrivRetained.NodesPlaced.impl_half_elf,
      fun _ _ hf => by
        rw [hf.2.1]
        exact RecvChainPrivRetained.Nodes.coinsFresh_keygen⟩

end Symbolic.BugInjection.Disproofs.Impl.RecvChainPrivRetainedCli
