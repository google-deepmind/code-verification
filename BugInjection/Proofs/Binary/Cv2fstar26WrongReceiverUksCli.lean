/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.KeygenShape
public import BugInjection.Proofs.Binary.MutantParse
public import BugInjection.Proofs.Binary.WrongReceiverUks.Nodes
public import BugInjection.Proofs.Binary.WrongReceiverUks.NodesPlaced

/-!
# Directory-Opaque `keygen` Disproof Carrier for `cv2fstar26-wrong-receiver-uks`

Assembles `¬ SignalSessionSecure mutantCliElfBytes` (and `disproof_secureFor`) for the
`cv2fstar26-wrong-receiver-uks` mutant from the `cv2fstar26-wrong-receiver-uks-cli` witness
(`keygenSetup` and `traceKg`), combining `mutantCliElf_eq_of_parse`, the open `#1613` specification
half (`WrongReceiverUks.Nodes.spec_half_keygen`, left as `sorry`), the open `#1613` 0-hook
direct-ELF implementation half (`WrongReceiverUks.NodesPlaced.impl_half_elf`, left as `sorry`), and
kernel-checked dual-list coin freshness (`CoinsFreshKeygen`).
-/

public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.Cv2fstar26WrongReceiverUksCli

open CryptoVerification.BugInjection (mutantCliElfBytes mutantCliElfImage)
open DY.Libsignal.Composed.Refinement.Keygen (CoinsFreshKeygen elfRelKg)
open DY.Libsignal.Composed.Security (SignalSessionSecure SignalSessionSecureFor)
open Symbolic.BugInjection (
  KeygenFitsPinned not_signalSessionSecureKeygenFor_of_witness
  not_signalSessionSecureKeygen_of_witness
)
open Symbolic.BugInjection.Witnesses.Cv2fstar26WrongReceiverUksCli (keygenSetup traceKg)

set_option maxRecDepth 200000 in
private theorem coinsFresh_keygen : CoinsFreshKeygen keygenSetup traceKg := by
  decide +kernel

/-- Refutes `SignalSessionSecureFor` on the `cv2fstar26-wrong-receiver-uks` mutant ELF image
(pending open `#1613` proofs of `Nodes.spec_half_keygen` and `NodesPlaced.impl_half_elf`). -/
theorem disproof_secureFor :
    ¬ SignalSessionSecureFor (elfRelKg mutantCliElfImage) := by
  obtain ⟨rawDirA, rawDirB, hi⟩ := WrongReceiverUks.NodesPlaced.impl_half_elf
  exact not_signalSessionSecureKeygenFor_of_witness
    (WrongReceiverUks.Nodes.spec_half_keygen mutantCliElfImage rawDirA rawDirB)
    hi
    (fun _ _ hf => by
      rw [hf.2.1]
      exact coinsFresh_keygen)

/-- Refutes `SignalSessionSecure` on the `cv2fstar26-wrong-receiver-uks` mutant ELF bytes
(pending open `#1613` proofs of `Nodes.spec_half_keygen` and `NodesPlaced.impl_half_elf`). -/
theorem disproof : ¬ SignalSessionSecure mutantCliElfBytes :=
  not_signalSessionSecureKeygen_of_witness fun elf hparse => by
    have he := MutantParse.mutantCliElf_eq_of_parse hparse
    subst he
    obtain ⟨rawDirA, rawDirB, hi⟩ := WrongReceiverUks.NodesPlaced.impl_half_elf
    exact ⟨KeygenFitsPinned keygenSetup rawDirA rawDirB mutantCliElfImage,
      WrongReceiverUks.Nodes.spec_half_keygen mutantCliElfImage rawDirA rawDirB,
      hi,
      fun _ _ hf => by
        rw [hf.2.1]
        exact coinsFresh_keygen⟩

end Symbolic.BugInjection.Disproofs.Impl.Cv2fstar26WrongReceiverUksCli
