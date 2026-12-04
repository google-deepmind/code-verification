/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.Spec
public import Symbolic.Proofs.LegacyFromInit.ElfBinding
public import Symbolic.Proofs.SpecLemmas.ElfBindingProofDefs -- proof-setup: allow-public-import
import Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.PostB2
import Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.Progress

/-!
# Layout-Generic Symbolic CLI Refinement Bridge

Lifts `CliExtendedBinaryCorrect bytes` (`LibsignalBinary.Proofs.Cli.Spec`) across the symbolic
protocol model-to-ELF simulation (`Symbolic.Proofs.Swarm.CREF.Cli.*`) to conclude
`CliElfProgressGuarded` and `CompRefinesCliForAt` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfRefinementBridge

open Arm64.Process (ElfImage)
open LibsignalBinary.Proofs.Cli.Spec (CliExtendedBinaryCorrect)
open DY.Libsignal.Composed.Refinement.Cli (
  CliElfProgressGuarded CompRefinesCliForAt elfRelGuarded realCliHooks
)
open Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.PostB2 (
  compRefinesCliReal_elfRel_of_extendedCorrect
)
open Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.Progress (
  cliElfProgress_of_extendedCorrect
)

/-- Real-primitive symbolic model-to-ELF bridge: lifts `CliExtendedBinaryCorrect bytes` to
`CliElfProgressGuarded elf` and `CompRefinesCliForAt` at `elfRelGuarded elf · realCliHooks` with
real SPQR V1 semantics (`withRealSpqr`). -/
theorem compRefinesCliReal_exists_of_extendedCorrect {bytes : List (BitVec 8)}
    (hext : CliExtendedBinaryCorrect bytes) :
    ∃ elf : ElfImage, ElfImage.parse bytes = .ok elf ∧
      CliElfProgressGuarded elf ∧
      CompRefinesCliForAt (fun interp => elfRelGuarded elf interp realCliHooks) := by
  rcases hext with ⟨elf, hparse, hextElf⟩
  exact ⟨elf, hparse,
    cliElfProgress_of_extendedCorrect hextElf,
    compRefinesCliReal_elfRel_of_extendedCorrect hextElf⟩

end Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfRefinementBridge
