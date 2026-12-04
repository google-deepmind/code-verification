/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Historical.WrongReceiverUks.Witness
public import BugInjection.Framework.KeygenShape
import BugInjection.Proofs.Spec.Cv2fstar26WrongReceiverUks.Top
public import GeneratedLean.BugInjectionMutant
-- `#guard` evaluates at compile time, so it needs the mutant's constants at the meta stage too.
public meta import GeneratedLean.BugInjectionMutant

/-!
Machine-free directory-opaque `keygen` specification premise (`spec_half_keygen`, `(S)`) of the
direct-ELF security disproof (`SignalSessionSecure`) for the `Cv2fstar26WrongReceiverUksCli`
witness under `cv2fstar26-wrong-receiver-uks`. The companion direct-ELF implementation half (`(I)`)
is `NodesPlaced.impl_half_elf` (open `#1613`).
-/

public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.WrongReceiverUks.Nodes

open Arm64.Process (ElfImage)
open DY.Libsignal.Composed.Refinement.Cli (DirectorySnapshot)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)

#guard CryptoVerification.BugInjection.mutant == "cv2fstar26-wrong-receiver-uks"

/-- Spec half `(S)`: `Cv2fstar26WrongReceiverUksCli.traceKg` admits no valid symbolic explanation
or collision excuse under `cliCompShapeKeygen` for any ELF image `elf`, `keygen` directories
`(rawDirA, rawDirB)`, interpretation, and record state permitted by
`KeygenFitsPinned keygenSetup rawDirA rawDirB elf`. -/
theorem spec_half_keygen (elf : ElfImage) (rawDirA rawDirB : DirectorySnapshot) :
    (cliCompShapeKeygen elf).SpecHalf
      (KeygenFitsPinned
        Symbolic.BugInjection.Witnesses.Cv2fstar26WrongReceiverUksCli.keygenSetup
        rawDirA rawDirB elf)
      Symbolic.BugInjection.Witnesses.Cv2fstar26WrongReceiverUksCli.traceKg :=
  Symbolic.BugInjection.Proofs.Cv2fstar26WrongReceiverUks.Top.spec_half_keygen elf rawDirA rawDirB

end Symbolic.BugInjection.Disproofs.Impl.WrongReceiverUks.Nodes
