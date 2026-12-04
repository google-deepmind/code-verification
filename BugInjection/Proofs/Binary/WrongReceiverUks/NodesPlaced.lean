/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Historical.WrongReceiverUks.Witness
public import BugInjection.Framework.KeygenShape
public import GeneratedLean.BugInjectionMutant
public import GeneratedLean.BugInjectionMutantImage
-- `#guard` evaluates at compile time, so it needs the mutant's constants at the meta stage too.
public meta import GeneratedLean.BugInjectionMutant

/-!
Direct-ELF 0-hook directory-opaque `keygen` implementation premise (`impl_half_elf`, `(I)`) of the
security disproof (`SignalSessionSecure`) for the `Cv2fstar26WrongReceiverUksCli` witness
under `cv2fstar26-wrong-receiver-uks`. Proof intentionally open (#1613).
-/

public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.WrongReceiverUks.NodesPlaced

open DY.Libsignal.Composed.Refinement.Cli (DirectorySnapshot)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open CryptoVerification.BugInjection (mutantCliElfImage)

#guard CryptoVerification.BugInjection.mutant == "cv2fstar26-wrong-receiver-uks"

/-- Open `#1613` implementation half `(I)`: direct-ELF execution of `mutantCliElfImage` produces
`Cv2fstar26WrongReceiverUksCli.traceKg` from `KeygenBoot` directories `(rawDirA, rawDirB)` under
`KeygenFitsPinned keygenSetup rawDirA rawDirB mutantCliElfImage`. Proof intentionally left as
`sorry` (#1613). -/
theorem impl_half_elf :
    ∃ rawDirA rawDirB : DirectorySnapshot,
      (cliCompShapeKeygen mutantCliElfImage).ImplHalf
        (KeygenFitsPinned
          Symbolic.BugInjection.Witnesses.Cv2fstar26WrongReceiverUksCli.keygenSetup
          rawDirA rawDirB mutantCliElfImage)
        mutantCliElfImage
        Symbolic.BugInjection.Witnesses.Cv2fstar26WrongReceiverUksCli.traceKg := by
  sorry

end Symbolic.BugInjection.Disproofs.Impl.WrongReceiverUks.NodesPlaced
