/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Historical.WrongSenderUks.Witness
public import BugInjection.Framework.KeygenShape
public import BugInjection.Proofs.Binary.WrongSenderUks.ImplPlaced
public import BugInjection.Proofs.Binary.WrongSenderUks.Base
public import BugInjection.Proofs.Binary.WrongSenderUks.CallK0
public import BugInjection.Proofs.Binary.WrongSenderUks.CallK1
public import BugInjection.Proofs.Binary.WrongSenderUks.Call0
public import BugInjection.Proofs.Binary.WrongSenderUks.Call1
public import GeneratedLean.BugInjectionMutant
public import GeneratedLean.BugInjectionMutantImage
-- `#guard` evaluates at compile time, so it needs the mutant's constants at the meta stage too.
public meta import GeneratedLean.BugInjectionMutant

/-!
Direct-ELF 0-hook directory-opaque `keygen` implementation premise (`impl_half_elf`, `(I)`) of the
security disproof (`SignalSessionSecure`) for the `Cv2fstar26WrongSenderUksCli` witness `traceKg`
under `cv2fstar26-wrong-sender-uks`.
-/

public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.WrongSenderUks.NodesPlaced

open CryptoVerification.SignalSession (filesOf)
open CryptoVerification.BugInjection (mutantCliElfImage)
open DY.Libsignal.Composed.Refinement.Cli (DirectorySnapshot)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.Witnesses.Cv2fstar26WrongSenderUksCli (keygenSetup traceKg)
open Symbolic.BugInjection.Disproofs.Impl.WrongSenderUks.Files (wsuKgFilesA wsuKgFilesB)

#guard CryptoVerification.BugInjection.mutant == "cv2fstar26-wrong-sender-uks"

/-- Direct-ELF execution of `mutantCliElfImage` produces `Cv2fstar26WrongSenderUksCli.traceKg`
from `KeygenBoot` directories `(filesOf wsuKgFilesA, filesOf wsuKgFilesB)` under
`KeygenFitsPinned keygenSetup (filesOf wsuKgFilesA) (filesOf wsuKgFilesB) mutantCliElfImage`. -/
theorem impl_half_elf :
    ∃ rawDirA rawDirB : DirectorySnapshot,
      (cliCompShapeKeygen mutantCliElfImage).ImplHalf
        (KeygenFitsPinned keygenSetup rawDirA rawDirB mutantCliElfImage)
        mutantCliElfImage traceKg :=
  ⟨filesOf wsuKgFilesA, filesOf wsuKgFilesB,
    Symbolic.BugInjection.Disproofs.Impl.WrongSenderUks.ImplPlaced.impl_half_elf_of_runs
      Symbolic.BugInjection.Disproofs.Impl.WrongSenderUks.Base.wsuSpec_valid
      (fun hv => Symbolic.BugInjection.Disproofs.Impl.WrongSenderUks.CallK0.wsuRunK0 hv)
      (fun hv => Symbolic.BugInjection.Disproofs.Impl.WrongSenderUks.CallK1.wsuRunK1 hv)
      (fun hv => Symbolic.BugInjection.Disproofs.Impl.WrongSenderUks.Call0.wsuRun0 hv)
      (fun hv => Symbolic.BugInjection.Disproofs.Impl.WrongSenderUks.Call1.wsuRun1 hv)⟩

end Symbolic.BugInjection.Disproofs.Impl.WrongSenderUks.NodesPlaced
