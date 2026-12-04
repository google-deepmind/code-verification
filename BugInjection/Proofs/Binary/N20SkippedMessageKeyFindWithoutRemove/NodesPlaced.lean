/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Mutants.Natural.Bug20.Witness
public import BugInjection.Proofs.Binary.N20SkippedMessageKeyFindWithoutRemove.ImplPlaced
public import BugInjection.Proofs.Binary.N20SkippedMessageKeyFindWithoutRemove.Base
public import BugInjection.Proofs.Binary.N20SkippedMessageKeyFindWithoutRemove.CallK0
public import BugInjection.Proofs.Binary.N20SkippedMessageKeyFindWithoutRemove.CallK1
public import BugInjection.Proofs.Binary.N20SkippedMessageKeyFindWithoutRemove.Call0
public import BugInjection.Proofs.Binary.N20SkippedMessageKeyFindWithoutRemove.Call1
public import BugInjection.Proofs.Binary.N20SkippedMessageKeyFindWithoutRemove.Call2
public import BugInjection.Proofs.Binary.N20SkippedMessageKeyFindWithoutRemove.Call3
public import BugInjection.Proofs.Binary.N20SkippedMessageKeyFindWithoutRemove.Call4
public import BugInjection.Proofs.Binary.N20SkippedMessageKeyFindWithoutRemove.Call5
public import GeneratedLean.BugInjectionMutant
public import GeneratedLean.BugInjectionMutantImage
-- `#guard` evaluates at compile time, so it needs the mutant's constants at the meta stage too.
public meta import GeneratedLean.BugInjectionMutant

/-!
Direct-ELF `keygen` implementation premise (`impl_half_elf`) of the security disproof for the
`N20SkippedMessageKeyFindWithoutRemoveCli` witness trace `traceKg` under
`natural-20-skipped-message-key-find-without-remove`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.N20SkippedMessageKeyFindWithoutRemove.NodesPlaced

open CryptoVerification.SignalSession (filesOf)
open CryptoVerification.BugInjection (mutantCliElfImage)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.NaturalMutants.Witnesses.N20SkippedMessageKeyFindWithoutRemoveCli (
  keygenSetup traceKg
)
open Symbolic.BugInjection.Disproofs.Impl.N20SkippedMessageKeyFindWithoutRemove.Files (
  n20KgFilesA n20KgFilesB
)

#guard CryptoVerification.BugInjection.mutant == "natural-20-skipped-message-key-find-without-remove"

/-- Direct-ELF execution of `mutantCliElfImage` produces `traceKg` under `KeygenFitsPinned`. -/
theorem impl_half_elf :
    (cliCompShapeKeygen mutantCliElfImage).ImplHalf
      (KeygenFitsPinned keygenSetup (filesOf n20KgFilesA) (filesOf n20KgFilesB) mutantCliElfImage)
      mutantCliElfImage traceKg :=
  Symbolic.BugInjection.Disproofs.Impl.N20SkippedMessageKeyFindWithoutRemove.ImplPlaced.impl_half_elf_of_runs
    Symbolic.BugInjection.Disproofs.Impl.N20SkippedMessageKeyFindWithoutRemove.Base.n20Spec_valid
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.N20SkippedMessageKeyFindWithoutRemove.CallK0.n20RunK0 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.N20SkippedMessageKeyFindWithoutRemove.CallK1.n20RunK1 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.N20SkippedMessageKeyFindWithoutRemove.Call0.n20Run0 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.N20SkippedMessageKeyFindWithoutRemove.Call1.n20Run1 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.N20SkippedMessageKeyFindWithoutRemove.Call2.n20Run2 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.N20SkippedMessageKeyFindWithoutRemove.Call3.n20Run3 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.N20SkippedMessageKeyFindWithoutRemove.Call4.n20Run4 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.N20SkippedMessageKeyFindWithoutRemove.Call5.n20Run5 hv)

end Symbolic.BugInjection.Disproofs.Impl.N20SkippedMessageKeyFindWithoutRemove.NodesPlaced
