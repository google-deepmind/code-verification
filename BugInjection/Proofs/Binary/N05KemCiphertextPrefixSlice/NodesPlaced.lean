/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Mutants.Natural.Bug05.Witness
public import BugInjection.Proofs.Binary.N05KemCiphertextPrefixSlice.ImplPlaced
public import BugInjection.Proofs.Binary.N05KemCiphertextPrefixSlice.Base
public import BugInjection.Proofs.Binary.N05KemCiphertextPrefixSlice.CallK0
public import BugInjection.Proofs.Binary.N05KemCiphertextPrefixSlice.CallK1
public import BugInjection.Proofs.Binary.N05KemCiphertextPrefixSlice.Call0
public import BugInjection.Proofs.Binary.N05KemCiphertextPrefixSlice.Call1
public import BugInjection.Proofs.Binary.N05KemCiphertextPrefixSlice.Call2
public import GeneratedLean.BugInjectionMutant
public import GeneratedLean.BugInjectionMutantImage
-- `#guard` evaluates at compile time, so it needs the mutant's constants at the meta stage too.
public meta import GeneratedLean.BugInjectionMutant

/-!
Direct-ELF `keygen` implementation premise (`impl_half_elf`) of the security disproof for the
`N05KemCiphertextPrefixSliceCli` witness trace `traceKg` under
`natural-05-kem-ciphertext-prefix-slice`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.N05KemCiphertextPrefixSlice.NodesPlaced

open CryptoVerification.SignalSession (filesOf)
open CryptoVerification.BugInjection (mutantCliElfImage)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.NaturalMutants.Witnesses.N05KemCiphertextPrefixSliceCli (
  keygenSetup traceKg
)
open Symbolic.BugInjection.Disproofs.Impl.N05KemCiphertextPrefixSlice.Files (
  n05KgFilesA n05KgFilesB
)

#guard CryptoVerification.BugInjection.mutant == "natural-05-kem-ciphertext-prefix-slice"

/-- Direct-ELF execution of `mutantCliElfImage` produces `traceKg` under `KeygenFitsPinned`. -/
theorem impl_half_elf :
    (cliCompShapeKeygen mutantCliElfImage).ImplHalf
      (KeygenFitsPinned keygenSetup (filesOf n05KgFilesA) (filesOf n05KgFilesB) mutantCliElfImage)
      mutantCliElfImage traceKg :=
  Symbolic.BugInjection.Disproofs.Impl.N05KemCiphertextPrefixSlice.ImplPlaced.impl_half_elf_of_runs
    Symbolic.BugInjection.Disproofs.Impl.N05KemCiphertextPrefixSlice.Base.n05Spec_valid
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.N05KemCiphertextPrefixSlice.CallK0.n05RunK0 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.N05KemCiphertextPrefixSlice.CallK1.n05RunK1 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.N05KemCiphertextPrefixSlice.Call0.n05Run0 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.N05KemCiphertextPrefixSlice.Call1.n05Run1 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.N05KemCiphertextPrefixSlice.Call2.n05Run2 hv)

end Symbolic.BugInjection.Disproofs.Impl.N05KemCiphertextPrefixSlice.NodesPlaced
