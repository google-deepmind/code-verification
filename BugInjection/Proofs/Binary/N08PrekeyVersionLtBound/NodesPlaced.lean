/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Mutants.Natural.Bug08.Witness
public import BugInjection.Proofs.Binary.N08PrekeyVersionLtBound.ImplPlaced
public import BugInjection.Proofs.Binary.N08PrekeyVersionLtBound.Base
public import BugInjection.Proofs.Binary.N08PrekeyVersionLtBound.CallK0
public import BugInjection.Proofs.Binary.N08PrekeyVersionLtBound.CallK1
public import BugInjection.Proofs.Binary.N08PrekeyVersionLtBound.Call0
public import BugInjection.Proofs.Binary.N08PrekeyVersionLtBound.Call1
public import BugInjection.Proofs.Binary.N08PrekeyVersionLtBound.Call2
public import GeneratedLean.BugInjectionMutant
public import GeneratedLean.BugInjectionMutantImage
-- `#guard` evaluates at compile time, so it needs the mutant's constants at the meta stage too.
public meta import GeneratedLean.BugInjectionMutant

/-!
Direct-ELF `keygen` implementation premise (`impl_half_elf`) of the security disproof for the
`N08PrekeyVersionLtBoundCli` witness trace `traceKg` under
`natural-08-prekey-version-lt-bound`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.N08PrekeyVersionLtBound.NodesPlaced

open CryptoVerification.SignalSession (filesOf)
open CryptoVerification.BugInjection (mutantCliElfImage)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.NaturalMutants.Witnesses.N08PrekeyVersionLtBoundCli (
  keygenSetup traceKg
)
open Symbolic.BugInjection.Disproofs.Impl.N08PrekeyVersionLtBound.Files (
  n08KgFilesA n08KgFilesB
)

#guard CryptoVerification.BugInjection.mutant == "natural-08-prekey-version-lt-bound"

/-- Direct-ELF execution of `mutantCliElfImage` produces `traceKg` under `KeygenFitsPinned`. -/
theorem impl_half_elf :
    (cliCompShapeKeygen mutantCliElfImage).ImplHalf
      (KeygenFitsPinned keygenSetup (filesOf n08KgFilesA) (filesOf n08KgFilesB) mutantCliElfImage)
      mutantCliElfImage traceKg :=
  Symbolic.BugInjection.Disproofs.Impl.N08PrekeyVersionLtBound.ImplPlaced.impl_half_elf_of_runs
    Symbolic.BugInjection.Disproofs.Impl.N08PrekeyVersionLtBound.Base.n08Spec_valid
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.N08PrekeyVersionLtBound.CallK0.n08RunK0 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.N08PrekeyVersionLtBound.CallK1.n08RunK1 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.N08PrekeyVersionLtBound.Call0.n08Run0 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.N08PrekeyVersionLtBound.Call1.n08Run1 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.N08PrekeyVersionLtBound.Call2.n08Run2 hv)

end Symbolic.BugInjection.Disproofs.Impl.N08PrekeyVersionLtBound.NodesPlaced
