/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Mutants.Natural.Bug19.Witness
public import BugInjection.Proofs.Binary.N19RootKeyCreateChainOmitsPriorRootSalt.ImplPlaced
public import BugInjection.Proofs.Binary.N19RootKeyCreateChainOmitsPriorRootSalt.Base
public import BugInjection.Proofs.Binary.N19RootKeyCreateChainOmitsPriorRootSalt.CallK0
public import BugInjection.Proofs.Binary.N19RootKeyCreateChainOmitsPriorRootSalt.CallK1
public import BugInjection.Proofs.Binary.N19RootKeyCreateChainOmitsPriorRootSalt.Call0
public import BugInjection.Proofs.Binary.N19RootKeyCreateChainOmitsPriorRootSalt.Call1
public import GeneratedLean.BugInjectionMutant
public import GeneratedLean.BugInjectionMutantImage
-- `#guard` evaluates at compile time, so it needs the mutant's constants at the meta stage too.
public meta import GeneratedLean.BugInjectionMutant

/-!
Direct-ELF `keygen` implementation premise (`impl_half_elf`) of the security disproof for the
`N19RootKeyCreateChainOmitsPriorRootSaltCli` witness trace `traceKg` under
`natural-19-root-key-create-chain-omits-prior-root-salt`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.N19RootKeyCreateChainOmitsPriorRootSalt.NodesPlaced

open CryptoVerification.SignalSession (filesOf)
open CryptoVerification.BugInjection (mutantCliElfImage)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.NaturalMutants.Witnesses.N19RootKeyCreateChainOmitsPriorRootSaltCli (
  keygenSetup traceKg
)
open Symbolic.BugInjection.Disproofs.Impl.N19RootKeyCreateChainOmitsPriorRootSalt.Files (
  n19KgFilesA n19KgFilesB
)

#guard CryptoVerification.BugInjection.mutant == "natural-19-root-key-create-chain-omits-prior-root-salt"

/-- Direct-ELF execution of `mutantCliElfImage` produces `traceKg` under `KeygenFitsPinned`. -/
theorem impl_half_elf :
    (cliCompShapeKeygen mutantCliElfImage).ImplHalf
      (KeygenFitsPinned keygenSetup (filesOf n19KgFilesA) (filesOf n19KgFilesB) mutantCliElfImage)
      mutantCliElfImage traceKg :=
  Symbolic.BugInjection.Disproofs.Impl.N19RootKeyCreateChainOmitsPriorRootSalt.ImplPlaced.impl_half_elf_of_runs
    Symbolic.BugInjection.Disproofs.Impl.N19RootKeyCreateChainOmitsPriorRootSalt.Base.n19Spec_valid
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.N19RootKeyCreateChainOmitsPriorRootSalt.CallK0.n19RunK0 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.N19RootKeyCreateChainOmitsPriorRootSalt.CallK1.n19RunK1 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.N19RootKeyCreateChainOmitsPriorRootSalt.Call0.n19Run0 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.N19RootKeyCreateChainOmitsPriorRootSalt.Call1.n19Run1 hv)

end Symbolic.BugInjection.Disproofs.Impl.N19RootKeyCreateChainOmitsPriorRootSalt.NodesPlaced
