/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Mutants.Synthetic.Bug12.Witness
public import BugInjection.Proofs.Binary.DecryptCloneNotPersisted.ImplPlaced
public import BugInjection.Proofs.Binary.DecryptCloneNotPersisted.Base
public import BugInjection.Proofs.Binary.DecryptCloneNotPersisted.CallK0
public import BugInjection.Proofs.Binary.DecryptCloneNotPersisted.CallK1
public import BugInjection.Proofs.Binary.DecryptCloneNotPersisted.Call0
public import BugInjection.Proofs.Binary.DecryptCloneNotPersisted.Call1
public import BugInjection.Proofs.Binary.DecryptCloneNotPersisted.Call2
public import BugInjection.Proofs.Binary.DecryptCloneNotPersisted.Call3
public import GeneratedLean.BugInjectionMutant
public import GeneratedLean.BugInjectionMutantImage
-- `#guard` evaluates at compile time, so it needs the mutant's constants at the meta stage too.
public meta import GeneratedLean.BugInjectionMutant

/-!
Direct-ELF `keygen` implementation premise (`impl_half_elf`) of the security disproof for the
`DecryptCloneNotPersistedCli` witness trace `traceKg` under
`synthetic-decrypt-clone-not-persisted`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.DecryptCloneNotPersisted.NodesPlaced

open CryptoVerification.SignalSession (filesOf)
open CryptoVerification.BugInjection (mutantCliElfImage)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.Synthetic.Witnesses.DecryptCloneNotPersistedCli (keygenSetup traceKg)
open Symbolic.BugInjection.Disproofs.Impl.DecryptCloneNotPersisted.Files (dcpKgFilesA dcpKgFilesB)

#guard CryptoVerification.BugInjection.mutant == "synthetic-decrypt-clone-not-persisted"

/-- Direct-ELF execution of `mutantCliElfImage` produces `traceKg` under `KeygenFitsPinned`. -/
theorem impl_half_elf :
    (cliCompShapeKeygen mutantCliElfImage).ImplHalf
      (KeygenFitsPinned keygenSetup (filesOf dcpKgFilesA) (filesOf dcpKgFilesB) mutantCliElfImage)
      mutantCliElfImage traceKg :=
  Symbolic.BugInjection.Disproofs.Impl.DecryptCloneNotPersisted.ImplPlaced.impl_half_elf_of_runs
    Symbolic.BugInjection.Disproofs.Impl.DecryptCloneNotPersisted.Base.dcpSpec_valid
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.DecryptCloneNotPersisted.CallK0.dcpRunK0 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.DecryptCloneNotPersisted.CallK1.dcpRunK1 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.DecryptCloneNotPersisted.Call0.dcpRun0 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.DecryptCloneNotPersisted.Call1.dcpRun1 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.DecryptCloneNotPersisted.Call2.dcpRun2 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.DecryptCloneNotPersisted.Call3.dcpRun3 hv)

end Symbolic.BugInjection.Disproofs.Impl.DecryptCloneNotPersisted.NodesPlaced
