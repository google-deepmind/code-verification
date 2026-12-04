/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Mutants.Synthetic.Bug16.Witness
public import BugInjection.Proofs.Binary.Exit1EagerSessionCommit.ImplPlaced
public import BugInjection.Proofs.Binary.Exit1EagerSessionCommit.Base
public import BugInjection.Proofs.Binary.Exit1EagerSessionCommit.CallK0
public import BugInjection.Proofs.Binary.Exit1EagerSessionCommit.CallK1
public import BugInjection.Proofs.Binary.Exit1EagerSessionCommit.Call0
public import BugInjection.Proofs.Binary.Exit1EagerSessionCommit.Call1
public import BugInjection.Proofs.Binary.Exit1EagerSessionCommit.Call2
public import BugInjection.Proofs.Binary.Exit1EagerSessionCommit.Call3
public import GeneratedLean.BugInjectionMutant
public import GeneratedLean.BugInjectionMutantImage
-- `#guard` evaluates at compile time, so it needs the mutant's constants at the meta stage too.
public meta import GeneratedLean.BugInjectionMutant

/-!
Direct-ELF `keygen` implementation premise (`impl_half_elf`) of the security disproof for the
`Exit1EagerSessionCommitCli` witness trace `traceKg` under `synthetic-exit1-eager-session-commit`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.Exit1EagerSessionCommit.NodesPlaced

open CryptoVerification.SignalSession (filesOf)
open CryptoVerification.BugInjection (mutantCliElfImage)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.Synthetic.Witnesses.Exit1EagerSessionCommitCli (keygenSetup traceKg)
open Symbolic.BugInjection.Disproofs.Impl.Exit1EagerSessionCommit.Files (eescKgFilesA eescKgFilesB)

#guard CryptoVerification.BugInjection.mutant == "synthetic-exit1-eager-session-commit"

/-- Direct-ELF execution of `mutantCliElfImage` produces `traceKg` under `KeygenFitsPinned`. -/
theorem impl_half_elf :
    (cliCompShapeKeygen mutantCliElfImage).ImplHalf
      (KeygenFitsPinned keygenSetup (filesOf eescKgFilesA) (filesOf eescKgFilesB) mutantCliElfImage)
      mutantCliElfImage traceKg :=
  Symbolic.BugInjection.Disproofs.Impl.Exit1EagerSessionCommit.ImplPlaced.impl_half_elf_of_runs
    Symbolic.BugInjection.Disproofs.Impl.Exit1EagerSessionCommit.Base.eescSpec_valid
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.Exit1EagerSessionCommit.CallK0.eescRunK0 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.Exit1EagerSessionCommit.CallK1.eescRunK1 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.Exit1EagerSessionCommit.Call0.eescRun0 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.Exit1EagerSessionCommit.Call1.eescRun1 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.Exit1EagerSessionCommit.Call2.eescRun2 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.Exit1EagerSessionCommit.Call3.eescRun3 hv)

end Symbolic.BugInjection.Disproofs.Impl.Exit1EagerSessionCommit.NodesPlaced
