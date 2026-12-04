/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Mutants.Synthetic.Bug02.Witness
public import BugInjection.Proofs.Binary.UnackPrekeyOmitted.ImplPlaced
public import BugInjection.Proofs.Binary.UnackPrekeyOmitted.Base
public import BugInjection.Proofs.Binary.UnackPrekeyOmitted.CallK0
public import BugInjection.Proofs.Binary.UnackPrekeyOmitted.CallK1
public import BugInjection.Proofs.Binary.UnackPrekeyOmitted.Call0
public import BugInjection.Proofs.Binary.UnackPrekeyOmitted.Call1
public import GeneratedLean.BugInjectionMutant
public import GeneratedLean.BugInjectionMutantImage
-- `#guard` evaluates at compile time, so it needs the mutant's constants at the meta stage too.
public meta import GeneratedLean.BugInjectionMutant

/-!
Direct-ELF `keygen` implementation premise (`impl_half_elf`) of the security disproof for the
`UnackPrekeyOmittedCli` witness `traceKg` under `synthetic-unack-prekey-omitted`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.UnackPrekeyOmitted.NodesPlaced

open CryptoVerification.SignalSession (filesOf)
open CryptoVerification.BugInjection (mutantCliElfImage)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.Synthetic.Witnesses.UnackPrekeyOmittedCli (keygenSetup traceKg)
open Symbolic.BugInjection.Disproofs.Impl.UnackPrekeyOmitted.Files (uoKgFilesA uoKgFilesB)

#guard CryptoVerification.BugInjection.mutant == "synthetic-unack-prekey-omitted"

/-- Direct-ELF execution of `mutantCliElfImage` produces `traceKg` under `KeygenFitsPinned`. -/
theorem impl_half_elf :
    (cliCompShapeKeygen mutantCliElfImage).ImplHalf
      (KeygenFitsPinned keygenSetup (filesOf uoKgFilesA) (filesOf uoKgFilesB) mutantCliElfImage)
      mutantCliElfImage traceKg :=
  Symbolic.BugInjection.Disproofs.Impl.UnackPrekeyOmitted.ImplPlaced.impl_half_elf_of_runs
    Symbolic.BugInjection.Disproofs.Impl.UnackPrekeyOmitted.Base.uoSpec_valid
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.UnackPrekeyOmitted.CallK0.uoRunK0 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.UnackPrekeyOmitted.CallK1.uoRunK1 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.UnackPrekeyOmitted.Call0.uoRun0 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.UnackPrekeyOmitted.Call1.uoRun1 hv)

end Symbolic.BugInjection.Disproofs.Impl.UnackPrekeyOmitted.NodesPlaced
