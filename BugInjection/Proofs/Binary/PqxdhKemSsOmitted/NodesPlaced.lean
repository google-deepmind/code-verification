/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Mutants.Synthetic.Bug10.Witness
public import BugInjection.Proofs.Binary.PqxdhKemSsOmitted.ImplPlaced
public import BugInjection.Proofs.Binary.PqxdhKemSsOmitted.Base
public import BugInjection.Proofs.Binary.PqxdhKemSsOmitted.CallK0
public import BugInjection.Proofs.Binary.PqxdhKemSsOmitted.CallK1
public import BugInjection.Proofs.Binary.PqxdhKemSsOmitted.Call0
public import BugInjection.Proofs.Binary.PqxdhKemSsOmitted.Call1
public import BugInjection.Proofs.Binary.PqxdhKemSsOmitted.Call2
public import GeneratedLean.BugInjectionMutant
public import GeneratedLean.BugInjectionMutantImage
-- `#guard` evaluates at compile time, so it needs the mutant's constants at the meta stage too.
public meta import GeneratedLean.BugInjectionMutant

/-!
Direct-ELF `keygen` implementation premise (`impl_half_elf`) of the security disproof for the
`PqxdhKemSsOmittedCli` witness trace `traceKg` under `synthetic-pqxdh-kem-ss-omitted`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.PqxdhKemSsOmitted.NodesPlaced

open CryptoVerification.SignalSession (filesOf)
open CryptoVerification.BugInjection (mutantCliElfImage)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.Synthetic.Witnesses.PqxdhKemSsOmittedCli (keygenSetup traceKg)
open Symbolic.BugInjection.Disproofs.Impl.PqxdhKemSsOmitted.Files (pqKgFilesA pqKgFilesB)

#guard CryptoVerification.BugInjection.mutant == "synthetic-pqxdh-kem-ss-omitted"

/-- Direct-ELF execution of `mutantCliElfImage` produces `traceKg` under `KeygenFitsPinned`. -/
theorem impl_half_elf :
    (cliCompShapeKeygen mutantCliElfImage).ImplHalf
      (KeygenFitsPinned keygenSetup (filesOf pqKgFilesA) (filesOf pqKgFilesB) mutantCliElfImage)
      mutantCliElfImage traceKg :=
  Symbolic.BugInjection.Disproofs.Impl.PqxdhKemSsOmitted.ImplPlaced.impl_half_elf_of_runs
    Symbolic.BugInjection.Disproofs.Impl.PqxdhKemSsOmitted.Base.pqSpec_valid
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.PqxdhKemSsOmitted.CallK0.pqRunK0 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.PqxdhKemSsOmitted.CallK1.pqRunK1 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.PqxdhKemSsOmitted.Call0.pqRun0 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.PqxdhKemSsOmitted.Call1.pqRun1 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.PqxdhKemSsOmitted.Call2.pqRun2 hv)

end Symbolic.BugInjection.Disproofs.Impl.PqxdhKemSsOmitted.NodesPlaced
