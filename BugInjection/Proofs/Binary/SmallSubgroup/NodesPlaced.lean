/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Historical.SmallSubgroup.Witness
public import BugInjection.Proofs.Binary.SmallSubgroup.ImplPlaced
public import BugInjection.Proofs.Binary.SmallSubgroup.Base
public import BugInjection.Proofs.Binary.SmallSubgroup.CallK0
public import BugInjection.Proofs.Binary.SmallSubgroup.CallK1
public import BugInjection.Proofs.Binary.SmallSubgroup.Call0
public import BugInjection.Proofs.Binary.SmallSubgroup.Call1
public import BugInjection.Proofs.Binary.SmallSubgroup.Call2
public import GeneratedLean.BugInjectionMutant
public import GeneratedLean.BugInjectionMutantImage
-- `#guard` evaluates at compile time, so it needs the mutant's constants at the meta stage too.
public meta import GeneratedLean.BugInjectionMutant

/-!
Direct-ELF `keygen` implementation premise (`impl_half_elf`) of the security disproof for the
`Cheval26SmallSubgroupHighBitCli` witness `traceKg` under `cheval26-small-subgroup`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.SmallSubgroup.NodesPlaced

open CryptoVerification.SignalSession (filesOf)
open CryptoVerification.BugInjection (mutantCliElfImage)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.Witnesses.Cheval26SmallSubgroupHighBitCli (keygenSetup traceKg)
open Symbolic.BugInjection.Disproofs.Impl.SmallSubgroup.Files (ssKgFilesA ssKgFilesB)

#guard CryptoVerification.BugInjection.mutant == "cheval26-small-subgroup"

/-- Direct-ELF execution of `mutantCliElfImage` produces `traceKg` under `KeygenFitsPinned`. -/
theorem impl_half_elf :
    (cliCompShapeKeygen mutantCliElfImage).ImplHalf
      (KeygenFitsPinned keygenSetup (filesOf ssKgFilesA) (filesOf ssKgFilesB) mutantCliElfImage)
      mutantCliElfImage traceKg :=
  Symbolic.BugInjection.Disproofs.Impl.SmallSubgroup.ImplPlaced.impl_half_elf_of_runs
    Symbolic.BugInjection.Disproofs.Impl.SmallSubgroup.Base.ssSpec_valid
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.SmallSubgroup.CallK0.ssRunK0 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.SmallSubgroup.CallK1.ssRunK1 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.SmallSubgroup.Call0.ssRun0 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.SmallSubgroup.Call1.ssRun1 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.SmallSubgroup.Call2.ssRun2 hv)

end Symbolic.BugInjection.Disproofs.Impl.SmallSubgroup.NodesPlaced
