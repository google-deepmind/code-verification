/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Mutants.Synthetic.Bug07.Witness
public import BugInjection.Proofs.Binary.ImplicitRejectMac.ImplPlaced
public import BugInjection.Proofs.Binary.ImplicitRejectMac.Base
public import BugInjection.Proofs.Binary.ImplicitRejectMac.CallK0
public import BugInjection.Proofs.Binary.ImplicitRejectMac.CallK1
public import BugInjection.Proofs.Binary.ImplicitRejectMac.Call0
public import BugInjection.Proofs.Binary.ImplicitRejectMac.Call1
public import BugInjection.Proofs.Binary.ImplicitRejectMac.Call2
public import GeneratedLean.BugInjectionMutant
public import GeneratedLean.BugInjectionMutantImage
-- `#guard` evaluates at compile time, so it needs the mutant's constants at the meta stage too.
public meta import GeneratedLean.BugInjectionMutant

/-!
Direct-ELF `keygen` implementation premise (`impl_half_elf`) of the security disproof for the
`ImplicitRejectMacCli` witness `traceKg` under `synthetic-implicit-reject-mac`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.ImplicitRejectMac.NodesPlaced

open CryptoVerification.SignalSession (filesOf)
open CryptoVerification.BugInjection (mutantCliElfImage)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.Synthetic.Witnesses.ImplicitRejectMacCli (keygenSetup traceKg)
open Symbolic.BugInjection.Disproofs.Impl.ImplicitRejectMac.Files (irKgFilesA irKgFilesB)

#guard CryptoVerification.BugInjection.mutant == "synthetic-implicit-reject-mac"

/-- Direct-ELF execution of `mutantCliElfImage` produces `traceKg` under `KeygenFitsPinned`. -/
theorem impl_half_elf :
    (cliCompShapeKeygen mutantCliElfImage).ImplHalf
      (KeygenFitsPinned keygenSetup (filesOf irKgFilesA) (filesOf irKgFilesB) mutantCliElfImage)
      mutantCliElfImage traceKg :=
  Symbolic.BugInjection.Disproofs.Impl.ImplicitRejectMac.ImplPlaced.impl_half_elf_of_runs
    Symbolic.BugInjection.Disproofs.Impl.ImplicitRejectMac.Base.irSpec_valid
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.ImplicitRejectMac.CallK0.irRunK0 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.ImplicitRejectMac.CallK1.irRunK1 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.ImplicitRejectMac.Call0.irRun0 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.ImplicitRejectMac.Call1.irRun1 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.ImplicitRejectMac.Call2.irRun2 hv)

end Symbolic.BugInjection.Disproofs.Impl.ImplicitRejectMac.NodesPlaced
