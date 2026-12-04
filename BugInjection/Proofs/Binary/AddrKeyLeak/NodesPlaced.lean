/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Mutants.Synthetic.Bug01.Witness
public import BugInjection.Proofs.Binary.AddrKeyLeak.ImplPlaced
public import BugInjection.Proofs.Binary.AddrKeyLeak.Base
public import BugInjection.Proofs.Binary.AddrKeyLeak.CallK0
public import BugInjection.Proofs.Binary.AddrKeyLeak.CallK1
public import BugInjection.Proofs.Binary.AddrKeyLeak.Call0
public import BugInjection.Proofs.Binary.AddrKeyLeak.Call1
public import GeneratedLean.BugInjectionMutant
public import GeneratedLean.BugInjectionMutantImage
-- `#guard` evaluates at compile time, so it needs the mutant's constants at the meta stage too.
public meta import GeneratedLean.BugInjectionMutant

/-!
Direct-ELF `keygen` implementation premise (`impl_half_elf`) of the security disproof for the
`AddrKeyLeakCli` witness `traceKg` under `synthetic-addr-key-leak`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.AddrKeyLeak.NodesPlaced

open CryptoVerification.SignalSession (filesOf)
open CryptoVerification.BugInjection (mutantCliElfImage)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.Synthetic.Witnesses.AddrKeyLeakCli (keygenSetup traceKg)
open Symbolic.BugInjection.Disproofs.Impl.AddrKeyLeak.Files (akKgFilesA akKgFilesB)

#guard CryptoVerification.BugInjection.mutant == "synthetic-addr-key-leak"

/-- Direct-ELF execution of `mutantCliElfImage` produces `traceKg` under `KeygenFitsPinned`. -/
theorem impl_half_elf :
    (cliCompShapeKeygen mutantCliElfImage).ImplHalf
      (KeygenFitsPinned keygenSetup (filesOf akKgFilesA) (filesOf akKgFilesB) mutantCliElfImage)
      mutantCliElfImage traceKg :=
  Symbolic.BugInjection.Disproofs.Impl.AddrKeyLeak.ImplPlaced.impl_half_elf_of_runs
    Symbolic.BugInjection.Disproofs.Impl.AddrKeyLeak.Base.akSpec_valid
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.AddrKeyLeak.CallK0.akRunK0 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.AddrKeyLeak.CallK1.akRunK1 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.AddrKeyLeak.Call0.akRun0 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.AddrKeyLeak.Call1.akRun1 hv)

end Symbolic.BugInjection.Disproofs.Impl.AddrKeyLeak.NodesPlaced
