/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Mutants.Synthetic.Bug04.Witness
public import BugInjection.Proofs.Binary.KeepOpk.ImplPlaced
public import BugInjection.Proofs.Binary.KeepOpk.Base
public import BugInjection.Proofs.Binary.KeepOpk.CallK0
public import BugInjection.Proofs.Binary.KeepOpk.CallK1
public import BugInjection.Proofs.Binary.KeepOpk.Call0
public import BugInjection.Proofs.Binary.KeepOpk.Call1
public import BugInjection.Proofs.Binary.KeepOpk.Call2
public import BugInjection.Proofs.Binary.KeepOpk.Call3
public import BugInjection.Proofs.Binary.KeepOpk.Call4
public import BugInjection.Proofs.Binary.KeepOpk.Call5
public import GeneratedLean.BugInjectionMutant
public import GeneratedLean.BugInjectionMutantImage
-- `#guard` evaluates at compile time, so it needs the mutant's constants at the meta stage too.
public meta import GeneratedLean.BugInjectionMutant

/-!
Direct-ELF `keygen` implementation premise (`impl_half_elf`) of the security disproof for the
`KeepOpkCli` witness trace `traceKg` under `synthetic-keep-opk`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.KeepOpk.NodesPlaced

open CryptoVerification.SignalSession (filesOf)
open CryptoVerification.BugInjection (mutantCliElfImage)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.Synthetic.Witnesses.KeepOpkCli (keygenSetup traceKg)
open Symbolic.BugInjection.Disproofs.Impl.KeepOpk.Files (koKgFilesA koKgFilesB)

#guard CryptoVerification.BugInjection.mutant == "synthetic-keep-opk"

/-- Direct-ELF execution of `mutantCliElfImage` produces `traceKg` under `KeygenFitsPinned`. -/
theorem impl_half_elf :
    (cliCompShapeKeygen mutantCliElfImage).ImplHalf
      (KeygenFitsPinned keygenSetup (filesOf koKgFilesA) (filesOf koKgFilesB) mutantCliElfImage)
      mutantCliElfImage traceKg :=
  Symbolic.BugInjection.Disproofs.Impl.KeepOpk.ImplPlaced.impl_half_elf_of_runs
    Symbolic.BugInjection.Disproofs.Impl.KeepOpk.Base.koSpec_valid
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.KeepOpk.CallK0.koRunK0 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.KeepOpk.CallK1.koRunK1 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.KeepOpk.Call0.koRun0 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.KeepOpk.Call1.koRun1 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.KeepOpk.Call2.koRun2 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.KeepOpk.Call3.koRun3 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.KeepOpk.Call4.koRun4 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.KeepOpk.Call5.koRun5 hv)

end Symbolic.BugInjection.Disproofs.Impl.KeepOpk.NodesPlaced
