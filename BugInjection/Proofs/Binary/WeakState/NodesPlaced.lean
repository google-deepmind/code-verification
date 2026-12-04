/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Historical.WeakState.Witness
public import BugInjection.Proofs.Binary.WeakState.ImplPlaced
public import BugInjection.Proofs.Binary.WeakState.Base
public import BugInjection.Proofs.Binary.WeakState.CallK0
public import BugInjection.Proofs.Binary.WeakState.CallK1
public import BugInjection.Proofs.Binary.WeakState.Call0
public import BugInjection.Proofs.Binary.WeakState.Call1
public import BugInjection.Proofs.Binary.WeakState.Call2
public import BugInjection.Proofs.Binary.WeakState.Call3
public import BugInjection.Proofs.Binary.WeakState.Call4
public import BugInjection.Proofs.Binary.WeakState.Call5
public import BugInjection.Proofs.Binary.WeakState.Call6
public import GeneratedLean.BugInjectionMutant
public import GeneratedLean.BugInjectionMutantImage
-- `#guard` evaluates at compile time, so it needs the mutant's constants at the meta stage too.
public meta import GeneratedLean.BugInjectionMutant

/-!
Direct-ELF `keygen` implementation premise (`impl_half_elf`) of the security disproof for the
`Cheval26WeakStateIdx1Cli` witness trace `traceKg` under `cheval26-weak-state`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.WeakState.NodesPlaced

open CryptoVerification.SignalSession (filesOf)
open CryptoVerification.BugInjection (mutantCliElfImage)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.Witnesses.Cheval26WeakStateIdx1Cli (keygenSetup traceKg)
open Symbolic.BugInjection.Disproofs.Impl.WeakState.Files (wsKgFilesA wsKgFilesB)

#guard CryptoVerification.BugInjection.mutant == "cheval26-weak-state"

/-- Direct-ELF execution of `mutantCliElfImage` produces `traceKg` under `KeygenFitsPinned`. -/
theorem impl_half_elf :
    (cliCompShapeKeygen mutantCliElfImage).ImplHalf
      (KeygenFitsPinned keygenSetup (filesOf wsKgFilesA) (filesOf wsKgFilesB) mutantCliElfImage)
      mutantCliElfImage traceKg :=
  Symbolic.BugInjection.Disproofs.Impl.WeakState.ImplPlaced.impl_half_elf_of_runs
    Symbolic.BugInjection.Disproofs.Impl.WeakState.Base.wsSpec_valid
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.WeakState.CallK0.wsRunK0 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.WeakState.CallK1.wsRunK1 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.WeakState.Call0.wsRun0 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.WeakState.Call1.wsRun1 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.WeakState.Call2.wsRun2 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.WeakState.Call3.wsRun3 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.WeakState.Call4.wsRun4 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.WeakState.Call5.wsRun5 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.WeakState.Call6.wsRun6 hv)

end Symbolic.BugInjection.Disproofs.Impl.WeakState.NodesPlaced
