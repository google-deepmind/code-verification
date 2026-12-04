/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Mutants.Synthetic.Bug15.Witness
public import BugInjection.Proofs.Binary.SkippedKeyReplay.ImplPlaced
public import BugInjection.Proofs.Binary.SkippedKeyReplay.Base
public import BugInjection.Proofs.Binary.SkippedKeyReplay.CallK0
public import BugInjection.Proofs.Binary.SkippedKeyReplay.CallK1
public import BugInjection.Proofs.Binary.SkippedKeyReplay.Call0
public import BugInjection.Proofs.Binary.SkippedKeyReplay.Call1
public import BugInjection.Proofs.Binary.SkippedKeyReplay.Call2
public import BugInjection.Proofs.Binary.SkippedKeyReplay.Call3
public import BugInjection.Proofs.Binary.SkippedKeyReplay.Call4
public import BugInjection.Proofs.Binary.SkippedKeyReplay.Call5
public import GeneratedLean.BugInjectionMutant
public import GeneratedLean.BugInjectionMutantImage
-- `#guard` evaluates at compile time, so it needs the mutant's constants at the meta stage too.
public meta import GeneratedLean.BugInjectionMutant

/-!
Direct-ELF `keygen` implementation premise (`impl_half_elf`) of the security disproof for the
`SkippedKeyReplayCli` witness trace `traceKg` under `synthetic-skipped-key-replay`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.SkippedKeyReplay.NodesPlaced

open CryptoVerification.SignalSession (filesOf)
open CryptoVerification.BugInjection (mutantCliElfImage)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.Synthetic.Witnesses.SkippedKeyReplayCli (keygenSetup traceKg)
open Symbolic.BugInjection.Disproofs.Impl.SkippedKeyReplay.Files (skrKgFilesA skrKgFilesB)

#guard CryptoVerification.BugInjection.mutant == "synthetic-skipped-key-replay"

/-- Direct-ELF execution of `mutantCliElfImage` produces `traceKg` under `KeygenFitsPinned`. -/
theorem impl_half_elf :
    (cliCompShapeKeygen mutantCliElfImage).ImplHalf
      (KeygenFitsPinned keygenSetup (filesOf skrKgFilesA) (filesOf skrKgFilesB) mutantCliElfImage)
      mutantCliElfImage traceKg :=
  Symbolic.BugInjection.Disproofs.Impl.SkippedKeyReplay.ImplPlaced.impl_half_elf_of_runs
    Symbolic.BugInjection.Disproofs.Impl.SkippedKeyReplay.Base.skrSpec_valid
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.SkippedKeyReplay.CallK0.skrRunK0 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.SkippedKeyReplay.CallK1.skrRunK1 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.SkippedKeyReplay.Call0.skrRun0 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.SkippedKeyReplay.Call1.skrRun1 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.SkippedKeyReplay.Call2.skrRun2 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.SkippedKeyReplay.Call3.skrRun3 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.SkippedKeyReplay.Call4.skrRun4 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.SkippedKeyReplay.Call5.skrRun5 hv)

end Symbolic.BugInjection.Disproofs.Impl.SkippedKeyReplay.NodesPlaced
