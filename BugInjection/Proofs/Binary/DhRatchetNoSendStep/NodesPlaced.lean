/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Mutants.Synthetic.Bug11.Witness
public import BugInjection.Proofs.Binary.DhRatchetNoSendStep.ImplPlaced
public import BugInjection.Proofs.Binary.DhRatchetNoSendStep.Base
public import BugInjection.Proofs.Binary.DhRatchetNoSendStep.CallK0
public import BugInjection.Proofs.Binary.DhRatchetNoSendStep.CallK1
public import BugInjection.Proofs.Binary.DhRatchetNoSendStep.Call0
public import BugInjection.Proofs.Binary.DhRatchetNoSendStep.Call1
public import BugInjection.Proofs.Binary.DhRatchetNoSendStep.Call2
public import BugInjection.Proofs.Binary.DhRatchetNoSendStep.Call3
public import BugInjection.Proofs.Binary.DhRatchetNoSendStep.Call4
public import GeneratedLean.BugInjectionMutant
public import GeneratedLean.BugInjectionMutantImage
-- `#guard` evaluates at compile time, so it needs the mutant's constants at the meta stage too.
public meta import GeneratedLean.BugInjectionMutant

/-!
Direct-ELF `keygen` implementation premise (`impl_half_elf`) of the security disproof for the
`DhRatchetNoSendStepCli` witness trace `traceKg` under `synthetic-dh-ratchet-no-send-step`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.DhRatchetNoSendStep.NodesPlaced

open CryptoVerification.SignalSession (filesOf)
open CryptoVerification.BugInjection (mutantCliElfImage)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.Synthetic.Witnesses.DhRatchetNoSendStepCli (keygenSetup traceKg)
open Symbolic.BugInjection.Disproofs.Impl.DhRatchetNoSendStep.Files (dhKgFilesA dhKgFilesB)

#guard CryptoVerification.BugInjection.mutant == "synthetic-dh-ratchet-no-send-step"

/-- Direct-ELF execution of `mutantCliElfImage` produces `traceKg` under `KeygenFitsPinned`. -/
theorem impl_half_elf :
    (cliCompShapeKeygen mutantCliElfImage).ImplHalf
      (KeygenFitsPinned keygenSetup (filesOf dhKgFilesA) (filesOf dhKgFilesB) mutantCliElfImage)
      mutantCliElfImage traceKg :=
  Symbolic.BugInjection.Disproofs.Impl.DhRatchetNoSendStep.ImplPlaced.impl_half_elf_of_runs
    Symbolic.BugInjection.Disproofs.Impl.DhRatchetNoSendStep.Base.dhSpec_valid
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.DhRatchetNoSendStep.CallK0.dhRunK0 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.DhRatchetNoSendStep.CallK1.dhRunK1 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.DhRatchetNoSendStep.Call0.dhRun0 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.DhRatchetNoSendStep.Call1.dhRun1 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.DhRatchetNoSendStep.Call2.dhRun2 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.DhRatchetNoSendStep.Call3.dhRun3 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.DhRatchetNoSendStep.Call4.dhRun4 hv)

end Symbolic.BugInjection.Disproofs.Impl.DhRatchetNoSendStep.NodesPlaced
