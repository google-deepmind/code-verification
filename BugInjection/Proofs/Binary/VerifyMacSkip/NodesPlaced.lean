/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Mutants.Synthetic.Bug05.Witness
public import BugInjection.Proofs.Binary.VerifyMacSkip.ImplPlaced
public import BugInjection.Proofs.Binary.VerifyMacSkip.Base
public import BugInjection.Proofs.Binary.VerifyMacSkip.CallK0
public import BugInjection.Proofs.Binary.VerifyMacSkip.CallK1
public import BugInjection.Proofs.Binary.VerifyMacSkip.Call0
public import BugInjection.Proofs.Binary.VerifyMacSkip.Call1
public import BugInjection.Proofs.Binary.VerifyMacSkip.Call2
public import GeneratedLean.BugInjectionMutant
public import GeneratedLean.BugInjectionMutantImage
-- `#guard` evaluates at compile time, so it needs the mutant's constants at the meta stage too.
public meta import GeneratedLean.BugInjectionMutant

/-!
Direct-ELF `keygen` implementation premise (`impl_half_elf`) of the security disproof for the
`VerifyMacSkipCli` carrier trace `vmsEventsKg` under `synthetic-verify-mac-skip`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.VerifyMacSkip.NodesPlaced

open CryptoVerification.SignalSession (filesOf)
open CryptoVerification.BugInjection (mutantCliElfImage)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.Synthetic.Witnesses.VerifyMacSkipCli (keygenSetup)
open Symbolic.BugInjection.Disproofs.Impl.VerifyMacSkip.Files (vmsKgFilesA vmsKgFilesB)
open Symbolic.BugInjection.Disproofs.Impl.VerifyMacSkip.ImplPlaced (vmsEventsKg)

#guard CryptoVerification.BugInjection.mutant == "synthetic-verify-mac-skip"

/-- Direct-ELF execution of `mutantCliElfImage` produces `vmsEventsKg` under `KeygenFitsPinned`. -/
theorem impl_half_elf :
    (cliCompShapeKeygen mutantCliElfImage).ImplHalf
      (KeygenFitsPinned keygenSetup (filesOf vmsKgFilesA) (filesOf vmsKgFilesB) mutantCliElfImage)
      mutantCliElfImage vmsEventsKg :=
  Symbolic.BugInjection.Disproofs.Impl.VerifyMacSkip.ImplPlaced.impl_half_elf_of_runs
    Symbolic.BugInjection.Disproofs.Impl.VerifyMacSkip.Base.vmsSpec_valid
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.VerifyMacSkip.CallK0.vmsRunK0 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.VerifyMacSkip.CallK1.vmsRunK1 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.VerifyMacSkip.Call0.vmsRun0 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.VerifyMacSkip.Call1.vmsRun1 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.VerifyMacSkip.Call2.vmsRun2 hv)

end Symbolic.BugInjection.Disproofs.Impl.VerifyMacSkip.NodesPlaced
