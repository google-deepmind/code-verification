/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Mutants.Natural.Bug25.Witness
public import BugInjection.Proofs.Binary.N25SignalMessageMacOmitsVersionByte.ImplPlaced
public import BugInjection.Proofs.Binary.N25SignalMessageMacOmitsVersionByte.Base
public import BugInjection.Proofs.Binary.N25SignalMessageMacOmitsVersionByte.CallK0
public import BugInjection.Proofs.Binary.N25SignalMessageMacOmitsVersionByte.CallK1
public import BugInjection.Proofs.Binary.N25SignalMessageMacOmitsVersionByte.Call0
public import BugInjection.Proofs.Binary.N25SignalMessageMacOmitsVersionByte.Call1
public import GeneratedLean.BugInjectionMutant
public import GeneratedLean.BugInjectionMutantImage
-- `#guard` evaluates at compile time, so it needs the mutant's constants at the meta stage too.
public meta import GeneratedLean.BugInjectionMutant

/-!
Direct-ELF `keygen` implementation premise (`impl_half_elf`) of the security disproof for the
`N25SignalMessageMacOmitsVersionByteCli` witness trace `traceKg` under
`natural-25-signal-message-mac-omits-version-byte`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.N25SignalMessageMacOmitsVersionByte.NodesPlaced

open CryptoVerification.SignalSession (filesOf)
open CryptoVerification.BugInjection (mutantCliElfImage)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.NaturalMutants.Witnesses.N25SignalMessageMacOmitsVersionByteCli (
  keygenSetup traceKg
)
open Symbolic.BugInjection.Disproofs.Impl.N25SignalMessageMacOmitsVersionByte.Files (
  n25KgFilesA n25KgFilesB
)

#guard CryptoVerification.BugInjection.mutant == "natural-25-signal-message-mac-omits-version-byte"

/-- Direct-ELF execution of `mutantCliElfImage` produces `traceKg` under `KeygenFitsPinned`. -/
theorem impl_half_elf :
    (cliCompShapeKeygen mutantCliElfImage).ImplHalf
      (KeygenFitsPinned keygenSetup (filesOf n25KgFilesA) (filesOf n25KgFilesB) mutantCliElfImage)
      mutantCliElfImage traceKg :=
  Symbolic.BugInjection.Disproofs.Impl.N25SignalMessageMacOmitsVersionByte.ImplPlaced.impl_half_elf_of_runs
    Symbolic.BugInjection.Disproofs.Impl.N25SignalMessageMacOmitsVersionByte.Base.n25Spec_valid
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.N25SignalMessageMacOmitsVersionByte.CallK0.n25RunK0 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.N25SignalMessageMacOmitsVersionByte.CallK1.n25RunK1 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.N25SignalMessageMacOmitsVersionByte.Call0.n25Run0 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.N25SignalMessageMacOmitsVersionByte.Call1.n25Run1 hv)

end Symbolic.BugInjection.Disproofs.Impl.N25SignalMessageMacOmitsVersionByte.NodesPlaced
