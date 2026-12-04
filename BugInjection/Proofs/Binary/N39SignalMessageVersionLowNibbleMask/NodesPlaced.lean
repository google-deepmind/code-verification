/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Mutants.Natural.Bug39.Witness
public import BugInjection.Proofs.Binary.N39SignalMessageVersionLowNibbleMask.ImplPlaced
public import BugInjection.Proofs.Binary.N39SignalMessageVersionLowNibbleMask.Base
public import BugInjection.Proofs.Binary.N39SignalMessageVersionLowNibbleMask.CallK0
public import BugInjection.Proofs.Binary.N39SignalMessageVersionLowNibbleMask.CallK1
public import BugInjection.Proofs.Binary.N39SignalMessageVersionLowNibbleMask.Call0
public import BugInjection.Proofs.Binary.N39SignalMessageVersionLowNibbleMask.Call1
public import BugInjection.Proofs.Binary.N39SignalMessageVersionLowNibbleMask.Call2
public import BugInjection.Proofs.Binary.N39SignalMessageVersionLowNibbleMask.Call3
public import GeneratedLean.BugInjectionMutant
public import GeneratedLean.BugInjectionMutantImage
-- `#guard` evaluates at compile time, so it needs the mutant's constants at the meta stage too.
public meta import GeneratedLean.BugInjectionMutant

/-!
Direct-ELF `keygen` implementation premise (`impl_half_elf`) of the security disproof for the
`N39SignalMessageVersionLowNibbleMaskCli` witness trace `traceKg` under
`natural-39-signal-message-version-low-nibble-mask`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.N39SignalMessageVersionLowNibbleMask.NodesPlaced

open CryptoVerification.SignalSession (filesOf)
open CryptoVerification.BugInjection (mutantCliElfImage)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.NaturalMutants.Witnesses.N39SignalMessageVersionLowNibbleMaskCli (
  keygenSetup traceKg
)
open Symbolic.BugInjection.Disproofs.Impl.N39SignalMessageVersionLowNibbleMask.Files (
  n39KgFilesA n39KgFilesB
)

#guard CryptoVerification.BugInjection.mutant == "natural-39-signal-message-version-low-nibble-mask"

/-- Direct-ELF execution of `mutantCliElfImage` produces `traceKg` under `KeygenFitsPinned`. -/
theorem impl_half_elf :
    (cliCompShapeKeygen mutantCliElfImage).ImplHalf
      (KeygenFitsPinned keygenSetup (filesOf n39KgFilesA) (filesOf n39KgFilesB) mutantCliElfImage)
      mutantCliElfImage traceKg :=
  Symbolic.BugInjection.Disproofs.Impl.N39SignalMessageVersionLowNibbleMask.ImplPlaced.impl_half_elf_of_runs
    Symbolic.BugInjection.Disproofs.Impl.N39SignalMessageVersionLowNibbleMask.Base.n39Spec_valid
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.N39SignalMessageVersionLowNibbleMask.CallK0.n39RunK0 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.N39SignalMessageVersionLowNibbleMask.CallK1.n39RunK1 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.N39SignalMessageVersionLowNibbleMask.Call0.n39Run0 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.N39SignalMessageVersionLowNibbleMask.Call1.n39Run1 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.N39SignalMessageVersionLowNibbleMask.Call2.n39Run2 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.N39SignalMessageVersionLowNibbleMask.Call3.n39Run3 hv)

end Symbolic.BugInjection.Disproofs.Impl.N39SignalMessageVersionLowNibbleMask.NodesPlaced
