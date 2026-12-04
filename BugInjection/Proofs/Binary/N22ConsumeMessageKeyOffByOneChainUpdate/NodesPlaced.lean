/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Mutants.Natural.Bug22.Witness
public import BugInjection.Proofs.Binary.N22ConsumeMessageKeyOffByOneChainUpdate.ImplPlaced
public import BugInjection.Proofs.Binary.N22ConsumeMessageKeyOffByOneChainUpdate.Base
public import BugInjection.Proofs.Binary.N22ConsumeMessageKeyOffByOneChainUpdate.CallK0
public import BugInjection.Proofs.Binary.N22ConsumeMessageKeyOffByOneChainUpdate.CallK1
public import BugInjection.Proofs.Binary.N22ConsumeMessageKeyOffByOneChainUpdate.Call0
public import BugInjection.Proofs.Binary.N22ConsumeMessageKeyOffByOneChainUpdate.Call1
public import BugInjection.Proofs.Binary.N22ConsumeMessageKeyOffByOneChainUpdate.Call2
public import BugInjection.Proofs.Binary.N22ConsumeMessageKeyOffByOneChainUpdate.Call3
public import GeneratedLean.BugInjectionMutant
public import GeneratedLean.BugInjectionMutantImage
-- `#guard` evaluates at compile time, so it needs the mutant's constants at the meta stage too.
public meta import GeneratedLean.BugInjectionMutant

/-!
Direct-ELF `keygen` implementation premise (`impl_half_elf`) of the security disproof for the
`N22ConsumeMessageKeyOffByOneChainUpdateCli` witness trace `traceKg` under
`natural-22-consume-message-key-off-by-one-chain-update`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.N22ConsumeMessageKeyOffByOneChainUpdate.NodesPlaced

open CryptoVerification.SignalSession (filesOf)
open CryptoVerification.BugInjection (mutantCliElfImage)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.NaturalMutants.Witnesses.N22ConsumeMessageKeyOffByOneChainUpdateCli (
  keygenSetup traceKg
)
open Symbolic.BugInjection.Disproofs.Impl.N22ConsumeMessageKeyOffByOneChainUpdate.Files (
  n22KgFilesA n22KgFilesB
)

#guard CryptoVerification.BugInjection.mutant == "natural-22-consume-message-key-off-by-one-chain-update"

/-- Direct-ELF execution of `mutantCliElfImage` produces `traceKg` under `KeygenFitsPinned`. -/
theorem impl_half_elf :
    (cliCompShapeKeygen mutantCliElfImage).ImplHalf
      (KeygenFitsPinned keygenSetup (filesOf n22KgFilesA) (filesOf n22KgFilesB) mutantCliElfImage)
      mutantCliElfImage traceKg :=
  Symbolic.BugInjection.Disproofs.Impl.N22ConsumeMessageKeyOffByOneChainUpdate.ImplPlaced.impl_half_elf_of_runs
    Symbolic.BugInjection.Disproofs.Impl.N22ConsumeMessageKeyOffByOneChainUpdate.Base.n22Spec_valid
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.N22ConsumeMessageKeyOffByOneChainUpdate.CallK0.n22RunK0 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.N22ConsumeMessageKeyOffByOneChainUpdate.CallK1.n22RunK1 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.N22ConsumeMessageKeyOffByOneChainUpdate.Call0.n22Run0 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.N22ConsumeMessageKeyOffByOneChainUpdate.Call1.n22Run1 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.N22ConsumeMessageKeyOffByOneChainUpdate.Call2.n22Run2 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.N22ConsumeMessageKeyOffByOneChainUpdate.Call3.n22Run3 hv)

end Symbolic.BugInjection.Disproofs.Impl.N22ConsumeMessageKeyOffByOneChainUpdate.NodesPlaced
