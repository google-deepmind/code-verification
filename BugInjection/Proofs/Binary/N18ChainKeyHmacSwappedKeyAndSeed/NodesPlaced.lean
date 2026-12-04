/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Mutants.Natural.Bug18.Witness
public import BugInjection.Proofs.Binary.N18ChainKeyHmacSwappedKeyAndSeed.ImplPlaced
public import BugInjection.Proofs.Binary.N18ChainKeyHmacSwappedKeyAndSeed.Base
public import BugInjection.Proofs.Binary.N18ChainKeyHmacSwappedKeyAndSeed.CallK0
public import BugInjection.Proofs.Binary.N18ChainKeyHmacSwappedKeyAndSeed.CallK1
public import BugInjection.Proofs.Binary.N18ChainKeyHmacSwappedKeyAndSeed.Call0
public import BugInjection.Proofs.Binary.N18ChainKeyHmacSwappedKeyAndSeed.Call1
public import GeneratedLean.BugInjectionMutant
public import GeneratedLean.BugInjectionMutantImage
-- `#guard` evaluates at compile time, so it needs the mutant's constants at the meta stage too.
public meta import GeneratedLean.BugInjectionMutant

/-!
Direct-ELF `keygen` implementation premise (`impl_half_elf`) of the security disproof for the
`N18ChainKeyHmacSwappedKeyAndSeedCli` witness trace `traceKg` under
`natural-18-chain-key-hmac-swapped-key-and-seed`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.N18ChainKeyHmacSwappedKeyAndSeed.NodesPlaced

open CryptoVerification.SignalSession (filesOf)
open CryptoVerification.BugInjection (mutantCliElfImage)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.NaturalMutants.Witnesses.N18ChainKeyHmacSwappedKeyAndSeedCli (
  keygenSetup traceKg
)
open Symbolic.BugInjection.Disproofs.Impl.N18ChainKeyHmacSwappedKeyAndSeed.Files (
  n18KgFilesA n18KgFilesB
)

#guard CryptoVerification.BugInjection.mutant == "natural-18-chain-key-hmac-swapped-key-and-seed"

/-- Direct-ELF execution of `mutantCliElfImage` produces `traceKg` under `KeygenFitsPinned`. -/
theorem impl_half_elf :
    (cliCompShapeKeygen mutantCliElfImage).ImplHalf
      (KeygenFitsPinned keygenSetup (filesOf n18KgFilesA) (filesOf n18KgFilesB) mutantCliElfImage)
      mutantCliElfImage traceKg :=
  Symbolic.BugInjection.Disproofs.Impl.N18ChainKeyHmacSwappedKeyAndSeed.ImplPlaced.impl_half_elf_of_runs
    Symbolic.BugInjection.Disproofs.Impl.N18ChainKeyHmacSwappedKeyAndSeed.Base.n18Spec_valid
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.N18ChainKeyHmacSwappedKeyAndSeed.CallK0.n18RunK0 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.N18ChainKeyHmacSwappedKeyAndSeed.CallK1.n18RunK1 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.N18ChainKeyHmacSwappedKeyAndSeed.Call0.n18Run0 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.N18ChainKeyHmacSwappedKeyAndSeed.Call1.n18Run1 hv)

end Symbolic.BugInjection.Disproofs.Impl.N18ChainKeyHmacSwappedKeyAndSeed.NodesPlaced
