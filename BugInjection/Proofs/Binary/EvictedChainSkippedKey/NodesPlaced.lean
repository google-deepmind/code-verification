/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Mutants.Synthetic.Bug08.Witness
public import BugInjection.Proofs.Binary.EvictedChainSkippedKey.ImplPlaced
public import BugInjection.Proofs.Binary.EvictedChainSkippedKey.Base
public import BugInjection.Proofs.Binary.EvictedChainSkippedKey.CallK0
public import BugInjection.Proofs.Binary.EvictedChainSkippedKey.CallK1
public import BugInjection.Proofs.Binary.EvictedChainSkippedKey.Call0
public import BugInjection.Proofs.Binary.EvictedChainSkippedKey.Call1
public import BugInjection.Proofs.Binary.EvictedChainSkippedKey.Call2
public import BugInjection.Proofs.Binary.EvictedChainSkippedKey.Call3
public import BugInjection.Proofs.Binary.EvictedChainSkippedKey.Call4
public import BugInjection.Proofs.Binary.EvictedChainSkippedKey.Call5
public import BugInjection.Proofs.Binary.EvictedChainSkippedKey.Call6
public import BugInjection.Proofs.Binary.EvictedChainSkippedKey.Call7
public import BugInjection.Proofs.Binary.EvictedChainSkippedKey.Call8
public import BugInjection.Proofs.Binary.EvictedChainSkippedKey.Call9
public import BugInjection.Proofs.Binary.EvictedChainSkippedKey.Call10
public import BugInjection.Proofs.Binary.EvictedChainSkippedKey.Call11
public import BugInjection.Proofs.Binary.EvictedChainSkippedKey.Call12
public import BugInjection.Proofs.Binary.EvictedChainSkippedKey.Call13
public import BugInjection.Proofs.Binary.EvictedChainSkippedKey.Call14
public import BugInjection.Proofs.Binary.EvictedChainSkippedKey.Call15
public import BugInjection.Proofs.Binary.EvictedChainSkippedKey.Call16
public import BugInjection.Proofs.Binary.EvictedChainSkippedKey.Call17
public import BugInjection.Proofs.Binary.EvictedChainSkippedKey.Call18
public import BugInjection.Proofs.Binary.EvictedChainSkippedKey.Call19
public import BugInjection.Proofs.Binary.EvictedChainSkippedKey.Call20
public import BugInjection.Proofs.Binary.EvictedChainSkippedKey.Call21
public import BugInjection.Proofs.Binary.EvictedChainSkippedKey.Call22
public import BugInjection.Proofs.Binary.EvictedChainSkippedKey.Call23
public import BugInjection.Proofs.Binary.EvictedChainSkippedKey.Call24
public import GeneratedLean.BugInjectionMutant
public import GeneratedLean.BugInjectionMutantImage
-- `#guard` evaluates at compile time, so it needs the mutant's constants at the meta stage too.
public meta import GeneratedLean.BugInjectionMutant

/-!
Direct-ELF `keygen` implementation premise (`impl_half_elf`) of the security disproof for the
`EvictedChainSkippedKeyCli` witness trace `traceKg` under `synthetic-evicted-chain-skipped-key`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.NodesPlaced

open CryptoVerification.SignalSession (filesOf)
open CryptoVerification.BugInjection (mutantCliElfImage)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.Synthetic.Witnesses.EvictedChainSkippedKeyCli (keygenSetup traceKg)
open Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.Files (evKgFilesA evKgFilesB)

#guard CryptoVerification.BugInjection.mutant == "synthetic-evicted-chain-skipped-key"

/-- Direct-ELF execution of `mutantCliElfImage` produces `traceKg` under `KeygenFitsPinned`. -/
theorem impl_half_elf :
    (cliCompShapeKeygen mutantCliElfImage).ImplHalf
      (KeygenFitsPinned keygenSetup (filesOf evKgFilesA) (filesOf evKgFilesB) mutantCliElfImage)
      mutantCliElfImage traceKg :=
  Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.ImplPlaced.impl_half_elf_of_runs
    Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.Base.evSpec_valid
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.CallK0.evRunK0 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.CallK1.evRunK1 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.Call0.evRun0 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.Call1.evRun1 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.Call2.evRun2 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.Call3.evRun3 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.Call4.evRun4 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.Call5.evRun5 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.Call6.evRun6 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.Call7.evRun7 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.Call8.evRun8 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.Call9.evRun9 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.Call10.evRun10 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.Call11.evRun11 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.Call12.evRun12 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.Call13.evRun13 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.Call14.evRun14 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.Call15.evRun15 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.Call16.evRun16 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.Call17.evRun17 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.Call18.evRun18 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.Call19.evRun19 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.Call20.evRun20 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.Call21.evRun21 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.Call22.evRun22 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.Call23.evRun23 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.Call24.evRun24 hv)

end Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.NodesPlaced
