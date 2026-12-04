/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Mutants.Synthetic.Bug03.Witness
public import BugInjection.Proofs.Binary.RecvChainPrivRetained.ImplPlaced
public import BugInjection.Proofs.Binary.RecvChainPrivRetained.Base
public import BugInjection.Proofs.Binary.RecvChainPrivRetained.CallK0
public import BugInjection.Proofs.Binary.RecvChainPrivRetained.CallK1
public import BugInjection.Proofs.Binary.RecvChainPrivRetained.Call0
public import BugInjection.Proofs.Binary.RecvChainPrivRetained.Call1
public import BugInjection.Proofs.Binary.RecvChainPrivRetained.Call2
public import BugInjection.Proofs.Binary.RecvChainPrivRetained.Call3
public import BugInjection.Proofs.Binary.RecvChainPrivRetained.Call4
public import BugInjection.Proofs.Binary.RecvChainPrivRetained.Call5
public import GeneratedLean.BugInjectionMutant
public import GeneratedLean.BugInjectionMutantImage
-- `#guard` evaluates at compile time, so it needs the mutant's constants at the meta stage too.
public meta import GeneratedLean.BugInjectionMutant

/-!
Direct-ELF `keygen` implementation premise (`impl_half_elf`) of the security disproof for the
`RecvChainPrivRetainedCli` carrier trace `rcprEventsKg` under `synthetic-recv-chain-priv-retained`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.RecvChainPrivRetained.NodesPlaced

open CryptoVerification.SignalSession (filesOf)
open CryptoVerification.BugInjection (mutantCliElfImage)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.Synthetic.Witnesses.RecvChainPrivRetainedCli (keygenSetup)
open Symbolic.BugInjection.Disproofs.Impl.RecvChainPrivRetained.Files (
  rcprKgFilesA rcprKgFilesB
)
open Symbolic.BugInjection.Disproofs.Impl.RecvChainPrivRetained.ImplPlaced (rcprEventsKg)

#guard CryptoVerification.BugInjection.mutant == "synthetic-recv-chain-priv-retained"

/-- Direct-ELF execution of `mutantCliElfImage` produces `rcprEventsKg` under `KeygenFitsPinned`. -/
theorem impl_half_elf :
    (cliCompShapeKeygen mutantCliElfImage).ImplHalf
      (KeygenFitsPinned keygenSetup (filesOf rcprKgFilesA) (filesOf rcprKgFilesB) mutantCliElfImage)
      mutantCliElfImage rcprEventsKg :=
  Symbolic.BugInjection.Disproofs.Impl.RecvChainPrivRetained.ImplPlaced.impl_half_elf_of_runs
    Symbolic.BugInjection.Disproofs.Impl.RecvChainPrivRetained.Base.rcprSpec_valid
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.RecvChainPrivRetained.CallK0.rcprRunK0 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.RecvChainPrivRetained.CallK1.rcprRunK1 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.RecvChainPrivRetained.Call0.rcprRun0 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.RecvChainPrivRetained.Call1.rcprRun1 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.RecvChainPrivRetained.Call2.rcprRun2 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.RecvChainPrivRetained.Call3.rcprRun3 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.RecvChainPrivRetained.Call4.rcprRun4 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.RecvChainPrivRetained.Call5.rcprRun5 hv)

end Symbolic.BugInjection.Disproofs.Impl.RecvChainPrivRetained.NodesPlaced
