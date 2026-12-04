/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Mutants.Synthetic.Bug06.Witness
public import BugInjection.Proofs.Binary.PromotedPrekeyHeaders.ImplPlaced
public import BugInjection.Proofs.Binary.PromotedPrekeyHeaders.Base
public import BugInjection.Proofs.Binary.PromotedPrekeyHeaders.CallK0
public import BugInjection.Proofs.Binary.PromotedPrekeyHeaders.CallK1
public import BugInjection.Proofs.Binary.PromotedPrekeyHeaders.Call0
public import BugInjection.Proofs.Binary.PromotedPrekeyHeaders.Call1
public import BugInjection.Proofs.Binary.PromotedPrekeyHeaders.Call2
public import BugInjection.Proofs.Binary.PromotedPrekeyHeaders.Call3
public import BugInjection.Proofs.Binary.PromotedPrekeyHeaders.Call4
public import GeneratedLean.BugInjectionMutant
public import GeneratedLean.BugInjectionMutantImage
-- `#guard` evaluates at compile time, so it needs the mutant's constants at the meta stage too.
public meta import GeneratedLean.BugInjectionMutant

/-!
Direct-ELF `keygen` implementation premise (`impl_half_elf`) of the security disproof for the
`PromotedPrekeyHeadersCli` witness trace `traceKg` under `synthetic-promoted-prekey-headers`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.PromotedPrekeyHeaders.NodesPlaced

open CryptoVerification.SignalSession (filesOf)
open CryptoVerification.BugInjection (mutantCliElfImage)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.Synthetic.Witnesses.PromotedPrekeyHeadersCli (keygenSetup traceKg)
open Symbolic.BugInjection.Disproofs.Impl.PromotedPrekeyHeaders.Files (pphKgFilesA pphKgFilesB)

#guard CryptoVerification.BugInjection.mutant == "synthetic-promoted-prekey-headers"

/-- Direct-ELF execution of `mutantCliElfImage` produces `traceKg` under `KeygenFitsPinned`. -/
theorem impl_half_elf :
    (cliCompShapeKeygen mutantCliElfImage).ImplHalf
      (KeygenFitsPinned keygenSetup (filesOf pphKgFilesA) (filesOf pphKgFilesB) mutantCliElfImage)
      mutantCliElfImage traceKg :=
  Symbolic.BugInjection.Disproofs.Impl.PromotedPrekeyHeaders.ImplPlaced.impl_half_elf_of_runs
    Symbolic.BugInjection.Disproofs.Impl.PromotedPrekeyHeaders.Base.pphSpec_valid
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.PromotedPrekeyHeaders.CallK0.pphRunK0 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.PromotedPrekeyHeaders.CallK1.pphRunK1 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.PromotedPrekeyHeaders.Call0.pphRun0 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.PromotedPrekeyHeaders.Call1.pphRun1 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.PromotedPrekeyHeaders.Call2.pphRun2 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.PromotedPrekeyHeaders.Call3.pphRun3 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.PromotedPrekeyHeaders.Call4.pphRun4 hv)

end Symbolic.BugInjection.Disproofs.Impl.PromotedPrekeyHeaders.NodesPlaced
