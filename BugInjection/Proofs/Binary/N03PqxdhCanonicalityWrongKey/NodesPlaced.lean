/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Mutants.Natural.Bug03.Witness
public import BugInjection.Proofs.Binary.N03PqxdhCanonicalityWrongKey.ImplPlaced
public import BugInjection.Proofs.Binary.N03PqxdhCanonicalityWrongKey.Base
public import BugInjection.Proofs.Binary.N03PqxdhCanonicalityWrongKey.CallK0
public import BugInjection.Proofs.Binary.N03PqxdhCanonicalityWrongKey.CallK1
public import BugInjection.Proofs.Binary.N03PqxdhCanonicalityWrongKey.Call0
public import BugInjection.Proofs.Binary.N03PqxdhCanonicalityWrongKey.Call1
public import BugInjection.Proofs.Binary.N03PqxdhCanonicalityWrongKey.Call2
public import GeneratedLean.BugInjectionMutant
public import GeneratedLean.BugInjectionMutantImage
-- `#guard` evaluates at compile time, so it needs the mutant's constants at the meta stage too.
public meta import GeneratedLean.BugInjectionMutant

/-!
Direct-ELF `keygen` implementation premise (`impl_half_elf`) of the security disproof for the
`N03PqxdhCanonicalityWrongKeyCli` witness trace `traceKg` under
`natural-03-pqxdh-canonicality-wrong-key`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.N03PqxdhCanonicalityWrongKey.NodesPlaced

open CryptoVerification.SignalSession (filesOf)
open CryptoVerification.BugInjection (mutantCliElfImage)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.NaturalMutants.Witnesses.N03PqxdhCanonicalityWrongKeyCli (
  keygenSetup traceKg
)
open Symbolic.BugInjection.Disproofs.Impl.N03PqxdhCanonicalityWrongKey.Files (
  n03KgFilesA n03KgFilesB
)

#guard CryptoVerification.BugInjection.mutant == "natural-03-pqxdh-canonicality-wrong-key"

/-- Direct-ELF execution of `mutantCliElfImage` produces `traceKg` under `KeygenFitsPinned`. -/
theorem impl_half_elf :
    (cliCompShapeKeygen mutantCliElfImage).ImplHalf
      (KeygenFitsPinned keygenSetup (filesOf n03KgFilesA) (filesOf n03KgFilesB) mutantCliElfImage)
      mutantCliElfImage traceKg :=
  Symbolic.BugInjection.Disproofs.Impl.N03PqxdhCanonicalityWrongKey.ImplPlaced.impl_half_elf_of_runs
    Symbolic.BugInjection.Disproofs.Impl.N03PqxdhCanonicalityWrongKey.Base.n03Spec_valid
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.N03PqxdhCanonicalityWrongKey.CallK0.n03RunK0 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.N03PqxdhCanonicalityWrongKey.CallK1.n03RunK1 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.N03PqxdhCanonicalityWrongKey.Call0.n03Run0 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.N03PqxdhCanonicalityWrongKey.Call1.n03Run1 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.N03PqxdhCanonicalityWrongKey.Call2.n03Run2 hv)

end Symbolic.BugInjection.Disproofs.Impl.N03PqxdhCanonicalityWrongKey.NodesPlaced
