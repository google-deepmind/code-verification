/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Mutants.Natural.Bug33.Witness
public import BugInjection.Proofs.Binary.N33PrekeyOmittedOtpkRemoval.ImplPlaced
public import BugInjection.Proofs.Binary.N33PrekeyOmittedOtpkRemoval.Base
public import BugInjection.Proofs.Binary.N33PrekeyOmittedOtpkRemoval.CallK0
public import BugInjection.Proofs.Binary.N33PrekeyOmittedOtpkRemoval.CallK1
public import BugInjection.Proofs.Binary.N33PrekeyOmittedOtpkRemoval.Call0
public import BugInjection.Proofs.Binary.N33PrekeyOmittedOtpkRemoval.Call1
public import BugInjection.Proofs.Binary.N33PrekeyOmittedOtpkRemoval.Call2
public import BugInjection.Proofs.Binary.N33PrekeyOmittedOtpkRemoval.Call3
public import BugInjection.Proofs.Binary.N33PrekeyOmittedOtpkRemoval.Call4
public import BugInjection.Proofs.Binary.N33PrekeyOmittedOtpkRemoval.Call5
public import GeneratedLean.BugInjectionMutant
public import GeneratedLean.BugInjectionMutantImage
-- `#guard` evaluates at compile time, so it needs the mutant's constants at the meta stage too.
public meta import GeneratedLean.BugInjectionMutant

/-!
Direct-ELF `keygen` implementation premise (`impl_half_elf`) of the security disproof for the
`N33PrekeyOmittedOtpkRemovalCli` witness trace `traceKg` under
`natural-33-prekey-omitted-otpk-removal`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.N33PrekeyOmittedOtpkRemoval.NodesPlaced

open CryptoVerification.SignalSession (filesOf)
open CryptoVerification.BugInjection (mutantCliElfImage)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.NaturalMutants.Witnesses.N33PrekeyOmittedOtpkRemovalCli (
  keygenSetup traceKg
)
open Symbolic.BugInjection.Disproofs.Impl.N33PrekeyOmittedOtpkRemoval.Files (
  n33KgFilesA n33KgFilesB
)

#guard CryptoVerification.BugInjection.mutant == "natural-33-prekey-omitted-otpk-removal"

/-- Direct-ELF execution of `mutantCliElfImage` produces `traceKg` under `KeygenFitsPinned`. -/
theorem impl_half_elf :
    (cliCompShapeKeygen mutantCliElfImage).ImplHalf
      (KeygenFitsPinned keygenSetup (filesOf n33KgFilesA) (filesOf n33KgFilesB) mutantCliElfImage)
      mutantCliElfImage traceKg :=
  Symbolic.BugInjection.Disproofs.Impl.N33PrekeyOmittedOtpkRemoval.ImplPlaced.impl_half_elf_of_runs
    Symbolic.BugInjection.Disproofs.Impl.N33PrekeyOmittedOtpkRemoval.Base.n33Spec_valid
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.N33PrekeyOmittedOtpkRemoval.CallK0.n33RunK0 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.N33PrekeyOmittedOtpkRemoval.CallK1.n33RunK1 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.N33PrekeyOmittedOtpkRemoval.Call0.n33Run0 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.N33PrekeyOmittedOtpkRemoval.Call1.n33Run1 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.N33PrekeyOmittedOtpkRemoval.Call2.n33Run2 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.N33PrekeyOmittedOtpkRemoval.Call3.n33Run3 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.N33PrekeyOmittedOtpkRemoval.Call4.n33Run4 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.N33PrekeyOmittedOtpkRemoval.Call5.n33Run5 hv)

end Symbolic.BugInjection.Disproofs.Impl.N33PrekeyOmittedOtpkRemoval.NodesPlaced
