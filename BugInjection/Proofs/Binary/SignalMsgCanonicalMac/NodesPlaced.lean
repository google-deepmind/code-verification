/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Mutants.Synthetic.Bug13.Witness
public import BugInjection.Proofs.Binary.SignalMsgCanonicalMac.ImplPlaced
public import BugInjection.Proofs.Binary.SignalMsgCanonicalMac.Base
public import BugInjection.Proofs.Binary.SignalMsgCanonicalMac.CallK0
public import BugInjection.Proofs.Binary.SignalMsgCanonicalMac.CallK1
public import BugInjection.Proofs.Binary.SignalMsgCanonicalMac.Call0
public import BugInjection.Proofs.Binary.SignalMsgCanonicalMac.Call1
public import BugInjection.Proofs.Binary.SignalMsgCanonicalMac.Call2
public import BugInjection.Proofs.Binary.SignalMsgCanonicalMac.Call3
public import BugInjection.Proofs.Binary.SignalMsgCanonicalMac.Call4
public import GeneratedLean.BugInjectionMutant
public import GeneratedLean.BugInjectionMutantImage
-- `#guard` evaluates at compile time, so it needs the mutant's constants at the meta stage too.
public meta import GeneratedLean.BugInjectionMutant

/-!
Direct-ELF `keygen` implementation premise (`impl_half_elf`) of the security disproof for the
`SignalMsgCanonicalMacCli` witness trace `traceKg` under `synthetic-signal-msg-canonical-mac`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.SignalMsgCanonicalMac.NodesPlaced

open CryptoVerification.SignalSession (filesOf)
open CryptoVerification.BugInjection (mutantCliElfImage)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.Synthetic.Witnesses.SignalMsgCanonicalMacCli (keygenSetup traceKg)
open Symbolic.BugInjection.Disproofs.Impl.SignalMsgCanonicalMac.Files (smKgFilesA smKgFilesB)

#guard CryptoVerification.BugInjection.mutant == "synthetic-signal-msg-canonical-mac"

/-- Direct-ELF execution of `mutantCliElfImage` produces `traceKg` under `KeygenFitsPinned`. -/
theorem impl_half_elf :
    (cliCompShapeKeygen mutantCliElfImage).ImplHalf
      (KeygenFitsPinned keygenSetup (filesOf smKgFilesA) (filesOf smKgFilesB) mutantCliElfImage)
      mutantCliElfImage traceKg :=
  Symbolic.BugInjection.Disproofs.Impl.SignalMsgCanonicalMac.ImplPlaced.impl_half_elf_of_runs
    Symbolic.BugInjection.Disproofs.Impl.SignalMsgCanonicalMac.Base.smSpec_valid
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.SignalMsgCanonicalMac.CallK0.smRunK0 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.SignalMsgCanonicalMac.CallK1.smRunK1 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.SignalMsgCanonicalMac.Call0.smRun0 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.SignalMsgCanonicalMac.Call1.smRun1 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.SignalMsgCanonicalMac.Call2.smRun2 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.SignalMsgCanonicalMac.Call3.smRun3 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.SignalMsgCanonicalMac.Call4.smRun4 hv)

end Symbolic.BugInjection.Disproofs.Impl.SignalMsgCanonicalMac.NodesPlaced
