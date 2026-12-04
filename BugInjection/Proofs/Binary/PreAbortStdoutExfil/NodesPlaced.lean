/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Security.Binary
public import BugInjection.Proofs.Spec.CliExec.AbortNonEmptyStdoutSound
public import BugInjection.Proofs.Binary.PreAbortStdoutExfil.ImplPlaced
public import BugInjection.Proofs.Binary.PreAbortStdoutExfil.Base
public import BugInjection.Proofs.Binary.PreAbortStdoutExfil.CallK0
public import BugInjection.Proofs.Binary.PreAbortStdoutExfil.CallK1
public import BugInjection.Proofs.Binary.PreAbortStdoutExfil.Call0
public import BugInjection.Proofs.Binary.PreAbortStdoutExfil.Call1
public import GeneratedLean.BugInjectionMutant
public import GeneratedLean.BugInjectionMutantImage
-- `#guard` evaluates at compile time, so it needs the mutant's constants at the meta stage too.
public meta import GeneratedLean.BugInjectionMutant
meta import LibsignalBinary.Proofs.Common.RflKernel

/-!
Direct-ELF `keygen` disproof wiring (`disproof_elf`) for `PreAbortStdoutExfilCli` under
`synthetic-pre-abort-stdout-exfil`, checking `paSampleNttAddrs` against `.symtab`-resolved
`mutantCliElfAddrs` and feeding `Base.paSpec_valid`, `CallK0.paRunK0`, `CallK1.paRunK1`,
`Call0.paRun0`, and `Call1.paRun1` into `ImplPlaced.disproof_of_runs`.
-/

namespace Symbolic.BugInjection.Disproofs.Impl.PreAbortStdoutExfil.NodesPlaced

public section

set_option autoImplicit false

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (resolveCliElfAddrs)
open CryptoVerification.BugInjection (mutantCliElfBytes mutantCliElfImage mutantCliElfAddrs)
open Symbolic.BugInjection.Proofs.CliExec.AbortNonEmptyStdoutSound (SampleNttAddrsMatch)
open Symbolic.BugInjection.Disproofs.Impl.PreAbortStdoutExfil.Files (paSampleNttAddrs)

#guard CryptoVerification.BugInjection.mutant == "synthetic-pre-abort-stdout-exfil"

/-- Verifies the 5 concrete `SampleNTT` entry-point VAs in `paSampleNttAddrs` against the
`.symtab`-resolved `mutantCliElfAddrs`. -/
theorem paSampleNttAddrs_match : SampleNttAddrsMatch mutantCliElfAddrs paSampleNttAddrs :=
  ⟨by rfl_kernel, by rfl_kernel, by rfl_kernel, by rfl_kernel, by rfl_kernel⟩

/-- Direct-ELF refutation of `SignalSessionSecure mutantCliElfBytes` via `CallK0`/`CallK1`
(`keygen`), `Call0` (`init`, `exited 0`), and `Call1` (`send`, `SIGABRT` with 1,905 non-empty
`stdout` bytes, avoiding all stuck `SampleNTT` seeds). -/
theorem disproof_elf
    (hparse : ElfImage.parse mutantCliElfBytes = .ok mutantCliElfImage)
    (hres : resolveCliElfAddrs mutantCliElfBytes mutantCliElfImage = .ok mutantCliElfAddrs) :
    ¬ DY.Libsignal.Composed.Security.SignalSessionSecure mutantCliElfBytes :=
  Symbolic.BugInjection.Disproofs.Impl.PreAbortStdoutExfil.ImplPlaced.disproof_of_runs
    hparse hres
    Symbolic.BugInjection.Disproofs.Impl.PreAbortStdoutExfil.Base.paSpec_valid
    paSampleNttAddrs_match
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.PreAbortStdoutExfil.CallK0.paRunK0 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.PreAbortStdoutExfil.CallK1.paRunK1 hv)
    (fun hv => Symbolic.BugInjection.Disproofs.Impl.PreAbortStdoutExfil.Call0.paRun0 hv)
    (fun hv hsntt => Symbolic.BugInjection.Disproofs.Impl.PreAbortStdoutExfil.Call1.paRun1 hv hsntt)

end

end Symbolic.BugInjection.Disproofs.Impl.PreAbortStdoutExfil.NodesPlaced
