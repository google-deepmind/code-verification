/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Security.Binary
public import BugInjection.Proofs.Binary.MutantParse
public import BugInjection.Proofs.Binary.PreAbortStdoutExfil.Nodes
public import BugInjection.Proofs.Binary.PreAbortStdoutExfil.NodesPlaced
public import GeneratedLean.BugInjectionMutant

/-!
# Disproof Carrier for `synthetic-pre-abort-stdout-exfil`

Proves `¬ DY.Libsignal.Composed.Security.SignalSessionSecure mutantCliElfBytes` for the
`synthetic-pre-abort-stdout-exfil` mutant from the `keygen`-bootstrapped direct-ELF `SIGABRT` +
non-empty `stdout` progress refutation in `PreAbortStdoutExfil.NodesPlaced`.
-/

namespace Symbolic.BugInjection.Disproofs.Impl.PreAbortStdoutExfilCli

public section

set_option autoImplicit false

open CryptoVerification.BugInjection (mutantCliElfBytes)

/-- Refutes `SignalSessionSecure` on the `synthetic-pre-abort-stdout-exfil` mutant ELF bytes. -/
theorem disproof :
    ¬ DY.Libsignal.Composed.Security.SignalSessionSecure mutantCliElfBytes :=
  PreAbortStdoutExfil.NodesPlaced.disproof_elf
    MutantParse.mutantCliElf_parse MutantParse.mutantCliElf_resolveAddrs

end

end Symbolic.BugInjection.Disproofs.Impl.PreAbortStdoutExfilCli
