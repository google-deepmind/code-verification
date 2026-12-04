/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Mutants.Synthetic.Bug17.Witness
public import BugInjection.Proofs.Spec.SyntheticPreAbortStdoutExfil.Top
public import GeneratedLean.BugInjectionMutant
-- `#guard` evaluates at compile time, so it needs the mutant's constants at the meta stage too.
public meta import GeneratedLean.BugInjectionMutant

/-!
Machine-free specification anchor for `PreAbortStdoutExfilCli` under
`synthetic-pre-abort-stdout-exfil`.

Unlike the trace-level disproofs that refute `SpecHalf`, `synthetic-pre-abort-stdout-exfil` violates
the `CliElfProgress` conjunct of `SignalSessionSecure` (Call 1 aborts via `SIGABRT`
after writing 1,905 non-empty bytes to `stdout`, so `cliRunElf elf addrs i = none` while
`¬ CliReachesSampleNttStuckElf`). The companion direct-ELF disproof module is
`NodesPlaced.disproof_elf`.
-/

namespace Symbolic.BugInjection.Disproofs.Impl.PreAbortStdoutExfil.Nodes

public section

set_option autoImplicit false

#guard CryptoVerification.BugInjection.mutant == "synthetic-pre-abort-stdout-exfil"

/-- Re-exports the machine-free regression guard from frozen `Top.lean`: weakening
`OutcomeMatchesProcess .aborted` to ignore `out.stdout = []` would allow `trace` to satisfy all
security queries under genuine FIPS 180-4 SHA-256 and FIPS 197 AES-256. -/
theorem not_spec_half_if_aborted_ignores_stdout :
    ¬ Symbolic.BugInjection.cliCompShape.SpecHalf
        Symbolic.BugInjection.Synthetic.Witnesses.PreAbortStdoutExfilCli.fits
        Symbolic.BugInjection.Synthetic.Witnesses.PreAbortStdoutExfilCli.trace :=
  Symbolic.BugInjection.Proofs.SyntheticPreAbortStdoutExfil.Top.not_spec_half_if_aborted_ignores_stdout

end

end Symbolic.BugInjection.Disproofs.Impl.PreAbortStdoutExfil.Nodes
