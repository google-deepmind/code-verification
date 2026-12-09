/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process.Loader

/-!
# Spec-Free CLI Input Bundle (`FastCliInputs`)

Lightweight `Arm64`-only counterpart of `CryptoVerification.SignalSession.Inputs` and
`cliProcessInputs`, allowing per-bug `FastInputs.lean` and generated checkpoint chunks
(`Call*/C*.lean`) to construct `Arm64.Process.ProcessInputs` without importing
`LibsignalBinary.Specifications.*`.
-/

namespace Symbolic.BugInjection.Proofs.CliExec.FastCliInputs

public section

set_option autoImplicit false

open Arm64.Process (ProcessInputs bytesOfString)

/-- Spec-free counterpart of `CryptoVerification.SignalSession.Inputs`, storing the arguments after
`argv[0]`, initial directories, initial regular files, and `stdin` bytes. -/
structure FastCliInputs where
  argv  : List String
  dirs  : List String
  files : List (String × List (BitVec 8))
  stdin : List (BitVec 8)

/-- ARMv8.2-A `AT_HWCAP` baseline (`FP | ASIMD | AES | PMULL | SHA1 | SHA2 | CRC32 | ATOMICS |
CPUID | ASIMDRDM | DCPOP | SHA3 | SHA512 = 0x2319fb`) matching
`CryptoVerification.SignalSession.processInputs`. -/
@[expose] def cliHwcap : BitVec 64 :=
  (1#64 <<< 0) ||| (1#64 <<< 1) ||| (1#64 <<< 3) ||| (1#64 <<< 4) |||
  (1#64 <<< 5) ||| (1#64 <<< 6) ||| (1#64 <<< 7) ||| (1#64 <<< 8) |||
  (1#64 <<< 11) ||| (1#64 <<< 12) ||| (1#64 <<< 16) ||| (1#64 <<< 17) |||
  (1#64 <<< 21)

/-- Convert `FastCliInputs` to `Arm64.Process.ProcessInputs` with `argv[0] = "libsignal-cli"`,
an 8 MiB stack, and `cliHwcap`. Definitionally equal to `cliProcessInputs` via
`PlacedExecSpec.cliProcessInputs_toCliInputs`. -/
@[expose] def FastCliInputs.toProcessInputs (i : FastCliInputs) : ProcessInputs :=
  { argv := ("libsignal-cli" :: i.argv).map bytesOfString
    stdin := i.stdin
    files := i.files
    dirs := i.dirs
    init := { stackSize := 8388608, auxv := { hwcap := cliHwcap } } }

end

end Symbolic.BugInjection.Proofs.CliExec.FastCliInputs
