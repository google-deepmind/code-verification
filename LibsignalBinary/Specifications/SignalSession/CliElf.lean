/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process

@[expose] public section

set_option autoImplicit false

/-!
# The `libsignal-cli` ELF, built from source

**Trusted: the statement.** `cliElfBytes` is the raw byte sequence of
`.GeneratedLean/cli-elf/libsignal-cli.elf`, read at elaboration time via `file_bytes%`
(`Arm64/Trusted/Process.lean`), which verifies the SHA-256 digest pinned below.

**Where the file comes from.** It is not committed (`.GeneratedLean/` is gitignored).
`scripts/cli-elf-stock --stdbin --build` compiles `third_party/libsignal/libsignal-session` (`-p
libsignal-cli --bin libsignal-cli --target aarch64-unknown-linux-musl`) reproducibly from source
against `libsignal` `v0.105.4` using pinned `rustc` `1.98.1`, its `aarch64-unknown-linux-musl`
`libstd` and single-threaded `self-contained/` CRT objects + `libc.a` (`musl_vmlock_free`), and
stock `rust-lld` (`--no-relax --build-id=none`, ARMv8 hardware AES, SHA-256, SHA-512, SPQR `PMULL`,
and LSE outline-atomics autodetection, zero external trap stubs), with inputs and digests recorded in
`third_party/libsignal/libsignal-session/cli-elf/stock/inputs_stock_stdbin.lock`.
`scripts/cli-elf-stock --stdbin --verify-pin --lean-mod
LibsignalBinary/Specifications/SignalSession/CliElf.lean` checks the built ELF's SHA-256 against the
lock and this module's pin, and `scripts/cli-elf-stock --stdbin --verify` and `--check` check
structural, `.symtab`, zero-stub, and separate-path-depth reproducibility invariants. The Lake
library `CliElfLib` owns this module (listing `.GeneratedLean/cli-elf/libsignal-cli.elf` as an
`input_file`; no default Lake root imports it), so building the binary-level CLI theorems runs
`lake build CliElfLib` after building and verifying the ELF.

**What the pin means.** Anyone can rebuild the ELF from source and compare its SHA-256 with the pin.
The pin is the only place where a byte of the ELF is named. Every address the statement uses comes
directly from the ELF itself (`ElfImage.parse`, `loadState`, and `Obj.lookupUnique` over
`elf.symbols` in `CliBinaryPq.lean`).

## Main definitions

* `cliElfBytes`: the raw bytes of the pinned `libsignal-cli` ELF, the subject of every binary-level
  CLI statement (`CliBinaryPq.lean`, `StatementPqElf.lean`, `ElfBinding.lean`, `Security/Binary.lean`).
-/

namespace CryptoVerification.SignalSession

set_option maxRecDepth 4000000 in
/-- Raw bytes of the static ARM64 `libsignal-cli` ELF (`ET_EXEC`, musl), verified against its
pinned digest by `file_bytes%`. -/
-- noncomputable: Lean's LCNF compiler overflows an 8 MiB stack on ~1M-element file_bytes% List.cons
noncomputable def cliElfBytes : List (BitVec 8) :=
  file_bytes% "../../../.GeneratedLean/cli-elf/libsignal-cli.elf"
    sha256 "43c103ec7e4502ab09b419a385c8bdd779fad72b78e5c07eea50ab55bc60523e"

end CryptoVerification.SignalSession
