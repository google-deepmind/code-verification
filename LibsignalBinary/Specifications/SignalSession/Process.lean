/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process.Loader

@[expose] public section

set_option autoImplicit false

/-!
# Whole-process inputs of a static ELF process

**Trusted: definitions used by the statement.** See `Computational/docs/TRUSTED_BASE.md`.
`processInputs` is used by the binary-level CLI statements via `CliProcess.lean`.

`processInputs` constructs `Arm64.Process.ProcessInputs` with ASCII `argv` (`"libsignal-cli" :: cmd.argv`),
`stdin` on file descriptor 0, canonical working-directory-relative `files` and `dirs` (the CLI never
creates directories), an 8 MiB stack topped at `0x7fff_ffff_0000` (matching engine `defaultStackSize`,
DEV-CLI7), `AT_HWCAP = 0x2319fb` (`FP | ASIMD | AES | PMULL | SHA1 | SHA2 | CRC32 | ATOMICS | CPUID |
ASIMDRDM | DCPOP | SHA3 | SHA512`, enabling ARMv8.2-A hardware AES, SHA-256, SHA-512, SPQR `PMULL`
GF(2¹⁶), and LSE outline atomics, DEV-CLI10), and the engine's default `envp`, `1 GiB` physical memory
budget (`physMemAvail = 2 ^ 30`), remaining auxiliary vector fields, and `mmap` oracle
(`0x6000_0000_0000` upward).
-/

namespace CryptoVerification.SignalSession

open Arm64 Arm64.Process

/-- Linux `arch/arm64/include/uapi/asm/hwcap.h` `HWCAP_FP` (bit 0): floating-point unit. -/
abbrev hwcapFp : BitVec 64 := 1#64 <<< 0
/-- Linux `HWCAP_ASIMD` (bit 1): Advanced SIMD (NEON). -/
abbrev hwcapAsimd : BitVec 64 := 1#64 <<< 1
/-- Linux `HWCAP_AES` (bit 3): ARMv8 AES crypto instructions. -/
abbrev hwcapAes : BitVec 64 := 1#64 <<< 3
/-- Linux `HWCAP_PMULL` (bit 4): 64×64 polynomial multiply long (`PMULL`/`PMULL2`). -/
abbrev hwcapPmull : BitVec 64 := 1#64 <<< 4
/-- Linux `HWCAP_SHA1` (bit 5): ARMv8 SHA-1 instructions. -/
abbrev hwcapSha1 : BitVec 64 := 1#64 <<< 5
/-- Linux `HWCAP_SHA2` (bit 6): ARMv8 SHA-256 instructions. -/
abbrev hwcapSha2 : BitVec 64 := 1#64 <<< 6
/-- Linux `HWCAP_CRC32` (bit 7): CRC32 instructions. -/
abbrev hwcapCrc32 : BitVec 64 := 1#64 <<< 7
/-- Linux `HWCAP_ATOMICS` (bit 8): ARMv8.1 LSE outline atomics. -/
abbrev hwcapAtomics : BitVec 64 := 1#64 <<< 8
/-- Linux `HWCAP_CPUID` (bit 11): EL0 `MRS` access to CPU ID registers. -/
abbrev hwcapCpuid : BitVec 64 := 1#64 <<< 11
/-- Linux `HWCAP_ASIMDRDM` (bit 12): rounding doubling multiply accumulate. -/
abbrev hwcapAsimdrdm : BitVec 64 := 1#64 <<< 12
/-- Linux `HWCAP_DCPOP` (bit 16): data cache clean to point of persistence. -/
abbrev hwcapDcpop : BitVec 64 := 1#64 <<< 16
/-- Linux `HWCAP_SHA3` (bit 17): ARMv8.2 SHA-3 instructions. -/
abbrev hwcapSha3 : BitVec 64 := 1#64 <<< 17
/-- Linux `HWCAP_SHA512` (bit 21): ARMv8.2 SHA-512 instructions. -/
abbrev hwcapSha512 : BitVec 64 := 1#64 <<< 21

/-- The inputs of one run: the argument vector `argv` (`argv[0]` included, ASCII), the bytes
    `stdin` on file descriptor 0, the regular files `files` and the directories `dirs` that exist
    at the start, with paths relative to the process's working directory (the party's). The
    stack is 8 MiB (`stackSize := 8388608`), matching the engine's 8 MiB `defaultStackSize` and
    Linux's default `RLIMIT_STACK` (DEV-CLI7). Every other field is the engine's default (`ProcessInputs`):
    `physMemAvail = 2 ^ 30` (`1 GiB`), `execfn = []` (so `AT_EXECFN` points to `""`; musl's
    `__init_libc` uses it for `__progname` only when `argv[0]` is null, and `argv[0]` is always
    `"libsignal-cli"` here), and `auxv.hwcap` is the Armv8.2-A crypto baseline `0x2319fb`
    (`FP | ASIMD | AES | PMULL | SHA1 | SHA2 | CRC32 | ATOMICS | CPUID | ASIMDRDM | DCPOP | SHA3 |
    SHA512`, bits `0, 1, 3, 4, 5, 6, 7, 8, 11, 12, 16, 17, 21`, so under unpatched
    `Program.pureMem`, `aes` 0.9.1, `sha2` 0.11.0, SPQR's `Once::call` probe, and `std_detect`
    `.init_array` select ARMv8 hardware AES, SHA-256, SHA-512, `PMULL` GF(2¹⁶), and LSE outline
    atomics, see DEV-CLI10), keeping `AuxvConfig`'s non-setuid ids so the loader sets
    `AT_SECURE = 0` (DEV-CLI6). -/
def processInputs (argv : List String) (stdin : List (BitVec 8))
    (files : List (String × List (BitVec 8))) (dirs : List String) : ProcessInputs :=
  { argv := argv.map bytesOfString
    stdin := stdin
    files := files
    dirs := dirs
    init :=
      { stackSize := 8388608
        auxv :=
          { hwcap :=
              hwcapFp ||| hwcapAsimd ||| hwcapAes ||| hwcapPmull |||
              hwcapSha1 ||| hwcapSha2 ||| hwcapCrc32 ||| hwcapAtomics |||
              hwcapCpuid ||| hwcapAsimdrdm ||| hwcapDcpop ||| hwcapSha3 |||
              hwcapSha512 } } }

end CryptoVerification.SignalSession
