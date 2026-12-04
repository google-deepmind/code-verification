/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.Process
public import LibsignalBinary.Specifications.SignalSession.Run
public import LibsignalBinary.Specifications.LibsignalE2E.PqxdhInputs

@[expose] public section

set_option autoImplicit false

/-!
# One engine process of the `libsignal-cli` CLI: primitive parameter bundle (`CliHooks`)

**Trusted: definitions used by the statement.** In this file, `CliHooks` is the symbolic primitive
parameter bundle `(C, Q)` instantiated at `realCliHooks` (`RealPrimsMatch` in
`Symbolic/Specifications/Refinement/ElfBinding.lean`) by `signal_session_secure`
(`Symbolic/Theorems/Security.lean`), `comp_refines_cli`, and `real_prims_admissible`
(`Symbolic/Theorems/Refinement.lean`). The computational binary headlines in
`Computational/Theorems/Main.lean` instantiate the closed `realPEParams` bundle in
`CliBinaryPq.lean` and `StatementPqElf.lean`; see `Computational/docs/TRUSTED_BASE.md`.

## Direct `Program.pureMem` execution

Under `Program.pureMem` (`CliBinaryPq.lean`), `Step` fetches every instruction directly from the
mapped `ET_EXEC` ELF memory of the stock `rustc 1.98.1` `aarch64-unknown-linux-musl`
`libsignal-cli.elf` (`0` external hooks, `0` instruction overrides, `0` pre-boot `.data` patches).
All allocator (`musl` `mallocng`), C runtime, Rust `std` (`Once::call`, `ArgsOs`, formatting, and
panic-abort `rt_sigprocmask(SIG_BLOCK)` → `tkill(SIGABRT)` → `rt_sigprocmask(SIG_SETMASK)` →
`.Signaled 6` under `Syscall.standard`), `aes` / `sha2` / `spqr` / `std_detect` LSE CPU-feature
probes against the pinned auxv (`AT_HWCAP = 0x2319fb`), I/O, wire-codec, and cryptographic entry
points execute their linked machine code directly against `Syscall.standard`.

## The I/O functions: compiled read and write paths

The CLI performs all file and stdio I/O in four `#[inline(never)]` functions of its own I/O crate,
`libsignal-cli-io` (`third_party/libsignal/libsignal-session/cli/io/`, Rust path
`libsignal_cli_io`): `read_file`, `read_stdin`, `write_file`, and `write_stdout`. All four execute
their linked `libsignal-cli-io` ELF machine code directly against `Syscall.standard` (DEV-CLI4,
DEV-CLI8, DEV-CLI19, DEV-CLI21). Paths are relative to the party's directory and looked up by their
canonical form (`FsState.files`), as `Process.lean` describes.

**Only `write_file` changes the files, and `openat` records it in the trace.** Across the linked
CLI code, only `write_file` mutates `fs.files` via `openat`/`write` (compiled `read_stdin` changes
only file descriptor 0's offset, and `write_stdout` writes only to file descriptor 1). On every
`< 4096`-byte NUL-free path call that reaches `openat`, the engine's `openat` syscall appends
`TraceEvent.fileChanged path` when it creates or truncates a file, so a run segment whose trace has
no such event did not call `write_file` on a valid path and left `fs.files` as it was. The event is
not output: stdout keeps only `writeByte` events (`traceStreamBytes`), so it changes neither
`outcomeOf` nor the run's `Outcome`.

**DEV-CLI4 (machine model): I/O does not fail except as specified.** The I/O specifications
fail only where Linux / the bounded I/O crate fails on the engine's file system for these calls: a
path of `4096` bytes or more (`ENAMETOOLONG`) or containing an interior NUL byte, a path through a
regular file (`ENOTDIR`), a missing parent directory on write (`ENOENT`), a directory where a file is
expected (`EISDIR`), a regular file above `fileCapBytes` (`2^21`) on `read_file`, standard input
above `stdinCapBytes` (`2^20`) on `read_stdin`, and an out-of-memory allocation failure on a read
buffer (DEV-CLI15, DEV-CLI21). On the linked compiled I/O paths (`cli/io/src/lib.rs`, DEV-CLI19),
`read_stdin` and `read_file` enforce those same `stdinCapBytes = 2^20`, `fileCapBytes = 2^21`, and
`< 4096`-byte NUL-free stack-path bounds (mapping `ENOENT` to `Ok([])` and `EBADF` on `fd 0` to
`Ok(out)`), while `write_file` and `write_stdout` execute 0-allocation C-ABI musl
`open`/`write`/`close`/`__errno_location` loops (`< 4096`-byte NUL-free stack path check,
`O_WRONLY | O_CREAT | O_TRUNC | O_CLOEXEC` mode `0o666`, `EINTR` retry, `n == 0` treated as `Err`,
`close` on every exit after `open`, and `EBADF` on closed `fd 1` treated as `Ok(())` matching
`std`'s `handle_ebadf` and `read_stdin`; in `processInputs` `fd 1` is open `.stdio` stdout). A real
kernel can also fail for other reasons (`EMFILE`, `ENOSPC`, `EIO`, `EACCES`, a short write, or a
full disk mid-commit); such a failure gives exit 2 in the real CLI, possibly after a partial commit.
Effect: the theorems say nothing about runs on which the kernel fails an I/O call in another way;
the run otherwise ends as the real one does (same exit code, stdout and files).

**DEV-CLI8 (machine model): the legacy hooked I/O model omits real read `Vec`-growth allocations.**
Compiled `libsignal-cli-io` (`read_stdin`, `read_file`, `write_file`, `write_stdout`, all four
executed directly as linked ELF machine code under `Program.pureMem`) reads through `4096`-B stack
buffers and grows output `Vec<u8>`s on a doubling schedule up to `stdinCapBytes` / `fileCapBytes`
(DEV-CLI21) while `write_file` and `write_stdout` perform zero heap allocations.

**DEV-CLI19 (machine model): `libsignal_cli_io` I/O executes linked ELF code.**
All four `libsignal_cli_io` entry points (`read_file`, `read_stdin`, `write_file`, `write_stdout`)
execute their compiled `aarch64-unknown-linux-musl` ELF machine code directly against
`Syscall.standard` under `Program.pureMem`.

## Primitive parameter bundle

`W : CliHooks` holds the symbolic primitive bundle `(C, Q)` guarded per input via
`RealHooksAgreeOnInput` in `ElfBinding.lean` (while the computational binary headlines in
`CliBinaryPq.lean` and `StatementPqElf.lean` instantiate the closed `realPEParams` bundle directly).
-/

namespace CryptoVerification.SignalSession

/-- Symbolic cryptographic primitive bundle `(C, Q)` quantified over in `ElfBinding.lean` (guarded
per input against `realCliHooks` via `RealHooksAgreeOnInput`). -/
structure CliHooks where
  /-- SHA-256 compression, AES-256-CBC, X25519 (`CryptoGames.LibsignalSession.Crypto`). -/
  C : CryptoGames.LibsignalSession.Crypto
  /-- SHA-512, Kyber1024, SPQR's ML-KEM-768 (`E2E.PqxdhPrims`). -/
  Q : E2E.PqxdhPrims

end CryptoVerification.SignalSession
