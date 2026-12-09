/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.Process
public import LibsignalBinary.Specifications.SignalSession.Run

@[expose] public section

set_option autoImplicit false

/-!
# Whole-process outcome and input helpers of the `libsignal-cli` CLI

**Trusted: definitions used by the statement.** All definitions in this file
(`rustPanicBanner`, `cliAbortStderrBanners`, `OutcomeMatchesProcess`, `cliProcessInputs`) are used
by the binary-level CLI statements via `CliBinaryPq.lean` (see `Computational/docs/TRUSTED_BASE.md`).
-/

namespace CryptoVerification.SignalSession

open Arm64 Arm64.Process

/-- Exact `stderr` byte banner emitted by `std::panicking::default_hook` on a first-panic `SIGABRT`
from source location `loc` (`file:line:col`) and static message `msg` on thread `<unnamed>`
(`tid = 1`) under an empty environment (no `RUST_BACKTRACE`). -/
def rustPanicBanner (loc msg : String) : List (BitVec 8) :=
  bytesOfString
    ("\nthread '<unnamed>' (1) panicked at " ++ loc ++ ":\n" ++ msg ++
      "\nnote: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n")

/-- Exact finite set of secret-independent `stderr` panic banners reachable from `libsignal-cli`'s
`SIGABRT` panic sites (`double_ratchet.rs`, `ratchet/keys.rs`, and SPQR `chain.rs` / `send_ek.rs`).
The `/cargo-git/sparsepostquantumratchet-b58d7f56e3645ccd/06959b4/` prefix is the deterministic
Cargo `--remap-path-prefix` checkout path embedded in the pinned `libsignal-cli` ELF
(`CliElf.lean`). -/
def cliAbortStderrBanners : List (List (BitVec 8)) :=
  [ rustPanicBanner "vendor/libsignal/rust/protocol/src/double_ratchet.rs:349:14"
      "store_skipped_key called for non-existent chain",
    rustPanicBanner "vendor/libsignal/rust/protocol/src/double_ratchet.rs:366:14"
      "set_receiver_chain_key called for non-existent chain",
    rustPanicBanner "vendor/libsignal/rust/protocol/src/ratchet/keys.rs:168:20"
      "attempt to add with overflow",
    rustPanicBanner "/cargo-git/sparsepostquantumratchet-b58d7f56e3645ccd/06959b4/src/chain.rs:192:12"
      "attempt to add with overflow",
    rustPanicBanner "/cargo-git/sparsepostquantumratchet-b58d7f56e3645ccd/06959b4/src/chain.rs:231:9"
      "attempt to add with overflow",
    rustPanicBanner "/cargo-git/sparsepostquantumratchet-b58d7f56e3645ccd/06959b4/src/chain.rs:266:17"
      "attempt to add with overflow",
    rustPanicBanner "/cargo-git/sparsepostquantumratchet-b58d7f56e3645ccd/06959b4/src/chain.rs:280:16"
      "attempt to add with overflow",
    rustPanicBanner "/cargo-git/sparsepostquantumratchet-b58d7f56e3645ccd/06959b4/src/v1/unchunked/send_ek.rs:164:24"
      "attempt to add with overflow" ]

/-- **The engine's outcome observes `o`**: `exited code stdout files` is a normal exit (no signal)
whose exit code has low byte `code`, with stdout `stdout`, empty stderr (`out.stderr = []`), and
the regular files `files` (`fsView`); `aborted` is death by `SIGABRT` (`signal = some 6`, exit
status `134`) with empty standard output (`out.stdout = []`) and standard error equal to one of
the fixed secret-independent Rust panic banners in `cliAbortStderrBanners` (while `out.fs` is
unconstrained; see `DEV-CLI15`). -/
def OutcomeMatchesProcess : Outcome → ProcessOutcome → Prop
  | .exited code stdout files, out =>
      out.signal = none ∧ out.exitCode.toNat % 256 = code ∧ out.stdout = stdout ∧
        out.stderr = [] ∧ fsView out.fs = files
  | .aborted, out =>
      out.signal = some 6 ∧ out.exitCode = 134#64 ∧ out.stdout = [] ∧
        out.stderr ∈ cliAbortStderrBanners

/-- The process inputs of a run on `i`: `argv = "libsignal-cli" :: i.argv`, and `i`'s stdin,
files and directories, with an 8 MiB stack (`processInputs`, `Process.lean`; DEV-CLI7). -/
def cliProcessInputs (i : Inputs) : ProcessInputs :=
  processInputs ("libsignal-cli" :: i.argv) i.stdin i.files i.dirs

end CryptoVerification.SignalSession
