/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process.Semantics
public import LibsignalBinary.Specifications.SignalSession.CliElfRun
public import LibsignalBinary.Specifications.SignalSession.CliRun
public import LibsignalBinary.Specifications.SignalSession.PqDirNoMatch

@[expose] public section

set_option autoImplicit false

/-!
# Whole-process correctness of the `libsignal-cli` ELF (PQXDH mode)

**Trusted: the statement.** Read it in full (see `Computational/docs/TRUSTED_BASE.md`).
`CliPqxdhBinaryCorrect bytes` states that `bytes` parses as an `ElfImage` (`ElfImage.parse`)
and, for all model extras `X : UnreachedPqxdhPrimitives`, the hook-free, unpatched `Program.pureMem`
process `cliRun elf` (starting directly from plain `elf.loadState (cliProcessInputs i)` with zero
instruction overrides, zero external hooks, and zero initial memory patches) is total (including
`.OutOfMemory` freedom under the 1 GiB physical-memory budget) except on `SampleNTT` seed divergence
(`CliReachesSampleNttStuck elf`, DEV-CLI22) and satisfies `CliSpecPqxdh` (`PqDir.lean`) and
`CliSpecPqxdhNoMatch` (`PqDirNoMatch.lean`, DEV-CLI11) at the closed primitive bundle `realPEParams`
(`realCrypto`, `realPqxdhPrims`: FIPS 180-4 SHA-256 / SHA-512 compression, FIPS 197 AES-256,
RFC 7748 X25519, round-3 Kyber-1024, and FIPS 203 ML-KEM-768 incremental).

Every instruction is fetched directly from plain loaded ELF memory, including stock Rust `std` panic
formatting and abort (`panic_with_hook` → `abort_internal` → `.Signaled 6`), `aes`, `sha2`, SPQR's
`Once::call`, and `std_detect` LSE CPU-feature probes on the pinned auxv (`AT_HWCAP = 0x2319fb`,
`AT_HWCAP2 = 0`, `AT_RANDOM = 0^16`), all cryptographic primitives (ARMv8 hardware AES, SHA-256,
SHA-512, and SPQR `PMULL` GF(2¹⁶)), ARMv8.1+ LSE outline atomics, the `musl` `mallocng` allocator,
libc, and I/O routines. The 6 `SampleNTT` `.symtab` addresses are resolved uniquely by name
(`Obj.lookupUnique`) only inside the `CliReachesSampleNttStuck` excuse.

## Scope exclusions

* Usage-error paths (`CliRejectsMalformedCommandLine`) and `keygen` with `n > 100`.
* Party states outside `PqxdhPartyInSpecDomain`; `init` when a session already exists (DEV-C-PREV);
  valid non-canonical pre-key messages that parse into a typed v4 message or match an existing
  session (DEV-CLI3; malformed and untyped non-matching pre-key messages are covered by Clause 6 of
  `CliSpecPqxdh`); inputs of `2^32` bytes or more (`2^32 - 2048` for a pre-key message's inner
  message).
* After an accepted pre-key `recv` over a non-matching session: the written session file bytes and
  all subsequent calls on that directory (DEV-CLI11).
* Termination, outputs, and files on runs that reach one of the 6 `libcrux_ml_kem` `SampleNTT` entry
  points with a non-terminating SHAKE-128 matrix seed (`CliReachesSampleNttStuck`, DEV-CLI22).
* CPUs with other `AT_HWCAP` / `AT_HWCAP2` configurations than the pinned Armv8.2-A crypto baseline
  (`AT_HWCAP = 0x2319fb`, `AT_HWCAP2 = 0` in `cliProcessInputs`: `FP | ASIMD | AES | PMULL | SHA1 |
  SHA2 | CRC32 | ATOMICS | CPUID | ASIMDRDM | DCPOP | SHA3 | SHA512`, enabling ARMv8 hardware AES,
  SHA-256, SHA-512, SPQR `PMULL`, and ARMv8.1+ LSE outline atomics; DEV-CLI10).

## Deviations of a run of the ELF

**DEV-M6 (machine model): fixed stack, heap, and `mmap` layout.** `elf.loadState` maps the ELF
segments at their program-header virtual addresses and gives the process an 8 MiB stack topped at
`0x7fff_ffff_0000` (DEV-CLI7), 1 GiB physical memory (`physMemAvail = 2 ^ 30`), the auxiliary
vector of `SignalSession/Process.lean` (`AT_RANDOM` = 16 zero bytes, `AT_HWCAP` = `0x2319fb`, the
Armv8.2-A crypto baseline `FP | ASIMD | AES | PMULL | SHA1 | SHA2 | CRC32 | ATOMICS | CPUID |
ASIMDRDM | DCPOP | SHA3 | SHA512`, `AT_HWCAP2` = `0`), empty initial signal mask and pending set
with default dispositions, `mmap` slots from `0x6000_0000_0000`, and `brk` starting at
`elf.brkStart`. A real kernel places the stack, `brk`, and the `mmap` area at random addresses and
supplies CPU-dependent auxiliary vector flags. Effect: out of scope: no claim for another
stack/`mmap`/`brk` layout or other `AT_HWCAP`/`AT_HWCAP2` values.

**DEV-M7 (machine model): this ELF and its build.** The closed headline claims are about the ELF
pinned by SHA-256 in `CliElf.lean` (`cliElfBytes`): libsignal v0.105.4's `libsignal-cli` CLI built
from source by `scripts/cli-elf-stock --stdbin --build` (`inputs_stock_stdbin.lock`) with rustc
1.98.1 and its `aarch64-unknown-linux-musl` `libstd`, `self-contained/` CRT objects, and `libc.a`
(`musl_vmlock_free`), stock `rust-lld` `--no-relax --build-id=none`, and ARMv8 hardware AES,
SHA-256, SHA-512, SPQR `PMULL`, and LSE outline-atomics autodetection (zero external trap stubs).
Effect: out of scope: production builds, other compilers and other flags are not covered.

**DEV-M11 (machine model): each call is a fresh process.** Each `init` / `send` / `recv` in
`cliRun elf` runs from `elf.loadState` under `Program.pureMem` to `exit_group` or `SIGABRT`, with
constant clock `UNIX_EPOCH`. Effect: out of scope for long-lived processes.

**DEV-E7 (machine model): the ELF aborts where the model panics.** Protocol-model panics map to
`aborted` (`SIGABRT`, signal `6`, exit status `134` in `OutcomeMatchesProcess`, `CliProcess.lean`).
Effect: availability only; none on confidentiality or integrity.

**DEV-CLI10 (machine model): pinned auxiliary vector (`AT_HWCAP = 0x2319fb`, `AT_HWCAP2 = 0`).**
`CliRunsTo` starts from plain `elf.loadState (cliProcessInputs i)` with no initial `.data` patch,
and `aes` 0.9.1, `sha2` 0.11.0, SPQR's `Once::call` probe, and `std_detect` `.init_array`
`RUST_LSE_INIT` execute against the initial stack auxiliary vector (running ARMv8 hardware AES,
SHA-256, SHA-512, SPQR `PMULL` GF(2¹⁶), and ARMv8.1+ LSE outline atomics). Effect: out of scope for
other `AT_HWCAP` / `AT_HWCAP2` values (also covers DEV-M17).

**DEV-CLI22 (machine model): unbounded `SampleNTT` rejection loop in `libcrux_ml_kem`.** Under
`Program.pureMem` (0 hooks), the 6 matrix-sampling entry points in `libcrux_ml_kem` (Kyber-1024
`encapsulate` / `decapsulate` / `generate_key_pair` and incremental ML-KEM-768 `from_seed` /
`encapsulate1` / `decapsulate_compressed_key`) execute `sampling::sample_from_xof` (`while !done`
over SHAKE-128 12-bit candidates `< 3329`). Runs whose deterministic trajectory reaches one of
these 6 uniquely resolved `.symtab` entry points (`Obj.lookupUnique sym elf.symbols = some u.pc`)
in `.Running` status with a matrix seed that never yields 256 accepted coefficients
(`MlKemSampleNttStuckAt`, `CliReachesSampleNttStuck`) are excused from termination in
`CliPqxdhElfCorrect` and `CliElfProgress` (`ElfBinding.lean`), and counted via
`exc? := some (CliReachesSampleNttStuck elf)` in `CliPqxdhElfSecure` (`StatementPqElf.lean`).
Effect: availability only; the headline security bound gains a `2·CliPqxdhFlagProb`
SampleNTT-divergence term.
-/

namespace CryptoVerification.SignalSession

open Arm64 Arm64.Process
open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification.E2E
open CryptoVerification.LibsignalProtoCodec

/-! ## The PQXDH-mode input domain (`init`/`send`/`recv` + `keygen`) -/

/-- **The inputs of the PQXDH-mode specs at model primitives `W`**: the inputs of the calls of
`CliSpecPqxdh`'s six clauses and of `CliSpecPqxdhNoMatch`, for a party state `st` in the domain
(`PqxdhPartyInSpecDomain W st`):
1. `init <peer> bundle` with no session, any typed bundle `b` and the 192 coin bytes `t`;
2. `send <peer>` of a plaintext `m` below `2^32` bytes with the 64 coin bytes `r`;
3. `recv <peer>` of `2 ‖ c` with `c` below `2^32` bytes;
4. `recv <peer>` of `3 ‖ m.bytes` for a typed pre-key message `m` whose inner message is below
   `2^32 - 2048` bytes, at any session state (no session, a matching one: `CliSpecPqxdh`; one that
   does not match: `CliSpecPqxdhNoMatch`);
5. `recv <peer>` of any input `c` below `2^32` bytes whose first byte is neither `2` nor `3`, or of
   nothing;
6. `recv <peer>` of `3 ‖ body` with `body` below `2^32` bytes and `PksmRejectedAt st body`.
In 2–6 the receive coins `rc` are any 32 bytes. -/
def CliPqxdhInputs (W : PEParams) (i : Inputs) : Prop :=
  ∃ st : PqParty, PqxdhPartyInSpecDomain W st ∧
    ((st.session = none ∧
        ∃ (b : PreKeyBundleFields) (t : List.Vector (BitVec 8) initiateTapeLen), i = pqInitInputs W st b t) ∨
      (∃ (m : List (BitVec 8)) (r : List.Vector (BitVec 8) 64),
        m.length < 2 ^ 32 ∧ i = pqSendInputs W st m r) ∨
      (∃ (c : List (BitVec 8)) (rc : BitVec 256),
        c.length < 2 ^ 32 ∧ i = pqRecvInputs W st (wireWhisper :: c) rc) ∨
      (∃ (m : PreKeyMessageFields) (rc : BitVec 256),
        m.inner.length + 2048 < 2 ^ 32 ∧ i = pqRecvInputs W st (wirePrekey :: m.bytes) rc) ∨
      (∃ (c : List (BitVec 8)) (rc : BitVec 256),
        c.length < 2 ^ 32 ∧ c.head? ≠ some wireWhisper ∧ c.head? ≠ some wirePrekey ∧
        i = pqRecvInputs W st c rc) ∨
      (∃ (body : List (BitVec 8)) (rc : BitVec 256),
        body.length < 2 ^ 32 ∧ PksmRejectedAt st body ∧
        i = pqRecvInputs W st (wirePrekey :: body) rc))

/-- **`keygen` inputs** (`keygen <P> <n>`, `0 ≤ n ≤ 100`, with exact `452 + 352 * n`-byte coin
tape on an empty party directory). -/
def CliPqxdhKeygenInputs (i : Inputs) : Prop :=
  ∃ (P : Party) (n : Nat) (_hn : n ≤ 100) (t : List.Vector (BitVec 8) (keygenTapeLen n)),
    i = pqKeygenInputs P n t

/-- Combined PQXDH + `keygen` CLI input domain (`init`/`send`/`recv` or `keygen`). -/
def CliPqxdhInputsWithKeygen (W : PEParams) (i : Inputs) : Prop :=
  CliPqxdhInputs W i ∨ CliPqxdhKeygenInputs i

/-! ## Specs total except `SampleNTT` seed divergence (DEV-CLI22) -/

/-- **`CliSpecPqxdh` total except excused divergence (DEV-CLI22).** `CliSpecPqxdh run X W`
(`PqDir.lean`) with each clause's conclusion `run i = some e` replaced by
`OutcomeOrExcusedAbort exc run i (· = e)`: on the clause's input `i` the run is total with exactly
the clause's outcome, except when `run i = none` and `i` is excused (`exc i`). The six clauses are
`CliSpecPqxdh`'s (1. `init`, 2. `send`, 3. `recv` of `2 ‖ c`, 4. `recv` of a typed pre-key message
with no session or a matching one, 5. `recv` of any other first byte or of nothing, 6. `recv` of a
malformed or untyped non-matching pre-key message `3 ‖ body`), in the same order, with the same
binders, hypotheses and outcomes, including the `stdinCapBytes` / `maxPlaintextBytes` rejections
(DEV-CLI21). With `exc := fun _ => False` it is equivalent to `CliSpecPqxdh run X W`. -/
def CliSpecPqxdhOrExcusedAbort (exc : Inputs → Prop) (run : CliRun) (X : UnreachedPqxdhPrimitives) (W : PEParams) : Prop :=
  ∀ st : PqParty, PqxdhPartyInSpecDomain W st →
    (∀ (b : PreKeyBundleFields) (t : List.Vector (BitVec 8) initiateTapeLen), st.session = none →
      OutcomeOrExcusedAbort exc run (pqInitInputs W st b t)
        (· = pqxdhExpectedOutcome W (pqInitInputs W st b t) (pqInitModel X W st b t))) ∧
    (∀ (m : List (BitVec 8)) (r : List.Vector (BitVec 8) 64), m.length < 2 ^ 32 →
      OutcomeOrExcusedAbort exc run (pqSendInputs W st m r)
        (· = if m.length > stdinCapBytes then
              .exited 2 [] (filesOf (pqSendInputs W st m r).files)
            else if m.length > maxPlaintextBytes then
              .exited 1 [] (filesOf (pqSendInputs W st m r).files)
            else
              pqxdhExpectedOutcome W (pqSendInputs W st m r) (pqSendModel W st m r.toList))) ∧
    (∀ (c : List (BitVec 8)) (rc : BitVec 256), c.length < 2 ^ 32 →
      OutcomeOrExcusedAbort exc run (pqRecvInputs W st (wireWhisper :: c) rc)
        (· = if (wireWhisper :: c).length > stdinCapBytes then
              .exited 2 [] (filesOf (pqRecvInputs W st (wireWhisper :: c) rc).files)
            else
              pqxdhExpectedOutcome W (pqRecvInputs W st (wireWhisper :: c) rc)
                (pqRecvWhisperModel W st c rc))) ∧
    (∀ (m : PreKeyMessageFields) (rc : BitVec 256), m.inner.length + 2048 < 2 ^ 32 →
      (∀ x g, st.session = some (x, g) → PqSessionMatches x g m) →
      OutcomeOrExcusedAbort exc run (pqRecvInputs W st (wirePrekey :: m.bytes) rc)
        (· = if (wirePrekey :: m.bytes).length > stdinCapBytes then
              .exited 2 [] (filesOf (pqRecvInputs W st (wirePrekey :: m.bytes) rc).files)
            else
              pqxdhExpectedOutcome W (pqRecvInputs W st (wirePrekey :: m.bytes) rc)
                (pqRecvPrekeyModel X W st m rc))) ∧
    (∀ (c : List (BitVec 8)) (rc : BitVec 256), c.length < 2 ^ 32 →
      c.head? ≠ some wireWhisper → c.head? ≠ some wirePrekey →
      OutcomeOrExcusedAbort exc run (pqRecvInputs W st c rc)
        (· = if c.length > stdinCapBytes then
              .exited 2 [] (filesOf (pqRecvInputs W st c rc).files)
            else
              .exited 1 [] (filesOf (pqRecvInputs W st c rc).files))) ∧
    (∀ (body : List (BitVec 8)) (rc : BitVec 256), body.length < 2 ^ 32 →
      PksmRejectedAt st body →
      OutcomeOrExcusedAbort exc run (pqRecvInputs W st (wirePrekey :: body) rc)
        (· = if (wirePrekey :: body).length > stdinCapBytes then
              .exited 2 [] (filesOf (pqRecvInputs W st (wirePrekey :: body) rc).files)
            else
              .exited 1 [] (filesOf (pqRecvInputs W st (wirePrekey :: body) rc).files)))

/-- **`CliSpecPqxdhNoMatch` total except excused divergence (DEV-CLI22).** `CliSpecPqxdhNoMatch run X W`
(`PqDirNoMatch.lean`) with its conclusion `∃ o, run i = some o ∧ OutcomeMatchesModelExceptPath …`
replaced by `OutcomeOrExcusedAbort exc run i …`, with the same binders, hypotheses and outcomes,
including the `stdinCapBytes` rejection (DEV-CLI21). With `exc := fun _ => False` it is equivalent to
`CliSpecPqxdhNoMatch run X W`. -/
def CliSpecPqxdhNoMatchOrExcusedAbort (exc : Inputs → Prop) (run : CliRun) (X : UnreachedPqxdhPrimitives) (W : PEParams) :
    Prop :=
  ∀ st : PqParty, PqxdhPartyInSpecDomain W st →
    ∀ (x : RecordExtras) (g : GhostState Bytes), st.session = some (x, g) →
    ∀ (m : PreKeyMessageFields) (rc : BitVec 256), m.inner.length + 2048 < 2 ^ 32 →
      ¬ PqSessionMatches x g m →
      OutcomeOrExcusedAbort exc run (pqRecvInputs W st (wirePrekey :: m.bytes) rc)
        (fun o => if (wirePrekey :: m.bytes).length > stdinCapBytes then
            o = .exited 2 [] (filesOf (pqRecvInputs W st (wirePrekey :: m.bytes) rc).files)
          else
            OutcomeMatchesModelExceptPath W (pqRecvInputs W st (wirePrekey :: m.bytes) rc)
              (sessionFile (partyAddress st.party.other))
              (pqRecvPrekeyModel X W { st with session := none } m rc) o)

/-- **`CliSpecPqxdhKeygen` total except excused divergence (DEV-CLI22):** for every party `P`,
`0 ≤ n ≤ 100`, and `452 + 352 * n`-byte coin tape `t`, `keygen <P> <n>` exits `0` with
`pqKeygenExpectedOutcome` or is excused by `exc` (non-terminating `SampleNTT` seed on one of the
`n + 1` Kyber-1024 keygens). -/
def CliSpecPqxdhKeygenOrExcusedAbort (exc : Inputs → Prop) (run : CliRun) (W : PEParams) : Prop :=
  ∀ (P : Party) (n : Nat), n ≤ 100 →
    ∀ t : List.Vector (BitVec 8) (keygenTapeLen n),
      OutcomeOrExcusedAbort exc run (pqKeygenInputs P n t)
        (· = pqKeygenExpectedOutcome W P n t)

/-- **Directory read-equivalence framing for `init`/`send`/`recv` up to `SampleNTT` seed
divergence (DEV-CLI22):** replacing any canonical `CliSpecPqxdh` or `CliSpecPqxdhNoMatch` input
`i₁` with an `InputsFsValid`, `FsReadEquiv` partner `i₂` (omitting empty `.base-keys` files and/or
carrying untouched `public/*` files, with the same `argv` and `stdin`) yields an
`OutcomeDirReadEquiv`-matching outcome for `i₁`'s expected model outcome, except when `run i₂ = none`
and `i₂` is excused (`exc i₂`). -/
def CliSpecDirReadEquiv (exc : Inputs → Prop) (run : CliRun)
    (X : UnreachedPqxdhPrimitives) (W : PEParams) : Prop :=
  ∀ st : PqParty, PqxdhPartyInSpecDomain W st →
    (∀ (b : PreKeyBundleFields) (t : List.Vector (BitVec 8) initiateTapeLen) (i₂ : Inputs),
      let i₁ := pqInitInputs W st b t
      st.session = none → InputsFsValid i₂ → i₁.argv = i₂.argv → i₁.stdin = i₂.stdin →
      FsReadEquiv (initFsState (cliProcessInputs i₁)) (initFsState (cliProcessInputs i₂)) →
      OutcomeOrExcusedAbort exc run i₂
        (OutcomeDirReadEquiv (filesOf i₁.files) (filesOf i₂.files)
          (pqxdhExpectedOutcome W i₁ (pqInitModel X W st b t)))) ∧
    (∀ (m : List (BitVec 8)) (r : List.Vector (BitVec 8) 64) (i₂ : Inputs),
      let i₁ := pqSendInputs W st m r
      m.length < 2 ^ 32 → InputsFsValid i₂ → i₁.argv = i₂.argv → i₁.stdin = i₂.stdin →
      FsReadEquiv (initFsState (cliProcessInputs i₁)) (initFsState (cliProcessInputs i₂)) →
      OutcomeOrExcusedAbort exc run i₂
        (OutcomeDirReadEquiv (filesOf i₁.files) (filesOf i₂.files)
          (if m.length > stdinCapBytes then
            .exited 2 [] (filesOf i₁.files)
          else if m.length > maxPlaintextBytes then
            .exited 1 [] (filesOf i₁.files)
          else
            pqxdhExpectedOutcome W i₁ (pqSendModel W st m r.toList)))) ∧
    (∀ (c : List (BitVec 8)) (rc : BitVec 256) (i₂ : Inputs),
      let i₁ := pqRecvInputs W st (wireWhisper :: c) rc
      c.length < 2 ^ 32 → InputsFsValid i₂ → i₁.argv = i₂.argv → i₁.stdin = i₂.stdin →
      FsReadEquiv (initFsState (cliProcessInputs i₁)) (initFsState (cliProcessInputs i₂)) →
      OutcomeOrExcusedAbort exc run i₂
        (OutcomeDirReadEquiv (filesOf i₁.files) (filesOf i₂.files)
          (if (wireWhisper :: c).length > stdinCapBytes then
            .exited 2 [] (filesOf i₁.files)
          else
            pqxdhExpectedOutcome W i₁ (pqRecvWhisperModel W st c rc)))) ∧
    (∀ (m : PreKeyMessageFields) (rc : BitVec 256) (i₂ : Inputs),
      let i₁ := pqRecvInputs W st (wirePrekey :: m.bytes) rc
      m.inner.length + 2048 < 2 ^ 32 →
      (∀ x g, st.session = some (x, g) → PqSessionMatches x g m) →
      InputsFsValid i₂ → i₁.argv = i₂.argv → i₁.stdin = i₂.stdin →
      FsReadEquiv (initFsState (cliProcessInputs i₁)) (initFsState (cliProcessInputs i₂)) →
      OutcomeOrExcusedAbort exc run i₂
        (OutcomeDirReadEquiv (filesOf i₁.files) (filesOf i₂.files)
          (if (wirePrekey :: m.bytes).length > stdinCapBytes then
            .exited 2 [] (filesOf i₁.files)
          else
            pqxdhExpectedOutcome W i₁ (pqRecvPrekeyModel X W st m rc)))) ∧
    (∀ (c : List (BitVec 8)) (rc : BitVec 256) (i₂ : Inputs),
      let i₁ := pqRecvInputs W st c rc
      c.length < 2 ^ 32 → c.head? ≠ some wireWhisper → c.head? ≠ some wirePrekey →
      InputsFsValid i₂ → i₁.argv = i₂.argv → i₁.stdin = i₂.stdin →
      FsReadEquiv (initFsState (cliProcessInputs i₁)) (initFsState (cliProcessInputs i₂)) →
      OutcomeOrExcusedAbort exc run i₂
        (OutcomeDirReadEquiv (filesOf i₁.files) (filesOf i₂.files)
          (if c.length > stdinCapBytes then
            .exited 2 [] (filesOf i₁.files)
          else
            .exited 1 [] (filesOf i₁.files)))) ∧
    (∀ (body : List (BitVec 8)) (rc : BitVec 256) (i₂ : Inputs),
      let i₁ := pqRecvInputs W st (wirePrekey :: body) rc
      body.length < 2 ^ 32 → PksmRejectedAt st body →
      InputsFsValid i₂ → i₁.argv = i₂.argv → i₁.stdin = i₂.stdin →
      FsReadEquiv (initFsState (cliProcessInputs i₁)) (initFsState (cliProcessInputs i₂)) →
      OutcomeOrExcusedAbort exc run i₂
        (OutcomeDirReadEquiv (filesOf i₁.files) (filesOf i₂.files)
          (if (wirePrekey :: body).length > stdinCapBytes then
            .exited 2 [] (filesOf i₁.files)
          else
            .exited 1 [] (filesOf i₁.files)))) ∧
    (∀ (x : RecordExtras) (g : GhostState Bytes), st.session = some (x, g) →
      ∀ (m : PreKeyMessageFields) (rc : BitVec 256) (i₂ : Inputs),
        let i₁ := pqRecvInputs W st (wirePrekey :: m.bytes) rc
        m.inner.length + 2048 < 2 ^ 32 → ¬ PqSessionMatches x g m →
        InputsFsValid i₂ → i₁.argv = i₂.argv → i₁.stdin = i₂.stdin →
        FsReadEquiv (initFsState (cliProcessInputs i₁)) (initFsState (cliProcessInputs i₂)) →
        OutcomeOrExcusedAbort exc run i₂
          (fun o₂ => if (wirePrekey :: m.bytes).length > stdinCapBytes then
              OutcomeDirReadEquiv (filesOf i₁.files) (filesOf i₂.files)
                (.exited 2 [] (filesOf i₁.files)) o₂
            else
              ∃ o₁, OutcomeMatchesModelExceptPath W i₁ (sessionFile (partyAddress st.party.other))
                (pqRecvPrekeyModel X W { st with session := none } m rc) o₁ ∧
                OutcomeDirReadEquiv (filesOf i₁.files) (filesOf i₂.files) o₁ o₂))

/-- **Whole-process PQXDH + SPQR + `keygen` functional correctness of `elf` up to `SampleNTT` seed
divergence (DEV-CLI22).** For every model extras `X : UnreachedPqxdhPrimitives`, the
`Program.pureMem` process `cliRun elf` is total (including `.OutOfMemory` freedom under the 1 GiB
physical-memory budget) and meets `CliSpecPqxdh`, `CliSpecPqxdhNoMatch`, `CliSpecPqxdhKeygen`, and
`CliSpecDirReadEquiv` at `realPEParams` except on inputs where the run reaches a non-terminating
`SampleNTT` entry (`CliReachesSampleNttStuck elf`, 6 targets, DEV-CLI22). -/
def CliPqxdhElfCorrect (elf : ElfImage) : Prop :=
  ∀ X : UnreachedPqxdhPrimitives,
    CliSpecPqxdhOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) X realPEParams ∧
    CliSpecPqxdhNoMatchOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) X realPEParams ∧
    CliSpecPqxdhKeygenOrExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf) realPEParams ∧
    CliSpecDirReadEquiv (CliReachesSampleNttStuck elf) (cliRun elf) X realPEParams

/-- **Whole-process PQXDH + SPQR + `keygen` binary correctness of `bytes`:** `bytes` parses as an
`ElfImage` satisfying `CliPqxdhElfCorrect`. -/
def CliPqxdhBinaryCorrect (bytes : List (BitVec 8)) : Prop :=
  ∃ elf, ElfImage.parse bytes = .ok elf ∧ CliPqxdhElfCorrect elf

end CryptoVerification.SignalSession
