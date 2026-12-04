# Comparator check of the headline theorems

This directory uses Lean 4.35's built-in `lake comparator` command (`Lake.CLI.Check`) together
with Lean FRO's Aeneas-verified Rust kernel [`leanprover/con-ron`](https://github.com/leanprover/con-ron)
to verify every headline theorem in `Computational/Theorems/` and `Symbolic/Theorems/` against
immutable reference statements in `ComparatorChallenge/`. For each listed theorem, `lake comparator`
checks that:

1. the theorem in the solution has the exact statement of the challenge, and every constant the
   statement transitively references (plus Lean's 26 kernel `primitiveTargets` and 4 `Quot`
   builtins) is identical in both (`Lake.Check.Compare.compareAt`);
2. its proof depends only on the standard Lean axioms `propext`, `Quot.sound`, and
   `Classical.choice` (`Lake.Check.Axioms.checkAxioms`), with zero `unsafe` or `partial`
   declarations;
3. the exported proof closure replays from scratch in Lean FRO's Aeneas-verified parallel Rust
   kernel `con-ron --verified` (fast-fail pre-screen, when enabled) and in Lean 4.35's mandatory
   built-in C++ kernel (`leanchecker --silent --from-export`), each isolated inside a `bubblewrap`
   (`bwrap`) Linux namespace sandbox.

## How the challenge and solution are set up

`lakefile.lean` defines two non-default Lake libraries rooted in `comparator/`:

- **`ComparatorChallenge`** (`ComparatorChallenge/{Computational,Symbolic}.lean` and the per-file
  modules under `ComparatorChallenge/{Computational,Symbolic}/`): **trusted** reference statements,
  one file per theorem file in `Computational/Theorems/` and `Symbolic/Theorems/`. Each file imports
  only specification modules (`Computational/Specifications/`, `LibsignalBinary/Specifications/`,
  `Symbolic/Specifications/` — never `Proofs/`, enforced by
  `Computational/scripts/check_computational_deps.py` and
  `Symbolic/scripts/check_symbolic_deps.py`) and restates each headline theorem with the same fully
  qualified name and statement, proved with `sorry`.
- **`ComparatorSolution`** (`ComparatorSolution/{Computational,Symbolic}.lean`): two thin root
  modules that `public import` the theorem files in `Computational/Theorems/` (respectively
  `Symbolic/Theorems/`) and declare nothing themselves, exposing the repository's proved theorems
  to `comparator` unchanged.

If you change a headline theorem statement in `Computational/Theorems/` or `Symbolic/Theorems/`,
make the matching change in its `ComparatorChallenge/` file; the challenge files and the
specification modules they import are the baseline `comparator` compares against.

## Trust boundary: stock `lake comparator` vs `comparator/run.sh`

Because `comparator/run.sh` passes both `--challenge-from-export` and `--solution-from-export` to
`lake comparator`, stock `lake comparator` runs its compare, axiom-check, and kernel-replay stages
(`needsProject = false`), while `comparator/run.sh` and `comparator/ShardConfigs.lean` own the
outer build, sharding, export, and timing orchestration:

- **Stock `lake comparator` (`Lake/CLI/Check.lean`)**: `LeanExport.parseStream`, syntactic statement
  and transitive `ConstantInfo` equality (`Compare.compareAt`), axiom-cone enforcement
  (`Axioms.checkAxioms`), and sandboxed official C++ `leanchecker --silent --from-export` replay
  (mandatory on every shard).
- **Owned by `comparator/run.sh` and `comparator/ShardConfigs.lean`**:
  1. **Unsandboxed `lake build` (challenge first)**: builds `ComparatorChallenge.*` first and
     exports every referenced challenge module via official Lean 4.35 `leanexport` inside a
     read-only `bwrap` sandbox **before** building any `ComparatorSolution.*` modules.
  2. **Lean-environment sharding (`comparator/ShardConfigs.lean`)**: reads compiled public `.olean`
     headers (`Lean.readModuleData`) and `.olean.private` on declaring theorem modules only to
     resolve exact theorem locations, validate schemas strictly (requiring `challenge_module`,
     preserving `definition_names` / `external_kernels`, rejecting unknown keys), and partition
     each input config into zero-cut `Lake.Check.Config` shards via greedy largest-first
     project-module containment (`--overlap 0.80` default). Zero cut axioms or synthetic challenge
     stubs are introduced.
  3. **Solution export (`olean-export` default, `leanexport` opt-in)**: exports each solution shard
     inside read-only `bwrap` using [`sdiehl/olean-export`](https://github.com/sdiehl/olean-export)
     (`v0.6.0`, `unsafe_code = "deny"`, with 1-line `comparator/patches/olean-export-mdata.patch`
     emitting `"data":{}` on `mdata` JSON records for `LeanExport.Parse`), or official `leanexport`
     via `COMPARATOR_SOLUTION_EXPORTER=leanexport`. Because every exported solution stream is
     compared against official `leanexport` challenge output and fully replayed by `leanchecker`, a
     corrupted export causes rejection rather than a false pass.
  4. **Optional fast-fail `con-ron --verified` pre-screen & early abort**: `run.sh` defaults to
     `--kernel=official` (official Lean 4.35 `leanchecker --silent --from-export` only) because
     `computational.json` currently contains `2,296` `WordRAM/Form1` `kernel_rfl` proofs that hit
     upstream `con-ron`'s fixed expr-constructor arena capacity and uncached WHNF reduction. Pass
     `--kernel=con-ron` (used by `comparator/bench/run_slices.sh` and verified end-to-end on
     `comparator/symbolic.json`) to run `con-ron --verified` inside read-only `bwrap` across all
     shards first (aborting immediately on first failure) before launching single-threaded official
     `leanchecker` inside `lake comparator` (also aborting immediately on first failure). `con-ron`
     is built from source at pinned commit `de06320fcd` with a 1-line outer CLI stack patch
     (`STACK_BYTES = 32 GiB` in `crates/con-ron/src/driver.rs`, `0` diff and `0` untracked files in
     `crates/con-ron-core` enforced at install time), because the toolchain's bundled `con-ron`
     hardcodes a `1 GiB` worker stack that overflows on deep ARM64 separation-logic term DAGs.
  5. **Sandbox & timing wrapper**: wraps `COMPARATOR_BWRAP` with `/usr/bin/time -v` inside `bwrap`
     for per-kernel peak RSS telemetry. Strict `bwrap --unshare-all --proc /proc` is required by
     default (`COMPARATOR_SANDBOX_MODE=strict`); containerized CI runners that forbid nested
     `procfs` mounts must explicitly opt into the degraded read-only-`/proc` shim
     (`COMPARATOR_ALLOW_DEGRADED_SANDBOX=1`, recorded as `COMPARATOR_SANDBOX_MODE=container-shim`
     in logs, `timing_summary.json`, and release `pin.txt`). Host `apt-get` / `sysctl` changes are
     strictly opt-in (`COMPARATOR_INSTALL_SYSTEM_DEPS=1`).
  6. **Independent completeness check**: after all shards pass, `run.sh` reads the actual
     `<sid>.lake_config.json` files passed to `lake comparator` and verifies 100% disjoint
     theorem coverage, `definition_names` coverage, `ComparatorChallenge.` prefixes, and `std3`
     axioms.

## Measured full-suite timings, exporter comparison, & cross-config overlap

### Full 21-theorem suite (measured on 128 vCPU / 236 GiB Linux workstation)

| Config | Headlines | Exported Decls / NDJSON | `olean-export` (`bwrap`) | Parse + `Compare` + `Axioms` | `con-ron --verified` (`--jobs=8`) | Official `leanchecker` (`bwrap`) | Verdict |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| `comparator/symbolic.json` | 14 | `247,569` (`17.4 GiB`) | `235s` (`3.9m`) | `1,651s` / `23.8 GiB` | **`5,510s` (`1h 32m`) / `24.2 GiB` PASS** | **`37,522s` (`10h 25m`) / `35.6 GiB` PASS** | **PASS** (`39,173s` `lake comparator` vs `42,113s` / `49.9 GiB` legacy) |
| `comparator/computational.json` | 7 | `592,558` (`33.5 GiB`; `562,160` / `32.0 GiB` post-`#1608`) | `392s–555s` (`6.5–9.3m`) | **`5,146s` (`1h 26m`) / `45.3 GiB` PASS** | Declined / stalled on `WordRAM/Form1` `kernel_rfl` | Exceeded host 24h watchdog (`86,437s` SIGTERM, `45.6 GiB` RSS) | Statement + axiom check PASS; full replay >24h single-threaded |

### Exporter head-to-head (`leanexport` vs `olean-export`)

Head-to-head comparison on the 3 Carbon V2 slice configs (`comparator/bench/`), verifying exact
declaration-set agreement (`0` declarations unique to either exporter on all 3 slices):

| Slice | Mode | Decls | Official `leanexport` | `olean-export` (`-j 16`) | Speedup | Decl Set Diff |
| --- | --- | ---: | ---: | ---: | ---: | --- |
| `s1_sym_model` (`76.1 MiB`) | challenge-checked (`10` headlines) | 10,336 | `8.17s` | `2.88s` | `2.8x` | `0` |
| `s4_arm64_sha256` (`191.4 MiB`) | self-comparison benchmark | 14,818 | `42.08s` | `7.22s` | `5.8x` | `0` |
| `s3_arm64_mlkem` (`375.2 MiB`) | self-comparison benchmark | 17,873 | `38.07s` | `8.34s` | `4.6x` | `0` |

### Cross-config overlap trade-off

Within `computational.json` (7 headlines, `5,876` project modules) and `symbolic.json` (14
headlines, `3,421` project modules), greedy largest-first containment (`--overlap 0.80`) eliminates
all intra-config duplicate replay (`1` computational shard + `1` symbolic shard on the current
tree, while automatically splitting any future disjoint theorem families). Across the two full
NDJSON exports, **`217,688` exported declarations are shared** (`36.7%` of `computational`'s
`592,558` declarations and **`87.9%` of `symbolic`'s `247,569` declarations**; union `622,439`,
with only `29,881` symbolic-only declarations — mirroring the `2,670` shared project modules, `45%`
of computational and `78%` of symbolic, overwhelmingly `LibsignalBinary.Proofs` and
`arm64-semantics`). Because each config runs as an independent zero-cut `lake comparator`
invocation, eliminating that cross-config replay requires either a single merged CLI config (with a
combined `ComparatorChallenge` root module when RAM permits) or compositional cut-point
verification in upstream `lake comparator`.

## Files in `comparator/`

| File | Role |
| --- | --- |
| `ComparatorChallenge/`, `ComparatorSolution/` | Trusted reference statements (`sorry` bodies importing only `Specifications/`) and thin solution root barrels importing `{Computational,Symbolic}/Theorems/`. |
| `computational.json`, `symbolic.json` | Canonical headline theorem configs pairing `ComparatorChallenge.<Side>` with `ComparatorSolution.<Side>` and restricting `permitted_axioms` to `propext`, `Quot.sound`, and `Classical.choice`. |
| `ShardConfigs.lean` | Lean 4.35 `.olean`-based dynamic zero-cut sharder and strict config validator (`--unit-test`, `--self-test`, `--dry-run`, `--validate-targets`, `--challenge-plan`). |
| `patches/` | Minimal outer patches applied by `install-tools.sh`: `con-ron-stack-32gib.patch` (outer CLI `STACK_BYTES` `1 GiB -> 32 GiB` virtual worker stack, `0` diff / `0` untracked files in `crates/con-ron-core`) and `olean-export-mdata.patch` (1-line `"data":{}` `mdata` JSON format fix). |
| `bench/` | Reproducible slice configs (`s1_sym_model.json` challenge-checked headlines; `s4_arm64_sha256.json` and `s3_arm64_mlkem.json` self-comparison replay benchmarks) and `run_slices.sh` (`con-ron` + `leanchecker` + `nl-fast` replay check). |
| `install-tools.sh` | Verifies `lean-toolchain` (`v4.35.0`), `lake comparator`, `leanexport`, `leanchecker`, and strict `bwrap` (opt-in degraded container shim and opt-in system deps), builds pinned `con-ron`, `olean-export`, and optional `nl-fast` (`--no-nl-fast`), runs `ShardConfigs.lean --unit-test`, and writes `<out>/env`. |
| `run.sh` | Cleans stale log state, builds and exports `ComparatorChallenge.*` first via official `leanexport` in `bwrap`, builds `ComparatorSolution.*`, shards via `ShardConfigs.lean`, exports solution NDJSONs, runs fast-fail `con-ron --verified` pre-screen followed by `lake comparator` (`Compare.compareAt`, `Axioms.checkAxioms`, mandatory official `leanchecker`), measures cross-shard declaration overlap, writes `timing_summary.json`, and verifies 100% coverage against the actual `<sid>.lake_config.json` files on disk. |

## Theorems checked

Computational (`computational.json`), every promoted theorem of `Computational/Theorems/`
(clean modular, reduction-free abstract Word-RAM statements in
`Computational/Specifications/*/HeadlineClean.lean` and `LibsignalCli/ConcreteProfiles.lean`,
plus `Kyber1024Delta.lean` and `CliBinaryPq.lean`):

| Paper / Role | Theorem |
| --- | --- |
| Lemma 1 | `SignalPqxdh.Security.headlineδ` (`PqxdhCorrectAndSecure`) |
| Lemma 2 | `CryptoVerification.E2E.session_secure` (`SessionSecure`) |
| Lemma 3 | `CryptoVerification.E2E.model_secure_abstract` (`ModelSecure`) |
| Kyber-1024 `δ_kem` | `CryptoVerification.E2E.kyber1024_kem_delta_correct` |
| Lemma 4 | `CryptoVerification.SignalSession.libsignal_cli_pq_binary_correct` (`CliPqxdhBinaryCorrect cliElfBytes`) |
| KEM-generic CLI security | `CryptoVerification.LibsignalCli.libsignal_cli_pq_secure_elf_binary_any_kem` (`CliBinaryCorrectAndSecureAnyKem cliElfBytes`) |
| Main Theorem (`keygen`-backed) | `CryptoVerification.LibsignalCli.libsignal_cli_pq_secure_elf_binary` (`CliBinaryKeygenSecure cliElfBytes`) |
| Concrete `(t, ε) → (t', ε')` (Clause 1, `keygen`) | `CryptoVerification.LibsignalCli.libsignal_cli_pq_concrete_secure_clause1` (`CliBinaryConcreteSecureClause1 cliElfBytes`) |
| Contrapositive Refutation (Clause 1, `keygen`) | `CryptoVerification.LibsignalCli.libsignal_cli_pq_attack_breaks_clause1` (`CliBinaryAttackBreaksClause1 cliElfBytes`) |
| Concrete `(t, ε) → (t', ε')` (Clause 2, `keygen`) | `CryptoVerification.LibsignalCli.libsignal_cli_pq_concrete_secure_clause2` (`CliBinaryConcreteSecureClause2 cliElfBytes`) |
| Contrapositive Refutation (Clause 2, `keygen`) | `CryptoVerification.LibsignalCli.libsignal_cli_pq_attack_breaks_clause2` (`CliBinaryAttackBreaksClause2 cliElfBytes`) |

### Option 1 Challenge Amendment (Canonical Modular Switchover & `keygen`-Backed Main Theorem)

The computational challenge (`ComparatorChallenge/Computational/{Lemmas,Main}.lean` and
`comparator/computational.json`) was minimally amended from the monolithic `*Abstract` / CPS
`HeadlineKeygenAbstract` statements to the clean direct-style modular statements
(`HeadlineClean.lean` and `HeadlineKeygenClean.lean`) plus the four `keygen`-backed concrete
`(t, ε) → (t', ε')` and contrapositive refutation corollaries (`ConcreteProfiles.lean`):

1. **Exact declaration change:**
   - `SignalPqxdh.Security.headlineδ`: `PqxdhCorrectAndSecureAbstractδ` → `PqxdhCorrectAndSecure`
   - `CryptoVerification.E2E.session_secure`: `SessionSecureAbstract` → `SessionSecure`
   - `CryptoVerification.E2E.model_secure_abstract`: `ModelSecureAbstract` → `ModelSecure`
   - `CryptoVerification.LibsignalCli.libsignal_cli_pq_secure_elf_binary_any_kem`:
     `CliPqxdhBinaryCorrectAndSecureAnyKemAbstract cliElfBytes` →
     `CliBinaryCorrectAndSecureAnyKem cliElfBytes`
   - `CryptoVerification.LibsignalCli.libsignal_cli_pq_secure_elf_binary`:
     `CliPqxdhBinarySecureWithKeygenAbstract cliElfBytes` → `CliBinaryKeygenSecure cliElfBytes`
     (clean direct-style, L4-decoupled `HeadlineKeygenClean.lean`)
   - Four `keygen`-backed concrete-security / contrapositive-refutation main corollaries on
     `cliElfBytes`: `libsignal_cli_pq_{concrete_secure,attack_breaks}_clause{1,2}`.
   - `kyber1024_kem_delta_correct`, `libsignal_cli_pq_binary_correct`, and all 14 symbolic theorems
     (`symbolic.json`) are byte-for-byte unchanged.
2. **Non-vacuity & honest-implementation coverage:**
   - Machine-checked parameter inhabitance and honest non-vacuity witnesses (`w = 64`, `w = 96`,
     `w = 128`, `w = 130`, `w = 178`, including `SetupMatchesKeygen` witnesses
     `keygenSmallCliBudget64` and `keygenTeamCliBudget96` as well as pre-`keygen`
     `smallCliBudget64` and `moderateTeamCliBudget96`) live in
     `Computational/Specifications/Complexity/NonVacuity.lean`,
     `Computational/Proofs/WordRAM/Abstract/ConcreteProfileProofs.lean`, and
     `Computational/Proofs/WordRAM/Abstract/NonVacuityWitness.lean`.
   - `CliPqxdhElfCorrect elf` on `cliElfBytes` under hook-free `Program.pureMem` (1 GiB physical
     memory, zero OOM excuse, only `DEV-CLI22` `SampleNTT` divergence excuse) is proved in `L4`
     and kept decoupled from the `keygen`-backed Main Theorem statement closure.
3. **Zero-weakening equivalence proof (`std3`-only):**
   - All **23 kernel-checked bidirectional `old ↔ new` equivalence theorems** (`*_iff_abstract`,
     covering PQXDH, HNDL/Hybrid, Session, Composition, pre-`keygen` Concrete/AnyKem CLI, and
     `keygen`-backed CLI `cliKeygenRunnerSecure_iff_abstract` /
     `cliBinaryKeygenSecure{At,}_iff_abstract` under `std3` axioms only, `0 sorry`) live in
     `Computational/Proofs/IntermediateSpecs/LegacyHeadlines/HeadlineEquiv.lean`.
   - Every switched theorem is therefore provably **logically equivalent** (`↔`) to its pre-amendment
     monolithic statement (zero semantic weakening, zero omitted premises, zero softened bounds),
     while the four added concrete `(t, ε) → (t', ε')` / refutation corollaries strictly enlarge the
     checked theorem set.

Symbolic (`symbolic.json`), every theorem of `Symbolic/Theorems/`:

| File | Theorems |
| --- | --- |
| `Security.lean` (headline) | `Proven.Security.signal_session_secure` |
| `Refinement.lean` | `Proven.Refinement.real_prims_admissible`, `Proven.Refinement.comp_refines_cli` |
| `RefinementPreservation.lean` | `Proven.RefinementPreservation.comp_refinement_preservation_cli` |
| `ModelSecurity.lean` | `Proven.ForwardSecrecy.forward_secrecy`, `Proven.PostCompromiseSecurity.post_compromise_security`, and in `Proven.Handshake`: `alice_initiator_secrecy`, `bob_responder_secrecy`, `authentication`, `peer_authentication`, `handshake_forward_secrecy`, `kci_resistance`, `session_independence`, `hndl_resistance` |

## Running comparator & slice checks

Running `comparator/install-tools.sh`, `comparator/run.sh`, and `comparator/bench/run_slices.sh`
requires Linux (`bubblewrap` / `bwrap` namespace sandboxing, as required by `lake comparator`).

First build the default libraries, the `libsignal-cli` ELF (and verify its SHA-256 pin), and
`CliElfLib` from the repository root as described in [`../README.md`](../README.md#building-and-verifying):
`lake exe cache get`, `lake build`, `./scripts/cli-elf-stock --stdbin --build`,
`./scripts/cli-elf-stock --stdbin --verify-pin --lean-mod LibsignalBinary/Specifications/SignalSession/CliElf.lean`,
and `lake build --no-ansi CliElfLib`. Then install the comparator tools and run `comparator/run.sh`:

```bash
# 1. Verify lake comparator + strict bwrap and build pinned con-ron, olean-export, and nl-fast
#    (pass `--no-nl-fast` if only running `comparator/run.sh`):
comparator/install-tools.sh .lake/comparator-tools
set -a; source .lake/comparator-tools/env; set +a

# 2. Fast slice check (`S1` challenge-checked + `S4` self-comparison benchmark + `nl-fast`):
comparator/bench/run_slices.sh --ci

# 3. Full check of all 21 Computational & Symbolic headline theorems (official leanchecker):
ulimit -S -s 524288
lake build --no-ansi CliElfLib ComparatorChallenge ComparatorSolution
COMPARATOR_LOG_DIR=.lake/comparator-logs comparator/run.sh

# 4. Optional: add fast-fail con-ron --verified pre-screen (verified end-to-end on symbolic.json):
COMPARATOR_LOG_DIR=.lake/comparator-logs-sym comparator/run.sh --kernel=con-ron comparator/symbolic.json

# 5. Optional: export solution closures with official leanexport instead of olean-export:
COMPARATOR_SOLUTION_EXPORTER=leanexport COMPARATOR_LOG_DIR=.lake/comparator-logs comparator/run.sh
```
