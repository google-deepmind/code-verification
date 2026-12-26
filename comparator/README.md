# Comparator check of the headline theorems

This directory uses Lean 4.37's built-in `lake comparator` together with Lean FRO's Aeneas-verified Rust kernel [`leanprover/con-ron`](https://github.com/leanprover/con-ron) to verify all 24 headline theorems in `Computational/Theorems/` and `Symbolic/Theorems/` against immutable reference statements in `ComparatorChallenge/`. For each theorem, `lake comparator` checks that:

1. the theorem in the solution has the exact statement of the challenge, and every constant the statement transitively references (plus Lean's kernel primitives and `Quot` builtins) is identical in both;
2. its proof depends only on the standard Lean axioms `propext`, `Quot.sound`, and `Classical.choice`, with no `unsafe` or `partial` declarations;
3. the exported proof closure replays from scratch in Lean 4.37's official C++ kernel (`leanchecker --silent --from-export`), and optionally in a fast-fail pre-screen with `con-ron --verified`, each isolated inside a `bubblewrap` (`bwrap`) Linux namespace sandbox.

## Challenge and solution layout

`lakefile.lean` defines two non-default Lake libraries rooted in `comparator/`:

- **`ComparatorChallenge`** (`ComparatorChallenge/{Computational,Symbolic}.lean` and per-file modules beneath them): **trusted** reference statements matching `Computational/Theorems/` and `Symbolic/Theorems/`. Each file imports only specification modules (never `Proofs/`, enforced by `check_computational_deps.py` and `check_symbolic_deps.py`) and restates each headline theorem with the same fully qualified name and statement, using `sorry`.
- **`ComparatorSolution`** (`ComparatorSolution/{Computational,Symbolic}.lean`): two thin modules that `public import` the proved theorem files and declare nothing themselves.

Any change to a headline theorem statement in `Computational/Theorems/` or `Symbolic/Theorems/` requires the matching update in `ComparatorChallenge/`.

## Trust boundary: `lake comparator` vs `comparator/run.sh`

`comparator/run.sh` passes `--challenge-from-export` and `--solution-from-export` to `lake comparator`. Stock `lake comparator` performs stream parsing, syntactic statement and transitive `ConstantInfo` equality checks, axiom-cone enforcement, and sandboxed official C++ `leanchecker` replay. `comparator/run.sh` and `comparator/ShardConfigs.lean` handle outer orchestration:

1. **Challenge-first build, export, and SHA-256 pinning:** builds `ComparatorChallenge.*` first, captures `LEAN_PATH` once before any solution target builds, and exports every referenced challenge module via official `leanexport` inside a read-only `bwrap` sandbox before building `ComparatorSolution.*`. Each `challenge.<cid>.ndjson` is marked read-only (`0444`) and its SHA-256 digest is recorded in memory in the parent `run.sh` process alongside `comparator/run.sh`, `comparator/run_helpers.py`, `comparator/ShardConfigs.lean`, the input config files, and every discovered workspace/dependency `lakefile.{lean,toml}`, `lake-manifest.json`, `lean-toolchain`, and `include_lake_file` target.
2. **Sandboxed solution build and integrity checkpoints:** runs the solution `lake build` inside `bwrap` (`--unshare-all`, no network, `TMPDIR=/tmp`) with the repository mounted writable for solution build outputs while overlaying `comparator/`, `challenge/` (if present), `.lake/comparator-tools/` and comparator tool binaries, all workspace and dependency `lakefile.{lean,toml}`, `lake-manifest.json`, `lean-toolchain`, `include_lake_file` targets, existing `.lake/config/` directories, explicit config files, and pre-built `ComparatorChallenge` `.olean`s read-only (`--ro-bind`), isolating any host `LAKE_CACHE_DIR` via a copy-on-write `--tmp-overlay` (falling back to a disposable isolated copy when overlayfs is unavailable in a container, preventing cross-run cache poisoning while preserving cache hits), and masking `$log_dir` (which holds `challenge.*.ndjson` and `work_dir`) behind an empty `--tmpfs`. Post-build sharding runs `lean --run comparator/ShardConfigs.lean` inside `bwrap` (with `$repo_root` read-only, `$work_dir` writable, `$export_dir` masked via `--tmpfs`, zero network, and Step-1 captured `LEAN_PATH` — never `lake env`), and `lake comparator` runs from an empty `$work_dir/comparator-cwd` directory so no workspace or dependency lakefile is evaluated outside the sandbox after Step 2. Immediately after solution build, after solution export (before replay), and after replay, `run.sh` re-verifies every `challenge.<cid>.ndjson` (rejecting symlinks), shard challenge symlink, and pinned comparator/lakefile path against its in-memory SHA-256 digest, failing closed on any mismatch. Opting out of the build sandbox requires `COMPARATOR_ALLOW_UNSANDBOXED_SOLUTION_BUILD=1` (logged as a warning and recorded in `timing_summary.json`; SHA-256 verification remains enforced).
3. **Dynamic zero-cut sharding (`ShardConfigs.lean`):** inspects compiled `.olean` headers to resolve theorem locations, validates config schemas strictly, and partitions each config into zero-cut shards by largest-first module containment (`--overlap 0.80` default) without introducing cut axioms or synthetic stubs.
4. **Solution export (`olean-export` default, `leanexport` opt-in):** exports each solution shard inside read-only `bwrap` via [`sdiehl/olean-export`](https://github.com/sdiehl/olean-export) (`v0.10.0`, `unsafe_code = "deny"`), or official `leanexport` when `COMPARATOR_SOLUTION_EXPORTER=leanexport` is set. Because every solution stream is compared against official `leanexport` challenge output and replayed by `leanchecker`, a corrupted export causes rejection rather than a false pass.
5. **Kernel selection:** `run.sh` defaults to `--kernel=official` (official `leanchecker` only). Passing `--kernel=con-ron` runs `con-ron --verified` on the exported NDJSON stream inside read-only `bwrap` first as a fast-fail pre-screen (verified end-to-end via `run.sh` on both `symbolic.json` and the full 9-headline `computational.json`, see table below). `con-ron` is built at pinned commit `de06320fcd` with a 1-line outer CLI worker-stack increase (`STACK_BYTES = 32 GiB`, zero diff in `crates/con-ron-core`) to handle deep ARM64 separation-logic term DAGs.
6. **Sandbox and telemetry:** requires strict `bwrap --unshare-all --proc /proc` by default (`COMPARATOR_SANDBOX_MODE=strict`), wrapping kernel invocations with `/usr/bin/time -v`. Containerized CI runners that forbid nested `procfs` mounts must opt in explicitly via `COMPARATOR_ALLOW_DEGRADED_SANDBOX=1` (recorded in logs and `timing_summary.json`, while preserving mount and network namespace isolation for the solution build, exporters, and kernels). Host system package/sysctl changes require `COMPARATOR_INSTALL_SYSTEM_DEPS=1`.
7. **Post-run coverage audit:** verifies 100% disjoint theorem coverage, `definition_names` coverage, `ComparatorChallenge.` prefixes, and standard axioms across the actual shard configs passed to `lake comparator`.

### Threat model and single-checkout limitations

`comparator/run.sh` is designed to audit a repository checkout against its held-out `ComparatorChallenge/` statements with strong defense-in-depth:

- **What `run.sh` isolates (under `COMPARATOR_SANDBOX_MODE=strict`):** during the solution `lake build`, solution elaborators and build hooks run in isolated mount/PID/IPC/UTS/user/network namespaces (`--unshare-all --proc /proc`), cannot access the network, cannot modify `comparator/`, `challenge/`, `.lake/comparator-tools/`, any workspace or dependency `lakefile.{lean,toml}`, `lake-manifest.json`, `lean-toolchain`, `include_lake_file` target, existing `.lake/config/` directory, pre-built `ComparatorChallenge` `.olean`s, or the host `LAKE_CACHE_DIR` (isolated via `--tmp-overlay` CoW or a disposable isolated copy), and cannot read or overwrite pre-exported `challenge.*.ndjson` streams or `work_dir` state. Post-build sharding (`lean --run comparator/ShardConfigs.lean`) runs inside `bwrap` (read-only repo, writable `$work_dir` only, masked `$export_dir`, zero network) and replay (`lake comparator` in an empty `$work_dir/comparator-cwd`) never invokes `lake env` or reloads repository/dependency lakefiles. In-memory SHA-256 verification after solution build, before replay, and after replay fails closed if any challenge stream, shard link, comparator script/config, or workspace lakefile changes on disk. Exporters and kernel checkers run inside read-only `bwrap` sandboxes.
- **Degraded `container-shim` caveat (`COMPARATOR_ALLOW_DEGRADED_SANDBOX=1`):** on containerized CI runners that forbid nested `procfs` mounts, `bwrap-container-shim` bind-mounts host `/proc` read-only without a PID namespace and uses `--unshare-user-try`. When unprivileged user namespaces are unavailable (so sandboxed and host processes share the same UID without userns separation), `/proc/<pid>/root` or `/proc/<pid>/fd` of host processes may expose paths outside the mount namespace; `container-shim` is therefore strictly weaker than `strict` mode (and in-memory SHA-256 checks still catch post-hoc tampering of pinned challenge streams and comparator files).
- **Shared CI module caches and sequential multi-slice checkouts:**
  - CI workflows (`.github/workflows/comparator-reusable.yml` and `.github/workflows/comparator-slices.yml`) restore pre-built Lean module cache artifacts produced by upstream unsandboxed CI builds (`ci.yml`) for build speed. While every exported proof closure is still independently compared against the pre-exported challenge and replayed from scratch in `leanchecker` (and optionally `con-ron`), defending against a compromised upstream cache requires cold builds in isolated environments without restoring shared caches.
  - Sequential multi-config scripts running in a single checkout (such as `comparator/bench/run_slices.sh --ci`, which runs challenge-checked `S1` followed by self-comparison benchmark `S4`) share one working tree: an adversarial earlier slice's solution build could modify tracked `.lean` sources before a later slice's Step 1 runs. Multi-config adversarial audits should isolate each config in its own clean checkout or container.
- **What single-checkout `run.sh` does *not* isolate (fundamental limit):** because `run.sh` operates inside one shared checkout and OS user, Step 1 (`challenge-build`) evaluates the repository's `lakefile.lean` (and dependency lakefiles) outside `bwrap` before challenge export begins, and non-overlaid files in the checkout (such as solution source/build directories and `.lake/packages/*/.lake/build`) remain writable during Step 2. Hardening `run.sh` therefore closes solution-elaborator overwrites of pre-exported challenge streams, comparator scripts, dependency lakefiles, and shared Lake caches, but is **not** a complete security boundary against an actively adversarial `lakefile.lean` or hostile repository.
- **Verifying truly adversarial / untrusted submissions:** separate untrusted compilation from trusted verification at the OS, container, or VM boundary:
  1. Export `challenge.*.ndjson` from a clean, trusted challenge checkout (pinning its SHA-256) in a trusted environment.
  2. Compile the untrusted solution in a separate, disposable container/VM with no access to the trusted checkout, challenge streams, or comparator tools, and copy out only the exported `solution.ndjson` (or `.olean`s to export inside a read-only sandbox) as untrusted data.
  3. Run `lake comparator --challenge-from-export=... --solution-from-export=...` (and `leanchecker` / `con-ron`) in the clean trusted environment so the verifier never executes the untrusted submission's `lakefile.lean` or Lean elaborators.

## Theorems checked

### Computational (`computational.json`, 10 theorems)

Statements live in `Computational/Specifications/` (`Pqxdh/Security/ReadableHeadline.lean`, `Session/ReadableHeadline.lean`, `Composition/ReadableHeadline.lean`, `LibsignalCli/ReadableHeadlines.lean`, `LibsignalCli/ConcreteBenchmark.lean`, `LibsignalCli/Kyber1024Delta.lean`) and `LibsignalBinary/Specifications/SignalSession/CliBinaryPq.lean`.

| Paper / Role | Theorem |
| --- | --- |
| Lemma 1 (PQXDH) | `SignalPqxdh.Security.headlineδ` |
| Lemma 2 (single session) | `CryptoVerification.E2E.session_secure` |
| Lemma 3 (composition) | `CryptoVerification.E2E.model_secure_abstract` |
| Kyber-1024 $\delta_{\mathrm{kem}}$ | `CryptoVerification.E2E.kyber1024_kem_delta_correct` |
| Lemma 4 (binary refinement) | `CryptoVerification.SignalSession.libsignal_cli_pq_binary_correct` |
| Theorem 2a (standard model) | `CryptoVerification.LibsignalCli.libsignal_cli_pq_secure_standard_model` |
| Theorem 2b (random-oracle HKDF) | `CryptoVerification.LibsignalCli.libsignal_cli_pq_secure_random_oracle_hkdf` |
| Theorem 2c (post-quantum HNDL, standard model) | `CryptoVerification.LibsignalCli.libsignal_cli_pq_secure_post_quantum_hndl` |
| Concrete $T_A = 2^{64}$ benchmark (Clause 1) | `CryptoVerification.LibsignalCli.libsignal_cli_pq_benchmark_clause1` |
| Concrete $T_A = 2^{64}$ benchmark (Clause 2) | `CryptoVerification.LibsignalCli.libsignal_cli_pq_benchmark_clause2` |

### Symbolic (`symbolic.json`, 14 theorems)

| File (`Symbolic/Theorems/`) | Theorems |
| --- | --- |
| `Security.lean` (Theorem 1) | `Proven.Security.signal_session_secure` |
| `Refinement.lean` | `Proven.Refinement.real_prims_admissible`, `Proven.Refinement.comp_refines_cli` |
| `RefinementPreservation.lean` | `Proven.RefinementPreservation.comp_refinement_preservation_cli` |
| `ModelSecurity.lean` | `Proven.ForwardSecrecy.forward_secrecy`, `Proven.PostCompromiseSecurity.post_compromise_security`, and 8 `Proven.Handshake.*` properties (`alice_initiator_secrecy`, `bob_responder_secrecy`, `authentication`, `peer_authentication`, `handshake_forward_secrecy`, `kci_resistance`, `session_independence`, `hndl_resistance`) |

## Measured timings and overlap

### Full-suite baseline (128 vCPU / 236 GiB Linux workstation)

*(Baseline below was measured on 23 headlines—9 computational + 14 symbolic—prior to adding the 10th computational HNDL headline; both configs currently shard into 1 shard each. `ShardConfigs.lean` caps default `--jobs` at `4` on `>= 96 GiB` hosts and `2` below, overridable via `COMPARATOR_JOBS`, to avoid per-worker RSS multiplication on 25+ GiB exports.)*

| Config | Headlines | Exported Decls / NDJSON | `olean-export` (`bwrap`) | Parse + Compare + Axioms | `con-ron --verified` (`--jobs=8`) | Official `leanchecker` (`bwrap`) | Verdict |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| `comparator/symbolic.json` | 14 | `274,457` (`12,770 MiB`) | `121s` (`2.0m`) | `9m 38s` PASS | `18m 07s` / `24.73 GiB` PASS | `6h 15m 49s` / `19.01 GiB` PASS | PASS |
| `comparator/computational.json` | 9 | `579,235` (`27,036 MiB`) | `232s` (`3.9m`) | `22m 27s` PASS | `53m 38s` / `52.47 GiB` PASS | Exceeded 24h watchdog (single-threaded) | Statement + axiom + `con-ron` PASS; official `leanchecker` >24h single-threaded |

### Exporter comparison (`leanexport` vs `olean-export`)

Measured on the three slice configs in `comparator/bench/` with exact declaration-set agreement (`0` diff on all three):

| Slice | Mode | Decls | Official `leanexport` | `olean-export` (`-j 16`) | Speedup |
| --- | --- | ---: | ---: | ---: | ---: |
| `s1_sym_model` (`76.1 MiB`) | challenge-checked (10 headlines) | 10,336 | `8.17s` | `2.88s` | `2.8x` |
| `s4_arm64_sha256` (`191.4 MiB`) | self-comparison benchmark | 14,818 | `42.08s` | `7.22s` | `5.8x` |
| `s3_arm64_mlkem` (`375.2 MiB`) | self-comparison benchmark | 17,873 | `38.07s` | `8.34s` | `4.6x` |

### Cross-config overlap

Greedy largest-first containment (`--overlap 0.80`) eliminates intra-config duplicate replay (`1` computational shard + `1` symbolic shard). Across the two full exports, ~218k exported declarations are shared (~88% of symbolic and ~37% of computational, mostly `LibsignalBinary.Proofs` and `asm-verify`). Avoiding cross-config replay would require either a single merged config or compositional cut-point verification in upstream `lake comparator`.

## Files in `comparator/`

| File | Role |
| --- | --- |
| `ComparatorChallenge/`, `ComparatorSolution/` | Trusted reference statements (`sorry` bodies importing only `Specifications/`) and thin solution root barrels importing `{Computational,Symbolic}/Theorems/`. |
| `computational.json`, `symbolic.json` | Canonical headline theorem configs restricting `permitted_axioms` to `propext`, `Quot.sound`, and `Classical.choice`. |
| `ShardConfigs.lean` | `.olean`-based dynamic zero-cut sharder and strict config validator. |
| `patches/` | Minimal outer patches applied by `install-tools.sh`: `con-ron-stack-32gib.patch` (`32 GiB` outer worker stack, zero diff in `con-ron-core`). |
| `bench/` | Slice configs (`s1_sym_model.json`, `s4_arm64_sha256.json`, `s3_arm64_mlkem.json`) and `run_slices.sh`. |
| `install-tools.sh` | Verifies `lean-toolchain` (`v4.37.0`), `lake comparator`, `leanexport`, `leanchecker`, and strict `bwrap`; builds pinned `con-ron`, `olean-export`, and optional `nl-fast`; writes `<out>/env`. |
| `run.sh` | Builds and exports challenges first (pinning in-memory SHA-256 digests), runs the solution `lake build` inside `bwrap` with read-only `comparator/`/`challenge/` overlays and `--tmpfs` over `$log_dir`, re-verifies challenge/comparator SHA-256 digests before and after export/replay, shards via `ShardConfigs.lean`, exports solution NDJSONs, runs optional `con-ron` pre-screen and mandatory `lake comparator` (`leanchecker`), writes `timing_summary.json`, and audits 100% theorem coverage. |
| `run_helpers.py` | Standalone Python helpers invoked by `run.sh` (plan/config queries, sandboxed solution-build `bwrap` command builder, fail-closed SHA-256 and shard challenge-link verification, split `.olean` root merging, RAM-aware scheduling, RSS monitoring, PTY-timestamped `lake comparator` execution, parallel NDJSON scanning / summary rendering, and post-run coverage verification). |

## Running comparator and slice checks

Running `install-tools.sh`, `run.sh`, and `bench/run_slices.sh` requires Linux with `bubblewrap` (`bwrap`). First build the default libraries, the pinned `libsignal-cli` ELF, and `CliElfLib` as in [`../README.md`](../README.md#building-and-verifying), then run:

```bash
# 1. Verify lake comparator + strict bwrap and build pinned con-ron, olean-export, and nl-fast
#    (pass `--no-nl-fast` if only running `comparator/run.sh`):
comparator/install-tools.sh .lake/comparator-tools
set -a; source .lake/comparator-tools/env; set +a

# 2. Fast slice check (`S1` challenge-checked + `S4` self-comparison benchmark + `nl-fast`):
comparator/bench/run_slices.sh --ci

# 3. Full check of all 24 Computational & Symbolic headline theorems (official leanchecker):
#    Pre-build only `CliElfLib` and `ComparatorChallenge` on the host; `comparator/run.sh` builds
#    `ComparatorSolution` inside `bwrap` after exporting and SHA-256-pinning the challenges.
ulimit -S -s 524288
lake build --no-ansi CliElfLib ComparatorChallenge
COMPARATOR_LOG_DIR=.lake/comparator-logs comparator/run.sh

# 4. Optional: add fast-fail con-ron --verified pre-screen (verified via run.sh on symbolic.json and 9-headline computational.json):
COMPARATOR_LOG_DIR=.lake/comparator-logs-sym comparator/run.sh --kernel=con-ron comparator/symbolic.json

# 5. Optional: export solution closures with official leanexport instead of olean-export:
COMPARATOR_SOLUTION_EXPORTER=leanexport COMPARATOR_LOG_DIR=.lake/comparator-logs comparator/run.sh
```
