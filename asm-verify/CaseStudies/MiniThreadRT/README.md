# `CaseStudies.MiniThreadRT`: Modular Verification of a Minimal C Concurrency Runtime & 10 Concurrent Programs

Whole-binary AArch64 machine-code verification of **multi-threaded panic-freedom** for 10 freestanding static Linux (`ET_EXEC`) concurrent C programs built on **`MiniThreadRT`** (`mt_*`: 34 functions / 444 instructions total), verified modularly through a **sealed, human-readable runtime Hoare-triple interface** (`Proofs/Runtime/Interface.lean`, audited using `ProofLib.Arm64.Concurrent.Dsl` `mt_c_spec` / `mt_fn_spec%` in `Testing/RuntimeSpecs.lean`).

Each program reads arbitrary bytes from `stdin` (capped at 64 KiB), runs a multi-threaded workload over `MiniThreadRT`, and calls `mt_panic(...)` (writing to `stderr` and calling `SYS_exit_group(2)`) on any invariant violation. Proving `Arm64.Process.ElfPartialRunsTo` with `MtPanicFreePost` (`exitCode = 0`, `signal = none`, `stderr = []`) and `oom := fun _ _ => False` across all `inputs.Valid` establishes whole-binary multi-threaded memory/syscall safety, zero-OOM execution, and self-check panic-freedom on every terminating run under the sequentially consistent interleaved multi-thread operational semantics (`Arm64.Trusted.Process.MtSemantics`). Because `ElfPartialRunsTo` is a **partial-correctness** judgment, it makes **no termination or deadlock-freedom claim**: deadlocked (`FUTEX_WAIT` stutter), spin-livelocked, or `clone`-retry-divergent runs satisfy the statement vacuously.

## Specification & Modular Runtime Architecture

- **Precondition (`MtPre`):** `inputs.Valid` (standard Linux `execve(2)` validity; `stdin`, `argv`, `envp`, `auxv`, and stdio flags are completely unconstrained).
- **Postcondition (`MtPanicFreePost`):** `out.exitCode = 0#64 ∧ out.signal = none ∧ out.stderr = []`.
- **Whole-binary contract (`MtPanicFreeStmt`):** `Arm64.Process.ElfPartialRunsTo elfBytes MtPre MtPanicFreePost (oom := fun _ _ => False)` under `Program.pureMem` (`MtStep` + `Syscall.standard`, zero external hooks).
- **Sealed Runtime Interface (`Proofs/Runtime/Interface.lean` + `Testing/RuntimeSpecs.lean`):**
  Every `mt_*` runtime primitive (`mt_spawn`, `mt_mutex_*`, `mt_atomic_i64_*`, `mt_atomic_u64_*`, `mt_wg_*`, `mt_chan_*`, `mt_cond_*`, `mt_barrier_*`, `mt_once_*`, `mt_read_stdin_limit`, `mt_memeq`, `mt_crc32_update`, `mt_merge_u64`, `mt_sort_u64`, `_start`) is specified via an opaque, sealed `MiniThreadRTIface` structure whose predicates (`RuntimeCode`, `Mutex`, `AtomicI64`, `AtomicU64`, `WaitGroup`, `Chan`, `Cond`, `Barrier`, `OnceCell`) are never unfolded by client program proofs. All 10 concurrent program proofs are parameterized over an abstract `rt : MiniThreadRTIface` and instantiate the verified concrete runtime (`Proofs/Runtime/Impl.lean`) only at the final whole-binary `ElfBridge` link step; `Testing/RuntimeSpecs.lean` exposes and type-checks every top-level runtime Hoare triple directly using `ProofLib.Arm64.Concurrent.Dsl` (`mt_c_spec` / `mt_fn_spec%`) for human review.

## Build and Audit

```bash
# Verify byte-for-byte reproducibility of all 10 static AArch64 ELFs (optional, requires Zig 0.17.1):
./CaseStudies/MiniThreadRT/Implementation/build.sh --check

# Build all proofs and end-to-end theorems & run strict axiom audit:
timeout 600 lake -d CaseStudies/MiniThreadRT build --no-ansi
./scripts/axiom-audit --strict --batch CaseStudies.MiniThreadRT.Theorems
```

## Package Layout

| File / Directory | Role | Purpose |
|---|---|---|
| [`Spec/Top.lean`](Spec/Top.lean) | `Role::Spec` | Frozen SHA-256-pinned `ET_EXEC` binaries (`file_bytes%`), `MtPre`, `MtPanicFreePost`, `MtPanicFreeStmt`, all 10 concurrent program statements, and `AllTenMtPanicFreeStmt`. |
| [`Spec.lean`](Spec.lean) | `Role::Spec` | Trusted specification umbrella re-exporting `Spec.Top`. |
| [`Theorems/Top.lean`](Theorems/Top.lean) | `Role::Theorems` | Closed zero-`sorry` end-to-end theorems discharging all 10 concurrent program statements and `AllTenMtPanicFreeStmt`. |
| [`Theorems.lean`](Theorems.lean) | `Role::Theorems` | Umbrella re-exporting `Theorems.Top`. |
| [`Proofs/README.md`](Proofs/README.md) | `Role::Proof` | Durable proof architecture map, runtime ghost protocols, and modularity/tactic conventions. |
| [`Proofs/Runtime/Interface.lean`](Proofs/Runtime/Interface.lean) | `Role::Proof` | Sealed, readable `MiniThreadRTIface` specification layer consumed opaquely by all 10 program proofs. |
| [`Proofs/Runtime/Impl.lean`](Proofs/Runtime/Impl.lean) | `Role::Proof` | Sealed concrete instantiation `miniThreadRTImpl` discharging all 34 verified `mt_*` runtime functions. |
| [`Implementation/mt/`](Implementation/mt/) | Shared Runtime | Freestanding `MiniThreadRT` C concurrency runtime (`mt.h`, `mt.c`). |
| [`Implementation/c/`](Implementation/c/) | Sources | 10 concurrent self-checking C programs. |
| [`Implementation/build.sh`](Implementation/build.sh) | Build | Deterministic reproducible Zig `0.17.1` cross-compilation script (`--ensure`, `--check`). |
| [`Implementation/SHA256SUMS`](Implementation/SHA256SUMS) | Build | Pinned SHA-256 digests for all 10 static AArch64 `ET_EXEC` binaries in `Implementation/bin/`. |

## Concurrent Program Suite (Task-Local Scope)

Per the repository reporting convention, task-local counts below cover **only** each program's own C file (`Implementation/c/<name>.c`) and its task-local Lean proofs (`Proofs/Programs/<Name>*.lean`), and **exclude** the shared `MiniThreadRT` runtime (`Implementation/mt/mt.c` and `Proofs/Runtime/*.lean`), which is reported separately in the next table.

| # | Program | Concurrency Primitives Used | Self-Check Invariant | C LOC | Task-Local Insns (Funcs) | Task-Local Proof LOC (Files) | ELF Size (Bytes) |
|---|---|---|---|---:|---:|---:|---:|
| 1 | `goroutine_pipe` | `mt_spawn`, `mt_chan_t` (cap 4) | 1 producer thread + bounded channel reassembles `data` | 63 | 104 (2) | 4,530 (6) | 3,608 |
| 2 | `pipeline_reverse` | `mt_spawn` (×2), `mt_chan_t` (×2, cap 4) | 2-stage channel pipeline reversing 256B chunks twice == `data` | 104 | 190 (4) | 7,094 (6) | 4,312 |
| 3 | `parallel_count` | `mt_spawn` (≤4), `mt_wg_t`, `mt_mutex_t`, `mt_atomic_i64_t` | Parallel newline/sum/byte counts == sequential counts | 86 | 140 (3) | 3,999 (3) | 3,688 |
| 4 | `fanout_crc32` | `mt_spawn` (×4), `mt_chan_t` (×2, cap 64), `mt_wg_t` | 4-worker MPMC pool over 1024B chunks == sequential per-chunk CRC32 | 84 | 168 (2) | 6,461 (5) | 4,464 |
| 5 | `par_mergesort` | `mt_spawn` (≤15), `mt_wg_t` | 4-level recursive fork-join parallel merge sort == sequential `mt_sort_u64` | 119 | 171 (5) | 6,071 (5) | 3,880 |
| 6 | `prodcons_queue` | `mt_spawn` (×4), `mt_cond_t` (×2), `mt_mutex_t` (×2), `mt_wg_t` | 2 producers + 2 consumers over condvar ring queue (cap 8) == sequential byte count/sum/XOR | 175 | 305 (4) | 9,998 (9) | 5,128 |
| 7 | `mutex_kv` | `mt_spawn` (≤4), `mt_mutex_t`, `mt_wg_t` | 4-worker mutex-guarded open-addressing KV table tally, weighted sum, and membership | 148 | 187 (4) | 7,055 (7) | 3,720 |
| 8 | `lazy_once_crc` | `mt_spawn` (≤4), `mt_once_t`, `mt_wg_t` | 4 workers race lazy `mt_once_call` CRC32 table init, then table CRC32 == bitwise CRC32 | 86 | 123 (4) | 4,743 (6) | 3,552 |
| 9 | `barrier_stencil` | `mt_spawn` (≤4), `mt_barrier_t`, `mt_wg_t` | 4 workers × 4 ping-pong 1D stencil rounds via reusable barrier == sequential stencil | 96 | 158 (3) | 5,989 (4) | 3,904 |
| 10 | `cas_treiber_stack` | `mt_spawn` (≤8), `mt_atomic_u64_t` (`cas`/`load`), `mt_wg_t` | 2-phase (`wg_wait`-separated) 4 concurrent pushers then 4 concurrent poppers on tagged 64-bit CAS Treiber stack == empty + count/sum/XOR | 164 | 236 (5) | 8,473 (8) | 4,176 |

### Shared `MiniThreadRT` Runtime Scope (Excluded from Task-Local Counts)

| Shared Layer | Scope | Source LOC (`h` + `c`) | Functions / Instructions | Shared Proof LOC (Files) | Notes |
|---|---|---:|---:|---:|---|
| `MiniThreadRT` (`Implementation/mt/mt.{h,c}`) | Shared across all 10 binaries (`--gc-sections` links 11–16 funcs / 92–238 insns per binary) | 143 + 426 | 34 funcs / 444 insns total | 20,831 (12) + 595 (`Pure/Models.lean`) | Provides `_start`, `mt_read_stdin_limit`, `mt_panic`, `mt_exit_group`, `mt_spawn`, `mt_mutex_*`, `mt_atomic_i64_*`, `mt_atomic_u64_*`, `mt_wg_*`, `mt_chan_*`, `mt_cond_*`, `mt_barrier_*`, `mt_once_*`, `mt_memeq`, `mt_crc32_update`, `mt_merge_u64`, and `mt_sort_u64`. |

## Empirical Audit (`qemu-aarch64` & Multi-Thread Unicorn Falsifier)

All 10 static AArch64 binaries in `Implementation/bin/` were audited under both `env -i qemu-aarch64` and our preemptive multi-thread Unicorn falsifier:

- **Deterministic reproducibility:** `Implementation/build.sh --check` verified 10 / 10 binaries match `Implementation/SHA256SUMS` byte-for-byte on clean rebuild.
- **Positive `qemu-aarch64` matrix:** **170 / 170 runs passed** (exit code `0`, empty `stdout`, empty `stderr`) across 14 input classes per binary (`empty`, `one_zero`, `one_nl`, `one_ff`, `odd_7B`, `odd_257B`, `ascii_words`, `ws_only`, `same_64k`, `alt_64k`, `desc_u64_64k`, `unique_words_64k`, `rand_64k`, and `oversized_256k`), plus 3× concurrency repeats per binary on `rand_64k`.
- **Multi-thread Unicorn falsifier (`minithreadrt_invariant_falsify.rs`):** **174 / 174 runs passed in `4.53s`** across all 10 ELFs (`100` core runs spanning `0B..70000B` + `74` targeted boundary runs covering `par_mergesort` `n=64` threshold straddling, `barrier_stencil` `len ∈ {0..5}`, `mutex_kv` colliding wrap-around probe chains, `prodcons_queue` `2047/2048/2049/4096B` boundaries, and `SYS_read` `-EINTR`/`-EIO` injection across all 10 ELFs), exercising `945k+` preemptive context switches, `553/553` `clone -EAGAIN` retries, `2,375+` spurious futex wakes + strict blocking deadlock checks, and worst-case worker stack usage of `912B / 8192B` (`7,280B` headroom).
- **Syscall audit (`qemu-aarch64 -strace` + Unicorn):** All 10 binaries invoke the exact same **5 syscalls** — `read`, `clone` (`0x50f00`), `futex` (`FUTEX_WAIT_PRIVATE` / `FUTEX_WAKE_PRIVATE`), `exit`, and `exit_group` (plus `write(2, ...)` on the unreachable `mt_panic` path), 100% modeled in `Arm64.Trusted.Syscalls` and `Arm64.Trusted.Process.MtSemantics`.
- **Negative panic-mutation checks:** Sabotaging the self-check on scratch copies of `prodcons_queue`, `mutex_kv`, `lazy_once_crc`, and `cas_treiber_stack` caused all 4 to terminate with **exit code `2`** and diagnostic messages on `stderr`, confirming the self-checks are active and rejected by `MtPanicFreePost`.
- **Gate-0 Peak RSS:** Every program stays within `10.3–13.3 MiB` (including `qemu-aarch64` host overhead) across all 64 KiB adversarial and 256 KiB oversized inputs (`~40×` below the `512 MiB` ceiling).

| Program | 64 KiB Random RSS (KiB) | 256 KiB Oversized RSS (KiB) | Peak RSS Across Suite (KiB) | Worst-Case Input |
|---|---:|---:|---:|---|
| `goroutine_pipe` | 10,268 | 10,268 | 10,272 | `ascii_words` |
| `pipeline_reverse` | 10,268 | 10,272 | 10,276 | `desc_u64_64k` |
| `parallel_count` | 11,296 | 11,292 | 11,300 | `ws_only` |
| `fanout_crc32` | 11,300 | 11,292 | 11,300 | `odd_7B` |
| `par_mergesort` | 12,316 | 13,340 | 13,344 | `desc_u64_64k` |
| `prodcons_queue` | 11,300 | 11,288 | 11,300 | `empty` |
| `mutex_kv` | 11,292 | 11,296 | 11,296 | `ascii_words` |
| `lazy_once_crc` | 10,268 | 11,296 | 11,296 | `alt_64k` |
| `barrier_stencil` | 11,292 | 11,296 | 11,296 | `oversized_256k` |
| `cas_treiber_stack` | 11,292 | 11,300 | 12,320 | `alt_64k` |

## Phase 1: Trusted Specification, Sealed Runtime Interface, 10 Concurrent Programs, and Empirical Audit

- Implemented `MiniThreadRT` (`Implementation/mt/mt.{h,c}`, 34 functions / 444 insns) and all 10 concurrent self-checking C programs (`Implementation/c/*.c`) with deterministic Zig `0.17.1` build script (`Implementation/build.sh`) and pinned `SHA256SUMS`.
- Froze the trusted whole-binary multi-threaded panic-freedom specification (`Spec/Top.lean`, `Spec.lean`) using `Arm64.Process.ElfPartialRunsTo` with `MtPre := inputs.Valid`, `MtPanicFreePost`, and `oom := fun _ _ => False`.
- Defined the sealed, readable runtime Hoare-triple interface (`Proofs/Runtime/Interface.lean`) and exposed/type-checked every top-level runtime triple in `Testing/RuntimeSpecs.lean` using `ProofLib.Arm64.Concurrent.Dsl` (`mt_c_spec` / `mt_fn_spec%`).
- Proved precondition non-vacuity, panic-outcome rejection, and kernel-checked `ElfImage.parse` certificates for all 10 binaries in `Testing/Audit.lean`.
- Validated determinism, Gate-0 peak RSS, 100% syscall coverage, and negative panic-mutation behavior under `qemu-aarch64`.

## Phase 2: Concurrency Library Bridges & Sealed `MiniThreadRT` Implementation

- Exposed multi-thread `SYS_clone` (`wpModeStop_clone_next` / `wpStop_clone_any` + `_sysvsem`), `SYS_read` on `stdin`, and `ElfBridge` `stdin`-preserving extraction in `ProofLib.Arm64.Concurrent.Lib`.
- Verified all 34 `mt_*` runtime functions (including `mt_cond_*`, `mt_barrier_*`, `mt_atomic_u64_*`, and lazy `mt_once_*`) against `MtWpUnified` and packaged them into the sealed `MiniThreadRTIface` implementation (`Proofs/Runtime/Impl.lean`).

## Phase 3: Modular Proofs for All 10 Concurrent Programs & Unicorn Falsification

- Discharged all 10 concurrent programs (`goroutine_pipe`, `pipeline_reverse`, `parallel_count`, `fanout_crc32`, `par_mergesort`, `prodcons_queue`, `mutex_kv`, `lazy_once_crc`, `barrier_stencil`, `cas_treiber_stack`) modularly against the abstract sealed `MiniThreadRTIface` and linked each concrete binary via `ElfBridge`.
- Ran preemptive multi-thread Unicorn invariant falsification (174/174 runs PASS across all 10 ELFs covering `clone -EAGAIN`, futex spurious wakes, `-EINTR`/`-EIO` reads, 0B–70 KiB `stdin`, targeted boundary cases, and 8 KiB worker stack headroom).
- Closed all 10 individual theorems and `AllTenMtPanicFreeStmt` with zero `sorry` and strict standard axioms (`[propext, Quot.sound, Classical.choice]`) in `Theorems/Top.lean`.
