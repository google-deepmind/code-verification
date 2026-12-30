# asm-verify

`asm-verify` is a Lean 4 verification engine for compiled C, C++, and Rust Linux binaries. Specifications and proofs operate directly on machine-code bytes in statically linked ELF64 executables rather than on source-language models, so the compiler, optimizer, and linker sit outside the trusted computing base.

The design rests on a strict separation between a small, theorem-free **trusted computing base (TCB)** and a large **untrusted proof library**:

- The TCB defines ISA execution, Linux 7.3 system calls, static ELF64 loading, and whole-process correctness judgments. Whole-binary specifications state input/output behavior directly over these definitions with zero program logic in the TCB.
- Everything used to construct proofs—separation logic, verified decompilation, symbolic execution, multi-threaded concurrency logic, fast concrete execution, and SMT/algebraic solvers—lives outside the TCB and is checked down to single-step machine semantics by the Lean kernel.

AArch64 (`Arm64/`) is the primary target. Linux x86-64 (`X86/`) shares the same OS and process core and is under active development as an experimental target.

## Package Layout and Trust Boundary

Lake enforces the dependency order between standalone packages (`A ─► B` means `B` may depend on `A`). Each package builds into its own `.lake/build`, so trusted definitions cannot import untrusted proof code and case studies cannot import one another:

```text
AsmCore ─► Arm64                ─► ProofLib/Arm64 ─► VerifiedLibraries/Arm64 ─► CaseStudies/<Target>
   │                                     ▲
   ├─────► ProofLib/Core (Iris) ─────────┤
   │                                     ▼
   └─────► X86                  ─► ProofLib/X86   ─► VerifiedLibraries/X86   ─► CaseStudies/<Target>
```

[`Equivalence/`](Equivalence/README.md) sits beside `CaseStudies/` for binary-to-binary refinement and function equivalence. Downstream Lean projects can `require` only the highest single-ISA package they need (`Arm64`, `X86`, `ProofLib/Arm64`, `ProofLib/X86`, `VerifiedLibraries/Arm64`, `VerifiedLibraries/X86`, or `VerifiedLibraries/Alloc`) without building the rest of the workspace.

[`scripts/tcb-map`](scripts/tcb-map) (implemented in [`tools/tcb-map/`](tools/tcb-map/README.md)) enforces import layering, definition-only `Spec` purity, theorem-only `Theorems` purity, and Rust TCB import isolation. Running `./scripts/tcb-map --tree` assigns every file in the repository to one of six categories:

| Category | Scope |
| :--- | :--- |
| `tcb` | Core trusted semantics (`AsmCore/`, `Arm64/Trusted/`, `X86/Trusted/`) and the ELF object parser in `tools/elf2lean/src/trusted_*`. |
| `case-studies-tcb` | Per-target specifications (`Spec/`), closed theorem statements (`Theorems/`), target implementations, shared DSL/codec specs (`Specs/`, `SpecsX86/`), `Equivalence/Spec/`, and optional [`tools/proc-snapshot/`](tools/proc-snapshot/README.md). |
| `proof` | Untrusted `ProofLib/`, `VerifiedLibraries/` proofs, `CaseStudies/*/Proofs/`, `tools/arm64-decompile/`, `tools/vdec/`, `tools/bv-smt/`, and `tools/elf2lean/src/untrusted_atoms/`. |
| `testing` | ISA encoders, conformance suites, `tools/tcb-map/`, and differential test harnesses (`tools/run-trusted-tests/`, Sail, Unicorn). |
| `infra` | Build scripts, Lake/Cargo manifests, and untrusted driver utilities. |
| `doc` | Markdown documentation. |

## Trusted Computing Base

### Shared OS, Memory, and Concurrency Core (`AsmCore/`)

[`AsmCore.lean`](AsmCore.lean) defines the ISA-neutral execution environment shared by AArch64 and x86-64:

- **Byte-addressed virtual memory and W^X:** Memory maps 64-bit addresses to bytes with 3-bit read/write/execute permissions (`Perm`). Read-only and executable pages are immutable once mapped, unmapped or misaligned accesses fault fail-closed, and `mprotect` supports one-way W^X freezing (`Perm.rw → Perm.rx`) for JIT code while rejecting `RWX`, thawing, or unmapping frozen pages ([`AsmCore/Syscalls/Mm/Mprotect.lean`](AsmCore/Syscalls/Mm/Mprotect.lean)).
- **Linux 7.3 syscalls:** 64 Linux 7.3 system calls across stdio, file I/O (`openat`/`openat2`, `read`/`write`/`readv`/`writev`, `statx`, `getdents64`, `renameat2`, `fcntl`, `ioctl`), `ppoll`/`epoll`/`eventfd`, virtual memory (`brk`, `mmap`, `munmap`, `mremap`, `mprotect`, `madvise`), signals, `clone`, `futex`, `clock_gettime`, `getrandom`, and sockets. Handlers are grouped into per-family dispatch tables so specs that only need stdio omit allocator or network handlers from their transitive constant closure.
- **Unified multi-threaded execution and signals:** [`AsmCore/Process/MtSemantics.lean`](AsmCore/Process/MtSemantics.lean) defines sequentially consistent ISA-neutral multi-step closures (`MtStepU`, `MtSteps`, demonic `MtStepReaches`) over shared `SharedLinuxState` and `clone` TID-allocation helpers, instantiated with per-ISA `MtStep` and `MtState` in [`Arm64/Trusted/Process/MtSemantics.lean`](Arm64/Trusted/Process/MtSemantics.lean) and [`X86/Trusted/Process/MtSemantics.lean`](X86/Trusted/Process/MtSemantics.lean); single-threaded programs are simply single-TID executions. On AArch64, [`Arm64/Trusted/Process/MtSignal.lean`](Arm64/Trusted/Process/MtSignal.lean) models asynchronous POSIX signal delivery (`1..31`), `rt_sigframe` / `rt_sigreturn`, `sigaltstack`, and `FUTEX_WAIT` `-EINTR`/`SA_RESTART` wakeups on top of `MtState`.
- **Reactive external environments:** [`AsmCore/Linux/Env.lean`](AsmCore/Linux/Env.lean) defines `EnvModel` over an external event alphabet (`ExtEvent`: `outWrite`, `outNetSend`, `outExit`, `extSignal`, `extStdin`, `extPipeIn`, `extNetRecv`, `extTick`). An `EnvModel` observes only the process's external `ioTrace`—never registers, memory, or step counts—preserving compiler refinement while modeling interactive I/O, clocks, and asynchronous signals.

### ISAs and Hardware Profiles (`Arm64/` and `X86/`)

- **AArch64 ([`Arm64/`](Arm64/README.md), primary):** [`Arm64/Trusted/ISA/`](Arm64/Trusted/ISA/README.md) models A64 integer data processing, branches, loads/stores, IEEE-754 binary32/binary64 floating point with `FPCR`/`FPSR`, AdvSIMD, CRC32/AES/SHA-1/SHA-256/SHA-512/SHA-3 crypto extensions, ARMv9 SVE/SVE2, LSE atomics, and LL/SC exclusives with per-thread monitors plus an adversarial spurious-failure oracle (`exclFails`). Instruction fetch enforces fail-closed AArch64 I-cache coherency (`DC CVAU` → `DSB` → `IC IVAU` → `DSB` → `ISB`) on newly frozen W^X pages. [`Arm64/Trusted/SystemISA/`](Arm64/Trusted/SystemISA/README.md) separately models the privileged CPU core (`ExceptionLevel`, system registers, exception entry/return) without SoC/MMU policy.
- **x86-64 ([`X86/`](X86/README.md), experimental):** Variable-length 1–15 byte instruction decoding, GPRs, `RFLAGS`, `FS`/`GS` base, IEEE-754 FP, SSE/SSSE3/SSE4/AVX/AVX2/AVX-512 (`XMM`/`YMM`/`ZMM` + opmasks), `CPUID`/`XGETBV`, hardware-coherent one-way W^X `mprotect`, and the Linux 7.3 `SYSCALL` ABI.
- **Hardware profiles (`CpuProfile`):** Fixed-before-execution hardware properties live on [`Arm64/Trusted/ISA/CpuProfile.lean`](Arm64/Trusted/ISA/CpuProfile.lean) (cache-line and `DC ZVA` granules, `FPCR` trap-enable support, optional extensions such as `FEAT_LSE`, `FEAT_DIT`, `FEAT_SVE`/`SVE2`, and boot-configured SVE vector length `128..2048` bits) and [`X86/Trusted/ISA/CpuProfile.lean`](X86/Trusted/ISA/CpuProfile.lean) (`CPUID` vendor/feature bits and OS `XCR0` enablement). Whole-binary specifications quantify universally over `CpuProfile.Valid` by default, adding explicit feature hypotheses only when a binary requires an optional extension.

### Whole-Process ELF64 Semantics and Specifications

[`Arm64/Trusted/Process/`](Arm64/Trusted/Process/README.md) and [`X86/Trusted/Process.lean`](X86/Trusted/Process.lean) parse static `ET_EXEC` ELF64 images fail-closed (`ElfImage.parse`), map page-aligned `PT_LOAD` segments and `.bss` zero-fill, build the initial Linux `execve` stack (`argv`, `envp`, `auxv`, `AT_RANDOM`, `AT_EXECFN`), initialize `stdin`/`stdout`/`stderr` and VFS state, and charge `RLIMIT_AS`/`RLIMIT_DATA`.

Top-level specifications bind an on-disk binary via SHA-256-pinned `file_bytes%` and state `ElfRunsTo` (demonic total correctness), `ElfPartialRunsTo` (partial correctness and memory/syscall safety, used for concurrent or non-terminating programs), `ElfCorrect`, `ElfSafe`, `ElfSyscallEquiv`, or open-world `ElfRunsToWithEnv`. Optional specification vocabularies live in [`Specs/Dsl.lean`](Specs/Dsl.lean) and [`SpecsX86.lean`](SpecsX86.lean) for subroutine and experimental constant-time (`Specs.Dsl.Ct`, `SpecsX86.Ct`) contracts, and in [`Equivalence/Spec/Refinement.lean`](Equivalence/Spec/Refinement.lean) and [`Equivalence/Spec/Basic.lean`](Equivalence/Spec/Basic.lean) for binary-to-binary refinement (`ElfInteractiveRefines`, `ElfEnvRefines`) and function equivalence (`FnEquiv`).

Because compilation happens before verification, Rust generics must be monomorphized to concrete instantiations before proving, and dynamic linking (`ET_DYN` / `PT_INTERP`) is out of scope.

## Untrusted Proof Libraries (`ProofLib/`)

[`ProofLib/`](ProofLib/README.md) is split into ISA-neutral `prooflib-core` (`ProofLib/Core/`), AArch64 `prooflib-arm64` (`ProofLib/Arm64/`), and experimental x86-64 `prooflib-x86` ([`ProofLib/X86/README.md`](ProofLib/X86/README.md)). Every rule is proved sound in Lean down to the trusted step relation.

| Subsystem | Role | Entry Point |
| :--- | :--- | :--- |
| **`AtomSep` & Object Linking** | Iris-backed sealed `SepProp`, byte-granular fractional `ptsTo`, OS resource tokens, relocatable `CodeAtom`/`ObjDataAtom`/`LinkPlacement` (including `ld.lld` relaxations and veneers), and O(N) static ELF carving (`elab_static_carve`). | [`ProofLib/README.md`](ProofLib/README.md) · [`ProofLib/Arm64/Object/README.md`](ProofLib/Arm64/Object/README.md) · [`ProofLib/Arm64/Process/StaticCarve.lean`](ProofLib/Arm64/Process/StaticCarve.lean) |
| **ProofLib V5** | Forward-looking two-tier IR over kernel-checked `vdec`/`arm64-decompile` certificates: Tier 0 `MidProg` for arbitrary raw-pointer/multi-function code and Tier 1 `Mem2Reg` + `BufReaches` for buffer-indexed, FP, and SIMD leaves, plus opt-in Diaframe-style bi-abduction and native-IPM steppers (`ProofLib.Arm64.Auto`). | [`ProofLib/Arm64/V5/COOKBOOK.md`](ProofLib/Arm64/V5/COOKBOOK.md) · [`ProofLib/Core/Auto/README.md`](ProofLib/Core/Auto/README.md) · [`ProofLib/X86/README.md`](ProofLib/X86/README.md) |
| **ProofLib V2 & Low-Level `sym_*`** | Stable AArch64 WP-direct decompilation (`VDec.V2`), ABI-abstract `CallSpec`/`FnSpecAt` contracts, deterministic IPM (`ipm <verb>`), and relocation-native `sym_*` symbolic execution for raw `SVC #0` wrappers and CRT startup. | [`ProofLib/Arm64/VDec/V2/COOKBOOK.md`](ProofLib/Arm64/VDec/V2/COOKBOOK.md) · [`ProofLib/Arm64/IPM/README.md`](ProofLib/Arm64/IPM/README.md) · [`ProofLib/Arm64/SymExec/README.md`](ProofLib/Arm64/SymExec/README.md) |
| **Concurrency (`MT-IPM`)** | Higher-order Iris concurrency logic over `MtWpUnified` with later credits, Slot-13 LL/SC monitors, `mt_*` proof-mode tactics, `mt_c_spec`/`mt_rust_spec` DSL, zero-reproof sequential lifting (`SeqLift`), whole-ELF `ElfBridge`, and verified locks, barriers, condvars, SPSC/MPSC queues, Treiber stack, `Arc`, and `OnceCell`. | [`ProofLib/Arm64/Concurrent/Lib/README.md`](ProofLib/Arm64/Concurrent/Lib/README.md) · [`ProofLib/Arm64/Concurrent/Dsl/README.md`](ProofLib/Arm64/Concurrent/Dsl/README.md) |
| **`FastExec`** | Opt-in fast concrete and partial execution with Hoare-hook bypasses (`DecCache`, `FastMem`, `PartialOverlay`, `HoareHookBridge`) for whole-binary witness runs. | [`ProofLib/Core/FastExec.lean`](ProofLib/Core/FastExec.lean) · [`ProofLib/Arm64/FastExec.lean`](ProofLib/Arm64/FastExec.lean) |
| **Effects & Zero-TCB Solvers** | Orthogonal effect channels (`ProofLib.Arm64.Effects`) for experimental constant-time, memory-access bounds, syscall equivalence, and reactive servers; kernel-checked bit-vector, slice, multi-limb, list, and arithmetic solvers (`bv_solve`, `bv_smt`, `slice_smt`, `limb_smt`, `list_solve`, `nat_ring`, `bound_solve`). | [`ProofLib/Arm64/Effects/README.md`](ProofLib/Arm64/Effects/README.md) · [`ProofLib/Arm64/BV/README.md`](ProofLib/Arm64/BV/README.md) · [`ProofLib/Core/Solvers/README.md`](ProofLib/Core/Solvers/README.md) |

## Verified Runtime Libraries and Curated Case Studies

### Reusable Runtime Libraries (`VerifiedLibraries/`)

[`VerifiedLibraries/`](VerifiedLibraries/README.md) proves position-independent runtime code once over abstract `LinkPlacement` so downstream binaries carve and link static libc, allocator, Rust `std`, and C++ runtime objects with zero external hooks.

| Library | Targets | Verified Surface |
| :--- | :--- | :--- |
| **`Musl`** | AArch64 ([`Musl/README.md`](VerifiedLibraries/Musl/README.md)), x86-64 (`MuslX86`) | C `musl` CRT (`_start → __libc_start_main → exit`), stdio/errno, string/memory primitives, `libm` and `f128`, `strtod`/`strtol`, `qsort`/`bsearch`, `snprintf`/`vfprintf`, single-threaded `pthread` primitives, and syscall wrappers. |
| **`MuslRust`** | AArch64 ([`MuslRust/README.md`](VerifiedLibraries/MuslRust/README.md)), x86-64 (`MuslRustX86`) | Rust-sysroot static `libc.a` leaves (`mmap`/`mprotect`/`munmap`/`mremap`, signals/`abort`, `poll`, `getauxval`, `getrandom`, stdio, `PT_TLS` CRT startup). |
| **`Mallocng`** | AArch64 ([`Mallocng/Proofs/README.md`](VerifiedLibraries/Mallocng/Proofs/README.md), standalone [`Alloc/README.md`](VerifiedLibraries/Alloc/README.md)), x86-64 (`MallocngX86`) | Stock `musl` `mallocng` allocator (`malloc`, `calloc`, `realloc`, `aligned_alloc`, `posix_memalign`, `free`) behind existential `MallocngIface`, slab pools, and unbounded `.oomAllowed` interfaces with physical-memory and VMA-slot accounting. |
| **`RustStd`** | AArch64 ([`RustStd/Proofs/README.md`](VerifiedLibraries/RustStd/Proofs/README.md)), x86-64 (`RustStdX86`) | `rustc 1.98.1` `lang_start_internal`, `GlobalAlloc` shims, `RawVec`/`Vec<T>`, `SwissTable`, `BTreeSet`/`BTreeMap`, UTF-8/formatting/stdio, `OnceLock`, unstable `ipnsort`, and stable `driftsort`. |
| **`CxxAbi` & `Libcxx`** | AArch64 ([`CxxAbi.lean`](VerifiedLibraries/CxxAbi.lean), [`Libcxx/Proofs/README.md`](VerifiedLibraries/Libcxx/Proofs/README.md)), x86-64 (`CxxAbiX86`, `LibcxxX86`) | LLVM `libc++` `std::string`, `to_string`, `<stdexcept>`, `std::vector`, `std::deque`, `std::function`, `std::__tree`, `<__hash_table>`, `std::sort`, and `std::stable_sort`. |

### Curated Case Studies (`CaseStudies/`)

Each case study is a self-contained Lake package with frozen `Spec/` contracts and closed, zero-`sorry` `Theorems/`:

| Package | Target | What Is Verified |
| :--- | :--- | :--- |
| [`CaseStudies/Hashbrown/`](CaseStudies/Hashbrown/README.md) | AArch64 & x86-64 | Whole-binary `ElfRunsTo` verification of upstream Rust `hashbrown` v0.17.1 linked statically with `rustc` `std` and `musl` `mallocng` (`Spec/Top.lean`, `Spec/TopX86.lean`). |
| [`CaseStudies/Ryu/`](CaseStudies/Ryu/README.md) | AArch64 & x86-64 | Whole-binary `ElfRunsTo` verification of upstream Rust `ryu` v1.0.23 shortest IEEE-754 `f64`/`f32` decimal formatting linked with `musl` (`Spec/Top.lean`, `Spec/TopX86.lean`). |
| [`CaseStudies/MiniThreadRT/`](CaseStudies/MiniThreadRT/README.md) | AArch64 (MT) | Modular multi-threaded `ElfPartialRunsTo` panic-freedom for a freestanding C concurrency runtime (`mt_*`: spawn, mutex, condvar, barrier, waitgroup, channels, once, atomics) and 10 concurrent Linux `ET_EXEC` binaries. |
| [`CaseStudies/Base64SimdX86/`](CaseStudies/Base64SimdX86/README.md) | x86-64 (experimental) | Library API verification of unmodified upstream C `aklomp/base64` v0.6.0 across runtime `CPUID`/`XGETBV` dispatch to AVX2 (`YMM`), SSSE3 (`XMM`), and scalar paths, universally quantified over `CpuProfile.Valid`. |

## Host Tooling and Differential Testing (`tools/`)

The shipped Rust workspace ([`tools/Cargo.toml`](tools/Cargo.toml), [`tools/README.md`](tools/README.md)) contains the extraction, decompilation, auditing, and oracle-testing crates:

- **Extraction and decompilation:** [`elf2lean`](tools/elf2lean/README.md) compiles C/Rust to `.o`, extracts `AtomSep.ObjLink` atoms and static ELF64 placement witnesses (`untrusted_atoms/`), and inspects DWARF type layouts (`elf2lean layout`); its `trusted_*` ELF parser is isolated from all untrusted drivers. [`arm64-decompile`](tools/arm64-decompile/README.md) and [`vdec`](tools/vdec/README.md) (`vdec-core`, `vdec-arm64`, `vdec-x86`) emit kernel-checked V2/V5 decompilation certificates, [`bv-smt`](tools/bv-smt/src/lib.rs) backs `bv_smt` with proof certificates, and [`snapshot-link`](tools/snapshot-link/README.md) / [`proc-snapshot`](tools/proc-snapshot/README.md) link static executables and capture `qemu-aarch64` snapshots.
- **Trust auditing:** [`tcb-map`](tools/tcb-map/README.md) classifies every file and checks import DAG and role-purity boundaries.
- **Differential testing:** [`run-trusted-tests`](tools/run-trusted-tests/src/lib.rs) validates `Arm64/Trusted/` against LLVM, Unicorn ([`unicorn-aarch64`](tools/unicorn-aarch64/README.md)), the official Sail Armv9.4-A model ([`sail-aarch64`](tools/sail-aarch64/README.md)), and Berkeley SoftFloat/TestFloat (`--fp-only`). `run-x86-trusted-tests` validates `X86/Trusted/` against Sail x86-64 ([`sail-x86`](tools/sail-x86/README.md)), Unicorn, and optional native Linux x86-64 silicon. [`scripts/elf-loader-diff`](scripts/elf-loader-diff), [`scripts/syscall-diff-cases`](scripts/syscall-diff-cases), and [`scripts/process-e2e`](scripts/process-e2e) differentially test ELF loading, syscalls, and end-to-end binaries against `qemu-aarch64` (see [`Arm64/TESTING.md`](Arm64/TESTING.md)).

## Soundness Auditing and Independent Verification

Local fast checks catch accidental mistakes quickly:

- [`scripts/tcb-map`](scripts/tcb-map) `--check` verifies file classification, package layering, and role purity.
- [`scripts/axiom-audit`](scripts/axiom-audit) `--strict` checks that audited theorems depend only on `[propext, Quot.sound, Classical.choice]`.
- [`scripts/trusted-closure`](scripts/trusted-closure) prints the exact `Arm64.Trusted.*` modules reachable from a theorem statement.

Because Lean's `module` system hides private proof bodies during incremental `lake build` and untrusted proofs legitimately use Lean metaprogramming, high-assurance verification relies on out-of-process replay:

1. **`leanchecker`:** Replays all private proof terms in compiled `.olean`/`.olean.private` files through Lean's standalone kernel checker without executing any proof-time elaborators.
2. **Independent multi-kernel replay:** Build a Spec-only challenge (with `ProofLib/` and `Proofs/` removed) and a cold proof build on stock upstream Lean, export both to plain-text NDJSON via `leanexport`, and verify statement identity, permitted axioms, and proof terms out of process with `comparator`, `con-ron --verified`, and `nanoda_bin`.

## Building and Verifying Locally

### Prerequisites

- **Lean 4:** pinned in [`lean-toolchain`](lean-toolchain) (`v4.37.0`, installed automatically by `elan`). Building `AsmCore`, `Arm64`, `X86`, and `ProofLib` requires only Lean.
- **Rust:** pinned in [`rust-toolchain.toml`](rust-toolchain.toml) (`1.98.1`, with the `aarch64-unknown-linux-musl` target when running `elf2lean` or building `VerifiedLibraries`/`CaseStudies`).
- **GNU MP (`libgmp-dev`):** required only to compile the Sail C simulators in `run-trusted-tests` and `run-x86-trusted-tests`.

### Building Core Packages and Case Studies

```bash
# Core trusted semantics and proof libraries (no Rust toolchain needed):
lake -d AsmCore build --wfail
lake -d Arm64 build --wfail
lake -d ProofLib/Arm64 build --wfail
lake -d X86 build --wfail
lake -d ProofLib/X86 build --wfail

# Fetch checksum-verified upstream third-party sources for curated case studies:
./scripts/fetch-upstream-sources.sh hashbrown ryu base64

# Build curated case studies (AArch64 and x86-64):
lake -d CaseStudies/Hashbrown build --wfail
lake -d CaseStudies/Hashbrown build --wfail HashbrownTheoremsX86
lake -d CaseStudies/Ryu build --wfail
lake -d CaseStudies/Ryu build --wfail RyuTheoremsX86
lake -d CaseStudies/MiniThreadRT build --wfail
lake -d CaseStudies/Base64SimdX86 build --wfail
```

After updating core packages or switching commits, run `lake run sanitize` (or `lake run sanitize --clean`) from the repository root while no other `lake build` is running to evict out-of-sync artifacts across subpackages.

### Auditing Trust Boundaries, Axioms, and Proof Replay

```bash
# Inspect TCB classification and check layering / role-purity boundaries:
./scripts/tcb-map --tree
./scripts/tcb-map --check

# Audit kernel axioms (`propext`, `Quot.sound`, `Classical.choice` only):
./scripts/axiom-audit --strict --batch \
  CaseStudies.Hashbrown.Theorems \
  CaseStudies.Hashbrown.Theorems.TopX86 \
  CaseStudies.Ryu.Theorems \
  CaseStudies.Ryu.Theorems.TopX86 \
  CaseStudies.MiniThreadRT.Theorems \
  CaseStudies.Base64SimdX86.Theorems

# Inspect transitive Arm64.Trusted.* modules reachable from a spec:
./scripts/trusted-closure CaseStudies.Hashbrown.Spec

# Replay full proof terms out of process with Lean's standalone kernel checker:
lake -d CaseStudies/Hashbrown env leanchecker CaseStudies.Hashbrown.Theorems.Top
```

### Testing Host Tools and Differential Oracles

```bash
# Unit tests for all shipped Rust crates:
cargo test --locked --manifest-path tools/Cargo.toml

# AArch64 differential ISA tests (LLVM + Unicorn + Sail Armv9.4-A):
cargo run --release --locked --manifest-path tools/Cargo.toml --bin run-trusted-tests

# x86-64 differential ISA tests (Sail x86-64 + Unicorn; omit --oracle to include native Linux silicon):
cargo run --release --locked --manifest-path tools/Cargo.toml --bin run-x86-trusted-tests -- \
  --oracle sail-unicorn --trace-diff --skip-syscall-diff
```

### Building API Docs

API documentation can be built on demand with `doc-gen4` behind `-Kenv=dev` (without modifying normal builds):

```bash
lake -R -Kenv=dev --keep-toolchain update doc-gen4
DISABLE_EQUATIONS=1 lake -R -Kenv=dev build Arm64:docs
```

## Experimental Features

The following subsystems are under active review and their specifications or proof interfaces may still change:

- **x86-64 verification stack:** [`X86/`](X86/README.md), [`SpecsX86/`](SpecsX86.lean), [`ProofLib/X86/`](ProofLib/X86/README.md), and `VerifiedLibraries/X86/`.
- **Constant-time specifications and proofs:** [`Specs/Dsl/Ct.lean`](Specs/Dsl/Ct.lean), [`SpecsX86/Ct.lean`](SpecsX86/Ct.lean), and [`ProofLib/Arm64/Effects/README.md`](ProofLib/Arm64/Effects/README.md).
- **One-way W^X JIT freezing and AArch64 I-cache coherency:** [`AsmCore/Syscalls/Mm/Mprotect.lean`](AsmCore/Syscalls/Mm/Mprotect.lean) and [`Arm64/Trusted/Syscalls/Mm/Mprotect.lean`](Arm64/Trusted/Syscalls/Mm/Mprotect.lean).
- **Go `ABIInternal` verification and GC stack-map translation validation:** [`ProofLib/Arm64/Go/README.md`](ProofLib/Arm64/Go/README.md) and [`ProofLib/Arm64/V5/Arm64GoBridge.lean`](ProofLib/Arm64/V5/Arm64GoBridge.lean).
- **Dual-exit `setjmp`/`longjmp` unwind support:** [`ProofLib/Arm64/ABI/V2/Unwind.lean`](ProofLib/Arm64/ABI/V2/Unwind.lean).

## License

Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
