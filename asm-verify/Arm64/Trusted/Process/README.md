# `Arm64/Trusted/Process/`: Static ELF64 Process Loading & Whole-Binary Semantics

- **Layer / Role:** `Arm64` Trusted Computing Base (`Role::Spec`, definitions only, 0 theorems).
- **Umbrella Module:** [`Arm64/Trusted/Process.lean`](../Process.lean) (`import Arm64.Trusted.Process`). Program logic (`SafeRun`, `ExecAt`, `Reaches`, `ReachesAt` in [`../../../ProofLib/Core/Model.lean`](../../../ProofLib/Arm64/Core/Model.lean) and [`../../../ProofLib/Logic/Hoare.lean`](../../../ProofLib/Arm64/Logic/Hoare.lean)) and per-atom relocatable library code/data ownership (`CodeAtomLoaded`, `RODataAtomLoaded` in [`../../../ProofLib/Core/ObjUnit.lean`](../../../ProofLib/Arm64/Core/ObjUnit.lean)) are untrusted and live outside the TCB.

## Which file to read for X

| Need | File |
|---|---|
| Process inputs (`ProcessInputs`: user inputs `argv`, `envp`, `execfn`, `stdin` bytes, initial `files`/`dirs`, plus kernel/environment initialization record `init : ProcessInit` holding `AuxvConfig` incl. `AT_SECURE` and baseline `AT_HWCAP = 0x3`, `stackTop`, `8 MiB` `defaultStackSize`, `stackLayout : StackInfoLayout`, `physMemAvail`, `rlimits : ResourceLimits`, `exclFails`, and inherited `initSigMask`), re-exported `CpuProfile` / `SveVl`, parsed `ElfImage`, and observable outcome (`ProcessOutcome`) | [`Types.lean`](Types.lean) |
| Shared Linux `execve(2)` input validity (`ProcessInit.Valid := AuxvValid ∧ StackValid ∧ RlimitsValid ∧ initSigMask = 0`, `ProcessInit.ValidWithSigMask`, `ProcessInputs.Valid`, `ProcessInputs.ValidWithSigMask`), kernel-cited limit constants (`MAX_ARG_STRLEN`, `ARG_MAX`, `NAME_MAX`, `STK_LIM`, `STACK_SIZE_MAX`, `TASK_SIZE`, `STACK_BASE_MIN`, `MAX_LFS_FILESIZE`, `argLimit`, `argBytes`), boolean mirrors (`*.check`), and `Decidable` instances | [`Assumptions.lean`](Assumptions.lean) |
| Fail-closed static ELF64 `ET_EXEC` parser (`ElfImage.parse`), deterministic Linux AArch64 initial stack/auxv construction (`buildInitialStack`), initial `FsState` (`initFsState` with `fd 0/1/2`), and initial `State` construction (`ElfImage.loadState`, `loadElf`); SHA-256-pinned file-byte literal (`file_bytes%`) in [`../Surface/FileBytes.lean`](../Surface/FileBytes.lean) (re-exported by [`../Process.lean`](../Process.lean)) | [`Loader.lean`](Loader.lean) |
| Whole-binary run/exit relations (`ProcessTerminated`, `ProcessTerminatedOutcome`, `ProcessExitsWith`, `ProcessPartialRunsTo`, demonic `ProcessRunsTo`, first-class OOM `*Outcome` variants, `ElfRunsTo`, `ElfPartialRunsTo`, `ElfRefines`, plus reactive `EnvModel` variants `ProcessRunsToWithEnv`, `ProcessPartialRunsToWithEnv`, `ElfRunsToWithEnv`, `ElfPartialRunsToWithEnv`) parameterized by `cpuPre : CpuProfile → Prop := CpuProfile.Valid` over unified multi-threaded `arm64MachineFor cpu` (`MtState` / `MtStep` / `MtOpenStep`) | [`Semantics.lean`](Semantics.lean), [`MtState.lean`](MtState.lean), [`MtSignal.lean`](MtSignal.lean), [`MtSemantics.lean`](MtSemantics.lean) |
| Multi-process whole-binary semantics (`Arm64ProcState`, `Arm64SysState`, `ForkStateSupported`, `SysCloneStep`, `SysExecveStep`, `SysWait4Step`, `SysPipe2Step`/`SysPipeReadStep`/`SysPipeWriteStep`/`SysPipePpollStep`, `SysStepCore`, `SysStep`, `arm64SysMachineFor`, `SysElfRunsTo`, `SysElfPartialRunsTo`) sharing the unified POSIX 3-layer OFD `FsState` (`ProcFsState` + `KernelFsState`) with fail-closed `fork(2)` preconditions | [`SysSemantics.lean`](SysSemantics.lean) |
| Untrusted Hoare execution judgments (`SafeRun`, `ExecAt`, `Reaches`, `ReachesAt`) and per-atom relocatable code/data ownership (`CodeAtomLoaded`, `RODataAtomLoaded`) outside the TCB | [`../../../ProofLib/Arm64/Logic/Hoare.lean`](../../../ProofLib/Arm64/Logic/Hoare.lean), [`../../../ProofLib/Arm64/Core/ObjUnit.lean`](../../../ProofLib/Arm64/Core/ObjUnit.lean) |

---

## Trusted ELF64 Loader Invariants & Segment Mapping (`Loader.lean`)

1. **Fail-Closed Static `ET_EXEC` Validation (`ElfImage.parse`):**
   - Requires ELF64 little-endian (`EI_CLASS = 2`, `EI_DATA = 1`, `EI_VERSION = 1`), `e_version = 1` (`EV_CURRENT`), static executable (`e_type = ET_EXEC = 2`), AArch64 (`e_machine = EM_AARCH64 = 183`), `e_phentsize = 56`, `e_phoff > 0`, and `0 < e_phnum < 0xffff` (rejecting the extended-count sentinel `PN_XNUM`).
   - Rejects relocatable objects (`ET_REL = 1`), position-independent executables (`ET_DYN = 3` / PIE), dynamic linking (`PT_INTERP = 3`, `PT_DYNAMIC = 2`), W+X `PT_LOAD` segments (`PF_W && PF_X`), executable stacks (`PT_GNU_STACK` with `PF_X`), non-writable `PT_LOAD` segments with `.bss` (`p_filesz < p_memsz` without `PF_W`), misaligned `p_vaddr % 4096 != p_offset % 4096`, and overlapping or out-of-range page mappings.
   - Extracts defined `STT_FUNC` symbols from `SHT_SYMTAB` + `SHT_STRTAB` when section headers are present (`symbols = []` when `e_shoff == 0` or no `SHT_SYMTAB` section is present; rejects extended `e_shnum == 0` with `e_shoff > 0` and rejects `SHF_COMPRESSED` (`0x800`) on `SHT_SYMTAB` or its linked `SHT_STRTAB`): all global/weak entries first, then `STB_LOCAL` entries whose name maps to a single address (`filterUnambiguousSymbols`). First-match lookups (`Specs.Dsl.findSymbolAddr?`) therefore prefer global definitions and fail closed on a local-only name defined at two or more distinct addresses.
   - Accepts metadata headers `PT_NULL`, `PT_PHDR`, `PT_NOTE`, `PT_TLS` (`.tdata`/`.tbss` template inside a `PT_LOAD` segment, consumed by user-space `crt` startup before setting `tpidr_el0`), `PT_GNU_EH_FRAME`, `PT_GNU_STACK` (non-executable), `PT_GNU_RELRO`, and `PT_GNU_PROPERTY`.
2. **Page-Aligned `PT_LOAD` Mapping (`parseProgramHeader` vs Linux `fs/binfmt_elf.c`, 4 KiB Pages):**
   - The loader assumes a 4 KiB AArch64 page size (`Obj.pageSize = 4096`, `AT_PAGESZ = 4096`, `AT_CLKTCK = 100`); binaries linked with 64 KiB `p_align` (`0x10000`, such as `zig cc`, `rustc`, and `go`) are supported as long as `p_vaddr % 4096 == p_offset % 4096`.
   - Each `PT_LOAD` segment with `p_memsz > 0` maps the page-aligned range `[pageStart, pageEnd)` where `pageStart = p_vaddr & ~0xfff`, `lead = p_vaddr - pageStart = p_offset & 0xfff`, and `pageEnd = alignUp4096(p_vaddr + p_memsz)`.
   - **Leading page head (`[pageStart, p_vaddr)`):** Mapped directly from the file bytes `[p_offset - lead, p_offset)` (matching Linux `elf_map` with `MAP_FIXED_NOREPLACE`).
   - **Non-`.bss` tail (`p_filesz == p_memsz`):** Linux `elf_map` `mmap`s the entire page-aligned file slice `[p_offset - lead, p_offset - lead + (pageEnd - pageStart))` without calling `padzero`. `parseProgramHeader` likewise maps the file bytes through `pageEnd` (padding with `0#8` only if the file itself ends before `fileStart + regionSize`).
   - **`.bss` tail (`p_filesz < p_memsz`, `PF_W` required):** For writable segments, Linux `load_elf_binary` / `elf_load` maps the file-backed prefix and calls `padzero(elf_bss)` / `vm_brk_flags` to zero-fill `[p_vaddr + p_filesz, pageEnd)` even if non-zero bytes follow `p_offset + p_filesz` in the file. (On Linux >= 6.7, `elf_load` ignores the `padzero` `clear_user` failure when `PROT_WRITE` is absent and leaves file bytes in the fractional page tail; `parseProgramHeader` conservatively rejects non-writable `PT_LOAD` segments with `p_filesz < p_memsz` fail-closed.) `parseProgramHeader` maps `[p_offset - lead, p_offset + p_filesz)` (when `p_filesz > 0`) and zero-fills `[p_vaddr + p_filesz, pageEnd)`.
3. **Initial Stack Info-Block Layout & `ProcessInputs.execfn` Default (`buildInitialStack`):**
   - `ProcessInputs.execfn : List (BitVec 8) := []` specifies the null-free pathname passed to `execve` for `AT_EXECFN (31)`. It defaults to `[]` (the empty string `""`) when omitted by whole-binary specs that do not inspect `AT_EXECFN` (whole-binary specs for programs that read `AT_EXECFN` should set `execfn` explicitly), in which case `buildInitialStack` pushes a single NUL terminator byte `0x00` right below the 8-byte top-of-stack zero sentinel (`stackTop - 9`) and points `AT_EXECFN` at it; differential tests against `qemu-aarch64` pass `execfn := bytesOfString snap.elf.path`.
   - From `infoBase` up to `stackTop`, `buildInitialStack` is parameterized by `inputs.init.stackLayout : StackInfoLayout` (`StackInfoLayout.linux aslrShift` with `aslrShift < 4096` for Linux `fs/binfmt_elf.c:192-309` `create_elf_tables` + `arch/arm64/kernel/process.c:813-818` `arch_align_stack`, defaulting to `.linux 0`; or `StackInfoLayout.qemu` for `qemu-aarch64` `linux-user/elfload.c`). Both modes share the layout `randomBytes (16 B)` ++ `padBelow` zero bytes ++ `"aarch64\0" (8 B)` ++ `padAbove` zero bytes ++ `argv` strings ++ `envp` strings ++ `execfn ++ [0]` ++ 8-byte top-of-stack zero sentinel, with `sp = (infoBase - unpaddedTableBytes) & ~15`. Whole-binary specifications (`∀ inputs, inputs.Valid → ...`) quantify universally over `inputs.init.stackLayout` (subject to `S6`), soundly covering both real Linux (with and without ASLR) and `qemu-aarch64`.
   - At `execve(2)` time, `ElfImage.loadState` charges `PT_LOAD` segments plus only the actually mapped initial stack VMA (`initialMappedStackBytes`: `[sp, stackTop)` plus the `128 KiB` `INITIAL_STACK_EXPAND` downward expansion from `fs/exec.c:703-719`, capped at `stackSize` — not the full `8 MiB` `RLIMIT_STACK` window) against `inputs.init.rlimits.rlimAs` (`RLIMIT_AS`), and writable `PT_LOAD` segments against `inputs.init.rlimits.rlimData` (`RLIMIT_DATA`). Runtime `brk`/`mmap`/`mprotect`/`mremap`/`munmap` and regular-file `write`/`writev` enforce `rlimAs`, `rlimData`, and `rlimFsize` (`SIGXFSZ` / `-EFBIG`). `ProcessInit.Valid` (`R1`–`R3`) assumes Linux boot-time `INIT_RLIMITS` (`RLIM_INFINITY`); specifications verifying finite resource ceilings can omit `RlimitsValid` and quantify over `inputs.init.rlimits` directly.

---

## Whole-Binary Judgments (`Semantics.lean`)

```lean
ElfRunsTo elfBytes (pre : ProcessInputs → Prop) (post : ProcessInputs → ProcessOutcome → Prop)
  (oom := fun _ _ => False) (prog := Program.pureMem)
  (tracePost := fun _ _ _ => True) (cpuPre := CpuProfile.Valid)
```

- **Always quantify top-level specs over `cpu : CpuProfile` (`cpu.Valid`):** Use `ElfRunsTo` /
  `ElfPartialRunsTo` / `ElfCorrect` / `ElfSafe` / `ElfRefines` / `ElfSyscallEquiv` (whose default
  `cpuPre` is `CpuProfile.Valid`), or `∀ cpu : CpuProfile, cpu.Valid → <Stmt>For (arm64MachineFor cpu) elf`
  for ISA-agnostic `AsmCore.Process.Machine`-parameterized statements. Add `cpu.<feat> = true`
  premises only where the binary genuinely executes instructions from an optional ISA extension.
  **Do not instantiate top-level `Spec/Top.lean` contracts with baseline `arm64Machine`** (which
  pins `CpuProfile.baseline` only, fixing `sveVl`, `zvaGranule`, `cacheLine`, and disabling all
  optional extensions).
- `elfBytes` must parse (`ElfImage.parse elfBytes = .ok img`) **outside** `∀ cpu, cpuPre cpu → ∀ inputs`, so the binary
  is validated as a `WellFormed` static `ET_EXEC` image even when `pre` is unsatisfiable.
- For every `cpu` with `cpuPre cpu` and every `inputs` with `pre inputs` and
  `cpu.AuxvConsistent inputs.init.auxv`, loading succeeds and `ProcessRunsTo prog (MtState.ofSingle s0) (post inputs)
  (oom inputs)` holds. `ProcessRunsTo` is defined via inductive demonic reachability (`StepReaches`):
  every possible execution branch terminates in finitely many `Step prog` transitions at a state
  that either has terminated with an outcome satisfying `post` or stopped with `.OutOfMemory`
  satisfying `oom`, without ever faulting, halting on unmapped memory, getting stuck, or diverging.
- `ElfPartialRunsTo elfBytes pre post (oom := …) (prog := …)` has the same shape with
  `ProcessPartialRunsTo` in place of `ProcessRunsTo`. It is **partial correctness**: it makes no
  termination claim and holds vacuously for runs that never stop, but every run that does stop
  satisfies `post` (or `oom`) and no reachable state is stuck. `ElfRunsTo` implies it directly.
- `ElfCorrect elfBytes pre post` adds `out.exitCode = 0#64 ∧ out.signal = none` to `post` and forbids
  OOM; `ElfSafe elfBytes pre` is `ElfCorrect` with a trivial `post`.
- `elfRunsTo_oomTrue_of_budgeted` lifts any budgeted `ElfRunsTo` (`oom := fun _ _ => False` under a
  `physMemAvail` bound) to unconditional memory safety (`oom := fun _ _ => True`).
- Specs keep auxiliary parameters (`src dst`, `level oneshot`) as outer `∀` binders, put all input
  assumptions in `pre` (`fun inputs => inputs.Valid ∧ …`), and pair each statement with a
  non-vacuity `example : ∃ inputs …, inputs.Valid ∧ …`.
- Passing `(prog := Program.stdioCli)` (or another minimal bundle) keeps `Syscall.standard` out of
  the statement's constant closure (checked by `#trusted_closure_modules!`).
- Untrusted `execve` stack adequacy (`ExecveStackLayout`, `elfRunsTo_of_safeRun`) and O(N) static ELF
  carving (`elab_static_carve`) live in [`../../../ProofLib/Process/ElfInit.lean`](../../../ProofLib/Arm64/Process/ElfInit.lean)
  and [`../../../ProofLib/Process/StaticCarve.lean`](../../../ProofLib/Arm64/Process/StaticCarve.lean).

### Concurrency Model & Explicit Scope (`MtState.lean`, `MtSemantics.lean`)

- **Unified semantics:** `arm64Machine` executes directly over `MtState` and `MtStep`; single-threaded
  programs simply run on `mainTid = 1` (matching `SIM_TID = 1`) without invoking `SYS_clone`.
- **Existential child TID allocation:** The initial thread uses `mainTid = 1` (matching `SIM_TID = 1`),
  and `MtCloneStep` chooses each child thread ID existentially from any `childTid ≠ 0, mainTid` below
  `PID_MAX_LIMIT` not currently occupied by a live thread (including reuse of exited non-leader TIDs).
- **Sequentially consistent (SC) interleaving:** `MtStep` models fine-grained sequentially consistent
  instruction/syscall interleaving across threads (`DMB`, `DSB`, and `ISB` are architectural no-ops;
  relaxed / weak-memory reordering and hardware store buffers are out of scope).
- **Nondeterministic LL/SC reservations:** `LDXR*`/`LDXP*` set per-thread `exclMon`, `CLREX` clears it,
  overlapping cross-thread writes invalidate it (`invalidateOtherMonitors`), and `STXR*`/`STXP*`
  additionally consult the per-thread `exclFails : List Bool` oracle to model spurious and same-ERG
  failures (`Ws := 1`). Whole-binary proofs quantify universally over `exclFails`.
- **Asynchronous POSIX signals (`1..31`), `rt_sigframe` / `rt_sigreturn`, & reactive `EnvModel` (`MtSignal.lean`, `AsmCore/Linux/Env.lean`):**
  `MtSignal.lean` models Linux `7.3` AArch64 `rt_sigframe` delivery (`4,704` bytes, `FPSIMD_MAGIC`,
  `SA_ONSTACK`/`sigaltstack`, `SA_SIGINFO`, `SA_NODEFER`, `SA_RESETHAND`, `SA_RESTORER` vs. vDSO
  `KERNEL_RT_SIGRETURN_PC` trampoline), `SYS_rt_sigreturn` (`139`), multi-threaded `SYS_tgkill`,
  `SYS_rt_sigprocmask`, `SYS_rt_sigaction` pending flush, and `FUTEX_WAIT` `-EINTR`/`SA_RESTART`
  wakeup across both per-thread `ts.sigPending` and process-wide `sharedSigPending`. Open-world
  specifications (`ElfRunsToWithEnv` / `ElfPartialRunsToWithEnv`) couple `MtStep` with an
  observable-`ioTrace` reactive automaton `env : EnvModel` (`ExtEvent.extSignal`, `ExtEvent.extTick`
  driving `monoNs` / `clock_gettime`), defaulting to `EnvModel.quiet` so existing closed-world
  `ElfRunsTo` proofs remain completely signal-free and unchanged.

### Multi-Process & `fork(2)` Scope (`SysSemantics.lean`)

`SysSemantics.lean` layers multi-process execution (`SysElfRunsTo`, `SysElfPartialRunsTo`,
`arm64SysMachineFor cpu`) additively over `AsmCore.Process.SysState` and the unified 3-layer OFD
`FsState` (`ProcFsState` + `KernelFsState`). It intentionally models a small, auditable
`fork`/`execve`/`wait4`/pipe subset and **fails closed** (`SysState.setFault (.Exception ...)`)
whenever a program exercises unmodeled `fork(2)` or multi-process state:

- **Modeled**: single-threaded `fork()` (`clone(SIGCHLD | 0, child_stack = 0)`) satisfying
  `ForkStateSupported` (including `-EAGAIN`/`-ENOMEM` errors and private COW address-space
  duplication), Layer-2 OFD sharing for `.stdio`, `.pipeEnd`, `.localFile`, `.localDir`, `.oPath`,
  and `.devUrandom`, `execve` on regular static AArch64 `ET_EXEC` files (`FD_CLOEXEC` close +
  caught handler flush), `wait4` (`-1` or `pid > 0`, `options ∈ {0, WNOHANG}`, `rusage = 0`),
  reparenting to `initPid`, anonymous `pipe2`/blocking `read`/`write`/`SIGPIPE`/zero-timeout
  `ppoll`, `dup`/`dup3`, `getpid`/`getppid`/`gettid`/`set_tid_address`.
- **Fail-closed unmodeled boundaries**:
  - `fork()` from a multi-threaded parent (`∃ t ≠ tid, proc.threads t ≠ none`);
  - `clone(2)` flags outside `CLONE_THREAD_REQUIRED` or `fork()` (`CLONE_VFORK`, `CLONE_VM`,
    `CLONE_FILES`, `CLONE_FS`, `CLONE_SIGHAND`, `CLONE_PIDFD`, `CLONE_NEW*`, non-zero stack);
  - `fork()` with open `.memfd`, `.socket`, `.eventfd`, `.epoll`, `.custom`, or dangling OFDs
    (`ForkFdsSupported`);
  - `fork()` with pending signals (`sigPending`/`sharedSigPending`), custom caught signal handlers
    (anything other than `SIG_DFL`/`SIG_IGN`), non-empty `sigaltstack`, active signal trampoline
    (`sigTrampolineDepth > 0`), reactive `EnvModel` (`monoNs`/`ioTrace`), exiting parent
    (`groupExit ≠ none`), or pending SVE `MOVPRFX`;
  - `madvise` fork-inheritance advice (`MADV_DONTFORK`, `MADV_DOFORK`, `MADV_WIPEONFORK`,
    `MADV_KEEPONFORK`), `tgkill`/`tkill`, and non-private `futex` (`FUTEX_PRIVATE_FLAG = 0`) in
    `SysSvcStep` (plus `MAP_SHARED`, `flock`/`F_SETLK`, `rseq` which already fail closed in
    `AsmCore`/`Arm64` syscall handlers).
- **Residual scope notes**: `physMemAvail` is accounted per process rather than globally pooled
  across parent and child; `SysStepCore` does not deliver asynchronous signals (`deliver_sig` /
  `rt_sigframe`).

---

## Differential Testing Against `qemu-aarch64` & Remaining Assumptions

[`Arm64/Testing/ElfLoaderDiff/`](../../Testing/ElfLoaderDiff/README.md) ([`tools/run-trusted-tests/src/elf_loader_diff/`](../../../tools/run-trusted-tests/src/elf_loader_diff/mod.rs) via [`scripts/elf-loader-diff`](../../../scripts/elf-loader-diff)) differentially tests `ElfImage.parse`, `buildInitialStack`, and `ElfImage.loadState` at `pc == e_entry` against `qemu-aarch64` user mode (`tools/proc-snapshot --entry-only` with `ADDR_NO_RANDOMIZE` and `-seed 0`) across a multi-compiler corpus (`llvm-mc` + `ld.lld` assembly and custom multi-RW / mid-page `.bss` / `PT_TLS` + `PT_GNU_RELRO` layouts, `zig cc`/musl at `-O0` and `-O2`, optional `gcc`+`glibc`, Rust `no_std` and `std`, and Go `GOOS=linux GOARCH=arm64 CGO_ENABLED=0`).

### Explicit Normalizations and Modeling Assumptions at `pc == e_entry`

When `ProcessInputs` is configured with the QEMU run's `execfn` (`snap.elf.path`), `stackTop`, `stackSize`, `AT_RANDOM` 16-byte seed, `AT_HWCAP`/`AT_HWCAP2`, and `uid`/`euid`/`gid`/`egid`, the Lean initial `State` and `qemu-aarch64` agree on every `PT_LOAD` page (address, permissions, and all 4,096 bytes per page), `pc`, `x0`–`x30` (`0`), `tpidr_el0` (`0`), `argc`, `argv`, `envp`, all scalar and pointer `auxv` payloads and addresses, the entire `[infoBase, stackTop)` stack info block **byte-for-byte**, `brkStart`, and unmapped gaps, subject to two harness-asserted `qemu-aarch64` differences (Gaps #1–#2) and documented differences between `qemu-aarch64`/`loadState` and the Linux kernel (Gap #3):

1. **Gap #1 (`PState` / `CPSR` at `e_entry`)**:
   - Linux `start_thread` (`arch/arm64/include/asm/processor.h`) and Lean `ElfImage.loadState` initialize `PState` to `0` (`NZCV = 0000`).
   - QEMU user-mode TCG (`target/arm/cpu.c`) initializes `env->ZF = 0` on CPU reset, which encodes `CPSR.Z = 1` (`cpsr = 0x40000000`) when read over the GDB stub before the first flag-setting instruction. Both exact values are asserted in `compareEntryRegisters`.
2. **Gap #2 (`AT_SYSINFO_EHDR = 33` vDSO page)**:
   - Both `qemu-aarch64` and the Linux kernel map a `[vdso]` (`r-x`) page and emit `AT_SYSINFO_EHDR (33)` in `auxv`.
   - Lean intercepts `svc #0` directly via `Program.svc` (`Arm64.execSyscall`, `Arm64/Trusted/Syscalls.lean`), so `[vdso]` is not mapped. `AuxvValid` (`X3c` `no_vdso`) therefore excludes `AT_SYSINFO_EHDR` from `auxv.extra`: a vDSO pointer into unmapped memory would fault when libc dereferences it, so verified statements cover the libc `svc #0` fallback paths. The concrete loader-diff harness, which does not assume `ProcessInputs.Valid`, can still pass `AT_SYSINFO_EHDR` via `ProcessInputs.init.auxv.extra` to check stack layout (tested in `c_zig_o2_vdso_extra_auxv`, where `leanSp == qemuSp` and the entire initial stack frame `[sp, stackTop)` matches `qemu-aarch64` byte-for-byte).
3. **Resolved Gap #3 (Stack info-block 16-byte alignment padding: Linux `fs/binfmt_elf.c` + `qemu-aarch64`)**:
   - `ProcessInit.stackLayout : StackInfoLayout` explicitly models both real Linux (`StackInfoLayout.linux aslrShift` for `aslrShift < 4096`, matching `fs/binfmt_elf.c:192-309` `create_elf_tables` + `arch/arm64/kernel/process.c:813-818` `arch_align_stack`, where `AT_PLATFORM` and `AT_RANDOM` sit at `(argv[0] - aslrShift) & ~0xf - 8` and `- 24`, i.e. `8 mod 16`, with `< 16` zero bytes between `AT_NULL` and `AT_RANDOM` so `sp % 16 == 0`) and `qemu-aarch64` (`StackInfoLayout.qemu`, matching `linux-user/elfload.c` byte-for-byte for differential testing). Whole-binary proofs (`∀ inputs, inputs.Valid → ...`) quantify universally over `stackLayout` (`S6`), so every verified binary is simultaneously sound under real Linux (with and without ASLR) and `qemu-aarch64`. Other unmodeled kernel details remain documented in `docs/trust-story/trust-story.md` (`AT_PHDR` edge cases, post-`.bss` `brk` guard/ASLR gap, `auxv` ordering and `AT_HWCAP3`/`AT_MINSIGSTKSZ`/`AT_RSEQ_*`, and `PT_GNU_PROPERTY`).

---

## Untrusted Counterparts

- **`execve` initial stack layout (`ExecveStackLayout`), `SafeRun` adequacy bridges (`elfRunsTo_of_safeRun`, `world_init_of_carve_static`, `world_init_with_sigs_of_carve_static`), O(N) ELF64 checker (`FastElf`), and static ELF carving (`elab_static_carve`, `extract_loaded_ctx`, `extract_writable_init`):** [`../../../ProofLib/Process/ElfInit.lean`](../../../ProofLib/Arm64/Process/ElfInit.lean), [`../../../ProofLib/Process/FastElf.lean`](../../../ProofLib/Arm64/Process/FastElf.lean), and [`../../../ProofLib/Process/StaticCarve.lean`](../../../ProofLib/Arm64/Process/StaticCarve.lean) (guide: [`../../../ProofLib/Process/README.md`](../../../ProofLib/Arm64/Process/README.md)).
- **Entry-state & end-to-end differential harnesses against `qemu-aarch64`:** [`Arm64/Testing/ElfLoaderDiff/README.md`](../../Testing/ElfLoaderDiff/README.md) (`scripts/elf-loader-diff`) and [`Arm64/Testing/ProcessE2E/README.md`](../../Testing/ProcessE2E/README.md) (`scripts/process-e2e`).
- **Syscall regression & differential tests:** [`Arm64/Testing/Regression/StdSyscalls.lean`](../../Testing/Regression/StdSyscalls.lean), [`Arm64/Testing/Regression/SyscallFamilies.lean`](../../Testing/Regression/SyscallFamilies.lean), and [`Arm64/Testing/SyscallDiff/README.md`](../../Testing/SyscallDiff/README.md) (`scripts/syscall-diff-cases`).
