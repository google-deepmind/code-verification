# Linux AArch64 Syscall Families (`Arm64/Trusted/Syscalls/`)

This directory organizes the 64 modeled Linux AArch64 supervisor calls (`SVC #0`, dispatched on
`X8` in `Syscall.dispatch` over the shared `AsmCore.Syscall.*Table` builders mirrored identically
on Linux x86-64 in `X86/Trusted/Syscalls.lean`) along the upstream `linux-7.3` kernel directory hierarchy
(`Include/`, `Fs/`, `Mm/`, `Kernel/`, `Drivers/`, `Net/`), paired with composable per-family
dispatch bundles (`Stdio.lean`, `FileIo.lean`, `Alloc.lean`, `Net.lean`, plus single-file family
tables in `Fs/Select.lean`, `Fs/Eventpoll.lean`, `Kernel/Signal.lean`, `Kernel/Time.lean`,
`Drivers/Random.lean`, and `Kernel/Sys.lean`).

## Upstream Linux `7.3` Source Mapping

Every handler in `Arm64/Trusted/Syscalls/` is audited against the pinned upstream `linux-7.3`
kernel source tree
and differentially tested against `qemu-aarch64` in
[`Arm64/Testing/SyscallDiff/`](../../Testing/SyscallDiff/README.md).

| Subtree / Module | Upstream `linux-7.3` Source | Syscall numbers (`__NR_*`) | Key exports |
|---|---|---|---|
| [`Include/Errno.lean`](Include/Errno.lean) | `include/uapi/asm-generic/{errno-base,errno}.h` | — | `EPERM` (`1`) .. `EINPROGRESS` (`115`), `EDESTADDRREQ` (`89`), `EFAULT_RET` (`-14`), `IsSocketErrno` |
| [`Include/Uapi.lean`](Include/Uapi.lean) | `arch/arm64/kernel/syscall.c`, `include/uapi/asm-generic/unistd.h`, `include/linux/fs.h`, `fs/namei.c` | — | `SIM_TID`, `USER_VA_LIMIT` (`2 ^ 48`, `[INTENTIONAL_SCOPE]`: 48-bit VA / 4 KiB `PAGE_SIZE`), `MAX_RW_COUNT` (`0x7ffff000 = INT_MAX & PAGE_MASK`, `[INTENTIONAL_SCOPE]`: assumes 4 KiB `PAGE_SIZE`; 16 KiB / 64 KiB kernels clamp at `0x7fffc000` / `0x7fff0000`), `PATH_MAX`, `NAME_MAX`, `MAXSYMLINKS`, `decodeSockaddrIn?`, `decodeSockaddrInOrUnspec?`, `readCBytes`, `readCString`, `checkOwnerPerm`, `resolveDirFd`, `resolveAtPath`, `encodeLinuxStat`, `arm64Abi`, `Syscall.dispatch` |
| [`Fs/ReadWrite.lean`](Fs/ReadWrite.lean) | `fs/read_write.c`, `fs/open.c`, `drivers/char/random.c` | `fallocate` (`47`), `lseek` (`62`), `read` (`63`), `write` (`64`), `pread64` (`67`), `pwrite64` (`68`) | `SEEK_SET`, `SEEK_CUR`, `SEEK_END`, `writeFileBytes`, `truncateFileBytes`, `FS_SAFE_MAX_FILESIZE`, `FsState.fileBytes`, `execRead`, `execReadRel`, `execWrite`, `execLseek`, `execPread64Rel`, `execPwrite64`, `execFallocate` |
| [`Fs/ReadWritev.lean`](Fs/ReadWritev.lean) | `fs/read_write.c`, `lib/iov_iter.c`, `include/uapi/linux/uio.h` | `readv` (`65`), `writev` (`66`) | `UIO_MAXIOV`, `readIovecs`, `execIovLoop`, `execRwvCommon`, `execReadv`, `execWritev` (sequential `execRead`/`execWrite` per segment) |
| [`Fs/Open.lean`](Fs/Open.lean) | `fs/open.c`, `fs/namei.c`, `include/uapi/linux/openat2.h` | `fchdir` (`50`), `openat` (`56`), `close` (`57`), `openat2` (`437`) | `O_*`, `RESOLVE_*`, `OPENAT_KNOWN_MASK`, `checkOpenFlags`, unified `openatPure` (cwd/umask/owner-DAC/`O_PATH`/`RESOLVE_*`), `applyOpenVerdict`, `execOpenat`, `execOpenat2`, `execClose`, `execFchdir` |
| [`Fs/Namei.lean`](Fs/Namei.lean) | `fs/namei.c`, `include/uapi/linux/{fcntl,fs}.h` | `mkdirat` (`34`), `unlinkat` (`35`), `symlinkat` (`36`), `renameat` (`38`), `renameat2` (`276`) | `AT_REMOVEDIR_W32`, `RENAME_*`, `execMkdirat`, `execUnlinkat`, `execSymlinkat`, `execRenameat`, `execRenameat2` |
| [`Fs/Stat.lean`](Fs/Stat.lean) | `fs/stat.c`, `fs/open.c`, `include/uapi/asm-generic/stat.h`, `include/uapi/linux/stat.h` | `fchmod` (`52`), `fchmodat` (`53`), `readlinkat` (`78`), `newfstatat` (`79`), `fstat` (`80`), `statx` (`291`) | `DEV_URANDOM_MODE`, `DEV_URANDOM_RDEV`, `encodeGenericDevStat`, `STATX_BASIC_STATS`, `encodeStatx`, `execNewfstatat`, `execFstat`, `execStatx`, `execReadlinkatRel`, `execFchmod`, `execFchmodat` |
| [`Fs/Fcntl.lean`](Fs/Fcntl.lean) | `fs/fcntl.c` | `fcntl` (`25`) | `F_GETFD_W32`, `F_SETFD_W32`, `execFcntl` (`F_DUPFD`, `F_GETFD`, `F_SETFD`, `F_GETFL`, `F_DUPFD_CLOEXEC`) |
| [`Fs/Ioctl.lean`](Fs/Ioctl.lean) | `fs/ioctl.c` | `ioctl` (`29`) | `FIO*`, `isTtyOnlyIoctl`, `execIoctl` |
| [`Fs/Readdir.lean`](Fs/Readdir.lean) | `fs/readdir.c`, `include/linux/dirent.h` | `getdents64` (`61`) | `DT_UNKNOWN`, `DT_DIR`, `DT_REG`, `DT_LNK`, `LinuxDirent64.{reclen,toBytes}`, `packLinuxDirents64`, `dirEntriesSpec`, relational `execGetdents64Rel` |
| [`Fs/Sync.lean`](Fs/Sync.lean) | `fs/open.c`, `fs/sync.c` | `ftruncate` (`46`), `fsync` (`82`) | `execFtruncate`, `execFsync` |
| [`Fs/Utimes.lean`](Fs/Utimes.lean) | `fs/utimes.c`, `include/linux/stat.h` | `utimensat` (`88`) | `UTIME_NOW`, `UTIME_OMIT`, `isValidUtimeNsec`, `execUtimensat` |
| [`Fs/Select.lean`](Fs/Select.lean) | `fs/select.c`, `include/uapi/asm-generic/poll.h` | `ppoll` (`73`) | `POLL*`, `evalPpollEntries`, `writePollRevents`, `ValidPollRevents`, relational `execPpollRel` (`nfds = 0` positive timeout sleep, zero-timeout stdio probes, pollable sockets) |
| [`Fs/Eventpoll.lean`](Fs/Eventpoll.lean) | `fs/eventfd.c`, `fs/eventpoll.c`, `include/uapi/linux/{eventfd,eventpoll}.h` | `eventfd2` (`19`), `epoll_create1` (`20`), `epoll_ctl` (`21`), `epoll_pwait` (`22`) | `EFD_*`, `EPOLL*`, `eventfdReadyEvents`, `ValidEpollEntryEvent`, `ValidEpollBatch`, `ValidEpollDelivery`, `execEventfd2`, `execEpollCreate1`, `execEpollCtl`, relational `execEpollPwaitRel` |
| [`Mm/Mmap.lean`](Mm/Mmap.lean) | `mm/mmap.c`, `mm/vma.c` | `brk` (`214`), `munmap` (`215`), `mmap` (`222`) | `PAGE_SIZE`, `pageAlignUp`, `MMAP_PROT_{NONE,READ,RW}`, `MAP_*` (`MAP_FIXED`, `MAP_FIXED_NOREPLACE`, `MAP_STACK`, `MAP_NORESERVE`, `MAP_POPULATE`, ...), `mmapFlagsSupported`, `ValidMmapAddr`, `execMmapAt`, `execMmapRel`, `execMunmap`, `execBrk` |
| [`Mm/Mprotect.lean`](Mm/Mprotect.lean) | `mm/mprotect.c` | `mprotect` (`226`) | `SYS_MPROTECT`, `MMAP_PROT_RX`, `execMprotectDirtySpan`, `execMprotect` (`PROT_NONE`, `PROT_READ` freeze, `PROT_RW`, one-way W^X `Perm.rw → Perm.rx` + AArch64 `.dirty` I-cache marking, and Linux partial-range mapped-prefix commit + `-ENOMEM`) |
| [`Mm/Mremap.lean`](Mm/Mremap.lean) | `mm/mremap.c` | `mremap` (`216`) | `MREMAP_MAYMOVE`, `Mem.remapRw`, `execMremapRel` |
| [`Mm/Madvise.lean`](Mm/Madvise.lean) | `mm/madvise.c` | `madvise` (`233`) | `MADV_*` (`DONTNEED`, `DONTNEED_LOCKED`, `FREE`, `DONTFORK`, `DOFORK`, `COLD`, `PAGEOUT`, `MERGEABLE`, `UNMERGEABLE`, `POPULATE_READ/WRITE`, `COLLAPSE`, ...), `Mem.zeroNonFrozen`, `Mem.madvFreeNonFrozen`, `execMadvise`, relational `execMadviseRel` |
| [`Kernel/Exit.lean`](Kernel/Exit.lean) | `kernel/exit.c` | `exit` (`93`), `exit_group` (`94`) | `execExit` |
| [`Kernel/Fork.lean`](Kernel/Fork.lean) | `kernel/fork.c`, `include/uapi/linux/sched.h` | `clone` (`220`) | `SYS_CLONE`, `CLONE_*`, `validUserWrite4Addr`, `partialUserWrite4Addr`, `cloneFlagsUnsupported`, `cloneAllocAndPtid` (consumed by [`../Process/MtSemantics.lean`](../Process/MtSemantics.lean)) |
| [`Kernel/Signal.lean`](Kernel/Signal.lean) | `kernel/signal.c` | `tkill` (`130`), `tgkill` (`131`), `sigaltstack` (`132`), `rt_sigaction` (`134`), `rt_sigprocmask` (`135`) | `LINUX_SIG*`, `SIG_DFL`, `SIG_IGN`, `SIG_UNBLOCKABLE_MASK`, `SIGABRT_MASK`, `UAPI_SA_FLAGS`, `SS_*`, `MINSIGSTKSZ`, `SigAction.toBytes`, `SigAltStack.*`, `execRtSigprocmask`, `execSigaltstack`, `execRtSigaction`, `execTkill`, `execTgkill` |
| [`Kernel/Sys.lean`](Kernel/Sys.lean) | `kernel/fork.c`, `kernel/futex/`, `kernel/sched/syscalls.c`, `kernel/sys.c`, `mm/madvise.c` | `set_tid_address` (`96`), `futex` (`98`), `sched_getaffinity` (`123`), `sched_yield` (`124`), `umask` (`166`), `prctl` (`167`), `getpid` (`172`), `gettid` (`178`) | `FUTEX_*`, `PR_SET_VMA`, `PR_SET_VMA_ANON_NAME`, `encodeSchedAffinityMask`, `execSetTidAddress`, `execGetpid`, `execSchedGetaffinityRel`, `execSchedYield`, `execPrctlRel`, `execFutex`, `execUmask` |
| [`Kernel/Time.lean`](Kernel/Time.lean) | `kernel/time/posix-timers.c` | `clock_gettime` (`113`) | `encodeTimespec`, `execClockGettimeRel` |
| [`Drivers/Random.lean`](Drivers/Random.lean) | `drivers/char/random.c` | `getrandom` (`278`) | `GRND_*`, `execGetrandomRel` (uses `MAX_RW_COUNT` from [`Include/Uapi.lean`](Include/Uapi.lean)) |
| [`Net/Socket.lean`](Net/Socket.lean) | `net/socket.c`, `net/ipv4/af_inet.c`, `net/core/sock.c`, `net/unix/af_unix.c` | `socket` (`198`), `connect` (`203`), `sendto` (`206`), `recvfrom` (`207`), `setsockopt` (`208`), `getsockopt` (`209`), `shutdown` (`210`) | `AF_*`, `SOCK_*`, `SOL_SOCKET`, `SO_*`, `SHUT_*`, `MSG_*`, `encodeSockaddrIn`, `execSocket`, `execConnectRel`, `execSendtoRel`, `execRecvfromRel`, `execSetsockopt`, `execGetsockoptRel`, `execShutdownRel` |

## Why per-family tables?

What a reader must trust for a Lean theorem is the transitive closure of constants reachable from
its **statement** (`Expr.getUsedConstants`). Because each bundle (`Syscall.stdioWrite`,
`Syscall.stdioCli`, `Syscall.fileIo`, `Syscall.poll`, `Syscall.alloc`, `Syscall.net`, ...)
constructs its `Syscall.dispatch` table directly from that family's handlers rather than filtering
`Syscall.standard` at run time, a specification parameterized by `(svc := Syscall.stdioCli)` or
`(svc := noSyscalls)` has **zero** constants from `Arm64.Trusted.Syscalls.Alloc` (`execMmapRel`,
`execMunmap`, `execMremapRel`, `execMprotect`, `execMadvise`, `execBrk`) in its kernel dependency
closure.

CI enforces constant-closure scoping via `#trusted_closure` (`ProofLib/Core/TrustedClosure.lean` and
`scripts/trusted-closure`).

## Family Bundle Modules

| Module | Syscall numbers (`__NR_*`) | Key exports & bundles |
|---|---|---|
| [`Include/Uapi.lean`](Include/Uapi.lean) | — | Re-exports [`Include/Errno.lean`](Include/Errno.lean); defines the AArch64 ABI adapters (`arm64Abi`, `arm64Args`, `applySyscallResult`) over `AsmCore.Syscalls.Include.Abi`, `Syscall.SyscallRel`, and `Syscall.dispatch` |
| [`Stdio.lean`](Stdio.lean) | `read` (`63`), `write` (`64`), `readv` (`65`), `writev` (`66`), `exit` (`93`), `exit_group` (`94`) | Re-exports [`Fs/ReadWrite.lean`](Fs/ReadWrite.lean), [`Fs/ReadWritev.lean`](Fs/ReadWritev.lean), and [`Kernel/Exit.lean`](Kernel/Exit.lean) (8-bit `status &&& 0xff#64` masking, `RLIMIT_FSIZE` clamping and `SIGXFSZ`/`-EFBIG` handling); defines `Syscall.stdioWrite`, `Syscall.stdioCli` |
| [`FileIo.lean`](FileIo.lean) | `fcntl` (`25`), `ioctl` (`29`), `mkdirat` (`34`), `unlinkat` (`35`), `symlinkat` (`36`), `renameat` (`38`), `ftruncate` (`46`), `fallocate` (`47`), `fchdir` (`50`), `fchmod` (`52`), `fchmodat` (`53`), `openat` (`56`), `close` (`57`), `getdents64` (`61`), `lseek` (`62`), `pread64` (`67`), `pwrite64` (`68`), `readlinkat` (`78`), `newfstatat` (`79`), `fstat` (`80`), `fsync` (`82`), `utimensat` (`88`), `umask` (`166`), `renameat2` (`276`), `statx` (`291`), `openat2` (`437`) | Re-exports `Fs/{ReadWrite,Open,Sync,Namei,Stat,Fcntl,Ioctl,Readdir,Utimes}.lean` and `Kernel/Sys.lean` (for `execUmask`); defines `Syscall.fileIoOnlyTable` (`26` syscalls) and `Syscall.fileIo` (`stdioTable ++ fileIoOnlyTable`, `32` syscalls) |
| [`Fs/Select.lean`](Fs/Select.lean) | `ppoll` (`73`) | `execPpollRel`, `Syscall.pollTable`, `Syscall.poll` |
| [`Fs/Eventpoll.lean`](Fs/Eventpoll.lean) | `eventfd2` (`19`), `epoll_create1` (`20`), `epoll_ctl` (`21`), `epoll_pwait` (`22`) | `execEventfd2`, `execEpollCreate1`, `execEpollCtl`, `execEpollPwaitRel`, `Syscall.eventpollTable`, `Syscall.eventpoll` |
| [`Alloc.lean`](Alloc.lean) | `brk` (`214`), `munmap` (`215`), `mremap` (`216`), `mmap` (`222`), `mprotect` (`226`), `madvise` (`233`) | Re-exports `Mm/{Mmap,Mprotect,Mremap,Madvise}.lean` (enforcing `RLIMIT_AS` / `RLIMIT_DATA` with `VM_STACK` `isStackByte` exclusion); defines `Syscall.alloc` (`6` syscalls) |
| [`Kernel/Signal.lean`](Kernel/Signal.lean) | `tkill` (`130`), `tgkill` (`131`), `sigaltstack` (`132`), `rt_sigaction` (`134`), `rt_sigprocmask` (`135`) | Signal handlers plus `Syscall.signalsTable`, `Syscall.signals` |
| [`Kernel/Time.lean`](Kernel/Time.lean) | `clock_gettime` (`113`) | `execClockGettimeRel`, `Syscall.timeTable`, `Syscall.time` |
| [`Drivers/Random.lean`](Drivers/Random.lean) | `getrandom` (`278`) | `execGetrandomRel`, `Syscall.randomTable`, `Syscall.random` |
| [`Kernel/Sys.lean`](Kernel/Sys.lean) | `set_tid_address` (`96`), `futex` (`98`), `sched_getaffinity` (`123`), `sched_yield` (`124`), `prctl` (`167`), `getpid` (`172`), `gettid` (`178`) | Thread/futex/scheduler/`prctl`/affinity handlers plus `Syscall.miscTable`, `Syscall.misc` |
| [`Net.lean`](Net.lean) | `socket` (`198`), `connect` (`203`), `sendto` (`206`), `recvfrom` (`207`), `setsockopt` (`208`), `getsockopt` (`209`), `shutdown` (`210`) | Thin family umbrella re-exporting [`Net/Socket.lean`](Net/Socket.lean); defines `Syscall.netTable`, `Syscall.net` (`7` syscalls) |
| [`../Syscalls.lean`](../Syscalls.lean) | All `64` modeled syscalls | `Syscall.none`, `Syscall.standardTable`, `Syscall.standard`, `Program.linux` |

## Dynamic Code Generation (One-Way W^X and AArch64 I-Cache Coherency)

[`Mm/Mprotect.lean`](Mm/Mprotect.lean) delegates virtual-memory permission checks to [`AsmCore/Syscalls/Mm/Mprotect.lean`](../../../AsmCore/Syscalls/Mm/Mprotect.lean) (`AsmCore.execMprotect`) and tracks AArch64 instruction-cache coherency in `CpuState.icache` ([`Arm64/Trusted/ISA/State.lean`](../ISA/State.lean)):

- **Permitted `mprotect` transitions:** `PROT_NONE` (`0x0`) and `PROT_READ | PROT_WRITE` (`0x3`) on non-frozen mapped memory; one-way `PROT_READ` (`0x1`) freezing (`Perm.rw`/`Perm.protNone → Perm.ro`, plus idempotent `Perm.ro → Perm.ro`); idempotent `PROT_READ | PROT_EXEC` (`0x5`, `MMAP_PROT_RX`) on already-`Perm.rx` pages; and one-way W^X freezing (`Perm.rw → Perm.rx`) via `PROT_READ | PROT_EXEC` on initialized (non-`MADV_FREE`, `metaReadable`) writable pages, which updates `dataVm` accounting and permanently joins the immutable frozen region (`Mem.KeepsFrozen`). When a page-aligned range spans mapped pages followed by an unmapped gap, `AsmCore.execMprotect` follows Linux `7.3` `do_mprotect_pkey` (`mm/mprotect.c`): it commits the maximal contiguous mapped page prefix `[addr, addr + pref)` and returns `-ENOMEM` (or returns `-ENOMEM` with no memory changes when `pref = 0`).
- **AArch64 fail-closed I-cache coherency:** On a non-empty `Perm.rw → Perm.rx` freeze (full-range or committed mapped prefix `[addr, addr + span)` via `execMprotectDirtySpan`), `execMprotect` marks `[addr, addr + span)` as `.dirty` in `CpuState.icache` (`dirtyIcacheRange`). Instruction fetch (`fetchState` in [`Arm64/Trusted/ISA/Semantics.lean`](../ISA/Semantics.lean)) fails closed until userspace executes the architectural cache-maintenance sequence over every 64-byte line: `DC CVAU` → `DSB ISH`/`OSH`/`SY` → `IC IVAU` → `DSB ISH`/`OSH`/`SY` → `ISB` (with `MRS CTR_EL0` exposing `0x8444c004`, encoding 64-byte D/I cache lines and `IDC = 0, DIC = 0`). Static ELF `.text` starts `.synced`, and subroutine contracts in [`Specs/Dsl/Core.lean`](../../../Specs/Dsl/Core.lean) scope coherency to the loaded code region (`CodeIcacheSynced codeLoaded s0.icache`), leaving unrelated pages (including freshly `mprotect`-ed JIT pages awaiting `ISB`) unconstrained.
- **Out of scope (fail-closed):** Mutable or reclaimable JIT code and self-overwriting code are out of scope. `PROT_WRITE | PROT_EXEC` (`RWX`), thawing `Perm.rx → Perm.rw` or `Perm.rx → PROT_NONE`, `PROT_READ | PROT_EXEC` on `MADV_FREE` (`!metaReadable`) pages, and `munmap` / `mremap` (as well as `MAP_FIXED`, `brk` shrink, and `madvise`) intersecting frozen (`Perm.rx` / `Perm.ro`) pages all fail closed with `.Exception`.

## Statically Present but Unreachable Syscalls in Static Rust + musl Binaries

Static linking against Rust `std` and musl `libc.a` retains object files containing `svc #0`
sites whose surrounding code paths are unreachable on modeled single-threaded executions.
Unmodeled syscall numbers are intentionally omitted from `Syscall.standard` (and modeled handlers
restrict their domain) so that any unexpected dynamic reachability fails closed with `.Exception`
(e.g. `.Exception "unmodeled syscall (svc)"`) rather than silently approximating kernel behavior:

- **`futex` (`98`) (outside `FUTEX_WAKE` / `FUTEX_WAKE_PRIVATE`)**: `execFutex` models
  `FUTEX_WAKE` (`1`) and `FUTEX_WAKE_PRIVATE` (`129`), returning `0` in single-threaded execution
  (invoked unconditionally on one-time initialization completion such as `std::sync::Once`).
  Blocking `FUTEX_WAIT` and all other `futex` operations remain unreachable without thread
  contention and fail closed with `.Exception "unmodeled futex op"`.
- **`tkill` (`130`) / `tgkill` (`131`) (outside `SIGABRT` on `tid = 1`)**: `tkill` is linked via
  musl `raise` / `abort` (which blocks application signals via `rt_sigprocmask`, sends `SIGABRT` via
  `tkill(1, 6)`, and unblocks via `rt_sigprocmask` to deliver `.Signaled 6#7`). `execTkill` and
  `execTgkill` model `sig = 0` probes and `sig = SIGABRT` (`SIG_DFL` / `SIG_IGN`, including queueing
  into `State.sigPending` while blocked) on `tid = 1`, and fail closed with `.Exception` on all
  other `(tid, sig)` pairs or custom `SIGABRT` handlers.
- **`rt_sigreturn` (`139`)**: omitted from single-threaded `Syscall.standard` (`evalSvcRel`), and
  handled natively in multi-threaded `Arm64.Process.MtSignal` (`MtSigReturnStep` /
  `KERNEL_RT_SIGRETURN_PC` vDSO trampoline) when `prog.threading = .multiThread`. Hardware faults
  in `ISA/Eval.lean` still fail closed with `.Exception` rather than delivering synchronous
  `SIGSEGV`/`SIGBUS` handlers.
- **`dup` (`23`)**: linked only in `sanitize_standard_fds` / descriptor fallback helpers when
  `openat("/dev/null")` returns an unexpected descriptor `< 0` or `> 2`, or in unused `libc`
  helpers. When standard descriptors `0, 1, 2` are already open at `execve` (`ppoll` returns `0`),
  the fallback branch is never taken.
- **`getrlimit` (`163`) / `prlimit64` (`261`)**: linked only in optional stack-guard /
  descriptor-limit query helpers that are not called on standard `lang_start` startup without
  backtrace or thread spawning.
- **`sysinfo` (`179`)**: linked only in unused musl memory-query helpers not invoked by the
  allocator or startup path.
- **`newfstatat` (`79`)**: linked via path-based metadata helpers (`fs::metadata` / `stat`).
  Descriptor-based `fs::read` opens the file with `openat` (`56`) and queries its size via `fstat`
  (`80`) on the open file descriptor.

## Known Intentional Over-Approximations in Modeled Syscalls

Modeled handlers mark intentional kernel abstractions with `[INTENTIONAL_OVERAPPROX]` in their
docstrings so auditors can distinguish modeled guarantees from non-deterministic or metadata-erased
kernel checks:

- **Flat byte-permission `Memory` without VMA boundaries (`mremap`, `munmap`, `mprotect`, `madvise`)**:
  `State.mem` tracks per-byte `(Perm, anon)` cells rather than Linux `vm_area_struct` trees or
  `anon_vma` chains. `execMremapRel` (`Mm/Mremap.lean`) soundly over-approximates both VMA-split
  refusals (`-ENOMEM`) and unmerged adjacent anonymous VMAs (`old_len > vma->vm_end - addr ->
  -EFAULT` in `check_prep_vma`, `mm/mremap.c:1849`) relationally as non-deterministic transitions.
- **Relational VMA placement, split refusals, directory order, network/poll I/O, entropy, clock, and host CPU masks**:
  `execMmapRel` and `execMremapRel` non-deterministically select any page-aligned unmapped range
  satisfying `ValidMmapAddr` (rather than pinning Linux's exact VMA-tree search order),
  `execGetdents64Rel` (`Fs/Readdir.lean`) quantifies over arbitrary permutations of directory
  entries (`List.Perm` against `dirEntriesSpec`) and `d_off` cookies, `execPpollRel`
  (`Fs/Select.lean`) models `nfds = 0` positive finite-timeout sleeps (`0` or `-EINTR`) and
  relational polling over pollable sockets (`ValidPollRevents`), socket handlers in
  `Net/Socket.lean` (`execConnectRel`, `execSendtoRel`, `execRecvfromRel`, `execGetsockoptRel`,
  `execShutdownRel`) over-approximate peer responses and `IsSocketErrno` errors, `execGetrandomRel`
  and read-only `/dev/urandom` reads (`execReadRel` / `execPread64Rel` on `FdKind.devUrandom`)
  select arbitrary byte sequences of length `min count MAX_RW_COUNT`, `execClockGettimeRel` selects arbitrary
  normalized `Timespec` values, and `execSchedGetaffinityRel` (`Kernel/Sys.lean`) existentially
  quantifies over `SchedAffinityResult` (host `nr_cpu_ids` `1..8192`, active CPU bitmasks,
  `zalloc_cpumask_var` `-ENOMEM`, and LSM `-EPERM`).
  `execMunmap` does not fail on interior VMA splits, and non-`MAP_FIXED` `execMmapRel` assumes
  `RLIMIT_AS` and `vm.max_map_count` are not reached.
