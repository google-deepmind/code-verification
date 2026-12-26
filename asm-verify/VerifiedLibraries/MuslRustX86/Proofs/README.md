# `MuslRustX86` Proof Architecture (`Proofs/`)

Placement-generic x86-64 machine-code proofs for the static musl runtime archive linked by Rust executables (`VerifiedLibraries.MuslRustX86`).

## Module Highlights
- `Spec.lean`, `CrtContract.lean`, `FullIface.lean`: canonical SysV `FnSpec` contracts and `MuslRustX86FullIface`.
- `TlsInit*.lean`, `TlsCopyWithTls.lean`, `CrtStart.lean`: `_start` / `__libc_start_main` / static `PT_TLS` initialization (`crt_elfRunsTo_of_carve_static_with_tls_vm`), exporting the discarded `__libc.threaded = 0` byte.
- `InitFiniArray.lean`: `__libc_start_init`, `__libc_exit_fini`, and `crtbegin` `do_init` / `do_fini` array drivers.
- `ReadWrite.lean`, `SysconfStdio.lean`, `Signals.lean`, `Sigaction.lean`, `VmOps.lean`, `VmMmap.lean`, `MemOps.lean`: clamped `read`/`write`, `poll`, unbuffered `__stdio_exit`, `sigaltstack` (`sigaltstack_set_null_disjoint`), `sigaction`, `mmap`/`mprotect`/`munmap`/`mremap`, and `memcpy`/`memmove`/`memset`.
- `RustIoGlue.lean`, `RustCrtGlue.lean`: reusable separation-logic and `FnSpecAt` adapters over `ExecveStackLayout`, `read`/`write`, `memcpy`, `sigaltstack`, `sigaction`, `poll`, `signal`, `sysconf`, `getauxval`, and `__errno_location`.
