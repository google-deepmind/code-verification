# `Arm64/Trusted/ISA/` — A64 instruction set model (TCB)

This directory is the trusted model of the AArch64 (A64) user-mode ISA. Every
verified theorem in the repository is ultimately a statement about
[`Step`/`Steps`](Semantics.lean). Those are defined by fetching 4 bytes from
memory, decoding them with [`Arm64.decode`](Decode.lean), and executing the
resulting `Instr` with [`execInst`](Eval.lean). A bug in any of these files can
make a proof meaningless, so the files are kept theorem-free (enforced by
`check-trust-guards`). They are cross-checked against Unicorn, Sail and the
ARM ASL specification by the untrusted harnesses in
[`Arm64/Testing/`](../../Testing/README.md).

## Which file to read for X

| Need | File |
|---|---|
| Instruction AST (`Instr`, `Reg`, `AddrMode`, `MemWidth`, `AtomicOp`, `SimdMemSize`, `instrMayWriteMem`, …) | [`Syntax.lean`](Syntax.lean) |
| 32-bit word → `Option Instr` (`Arm64.decode`), grouped by encoding class | [`Decode.lean`](Decode.lean) |
| Byte-addressed architectural memory, 3-bit `Perm`, `VmMeta`, `canRead`/`canWrite`/`canExec`, `readSized`/`writeSized` | [`Memory.lean`](Memory.lean) |
| Fixed-before-execution hardware CPU profile (`SveVl`, `CpuProfile`, `CpuProfile.Valid`, `AT_HWCAP`/`AT_HWCAP2` bitmaps, `FPCR` `ImpDefBool` trap-enable mask, and target hardware presets) | [`CpuProfile.lean`](CpuProfile.lean) |
| Architectural registers, `NZCV`, `V0..V31`, `TPIDR_EL0`, `FPSR`, `FPCR`, `DIT`, `tbi0` (`TCR_EL1.TBI0`), `exclFails`, `exclMon`, `cpu : CpuProfile`, `ExecStatus`, `CpuState OsExt VmExt` (Linux `State`/`FsState`/signals live in [`../Linux/State.lean`](../Linux/State.lean)) | [`State.lean`](State.lean) |
| IEEE-754 binary32/binary64 arithmetic and cumulative `FPSR` exception flags | [`Float.lean`](Float.lean) |
| AdvSIMD IEEE-754 helpers (`binary16`, `FPMulX`, fused reciprocal steps, estimates, round-to-odd) | [`SimdFp.lean`](SimdFp.lean) |
| `ExecResult` (`det`/`nondet`), `execInst`, `execInstPure`, `isPureNopHint`, atomics/CRC/SIMD helpers (Linux `SVC #0` handlers and `Syscall.dispatch` / `Syscall.standard` live in [`../Syscalls/`](../Syscalls/README.md)) | [`Eval.lean`](Eval.lean) |
| `CpuProgram` (defaulting `svc` to an unhandled-SVC trap), fetch, `Step`, `Steps`, `StepsUntil` (Linux `Program` lives in [`../Linux/Program.lean`](../Linux/Program.lean)) | [`Semantics.lean`](Semantics.lean) |

## Execution model in one paragraph

The model is a **single hardware thread at EL0 running Linux user code**.
State is the 31 GPRs plus `SP`/`PC`, `NZCV`, 32 128-bit vector registers,
`TPIDR_EL0`, `FPSR`, `FPCR`, `tbi0` (`TCR_EL1.TBI0` top-byte-ignore mode,
enabled by `ElfImage.loadState` to match Linux EL0), the program break, per-signal dispositions (`sigActions`),
blocked/pending signal masks (`sigMask`, `sigPending`),
alternate signal stack configuration (`sigAltStack`), and a byte-addressed
memory with per-byte `Perm` (read/write/exec). Each `Step` evaluates one instruction via the mostly-functional evaluator
[`execInst`](Eval.lean) (`ExecResult.det s'` for >99% of instructions, and
`ExecResult.nondet P` for architecturally nondeterministic runtime corners such as
non-monotonic SVE `WRFFR`, while fixed-before-execution hardware properties such as
cache/ZVA granules, `FPCR` `ImpDefBool` trap-enable support, SVE vector length, and
optional ISA extensions live on `CpuState.cpu : CpuProfile`). Faults are not traps: they set `status := .Exception msg`
and stop execution. Faults include permission faults, SP misalignment when
`Rn = SP`, required-alignment faults, unmodeled system registers and syscalls,
`BRK`, and `UDF`. Since no proof can make progress past an `Exception`, the
conservative choice for anything not modeled is to fault rather than guess.
Instruction words that decode to `none` (unallocated, reserved, or
CONSTRAINED UNPREDICTABLE register overlaps) likewise cannot step.

## Supported instruction families

**Integer data processing**
- `ADD`/`SUB`/`ADDS`/`SUBS` with immediate, shifted-register and extended-register forms.
- `ADC`/`SBC` (and their flag-setting forms).
- Logical operations with immediate (`decodeBitMasks`) or shifted register:
  `AND`/`ORR`/`EOR`/`ANDS`/`BIC`/`ORN`/`EON`/`BICS`.
- Moves `MOVZ`/`MOVN`/`MOVK`, and `ADR`/`ADRP`.
- Bitfield `BFM`/`SBFM`/`UBFM` (covering all their aliases) and `EXTR`.
- Variable shifts `LSLV`/`LSRV`/`ASRV`/`RORV`.
- `CLZ`/`CLS`/`RBIT`/`REV*`.
- Multiply/divide: `MADD`/`MSUB`, `SMADDL`/`UMADDL`, `SMSUBL`/`UMSUBL`, `SMULH`/`UMULH`, `SDIV`/`UDIV`.
- Conditional `CSEL`/`CSINC`/`CSINV`/`CSNEG` and `CCMP`/`CCMN`.
- **CRC32**: `CRC32{B,H,W,X}` and `CRC32C{B,H,W,X}`, computed as bit-reflected
  polynomial division over GF(2) with polynomials `0x04C11DB7` and
  `0x1EDC6F41` (`evalCrc32`).

**Branches**: `B`, `BL`, `BR`, `BLR`, `RET`, `B.cond`, `CBZ`/`CBNZ`, `TBZ`/`TBNZ`.

**GPR loads and stores**
- `LDR`/`STR` at every width and sign-extension variant.
- Addressing modes: unsigned scaled offset, unscaled (`LDUR`), pre-/post-index,
  register offset with extend/shift, and PC-relative literal.
- Pairs: `LDP`/`STP`/`LDPSW` in signed-offset, pre- and post-index forms.
- **`LDNP`/`STNP`**: non-temporal pairs, treated sequentially as signed-offset
  `LDP`/`STP`. `LDNP` with `Rt = Rt2` decodes to `none`.

**SIMD&FP loads and stores**
- `LDR`/`STR`/`LDP`/`STP` for `B/H/S/D/Q`.
- **`LDR St/Dt/Qt, label`**: PC-relative literal.
- **`LDNP`/`STNP`** for `S/D/Q`.
- **`LD1`–`LD4` / `ST1`–`ST4` (single structure, 1–4 registers, no offset / post-index immediate / post-index register)**.
- **`LD1`–`LD4` / `ST1`–`ST4` (multiple structures, 1–4 registers, no offset /
  post-index immediate / post-index register)**.
- **`LD1R`–`LD4R`** (1–4 registers, no offset / post-index immediate / post-index register).

**SIMD and floating point**
- `FMOV` between general-purpose and vector registers, and FP data processing
  with 1, 2 or 3 sources.
- `FCMP`, `FCCMP`, `FCSEL`, `FMOV #imm`, and fixed/integer conversions. Every
  scalar FP instruction and saturating integer SIMD operation updates the
  cumulative flags in `State.fpsr` (`IOC`, `DZC`, `OFC`, `UFC`, `IXC`, `QC`).
  Scalar FP operations honor `State.fpcr` `RMode` (`bits [23:22]`: `RNE`/`RTP`/`RTN`/`RTZ`)
  and fail closed when unmodeled `FPCR` control bits (`AHP`/`DN`/`FZ`/`FZ16`/traps) are set.
- Vector ops:
  - Immediate shifts & modified immediates (`simdImmShift`): `MOVI` (`LSL` & `MSL`), `MVNI` (`LSL` & `MSL`), `ORR`/`BIC #imm`, vector `FMOV #imm8`, `SHL`, `SLI`, `SRI`, `USHR`/`SSHR`, `USRA`/`SSRA`, `URSHR`/`SRSHR`, `URSRA`/`SRSRA`, `SQSHL`/`UQSHL`/`SQSHLU` (immediate), narrowing shifts `SHRN`/`RSHRN`/`SQSHRN`/`UQSHRN`/`SQSHRUN`/`SQRSHRN`/`UQRSHRN`/`SQRSHRUN` (`+2`), and widening shifts `USHLL`/`SSHLL` (`+2`, `UXTL`/`SXTL`).
  - Lane insert/duplicate/extract (`simdInsDup`): `INS`, `DUP`, `UMOV`, `SMOV`.
  - Three-same integer (`simdThreeSame`): `AND`/`BIC`/`ORR`/`ORN`/`EOR`/`BSL`/`BIT`/`BIF`, `ADD`/`SUB`/`ADDP`, `CMGT`/`CMHI`/`CMGE`/`CMHS`/`CMEQ`/`CMTST`, `SHADD`/`UHADD`/`SRHADD`/`URHADD`/`SHSUB`/`UHSUB`, `SQADD`/`UQADD`/`SQSUB`/`UQSUB`, `SSHL`/`USHL`/`SRSHL`/`URSHL`/`SQSHL`/`UQSHL`/`SQRSHL`/`UQRSHL`, `SMAX`/`UMAX`/`SMIN`/`UMIN`/`SMAXP`/`UMAXP`/`SMINP`/`UMINP`, `SABD`/`UABD`/`SABA`/`UABA`, `MUL`/`MLA`/`MLS`/`PMUL`, `SQDMULH`/`SQRDMULH`.
  - Two-register miscellaneous (`simdTwoRegMisc`): `REV64`/`REV32`/`REV16`, `SADDLP`/`UADDLP`/`SADALP`/`UADALP`, `SUQADD`/`USQADD`, `CLS`/`CLZ`/`CNT`/`NOT`/`RBIT`, `SQABS`/`SQNEG`/`ABS`/`NEG`, zero-comparisons `CMGT`/`CMGE`/`CMEQ`/`CMLE`/`CMLT #0`, `XTN`/`SQXTUN`/`SQXTN`/`UQXTN` (`+2`), `SHLL`/`SHLL2`, `URECPE`/`URSQRTE`.
  - Across-lanes (`ADDV`, `UADDLV`, `SADDLV`, `UMAXV`, `UMINV`, `SMAXV`, `SMINV`), permutes (`ZIP`/`UZP`/`TRN1`/`TRN2`), `EXT`, `TBL`/`TBX` (1–4 table registers), and polynomial multiply long `PMULL`/`PMULL2` (`8H <- 8B/16B` and `1Q <- 1D/2D`).
  - Vector and scalar by indexed element (`simdElem` + `simdFmulElem2s`): `MUL`/`MLA`/`MLS`, `SMLAL`/`UMLAL`/`SMLSL`/`UMLSL`/`SMULL`/`UMULL` (`+2`), `SQDMULH`/`SQRDMULH`/`SQRDMLAH`/`SQRDMLSH`/`SQDMLAL`/`SQDMLSL`/`SQDMULL` (`+2`), `SDOT`/`UDOT` (`FEAT_DotProd`), and `FMLA`/`FMLS`/`FMUL`/`FMULX` across half (`FEAT_FP16`), single, and double precision.
  - Scalar AdvSIMD (`simdScalar` + dedicated scalar forms): shift by immediate (`SSHR`/`USHR`/`SSRA`/`USRA`/`SRSHR`/`URSHR`/`SRSRA`/`URSRA`/`SRI`/`SHL`/`SLI`/`SQSHL`/`UQSHL`/`SQSHLU`/`SQSHRN`/`SQRSHRN`/`UQSHRN`/`UQRSHRN`/`SQSHRUN`/`SQRSHRUN`, fixed-point `SCVTF`/`UCVTF`/`FCVTZS`/`FCVTZU`), three same (`SQADD`/`UQADD`/`SQSUB`/`UQSUB`/`CMGT`/`CMHI`/`CMGE`/`CMHS`/`SSHL`/`USHL`/`SQSHL`/`UQSHL`/`SRSHL`/`URSHL`/`SQRSHL`/`UQRSHL`/`ADD`/`SUB`/`CMTST`/`CMEQ`/`SQDMULH`/`SQRDMULH`, FP `FMULX`/`FCMEQ`/`FRECPS`/`FRSQRTS`/`FCMGE`/`FACGE`/`FABD`/`FCMGT`/`FACGT`), three different (`SQDMLAL`/`SQDMLSL`/`SQDMULL`), two-register misc (`SUQADD`/`USQADD`/`SQABS`/`SQNEG`/`CM* #0`/`ABS`/`NEG`/`SQXTN`/`UQXTN`/`SQXTUN`, FP `FCVTXN`/`FCVT{N,M,A,P,Z}{S,U}`/`SCVTF`/`UCVTF`/`FCM* #0.0`/`FRECPE`/`FRSQRTE`/`FRECPX`), pairwise (`ADDP Dd, Vn.2D`, `FADDP`/`FMAXNMP`/`FMINNMP`/`FMAXP`/`FMINP`), and scalar `DUP`.
- Cryptographic extensions: AES (`AESE`/`AESD`/`AESMC`/`AESIMC`), SHA-1 (`SHA1C`/`SHA1P`/`SHA1M`/`SHA1H`/`SHA1SU0`/`SHA1SU1`), SHA-256 (`SHA256H`/`SHA256H2`/`SHA256SU0`/`SHA256SU1`), SHA-512 (`SHA512H`/`SHA512H2`/`SHA512SU0`/`SHA512SU1`), and SHA-3 (`EOR3`/`BCAX`/`RAX1`/`XAR`).

Any SIMD sub-opcode inside a decoded group that is not implemented (such as vector floating-point) or is architecturally `UNDEFINED` evaluates to `.Exception` with a descriptive message naming the encoding class, fields, and mnemonic when known. It never produces a silently wrong value.

**System**
- `NOP`, and pure architectural **`HINT #imm`** encodings (`YIELD`, `WFE`, `WFI`,
  `SEV`, `SEVL`, `DGH`, `ESB`, `PSB`, `TSB`, `GCSB`, `CSDB`, `CLRBHB`, `BTI*`,
  `STSHH`, `SHUH`, `STCPH`); state-mutating pointer-authentication / feature-check
  hints (`XPACLRI`, `PAC*`, `AUT*`, `PACM`, `CHKFEAT`) and unallocated encodings
  fail closed.
- Barriers `DMB`/`DSB`/`ISB`, and `CLREX` (clears `exclMon`).
- `MRS`/`MSR` for `TPIDR_EL0`, **`NZCV`**, **`DIT`** (register and immediate `MSR DIT, #imm4`), **`FPSR`**, **`FPCR`** (`[26:22, 19]` deterministic, `[15, 12:8]` nondeterministic `ImpDefBool`, `[2:0], 13` fail-closed), **`DCZID_EL0`** (read-only, parameterized by `zvaGranule`), and **`CTR_EL0`** (read-only, parameterized by `cacheLine`).
- **`DC ZVA`**, **`DC CVAU`**, **`IC IVAU`**, **`PRFM`** (immediate, unscaled, register and literal forms),
  **`UDF`**, `SVC #0`, `BRK #imm16` (`HLT` is not decoded).

## Sequential (single-threaded) semantics of atomics, ordering and hints

The model has exactly one observer of memory: no other cores, no DMA, no
signal handlers. Under that assumption every memory-ordering annotation is
unobservable, and every atomic read-modify-write is just a read followed by a
write. Each instruction below executes **deterministically and atomically in
one `Step`**.

| Family | Instructions | Sequential meaning |
|---|---|---|
| Load-acquire / store-release | `LDAR*`, `STLR*`, `LDAPR{,B,H}`, `LDAPUR*`, `LDAPURS*`, `STLUR*` | A plain load (zero- or, for `LDAPURS*`, sign-extending) or store. The access must be naturally aligned, otherwise alignment fault. The model is stricter than the architecture here: with `FEAT_LSE2`, or with `SCTLR.nAA = 1`, unaligned accesses that stay within a 16-byte granule are allowed. Acquire/release/RCpc ordering is not modeled. |
| Load exclusive | `LDXR`, `LDAXR` (`W8`–`W64`), `LDXP`, `LDAXP` (`W32`, `W64`) | A naturally aligned load that sets the local exclusive reservation monitor `exclMon := some ⟨ea, size⟩` (with untagged `ea`). A pair must be aligned to its total size: 8 bytes for a `W32` pair, 16 bytes for a `W64` pair. |
| Store exclusive | `STXR`, `STLXR` (`W8`–`W64`), `STXP`, `STLXP` (`W32`, `W64`) | Checks SP alignment, natural alignment, write permission (`s.mem.canWrite`), and `s.exclMon`. If `exclMon = none` (never acquired, or cleared by `CLREX`, `SVC #0`, or a same-thread store), always fails (`Ws := 1`, memory and `exclFails` unchanged). If `exclMon = some mon` with mismatched `(addr, size)`, fails closed (`CONSTRAINED UNPREDICTABLE`). On a matching `(ea, size)`, consumes `s.exclFails` (`headD false`), failing (`Ws := 1`) on `true` or committing (`Ws := 0`) on `false`, and clears `exclMon := none`. Overlaps (`Ws = Rt`/`Rt2`, or `Ws = Rn` with `Rn ≠ SP`) decode to `none`. |
| Compare-and-swap | `CAS{,A,L,AL}{B,H,}` and `CASP{,A,L,AL}` | `old := mem[Xn]`. If `old = Rs` (truncated to the access width), then `mem[Xn] := Rt`. Finally `Rs := old`, zero-extended. Clears `exclMon := none`. **Read and write permission are required even when the compare fails.** This is architectural: the ASL `CreateAccDescAtomicOp` sets `write = TRUE`, and `MemAtomic` translates the address before comparing. The access must be naturally aligned (stricter than `FEAT_LSE2`). `CASP` with odd `Rs`/`Rt` is UNDEFINED and decodes to `none`. |
| Atomic RMW | `SWP*`, `LD{ADD,CLR,EOR,SET,SMAX,SMIN,UMAX,UMIN}{,A,L,AL}{B,H,}`, and the `ST<op>` aliases (`Rt = XZR`) | `old := mem[Xn]`, then `mem[Xn] := op(old, Rs)`, then `Rt := old` (discarded when `Rt = XZR`). Clears `exclMon := none`. `SMAX`/`SMIN` compare signed at the access width. The access must be naturally aligned (stricter than `FEAT_LSE2`). |
| Barriers | `DMB`, `DSB`, `ISB`, `CLREX` | `CLREX` clears `exclMon := none`; `DSB ISH/OSH/SY` and `ISB` advance I-cache coherency (`dsbIcache`/`isbIcache`); `DMB` advances `PC += 4`. |
| Hints | `NOP`, pure architectural `HINT #imm` (`YIELD`, `WFE`, `WFI`, `SEV`, `SEVL`, `DGH`, `ESB`, `PSB`, `TSB`, `GCSB`, `CSDB`, `CLRBHB`, `BTI*`, `STSHH`, `SHUH`, `STCPH`) | Pure architectural hints advance `PC += 4`. State-mutating hints (`XPACLRI`, `PAC*`, `AUT*`, `PACM`, `CHKFEAT`) and unallocated hint encodings fail closed (`.Exception "unsupported HINT"`). |
| Prefetch | `PRFM` (all forms) | No-op: `PC += 4`. Per the ASL, no permission, alignment or SP check is done, because prefetches never fault. |
| Cache ops | `DC ZVA`, `DC CVAU`, `IC IVAU` | `DC ZVA, Xt` zeroes the `s.zvaGranule.bytes`-byte block (`64` or `128` bytes, matching `DCZID_EL0.BS`, `DZP = 0`) containing `Xt`, clearing `exclMon`. `DC CVAU` and `IC IVAU` advance per-byte `icache` coherency across the `s.cacheLine.bytes`-byte line (`64` or `128` bytes, matching `CTR_EL0`). |
| System registers | `MRS`/`MSR TPIDR_EL0`; `MRS`/`MSR NZCV`; `MRS`/`MSR DIT` (and `MSR DIT, #imm4`); `MRS`/`MSR FPSR`; `MRS`/`MSR FPCR`; `MRS DCZID_EL0`; `MRS CTR_EL0` | `TPIDR_EL0` is a plain 64-bit register used for TLS. `NZCV` reads/writes bits `[31:28]`. `DIT` (`PSTATE.DIT`, gated on `cpu.dit` / `FEAT_DIT`) reads/writes `State.dit` at bit `24` (other bits `RES0`) via `MRS`/`MSR` (`0x5a15`) and `CRm[0]` via `MSR DIT, #imm4` (`0xd5034x5f`). `FPSR` reads/writes the cumulative floating-point exception and SIMD saturation flags masked to `fpsrMask = 0x0800009f`. `FPCR` fails closed on unmodeled `FEAT_AFP`/`FEAT_EBF16` bits (`[2:0], 13`), deterministically latches baseline `[26:22]` (`AHP`/`DN`/`FZ`/`RMode`, `0x07c00000`), latches `FZ16` (bit `19`, `0x00080000`) iff `s.cpu.fp16` (`FEAT_FP16`, RAZ/WI otherwise), and latches silicon-implemented `ImpDefBool` trap-enable bits (`[15, 12:8]`) according to `s.cpu.fpcrTrapEnableMask` (combined as `s.cpu.fpcrWriteMask`). Scalar FP honors `FPCR.RMode` and fails closed if any other `FPCR` bit is set; AdvSIMD and SVE FP control-sensitive ops fail closed when `FPCR ≠ 0`. `DCZID_EL0` reads `dczidVal s.cpu.zvaGranule` (`4` or `5`) and `CTR_EL0` reads `ctrEl0ValOf s.cpu.cacheLine` (`0x8444c004` or `0x8555c005`). |
| Traps | `BRK #imm16`; `UDF #imm16` (all 65,536 immediates including `UDF #0 = 0x00000000`); `SVC #imm ≠ 0` | `.Exception` (`"brk"` / `"udf"` / `"unmodeled syscall (svc)"`), matching AArch64 EL0 trap semantics (`SIGTRAP` / `SIGILL` on Linux). |
| Linux syscalls | `SVC #0` with `X8` dispatched over 57 modeled Linux AArch64 syscalls (`Syscall.standard`): **stdio & file I/O** (`read`, `write`, `readv`, `writev`, `pread64`, `pwrite64`, `lseek`, `fallocate`, `ftruncate`, `fsync`, `fcntl`, `ioctl`, `fstat`, `statx`, `readlinkat`, `fchmod`, `fchmodat`, `utimensat`, `fchdir`, `umask`, relational `getdents64` quantifying over directory-entry permutations and `d_off` cookies, `mkdirat`, `unlinkat`, `symlinkat`, `renameat`, `renameat2`, `close`, and unified `openat`/`openat2` via `resolveAtPath` honoring `AT_FDCWD`/dirfds, `fs.cwd`, `fs.umask`, `O_PATH`, `O_NOFOLLOW`, `openat2` `RESOLVE_*` flags, and owner-DAC permission checks via `checkOwnerPerm` without rejecting `mode = 0o000`), **polling** (relational `ppoll` supporting deterministic zero-timeout standard-descriptor probes, `nfds = 0` positive finite-timeout sleeps returning `0` or `-EINTR`, and relational polling over pollable sockets), **virtual memory** (`brk`, `munmap`, `mremap`, anonymous private `mmap`, `mprotect`, `madvise`), **signals & process control** (`exit`, `exit_group`, `tkill`, `tgkill`, `sigaltstack`, `rt_sigaction`, `rt_sigprocmask`, `set_tid_address`, `futex` wake, `sched_getaffinity`, `getpid`, `gettid`, `clock_gettime`, `getrandom`), and **sockets** (`socket`, `connect`, `sendto`, `recvfrom`, `setsockopt`, `getsockopt`, `shutdown` in `Syscalls/Net/Socket.lean`). | Inode-backed VFS tree `State.fs` (`FsTree` + `FsInode` + `InodeId`, per-process `umask`/`cwd`, out-of-band `FsState.stdin` for `.stdio` descriptors `0..2`), trace output for `stdout`/`stderr` and `TraceEvent.fileChanged`, Linux `7.3` negative-errno returns, and fail-closed `.Exception` traps on unmodeled syscalls, options, flags, or descriptor operations. See [`../Syscalls/README.md`](../Syscalls/README.md) for the full 57-syscall table, per-family bundles, and `[INTENTIONAL_OVERAPPROX]` / `[INTENTIONAL_SCOPE]` details. |

**What this buys and what it does not.** A theorem proved against this
model holds for single-threaded executions of the code, or more generally
for executions in which no other agent touches the memory the proof is
about. It does **not** establish data-race freedom, lock correctness under
contention, or anything about weak-memory reordering.

## ASL Coverage Table (Implemented / Fail-Closed / Not Decoded)

The table below summarizes all 50 instruction groups in [`Decode.lean`](Decode.lean) and [`Eval.lean`](Eval.lean) against the official ARM A-Profile A64 Machine-Readable XML & ASL 1.0 specification (`ISA_A64_xml_A_profile-2026-06`).

| Group | Family / Mnemonics | Representative XML IDs | Status (`Implemented` / `Fail-Closed` / `Not Decoded`) |
| :--- | :--- | :--- | :--- |
| **1, 1b, 1c, 1d** | `NOP`, `HINT #imm7`, `SVC #imm16`, `BRK #imm16`, `UDF #imm16`, `DC ZVA` | `NOP_HI_hints`, `SVC_EX_exception`, `BRK_EX_exception`, `UDF_only_perm_undef`, `DC_SYS_cr_systeminstrs` | **Implemented** (`NOP`/`HINT` advance `PC`; `DC ZVA` zeroes 64B cacheline; `SVC #0` runs `execSyscall`); **Fail-Closed** (`BRK #imm16`, `UDF #imm16` including `UDF #0 = 0x00000000`, and `SVC #imm16 ≠ 0` set `.Exception`) |
| **2–6** | PC-rel `ADR`/`ADRP`, `ADD`/`ADDS`/`SUB`/`SUBS` (imm), Logical (imm), `MOVN`/`MOVZ`/`MOVK`, Bitfield `SBFM`/`BFM`/`UBFM`, `EXTR` | `ADR_only_pcreladdr`, `ADD_32_addsub_imm`, `AND_32_log_imm`, `MOVZ_32_movewide`, `SBFM_32M_bitfield`, `EXTR_32_extract` | **Implemented**; reserved bitmask triples (`DecodeBitMasks`), `sh = 1` in `MOV*`, and 32-bit `N = 1` / `imms<5> = 1` / `immr<5> = 1` are **Not Decoded** (`none`) |
| **7–11** | Branches `B`/`BL`, `CBZ`/`CBNZ`, `TBZ`/`TBNZ`, `B.cond`, `BR`/`BLR`/`RET` | `B_only_branch_imm`, `BL_only_branch_imm`, `CBZ_32_compbranch`, `TBZ_only_testbranch`, `B_only_condbranch`, `BR_64_branch_reg` | **Implemented**; `B.cond` with `o1 = 1` or `o0 = 1`, and `BR`/`BLR`/`RET` with non-zero `op2`/`op3`/`op4` (including non-hint `PAC`/`RETAA`/`RETAB`) are **Not Decoded** (`none`) |
| **12–17** | Shifted/Extended `AND`/`BIC`/`ORR`/`ORN`/`EOR`/`EON`/`ANDS`/`BICS`, `ADD`/`ADDS`/`SUB`/`SUBS`, `ADC`/`ADCS`/`SBC`/`SBCS`, `CCMN`/`CCMP`, `CSEL`/`CSINC`/`CSINV`/`CSNEG` | `AND_32_log_shift`, `ADD_32_addsub_shift`, `ADD_32_addsub_ext`, `ADC_32_addsub_carry`, `CCMP_32_condcmp_reg`, `CSEL_32_condsel` | **Implemented**; 32-bit `imm6 ≥ 32`, `ADD`/`SUB` shifted `ROR` (`shift = 11`), `ADD`/`SUB` extended `imm3 > 4`, and reserved `o2`/`o3` bits are **Not Decoded** (`none`) |
| **18–21** | 1-Source (`RBIT`, `REV16`, `REV32`, `REV`, `CLZ`, `CLS`), `CRC32{B,H,W,X}`/`CRC32C*`, 2-Source (`UDIV`, `SDIV`, `LSLV`, `LSRV`, `ASRV`, `RORV`), 3-Source (`MADD`, `MSUB`, `SMADDL`, `SMSUBL`, `SMULH`, `UMADDL`, `UMSUBL`, `UMULH`) | `RBIT_32_dp_1src`, `CRC32B_32C_dp_2src`, `UDIV_32_dp_2src`, `MADD_32A_dp_3src`, `SMADDL_64WA_dp_3src`, `SMULH_64_dp_3src` | **Implemented**; 32-bit `REV64`, 64-bit `CRC32B`/`H`/`W`, and unallocated `opcode` values are **Not Decoded** (`none`) |
| **21b, 22, 23–25** | GPR Pairs (`LDNP`/`STNP`, `LDP`/`STP`/`LDPSW`), `LDR*`/`STR*` (unsigned imm, unscaled `LDUR`/`STUR`, pre/post-index, register offset), Literal `LDR`/`LDRSW`/`PRFM` | `LDNP_32_ldstnapair_offs`, `LDP_32_ldstpair_post`, `LDR_32_ldst_pos`, `LDUR_32_ldst_unscaled`, `LDR_32_ldst_immpost`, `LDR_32_ldst_regoff`, `LDR_32_ldst_pcrel` | **Implemented**; `CONSTRAINED UNPREDICTABLE` load-pair overlap (`Rt == Rt2`) and writeback base overlap (`Rn == Rt`/`Rt2` with `Rn ≠ 31`), `option<1> = 0`, and unallocated `size:opc` combinations are **Not Decoded** (`none`) |
| **22b–22f, 26–26f** | Prefetch (`PRFM` imm/reg/lit, `PRFUM`), Exclusives (`LDXR*`/`LDAXR*`, `STXR*`/`STLXR*`, `LDXP*`/`LDAXP*`, `STXP*`/`STLXP*`), Ordered (`LDAR*`/`STLR*`, `LDAPR*`, `LDAPUR*`/`STLUR*`), LSE Atomics (`CAS*`, `CASP*`, `LD<OP>*`, `SWP*`, `ST<OP>*`) | `PRFM_P_ldst_pos`, `LDXR_LR32_ldstexcl`, `STXR_SR32_ldstexcl`, `LDXP_LP32_ldstexcl`, `CAS_C32_comswap`, `CASP_CP32_comswappr`, `LDADD_32_memop`, `LDAPUR_32_ldapstl_unscaled` | **Implemented** (deterministic single-thread atomic semantics); `CONSTRAINED UNPREDICTABLE` overlaps (`Rs == Rt`/`Rt2`, `Rs == Rn && Rn ≠ 31`, `LDXP Rt == Rt2`, odd `CASP` registers) are **Not Decoded** (`none`) |
| **27–28** | System Registers (`MRS`/`MSR` `TPIDR_EL0`, `NZCV`, `DIT`, `FPSR`, `FPCR`, `DCZID_EL0`, `CTR_EL0`; `MSR DIT, #imm4`) & Barriers (`CLREX`, `DSB`, `DMB`, `ISB`) | `MRS_RS_systemmove`, `MSR_SR_systemmove`, `MSR_SI_pstate`, `CLREX_BN_barriers`, `DSB_BO_barriers`, `DMB_BO_barriers`, `ISB_BI_barriers` | **Implemented** for `TPIDR_EL0`, `NZCV`, `DIT` (`State.dit` at bit 24 / `CRm[0]`, gated on `cpu.dit`), `FPSR` (masked to `0x0800009f`), `FPCR` (masked to `s.cpu.fpcrWriteMask`: baseline `0x07c00000` + `FZ16` bit 19 iff `cpu.fp16` + `fpcrTrapEnableMask`), `DCZID_EL0`/`CTR_EL0` (read-only, parameterized by `cpu.zvaGranule`/`cpu.cacheLine`), and barriers; **Fail-Closed** (`.Exception`) for all other `MRS`/`MSR` system registers |
| **25b, 28b, 29–32** | SIMD&FP Loads/Stores (`LDR` lit, `LDNP`/`STNP`, `LDP`/`STP`, `LDR`/`STR`/`LDUR`/`STUR` `B`/`H`/`S`/`D`/`Q`, multi-structure `LD1`–`LD4`/`ST1`–`ST4`, `LD1R`–`LD4R`, single-lane `LD1`–`LD4`/`ST1`–`ST4`) | `LDR_S_ldst_pcrel`, `LDNP_S_ldstnapair_offs`, `LDP_S_ldstpair_post`, `LDR_B_ldst_pos`, `LD1_asisdlse_R1_1v`, `LD1R_asisdlso_R1`, `LD2R_asisdlso_R2`, `LD3R_asisdlso_R3`, `LD4R_asisdlso_R4`, `ST1_asisdlso_B1_1b` | **Implemented**; `CONSTRAINED UNPREDICTABLE` load-pair overlap (`Vt == Vt2`) and `LD2`–`LD4`/`ST2`–`ST4` `1D` (`size = 11, Q = 0`) are **Not Decoded** (`none`) |
| **33, 41b–41h** | Crypto & Hash (`AESE`, `AESD`, `AESMC`, `AESIMC`, `PMULL`/`PMULL2`, `SHA1C`/`P`/`M`/`H`/`SU0`/`SU1`, `SHA256H`/`H2`/`SU0`/`SU1`, `SHA512H`/`H2`/`SU0`/`SU1`, `EOR3`, `BCAX`, `RAX1`, `XAR`) | `AESE_B_cryptoaes`, `PMULL_asimddiff_L`, `SHA1C_QSV_cryptosha3`, `SHA256H_QQV_cryptosha3`, `SHA512H_QQV_cryptosha512_3`, `EOR3_VVV16_crypto4`, `XAR_VVV2_crypto3_imm6` | **Implemented**; SM3/SM4 cryptographic encodings are **Not Decoded** (`none`) |
| **34, 42–49** | Scalar IEEE-754 Binary32/Binary64 FP (`FMOV` GPR↔vec/imm, `FABS`, `FNEG`, `FSQRT`, `FCVT`, `FRINTN`/`P`/`M`/`Z`/`A`/`X`/`I`, `FMUL`, `FDIV`, `FADD`, `FSUB`, `FMAX`, `FMIN`, `FMAXNM`, `FMINNM`, `FNMUL`, `FCMP`/`FCMPE`, `FCCMP`/`FCCMPE`, `FCSEL`, `FMADD`/`FMSUB`/`FNMADD`/`FNMSUB`, fixed/int `SCVTF`/`UCVTF`/`FCVT*S`/`FCVT*U`) | `FMOV_32S_float2int`, `FADD_S_floatdp2`, `FMADD_S_floatdp3`, `FCMP_S_floatcmp`, `FCCMP_S_floatccmp`, `FCSEL_S_floatsel`, `FCVTZS_32S_float2int`, `SCVTF_S32_float2fix` | **Implemented** for `binary32` (`ftype = 00`) and `binary64` (`ftype = 01`) plus `FMOV Xd, Vn.D[1]` / `Vd.D[1], Xn`, including cumulative `FPSR` exception flags (`IOC`, `DZC`, `OFC`, `UFC`, `IXC`); **Fail-Closed** (`.Exception`) for `FP16` (`ftype = 11`), reserved `ftype = 10`, same-size `FCVT`, `FJCVTZS`, and reserved sub-opcodes |
| **35–41** | AdvSIMD Vector Integer, By-Element, Scalar, Shifts, Modified Imm, Permutes & Reductions (`simdImmShift`, `simdInsDup`, `simdThreeSame`, `simdTwoRegMisc`, `simdAcrossLanes`, `simdPermute`, `simdExt`, `simdTbl`, `simdAddpScalar`, `simdDupScalar`, `simdShlScalar`, `simdFabdScalar`, `simdIntToFpScalar`, `simdFpToIntScalar`, `simdFmulElem2s`, `simdFaddpScalar`, `simdElem`, `simdScalar`, `simdThreeDiff`) | `MOVI_asimdimm_N_b`, `SHL_asimdshf_R`, `SHL_asisdshf_R`, `FABD_asisdsame_only`, `SCVTF_asisdmisc_R`, `FCVTZS_asisdmisc_R`, `FMUL_asimdelem_R_SD`, `SDOT_advsimd_elt`, `SQRDMLAH_advsimd_elt`, `FADDP_asisdpair_only_SD`, `FRECPE_advsimd`, `FCVTXN_advsimd`, `ADD_asimdsame_only`, `REV64_asimdmisc_R`, `ADDV_asimdall_only`, `ZIP1_asimdperm_only`, `EXT_asimdext_only`, `TBL_asimdtbl_L1_1` | **Implemented** across all integer lane widths (`8B`/`16B`/`4H`/`8H`/`2S`/`4S`/`1D`/`2D`), full vector/scalar by-element (`MUL`/`MLA`/`MLS`, widening `SMLAL`/`UMLAL`/`SMLSL`/`UMLSL`/`SMULL`/`UMULL`, saturating `SQDMULH`/`SQRDMULH`/`SQRDMLAH`/`SQRDMLSH`/`SQDMLAL`/`SQDMLSL`/`SQDMULL`, `SDOT`/`UDOT`, and half/single/double FP `FMLA`/`FMLS`/`FMUL`/`FMULX`), and AdvSIMD scalar shift-imm, three-same, three-different, two-register misc, pairwise FP, and `DUP`, including cumulative `FPSR` exception and `FPSR.QC` (`bit 27`) saturation updates; **Fail-Closed** (`.Exception`) on architecturally `UNDEFINED` `Q`/`size`/`imm` combinations and unmodeled vector FP (`FADD`, `FCMEQ`, etc.) |

### Codec Canonicalization & Fail-Closed Guard Conventions

To maintain the kernel-checked decoder/encoder round-trip theorem (`Arm64.encode_of_decode : decode bs = some p → encode p = some bs`), `Arm64.decode` enforces two canonicalization guards where the ARM encoding permits redundant bit encodings of the same architectural operation:
1. **Logical Immediate Bitmasks (`decodeBitMasksValid`)**: Requires canonical rotate `immr < esize` so that each 32-bit or 64-bit periodic bitmask has a unique `(N, immr, imms)` representation.
2. **8-Bit Register-Offset Addressing (`LDRB`/`STRB`/`LDRSB` and SIMD `LDR`/`STR B`)**: When `size = 00` (`scale = 0`), `S = 0` (omitted shift) and `S = 1` (explicit `#0` shift) both compute `shift = 0`. `Decode.lean` accepts canonical `S = 0` (which compilers and assemblers emit when no `#0` shift is written) and rejects `S = 1` (`none`, fail-closed) so `MemExtendAmount.E0` / `amount = 0` has a unique 32-bit encoding.
3. **Hint-Space Prefetch Overlap (`PRFM (register)` / `RPRFM`)**: In group 22d (`0xf8a00800`), `Rt = 11xxx` with `option = 011, S = 0` is `RPRFM` (`RPRFM_R_ldst_regoff`), which like `PRFM (register)` (`PRFM_P_ldst_regoff`) is an architectural prefetch hint (`PC += 4` with no memory or alignment side effects).

## Out of scope (intentionally)

- Arm weak memory model: multi-copy atomicity, relaxed/weak barrier ordering,
  and ordering of `LDAPR` vs `LDAR` (sequentially consistent multi-threaded
  interleaving and cross-thread exclusive-monitor invalidation are modeled in
  [`../Process/MtSemantics.lean`](../Process/MtSemantics.lean)).
- EL1–EL3 / privileged ISA: page tables, exception vectors, `ERET`, privileged
  system registers, and `DC`/`IC`/`TLBI` other than `DC ZVA`.
- SVE/SVE2/SME.
- SM3/SM4 cryptographic instructions, and actual pointer authentication
  signing/authentication (`PACIA`/`AUTIA` outside hint space, `RETAA`, …).
- BF16 arithmetic, scalar/vector half-precision arithmetic outside by-element
  `FMLA`/`FMLS`/`FMUL`/`FMULX`, general vector floating-point three-same /
  two-register misc instructions (outside by-element `FMLA`/`FMLS`/`FMUL`/`FMULX`),
  non-default `FPCR` control modes outside scalar `RMode` (flush-to-zero `FZ`/`FZ16`,
  default-NaN `DN`, alternate half-precision `AHP`, `FEAT_AFP`, and non-zero `FPCR`
  on AdvSIMD/SVE FP ops), and trapped floating-point exceptions
  (`FPCR.IOE`/`DZE`/`OFE`/`UFE`/`IXE`/`IDE`). `MRS`/`MSR FPCR` read and write
  `State.fpcr` masked to `s.cpu.fpcrWriteMask` (subset of `fpcrMask = 0x07c89f00`); FP instructions fail closed
  when an unmodeled `FPCR` control bit is set. FPSR cumulative flags
  (`IOC`, `DZC`, `OFC`, `UFC`, `IXC`, `IDC`, `QC`) are modeled exactly under
  untrapped `FPCR`.

Gaps that are *not* listed above are simply not implemented yet. Add them
following the pattern in [`Decode.lean`](Decode.lean) and [`Eval.lean`](Eval.lean):
- Append new `Instr` constructors and `execInst` arms at the end.
- Extend the untrusted encoder in [`Arm64/Testing/Harness/Encode.lean`](../../Testing/Harness/Encode.lean) and conformance checks in [`Arm64/Testing/Conformance/IsaConformance.lean`](../../Testing/Conformance/IsaConformance.lean).
- Add golden or differential tests in [`Arm64/Testing/`](../../Testing/README.md).
