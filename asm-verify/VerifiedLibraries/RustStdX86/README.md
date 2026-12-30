# Verified Rust `1.98.1` `x86_64-unknown-linux-musl` `std` Runtime (`VerifiedLibraries/RustStdX86`, Experimental)

> [!WARNING]
> **Experimental:** Linux x86-64 (`EM_X86_64`) support across [`X86/`](../../X86/README.md), [`ProofLib/X86/`](../../ProofLib/X86/README.md), and `VerifiedLibraries/*X86/` is **experimental** and excluded from external release exports. AArch64 remains the primary supported target.

Placement-generic `ProofLib.X86` extraction, `ABI.FnSpec` contracts, and verified leaf proofs for the Rust `1.98.1` `x86_64-unknown-linux-musl` `std` / `core` / `panic_abort` / `compiler_builtins` runtime (`std` crate hash `CsiaXzZB6mOEP`, `core` hash `Cs9L9tuJX2du2`, `alloc` hash `Cs8WDM7dFiV1N`).

## Directory Map

| Path | Role |
| --- | --- |
| `Implementation/build.sh` | Stages the 5 `compiler_builtins` 128-bit integer builtins (`__udivti3`, `__umodti3`, `__udivmodti4`, `__muloti4`, `__multi3`) from the Rust `1.98.1` `x86_64-unknown-linux-musl` sysroot into `build/libcompiler_builtins_x86.a`. |
| `Implementation/translation.toml` | `rust-obj2lean` extraction manifest (`14` `core` roots, `26` `std` roots including `5` TLS roots, `1` `panic_abort` root, and `5` `compiler_builtins`). |
| `Generated/RustStdX86Atoms.{lean,bin}` | Extracted `X86.ObjLink.ObjUnit`s (`113` non-empty code atoms, `33,048` B code; `165` data atoms; `.bin` `36,201` B). |
| `Proofs/Spec.lean` | Canonical `ProofLib.X86.ABI.FnSpec` contracts, `RustAllocModel`, `Stdin`/`Stdout`/`BufReader` separation-logic predicates, `RustStdX86LeafPlacement`, and `RustStdX86Iface`. |
| `Proofs/StepHelpers.lean` | Reusable x86-64 symbolic-step, stack-frame, `GOTPCREL*` relaxation, and pre-GOT slice preservation helpers. |
| `Proofs/AllocLeaves.lean` | Verified `FnSpecAt` proofs for `__rdl_dealloc`, `__rdl_alloc`, `__rdl_realloc`, and `__rdl_alloc_zeroed`. |
| `Proofs/RawVecLeaves.lean` | Verified `FnSpecAt` proof for `alloc::raw_vec::RawVecInner::finish_grow` (fresh-allocation path, success + OOM). |
| `Proofs/StdLeaves.lean` | Verified `FnSpecAt` proofs for `is_interrupted`, 3 `OsFunctions::DEFAULT` closures, `stdio::{stdin,stdout}` fast paths, `StdinLock::consume`, `Stdout::{flush,write_all}`, `core::fmt::Formatter::write_str`, `sqrt_approx`, the 5-function abort/panic chain, and turnkey `mkRustStdX86Iface`. |
| `Proofs/Build/decompile_x86.toml` | Declarative `x86-decompile --config` manifest emitting placement-generic `ProofLib.X86.Lowering.Cert` (`X86AtomCert`) files into `.gitignore`d `Generated/RustStdX86*Certs.lean`. |
| `Proofs/BuiltinsLeaves.lean` | ProofLib V5 `FnSpecAt` proofs for 128-bit `compiler_builtins` leaves (`__multi3`, `__muloti4`). |
| `Proofs/RuntimeLeaves.lean` | ProofLib V5 `FnSpecAt` proofs for `Once` vtable thunks (`OnceLock<File>::initialize`, `rt::cleanup`) and 5 `core::ptr::drop_glue` instantiations (`Result<SocketAddr, Error>`, `Result<(), Error>`, `Adapter<Vec<u8>>`, `io::Error`, `LineWriter<StdoutRaw>`). |
| `Proofs/FmtLeaves.lean` | ProofLib V5 `FnSpecAt` proofs for `<u64 as core::fmt::Display>::fmt`, `BufWriter<StdoutRaw>::write_all_cold`, and `default_write_fmt::Adapter::{StdoutLock,Stderr,Vec<u8>}::write_str`. |
| `Proofs/WriteFmtLeaves.lean` | ProofLib V5 `FnSpecAt` proofs for `<Vec<u8> as io::Write>::write_fmt` and `<Stderr as io::Write>::write_fmt`. |
| `Proofs/PrintLeaves.lean` | ProofLib V5 `FnSpecAt` proofs for `std::io::stdio::_print` (non-capture fast path) and `default_write_fmt::Adapter::{StdoutLock,Stderr}::write_char` (ASCII path). |
| `Proofs/StdinLeaves.lean` | Verified `FnSpecAt` proofs for `core::str::converts::from_utf8` (ASCII fast path via ProofLib V5) and `core::str::<str>::from_utf8` (GOT tail-call wrapper). |
| `Proofs/MemchrLeaves.lean` | ProofLib V5 `FnSpecAt` proof for `core::slice::memchr::memchr_aligned` (prefix + 16-byte SWAR + suffix loop matching `findFirstByte`). |
| `Proofs/StepExtras.lean` | Additional x86-64 symbolic-step helpers (`GOTPCREL` mov relaxations, `lock cmpxchg`, `xchg`, `movzx`, `shl 1`, `movabs`, `xorps`, `movups`, `cmp`, `sbb`, `or`, `and`, flag/XMM preservation). |
| `Proofs/FmtWrite.lean` | Verified placement-generic `FnSpecAt` proofs for `core::fmt::write` (literal-only and template-piece + argument-formatting paths). |
| `Proofs/BuiltinsDiv.lean` | Verified placement-generic `FnSpecAt` proof for 128-bit `compiler_builtins` `__udivti3` (all Knuth division branches) plus canonical `FnSpec`s for `__umodti3` and `__udivmodti4`. |
| `Proofs/StdinDefaultRead.lean` | Canonical `FnSpec` contracts (`cReadFd0FnSpec`, `cMemcpyBytesFnSpec`, `doReserveVecU8FnSpec`, `finishGrowVecU8OkFnSpec`, `smallProbeReadOkFnSpec`, `defaultReadToEndOkFnSpec`, `DefaultReadStream`) plus verified `PLT32`/GOT call, `ret_sysv6Ret2`, `codeAt_atom_pre_got_eq_upto`, and `small_probe_read` epilogue/tail helpers. |
| `../RustStdX86.lean` | Umbrella module exporting `RustStdX86Atoms`, `Spec`, and all verified leaf proof modules. |

## `x86-decompile` Liftability Census

### Raw Sysroot Object Files (`x86-decompile --v4-census`)

| Object | Lifted Fns | Lifted Insns | Lift % | `Op.isaRaw` Islands | Asserts |
| --- | ---: | ---: | ---: | ---: | ---: |
| `cb_muloti4.o` | 1 / 1 | 94 / 94 | 100.00% | 0 | 0 |
| `cb_multi3.o` | 1 / 1 | 23 / 23 | 100.00% | 0 | 0 |
| `cb_udivmodti4.o` | 1 / 1 | 79 / 79 | 100.00% | 1 (`x86.bsr64`) | 5 |
| `cb_udivti3.o` | 1 / 1 | 67 / 67 | 100.00% | 1 (`x86.bsr64`) | 6 |
| `cb_umodti3.o` | 1 / 1 | 68 / 68 | 100.00% | 1 (`x86.bsr64`) | 5 |
| `panic_abort.o` | 2 / 2 | 9 / 9 | 100.00% | 0 | 0 |
| `core.o` (full CGU) | 548 / 551 | 33,628 / 34,109 | 98.59% | 726 (2.16%) | 127 |
| `std.o` (full CGU) | 1,208 / 1,241 | 88,652 / 97,895 | 90.56% | 316 (0.36%) | 1,000 |

All `core` atoms extracted into `RustStdX86Atoms` lift at 100% (none of the 3 `core.o` SSE fallbacks are in the extracted closure).

### Extracted Atom Certificate Census (`x86-decompile --emit-certs --atoms-lean`)

Out of `113` non-empty extracted code atoms (`33,048` B):
- **29 / 113 atoms (`2,670` B, `8.1%`)** emit placement-generic Cert 1/2 certificates directly (`muloti4`, `multi3`, `converts::from_utf8`, `memchr_aligned`, `sqrt_approx`, `<u64 as Display>::fmt`, 2 `OsFunctions::DEFAULT` closures, 5 `drop_glue`s, 2 `Once` vtable thunks, `RawVecInner::finish_grow`, `BufWriter::write_all_cold`, `stdio::{stdin,stdout}`, `hashmap_random_keys`, `is_interrupted`, 5 `write_fmt` closures, `StdinLock::consume`, `Stdout::{flush,write_all}`).
- **Remaining 84 atoms**: GOTPCREL data-ref (`15` atoms, `10,196` B), TLSGD/TLSLD `66 66 48 e8` (`6` atoms, `7,263` B), frame-state merges (`~12` atoms, `~3,864` B), liveness/unbound GPR (`10` atoms, `2,958` B), `Cmpxchg` (`4` atoms, `2,376` B), noreturn/`ud2` fallthrough (`16` atoms, `1,223` B), `JmpInd` tail calls (`12` atoms, `377` B), and smaller `Trap`/`Unary`/`MovdToXmm`/`LockIncDec`/`Lea` buckets.

## Regenerating Extracted Atoms

```bash
tools/target/release/rust-obj2lean --config VerifiedLibraries/RustStdX86/Implementation/translation.toml
```
