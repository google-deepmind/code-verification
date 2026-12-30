# `X86`: Trusted x86-64 Semantics and Whole-Process Model (Experimental)

> [!WARNING]
> **Experimental:** Linux x86-64 (`EM_X86_64`) support across `X86/`, [`SpecsX86/`](../SpecsX86.lean), [`ProofLib/X86/`](../ProofLib/X86/README.md), and `tools/vdec/vdec-x86/` is **experimental**. The x86-64 TCB, specification DSL, proof libraries, and tooling are still undergoing review and validation hardening, and interfaces may change without notice. AArch64 ([`Arm64/`](../Arm64/README.md)) remains the primary supported target.

`X86/` holds the experimental x86-64 trusted semantics package (`Role::Spec`, definitions only) together with its conformance and differential testing suites (`Role::Test`). It mirrors [`Arm64/`](../Arm64/README.md) on top of the shared ISA-neutral [`AsmCore/`](../AsmCore/lakefile.toml) foundation, defining what x86-64 machine code, Linux `7.3` x86-64 syscalls, and statically linked `EM_X86_64` ELF64 binaries mean.

| Directory | Lake library | Trusted? | Contents |
| :--- | :--- | :--- | :--- |
| [`X86.lean`](../X86.lean) + [`X86/Trusted/`](./Trusted.lean) | `X86` (package `x86`, [`X86/lakefile.toml`](./lakefile.toml)) | **Yes (Experimental TCB, `Role::Spec`)** | x86-64 ISA syntax/decoder/evaluator/IEEE-754 FP, Linux `7.3` x86-64 syscalls & effects, static ELF64 relocation encodings, and whole-process `ElfRunsTo` / `ElfSyscallEquiv` |
| [`X86/Testing/`](./Testing.lean) | `X86Testing` / `x86_diff_eval` (package `x86-testing`, [`X86/Testing/lakefile.toml`](./Testing/lakefile.toml)) | No (`Role::Test`) | Canonical x86-64 encoder, encoder-decoder round-trip proofs, 10-instruction factoring and CT effect checks, and differential evaluation harness |

**Lake package & isolation.** [`X86/lakefile.toml`](./lakefile.toml) defines the standalone `x86` package (`srcDir = ".."`), which depends **only** on [`AsmCore/lakefile.toml`](../AsmCore/lakefile.toml) (`asm-core`) and forbids any `Arm64.*` or `ProofLib.*` imports. Untrusted x86-64 separation-logic and ProofLib V5 verification infrastructure lives outside the TCB in [`ProofLib/X86/`](../ProofLib/X86/README.md) (`prooflib-x86`, `Role::Proof`, `0 TCB`).

## Design Principles

- **Theorem-free TCB (`Role::Spec`):** `X86.lean`, `X86/Trusted.lean`, and `X86/Trusted/**` contain pure definitions and specifications only — zero theorems, lemmas, tactics, or program logic (enforced by `tcb-map` and `check-trust-guards`).
- **Shared Linux & ELF64 foundation:** Memory permissions, virtual address layout, filesystem/syscall core handlers, and execution effect traces are shared with AArch64 through [`AsmCore/`](../AsmCore/lakefile.toml).
- **Separation-logic-free whole-process contracts:** Top-level specifications in `X86/Trusted/Process/` state `ElfRunsTo` and `ElfSyscallEquiv` directly over `X86.Step` and static ELF64 loading, while compositional proofs live in [`ProofLib/X86/`](../ProofLib/X86/README.md) (see [`ProofLib/X86/COOKBOOK.md`](../ProofLib/X86/COOKBOOK.md)).

## Module Map

### Trusted Core (`X86.lean`, `X86/Trusted/**`)

| Layer | Modules | Contents |
| :--- | :--- | :--- |
| **Umbrellas** | [`X86.lean`](../X86.lean), [`X86/Trusted.lean`](./Trusted.lean) | Top-level re-exports (`AsmCore.Pure`, `X86.Trusted.ISA`, `Linux`, `Syscalls`, `Object.Reloc`) |
| **ISA** | [`X86/Trusted/ISA.lean`](./Trusted/ISA.lean) (`ISA/{Syntax,State,Memory,Float,DecodePrefix,DecodeSse,Decode,EvalAlu,EvalSse,Eval,Semantics}.lean`) | Variable-length `1..15`-byte x86-64 decoder, 16 GPRs + 16 XMMs + `RFLAGS` + `FS`/`GS` base, IEEE-754 FP, ALU/SSE evaluation, and `Step`/`Steps` operational semantics |
| **Linux & Effects** | `X86/Trusted/Linux/{State,Program,Effects}.lean` | Linux OS state/program aliases and `AsmCore.Effect` instantiation (`ctTrace?`, `ctTraceEquiv`, `.classicCt` `.nonDit`, 128-by-64 `.divOp`, fail-closed `.varTime`) |
| **Syscalls** | [`X86/Trusted/Syscalls.lean`](./Trusted/Syscalls.lean), `Syscalls/Include/Uapi.lean` | Linux `7.3` x86-64 `SYSCALL` ABI adapter (`RAX`, `RDI..R9`, clobbered `RCX`/`R11`), `arch_prctl`, legacy wrappers, and modular bundles (`Syscall.standard`) |
| **Relocations** | `X86/Trusted/Object/Reloc.lean` | Static x86-64 ELF64 relocation word encodings |
| **Process** | [`X86/Trusted/Process.lean`](./Trusted/Process.lean) (`Process/{Loader,Semantics,Effects}.lean`) | Static `EM_X86_64` ELF64 loader and whole-binary `ElfRunsTo` and `ElfSyscallEquiv` judgments |

### Testing & Differential Harnesses (`X86/Testing.lean`, `X86/Testing/**`)

- [`X86/Testing/Conformance/FactoringCheck10.lean`](./Testing/Conformance/FactoringCheck10.lean) — 10-instruction lifting factoring checks directly against `X86/Trusted`.
- [`X86/Testing/Conformance/CtEffectsCheck.lean`](./Testing/Conformance/CtEffectsCheck.lean) — constant-time and effect-trace parity checks.
- [`X86/Testing/Proofs/EncoderDecoder.lean`](./Testing/Proofs/EncoderDecoder.lean) — kernel-checked encoder-decoder round-trip proofs.
- `X86/Testing/Harness/{Encode,SyscallExec,Serve,DifferentialEval}.lean` — canonical x86-64 encoder, syscall runner, JSON oracle server, and `x86_diff_eval` differential CLI.

## Dynamic Code Generation (One-Way W^X, Experimental)

[`X86/Trusted/Syscalls.lean`](./Trusted/Syscalls.lean) wires `__NR_mprotect` directly to `AsmCore.execMprotect` ([`AsmCore/Syscalls/Mm/Mprotect.lean`](../AsmCore/Syscalls/Mm/Mprotect.lean)), supporting experimental one-way W^X freezing (`Perm.rw → Perm.rx` on initialized, non-`MADV_FREE` writable pages, plus idempotent `Perm.rx → Perm.rx`) and Linux `7.3` partial-range mapped-prefix commit + `-ENOMEM`. Because x86-64 hardware maintains D-cache/I-cache coherency across the `mprotect` syscall boundary, freshly frozen `Perm.rx` bytes become immediately executable as persistent `codeAt` facts with no userspace cache-maintenance instructions (unlike AArch64, which requires `DC CVAU` / `IC IVAU` / `DSB` / `ISB` before fetch). Mutable or reclaimable JIT code and self-overwriting code are out of scope and fail closed: `PROT_WRITE | PROT_EXEC` (`RWX`), thawing `Perm.rx → Perm.rw` or `Perm.rx → PROT_NONE`, and `munmap` / `mremap` over frozen (`Perm.rx` / `Perm.ro`) pages are rejected, preserving `Mem.KeepsFrozen`.

## Building, Differential Testing, & Intel SDM Auditing

```bash
# Build the experimental trusted x86-64 package (warnings as errors)
timeout 600 lake -d X86 build --no-ansi --wfail

# Build the x86-64 conformance and differential test package
timeout 600 lake -d X86/Testing build --no-ansi --wfail X86Testing x86_diff_eval

# Run multi-oracle x86-64 differential testing (Lean vs Sail x86-64 + Unicorn [+ Native silicon])
cargo run --release --locked --manifest-path tools/Cargo.toml --bin run-x86-trusted-tests -- --trace-diff

# Cross-platform mode (Sail x86-64 + Unicorn only, no native x86-64 silicon required)
cargo run --release --locked --manifest-path tools/Cargo.toml --bin run-x86-trusted-tests -- --oracle sail-unicorn --trace-diff --skip-syscall-diff
```

The differential harness (`run-x86-trusted-tests`) bridges [`LeanX86Oracle`](../tools/run-trusted-tests/src/x86_lean.rs), [`SailX86Oracle`](../tools/sail-x86/README.md) (`shina-lab/sail-x86` compiled with Sail 0.20.3), `UnicornX86Oracle` (`UC_ARCH_X86`), and optional `NativeX86Oracle` (`ptrace` on Linux x86-64) behind [`isa_oracle::x86::X86Oracle`](../tools/isa-oracle/README.md). It exercises structured ISA suites, the `sail-x86` conformance corpus, Intel SDM Rev. 093 regression vectors, 40-family byte-level fuzzing with instruction-by-instruction lockstep blocks and Sail-vs-Unicorn data memory-access trace diffing, and native Linux syscall differential probes.

See [`ProofLib/X86/README.md`](../ProofLib/X86/README.md) for the experimental untrusted x86-64 verification library (`prooflib-x86`) and `docs/x86-thin-branch-plan.md` for architecture and branch notes.
