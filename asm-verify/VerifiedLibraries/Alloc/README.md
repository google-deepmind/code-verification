# Standalone AArch64 Allocator & Musl-Rust Lake Package (`verified-alloc`)

Standalone, AArch64-only Lake package exposing `VerifiedLibraries.Mallocng`,
`VerifiedLibraries.MuslRust`, and the single ISA-free dependency
`VerifiedLibraries.Musl.Proofs.Pure.MemScan` without pulling in `X86`,
`ProofLib/X86`, `RustStd*`, `CxxAbi`, `Libcxx`, or Zig toolchains.

## Consumers

Downstream AArch64 Rust projects that need verified `musl` `mallocng` allocator
and `libc.a` runtime leaves (while excluding `VerifiedLibraries.RustStd*` and
x86 packages) can require this package directly:

```toml
[[require]]
name = "verified-alloc"
path = "asm-verify/VerifiedLibraries/Alloc"
```

## Build Requirements

Requires only Lean (from the root `lean-toolchain`) plus Rust `1.98.1` with the
`aarch64-unknown-linux-musl` target and `llvm-tools-preview` component (for
`elf2lean` and `arm64-decompile` extraction from Rust's self-contained
`libc.a`).

Build the default `Mallocng` library and allocator leaf dependencies directly:

```bash
lake -d VerifiedLibraries/Alloc build \
  VerifiedLibraries.Mallocng \
  VerifiedLibraries.MuslRust.Proofs.Leaves.AllocDeps \
  VerifiedLibraries.MuslRust.Proofs.Leaves.AllocDepsAt
```
