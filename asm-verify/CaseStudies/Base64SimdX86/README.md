# `CaseStudies/Base64SimdX86`: Verified x86-64 AVX2 + SSSE3 Base64 SIMD Library

`CaseStudies/Base64SimdX86` verifies the unmodified upstream C Base64 SIMD library
[`aklomp/base64`](https://github.com/aklomp/base64) `v0.6.0` (BSD-2-Clause, downloaded on demand
via `scripts/fetch-upstream-sources.sh base64` into `third_party/base64-0.6.0/`) compiled to a
standalone static x86-64 ELF64 library image (`Implementation/libbase64_x86_64.elf`, `39,664` bytes,
zero libc, zero syscalls, zero custom C glue).

## What Is Verified

The trusted specification ([`Spec/Base64.lean`](Spec/Base64.lean) and
[`Spec/Top.lean`](Spec/Top.lean)) states System V AMD64 library API contracts directly over
`SpecsX86` (`Role::Spec`, zero `Arm64` imports, zero `ProofLib` imports):

- **Pure RFC 4648 Section 4 formalization** ([`Spec/Base64.lean`](Spec/Base64.lean)):
  `Base64.encode`, `Base64.decode`, `Base64.encodedLen`, and `Base64.decodedBufCap`.
- **Trusted library API contracts** ([`Spec/Top.lean`](Spec/Top.lean)):
  `base64_encode(src, srclen, out, &outlen, 0)` and `base64_decode(src, srclen, out, &outlen, 0)`
  under `subroutineOkCpu`, quantifying universally over every `WellFormedEntry` state whose
  `CpuProfile` satisfies `CpuProfile.Valid`, paired with an initial `.bss` entailment
  (`elfRwInitSep img ⊢ codecState cpu ∗ anyHeap`) ruling out vacuous library-state predicates.
- **Runtime `CPUID` / `XGETBV` dispatch**:
  Every call with `flags = 0` routes through unmodified upstream `codec_choose`:
  - **AVX2** (`CpuProfile.avx2Enabled = true`: `CPUID.01H:ECX.OSXSAVE`, `XGETBV(0)` `XCR0[2:1]`,
    `CPUID.07H.0:EBX.AVX2`): 256-bit `YMM` VEX encoder/decoder (`VPSHUFB`, `VPMADDUBSW`,
    `VPMADDWD`, `VPMULHUW`, `VPTEST`, `VPERMD`, `VZEROUPPER`).
  - **SSSE3** (`¬avx2Enabled ∧ ssse3 = true`: `CPUID.01H:ECX.SSSE3`): 128-bit `XMM` encoder/decoder
    (`PSHUFB`, `PMADDUBSW`, `PMADDWD`, `PMULHUW`, `PMOVMSKB`).
  - **Scalar fallback** (`¬avx2Enabled ∧ ¬ssse3`): 64-bit/32-bit lookup-table + bytewise encoder and
    decoder.

## Reproducing the Artifact

```bash
# Download & checksum-verify aklomp/base64 v0.6.0 into third_party/base64-0.6.0/
# (or repo-root ../third_party/base64-0.6.0/ in parent-repo exports):
./scripts/fetch-upstream-sources.sh base64

# Verify byte-for-byte reproducibility of libbase64_x86_64.elf:
./CaseStudies/Base64SimdX86/Implementation/rebuild-elf-x86.sh --check
```

## Building

```bash
timeout 600 lake -d CaseStudies/Base64SimdX86 build --no-ansi --wfail
```

## Campaign Plan

### Phase 1: Trusted API Spec & Deterministic Artifact
- Download-only `aklomp/base64` v0.6.0 integration in `scripts/fetch-upstream-sources.sh` with
  root `third_party/` placement in parent-repo exports.
- Deterministic zero-libc static ELF (`Implementation/libbase64_x86_64.elf`), Gate-0 differential
  testing across `auto`/`plain`/`ssse3`/`avx2`, pure RFC 4648 model (`Spec/Base64.lean`), trusted
  `SpecsX86` API contracts (`Spec/Top.lean`), and RFC 4648 Section 10 / round-trip spec audits
  (`Testing/SpecAudit.lean`).

### Phase 2: `ProofLib/X86` & `vdec-x86` AVX2 / SSSE3 / `CPUID` Lowering
- Extend `ProofLib/X86` and `tools/vdec/vdec-x86` (`0` TCB) to lower the 4 instruction families
  exercised by `libbase64_x86_64.elf`:
  1. `CPUID` / `XGETBV` / `XCHG` (`codec_choose`, 76 instructions),
  2. 128-bit SSSE3 integer SIMD (`PSHUFB`, `PMULHUW`, `PMADDUBSW`, `PMADDWD`, `PMOVMSKB`),
  3. 256-bit `YMM` VEX integer SIMD (`VPSHUFB`, `VPMULHUW`, `VPMADDUBSW`, `VPMADDWD`, `VPTEST`,
     `VPERMD`, `VPERMQ`, `VPBROADCAST*`, `VPBLEND*`, `VZEROUPPER`).

### Phase 3: End-to-End Machine Proofs & `SpecsX86` Adequacy
- Prove `codec_choose`, `base64_stream_{encode,decode}_{plain,ssse3,avx2}`, `base64_encode`, and
  `base64_decode` over placement-generic `ProofLib.X86` contracts, carve `libbase64_x86_64.elf`,
  bridge to `SpecsX86.subroutine_ok_with`, and close `Base64SimdX86Stmt` in `Theorems/Top.lean`
  with zero `sorry` and standard axioms only.
