# `CaseStudies/Base64SimdX86/Proofs/`: Architecture, Module Map & Invariants

Untrusted (`Role::Proof`, `0` TCB cost) x86-64 proof tree verifying the unmodified upstream C Base64 SIMD library [`aklomp/base64`](https://github.com/aklomp/base64) `v0.6.0` (`Implementation/libbase64_x86_64.elf`, `39,664` bytes, zero libc, zero syscalls) against the trusted System V AMD64 library API contracts in [`../Spec/Top.lean`](../Spec/Top.lean) and pure RFC 4648 Section 4 formalization in [`../Spec/Base64.lean`](../Spec/Base64.lean), universally over every `CpuProfile.Valid` (AVX2, SSSE3, and scalar fallback via runtime `CPUID`/`XGETBV` dispatch).

## Module Map

| Module | LOC | Purpose |
| :--- | ---: | :--- |
| [`Base64Props.lean`](Base64Props.lean) | 170 | Pure RFC 4648 length & round-trip lemmas (`encode_length`, `decode_length_le_bufCap`, `decode_encode`). |
| [`Base64SimdPure.lean`](Base64SimdPure.lean) | 1,533 | Bit-exact pure proofs for scalar tables (`enc6BitTable`, `enc12BitTable`, `dec8BitTable`, `dec32BitD0..D3`), 128-bit SSSE3 encode/decode kernels (`encKernel128_lo0_eq_encode`, `decKernel128_eq_decode`, `decPmovmskb_eq_zero_iff`), and 256-bit AVX2 kernels including Clang's strength-reduced ELF idioms (`encMulLo_eq_pblendw`, `encKernel256_first_vpermq94_eq_encode`, `encKernel256_eq_encode`, `vpblendd_vpermd_decPackElf_spec`, `decValidMask256_eq_zero_iff`, `decKernel256_eq_decode`). |
| [`StreamContract.lean`](StreamContract.lean) | 335 | Shared pure streaming model (`streamEncodePrefix`, `decodeValidQuads`, prefix-join lemmas) and uniform `FnSpec` contracts (`streamEncodeFnSpec` at `stackNeed := 48`, `streamDecodeFnSpec` at `stackNeed := 176`) satisfied identically by all 3 encode and all 3 decode backends. |
| [`Base64StreamBridge.lean`](Base64StreamBridge.lean) | 592 | Loop-step and Duff's-device bridge lemmas (`enc12Bit_step{64,32}_slice`, `dec32_step_slice`, `duffEncode_step0..3`, `duffDecode_*`, `ssse3_{enc,dec}_step_slice`, `avx2_{enc,dec}_step_slice`). |
| [`DataTables.lean`](DataTables.lean) | 598 | Bridges all 51 `.rodata` atoms (`base64_table_*`, 17 SSSE3 `cst16_*`, 18 AVX2 `cst32_*`, 5 `cst4_*`, `avx2_rodata_s3`, and 3 decoder jump tables) in `Base64X86Atoms` to `Base64SimdPure`. |
| [`CodecChoose.lean`](CodecChoose.lean) | 973 | Direct `X86.Reaches` proof of `codec_choose` (76 instructions, `CPUID` leaves `0`/`1`/`7.0` + `XGETBV(0)` + `xchg`) via `step_cpuid`/`step_xgetbv` over universal `c.Valid`: `avx2Enabled → avx2`, `¬avx2Enabled ∧ ssse3 → ssse3`, else `plain`. |
| [`PlainEncode.lean`](PlainEncode.lean) | 1,191 | Placement-generic V5 proof of `base64_stream_encode_plain` (64-bit/32-bit `enc12BitTable` + Duff's-device tail) satisfying `streamEncodeFnSpec`. |
| [`PlainDecode.lean`](PlainDecode.lean) | 2,106 | Placement-generic V5 proof of `base64_stream_decode_plain` (32-bit `dec32BitD0..D3` + Duff's-device tail) satisfying `streamDecodeFnSpec`. |
| [`Ssse3Encode.lean`](Ssse3Encode.lean) | 2,160 | Placement-generic V5 proof of `base64_stream_encode_ssse3` (128-bit `pshufb`/`pmulhuw`/`pmullw` + scalar tail) under `c.ssse3 = true` satisfying `streamEncodeFnSpec`. |
| [`Ssse3Decode.lean`](Ssse3Decode.lean) | 3,114 | Placement-generic V5 proof of `base64_stream_decode_ssse3` (128-bit `pshufb`/`pmaddubsw`/`pmaddwd`/`pmovmskb` + scalar tail) under `c.ssse3 = true` satisfying `streamDecodeFnSpec`. |
| [`Avx2Encode.lean`](Avx2Encode.lean) | 3,051 | Placement-generic V5 proof of `base64_stream_encode_avx2` (256-bit `vpermq`/`vpshufb`/`vpmulhuw`/`vpblendw`/`vzeroupper` + scalar tail) under `c.avx2Enabled = true` satisfying `streamEncodeFnSpec`. |
| [`Avx2Decode.lean`](Avx2Decode.lean) | 4,638 | Placement-generic V5 proof of `base64_stream_decode_avx2` (256-bit `vpshufb`/`vpmaddubsw`/`vpmaddwd`/`vpblendd`/`vpermd`/`vptest`/`vzeroupper` + scalar tail) under `c.avx2Enabled = true` satisfying `streamDecodeFnSpec`. |
| [`TopApi.lean`](TopApi.lean) | 1,110 | Placement-generic V5 proofs of `base64_encode` and `base64_decode` plus `codec_choose_fnSpecAt`, handling cold-start `CPUID`/`XGETBV` dispatch, warm-cache fast path, indirect `call *%rax` dispatch over `streamEncodeFnSpec`/`streamDecodeFnSpec`, and inlined finalization. |
| [`ElfCarve.lean`](ElfCarve.lean) | 1,071 | Static carving of `libbase64X86Bytes` via `elab_x86_static_carve`, `.bss` init entailment (`elfRwInitSep img ⊢ codecStateSpecs cpu ∗ anyHeap`), 65 per-atom `base64X86LoadedCtx` extractions, and `SpecsX86.subroutine_ok_with` bridges. |
| [`Link.lean`](Link.lean) | 631 | Instantiates `TopApi` with all 6 verified stream codecs and `ElfCarve` to prove `base64_simd_x86_verified_proof : Base64SimdX86Stmt` (re-exported by [`../Theorems/Top.lean`](../Theorems/Top.lean)). |

## Key Invariants & Architecture

1. **Global `.bss` Dispatch Cache (`codecStateSpecs` / `codecStateX86`)**:
   - The 16-byte global `struct codec` at `0x209000` (`.bss`) is either uninitialized (`16 × 0#8`, matching ELF `.bss` load) or populated with `leBytes64 (selectedEncAddr pl cpu) ++ leBytes64 (selectedDecAddr pl cpu)` where `avx2Enabled → avx2`, `¬avx2Enabled ∧ ssse3 → ssse3`, else `plain`.
   - Under `cpu.Valid` (`osxsave → xsave`, `osAvx → osxsave ∧ avx`), `codec_choose`'s hardware check `osxsave ∧ (xcr0[2:1] = 0b11) ∧ avx2` is logically equivalent to `cpu.avx2Enabled`.
2. **Split-128b `(xmm, ymmHi)` Lifting & `X86CpuReq` Guards**:
   - All 8 non-`codec_choose` functions lift cleanly through `tools/vdec/vdec-x86` (`Proofs/Build/decompile_x86.toml`) into `.gitignore`d `Generated/Base64X86*Certs.lean` (`0` committed V4/V5 IR).
   - 256-bit AVX2 instructions lower to split 128-bit `X86Loc.xmm` + `X86Loc.ymmHi` pairs, sharing the same 128-bit lane lemmas as SSSE3; CPU feature requirements (`X86CpuReq.{ssse3,avx2}`) are discharged from persistent `X86.cpuOwn c` via `ProofLib.X86.Lowering.cpuOk_of_profile`.
3. **Uniform `streamEncodeFnSpec` / `streamDecodeFnSpec` & `rem = 0` Carry**:
   - Because `stream_enc.h`'s `case 2:` sets `st.bytes = 0` without zeroing `st.carry` (and `base64_encode`'s inlined finalizer ignores `state->carry` when `state->bytes == 0`), `streamEncodeFnSpec` existentially quantifies `carryAfter` with `rem ≠ 0 → carryAfter = streamEncodeCarry srcBytes`.
4. **MXCSR Preservation**:
   - `ProofLib.X86`'s persistent `X86.mxcsrCtrlOwn` frames `(s.mxcsr &&& 0xFFFFFFC0#32)` across all non-`ldmxcsr` machine steps, automatically discharging `SpecsX86`'s `mxcsrCtrlMask`/`mxcsrReservedMask` calling-convention obligations inside `ProofLib.X86.Effects.SubroutineOk`.
