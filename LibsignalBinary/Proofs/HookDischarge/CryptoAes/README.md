# `signal_crypto::aes_cbc` Verification (`CryptoAes`)

ARM64 machine-code verification and trusted cutover of `signal_crypto::aes_cbc::aes_256_cbc_encrypt` (10 functions, 2,250 instructions) and `signal_crypto::aes_cbc::aes_256_cbc_decrypt` (12 functions, 2,660 instructions; 6 functions / 1,267 instructions shared with encrypt, 16 distinct functions / 3,643 unique instructions total) as compiled by pinned `rustc 1.98.1` (`--cfg aes_backend="soft"`).

On 64-bit AArch64 (`cpubits! { 64 => soft/fixslice64.rs }`), `aes` 0.9.1 compiles 64-bit 4-block fixslicing (`[u64; 8]` state, `[u64; 120]` round keys).

## Phase 1: Pure FIPS 197 AES-256 Specification & Roundtrip {#phase-1}

- `Spec/Aes256.lean` & `Aes256Vectors.lean`: Compact, self-contained FIPS 197 AES-256 specification (256-entry S-box & inverse S-box tables, `xtime`-based `gfMul`/`MixColumns`/`InvMixColumns`, `ShiftRows`/`InvShiftRows`, standard 60-word key expansion) plus a separate little-endian byte-order glue section (`aes256Enc`, `aes256Dec : CBC.AesKey → CBC.Block → CBC.Block` via `CBC.bytesToBlock`, `CBC.blockToBytesLE`, `HMAC.keyToBytes32`), checked against FIPS 197 Appendix C.3, NIST SP 800-38A F.2.5, and `signal_crypto::aes_cbc` vectors (`#guard`).
- `Aes256Roundtrip.lean`: `0-sorry`, `bv_decide`-free proof of `aes256Dec k (aes256Enc k b) = b` and `aes256Enc k (aes256Dec k b) = b`, plus CBC-PKCS#7 roundtrip corollaries (`aesCbcDecrypt_aes256Enc` and `aesCbcEncrypt_of_aesCbcDecrypt`).

## Phase 2: 64-Bit Fixslice (`aes` 0.9.1 `fixslice64`) Algebraic Equivalence {#phase-2}

- `Fixslice64/Model.lean`: Pure `BitVec 64` model of `aes::soft::fixslice` (`bitslice`, `inv_bitslice`, `memshift32`, `xor_columns`, `sub_bytes`, `inv_sub_bytes`, `mix_columns_{1,3}`, `inv_mix_columns_{1,2,3}`, `aes256_key_schedule`, `aes256_encrypt`, `aes256_decrypt`).
- `Fixslice64/Equiv.lean`: `bv_decide`-free proof that `aes256_encrypt (aes256_key_schedule k) [b0, b1, b2, b3]` and `aes256_decrypt (aes256_key_schedule k) [b0, b1, b2, b3]` equal 4-lane FIPS 197 `aes256Enc` and `aes256Dec` (exhaustive `decide` over `BitVec 8` for the Boyar-Peralta/Adomnicai S-box & inverse S-box circuits + per-slice GF(2) bit-extraction lemmas for fixsliced ShiftRows/MixColumns/key schedule).

## Phase 3: `aes_256_cbc_encrypt` Binary & `mallocng` Discharge {#phase-3}

- `Fixslice64/Bitslice.lean`, `Fixslice64/SboxCode.lean`, `Fixslice64/MixCode.lean`, `Fixslice64/KsHelpers.lean`, `Fixslice64/KeySchedule.lean`, `Fixslice64/BlockEnc.lean`: Placement-generic (`hasInstrs` / `hasWords`) `subroutine_ok` proofs for the `libaes` functions reached by encrypt (`bitslice` supporting aliased input pointers, `inv_bitslice`, `memshift32`, `xor_columns`, `sub_bytes`, `mix_columns_1`, `mix_columns_3`, `aes256_key_schedule`, `aes256_encrypt`).
- `CbcEncrypt.lean`: `subroutine_ok` for `signal_crypto::aes_cbc::aes_256_cbc_encrypt` (`435` insns, `0xcb0`-byte frame; single-block CBC loop + cached PKCS#7 tail block + `__rust_alloc_zeroed`/`memcpy`/`memset`/`handle_error`, reusing `AesCbc/Bytes.lean`) across consumer specs mentioning only `Spec.Aes256.aes256Enc`: `aesEncBudgetCondSpec`, `aesEncNoOomSpec`, `keepsFs (aesEncBudgetSpec aes256Enc M A lim)`, `aesEncBudgetSpec aes256Enc M A lim` (`= aesEncFnBudgetSpec`), `fineRustCliAllocBudget` and `fineHookRustCliAllocBudget` specializations, plus `WordTree` and 1-hop/2-hop `B`-stub lifts.

## Phase 4: `aes_256_cbc_decrypt` Binary & `mallocng` Discharge {#phase-4}

- `Fixslice64/BlockDec.lean` (plus inverse leaves in `SboxCode.lean` / `MixCode.lean`): Placement-generic `subroutine_ok` proofs for the remaining `libaes` functions (`inv_sub_bytes`, `inv_mix_columns_{1,2,3}`, `aes256_decrypt`, parameterizing unreachable overflow panic blocks).
- `CbcDecrypt.lean`: `subroutine_ok` for `signal_crypto::aes_cbc::aes_256_cbc_decrypt` (`601` insns, `0x950`-byte frame; empty/non-16-aligned fast reject, `__rust_alloc_zeroed`, 4-block `decrypt_par_blocks` + single-block tail loop, `Pkcs7::unpad` with `__rust_dealloc` on invalid padding and non-null `.rodata` `&'static str` error pointers) across consumer specs mentioning only `Spec.Aes256.aes256Dec`: `aesDecBudgetCondSpec`, `aesDecNoOomSpec`, `keepsFs (aesDecBudgetSpec aes256Dec M A lim)`, `aesDecBudgetSpec aes256Dec M A lim`, `aesDecWeakBudgetSpec aes256Dec M A lim` (`= aesDecFnBudgetSpec`), `fineRustCliAllocBudget` and `fineHookRustCliAllocBudget` specializations, plus `WordTree` and 1-hop/2-hop `B`-stub lifts.

## Trusted Cutover {#cutover}

- **Trusted FIPS 197 AES-256 specification (`LibsignalBinary/Specifications/CryptoGames/AEAD/Aes256.lean`)**: Promoted into the TCB (`Spec/Aes256.lean` re-exports `CryptoGames.AES256`), defining self-contained FIPS 197 `aes256Enc` and `aes256Dec` on little-endian `CBC.AesKey` / `CBC.Block`, while `aesEncHook0` / `aesDecHook0` and `aesEncHookMallocng` / `aesDecHookMallocng` moved out of trusted `HooksCommon.lean` / `HooksMallocng.lean` into untrusted `LibsignalBinary/Proofs/E2E/AesHooks0.lean`.
- **Placed hook-table cutover (`LibsignalBinary/Specifications/SignalSession/CliBinaryPq.lean`)**: Removed `lsAesEncSym` (`signal_crypto::aes_cbc::aes_256_cbc_encrypt`) and `lsAesDecSym` (`signal_crypto::aes_cbc::aes_256_cbc_decrypt`) from `cliHookTablePlaced` and added both to `cliDehookedSymsPlaced` (integrated onto `main` alongside `CryptoSha256` at `18 → 14` hook rows and `28 → 32` external de-hooked symbols whose linked ELF bytes execute).
- **Placed binary correctness & computational security (`CliBinaryPq.lean`, `Computational/Specifications/LibsignalCli/StatementPqElf.lean`)**: `CliPqxdhElfCorrectPlaced` and `CliPqxdhElfSecurePlaced` quantify universally over `∀ (W : CliHooks), W.C.E = CryptoGames.AES256.aes256Enc → W.C.D = CryptoGames.AES256.aes256Dec → ∀ (X : UnreachedPqxdhPrimitives), …` (requiring no outer existential wrapper, with `aes256Dec_aes256Enc` discharging `∀ k x, W.C.D k (W.C.E k x) = x` and IND-CPA / INT-CTXT assumed on the concrete FIPS 197 cipher).
- **Symbolic refinement & security (`Symbolic/Specifications/Refinement/ElfBinding.lean`, `Symbolic/Specifications/Security/Binary.lean`, `Symbolic/Tests/ExternWitness.lean`)**: `HooksMatchPlaced interp W := HooksMatchInterpretation interp W ∧ W.C.E = CryptoGames.AES256.aes256Enc ∧ W.C.D = CryptoGames.AES256.aes256Dec` scopes `CliElfProgressPlaced`, `CompRefinesCliBinaryPlacedAt`, and `SignalSessionSecurePlacedAt` to the concrete FIPS 197 block cipher, with joint non-vacuity witnessed by `realAes256ContractsSatisfiable_cli : RealAes256ContractsSatisfiable` in `Symbolic/Tests/ExternWitness.lean`.

---

## Hardware AES (`aes::autodetect::Aes256` / `aes::armv8`) Cutover Plan {#hw-aes-plan}

Retires `--cfg aes_backend="soft"` across `third_party/libsignal/libsignal-session/{translation.toml,cli/io/translation.toml,cli/rt/translation.toml}`. Without `--cfg aes_backend="soft"`, `aes` `0.9.1` compiles `aes::autodetect::Aes256`, which lazily queries `AT_HWCAP` (`cpufeatures::aarch64::getauxval_hwcap` -> musl `getauxval(16)`, caching `(hwcap & 0x18) != 0` in the 1-byte `.data` static `aes::armv8::features::features_aes::STORAGE`) and dispatches to ARMv8 hardware AES (`AESE`/`AESD`/`AESMC`/`AESIMC`: `expand_key<32, 15>`, `inv_expanded_keys<15>`, `encrypt<15>`, `decrypt<15>`, and 17-block parallel `decrypt_par<15, U17>`) when `STORAGE == 1` or to `aes::soft::fixslice` when `STORAGE == 0`. All 24 ARM64 `Instr` constructors emitted across all 5 affected crates (`aes`, `aes_gcm_siv`, `cpufeatures`, `libsignal_protocol`, `signal_crypto`; `22,851` unique words) are already decoded and modeled by `arm64-verification-engine` `v0.54.0` (`0` engine TCB changes).

### Hardware Phase 1: Pure ARMv8 AES-256 Equivalence (`Armv8/Pure/`) {#hw-phase-1}

- `Armv8/Defs.lean`, `Armv8/Pure/OpsEquiv.lean`, & `Armv8/Pure/CipherEquiv.lean`: `bv_decide`-free algebraic identities linking `Arm64.evalAesOp` (`.aese`, `.aesd`, `.aesmc`, `.aesimc`) on 128-bit state/round-key vectors to FIPS 197 `SubBytes`/`ShiftRows`/`MixColumns` (`CryptoGames.AES256`), Equivalent Inverse Cipher (`InvMixColumns` commutativity across `inv_expanded_keys<15>`), and end-to-end equivalence of `armv8ExpandKey`, `armv8InvExpandedKeys`, `armv8Encrypt15`, `armv8Decrypt15`, and 17-block `armv8DecryptPar17` to `CryptoGames.AES256.{aes256Enc, aes256Dec}`.

### Hardware Phase 2: ARMv8 AES & `cpufeatures` Machine-Code Proofs (`Armv8/`, `CbcEnc/`, `CbcDec/`) {#hw-phase-2}

- `Armv8/{GetauxvalCode,GetauxvalHwcap,KeyScheduleAux,KeySchedule,InvExpand,BlockEnc,BlockDec,BlockDecPar17Aux,BlockDecPar17Rounds,BlockDecPar17,DropDecryptor}.lean`: Placement-generic `subroutine_ok` contracts (`<= 600` LOC per file, `0` layout literals) for `__errno_location`, non-`AT_SECURE` `getauxval`, `cpufeatures::aarch64::getauxval_hwcap`, `features_aes::init_get::init_inner` (`PoolAesInitSplit`), `expand_key<32, 15>`, `inv_expanded_keys<15>`, `encrypt<15>`, `decrypt<15>`, 17-block `decrypt_par<15, U17>`, and `core::ptr::drop_glue::<cbc::decrypt::Decryptor<aes::autodetect::Aes256>>` (480-byte vs 960-byte key-schedule zeroization).
- `CbcEnc/*.lean` + `CbcEncrypt.lean` (`595` insns) & `CbcDec/*.lean` + `CbcDecrypt.lean` (`900` insns): Modular (`<= 600` LOC per file) `subroutine_ok` proofs for `signal_crypto::aes_cbc::{aes_256_cbc_encrypt, aes_256_cbc_decrypt}` across `STORAGE = 0xff` lazy `AT_HWCAP` initialization, `STORAGE = 1` (`aes::armv8`, including 17-block parallel CBC decryption), and `STORAGE != 1` (`fixslice64` fallback).

### Hardware Phase 3: Stock ELF Relink, Startup `AT_HWCAP`, & Global Static Threading {#hw-phase-3}

- Relinked zero-stub stock `.GeneratedLean/cli-elf/libsignal-cli.elf` (`1,520,776` B, SHA-256 `6fe2de5270fe73cec76ded8b06be1186c1bb5052caae6ce109e9c89c4e862980`) with `scripts/cli-elf-stock` dropping `--cfg aes_backend="soft"`, regenerated `CliElf.lean`, `*Atoms.lean` (`CryptoAtoms` including `getauxval_hwcap`, `features_aes::init_get::init_inner`, and 1-byte `.data` `features_aes::STORAGE`), and `LibsignalCliBinPlacement.lean` (`2,330` `StaticAtomEntry` items).
- Threaded `CryptoWritableInit` (`RWDataAtomInit` on `features_aes::STORAGE` initialized to `0xff`) and `.rodata` `RCON` across `Crypto/Spec.lean`, `LinkBase.lean`, `CliElfCarve.lean`, `CliElfSymtab.lean`, and `CliElfProof.lean`.

### Hardware Trusted Cutover {#hw-cutover}

- **`LibsignalBinary/Specifications/SignalSession/Process.lean`**: Set `init.auxv` (`HWCAP_FP | HWCAP_ASIMD | HWCAP_AES | HWCAP_PMULL` and later the full Armv8.2-A baseline `0x2319fb`) under zero-hook, zero-patch `Program.pureMem`, so CLI runs execute both the real `getauxval(AT_HWCAP)` probe + ARMv8 `AESE`/`AESD`/`AESMC`/`AESIMC` path in `aes` 0.9.1 and the real `futex::Once::call` probe + ASIMD `PMULL`/`TBL` `GF(2¹⁶)` path in `spqr` 1.6.0 end-to-end (`cliTokenPatch` retired).
