# `LibsignalBinary/Proofs` — Architecture, VDec Integration, & Clone-Transfer Guide

Untrusted ARM64 binary and pure mathematical proofs for libsignal v0.105.4's `libsignal-cli.elf`, using out-of-source VDec lifting and cross-crate clone transfer on `arm64-semantics`. Nothing under `LibsignalBinary/Proofs/` is trusted; every proof is checked by Lean with strict axioms `[propext, Classical.choice, Quot.sound]`.

## Out-of-Source VDec Pipeline (`0` Committed Generated LOC)

1. Declarative targets live in [`Build/decompile.toml`](Build/decompile.toml) (**`38` active `[[fn]]` entries**, `0` unused).
2. `lakefile.lean` (`ensureDecompiles`) invokes `arm64-decompile --config LibsignalBinary/Proofs/Build/decompile.toml` to materialize `.GeneratedLean/GeneratedLean/VDec/*Decomp.lean` out-of-source and exposes them under `lean_lib GeneratedLean` (`.submodules \`GeneratedLean.VDec`).
3. **Encapsulation invariant**: Every proof file starts with `module` and imports `GeneratedLean.VDec.*` via **private `import`** only (never `public import GeneratedLean.VDec.*`, never `import all`, never file-wide `@[expose]`). Theorem-exporting modules likewise keep `ProofLib.VDec.*` private (shared internal VDec helper modules may `public import ProofLib.VDec.*`). Exported `AbiCallOk` signatures remain byte-for-byte identical to manual proofs.

## Proven VDec & Clone-Transfer Recipes

### 1. VDec `LowIR` / `MProg` / `StateRW` Porting
- **Entry bridge**: Use `liftFnAtom_abi_sound_withMaxCalleeStack` + `irFnOk_abi{1..5}` (or `IRFnOkAlloca` on `v0.74.0` for stack-alloca callees like `hkdf::expand`, or `VDec.Extract.Bridge` / `StateBridge` for pure/RW leaves) to discharge `AbiCallOk` directly from the lifted IR (`<fn>IR`), replacing hand-carved sub-atoms and `sym_steps` chunks.
- **Uninit stack padding in Rust enums**: When a lifted Rust enum copies padding bytes from stack allocas (`ptsToUninit` reads), use `liftFnAtom_abi_sret_sound_alloca1_mat160` (`Spqr/StatesIntoPbBranchHelpers.lean`) to materialize padding without engine edits.
- **Long straight-line `StateRW` `do`-blocks** (e.g., `Crypto/Curve25519/ScalarRecode.lean`): Define `bind_some` / `headD_singleton` via `:= Eq.symm (Eq.symm rfl)` rather than `:= rfl` so Lean's kernel does not unfold 90+ nested `Option.bind` reductions during definitional equality checks.
- **Arithmetic-heavy straight-line blocks** (e.g., `Crypto/Curve25519/Scalar52Mont.lean`): Bind pure arithmetic intermediates opaquely (`wpOps_pure_bind64`) to keep goal terms small and stay within default `maxHeartbeats` (`200000`).
- **Repeated uniform blocks** (e.g., `Crypto/MlKem/ConstantTimeSelect.lean`): Match the lifted IR block array against a parameterized `selectBlkTemplate` by `decide`, then close all iterations with a single `Nat` induction (`select_ct_loop_ok`).
- **Empirical ROI threshold**: Large wins (`-25%` to `-66%`) come from unrolled crypto/UTF-8 loops (`HaclUpdate+Aux` `-52%`, `Utf8Core` `-66%`, `Spqr/Varint` `-51%`, `Edwards*` `-42.5%`, `ConstantTimeSelect` `-31%`) and multi-file `Monadic` codecs/KDFs (`SessionEncode3..4*` `-48.4%`, `CryptoHkdfExpand*` `-46.2%`, `StatesIntoPb*` `-28.9%`, `Kdf*` `-2.5k` LOC). Tiny (`< 65`-insn) call-heavy wrappers or already macro-golfed `sym_open_inv` proofs are net-neutral (`±5%`).

### 2. Cross-Crate Byte+Reloc Clone Transfer (`LinkPlacement` Rebinding)
- `arm64-decompile --plan` flags monomorphized Rust functions whose `.bin` bytes and relocation tables match identically across crates (`libsignal-cli`, `spqr`, `libsignal-protocol`, `curve25519-dalek`).
- **Recipe**: Narrow the canonical upstream proof to accept a minimal single-atom or small-context hypothesis (`*_of_code`, `TryDecryptLoadedCtx`) rather than a full crate `LoadedCtx`, then transport `CodeAtomLoaded` across placements via `Cli.ParseProstVarint1.codeAtomLoaded_rebindAtoms` (or `rebindPlAtoms` / `rebindPlSym`).
- **High-yield examples**: `Cli/RatchetTryDecrypt*` (`-8,104` LOC, 11 dead files deleted), `Cli/SpqrSendEncodedLen*` (`-2,593` LOC), `Cli/ParseProst*` (`-2,154` net LOC), `Spqr/KdfHmac*` (`-1,474` net LOC), `Cli/LinkExtSpqrSend*` (`-1,472` net LOC).
- **Boundary**: When Rust monomorphizes a cold path differently across crates (e.g. 3-arg vs 5-arg `do_reserve_and_handle` in `Cli/SpqrSendMsgEncode*` and `Cli/HandshakeDecryptPrekeyPrev1b`, shifting `b.eq` branch displacements by 24B), raw `CodeAtomLoaded` rebinding cannot apply; cross-crate collapse there requires VDec IR lifting / `AutoEquiv`.

## VDec & Clone-Transfer Proof Footprint

- **Active VDec targets**: **`38 / 38`** entries in [`Build/decompile.toml`](Build/decompile.toml) (`0` committed `*Decomp.lean` LOC, `0` unused entries).
- **LOC reduction from VDec lifting and clone transfer**: `182` `.lean` files updated, `-54` net `.lean` files, `-41,584` `.lean` proof LOC across subsystems:

| Subsystem | Touched `.lean` Files | Added / Deleted | Net LOC Delta | Highlights |
|---|---:|---:|---:|---|
| `Cli/` | 84 | `+0 / -20` | **-22,588** | `RatchetTryDecrypt*` (`-8,104`, 11 rm), `LinkExtSpqrFmt*` (`-4,234`, 5 rm), `SpqrSendEncodedLen*` (`-2,593`), `ParseProst*` (`-2,495`), `SpqrSendDrop*+MsgEncode*` (`-2,413`), `LinkExtSpqrSend*` (`-1,624`), `HandshakeDecryptPrekeyPrev*` (`-1,224`) |
| `Spqr/` | 40 | `+0 / -15` | **-7,970** | `Kdf*` (`-2,513`, 6 rm), `StatesIntoPb*` (`-2,256`, 7 rm), `KdfHmac*` (`-1,559`), `ProtoVarint*` (`-1,263`, 2 rm), `Varint` (`-845`), `ProtoEncodedLen*` (`-206`) |
| `Crypto/` | 25 | `+0 / -8` | **-5,506** | `Curve25519/Edwards*` (`-3,603` / `-42.5%`, 7 rm), `Sha2` (`-929`, `HaclUpdate+Aux` `-52%`, `Compress256` `-125`), `Curve25519` field/scalar (`-749`, `Field51Pow` `-112`), `MlKem/ConstantTimeSelect` (`-259` / `-31.4%`) |
| `Protocol/` | 27 | `+0 / -11` | **-3,770** | `SessionEncode3..4*` (`-2,604` / `-48.4%`, 7 rm), `CryptoHkdf*` (`-1,227` / `-30.8%`, 4 rm), `DoubleRatchet2*` error paths (`-228`), `CodecsEncodedLen` (`-183`), `CoreCurve` (`-24`) |
| `Runtime/` | 4 | `+0 / -0` | **-1,294** | `Utf8Core` (`-65.6%`), `MemcmpStrlen` (`-41.4%`), `Utf8Time` (`-24.2%`) |
| `Wire/` | 2 | `+0 / -0` | **-456** | `Prost` (`-257`, 4/5 fns on VDec), `BytesReserve` (`-199`, `-31%` compile time) |
| **Total `LibsignalBinary/Proofs/`** | **182** | **`+0 / -54`** | **-41,584** | `+93` LOC in `lakefile.lean` (`-41,491` net `.lean` incl. `lakefile.lean`), `38` active VDec targets in `Build/decompile.toml` |

## Current VDec Lifting Limitations

1. **`SIMD LD1/LD1R` (`10` atoms, `67,549` insns, `55%` of unlifted insns)**: Blocks all ML-KEM / SHA-3 NEON kernels (`Crypto/MlKem/`, `~232k` LOC).
2. **`Ldst64Lo12` reloc on `LdrSimd` (`8` atoms, `10,144` insns)**: Blocks `decrypt_prekey`, `ratchet_decrypt`, `spqr::encoding`, `decode_state`, and `Protocol` wire codecs.
3. **Large / stack-clash frames (`13` atoms, `10,391` insns)**: Blocks `spqr::v1::chunked::States::{recv,from_pb}` (`Spqr/StatesFromPbArm*`, `38.4k` LOC), `handshake`, `ratchet`.
4. **Tail `jump26` with non-empty allocas (`18` atoms, `7,137` insns)**: Blocks `cli::run` and remaining tail-calling functions.
5. **Non-page `Adr` (`2` atoms, `4,052` insns)** & **`cannot materialize savedCallee X26` (`9` atoms, `3,834` insns)**: Blocks `spqr::send`, `spqr::into_pb`, `main`.
6. **Known ergonomic limitations**:
   - `arm64-decompile --shards N` emits invalid `public import .GeneratedLean...` when `base_dir` has a leading dot (`../../../.GeneratedLean`; workaround: unsharded).
   - `sretSyms` / `symSigs` gap on `MontgomeryPoint::to_edwards` (`x8` `sret` callee calls).
   - `DoubleRatchet2*` mid-function Carbon coupling (`PoolAllocRatchet*`), `materialize_uninit` for Rust enum stack padding (worked around locally via `IRReachesMat`), and `Term.unreachable` for `noreturn_callees`.
   - `VDec.Lift.CalleeAbiEnv.call26_ok` quantifies over all call offsets per `symId` without passing `off` to `callees.hasCall` (blocked `BytesMut::reserve_inner` where unreachable cold panic sites omit `veneerAt = none` hypotheses in `WireBytesPlacement`).
