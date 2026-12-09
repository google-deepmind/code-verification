# `LibsignalBinary/Proofs` — Machine-Code Proofs, VDec Integration, and Clone Transfer

Untrusted ARM64 machine-code and pure mathematical proofs for `libsignal` v0.105.4 (`libsignal-cli.elf`). Nothing under `LibsignalBinary/Proofs/` is trusted; Lean checks every proof using only its three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Layout

- **ARM64 machine-code proofs:** `Cli/`, `Protocol/`, `Spqr/`, `Crypto/` (`Aes/`, `Curve25519/`, `Hmac/`, `MlKem/`, `Sha2/`), `Wire/`, `Runtime/`, plus top-level ELF linking and carving (`CliElfProof.lean`, `CliElfCarve.lean`, `CliElfSymtab.lean`, `ExecveLink.lean`, `Link.lean`, `LinkBase.lean`, `LinkSpec.lean`).
- **Pure mathematical and protocol proofs:** `SpqrV1/`, `SpqrV1Sync/`, `HookDischarge/`, `CryptoGames/`, `E2E/`, `SignalSession/`, `TripleRatchet/`, `ConsumeMessageKey/`, `RecordCodecs/`, `PeakBudget/`, `SpecLemmas/`.
- **Build configuration:** [`Build/decompile.toml`](Build/decompile.toml) (declarative targets for out-of-source VDec lifting).

## Out-of-Source VDec Pipeline

1. [`Build/decompile.toml`](Build/decompile.toml) lists the compiled functions lifted via `arm64-decompile` (154 active `[[fn]]` entries).
2. `lakefile.lean` (`ensureDecompiles`) runs `arm64-decompile --config LibsignalBinary/Proofs/Build/decompile.toml` to generate `.GeneratedLean/GeneratedLean/VDec/*Decomp.lean` out of source and exposes them under `lean_lib GeneratedLean` (zero committed generated files).
3. **Encapsulation invariant:** Every proof module begins with `module` and imports `GeneratedLean.VDec.*` via private `import` only (never `public import GeneratedLean.VDec.*`, never `import all`, never file-wide `@[expose]`). Theorem-exporting modules likewise keep `ProofLib.VDec.*` private; exported `AbiCallOk` signatures match hand-written separation-logic proofs.

## Proof Patterns

### VDec `LowIR` / `MProg` / `StateRW` Proofs

- **Entry bridge:** Use `liftFnAtom_abi_sound_withMaxCalleeStack` with `irFnOk_abi{1..5}` (or `IRFnOkAlloca` for stack-alloca callees, or `VDec.Extract.Bridge` / `StateBridge` for pure/read-write leaves) to discharge `AbiCallOk` from the lifted IR (`<fn>IR`).
- **Uninitialized stack padding in Rust enums:** When a lifted enum copies padding bytes from stack allocas (`ptsToUninit` reads), use `liftFnAtom_abi_sret_sound_alloca1_mat160` (`Spqr/StatesIntoPbBranchHelpers.lean`) to materialize padding.
- **Long straight-line `StateRW` `do`-blocks** (e.g. `Crypto/Curve25519/ScalarRecode.lean`): Define `bind_some` / `headD_singleton` via `:= Eq.symm (Eq.symm rfl)` rather than `:= rfl` so Lean's kernel avoids unfolding deeply nested `Option.bind` reductions during definitional equality checks.
- **Arithmetic-heavy straight-line blocks** (e.g. `Crypto/Curve25519/Scalar52Mont.lean`): Bind pure arithmetic intermediates opaquely (`wpOps_pure_bind64`) to keep goal terms small within default `maxHeartbeats`.
- **Repeated uniform blocks** (e.g. `Crypto/MlKem/ConstantTimeSelect.lean`): Match the lifted IR block array against a parameterized template by `decide`, then close iterations by `Nat` induction.
- **Large multi-phase functions:** Split into `IRReachesExit` phase lemmas with explicit `sep_perm` framing (`ir_enter`, `ir_steps`, `ir_call`, `ir_open_inv`, `ir_sep_rw`) and keep each leaf file concise so elaboration stays within memory limits. Avoid `beq_iff_eq.mp` on `BitVec 64` (prefer `LawfulBEq.eq_of_beq` or `bv_omega`).

### Cross-Crate Clone Transfer (`LinkPlacement` Rebinding)

- `arm64-decompile --plan` identifies monomorphized Rust functions whose `.bin` bytes and relocation tables match identically across crates (`libsignal-cli`, `spqr`, `libsignal-protocol`, `curve25519-dalek`).
- Narrow the canonical proof to accept a minimal single-atom or small-context hypothesis rather than a full crate `LoadedCtx`, then transport `CodeAtomLoaded` across placements via `rebindPlAtoms` / `rebindPlSym` (or `Cli.ParseProstVarint1.codeAtomLoaded_rebindAtoms`).
- When Rust monomorphizes a cold path differently across crates (shifting branch displacements), raw `CodeAtomLoaded` rebinding does not apply; collapse those duplicates via VDec IR lifting instead.
