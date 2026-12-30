# `LibsignalBinary/Proofs` — Machine-Code Proofs, VDec Integration, and Clone Transfer

Untrusted ARM64 machine-code and pure mathematical proofs for `libsignal` v0.105.4 (`libsignal-cli.elf`). Nothing under `LibsignalBinary/Proofs/` is trusted; Lean checks every proof using only its three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Layout

- **ARM64 machine-code proofs:** `Cli/`, `Protocol/`, `Spqr/`, `Crypto/` (`Aes/`, `Curve25519/`, `Hmac/`, `MlKem/`, `Sha2/`), `Wire/`, `Runtime/`, plus top-level ELF linking and carving (`CliElfProof.lean`, `CliElfCarve.lean`, `CliElfSymtab.lean`, `ExecveLink.lean`, `Link.lean`, `LinkBase.lean`, `LinkSpec.lean`).
- **Pure mathematical and protocol proofs:** `SpqrV1/`, `SpqrV1Sync/`, `HookDischarge/`, `CryptoGames/`, `E2E/`, `SignalSession/`, `TripleRatchet/`, `ConsumeMessageKey/`, `RecordCodecs/`, `PeakBudget/`, `SpecLemmas/`.
- **Build configuration:** [`Build/decompile.toml`](Build/decompile.toml) (declarative targets for out-of-source VDec lifting).

## Out-of-Source VDec Pipeline

1. [`Build/decompile.toml`](Build/decompile.toml) and per-subsystem companion configs (`Build/decompile_{mlkem,crypto,protocol,spqr,cli}.toml`) list compiled functions lifted via `arm64-decompile`.
2. `lakefile.lean` (`ensureDecompiles`) runs `arm64-decompile` on each existing config containing `[[fn]]` entries to generate `.GeneratedLean/GeneratedLean/VDec/*Decomp.lean` out of source under `lean_lib GeneratedLean` (zero committed generated files). Each companion worktree appends new V5 `[[fn]]` targets exclusively to its own `Build/decompile_<slice>.toml` for zero merge conflicts.
3. **Encapsulation invariant:** Every proof module begins with `module` and imports `GeneratedLean.VDec.*` and `ProofLib.Arm64.V5` via private `import` only (never `public import GeneratedLean.VDec.*`, never `import all`, never file-wide `@[expose]`). Exported `public theorem` / `public def` signatures stay verbatim so downstream proofs and contracts remain stable.

## ProofLib V5 (`v0.92.0`) Rewrite Conventions

- **Lifting config (`v4_atom_bridge = true`):** Use `v4_atom_bridge = true`, `v4_no_tpidr = true`, `v4_emit_with = true`, `v4_l2 = true` (plus `v4_dead_offsets = [...]` for cold panic blocks; `v0.92.0` auto-emits `*_lowerSoundWith_liveVeneers` when dead offsets are present, supports `.adrGotPage` via `gotPairs`, `Op.callInd` with `x8` `sret`, and Tier-1 `FuncM.isaRaw`).
- **Tier selection:** Use Tier-1 `BufReaches` (`bufWitness_intro` with explicit `(hLe := ProofLib.Core.V5.instBufRawLeEmpty _)` or `arm64BufRawSem` / `(raw := ProofLib.Core.V5.BufRawSem.empty)`) for pure/no-call or `FuncM.isaRaw` SIMD leaves (`Crypto/MlKem`, `Crypto/Curve25519`, varint loops). Use Tier-0 `wpBlockTerm` (`prog_enter`, `prog_steps_block`, `prog_ext_call!`, `prog_ind_call!`, `abiCallOk_of_midFn_ext`) for call-heavy / allocator / Rust enum functions.
- **v0.92.0 stepping notes:** `prog_steps_block` stops at `Term.br`/`Term.condBr` block boundaries when started inside non-empty `wpOps` (add `prog_enter; prog_steps_block` to cross trampolines); void `prog_ext_call! => _` auto-reduces `[] ++ env`; `wpOp .load` is wrapped in `uninitBupd` (use `ProofLib.V4.uninitBupd_intro` / mixed-uninit automation for Rust enum padding copies).
- **Memory & speed hygiene (`<= 16 GiB` RSS):** Keep any custom `*L2*` definitions as `private def` (never `abbrev`); always use `decide +kernel` (never bare `decide`, never `native_decide`/`bv_decide`); avoid bare `simp` over large `*HintsTail` or raw `Prog` lists; keep new leaf files concise (`~600` LOC soft guideline) and verify `python3 scripts/check_proof_setup.py --paths <file>` + `lean-ide axioms`.

## Proof Patterns

### Cross-Crate Clone Transfer (`LinkPlacement` Rebinding)

- `arm64-decompile --plan` identifies monomorphized Rust functions whose `.bin` bytes and relocation tables match identically across crates (`libsignal-cli`, `spqr`, `libsignal-protocol`, `curve25519-dalek`).
- Narrow the canonical proof to accept a minimal single-atom or small-context hypothesis rather than a full crate `LoadedCtx`, then transport `CodeAtomLoaded` across placements via `rebindPlAtoms` / `rebindPlSym` (or `Cli.ParseProstVarint1.codeAtomLoaded_rebindAtoms`).
- When Rust monomorphizes a cold path differently across crates (shifting branch displacements), raw `CodeAtomLoaded` rebinding does not apply; collapse those duplicates via VDec IR lifting instead.

### Adopting `asm-verify` `VerifiedLibraries.*`

- Prefer `VerifiedLibraries.{Musl,MuslRust,Mallocng,RustStd}.Proofs.*` over local VDec proofs whenever a stdlib/runtime/allocator/formatting/syscall atom matches bytes & relocations (`CodeAtomLoaded.retag0 (hbytes := rfl)` / `RODataAtomLoaded.retag0` + `pullPlacement0` from `ProofLib.Arm64.Object.PlacementTransport` bridge duplicate `RuntimeAtoms` / `PanicHookAtoms` / crate COMDAT-twin IDs without editing `runtime.toml` or `panic_hook.toml`).
- Leaf proofs should import specific `VerifiedLibraries.*.Proofs.*` modules privately (avoiding the 260-import `VerifiedLibraries.RustStd` umbrella). When retiring a local VDec proof, prune its zero-reference `[[fn]]` entry from `Build/decompile*.toml`.
