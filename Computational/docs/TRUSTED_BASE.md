# The Trusted Base of the Computational Security Theorems

Lean's kernel checks every proof in this repository. To trust a theorem, you inspect its
**statement** and the **definitions** that statement unfolds, and you trust the shared foundations
and tools. You never need to read a proof. This document defines the three tiers of that trusted
computing base (TCB), explains how to reproduce the closure and axiom audits, and lists every human
review obligation. Start with [`README.md`](README.md) if you have not read it.

All **ten computational theorems** in `Computational/Theorems/` are proved unconditionally
(`0 sorry`, standard Lean 4 kernel axioms `std3` = `propext`, `Classical.choice`, `Quot.sound`
only) in reduction-free Word-RAM form:

- [`Computational/Theorems/Lemmas.lean`](../Theorems/Lemmas.lean) (default Lake library):
  - `L1` (`SignalPqxdh.Security.headlineδ`): model-level PQXDH correctness, one-key RO-HKDF key
    indistinguishability, and one-key first-message privacy/authentication
    ([`Pqxdh/Security/ReadableHeadline.lean`](../Specifications/Pqxdh/Security/ReadableHeadline.lean)).
  - `L2` (`CryptoVerification.E2E.session_secure`): single-session Double Ratchet + SPQR V1
    security at fixed `(idA, idB, s)` under honest uniform SPQR send coins
    ([`Session/ReadableHeadline.lean`](../Specifications/Session/ReadableHeadline.lean)).
  - `L3` (`CryptoVerification.E2E.model_secure_abstract`): multi-session composition in both the
    standard model (Clause 1) and shared random-oracle HKDF model (Clause 2)
    ([`Composition/ReadableHeadline.lean`](../Specifications/Composition/ReadableHeadline.lean)).
  - `KyberDelta` (`CryptoVerification.E2E.kyber1024_kem_delta_correct`): concrete Round-3
    Kyber-1024 `(1568B, 3168B)` key validity and `δ_kem = ε + 2^-112` under `KyberNoiseGap ε`
    ([`LibsignalCli/Kyber1024Delta.lean`](../Specifications/LibsignalCli/Kyber1024Delta.lean)).
- [`Computational/Theorems/Main.lean`](../Theorems/Main.lean) (`CliElfLib`, built on the
  SHA-256-pinned `libsignal-cli` ELF binary):
  - `L4` (`CryptoVerification.SignalSession.libsignal_cli_pq_binary_correct`): whole-process AArch64
    ELF refinement on PQXDH directories
    ([`CliBinaryPq.lean`](../../LibsignalBinary/Specifications/SignalSession/CliBinaryPq.lean)).
  - `Main` (`CryptoVerification.LibsignalCli.libsignal_cli_pq_secure_standard_model`): end-to-end
    `keygen`-backed ELF security in the standard model plus `CliProcessWellBehaved`
    ([`LibsignalCli/ReadableHeadlines.lean`](../Specifications/LibsignalCli/ReadableHeadlines.lean)).
  - `MainRO` (`CryptoVerification.LibsignalCli.libsignal_cli_pq_secure_random_oracle_hkdf`):
    end-to-end `keygen`-backed ELF security under shared lazy RO HKDF ([DEV-CLI16](DEVIATIONS.md#dev-cli16))
    plus `CliProcessWellBehaved`
    ([`LibsignalCli/ReadableHeadlines.lean`](../Specifications/LibsignalCli/ReadableHeadlines.lean)).
  - `MainHndl` (`CryptoVerification.LibsignalCli.libsignal_cli_pq_secure_post_quantum_hndl`):
    end-to-end `keygen`-backed ELF post-quantum HNDL security (`-D KEM`, standard model, zero ROM,
    zero X25519/XEdDSA/CKA hardness assumptions, `.revealDhSecrets` enabled; **Forward Secrecy
    only** — `cliDrvSMKeygenHndlM` refuses non-`corr` SM queries once `gs.tL.isSome`, so no PCS or
    post-compromise continuation, unlike Theorems 2a–2b) plus `CliProcessWellBehaved`
    ([`LibsignalCli/ReadableHeadlines.lean`](../Specifications/LibsignalCli/ReadableHeadlines.lean)).
  - `BenchmarkC1` (`libsignal_cli_pq_benchmark_clause1`) and `BenchmarkC2`
    (`libsignal_cli_pq_benchmark_clause2`): concrete `T_A = 2^64` `Assumptions → ConcreteCliGuarantee`
    benchmark corollaries
    ([`LibsignalCli/ConcreteBenchmark.lean`](../Specifications/LibsignalCli/ConcreteBenchmark.lean)).

Each theorem file states propositions defined under `Computational/Specifications/` (and, for
`L4`, `LibsignalBinary/Specifications/SignalSession/`) and delegates each proof to a theorem in
`Computational/Proofs/`. Enforcement is mechanical:
- [`Computational/scripts/check_computational_deps.py`](../scripts/check_computational_deps.py)
  checks that specification files never import proofs/theorems/tests and that theorem files contain
  no extra declarations.
- `scripts/check_dsl_free_closure.py` and
  `scripts/check_spec_imports.py` verify that no
  specification file imports `ReductionDsl/` or `Proofs/`.
- [`scripts/TrustedClosure.lean`](../../scripts/TrustedClosure.lean) (via
  [`scripts/trusted-closure.sh`](../../scripts/trusted-closure.sh)) checks that no headline's
  transitive definition closure unfolds any constant from `Proofs/`, reports exact kernel axioms,
  and computes per-module trust banners across the **13 banner headlines** in
  [`scripts/trust_banner_headlines.txt`](../../scripts/trust_banner_headlines.txt) (the 10
  computational theorems above plus the 3 `CliElfLib` symbolic headlines `real_prims_admissible`,
  `comp_refines_cli`, and `signal_session_secure`).
- [`comparator/run.sh`](../../comparator/run.sh) independently replays every headline in a fresh
  Lean kernel against the challenge statements in `comparator/`, enforcing `std3`-only axioms.

Proof-internal intermediate representations (`Computational/Proofs/IntermediateSpecs/ReductionDsl/`,
`HeadlineRAM.lean`, legacy headline shims, and `Computational/Proofs/LegacySpec/`) live
under `Computational/Proofs/` and contribute `0` definitions to every headline closure.

Abbreviations: ACD19 = Alwen, Coretti, Dodis (ePrint 2018/1037, 2020-02-21); SM = secure messaging;
CKA = continuous key agreement; FS-AEAD = forward-secure AEAD; PRF-PRNG = ACD19 §4.3 root KDF;
OT-CCA = one-time chosen-ciphertext security; `T` = Tier-1 statement files (`defaultStatementFiles`);
`std3` = `propext`, `Classical.choice`, `Quot.sound`.

---

## 1. The Three Tiers and How to Reproduce the Audit

The trusted base divides into three tiers:

| Tier | What it covers | Do you read it? |
|---|---|---|
| **Tier 1 (`T` + theorem files)** | The 35 statement files (`defaultStatementFiles` in [`scripts/TrustedClosure.lean`](../../scripts/TrustedClosure.lean)) plus `Lemmas.lean` and `Main.lean` | Yes, in full |
| **Tier 2 (`repo`)** | Definitions from this repository outside `T` that `T` unfolds (`0` files from `Proofs/`, `0` from `ReductionDsl/`) | Yes, the unfolded definitions |
| **Tier 3a (`asm-verify`)** | AArch64 ISA semantics, ELF process loader, and syscall models under `Arm64/Trusted/` (`0` files for `Lemmas.lean`; ELF theorems only) | No (shared verification engine) |
| **Tier 3b (`generated`)** | Generated `GeneratedLean.*` code | **Empty (`0` files, `0` constants, `0` lines)** |
| **Tier 3c (`foundations`)** | Lean 4 core, Mathlib, VCVio, and `std3` axioms (`propext`, `Classical.choice`, `Quot.sound`) | No (shared libraries & kernel) |
| **Untrusted (`Proofs/`, `Tests/`)** | All proofs, intermediate DSL/RAM specs, and non-unfolded declarations (`> 1.4M` lines) | No (checked by Lean) |

Tier 3b (`GeneratedLean.*`) is empty across every headline closure: all binary headlines execute
directly on `cliElfBytes` under hook-free `Program.pureMem` (§5), and all extracted-object modules
live strictly on proof import paths.

### Baseline Closure Measurements

[`scripts/TrustedClosure.lean`](../../scripts/TrustedClosure.lean) walks each headline's **type**
transitively through definitions, abbreviations, instances, structures, and inductives without
unfolding proof bodies (`thmInfo` or `Prop`-valued proofs). "Code lines" exclude blank lines and
comments; "Lines (with docs)" union the source ranges of unfolded declarations (for Tier 1, whole
files).

The table below shows representative closure sizes measured from compiled `.olean` artifacts on
the core model and binary theorems (`0` `Proofs/` and `0` `ReductionDsl/`):

| Scope | Constants reached | Tier 1 (`T`) | Tier 2 (`repo`) | Tier 3a (`asm-verify`) | Tier 3b (`generated`) | Axioms |
|---|---:|---:|---:|---:|---:|---|
| `L1` (`headlineδ`) | 4,060 | 2,858 lines | 1,289 lines | 0 | 0 | `std3` |
| `L2` (`session_secure`) | 6,163 | 913 lines | 7,320 lines | 0 | 0 | `std3` |
| `L3` (`model_secure_abstract`) | 7,230 | 3,075 lines | 8,383 lines | 0 | 0 | `std3` |
| `KyberDelta` | 3,294 | 395 code lines | 967 code lines | 0 | 0 | `std3` |
| `L4` (`libsignal_cli_pq_binary_correct`) | 5,565 | 1,042 code lines | 5,344 code lines | 6,726 code lines | 0 | `std3` |
| `Main` (binary security, standard model) | 10,749 | 1,534 lines | 11,254 lines | 16,603 lines | 0 | `std3` |
| `MainHndl` (binary PQ-HNDL security) | 10,796 | 1,632 lines | 11,350 lines | 16,603 lines | 0 | `std3` |
| **13-headline banner union** | 16,062 | 4,744 code / 8,437 total (`35` files) | 15,851 code / 20,031 total (`156` files) | 13,590 code / 16,603 total (`75` files) | 0 | `std3` |

Exact counts for the current 35-file `T` and 13-headline banner set are regenerated directly from
compiled `.olean`s by `scripts/trusted-closure.sh` (commands below). Note that `TrustedClosure`
unfolds `Decidable` instance bodies in Tier 2; those never require auditing because a `Decidable p`
value is correct by its type.

**Import closure versus trusted closure.** Always quote the trusted closure, not the module import
closure: imported files often contain definitions used only by other layers (for example,
`LibsignalTripleRatchet.lean` has 729 lines, of which only the 23-line `SpqrModel` interface enters
the default headline closure).

### Reproducing the Trusted Closure and Axiom Audit

After building the default library and `CliElfLib` (see [`README.md`](../../README.md)):

```bash
# 1. Build default library and the SHA-256-pinned stock `rust-lld` CLI ELF library (`CliElfLib`):
lake exe cache get
ulimit -S -s 524288
export LAKE_RESTORE_ARTIFACTS=true
export LEAN_NUM_THREADS=8   # ~1 worker per 4 GiB of free RAM
lake build
./scripts/cli-elf-stock --stdbin --build
./scripts/cli-elf-stock --stdbin --verify-pin --lean-mod LibsignalBinary/Specifications/SignalSession/CliElf.lean
lake build CliElfLib

# 2. Default computational headlines (`L1`, `L2`, `L3`, `KyberDelta` in `Lemmas.lean`):
./scripts/trusted-closure.sh --out-dir /tmp/closure-default

# 3. All 13 banner theorems (10 computational + 3 symbolic ELF headlines):
./scripts/trusted-closure.sh --headlines-file scripts/trust_banner_headlines.txt --out-dir /tmp/closure-banners

# 4. All 15 symbolic headlines (`Symbolic/Theorems/` and `Symbolic/Tests/ExternWitness.lean`):
./scripts/trusted-closure.sh --symbolic --out-dir /tmp/closure-symbolic

# 5. Any single theorem (e.g. the untrusted model-run corollary `libsignalCliPqSecure_holds`):
./scripts/trusted-closure.sh --out-dir /tmp/closure-model-run \
  --headline libsignal_cli_pq_secure:CryptoVerification.E2E.libsignalCliPqSecure_holds:Computational.Proofs.LibsignalCli.HeadlinePqCliClosed
```

Each run exits `1` if Rule 5 is violated (any definition from a proof tree unfolded in a headline)
and emits `trusted_closure.md` (tier counts and exact kernel axioms), `trusted_closure.csv` (one
row per reached constant), and `trusted_banners.csv` (per-module `B1`–`B4` banner classification
and exact `trusted_names` lists). Run [`comparator/run.sh`](../../comparator/run.sh) to replay every
headline from scratch in a fresh Lean kernel against `comparator/`.

---

## 2. Tier 1: The Statement Files (`T`)

`defaultStatementFiles` in [`scripts/TrustedClosure.lean`](../../scripts/TrustedClosure.lean)
lists the 35 Tier-1 statement files. Read them in this order:

### PQXDH and Lemma 1 (`7` files)

| File | Defines |
|---|---|
| `LibsignalBinary/Specifications/SignalPqxdh/Model.lean` | Pure PQXDH handshake and 5-step first-message key schedule (`Primitives`, `WellFormedPrimitivesδ`, `initiate`, `accept`, `PqxdhCorrect`), unclamped prime-order-`ℓ` DDH predicate `isValidDhTripleRef`, and first-message MAC input ([DEV-PQ31](DEVIATIONS.md#dev-pq31)) |
| `Computational/Specifications/Assumptions/Assumptions.lean` | Lemma 1's three cryptographic assumptions: `GapDhWithSign` ([DEV-PQ17](DEVIATIONS.md#dev-pq17)), `KemShCr`, and `GapSigEufCma`, plus primitive/DDH query budgets |
| `Computational/Specifications/Pqxdh/Game.lean` | Multi-user `KeyInd` oracle game, `Setup`, `QueryBudget`, and classical freshness predicates (note standalone Lemma 1 uses `resolveSigPk` [DEV-PQ33](DEVIATIONS.md#dev-pq33), while Lemma 3 and Theorems 2a–2c reject `pow8`-twins [DEV-C15](DEVIATIONS.md#dev-c15)) |
| `Computational/Specifications/Pqxdh/Bound.lean` | Closed-form bounds `pqxdhKeyIndBound`, active-count `pqxdhKeyIndBoundActive`, and KEM decapsulation-failure terms (`kemDecapsFailureTerm`, `kemDecapsFailureTermActive`) |
| `Computational/Specifications/Pqxdh/Security/Auth/Game.lean` | One-key first-message `Auth` game (`Auth1KeyAdvantage`), key-schedule/AEAD assumptions (`AeadIndCpa`, `PrfHmac`, `PrfChainKey`, `PrfMsgKeys`), epoch-1 `RootKdfRO`, and `pqxdhAuthBound` ([DEV-C5](DEVIATIONS.md#dev-c5)) |
| `Computational/Specifications/Pqxdh/Security/HeadlineClean.lean` | Internal Word-RAM Lemma 1 statement (`PqxdhCorrectAndSecure`, `PqxdhScenario`) |
| `Computational/Specifications/Pqxdh/Security/ReadableHeadline.lean` | Lemma 1's statements (`PqxdhCorrectReadable`, `PqxdhKeyIndReadable`, `PqxdhAuthReadable`) |

### Single-Session Double Ratchet + SPQR V1 and Lemma 2 (`3` files)

| File | Defines |
|---|---|
| `Computational/Specifications/Session/PrimOracle.lean` | Session primitive oracle `sessPrimSpec` / `sessPrimImpl` (symmetric, group, SPQR, curve, and point codecs) |
| `Computational/Specifications/Session/HeadlineClean.lean` | Internal Word-RAM Lemma 2 statement (`SessionSecure`, `SessionScenario`) |
| `Computational/Specifications/Session/ReadableHeadline.lean` | Lemma 2's statement (`SessionSecureReadable`) with honest uniform SPQR send coins (`SMHonestSendCoins`) and `2 * q * δ_spqr` ([DEV-KFF1](DEVIATIONS.md#dev-kff1), [DEV-SPQR6](DEVIATIONS.md#dev-spqr6)) |

### Multi-Session Composition and Lemma 3 (`4` files)

| File | Defines |
|---|---|
| `Computational/Specifications/Game/GenericGame.lean` | Generic composed game `composedExp` / `ComposedAdvantage` over `ComposedIface` |
| `Computational/Specifications/Game/ModelIface.lean` | Multi-session model interface `modelIface` and `ModelHonestSendCoins` |
| `Computational/Specifications/Composition/HeadlineClean.lean` | Internal Word-RAM Lemma 3 statement (`ModelSecure`, `CompositionScenario`) |
| `Computational/Specifications/Composition/ReadableHeadline.lean` | Lemma 3's statements: `ModelSecureStandardModelReadable` (Clause 1) and `ModelSecureRandomOracleReadable` (Clause 2, [DEV-CLI16](DEVIATIONS.md#dev-cli16)) |

### Concrete Kyber-1024 Correctness (`1` file)

| File | Defines |
|---|---|
| `Computational/Specifications/LibsignalCli/Kyber1024Delta.lean` | `Kyber1024KemDeltaCorrect`: Round-3 Kyber-1024 `(1568B, 3168B)` key validity and `δ_kem = ε + 2^-112` under `KyberNoiseGap ε` ([DEV-PQ21](DEVIATIONS.md#dev-pq21)) |

### Compiled `libsignal-cli` ELF Binary, Lemma 4, Theorems 2a–2c, and Benchmarks (`20` files)

The `keygen`-backed security statements (`ReadableCommon.lean`, `ReadableHeadlines.lean`,
`ConcreteBenchmark.lean`, `HeadlineKeygenClean.lean`, `ConcreteProfiles.lean`, `StatementPqKeygen.lean`,
`StatementPqKeygenHndl.lean`)
do **not** import Lemma 4's directory/protobuf refinement files (`CliBinaryPq.lean`, `PqDir.lean`,
`PqDirNoMatch.lean`, `RecordCodecs/Proto.lean`).

| Files | Define |
|---|---|
| `LibsignalBinary/Specifications/LibsignalE2E/{State,PqxdhInputs,PqxdhModelLink,PqxdhCorrectModel}.lean` | Binary session state (`binStateOf`, `shortCiphertext`), 4-field `PqxdhPrims` and `PEParams`, primitive bridge `modelPrims`, and PQXDH + SPQR V1 handshake models (`initiateState`, `recvPrekeyState`) |
| `LibsignalBinary/Specifications/SignalSession/{Run,PqDir,PqDirNoMatch}.lean` | Abstract `CliRun` interface, command-line/directory layout, `CliSpecPqxdh` (`init`/`send`/`recv` against the SPQR V1 session model, plus Clause 6 `PksmRejectedAt` deterministic rejection of malformed/untyped tag-3 pre-key messages), and `CliSpecPqxdhNoMatch` ([DEV-CLI3](DEVIATIONS.md#dev-cli3), [DEV-CLI11](DEVIATIONS.md#dev-cli11)) |
| `LibsignalBinary/Specifications/SignalSession/{CliBinaryPq,CliElf}.lean` | SHA-256-pinned ELF bytes `cliElfBytes` (`CliElf.lean`), hook-free `Program.pureMem` runner `CliRunsTo` / `cliRun`, closed primitives `realPEParams`, 5-target `SampleNTT` divergence predicate `CliReachesSampleNttStuck` ([DEV-CLI22](DEVIATIONS.md#dev-cli22)), and Lemma 4's `CliPqxdhBinaryCorrect` |
| `Computational/Specifications/Game/{StatementPq,StatementPqOomFlag,StatementPqOomGame,StatementPqKeygen,StatementPqKeygenHndl}.lean` | Monadic SM scheme `SMSchemeRM`, input-logged CLI game and `CliPqxdhFlagProb`, pre-`keygen` CLI game `cliPqExp`, directory-opaque `keygen`-backed classical CLI game `cliPqxdhExpFlaggedWithKeygen` / `SetupMatchesKeygen`, and post-quantum HNDL CLI game `cliPqxdhHndlExpFlaggedWithKeygen` / `allTestedSessionsFreshHndl` ([DEV-CLI13](DEVIATIONS.md#dev-cli13), [DEV-CLI14](DEVIATIONS.md#dev-cli14), [DEV-CLI18](DEVIATIONS.md#dev-cli18)) |
| `Computational/Specifications/LibsignalCli/{HeadlineClean,HeadlineKeygenClean,ConcreteProfiles}.lean` | Internal `keygen` and pre-`keygen` Word-RAM CLI wrappers (`CliBinaryKeygenSecure`, `CliBinaryCorrectAndSecureAnyKem`) and parametric `(t, ε) → (t', ε')` / contrapositive refutation constructors |
| `Computational/Specifications/LibsignalCli/{ReadableCommon,ReadableHeadlines,ConcreteBenchmark}.lean` | Theorems 2a–2c (`CliSecureStandardModel`, `CliSecureRandomOracleHkdf`, `CliSecurePostQuantumHndl`, `CliProcessWellBehaved`, `KeygenDeployment`) and the concrete `T_A = 2^64` benchmark corollaries (`CliBinaryBenchmarkClause1`, `CliBinaryBenchmarkClause2`, `ConcreteCliGuarantee`) |

---

## 3. Tier 2: Repository Definitions That `T` Uses

Tier 2 contains all definitions outside `T` in `Computational/Specifications/` and
`LibsignalBinary/Specifications/` unfolded by the headline statements. No module under
`Computational/Proofs/`, `LibsignalBinary/Proofs/`, or `Computational/Tests/` is unfolded by any
theorem in `Computational/Theorems/`.

### Word-RAM Machine, Complexity, and Protocol Definitions (`Computational/Specifications/`)

| Subsystem | Files | Role |
|---|---|---|
| **Word-RAM machine** | `MainSecurity/{OracleWordRAM,BitCodec,RAMCore,RAMAdversaryNative,SessionCodecs}.lean` | Unit-cost Word-RAM semantics (`evalOracleRAM`, `RAMMacros.none`), self-delimiting bit codecs, `RAMWordWindow`/`RAMWidthOK`/`ramWireMax`, native adversary classes, and session codecs |
| **Complexity classes** | `Complexity/{Machine,AdversaryClass,InSec,TwoClause,ConcreteSecurity,HeadlineConcrete}.lean` | `AddressBankCap`, `AdmissibleBudget`, parametric `inSec`, `HardnessClaim`, and `MPrim` claim constructors |
| **Assumptions** | `Assumptions/{KemCorrect,KeyInd1KeyReal,KeyInd1KeyRo,Kyber1024Correct,HndlAssumptions}.lean` | `KemDeltaCorrect`, `CryptoWellFormedPrimitivesδ`, real-HKDF and RO-HKDF one-key handshake games (`pqxdhKeyIndImpl1KeyReal`, `pqxdhKeyIndImpl1KeyRo`), `KyberNoiseGap`, and standard-model HNDL games `KemIndCca` / `HkdfPrf` |
| **PQXDH, Session, and Composition** | `Pqxdh/Security/{AbstractInSec,HndlInSec,BoundsNative,NativeCodecs}.lean`, `Session/{AbstractInSec,ComposedNative,MultiWireDefs,SpkHop2Red,SpkModelNative,StatementIdsModel}.lean`, `Session/ACD19/{Ratchet/LibsignalBoundNative,Ratchet/LibsignalSim,SM/Theorem8And12Statements}.lean`, `Composition/{AbstractInSec,HndlAbstractInSec,ModelBoundsNative}.lean`, `Game/BinaryHarnessNative.lean` (`WireRouting`, `Driver`, `Budgets`) | Primitive `InSec*` definitions (including HNDL `InSecKemIndCcaMPrim`, `InSecHkdfPrfMPrim`, `pqxdhHndlKeyIndAdvantageBoundActiveδ`, and zero-DDH `sessionHndlScalarBoundMW`), split-aware step/answer budgets, hoisted multi-slot wire OT-CCA (`InSecMultiWireOtcca`), leaked-SPK configuration `configRefuseEarlyBobCorr`, domain-separated shared lazy RO (`mprimKeyIndSharedImpl`, `KeyIndRoSoundMPrimAt`), and composed driver / wire routing (`bhMalformedPreKeyForBob`, `bhInjOK`) |
| **CLI codecs, oracles, and budgets** | `LibsignalCli/{CliBudgetsCommon,KeygenBudgets,HndlKeygenBudgets,RealUnreachedPrims}.lean` | Concrete `X25519Pt` CLI codecs, `realMathOracles` (`pow8`, unclamped `isValidDhTriple`), and split-aware `keygen` CLI step/advice/wire budgets (classical and HNDL) |

### Double Ratchet, Cryptographic Primitives, SPQR V1, and Process Models (`LibsignalBinary/Specifications/`)

Many of these definitions are shared with the symbolic proof (`LibsignalBinary/README.md`):

| Subsystem | Files | Role |
|---|---|---|
| **SM & ACD19 games** | `CryptoGames/{Party,Primitives,PRNG/Defs,SM/Game,SM/LibsignalGame,SM/Construction}.lean` | ACD19 Fig. 2, Fig. 7, Fig. 8 types, AEAD/OT-CCA syntax, and the restricted `libsignal` SM game ([DEV-LS1](DEVIATIONS.md#dev-ls1)–[DEV-LS6](DEVIATIONS.md#dev-ls6)) |
| **Session & ratchet models** | `CryptoGames/Ratchet/{LibsignalSession,LibsignalSessionSM,LibsignalSMInstance,RootKdfDefs,ChainDefs,CreateChainDefs,WireRatchetDefs}.lean` | Lean model of `libsignal`'s Double Ratchet, on-curve injection filter (`configR1OnCurve`), 32-byte effective-salt PRF, and `macForgeryProb` |
| **CKA, FS-AEAD, and wire AEAD** | `CryptoGames/CKA/{Defs,LibsignalCKA,DDHDefs}.lean`, `CryptoGames/FSAEAD/{Defs,Construction,Hybrid,HybridWith,Security}.lean`, `CryptoGames/AEAD/{WireAeadDefs,HMACDefs,HKDFDefs,CBCDefs,CBCDecDefs,EtMDefs,LibsignalAead}.lean`, `HkdfSalt.lean` | ACD19 CKA, corrected Fig. 6 FS-AEAD state types, wire OT-CCA game, and AES-256-CBC + HMAC-SHA256/8 over abstract primitives |
| **Concrete standard primitives** | `CryptoGames/AEAD/Aes256.lean`, `Hash/{Sha512,Keccak}.lean`, `DH/{X25519,X25519Group}.lean`, `KEM/{MlKem,Kyber1024KeyGen}.lean`, `Curve25519.lean` | FIPS 197 AES-256, FIPS 180-4 SHA-512, FIPS 202 Keccak/SHA-3/SHAKE, RFC 7748 X25519 and prime-order x-only subgroup `X25519Pt`, Round-3 Kyber-1024, FIPS 203 ML-KEM-768 + `SampleNTT` termination predicates, and Curve25519/Ed25519 arithmetic (`EdPoint`) |
| **Wire codecs & SPQR V1** | `LibsignalSignalMessage.lean`, `LibsignalTripleRatchet.lean`, `LibsignalTripleRatchetRepr.lean`, `LibsignalAesCbc.lean`, `LibsignalE2E/{SchemeModel,StateXModel,PqxdhSessionModel}.lean`, `LibsignalSpqrV1/*`, `RecordCodecs/Proto.lean`, `SignalSession/PksmParse.lean` | `SignalMessage` wire format and `protoSignalCodec`, `PreKeySignalMessage::try_from` total parse spec (`pksmParse`, `pkToE?`), `SpqrModel` interface, `uuidTryParse`, `spqr` 1.6.0 model and `MlKem.CorrectWith`, `ReachablePqxdhSession`, and protobuf record encoders (note `RecordCodecs/Proto.lean` is unfolded by `L4`, not by Theorems 2a–2c) |
| **CLI process model (`CliElfLib` only)** | `SignalSession/{Process,CliProcess,CliRun,SmDir}.lean` | Process inputs (`8 MiB` stack, `AT_SECURE = 0`, `AT_HWCAP = 0x2319fb`, `AT_HWCAP2 = 0`, `AT_RANDOM = 0^16`), `OutcomeMatchesProcess` (`stderr = []` on normal exit; `stdout = []` and `stderr ∈ cliAbortStderrBanners` on `SIGABRT`), `CliHooks` (symbolic ELF headlines), and `partyAddress` / `textBytes` |

Modules holding legacy hook definitions (`HooksCommon.lean`, `HooksMallocng.lean`,
`PqxdhHooksCommon.lean`, `LibsignalHmac.lean`, `EffSalt.lean`, `KemFailFind.lean`, `TokenNames.lean`,
`RustHeap/Vec.lean`) have `0` unfolded definitions in any headline closure (**Checked by Lean.**).

### Trust Banners in Lean Files

Every Lean file on the import path of the 13 banner theorems in
[`scripts/trust_banner_headlines.txt`](../../scripts/trust_banner_headlines.txt) (outside proof
trees and non-theorem `Symbolic/` specs) begins its module docstring with one of four banners
checked against `trusted_banners.csv` by `scripts/check_docs.py`:

| Banner | Meaning |
|---|---|
| **Trusted: the statement.** | A Tier-1 statement file (`T`) |
| **Trusted: definitions used by the statement.** | Every definition in the file is in the closure; its theorems are checked by Lean |
| **Trusted in part.** | Only the listed definitions (or those listed below / in `trusted_banners.csv`) are in the closure; the rest is checked by Lean |
| **Checked by Lean.** | No headline unfolds any definition from the file |

#### Full Name Lists for Banners Pointing Here

When a **Trusted in part.** file unfolds too many declarations to list inline, its banner points
here (`trusted_banners.csv` records the complete machine-generated list for every module):

| File | Unfolded definitions (`trusted_names`) |
|---|---|
| `LibsignalBinary/Specifications/CryptoGames/AEAD/WireAeadDefs.lean` | `WireAEAD`, `WireAdversary`, `WireCodec`, `WireState`, `idealEnc`, `libsignalReceiveWire`, `libsignalWireAead`, `wireDecrypt`, `wireEncode`, `wireEncrypt`, `wireOtccaAdvantage`, `wireOtccaGame`, `wireSpec` (13 of 14; `toWireEnc` excluded) |
| `LibsignalBinary/Specifications/CryptoGames/Ratchet/LibsignalSMInstance.lean` | `LibsignalCiphertextWithSalt32`, `LibsignalMsgPublicPart`, `Salt32`, `X25519RealizesDh`, `configR1OnCurve`, `dummyKey`, `lChainPRG`, `lSaltPRF32`, `lWire`, `macForgeryProb`, `ratchetKeyAdmissible`, `vec32` (12 of 33) |
| `Computational/Specifications/MainSecurity/OracleWordRAM.lean` | `Fits`, `RAMBinOp`, `RAMBinOp.eval`, `RAMCond`, `RAMInstr`, `RAMProgram`, `natFieldBits`, `ramInstrBits`, `ramProgramBits`, `RAMData`, `RAMData.{set, zero}`, `wordsFor`, `packBitsAux`, `packBits`, `wordBits`, `unpackWords`, `writeWords`, `RAMCfg`, `RAMStep`, `RAMMacros`, `RAMMacros.none`, `ramLiftCoins`, `ramStep`, `ramInstrPreCost`, `ramStepWithin`, `ramRunWithin`, `RAMSnapshot`, `RAMSnapshot.empty`, `ramLoad`, `ramRunPhase`, `evalOracleRAM`, `evalRAMPhase` (33 of 75; legacy transducer definitions excluded) |
| `Computational/Specifications/Assumptions/HndlAssumptions.lean` | `HkdfPrf`, `HkdfPrfAdv`, `HkdfPrfAdv.Bounded`, `HkdfPrfQuery`, `HkdfPrfQuery.buildIkm`, `KemCcaQuery`, `KemIndCca`, `KemIndCcaAdv`, `KemIndCcaAdv.Bounded`, `hkdfPrfAnsBudget`, `hkdfPrfExp`, `hkdfPrfSpec`, `hndlHkdfPrfQueryBudget`, `hndlKemDecQueryBudget`, `instBitCodecHkdfPrfQuery`, `instBitCodecHkdfPrfSigma`, `instBitCodecKemCcaQuery`, `instBitCodecKemCcaSigma`, `instDecidableEqHkdfPrfQuery`, `kemCcaAnsBudget`, `kemCcaSpec`, `kemIndCcaExp` (22 of 39; standalone `RootKdfPrf*` and `KeyInd1KeyHndl*` definitions excluded) |

---

## 4. What Lean Does Not Check (Human Review Obligations)

Because Lean verifies every proof *against* the specifications, human review checks four things:

1. **The Word-RAM machine model and overhead budgets** (`MainSecurity/`, `Complexity/`,
   [`Complexity/README.md`](../Specifications/Complexity/README.md)): that unit-cost instruction
   timing, word-packed boundary I/O, self-delimiting program description length `D_A`, address-bank
   partitioning, and per-query answer caps accurately model concrete computation, and that the
   derived reduction budgets `(T_i, D_i, Q_i)` yield non-vacuous margins in the regimes of interest.
2. **Game fidelity and threat-model scope** ([`DEVIATIONS.md`](DEVIATIONS.md)): that the PQXDH,
   Double Ratchet + SPQR V1, and `keygen`-backed CLI games reflect the intended threat model —
   notably classical-only (`-D DH`) scope for Lemmas 1–3 and Theorems 2a–2b alongside
   standard-model post-quantum HNDL (`-D KEM`, `.revealDhSecrets` enabled, **Forward Secrecy only**:
   `cliDrvSMKeygenHndlM` refuses non-`corr` SM queries once `gs.tL.isSome` with no PCS /
   post-compromise continuation) in Theorem 2c ([DEV-PQ19](DEVIATIONS.md#dev-pq19)), honest uniform SPQR
   send coins ([DEV-KFF1](DEVIATIONS.md#dev-kff1)), early-epoch corruption restrictions
   ([DEV-LS4](DEVIATIONS.md#dev-ls4), [DEV-LS33](DEVIATIONS.md#dev-ls33), [DEV-LS34](DEVIATIONS.md#dev-ls34)),
   partnered pre-key session scope ([DEV-C11](DEVIATIONS.md#dev-c11), [DEV-C5](DEVIATIONS.md#dev-c5)),
   and Clause 2's shared lazy RO soundness hypothesis `KeyIndRoSoundMPrimAt`
   ([DEV-CLI16](DEVIATIONS.md#dev-cli16)).
3. **Fixed-test 8-byte MAC regularity suprema and statistical KEM premises:**
   - The five 8-byte tag suprema (`macForgeryProb`, `eps0IdealUnit`, `rootKdfSpuriousStepUnit`,
     `rootKdfForgedEpochStartUnit`, `spkSwapSpuriousStepUnit`, plus `epoch0ChainForgeryTerm`) are
     non-uniform suprema over fixed tests with chain counter `c < 2^32` and wire length
     `ser.length < 2^32` (checked by `Computational/Tests/Guards/MacSupCapsGuard.lean`), not
     computational PRF advantages. Bounding lengths `< 2^32` keeps them non-vacuous (`≈ 2^-64`)
     under an idealized random function; for concrete SHA-256 they express pointwise key-regularity
     of the compression function ([DEV-LS23](DEVIATIONS.md#dev-ls23)). Because the 8-byte tag
     imposes an irreducible `≥ 2^-64` floor, wire slots are hoisted into one multi-slot
     `InSecMultiWireOtcca` game per session ([DEV-LS31](DEVIATIONS.md#dev-ls31),
     [DEV-C14](DEVIATIONS.md#dev-c14)).
   - The statistical KEM premises are `KyberNoiseGap ε` (giving `δ_kem = ε + 2^-112` over concrete
     `SampleNTT`, [DEV-PQ21](DEVIATIONS.md#dev-pq21)), the `≤ 2^-255` Kyber-1024 public-key
     collision premise ([`PQXDH.md`](PQXDH.md) §2 fn. 1), and `MlKem.CorrectWith δ_spqr`
     ([DEV-SPQR6](DEVIATIONS.md#dev-spqr6)).
4. **Closed primitive specs, OS/syscall model, and `.symtab` labels** (for `Main.lean`): that the
   pure Lean definitions of AES-256, SHA-256, SHA-512, SHA-3/SHAKE, X25519, Kyber-1024, and
   ML-KEM-768 match their standards, that the 1 GiB / 8 MiB-stack / pinned-auxv process model
   matches Linux AArch64, and that the pinned ELF's `.symtab` accurately labels the `SampleNTT`
   entry points used by the divergence excuse ([DEV-CLI22](DEVIATIONS.md#dev-cli22)).

---

## 5. Tier 3: Shared Foundations, ELF Execution Model, and Build Provenance

- **Lean 4 kernel and `std3`:** Every headline depends only on `propext`, `Classical.choice`, and
  `Quot.sound` — zero `sorryAx`, zero `bv_decide` certificate axioms, and zero compiler-trust
  axioms (`ofReduceBool`, `ofReduceNat`, `trustCompiler`), enforced fail-closed by
  [`comparator/run.sh`](../../comparator/run.sh) and reported by `scripts/trusted-closure.sh`.
- **Mathlib and VCVio:** Pinned in [`lake-manifest.json`](../../lake-manifest.json). VCVio provides
  the oracle probability monad, `boolBias`, and `PRGScheme`.
- **`asm-verify`:** Git submodule (`v0.96.3` / `7c0b519cc0a5`) providing the AArch64 ISA
  semantics, ELF process loader, and syscall models under `Arm64/Trusted/` (differentially tested
  against Unicorn/QEMU, Sail Armv9.4-A, and LLVM; free of soundness escapes). Every engine
  definition reached by any headline lives under `Arm64/Trusted/`; `Curve25519.lean` lives directly
  in repository Tier 2, and `GeneratedLean.*` has `0` files in every headline closure.
  `Syscall.standard` includes `readv`/`writev` scatter/gather I/O (`Syscalls/Fs/ReadWritev.lean`).
- **Hook-free `Program.pureMem` execution on `cliElfBytes`:** The ELF headlines in `Main.lean` (and
  symbolic `comp_refines_cli` / `signal_session_secure`) execute directly on the parsed ELF image
  `cliElfBytes` (`LibsignalBinary/Specifications/SignalSession/CliElf.lean`, loaded by `file_bytes%`
  with SHA-256 pin `43c103ec7e4502ab09b419a385c8bdd779fad72b78e5c07eea50ab55bc60523e`) from plain
  `ElfImage.loadState` under `Program.pureMem`:
  - **0 external hooks, 0 instruction overrides, 0 initial `.data` patches:** every instruction —
    including all cryptographic primitives (ARMv8 hardware AES, SHA-256, SHA-512, SPQR `PMULL`,
    X25519, Ed25519, Kyber-1024, ML-KEM-768, HMAC), `mallocng` allocation, `libsignal-cli-io`
    syscalls, `uuid`/`prost`/`spqr` crates, CPU feature probes on pinned `AT_HWCAP = 0x2319fb`, and
    all linked Rust panic entry points running through abort-only `rdl_shim.S` shims to musl
    `abort` (`SIGABRT`) — executes directly from loaded ELF memory ([DEV-E8](DEVIATIONS.md#dev-e8),
    [DEV-CLI10](DEVIATIONS.md#dev-cli10)).
  - **Only `.symtab` trust point:** `Arm64.Obj.lookupUnique` resolves the `libcrux_ml_kem`
    `SampleNTT` entry points by name from `elf.symbols` solely to state the non-termination excuse
    (6 targets including `kyber1024KeyGenSym` in Theorems 2a–2c; 5 targets in Lemma 4;
    [DEV-CLI22](DEVIATIONS.md#dev-cli22)).
- **Off-TCB build provenance and link checks:** Neither `rust-obj2lean` nor placement witnesses are
  in any headline's TCB. Independently, `./scripts/cli-elf-stock --stdbin --build` builds
  `cliElfBytes` reproducibly from `third_party/libsignal/libsignal-session` (`libsignal v0.105.4`,
  `rustc 1.98.1`, single-threaded musl `libc.a`, stock `rust-lld --no-relax --build-id=none`,
  pinned in `cli-elf/stock/inputs_stock_stdbin.lock`), `./scripts/cli-elf-stock --stdbin --verify`
  checks pin and zero-stub invariants, `scripts/stock-pin/alink_check.py` audits link rules
  (i)–(vii) (no symbol collisions, unique definers, byte equality across object inputs, transitive
  relocation closure), and untrusted Lean proofs (`ElfDirectBridge.cliElf_symtab_agrees_with_placement`
  and `CliLabelsFromObjects`) cross-check `.symtab` labels against the extracted Rust objects.

---

## 6. Hypotheses and Non-Vacuity

Key premises of the computational headlines:
- **Setup and workload limits:** `SetupFits32 S` (replication bounds `≤ 2^32`); `SetupMatchesKeygen S`
  (`N_recv = 1`, `N_opk ≤ 100`) for the `keygen`-backed binary theorems; fixed plaintext length
  `ℓ < 10^6`; consolidated 32-bit ratchet counter/window bound `2 * (qs k + 1) + 25002 < 2^32`
  ([DEV-C14](DEVIATIONS.md#dev-c14), [DEV-SPQR7](DEVIATIONS.md#dev-spqr7)); and Word-RAM
  admissibility (`RAMWordWindow`, `RAMWidthOK`, wire/advice bounds; see
  [`Complexity/README.md`](../Specifications/Complexity/README.md)).
- **Threat-model and cryptographic premises:** honest uniform SPQR send coins (`*HonestSendCoins`,
  [DEV-KFF1](DEVIATIONS.md#dev-kff1)); `MlKem.CorrectWith δ_spqr` ([DEV-SPQR6](DEVIATIONS.md#dev-spqr6));
  `KyberNoiseGap ε` and `≤ 2^-255` Kyber-1024 public-key collision bound ([DEV-PQ21](DEVIATIONS.md#dev-pq21));
  `KeyIndRoSoundMPrimAt ... ε_ro` in Clause 2 only ([DEV-CLI16](DEVIATIONS.md#dev-cli16)); and
  `SampleNTT` divergence rarity on the LHS of the benchmarks ([DEV-CLI22](DEVIATIONS.md#dev-cli22)).
  The concrete Curve25519 subgroup laws (`X25519Pt`, `x25519Delta = 2^-250`), AES-256 round-trip,
  ML-KEM-768 `encaps1` totality, and all non-`kemKeyGen` fields of `CryptoWellFormedPrimitivesδ` are
  discharged unconditionally in Theorems 2a–2c and the benchmarks.
- **Unconditional `.OutOfMemory` freedom:** Neither Lemma 4 nor Theorems 2a–2c carries an
  `.OutOfMemory` premise or excuse on the modelled 1 GiB machine ([DEV-CLI15](DEVIATIONS.md#dev-cli15)).

Machine-checked non-vacuity and satisfiability witnesses live in
`Computational/Proofs/WordRAM/Abstract/NonVacuityWitness.lean` (inhabited Word-RAM classes,
`InSec* ≤ 1`, shared-RO consistency), `ConcreteBenchmarkProofs.lean` and `FullConcreteProofs.lean`
(numerical concrete regimes), `Computational/Tests/NonVacuity/PrimeOrderX25519Satisfiable.lean`
(prime-order Curve25519 joint satisfiability), and
`Computational/Tests/NonVacuity/FirstMessageRoundtrip.lean` (honest round-trip liveness).

---

## 7. Complete Headline Inventory and Checked Companions

### The 10 Computational Headlines (`Computational/Theorems/`)

| Label | Theorem | File | Statement | Axioms |
|---|---|---|---|---|
| `L1` | `SignalPqxdh.Security.headlineδ` | [`Lemmas.lean`](../Theorems/Lemmas.lean) | `PqxdhCorrectReadable ∧ PqxdhKeyIndReadable ∧ PqxdhAuthReadable` | `std3` |
| `L2` | `CryptoVerification.E2E.session_secure` | [`Lemmas.lean`](../Theorems/Lemmas.lean) | `SessionSecureReadable` | `std3` |
| `L3` | `CryptoVerification.E2E.model_secure_abstract` | [`Lemmas.lean`](../Theorems/Lemmas.lean) | `ModelSecureStandardModelReadable ∧ ModelSecureRandomOracleReadable` | `std3` |
| `KyberDelta` | `CryptoVerification.E2E.kyber1024_kem_delta_correct` | [`Lemmas.lean`](../Theorems/Lemmas.lean) | `Kyber1024KemDeltaCorrect` | `std3` |
| `L4` | `CryptoVerification.SignalSession.libsignal_cli_pq_binary_correct` | [`Main.lean`](../Theorems/Main.lean) | `CliPqxdhBinaryCorrect cliElfBytes` | `std3` |
| `Main` | `CryptoVerification.LibsignalCli.libsignal_cli_pq_secure_standard_model` | [`Main.lean`](../Theorems/Main.lean) | `CliSecureStandardModel cliElfBytes` | `std3` |
| `MainRO` | `CryptoVerification.LibsignalCli.libsignal_cli_pq_secure_random_oracle_hkdf` | [`Main.lean`](../Theorems/Main.lean) | `CliSecureRandomOracleHkdf cliElfBytes` | `std3` |
| `MainHndl` | `CryptoVerification.LibsignalCli.libsignal_cli_pq_secure_post_quantum_hndl` | [`Main.lean`](../Theorems/Main.lean) | `CliSecurePostQuantumHndl cliElfBytes` | `std3` |
| `BenchmarkC1` | `CryptoVerification.LibsignalCli.libsignal_cli_pq_benchmark_clause1` | [`Main.lean`](../Theorems/Main.lean) | `CliBinaryBenchmarkClause1 cliElfBytes` | `std3` |
| `BenchmarkC2` | `CryptoVerification.LibsignalCli.libsignal_cli_pq_benchmark_clause2` | [`Main.lean`](../Theorems/Main.lean) | `CliBinaryBenchmarkClause2 cliElfBytes` | `std3` |

All ten theorems are checked by `comparator/computational.json`. Together with the three
`CliElfLib` symbolic headlines below, they form the 13 banner headlines in
[`scripts/trust_banner_headlines.txt`](../../scripts/trust_banner_headlines.txt).

### Symbolic Headlines (`./scripts/trusted-closure.sh --symbolic`)

`Symbolic/Theorems/` and `Symbolic/Tests/ExternWitness.lean` define 15 symbolic headlines (all
`std3`, audited in `docs/PAPER_MAP.md`):
- 10 model-security theorems (`forward_secrecy`, `post_compromise_security`, and 8 handshake
  properties in `Symbolic.Theorems.ModelSecurity`, ~3,100 reached constants each);
- `comp_refinement_preservation_cli` (`Symbolic.Theorems.RefinementPreservation`, 7,045 constants)
  and `comp_externsSatisfiable_cli` (`Symbolic.Tests.ExternWitness`, 670 constants);
- the 3 `CliElfLib` real-primitive banner headlines: `Proven.Refinement.real_prims_admissible`
  (`SymAdmReal`), `Proven.Refinement.comp_refines_cli` (`SymRefines`), and
  `Proven.Security.signal_session_secure` (`SymSecure`, Theorem 1 of the paper).

### Checked Non-Headline Theorems (Outside the Headline TCB)

Lean checks these theorems under `std3`, but no headline depends on them:
- **Standalone post-quantum HNDL & hybrid model proofs (`Computational/Proofs/Hndl/`):** model-level
  PQXDH HNDL (`PqxdhHndlKeyIndSecure`), hybrid `min` (`PqxdhHybridKeyIndSecure`), and pre-`keygen`
  binary HNDL (`EndToEndHeadline.lean`); the `keygen`-backed binary HNDL theorem is promoted as
  Theorem 2c (`MainHndl`) in `Computational/Theorems/Main.lean`.
- **Standalone ACD19 and session-model theorems (`Computational/Proofs/CryptoGames/`):** ACD19
  Thms 1, 5, 6, 8, 12, DH CKA correctness, and the SPQR-off session corollary
  `libsignal_session_sm_r1_proto`.
- **Standalone PQXDH variants:** two-key `KeyInd`/`Auth` (`TwoKeyAndAuthStatements.lean`), SHA-512
  ROM reductions from `GapDhWithSign` and `GapSigEufCma` to `GapDH` (`SignalPqxdh/XeddsaRom/`,
  [DEV-PQ13](DEVIATIONS.md#dev-pq13)), and first-message round-trip tests (`FirstMessageRoundtrip.lean`).
- **Model-run and intermediate DSL/Word-RAM lemmas:** `libsignalCliPqSecure_holds`
  (`HeadlinePqCliClosed.lean`), intermediate `ReductionDsl` / `HeadlineRAM` lemmas
  (`Computational/Proofs/LegacySpec/`, `Computational/Proofs/IntermediateSpecs/`), and
  `ReadableHeadlineProofs.lean` / `HeadlineEquiv.lean` equivalences.
- **SPQR V1 differential vectors and spec audits:** `LibsignalBinary/SpecAudit/SpqrV1.lean` and
  `LibsignalBinary/Proofs/SpqrV1/Vectors/*Check.lean`.

### What the CLI Theorems Do Not Claim

- Environments with less than the modelled 1 GiB physical-memory budget or stack limit `< 8 MiB`
  ([DEV-CLI7](DEVIATIONS.md#dev-cli7), [DEV-CLI15](DEVIATIONS.md#dev-cli15)), or CPUs with
  different `AT_HWCAP` flags ([DEV-CLI10](DEVIATIONS.md#dev-cli10)); filesystem contents after a
  `SIGABRT` abort are unconstrained (though `stdout = []` and `stderr` is restricted to the 8
  secret-independent panic banners).
- `recv` inputs `≥ 2^32` bytes (or pre-key inner messages `≥ 2^32 - 2048` bytes) and `inject`
  inputs above `stdinCapBytes = 2^20` bytes are refused at the game boundary ([DEV-CLI14](DEVIATIONS.md#dev-cli14),
  [DEV-CLI21](DEVIATIONS.md#dev-cli21); no honest ciphertext is affected for `ℓ < 10^6`).
- Unpartnered first-message privacy and authentication are proved at model level in Lemma 1b
  (`PqxdhAuthReadable`), not folded into the multi-session CLI game ([DEV-C5](DEVIATIONS.md#dev-c5),
  [DEV-C11](DEVIATIONS.md#dev-c11)).
- Theorem 2a (standard model) reduces handshake security to `InSec_PQXDH_RealHKDF_MPrim` without
  bounding real HKDF-SHA256 in the standard model; Theorem 2b reduces it to `GapSig`, `KemShCr`,
  and `GapDh` under the shared lazy RO hypothesis `HkdfSharedRoSoundness_MPrim`
  ([DEV-CLI16](DEVIATIONS.md#dev-cli16)).
