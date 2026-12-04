# The trusted base of the `libsignal-cli` CLI theorems

Lean's kernel checks every proof in this repository. To trust a theorem, you read its
**statement** and the **definitions** the statement uses, and you trust the shared foundations and
tools. You never need to read a proof. This file says exactly what that means, with numbers. Start
with [`README.md`](README.md) if you have not read it.

> [!IMPORTANT]
> **Status: all 11 promoted computational theorems proved (`0` OPEN headlines).**
> `Computational/Theorems/` promotes all computational headline theorems unconditionally (`0 sorry`,
> `std3`-only axioms, `openHeadlineDefs = #[]`) in clean modular, reduction-free abstract word-RAM
> form (`HeadlineClean.lean`, `HeadlineKeygenClean.lean`, and `ConcreteProfiles.lean`, superseding
> the quarantined monolithic `HeadlineAbstract.lean` files with kernel-checked `↔` equivalences in
> `Computational/Proofs/IntermediateSpecs/LegacyHeadlines/HeadlineEquiv.lean`):
> - `Lemmas.lean` (default library): `L1` (`SignalPqxdh.Security.headlineδ` : `PqxdhCorrectAndSecure`
>   in `Pqxdh/Security/HeadlineClean.lean`, `keyIndAdviceBudget = 2 ^ 27` (`16 MiB`),
>   `authAdviceBudget = 2 ^ 30` (`128 MiB`)), `L2` (`CryptoVerification.E2E.session_secure` :
>   `SessionSecure` in `Session/HeadlineClean.lean`, `sessionAdviceBudget = 2 ^ 33` (`1 GiB`)), `L3`
>   (`CryptoVerification.E2E.model_secure_abstract` : `ModelSecure` in
>   `Composition/HeadlineClean.lean`, flat exponent `1` on `ramLinkFactor` at
>   `(2 ^ 28, 2 ^ 31, 2 ^ 33)` = `32 MiB / 256 MiB / 1 GiB`), and `KyberDelta`
>   (`CryptoVerification.E2E.kyber1024_kem_delta_correct`).
> - `Main.lean` (`CliElfLib`): `L4` (`CryptoVerification.SignalSession.libsignal_cli_pq_binary_correct`),
>   pre-`keygen` KEM-generic intermediate (`CryptoVerification.LibsignalCli.libsignal_cli_pq_secure_elf_binary_any_kem` :
>   `CliBinaryCorrectAndSecureAnyKem cliElfBytes` in `LibsignalCli/HeadlineClean.lean`), the clean
>   direct-style, L4-decoupled `keygen`-backed Main Theorem
>   (`CryptoVerification.LibsignalCli.libsignal_cli_pq_secure_elf_binary` :
>   `CliBinaryKeygenSecure cliElfBytes` in `LibsignalCli/HeadlineKeygenClean.lean`, flat exponent `1`
>   on `ramLinkFactor` at `(2 ^ 29, 2 ^ 31, 2 ^ 33)` = `64 MiB / 256 MiB / 1 GiB`), and the four
>   `keygen`-backed concrete `(t, ε) → (t', ε')` / contrapositive refutation corollaries
>   (`ConcreteC1`, `AttackC1`, `ConcreteC2`, `AttackC2` in `LibsignalCli/ConcreteProfiles.lean`).
>
> The intermediate Form-1 `HeadlineRAM.lean` files and monolithic `HeadlineAbstract.lean` files are
> quarantined under `Computational/Proofs/IntermediateSpecs/` (`**Checked by Lean.**`, outside every
> headline TCB). Across the **13 banner headlines** (`L1`, `L2`, `L3`, `KyberDelta`, `Main`,
> `ConcreteC1`, `AttackC1`, `ConcreteC2`, `AttackC2`, `L4`, plus the 3 `CliElfLib` symbolic headlines
> in `scripts/trust_banner_headlines.txt`), `0` definitions come from `Proofs/` or `ReductionDsl/`.
> The detailed per-column matrices in §1–§7 below preserve the earlier baseline snapshot; full
> aggregate and per-column count regeneration runs via `scripts/trusted-closure.sh` in CI. Text in
> §3–§7 that names legacy `ReductionDsl`, `HeadlineRAM`, or `HeadlineAbstract` files describes their
> historical content, not current trusted status.

The Main Theorem (`Main`) is `CryptoVerification.LibsignalCli.libsignal_cli_pq_secure_elf_binary`
([`Computational/Theorems/Main.lean`](../Theorems/Main.lean), statement
`CryptoVerification.LibsignalCli.Abstract.CliBinaryKeygenSecure cliElfBytes` in
[`Computational/Specifications/LibsignalCli/HeadlineKeygenClean.lean`](../Specifications/LibsignalCli/HeadlineKeygenClean.lean),
paired with the four `keygen`-backed concrete `(t, ε) → (t', ε')` and contrapositive refutation main
corollaries in
[`Computational/Specifications/LibsignalCli/ConcreteProfiles.lean`](../Specifications/LibsignalCli/ConcreteProfiles.lean),
proved unconditionally via `Computational/Proofs/LibsignalCli/ElfHeadlinePq.lean` and
`Computational/Proofs/LibsignalCli/Keygen/Hop1FlatBound.lean`, superseding the CPS
`HeadlineKeygenAbstract.lean`, monolithic `HeadlineAbstract.lean`, intermediate Form-1
`HeadlineRAM.lean`, and untrusted `ReductionDsl` `StatementPqElf.lean` statements, §2; strictly
decoupled from `L4` / `CliPqxdhElfCorrect` / `PqDir` / `SmDir` / `RecordCodecs/Proto` in both
module-import and constant closure):
it states the directory-opaque, `keygen`-backed security of the `libsignal-cli` CLI's ELF (`cliRun elf` starting from plain `ElfImage.loadState` under hook-free, unpatched `Program.pureMem` with no initial memory patches, no instruction overrides, and unconditional `.OutOfMemory` freedom on the modelled 1 GiB machine since PR `#1452`), starting from empty directories and invoking `libsignal-cli keygen` on `.initPrin` over every `keygen`-realizable setup `SetupMatchesKeygen S` (`SetupFits32 S`, `S.N_recv = 1`, `S.N_opk ≤ 100`) at the closed FIPS / RFC / ML-KEM primitive bundle `realPEParamsWithKeygen` (`realPEParams` plus concrete `kyber1024KemKeyGen`, `realCrypto`, `realPqxdhPrims`: `CryptoVerification.LibsignalSpqrV1.sha256Compress`, `CryptoGames.AES256.aes256Enc`, `CryptoGames.AES256.aes256Dec`, `CryptoGames.RFC7748.x25519Ref`, `CryptoGames.RFC7748.x25519PubFromSecretRef`, `CryptoGames.SHA512.sha512CompressState`, `CryptoGames.MLKEM.kyber1024EncapsVec`, `CryptoGames.MLKEM.kyber1024DecapsVec`, and `CryptoGames.MLKEM.mlkem768Incremental`), concrete `X25519Pt`, and the 2-oracle mathematical interface `realMathOracles` (`pow8`, `isValidDhTriple`), with no `.OutOfMemory` premise and `exc? := some (CliReachesSampleNttStuckKeygen elf)` resolving the 6 `SampleNTT` addresses (including `kyber1024KeyGenSym`) uniquely by name from `elf.symbols` via `Arm64.Obj.lookupUnique` inside `MlKemSampleNttStuckAtKeygen` without library placement and adding an unbounded `2 · CliPqxdhWithKeygenFlagProb` `SampleNTT` seed-divergence term (probability `0` under an idealized random XOF, but not bounded in Lean; DEV-CLI22). Lemma 4 (`L4`) is
`CryptoVerification.SignalSession.libsignal_cli_pq_binary_correct`
([`Computational/Theorems/Main.lean`](../Theorems/Main.lean), statement `CliPqxdhBinaryCorrect cliElfBytes` in
[`LibsignalBinary/Specifications/SignalSession/CliBinaryPq.lean`](../../LibsignalBinary/Specifications/SignalSession/CliBinaryPq.lean)), which proves whole-process binary refinement at `realPEParams` on pre-populated PQXDH directories with the 5 `SampleNTT` addresses (`CliReachesSampleNttStuck elf`) and remains decoupled from `Main`'s statement closure while backing the KEM-generic intermediate theorem `libsignal_cli_pq_secure_elf_binary_any_kem`. `Main`, `libsignal_cli_pq_secure_elf_binary_any_kem`, the four `keygen`-backed concrete corollaries, and `L4`, together with the 3 ELF-direct symbolic headlines (`real_prims_admissible`, `comp_refines_cli`, `signal_session_secure`), are in the
non-default Lake library `CliElfLib` (§7). The default library proves Lemma 1 (`L1`)
`SignalPqxdh.Security.headlineδ` (`PqxdhCorrectAndSecure` in
[`Computational/Specifications/Pqxdh/Security/HeadlineClean.lean`](../Specifications/Pqxdh/Security/HeadlineClean.lean)), Lemma 2 (`L2`)
`CryptoVerification.E2E.session_secure` (`SessionSecure` in
[`Computational/Specifications/Session/HeadlineClean.lean`](../Specifications/Session/HeadlineClean.lean)), Lemma 3
(`L3`) `CryptoVerification.E2E.model_secure_abstract` (`ModelSecure` in
[`Computational/Specifications/Composition/HeadlineClean.lean`](../Specifications/Composition/HeadlineClean.lean)), and
`CryptoVerification.E2E.kyber1024_kem_delta_correct` (`KyberDelta`;
[`Computational/Theorems/Lemmas.lean`](../Theorems/Lemmas.lean), statement `Kyber1024KemDeltaCorrect` in
[`Computational/Specifications/LibsignalCli/Kyber1024Delta.lean`](../Specifications/LibsignalCli/Kyber1024Delta.lean)).
The object-level placement witness (`ElfPlaced.cliElf_linkedIn`), object-level label proof (`CliLabelsFromObjects` in `LibsignalBinary/Proofs/Placed/CliLabels.lean`), and the kernel-checked `.symtab`-vs-placement cross-check (`ElfDirectBridge.cliElf_symtab_agrees_with_placement`) remain built as untrusted proofs outside the headline set (§5).

The model-run theorem `CryptoVerification.E2E.libsignalCliPqSecure_holds`
([`Computational/Proofs/LibsignalCli/HeadlinePqCliClosed.lean`](../Proofs/LibsignalCli/HeadlinePqCliClosed.lean), statement `LibsignalCliPqSecure` in
[`Computational/Proofs/LibsignalCli/StatementPqSecure.lean`](../Proofs/LibsignalCli/StatementPqSecure.lean)) states the security of the
`libsignal-cli` CLI on PQXDH directories with SPQR for any implementation `run` that meets the CLI's
functional spec `CliSpecPqxdh`. §1 gives its single-theorem breakdown alongside the closure table of the
headlines, and §7 lists all computational and symbolic headlines with their closures.

The theorems in `Computational/Theorems/` hold only the paper's computational results, in two files:
- [`Lemmas.lean`](../Theorems/Lemmas.lean) (default library): the promoted abstract word-RAM theorems
  `L1` (`SignalPqxdh.Security.headlineδ`: model-level PQXDH correctness and security under a
  `δ_kem`-correct KEM), `L2` (`CryptoVerification.E2E.session_secure`: Double Ratchet + SPQR V1
  single-session security at fixed `(idA, idB, s)`, strictly stronger than averaging over context mixtures), `L3` (`CryptoVerification.E2E.model_secure_abstract`:
  multi-session model composition), and `KyberDelta` (`CryptoVerification.E2E.kyber1024_kem_delta_correct`:
  concrete Round-3 CRYSTALS-Kyber-1024 `(1568B, 3168B)` key-generation length validity and
  `δ_kem = ε + 1 / 2 ^ 112` decapsulation-failure bound under `KyberNoiseGap ε`, DEV-PQ21).
- [`Main.lean`](../Theorems/Main.lean) (the CLI binary built from source, `CliElfLib`): `L4`
  (`libsignal_cli_pq_binary_correct`), the KEM-generic abstract word-RAM theorem
  `libsignal_cli_pq_secure_elf_binary_any_kem`, and the Main Theorem
  `libsignal_cli_pq_secure_elf_binary` (§7).

The first-message round-trip theorems are in
[`Computational/Tests/NonVacuity/FirstMessageRoundtrip.lean`](../Tests/NonVacuity/FirstMessageRoundtrip.lean).
Each theorem of `Computational/Theorems/` states a proposition from
`Computational/Specifications/` (for the CLI, also `LibsignalBinary/Specifications/SignalSession/`)
and is proved by a theorem with the same name and the suffix `_proof` in `Computational/Proofs/`;
the theorem files are Tier 1. [`Computational/scripts/check_computational_deps.py`](../scripts/check_computational_deps.py) (rule 3) checks that a theorem file
declares nothing else, and [`scripts/TrustedClosure.lean`](../../scripts/TrustedClosure.lean) (rule 5, run via [`scripts/trusted-closure.sh`](../../scripts/trusted-closure.sh)) enforces that no headline's
trusted closure unfolds a definition from a proof file and reports each headline's kernel axioms (`## Axioms` in `trusted_closure.md`) for inspection. Running `./scripts/trusted-closure.sh --headlines-file scripts/trust_banner_headlines.txt` after `lake build CliElfLib` audits all 9 promoted banner theorems — the 6 headline theorems of `Computational/Theorems/` (`L1`, `L2`, `L3`, `KyberDelta`, `Main`, `L4`) and the 3 ELF-direct headlines of `Symbolic/Theorems/` (`real_prims_admissible`, `comp_refines_cli`, and `signal_session_secure`, [`scripts/trust_banner_headlines.txt`](../../scripts/trust_banner_headlines.txt), §7; `openHeadlineDefs = #[]`) — and emits the module trust banners of §3 (`trusted_banners.csv`) across their union. Independently, [`comparator/run.sh`](../../comparator/run.sh) fail-closed enforces `std3`-only axioms (`propext`, `Classical.choice`, `Quot.sound`) while replaying every headline theorem in a fresh Lean kernel against the challenge statements in [`comparator/`](../../comparator/).

In addition, this repository proves the following as untrusted lemmas (their `ReductionDsl`-program statements, the earlier forms of `L1`–`L3`, are in `Computational/Proofs/LegacySpec/` and are no longer headlines):
- the model-level PQXDH computational security headline `SignalPqxdh.Security.PqxdhCorrectAndSecureδ`
  (`Computational/Proofs/LegacySpec/Pqxdh/Security/HeadlineDelta.lean`, proving correctness, one-key
  random-oracle `KeyInd` security under a `δ_kem`-correct KEM `KemDeltaCorrect P δ_kem`,
  `CryptoWellFormedPrimitivesδ P`, `GapSigEufCma`, `KemShCr`, and `GapDhWithSign`, and one-key
  first-message `Auth` security (`PqxdhAuth1KeySecureδ`, DEV-C5) under
  `GapSigEufCma`, `KemShCr`, `GapDhWithSign`, `PrfChainKey`, `PrfMsgKeys`, `AeadIndCpa`, and `PrfHmac`, in
  `Computational/Proofs/SignalPqxdh/Delta/Statements.lean`), together with
  standalone untrusted proofs of two-key `KeyInd` and `Auth`/`FirstMsg` in
  `Computational/Proofs/SignalPqxdh/TwoKeyAndAuthStatements.lean`
  and SHA-512 random-oracle reductions for `GapDhWithSign` and `GapSigEufCma` in
  `Computational/Proofs/SignalPqxdh/XeddsaRom/`; and
- the single-session Double Ratchet + SPQR V1 theorem `SessionSecure` (DSL form of `L2`, `StatementSession.lean`)
  and multi-session model composition `ModelSecure` (DSL form of `L3`, `StatementModel.lean`), using the shared
  SPQR V1 session bound definitions in `Computational/Proofs/LegacySpec/Session/StatementComposed.lean`
  (DEV-C5, DEV-C8–DEV-C13, DEV-KFF1). Unpartnered first-message payload privacy and authentication
  are covered by Lemma 1's one-key `Auth` conjunct (`PqxdhAuth1KeySecureδ`) and are not folded into
  the composed or CLI headlines (`DEV-C5`).

Abbreviations: ACD19 = Alwen, Coretti, Dodis, "The Double Ratchet" (ePrint 2018/1037, version
2020-02-21); SM = secure messaging; CKA = continuous key agreement; FS-AEAD = forward-secure
authenticated encryption with associated data; PRF-PRNG = the root key derivation function of
ACD19 §4.3; OT-CCA = one-time chosen-ciphertext security (ACD19 Def. 2); T = the statement files;
std3 = the axioms `propext`, `Classical.choice`, `Quot.sound`.

## 1. The three tiers, with numbers

All numbers in this document are computed from the compiled `.olean` artifacts on the current
repository (`arm64-semantics` `a7cc07516f2c` on `main`, `v0.76.4`) by
[`scripts/trusted-closure.sh`](../../scripts/trusted-closure.sh). The two tables immediately below
preserve the preceding pre-promotion Form-1 (`HeadlineRAM.lean`) snapshot until CI regenerates all
per-column counts on post-#1452 `main` (see the promoted `HeadlineAbstract` union totals box below).
In the first table, the top rows measure the untrusted legacy model-run theorem
`libsignalCliPqSecure_holds` (`LibsignalCliPqSecure`, §7), and the rows marked "All 4" measure the
pre-promotion default-library baseline (`KyberDelta` + former `L1_OPEN`–`L3_OPEN`; all four
`HeadlineAbstract` theorems are now proved and promoted in `Computational/Theorems/{Lemmas,Main}.lean`,
with `openHeadlineDefs = #[]`).

| Tier | What | Files | Constants | Code lines | Lines (with docs) | Do you read it? |
|---|---|---:|---:|---:|---:|---|
| 1 | The statement files (T) that `libsignalCliPqSecure_holds` uses, read in full | 17 | 944 | 4,187 | 6,774 | Yes |
| 1 | The file that declares it, `Computational/Proofs/LibsignalCli/HeadlinePqCliClosed.lean`, read in full | 1 | | 28 | 53 | Yes |
| 2 | Definitions from this repository that T uses (`73` `Specifications/` + `9` `Proofs/` files for `LibsignalCliPqSecure` and legacy `ReductionDsl` bounds) | 82 | 3,740 | 9,945 | 12,315 | Yes, the definitions only |
| 1 | All 4: the statement files (`defaultStatementFiles`), read in full | 25 | 1,228 | 5,568 | 9,141 | Yes, to trust all of them |
| 1 | All 4: the theorem file of the default library (`Lemmas.lean`), read in full | 1 | | 13 | 61 | Yes, to trust all of them |
| 2 | All 4: definitions from this repository that T uses (`0` `Proofs/`, `0` `ReductionDsl/`) | 83 | 3,280 | 8,409 | 10,742 | Yes, to trust all of them |
| 3 | `arm64-semantics`: machine state, relocations, process loader and types (`Arm64/Trusted/*`) | 5 | 64 | 118 | 318 | No: shared engine |
| 3 | Foundations: Lean core 6,548, Mathlib 3,364, VCVio 438, others 108 | 275 | 2,500 | 4,712 | 10,458 | No: shared libraries |
| 3 | Axioms: std3 | | 3 | | | No: standard |
| — | Everything else in the repository files outside T in the import closure of `HeadlinePqCliClosed.lean`: proofs, and the parts of Tier 2 files outside the closure | 1,624 | | | 1,404,821 | No: Lean checks them |

**The headlines.** One `--headlines-file scripts/trust_banner_headlines.txt` run of
`scripts/trusted-closure.sh` audits all **13 banner theorems** of
[`scripts/trust_banner_headlines.txt`](../../scripts/trust_banner_headlines.txt) — the 10 headline
theorems of `Computational/Theorems/` (`L1` `headlineδ`, `L2` `session_secure`, `L3`
`model_secure_abstract`, `KyberDelta` `kyber1024_kem_delta_correct`, `Main`
`libsignal_cli_pq_secure_elf_binary`, the 4 concrete corollaries `ConcreteC1`, `AttackC1`,
`ConcreteC2`, `AttackC2`, and `L4` `libsignal_cli_pq_binary_correct`, with `0` OPEN
headlines and `openHeadlineDefs = #[]`) plus the 3 ELF-direct real-primitive headlines of
`Symbolic/Theorems/` (`real_prims_admissible`, `comp_refines_cli`, and `signal_session_secure`,
listed in §7) — after `lake build CliElfLib`. (The earlier `HeadlineAbstract.lean` / `HeadlineRAM.lean` statements and
`ReductionDsl`-form proofs survive only as untrusted definitions/lemmas outside the headline set.)
T is the 25 statement files of `defaultStatementFiles` (§2). The files whose definitions the
headlines use only in part (`StatementIdsModel.lean`, `SmDir.lean`, `PqxdhSessionModel.lean`,
`SchemeModel.lean`, `StateXModel.lean`) are Tier 2 (`UniformStart.lean` lives in `Computational/Proofs/SpecLemmas/Session/UniformStart.lean`), and
`EffSalt.lean`, `Reductions/ReductionDsl/{Core,Samplers,AtomicOps,TargetCodecs}.lean`, `SmScheme.lean`, `PqStatement.lean`, `StatementPqSecure.lean`, `StatementPqElfAnyKem.lean`, `CliLabels.lean`, and
`SessionCliGuards.lean`, which no promoted headline unfolds, are not in T (`**Checked by Lean.**`). The
T rows in the historical per-column matrix below count the part of T in each Form-1 closure; for
the promoted `HeadlineAbstract` union, you read all 25 T files in full (`5,416` code lines / `8,862`
lines with docs).

> [!NOTE]
> **Updated promoted `HeadlineAbstract` union totals (`25` `defaultStatementFiles`, `0` `openHeadlineDefs`).**
> With all four `HeadlineAbstract` theorems promoted into `Computational/Theorems/{Lemmas,Main}.lean`
> and the four intermediate `HeadlineRAM.lean` files removed from `defaultStatementFiles` (`25` Tier-1
> files: `5,416` code lines / `8,862` lines with docs in full), the **9-theorem banner union**
> (`L1`, `L2`, `L3`, `KyberDelta`, `Main`, `L4`, `SymAdmReal`, `SymRefines`, `SymSecure` — measured on
> the pre-HW-SHA2 `TrustedClosure` `.olean` baseline, `0` `Proofs/`, `0` `ReductionDsl/`) has:
> - `L1`: `4,060` constants (`2,858` T lines + `1,289` repo lines), `std3`;
> - `L2`: `6,163` constants (`913` T lines + `7,320` repo lines), `std3`;
> - `L3`: `7,230` constants (`3,075` T lines + `8,383` repo lines), `std3`;
> - `Main`: `9,573` constants (`4,432` T lines + `9,651` repo lines + `9,028` `arm64-semantics` lines), `std3` (`MainAnyKem`: `9,557` constants);
> - **Union**: `110` Tier-2 files (`5,022` definitions, `11,892` code lines / `14,793` lines with docs) +
>   `25` Tier-1 files (`5,416` code lines / `8,862` lines with docs) + `4` theorem files = **`17,362`+
>   code lines / `23,921`+ lines with docs** (full aggregate counts including the HW-SHA2 / `arm64-semantics v0.61.0`
>   bump and the promoted `Lemmas.lean`/`Main.lean` lines will be regenerated by CI / `scripts/trusted-closure.sh`
>   on post-HW-SHA2 `main`). The per-column matrix immediately below preserves the preceding Form-1
>   (`HeadlineRAM.lean`) baseline until that post-merge regeneration.

| Tier | What | `Main_OPEN` (`CliPqxdhBinaryCorrectAndSecureRAM`) | `L1_OPEN` (`PqxdhCorrectAndSecureRAMδ`) | `L2_OPEN` (`SessionSecureRAM`) | `L3_OPEN` (`ModelSecureRAM`) | `KyberDelta` | `L4` (`binary_correct`) | `SymRefines` | `SymSecure` | Union |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|  | Constants in the closure (reached) | 10,023 | 4,231 | 6,623 | 6,955 | 3,294 | 5,593 | 9,236 | 9,291 | 14,225 |
| 1 | T in the closure: files / constants | 22 / 1,291 | 6 / 778 | 4 / 328 | 13 / 711 | 6 / 147 | 10 / 429 | 9 / 406 | 9 / 406 | 25 / 1,604 |
| 1 | T in the closure: code lines / lines with docs | 3,723 / 4,873 | 2,330 / 2,909 | 1,002 / 1,144 | 1,836 / 2,348 | 395 / 618 | 1,042 / 1,670 | 952 / 1,523 | 952 / 1,523 | 5,568 / 9,141 (read in full) |
| 1 | Theorem files: code lines / lines | 12 / 72 (`Main.lean`; OPEN) | 13 / 61 (`Lemmas.lean`; OPEN) | as `L1` | as `L1` | 13 / 61 (`Lemmas.lean`) | 12 / 72 (`Main.lean`) | 16 / 68 (`Refinement.lean`) | 13 / 69 (`Security.lean`) | 54 / 270 (4 files) |
| 2 | Repository definitions: files / constants | 85 / 3,323 | 9 / 398 | 65 / 2,812 | 54 / 2,722 | 18 / 207 | 45 / 2,264 | 71 / 4,030 | 74 / 4,083 | 117 / 5,303 |
| 2 | Repository definitions: code lines / lines with docs | 8,399 / 10,701 | 1,387 / 1,667 | 6,469 / 8,306 | 6,371 / 7,863 | 967 / 1,233 | 5,344 / 6,544 | 8,799 / 10,525 | 9,010 / 10,806 | 12,671 / 15,770 (8-headline union) |
| 3a | `arm64-semantics`: files / constants / code lines / lines with docs | 39 / 1,400 / 6,726 / 9,010 | 0 | 0 | 0 | 0 | as Main | as Main | as Main | 39 / 1,400 / 6,726 / 9,010 |
| 3b | Generated (`GeneratedLean.*`): files / constants / code lines / lines with docs | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 3c | Foundations: files / constants / code lines / lines with docs | 298 / 2,669 / 5,136 / 11,494 | 247 / 2,112 / 3,808 / 8,556 | 269 / 2,453 / 4,644 / 10,192 | 271 / 2,452 / 4,623 / 10,292 | 215 / 2,018 / 3,573 / 8,171 | 57 / 1,163 / 2,268 / 6,305 | 97 / 2,016 / 4,541 / 9,109 | 97 / 2,018 / 4,562 / 9,130 | 335 / 3,507 / 7,408 / 14,250 (8-headline union) |
| 3 | Axioms | (OPEN statement) | (OPEN statement) | (OPEN statement) | (OPEN statement) | std3 | std3 | std3 | std3 | std3 (proved) |

In the historical Form-1 snapshot above (`18,303` code lines / `25,214` lines with docs; superseded
by the promoted `HeadlineAbstract` union of **`17,362`+ code lines / `23,921`+ lines with docs** in
the note above), Tier 2 includes `instDecidableEligibleForSessionPromotion` and its
canonical protobuf decoder in `Symbolic/Specifications/Concrete/SessionRecordDecidable.lean` plus
`instDecidablePreKeyNoMatch` in `Symbolic/Specifications/Refinement/Statement.lean`, because
`TrustedClosure` unfolds instance bodies; those never need reading because a `Decidable p` instance
is correct by its type. In `Lemmas.lean` (`L1`, `L2`, `L3`, and `KyberDelta`) the union has
0 engine files (`LibsignalBinary/Specifications/Curve25519.lean` lives directly in Tier 2) and 0 generated files.

The generated tier (`3b`) is **empty (0 files, 0 constants, 0 lines)** across all banner items (and
across the module-level import closure of the 25 statement files). The ELF-run headlines (`Main`, `MainAnyKem`, and `L4` of `Computational/Theorems/Main.lean`, and `comp_refines_cli` and `signal_session_secure` of `Symbolic/Theorems/`) state the run directly on
`cliElfBytes` (Tier 1, `LibsignalBinary/Specifications/SignalSession/CliElf.lean`, `file_bytes%` with
SHA-256 pin `43c103ec…`) under `Program.pureMem` (0 overrides, 0 external hooks, 0 pre-run `.data` patches, `AT_HWCAP = 0x2319fb` running ARMv8 hardware AES, SHA-256, SHA-512, SPQR `PMULL`, and LSE outline atomics): every instruction executes directly from plain loaded ELF memory, and the 5 `SampleNTT` entry points (used solely by the `CliReachesSampleNttStuck` excuse) are resolved fail-closed by name from `elf.symbols` via engine `Arm64.Obj.lookupUnique` in `CliBinaryPq.lean` (§5); the third `Symbolic/Theorems/` binary headline, `real_prims_admissible`, proves `RealPrimsAdmissible` and does not mention the run. All `GeneratedLean.*` modules live strictly on the import path of proofs.

### Main from lemmas (historical legacy DSL assembly)

> [!NOTE]
> **Legacy, untrusted.** The promoted Main Theorem `libsignal_cli_pq_secure_elf_binary`
> (`CliBinaryKeygenSecure cliElfBytes`, in `LibsignalCli/HeadlineKeygenClean.lean`, paired with the
> 4 concrete corollaries in `ConcreteProfiles.lean`) and pre-`keygen` KEM-generic intermediate
> `libsignal_cli_pq_secure_elf_binary_any_kem` (`CliBinaryCorrectAndSecureAnyKem cliElfBytes`, in
> `LibsignalCli/HeadlineClean.lean`) are proved and stated in
> `Computational/Theorems/Main.lean` via `ElfHeadlinePq.lean` + `Hop1FlatBound.lean` /
> `CliHeadlineClosed.lean`. This subsection describes the historical `ReductionDsl`-form assembly (`main_of_lemmas`, whose
> pre-#1452 signature shown below also carried `CliElfAddrs` / `resolveCliElfAddrs` /
> `CliReachesOOMElf`), retained only as untrusted lemmas over `Computational/Proofs/LegacySpec/`.

The DSL-form Main lemma (`libsignal_cli_pq_secure_elf_binary_proof`
in `Computational/Proofs/LibsignalCli/ElfHeadlinePq.lean`) is derived from the KEM-generic
intermediate lemma `libsignal_cli_pq_secure_elf_binary_any_kem_proof` (`main_of_lemmas` in
[`Computational/Proofs/LibsignalCli/MainOfLemmas.lean`](../Proofs/LibsignalCli/MainOfLemmas.lean),
applied to the four modular DSL statements `L1`–`L4` as black boxes plus the no-OOM premise
`hNoOOM`) combined with `kyber1024_kem_delta_correct` (`Computational/Theorems/Lemmas.lean`,
DEV-PQ21):

```text
main_of_lemmas :
  SignalPqxdh.Security.PqxdhCorrectAndSecureδ →
  (∀ {Pt} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (ℓ : ℕ), SessionSecure (Pt := Pt) ℓ) →
  (∀ {Pt} (S : SignalPqxdh.Setup) (ℓ : ℕ), ModelSecure (Pt := Pt) S ℓ) →
  CliPqxdhBinaryCorrect bytes →
  (∀ (elf : ElfImage) (addrs : CliElfAddrs),
    ElfImage.parse bytes = .ok elf →
    resolveCliElfAddrs bytes elf = .ok addrs →
    ∀ (i : Inputs), CliPqxdhInputs realPEParams i →
      ¬ CliReachesOOMElf elf addrs i) →
  (∀ {Pt} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (S : SignalPqxdh.Setup) (ℓ : ℕ),
    CliHaltedBoundProp (Pt := Pt) S ℓ) →
  CliPqxdhBinaryCorrectAndSecureAnyKem bytes
```

`libsignal_cli_pq_secure_elf_binary_any_kem_proof` applies `main_of_lemmas` to `headlineδ_proof` (`L1`),
`session_secure_proof` (`L2`), `model_secure_costed_proof` (`L3`),
`libsignal_cli_pq_binary_correct_proof` (`L4`), and `cliElf_noOOM_elf` (`hNoOOM`;
discharged in `ElfHeadlinePq.lean` from `ElfNoOomPlacedInstK.cliElf_noOOM_of_parseK` on `ElfSlicesPqOomH2KM1.h2k_ghostArms_closed` through `ElfDirectBridge.cliReachesOOMElf_iff`), and `libsignal_cli_pq_secure_elf_binary_proof` instantiates it at `kyber1024KemKeyGen` using `kyber1024_kem_delta_correct_proof`. Inside `MainOfLemmas.lean`, the assembly uses
only the CLI-to-model adapter coupling and the atomic costed adapter program (`CliPqAdapterCoupling.lean`,
`CliPqKeyIndStep.lean`, `CliPqStartStep.lean`, `CliPqAdapterSmStep.lean`, `Computational/Proofs/E2E/Dsl/AtomicLift.lean`),
depending on `std3` alone (`L3` is unconditional at `ki := pqxdhKeyIndImpl1KeyReal S P`).

### Reproducing the trusted base and per-theorem axioms

[`scripts/TrustedClosure.lean`](../../scripts/TrustedClosure.lean) starts from the *type* of each
headline theorem. It collects, transitively, every constant reachable through the types and bodies
of definitions, abbreviations, instances, inductive types, and structures. It does not unfold
proofs: a theorem met inside a definition is listed by name and type only, because its proof body
does not change what the statement means. "Code lines" exclude blank lines and comments; "Lines
(with docs)" are the union of the source ranges of the unfolded constants, doc comments included
(for Tier 1, the full length of the T files; a theorem file declares theorems only, so no constant
of it is unfolded). The `Arm64.*` modules come from two Lake packages in `arm64-semantics`
(`Arm64.Trusted.*` from the nested `arm64` package, `Arm64.Testing.*` from `Arm64/Testing`), so
[`scripts/trusted-closure.sh`](../../scripts/trusted-closure.sh) merges both `.olean` directories on
`LEAN_PATH` before running `scripts/TrustedClosure.lean`.

After installing the prerequisites in [`README.md`](../../README.md), build the default library and
`CliElfLib`, then run `scripts/trusted-closure.sh`:

```bash
# 1. Build the default library and the SHA-256-pinned stock `ld.lld` CLI ELF library (`CliElfLib`):
lake exe cache get
ulimit -S -s 524288
export LAKE_RESTORE_ARTIFACTS=true
export LEAN_NUM_THREADS=8   # ~1 worker per 4 GiB of free RAM
lake build
./scripts/cli-elf-stock --stdbin --build
./scripts/cli-elf-stock --stdbin --verify-pin --lean-mod LibsignalBinary/Specifications/SignalSession/CliElf.lean
lake build CliElfLib

# 2. Default computational headlines (`L1`, `L2`, `L3`, and `KyberDelta` in `Computational/Theorems/Lemmas.lean`; `openHeadlineDefs = #[]`):
./scripts/trusted-closure.sh --out-dir /tmp/closure-default

# 3. All 9 promoted banner theorems (`L1`, `L2`, `L3`, `KyberDelta`, `Main`, `L4`, `SymAdmReal`, `SymRefines`, `SymSecure` in `scripts/trust_banner_headlines.txt`):
./scripts/trusted-closure.sh --headlines-file scripts/trust_banner_headlines.txt --out-dir /tmp/closure-banners

# 4. The 15 `symbolicHeadlines` (`Symbolic/Theorems/` and `Symbolic/Tests/ExternWitness.lean`):
./scripts/trusted-closure.sh --symbolic --out-dir /tmp/closure-symbolic

# 5. Any single theorem (e.g. the model-run theorem `libsignalCliPqSecure_holds`):
./scripts/trusted-closure.sh --out-dir /tmp/closure-model-run \
  --headline libsignal_cli_pq_secure:CryptoVerification.E2E.libsignalCliPqSecure_holds:Computational.Proofs.LibsignalCli.HeadlinePqCliClosed
```

Each run exits `1` if Rule 5 is violated (any definition from a proof tree unfolded in a headline's
statement closure) and writes three artifacts in `--out-dir`:
- `trusted_closure.md`: per-tier file, constant, code-line, and line-with-docs summary tables, plus
  the exact kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) of every requested headline;
- `trusted_closure.csv`: one row per reached constant (`name`, `kind`, `unfolded`, `tier`, `file`,
  `start_line`, `end_line`, `code_lines`, and `headlines` listing which theorems reach it); and
- `trusted_banners.csv`: per-module banner classification (`B1`–`B4`), definition/theorem counts,
  and the exact `trusted_names` and `untrusted_definitions` lists (§3).

To independently replay the headline proofs from scratch in a fresh Lean kernel and check that
their statements match the challenge specifications up to syntactic identity with only `std3`
axioms, run [`comparator/run.sh`](../../comparator/run.sh) (see [`README.md`](../../README.md),
"Verify Headline Theorems with Comparator").

**Single-theorem summary (`libsignalCliPqSecure_holds`).** Across all tiers the closure of
`libsignalCliPqSecure_holds` has 379 files, 7,295 constants unfolded (of 8,431 reached), 17,350 code
lines, and 26,651 trusted lines with docs. You read the 17 T files in its closure in full: 6,774 lines (4,187 code lines), of which 3,424 lines (2,476 code
lines) belong to declarations the statement uses, plus `HeadlinePqCliClosed.lean` (53 lines, 28 code lines).
Together with Tier 2 (12,315 lines / 9,945 code lines across 82 files), you read **14,160 code
lines** (**19,142 lines with docs**) of this repository (or **15,541 code lines** / **21,509 lines with docs** reading all 25 T files); to trust all 4 default-library items (`L1_OPEN`–`L3_OPEN` and `KyberDelta`), **13,990 code
lines** (**19,944 lines with docs**; **14,560 code lines** / **20,675 lines with docs** including `Main_OPEN`). Lean checks the remaining **1,404,821 lines** of the 1,624
repository files outside T in `HeadlinePqCliClosed.lean`'s import closure (0 generated files sit on `HeadlinePqCliClosed.lean`'s import path; the generated files live strictly on the proof import path of `CliElfLib`), for you.

**Import closure versus trusted closure.** `HeadlinePqCliClosed.lean` imports 19 of the 25 T files.
Even the import closure over-counts what you read: some imported files are mostly specifications
or proofs for other layers (for example `LibsignalBinary/Specifications/LibsignalTripleRatchet.lean`,
729 lines, of which 23 — the interface `SpqrModel`, 6 code lines — are in the union closure of the default-library items).
Quote the trusted closure, not the import closure.

### Structured vs. flat leaf-assumption session bounds

All `ReductionDsl` operator tables and target interfaces are unified in
`AtomicOps.lean` and `TargetCodecs.lean` (via `Ops.sum` bundles over shared `atomicSig ℓ Pt`), with
`simFig8`, `simDeliverForge`, `epoch0Red`, and `uniformStartRed` carried as
cost-checked `CostedReduction` fields of `SessionCostedReductions` (`StatementComposed.lean`), so
zero uncosted distinguishers appear in `Computational/Specifications/`. `Main`'s concrete per-session bound
(`bhPrefixFullBoundMixV1With`, `refuseCorrB0`, `hiddenSaltMixtureBound`, plus `2 * CliKemFailProb`) preserves the modular multi-hop `L2`/`L3` mixture structure rather than collapsing into a single flat existential
leaf-assumption sum (`Σ c_i * ε_i(R_i)` plus statistical terms and the top-level `MlKem.KemFailBad` term `2 * sessionKemFailProb` / `2 * CliKemFailProb`):
- `ReductionDsl` does not yet include a sequential `CostedReduction` composition combinator in
  `Computational/Proofs/` to collapse `L_bh`, `R_e2e`, and the `SessionCostedReductions` hops into
  single-stage leaf adversaries directly in `Main`'s statement (three leaf challenger interfaces,
  `aes256PrfIface`, `hmacPrfIface`, and `leafSigAndDdhIface`, are defined in `TargetCodecs.lean`
  for future leaf-level composition and remain outside the headline closures).
- Removing `refuseCorrB0` and the `∫⁻ ... ∂𝒟[oa]` mixture structure from `Main`'s statement would
  require lifting the session reduction composition into `MainOfLemmas.lean` while keeping `L2`
  (`SessionSecure`) as the modular intermediate statement.

## 2. Tier 1: the statement files (T)

Read them in this order.

In this section `libsignalCliPqSecure_holds` is the model-run theorem in `HeadlinePqCliClosed.lean`
(statement `LibsignalCliPqSecure`, a corollary in `Computational/Proofs/`, §7). The word-RAM CLI
security statement `CliPqxdhSecurityForRAM` lives in `Computational/Specifications/LibsignalCli/HeadlineRAM.lean`,
and its optional excused-abort term `withExcusedAbortTerm` in `Computational/Specifications/LibsignalCli/ElfNative.lean`;
both use `StatementPqOomGame.lean` for `CliPqxdhFlagProb` and `CliKemFailProb` (§3). The legacy DSL
`CliPqxdhSecurityFor` is in untrusted `Computational/Proofs/LegacySpec/LibsignalCli/StatementPqElf.lean`.

This first table holds the SM-mode statement files that the CLI theorems share with the session
model; the CLI's own specifications and its PQXDH-mode statements are in the last table of this
section. Closure counts are measured over the 4 default-library items (`L1_OPEN`, `L2_OPEN`, `L3_OPEN`, and `KyberDelta`).
`SchemeModel.lean` (trusted in
part: `serializedPartyAddresses`, `partyDeviceId`, `partyIdentityKeyBytes`, `partyIdentityKey`, `partyAddressName`) is Tier 2, and `EffSalt.lean` (`**Checked by Lean.**`) is outside all headline closures: neither is a T file.

| File | Defines | Code lines (in closure / file) | Lines with docs (in closure / file) |
|---|---|---:|---:|
| `LibsignalBinary/Specifications/LibsignalE2E/SchemeModel.lean` | the parties, `spqrOffSessionParams`, `initKeysE`, `Reach` and the models `sendModelSpqrOff` / `recvModelSpqrOff` | 8 / 55 | 20 / 168 |
| `LibsignalBinary/Specifications/LibsignalE2E/State.lean` | the state, `binStateOf`, `encodeRecord`, `shortCiphertext`, `spqrOffB` (`38 / 67` code lines and `76 / 177` lines across the 8-headline union) | 11 / 67 | 34 / 177 |
| `LibsignalBinary/Specifications/LibsignalE2E/HooksCommon.lean` | `**Checked by Lean.**` (not in T): the proof-side formatting hook helpers (`fmtWriteHook0`, `formatInnerHook0`) and `writeVecHeader` (whole-function AES-CBC hooks `aesEncHook0` / `aesDecHook0` and byte/output helpers `aesInput`, `aesKey`, `aesIv`, `aesEncOut`, `aesDecOut` live in untrusted `LibsignalBinary/Proofs/E2E/AesHooks0.lean`; bump-allocator, `mem*`, whole-function `aesEncHook`/`aesDecHook`, `String::clone`, time, and `extraImagePanicNames` / `isImagePanicSymbol` / `withImagePanics` definitions live in `LibsignalBinary/Proofs/SpecLemmas/SignalSession/HooksCommonLegacy.lean`). No theorem of the default library or `Computational/Theorems/Main.lean` unfolds it under `Program.pureMem` (`0` overrides, `0` external hooks) | 0 / 13 | 0 / 51 |
| `LibsignalBinary/Specifications/CryptoGames/AEAD/EffSalt.lean` | `**Checked by Lean.**` (not in T): `effectiveHkdfSalt`, `fit32`, and `effectiveHkdfSalt32` (the effective 32-byte HKDF salt, DEV-LS25; imports only Mathlib). Used only by legacy `effectiveHkdfSaltBytes` (`Auth/Game.lean`, for `Computational/Proofs/LegacySpec/`) and proof-side `Computational/Proofs/CryptoGames/AEAD/HKDFProofDefs.lean` (`msgKeys_effSalt`); `0` definitions unfolded in any headline or OPEN word-RAM statement | 0 / 11 | 0 / 44 |

`Computational/Tests/Guards/SessionCliGuards.lean` (last table of this
section) contributes no constant to the statements; it checks `idOfE_ne_cli` (`partyIdentityKey .A ≠ partyIdentityKey .B`, §5; on the ELF-direct headlines, the `5` `SampleNTT` addresses are resolved uniquely by name from `elf.symbols` via `Arm64.Obj.lookupUnique` in `CliBinaryPq.lean`, cross-checked against the extracted objects and placement in untrusted `ElfDirectBridge.cliElf_symtab_agrees_with_placement` and `CliLabelsFromObjects` in `LibsignalBinary/Proofs/Placed/CliLabels.lean`). The deviations of the CLI statements are listed in
[`DEVIATIONS.md`](DEVIATIONS.md) (`DEV-CLI*`, `DEV-E*`, `DEV-M*`); the text there is
authoritative.

### PQXDH model-level definitions (used by `L1`'s OPEN statement `PqxdhCorrectAndSecureRAMδ`)

Read them in this order (`Computational/Specifications/{Pqxdh,Assumptions}/`):

| File | Tier | Defines |
|---|---|---|
| `Computational/Specifications/Assumptions/KemCorrect.lean` | Tier 2 | `kemHonestExchangeFails`, `KemDeltaCorrect`, `CryptoWellFormedDh`, `CryptoWellFormedKemδ`, `CryptoWellFormedPrimitivesδ` (extending `WellFormedPrimitivesδ` from `Model.lean`). The legacy DSL statement `PqxdhCorrectAndSecureδ` and its reduction bundles (`HeadlineDelta.lean`, `Headline.lean`, `Auth/Headline.lean`, `CostedBudgets.lean`) are untrusted, under `Computational/Proofs/LegacySpec/Pqxdh/Security/`; the word-RAM statement and its bound functions are in `Pqxdh/Security/HeadlineRAM.lean` and `BoundsNative.lean` (word-RAM table below) |
| `Computational/Specifications/Pqxdh/Security/Auth/Game.lean` | Tier 1 (`**Trusted: definitions used by the statement.**`) | the `Auth`/`FirstMsg` game read by `PqxdhAuth1KeySecureδ`: the key-schedule and AEAD assumptions `AeadIndCpa`, `PrfHmac`, `PrfChainKey`, `PrfMsgKeys` (with `prfMsgKeysSpec`, `prfHmacSpec`), the first root-KDF random oracle `evalRootKdfOrRo`, the shared `Auth` oracle body and experiment (`AuthQuery`, `AuthResponse`, `AuthState`, `AuthAdversary`, `authSpec`, `runAuthSend`, `pqxdhAuthImpl`, `pqxdhAuthExpCore`, `pqxdhAuthExp`, `AuthAdvantage`), its query budget (`HasQueryBound (AuthAdversary S)`, with the online-query predicate `isAuthOnlineQuery` bounding `q_on`), the closed-form bound (`rootKdfRoTerm`, `pqxdhAuthBound`), and the one-key game (`pqxdhAuthExpCoreWith`, `pqxdhAuthImpl1Key`, `pqxdhAuth1KeyExp`, `Auth1KeyAdvantage`) |
| `Computational/Specifications/Pqxdh/Bound.lean` | Tier 1 (`**Trusted: the statement.**`) | `pqxdhKeyIndBoundActive` with the active counts `activeIdCount`, `activeSpkCount`, `activeOpkCount`, `activeSendCount`, `activeSendOpkCount`, `activeDhCount`, `pqxdhKeyIndBound` and `kemDecapsFailureTerm` (`pqxdhAuthBound` and `rootKdfRoTerm` for the `Auth` game are in `Computational/Specifications/Pqxdh/Security/Auth/Game.lean`) |
| `Computational/Specifications/Pqxdh/Game.lean` | Tier 1 (`**Trusted: the statement.**`) | the multi-user `KeyInd` oracle implementation `pqxdhKeyIndImpl` and state `KeyIndState`, query budgets (`Setup`, `QueryBudget` with `q_on`, `isKeyIndOnlineQuery`), the game-query selectors `isGameQuery` and `isGameQueryOfKind`, and cleanliness predicates (`keyIndInitCorruptionClause`, `isKeyIndInitStillFresh`, `isKeyIndRespStillFresh`, `allTestedClean`). Note: standalone Lemma 1 verifies signatures via `resolveSigPk` on `pow8`-equivalent peer `bundle.ikB` (DEV-PQ33), whereas Lemma 3 and Main CLI reject `pow8`-twins `bundle.ikB ≠ entry.ikAPk` via DEV-C15. `evalRootKdfOrRo` and Game 2 (`Auth`) are in `Computational/Specifications/Pqxdh/Security/Auth/Game.lean`; the standalone two-key `pqxdhKeyIndExp` / `KeyIndAdvantage` is in `Computational/Proofs/SignalPqxdh/TwoKeyAndAuthGames.lean` |
| `Computational/Specifications/Assumptions/Assumptions.lean` | Tier 1 (`**Trusted: the statement.**`) | the three cryptographic assumptions of Lemma 1: `GapDhWithSign` (single-pair X25519 Gap-DH modulo `pow8` with an XEdDSA signing oracle on the first challenge key, DEV-PQ17), `KemShCr` (Kyber-1024 semi-honest collision resistance), and `GapSigEufCma` (XEdDSA EUF-CMA with the X25519 decisional DH oracle), together with `sigAndDdhSpec`, `primSpec`, `primQueryBudget`, `gdhPrimQueryBudget`, and `gdhQueryBudget`. The key-schedule and AEAD assumptions of Lemma 1's `Auth` conjunct (`AeadIndCpa`, `PrfChainKey`, `PrfMsgKeys`, `PrfHmac`) are in `Computational/Specifications/Pqxdh/Security/Auth/Game.lean`. Standalone two-key assumptions (`GapDH`, `SigEufCma` in `Computational/Proofs/SignalPqxdh/TwoKeyAndAuthGames.lean`, and `KemIndCca`, `HkdfRO`, `RootKdfRO`, `AeadIntCtxt`, `AeadMuIntCtxt`, `IkTwoKeyIdealisation`, `CryptoWellFormedPrimitives` in `Computational/Proofs/SpecLemmas/SignalPqxdh/Assumptions.lean`) and SHA-512 random-oracle reductions from `GapDhWithSign` and `GapSigEufCma` to `GapDH` under `XeddsaCurveLaws` (`Computational/Proofs/SignalPqxdh/XeddsaRom/`) are outside the trusted base |
| `LibsignalBinary/Specifications/SignalPqxdh/Model.lean` | Tier 1 (`**Trusted: the statement.**`) | the pure PQXDH handshake and 5-step first-message key schedule (`Primitives`, `WellFormedKemδ`, `WellFormedSpqr`, `WellFormedDh`, `WellFormedSig`, `WellFormedKdf`, `WellFormedAead`, `WellFormedPrimitivesδ`, `initiateKeys`, `acceptKeys`, `initiate`, `accept`, `PqxdhCorrect`; `WellFormedPrimitives` with `kem_corr` is in `LibsignalBinary/Proofs/SpecLemmas/SignalPqxdh/ModelProofDefs.lean`), and the first-message MAC input (`firstMsgAD`, `firstMsgHdrLen`, `aeadMacInput`: prost's field order, DEV-PQ31) |

The `ReductionDsl` kernel (`Core.lean`, `Samplers.lean`, `AtomicOps.lean`, `TargetCodecs.lean`) stays under
`Computational/Specifications/Reductions/ReductionDsl/`, but no headline statement imports it
(`scripts/check_dsl_free_closure.py`); it is used only by the untrusted legacy statements and proofs.

### PQXDH concrete-security ("form 2") statements: untrusted legacy

The form-2 statements (`SignalPqxdh.Security.PqxdhConcreteδ`, `PqxdhKeyIndConcreteδ`,
`PqxdhAuth1KeyConcreteδ`, with the insecurities `InSec*`) and their word-RAM adversary and wire
definitions (`RAMComputesWithin`, `IsGameAdvRAMWithin`, `ifaceWire`, `wireMacros`, …) are not a
headline and are not trusted. They moved verbatim to
`Computational/Proofs/SignalPqxdh/Concrete/Form2Spec/{ConcreteSecurity,RAMAdversary,RAMWire}.lean`
(commit `5b230a077a9`); `RAMWire.lean` depends on the `ReductionDsl` codecs, now at
`Computational/Proofs/ReductionDsl/Spec/WordCodec.lean`.

### Word-RAM ("form 1") counterparts of the four headlines (DSL-free statements)

For each of the four headlines (Lemma 1 `PqxdhCorrectAndSecureδ`, Lemma 2 `SessionSecure`, Lemma 3
`ModelSecureCosted`, and the Main Theorem `CliPqxdhBinaryCorrectAndSecure(AnyKem)`), these files give a
statement with the same quantifiers, hypotheses, and advantage bounds. The difference is that each
`ReductionDsl` reduction family is replaced by a bundle of word-RAM transducers
(`OracleRAMTransducer` / `TwoStageRAMTransducer`, in `Computational/Specifications/MainSecurity/OracleWordRAM.lean`;
its phase-halting predicates are answer-bounded, see below). Each statement asserts that for every word size `w` in the window (`RAMWordWindow`) and every wire
bound `n` above the statement's minimum, transducers `R` exist with every member resource-bounded. The bounds
are `RAMTransducerBounded` at a linear `ramBudget w n T` with `T = ramTime c q n`, a per-kind `RAMKindBudget`,
and, for two-stage transducers, a single 1× total cap `RAMTwoStageTotalTime` on stage 1 plus stage 2. These
are the DSL `totalCost`, per-kind, and query caps with the DSL step budgets copied in as literals
(`stepCostBudgetRAM`, `ratchetCostBudgetN`, `bhE2ECostBudgetByKindN`, …). Every adversary bound is
stated at `R.eval A`. The hypotheses added relative to the DSL statements are:
- `AllGameQueriesFit n A`: the adversary's game queries fit in `n` bits;
- `RAMWidthOK w (2 · T) n`: twice each time budget used is addressable;
- `n ≥ *WireMin` and `n ≤ ramWireMax = 2 ^ 20` (`RAMCore.lean`);
- `SignalPqxdh.SetupFits32 S` (`Pqxdh/Security/HeadlineRAM.lean`): each of the six PQXDH `Setup`
  replication bounds `S.N_*` is at most `2 ^ 32`. Added to `PqxdhKeyIndRAMδ`, `PqxdhAuth1KeyRAMδ`,
  `ModelSecureRAM`, `CliPqxdhSecurityForRAM`, `CliPqxdhSecurityForAnyKemRAM` (the statements that
  take a PQXDH `Setup`; `SessionSecureRAM` takes none and gets only `n ≤ ramWireMax`).

Round-2 trusted edits (all statements above):
- `RAMWordWindow w` is `64 ≤ w ∧ w ≤ 192` (was `35 ≤ w`): a word holds a 64-bit length and every
  `Fin` index of a `2 ^ 32` setup. This only shrinks the set of word sizes the statements quantify
  over.
- `RAMPhaseHalts` / `RAMPhaseHaltsCont` (`OracleWordRAM.lean`) take an answer allowance `nAns` and
  quantify over `supportAnsLe nAns` (paths on which every oracle answer's query/answer encoding
  exceeds the query's encoding by at most `nAns` bits; coins unrestricted) instead of the raw
  `support`. Every caller in `OracleWordRAM.lean` (and in the now-untrusted form-2 `RAMAdversary.lean`) instantiates
  `nAns := n_in`. Longer answers cannot be written back in any fixed time (`ramStep` faults on
  answers that do not fit a word). `RAMNative.lean` adds `AnswersFitLe nAns impl` (every answer of
  a real oracle implementation fits that allowance), for use where an obligation must cover every
  run against a concrete implementation.
**Primitives as oracles, caps with `capQ`.** No statement has a macro table. The reductions reach
cryptographic primitives as oracle queries answered by trusted implementations: `primSpec` /
`primImpl` for PQXDH (`Assumptions.lean`) and `sessPrimSpec` / `sessPrimImpl` for the session,
composition and CLI statements (`Session/PrimOracle.lean`). Each query is charged RAM time like any
other oracle call. Per-class query caps are `capQ` / `capQ₀` (`MainSecurity/BitCodec.lean`), applied
inside the adversary maps of the statements; the cap bookkeeping is part of the adversary-class
definition and is not charged RAM time. The kernel (`OracleWordRAM.lean`) still has `RAMMacros` and
`RAMInstr.macro`, but every headline statement instantiates `RAMMacros.none`, so no macro is ever
executed (deleting them is a recommended follow-up, see "Known statement-shape limitations" below).
Lemmas 1–3 and the Main Theorem are these statements, and all four are **OPEN** (not stated as theorems).
`scripts/check_dsl_free_closure.py` checks that the transitive import closure of every file below (and of
`Session/PrimOracle.lean` and `LibsignalCli/Kyber1024Delta.lean`) contains no module under `Reductions/ReductionDsl/`.
`RAMCore.lean` holds the seven definitions (`ramTimeK`, `ramTime0`, `ramQueryIOK`, `ramTime`, `adviceBudget`,
`RAMWordWindow`, `RAMWidthOK`) that `RAMNative.lean` and `RAMWire.lean` (form 2, now untrusted) used to each declare, with byte-identical
bodies, in `MainSecurity.RAMBound`; the duplicate declarations made the two files impossible to import together.
The refactor moves each definition verbatim (same term) and changes no statement; only the `RAMWordWindow`
docstring merges the wording of the two copies.

| File | Tier | Defines | Lines (file) |
|---|---|---|---:|
| `Computational/Specifications/MainSecurity/OracleWordRAM.lean` | Tier 2 (`**Trusted in part.**`: **`33` of `75` top-level definitions / `103` constants / `243` code lines** in promoted `HeadlineAbstract.lean`, down `-62.5%` from Form-1 `HeadlineRAM`'s `68` of `75` / `225` constants / `648` code lines) | the oracle word-RAM model: promoted `HeadlineAbstract.lean` unfolds through `RAMAdversaryNative.lean` the word-RAM machine (`Fits`, `RAMBinOp`, `RAMCond`, `RAMInstr`, `RAMProgram`, `ramProgramBits`, `RAMData`, word packing/unpacking, `RAMCfg`, `RAMStep`), `RAMMacros`/`RAMMacros.none`, `ramStep`/`ramStepWithin`/`ramRunWithin`, `RAMSnapshot`/`ramLoad`/`ramRunPhase`, **`evalOracleRAM`**, and **`evalRAMPhase`**; the remaining `42` top-level definitions (`ramRun`, `supportAnsLe`, `RAMPhaseHalts`/`RAMPhaseHaltsCont`, `RAMBudget`/`TwoStageRAMBudget`, boundary wire structures `WireCodec`..`TwoStageWireSpec`, `OracleRAMTransducer`, `TwoStageRAMTransducer`, `RAMTransducerBounded`, `RAMTwoStageBounded`, and `*IO`/`*LoopIO` helpers) are outside all promoted `HeadlineAbstract.lean` closures | 1,072 |
| `Computational/Specifications/MainSecurity/RAMCore.lean` | Tier 2 (`**Trusted in part.**`: all definitions except `adviceBudget` are unfolded by `HeadlineAbstract.lean`) | linear budget `ramTime` (`ramTimeK`, `ramTime0`, `ramQueryIOK`), `adviceBudget` (intermediate `HeadlineRAM.lean` only), `RAMWordWindow` (`64 ≤ w ≤ 192`), `RAMWidthOK`, `ramWireMax = 2 ^ 20` (L1 and Clause 2 of L3/Main; L2 and Clause 1 carry no `n ≤ ramWireMax` cap); imports only `Mathlib.Data.Nat.Log` | 96 |
| `Computational/Specifications/MainSecurity/RAMNative.lean` | Untrusted (`**Checked by Lean.**` under promoted `HeadlineAbstract.lean`; used only by intermediate Form-1 `HeadlineRAM.lean`) | imports `RAMCore.lean`; the native wire `nativeWire` / `nativeGameCodec`, `unifBridge`, `fitBridge`, `ramBudget`, `ramBudget2`, `RAMTwoStageTotalTime`, `ramKindIO`, `RAMKindBudget(2)`, `AllGameQueriesFit`, `AnswersFitLe` | 195 |
| `Computational/Specifications/MainSecurity/SessionCodecs.lean` | Tier 2 (`**Trusted: definitions used by the statement.**`) | the session-state `BitCodec` instances (moved verbatim from `Computational/Proofs/ReductionDsl/Spec/SortCodec.lean`) | 133 |
| `Computational/Specifications/Pqxdh/Security/NativeCodecs.lean`, `BoundsNative.lean` | Tier 2 (`NativeCodecs.lean`: `**Trusted: definitions used by the statement.**`; `BoundsNative.lean`: `**Trusted in part.**`, `9` of `10` definitions, all except `pqxdhKeyIndAdvantageBoundδ`) | native `BitCodec`s of the PQXDH `KeyInd`/`Auth`/assumption oracle specs; the Lemma 1 bound functions (moved verbatim from `HeadlineDelta.lean`), the kind counts, and the literal step budgets `stepCostBudgetRAM` / `stepCostBudgetSplitRAM` | 511 + 136 |
| `Computational/Specifications/Pqxdh/Security/HeadlineRAM.lean` | Superseded intermediate Form-1 (`**Checked by Lean.**`; replaced as `L1` headline by `Pqxdh/Security/HeadlineAbstract.lean`) | `SetupFits32`, `authWireMin = 2 ^ 19`, `RAMRedOK`, `RAMRed2OK`, the assumption-adversary wrappers `*AdvOf`, `pqxdhRAMTime`, `PqxdhKeyIndRAMδ`, `PqxdhAuth1KeyRAMδ`, `PqxdhRAMδ`, `PqxdhCorrectAndSecureRAMδ` | 416 |
| `Computational/Specifications/Session/NativeCodecs.lean`, `BoundsNative.lean`, `SpkModelNative.lean`, `ComposedNative.lean`, `ACD19/Ratchet/LibsignalBoundNative.lean` | Tier 2 (`NativeCodecs`, `BoundsNative`, `SpkModelNative`: `**Trusted: definitions used by the statement.**` / `**Checked by Lean.**` for `HeadlineRAM`-only defs; `ComposedNative`: `**Trusted in part.**`, `7` of `25` defs unfolded by `HeadlineAbstract.lean`; `LibsignalBoundNative`: `**Trusted in part.**`, `7` of `13`) | `OracleRangeCodec` / `nativeGameCodecR` and the SM-spec codecs; the session bound functions (`sessionAdvantageBoundG` and its components) with the literal budgets `ratchetCostBudgetN`, `fsRatchetCostBudgetN`, `spkHopBudgetN`, …; `Encaps1Total`, `refineConst`, `eps0IdealUnit`, `DhKerUniform`, `smSchemeCoinLogged`, `gameRCoinLogged`, `sessionKemFailProb` | 186 + 345 + 56 + 300 + 133 |
| `Computational/Specifications/MainSecurity/BitCodec.lean` | Tier 2 (`**Trusted in part.**`: `BitCodec`, `LawfulBitCodec`, `bitsToNat`, `natToBits`, and 14 canonical boundary instances are unfolded by `HeadlineAbstract.lean`; `CanonBitCodec` and `capQ`/`capDec`/`capImpl`/`capQ₀` are used only by intermediate Form-1 `HeadlineRAM.lean`) | `BitCodec`, `LawfulBitCodec`, `CanonBitCodec`, and the intermediate Form-1 query caps `capDec`, `capImpl`, `capQ`, `capQ₀` | 221 |
| `Computational/Specifications/Session/PrimOracle.lean` | Tier 1 (`**Trusted: the statement.**`, listed in `defaultStatementFiles`; a `check_dsl_free_closure.py` root) | the session primitive oracle `sessPrimSpec ℓ Pt` (one query constructor per `SessOp`: `sym`, `grp`, `spqr`, `ptEnc`, `ptDec`, `curve`, `samplePt`) and its implementation `sessPrimImpl` (each non-sample op is `pure` of its eval clause, a literal copy of the `AtomicOps` clause; `samplePt` is uniform), the `Atomic*Op` enums and pure helpers (moved verbatim from `AtomicOps`, still in `namespace ReductionDsl`), structural `BitCodec`s and `Inhabited` ranges | 642 |
| `Computational/Specifications/Session/HeadlineRAM.lean` | Superseded intermediate Form-1 (`**Checked by Lean.**`; replaced as `L2` headline by `Session/HeadlineAbstract.lean`) | the session transducer bundles `SpkRAMReds`, `Fig8RAMReds`, `FsRAMReds`, `SessionRAMReds` and their `toMaps`, `SessionRAMRedsOK`, `SessionMapsCaps`, `sessionRAMTimeMax`, `SessionSecureRAM` | 746 |
| `Computational/Specifications/Game/BinaryHarnessNative.lean`, `Composition/ModelBoundsNative.lean` | Tier 2 (`**Trusted: definitions used by the statement.**`) | the DSL-free part of `StatementBinaryHarnessCore.lean` (driver, guard, `CliGameAdversary`, `bhE2ECostBudgetByKindN`, moved verbatim), `ModelAdversaryPerInstanceBounded` | 1025 + 62 |
| `Computational/Specifications/Composition/HeadlineRAM.lean` | Superseded intermediate Form-1 (`**Checked by Lean.**`; replaced as `L3` headline by `Composition/HeadlineAbstract.lean`) | `ModelRAMReds`, `ModelRAMRedsOK`, `modelRAMTime(ByKind)`, `ModelSecureRAM` | 378 |
| `Computational/Specifications/LibsignalCli/ElfNative.lean` | Tier 2 (`**Trusted: definitions used by the statement.**`) | `realUnreachedPrims`, its concrete fields, `CliPqxdhExcusedAbort`, and `withExcusedAbortTerm` (moved verbatim from `StatementPqElf.lean`) | 140 |
| `Computational/Specifications/LibsignalCli/HeadlineRAM.lean` | Superseded intermediate Form-1 (`**Checked by Lean.**`; replaced as Main headline by `LibsignalCli/HeadlineAbstract.lean`) | `CliRAMReds`, `CliAdapterRAMOK`, `KeyIndRAMRedsOK`, `CliRAMRedsOK`, `CliRAMWidthOK`, `CliRAMConclusion`, `CliPqxdhSecurityFor(AnyKem)RAM`, `CliPqxdhElfSecure(AnyKem)RAM`, `CliPqxdhBinaryCorrectAndSecure(AnyKem)RAM` | 435 |
| `Computational/Specifications/MainSecurity/RAMAdversaryNative.lean` | Tier 2 (`**Trusted in part.**`; `check_dsl_free_closure.py` root) | reduction-free native word-RAM adversary classes (`ShortAnsAt`, `eqOnAnsAt`, `ramRunHaltsAt`, `RAMPhaseHaltsStepAt`, `ramCanonQueriesWhere`, `RAMComputesWithinCanonWhere`, `GameAdvRAMWithinAt`, `TargetRAMWithin`, `TargetRAMWithin2`, `ramLinkFactor`, `linkOverhead`, `routeUnifAssoc`) | 392 |
| `Computational/Specifications/Pqxdh/Security/HeadlineClean.lean` (plus `AbstractInSec.lean`, `PqxdhBudgets.lean`) | Tier 1 (`**Trusted: the statement.**`; `check_dsl_free_closure.py` root) | clean modular, reduction-free Lemma 1 (`PqxdhScenario`, `PqxdhCorrectAndSecure`, `PqxdhKeyIndSecure`, `PqxdhAuth1KeySecure`, `InSecGapSig`, `InSecKemShCr`, `InSecGapDh`, `InSecPrfCk`, `InSecPrfMsgKeys`, `InSecAeadCpa`, `InSecPrfHmac`, `pqxdhTimeH`; supersedes quarantined monolithic `HeadlineAbstract.lean`) | — |
| `Computational/Specifications/Session/HeadlineClean.lean` (plus `AbstractInSec.lean`, `SessionBudgets.lean`) | Tier 1 (`**Trusted: the statement.**`; `check_dsl_free_closure.py` root) | clean modular, reduction-free Lemma 2 (`SessionScenario`, `SessionSecure`, `SessionGroupAndKemOK`, `InSecCka`, `InSecPrng`, `InSecChainPrg`, `InSecSaltPrf`, `InSecMultiWireOtcca`, `InSecRootPrg`, `InSecExtractPrf`, `InSecExpandPrg`, `sessionAbstractBound`; supersedes quarantined monolithic `HeadlineAbstract.lean`) | — |
| `Computational/Specifications/Composition/HeadlineClean.lean` (plus `AbstractInSec.lean`, `ModelBudgets.lean`) | Tier 1 (`**Trusted: the statement.**`; `check_dsl_free_closure.py` root) | clean modular, reduction-free 2-clause Lemma 3 (`ModelScenario`, `ModelSecure`, `MPrimGA`, `InSecKeyInd1KeyRealMPrim`, shared-RO Clause-2 `KeyIndRoSoundMPrimAt` (`DEV-CLI16`), `evalSessMPrimInSecs`, `ModelKemFailProb`; supersedes quarantined monolithic `HeadlineAbstract.lean`) | — |
| `Computational/Specifications/LibsignalCli/HeadlineKeygenClean.lean`, `ConcreteProfiles.lean`, `HeadlineClean.lean` | Tier 1 (`**Trusted: the statement.**`; `check_dsl_free_closure.py` root) | clean direct-style, L4-decoupled `keygen`-backed Main Theorem (`CliKeygenRunnerSecure`, `CliBinaryKeygenSecureAt`, `CliBinaryKeygenSecure` in `HeadlineKeygenClean.lean`), 4 `keygen`-backed concrete `(t, ε) → (t', ε')` / contrapositive refutation corollaries (`CliBinaryConcreteSecureClause{1,2}`, `CliBinaryAttackBreaksClause{1,2}` in `ConcreteProfiles.lean`), and pre-`keygen` KEM-generic intermediate (`CliBinaryCorrectAndSecureAnyKem` in `HeadlineClean.lean`; supersedes quarantined monolithic `HeadlineAbstract.lean`) | — |

### The CLI statements, the PQXDH-mode models and the shared PQXDH definitions (`LibsignalBinary/Specifications/SignalSession/`, `Computational/Specifications/{Game,LibsignalCli,Session,Composition,Reductions/Pqxdh,Reductions/ReductionDsl}/`, `Computational/Tests/Guards/`)

| File | Tier | Defines |
|---|---|---|
| `LibsignalBinary/Specifications/LibsignalE2E/PqxdhHooksCommon.lean`, `PqxdhInputs.lean` | Tier 1 (`PqxdhInputs.lean` in the default closure); `PqxdhHooksCommon.lean` is not in T (**Checked by Lean.**, outside `CliBinaryPq.lean`'s imports, with `0` of its 12 definitions unfolded under `Program.pureMem`) | the proof-side PQXDH + SPQR hook functions (`compress512Hook`, Kyber1024 `kemEncapsHook`/`kemDecapsHook`, and the 5 `libcrux_ml_kem::mlkem768` hooks over `Q.K : MlKem`, used only for untrusted ghost-table replay; all 7 Ed25519/scalar curve-core operations are closed in `modelPrims` over `VerifiedLibraries.Common.EdPoint`, and `libcruxHmacHook`, `spqrHookTable`, and `pqxdhHookTable` live in proof-side `LibsignalBinary/Proofs/SpecLemmas/SignalSession/PqxdhHooksLegacy.lean`); the 4-field free primitive bundle `PqxdhPrims` (`F512`, `encaps`, `decaps`, `K`), the parameters `PEParams`, typed inputs `LocalIdentity` and `PreKeyBundleFields`, and the byte bridge `ofU8` / `toU8` / `fitVec` (`PqxdhInputs.lean`, `DEV-PQ1`–`DEV-PQ3`, `DEV-PQ5`, `DEV-PQ6`) |
| `LibsignalBinary/Specifications/LibsignalE2E/HooksMallocng.lean` | not in the trusted base (**Checked by Lean.**: outside `CliBinaryPq.lean`'s imports, with `0` of its 3 definitions unfolded on the 0-hook stock ELF) | the shared `mallocng` subroutine-hook helpers `restoreCallerRegs`, `stepRustAlloc1`, and `stepRustDealloc1` over `VerifiedLibraries.mallocngLib.codeROSubroutineHook` (`libcruxHmacHookMallocng` lives in untrusted `LibsignalBinary/Proofs/HookDischarge/CryptoMallocngBudgetBase.lean` and `aesEncHookMallocng` / `aesDecHookMallocng` live in untrusted `LibsignalBinary/Proofs/E2E/AesHooks0.lean`) |
| `LibsignalBinary/Specifications/LibsignalSpqrV1/Entries.lean` | not in the closure (no theorem of `Computational/Theorems/` uses it) | public-API SPQR V1 store contract: `RecordPqStateLengthBelow2Pow32` and `loadSessionSpecPqStateLengthBound` (`DEV-SPQR1`, `DEV-SPQR3`, `DEV-SPQR5`); no public-API V1 run statement (the E2E chain consumes the untrusted `withStores_okVT` / `withStoresDec_okVT` directly) |
| `LibsignalBinary/Specifications/LibsignalE2E/PqxdhModelLink.lean`, `StateXModel.lean` | Tier 1 (`PqxdhModelLink.lean`); Tier 2 (`StateXModel.lean`: `**Trusted in part.**`, `8` of its `9` definitions, all except `binStateOfUnderExtras`) | the primitive bridge `modelPrims X W : SignalPqxdh.Primitives` (with `rfl` guards equating every derived field to `SignalPqxdh.*Ref`) and the generalized `SessionRecord` encoder `encodeRecordUnderExtras` carrying public PQXDH metadata (`RecordExtras`) and serialized SPQR V1 state |
| `LibsignalBinary/Specifications/LibsignalE2E/PqxdhCorrectModel.lean`, `PqxdhSessionModel.lean` | Tier 1 (`PqxdhCorrectModel.lean`); Tier 2, trusted in part (`PqxdhSessionModel.lean`: `ReachablePqxdhSession`, `firstMessageBody`, `wirePrekey`, `wireWhisper`) | the PQXDH handshake models with SPQR V1 (`pqxdhSpqrSession W`, `pqxdhSessionParams W`): `initiateState` and `recvPrekeyState` with their typed inputs (`ResponderPreKeySecrets`, `PreKeyMessageFields`) (`PqxdhCorrectModel.lean`); the pending-session wire model `sendWirePending`, `ReachablePqxdhSession`, `sendModelPq` / `recvModelPq` and `honestBundle` (`PqxdhSessionModel.lean`). `recvPrekeyModel` (`LibsignalBinary/Proofs/SpecLemmas/LibsignalE2E/PqxdhCorrectModelProofDefs.lean`), `sendWireModel` and the Prop `PqxdhFirstMessageRoundtrip` (`Computational/Proofs/E2E/PqxdhSessionModelProofDefs.lean`) are proof-side; `PqxdhFirstMessageRoundtrip` is proved in `Computational/Proofs/E2E/Pqxdh/FirstMessageRoundtrip.lean` and checked in `Computational/Tests/NonVacuity/FirstMessageRoundtrip.lean`. `CliSpecPqxdh` (`PqDir.lean`) states the CLI against these models |
| `LibsignalBinary/Specifications/SignalSession/Run.lean`, `SmDir.lean`, `PqDir.lean` | Tier 1 (`Run.lean`, `PqDir.lean`); `Run.lean` (which defines `CliRun`) is in the closure of every CLI theorem; `SmDir.lean` is Tier 2, trusted in part (`partyAddress`, `textBytes`, in the closure of `Main` and `L4`); `PqDir.lean` is in the closure of `Main`, `L4`, and `libsignalCliPqSecure_holds` | the specs of the `libsignal-cli` CLI over any implementation `run : CliRun`: a run's inputs and outcome, the command line, the directory layout and `observe` (`Run.lean`, no libsignal model); `CliSpecE` (the SM game's directories `dirOfE`, `send` and `recv` of `2 ‖ c` against `sendModelSpqrOff` / `recvModelSpqrOff` on `Reach`, DEV-CLI1, DEV-CLI2; `LibsignalBinary/Proofs/SpecLemmas/SignalSession/SmDirProofDefs.lean`, proof-side, over `dirOfE` of `SmDir.lean`); `CliSpecPqxdh` (PQXDH directories `encodeDir` of a `PqParty`, `init` / `send` / `recv` against `initiateState`, `messageEncrypt`, `tryDecryptFromRecord` and `recvPrekeyState`, with the stores' replay and trust state; `PqDir.lean`) |
| `LibsignalBinary/Proofs/SignalSession/SmScheme.lean`, `PqStatement.lean` | Banner `**Checked by Lean.**` (proof-side; moved from `Specifications/SignalSession/`): in no closure of the 9 theorems of `scripts/trust_banner_headlines.txt`. The binary theorem `libsignal_cli_pq_binary_correct` states `CliSpecPqxdh` directly; `pqCliFirstMessageRoundtrip` (`Computational/Tests/NonVacuity/FirstMessageRoundtrip.lean`) and the proof `pqCliSteadyRefinesSM_proof` (`Computational/Proofs/LibsignalCli/PqSteadyRefine.lean`) use `PqStatement.lean` | statements about the `libsignal-cli` CLI for one implementation `run : CliRun`: `cliSchemeFromInitKeys init run` (the CLI as an ACD19 SM scheme: Init-A / Init-B written by `init`, `send` / `recv` runs in the party's directory, DEV-CLI1, DEV-CLI2; `SmScheme.lean`); and the model-level statements `PqCliSteadyRefinesSM` (on an acknowledged session, `send` / whisper `recv` of the CLI's models update the session as the SPQR V1 session model `pqxdhSessionParams W` does, with the session model's stdout when the session's remote identity is trusted) and `PqCliFirstMessageRoundtrip` (Alice's `init` on Bob's honest bundle and first `send` give a typed pre-key message that Bob's `recv` decrypts to the plaintext when his store accepts the Kyber pre-key's use) (`PqStatement.lean`, `DEV-CLI3`) |
| `LibsignalBinary/Specifications/SignalSession/Process.lean`, `CliRun.lean`, `CliProcess.lean` | Tier 2 (`CliProcess.lean`: `**Trusted: definitions used by the statement.**`, all 4 definitions `rustPanicBanner`, `cliAbortStderrBanners`, `OutcomeMatchesProcess`, and `cliProcessInputs` unfolded; `CliRun.lean`: `**Trusted: definitions used by the statement.**`, its sole definition `CliHooks` unfolded in the symbolic ELF headlines and none in the computational ELF headlines; `Process.lean`: `**Trusted in part.**`, all but `ProcessResult`), in the closure of the ELF theorems (`CliElfLib`) only: no theorem of the default target uses them | the CLI as a process. `Process.lean`: `processInputs` (argv, stdin, files and directories; 8 MiB stack, DEV-CLI7; `AT_SECURE = 0`, DEV-CLI6, and `AT_HWCAP = 0x2319fb`, pinned crypto+LSE feature set FP/ASIMD/AES/PMULL/SHA1/SHA2/CRC32/ATOMICS/CPUID/ASIMDRDM/DCPOP/SHA3/SHA512; plain `ElfImage.loadState` runs `aes`, `sha2`, SPQR's `Once::call`, and `std_detect` LSE CPU-feature probes with zero initial `.data` patches, DEV-CLI10), with `ProcessResult` (untrusted; `ProcessRunsTo` / `ElfRunsTo` / `outcomeOf` are in `LibsignalBinary/Proofs/SpecLemmas/SignalSession/ProcessProofDefs.lean`). `CliRun.lean`: the symbolic primitive parameter bundle `CliHooks` (`W.C` / `W.Q`, fixed to `realCliHooks` via `HooksMatchInterpretation` / `RealPrimsMatch` in `ElfBinding.lean`; the proof-side per-call guard `RealHooksAgreeOnInput` lives in `Symbolic/Proofs/SpecLemmas/ElfBindingProofDefs.lean`); all `55` non-panic external de-hooked symbols plus all `18` crate-referenced Rust panic entry points (`73` external linked symbols audited by `alink_check.py` via untrusted `cliDehookedSymsPlaced` and `cliPanicSymbolsPlaced` in `LibsignalBinary/Proofs/Placed/CliBinaryPqPlaced.lean`, plus internal `alloc::raw_vec::capacity_overflow`) — `read_file`, `read_stdin`, `write_file`, and `write_stdout` in `SignalSessionIoPlacedObj`, the `5` `__rust_*` allocator shims, `memcpy` and `memset` on `VerifiedLibraries.mallocngLib` blocks `20`/`21`, `memmove`, `bcmp`, and `strlen` from `self-contained/libc.a`, the `41` compiled-Rust rows in the `15` `lib2_*.o` objects (including `std::sys::sync::once::futex::Once::call`, `cpufeatures::aarch64::getauxval_hwcap`, `core::fmt::write` and its `7` `core::fmt` `Formatter` / `Display::fmt` externs, `alloc::fmt::format::format_inner`, the `2` `x25519_dalek` operations, all `7` `curve25519_dalek` Ed25519/scalar operations, Kyber-1024 `encapsulate`/`decapsulate` and all `7` `mlkem768::incremental` functions, `sha2::sha256::compress256` and `sha2::sha512::compress512` with `sha2` 0.11.0 `cpufeatures` ARMv8 hardware SHA-2 + software fallback, `libcrux_hmac::hmac`, and `signal_crypto::aes_cbc::{aes_256_cbc_encrypt, aes_256_cbc_decrypt}` with `aes` 0.9.1 `autodetect::Aes256` ARMv8 hardware AES + `fixslice64`), the linked `core`/`alloc` Rust panic bodies branching via abort-only `rdl_shim.S` shims to musl `abort`, and `<String as Clone>::clone` — execute their linked ELF bytes directly under `Program.pureMem` (`0` overrides, `0` external hooks; DEV-E7 retired; DEV-E1, DEV-E8, DEV-CLI4, DEV-CLI8, DEV-CLI19, DEV-CLI21; legacy ghost-table I/O helpers live in `LibsignalBinary/Proofs/SpecLemmas/SignalSession/IoHooksLegacy.lean` and `CliRunFixed.lean`). `CliProcess.lean`: `rustPanicBanner`, `cliAbortStderrBanners`, `OutcomeMatchesProcess` (requiring `out.stderr = []` on `.exited` and `out.stdout = [] ∧ out.stderr ∈ cliAbortStderrBanners` on `.aborted`), and `cliProcessInputs` (`argv = "libsignal-cli" :: i.argv`; proof-side `sigAbrt` and `abortOnPanic` live in `CliBinaryPqPlaced.lean`) |
| `LibsignalBinary/Specifications/SignalSession/CliBinaryPq.lean`, `PqDirNoMatch.lean` | Tier 1 (`**Trusted: the statement.**`), listed in `defaultStatementFiles` (`scripts/TrustedClosure.lean`) and in the closure of the ELF theorems (`CliElfLib`) only. Lemma 4 `libsignal_cli_pq_binary_correct : CliPqxdhBinaryCorrect cliElfBytes` states correctness directly at the closed primitive bundle `realPEParams` (`realCrypto`, `realPqxdhPrims`: FIPS 180-4 SHA-256 / SHA-512, FIPS 197 AES-256, RFC 7748 X25519, round-3 Kyber-1024, and FIPS 203 ML-KEM-768 incremental), with unconditional `.OutOfMemory` freedom on the 1 GiB machine since PR `#1452` (excusing only `SampleNTT` seed divergence `CliReachesSampleNttStuck`, DEV-CLI22); proved by `libsignal_cli_pq_binary_correct_proof` (`Computational/Proofs/LibsignalCli/ElfHeadlinePq.lean`) | the ELF-direct PQXDH-mode statements about an ELF (no library placement, no instruction overrides, no initial memory patches). `PqDirNoMatch.lean`: `CliSpecPqxdhNoMatch` (DEV-CLI11: `recv` of a typed pre-key message over a session that does not match it runs to `pqRecvPrekeyModel` on the same state with no session; on an accept every file but the session file agrees (`Outcome.AgreeExcept`, `OutcomeMatchesModelExceptPath`), the session file's bytes are not claimed, DEV-CLI11). `CliBinaryPq.lean`: `realCrypto`, `realPqxdhPrims`, and `realPEParams`; the ELF-direct execution relation `CliRunsTo` (starting directly from plain `elf.loadState (cliProcessInputs i)` under `Program.pureMem` with `0` external hooks, `0` overrides, and zero initial `.data` patches; panics run from ELF memory through musl `abort` to `.Signaled 6`, DEV-E7 retired) and `cliRun`; `CliPqxdhInputs`, `MlKemSampleNttStuckAt` (resolving the `5` mangled `libcrux_ml_kem` `SampleNTT` entry points uniquely by name in `elf.symbols` via fail-closed `Arm64.Obj.lookupUnique`) and `CliReachesSampleNttStuck` (the `SampleNTT` seed-divergence excuse of `CliPqxdhElfCorrect`, `CliElfProgress`, and `CliPqxdhElfSecureAbstractAt`, DEV-CLI22), `OutcomeOrExcusedAbort`, `CliSpecPqxdhOrExcusedAbort`, and `CliSpecPqxdhNoMatchOrExcusedAbort` (DEV-CLI22); `CliPqxdhElfCorrect` (for every extras `X`, `CliSpecPqxdh` and `CliSpecPqxdhNoMatch` of `cliRun elf` at `realPEParams`, total on the 1 GiB machine except `CliReachesSampleNttStuck elf`, DEV-CLI22; SPQR V1) and `CliPqxdhBinaryCorrect bytes` (`∃ elf, ElfImage.parse bytes = .ok elf ∧ CliPqxdhElfCorrect elf`) |
| `LibsignalBinary/Proofs/Placed/CliLabels.lean`, `GeneratedLean/LibsignalSessionExtractedObj.lean` | Banner `**Checked by Lean.**` (proof-side; moved out of the trusted base and headline set): `0` constants in any headline closure | untrusted object-level label cross-check `CliLabelsFromObjects` (`Obj.LabelsFromObjects cliLinkObjs libsignalSessionLib`, `CliProbeLabelsAnchored`, `CliExternLabelsUndefined`, `CliPanicLabelsSound`) over `libsignalSessionExtractedObjs`, kept building alongside `ElfDirectBridge.cliElf_symtab_agrees_with_placement` (§5) |
| `LibsignalBinary/Proofs/SpecLemmas/SignalSession/CliExternsFixed.lean` | Banner `**Checked by Lean.**`: no theorem of `Computational/Theorems/` unfolds it (those theorems run `Program.pureMem` with `0` overrides and `0` external hooks). The fixed table meets the contracts (`cliExterns_ok`, `LibsignalBinary/Proofs/SignalSession/Cli/CliExternsWitness.lean`) | proof-side fixed-image CLI extern contracts `CliExternsOk P A ext` (DEV-E1, DEV-E6) |
| `Computational/Specifications/Game/StatementPq.lean` | Tier 1 (`**Trusted: the statement.**`), listed in `defaultStatementFiles`, used by the OPEN Main statement (`LibsignalCli/HeadlineRAM.lean`) and by `libsignalCliPqSecure_holds` (the game; its bound is stated in `LibsignalCli/HeadlineRAM.lean` and `StatementPqSecure.lean`; the legacy DSL bound is in untrusted `Computational/Proofs/LegacySpec/LibsignalCli/StatementPqElf.lean`) | the CLI security game on PQXDH directories with SPQR (`cliPqExp`, `CliPqxdhAdvantage`), defined as the generic composed game at the binary interface: `cliPqExp … A = composedExp (cliIface …) A.run` (`GenericGame.lean`; `Computational/Tests/Guards/GenericGameGuard.lean` checks by `rfl` that it unfolds to the driver-level body). It uses the adversary and oracles, the `KeyInd` handler `bhDrvKeyInd`, guard `bhDrvGuard`, bookkeeping (`ModelDriverInstance`, `ModelDriverInstanceMeta`, `ModelDriverState`, extended by `CliDriverState` with per-instance `CliPartyState` game states), `cliOracleImplR` (projecting `corr-P` to `BinState`), and win condition (`StatementBinaryHarnessCore.lean`), at `P := modelPrims X W`, with every SM step one call of `run : CliRun` on a retained party directory (`cliPqDirInputs` over `CliPartyState.dir`, read back along `cliPqPartyPathsOf` by `cliPqReadBack` in `Dir.cliPqAfter` across `exit 0` calls; DEV-CLI18): Alice's `init <Bob> bundle` (`pqInitInputs`) and Bob's initial directory `cliPqxdhDirBobBeforeAccept` (`cliPartyStateB0`) at the instance start (the peer's identity key pinned, Bob's Kyber pre-key last-resort, no session record seeded), then `send` / `recv`. CLI-specific refusals: DEV-CLI13 (Alice and pre-key inputs), DEV-CLI14 (length gate) |
| `Computational/Specifications/Game/StatementPqOomFlag.lean` | Tier 1 (`**Trusted: the statement.**`), listed in `defaultStatementFiles` (`scripts/TrustedClosure.lean`), imported by `StatementPq.lean` (whose monadic CLI scheme and driver use it), `StatementPqOomGame.lean`, and the untrusted legacy `StatementSession.lean` | the monadic secure-messaging scheme `SMSchemeRM` (`SMSchemeRM.initState`) and the R-game oracles `transmitRM`, `challRM`, `deliverRM`, `injectRM`, `oracleImplRM`, `cliOracleImplRM` over a monad `M`, instantiated at `M := ProbComp` (the game `cliPqExp`), `M := WriterT (List Inputs) ProbComp` (the logged CLI game of `StatementPqOomGame.lean`), and `M := WriterT (List Coins) ProbComp` (the send-coin-logged R-game `smSchemeCoinLogged` / `gameRCoinLogged` of `StatementSession.lean`); the lifts `liftStateT`, `liftQueryImplStateT2` |
| `Computational/Specifications/Game/StatementPqOomGame.lean` | Tier 1 (`**Trusted: the statement.**`), listed in `defaultStatementFiles` (`scripts/TrustedClosure.lean`), providing `CliPqxdhFlagProb` and `CliKemFailProb` to the CLI security statements (`LibsignalCli/HeadlineAbstract.lean`) | the input-logged CLI game: `cliRunLogged`, `runCliDriverLogged`, `cliPqxdhExpFlagged` (the driver of `StatementPq.lean` run in `WriterT (List Inputs) ProbComp`, logging every input passed to `run`) and `CliPqxdhFlagProb` (the probability that a logged input satisfies a predicate), which `withExcusedAbortTerm` in `CliAbstractConclusion` adds as `2 * CliPqxdhFlagProb …` (at `CliPqxdhExcusedAbort exc run W`, counting PQXDH inputs where `exc i` holds and `run i = none ∨ run i = some .aborted`) when `exc? = some exc` (instantiated at `some (CliReachesSampleNttStuck elf)` in `CliPqxdhElfSecureAbstractAt` for `SampleNTT` seed divergence, DEV-CLI22, and `exc? := none` in model-level `LibsignalCliPqSecure`); `cliCoinsTape?` and `CliKemFailProb` (the probability in `cliPqxdhExpFlagged` on the adversary `A` itself that `W.Q.K.KemFailBad` holds on `z.2.filterMap cliCoinsTape?`, i.e., some ordered pair `(t₁, t₂)` of logged 64-byte coins tapes satisfies `W.Q.K.tapePairFails t₁ t₂ = true`, added as `2 * CliKemFailProb …` to both clauses of `CliAbstractConclusion`); `CliPqxdhExpFlaggedFaithful` (proved in `Computational/Proofs/LibsignalCli/Oom/Faithful.lean`; advantage transfer off bad inputs in `Computational/Proofs/LibsignalCli/Oom/Transfer.lean`) and `CliPqBadProbVanishes` |
| `Computational/Specifications/Game/GenericGame.lean` | Tier 1 (`**Trusted: the statement.**`), in the closure of `L3` and the theorems that use `cliPqExp` (through `StatementPq.lean`) | the generic composed game `G(Σ)` of the paper (§5.2.1): `composedSpec S ℓ St` (the adversary's oracles: uniform coins, `SignalPqxdh.keyIndSpec S`, `bhDrCtlSpec S`, and per-instance `SM.spec St (Plain ℓ) (BitVec 512) Bytes`), the interface record `ComposedIface S ℓ` (leaked-state type `St`, primitives `prims`, driver state `Drv`, `init`, `impl`, `won`), the experiment `composedExp I A` (sample `b`; run `I.impl b` from `I.init b` and `KeyIndState.empty S true`; random bit if `allTestedSessionsFresh I.prims` fails on the final `KeyInd` state; else `b' == b || I.won d b`) and `ComposedAdvantage` (`boolBias`). The CLI instance `cliIface` (`Σ_bin`) is in `StatementPq.lean`; the model instance `modelIface` (`Σ_model^H`, any `KeyInd` handler) is in `ModelIface.lean`, `L3`'s OPEN statement `ModelSecureRAM` in `Composition/HeadlineRAM.lean`, and `L2`'s OPEN statement `SessionSecureRAM` in `Session/HeadlineRAM.lean` (the legacy DSL statements `ModelSecure` / `SessionSecure` are untrusted, under `Computational/Proofs/LegacySpec/`); the legacy DSL proofs are in `Computational/Proofs/LibsignalCli/{GenericGameModel,HeadlineModel,HeadlineSession}.lean` (untrusted) |
| `Computational/Specifications/Game/ModelIface.lean` | Tier 1 (`**Trusted: the statement.**`), listed in `defaultStatementFiles`; used by `L3`'s OPEN statement `ModelSecureRAM` (`Composition/HeadlineRAM.lean`) | `modelIface` (`Σ_model^H`) and `KeyIndAdvantageForHandshake`. The legacy DSL statement `ModelSecure` (`Computational/Proofs/LegacySpec/Composition/StatementModel.lean`) is untrusted (see the note below this table) |
| `Computational/Proofs/LibsignalCli/StatementPqSecure.lean` | In no closure of the 5 theorems of `scripts/trust_banner_headlines.txt` (**Checked by Lean.**), the statement of the model-run theorem, proved by `libsignalCliPqSecure_holds` (`Computational/Proofs/LibsignalCli/HeadlinePqCliClosed.lean`); axioms in §7 | `CliPqxdhSecurityForAbstract` (the abstract-group CLI PQXDH security proposition over `(run, X, Wp, exc?)` and arbitrary `Pt`) and its model-run specialization `LibsignalCliPqSecure`: for every `run` with `CliSpecPqxdh run X W` and the hypotheses on the primitives `MlKemEncaps1SucceedsOn64ByteHeaderAndSeeds W.Q.K`, `CryptoWellFormedPrimitivesδ (modelPrims X W)`, `KemDeltaCorrect (modelPrims X W) δ_kem`, the X25519 relation and group laws, `DhKerUniform Dh`, the `u32` counter/window bound `_hq32` (`2 * (qs k + 1) + 25002 < 2 ^ 32`), and the query bounds `CliGameAdversaryPerInstanceBounded`, the existential reductions `L_cli`, `RK`, `D`, `R_e2e` with the cost and query bounds `CliAdapterCostBounded` and `CompositionCostedReductionFamilyBounded` bound `CliPqxdhAdvantage` (1) by `2 · KeyInd1KeyRealAdvantage advK` + the Double Ratchet + SPQR V1 prefix sum + `kemDecapsFailureTerm S δ_kem` + `2 · CliKemFailProb`, with no idealization, and (2) under `KeyIndRoGap S P advK ε_ro` by `2 · (pqxdhKeyIndAdvantageBoundActiveδ S b_ki.q_on … + ε_ro)` (with `b_ki := keyIndReductionBudget S qStart b`) + the same prefix sum + `kemDecapsFailureTerm S δ_kem` + `2 · CliKemFailProb` (DEV-CLI16). `CliSpecPqxdhNoMatch` is not a hypothesis: the game never makes such a call (DEV-CLI13, and Bob takes a pre-key message over a session only if its header is the instance's) |
| `Computational/Specifications/LibsignalCli/Kyber1024Delta.lean`, `Computational/Specifications/Assumptions/Kyber1024Correct.lean`, `LibsignalBinary/Specifications/CryptoGames/KEM/Kyber1024KeyGen.lean` | Tier 1 (`Kyber1024Delta.lean`: `**Trusted: the statement.**`, listed in `defaultStatementFiles`); Tier 2 (`Kyber1024Correct.lean`, `Kyber1024KeyGen.lean`: `**Trusted: definitions used by the statement.**`) | concrete Round-3 CRYSTALS-Kyber-1024 key generation (`kyber1024KeyPairWith`, `kyber1024KeyPair`, `kyber1024KemKeyGen` using the shared `sampleNtt` matrix sampler of `MlKem.lean` and validated against the 10 official Round-3 NIST `PQCkemKAT_3168.rsp` vectors in `MlKemOfficialKat.lean`), the single noise-explicit honest K-PKE failure predicate `kyber1024KpkeFailsWith` with real `SHA3-512`/`SHAKE-256` noise extractors `kyber1024RealNoiseKG`/`kyber1024RealNoiseEnc`, the real/ideal experiments `kyber1024RealKpkeFailsExp`/`kyber1024IdealKpkeFailsExp` and CBD-noise idealization gap hypothesis `KyberNoiseGap ε` (`ε ≤ Pr[σ = coins]` under a `SHAKE-256` random oracle, `= 2^-256` if `SHA3-512` is also a random oracle, `ε = 0` for independent keygen/encaps `PRF` random functions, DEV-PQ21), and the target statement `Kyber1024KemDeltaCorrect` (`(1568B, 3168B)` keygen length validity and `KemDeltaCorrect (modelPrims (realUnreachedPrims kyber1024KemKeyGen) realPEParams) (ε + 1 / 2 ^ 112)` from `KyberNoiseGap ε`; unfolding and FO faithfulness checked in `Computational/Tests/Guards/Kyber1024NoiseSpecGuard.lean`) |
| `Computational/Specifications/Assumptions/KeyInd1KeyReal.lean` | Tier 2 (`**Trusted: definitions used by the statement.**`: it only supplies definitions that the statements use), in the closure of `L1_OPEN` (via `pqxdhKeyInd1KeyExpForHandshake`), `L3_OPEN`, `Main_OPEN` (`CliPqxdhBinaryCorrectAndSecureRAM`), and the model-run theorem `libsignalCliPqSecure_holds` | the key-indistinguishability game with one-key identities and the real key derivation: `pqxdhKeyIndImpl1KeyReal` (`.initPrin`: one sampled scalar is both identity keys, as `bhDrvKeyInd` at `useRo = false`; `.roQuery`: the real `hkdfDerive96`; `.revealDhSecrets`: no answer; every other query: `pqxdhKeyIndImpl false`), `pqxdhKeyInd1KeyExpForHandshake` (the experiment over an oracle `ki`: from `KeyIndState.empty`, classical freshness), `pqxdhKeyInd1KeyRealExp` (`pqxdhKeyInd1KeyExpForHandshake` on `pqxdhKeyIndImpl1KeyReal`), `KeyInd1KeyRealAdvantage` (DEV-CLI16) |
| `Computational/Specifications/Assumptions/KeyInd1KeyRo.lean` | Tier 2 (`**Trusted in part.**`: `pqxdhKeyIndImpl1KeyRo` and `KeyInd1KeyRoAdvantage` are unfolded by promoted `L1`, `L3`, and `Main`; `KeyIndRoGap` is checked by Lean, retained for legacy/Form-1 statements) | the key-indistinguishability game with one-key identities and the random-oracle key derivation, bounded by `PqxdhKeyIndAbstractδ`: `pqxdhKeyIndImpl1KeyRo` (`.initPrin`: `pqxdhKeyIndImpl1KeyReal`'s; every other query: `pqxdhKeyIndImpl true`, so the key derivation is `HkdfRO`, assumption 2; guard `Computational/Tests/Guards/KeyInd1KeyRoGuard.lean`), `KeyInd1KeyRoAdvantage` (`pqxdhKeyInd1KeyExpForHandshake` on it), and legacy `KeyIndRoGap` (`KeyInd1KeyRealAdvantage ≤ KeyInd1KeyRoAdvantage + ε`; promoted Clause 2 uses the opaque gap hypothesis `KeyIndRoSoundMPrimAt`, where `ε_ro = 0` does *not* hold even in an idealized ROM under the current separate-oracle definition — see `DEV-CLI16`, planned Wave B shared-RO fix) |
| `LibsignalBinary/Specifications/SignalSession/CliElf.lean` | Tier 1 (`**Trusted: the statement.**`), in the closure of the ELF theorems (`CliElfLib`) only; no default root imports it | only `cliElfBytes`: the bytes of `.GeneratedLean/cli-elf/libsignal-cli.elf` (`1,523,448` B), read at elaboration by the engine's trusted `file_bytes%`, which fails unless the file's SHA-256 equals the pin written in this file (`43c103ec7e4502ab09b419a385c8bdd779fad72b78e5c07eea50ab55bc60523e`). The ELF is not committed: [`scripts/cli-elf-stock`](../../scripts/cli-elf-stock) (`--stdbin --build`) compiles and links it reproducibly from source (`third_party/libsignal/libsignal-session`, `libsignal v0.105.4`) with `rustc 1.98.1` (`aarch64-unknown-linux-musl`, ARMv8 hardware AES, SHA-256, SHA-512, SPQR `PMULL`, and LSE outline-atomics autodetection), its `self-contained/` CRT + single-threaded `musl_vmlock_free/libc.a`, and stock LLVM `rust-lld` (`--no-relax --build-id=none`, zero external trap stubs), pinned in `cli-elf/stock/inputs_stock_stdbin.lock`. Outside Lean, `./scripts/cli-elf-stock --stdbin --verify-pin --lean-mod LibsignalBinary/Specifications/SignalSession/CliElf.lean` and `./scripts/cli-elf-stock --stdbin --verify` (§5) verify the pin and zero-stub link invariants. The pin is the only place a byte of the ELF is named. `cliElfImage` and the lemmas about it are in the untrusted `CliElfProof` module |
| `Computational/Tests/Guards/SessionCliGuards.lean` | not in the trusted base (**Checked by Lean.**: no theorem imports it) | kernel-checked `decide` guard (`idOfE_ne_cli`) checking that the two parties' identity keys `partyIdentityKey .A`, `partyIdentityKey .B` differ |
| `Computational/Specifications/Session/SpkHop2Red.lean`, `StatementIdsModel.lean` | `SpkHop2Red.lean` (`**Trusted in part.**`: `KeyU`, `initKeysU`, `sessionSchemeU` are in no headline's closure; its `configRefuseEarlyBobCorr` is the SM configuration of `bhConfigSpkS` and so of the PQXDH-mode game, DEV-LS33 / DEV-LS34) and `StatementIdsModel.lean` (`**Trusted in part.**`: `paramsIdsWithSpqr`, `sessionSchemeFixedSpk`, `2` of `3` definitions; `idsOf` is checked by Lean) are Tier 2 | uniform-start keys and scheme (`KeyU`, `initKeysU`, `sessionSchemeU`), restrictions `noBobCorrInEpoch0` (`DEV-LS33`), `noBobCorrWhileAliceBelowEpoch10` (`DEV-LS34`), `configRefuseEarlyBobCorr`, and the hop-2 terms (`spkSwapHybridCount`, `spkSwapSpuriousStepTerm`, `spkSwapCreationPointHitTerm`, `hop2CreateCollTerm`, `spkSwapHiddenScalarGuessTerm`; `SpkHop2Red.lean`) (the legacy `StatementSpkModel.lean`, now untrusted under `Computational/Proofs/LegacySpec/Session/`, is listed in the note below this table); and the session parameters and fixed-SPK scheme (`paramsIdsWithSpqr`, `idsOf`, `sessionSchemeFixedSpk`; `StatementIdsModel.lean`). `uniformStartDistinguisher` (`Computational/Proofs/SpecLemmas/Session/UniformStart.lean`) and the shallow reductions and proof lemmas in `Computational/Proofs/E2E/` (including `HeadlineSpkSession.lean`) are outside the trusted base |

> [!NOTE]
> **Untrusted legacy statement files.** After the word-RAM repoint no headline's statement depends
> on the `ReductionDsl`-program statements, so they moved verbatim (same namespaces and declaration
> names) out of `Specifications/` into `Computational/Proofs/` (commit `5b230a077a9`). They are
> **Checked by Lean** and not part of the trusted base; they hold the statements of the untrusted
> DSL proofs (`headlineδ_proof`, `session_secure_proof`, `model_secure_costed_proof`,
> `libsignal_cli_pq_secure_elf_binary(_any_kem)_proof`):
> - `Computational/Proofs/LegacySpec/`: `LibsignalCli/StatementPqElf.lean`,
>   `LibsignalCli/StatementPqElfAnyKem.lean` (`CliPqxdhSecurityFor(AnyKem)`,
>   `CliPqxdhBinaryCorrectAndSecure(AnyKem)`), `Session/StatementSession.lean` (`SessionSecure`),
>   `Session/StatementComposed.lean`, `Session/StatementSpkModel.lean`,
>   `Session/ACD19/Ratchet/LibsignalBound.lean`, `Composition/StatementModel.lean` (`ModelSecure`),
>   `Reductions/Pqxdh/StatementPqReds.lean`, `Game/StatementBinaryHarnessCore.lean`,
>   `Pqxdh/Security/HeadlineDelta.lean` (`PqxdhCorrectAndSecureδ`), `Pqxdh/Security/Headline.lean`,
>   `Pqxdh/Security/Auth/Headline.lean`, `Pqxdh/Security/CostedBudgets.lean`;
> - `Computational/Proofs/SignalPqxdh/Concrete/Form2Spec/`: `ConcreteSecurity.lean`,
>   `RAMAdversary.lean`, `RAMWire.lean` (the form-2 concrete statements);
> - `Computational/Proofs/ReductionDsl/Spec/`: `SortCodec.lean`, `WordCodec.lean`;
> - `Computational/Proofs/MainSecurity/RAMMacroTable.lean`.
>
> The DSL-free definitions that the word-RAM statements share with these files were moved earlier,
> verbatim, into the `*Native.lean` files of the previous table. The rows of §3 and §7 that still
> describe these legacy files describe their content, not trusted status.

## 3. Tier 2: definitions from this repository that T uses

Per file, "lines" in the tables below (except the `ReductionDsl` table, which gives whole-file
lengths; all `ReductionDsl` files have `0` lines in the headline closures) is the part in the union of the closures of the 4 default-library items (`L1_OPEN`,
`L2_OPEN`, `L3_OPEN`, and `KyberDelta` in `Computational/Theorems/Lemmas.lean`), formatted as `trusted_lines / file_lines
(trusted_code_lines)`. A file's trust banner is computed over the union of
`scripts/trust_banner_headlines.txt` plus `openHeadlineDefs` (below). Read in this order:
the bound (`Ratchet/LibsignalBoundNative.lean`, `Session/BoundsNative.lean`), the game, the session model, the bound's terms and
reductions, the primitives' games, the hook models. These tables cover the Double Ratchet stack;
the PQXDH and CLI files are in §2, the SPQR V1 files in §7.

> [!NOTE]
> The definitions that the symbolic proof also uses are in `LibsignalBinary/`
> ([`LibsignalBinary/README.md`](../../LibsignalBinary/README.md)): the CryptoGames files
> `Primitives.lean`, `PRNG/Defs.lean`, `FSAEAD/Defs.lean`, `FSAEAD/Construction.lean`,
> `FSAEAD/Security.lean`, the `AEAD/*Defs.lean` files, `AEAD/LibsignalAead.lean`,
> `Ratchet/LibsignalSession.lean`, `Ratchet/RootKdfDefs.lean`, `Ratchet/ChainDefs.lean`, and
> `Ratchet/CreateChainDefs.lean` under `LibsignalBinary/Specifications/CryptoGames/`, and the
> `LibsignalBinary/Specifications/Libsignal*.lean` hook models under
> `LibsignalBinary/Specifications/`. The tables below use names relative to those directories.
>
> The `SignalMessage` wire format (`SignalMessage.tryFrom`, its errors, `PublicKey.deserialize`)
> and prost's codec `protoSignalCodec` are in
> `LibsignalBinary/Specifications/LibsignalSignalMessage.lean`, which the symbolic statement shares.
> `LibsignalBinary/Proofs/ProtoCodecKat.lean` holds only `decide` guards (**Checked by Lean**), so it is not in the
> tables.

**The SM game and the ACD19 reductions** (`Computational/Specifications/Session/ACD19/SM/` and
`LibsignalBinary/Specifications/CryptoGames/SM/`; also
`LibsignalBinary/Specifications/CryptoGames/Party.lean`, `LibsignalBinary/Specifications/CryptoGames/PRNG/Defs.lean`, `LibsignalBinary/Specifications/CryptoGames/Primitives.lean`):

| File | Lines / file (code) | Contains |
|---|---:|---|
| `SM/LibsignalGame.lean` | 142 / 222 (86) | the restricted game (`configR1`, the window rule): DEV-LS1–LS4, LS6 |
| `SM/Game.lean` | 242 / 361 (145) | ACD19 Fig. 2 and Defs. 6, 8 (the game's oracles and state) |
| `SM/Construction.lean` | 27 / 157 (9) | ACD19 Fig. 8's state and header types (`**Trusted in part.**`: `initParty`, `send`, `receive`, `scheme` are in no headline's closure) |
| `SM/Theorem8And12Statements.lean` | 13 / 78 (5) | `healEpoch` (`t*_L + 2`, DEV-SM27) and the 6-oracle `DeliverForge` game specification `SM.specDF` |
| `PRNG/Defs.lean` | 121 / 200 (73) | ACD19 Fig. 7 and Def. 17 (PRF-PRNG) |
| `Party.lean` | 13 / 58 (10) | parties and epochs (`**Trusted in part.**`: `Party.senderOf` is in no headline's closure) |
| `Primitives.lean` | 8 / 105 (6) | ACD19 Def. 1 (AEAD) and `otccaSpec` |

`Computational/Proofs/CryptoGames/SM/{Reductions,Engine,BlankedPrivRed,Theorem1Reductions}.lean`
(ACD19 §5.3's reductions B1–B3, the simulation they share, the blanked B3,i, DEV-LS13, and ACD19
App. A's B1, B2, `Thm1.challSim`) live under `Computational/Proofs/` and are used by no theorem of
`Computational/Theorems/` (only the standalone ACD19 theorems of §7 use them;
**Checked by Lean.**).

**The session model and the bound's terms** (`Computational/Specifications/Session/ACD19/Ratchet/` and
`LibsignalBinary/Specifications/CryptoGames/Ratchet/`):

| File | Lines / file (code) | Contains |
|---|---:|---|
| `Ratchet/LibsignalBoundNative.lean` (`Computational/Specifications/Session/ACD19/Ratchet/`) | 22 / 133 (13) | DSL-free slot-count and literal ratchet step-budget definitions (`fsSlotCount`, `macForgeryTerm`, `ratchetCostBudgetN`, `fsRatchetCostBudgetN`, `ratchetFsAdapterBudgetN`, `CKA.MakesAtMostQueries`, `PRFPRNG.MakesAtMostQueries`, `**Trusted in part.**`, `7` of `13` definitions; the legacy `ReductionDsl` file `Computational/Proofs/LegacySpec/Session/ACD19/Ratchet/LibsignalBound.lean`, `569` lines, is **Checked by Lean.** outside the trusted base) |
| `Ratchet/LibsignalSession.lean` | 656 / 832 (402) | the Lean model of libsignal's session (ratchet, encrypt, decrypt) |
| `Ratchet/LibsignalSessionSM.lean` | 112 / 162 (59) | the session model as an SM scheme (ghost epochs, keys) |
| `Ratchet/LibsignalSMInstance.lean` (`LibsignalBinary/Specifications/CryptoGames/Ratchet/`) | 120 / 440 (48) | ACD19 Fig. 8 types and primitives over 32-byte effective salts (`Salt32`, `LibsignalCiphertextWithSalt32`, `LibsignalMsgPublicPart`, `lWire`, `lChainPRG`, `lSaltPRF32`, `dummyKey`, `vec32`), `X25519RealizesDh`, `ratchetKeyAdmissible`, `configR1OnCurve`, `macForgeryProb` (12 of its 33 definitions; `LibsignalWireOracleSpec` and the remaining Fig. 8 wrapper definitions and salt/wire reductions are outside the headline closures) |
| `Ratchet/LibsignalSim.lean` | 88 / 162 (44) | Fig. 8 state/ciphertext types (`Fig8St`, `Fig8C`), the spurious-step terms (`evictedKeySpuriousStepPrg`, `wireMacVerifiesTest`, `rootKdfSpuriousStepUnit`, `spuriousStepTerm`, `pointSpuriousStepPrg`, `rootKdfForgedEpochStartUnit`, `forgedEpochStartSpuriousStepTerm`), and `rootKdfAsPrg` (`**Trusted in part.**`, 10 of 13 definitions: `Fig8Comp`, `tagBytes`, `toWire` are in no headline's closure); `epoch0Term`, `GhostChain`, `epoch0Distinguisher`, `SimState`, and `Refine.sim` live in `Computational/Proofs/SpecLemmas/Session/ACD19/Ratchet/{LibsignalSim,LibsignalSimShallow,LibsignalSimC}.lean` outside `Computational/Specifications/` |
| `Ratchet/RootKdfDefs.lean`, `ChainDefs.lean`, `CreateChainDefs.lean`, `WireRatchetDefs.lean` | 32 / 79 (23), 13 / 69 (8), 16 / 55 (9), 3 / 43 (2) | root KDF as PRF-PRNG, chain step, key creation, `padOrTruncatePlain` |

**The primitives' games and libsignal's AEAD and reference primitives** (`LibsignalBinary/Specifications/CryptoGames/`: `CKA/`,
`FSAEAD/`, `AEAD/`, `Hash/`, `DH/`, `KEM/`):

| File | Lines / file (code) | Contains |
|---|---:|---|
| `CKA/Defs.lean` | 148 / 253 (86) | ACD19 Def. 12, Fig. 3, Def. 13 |
| `CKA/LibsignalCKA.lean` | 75 / 140 (29) | ACD19 §4.1.2's CKA over an abstract DH function, the X25519 model |
| `CKA/DDHDefs.lean` | 4 / 49 (3) | the CKA state type `CKA.DDH.State` |
| `FSAEAD/Defs.lean` | 27 / 330 (18) | ACD19 Def. 14 (syntax: `FSAEADScheme`, `ReceiveResult`) and the adversary type `FSAEAD.Adversary`; the game and advantage (Fig. 5, Def. 15, used by the paper theorems of §7), the query helpers and the restricted-AD predicates are outside the closure |
| `FSAEAD/Construction.lean` | 14 / 95 (7) | ACD19 Fig. 6, corrected (DEV-FS7–FS9) (`**Trusted in part.**`: the state types `RatchetSenderState`, `RatchetReceiverState`; `fromAEADPRG` and `skipKeys` are in no headline's closure) |
| `FSAEAD/Hybrid.lean`, `HybridWith.lean` | 3 / 263 (1), 8 / 332 (3) | the hybrid index helpers `isLookaheadHop` (`Hybrid.lean`) and `slotToHybridHopIndex`, and the oracle interface `IndexedOtccaSpec` (`HybridWith.lean`); ACD19 Thm 5's hybrids and reductions in both files are outside the closure (the paper theorems of §7 use them) |
| `Security.lean` | 4 / 69 (3) | the adversary type `RatchetAdversary` (`FSAEAD/PubDefs.lean`, 109 lines, the public message part `movePubPartToAD` (DEV-FS19), is in no headline's closure: **Checked by Lean.**) |
| `AEAD/WireAeadDefs.lean` | 139 / 203 (79) | the wire OT-CCA game and libsignal's wire AEAD (13 of 14 definitions; `toWireEnc` is outside the closure) |
| `AEAD/HMACDefs.lean`, `HKDFDefs.lean`, `CBCDefs.lean`, `CBCDecDefs.lean`, `Aes256.lean` | 48 / 97 (29), 38 / 86 (25), 54 / 150 (25), 31 / 85 (19), 150 / 216 (117) | HMAC-SHA256/8, HKDF, AES-256-CBC with PKCS#7 over an abstract block cipher, and (`Aes256.lean`, `**Trusted: definitions used by the statement.**`, unfolded by `KyberDelta` and the theorems of `CliElfLib` via `realPEParams`) the concrete FIPS 197 AES-256 block cipher `aes256Enc` / `aes256Dec` |
| `AEAD/EtMDefs.lean`, `LibsignalAead.lean` | 51 / 276 (36), 11 / 57 (6) | cipher and MAC syntax, the PRF game; identity keys |
| `Hash/Sha512.lean` | 78 / 118 (65) | concrete FIPS 180-4 SHA-512 compression `sha512CompressState` (unfolded by `KyberDelta` and `CliElfLib` via `realPEParams`) |
| `Hash/Keccak.lean` | 116 / 190 (96) | concrete FIPS 202 Keccak-p[1600] / SHA-3 / SHAKE functions called by Kyber-1024 and ML-KEM-768 (`18` of `24` definitions unfolded by `KyberDelta` and `CliElfLib`) |
| `DH/X25519.lean` | 65 / 113 (45) | concrete RFC 7748 Curve25519 Montgomery ladder `x25519Ref` and `x25519PubFromSecretRef` (unfolded by `KyberDelta` and `CliElfLib` via `realPEParams`) |
| `DH/X25519Group.lean` | 4 / 123 (2) | concrete Curve25519 prime-order x-only subgroup (`X25519Pt`, `x25519Dh`, `x25519EncPt`, `x25519EncT`, `x25519DecT`, `x25519Delta`; `63 / 123 (42)` across all 12 definitions in `Main_OPEN`) |
| `KEM/MlKem.lean`, `KEM/Kyber1024KeyGen.lean` | 489 / 621 (417), 88 / 134 (63) | concrete round-3 Kyber-1024 (`kyber1024EncapsVec`, `kyber1024DecapsVec`, `kyber1024KemKeyGen`, `kyber1024KpkeFailsWith`), FIPS 203 ML-KEM-768 incremental (`mlkem768Incremental`), and the 7 `SampleNTT` seed-termination predicates (`509 / 621 (431)` across all 63 definitions of `MlKem.lean` in the 8-headline union) |

**The legacy `ReductionDsl` reduction DSL, unified atomic operator tables, and target interfaces/codecs (untrusted; `0` lines in headline closures)**
(`Computational/Specifications/Reductions/ReductionDsl/` and `Computational/Proofs/LegacySpec/Pqxdh/Security/` — all **Checked by Lean** (`B4`), retained solely for the untrusted legacy `ReductionDsl` proofs and `libsignalCliPqSecure_holds`):

| File | Total lines (trusted lines) | Contains |
|---|---:|---|
| `Computational/Specifications/Reductions/ReductionDsl/Core.lean` | 1,488 (0) | `**Checked by Lean.**` (`0` of `120` definitions in any headline or OPEN word-RAM statement closure): generic costed reduction DSL (`Sig`, `Ty`, `Ty.Fits`, `Ty.Fix`, `Ops`, `Samplers`, `Iface`, `Comp`, `GameCodec`, `CostedReduction`, `TwoStageCostedReduction`, `ioCharge`, `ioChargeF`, `timeBudget`, `timeBudgetDeg`), used only by untrusted legacy lemmas |
| `Computational/Specifications/Reductions/ReductionDsl/Samplers.lean` | 70 (0) | `**Checked by Lean.**` (`0` of `4` definitions in any headline closure): coin-only uniform sampler helpers (`sampleIndex`, `UniformSamplerTag`, `unifSamplers`, `unifSamplers0`) |
| `Computational/Specifications/Reductions/ReductionDsl/AtomicOps.lean` | 1,206 (0) | `**Checked by Lean.**` (`0` of `126` definitions in any headline closure): unified 16-sort signature `atomicSig ℓ Pt` (`AtomicSort`), coin-only samplers `atomicBaseSamplers` / `atomicSamplers`, and the 8 atomic operator sub-tables (`143` operators) for legacy `ReductionDsl` proofs (word-RAM statements use DSL-free `Session/PrimOracle.lean`) |
| `Computational/Specifications/Reductions/ReductionDsl/TargetCodecs.lean` | 1,204 (0) | `**Checked by Lean.**` (`0` of `122` definitions in any headline closure): legacy `ReductionDsl` target challenger `Iface`s and source `GameCodec`s across L1, L2, L3, and the CLI adapter |
| `Computational/Proofs/LegacySpec/Pqxdh/Security/CostedBudgets.lean` | 267 (0) | `**Checked by Lean.**` (moved to `Computational/Proofs/LegacySpec/`): legacy PQXDH `ReductionDsl` step-cost and block-width budgets |

**Atomic-operator discipline, untrusted reduction witnesses, and compile-time closure guards.** All
protocol reductions share the single operator module `AtomicOps.lean` and the single
target-interface and game-codec module `TargetCodecs.lean`. No reduction operator bakes in secret
game state or composite multi-step loops: secret-keyed challenger calls flow exclusively through
typed `TargetCodecs.lean` tags, Bob's signed-pre-key scalar `s : BitVec 256` in
`StatementSpkModel.lean` is passed via `rIn`, and all reduction-specific state transitions (including
the 25,000-step Double Ratchet and SPQR symmetric-chain skip loops, the 2,000-entry skipped-key
lookup/eviction scans, and the outer session simulators and PRG distinguishers `simFig8`,
`simDeliverForge`, `epoch0Red`, and `uniformStartRed` in `SessionCostedReductions`) are
expressed as untrusted first-order `ReductionDsl.Expr` / `ReductionDsl.Comp` programs in
`Computational/Proofs/SignalPqxdh/Security/ReductionDsl/`, `Computational/Proofs/ReductionDsl/`, and
`Computational/Proofs/E2E/Dsl/`, checked by Lean with zero uncosted distinguishers in
`Computational/Specifications/`. Three compile-time guards in `Computational/Tests/Guards/` audit
this boundary at build time:
- `HeadlineAtomicOpsGuard.lean`: kernel `rfl` equalities and typed projections (Layer 1) plus a
  compile-time `#eval` import-graph and 7-root statement-closure audit (Layer 2) pinning the 2-entry
  `Sig` allowlist (`atomicSig`, `pqAtomicSig`), the 15-entry `Ops` allowlist (`Ops.sum`, `pqAtomicOps`,
  the 8 `atomic*Ops` sub-tables, and the 5 composed `atomic*Ops` bundles), the 16-entry `GameCodec`
  allowlist (including `authCodec`), positive reachability of all 8 `Atomic*Op` inductives, zero per-protocol `*CostedTables`
  modules or uncosted distinguishers in `Computational/Specifications/`, and 7 negative self-tests.
- `HeadlineSamplersGuard.lean`: kernel size-honesty and `.sDom = .unit` theorems (Layer 1) plus a
  7-root statement-closure `#eval` audit (Layer 2) pinning the 4-entry coin-only sampler allowlist
  (`unifSamplers`, `atomicBaseSamplers`, `atomicSamplers`, `pqAtomicSamplers`), banning protocol-state
  references inside samplers, and running 5 negative self-tests.
- `StatementPqRedsGuard.lean`: kernel type and budget checks on `CompositionCostedReductions`.

**Cost and value-size conventions.** The protocol-agnostic value-size and size-honesty predicates
`Ty.Fits`, `ValFits`, `OpsSizeHonest`, and `SampSizeHonest` are defined once in
`Computational/Specifications/Reductions/ReductionDsl/Core.lean`, where `Sig.sz` is mandatory (no
default `sz = 1`). `Core.lean` also defines a second, cost-independent family (`Ty.BaseFits`,
`OpsBaseBounded`, `SampBaseBounded`, `GameCodec.FitsOn`, `GameCodec.BaseFitsOn`) that is in no
headline's closure. Across all layers (PQXDH L1, Double Ratchet + SPQR L2, multi-session composition
L3, and the CLI-to-model adapter), `AtomicSort.blocks ℓ Pt` in `AtomicOps.lean` measures base values
in concrete 32-byte blocks (`.plain` = `ℓ / 32 + 1`, `.pbytes w` and `.bytes w` =
`(x.length + 31) / 32 + 1`, `.ghostSt` and `.binSt` unpacked by record/state block counts, `.pt` = `1`,
`.nat` = `(Nat.log2 n + 256) / 256`), with `OpsSizeHonest` and `SampSizeHonest` proved unconditionally
for every atomic sub-table and bundle in `Computational/Proofs/ReductionDsl/AtomicTablesHonest.lean`:
1. **PQXDH (`CostedBudgets.lean`, `Headline.lean`, and `Auth/Headline.lean`)**: `KeyIndCostedReductionBounds` and `Auth1KeyCostedReductionBounds` enforce
   `PqOpsSizeHonest pqAtomicOps`, `PqSampSizeHonest pqAtomicSamplers`, `totalCost ≤ stepCostBudget S b`,
   the per-kind step cost `CostBoundedByKind … ≤ stepCostBudgetSplit S b q_off` with online and random-oracle queries counted separately,
   `.size ≤ reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b)`,
   `totalQueries` (including signing queries `≤ 2 * b.q_total` and syntactic DDH queries `≤ 4 * b.q_total ^ 2 + b.q_total + S.N_dh + S.N_sess_tot` / `≤ 5 * b.q_total ^ 2 + b.q_total + S.N_dh + S.N_sess_tot`, paired with semantic `q_sig ≤ 2 * min S.N_spk_tot S.N_recv` and bilinear `q_ddh ≤ gdhQueryBudget S b` / `authGdhQueryBudget S b` in `KeyIndReductionQueryBounds` and `Auth1KeyReductionQueryBounds`), and `∀ ℓ`,
   `GRedBlockBounded S b ℓ` / `GRed2BlockBounded S b ℓ` bounded by `outputSizeBudget S b ℓ`
   (`pqKeyIndCodec.codecCost = 64`, `authCodec.codecCost = 32`; with `AuthCostedReductionBounds` for the standalone two-key `Auth` proof in `Computational/Proofs/`).
2. **Double Ratchet + SPQR V1 session reductions (`LibsignalBound.lean`, `StatementSpkModel.lean`,
   `StatementComposed.lean`)**: `fsCostedBounds`, `fig8CostedBounds`, and
   `sessionCostedReductionsBounded` enforce `GRedBounded` and `GTwoStageBounded` under
   `fsRatchetCostBudget (min (2 * q) (q + 2)) (qep + 1)` across the four two-stage FS-AEAD hybrid reductions (`prgRedZero`, `multiRed`, `prgRedAuth`, `multiRedAuth`) and `ratchetFsAdapterBudget (min (2 * q) (q + 2)) (qep + 1)` across the five lightweight FS-AEAD adapters in `FsCostedReds`, and under
   `ratchetCostBudget q (qep + 1)` across `Fig8CostedReds` and all reductions of
   `SessionCostedReductions` (`simFig8`, `simDeliverForge`, `epoch0Red`,
   `uniformStartRed`, `challSimDF`, `B_cka`, `B_prng`, `B_fs`, `B_cka_u`, `B_prng_u`, `B_fs_u`), paired with semantic target query
   bounds (`FSAEAD.MakesAtMostQueries`, `CKA.MakesAtMostQueries`, `PRFPRNG.MakesAtMostQueries`),
   while `spkCostedBounds` (`StatementSpkModel.lean`) bounds `SpkCostedReds` under
   `spkLeakRedUBudget q` (`16 * (q + 2)`) for `spkLeakRedU` and
   `spkHopBudget q qep ℓ = min (spkTier1Budget q qep) (spkTier2Budget q qep ℓ)` for `spkLeakRed`,
   `hop2PrgRedK`, and `hop2PrfRedK`, with single-step chain operations (`chainStep`,
   `spqrChainNextKey`) in `AtomicOps.lean` and the 25,000-step Double Ratchet / SPQR skip loops and
   2,000-entry skipped-key scans unpacked as bounded `Comp.iter` programs in
   `Computational/Proofs/ReductionDsl/`.
3. **Multi-session E2E composition and CLI-to-model adapter (`StatementPqReds.lean`,
   `StatementBinaryHarnessCore.lean`)**: `CliAdapterCostBounded` bounds `CliToModelAdapterProg` by
   `bhAdapterCostBudget S b qStart qDR ℓ`, and `CompositionCostedReductionsBounded` bounds `kindRed`
   and `prefixRed k` by `bhE2ECostBudget S b qStart qDR qInst qep ℓ` at
   `qInst := Finset.sup (Finset.range qStart) qs` (with `keyIndReductionBudget S qStart b` bounding
   `advK`'s handshake queries and `e2eGameCodec.codecCost = 64`, `e2eAdapterCodec.codecCost = 64`),
   through `GRedBounded` / `GRed2Bounded`. In addition to these total bounds, all three bound their
   step cost per source-query kind (`GRedCostByKind` / `GRed2CostByKind`, wrapping
   `CostBoundedByKind`, against `bhAdapterCostBudgetByKind` and `bhE2ECostBudgetByKind`):
   `bhQueryKind` puts offline random-oracle `.roQuery` calls in kind `1` and every online query in
   kind `0`, and `bhKindCounts b qStart qDR` counts them separately (`min b.q_ro b.q_total` and
   `min b.q_on b.q_total + qStart + qDR`). The per-kind budgets are the total budgets with
   `min b.q_on b.q_total` in place of `b.q_total` (also in the clamped table sizes), plus a
   separate charge per offline call. Only the cost is per kind: the target-query counts remain
   totals (`qSum = (List.ofFn (bhKindCounts b qStart qDR)).sum`), and `CliAdapterForwardsKinds`
   carries the per-kind counts of the composed adversary through `L_cli` to `B_A`, the source
   adversary of `kindRed` / `prefixRed k`.

**The hook models and codec** (`LibsignalBinary/Specifications/`):

| File | Lines / file (code) | Contains |
|---|---:|---|
| `LibsignalBinary/Specifications/LibsignalSignalMessage.lean` | 317 / 423 (215), 37 of its 38 definitions | the `SignalMessage` wire format (`tryFrom`, errors, `PublicKey.deserialize`) and prost's protobuf codec `protoSignalCodec`, as Lean functions; shared with the symbolic statement |
| `LibsignalBinary/Specifications/LibsignalTripleRatchet.lean` | 23 / 729 (6) | the parametric SPQR interface `SpqrModel` (`send`, `recv`, `sendPanics`, `recvPanics`); `entryOf`, `rngFillHook`, `zeroizeSecretHook`, `readVec32`, `diffieHellmanHook`, and `pubFromSecretHook` are in no headline closure (under `Program.pureMem` with `0` overrides and `0` external hooks; the layered `tripleRatchetExterns` is checked by Lean) |
| `LibsignalBinary/Specifications/LibsignalTripleRatchetRepr.lean` | 81 / 659 (47) | layouts and the uuid 1.26.1 parser model `uuidTryParse` (17 of its 52 definitions in the default closure; the theorems of `Computational/Theorems/Main.lean` also unfold `errTag`, 18 of 52; `logFilterAddr` is in no closure) |
| `LibsignalBinary/Specifications/LibsignalSpqr.lean` | 0 / 91 (0) | the empty-state `spqr::recv` model `spqrRecvEmpty` (the message-preamble check, DEV-LS24) |
| `LibsignalBinary/Specifications/LibsignalSpqrV1/KemFailFind.lean` | 12 / 73 (8) | `MlKem.tapePairFails` (`Bool` function on two byte lists `(t₁, t₂)` testing whether `t₁.length = 64 ∧ t₂.length = 64` and `K.honestExchangeFails ⟨t₁, _⟩ ⟨t₂.take 32, _⟩ = true`) and `MlKem.KemFailBad` (`Bool` predicate on a send-tape log testing whether some ordered pair `(t₁, t₂)` has `K.tapePairFails t₁ t₂ = true`, whose real-game probability `sessionKemFailProb` and `CliKemFailProb` charge at top level), in the closure of `L2_OPEN` (`SessionSecureRAM`), `Main_OPEN` (`CliPqxdhBinaryCorrectAndSecureRAM`), and `libsignalCliPqSecure_holds` (`**Trusted in part.**`, 2 of 6 definitions: the chosen-coin ML-KEM-768 failure-finding search game `MlKem.KemFailFindAdversary`, `MlKem.kemFailFindGame`, `MlKem.kemFailFindAdvantage`, and alias `KemFailFind`, DEV-KFF1, are outside the headline closures) |
| `LibsignalBinary/Specifications/HkdfSalt.lean` | 2 / 31 (1) | the HKDF salt type `Salt`, an optional 32-byte salt: `hkdfExtract`, `hkdf`, `deriveMessageKeys`, and `kdfPRG` (`Computational/Proofs/CryptoGames/AEAD/HKDFProofDefs.lean`) take a `Salt`, and `spqrRecvEmpty` returns one on success |
| `LibsignalBinary/Specifications/LibsignalAesCbc.lean` | 8 / 77 (5) | the LE byte encoding `toLEBytes`, `blockToBytes`, and `bytesToKey` (`**Trusted in part.**`: 3 of its 4 definitions unfolded via `PqxdhModelLink.lean`; `returnToLinkRegister` is in no headline closure) |

**No module under `Computational/Proofs/` or `LibsignalBinary/Proofs/` (the binary proofs) is
used by the statement of a theorem in `Computational/Theorems/`.** Both hold only proofs that Lean
checks: no trusted definition is declared there, and no file there has a trust banner other than
**Checked by Lean.** The standalone ACD19 theorems of §7 (`libsignal_session_sm_r1_proto` and the
ACD19 `theorem*` rows) are stated in `Computational/Proofs/` by design; they are not
headlines of `scripts/TrustedClosure.lean`, and they make no file trusted. `Computational/Tests/Guards/` is a proof tree like the rest of `Computational/Tests/`.

### Trust banners in Lean files

Every Lean file on the import path of the 9 promoted banner theorems of
[`scripts/trust_banner_headlines.txt`](../../scripts/trust_banner_headlines.txt) (the 6 headline theorems `L1`, `L2`, `L3`, `KyberDelta`, `Main`, and `L4` of
`Computational/Theorems/{Lemmas,Main}.lean` and the 3 ELF-direct headlines of `Symbolic/Theorems/{Refinement,Security}.lean`; `openHeadlineDefs = #[]`), outside the proof trees and `Symbolic/` specs,
starts its module docstring with one of four banners computed by `scripts/TrustedClosure.lean`
(`trusted_banners.csv` of a `--headlines-file scripts/trust_banner_headlines.txt` run):

| Banner | Meaning |
|---|---|
| **Trusted: the statement.** | a T file |
| **Trusted: definitions used by the statement.** | every definition in the file is in the closure; its theorems are checked by Lean |
| **Trusted in part.** | the banner names the definitions in the closure (or points here); the rest is checked by Lean |
| **Checked by Lean.** | no headline uses anything from the file |

The table below lists every file of `LibsignalBinary/Specifications/` outside T whose definitions only
the theorems of `CliElfLib` unfold (Tier 2 of their closures), and the names those
theorems unfold (`trusted_names` of `trusted_banners.csv`). These files say **Trusted in part.**, except `CryptoGames/AEAD/Aes256.lean`,
`CryptoGames/Hash/Sha512.lean`, `CryptoGames/DH/X25519.lean`, `CryptoGames/DH/X25519Group.lean`,
`CryptoGames/KEM/MlKem.lean`, `CliRun.lean`, and `CliProcess.lean`, whose definitions are all unfolded and which say **Trusted:
definitions used by the statement.** The Tier-2 files of `Symbolic/Specifications/`, which only the ELF-direct
headlines of `Symbolic/Theorems/` unfold, are listed directly in `trusted_banners.csv`.

| File | Names the theorems of `CliElfLib` unfold (`Main` and `L4` in `Computational/Theorems/Main.lean` the same, and `SymAdmReal`, `SymRefines`, and `SymSecure` unfolding `CliHooks` and `withRealSpqr`, and nothing of `SmDir.lean`) |
|---|---|
| `LibsignalBinary/Specifications/CryptoGames/AEAD/Aes256.lean` | `aes256Enc`, `aes256Dec`, and the FIPS 197 cipher / key-schedule definitions they call (all its definitions) |
| `LibsignalBinary/Specifications/CryptoGames/Hash/Sha512.lean` | `sha512CompressState` and the FIPS 180-4 round / schedule definitions it calls (all its definitions) |
| `LibsignalBinary/Specifications/CryptoGames/Hash/Keccak.lean` | `KeccakState`, `keccakRoundConstants`, `keccakRhoOffset`, `laneGet`, `keccakF1600Round`, `keccakF1600`, `keccakZeroState`, `packLane64`, `unpackLane64`, `keccakAbsorbBlock`, `keccakPadBlocks`, `keccakAbsorb`, `keccakExtractRate`, `keccakSqueezeBlocks`, `keccakSponge`, `sha3_256List`, `sha3_512List`, `shake256List` (18 of its 24 definitions; `sha3_256`, `sha3_512`, `shake256`, `shake128List`, `keccakPermuteN`, and `shake128BlockAt` are outside the headline closures) |
| `LibsignalBinary/Specifications/Curve25519.lean` | `EdPoint` and the pure Curve25519 / Ed25519 field and Edwards-curve definitions shared by `SignalPqxdh/Model.lean` and `Symbolic/Specifications/Concrete/ByteSpecs.lean` (`**Trusted: definitions used by the statement.**`, 261 lines, copied verbatim from `arm64-semantics`'s `VerifiedLibraries/Common/Spec/Curve25519.lean` at `v0.56.1` so `LibsignalBinary/Specifications/` owns it directly with zero engine imports outside `Arm64/Trusted/`) |
| `LibsignalBinary/Specifications/CryptoGames/DH/X25519.lean` | `x25519Ref`, `x25519PubFromSecretRef`, `x25519Basepoint`, and the RFC 7748 Montgomery-ladder / Curve25519 field definitions they call (all its definitions) |
| `LibsignalBinary/Specifications/CryptoGames/DH/X25519Group.lean` | `twistOrderL`, `x25519ZeroKey`, `x25519BaseKey`, `isX25519SubgroupKey`, `X25519Pt`, `publicKeyFintype`, `x25519BasePt`, `x25519Dh`, `x25519EncT`, `x25519EncPt`, `x25519DecT`, `x25519Delta`, and the `DecidableEq`/`Zero`/`SampleableType` instances on `X25519Pt` (all its definitions; `Main` only) |
| `LibsignalBinary/Specifications/CryptoGames/KEM/MlKem.lean` | `mlkem768Incremental`, `kyber1024EncapsVec`, `kyber1024DecapsVec`, the `SampleNTT` seed-termination predicates `Shake128SeedTerminates`, `Shake128MatrixTerminates`, `Mlkem768FromSeedTerminates`, `Mlkem768Encaps1Terminates`, `Mlkem768DecapsTerminates`, `Kyber1024EncapsTerminates`, `Kyber1024DecapsTerminates`, and the FIPS 203 ML-KEM-768 / Kyber-1024 definitions they call (all 63 of its definitions) |
| `LibsignalBinary/Specifications/RecordCodecs/Proto.lean` | `IdentityKeyPairStructure`, `PreKeyRecordStructure`, `SignedPreKeyRecordStructure` and the `encode` of each, `encodeProto3BytesField`, `encodeProto3Fixed64Field`, `encodeProto3Uint32Field`, `le64Bytes` (10 of its 29 definitions) |
| `LibsignalBinary/Specifications/SignalSession/SmDir.lean` | `partyAddress`, `textBytes` (2 of its 11 definitions; `Main` and `L4` only) |
| `LibsignalBinary/Specifications/SignalSession/CliRun.lean` | `CliHooks` (its sole definition, unfolded in `SymAdmReal`, `SymRefines`, and `SymSecure`; legacy `writeFileHook`, `writeStdoutHook`, and `PathOk` helpers moved to `LibsignalBinary/Proofs/SpecLemmas/SignalSession/IoHooksLegacy.lean`; see §2) |
| `LibsignalBinary/Specifications/SignalSession/Process.lean` | `processInputs` (all but `ProcessResult`; see §2) |
| `LibsignalBinary/Specifications/SignalSession/CliProcess.lean` | `rustPanicBanner`, `cliAbortStderrBanners`, `OutcomeMatchesProcess`, `cliProcessInputs` (all 4 of its definitions; see §2) |

`LibsignalBinary/Specifications/LibsignalHmac.lean`, `LibsignalBinary/Specifications/LibsignalE2E/HooksCommon.lean`,
`LibsignalBinary/Specifications/LibsignalE2E/HooksMallocng.lean`,
`LibsignalBinary/Specifications/LibsignalE2E/PqxdhHooksCommon.lean`, `LibsignalBinary/Specifications/LibsignalSpqrV1/TokenNames.lean`, and `LibsignalBinary/Specifications/RustHeap/Vec.lean`
are **Checked by Lean.**: no headline unfolds any of their definitions
(under `Program.pureMem`, `0` overrides and `0` external hooks; `TokenNames.lean` holds only the demangled names used by untrusted placed proofs). `CliElf.lean`, `CliBinaryPq.lean`, `PqDirNoMatch.lean`, and
`LibsignalCli/{HeadlineKeygenClean,ConcreteProfiles,HeadlineClean}.lean` are T files (`defaultStatementFiles`; the quarantined monolithic `HeadlineAbstract.lean`, intermediate Form-1 `HeadlineRAM.lean`, and legacy `StatementPqElf.lean` are checked by Lean); `Process.lean`,
`CliRun.lean`, and `CliProcess.lean` are Tier 2 (while `CliLabels.lean` and `CliExternsFixed.lean`
are under `Proofs/`, **Checked by Lean.**).

Rule 5 of `scripts/TrustedClosure.lean` (`specImportClosureViolations` over `.olean` import headers, alongside the internal CI spec-import lint) enforces that no file across `{Computational,LibsignalBinary,Symbolic}/Specifications/` imports (directly or transitively) any non-`Specifications/` repository module (`Proofs/`, `Theorems/`, `Tests/`, `Heap/`, etc.) or `Arm64.Legacy*`; [`Computational/scripts/check_computational_deps.py`](../scripts/check_computational_deps.py) checks
that no file of `Computational/Specifications/` imports a proof, a theorem, or a test and that each
theorem's body in `Computational/Theorems/` is its `_proof` (rules 2 and 3), while
[`comparator/run.sh`](../../comparator/run.sh) verifies every computational and symbolic headline
against its challenge statement with `std3`-only kernel axioms.

One statement file (**Trusted: the statement.**) holds definitions that only the theorems of
`CliElfLib` unfold, and two shared `LibsignalBinary/Specifications/` Tier-2 files have more names in those closures than in the default
one (`HooksCommon.lean`, `HooksMallocng.lean`, and `PqxdhHooksCommon.lean` have `0` unfolded definitions on the stock ELF under `Program.pureMem` with `0` overrides and `0` external hooks):

| File | Names the theorems of `CliElfLib` unfold beyond the default closure |
|---|---|
| `LibsignalBinary/Specifications/SignalSession/PqDirNoMatch.lean` | `AgreeExcept`, `OutcomeMatchesModelExceptPath` (2 of its 3 definitions; `CliBinaryPq.lean` states `CliSpecPqxdhNoMatchOrExcusedAbort` directly over them) |
| `LibsignalBinary/Specifications/LibsignalTripleRatchetRepr.lean` | `errTag` |
| `LibsignalBinary/Specifications/LibsignalAesCbc.lean` | `blockToBytes`, `bytesToKey` (`returnToLinkRegister` is in no headline closure) |

Reductions in the costed security statements are deep-embedded `ReductionDsl` programs (`CostedReduction` and
`TwoStageCostedReduction` from `Computational/Specifications/Reductions/ReductionDsl/Core.lean`) whose polynomial step cost (`totalCost`),
oracle-query counts (`totalQueries`), and value-size honesty (`OpsSizeHonest`, `SampSizeHonest`,
`CostedOpsSizeHonest`, `CostedSampSizeHonest`, `GRedBounded`, `GRedCostByKind`, `GRed2CostByKind`,
`PqOpsSizeHonest`,
`PqSampSizeHonest`, `GRedBlockBounded`, `GRed2BlockBounded`), and honest running time are checked by Lean; the concrete
reduction programs reside in `Computational/Proofs/SignalPqxdh/Security/ReductionDsl/`, `Computational/Proofs/ReductionDsl/`, and `Computational/Proofs/E2E/Dsl/`
outside the trusted base, guarded by `Computational/Tests/Guards/HeadlineAtomicOpsGuard.lean` and `Computational/Tests/Guards/HeadlineSamplersGuard.lean`.

**`totalCost` is an op count, not a running time.** `Expr.cost`, `Comp.cost`, and `totalCost` count
DSL steps with a constant charge per table entry (`O.cost o`, `I.qCost g`, `I.smp.sCost s`), whatever
the width of the values involved. The honest-time conjunct prices value width separately:
`Expr.ioCharge W` / `Comp.ioCharge W` charge every operator, arithmetic, `len`/`take`, sampler, and
query site the static word caps (`Ty.ioCap W`, leaf caps `Sig.ioCap`) of its input and output types,
and `CostedReduction.ioTotal q W` / `TwoStageCostedReduction.ioTotal` add the codec's query and
answer caps per handled query. The boundedness predicates `GRedBounded`, `GTwoStageBounded`
(`LibsignalBound.lean`), and `GRed2Bounded` (`StatementBinaryHarnessCore.lean`) now also require
`SigIoCapSound S` (the static leaf caps are sound: `sz b x ≤ W → io b x ≤ ioCap b W`) and
`OpsNoTbl O` (no operator takes or returns a `.tbl`); for the PQXDH block forms `GRedBlockBounded` and
`GRed2BlockBounded` (`CostedBudgets.lean`), whose tables are fixed to `pqAtomicSig` / `pqAtomicOps`,
these two facts are the fields `sig_ioCapSound` and `ops_noTbl` of the bounds structures in
`Headline.lean` and `Auth/Headline.lean`. All five predicates require

```
totalCost q + ioTotal q W ≤ timeBudget c W = c · 2^12 · (W + 1)^4
```

at the predicate's run-local value width `W` (for example `2 · (costBudget + q + 1) · (B + 1)` in
`GRedBounded`, `outputSizeBudget S b ℓ` in the block forms), where `c` is the predicate's op-count
budget. `Computational/Tests/Guards/TimeBudgetGuard.lean` checks that these predicates still
carries the `SigIoCapSound`, `OpsNoTbl`, and time conjuncts, so dropping one fails CI.


### Full name lists for banners that point here

When a **Trusted in part.** file uses too many definitions to list inline in its module banner, the
banner points here (and `trusted_banners.csv` records the complete machine-generated list for every
module). Each row below lists the file's `trusted_names` from the default `scripts/TrustedClosure.lean`
run, followed by any definitions that only the `CliElfLib` headlines unfold, marked ELF-only:

| File | Unfolded definitions (`trusted_names`) |
|---|---|
| `LibsignalBinary/Specifications/CryptoGames/AEAD/WireAeadDefs.lean` | `WireAEAD`, `WireAdversary`, `WireCodec`, `WireState`, `idealEnc`, `libsignalReceiveWire`, `libsignalWireAead`, `wireDecrypt`, `wireEncode`, `wireEncrypt`, `wireOtccaAdvantage`, `wireOtccaGame`, `wireSpec` (13 of 14 definitions; `toWireEnc` is outside the closure) |
| `LibsignalBinary/Specifications/CryptoGames/Ratchet/LibsignalSMInstance.lean` | `LibsignalCiphertextWithSalt32`, `LibsignalMsgPublicPart`, `Salt32`, `X25519RealizesDh`, `configR1OnCurve`, `dummyKey`, `lChainPRG`, `lSaltPRF32`, `lWire`, `macForgeryProb`, `ratchetKeyAdmissible`, `vec32` (12 of 33 definitions) |
| `Computational/Specifications/MainSecurity/OracleWordRAM.lean` | `33` of `75` top-level definitions unfolded by promoted `HeadlineAbstract.lean` via `RAMAdversaryNative.lean` (`Fits`, `RAMBinOp`, `RAMBinOp.eval`, `RAMCond`, `RAMInstr`, `RAMProgram`, `natFieldBits`, `ramInstrBits`, `ramProgramBits`, `RAMData`, `RAMData.{set, zero}`, `wordsFor`, `packBitsAux`, `packBits`, `wordBits`, `unpackWords`, `writeWords`, `RAMCfg`, `RAMStep`, `RAMMacros`, `RAMMacros.none`, `ramLiftCoins`, `ramStep`, `ramInstrPreCost`, `ramStepWithin`, `ramRunWithin`, `RAMSnapshot`, `RAMSnapshot.empty`, `ramLoad`, `ramRunPhase`, **`evalOracleRAM`**, and **`evalRAMPhase`**; the remaining `42` top-level definitions — `ramRun`, `supportAnsLe`, `RAMPhaseHalts`, `RAMPhaseHaltsCont`, `RAMBudget`, `TwoStageRAMBudget`, boundary wire structures `WireCodec`..`TwoStageWireSpec`, and all `OracleRAMTransducer`, `TwoStageRAMTransducer`, `RAMTransducerBounded`, `RAMTwoStageBounded`, and `*IO` / `*LoopIO` helpers — are outside all promoted `HeadlineAbstract.lean` closures) |

## 4. What Lean does not check, so you check it by reading

1. **The `ReductionDsl` interpreter, unified atomic operator/interface/codec modules, and CLI-boundary
   relabelling.** Every reduction program in PQXDH (`KeyIndCostedReductionFamily S` in
   `Computational/Proofs/LegacySpec/Pqxdh/Security/Headline.lean` and `HeadlineDelta.lean`, `Auth1KeyCostedReductionFamily S` in `Computational/Proofs/LegacySpec/Pqxdh/Security/Auth/Headline.lean`, and the standalone `KeyInd2KeyCostedReductionFamily` and `AuthCostedReductionFamily` in `Computational/Proofs/SignalPqxdh/TwoKeyAndAuthStatements.lean`, witnessed in
   `Computational/Proofs/SignalPqxdh/Security/ReductionDsl/`) and in the Double Ratchet, SM, FS-AEAD, CKA, PRNG,
   `DeliverForge`, epoch-0 / uniform-start PRG distinguishers, and E2E stack (`Fig8CostedReds`, `FsCostedReds` in
   `Computational/Proofs/LegacySpec/Session/ACD19/Ratchet/LibsignalBound.lean`,
   `SessionCostedReductions` in
   `Computational/Proofs/LegacySpec/Session/StatementComposed.lean`, `SpkCostedReds` in
   `Computational/Proofs/LegacySpec/Session/StatementSpkModel.lean`, `CliToModelAdapterProg` in
   `Computational/Proofs/LegacySpec/Game/StatementBinaryHarnessCore.lean`, and
   `CompositionCostedReductionFamily` in
   `Computational/Proofs/LegacySpec/Reductions/Pqxdh/StatementPqReds.lean`, witnessed in
   `Computational/Proofs/ReductionDsl/` and `Computational/Proofs/E2E/Dsl/`) is an
   untrusted deep-embedded `ReductionDsl` program (`CostedReduction` or `TwoStageCostedReduction`) in `Computational/Proofs/` whose runtime step
   cost (`totalCost`), program size (`.size`), oracle query counts (`totalQueries`), and 32-byte block value-size bounds
   (`OpsSizeHonest`, `SampSizeHonest`, `CostedOpsSizeHonest`, `CostedSampSizeHonest`, `GRedBounded`,
   `GTwoStageBounded`, `GRed2Bounded`, `GRedCostByKind`, `GRed2CostByKind`, `PqOpsSizeHonest`,
   `PqSampSizeHonest`, `GRedBlockBounded`, `GRed2BlockBounded`) are
   machine-checked by Lean. To trust that these
   bounds assign honest atomic primitive/oracle costs and run the adversary once with polynomial overhead,
   you read the 3,759-line (2,965 code-line) 4-file `ReductionDsl` specification (`Core.lean`,
   `Samplers.lean`, `AtomicOps.lean`, and `TargetCodecs.lean` in
   `Computational/Specifications/Reductions/ReductionDsl/`) and the PQXDH, Ratchet, SPK, and E2E budget definitions
   (`Computational/Proofs/LegacySpec/Pqxdh/Security/CostedBudgets.lean`,
   `Computational/Proofs/LegacySpec/Session/ACD19/Ratchet/LibsignalBound.lean`,
   `Computational/Proofs/LegacySpec/Session/StatementSpkModel.lean`,
   `Computational/Proofs/LegacySpec/Game/StatementBinaryHarnessCore.lean`).
   The honest-time conjunct `totalCost q + ioTotal q W ≤ timeBudget c W` (section 3) is a
   theorem about the DSL program, not about a machine. Reading it as a running-time bound rests on
   two modelling assumptions that Lean does not check:
   - **Per-op model (C2).** Evaluating table entry `o` on input `x` takes at most a fixed constant
     times `Ops.honestCost O o x = O.cost o + Ops.ioW O o x`, the constant part plus the actual input
     and output size in 256-bit words (`Ty.io`, leaf sizes `Sig.io`); likewise each query and
     sampler site costs a constant times `I.qCost g` / `I.smp.sCost s` plus its I/O words. You check
     this by reading the shared tables (`AtomicOps.lean`, `Samplers.lean`, `TargetCodecs.lean`),
     including the `Sig.io` / `Sig.ioCap` of `atomicSig` (`AtomicSort.io`, `AtomicSort.ioCap`).
   - **Run values fit `W` (B2(b)).** The static charge `Ty.ioCap W` bounds the actual words
     `Ty.io` only for values with `Ty.Fits W`, so the bound speaks about runs whose values fit the
     predicate's width `W`. `Comp.fits_eval` (`Computational/Proofs/ReductionDsl/Size.lean`) bounds
     run values by input size plus step cost plus the oracle-answer bound, and the headline widths
     are chosen to cover that sum; whether every run value of a headline reduction fits that `W` is
     part of the model you accept here.
   - **Caveat: `.tbl` is charged no I/O.** `Ty.io` and `Ty.ioCap` give a `.tbl` value `0` words, and
     `tget` / `tset` pay only for their `nat` key. `OpsNoTbl` keeps tables out of every operator's
     input and output, but reduction state and codecs may still hold them: the Fig. 8 SM codecs
     (`fig8SmCodec`, `fig8SmCodecDF`, whose `.cr` responses contain a `.tbl`) and the CKA SM codecs
     (`ckaSMCodec`, `ckaSMCodecDF`) are not table-free, so the work of producing or consuming those
     `.cr` responses is paid only through the per-query constant `qCost` of their interface.
2. **The fixed-test terms are small.** `macForgeryProb`, `forgedEpochStartSpuriousStepTerm`, `spuriousStepTerm`, `eps0IdealUnit`, `epoch0ChainForgeryTerm`, `spkSwapSpuriousStepTerm`, and the second half of `epoch0Term` are
   non-uniform suprema over fixed tests of concrete HMAC, HKDF, and X25519 (with chain counter `c < 2^32` and wire length `ser.length < 2^32` across all of them, checked by `Computational/Tests/Guards/MacSupCapsGuard.lean`), not advantages of efficient adversaries. In particular,
   restricting `c < 2^32` and `ser.length < 2^32` makes `macForgeryProb` and the companion spurious-step / epoch-0 forgery suprema non-vacuous in the random-function
   heuristic (for an idealized random function `{0,1}^256 × {0,1}* → {0,1}^64`, the unbounded
   supremum over all `ser` is `1` almost surely, whereas over `ser.length < 2^32` Chernoff plus a
   union bound concentrates it at `≈ 2^-64` almost surely), while computational PRF security of
   `hmacScheme F` alone still does not bound a non-uniform supremum; for concrete `hmacWith F`,
   `macForgeryProb F ≈ 2^-64` rests on pointwise key-regularity (min-entropy) of the compression
   function `F` — that no
   finite-state inner block-chain map `g_m : ShaState → ShaState` correlates
   `g_m(F(IV, k₀ ⊕ ipad))` with `F(IV, k₀ ⊕ opad)` to bias
   `trunc₆₄(F(F(IV, k₀ ⊕ opad), pad₉₆(g_m(s₀(k)))))` under uniform `k` (DEV-LS23). Separately,
   `δ` is a parameter that the hypothesis `_hδ` ties to the key-collision probability. `macForgeryProb` is at
   least `2^-64` for every choice of primitives (an 8-byte tag), which sets the 8-byte MAC tag floor
   of the bound ([`READING_THE_THEOREMS.md`](READING_THE_THEOREMS.md), DEV-LS31). In `StatementComposed.lean` and
   `StatementSession.lean` (`fig8MixShortAuthV1`, `fig8MixShortPrivV1`, `hiddenSaltMixtureBound`,
   `fsAeadMixtureBound`, `fsAeadAuthMixtureCompBound`, `fsAeadAuthSlotSumBound`), non-honest
   wire-MAC forgeries are hoisted out of the `(t, j)` loop so `4 * macForgeryTerm Z q = 4 · q · macForgeryProb`
   is paid once per last-leak bucket (`8 · q · macForgeryProb` across honest-header and forged-header
   modes in `fig8MixShortAuthV1`), once per privacy challenge-epoch FS-AEAD instance (`fig8MixShortPrivV1`),
   and once per `DeliverForge` boundary cell or `(tL, par)` parity bucket (`hiddenSaltMixtureBound`).
   Together with the companion spurious-step and epoch-0/SPK 8-byte tag-test terms, the per-session
   contribution grows linearly in `qep` and `q` as `(92 · qep + 96) · q · 2^-64` for `qep ≥ 1`
   (`112 · q · 2^-64` at `qep = 0`, e.g. `≈ 2^-12.47` across `2^25` promoted sessions at
   `q = qep = 1,024`). Compared to the earlier per-`(t, t_L, j)` cell bound, this bucket partition
   is formally incomparable rather than a strict tightening: it drops the MAC term from
   `O(qep² · q² · μ)` to `O(qep · q · μ)` in exchange for up to `1.95×` more PRF-PRNG terms, up to
   `1.74×` more FS-AEAD terms (for `q ≥ 1`; `2.33×` at `q = 0, qep = 1`), and a re-indexed, enlarged
   reduction family under `ratchetCostBudget q (qep + 1)` (DEV-C14).
3. **The closed primitive specifications, process/syscall model, and `.symtab` labels match the real standards, OS, and ELF** (tier 2–3, §3 & §5), for the theorems of
   `Computational/Theorems/Main.lean` (`Program.pureMem` has `0` overrides and `0` external hooks, so every instruction including Rust panic paths and SPQR's CPU probe executes from plain loaded ELF memory, the theorems of `Main.lean` use no external hook model, and the argued DEV-E1 applies only to the proof-side fixed-image table `cliHookTable`; only the `5` `SampleNTT` entry addresses used by the `CliReachesSampleNttStuck` excuse are resolved uniquely by name from `elf.symbols` via `Arm64.Obj.lookupUnique` inside `MlKemSampleNttStuckAt`).

For the PQXDH (`PqxdhCorrectAndSecureδ`), leaked-SPK, PQXDH-mode CLI, and model-level composed
(`StatementComposed.lean`, `StatementModel.lean`) headlines, you likewise check: (1) the unified
`ReductionDsl` atomic operators, coin-only samplers, target interfaces, and game codecs
(`Computational/Specifications/Reductions/ReductionDsl/{AtomicOps,Samplers,TargetCodecs}.lean`),
together with the PQXDH budgets (`CostedBudgets.lean`), the leaked-SPK reduction types and budgets
(`StatementSpkModel.lean`: `spkLeakRedUBudget`, `spkHopBudget`), and the multi-session E2E composition and CLI-adapter reduction bundles and budgets
(`StatementPqReds.lean` and `keyIndReductionBudget` / `bhAdapterCostBudget` / `bhE2ECostBudget` in
`StatementBinaryHarnessCore.lean`); (2) the leaked-SPK
terms (`epoch0ChainForgeryTerm`, `spkSwapSpuriousStepTerm`, `spkSwapCreationPointHitTerm`, `hop2CreateCollTerm`, `spkSwapHiddenScalarGuessTerm`), the
PQXDH collision/KEM-correctness terms (`pqxdhKeyIndAdvantageBoundActiveδ S b.q_on δ_kem 0 0 0` and `kemDecapsFailureTerm S δ_kem`
in `Bound.lean` and `HeadlineDelta.lean`), and the SPQR V1 hidden-salt and ML-KEM failure terms
(`hiddenSaltMixtureBound` in `StatementComposed.lean` and `2 * sessionKemFailProb` in `SessionSecure` /
`2 * CliKemFailProb` on both clauses of `CliPqxdhSecurityFor`, over `MlKem.tapePairFails` and `MlKem.KemFailBad`
in `KemFailFind.lean`, DEV-LS36, DEV-KFF1); and (3) for the ELF theorems, the 9 closed primitive
specifications of `realPEParams` (`realCrypto`, `realPqxdhPrims`) and `.symtab` lookup (`Arm64.Obj.lookupUnique` in `MlKemSampleNttStuckAt`) in `CliBinaryPq.lean` (`0` overrides and `0` external hooks on the stock ELF under `Program.pureMem`: SHA-256 `sha256Compress`, FIPS 197 `aes256Enc`/`aes256Dec`, RFC 7748 `x25519Ref`/`x25519PubFromSecretRef` over `x25519Basepoint`, FIPS 180-4 `sha512CompressState`, Kyber-1024 `kyber1024EncapsVec`/`kyber1024DecapsVec` over FIPS 202 `CryptoGames.SHA3`, and FIPS 203 `mlkem768Incremental`).

## 5. Tier 3: the shared foundations and tools

- **Lean's kernel and std3.** Standard (`propext`, `Classical.choice`, `Quot.sound`).
- **No `bv_decide` or compiler-trust axioms.** No headline theorem depends on a `bv_decide`
  certificate axiom (`<lemma>._native.bv_decide.ax_…`) or any compiler-evaluation axiom
  (`ofReduceBool`, `ofReduceNat`, `trustCompiler`):
  [`comparator/run.sh`](../../comparator/run.sh) (and
  [`arm64-semantics/scripts/axiom-audit`](../../arm64-semantics/scripts/axiom-audit)) fail-closed
  enforces that every headline's axiom cone is a subset of `std3`, and
  [`scripts/trusted-closure.sh`](../../scripts/trusted-closure.sh) reports each headline's exact
  kernel axioms (`## Axioms` in `trusted_closure.md`) for inspection. Trusting the headlines does
  not require trusting Lean's compiler or runtime on SAT-certificate checks.
- **Mathlib and VCVio**, at the versions pinned in [`lake-manifest.json`](../../lake-manifest.json). VCVio provides the probability
  monad, `boolBias` (the advantage), and `PRGScheme`.
- **`arm64-semantics`**, the AArch64 instruction semantics, memory model, and image loader, pinned as
  a git submodule (commit `a7cc07516f2c` on `main`, `v0.76.4`).
  The engine's own `Arm64/Trusted/*` and `Specs/*` trees are self-contained (trusted modules import
  no proof or testing module) and free of soundness escapes (`axiom`, `sorry`, `bv_decide`,
  `native_decide`, `unsafe`, `@[implemented_by]`, `@[extern]`), with zero theorems in `Spec`
  modules. Its syntax and semantics follow the Arm Architecture
  Reference Manual A64 encoding classes and ASL specification ([`arm64-semantics/README.md`](../../arm64-semantics/README.md)), and it is
  differentially tested against Unicorn (QEMU's AArch64 core), the Sail Armv9.4-A model, and LLVM's
  assembler. Overrides run through `Step.extern`, which faults if an override changes a frozen byte or the
  symbol table. `EdPoint` and Curve25519 field arithmetic now live directly in repository Tier 2 at `LibsignalBinary/Specifications/Curve25519.lean` (261 lines, copied verbatim from `VerifiedLibraries/Common/Spec/Curve25519.lean` at `v0.56.1`), so 100% of engine definitions reached by any headline closure reside under `Arm64/Trusted/` (`0` files outside `Arm64/Trusted/`).
  The theorems of `CliElfLib` (and `Main_OPEN`) use the trusted ELF process loader and semantics layer
  (`Process/Loader.lean`, `Process/Assumptions.lean`, `Process/Semantics.lean`, `Process/Types.lean`, `Pure/{Align,Ascii,Bytes}.lean`),
  the instruction semantics (`ISA/*`), and the system calls
  (`Syscalls/*`, including `Syscalls/Fs/ReadWritev.lean`). Neither `ProofLib/Placed/Multi.lean`, `Arm64/Trusted/Object/{Labels,Placed}.lean`,
  `Arm64/Trusted/Process/Placed.lean`, `VerifiedLibraries/Mallocng/Spec/PlacedLib.lean`, nor
  `ProofLib/Hoare/{LibcHooks,MultiCodeROHook}.lean` is in any headline's trusted closure. None of the closures unfolds a definition of the engine's
  `Arm64/Legacy/Object/{LinkedImage,Loader}.lean` or the engine's testing loader `Arm64/Testing/Harness/ElfRegionLoad.lean`.

  **Scatter/gather stdio syscalls (`readv` / `writev`).** `Syscall.standard` models `readv` (65) and `writev` (66) as scatter/gather stdio I/O (`Syscalls/Fs/ReadWritev.lean`, trusted). On the pinned stock `ld.lld` ELF (SHA-256 `a56571e5…`), `llvm-objdump -d` finds 32 `svc` sites, none issuing `readv`; the single `writev` site (`0x479578`) is in musl's `__stdio_write` (`0x4794bc`), whose address appears as a data pointer only in the `write` slot of `__stderr_FILE` (`0x4cd028` in `.data`), and no instruction branches to it directly. Measured, not kernel-checked; no theorem relies on it.
- **Trust shift: plain ELF-memory execution (`Program.pureMem`, zero overrides, zero `.data` patches).**
  The ELF headlines (`Main`, `MainAnyKem`, `L4`, `SymRefines`, `SymSecure`) execute on the parsed ELF image `cliElfBytes` under `Program.pureMem` from plain `ElfImage.loadState`, with no library placement, no instruction overrides, and no initial memory patches.
  - **What left the trusted base:** `libsignalSessionLib` / `libsignalSessionMultiLib`, `GeneratedLean.LibsignalSessionPlacedObj` (+ `Shard0..31`, 85,724 lines), `GeneratedLean.LibsignalSessionExtractedObj` (11,300 lines), `ProofLib/Placed/Multi.lean` (`DataDisjoint`), `Arm64/Trusted/Object/{Labels,Placed}.lean`, `Arm64/Trusted/Process/Placed.lean`, `LinkedAt` / `LinkedIn` (`libsignal_cli_elf_linked_in`), `CliLabelsFromObjects` / label gate A (`libsignal_cli_labels_from_objects`), `Placed.CliElfCodeMatchesPlaced`, `DirectOrBranchStub`, `LibsignalSpqrV1/TokenNames.lean`, assumption `A-LINK` as a headline requirement, initial `.data` patching for SPQR's CPU probe (SPQR's linked `Once::call` probe now runs on the modelled `AT_HWCAP = 0x2319fb` auxv), and the 18 panic overrides (`cliPanicOverrides` / `overrideProgram` / `abortOnPanic` / `sigAbrt`, DEV-E7 retired). Tier 3b (`generated`) is **0 files / 0 constants / 0 lines**.
  - **What entered the trusted base:** engine `Arm64.Obj.lookupUnique` (`Arm64.Trusted.Pure.Bytes`, already part of the engine's `Arm64/Trusted/` tree), together with `CliRunsTo`, `cliRun`, `MlKemSampleNttStuckAt`, and `CliReachesSampleNttStuck` in `LibsignalBinary/Specifications/SignalSession/CliBinaryPq.lean`.
  - **The remaining `.symtab` trust point:** the pinned ELF's `.symtab` accurately labels the `5` `SampleNTT` entry points (resolved uniquely via `Arm64.Obj.lookupUnique` inside `MlKemSampleNttStuckAt`, naming only the seed-divergence excuse `CliReachesSampleNttStuck`, DEV-CLI22). Every instruction of the run itself — including all linked `core`/`alloc` Rust panic entry points running through abort-only `rdl_shim.S` shims (`b abort`) and musl `abort` to `ExecStatus.Signaled 6#7` — is fetched directly from plain loaded ELF memory.
  - **Off-TCB kernel-checked cross-checks:** `LibsignalBinary.Proofs.SpecLemmas.SignalSession.ElfDirectBridge.cliElf_symtab_agrees_with_placement` proves in Lean's kernel that all `5` `.symtab`-resolved `SampleNTT` addresses coincide with the unique `libsignalSessionLib` placement (`ElfPlaced.cliElf_linkedIn`), while untrusted `CliLabelsFromObjects` (`LibsignalBinary/Proofs/Placed/CliLabels.lean`) and `scripts/stock-pin/alink_check.py` remain built and checked in CI.
- **Zero-override, zero-hook execution model** (theorems of `CliElfLib` only). On the stock `ld.lld` ELF, `CliRunsTo` (`CliBinaryPq.lean`) runs under `Program.pureMem` with `0` overrides and `0` external hooks (the empty audit table `cliHookTablePlaced`, the 55-symbol non-panic audit list `cliDehookedSymsPlaced`, and the 18-symbol proof-side panic list `cliPanicSymbolsPlaced` live in untrusted `LibsignalBinary/Proofs/Placed/CliBinaryPqPlaced.lean`), while `realPEParams` (`realCrypto`, `realPqxdhPrims` in `CliBinaryPq.lean`, and `realCliHooks : CliHooks` in `ElfBinding.lean`) fixes the closed specification-level primitive bundle (SHA-256, FIPS 197 AES-256, RFC 7748 X25519, FIPS 180-4 SHA-512, Kyber-1024 / FIPS 202 SHA-3, and FIPS 203 ML-KEM-768).
  De-hooked / linked, so the linked ELF bytes execute directly from loaded memory: all `55` non-panic external symbols listed in untrusted `cliDehookedSymsPlaced` plus all `18` crate-referenced Rust panic entry points in `cliPanicSymbolsPlaced` (plus internal `alloc::raw_vec::capacity_overflow`) — the
  `5` `__rust_*` allocator shims wired to `VerifiedLibraries.mallocngLib` (discharged proof-internally via `cliElf_mallocng_linkedIn`), `read_file`,
  `read_stdin`, `write_file`, and `write_stdout` in `SignalSessionIoPlacedObj` proved against musl
  `open`/`read`/`write`/`close`/`__errno_location` in `LibsignalBinary/Proofs/{SignalSession/CliIo,HookDischarge/CliIoFmt}/`,
  `memcpy` and `memset` executed as `VerifiedLibraries.mallocngLib` blocks `20` and `21`,
  `memmove`, `bcmp` (with the `memcmp` it tail-calls), `strlen`, `memrchr`, `from_utf8`,
  `core::fmt::write` (with its `7` `core::fmt::Formatter::{write_str, pad}` and `<str / u8 / u32 / u64 / usize as Display>::fmt` externs),
  `alloc::fmt::format::format_inner`, `duration_since`, `SystemTime::add`, `subtle::black_box`,
  the two X25519 `Drop::drop` destructors (`StaticSecret`, `SharedSecret`), the two X25519 operations
  (`<PublicKey as From<&StaticSecret>>::from`, `StaticSecret::diffie_hellman`), the `7` `curve25519_dalek`
  Ed25519/scalar operations, `libcrux_ml_kem` Kyber-1024 (`mlkem1024::kyber::{encapsulate, decapsulate}`)
  and all `7` `mlkem768::incremental` functions (`KeyPairCompressedBytes::{pk1, pk2, from_seed}`,
  `encapsulate1`, `encapsulate2`, `decapsulate_compressed_key`, `validate_pk_bytes`),
  `sha2::sha256::compress256` and `sha2::sha512::compress512` (running with `sha2` 0.11.0
  `cpufeatures` ARMv8 hardware SHA-2 + software fallback),
  `libcrux_hmac::hmac` (with its `libcrux_sha2::hacl::*` SHA-256 helpers),
  `cpufeatures::aarch64::getauxval_hwcap`,
  `std::sys::sync::once::futex::Once::call` (executing SPQR's CPU-feature probe on `AT_HWCAP = 0x2319fb` and selecting the ARMv8 `PMULL` GF(2¹⁶) path), and
  `signal_crypto::aes_cbc::aes_256_cbc_encrypt` and `aes_256_cbc_decrypt` (running with `aes` 0.9.1
  `autodetect::Aes256` ARMv8 hardware AES + `fixslice64`) — plus `<String as Clone>::clone`.
  By definition of `Program.pureMem`, `externAt? a = none` at every address, so every instruction (including Rust panics) executes its loaded ELF bytes directly. DEV-E6 and DEV-E8
  record the allocator and AES-256-CBC / SHA-2 cutovers (DEV-E7 is retired); DEV-E1, E3, CLI4, CLI8, and CLI19 apply only to the
  proof-side fixed-image hook table `cliHookTable`. The bump allocator (`E2E.allocHook0`,
  `E2E.reallocHook0`, `E2E.allocZeroedHook0`, the never-freeing `E2E.deallocHook`, in
  `LibsignalBinary/Proofs/SpecLemmas/SignalSession/HooksCommonLegacy.lean`) remains a fixed
  model only for the proof-side fixed-image helpers over `cliHookTable`
  (`LibsignalBinary/Proofs/SpecLemmas/SignalSession/CliRunFixed.lean`), which
  are outside the closure of `Computational/Theorems/`: the headline theorems use `Program.pureMem`
  and execute the linked `mallocng` allocator bytes directly (DEV-E6; the fixed table
  also meets the live-token extern contracts `cliExterns_ok` in
  `LibsignalBinary/Proofs/SignalSession/Cli/CliExternsWitness.lean`).
  **AES-256-CBC and SHA-2 are de-hooked with ARMv8 hardware acceleration on the stock ELF (DEV-E8).** In the ELF headlines,
  `signal_crypto::aes_cbc::aes_256_cbc_encrypt` and `aes_256_cbc_decrypt` (`lib2_10.o`),
  `cpufeatures::aarch64::getauxval_hwcap` (`lib2_12.o`), the `aes` 0.9.1 `autodetect::Aes256`
  implementation (`lib2_9.o` + monomorphized `aes::armv8` `AESE`/`AESD`/`AESMC`/`AESIMC` routines in
  `lib2_10.o` selected at `AT_HWCAP = 0x2319fb`, with `fixslice64` fallback), and `sha2` 0.11.0
  `compress256` / `compress512` (`lib2_6.o`, selecting ARMv8 `SHA256*` / `SHA512*` routines at
  `AT_HWCAP = 0x2319fb` with software fallback) execute from `.text.lib2` and
  are verified against `aesCbcEncrypt` / `aesCbcDecrypt` at the trusted FIPS 197 block cipher
  `CryptoGames.AES256.{aes256Enc, aes256Dec}` (`LibsignalBinary/Specifications/CryptoGames/AEAD/Aes256.lean`)
  and FIPS 180-4 `sha256Compress` / `sha512CompressState`;
  whole-function `aesEncHook0` / `aesDecHook0` and `aesEncHookMallocng` / `aesDecHookMallocng`
  (`LibsignalBinary/Proofs/E2E/AesHooks0.lean`) remain only for proof-side fixed-image statements.
  Not hooks: the `uuid`, `prost`, and `spqr` crates are compiled into the image, so
  `Uuid::try_parse`, prost's `decode_varint_slow` / `DecodeError::from` / `push`, and
  `spqr::recv` / `spqr::decode_state` are code the proofs execute. What you read instead are two
  tier-2 models the statement fixes: `uuidTryParse` (`LibsignalTripleRatchetRepr.lean`, a transcription
  of uuid 1.26.1 `src/parser.rs`), which names the parties' addresses, and `spqrOffB`
  (`LibsignalE2E/State.lean`, the empty-state preamble check of `spqr::recv`, DEV-LS24).
  **`bcmp` executes linked musl code.** `bcmp` (the libc byte compare LLVM emits for byte-slice
  `==`) executes musl's `bcmp` (and the `memcmp` it tail-calls) directly from the pinned ELF bytes.
  **DEV-E1, argued, not proved (proof-side `cliHookTable` only; `Program.pureMem` has zero hooks/overrides).** The legacy hooks of `cliHookTable` (e.g. `writeStdoutHook`, outside the ELF headlines) preserve every
  register they do not output, while a real libc may clobber all caller-saved state (`x0`–`x18`,
  caller-saved SIMD/FP registers, NZCV flags). A caller that relied on
  one of those surviving would still verify. That none does is argued, not machine-checked: correct
  compiler output never relies on a caller-saved register across a call, and the reached call sites
  read only the outputs. For the proof-side fixed-image extern table,
  `CliExternsFixed.lean` states per-row contracts `CliExternsOk`, where only callee-saved registers survive a call (DEV-E1).
- **Symbolic CLI refinement extern hypotheses.**
  The symbolic refinement statement
  ([`Symbolic/Specifications/Refinement/Statement.lean`](../../Symbolic/Specifications/Refinement/Statement.lean), outside the closures of
  `Computational/Theorems/`) assumes only the machine-free crypto laws
  `ExternContractsHoldCli` (`ExternCryptoLawsHold` and
  `X25519TorsionShiftsRejected`), tied to the CLI's primitive hooks
  (`LibsignalBinary/Specifications/SignalSession/CliRun.lean`) and the 9 closed primitive specifications
  (SHA-256, FIPS 197 AES-256, RFC 7748 X25519, FIPS 180-4 SHA-512, Kyber-1024 / FIPS 202 SHA-3, and FIPS 203 ML-KEM-768)
  by `HooksMatchInterpretation`, `realCliHooks` / `RealPrimsMatch`, and `SetupSymbolSemantics` / `withRealSpqr`
  ([`Symbolic/Specifications/Refinement/ElfBinding.lean`](../../Symbolic/Specifications/Refinement/ElfBinding.lean); proof-side `HooksMatchPlaced`, `elfRelGuarded`, and `CliElfProgressGuarded` live in `Symbolic/Proofs/SpecLemmas/ElfBindingProofDefs.lean`), with no assumed contracts on
  in-image code. `Proven.Refinement.real_prims_admissible` proves
  `RealPrimsAdmissible` (`∃ interp, ExternContractsHoldCli interp ∧ RealPrimsMatch interp`), and
  `Proven.Refinement.comp_refines_cli` / `Proven.Security.signal_session_secure` state
  refinement and security over `elfRel` (`CompRefinesCliFor` / `SignalSessionSecureFor`) at `realCliHooks`
  (`0 sorry`, `std3` axioms; §7).

### Off-TCB build provenance, object-level label cross-check, and stock `ld.lld` link check (`alink_check.py`)

Neither `rust-obj2lean` nor `CliLabelsFromObjects` nor assumption `A-LINK` is part of the ELF-direct
headlines' trusted base (`GeneratedLean.*` has `0` files in every headline closure). They remain
built and checked in CI as independent cross-checks that the pinned stock `ld.lld` ELF was built
reproducibly from source and that its `.symtab` labels match the pre-link Rust objects:
- `LibsignalBinary.Proofs.SpecLemmas.SignalSession.ElfDirectBridge.cliElf_symtab_agrees_with_placement` checks in Lean's kernel that all `5` `.symtab`-resolved `SampleNTT` addresses (looked up via `Arm64.Obj.lookupUnique`) coincide with the unique `libsignalSessionLib` placement (`ElfPlaced.cliElf_linkedIn`);
- `LibsignalBinary/Proofs/Placed/CliLabels.lean` (`CliLabelsFromObjects`, over `libsignalSessionExtractedObjs` in `GeneratedLean/LibsignalSessionExtractedObj.lean` and engine `Arm64/Trusted/Object/Labels.lean`) checks in Lean's kernel that `libsignalSessionLib`'s labels come from the pre-link objects; and
- [`scripts/stock-pin/alink_check.py`](../../scripts/stock-pin/alink_check.py) machine-checks rules `(i)`–`(vii)` on the stock `ld.lld` build.

The engine's legacy linker (`untrusted_legacy_linker` / `snapshot-link`) is retired from both the shipped CLI build and the repository's statement and proof closures (`scripts/cli-elf` is a helper module imported by `cli-elf-stock`). `./scripts/cli-elf-stock --stdbin --build` links `.GeneratedLean/cli-elf/libsignal-cli.elf` (`cliElfBytes`, SHA-256 `a56571e5…`, pinned in `cli-elf/stock/inputs_stock_stdbin.lock` with `native_only = []`) directly with stock LLVM `ld.lld` (`22.1.8`, `-static -no-pie --no-relax --gc-sections`, `-T third_party/libsignal/libsignal-session/cli-elf/stock/stock_c2.ld`, rendered from `cli-elf/stock.ld`; rule `(iv)`), producing 4 `PT_LOAD` segments matching `StdBinaryLayout` from:
- the `13` session Rust relocatable objects of `libsignal-session/translation.toml` (`10` compiled `rustc 1.98.1` crate objects + `3` trimmed `alloc`/`std` sysroot rlib members), corresponding to `cliLinkObjs = libsignalSessionExtractedObjs` (`libsignalSessionLib` = `libsignalSessionMultiLib`; see object-identity disclosure below);
- the `libsignal-cli-io` crate's own `rustc 1.98.1` object `lib1_0.o` of `cli/io/translation.toml` (class `S`, extracted separately into `SignalSessionIoPlacedObj`, outside `cliLinkObjs` and outside `libsignalSessionLib`);
- the `15` `lib2_*.o` objects of `cli/rt/translation.toml` (class `S`; `rustc 1.98.1` crate roots for the de-hooked Rust rows and linked panic bodies, carved from sysroot `libcore-276de952897abe1c.rlib`, `liballoc-5ed91a8779ad9241.rlib`, and `libstd-96c9fe7a07d47cf2.rlib` plus `Cargo.lock`-pinned `curve25519_dalek`, `x25519_dalek`, `libcrux_ml_kem`, `sha2`, `libcrux_sha2`, `libcrux_hmac`, `aes`, `signal_crypto`, and `cpufeatures` rlibs by a `trimmedFrom` keep-set trim, SHA-256-pinned in `cli-elf/stock/m4_stock.lock` `[[lib2_objects]]`, which `cli-elf/stock/inputs_stock_stdbin.lock` pins by `m4_lock_sha256`): `lib2_0.o` (`core::slice::memchr::memrchr`, `core::fmt::{write, Formatter::*, Display::fmt}`, and linked `core::panicking::*` / `core::slice::index::*` / `core::option::*` / `core::result::*` / `core::str::*` panic entries), `lib2_1.o` (`core::str::converts::from_utf8`), `lib2_2.o` (`std::time::SystemTime::duration_since` with local callee `Timespec::sub_timespec`), `lib2_3.o` (`subtle::black_box::<u8>`, `MontgomeryPoint::zeroize`, and the `7` `curve25519_dalek` Ed25519/scalar operations plus X25519 curve/field/table helpers), `lib2_4.o` (`<x25519_dalek::SharedSecret as Drop>::drop`, `<x25519_dalek::StaticSecret as Drop>::drop`, `<x25519_dalek::PublicKey as From<&StaticSecret>>::from`, and `StaticSecret::diffie_hellman`), `lib2_5.o` (`libcrux_ml_kem` `mlkem1024::kyber::{encapsulate, decapsulate}` and `mlkem768::incremental::*`), `lib2_6.o` (`sha2::sha256::{compress256, aarch64_sha2::compress, sha2_hwcap::STORAGE}` and `sha2::sha512::{compress512, aarch64_sha3::compress, sha3_hwcap::STORAGE}`), `lib2_7.o` (`libcrux_sha2::hacl::*` SHA-256/SHA-384/SHA-512 helpers), `lib2_8.o` (`libcrux_hmac::hmac`), `lib2_9.o` (`aes::armv8::features::features_aes::{STORAGE, init_get::init_inner}` and `aes::soft::fixslice::{aes256_decrypt, aes256_encrypt, aes256_key_schedule}` and helpers), `lib2_10.o` (`signal_crypto::aes_cbc::{aes_256_cbc_decrypt, aes_256_cbc_encrypt}` plus monomorphized `aes::armv8::*` `AESE`/`AESD`/`AESMC`/`AESIMC` routines), `lib2_11.o` (`alloc::fmt::format::format_inner` plus `alloc::alloc::handle_alloc_error` and `alloc::raw_vec::capacity_overflow`), `lib2_12.o` (`cpufeatures::aarch64::getauxval_hwcap`), `lib2_13.o` (`std::sys::sync::once::futex::Once::call`), and `lib2_14.o` (`<std::time::SystemTime as Add<Duration>>::add`) (each in `.text.lib2` at the `:text_b` tail, at or above `e_entry` `0x475000`, with read-only data in `.rodata.lib2`, placed by `cli-elf/stock/stock_c2.ld`); `rust-obj2lean` does not extract them, so these rows stay `libsignalSessionLib` externs that `Placed.CliElfCodeMatchesPlaced` guarantees are never intercepted (only the 18 panic symbols may be intercepted), and their code is executed and proved from the SHA-pinned `cliElfBytes`, so build provenance adds nothing to the trusted base;
- the StdBin entry harness object (`cli-elf/std-main`, whose weak `main` loses to `cliLinkObjs`'s strong `main`);
- `cli-elf/stock/rdl_shim.S` assembled with `zig 0.16.0` (`rdl_shim.o`, class `N`, forwarding the `5` `__rustc::__rust_*` global-allocator shims to `mallocng` and providing abort-only `rust_begin_unwind` and `__rust_alloc_error_handler` handlers that branch to musl `abort`);
- `rustc 1.98.1`'s `aarch64-unknown-linux-musl/lib/self-contained/{crt1.o, crti.o, crtn.o, libc.a}` (class `R`: musl `_start`/`__libc_start_main`/`exit`/`abort`, the 24-block `mallocng` allocator, `memcpy`, `memset`, `memmove`, `memcmp`, `bcmp`, `strlen`, `getauxval`, and POSIX syscall wrappers); and
- `extern_stubs_clean.o` (class `Z`, assembled with `zig 0.16.0`; no Zig-compiled `libc` routines are linked: `STB_GLOBAL` 4-byte `0x00000000` / `udf #0` stubs for retired hook stub slots and unhooked unreachable externs, and the `3` displaced weak outline atomics `__aarch64_ldadd8_rel`, `__aarch64_ldadd8_relax`, `__aarch64_cas8_acq_rel`).

**Machine-checked A-LINK (`scripts/stock-pin/alink_check.py`, A-LINK v0.3.2).** Untrusted proof modules (`LibsignalBinary/Proofs/Placed/{CliBinaryPqPlaced,CliLabels}.lean` and `ElfDirectBridge.lean`) check in Lean's kernel that `libsignalSessionLib`'s blocks, data, relocations, and exports appear in `cliElfBytes` (`LinkedAt` = `Placeable` + `InElf`), that `cliElf_symtab_agrees_with_placement` matches the `.symtab` resolver against the placement, and that `libsignalSessionLib`'s labels come from `cliLinkObjs` (`CliLabelsFromObjects`); `VerifiedLibraries.mallocngLib` placement and the `55`-symbol `cliDehookedSymsPlaced` audit list live in `LibsignalBinary/Proofs/Placed/CliBinaryPqPlaced.lean`. Outside Lean's kernel, `./scripts/cli-elf-stock --stdbin --ci --verify` checks that external symbols referenced from RX resolve as expected, and `./scripts/stock-pin/alink_check.py --ci --lock third_party/libsignal/libsignal-session/cli-elf/stock/m4_stock.lock --inputs-lock third_party/libsignal/libsignal-session/cli-elf/stock/inputs_stock_stdbin.lock` verifies rules `(i)`–`(vii)` on the staged stock `ld.lld` link inputs (`stock-link.json`), `link.map`, and output ELF:
- **(i) Non-local symbol collision ban.** No non-local definition (strong, weak, or common) in any non-`cliLinkObjs` input or pulled-in archive member shares a name with a non-local definition of `cliLinkObjs`, except `main`.
- **(ii) Entry-harness weak `main`.** The StdBin entry harness `.o` weakens only `main` (`STB_WEAK`), which resolves in `cliElfBytes`'s `.symtab` to `cliLinkObjs`'s unique strong `main` export (`main < e_entry`).
- **(iii) Unhooked `R`/`N`/`S` partition.** Every surviving symbol in `X = R_undef \ R_def` defined by a real input (`R`, `N`, or `S`) belongs to the disjoint lock-pinned sets `real_proved` (`90` symbols: `mallocng`, `memcpy`, `memset`, `rdl_shim` allocator shims and abort-only panic handlers, `read_file`, `read_stdin`, `write_file`, `write_stdout`, musl startup/exit/`abort`/`raise`/`getauxval`, and reader/writer syscalls including `write`, `memmove`, `bcmp`, and `strlen` from `self-contained/libc.a`, the compiled-Rust roots including all `18` crate-referenced Rust panic entry points plus internal `capacity_overflow`, `std::sys::sync::once::futex::Once::call`, and `core::fmt` indirect callbacks plus local `curve25519_dalek`, `libcrux_ml_kem`, `libcrux_sha2::hacl::*`, `sha2::sha256::aarch64_sha2::compress`, `sha2::sha512::aarch64_sha3::compress`, `aes::armv8::*`, and `aes::soft::fixslice::*` helpers in the `15` `lib2_*.o` objects, and the `memcmp` that `bcmp` tail-calls; `0` hooked or overridden rows in `CliBinaryPq.lean`) or `real_hook_reached` (`[]` on the 0-hook stock ELF).
- **(iv) Pinned linker flags and script.** `ld.lld` runs with `--no-relax` and `-static`, the SHA-256-pinned linker script `third_party/libsignal/libsignal-session/cli-elf/stock/stock_c2.ld`, which `scripts/cli-elf-stock` renders from `cli-elf/stock.ld` (placing `memmove`, `memcmp`, `bcmp`, `strlen` in the `.text.b_pre` tail below `e_entry`) and fails on any drift, and no `--wrap`, `--defsym`, `-z muldefs` / `--allow-multiple-definition`, `-z lazy`, `-shared` / `-pie`, thin archives, or LTO / bitcode inputs; weak-undefined symbols outside `X` match the pinned allowlist (`ElfImage.parse` in Lean also requires static `ET_EXEC` without `PT_INTERP` / `PT_DYNAMIC`).
- **(v) Single definer and byte equality across `R` / `N` / `S` / `Z`.** Every retained `ld.lld -Map` `MapInputSection` resolves to its SHA-verified staged input `.o`/`.a(member)` (with `trimmedFrom.keepSet` verified on the `3` trimmed `alloc`/`std` sysroot `.o`s against their untrimmed sysroot rlib members). Every surviving `x ∈ X` (outside `discarded` symbols with zero surviving references after `--gc-sections`) has a unique definer in `R` (`self-contained/` CRT / `libc.a`), `N` (`rdl_shim.o`, with undefineds checked against `n_undef_map`), `S` (`lib1_0.o` and the `lib2_*.o` objects of `cli/rt/translation.toml`), or `Z` (`extern_stubs_clean.o`, `STB_GLOBAL` 4-byte `udf #0`, displacing no archive definition except the `3` weak `compiler_builtins` outline atomics), and each pulled-in `R`/`N`/`S` section in `cliElfBytes` equals its input `.o` bytes outside verified relocation sites (including `R_AARCH64_TLSIE_*` → `TLSLE` under `--no-relax`; unresolved weak-to-0 references fail).
- **(vi)–(vii) Transitive relocation closure, non-weak hook/body bindings, `libc.a` byte locks, data globals, and archive checks.** Following relocations from `real_proved` definers reaches zero `Z` stubs outside the allowed fail-stop set (`failstop_z`, rule `(vi)`). Every `s2_real_body_lock` symbol has non-`STB_WEAK` binding; `memcpy` (`99` words) and `memset` (`65` words) have `0` text relocations and match `rustc 1.98.1` `self-contained/libc.a` byte-for-byte alongside `memmove`, `memcmp`, `bcmp`, and `strlen` (`22` words, `0` relocs); kept external `STT_OBJECT` globals match the allowlist (`MAX_LOG_LEVEL_FILTER`, `ED25519_BASEPOINT_TABLE`, `ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDEN`); no `.rlib` is passed directly to `ld.lld`, `libunwind.a` contributes `0` retained members, and `--ci` fails on any drift against `m4_stock.lock` and `inputs_stock_stdbin.lock`.

**What stays trusted for build provenance and `.symtab` labels:**
- on the headline side, only that `cliElfBytes`'s `.symtab` accurately labels the `5` `SampleNTT` entry points resolved via `Arm64.Obj.lookupUnique` in `MlKemSampleNttStuckAt` (used solely by the `CliReachesSampleNttStuck` divergence excuse), while reaching any unlinked `udf #0` stub (including the `3` displaced outline atomics and unlinked stubs such as `std::sync::lazy_lock::panic_poisoned` / `panic_const_neg_overflow`) halts and is excluded by `ProcessRunsTo` step safety (`Program.pureMem` has `0` overrides and `0` external hooks);
- on the off-TCB build-provenance side (if you also want to check that `cliElfBytes` came from the pinned source): `scripts/stock-pin/alink_check.py`, `scripts/cli-elf-stock` via its checked output (DEV-M7), and `rust-obj2lean`'s `trusted_extractor` for the untrusted `CliLabelsFromObjects` cross-check.

**Trimming.** The extractor's in-memory section trimming (`Trim`) keeps every `.symtab` entry. A symbol in a dropped section is emitted as `.other` (never `.undef`), so trimming cannot hide a definition from `CliExternLabelsUndefined` or `RelocMatches`; both fail closed. For the `3` `[[sysroot_objects]]` trims in the stock link, `alink_check.py` verifies `trimmedFrom.keepSet` against the untrimmed sysroot rlib member `.o`.

The named sets on the stock `ld.lld` ELF, for reference (verified by `alink_check.py` and `CliPqAllocPremiseGuard.lean`; the de-hooked audit list `cliDehookedSymsPlaced`, proof-side panic list `cliPanicSymbolsPlaced`, and empty `cliHookTablePlaced` live in untrusted `LibsignalBinary/Proofs/Placed/CliBinaryPqPlaced.lean`):
- `cliDehookedSymsPlaced` (`55` non-panic external de-hooked symbols whose linked ELF bytes execute, plus `18` crate-referenced Rust panic entry points in proof-side `cliPanicSymbolsPlaced` = `73` linked external symbols audited by `alink_check.py`): the `5` `__rustc::__rust_*` allocator shims (`rdl_shim.o` → `VerifiedLibraries.mallocngLib`), `read_file`, `read_stdin`, `write_file`, and `write_stdout` (`libsignal_cli_io` `lib1_0.o`), `memcpy` and `memset` (`self-contained/libc.a`, `VerifiedLibraries.mallocngLib` blocks `20` and `21`), `memmove`, `bcmp`, and `strlen` (`self-contained/libc.a`, linked below `e_entry`; `bcmp` tail-calls the unhooked `memcmp`), and `memrchr`, `from_utf8`, `core::fmt::write` (with its `7` `core::fmt::Formatter::{write_str, pad}` and `<str / u8 / u32 / u64 / usize as Display>::fmt` externs), `alloc::fmt::format::format_inner`, `SystemTime::duration_since`, `<SystemTime as Add<Duration>>::add`, `subtle::black_box`, the `2` X25519 `Drop::drop` destructors, the `2` X25519 operations (`PublicKey::from`, `StaticSecret::diffie_hellman`), the `7` `curve25519_dalek` Ed25519/scalar operations, `libcrux_ml_kem` Kyber-1024 (`mlkem1024::kyber::{encapsulate, decapsulate}`) and all `7` `mlkem768::incremental` functions (`KeyPairCompressedBytes::{pk1, pk2, from_seed}`, `encapsulate1`, `encapsulate2`, `decapsulate_compressed_key`, `validate_pk_bytes`), `sha2::sha256::compress256` (with ARMv8 `sha2::sha256::aarch64_sha2::compress`), `sha2::sha512::compress512` (with ARMv8 `sha2::sha512::aarch64_sha3::compress`), `libcrux_hmac::hmac` (with its `libcrux_sha2::hacl::*` SHA-256 helpers), `cpufeatures::aarch64::getauxval_hwcap`, `std::sys::sync::once::futex::Once::call` (executing SPQR's CPU-feature probe on `AT_HWCAP = 0x2319fb`), and `signal_crypto::aes_cbc::{aes_256_cbc_encrypt, aes_256_cbc_decrypt}` (with `aes` 0.9.1 `autodetect::Aes256` ARMv8 hardware AES + `fixslice64`; compiled Rust in the `15` `lib2_*.o` objects that `stock/stock_c2.ld` places in `.text.lib2` at the `:text_b` tail, at or above `e_entry`); `<String as Clone>::clone` executes as an intra-library `libsignalSessionLib` block;
- hooked C names (`0` rows): `memmove`, `bcmp`, and `strlen` are linked from `rustc 1.98.1` `self-contained/libc.a` (`native_only = []`, class `R`), and `memcmp`, `abort`, `raise`, and `getauxval` in `libc.a` are unhooked in `real_proved`;
- hooked `libsignal_cli_io` exports (`0` rows): `read_file`, `read_stdin`, `write_file`, and `write_stdout` execute from `lib1_0.o` (class `S`);
- hooked cryptographic, formatting, and panic symbols (`0` rows): all `18` crate-referenced Rust panic symbols (`cliPanicSymbolsPlaced` in untrusted `CliBinaryPqPlaced.lean`, plus internal `alloc::raw_vec::capacity_overflow` in `.text.lib2` `lib2_0.o` / `lib2_11.o`) execute their linked ELF bytes through `rdl_shim.S` (`b abort`) and musl `abort` to `.Signaled 6` under `Program.pureMem` (DEV-E7 retired).

**Label resolution (`Obj.LabelsFromObjects`).** `Obj.LabelsFromObjects` models `lld`'s static resolution (now an untrusted cross-check in `LibsignalBinary/Proofs/Placed/CliLabels.lean`). A non-local name resolves (`Obj.Resolves`) to an `STB_GLOBAL` or `STB_WEAK` definition in an allocated section that is not in a COMDAT group discarded by an earlier group of the same signature (`Obj.Discarded`), and every other non-local definition of the name must be a weak definition that loses to it. Two `STB_GLOBAL` definitions, an `SHN_ABS` / `SHN_COMMON` / `STB_GNU_UNIQUE` competitor, or a discarded winner fail closed. Relocations against non-local symbols target the `Resolves` winner even when the symbol is defined in the same object (only `STB_LOCAL` symbols target their own definition), and code and data slices may not come from discarded sections.

On the pinned objects (`a56571e5…`), `cliLinkObjs` has no `STB_WEAK` or other non-`GLOBAL`/`LOCAL` symbol, no name with two non-local definitions, no non-local definition in `SHN_ABS` / `SHN_COMMON`, no named local undefined symbol, and no COMDAT group with an extracted member section: 13 extracted objects, 8,199 symbols (1,409 `GLOBAL`, 6,790 `LOCAL`), 687 non-local definitions under 687 names, and 3 COMDAT groups, all `DW.ref.rust_eh_personality` with no extracted members (`GeneratedLean/LibsignalSessionExtractedObj.lean`).

### What `SessionCliGuards.lean` ties down, and what it does not

Kernel-checked (`Computational/Tests/Guards/SessionCliGuards.lean`): the parties' identity keys `partyIdentityKey .A`, `partyIdentityKey .B` differ (`idOfE_ne_cli`). (Untrusted `ElfDirectBridge.cliElf_symtab_agrees_with_placement` and `CliLabelsFromObjects` separately cross-check the `5` ELF-direct `SampleNTT` symbols against the extracted objects.)

Not tied down: that each resolved `.symtab` entry really came from the upstream source build (off-TCB `scripts/stock-pin/alink_check.py` and `scripts/cli-elf-stock`, DEV-M7).

## 6. The hypotheses, and why each is reasonable

- **`CliSpecPqxdh run X W`**: the model-run theorem `libsignalCliPqSecure_holds`
  (`StatementPqSecure.lean`) holds for every implementation `run : CliRun` that meets the CLI's
  functional spec on the game's directories (DEV-CLI1, DEV-CLI2). For the pinned ELF, Lemma 4
  `libsignal_cli_pq_binary_correct` (`Computational/Theorems/Main.lean`) proves `CliSpecPqxdh` and
  `CliSpecPqxdhNoMatch` (with unconditional `.OutOfMemory` freedom on the 1 GiB machine since PR `#1452`, excusing only `SampleNTT` seed divergence `CliReachesSampleNttStuck`, DEV-CLI22) for `cliRun elf` at `realPEParams` (`realCrypto`, `realPqxdhPrims`) across all extras `X`.
- **Unconditional `.OutOfMemory` freedom on PQXDH inputs, and the `SampleNTT` seed-divergence excuse (`DEV-CLI22`)**: neither Lemma 4 (`CliPqxdhElfCorrect`) nor the Main Theorem (`CliBinaryKeygenSecure`) excuses `.OutOfMemory` or carries an allocation-failure premise/term, and `CliBinaryKeygenSecure` passes `exc? := some (CliReachesSampleNttStuckKeygen elf)` so both clauses of the security bound gain an unbounded `+ 2 · CliPqxdhWithKeygenFlagProb … (CliKeygenExcusedAbort (CliReachesSampleNttStuckKeygen elf) …)` term for the event that a CLI call reaches one of the 6 `libcrux_ml_kem` `SampleNTT` entry points (the 5 `init`/`send`/`recv` targets plus Kyber-1024 `generate_key_pair` in `keygen`) with a never-terminating SHAKE-128 matrix seed (probability `0` under an idealized random XOF, but not bounded in the theorem since the adversary influences the seeds; DEV-CLI22). The 1 GiB physical-memory budget (`ProcessInit.physMemAvail := 2 ^ 30`, the engine default kept by `cliProcessInputs`) is part of the trusted machine model. Both Lemma 4 (`CliPqxdhElfCorrect`) and the symbolic progress clause `CliElfProgress` excuse only `SampleNTT` seed divergence (`CliReachesSampleNttStuck` / `CliReachesSampleNttStuckKeygen`, DEV-CLI22).
- **`ℓ < 10^6`**: fixed message length.
- **The modelling hypotheses** (`_hDh`, `_hX`, `_hdec`, `_hdum`, `_hz`, `_hδ`): they tie
  the primitives to an abstract Diffie–Hellman group with encodings (injectivity of `encT` follows
  from `_hdec`; AES-256 round-trip `D k (E k x) = x` is proved unconditionally at `realCrypto`). They are not proved
  about real Curve25519; they restrict which primitive semantics the bound speaks about.
- **`_hq32`**: in PQXDH mode `2 * (qs k + 1) + 25002 < 2 ^ 32` (`qs k ≤ 2^31 - 12503`, matching Lemma 2; every reachable `SessionRecord` encodes to at most `1,209,331 < 2^31` B independently of `qs k`, `encodeRecordX_length_le_1209331_cli`).
- **`_hq`**: at most `q` queries, as in ACD19 Def. 8.

The prime-order witness in `Computational/Tests/NonVacuity/PrimeOrderX25519Satisfiable.lean`
(alongside `Computational/Tests/NonVacuity/PqHeadlineSatisfiable.lean`) instantiates `Pt25519` over
the x-only subgroup of certified prime order `l25519 = 2^252 + 27742317777372353535851937790883648493`
(`Fintype.card Pt25519 = (l25519 + 1) / 2 > 2^251`) with RFC 7748 clamped scalars and proves joint
satisfiability of all hypotheses of `SessionSecure` (`session_hypotheses_satisfiable_prime_order`)
and `LibsignalCliPqSecure` (`cli_pq_headline_hypotheses_satisfiable_prime_order`) with the tight
point-fiber bound `δ = 2^-250` and `δ_kem = 0` (supplementing the two-point `Bool` witness at
`δ = 1` in `Computational/Proofs/SessionHeadlineProto.lean`; in the placed real-primitive witness
`Computational/Tests/NonVacuity/ModelPrimsWitnessReal.lean` at `realPEParams`
(`realPqxdhPrims.{encaps, decaps}` = `CryptoGames.MLKEM.{kyber1024EncapsVec, kyber1024DecapsVec}`),
`KemDeltaCorrect` is witnessed trivially at `δ_kem = 1` for dummy `XReal.kemKeyGen` (`cliPqxdhElfSecure_real_9eq_instantiable` on `CliPqxdhElfSecureAnyKem`) and instantiated directly on `CliPqxdhElfSecure` at `δ_kem = ε + 1 / 2 ^ 112` for concrete `kyber1024KemKeyGen` (`cliPqxdhElfSecure_kyber1024_instantiable`, matching the universal bound of the legacy DSL Main lemma `libsignal_cli_pq_secure_elf_binary_proof` (untrusted; the word-RAM Main statement is OPEN) via `kyber1024_kem_delta_correct` in `Computational/Theorems/Lemmas.lean`, statement `Kyber1024KemDeltaCorrect` in `Computational/Specifications/LibsignalCli/Kyber1024Delta.lean`, under `KyberNoiseGap ε`, DEV-E8 / DEV-PQ21). `pqOom_hypotheses_satisfiable`
(`Computational/Tests/NonVacuity/PqOomSatisfiable.lean`; at prime order
`pqOom_hypotheses_satisfiable_prime_order`) witnesses the hypotheses of the `some exc` body of
`CliPqxdhSecurityFor` (unaffected by widening `CliPqxdhExcusedAbort` to `run i = none ∨ run i = some .aborted`, which only enlarges the flag event on the bound's right-hand side; DEV-CLI22). The ELF-direct PQXDH-mode headlines take no heap or ghost-to-real transfer premise.

For the PQXDH and session statements (`SignalPqxdh.Security.PqxdhCorrectAndSecureδ`,
`SignalPqxdh.Security.Headline`, `SessionSecure`), the
hypotheses are `BoundedAdv … b` (`b : QueryBudget`)
for the multi-user security games, `WellFormedPrimitivesδ P` (`LibsignalBinary/Specifications/SignalPqxdh/Model.lean`),
`CryptoWellFormedPrimitivesδ P` and `KemDeltaCorrect P δ_kem`
(`Computational/Specifications/Assumptions/KemCorrect.lean`, `HeadlineDelta.lean`,
DEV-PQ21; `WellFormedPrimitives P` / `CryptoWellFormedPrimitives P` for the `δ = 0`
corollary `Headline`), and — for `SessionSecure`
(`StatementSession.lean` / `StatementComposed.lean`) — `Encaps1Total K` and the consolidated `u32`
counter/window budget `2 * (q + 1) + 25002 < 2 ^ 32` (`DEV-SPQR7`, with ML-KEM-768
failures charged at top level as `2 * sessionKemFailProb` in `SessionSecure` and `2 * CliKemFailProb` on both clauses of `CliPqxdhSecurityFor` via `MlKem.KemFailBad`; `DEV-KFF1`). The model-run statement `LibsignalCliPqSecure` (`StatementPqSecure.lean`) specializes the abstract-group `CliPqxdhSecurityForAbstract` over arbitrary `(Pt, W, X)`. By contrast, `CliPqxdhElfSecureAnyKem` (`StatementPqElfAnyKem.lean`) specializes `CliPqxdhSecurityForAnyKem` at `realPEParams`, the concrete Curve25519 prime-order x-only subgroup (`X25519Pt`, `x25519Dh`, `x25519EncPt`, `x25519EncT`, `x25519DecT`, `x25519Delta = 1 / 2 ^ 250` in `LibsignalBinary/Specifications/CryptoGames/DH/X25519Group.lean`), and `realUnreachedPrims kemKeyGen`, discharging ML-KEM-768 `encaps1` totality, AES-256 round-trip, all seven session DH/group laws (`Dh.Commutes`, `X25519RealizesDh`, `decT ∘ encT = some`, `encT ≠ dummyKey`, `dh x 0 = 0`, `DhKerUniform`, and the `2^-250` base-point fiber bound), and all 55 non-`kemKeyGen` fields of `CryptoWellFormedPrimitivesδ` as proved lemmas (`ConcreteX25519Group.lean`, `ConcreteX25519Pow8.lean`, `ConcreteX25519Prims.lean`; DEV-E8, DEV-LS29), and the legacy DSL Main statement `CliPqxdhElfSecure` (untrusted `StatementPqElf.lean`; its word-RAM counterpart `CliPqxdhElfSecureRAM` is OPEN) further fixes `kemKeyGen := kyber1024KemKeyGen` and instantiates `δ_kem := ε + 1 / 2 ^ 112` under `KyberNoiseGap ε` via `kyber1024_kem_delta_correct` (DEV-PQ21; discharging `kemKeyGen_valid` unconditionally). The remaining premises in `CliPqxdhSecurityFor` are `_hKemColl` (`≤ 1 / 2 ^ 255` on `kyber1024KemKeyGen`), `KyberNoiseGap ε`, `ℓ < 10 ^ 6`, the query bounds `CliGameAdversaryPerInstanceBounded`, and
`_hq32 : 2 * (qs k + 1) + 25002 < 2 ^ 32` (`qs k ≤ 2^31 - 12503`), matching Lemma 2 (`encodeRecordX_length_le_1209331_cli` bounds every reachable session record by `1,209,331 < 2^31` B independently of `qs k`). `CryptoWellFormedPrimitivesδ` / `CryptoWellFormedPrimitives` include
the law `pow8_base_len` (`P.pow8 p = P.pow8 (P.x25519Base e) → p.length = 32`), which the `PrfHmac`
reduction of the `Auth` bound (Lemma 1's one-key `Auth` conjunct and the standalone two-key proof) uses (DEV-PQ31) and which real X25519 satisfies. In
`LibsignalBinary/Proofs/SpecLemmas/LibsignalE2E/PqxdhModelLink.lean`, the `_eq_ref` laws of
`modelPrims X W` hold by `rfl`, and
`Computational/Tests/SignalPqxdh/SignalPqxdh.lean` provides concrete witnesses `testPrimitives` satisfying
`WellFormedPrimitives` (`LibsignalBinary/Proofs/SpecLemmas/SignalPqxdh/ModelProofDefs.lean`) and `cwfPrimitives` satisfying `CryptoWellFormedPrimitives`
(`cwfPrimitives_cryptoWellFormed`, including `pow8_base_len`) with zero `sorryAx`.

## 7. Other headlines

**The promoted headlines of `Computational/Theorems/` and `libsignalCliPqSecure_holds`.**
`Computational/Theorems/` promotes all computational headlines unconditionally (`0` OPEN headlines,
`openHeadlineDefs = #[]`, `0 sorry`, `std3`-only axioms):
- `Lemmas.lean` (default library):
  - `L1`: `SignalPqxdh.Security.headlineδ` (`PqxdhCorrectAndSecure`, [`Computational/Specifications/Pqxdh/Security/HeadlineClean.lean`](../Specifications/Pqxdh/Security/HeadlineClean.lean), proof `CleanHeadlineProofs.lean`).
  - `L2`: `CryptoVerification.E2E.session_secure` (`SessionSecure`, [`Computational/Specifications/Session/HeadlineClean.lean`](../Specifications/Session/HeadlineClean.lean), proof `CleanHeadlineProofs.lean`).
  - `L3`: `CryptoVerification.E2E.model_secure_abstract` (`ModelSecure`, [`Computational/Specifications/Composition/HeadlineClean.lean`](../Specifications/Composition/HeadlineClean.lean), proof `CleanHeadlineProofs.lean`).
  - `KyberDelta` (`3,294` closure constants): `CryptoVerification.E2E.kyber1024_kem_delta_correct` (`Kyber1024KemDeltaCorrect`).
- `Main.lean` (`CliElfLib`):
  - `Main` (`9,189` closure constants, L4-decoupled): `CryptoVerification.LibsignalCli.libsignal_cli_pq_secure_elf_binary` (`CliBinaryKeygenSecure cliElfBytes`, [`Computational/Specifications/LibsignalCli/HeadlineKeygenClean.lean`](../Specifications/LibsignalCli/HeadlineKeygenClean.lean), proof `ElfHeadlinePq.lean` + `Hop1FlatBound.lean`).
  - `MainAnyKem` (intermediate KEM-generic theorem, `9,802` closure constants): `CryptoVerification.LibsignalCli.libsignal_cli_pq_secure_elf_binary_any_kem` (`CliBinaryCorrectAndSecureAnyKem cliElfBytes`, [`Computational/Specifications/LibsignalCli/HeadlineClean.lean`](../Specifications/LibsignalCli/HeadlineClean.lean)).
  - `ConcreteC1`, `AttackC1`, `ConcreteC2`, `AttackC2` (`9,223`–`9,240` closure constants, `keygen`-backed & L4-decoupled): concrete `(t, ε) → (t', ε')` and contrapositive refutation main corollaries (`CliBinaryConcreteSecureClause{1,2}`, `CliBinaryAttackBreaksClause{1,2}`, [`Computational/Specifications/LibsignalCli/ConcreteProfiles.lean`](../Specifications/LibsignalCli/ConcreteProfiles.lean)).
  - `L4` (`5,657` closure constants on `v0.75.0`): `CryptoVerification.SignalSession.libsignal_cli_pq_binary_correct` (`CliPqxdhBinaryCorrect cliElfBytes`).

All 11 theorems are checked by `comparator/computational.json` (and the 10 headline theorems `L1`, `L2`, `L3`, `KyberDelta`, `Main`, `ConcreteC1`, `AttackC1`, `ConcreteC2`, `AttackC2`, `L4` plus the 3 `CliElfLib` symbolic headlines form the 13 entries of `scripts/trust_banner_headlines.txt`). Post-switchover aggregate counts are regenerated by CI / `scripts/trusted-closure.sh`.

The quarantined monolithic `HeadlineAbstract.lean`, intermediate Form-1 `HeadlineRAM.lean`, and earlier `ReductionDsl`-program forms
(`Computational/Proofs/IntermediateSpecs/`, `Computational/Proofs/LegacySpec/`) are no longer headlines; their proofs remain as untrusted
lemmas in `Computational/Proofs/`. The table below also lists the model-run theorem
`libsignalCliPqSecure_holds` (`Computational/Proofs/LibsignalCli/HeadlinePqCliClosed.lean`,
measured via `--headline`, §1).

| Theorem | What it says | Constants (reached) | Axioms |
|---|---|---:|---|
| `SignalPqxdh.Security.headlineδ` (`L1`; `Computational/Theorems/Lemmas.lean`; proof `CleanHeadlineProofs.headlineδ_proof`; statement `PqxdhCorrectAndSecure`, `Pqxdh/Security/HeadlineClean.lean`) | Clean modular, reduction-free abstract word-RAM PQXDH correctness, one-key `HkdfRO` `KeyInd` security, and one-key first-message `Auth` security under a `δ_kem`-correct KEM (DEV-C5, DEV-PQ13, DEV-PQ21) | 4,060* | std3 |
| `CryptoVerification.E2E.session_secure` (`L2`; `Computational/Theorems/Lemmas.lean`; proof `CleanHeadlineProofs.session_secure_proof`; statement `SessionSecure`, `Session/HeadlineClean.lean`) | Clean modular, reduction-free abstract word-RAM single-session Double Ratchet + SPQR V1 `SM.gameR` bias bound (`sessionAbstractBound` over 8 primitive `InSec*` terms + `2 * sessionKemFailProb`) | 6,163* | std3 |
| `CryptoVerification.E2E.model_secure_abstract` (`L3`; `Computational/Theorems/Lemmas.lean`; proof `CleanHeadlineProofs.model_secure_abstract_proof`; statement `ModelSecure`, `Composition/HeadlineClean.lean`) | Clean modular, reduction-free 2-clause abstract word-RAM multi-session model composition (Clause 1 standard model via `InSecKeyInd1KeyRealMPrim`, Clause 2 under shared-RO `KeyIndRoSoundMPrimAt ... ε_ro` for `n ≤ ramWireMax`) | 7,230* | std3 |
| `CryptoVerification.LibsignalCli.libsignal_cli_pq_secure_elf_binary` (`Main`; `Computational/Theorems/Main.lean`, `CliElfLib`; proof `ElfHeadlinePq.Abstract.libsignal_cli_pq_secure_elf_binary_proof` + `Hop1FlatBound.cliKeygenAbstractLinks_closed`; statement `CliBinaryKeygenSecure cliElfBytes`, `LibsignalCli/HeadlineKeygenClean.lean`; plus 4 concrete `(t, ε) → (t', ε')` / contrapositive refutation corollaries in `ConcreteProfiles.lean`) | Clean direct-style, L4-decoupled, `keygen`-backed ELF-direct abstract word-RAM 2-clause security of the SHA-256-pinned `signal-session` ARM64 ELF (`cliElfBytes`, `Program.pureMem`, `0` overrides/hooks/patches, `1 GiB` physical memory) starting from empty directories via `libsignal-cli keygen` at `realPEParamsWithKeygen`, `realMathOracles`, `X25519Pt`, and concrete round-3 Kyber-1024 (`δ_kem = ε + 1 / 2 ^ 112` under `KyberNoiseGap ε`), with no `.OutOfMemory` premise and 6-target `CliReachesSampleNttStuckKeygen` excused-abort term (pre-`keygen` KEM-generic counterpart `libsignal_cli_pq_secure_elf_binary_any_kem`: 9,802 constants) | 9,189 | std3 |
| `CryptoVerification.SignalSession.libsignal_cli_pq_binary_correct` (`L4`; `Computational/Theorems/Main.lean`, module of `CliElfLib`; proof `libsignal_cli_pq_binary_correct_proof` in `Computational/Proofs/LibsignalCli/ElfHeadlinePq.lean`; statement `CliPqxdhBinaryCorrect cliElfBytes`, `LibsignalBinary/Specifications/SignalSession/CliBinaryPq.lean`) | the `libsignal-cli` ELF built from source with stock `rust-lld` and pinned by SHA-256 (`CliElf.lean`) parses, and its hook-free, unpatched `Program.pureMem` process (`cliRun elf`, starting from plain `elf.loadState (cliProcessInputs i)` with `0` external hooks, `0` overrides, and `1 GiB` physical memory) meets the PQXDH-mode specs `CliSpecPqxdh` and `CliSpecPqxdhNoMatch` (DEV-CLI11) at the closed primitives `realPEParams` (`realCrypto`, `realPqxdhPrims`) for every model extras `X`, up to `SampleNTT` seed divergence (`CliReachesSampleNttStuck elf`, DEV-CLI22; no `.OutOfMemory` excuse) | 5,565 | std3 |
| `CryptoVerification.E2E.kyber1024_kem_delta_correct` (`KyberDelta`; `Computational/Theorems/Lemmas.lean`, proof `kyber1024_kem_delta_correct_proof` in `Computational/Proofs/Kyber1024Delta/HeadlineProof.lean`, statement `Kyber1024KemDeltaCorrect` in `Computational/Specifications/LibsignalCli/Kyber1024Delta.lean`) | Concrete Round-3 CRYSTALS-Kyber-1024 (`kyber1024KemKeyGen` + `realPEParams`): `(1568B, 3168B)` key-generation wire-length validity and `KemDeltaCorrect (modelPrims (realUnreachedPrims kyber1024KemKeyGen) realPEParams) (ε + 1 / 2 ^ 112)` under the single CBD-noise idealization hypothesis `KyberNoiseGap ε` (`Kyber1024Correct.lean`, DEV-PQ21), over concrete `SampleNTT` (`SHAKE-128`) matrix `Â`, `SHA3-256` message hash, exact `Compress_{11,5,1}` / `Decompress_{11,5,1}` rounding, and Fujisaki–Okamoto re-encryption | 3,294 | std3 |
| Model-run theorem: `CryptoVerification.E2E.libsignalCliPqSecure_holds` (`Computational/Proofs/LibsignalCli/HeadlinePqCliClosed.lean`, default library; statement `LibsignalCliPqSecure` in `Computational/Proofs/LibsignalCli/StatementPqSecure.lean`) | the `libsignal-cli` CLI on PQXDH directories with SPQR, for any implementation `run` that meets `CliSpecPqxdh run X W`: `CliPqxdhAdvantage` is at most the Double Ratchet + SPQR V1 prefix sum + `2 · KeyInd1KeyRealAdvantage` + `kemDecapsFailureTerm` + `2 · CliKemFailProb`, and under `KeyIndRoGap` the same with `2 · (pqxdhKeyIndAdvantageBoundActiveδ S b_ki.q_on … + ε_ro)` in place of the `KeyInd1KeyRealAdvantage` term (DEV-CLI16); the game refuses some adversary inputs (DEV-CLI13, DEV-CLI14) | 8,431 | std3 |

**The symbolic headlines (`./scripts/trusted-closure.sh --symbolic`).** The symbolic model and
binary refinement proofs in `Symbolic/Theorems/` and `Symbolic/Tests/ExternWitness.lean` define 15
`symbolicHeadlines` measured by `--symbolic` (`scripts/TrustedClosure.lean`; plus the
`realAes256ContractsSatisfiable_cli` non-vacuity witness; see
[`docs/PAPER_MAP.md`](../../docs/PAPER_MAP.md) §5.1):

| Theorem | Module | Constants (reached) | Repository lines (code) | Axioms |
|---|---|---:|---:|---|
| `Proven.ForwardSecrecy.forward_secrecy`, `Proven.PostCompromiseSecurity.post_compromise_security` | `Symbolic.Theorems.ModelSecurity` | 3,111 / 3,112 | 1,703 (1,490) / 1,710 (1,496) | std3 |
| `Proven.Handshake.alice_initiator_secrecy`, `bob_responder_secrecy`, `authentication`, `peer_authentication`, `handshake_forward_secrecy`, `kci_resistance`, `session_independence`, `hndl_resistance` (8 handshake properties) | `Symbolic.Theorems.ModelSecurity` | 3,095–3,100 | 1,628–1,652 (1,433–1,452) | std3 |
| `Proven.RefinementPreservation.comp_refinement_preservation_cli` | `Symbolic.Theorems.RefinementPreservation` | 7,045 | 9,852 (8,417) | std3 |
| `Proven.ExternWitness.comp_externsSatisfiable_cli` | `Symbolic.Tests.ExternWitness` | 670 | 391 (245) | std3 |
| `Proven.Refinement.real_prims_admissible` (`SymAdmReal`, `CliElfLib`) | `Symbolic.Theorems.Refinement` | — | — | std3 |
| `Proven.Refinement.comp_refines_cli` (`SymRefines`, `CliElfLib`) | `Symbolic.Theorems.Refinement` | — | — | std3 |
| `Proven.Security.signal_session_secure` (`SymSecure`, Theorem 1, `CliElfLib`) | `Symbolic.Theorems.Security` | — | — | std3 |

`Proven.Refinement.real_prims_admissible` (`RealPrimsAdmissible`) proves that some interpretation
satisfying `ExternContractsHoldCli` agrees with `realCliHooks` (`RealPrimsMatch`);
`Proven.Refinement.comp_refines_cli` (`CompRefinesCliBinary cliElfBytes`) and
`Proven.Security.signal_session_secure` (`SignalSessionSecure cliElfBytes`) fix the primitives to
`realCliHooks`, real SPQR V1, and `vk := pubBytes interp` (`RealPrimsMatch`,
`SetupSymbolSemantics`, `withRealSpqr`) over guarded execution traces under `elfRel` (without the
`RealHooksAgreeOnInput` filter).

**Standalone ACD19 and session-model theorems outside `Computational/Theorems/`.** Each standalone
ACD19 theorem has its own, smaller trusted closure (measured via `./scripts/trusted-closure.sh
--headline …`). None of the `CryptoGames.*` rows uses the CLI or any definition of T; the SPQR-off
session-model theorem `libsignal_session_sm_r1_proto` uses 139 lines (74 code lines) across 6 files
of T plus 8,652 Tier-2 lines (including `effectiveHkdfSalt32`).

| Theorem | ACD19 | Constants (reached) | Repository lines with docs (code) | Axioms |
|---|---|---:|---:|---|
| `CryptoVerification.LibsignalSession.libsignal_session_sm_r1_proto` (`Computational/Proofs/SessionHeadlineProto.lean`) | SPQR-off session model | 6,417 | 8,791 (7,030) | std3 |
| `CryptoGames.SM.Construction.theorem6_h1_blank_concrete` / `theorem6_h1_blank_stage2` (`Computational/Proofs/CryptoGames/SM/Theorem6Libsignal.lean`) | Thm 6 at H1 | 3,081 / 3,217 | 1,827 (1,440) / 2,829 (2,363) | std3 |
| `CryptoGames.SM.Construction.theorem8` / `theorem8_stage2_bucket_prng` (`Computational/Proofs/CryptoGames/SM/Theorem8.lean`) | Thm 8 | 2,995 / 3,005 | 1,612 (1,248) / 1,931 (1,560) | std3 |
| `CryptoGames.SM.Construction.theorem12` / `theorem12_stage2` (`Computational/Proofs/CryptoGames/SM/Theorem12.lean`) | Thm 12 | 2,985 / 3,021 | 1,628 (1,266) / 1,754 (1,364) | std3 |
| `CryptoGames.SM.theorem1_h1_blank` (`Theorem6Libsignal.lean`) / `CryptoGames.SM.Thm1.lemma17` (`Computational/Proofs/CryptoGames/SM/Theorem1.lean`) | Thm 1 / Lem 17 | 2,766 / 2,732 | 526 (404) / 423 (308) | std3 |
| `CryptoGames.CKA.dhScheme_correct` (`Computational/Proofs/CryptoGames/CKA/DHProof.lean`) | §4.1.2 DH CKA correctness | 55 | 65 (29) | std3 |
| `CryptoGames.FSAEAD.Thm5.theorem5With_on_multi` (`Computational/Proofs/CryptoGames/FSAEAD/Theorem5On.lean`) | Thm 5 | 2,856 | 809 (608) | std3 |

**Checked theorems outside the headline closures.** Lean checks these, and no headline uses them:
`pqxdhFirstMessageRoundtrip` and `pqCliFirstMessageRoundtrip`
(`Computational/Tests/NonVacuity/FirstMessageRoundtrip.lean`); `pqCliSteadyRefinesSM_proof`
(`Computational/Proofs/LibsignalCli/PqSteadyRefine.lean`); the standalone two-key `KeyInd` and
`Auth`/`FirstMsg` proofs (`Pqxdh2KeyKeyIndSecureδ`, `PqxdhAuthSecureδ`, `Pqxdh2KeySecureδ`,
`Pqxdh2KeyCorrectAndSecureδ` in `Computational/Proofs/SignalPqxdh/TwoKeyAndAuthStatements.lean`);
the standalone SHA-512 random-oracle XEdDSA reductions (`XeddsaSignRoundtrip`,
`GapDhWithSignRoBound1A`, `GapDhWithSignRoBound1B`, `GapSigEufCmaRoBoundQuad`,
`GapSigEufCmaRoBound` in `Computational/Proofs/SignalPqxdh/XeddsaRom/`, DEV-PQ13);
and the standalone session-refinement proof `libsignal_refines_C_proof`
(`Computational/Proofs/CryptoGames/Ratchet/SessionProofs/RefinementC.lean`, built through `Computational/Tests.lean`).

All of the ACD19, model-level PQXDH (`PqxdhCorrectAndSecureδ` / `Headline`), default-library
(`Computational/Theorems/Lemmas.lean`), and `CliElfLib` (`Computational/Theorems/Main.lean` and
`Symbolic/Theorems/{Refinement,Security}.lean`) theorems use only `std3`. To trust one of
them as a formalization of its item, read its statement and the definitions it uses
(`trusted_closure.csv`, column `headlines`).

**SPQR V1 model & placed integration.** The concrete Lean model of `spqr` 1.6.0 (`spqrV1` / `spqrV1Recv`,
`LibsignalBinary/Specifications/LibsignalSpqrV1/`: one file per `spqr` module, assembled in `Model.lean` /
`Assemble.lean`; libcrux ML-KEM-768 as uninterpreted functions in `MlKem.lean`; extern-stub contracts
`SpqrHooks` and CPU-probe cell symbols in `Hooks.lean`) is part of Tier 2 of `L2`, `L3`, and the
PQXDH-mode CLI theorems.
The SPQR specs' normal-return posts (`spqrSendSpec`, `spqrRecvSpec`, `spqrRecvSpecExactKey` in
`LibsignalBinary/Specifications/LibsignalTripleRatchet.lean`, bridged from `optKeyBytesAt` /
`recvResultExactKeyAt` in `LibsignalBinary/Specifications/LibsignalSpqrV1/Statements.lean`) say that the
model does not panic on the call's inputs (`¬ S.sendPanics` / `¬ S.recvPanics`), so the callers'
models, which abort when SPQR panics (`TripleRatchet.decrypt`, `OutgoingTripleRatchet.encrypt`),
take their normal branch whenever `spqr::send` / `spqr::recv` returns.
The legacy SPQR-off hypothesis `Corr.SpqrOffCorrect`
(`Computational/Proofs/CryptoGames/Ratchet/LibsignalWireRoundTrip.lean`, DEV-LS24) holds only for SPQR switched off
(`spqrOffB`) or an idealized salt channel and is retained solely for the standalone SPQR-off session
corollary `libsignal_session_sm_r1_proto`; the main headlines (`L2`, `L3`, `Main`) prove SPQR V1
directly without it.
`LibsignalBinary/SpecAudit/SpqrV1.lean` (`#spec_nonvacuous!` / `#spec_lint!`) and
the differential vectors from real `spqr` (`LibsignalBinary/Proofs/SpqrV1/Vectors/*Check.lean`) are
checked by Lean as roots of the default library `LibsignalSpqrV1Spec`.
`LibsignalBinary/Specifications/LibsignalSpqrV1/Entries.lean` states the public-API V1
store contract (`RecordPqStateLengthBelow2Pow32`, `loadSessionSpecPqStateLengthBound`), while the
placed CLI/E2E proofs discharge SPQR V1 send/recv/init across `LibsignalBinary/Proofs/SpqrV1Placed/`
and `LibsignalBinary/Proofs/SignalSession/Cli/`.

**PQXDH under a δ-correct KEM (legacy DSL form, untrusted).** `SignalPqxdh.Security.PqxdhCorrectAndSecureδ`
(`Computational/Proofs/LegacySpec/Pqxdh/Security/HeadlineDelta.lean`, proved in
`Computational/Proofs/SignalPqxdh/Delta/Statements.lean`) states functional correctness under
`WellFormedPrimitivesδ P` (`LibsignalBinary/Specifications/SignalPqxdh/Model.lean`), one-key
random-oracle `KeyInd` security (`PqxdhKeyIndSecureδ`, adding `kemDecapsFailureTerm S δ` to
`pqxdhKeyIndBoundActive S b.q_on` — bounded above by `pqxdhKeyIndBound S` via `pqxdhKeyIndBoundActive_le`, with equality once `b.q_on ≥ S.N_dh` — under `KemDeltaCorrect P δ`, `GapSigEufCma`, `KemShCr`, and `GapDhWithSign`;
DEV-PQ13, DEV-PQ21), and one-key first-message `Auth` security (`PqxdhAuth1KeySecureδ` in
`Computational/Proofs/LegacySpec/Pqxdh/Security/Auth/Headline.lean`, game `Auth1KeyAdvantage` in
`Computational/Specifications/Pqxdh/Security/Auth/Game.lean`, adding `kemDecapsFailureTerm S δ` to `pqxdhAuthBound`
under `GapSigEufCma`, `KemShCr`, `GapDhWithSign`, `PrfChainKey`, `PrfMsgKeys`, `AeadIndCpa`, and `PrfHmac`; DEV-C5). It includes `Computational/Specifications/Assumptions/KemCorrect.lean`
(`kemHonestExchangeFails`, `KemDeltaCorrect`, `CryptoWellFormedDh`, `CryptoWellFormedKemδ`,
`CryptoWellFormedPrimitivesδ`) and `Computational/Specifications/Assumptions/KeyInd1KeyRo.lean`
(`pqxdhKeyIndImpl1KeyRo`, `KeyInd1KeyRoAdvantage`) in the PQXDH headline's trusted closure. Standalone statements and proofs
of two-key `KeyInd` and `Auth`/`FirstMsg` (`Pqxdh2KeyKeyIndSecureδ`, `PqxdhAuthSecureδ`,
`Pqxdh2KeySecureδ`, `Pqxdh2KeyCorrectAndSecureδ` in
`Computational/Proofs/SignalPqxdh/TwoKeyAndAuthStatements.lean`) and SHA-512 random-oracle
reductions from `GapDhWithSign` and `GapSigEufCma` to `GapDH`
(`Computational/Proofs/SignalPqxdh/XeddsaRom/`) live outside the trusted base. After the word-RAM repoint, `headlineδ` is no longer a theorem of
`Computational/Theorems/`: its proof `headlineδ_proof` is an untrusted lemma, and the model-level PQXDH
headline is the OPEN statement `PqxdhCorrectAndSecureRAMδ` (§7).

**What the CLI statements do not claim.** The CLI statements are about the CLI's whole process.
`LibsignalCliPqSecure` (`StatementPqSecure.lean`) bounds the CLI game on PQXDH directories with the
bound definitions of `StatementBinaryHarnessCore.lean` and `StatementComposed.lean`, under
`CliSpecPqxdh run X W`, and the theorems of `Computational/Theorems/Main.lean` prove that spec and
that bound for the pinned ELF at the closed primitive bundle `realPEParams` (SHA-256 `sha256Compress`, FIPS 197 AES-256, RFC 7748 X25519, FIPS 180-4 SHA-512, Kyber-1024 over FIPS 202 SHA-3, and FIPS 203 ML-KEM-768) with no `.OutOfMemory` excuse on Lemma 4 or the Main Theorem since PR `#1452` (§6). They are limited in these ways:
- the results are for the modelled 1 GiB physical-memory budget (`DEV-CLI15`); after a run aborts (`SIGABRT`), `stdout` is guaranteed empty while the files are not claimed;
- the PQXDH-mode CLI game refuses, without running the CLI, a `recv` whose input is `2^32` bytes or
  longer, or is a pre-key message whose inner message is `2^32 - 2048` bytes or longer
  (`cliPqLenOk`, DEV-CLI14), and on `inject` refuses inputs above `stdinCapBytes` (`2^20`) before
  `receive` (`bhInjOK`, DEV-CLI14 / DEV-CLI21; the binary exits `2` and writes nothing on such
  inputs, and no honest delivery is affected for `ℓ < 10^6`);
- unpartnered first-message payload privacy and first-message (initiator→responder) authentication
  (for pre-key messages that are not promoted into a session under `hdr == d.hdr`) are covered at
  model level by Lemma 1's one-key `Auth` conjunct (`PqxdhAuth1KeyAbstractδ`), but are not folded
  into the composed or CLI headlines (DEV-C5);
- Clause 1 of the PQXDH-mode security bound keeps the term `2 · InSecKeyInd1KeyRealMPrim` (the real
  one-key handshake with HKDF-SHA256 in the standard model), and no standard-model theorem bounds it;
  Clause 2 reduces it to Lemma 1's one-key PQXDH bound under the unified shared-lazy-RO soundness
  hypothesis `KeyIndRoSoundMPrimAt ... ε_ro` (`mprimKeyIndSharedImpl` over
  `KeyIndMPrimProgRAMWithin`, where `ε_ro = 0` in the idealized black-box ROM; see
  `Composition/AbstractInSec.lean` and DEV-CLI16).

## 8. Statement-shape history (Form-1 `HeadlineRAM` → `HeadlineAbstract` → promoted `HeadlineClean` / `HeadlineKeygenClean`) & follow-ups

The intermediate Form-1 word-RAM statements (`PqxdhCorrectAndSecureRAMδ`, `SessionSecureRAM`,
`ModelSecureRAM`, `CliPqxdhBinaryCorrectAndSecureRAM`, now retired from headlines and checked by
Lean) were stated over the concrete proof pipeline rather than in abstract textbook form:
- they named the reduction bundles of the pipeline: `SessionRAMReds` (`Session/HeadlineRAM.lean`),
  `ModelRAMReds` (`Composition/HeadlineRAM.lean`) and `CliRAMReds` (`LibsignalCli/HeadlineRAM.lean`),
  each existentially quantified with per-member resource bounds;
- their per-class query caps were `capQ` / `capQ₀` (`MainSecurity/BitCodec.lean`) applied inside the
  adversary maps of the statements;
- in Composition, the reductions `∃ D` came after `∀` primitives (`ModelSecureRAM` quantified
  `∀ P C K qep decT encT Dh encPt lam w n …` before the existential), so `D` could depend on the
  primitives;
- their time budgets were transitional literal copies of the DSL step budgets
  (`stepCostBudgetRAM`, `ratchetCostBudgetN`, `bhE2ECostBudgetByKindN`, …).

**Promoted modular abstract headlines (`HeadlineClean.lean` + `ConcreteProfiles.lean`, proved in `Computational/Theorems/`):** All
four computational headlines (plus the 4 concrete `(t, ε) → (t', ε')` and contrapositive refutation main corollaries) are proved and promoted in clean, reduction-free `∀ A` form in [`RAMAdversaryNative.lean`](../Specifications/MainSecurity/RAMAdversaryNative.lean),
[`Pqxdh/Security/HeadlineClean.lean`](../Specifications/Pqxdh/Security/HeadlineClean.lean),
[`Session/HeadlineClean.lean`](../Specifications/Session/HeadlineClean.lean),
[`Composition/HeadlineClean.lean`](../Specifications/Composition/HeadlineClean.lean),
[`LibsignalCli/HeadlineClean.lean`](../Specifications/LibsignalCli/HeadlineClean.lean), and
[`LibsignalCli/ConcreteProfiles.lean`](../Specifications/LibsignalCli/ConcreteProfiles.lean)
(with kernel-checked `old ↔ new` equivalences in `Computational/Proofs/IntermediateSpecs/LegacyHeadlines/HeadlineEquiv.lean` and non-vacuity and per-query `ShortAnsAt` witnesses in `Computational/Proofs/WordRAM/Abstract/`):
the advantage is bounded directly in terms of scalar primitive `InSec*` suprema over cost-bounded
native word-RAM classes, with no pipeline reduction bundles and no `capQ` in the statement.

**Other recommended follow-ups:**
- Delete `RAMInstr.macro` and the kernel `M` parameter (`RAMMacros`) from
  `MainSecurity/OracleWordRAM.lean`. Every headline already instantiates `RAMMacros.none`. Rough
  estimate: about 40 trusted lines removed in `OracleWordRAM.lean`, with large proof-side churn (every
  `RAMTransducerBounded` / `RAMTwoStageBounded` use changes arity).
- Hoist `∃ D` above `∀ P` in `ModelSecureRAM`. Option C (primitives as oracles) makes
  primitive-independent reductions possible.
- Rename the `PrimOracle` enums (`Atomic*Op`, moved verbatim from `AtomicOps`) out of
  `namespace ReductionDsl`. This is naming only (the DSL-free closure check already passes), and the
  rename churns proofs.
