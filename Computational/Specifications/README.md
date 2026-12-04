# Computational Specifications — Human Reader's Map

This directory holds the formal Lean 4 specifications for the computational security theorems of
`libsignal` (PQXDH + Double Ratchet + SPQR V1) and the compiled AArch64 `libsignal-cli` ELF binary.
It is written as a top-down guide for PL theorists and cryptographers auditing the trusted statements
in [`Computational/Theorems/Main.lean`](../Theorems/Main.lean) and
[`Computational/Theorems/Lemmas.lean`](../Theorems/Lemmas.lean).

All **11 promoted computational theorems** (Lemmas 1–4, Kyber-1024 `δ_kem`, KEM-generic & concrete
Kyber-1024 `keygen`-backed Main Theorems, and the 4 `keygen`-backed concrete `(t, ε) → (t', ε')` /
contrapositive refutation main corollaries) are proved unconditionally (`0 sorry`, standard Lean 4
kernel axioms `[propext, Classical.choice, Quot.sound]` only) in **clean modular, reduction-free
abstract Word-RAM form** (`HeadlineClean.lean`, `HeadlineKeygenClean.lean`, and
`ConcreteProfiles.lean`). Their public import closures contain nothing from `ReductionDsl` or
`IntermediateSpecs/` (mechanically enforced by
[`scripts/check_dsl_free_closure.py`](../../scripts/check_dsl_free_closure.py) and
[`scripts/CheckPromotedHeadlinesClosure.lean`](../../scripts/CheckPromotedHeadlinesClosure.lean)),
and the `keygen`-backed Main Theorem plus all 4 concrete corollaries are strictly decoupled from
`L4` (`CliBinaryPq.lean`, `PqDir.lean`, `SmDir.lean`, `RecordCodecs/Proto.lean`).

> **Modular specification layout:** All legacy monolithic `HeadlineAbstract.lean` and CPS
> `HeadlineKeygenAbstract.lean` files, `ForRuns` wrappers, and redundant standalone `KeyInd`
> aliases live outside `Computational/Specifications/` under
> [`Computational/Proofs/IntermediateSpecs/`](../Proofs/IntermediateSpecs/) (together with all
> **23 kernel-checked `old ↔ new` `std3`-only equivalences** in `HeadlineEquiv.lean`). The inline
> coin-logged operational semantics (`ModelKemFailProb`) lives in
> [`Composition/CoinLoggedSemantics.lean`](Composition/CoinLoggedSemantics.lean). Every `.lean`
> file in `Computational/Specifications/` belongs to the clean modular specification stack — see
> [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md).

---

## 5-Minute Reading Path (Top-Down)

```text
Computational/Theorems/
  Main.lean (L4, Main, Concrete (t,ε) & Refutations)  Lemmas.lean (L1, L2, L3, Kyber-1024 δ_kem)
        │                                                   │
        ▼                                                   ▼
Computational/Specifications/   (clean modular Layer 1–3 spec stack; zero ReductionDsl / HeadlineRAM)
  ├── Headlines: {Pqxdh/Security,Session,Composition,LibsignalCli}/HeadlineClean.lean
  │              + LibsignalCli/{HeadlineKeygenClean,ConcreteProfiles,Kyber1024Delta}.lean
  ├── Complexity & Codecs: Complexity/* + MainSecurity/* + NativeCodecs.lean
  ├── Assumptions: Assumptions/* (primitive games, Clause1/Clause2, KemAssumptions, HNDL)
  ├── Protocol & Multi-Session Games: Pqxdh/*, Session/*, Composition/*, Game/{GenericGame,ModelIface}.lean
  └── Binary Harness: Game/{BinaryHarnessNative,StatementPq*}.lean + LibsignalCli/{KeygenBudgets,CliBudgets,ElfNative}.lean
        │
        ▼
LibsignalBinary/Specifications/SignalSession/CliBinaryPq.lean  (hook-free Program.pureMem ELF model)
```

Read the trusted specification layer in this exact order:

1. **Promoted theorem entry points (`2` files):**
   - [`Computational/Theorems/Main.lean`](../Theorems/Main.lean) (library `CliElfLib`) —
     Lemma 4, KEM-generic Main, the Main Theorem, and the 4 concrete `(t, ε) → (t', ε')` /
     contrapositive refutation corollaries on the SHA-256-pinned `libsignal-cli` ELF
     (`cliElfBytes`).
   - [`Computational/Theorems/Lemmas.lean`](../Theorems/Lemmas.lean) (default library) —
     Lemmas 1–3 and concrete Kyber-1024 `δ_kem` correctness.
2. **Promoted headline statements (`7` files):**
   - [`Pqxdh/Security/HeadlineClean.lean`](Pqxdh/Security/HeadlineClean.lean) — Lemma 1
     (`PqxdhCorrectAndSecure`).
   - [`Session/HeadlineClean.lean`](Session/HeadlineClean.lean) — Lemma 2
     (`SessionSecure`).
   - [`Composition/HeadlineClean.lean`](Composition/HeadlineClean.lean) — Lemma 3
     (`ModelSecure`).
   - [`LibsignalCli/HeadlineKeygenClean.lean`](LibsignalCli/HeadlineKeygenClean.lean) — Promoted
     `keygen`-backed, directory-opaque, L4-decoupled Main Theorem (`CliBinaryKeygenSecure`).
   - [`LibsignalCli/HeadlineClean.lean`](LibsignalCli/HeadlineClean.lean) — KEM-generic
     intermediate (`CliBinaryCorrectAndSecureAnyKem`) and pre-`keygen` CLI statement.
   - [`LibsignalCli/ConcreteProfiles.lean`](LibsignalCli/ConcreteProfiles.lean) — `keygen`-backed
     concrete `(t, ε) → (t', ε')` and contrapositive refutation main corollaries
     (`CliBinaryConcreteSecureClause{1,2}`, `CliBinaryAttackBreaksClause{1,2}`).
   - [`LibsignalCli/Kyber1024Delta.lean`](LibsignalCli/Kyber1024Delta.lean) — Concrete
     Kyber-1024 `δ_kem` (`Kyber1024KemDeltaCorrect`).
3. **Word-RAM complexity model & concrete-security guide:**
   - [`Complexity/README.md`](Complexity/README.md) — self-contained prose guide to every Word-RAM
     parameter, side-condition, overhead formula, and concrete `(t, ε) → (t', ε')` instantiation
     and refutation contract.
   - [`MainSecurity/OracleWordRAM.lean`](MainSecurity/OracleWordRAM.lean),
     [`MainSecurity/RAMCore.lean`](MainSecurity/RAMCore.lean),
     [`MainSecurity/RAMAdversaryNative.lean`](MainSecurity/RAMAdversaryNative.lean),
     [`MainSecurity/BitCodec.lean`](MainSecurity/BitCodec.lean).
4. **Cryptographic assumptions & protocol/multi-session games:**
   - [`Assumptions/`](Assumptions/) (`Assumptions.lean`, `KemCorrect.lean`, `KeyInd1KeyReal.lean`,
     `KeyInd1KeyRo.lean`, `Kyber1024Correct.lean`).
   - [`Pqxdh/Game.lean`](Pqxdh/Game.lean), [`Pqxdh/Bound.lean`](Pqxdh/Bound.lean),
     [`Pqxdh/Security/Auth/Game.lean`](Pqxdh/Security/Auth/Game.lean),
     [`Game/GenericGame.lean`](Game/GenericGame.lean),
     [`Game/ModelIface.lean`](Game/ModelIface.lean),
     [`Game/BinaryHarnessNative.lean`](Game/BinaryHarnessNative.lean),
     [`Game/StatementPq.lean`](Game/StatementPq.lean).
5. **ELF execution model & binary refinement:**
   - [`LibsignalBinary/Specifications/SignalSession/CliBinaryPq.lean`](../../LibsignalBinary/Specifications/SignalSession/CliBinaryPq.lean)
     (`298L`) — hook-free `Program.pureMem` execution semantics (1 GiB RAM, zero OOM excuse),
     `realPEParams`, `CliPqxdhBinaryCorrect`, and the 5 `.symtab` `SampleNTT` entry points.

---

## Headline Summary Table

All 11 promoted theorems below are proved on `HEAD` with `0 sorry` and `std3`-only axioms:

| Result | Promoted Theorem | Statement Definition & File | What It Proves (Plain Mathematics) |
|---|---|---|---|
| **Lemma 1** (PQXDH) | `SignalPqxdh.Security.headlineδ` ([`Lemmas.lean`](../Theorems/Lemmas.lean)) | `PqxdhCorrectAndSecure` ([`Pqxdh/Security/HeadlineClean.lean`](Pqxdh/Security/HeadlineClean.lean)) | Honest initiator/responder derive matching keys (`PqxdhCorrect`), one-key `HkdfRO` handshake key indistinguishability (`PqxdhKeyIndSecure` via `InSecGapSig`, `InSecKemShCr`, `InSecGapDh` + active collision & `δ_kem` terms), and one-key first-message privacy & authentication (`PqxdhAuth1KeySecure` via 7 primitive `InSec*` terms, [`DEV-C5`](../docs/DEVIATIONS.md#dev-c5)). |
| **Lemma 2** (Single Session) | `CryptoVerification.E2E.session_secure` ([`Lemmas.lean`](../Theorems/Lemmas.lean)) | `SessionSecure` ([`Session/HeadlineClean.lean`](Session/HeadlineClean.lean)) | Single-session Double Ratchet + SPQR V1 (`SM.gameR` on `sessionSchemeFixedSpk` at fixed `(idA, idB, s)`) has bias bounded by `sessionAbstractBound` over 8 primitive `InSec*` terms (`CKA`, `PRF-PRNG`, `ChainPRG`, `SaltPRF`, `WireOTCCA`, `RootPRG`, `ExtractPRF`, `ExpandPRG`) plus `2 * sessionKemFailProbSingle` ([`DEV-KFF1`](../docs/DEVIATIONS.md#dev-kff1)). |
| **Lemma 3** (Composition) | `CryptoVerification.E2E.model_secure_abstract` ([`Lemmas.lean`](../Theorems/Lemmas.lean)) | `ModelSecure` ([`Composition/HeadlineClean.lean`](Composition/HeadlineClean.lean)) | Multi-session composed model security (`ComposedAdvantage` on `modelIface`) via `TwoClauseSecurity`: **Clause 1** (standard model) bounds advantage by `2 * InSecKeyInd1KeyRealMPrim` + `qStart`-session `sessionAbstractBound` sum + `2 * ModelKemFailProb`; **Clause 2** (`n ≤ ramWireMax`, [`DEV-CLI16`](../docs/DEVIATIONS.md#dev-cli16)) substitutes the 3 PQXDH primitive `InSec*MPrim` terms + `ε_ro` under unified shared-lazy-RO soundness `KeyIndRoSoundMPrimAt`. |
| **Kyber-1024 `δ_kem`** | `CryptoVerification.E2E.kyber1024_kem_delta_correct` ([`Lemmas.lean`](../Theorems/Lemmas.lean)) | `Kyber1024KemDeltaCorrect` ([`LibsignalCli/Kyber1024Delta.lean`](LibsignalCli/Kyber1024Delta.lean)) | Concrete round-3 CRYSTALS-Kyber-1024 (`kyber1024KemKeyGen`) unconditionally produces `(1568B, 3168B)` keys and satisfies `KemDeltaCorrect P (ε + 2^-112)` under `KyberNoiseGap ε` ([`DEV-PQ21`](../docs/DEVIATIONS.md#dev-pq21)), with zero uniformity assumption on `SHAKE-128` `SampleNTT`. |
| **Lemma 4** (ELF Refinement) | `CryptoVerification.SignalSession.libsignal_cli_pq_binary_correct` ([`Main.lean`](../Theorems/Main.lean)) | `CliPqxdhBinaryCorrect cliElfBytes` ([`CliBinaryPq.lean`](../../LibsignalBinary/Specifications/SignalSession/CliBinaryPq.lean)) | `cliElfBytes` parses as an AArch64 ELF whose hook-free, unpatched `Program.pureMem` execution (`1 GiB` RAM, zero OOM excuse) refines `CliSpecPqxdh` & `CliSpecPqxdhNoMatch` at `realPEParams` on all PQXDH inputs except non-terminating `SampleNTT` seeds (`CliReachesSampleNttStuck`, [`DEV-CLI22`](../docs/DEVIATIONS.md#dev-cli22)). |
| **KEM-generic Main** | `CryptoVerification.LibsignalCli.libsignal_cli_pq_secure_elf_binary_any_kem` ([`Main.lean`](../Theorems/Main.lean)) | `CliBinaryCorrectAndSecureAnyKem cliElfBytes` ([`LibsignalCli/HeadlineClean.lean`](LibsignalCli/HeadlineClean.lean)) | End-to-end ELF functional correctness + direct-style `TwoClauseSecurity` on `cliRun elf` at `realPEParams`, concrete `X25519Pt`, and any valid, `≤ 2^-255` pk-collision-bounded, `δ_kem`-correct Kyber-1024 `kemKeyGen`. |
| **Main Theorem (`keygen`-backed)** | `CryptoVerification.LibsignalCli.libsignal_cli_pq_secure_elf_binary` ([`Main.lean`](../Theorems/Main.lean)) | `CliBinaryKeygenSecure cliElfBytes` ([`LibsignalCli/HeadlineKeygenClean.lean`](LibsignalCli/HeadlineKeygenClean.lean)) | Directory-opaque, L4-decoupled direct-style `TwoClauseSecurity` starting from empty directories and running `libsignal-cli keygen` on `.initPrin` over `SetupMatchesKeygen S` (`N_recv = 1, N_opk ≤ 100`) at `realPEParamsWithKeygen`, 2-oracle `realMathOracles`, concrete `kyber1024KemKeyGen` (`δ_kem = ε + 2^-112` under `KyberNoiseGap ε`, pk-collision premise `≤ 2^-255`, unclamped prime-order-`ℓ` DDH oracle, unified shared lazy RO in Clause 2, 6-target `CliReachesSampleNttStuckKeygen` via `DEV-CLI22`). |
| **Concrete `(t, ε) → (t', ε')` & Refutations (`keygen`, Clauses 1 & 2)** | `libsignal_cli_pq_{concrete_secure,attack_breaks}_clause{1,2}` ([`Main.lean`](../Theorems/Main.lean)) | `CliBinary{ConcreteSecure,AttackBreaks}Clause{1,2} cliElfBytes` ([`LibsignalCli/ConcreteProfiles.lean`](LibsignalCli/ConcreteProfiles.lean)) | Direct `keygen`-backed, L4-decoupled concrete-security `(t, ε) → (t', ε')` forward bounds and explicit `HardnessClaim.Broken` contrapositive refutation theorems on `cliElfBytes` in both Clause 1 (standard model) and Clause 2 (shared lazy RO). |

> **Upcoming Post-Quantum HNDL Companions (side-by-side promotion):** The 11 promoted headlines
> above prove **classical (`-D DH`) security** (without `.revealDhSecrets`). Standard-model
> (zero-RO) post-quantum harvest-now-decrypt-later (`-D KEM` HNDL) companion specs live in
> [`Assumptions/HndlAssumptions.lean`](Assumptions/HndlAssumptions.lean) (`KemIndCca`, `HkdfPrf`,
> `RootKdfPrf`, `KeyInd1KeyHndl`),
> [`Pqxdh/Security/HndlInSec.lean`](Pqxdh/Security/HndlInSec.lean), and
> [`Pqxdh/Security/HeadlineHndlClean.lean`](Pqxdh/Security/HeadlineHndlClean.lean)
> (`PqxdhHndlKeyIndSecure` with zero Gap-DH/X25519/XEdDSA hardness terms, plus hybrid `min`
> companion `PqxdhHybridKeyIndSecure`). They are slated for side-by-side promotion alongside
> their multi-session and concrete-ELF counterparts.

---

## Trust Boundary & Deviation Checklist

Every non-trivial modeling choice that a reviewer must inspect (because Lean checks proofs
*against* these specifications) is indexed below with its exact anchor in
[`DEVIATIONS.md`](../docs/DEVIATIONS.md) and [`TRUSTED_BASE.md`](../docs/TRUSTED_BASE.md):

| Modeling Choice / Caveat | Where Defined | Reference & Status |
|---|---|---|
| **Hook-free `Program.pureMem` ELF semantics (1 GiB RAM, zero OOM excuse)** | [`CliBinaryPq.lean`](../../LibsignalBinary/Specifications/SignalSession/CliBinaryPq.lean) (`CliRunsTo`, `cliRun`) | Zero instruction overrides, zero external hooks, zero initial memory patches; pinned auxv (`AT_HWCAP = 0x2319fb`, `AT_HWCAP2 = 0`, `AT_RANDOM = 0^16`) and fixed stack/`mmap`/`brk` layout ([`DEV-M6`](../docs/DEVIATIONS.md#dev-m6), [`DEV-M7`](../docs/DEVIATIONS.md#dev-m7), [`DEV-M11`](../docs/DEVIATIONS.md#dev-m11), [`DEV-CLI10`](../docs/DEVIATIONS.md#dev-cli10), [`TRUSTED_BASE.md`](../docs/TRUSTED_BASE.md) §3–§5). Unconditional `.OutOfMemory` freedom on 1 GiB physical memory. |
| **`SampleNTT` non-termination excuse & 5 `.symtab` symbols** | [`CliBinaryPq.lean`](../../LibsignalBinary/Specifications/SignalSession/CliBinaryPq.lean) (`MlKemSampleNttStuckAt`, `CliReachesSampleNttStuck`) | Only `.symtab` trust point: 5 `libcrux_ml_kem` `SampleNTT` entry points resolved uniquely via `Obj.lookupUnique` (failing closed to `False`). Excuses non-terminating `SHAKE-128` seeds from termination and adds `2 * CliPqxdhFlagProb` via `CliScenario.excusedAbortTerm` ([`DEV-CLI22`](../docs/DEVIATIONS.md#dev-cli22)). |
| **Clause 1 (standard model) vs. Clause 2 (shared lazy RO)** | [`Composition/AbstractInSec.lean`](Composition/AbstractInSec.lean) (`InSecKeyInd1KeyRealMPrim`, `mprimKeyIndSharedImpl`, `KeyIndRoSoundMPrimAt`) | **Clause 1** requires no ROM heuristic (bounds against real-HKDF `InSecKeyInd1KeyRealMPrim`, no `ramWireMax` cap). **Clause 2** (`n ≤ ramWireMax`) reduces to the 3 PQXDH primitive games + `ε_ro` under `KeyIndRoSoundMPrimAt`, where both handshake KDF calls and `MPrimGA`'s `primSpec.hkdfDerive96` share one lazy `roCache` (`ε_ro = 0` in the idealized black-box ROM, explicit AI-RO caveat for non-uniform advice `D ≥ 768`; [`DEV-CLI16`](../docs/DEVIATIONS.md#dev-cli16)). |
| **Unclamped prime-order-`ℓ` DDH oracle (`isValidDhTripleRef`)** | [`LibsignalBinary/Specifications/SignalPqxdh/Model.lean`](../../LibsignalBinary/Specifications/SignalPqxdh/Model.lean) (`onPrimeSubgroupKey`, `dhTripleBranch`, `isValidDhTripleRef`) | Accepts every non-identity order-`ℓ` point (including the clamped-image complement `[-δ, +δ] \ {0} mod ℓ`) while rejecting twist/small-order keys, preserving full ~126-bit `GapDhWithSign`/`GapSigEufCma` strength. |
| **Kyber-1024 `CBD_2` noise idealization (`KyberNoiseGap ε`)** | [`Assumptions/Kyber1024Correct.lean`](Assumptions/Kyber1024Correct.lean), [`LibsignalCli/Kyber1024Delta.lean`](LibsignalCli/Kyber1024Delta.lean) | Isolates the single pseudorandomness step replacing `SHA3-512`/`SHAKE-256` `CBD_2` blocks by uniform noise in the fixed `kyber1024KpkeFailsWith` test, yielding rigorous `δ_kem = ε + 2^-112` over concrete `SampleNTT` (`SHAKE-128`) with no `SampleNTT` uniformity assumption ([`DEV-PQ21`](../docs/DEVIATIONS.md#dev-pq21)). |
| **Kyber-1024 `pk` collision premise (`≤ 2^-255`)** | [`LibsignalCli/HeadlineClean.lean`](LibsignalCli/HeadlineClean.lean) (`CliScenario.hKemColl`) | Retained as an explicit premise on `kyber1024KemKeyGen` (`≤ 2^-255` per target `pk`, weakened from `2^-256` so a random function `G = SHA3-512` satisfies it almost surely; [`PQXDH.md`](../docs/PQXDH.md) §2 footnote 1). |
| **Coin-logged ML-KEM-768 failure probability** | [`Session/AbstractInSec.lean`](Session/AbstractInSec.lean) (`sessionKemFailProbSingle`), [`Composition/CoinLoggedSemantics.lean`](Composition/CoinLoggedSemantics.lean) (`ModelKemFailProb`), [`Game/StatementPqOomGame.lean`](Game/StatementPqOomGame.lean) (`CliKemFailProb`) | Accounts explicitly for chosen-coin / send-tape ML-KEM-768 decapsulation failure (`KemFailBad`) in SPQR V1 ([`DEV-KFF1`](../docs/DEVIATIONS.md#dev-kff1)). |
| **1-key first-message authentication & payload privacy** | [`Pqxdh/Security/HeadlineClean.lean`](Pqxdh/Security/HeadlineClean.lean) (`PqxdhAuth1KeySecure`), [`Pqxdh/Security/Auth/Game.lean`](Pqxdh/Security/Auth/Game.lean) | Closes unpartnered first-message privacy/authentication in Lemma 1 under 7 primitive `InSec*` terms + protocol-inherent 8-byte MAC term `2 * N_recv_tot / 2^64` ([`DEV-C5`](../docs/DEVIATIONS.md#dev-c5)). |
| **Torsion-key handling & 8-byte wire-MAC floor** | [`Pqxdh/Game.lean`](Pqxdh/Game.lean), [`Session/AbstractInSec.lean`](Session/AbstractInSec.lean) | Standalone Lemma 1 uses canonical `resolveSigPk` on `pow8`-shifted `bundle.ikB` ([`DEV-PQ33`](../docs/DEVIATIONS.md#dev-pq33)), while Lemma 3 / Main CLI reject `pow8`-twins ([`DEV-C15`](../docs/DEVIATIONS.md#dev-c15)). Session MAC suprema cap `c, ser.length < 2^32` ([`DEV-LS23`](../docs/DEVIATIONS.md#dev-ls23), [`DEV-C14`](../docs/DEVIATIONS.md#dev-c14), [`TRUSTED_BASE.md`](../docs/TRUSTED_BASE.md) §4). |
| **CLI wire-domain & process-boundary scope limits** | [`CliBinaryPq.lean`](../../LibsignalBinary/Specifications/SignalSession/CliBinaryPq.lean), [`Game/StatementPq.lean`](Game/StatementPq.lean), [`LibsignalBinary/Specifications/SignalSession/CliProcess.lean`](../../LibsignalBinary/Specifications/SignalSession/CliProcess.lean) | Classic X3DH downgrades (`kyber_ciphertext = none`) and non-canonical outer tag-3 protobufs are outside the computational input domain (covered by the Symbolic track, [`DEV-CLI3`](../docs/DEVIATIONS.md#dev-cli3)); Bob's CLI responder is shielded from pre-accept active injections in `cliPqExp` (unpartnered first-message authentication is proved at model level in Lemma 1b, [`DEV-C5`](../docs/DEVIATIONS.md#dev-c5)); `corr-P` is disallowed before epoch 10 (5 round-trips); Clause 2's `n ≤ 2^20` cap restricts challenge queries to `ℓ < 65,536` bytes (Clause 1 is uncapped); `stderr` (fd 2) is constrained by `OutcomeMatchesProcess` to `out.stderr = []` on every normal exit and to the exact 8 secret-independent Rust panic banners (`cliAbortStderrBanners`) on `Outcome.aborted` ([`DEV-CLI15`](../docs/DEVIATIONS.md#dev-cli15)). |

Reviewers can mechanically verify the DSL-free closure, spec imports, and promoted-headline pins with:

```bash
python3 scripts/check_dsl_free_closure.py
python3 scripts/check_spec_imports.py
# Full Lean kernel closure & std3 axiom check (requires built .oleans):
# scripts/trusted-closure.sh
```

*(Note: [`Computational/docs/PQXDH.md`](../docs/PQXDH.md) provides the term-by-term derivation of
`pqxdhKeyIndBound` and `pqxdhAuthBound`.)*

---

## Exact Closure Partition Table

Every `.lean` file in `Computational/Specifications/` is part of the clean Layer 1–3 modular
specification stack (no `ReductionDsl`, no `HeadlineRAM`, no `HeadlineAbstract`, and zero
proof-tree definitions unfolded by `Computational/Theorems/`):

| Layer / Role | Modules in `Computational/Specifications/` | Status |
|---|---|---|
| **Layer 3 — Promoted Headlines (`7` files, `1,770L`)** | `Pqxdh/Security/HeadlineClean.lean` (`221L`), `Session/HeadlineClean.lean` (`211L`), `Composition/HeadlineClean.lean` (`271L`), `LibsignalCli/HeadlineKeygenClean.lean` (`294L`), `LibsignalCli/HeadlineClean.lean` (`322L`), `LibsignalCli/ConcreteProfiles.lean` (`388L`), `LibsignalCli/Kyber1024Delta.lean` (`63L`) | Unfolded directly by `Computational/Theorems/{Main,Lemmas}.lean` (`11` promoted theorems, `std3`-only axioms; `HeadlineKeygenClean.lean` & `ConcreteProfiles.lean` are strictly module-level and constant-closure L4-decoupled) |
| **Layer 1 — Word-RAM Complexity (`6` core files + `HeadlineConcrete.lean`)** | `Complexity/{Machine,AdversaryClass,InSec,TwoClause,ConcreteSecurity,NonVacuity,HeadlineConcrete}.lean` (`1,839L` total; `HeadlineConcrete.lean` = `169L` pure `MPrim` `HardnessClaim` constructors) | Isolated complexity model, parametric `inSec`, `TwoClauseSecurity`, and concrete `HardnessClaim` constructors |
| **Layer 2 — Assumptions, Budgets, & Operational Games** | `MainSecurity/*`, `Assumptions/*`, `Pqxdh/{Game,Bound,Security/{NativeCodecs,BoundsNative,AbstractInSec,Auth/Game}}.lean`, `Session/*`, `Composition/{ModelBoundsNative,CoinLoggedSemantics,AbstractInSec}.lean`, `Game/*`, `LibsignalCli/{KeygenBudgets,CliBudgets,ConcreteProfilesPreKeygen,ElfNative}.lean` | Shared Word-RAM machine, primitive games, codecs, answer/step budgets, and coin-logged operational semantics (`KeygenBudgets.lean` = `197L` L4-decoupled; `CliBudgets.lean` & `ConcreteProfilesPreKeygen.lean` = `B4` pre-`keygen` helpers outside `Main.lean`'s closure) |
| **Upcoming Post-Quantum HNDL Companion Specs** | `Assumptions/HndlAssumptions.lean`, `Pqxdh/Security/{HndlInSec,HeadlineHndlClean}.lean`, `Complexity/{AnswerBudgets,Overhead}.lean` | Standard-model post-quantum HNDL specs (`0` Curve25519 / `0` ROM) staged for side-by-side promotion |
| **Legacy & Proof-Side Combinators (outside `Specifications/`)** | `Computational/Proofs/IntermediateSpecs/**` (legacy headline shims + `23` kernel-checked `old ↔ new` equivalences in `HeadlineEquiv.lean`); `Computational/Proofs/WordRAM/Abstract/{ConcreteProfileProofs,HeadlineConcreteProofs,CleanHeadlineProofs,FullConcreteProofs,CleanTheoremsIndex}.lean` | Checked by Lean (`0 sorry`); strictly outside every trusted specification closure |

---

## Further Reading

- [`Complexity/README.md`](Complexity/README.md) — Word-RAM machine model, every side-condition,
  overhead formulas, and concrete `(t, ε) → (t', ε')` bounds
- [`Computational/docs/READING_THE_THEOREMS.md`](../docs/READING_THE_THEOREMS.md) — concrete-security
  translation into Katz–Lindell / Bellare–Rogaway notation
- [`Computational/docs/TRUSTED_BASE.md`](../docs/TRUSTED_BASE.md) — exact Tier-1/Tier-2/Tier-3
  trusted base inventory and audit commands
- [`Computational/docs/DEVIATIONS.md`](../docs/DEVIATIONS.md) — complete catalogue of every `DEV-*`
  specification deviation
- [`Computational/docs/GLOSSARY.md`](../docs/GLOSSARY.md) — symbol-by-symbol mapping between papers,
  `libsignal`, and Lean
