# Reviewer's Guide to the Computational Specifications

This checklist guides a focused audit of the computational specifications in
`Computational/Specifications/` around two questions:

1. **Statement soundness:** Do the nine theorems in [`Lemmas.lean`](../Theorems/Lemmas.lean) and
   [`Main.lean`](../Theorems/Main.lean) express faithful concrete-security claims without hidden
   loopholes?
2. **Concrete security and refutation:** Under realistic primitive hardness assumptions, what
   concrete `(t', ε')` bounds are proved — and what does an attack exceeding those bounds refute?

For the directory map see [`README.md`](README.md); for Word-RAM definitions and overhead formulas
see [`Complexity/README.md`](Complexity/README.md); for the full trusted-base and deviation records
see [`TRUSTED_BASE.md`](../docs/TRUSTED_BASE.md) and [`DEVIATIONS.md`](../docs/DEVIATIONS.md).

---

## 1. Audit Checklist

### Step 1 — Word-RAM Complexity Model (`Complexity/` and `MainSecurity/`)

Start with [`Complexity/README.md`](Complexity/README.md), then inspect the machine and
complexity-class definitions:

- **Machine and codecs (`MainSecurity/`):** Verify `RAMMacros.none` (no custom macro instructions),
  word-width bounds (`64 ≤ w ≤ 192`), self-delimiting program description length `D_A`, cumulative
  time accounting `T_A`, and per-query answer-bit caps in
  [`OracleWordRAM.lean`](MainSecurity/OracleWordRAM.lean), [`BitCodec.lean`](MainSecurity/BitCodec.lean),
  [`RAMCore.lean`](MainSecurity/RAMCore.lean), and [`RAMAdversaryNative.lean`](MainSecurity/RAMAdversaryNative.lean).
- **Adversary classes and insecurity suprema (`Complexity/`):** Verify `AddressBankCap` (restricting
  protocol adversaries to a lower fraction of the `w`-bit address space so multi-hop reductions have
  disjoint scratch banks, while primitive targets allow full `w`-bit memory), `AdmissibleBudget`,
  parametric `inSec` over `Type 0` and `Type 1` stateful adversaries, and `HardnessClaim`
  (`Holds ↔ ¬ Broken`) in [`Machine.lean`](Complexity/Machine.lean),
  [`AdversaryClass.lean`](Complexity/AdversaryClass.lean), [`InSec.lean`](Complexity/InSec.lean),
  and [`ConcreteSecurity.lean`](Complexity/ConcreteSecurity.lean).

### Step 2 — Headline Statements

Inspect each headline directly; each statement writes its reduction blowups, threat-model
hypotheses, and statistical terms explicitly on the page:

| File | Statements | What to Verify |
|---|---|---|
| [`Pqxdh/Security/ReadableHeadline.lean`](Pqxdh/Security/ReadableHeadline.lean) | `PqxdhCorrectReadable`, `PqxdhKeyIndReadable`, `PqxdhAuthReadable` | Classical (`-D DH`) one-key PQXDH correctness, RO-HKDF key indistinguishability, and first-message privacy/authentication ([`DEV-C5`](../docs/DEVIATIONS.md#dev-c5)); wire cap `n ≤ 2^20`; active Kyber failure term (`KeyInd`) and 8-byte MAC floor (`Auth`). |
| [`Session/ReadableHeadline.lean`](Session/ReadableHeadline.lean) | `SessionSecureReadable` | Single-session Double Ratchet + SPQR V1; no wire-bit ceiling; honest SPQR send coins (`SMHonestSendCoins`) and linear `2 * q * δ_spqr` failure term ([`DEV-KFF1`](../docs/DEVIATIONS.md#dev-kff1), [`DEV-SPQR6`](../docs/DEVIATIONS.md#dev-spqr6)); early-Bob corruption refusal ([`DEV-LS33`](../docs/DEVIATIONS.md#dev-ls33), [`DEV-LS34`](../docs/DEVIATIONS.md#dev-ls34)). |
| [`Composition/ReadableHeadline.lean`](Composition/ReadableHeadline.lean) | `ModelSecureStandardModelReadable`, `ModelSecureRandomOracleReadable` | Multi-session composition: Clause 1 reduces to real-HKDF PQXDH with no ROM or wire cap; Clause 2 (`n ≤ 2^20`) substitutes the three PQXDH primitives under shared lazy RO soundness `ε_ro` ([`DEV-CLI16`](../docs/DEVIATIONS.md#dev-cli16)). |
| [`LibsignalCli/ReadableCommon.lean`](LibsignalCli/ReadableCommon.lean) & [`ReadableHeadlines.lean`](LibsignalCli/ReadableHeadlines.lean) | `CliProcessWellBehaved`, `CliSecureStandardModel`, `CliSecureRandomOracleHkdf` | Starts from empty directories using `libsignal-cli keygen` (`N_recv = 1, N_opk ≤ 100`), concrete Curve25519/Kyber-1024/ML-KEM-768, and `CliProcessWellBehaved` (silent `stderr`, empty `stdout` on `keygen`/`init`/non-zero exits, zero OOM, and honest 5-call roundtrip liveness). Note that Theorems 2a–2b and the benchmarks do not import Lemma 4's directory/protobuf refinement (`CliBinaryPq.lean`, `PqDir.lean`). |
| [`LibsignalCli/ConcreteBenchmark.lean`](LibsignalCli/ConcreteBenchmark.lean) | `CliBinaryBenchmarkClause1`, `CliBinaryBenchmarkClause2`, `ConcreteCliGuarantee` | `Assumptions → ConcreteCliGuarantee` form at `T_A = 2^64, w = 128, n = 2^16, D_A = 2^32, ∀ ℓ ≤ 1024`, targeting advantage `≤ 1/4` together with `CliProcessWellBehaved`; shared verbatim as the disproof target in [`BugInjection/Framework/ComputationalDisproof.lean`](../../BugInjection/Framework/ComputationalDisproof.lean). |
| [`LibsignalCli/Kyber1024Delta.lean`](LibsignalCli/Kyber1024Delta.lean) | `Kyber1024KemDeltaCorrect` | Concrete Round-3 Kyber-1024 `(1568B, 3168B)` keys and `δ_kem = ε + 2^-112` from `KyberNoiseGap ε` ([`DEV-PQ21`](../docs/DEVIATIONS.md#dev-pq21)). |
| [`CliBinaryPq.lean`](../../LibsignalBinary/Specifications/SignalSession/CliBinaryPq.lean) | `CliPqxdhBinaryCorrect` | Whole-process refinement on `cliElfBytes` under `Program.pureMem` (1 GiB RAM, no hooks/overrides/OOM excuse, only `SampleNTT` divergence [`DEV-CLI22`](../docs/DEVIATIONS.md#dev-cli22)). |

### Step 3 — Core Caveats to Inspect

Every assumption not discharged by Lean is surfaced in the theorem types and documented in
[`DEVIATIONS.md`](../docs/DEVIATIONS.md) and [`TRUSTED_BASE.md`](../docs/TRUSTED_BASE.md):

1. **Classical scope ([`DEV-PQ19`](../docs/DEVIATIONS.md#dev-pq19)):** All nine theorems in
   `Computational/Theorems/` prove classical (`-D DH`) security. Post-quantum HNDL specifications
   live separately in [`Pqxdh/Security/HeadlineHndlClean.lean`](Pqxdh/Security/HeadlineHndlClean.lean).
2. **Shared lazy RO soundness `ε_ro` ([`DEV-CLI16`](../docs/DEVIATIONS.md#dev-cli16)):** Applies
   only to Clause 2 (`n ≤ 2^20`). Handshake KDF calls and `hkdfDerive96` share one lazy RO cache
   while raw HMAC/group queries are domain-separated out. In the idealized black-box ROM, `ε_ro` is
   negligible; against non-uniform advice `D ≥ 768` bits for a fixed concrete HKDF, `ε_ro` records
   the standard auxiliary-input ROM gap. Clause 1 uses no ROM.
3. **`SampleNTT` non-termination ([`DEV-CLI22`](../docs/DEVIATIONS.md#dev-cli22)):** The only
   `.symtab` trust point in the ELF (6 `libcrux_ml_kem` `SampleNTT` entry points in Theorems 2a–2b,
   5 in Lemma 4). Non-terminating SHAKE-128 seeds are excused from termination and enter the CLI
   security bound as `2 * SampleNttDivergenceProb` (and as `BenchmarkSampleNttRare` on the LHS of
   the benchmarks).
4. **Kyber-1024 noise gap & pk-collision premise ([`DEV-PQ21`](../docs/DEVIATIONS.md#dev-pq21)):**
   `KyberNoiseGap ε` isolates the pseudorandomness step replacing `SHA3-512`/`SHAKE-256` `CBD_2`
   noise with uniform noise to yield `δ_kem = ε + 2^-112` without assuming `SampleNTT` uniformity;
   the `≤ 2^-255` public-key collision bound on `kyber1024KemKeyGen` remains an explicit premise.
5. **Protocol-inherent 8-byte wire-MAC floor ([`DEV-LS23`](../docs/DEVIATIONS.md#dev-ls23),
   [`DEV-LS31`](../docs/DEVIATIONS.md#dev-ls31), [`DEV-C14`](../docs/DEVIATIONS.md#dev-c14)):**
   Signal's 8-byte truncated HMAC-SHA256 tag gives an irreducible `~ q / 2^64` authenticity floor
   per decrypt. Wire slots are hoisted into a single multi-slot wire OT-CCA game per session, and
   honest SPQR send coins give a linear `2 * q * δ_spqr` / `2 * qDR * δ_spqr` KEM failure term.
6. **Threat-model boundaries:** Pre-accept active injections on Bob's CLI responder are excluded
   from the multi-session CLI game (unpartnered first messages are covered at model level by Lemma
   1b, [`DEV-C5`](../docs/DEVIATIONS.md#dev-c5)); corruptions are disallowed before epoch 10
   ([`DEV-LS4`](../docs/DEVIATIONS.md#dev-ls4), [`DEV-LS34`](../docs/DEVIATIONS.md#dev-ls34));
   Clause 2's `n ≤ 2^20` wire cap restricts challenge plaintexts to `ℓ < 65,536` bytes (Clause 1
   covers all `ℓ < 10^6`).

---

## 2. Verified Concrete Regimes

All rows below are kernel-checked numerical theorems. For Curve25519 `GapDh`/`GapSig` (using the
unclamped prime-order-`ℓ` DDH oracle), margins are compared against both **uniform Pollard's rho**
`(T_H^2 + q_ddh) / 2^252` and **non-uniform Corrigan-Gibbs & Kogan (EUROCRYPT 2018)**
`(S · T_H^2 + T_H^2 + q_ddh) / 2^252` (with `S = D_H / 256` group elements, and conservative raw-bit
bound `S = D_H`, counting 1 Word-RAM step = 1 group op).

### Concrete Binary Benchmark (`ConcreteBenchmark.lean`)

`libsignal_cli_pq_benchmark_clause1` and `libsignal_cli_pq_benchmark_clause2` in
[`Main.lean`](../Theorems/Main.lean) prove `ConcreteCliGuarantee cliElfBytes` (process
well-behavedness plus advantage `≤ 1/4` across all plaintext lengths `ℓ ≤ 1024`) in the following
regime:

- **Deployment & adversary:** `N_id = 1024` principals (`N_recv = 1`, `N_opk = 8`), `1024` handshake
  queries (`256` online), `16` promoted Double Ratchet + SPQR sessions, `64` SM queries and `16`
  epochs per session (`qDR = 1024`), `w = 128`, `n = 2^16`, `T_A = 2^64`, `D_A = 2^32`.
- **Derived reduction budgets:** `T_ki ≤ 2^65`, `T_prim ≤ 2^66`, `T_sess ≤ 2^65`,
  `D_B, D_prim, D_sess ≤ 2^43`, `q_ddh ≈ 2^20.43`.
- **Assumed thresholds & margins:** Curve25519 `GapDh`/`GapSig` at `2^-64` (`14.8` bits above
  conservative CGK `S = D_prim` bound `2^-78.82`, `56.8` bits above Pollard's rho `2^-120.82`);
  `CKA` at `2^-64` (`17.9` bits above conservative CGK); multi-slot wire OT-CCA at `2^-40` (`18.0`
  bits above 66-query blind 64-bit MAC forgery); 256-bit symmetric primitives and `KemShCr` at
  `2^-64`; 5 SHA-256 8-byte MAC-regularity units at `2^-48`; `KyberNoiseGap (2^-112)`,
  `MlKem.CorrectWith (2^-128)`, and `SampleNTT` divergence `≤ 2^-40`. Combined total bound is
  `≈ 2^-17.95 ≪ 1/4` in both clauses.

### Additional Proof-Side Concrete Showcases (`CleanHeadlineProofs.lean`, `FullConcreteProofs.lean`)

| Scope & Profile | Setup & `w` | Adversary `(T_A, q_on, q_ro, D_A)` | Derived `T_H` / `q_ddh` / `D_H` | Assumed `ε` vs. Rho & CGK | Proved `ε'` |
|---|---|---|---|---|---|
| **L1a `KeyInd`** (`small`) | `N_id = 2`, `w = 64` | `(2^20, 1, 1, 2^20)` | `2^40.50` / `52` / `2^30.17`b | `2^-64`, `δ_kem ≤ 2^-110` vs. rho `2^-171`, CGK `2^-149` / `2^-141` | `≤ 2^-60` |
| **L1a `KeyInd`** (`moderateTeam`) | `N_id = 2^10`, `w = 96` | `(2^40, 2^8, 2^10, 2^32)` | `2^54.58` / `2^20.32` / `2^42.00`b | `2^-96`, `δ_kem ≤ 2^-110` vs. rho `2^-143`, CGK `2^-109` / `2^-101` | `≤ 2^-64` |
| **L1a `KeyInd`** (`millionUser`) | `N_id = 2^20`, `w = 128` | `(2^50, 2^16, 2^20, 2^20)` | `2^70.76` / `2^38.07` / `2^30.17`b | `GapDh/Sig = 2^-88`, `ShCr = 2^-96` vs. rho `2^-110.5`, CGK `2^-88.3` (`S=D/256`) / `2^-80.3` (`S=D`) | `≤ 2^-50` |
| **L1b `Auth`** (`small`) | `N_id = 2`, `w = 64` | `(2^20, 1, 1, 2^20)`, `n = 2^19` | `2^41.70` / `53` | 7 primitives `≤ 2^-72` vs. rho `2^-168.6` | `≤ 2^-62 + 2^-59` (MAC) |
| **L2 `Session`** (`small`) | `ℓ = 64, qep = 1`, `w = 64` | `(2^20, q = 1, —, 2^20)` | `T_H ≈ 2^52.24` | 8 primitives totaling `≤ 2^-41`, `δ_spqr ≤ 2^-42` | `≤ 2^-40` |
| **Main Cl. 1** (`keygenSmall`) | `N_id = 2, N_recv = 1`, `w = 64` | `(2^20, 1, 1, 2^20)`, `qStart = 1, qs = 1` | `cliKeygenTimeKi/Sess` | `KeyIndReal`, session sum, KEM & abort each `≤ 2^-43` | `≤ 2^-40` |

### Tightness Boundaries

- **Non-uniform Curve25519 preprocessing:** At million-user scale (`N_id = 2^20`, `T_A = 2^50`),
  uniform Pollard's rho leaves `> 22` bits of headroom, while Corrigan-Gibbs–Kogan sits at the
  boundary (`2^-88.3` for `S = D_H / 256`, exceeding `2^-88` if counting raw bits `S = D_H`). Team
  and benchmark regimes (`N_id = 1024`) stay strictly non-vacuous under both models.
- **`w = 64` single-session wall (`q = 5`):** Because `maxForwardJumps = 25,000`, `sessionTimeH`
  exceeds `RAMWidthOK 64` at `q = 5` (before corruptions unlock at epoch 10). Abstract word widths
  `w = 72`–`128` simulate 64-bit attackers cleanly and cover multi-corruption healing non-vacuously.
- **High-query deployment scale (`q = 2^40` or `2^64`):** The quadratic reduction polynomial yields
  `T_H ≈ 2^116`–`2^118`, which is vacuous under Curve25519 Pollard's rho; see
  [`Complexity/README.md`](Complexity/README.md#4-concrete-t-ε--t-ε-bounds-and-attack-based-disproofs)
  for the full regime table.

---

## 3. Explicit Disproof Contract ("What Breaks a Theorem?")

Because every theorem bounds protocol advantage by explicit primitive insecurity terms and
statistical terms, any admissible Word-RAM attack `A` within the declared `(w, n, T_A, D_A, q)`
bounds whose advantage strictly exceeds the claimed `ε'` produces a concrete refutation
(`HardnessClaim.Broken` in [`Complexity/ConcreteSecurity.lean`](Complexity/ConcreteSecurity.lean),
paired with the parametric contrapositive theorems in
[`LibsignalCli/ConcreteProfiles.lean`](LibsignalCli/ConcreteProfiles.lean) and
`Computational/Proofs/WordRAM/Abstract/`):

- **Lemma 1a (`KeyInd`):** Breaks `GapSig`, two-stage `KemShCr` (at `2 * T_H`), or `GapDh` beyond
  its claimed `ε_i` (assuming `δ_kem` and `HkdfRO`).
- **Lemma 1b (`Auth`):** Breaks one of the 7 PQXDH primitives above the separated
  `2 * N_recv_tot / 2^64` MAC floor.
- **Lemma 2 (`Session`):** Breaks one of the 8 Double Ratchet + SPQR session primitives above
  `2 * q * δ_spqr`.
- **Lemma 3 & Theorems 2a–2b / Benchmarks:**
  - *Clause 1 (standard model):* Refutes either real-HKDF PQXDH security or one of the 8 session
    primitives (or, on the CLI benchmarks, the KEM statistical, MAC-regularity, or `SampleNTT`
    rarity assumptions on the LHS) — with **no** ROM disjunct.
  - *Clause 2 (`n ≤ 2^20`):* Refutes either shared-RO HKDF soundness ([`DEV-CLI16`](../docs/DEVIATIONS.md#dev-cli16)),
    one of the 3 PQXDH primitives, or one of the 8 session primitives (above the same KEM/MAC/`SampleNTT`
    terms).
- **Post-Quantum HNDL (`HeadlineHndlClean.lean`):** Breaks Kyber-1024 `KemIndCca`, standard-model
  `HkdfPrf`, or `KemShCr`, with no Curve25519 or ROM disjuncts.
