# Word-RAM Complexity Model and Concrete-Security Guide

This document describes the native Word-RAM adversary model used by the computational security
theorems ([`Pqxdh/Security/ReadableHeadline.lean`](../Pqxdh/Security/ReadableHeadline.lean),
[`Session/ReadableHeadline.lean`](../Session/ReadableHeadline.lean),
[`Composition/ReadableHeadline.lean`](../Composition/ReadableHeadline.lean),
[`LibsignalCli/ReadableHeadlines.lean`](../LibsignalCli/ReadableHeadlines.lean), and
[`LibsignalCli/ConcreteBenchmark.lean`](../LibsignalCli/ConcreteBenchmark.lean)), explains its
side-conditions and reduction-overhead formulas, and evaluates the resulting Curve25519 numerical
regimes.

---

## 1. The Native Word-RAM Machine Model

The machine model lives in four files under [`MainSecurity/`](../MainSecurity/):

- **[`OracleWordRAM.lean`](../MainSecurity/OracleWordRAM.lean):** A unit-cost Word-RAM with `w`-bit
  words (`v < 2 ^ w`), a finite register file, indirect memory `Nat → Nat`, standard arithmetic and
  bitwise instructions, loads/stores, jumps/branches, uniform coin sampling (`rand` via `unifSpec`),
  oracle invocation (`query`), and `halt`. Arithmetic overflow, out-of-word addressing, or
  undecodable queries fault immediately. All headline theorems instantiate an empty macro table
  (`RAMMacros.none`), so every `macro` instruction faults and no hidden operations exist.
- **[`BitCodec.lean`](../MainSecurity/BitCodec.lean):** Self-delimiting boundary bit codecs
  (`BitCodec`, `LawfulBitCodec`) with canonical instances for base types, vectors, lists, products,
  sums, and query–answer sigma types. Values crossing the oracle or halt boundary are packed
  little-endian into `w`-bit words, charging `wordsFor w len = (len + w - 1) / w` time units for I/O.
- **[`RAMCore.lean`](../MainSecurity/RAMCore.lean):** Time-scaling constants (`ramTimeK = 2^16`,
  `ramQueryIOK = 1024`, `ramTime0 = 1024`), `RAMWordWindow`, `ramWireMax`, and `RAMWidthOK`.
- **[`RAMAdversaryNative.lean`](../MainSecurity/RAMAdversaryNative.lean):** Step-inductive resource
  enforcement, per-query answer-bit bounds (`ShortAnsAt`), and the adversary-class predicates
  (`GameAdvRAMWithinAt` for protocol games; `TargetRAMWithin` and `TargetRAMWithin2` for one-stage
  and two-stage primitive assumptions).

### Machine Parameters `(w, n, T_A, D_A, q, nAns)`

| Parameter | Formalization | Meaning |
|---|---|---|
| `w` | `RAMWordWindow w` (`64 ≤ w ≤ 192`) | Abstract word width in bits. Every register value, address, and buffer length must fit in `w` bits. |
| `n` | `AllQueriesFit n` + canonical wire buffer check | Wire-bit cap on every emitted game query. Primitive target classes (`TargetRAMWithin`, `TargetRAMWithin2`) omit this cap so reductions can chain oracle outputs freely. |
| `T_A` | `c.time ≤ T_A` checked before and after each step | Cumulative time budget: `1` unit per instruction plus `wordsFor w len` per word of query, answer, or halt I/O. |
| `D_A` | `ramProgramBits p + \|encode dOut\| ≤ D_A` | Self-delimiting binary description length of program `p` (4-bit opcodes plus self-delimiting registers, jump targets, and literals) plus default output `dOut`. Hardcoding `N` entries of `v` bits costs at least `N · v` bits. |
| `q` | `c.queries ≤ q` | Cap on non-coin oracle queries (`spec`). Coin draws (`rand`) are still charged to `T_A`. |
| `nAns` / `ansBudget` | `ShortAnsAt` / `eqOnAnsAt` | Per-query answer-bit allowance (`\|encode ⟨q, a⟩\| ≤ \|encode q\| + ansBudget q`). Halting and semantic agreement with the abstract `OracleComp` are required along every branch whose answers satisfy this bound. |

### Memory Model and Address-Bank Partitioning

Memory is a `Nat → Nat` map whose accessed addresses must fit in `w` bits and stay below an explicit
bank ceiling in protocol games, reserving disjoint scratch banks for multi-hop reductions:

- **Single bank (`< 2^(w - 4)`, 1/16 of address space):** Lemma 1 (`PqxdhKeyIndReadable`,
  `PqxdhAuthReadable`) and the binary CLI theorems (`CliSecureStandardModel`,
  `CliSecureRandomOracleHkdf`, benchmarks).
- **Double bank (`< 2 · 2^(w - 4)`, 1/8 of address space):** Lemma 3 (`ModelSecureStandardModelReadable`,
  `ModelSecureRandomOracleReadable`).
- **Quad bank (`< 4 · 2^(w - 4)`, 1/4 of address space):** Lemma 2 (`SessionSecureReadable`) and
  the intermediate handshake class `KeyIndMPrimRAMWithin`.
- **Unrestricted `w`-bit memory:** All primitive target assumption classes (`TargetRAMWithin`,
  `TargetRAMWithin2`).

---

## 2. Side-Conditions

1. **Word-width window (`64 ≤ w ≤ 192`, [`RAMCore.lean`](../MainSecurity/RAMCore.lean)):**
   - `64 ≤ w` ensures `2^(w - 2) ≥ 2^62 > 2^32`, so all 32-bit setup indices and ratchet counters
     fit in a single word.
   - `w ≤ 192` keeps compiled bit-trie and constant-materialization code sizes inside reduction
     advice budgets.
   - `w` is a parameter of the abstract Word-RAM cost model (not ARM64's register width); a wider
     Word-RAM simulates any narrower Word-RAM cleanly.

2. **Wire-bit bounds (`ramWireMin`, `authWireMin`, `ramWireMax`):**
   - `2^16` bits (`8 KiB`): minimum query wire cap for Lemma 1a, Lemmas 2–3, and the CLI theorems.
   - `authWireMin = 2^19` bits (`64 KiB`): minimum cap for Lemma 1b (`PqxdhAuthReadable`), whose
     first-message responses carry `PreKeyMsg` blobs up to `8,192` bytes.
   - `ramWireMax = 2^20` bits (`128 KiB`): upper wire cap imposed on **Lemma 1** and **Clause 2
     only** of Lemma 3 and the CLI theorems (where the PQXDH ROM reduction is invoked). **Lemma 2**
     and **Clause 1** carry no `n ≤ ramWireMax` cap.

3. **Addressability (`RAMWidthOK w (16 * addrBudget) nIO`):**
   Defined as `Nat.log 2 ((T + nIO + 1) * (w + 1)) + 1 ≤ w`, ensuring `w`-bit words can address every
   cell reachable within step budget `T` across all 16 banks plus boundary I/O `nIO`. Address
   budgets are split-aware (`min` of uniform and online/offline-split costs). At `deploymentSetup`
   (`N_id = 2^20`), `w ≥ 130` suffices at `q_total = 2^40` and `w ≥ 178` at `q_ro = 2^64` (hitting
   `w = 192` around `q_ro ≈ 2^71`–`2^72`).

4. **Non-uniform advice / description budgets (`D_A`, `ramLinkFactor`, `ramComposeD`):**
   `OracleWordRAM` has no call stack. Linking an adversary `A` of description `D_A` into a reduction
   statically stubs each `.query` site, scaling `A`'s description by at most
   `ramLinkFactor = 2^10` (`1,024`) plus a fixed reduction-code constant (with `ramComposeD = 2^20`
   for Lemma 1 driver glue). Flat linking keeps the exponent on `ramLinkFactor` at **`1`** across
   all composed stages in Lemma 3 and the CLI theorems.

| Constant | Value | Used By | Scope Covered |
|---|---:|---|---|
| `keyIndAdviceBudget` | `2^27` (`16 MiB`) | Lemma 1a (`KeyInd`) | 3 macro-free PQXDH `KeyInd` reductions |
| `modelAdviceBudget` | `2^28` (`32 MiB`) | Lemma 3a (standard model) | Multi-session `kindRed` reduction |
| `cliAdviceBudget` | `2^29` (`64 MiB`) | Theorem 2a (standard model) | Flat-linked 2-stage (`adapter + kindRed`) |
| `authAdviceBudget` | `2^30` (`128 MiB`) | Lemma 1b (`Auth`) | 7 macro-free PQXDH `Auth` reductions |
| `modelKeyIndPrimAdviceBudget` / `cliKeyIndPrimAdviceBudget` | `2^31` (`256 MiB`) | Lemma 3b & Theorem 2b | Flat-linked 3-stage (`adapter + kindRed + PQXDH`, exponent `1`) |
| `sessionAdviceBudget` | `2^33` (`1 GiB`) | Lemma 2, Lemma 3 & Theorems 2a–2b | Relocation across all 34 session reductions |

5. **Per-query answer budgets:**
   - **PQXDH primitive oracle (`primAnsBudget` in [`Pqxdh/Security/AbstractInSec.lean`](../Pqxdh/Security/AbstractInSec.lean)):**
     `2 * |encode q| + 2^18` on the 4 variable-length ops (`spqrInitSend`, `spqrInitRecv`,
     `aeadEnc`, `aeadDec`, under `SpqrOutBounded P`); `2^17` on fixed-size ops and challengers.
   - **Session primitive oracle (`sessPrimAnsBudget` in [`Session/AbstractInSec.lean`](../Session/AbstractInSec.lean)):**
     `|encode q| + 9 * ℓ + 2^18` on AES-CBC and wire encoding; `2^20` on SPQR negotiate/braid ops;
     `2^23` on SPQR chain-epoch ops; `2^17` on all other session ops.
   - **Combined multi-session primitive oracle (`mprimAnsBudget` in [`Composition/AbstractInSec.lean`](../Composition/AbstractInSec.lean)):**
     disjoint sum of `primAnsBudget` and `sessPrimAnsBudget ℓ`.
   - **Game-side answers (`sessionGameAnsBound ℓ qep n`):** `n + 18 * ℓ + 2^28 + 64 * (Nat.log 2 (qep + 1) + 1)`.

---

## 3. Step-Budget and Overhead Reference

Using [`RAMCore.lean`](../MainSecurity/RAMCore.lean) (`ramTimeK = 2^16`, `ramQueryIOK = 1024`,
`ramTime0 = 1024`) and [`RAMAdversaryNative.lean`](../MainSecurity/RAMAdversaryNative.lean)
(`linkOverhead q n = 1024 * ((q + 1) * (n + 1))`):

$$\mathrm{ramTime}(c, q, n) = 2^{16} \cdot c + 1024 \cdot (q + 1)(n + 1) + 1024.$$

| Budget Function | File | Formula |
|---|---|---|
| `pqxdhTimeH S b q_off T_A nIO` | [`Pqxdh/Security/AbstractInSec.lean`](../Pqxdh/Security/AbstractInSec.lean) | `T_A + 4 * ramTime c b.q_total nIO + linkOverhead b.q_total nIO + c * (nIO + 64)` where `c = min (stepCostBudgetRAM S b) (stepCostBudgetSplitRAM S b q_off)` (quadratic lead `2^16 + 64 * (8192 - 32) = 587,776 ≈ 2^19.16`; split cost is quadratic in online queries `M_on` and `O(M_off log M_off)` in offline RO queries). Two-stage `KemShCr` and `AeadCpa` receive `2 * T_H`. |
| `sessionTimeH ℓ qep q T_A n` | [`Session/AbstractInSec.lean`](../Session/AbstractInSec.lean) | `T_A + 8 * ramTime (sessionCostSum ℓ qep q) (q + 2) nIO + 8 * linkOverhead (q + 2) nIO + 2^17 * (8 * sessionCostSum ℓ qep q)`, with `nIO = sessionIOBound ℓ qep n`. |
| `modelTimeKi` / `modelTimeSess` | [`Composition/AbstractInSec.lean`](../Composition/AbstractInSec.lean) | `modelTimeKi = T_A + 4 * ramTime c qTot nIO + linkOverhead qTot nIO + 2^17 * c` (`qTot = b.q_total + qStart + qDR`, split-aware `c`); `modelTimeSess = sessionTimeH ℓ qep qInst modelTimeKi n` (`qInst = sup_{k < qStart} qs k`). |
| `cliKeygenTimeKi` / `cliKeygenTimeSess` | [`LibsignalCli/KeygenBudgets.lean`](../LibsignalCli/KeygenBudgets.lean), [`CliBudgetsCommon.lean`](../LibsignalCli/CliBudgetsCommon.lean) | Adapts `T_A` via `cliTimeAdapted = T_A + 4 * ramTime c_ad qTot nIO + linkOverhead qTot nIO + 2^17 * c_ad` (split-aware adapter cost `c_ad`), then applies `modelTimeKi` / `modelTimeSess`. Theorem 2b evaluates PQXDH primitives at `T_prim = 3 * pqxdhTimeH S b_ki b_ki.q_ro T_ki (n + 2^18)`. |

---

## 4. Concrete `(t, ε) → (t', ε')` Bounds and Attack-Based Disproofs

Each computational security theorem has the concrete-security shape:

$$\mathrm{Adv}_{\mathrm{proto}}(A) \;\le\; \sum_i c_i \cdot \mathrm{InSec}_{X_i}\!\bigl(T_i(t'),\, D_i(d'),\, Q_i(q')\bigr) \;+\; \mathrm{stat}(S, q', \delta_{\mathrm{kem}}, \delta_{\mathrm{spqr}})$$

for every admissible Word-RAM adversary $A$ running within time $t'$, description $d'$, and query
profile $q'$.

- **Forward instantiation:** Assuming concrete hardness $\mathrm{InSec}_{X_i}(T_i, D_i, Q_i) \le \varepsilon_i$
  for each primitive yields $\mathrm{Adv}_{\mathrm{proto}}(A) \le \varepsilon' := \sum_i c_i \varepsilon_i + \mathrm{stat}$
  by monotonicity. [`LibsignalCli/ConcreteBenchmark.lean`](../LibsignalCli/ConcreteBenchmark.lean)
  packages this at `T_A = 2^64, w = 128, D_A = 2^32, ∀ ℓ ≤ 1024`, and
  [`LibsignalCli/ConcreteProfiles.lean`](../LibsignalCli/ConcreteProfiles.lean) provides the
  general parametric constructors.
- **Contrapositive refutation:** Any admissible Word-RAM attack achieving advantage $> \varepsilon'$
  refutes at least one concrete primitive assumption — or exploits one of the explicit caveats:
  shared lazy RO soundness in Clause 2 ([`DEV-CLI16`](../../docs/DEVIATIONS.md#dev-cli16)),
  `SampleNTT` divergence ([`DEV-CLI22`](../../docs/DEVIATIONS.md#dev-cli22)), Kyber-1024 `CBD_2`
  noise idealization ([`DEV-PQ21`](../../docs/DEVIATIONS.md#dev-pq21)), or the `≤ 2^-255`
  Kyber-1024 public-key collision premise.

### Curve25519 Numerical Regimes

Because `isValidDhTripleRef` checks unclamped prime-order-`ℓ` subgroup membership, the best-known
generic attack estimate for `GapDhWithSign` on Curve25519 ($p_{\mathrm{sub}} \approx 2^{252}$) is:
- **Uniform Pollard's rho:** $\varepsilon_{\mathrm{rho}}(T, q_{\mathrm{ddh}}) \approx (T^2 + q_{\mathrm{ddh}}) / 2^{252}$.
- **Non-uniform Corrigan-Gibbs & Kogan (EUROCRYPT 2018):**
  $\varepsilon_{\mathrm{CGK}}(S, T, q_{\mathrm{ddh}}) \approx (S \cdot T^2 + T^2 + q_{\mathrm{ddh}}) / 2^{252}$,
  where $S = D_H / 256$ counts 256-bit group elements stored in advice (or $S = D_H$ conservatively).
  Because compiled reduction advice starts at `2^27`–`2^33` bits, non-uniform margins are tighter
  than uniform Pollard-rho margins (see [`REVIEW_GUIDE.md`](../REVIEW_GUIDE.md#2-verified-concrete-regimes)
  for CGK margins on the benchmark and concrete profiles).

Evaluating the step formulas conservatively at **1 Word-RAM step = 1 Curve25519 group operation**
(`n = 2^16`, `ℓ = 1024` for CLI; uniform Pollard-rho column shown):

| Regime (Setup & Query Profile) | `T_A` | `w_min` (`≤ 192`) | L1 `T_H` / CLI `T_prim` | Active `c_3` | Gap-DH Term (L1 / CLI Cl. 2) | Verdict |
|---|---:|---:|---|---:|---|---|
| **Concrete Benchmark** (`N_id = 1024`, `q_on = 256, q_ro = 1024`, `qStart = 16, qs = 64, qep = 16`) | `2^64` | `128` | — / `2^65.59` | `2^19.34` | — / **`2^-101.48`** (`2^-59.48` CGK raw) | **Strictly non-vacuous (`≪ 1`)** |
| **Team moderate** (`N_id = 2^10`, `q_on = 2^14`, `q_ro = 2^20`; CLI: `qStart = 2^10, qInst = 2^8, qep = 16`) | `2^60` | `89` | `2^67.35` / `2^69.55` | `2^29.67` | **`2^-87.63`** / **`2^-81.95`** | **Strictly non-vacuous (`≪ 1`)** |
| **`deploymentSetup` moderate split** (`N_id = 2^20`, `q_on = 2^18`, `q_ro = 2^24`; CLI: `qStart = 2^12, qInst = 2^8, qep = 32`) | `2^60` | `98` | `2^75.34` / `2^77.17` | `2^39.00` | **`2^-62.32`** / **`2^-57.57`** | **Strictly non-vacuous (`≪ 1`)** |
| **`deploymentSetup` moderate unsplit** (`q_on = q_ro = q_total = 2^22`; CLI: `qStart = 2^14, qInst = 2^8, qep = 32`) | `2^60` | `94` | `2^82.49` / `2^84.21` | `2^46.32` | **`2^-40.69`** / **`2^-36.24`** | **Strictly non-vacuous (`≪ 1`)** |
| **`deploymentSetup` moderate unsplit** (`q_on = q_ro = q_total = 2^24`) | `2^60` | `98` | `2^86.49` / — | `2^50.09` | **`2^-28.93`** (L1) | **Strictly non-vacuous (`≪ 1`)** |
| **`deploymentSetup` offline-heavy** (`q_on = 2^20`, `q_ro = 2^40`) | `2^60` | `130` | `2^92.17` / — | `2^43.00` | **`2^-24.66`** (L1) | **Non-vacuous via split `pqxdhTimeH`** |
| **`deploymentSetup` high online+offline** (`q_on = q_ro = q_total = 2^40`; CLI: `qStart = 2^20, qInst = 2^10, qep = 1024`) | `2^60` | `130` | `2^118.34` / `2^119.92` | `2^60.09` | **`2^+44.76`** / **`2^+48.93`** | **Vacuous (`> 1`)** |
| **`deploymentSetup` offline-heavy `2^64`** (`q_on = 2^20`, `q_ro = 2^64`; CLI: `qStart = 2^14, qInst = 2^8, qep = 32`) | `2^64` | `178` | `2^116.17` / `2^117.80` | `2^43.00` | **`2^+23.34`** / **`2^+27.67`** | **Vacuous (`> 1`)** |

Two points apply to every concrete summary:

1. **Moderate vs. extreme query regimes:** Concrete non-vacuous Curve25519 margins hold in
   moderate query regimes (`q_on, q_total ≤ 2^22`–`2^24` with `T_A ≤ 2^60`, offline-heavy
   `q_on ≤ 2^20, q_ro ≤ 2^40`, or the `T_A = 2^64` benchmark at `N_id = 1024`). At extreme
   `q = 2^40` or `2^64` deployment scale, the quadratic reduction polynomial plus Word-RAM overhead
   (`≈ 2^19.17`) pushes `T_H` to `2^116`–`2^118`, so those regimes remain asymptotic/qualitative.
2. **Protocol-inherent 8-byte wire-MAC floor:** Signal's truncated 8-byte HMAC-SHA256 tag imposes an
   irreducible authenticity floor scaling as `~ q / 2^64` (per-session `(92 * qep + 96) * q / 2^64`,
   [`DEV-C14`](../../docs/DEVIATIONS.md#dev-c14)). All wire slots are hoisted into one multi-slot
   `InSecMultiWireOtcca` game per session ([`Session/MultiWireDefs.lean`](../Session/MultiWireDefs.lean),
   [`DEV-LS31`](../../docs/DEVIATIONS.md#dev-ls31)), avoiding a per-slot `2 * (2 * qR + 25001)`
   multiplier.

---

## 5. Non-Vacuity Witnesses and Further Reading

- Machine-checked non-vacuity and inhabitedness witnesses (every `InSec* ≤ 1`, inhabited at
  `16 ≤ T, 256 ≤ D`, answer-inspecting `GameAdvRAMWithin` programs, and shared-RO consistency):
  [`Computational/Proofs/WordRAM/Abstract/NonVacuityWitness.lean`](../../Proofs/WordRAM/Abstract/NonVacuityWitness.lean).
- Specification map & reviewer checklist: [`Computational/Specifications/README.md`](../README.md),
  [`Computational/Specifications/REVIEW_GUIDE.md`](../REVIEW_GUIDE.md).
- Theorem walkthrough, trusted base, and deviations:
  [`READING_THE_THEOREMS.md`](../../docs/READING_THE_THEOREMS.md),
  [`TRUSTED_BASE.md`](../../docs/TRUSTED_BASE.md),
  [`DEVIATIONS.md`](../../docs/DEVIATIONS.md).
