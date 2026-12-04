# Word-RAM Complexity Model & Concrete-Security Guide

This guide explains the native Word-RAM adversary model used by all promoted computational security
headlines ([`Pqxdh/Security/HeadlineClean.lean`](../Pqxdh/Security/HeadlineClean.lean),
[`Session/HeadlineClean.lean`](../Session/HeadlineClean.lean),
[`Composition/HeadlineClean.lean`](../Composition/HeadlineClean.lean),
[`LibsignalCli/HeadlineClean.lean`](../LibsignalCli/HeadlineClean.lean), and
[`LibsignalCli/ConcreteProfiles.lean`](../LibsignalCli/ConcreteProfiles.lean)), documents every
machine side-condition and overhead formula on `HEAD`, and explains how the reduction-free `InSec*`
theorems instantiate into concrete `(t, ε) → (t', ε')` bounds and attack-based refutations.

---

## 1. The Native Word-RAM Machine Model

The concrete machine model lives in four files under [`MainSecurity/`](../MainSecurity/):

- **[`OracleWordRAM.lean`](../MainSecurity/OracleWordRAM.lean):** A unit-cost Word-RAM with `w`-bit
  words (`Fits w v := v < 2 ^ w`), a finite register file `Fin r`, indirect memory `Nat → Nat`,
  standard arithmetic/bitwise ops (`RAMBinOp`), `load`/`store`, jumps/branches (`RAMCond`), uniform
  sampling `rand` (calling `unifSpec`), oracle invocation `query` (calling `spec`), and `halt`.
  Arithmetic overflow, out-of-word addressing, or undecodable queries fault immediately (`ramStep`).
  Promoted headlines always fix the macro table to empty (`RAMMacros.none`), so every `macro`
  instruction faults — no hidden oracles or custom operations exist.
- **[`BitCodec.lean`](../MainSecurity/BitCodec.lean):** Self-delimiting boundary bit codecs
  (`BitCodec`, `LawfulBitCodec`) with `14` canonical instances (`Unit`, `Bool`, `Nat`, `Fin`,
  `BitVec`, `UInt8`, `Option`, `Prod`, `Sum`, `List`, `List.Vector`, and query–answer sigma types).
  Values crossing the oracle or halt boundary are packed little-endian into `w`-bit words
  (`packBits` / `unpackWords`), charging `wordsFor w len = (len + w - 1) / w` time units for I/O.
- **[`RAMCore.lean`](../MainSecurity/RAMCore.lean):** Shared time-scaling constants (`ramTimeK`,
  `ramQueryIOK`, `ramTime0`, `ramTime`), `RAMWordWindow`, `ramWireMax`, and `RAMWidthOK`.
- **[`RAMAdversaryNative.lean`](../MainSecurity/RAMAdversaryNative.lean):** Step-inductive resource
  enforcement (`ramStepWithin`, `ramQueryPreOK`, `ramRunHaltsAt`, `RAMPhaseHaltsStepAt`), per-query
  answer-bounded equivalence (`ShortAnsAt`, `eqOnAnsAt`), and the adversary membership predicates
  (`GameAdvRAMWithinAt`, `GameAdvRAMWithinAns`, `GameAdvRAMWithin`, `TargetRAMWithin`,
  `TargetRAMWithin2`).

### Exact Meaning of Every Machine Parameter `(w, n, T_A, D_A, q, nAns)`

| Parameter | Formal Definition | Meaning |
|---|---|---|
| `w` | `RAMWordWindow w` (`64 ≤ w ≤ 192`) | Abstract word width in bits. Every register value, address, and buffer length must satisfy `Fits w v` (`v < 2 ^ w`). |
| `n` | `AllQueriesFit n` + `ramCanonQueriesAt` | Wire-bit cap on every emitted game query (both abstractly and in the raw `.query` memory buffer). Target assumption classes (`TargetRAMWithin`, `TargetRAMWithin2`) omit `AllQueriesFit` so reductions can chain oracle outputs without an artificial cap. |
| `T_A` | `ramStepWithin` / `ramRunHaltsAt` (`c.time ≤ T_A`) | Cumulative time budget: `1` unit per instruction plus `wordsFor w len` per word of oracle query, oracle answer, or halt output I/O, checked before and after every step. |
| `D_A` | `ramProgramBits p + \|encode dOut\| ≤ D_A` | Self-delimiting binary description length of the program `p` (4-bit opcodes + self-delimiting registers, jump targets, and literals via `natFieldBits`) plus default output `dOut`. Any hardcoded table of `N` entries of `v` bits costs at least `N · v` bits. |
| `q` | `ramQueryPreOK` (`c.queries ≤ q`) | Cap on non-coin oracle queries (`spec`). Coin draws (`unifSpec` via `rand`) are still charged to `T_A`. |
| `nAns` / `ansBudget` | `ShortAnsAt spec ansBudget q a`, `eqOnAnsAt` | Per-query answer-bit allowance: `\|encode ⟨q, a⟩\| ≤ \|encode q\| + ansBudget q`. Halting and semantic equivalence (`evalOracleRAM` = abstract `OracleComp`) are required along every branch whose oracle answers satisfy `ShortAnsAt`. |

### Memory Model & Address-Bank Partitioning

Memory is an unbounded `Nat → Nat` map whose accessed addresses must fit `w` bits (`Fits w a`) and
stay within an explicit bank ceiling `addrBound` in `GameAdvRAMWithinAt`:

- **Lowest bank (`< 2 ^ (w - 4)`, 1/16th of the `w`-bit space):** `GameAdvRAMWithinAns` /
  `GameAdvRAMWithin` — used by Lemma 1 (`PqxdhKeyIndSecureAt`, `PqxdhAuth1KeySecureAt`) and
  the Main CLI theorem (`CliRunnerSecure`). Leaves `15` disjoint `2 ^ (w - 4)`-word
  banks for multi-hop reductions.
- **Lower 2 banks (`< 2 * 2 ^ (w - 4)`, 1/8th of the `w`-bit space):** used by Lemma 3
  (`ModelSecureAt`, [`Composition/HeadlineClean.lean`](../Composition/HeadlineClean.lean)).
- **Lower 4 banks (`< 4 * 2 ^ (w - 4)`, 1/4th of the `w`-bit space):** used by Lemma 2
  (`SessionSecureAt`, [`Session/HeadlineClean.lean`](../Session/HeadlineClean.lean))
  and intermediate `KeyIndMPrimRAMWithin`
  ([`Composition/AbstractInSec.lean`](../Composition/AbstractInSec.lean)).
- **Unrestricted `w`-bit space (`fun _ => True`):** target assumption classes `TargetRAMWithin` /
  `TargetRAMWithin2`.

---

## 2. Word-RAM Side-Conditions Explained

1. **Word-width window `RAMWordWindow w` (`64 ≤ w ≤ 192`, [`RAMCore.lean:81`](../MainSecurity/RAMCore.lean)):**
   - *Lower bound (`64 ≤ w`):* guarantees `2 ^ (w - 2) ≥ 2 ^ 62 > 2 ^ 32`, so every 32-bit setup
     index (`SetupFits32`) and Double Ratchet / SPQR counter (`2 * (q + 1) + 25002 < 2 ^ 32`) fits
     cleanly in a single word.
   - *Upper bound (`w ≤ 192`):* keeps bit-trie and constant-materialization code sizes inside
     compiled reduction description budgets.
   - *Model parameter, not hardware:* `w` parameterizes the abstract Word-RAM cost model (not
     ARM64's 64-bit register width); a wider-word RAM simulates any narrower-word RAM cleanly.

2. **Wire bounds (`ramWireMin`, `authWireMin`, `ramWireMax`):**
   - `ramWireMin = sessionWireMin = modelWireMin = cliWireMin = 2 ^ 16` (`65,536` bits = `8 KiB`):
     minimum query wire cap covering fixed-size primitive challenges and honest PQXDH wire messages.
   - `authWireMin = 2 ^ 19` (`524,288` bits = `64 KiB`): required by Lemma 1b
     (`PqxdhAuth1KeySecureAt`) because `Auth` first-message responses carry `PreKeyMsg` blobs up
     to `authMaxWireLen = 8,192` bytes.
   - `ramWireMax = 2 ^ 20` (`1,048,576` bits = `128 KiB`, [`RAMCore.lean:91`](../MainSecurity/RAMCore.lean)):
     imposed on **Lemma 1** and **Clause 2 only** of Lemma 3 and the Main CLI theorem (where the
     PQXDH ROM reduction is invoked). **Lemma 2** and **Clause 1** of Lemma 3 and the Main CLI
     theorem carry **no** `n ≤ ramWireMax` cap.

3. **Transdichotomous addressability `RAMWidthOK w (16 * *AddrBudget ...) nIO` ([`RAMCore.lean:95`](../MainSecurity/RAMCore.lean)):**
   - Defined as `Nat.log 2 ((T + nIO + 1) * (w + 1)) + 1 ≤ w`: ensures `w`-bit words can address
     every memory cell reachable within step budget `T` across all `16` address banks (hence the
     `16 *` factor) plus boundary I/O `nIO`.
   - *Split-aware address budgets:* `pqxdhAddrBudget`,
     `modelAddrBudget`, and `cliAddrBudget` use split-aware step budgets (`min(unif, split)`). At
     `deploymentSetup` (`N_id = 2^20`), `w ≥ 130` suffices at `q_total = 2^40` and `w ≥ 178` at
     `q_ro = 2^64` (hitting `w = 192` around `q_ro ≈ 2^71`–`2^72`).

4. **Non-uniform advice / description budgets (`D_A`, `ramLinkFactor`, `ramComposeD`, `Fits w ...`):**
   - `OracleWordRAM` is **call-free** (no call stack). Linking an inner adversary `A` of description
     `D_A` into a reduction statically stubs each `.query` site with a return-index dispatch,
     scaling `A`'s description by at most `ramLinkFactor = 2 ^ 10` (`1,024`) plus
     `ramComposeD = 2 ^ 20` (for single-hop Lemma 1 driver/capper glue; folded into `D_*` on
     multi-hop headlines). Flat linking (`FlatCliModelInst`) keeps the exponent on `ramLinkFactor`
     at **`1`** across all composed stages in Lemma 3 and the Main CLI theorem.
   - Lemma 1 & Lemma 2 require `Fits w D_A`; Lemma 3 requires `Fits w (ramLinkFactor * D_A + D_comp)`;
     Main CLI requires `Fits w (ramLinkFactor * D_A + D_cli)`.

| Constant | Value | Used By | Scope Covered |
|---|---:|---|---|
| `keyIndAdviceBudget` | `2 ^ 27` (`16 MiB`) | Lemma 1a (`PqxdhKeyIndSecure`) | 3 macro-free PQXDH `KeyInd` reductions |
| `modelAdviceBudget` | `2 ^ 28` (`32 MiB`) | Lemma 3 Clause 1 (`ModelSecure`) | Multi-session `kindRed` composition reduction |
| `cliAdviceBudget` | `2 ^ 29` (`64 MiB`) | Main CLI Clause 1 (`CliBinaryCorrectAndSecure`) | Flat-linked 2-stage (`adapter + kindRed`) |
| `authAdviceBudget` | `2 ^ 30` (`128 MiB`) | Lemma 1b (`PqxdhAuth1KeySecure`) | 7 macro-free PQXDH `Auth` reductions |
| `modelKeyIndPrimAdviceBudget` / `cliKeyIndPrimAdviceBudget` | `2 ^ 31` (`256 MiB`) | Lemma 3 & Main CLI Clause 2 | Flat-linked 3-stage (`adapter + kindRed + PQXDH`, flat `ramLinkFactor` exponent `1`) |
| `sessionAdviceBudget` | `2 ^ 33` (`1 GiB`) | Lemma 2, Lemma 3 & Main CLI session terms | Site-aware relocation across all `34` Session reductions (`≤ 8` stages + glue) |

5. **Per-query answer budgets:**

| Budget Definition | Where Defined | Formula & Purpose |
|---|---|---|
| `primAnsBudget q` | [`Pqxdh/Security/AbstractInSec.lean`](../Pqxdh/Security/AbstractInSec.lean) | `2 * \|encode q\| + 2 ^ 18` on the 4 variable-length `PrimQuery` ops (`spqrInitSend`, `spqrInitRecv`, `aeadEnc`, `aeadDec`, under `SpqrOutBounded P`); `2 ^ 17` on all 15 fixed-size ops and challenger specs (`sigAndDdhAnsBudget`, `prfMsgKeysAnsBudget`, `prfHmacAnsBudget`, `keyIndAnsBudget`). |
| `sessPrimAnsBudget ℓ q` | [`Session/AbstractInSec.lean`](../Session/AbstractInSec.lean) | `\|encode q\| + 9 * ℓ + 2 ^ 18` on `aes256CbcEnc`/`aes256CbcDec`/`signalMsgEncode` (matching `wireAnsBudget ℓ` on `WireGA ℓ`); `2 ^ 20` on `spqrNegotiateInit`/`spqrBraidSend`/`spqrBraidRecv`; `2 ^ 23` on `spqrChainFromVn`/`spqrChainAddEpoch`; `2 ^ 17` on all other `SessOp`s. |
| `mprimAnsBudget ℓ` | [`Composition/AbstractInSec.lean`](../Composition/AbstractInSec.lean) | `ansBudgetSum primAnsBudget (sessPrimAnsBudget ℓ)` on the combined primitive oracle `MPrimGA ℓ Pt`. |
| `sessionGameAnsBound ℓ qep n` | [`Session/AbstractInSec.lean`](../Session/AbstractInSec.lean) | `n + 18 * ℓ + 2 ^ 28 + 64 * (Nat.log 2 (qep + 1) + 1)`: per-query game-side answer allowance for Lemmas 2–3 and Main CLI (`sessGameAnsBudget`, `modelGameAnsBudget`, `cliGameAnsBudget`). |

---

## 3. Step-Budget & Overhead Reference Table

All primitive scaling constants come from [`RAMCore.lean`](../MainSecurity/RAMCore.lean)
(`ramTimeK = 2 ^ 16`, `ramQueryIOK = 1024`, `ramTime0 = 1024`) and
[`RAMAdversaryNative.lean`](../MainSecurity/RAMAdversaryNative.lean)
(`linkOverhead q n = 1024 * ((q + 1) * (n + 1))`), combined via:

$$\mathrm{ramTime}(c, q, n) = 2^{16} \cdot c + 1024 \cdot (q + 1)(n + 1) + 1024.$$

| Budget Function | File | Exact Formula on `HEAD` |
|---|---|---|
| `pqxdhTimeH S b q_off T_A nIO` | [`Pqxdh/Security/AbstractInSec.lean`](../Pqxdh/Security/AbstractInSec.lean) | `T_A + 4 * ramTime c b.q_total nIO + linkOverhead b.q_total nIO + c * (nIO + 64)` where `c = min (stepCostBudgetRAM S b) (stepCostBudgetSplitRAM S b q_off)` (quadratic lead `2^16 + 64 * (8192 - 32) = 587,776 ≈ 2^19.16`; `stepCostBudgetSplitRAM` is quadratic in `M_on` and `O(M_off log M_off)` in offline RO queries). Two-stage `InSecKemShCr` / `InSecAeadCpa` receive `2 * T`. |
| `sessionTimeH ℓ qep q T_A n` | [`Session/AbstractInSec.lean`](../Session/AbstractInSec.lean) | `T_A + 8 * ramTime (sessionCostSum ℓ qep q) (q + 2) nIO + 8 * linkOverhead (q + 2) nIO + 2 ^ 17 * (8 * sessionCostSum ℓ qep q)`, with `nIO = sessionIOBound ℓ qep n`. |
| `modelTimeKi S ℓ qep b qStart qs T_A n` | [`Composition/AbstractInSec.lean`](../Composition/AbstractInSec.lean) | `T_A + 4 * ramTime c qTot nIO + linkOverhead qTot nIO + 2 ^ 17 * c` where `qTot = b.q_total + qStart + qDR`, `c = min (bhE2ECostBudget …) (bhE2ECostBudgetByKindN …)`, `nIO = sessionIOBound ℓ qep n`. |
| `modelTimeSess S ℓ qep b qStart qs T_A n` | [`Composition/AbstractInSec.lean`](../Composition/AbstractInSec.lean) | `sessionTimeH ℓ qep qInst (modelTimeKi S ℓ qep b qStart qs T_A n) n` where `qInst = sup_{k < qStart} qs k`. |
| `cliTimeAdapted` / `cliTimeKi` / `cliTimeSess` | [`LibsignalCli/CliBudgets.lean`](../LibsignalCli/CliBudgets.lean) | `cliTimeAdapted = T_A + 4 * ramTime c_ad qTot nIO + linkOverhead qTot nIO + 2 ^ 17 * c_ad` (`c_ad = min (bhAdapterCostBudget …) (bhAdapterCostBudgetByKind …)`); `cliTimeKi := modelTimeKi … cliTimeAdapted`; `cliTimeSess := modelTimeSess … cliTimeAdapted`. Clause 2 evaluates PQXDH primitives at `T_prim = 3 * pqxdhTimeH S b_ki b_ki.q_ro T_ki (n + 2 ^ 18)`. |

---

## 4. Concrete `(t, ε) → (t', ε')` Bounds and Attack-Based Disproofs

Every promoted abstract Word-RAM theorem already has the concrete-security shape:

$$\mathrm{Adv}_{\mathrm{proto}}(A) \;\le\; \sum_i c_i \cdot \mathrm{InSec}_{X_i}\!\bigl(T_i(t'),\, D_i(d'),\, Q_i(q')\bigr) \;+\; \mathrm{stat}(S, q', \delta_{\mathrm{kem}})$$

for every admissible Word-RAM adversary $A$ running in time $\le t'$, description $\le d'$, and
query profile $\le q'$.

- **Forward instantiation (`(t, ε) → (t', ε')`):** Assuming concrete hardness bounds
  $\forall i,\; \mathrm{InSec}_{X_i}(t_i, d_i, q_i) \le \varepsilon_i$ at the explicit derived
  budgets $(t_i, d_i, q_i) = (T_i(t'), D_i(d'), Q_i(q'))$ immediately implies
  $\mathrm{Adv}_{\mathrm{proto}}(A) \le \varepsilon' := \sum_i c_i \varepsilon_i + \mathrm{stat}$
  by pure monotonicity. For example, in Lemma 1a (`PqxdhKeyIndSecure`), fixing `(S, b, w, n, t', d')`
  determines `t_H = pqxdhTimeH S b b.q_ro t' (n + 2^18)` and `d_H = 2^10 * d' + 2^27 + 2^20`, so
  bounding `(InSecGapSig, InSecKemShCr at 2 * t_H, InSecGapDh)` by `(ε_Sig, ε_ShCr, ε_GapDH)`
  immediately caps `KeyInd1KeyRoAdvantage` by `c_1 ε_Sig + c_2 ε_ShCr + c_3 ε_GapDH + coll + 2 N_send N_spk δ_kem`.
  *(Packaged directly as named concrete `(t, ε) → (t', ε')` and contrapositive refutation theorems in
  [`LibsignalCli/ConcreteProfiles.lean`](../LibsignalCli/ConcreteProfiles.lean) and
  [`Computational/Proofs/WordRAM/Abstract/{CleanHeadlineProofs,FullConcreteProofs}.lean`](../../Proofs/WordRAM/Abstract/).)*
- **Contrapositive refutation contract (attack-based disproof):** Any admissible Word-RAM attack $A$
  running in time $\le t'$ (within the wire, advice, and query bounds) that achieves advantage
  $> \varepsilon'$ **refutes** at least one concrete $(t_i, \varepsilon_i)$ assumption — or exploits
  one of the explicitly documented caveats:
  1. [`DEV-CLI16`](../../docs/DEVIATIONS.md#dev-cli16) (`ε_ro` in Clause 2's shared lazy RO
     `KeyIndRoSoundMPrimAt`; Clause 1 is unaffected),
  2. [`DEV-CLI22`](../../docs/DEVIATIONS.md#dev-cli22) (`SampleNTT` non-terminating seeds in
     `CliReachesSampleNttStuck`),
  3. [`DEV-PQ21`](../../docs/DEVIATIONS.md#dev-pq21) (`KyberNoiseGap ε` for Kyber-1024
     `δ_kem = ε + 2^-112`), or
  4. `_hKemColl` (the `≤ 2^-255` Kyber-1024 public-key collision hypothesis).

### Honest Numerical Regimes on `HEAD` (Curve25519 Best-Known-Attack Check)

Because `isValidDhTripleRef` checks unclamped prime-order-`ℓ` subgroup membership (without a
clamped-image DDH leak), the conjectured best-known-attack hardness estimate for
`GapDhWithSign` on Curve25519 ($p_{\mathrm{sub}} \approx 2^{252}$) is **uniform Pollard's rho**
$\varepsilon_{\mathrm{rho}}(T, q_{\mathrm{ddh}}) \approx (T^2 + q_{\mathrm{ddh}}) / 2^{252}$,
and for **non-uniform advice $D_H$** is the **Corrigan-Gibbs & Kogan (EUROCRYPT 2018)**
time–space preprocessing bound
$\varepsilon_{\mathrm{CGK}}(S, T, q_{\mathrm{ddh}}) \approx (S \cdot T^2 + T^2 + q_{\mathrm{ddh}}) / 2^{252}$
(with $S = D_H / 256$ group elements, or conservatively $S = D_H$ raw bits; note that `D_H` starts
at `2^27`–`2^33` bits from reduction advice alone, multiplying the uniform estimate by `≥ 2^19`–`2^25`
at `S = D_H / 256` and tightening non-uniform margins accordingly — see
[`REVIEW_GUIDE.md`](../REVIEW_GUIDE.md#2-verified-concrete-t-ε--t-ε--contrapositive-refutation-table)).
Conservatively treating **1 Word-RAM step = 1 Curve25519 group operation** (evaluated directly from
`HEAD`'s formulas at `n = 2^16`, `ℓ = 1024` for CLI; uniform Pollard-rho column shown below):

| Regime (Setup & Query Profile) | `T_A` | `w_min` (`≤ 192`) | L1 `T_H` / CLI `T_prim` (Word-RAM steps) | Active `c_3` | Gap-DH Term (L1 / CLI Clause 2) | Verdict |
|---|---:|---:|---|---:|---|---|
| **Team moderate** (`N_id = 2^10`, `q_on = 2^14`, `q_ro = 2^20`; CLI: `qStart = 2^10, qInst = 2^8, qep = 16`) | `2^60` | `89` | `2^67.35` / `2^69.55` | `2^29.67` | **`2^-87.63`** / **`2^-81.95`** | **Strictly non-vacuous (`≪ 1`)** |
| **`deploymentSetup` moderate split** (`N_id = 2^20`, `q_on = 2^18`, `q_ro = 2^24`; CLI: `qStart = 2^12, qInst = 2^8, qep = 32`) | `2^60` | `98` | `2^75.34` / `2^77.17` | `2^39.00` | **`2^-62.32`** / **`2^-57.57`** | **Strictly non-vacuous (`≪ 1`)** |
| **`deploymentSetup` moderate unsplit** (`q_on = q_ro = q_total = 2^22`; CLI: `qStart = 2^14, qInst = 2^8, qep = 32`) | `2^60` | `94` | `2^82.49` / `2^84.21` | `2^46.32` | **`2^-40.69`** / **`2^-36.24`** | **Strictly non-vacuous (`≪ 1`)** |
| **`deploymentSetup` moderate unsplit** (`q_on = q_ro = q_total = 2^24`) | `2^60` | `98` | `2^86.49` / — | `2^50.09` | **`2^-28.93`** (L1) | **Strictly non-vacuous (`≪ 1`)** |
| **`deploymentSetup` offline-heavy** (`q_on = 2^20`, `q_ro = 2^40`) | `2^60` | `130` | `2^92.17` / — | `2^43.00` | **`2^-24.66`** (L1) | **Non-vacuous via split `pqxdhTimeH`** |
| **`deploymentSetup` high online+offline** (`q_on = q_ro = q_total = 2^40`; CLI: `qStart = 2^20, qInst = 2^10, qep = 1024`) | `2^60` | `130` | `2^118.34` / `2^119.92` | `2^60.09` | **`2^+44.76`** / **`2^+48.93`** | **Vacuous (`> 1`)** |
| **`deploymentSetup` offline-heavy `2^64`** (`q_on = 2^20`, `q_ro = 2^64`; CLI: `qStart = 2^14, qInst = 2^8, qep = 32`) | `2^64` | `178` | `2^116.17` / `2^117.80` | `2^43.00` | **`2^+23.34`** / **`2^+27.67`** | **Vacuous in Word-RAM steps (`> 1`)** |

Two qualifications apply to every concrete summary:

1. **Why full `deploymentSetup` at `q_total = 2^40` (or `2^64`) is vacuous under Curve25519
   Pollard-rho:** Even in abstract step units (`stepCostBudgetRAM ≈ 2^99.17` at `q_total = 2^40`, or
   `~2^96.00` before the `authMaxWireLen = 8192` lead term was added), `c_3 · c^2 / 2^252 > 1`
   (`2^+6.42`), and multiplying by Word-RAM's `4 * ramTimeK + nIO + 64 ≈ 2^19.17` overhead factor
   raises `T_H` to `2^118.34` (`2^+44.76 > 1`). Concrete non-vacuous Curve25519 margins on `HEAD`
   therefore hold in the **moderate query regimes** (`q_on, q_total ≤ 2^22`–`2^24` with `T_A ≤ 2^60`,
   or offline-heavy `q_on ≤ 2^20, q_ro ≤ 2^40`), while full `2^40`/`2^64` deployment scale remains
   qualitative/asymptotic.
2. **Protocol-inherent 8-byte wire-MAC floor & hoisted `InSecMultiWireOtcca`:** Signal's
   wire format truncates HMAC-SHA256 tags to `8` bytes (`64` bits), imposing an irreducible
   authenticity floor scaling as `~ q / 2^64` (per-session `(92 * qep + 96) * q / 2^64` in
   [`DEV-C14`](../../docs/DEVIATIONS.md#dev-c14), e.g. `2^-35.39` in the team CLI regime and
   `2^-30.43` in the moderate deployment CLI regime above). All wire slots are hoisted into a
   single multi-slot `InSecMultiWireOtcca` game per session
   ([`Session/MultiWireDefs.lean`](../Session/MultiWireDefs.lean),
   [`DEV-LS31`](../../docs/DEVIATIONS.md#dev-ls31)), avoiding a per-slot `2 * (2 * qR + 25001)`
   multiplier.

---

## 5. Companion Non-Vacuity & Further Reading

- Machine-checked non-vacuity and inhabitedness witnesses (every `InSec* ≤ 1`, inhabited at
  `16 ≤ T, 256 ≤ D`, plus 1- and 2-query answer-inspecting `GameAdvRAMWithin` programs and shared-RO
  consistency tests):
  [`Computational/Proofs/WordRAM/Abstract/NonVacuityWitness.lean`](../../Proofs/WordRAM/Abstract/NonVacuityWitness.lean).
- Top-down specification reader's map & closure partition:
  [`Computational/Specifications/README.md`](../README.md) and
  [`Computational/Specifications/REVIEW_GUIDE.md`](../REVIEW_GUIDE.md).
- Concrete-security notation walkthrough & trusted-base / deviation catalogues:
  [`READING_THE_THEOREMS.md`](../../docs/READING_THE_THEOREMS.md),
  [`TRUSTED_BASE.md`](../../docs/TRUSTED_BASE.md), [`DEVIATIONS.md`](../../docs/DEVIATIONS.md).
