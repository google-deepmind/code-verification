# Reading the Theorems as a Cryptographer

This guide translates the ten computational theorems in
[`Computational/Theorems/Lemmas.lean`](../Theorems/Lemmas.lean) and
[`Computational/Theorems/Main.lean`](../Theorems/Main.lean) into standard Katz–Lindell and
Bellare–Rogaway concrete-security notation.

For the directory map of the specification files see
[`Computational/Specifications/README.md`](../Specifications/README.md); for Word-RAM machine
parameters, side-conditions, and Curve25519 numerical regimes see
[`Computational/Specifications/Complexity/README.md`](../Specifications/Complexity/README.md); for
the full trusted base and deviation list see [`TRUSTED_BASE.md`](TRUSTED_BASE.md) and
[`DEVIATIONS.md`](DEVIATIONS.md).

## 1. The Ten Computational Theorems

All ten theorems are proved from standard Lean 4 axioms (`propext`, `Classical.choice`,
`Quot.sound`) with no `sorry`, in a reduction-free Word-RAM style: each security theorem bounds a
protocol adversary's advantage directly by explicit primitive insecurity suprema (`InSec*`) and
statistical terms.

### Model-level theorems (`Computational/Theorems/Lemmas.lean`)

| Result | Theorem | Statement File | Summary |
|---|---|---|---|
| **Lemma 1** | `SignalPqxdh.Security.headlineδ` | [`Pqxdh/Security/ReadableHeadline.lean`](../Specifications/Pqxdh/Security/ReadableHeadline.lean) | PQXDH functional correctness (`PqxdhCorrectReadable`), one-key RO-HKDF key indistinguishability (`PqxdhKeyIndReadable`), and one-key first-message privacy/authentication (`PqxdhAuthReadable`, [DEV-C5](DEVIATIONS.md#dev-c5)) |
| **Lemma 2** | `CryptoVerification.E2E.session_secure` | [`Session/ReadableHeadline.lean`](../Specifications/Session/ReadableHeadline.lean) | Single-session Double Ratchet + SPQR V1 security (`SessionSecureReadable`) with honest uniform SPQR send coins ([DEV-KFF1](DEVIATIONS.md#dev-kff1), [DEV-SPQR6](DEVIATIONS.md#dev-spqr6)) |
| **Lemma 3** | `CryptoVerification.E2E.model_secure_abstract` | [`Composition/ReadableHeadline.lean`](../Specifications/Composition/ReadableHeadline.lean) | Multi-session composition of PQXDH + Double Ratchet + SPQR V1 in both the standard model (`ModelSecureStandardModelReadable`) and the shared random-oracle HKDF model (`ModelSecureRandomOracleReadable`, [DEV-CLI16](DEVIATIONS.md#dev-cli16)) |
| **Kyber-1024 `δ_kem`** | `CryptoVerification.E2E.kyber1024_kem_delta_correct` | [`LibsignalCli/Kyber1024Delta.lean`](../Specifications/LibsignalCli/Kyber1024Delta.lean) | Round-3 Kyber-1024 `(1568B, 3168B)` key validity and decapsulation-failure bound `δ_kem = ε + 2^-112` under `KyberNoiseGap ε` ([DEV-PQ21](DEVIATIONS.md#dev-pq21)) |

### Compiled-binary theorems (`Computational/Theorems/Main.lean`, `CliElfLib`)

| Result | Theorem | Statement File | Summary |
|---|---|---|---|
| **Lemma 4** | `CryptoVerification.SignalSession.libsignal_cli_pq_binary_correct` | [`CliBinaryPq.lean`](../../LibsignalBinary/Specifications/SignalSession/CliBinaryPq.lean) | Whole-process refinement of the SHA-256-pinned AArch64 `libsignal-cli` ELF under hook-free `Program.pureMem` execution, up to `SampleNTT` divergence ([DEV-CLI22](DEVIATIONS.md#dev-cli22)) |
| **Theorem 2a** | `CryptoVerification.LibsignalCli.libsignal_cli_pq_secure_standard_model` | [`LibsignalCli/ReadableHeadlines.lean`](../Specifications/LibsignalCli/ReadableHeadlines.lean) | End-to-end `keygen`-backed CLI security in the **standard model** (no ROM, no wire-bit ceiling), conjoined with process well-behavedness (`CliProcessWellBehaved`) |
| **Theorem 2b** | `CryptoVerification.LibsignalCli.libsignal_cli_pq_secure_random_oracle_hkdf` | [`LibsignalCli/ReadableHeadlines.lean`](../Specifications/LibsignalCli/ReadableHeadlines.lean) | End-to-end `keygen`-backed CLI security under **shared lazy RO HKDF** ([DEV-CLI16](DEVIATIONS.md#dev-cli16)), reducing the handshake to `GapSig`, `KemShCr`, and `GapDh`, conjoined with `CliProcessWellBehaved` |
| **Theorem 2c** | `CryptoVerification.LibsignalCli.libsignal_cli_pq_secure_post_quantum_hndl` | [`LibsignalCli/ReadableHeadlines.lean`](../Specifications/LibsignalCli/ReadableHeadlines.lean) | End-to-end `keygen`-backed CLI **post-quantum HNDL** security (`-D KEM`, standard model, zero ROM, zero X25519/XEdDSA/CKA hardness assumptions, `.revealDhSecrets` enabled; **Forward Secrecy only** — post-compromise non-`corr` SM queries refused once `gs.tL.isSome`, no PCS), reducing directly to Kyber-1024 `KemIndCca`, standard-model `HkdfPrf`, and 7 symmetric/KDF/multi-wire-AEAD primitives, conjoined with `CliProcessWellBehaved` |
| **Benchmark 1** | `CryptoVerification.LibsignalCli.libsignal_cli_pq_benchmark_clause1` | [`LibsignalCli/ConcreteBenchmark.lean`](../Specifications/LibsignalCli/ConcreteBenchmark.lean) | Concrete `T_A = 2^64` standard-model `Assumptions → ConcreteCliGuarantee` corollary (`N_id = 1024`, `w = 128`, `D_A = 2^32`, `∀ ℓ ≤ 1024`, advantage `≤ 1/4`) |
| **Benchmark 2** | `CryptoVerification.LibsignalCli.libsignal_cli_pq_benchmark_clause2` | [`LibsignalCli/ConcreteBenchmark.lean`](../Specifications/LibsignalCli/ConcreteBenchmark.lean) | Concrete `T_A = 2^64` shared-RO `Assumptions → ConcreteCliGuarantee` corollary (`N_id = 1024`, `w = 128`, `D_A = 2^32`, `∀ ℓ ≤ 1024`, advantage `≤ 1/4`) |

## 2. How to Read a Security Bound

Every security theorem quantifies over an adversary `A` realized by a native Word-RAM program with
word width $w \in [64, 192]$, query wire-bit cap $n$, step budget $T_A$, non-uniform advice
(description length) $D_A$, and query profile $q$, and proves an inequality of the form:

$$\mathsf{Adv}_{\mathrm{proto}}(A) \;\le\;
  \sum_i c_i \cdot \mathsf{InSec}_{X_i}\!\bigl(T_i,\, D_i,\, Q_i\bigr)
  \;+\; \mathrm{stat}(S, q, \delta_{\mathrm{kem}}, \delta_{\mathrm{spqr}}).$$

Here each $\mathsf{InSec}_{X_i}(T_i, D_i, Q_i)$ is the supremum advantage over all Word-RAM
adversaries breaking primitive $X_i$ within derived step budget $T_i$, description length
$D_i = 2^{10} \cdot D_A + D_{\text{red}}$ (except Theorem 2c's two-hop handshake primitive advice
budget $D_{\mathrm{prim}} = 2^{20} \cdot D_A + 2^{39} + 2^{27} + 2^{20}$, see §4), and
oracle-query budget $Q_i$. The exact Word-RAM
semantics, address-bank partitioning, and overhead formulas ($T_i, D_i$) are documented in
[`Specifications/Complexity/README.md`](../Specifications/Complexity/README.md).

All distinguishing advantages use VCVio's `boolBias`, i.e.
$2 \cdot |\Pr[\text{win}] - 1/2|$ ([DEV-SM10](DEVIATIONS.md#dev-sm10),
[DEV-PQ18](DEVIATIONS.md#dev-pq18)); authenticity and failure terms are plain probabilities in
$[0, 1]$.

### Standard Model vs. Shared Random-Oracle HKDF

Both Lemma 3 and the binary Main Theorems come in two clauses ([DEV-CLI16](DEVIATIONS.md#dev-cli16)):

- **Standard model (Lemma 3a, Theorem 2a, Benchmark 1):** Makes no random-oracle assumption and
  imposes no upper cap on query wire length $n$. The multi-session advantage is bounded in terms of
  the protocol-level real-HKDF handshake insecurity (`InSecKeyInd1KeyRealMPrim`) plus the Double
  Ratchet + SPQR session terms.
- **Shared random-oracle HKDF (Lemma 3b, Theorem 2b, Benchmark 2):** Requires $n \le 2^{20}$ bits
  and takes a shared lazy random-oracle soundness hypothesis (`KeyIndRoSoundMPrimAt ... ε_ro`),
  where handshake KDF calls and the `hkdfDerive96` primitive oracle share a single lazy RO cache
  while raw HMAC/group operations are domain-separated out. This replaces real-HKDF handshake
  insecurity by Lemma 1a's primitive bound (`GapSig`, `KemShCr`, `GapDh`, collisions, and
  $\delta_{\mathrm{kem}}$) plus $\varepsilon_{\mathrm{ro}}$.

## 3. Worked Translation: Lemma 1 (PQXDH)

Fix a replication setup `S : Setup` with per-party and per-bundle limits
$(N_{\mathrm{id}}, N_{\mathrm{recv}}, N_{\mathrm{opk}}, N_{\mathrm{no\_opk}}, N_{\mathrm{send\_opk}}, N_{\mathrm{send\_no\_opk}})$
and derived totals (`Pqxdh/Game.lean`):

- $N_{\mathrm{spk\_tot}} = N_{\mathrm{id}} \cdot N_{\mathrm{recv}}$,
- $N_{\mathrm{opk\_tot}} = N_{\mathrm{spk\_tot}} \cdot N_{\mathrm{opk}}$,
  $N_{\mathrm{recv\_tot}} = N_{\mathrm{opk\_tot}} + N_{\mathrm{spk\_tot}} \cdot N_{\mathrm{no\_opk}}$,
- $N_{\mathrm{send\_opk\_tot}} = N_{\mathrm{id}} \cdot N_{\mathrm{send\_opk}}$,
  $N_{\mathrm{send\_tot}} = N_{\mathrm{send\_opk\_tot}} + N_{\mathrm{id}} \cdot N_{\mathrm{send\_no\_opk}}$,
- $N_{\mathrm{dh}} = N_{\mathrm{id}} + N_{\mathrm{spk\_tot}} + N_{\mathrm{opk\_tot}} + N_{\mathrm{send\_tot}}$.

A handshake adversary `A` has access to uniform coins and the multi-user PQXDH oracles (party
registration, pre-key generation, initiation/acceptance, identity and SPK corruptions, session-key
reveals, `testSession`, KOSK registration, and `HkdfRO`), subject to query budget
`b = (q_ro, q_roRoot, q_total, q_on)` and an admissible Word-RAM budget `(w, n, T_A, D_A)` with
$n \le 2^{20}$.

For every well-formed primitive tuple `P` whose KEM satisfies `KemDeltaCorrect P δ_kem`,
`PqxdhKeyIndReadable` ([`Pqxdh/Security/ReadableHeadline.lean`](../Specifications/Pqxdh/Security/ReadableHeadline.lean))
proves:

$$\mathsf{Adv}^{\mathsf{KeyInd\text{-}1Key\text{-}RO}}_{S,P}(A) \;\le\;
  c_1 \cdot \mathsf{InSec}^{\mathsf{GapSig}}_{P}(T_H, D_H, Q_1)
  + c_2 \cdot \mathsf{InSec}^{\mathsf{KemShCr}}_{P}(2 T_H, D_H, Q_2)
  + c_3 \cdot \mathsf{InSec}^{\mathsf{GapDh}}_{P}(T_H, D_H, Q_3)$$
$$\quad +\; \frac{n_{\mathrm{dh}}(n_{\mathrm{dh}} - 1) + n_{\mathrm{send}}(n_{\mathrm{send}} - 1)}{2^{251}}
  + \frac{n_{\mathrm{spk}}(n_{\mathrm{spk}} - 1)}{2^{256}}
  + n_{\mathrm{send}} \cdot n_{\mathrm{spk}} \cdot \delta_{\mathrm{kem}},$$

where:
- **Active counts:** every $n_* = \min(b.\mathrm{q\_on}, N_*)$ clamps the static setup capacity to
  the adversary's online query budget (`pqxdhKeyIndBoundActive` in [`Pqxdh/Bound.lean`](../Specifications/Pqxdh/Bound.lean)),
  giving
  $c_1 = n_{\mathrm{id}}$,
  $c_2 = n_{\mathrm{spk}} \cdot n_{\mathrm{send}}$, and
  $c_3 = 2 \cdot \bigl(n_{\mathrm{spk}} (n_{\mathrm{id}} + n_{\mathrm{send}}) + n_{\mathrm{id}} n_{\mathrm{send}} + n_{\mathrm{opk}} n_{\mathrm{send\_opk}}\bigr)$.
- **One-key primitives (`Assumptions.lean`):** each honest party reuses one Curve25519 scalar for
  both X25519 and XEdDSA ([DEV-PQ13](DEVIATIONS.md#dev-pq13)). `GapSigEufCma` is XEdDSA EUF-CMA
  with an X25519 DDH oracle; `KemShCr` is two-stage Kyber-1024 semi-honest collision resistance
  (hence $2 T_H$); `GapDhWithSign` is single-pair X25519 Gap-DH modulo cofactor-8 projection `pow8`
  with an XEdDSA signing oracle on the first challenge key ([DEV-PQ17](DEVIATIONS.md#dev-pq17)).
- **Derived budgets:** $T_H = \mathrm{pqxdhTimeH}(S, b, b.\mathrm{q\_ro}, T_A, n + 2^{18})$
  (split-aware, so offline RO queries scale as $O(q_{\mathrm{ro}} \log q_{\mathrm{ro}})$) and
  $D_H = 2^{10} \cdot D_A + 2^{27} + 2^{20}$; signing queries are capped at
  $2 \min(N_{\mathrm{spk\_tot}}, N_{\mathrm{recv}})$ and DDH queries at `gdhQueryBudget S b`.
- **Collision and KEM failure terms:** the X25519 clamped-key collision bound uses $2^{-250}$ per
  unordered pair, the Kyber-1024 public-key collision bound uses $2^{-255}$ per unordered pair
  (see [`PQXDH.md`](PQXDH.md) §2 fn. 1), and `kemDecapsFailureTermActive` bounds honest
  decapsulation failures by $n_{\mathrm{send}} \cdot n_{\mathrm{spk}} \cdot \delta_{\mathrm{kem}}$.

The companion conjunct `PqxdhAuthReadable` ([DEV-C5](DEVIATIONS.md#dev-c5)) covers one-key
first-message payload privacy and initiator-to-responder authentication (including unpartnered
first messages) under seven primitive `InSec*` terms (`GapSig`, `KemShCr`, `GapDh`, `PrfCk`,
`PrfMsgKeys`, `AeadCpa`, `PrfHmac`), an epoch-1 root-KDF RO term, the protocol-inherent 8-byte MAC
forgery floor $2 N_{\mathrm{recv\_tot}} / 2^{64}$, and static
$2 N_{\mathrm{send\_tot}} N_{\mathrm{spk\_tot}} \delta_{\mathrm{kem}}$.

## 4. Lemmas 2–4, Theorems 2a–2c, and the Benchmarks

- **Lemma 2 (`session_secure`, [`Session/ReadableHeadline.lean`](../Specifications/Session/ReadableHeadline.lean)):**
  Bounds single-session Double Ratchet + SPQR V1 distinguishing/forgery bias (`SM.gameR` on fixed
  identities and signed pre-key, with early-Bob corruption refusal [DEV-LS33](DEVIATIONS.md#dev-ls33),
  [DEV-LS34](DEVIATIONS.md#dev-ls34)) for any adversary using honest uniform SPQR send coins
  (`SMHonestSendCoins`). The RHS is `sessionAbstractBound` over eight primitive insecurities
  (`CKA`, `PRF-PRNG`, `ChainPRG`, `SaltPRF`, hoisted multi-slot `MultiWireOtcca`, `RootPRG`,
  `ExtractPRF`, `ExpandPRG`) plus fixed-test 8-byte MAC-regularity terms and the linear statistical
  ML-KEM-768 failure term $2 \cdot q \cdot \delta_{\mathrm{spqr}}$ ([DEV-KFF1](DEVIATIONS.md#dev-kff1),
  [DEV-SPQR6](DEVIATIONS.md#dev-spqr6)). There is no $n \le 2^{20}$ wire cap.
- **Lemma 3 (`model_secure_abstract`, [`Composition/ReadableHeadline.lean`](../Specifications/Composition/ReadableHeadline.lean)):**
  Composes PQXDH with up to `qStart` concurrent Double Ratchet + SPQR V1 sessions (`qDR` total SM
  queries) in the multi-session model game (`modelIface`), under honest uniform SPQR send coins.
  Clause 1 bounds advantage by $2 \cdot \mathsf{InSec}^{\mathsf{KeyInd\text{-}1Key\text{-}Real}}$,
  the sum of `sessionAbstractBound` over all `qStart` sessions, and
  $2 \cdot q_{\mathrm{DR}} \cdot \delta_{\mathrm{spqr}}$; Clause 2 substitutes Lemma 1a's primitive
  bound + $\varepsilon_{\mathrm{ro}}$ under shared lazy RO soundness.
- **Lemma 4 (`libsignal_cli_pq_binary_correct`, [`CliBinaryPq.lean`](../../LibsignalBinary/Specifications/SignalSession/CliBinaryPq.lean)):**
  States that the SHA-256-pinned `libsignal-cli` AArch64 ELF parses and, when executed from loaded
  ELF memory with no hooks, overrides, memory patches, or `.OutOfMemory` excuse (1 GiB RAM),
  refines the PQXDH + SPQR V1 CLI specifications at concrete FIPS/RFC/ML-KEM primitives, up to
  non-terminating `SampleNTT` seeds ([DEV-CLI22](DEVIATIONS.md#dev-cli22)).
- **Theorems 2a & 2b (`libsignal_cli_pq_secure_{standard_model,random_oracle_hkdf}`, [`LibsignalCli/ReadableHeadlines.lean`](../Specifications/LibsignalCli/ReadableHeadlines.lean)):**
  Directory-opaque, `keygen`-backed end-to-end binary security starting from empty directories and
  running `libsignal-cli keygen` on principal creation (`N_recv = 1`, `N_opk ≤ 100`) at concrete
  Curve25519, Round-3 Kyber-1024 ($\delta_{\mathrm{kem}} = \varepsilon_{\mathrm{kyber}} + 2^{-112}$
  via `kyber1024_kem_delta_correct`), and ML-KEM-768. Both theorems conjoin `CliProcessWellBehaved`
  (silent `stderr`, empty `stdout` on `keygen`/`init` and non-zero exits, zero OOM, and universal
  5-call honest plaintext roundtrip liveness) and add $2 \cdot \mathsf{SampleNttDivergenceProb}$
  ([DEV-CLI22](DEVIATIONS.md#dev-cli22)) alongside the CLI-to-model Kyber-1024 and ML-KEM-768
  decapsulation-failure terms.
- **Theorem 2c (`libsignal_cli_pq_secure_post_quantum_hndl`, [`LibsignalCli/ReadableHeadlines.lean`](../Specifications/LibsignalCli/ReadableHeadlines.lean)):**
  Standard-model post-quantum harvest-now-decrypt-later (`-D KEM`) counterpart of Theorems 2a–2b on
  the same `keygen`-backed `libsignal-cli` ELF binary. Grants the adversary `.revealDhSecrets`
  (all Curve25519 identity, signed pre-key, one-time pre-key, and ephemeral scalars), uses no
  random-oracle idealization and no wire-bit ceiling, and bounds `CliHndlAdvantage` solely by
  Kyber-1024 IND-CCA2 (`InSec_Kyber1024_KemIndCca_MPrim`), standard-model HKDF-SHA256 PRF
  (`InSec_HKDF_Prf_MPrim`), seven symmetric/KDF/multi-wire-AEAD primitives (`AllSessionsHndlBound`,
  zero CKA/DDH terms), Kyber-1024 / ML-KEM-768 decapsulation failure terms, and
  $2 \cdot \mathsf{SampleNttDivergenceProbHndl}$, conjoined with `CliProcessWellBehaved`. Four
  scope and tightness differences relative to Theorems 2a–2b apply:
  1. **Forward Secrecy only (no PCS / post-compromise continuation):** `cliDrvSMKeygenHndlM`
     ([`Game/StatementPqKeygenHndl.lean`](../Specifications/Game/StatementPqKeygenHndl.lean)) refuses
     all non-`corr` SM queries (`transmit`, `chall`, `deliver`, `inject`) once `gs.tL.isSome`.
  2. **Two-hop handshake primitive advice budget:** $D_{\mathrm{prim}} =
     \mathrm{cliKeygenHndlPrimDesc}(D_A) = 2^{20} \cdot D_A + 2^{39} + 2^{27} + 2^{20}$ (two-hop
     $\mathrm{ramLinkFactor}^2 = 2^{20}$), whereas $D_{\mathrm{sess}} = 2^{10} \cdot D_A + 2^{33}$
     remains flat (exponent $1$).
  3. **Uniform per-query answer floor:** `KeygenHndlWordRAMAdversary` uses the uniform per-query
     answer allowance `sessionGameAnsBound d.msgLen d.maxEpochs budget.n` ($\ge n + 2^{28}$ bits on
     every oracle query, charging $\ge 2^{22}$ Word-RAM steps/query at $w = 64$), rather than
     Theorems 2a–2b's per-query `cliKeygenGameAnsBudget`.
  4. **Static + active KEM decapsulation-failure term:** `pqxdhHndlKeyIndAdvantageBoundActiveδ`
     ([`Pqxdh/Security/HndlInSec.lean`](../Specifications/Pqxdh/Security/HndlInSec.lean)) adds
     static `kemDecapsFailureTerm S δ` ($= 2 \cdot N_{\mathrm{send\_tot}} \cdot
     N_{\mathrm{spk\_tot}} \cdot \delta$, so the outer factor $2$ contributes
     $4 \cdot N_{\mathrm{send\_tot}} \cdot N_{\mathrm{spk\_tot}} \cdot \delta_{\mathrm{kem}}$) in
     addition to active $2 \cdot \mathrm{kemDecapsFailureTermActive}$, making Theorem 2c's
     KEM-failure term looser than Theorem 2b's active-only term.
- **Concrete Benchmarks (`libsignal_cli_pq_benchmark_clause{1,2}`, [`LibsignalCli/ConcreteBenchmark.lean`](../Specifications/LibsignalCli/ConcreteBenchmark.lean)):**
  Instantiate Theorems 2a–2b in `Assumptions → ConcreteCliGuarantee` form at `N_id = 1024`,
  `16` sessions, `64` queries and `16` epochs per session, `w = 128`, `n = 2^16`, `T_A = 2^64`,
  `D_A = 2^32`, proving `CliProcessWellBehaved` and advantage $\le 1/4$ across all plaintext
  lengths $\ell \le 1024$.

## 5. Concrete Scale and Two-Number Reporting

When evaluating the bounds numerically on Curve25519 ($p_{\mathrm{sub}} \approx 2^{252}$), two
effects matter:

1. **Moderate vs. high-query regimes:** Because Curve25519 generic-attack hardness depends on the
   reduction's derived runtime $T_H$ (Pollard's rho $(T_H^2 + q_{\mathrm{ddh}}) / 2^{252}$, and
   Corrigan-Gibbs–Kogan $(S \cdot T_H^2 + q_{\mathrm{ddh}}) / 2^{252}$ with preprocessing advice),
   one cannot plug a fixed constant like $2^{-128}$ into a high-query regime. Concrete non-vacuous
   Curve25519 margins hold across moderate query regimes — including the `T_A = 2^64` benchmark at
   `N_id = 1024`, team setups, and `deploymentSetup` (`N_id = 2^20`) up to $q \le 2^{24}$ or
   offline-heavy $q_{\mathrm{on}} = 2^{20}, q_{\mathrm{ro}} = 2^{40}$ — while full
   $q_{\mathrm{total}} = 2^{40}$ / $q_{\mathrm{ro}} = 2^{64}$ deployment scale is qualitative. See
   [`Specifications/Complexity/README.md`](../Specifications/Complexity/README.md#4-concrete-t-ε--t-ε-bounds-and-attack-based-disproofs)
   for the Word-RAM numerical regime table and [`PQXDH.md`](PQXDH.md) §2 for the term-by-term
   `deploymentSetup` evaluation.
2. **Report key secrecy separately from the 8-byte wire-MAC floor:** Signal's wire format truncates
   HMAC-SHA256 tags to 8 bytes (64 bits), imposing a protocol-inherent forgery floor scaling with
   deliveries and injections (`2 * N_recv_tot / 2^64` in Lemma 1b; per-session
   `(92 * q_ep + 96) * q * 2^-64` in [DEV-LS31](DEVIATIONS.md#dev-ls31),
   [DEV-C14](DEVIATIONS.md#dev-c14)). Concrete summaries should report (i) cryptographic
   key-secrecy bit security separately from (ii) the 8-byte MAC authenticity bound.

## 6. Trust Boundaries and Scope

Lean checks every reduction and algebra step against the specifications, leaving three classes of
human audit obligations (detailed in [`TRUSTED_BASE.md`](TRUSTED_BASE.md) and
[`DEVIATIONS.md`](DEVIATIONS.md)):

- **Game and machine faithful modeling:** the PQXDH, Double Ratchet, and CLI game rules (e.g.
  honest SPQR send coins [DEV-KFF1](DEVIATIONS.md#dev-kff1), early-epoch corruption restrictions
  [DEV-LS4](DEVIATIONS.md#dev-ls4)/[DEV-LS34](DEVIATIONS.md#dev-ls34), partnered pre-key scope
  [DEV-C11](DEVIATIONS.md#dev-c11)), the Word-RAM machine model, and the ARM64 ELF/syscall model.
- **Classical vs. post-quantum HNDL scope:** Lemmas 1–3, Theorems 2a–2b, and the benchmarks assume
  X25519 hardness (`-D DH`), while Theorem 2c (`libsignal_cli_pq_secure_post_quantum_hndl`) proves
  standard-model post-quantum HNDL (`-D KEM`) security against classical Word-RAM adversaries given
  all X25519 secrets ([DEV-PQ19](DEVIATIONS.md#dev-pq19)).
- **Explicit cryptographic/statistical caveats:** `KeyIndRoSoundMPrimAt` (`ε_ro`) in Clause 2
  ([DEV-CLI16](DEVIATIONS.md#dev-cli16)), `SampleNTT` seed non-termination on the ELF
  ([DEV-CLI22](DEVIATIONS.md#dev-cli22)), `KyberNoiseGap ε` and the `≤ 2^-255` Kyber public-key
  collision premise ([DEV-PQ21](DEVIATIONS.md#dev-pq21)), and the fixed-test 8-byte MAC regularity
  suprema ([DEV-LS23](DEVIATIONS.md#dev-ls23)).

For symbol-by-symbol mappings see [`GLOSSARY.md`](GLOSSARY.md); for the proof-internal reduction IR
see [`REDUCTION_DSL_TUTORIAL.md`](REDUCTION_DSL_TUTORIAL.md).
