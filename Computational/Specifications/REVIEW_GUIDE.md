# Computational Specifications — 10-Minute Human Reviewer's Guide

This guide provides a structured, timed walkthrough for cryptographers and PL theorists auditing the
computational security specifications of `libsignal` (PQXDH + Double Ratchet + SPQR V1) and the
compiled AArch64 `libsignal-cli` ELF binary. It pairs with the top-down
[Reader's Map](README.md) and [Word-RAM Complexity Guide](Complexity/README.md) to answer two core
audit questions directly:

1. **Human readability & modularity:** Can a reviewer audit the cryptographic claims without wading
   through raw Word-RAM arithmetic, `ForRuns` CPS continuations, or legacy `ReductionDsl` code?
2. **Concrete security & disproof contract:** Under concrete `(t, ε)` assumptions set relative to
   best-known attacks, what concrete `(t', ε')` security bound is proved — and what exactly does an
   attack running in time `≤ t'` with advantage `> ε'` refute?

*(All clean Layer 1–3 modules live in `Computational/Specifications/`, and
`Computational/Theorems/{Main,Lemmas}.lean` and
`comparator/ComparatorChallenge/Computational/{Main,Lemmas}.lean` directly state the modular
headlines and concrete `(t, ε) → (t', ε')` / refutation corollaries.)*

---

## 1. 10-Minute Timed Review Checklist

### Step 1 (~2 min) — Isolated Word-RAM Complexity Model (`Complexity/`)

Start with [`Complexity/README.md`](Complexity/README.md) for prose definitions of every resource
parameter, then audit the six isolated Layer-1 Lean modules (`1,670L` total; zero
`ReductionDsl` or `Proofs/` imports) built atop [`MainSecurity/OracleWordRAM.lean`](MainSecurity/OracleWordRAM.lean),
[`MainSecurity/RAMCore.lean`](MainSecurity/RAMCore.lean), and
[`MainSecurity/RAMAdversaryNative.lean`](MainSecurity/RAMAdversaryNative.lean):

- `Complexity/Machine.lean` (`296L`): verify the word-width window `RAMWordWindow w` (`64 ≤ w ≤ 192`),
  adversary resources `AdvResources` (`steps = T_A`, self-delimiting non-uniform advice `advice = D_A`),
  static call-free linking multiplier `ramLinkFactor = 2^10` (`1,024`, flat exponent `1` in composed
  stages; plus `ramComposeD = 2^20` in Lemma 1 and named reduction advice profiles `2^27`–`2^33`),
  address-bank partitioning `AddressBankCap` (`single = 2^(w - 4)`, `double = 2 * 2^(w - 4)`,
  `quad = 4 * 2^(w - 4)` — leaving disjoint banks for multi-hop reductions while primitive target
  assumptions allow unrestricted `w`-bit memory), and `AdmissibleBudget` unbundling (`forall_admissibleBudget_iff`).
- `Complexity/AdversaryClass.lean` (`281L`) & `Complexity/InSec.lean` (`251L`): verify the single
  universe-polymorphic `OracleGame` / `AdversaryModel` interface and parametric insecurity supremum
  `inSec M G b` (`= inSecOf (M.Admissible G b) G.advantage`), covering both `Type 0` and `Type 1`
  stateful adversaries (`KemShCrAdv`, `AeadIndCpaAdv`) with `exists_attack_of_lt_inSec`.
- `Complexity/TwoClause.lean` (`142L`): verify `TwoClauseSecurity`, factoring shared `commonTerms`
  once across **Clause 1** (standard model, zero ROM heuristic, no `ramWireMax` cap) and **Clause 2**
  (`wireBits ≤ ramWireMax = 2^20`, shared lazy RO `roSound ε_ro`).
- `Complexity/ConcreteSecurity.lean` (`375L`) & `Complexity/NonVacuity.lean` (`325L`): verify
  `HardnessClaim` (`Holds ↔ ¬ Broken`), `concrete_bound_of_hardness`, `attack_breaks_some_claim`,
  their two-clause companions, and kernel-checked `AdmissibleBudget` inhabitance witnesses at
  `w = 64`, `w = 130`, and `w = 178`.

### Step 2 (~3 min) — Layer 3 One-Screen Clean Headlines (`≤ 17` Lines Each)

Every clean Layer-3 headline removes inline Word-RAM
arithmetic and `ForRuns` CPS continuations in favor of typed `*Scenario`, `*QueryProfile`,
`AdmissibleBudget`, and `*Overhead` records:

| Layer 3 File | Headline Definitions & Exact Body Sizes | Key Modeling Highlights |
|---|---|---|
| `Pqxdh/Security/HeadlineClean.lean` (`221L`) | `PqxdhKeyIndSecureAt` (`9L`), `PqxdhAuth1KeySecureAt` (`9L`), `PqxdhCorrectAndSecureAt` (`3L`) | Classical (`-D DH`) Lemma 1 (`KeyInd` + 1-key `Auth`, [`DEV-C5`](../docs/DEVIATIONS.md#dev-c5)); `single` bank `2^(w - 4)`, `n ≤ ramWireMax`. |
| `Pqxdh/Security/HeadlineHndlClean.lean` (`174L`) | `PqxdhHndlKeyIndSecureAt` (`9L`), `PqxdhHybridKeyIndSecureAt` (`13L`) | Standard-model post-quantum HNDL (`-D KEM`, `.revealDhSecrets`, **zero** Curve25519 or ROM terms) + `HybridMinSecurity`. |
| `Session/HeadlineClean.lean` (`211L`) | `SessionSecureAt` (`10L`) | Single-session Double Ratchet + SPQR V1 (Lemma 2); `quad` bank `4 * 2^(w - 4)`, **no** `ramWireMax` cap, `2 * kemFailProb` ([`DEV-KFF1`](../docs/DEVIATIONS.md#dev-kff1)). |
| `Composition/HeadlineClean.lean` (`271L`) | `ModelSecureAt` (`16L`) | Multi-session composed model (Lemma 3) via `TwoClauseSecurity`; `double` bank `2 * 2^(w - 4)`. |
| `LibsignalCli/HeadlineKeygenClean.lean` (`294L`) | `CliKeygenRunnerSecure` (`16L` via `cliKeygenRunnerSecure`), `CliBinaryKeygenSecureAt` (`4L`), `CliBinaryKeygenSecure` (`2L`) | **Promoted `keygen`-backed, directory-opaque, L4-decoupled Main Theorem** (zero `ForRuns` CPS): starts from empty directories and invokes `libsignal-cli keygen` on `.initPrin` over `SetupMatchesKeygen S` (`N_recv = 1, N_opk ≤ 100`) at `realPEParamsWithKeygen` and 2-oracle `realMathOracles`, with 6-target `CliReachesSampleNttStuckKeygen` (`DEV-CLI22`) and `single` bank `2^(w - 4)`. |
| `LibsignalCli/HeadlineClean.lean` (`322L`) | `CliRunnerSecure` (`17L`), `CliBinaryCorrectAndSecureAt` (`5L`), `CliBinaryCorrectAndSecureAnyKemAt` (`6L`) | Direct-style pre-`keygen` & KEM-generic intermediate Main CLI theorem (`libsignal_cli_pq_secure_elf_binary_any_kem`; zero `ForRuns` CPS); unifies `.kyber1024` and `.anyValid` via `KemChoice`, `single` bank `2^(w - 4)`. |

*(The `11` unpromoted legacy/Form-1 files — `6,677L` covering `ReductionDsl/`, `HeadlineRAM.lean`,
and Form-1 helpers — plus the quarantined legacy CPS `HeadlineKeygenAbstract.lean` live outside
`Computational/Specifications/` under
[`Computational/Proofs/IntermediateSpecs/`](../Proofs/IntermediateSpecs/), and the inline
coin-logged operational semantics (`ModelKemFailProb`) has been extracted into
[`Composition/CoinLoggedSemantics.lean`](Composition/CoinLoggedSemantics.lean); see
[`README.md`](README.md#exact-closure-partition-table).)*

### Step 3 (~1 min) — Kernel-Checked `old ↔ new` Equivalences (`23` `↔` Theorems)

In [`Computational/Proofs/IntermediateSpecs/LegacyHeadlines/HeadlineEquiv.lean`](../Proofs/IntermediateSpecs/LegacyHeadlines/HeadlineEquiv.lean),
**`23` bidirectional equivalence theorems** (`*_iff_abstract`: `6` PQXDH, `4` HNDL/Hybrid, `2`
Session, `2` Composition, `6` pre-`keygen` CLI, and `3` `keygen`-backed CLI —
`cliKeygenRunnerSecure_iff_abstract`, `cliBinaryKeygenSecureAt_iff_abstract`, and
`cliBinaryKeygenSecure_iff_abstract`) are proved under standard Lean 4 kernel axioms
`[propext, Classical.choice, Quot.sound]` (`std3`) only, with zero `sorry` and zero
`native_decide`. Reviewers therefore **do not need to verify by manual inspection** that
modularizing into `*Scenario`/`AdmissibleBudget`/`TwoClauseSecurity` and switching
`Computational/Theorems/{Main,Lemmas}.lean` preserved theorem strength: Lean's kernel certifies
exact logical equivalence (`0` weakening, `0` drift) with the pre-switchover monolithic statements.

### Step 4 (~2 min) — Concrete `(t, ε) → (t', ε')` Instantiations & Contrapositive Refutations

Inspect the pure-specification promoted `keygen`-backed concrete statements in
`LibsignalCli/ConcreteProfiles.lean` (`388L`, zero proofs, 100% module-level and constant-closure
L4-decoupled; pre-`keygen` helpers for `BugInjection` live in
`LibsignalCli/ConcreteProfilesPreKeygen.lean`, `153L`, `**Checked by Lean.**`) and their 12 `MPrim`
`HardnessClaim` constructors in `Complexity/HeadlineConcrete.lean` (`169L`), alongside the
proof-side combinators in `Computational/Proofs/WordRAM/Abstract/ConcreteProfileProofs.lean`
(`1,341L`, including `SetupMatchesKeygen` non-vacuity witnesses `keygenSmallSetup` /
`keygenSmallCliBudget64` at `w = 64` and `keygenTeamSetup` / `keygenTeamCliBudget96` at `w = 96`),
`HeadlineConcreteProofs.lean` (`1,536L`), `CleanHeadlineProofs.lean` (`950L`, including the
`w = 64` `keygenSmallSetup` Clause 1 concrete showcase), and `FullConcreteProofs.lean` (`819L`). All
security premises are discharged directly from the unconditional promoted clean headline proofs
(`0 sorry`, `std3`-only), yielding both forward `(t, ε) → (t', ε')` bounds and explicit
contrapositive `HardnessClaim.Broken` refutation theorems (tabulated in
[§2](#2-verified-concrete-t-ε--t-ε--contrapositive-refutation-table)).

### Step 5 (~2 min) — Trust Boundary & Caveat Audit

Every modeling caveat that is not eliminated by Lean's proof checker is surfaced directly in the
headline types and catalogued in [`TRUSTED_BASE.md`](../docs/TRUSTED_BASE.md) and
[`DEVIATIONS.md`](../docs/DEVIATIONS.md):

1. **Shared lazy RO soundness `ε_ro` ([`DEV-CLI16`](../docs/DEVIATIONS.md#dev-cli16)):** Applies
   *only* to **Clause 2** (`n ≤ ramWireMax = 2^20`) of Lemma 3 and the Main CLI theorem. Under
   `KeyIndRoSoundMPrimAt`, both handshake KDF calls and `MPrimGA`'s `hkdfDerive96` share a single
   lazy `roCache`, while `mprimKeyIndSharedImpl` enforces domain separation (`isSharedRoSafePrimQuery` /
   `isSharedRoSafeSessOp`, neutralizing raw `.hmacSha256Op`, `.grp`, `.samplePt`, and unformatted
   `PrimQuery` helpers; guarded by `Computational/Tests/Guards/Clause2SharedRoDomainSepGuard.lean`):
   `ε_ro` is negligible (`0` under an idealized HKDF RO, `O(q^2 / 2^256)` under idealized HMAC-SHA256)
   in the black-box ROM, while nonzero `ε_ro` records the explicit auxiliary-input RO (AI-RO) caveat
   for non-uniform advice `D ≥ 768` against a fixed concrete HKDF. **Clause 1** requires zero ROM
   heuristic.
2. **`SampleNTT` rejection-sampling divergence excuse ([`DEV-CLI22`](../docs/DEVIATIONS.md#dev-cli22)):**
   The **only** `.symtab` trust point in the ELF binary (`6` `libcrux_ml_kem` `SampleNTT` entry
   points including `kyber1024KeyGenSym` on the `keygen`-backed Main Theorem
   `CliReachesSampleNttStuckKeygen`, or `5` on L4 / pre-`keygen` `CliReachesSampleNttStuck`,
   resolved via `Obj.lookupUnique`). Non-terminating `SHAKE-128` seeds are excused via
   `CliReachesSampleNttStuckKeygen` / `CliReachesSampleNttStuck`, adding `2 * CliPqxdh*FlagProb`
   (`excusedAbortTerm`) to the CLI bound. Physical memory is fixed at 1 GiB under hook-free
   `Program.pureMem` with **zero** `.OutOfMemory` excuse.
3. **Kyber-1024 `CBD_2` noise gap (`KyberNoiseGap ε`, [`DEV-PQ21`](../docs/DEVIATIONS.md#dev-pq21)) &
   pk-collision premise:** Isolates the single pseudorandomness step replacing `SHA3-512`/`SHAKE-256`
   `CBD_2` noise blocks by uniform noise in `kyber1024KpkeFailsWith`, giving rigorous
   `δ_kem = ε + 1 / 2^112` over concrete `SampleNTT` (zero `SampleNTT` uniformity assumption),
   paired with the explicit `_hKemColl` (`≤ 2^-255` Kyber-1024 public-key collision) premise.
4. **Signal's protocol-inherent 8-byte truncated HMAC-SHA256 forgery floor (`1 / 2^64` per decrypt):**
   An irreducible property of Signal's 8-byte wire MAC tag — kept visibly separated as
   `pqxdhAuthMacForgeryTerm S = 2 * S.N_recv_tot / 2^64` in Lemma 1b
   ([`DEV-C5`](../docs/DEVIATIONS.md#dev-c5)) and hoisted onto a single multi-slot
   `InSecMultiWireOtcca` game per session in [`DEV-C14`](../docs/DEVIATIONS.md#dev-c14) (see the
   `InSecMultiWireOtcca` note in [Honest Tightness Boundary](#honest-tightness-boundary) below).
   Chosen-coin SPQR V1 ML-KEM-768 decapsulation failure is likewise surfaced explicitly as
   `2 * kemFailProb` ([`DEV-KFF1`](../docs/DEVIATIONS.md#dev-kff1)).

---

## 2. Verified Concrete `(t, ε) → (t', ε')` & Contrapositive Refutation Table

Every row below is a **kernel-checked, unconditionally proved** concrete numerical showcase in
`CleanHeadlineProofs.lean` (`§3`) or `FullConcreteProofs.lean` (`§2`–`§3`). Curve25519 best-known
attack estimates are reported under both **uniform Pollard's rho** `(T_H^2 + q_ddh) / 2^252` and
**non-uniform Corrigan-Gibbs & Kogan (EUROCRYPT 2018) preprocessing** `(S · T_H^2 + T_H^2 + q_ddh) / 2^252`
(where `S = D_H / 256` counts 256-bit group elements stored in advice, and `S = D_H` is the
conservative raw-bit upper bound; valid under the unclamped prime-order-`ℓ` DDH check in
`isValidDhTripleRef`, counting 1 Word-RAM step = 1 group op):

| Profile & Scope | Security / Refutation Theorems | Setup `N_id` & `w` | Adversary Budget `(T_A, q_on, q_ro, D_A)` | Derived Reduction `T_H` / `q_ddh` / `D_H` | Assumed `(t, ε)` vs. Pollard-rho & Corrigan-Gibbs–Kogan | Proved `ε'` |
|---|---|---|---|---|---|---|
| `smallPqxdhBudget64` (L1a `KeyInd`, `CleanHeadlineProofs`) | `pqxdh_small64_concrete_secure_proved` / `pqxdh_small64_attack_refutes_hardness` | `smallSetup` (`N_id = 2`), `w = 64` | `(2^20, 1, 1, 2^20)`, `q_tot = 2`, `n = 2^16` | `T_H ≈ 2^40.50`, `q_ddh = 52`, `D_H ≈ 2^30.17`b | `epsSig = epsKemShCr = epsGapDh = 2^-64`, `δ_kem ≤ 2^-110` vs. rho `≈ 2^-171.0`, CGK `≈ 2^-148.8` (`S=D_H/256`) / `2^-140.8` (`S=D_H`) (`> 76`b margin) | **`≤ 2^-60`** |
| `moderateTeamPqxdhBudget96` (L1a `KeyInd`, `CleanHeadlineProofs`) | `pqxdh_moderateTeam_concrete_secure_proved` / `pqxdh_moderateTeam_attack_refutes_hardness` | `moderateTeamSetup` (`N_id = 2^10`), `w = 96` | `(2^40, 2^8, 2^10, 2^32)`, `q_tot = 2^10`, `n = 2^16` | `T_H ≈ 2^54.58`, `q_ddh = 1,308,160` (`≈ 2^20.32`), `D_H ≈ 2^42.00`b | `epsSig = epsKemShCr = epsGapDh = 2^-96`, `δ_kem ≤ 2^-110` vs. rho `≈ 2^-142.8`, CGK `≈ 2^-108.8` (`S=D_H/256`) / `2^-100.8` (`S=D_H`) (`> 4.8`–`12.8`b margin) | **`≤ 2^-64`** |
| **`millionUserPqxdhBudget128`** (L1a `KeyInd`, `FullConcreteProofs`) | `pqxdh_millionUser_concrete_secure_proved` / `pqxdh_millionUser_attack_refutes_hardness` | `millionUserSetup` (`N_id = 2^20`, matching `deploymentSetup`), `w = 128` | `(2^50, 2^16, 2^20, 2^20)`, `q_tot = 2^20`, `n = 2^16` | **Kernel-checked** `T_H = 1,993,340,305,286,633,366,528 < 2^71` (`≈ 2^70.76`), `q_ddh = 288,872,071,168 < 2^39` (`≈ 2^38.07`), `D_H ≈ 2^30.17`b | `epsSig = epsGapDh = 2^-88`, `epsKemShCr = 2^-96`, `δ_kem ≤ 2^-110` vs. rho `≈ 2^-110.5` (`> 22`b margin), **CGK `≈ 2^-88.3` (`S=D_H/256`, `0.3`b margin) / `2^-80.3` (`S=D_H`, exceeds `2^-88`!)**; 256-bit bday `≈ 2^-112.5` (`> 16`b margin) | **`≤ 2^-50`** |
| `smallAuthBudget64` (L1b `Auth1Key`, `FullConcreteProofs`) | `pqxdh_auth1Key_small64_concrete_secure_proved` / `pqxdh_auth1Key_small64_attack_refutes_hardness` | `smallSetup` (`N_id = 2`), `w = 64` | `(2^20, 1, 1, 2^20)`, `q_roRoot = 1`, `q_tot = 2`, `n = 2^19` | `T_H ≈ 2^41.70`, `q_ddh = 53` | All 7 primitives `≤ 2^-72`, `δ_kem ≤ 2^-110` vs. Pollard-rho `≈ 2^-168.61` (`> 96`b margin) | **`≤ 2^-62 + 2^-59`** (`2^-59` = separated 8B MAC floor) |
| `smallSessionBudget64For` (L2 `Session`, `FullConcreteProofs`) | `session_small64_concrete_secure_proved` / `session_small64_attack_refutes_hardness` | `ℓ = 64`, `qep = 1`, `w = 64` | `(2^20, q = 1, —, 2^20)`, `n = 2^16` | `16 * sessionTimeH ≈ 2^56.24` (`T_H ≈ 2^52.24`) | 8 Session primitives with `totalBound ≤ 2^-41`, `kemFailProb ≤ 2^-42` | **`≤ 2^-40`** |
| `smallCliBudget64For` (Pre-`keygen` Binary CLI Cl. 1, `CleanHeadlineProofs`) | `cli_small64_clause1_concrete_secure_proved` / `cli_small64_clause1_attack_refutes_hardness` | `smallSetup` (`N_id = 2, N_recv = 2`), `ℓ = 64`, `qep = 1`, `qStart = 1`, `qs = 1`, `w = 64` | `(2^20, 1, 1, 2^20)`, `q_tot = 2`, `n = 2^16` | `cliTimeKi`, `cliTimeSess` (`smallCli_widthOK64`, zero ROM) | `keyIndRealMPrim ≤ 2^-43`, `sessBoundSum ≤ 2^-43`, `kemFailureTerms ≤ 2^-43`, `excusedAbortTerm ≤ 2^-43` | **`≤ 2^-40`** (standard model) |
| `keygenSmallCliBudget64For` (**`keygen`-Backed Main CLI Cl. 1**, `CleanHeadlineProofs`) | `cli_keygen_small64_clause1_concrete_secure_proved` / `cli_keygen_small64_clause1_attack_refutes_hardness` | `keygenSmallSetup` (`SetupMatchesKeygen`: `N_id = 2, N_recv = 1, N_opk = 2 ≤ 100`), `ℓ = 64`, `qep = 1`, `qStart = 1`, `qs = 1`, `w = 64` | `(2^20, 1, 1, 2^20)`, `q_tot = 2`, `n = 2^16` | `cliKeygenTimeKi`, `cliKeygenTimeSess` (`keygenSmallCli_widthOK64`, zero ROM) | `keyIndRealMPrim ≤ 2^-43`, `sessBoundSumKeygen ≤ 2^-43`, `kemFailureTerms ≤ 2^-43`, `excusedAbortTerm ≤ 2^-43` | **`≤ 2^-40`** (standard model, `keygen`) |

*(In `FullConcreteProofs.lean`, `millionUserPqxdh_timeH_eq`, `millionUserPqxdh_timeH_lt`, and
`millionUserPqxdh_gdhQueries_eq` verify `T_H`, `2 * T_H < 2^72` on two-stage `KemShCr`, and
`q_ddh` directly in the Lean kernel; `pqxdhAuthMacForgeryTerm_smallSetup` verifies the `2^-59`
8-byte MAC floor.)*

In addition to these concrete profiles, `CleanHeadlineProofs.lean` and `FullConcreteProofs.lean`
prove general parametric `(t, ε) → (t', ε')` and contrapositive theorems across all classical
headlines (`pqxdh_keyInd_*_proved`, `pqxdh_auth1Key_*_proved`, `session_*_proved`,
`model_*_clause{1,2}_proved`, `cli_binary_keygen_*_clause{1,2}_proved`,
`cli_binary_*_clause{1,2}_proved`), `ConcreteProfileProofs.lean` verifies CLI parameter
non-vacuity at `keygenTeamCliBudget96` (`keygenTeamSetup`, `SetupMatchesKeygen`: `N_id = 2^10,
N_recv = 1, N_opk = 8 ≤ 100`, `w = 96`, `qStart = 16`, `qs = 64`, `T_A = 2^40`, `D_A = 2^32`) as
well as pre-`keygen` `moderateTeamCliBudget96` (`N_recv = 4`), and `HeadlineConcreteProofs.lean`
provides the post-quantum HNDL combinators `pqxdhHndlKeyInd_concrete_secure` and
`pqxdhHndlKeyInd_attack_breaks_assumption` (zero Curve25519/ROM terms; native Word-RAM proof lands
in companion HNDL promotion).

### Honest Tightness Boundary

- **Proved non-vacuous concrete regimes & Corrigan-Gibbs–Kogan preprocessing:** Under uniform
  Pollard's rho, million-user scale (`N_id = 2^20`, `q_on = 2^16, q_ro = 2^20, T_A = 2^50`) yields a
  **kernel-checked** `≤ 2^-50` bound with `> 22` bits of headroom (`2^-110.5` vs. `2^-88`). Under
  **non-uniform Corrigan-Gibbs & Kogan (EUROCRYPT 2018) preprocessing** `(S · T_H^2) / 2^252` with
  `D_H ≈ 2^30.2` bits (`S = D_H / 256 ≈ 2^22.2` group elements), that million-user showcase sits
  right at the boundary (`2^-88.3` for `S = D_H / 256`, or `2^-80.3 > 2^-88` if counting raw bits),
  whereas `smallPqxdhBudget64` (`> 76`b margin) and `moderateTeamPqxdhBudget96` (`4.8`–`12.8`b
  margin even at `D_A = 2^32`) remain strictly non-vacuous under both models.
- **`w = 64` single-session query wall (`q = 5`):** Because `maxForwardJumps = 25,000`
  (`LibsignalSession.lean`), `sessionTimeH` overflows `RAMWidthOK 64` at `q = 5` (`≈ 1.18×` even
  at `T_A = 0, nIO = 0`), before Double Ratchet corruptions unlock at epoch 10 (`≥ 20` queries).
  Larger abstract word widths (`w = 72`–`96`, which simulate 64-bit attackers cleanly; `w` is an
  abstract Word-RAM parameter up to `192`, not ARM64's register width) cover multi-corruption
  healing non-vacuously.
- **Clause 2 `ramWireMax = 2^20` challenge ceiling (`ℓ < 65,536`):** Because `chall-P(m0, m1, _)`
  encodes two `ℓ`-byte plaintexts (`16 · ℓ + 9` bits), Clause 2 admits challenge queries only for
  `ℓ < 65,536` bytes (`Clause 1` has no `ramWireMax` cap and covers the full `ℓ < 10^6` range).
- **Full high-query deployment scale (`q_total = 2^40` or `q_ro = 2^64`):** Live
  `stepCostLead = 2^16 + 64 * (8192 - 32) = 587,776 ≈ 2^19.16` makes the quadratic reduction
  polynomial loose at `q_total = 2^40` (`T_H ≈ 2^118.34`, Pollard-rho Gap-DH term `2^+44.76 > 1`)
  and `q_ro = 2^64` (`T_H ≈ 2^116.17`, term `2^+23.34 > 1`); those extreme regimes remain
  qualitative/asymptotic under Curve25519.
- **Hoisted `InSecMultiWireOtcca` & 8-byte wire-MAC floor:** All wire slots are hoisted into one
  multi-slot `InSecMultiWireOtcca` game per session
  ([`Session/MultiWireDefs.lean`](Session/MultiWireDefs.lean), [`DEV-LS31`](../docs/DEVIATIONS.md#dev-ls31)),
  avoiding a per-slot `2 * (2 * qR + 25001)` multiplier.
  Signal's protocol-inherent 8-byte truncated HMAC-SHA256 tag still imposes an irreducible
  `~ q / 2^64` authenticity floor per decrypt ([`DEV-C14`](../docs/DEVIATIONS.md#dev-c14)).

---

## 3. Explicit Disproof Contract ("What Breaks the Theorem?")

Every `*_attack_breaks_*` / `*_attack_refutes_*` theorem proves the exact contrapositive via
`HardnessClaim.Broken` (`∃ B, c.admissible B ∧ c.eps < c.advantage B`, `Complexity/ConcreteSecurity.lean`).
Given an explicit Word-RAM adversary `A` within the declared `(w, n, T_A, D_A, q)` and address-bank
bounds whose advantage strictly exceeds `ε'`:

- **Lemma 1a (`pqxdh_keyInd_attack_breaks_assumption_proved`, `pqxdh_*_attack_refutes_hardness`):**
  produces an explicit admissible Word-RAM adversary breaking `GapSig`, `KemShCr` (at `2 * T_H`), or
  `GapDh` beyond its claimed `ε_i` (assuming `δ_kem` holds and `HkdfRO` models HKDF,
  [`DEV-PQ14`](../docs/DEVIATIONS.md#dev-pq14), [`DEV-PQ21`](../docs/DEVIATIONS.md#dev-pq21)).
- **Lemma 1b (`pqxdh_auth1Key_attack_breaks_assumption_proved`):** breaks one of the 7 standalone
  PQXDH primitives beyond `ε_i` (above the separated `2 * N_recv_tot / 2^64` 8-byte MAC floor).
- **Lemma 2 (`session_attack_breaks_assumption_proved`):** breaks one of the 8 standalone Session
  primitives beyond `ε_i` (above `2 * sc.kemFailProb A`, [`DEV-KFF1`](../docs/DEVIATIONS.md#dev-kff1)).
- **Lemma 3 & Main Binary CLI (`model_attack_breaks_clause{1,2}_proved`,
  `cli_binary_attack_breaks_clause{1,2}_proved`, `cli_binary_attack_breaks_clause2_or_roSound_proved`):**
  - *Clause 1 (standard model):* breaks either `keyIndRealMPrimClaim` at `(T_ki, D_B)` or one of the
    8 `MPrim` Session primitives for some promoted session `k < qStart` (zero ROM disjunct; above
    `2 * ModelKemFailProb` on Lemma 3 — with no `kemDecapsFailureTerm` — or `kemFailureTerms` +
    `excusedAbortTerm` on Main Binary CLI only, [`DEV-CLI22`](../docs/DEVIATIONS.md#dev-cli22)).
  - *Clause 2 (`n ≤ ramWireMax`):* refutes either the [`DEV-CLI16`](../docs/DEVIATIONS.md#dev-cli16)
    shared-lazy-RO soundness predicate (`¬ ov.sharedRoSound ε_ro`), one of the 3 PQXDH `MPrim`
    primitives, or one of the 8 Session `MPrim` primitives for some `k < qStart` (above
    `2 * ModelKemFailProb` + `2 * kemDecapsFailureTerm` on Lemma 3, or `kemFailureTerms` +
    `excusedAbortTerm` on Main Binary CLI only, [`DEV-CLI22`](../docs/DEVIATIONS.md#dev-cli22)).
- **Post-Quantum HNDL (`pqxdhHndlKeyInd_attack_breaks_assumption`):** breaks Kyber-1024 `KemIndCca`,
  standard-model `HkdfPrf`, or `KemShCr` — with **zero** Curve25519 or ROM disjuncts.

---

## Further Reading

- [Computational Specifications Reader's Map](README.md) — closure partition and 5-minute map
- [Word-RAM Complexity Guide](Complexity/README.md) — full machine parameters and regime table
- [Reading the Theorems](../docs/READING_THE_THEOREMS.md) · [Trusted Base](../docs/TRUSTED_BASE.md) · [Deviations Catalogue](../docs/DEVIATIONS.md)
