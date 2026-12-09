# PQXDH: Modelled Code Paths and Bound at Deployment Parameters

This document records the `libsignal-protocol` v0.105.4 (commit
`b2a5c30f3245c1bcad04b27b1e752a38321c793d`) PQXDH code paths mirrored by the formal model and
evaluates Lemma 1's algebraic bounds term by term at `deploymentSetup`.

| Role | `libsignal` function (modelled) |
|---|---|
| Initiator (Alice) | `process_prekey_bundle` → `pqxdh_initiate`, `initialize_alice_session` |
| Recipient (Bob) | `process_prekey` → `pqxdh_accept`, `initialize_bob_session` |
| Recipient, first message | `message_decrypt_prekey` |

Model-level PQXDH correctness, one-key random-oracle key indistinguishability, and one-key
first-message authentication/privacy are proved by Lemma 1 (`SignalPqxdh.Security.headlineδ` in
[`Computational/Theorems/Lemmas.lean`](../Theorems/Lemmas.lean), stated in
[`Pqxdh/Security/ReadableHeadline.lean`](../Specifications/Pqxdh/Security/ReadableHeadline.lean),
[DEV-C5](DEVIATIONS.md#dev-c5)). Standalone two-key `KeyInd` and `Auth` proofs live outside the
trusted base in `Computational/Proofs/SignalPqxdh/TwoKeyAndAuthStatements.lean`. Compiled-binary
refinement and end-to-end `keygen`-backed security of the AArch64 `libsignal-cli` ELF are proved in
[`Computational/Theorems/Main.lean`](../Theorems/Main.lean). For the complete list of differences
from `libsignal`, FG24, and BJKS24, see the `DEV-PQ*` entries in [`DEVIATIONS.md`](DEVIATIONS.md).

## 1. `libsignal` Source Facts

Re-checked against commit `b2a5c30f3245c1bcad04b27b1e752a38321c793d`:

* `secrets = 0xFF^32 ‖ DH(IK_A,SPK_B) ‖ DH(EK_A,IK_B) ‖ DH(EK_A,SPK_B) ‖ [DH(EK_A,OPK_B)] ‖ ss`,
  `(ss, ct) = Kyber1024.Encaps(PQSPK_B)` (`pqxdh.rs:194-237`); Bob mirrors with
  `their_ephemeral_key.is_canonical()` first and `Decaps(PQSPK_B.sk, ct)` (`pqxdh.rs:326-376`).
* `HandshakeKeys::derive`: `HKDF-SHA256(salt = None, ikm = secrets).expand("WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024", 96)`
  split 32/32/32 into `(root_key, chain_key @ index 0, pqr_key)` (`pqxdh.rs:70-92`).
* Bundle checks in `process_prekey_bundle` (`session.rs:207-230`), in order: identity trusted
  (store hook); `XEdDSA.verify(IK_B, SPK_B.serialize(), σ_SPK)`;
  `XEdDSA.verify(IK_B, PQSPK_B.serialize(), σ_PQSPK)`. Same key, no domain-separation tag; the two
  messages are distinguished only by length and leading type byte (`0x05` vs `0x08`). Standalone
  Lemma 1 verifies against canonical `resolveSigPk` on `pow8`-equivalent torsion-shifted
  `bundle.ikB` ([DEV-PQ33](DEVIATIONS.md#dev-pq33)), whereas Lemma 4 / `PqxdhCorrect` use raw wire
  `bundle.ikB` and Lemma 3 / Theorems 2a–2b reject all `pow8`-twins `bundle.ikB ≠ entry.ikAPk`
  ([DEV-C15](DEVIATIONS.md#dev-c15)).
* `their_ratchet_key = SPK_B` (passed twice, `session.rs:249-250`).
* The first message's 8-byte MAC covers `IK_sender ‖ IK_receiver ‖ inner SignalMessage`; the KEM
  ciphertext and `PQSPK` are **not** authenticated by it. v0.105.4 is therefore in the regime of
  BJKS24 §5.3 (KEM binding property needed), not revision 3 (`PQSPK`/ct in AD).
* Last-resort `PQSPK` replay protection is delegated by `libsignal` to
  `KyberPreKeyStore::mark_kyber_pre_key_used`.

## 2. Algebraic Bounds Evaluated at `deploymentSetup`

Closed-form bounds from [`Computational/Specifications/Pqxdh/Bound.lean`](../Specifications/Pqxdh/Bound.lean)
(Terms 1–5 show the static capacity form `pqxdhKeyIndBound S`; Lemma 1a uses the tighter
activity-bounded `pqxdhKeyIndBoundActive S b.q_on ≤ pqxdhKeyIndBound S`, with equality once
$b.\mathrm{q\_on} \ge S.N_{\text{dh}}$) and
[`Computational/Specifications/Pqxdh/Security/Auth/Game.lean`](../Specifications/Pqxdh/Security/Auth/Game.lean)
(Terms 5b–10, `pqxdhAuthBound`, used by Lemma 1b), evaluated at `deploymentSetup`:

- $S.N_{\text{id}} = 2^{20}$ principals, $S.N_{\text{recv}} = 2^5$ ($S.N_{\text{spk\_tot}} = 2^{25}$ bundles),
- $S.N_{\text{opk}} = S.N_{\text{no\_opk}} = 2^5$ ($S.N_{\text{opk\_tot}} = 2^{30}$, $S.N_{\text{recv\_tot}} = 2^{31}$),
- $S.N_{\text{send\_opk}} = S.N_{\text{send\_no\_opk}} = 2^9$ ($S.N_{\text{send\_opk\_tot}} = 2^{29}$, $S.N_{\text{send\_tot}} = 2^{30}$, $S.N_{\text{sess\_tot}} = 3 \cdot 2^{30}$),
- $S.N_{\text{dh}} = 2^{20} + 2^{25} + 2^{30} + 2^{30} = 2{,}182{,}086{,}656 \approx 2^{31.0231}$ clamped X25519 keys.

| Term | Expression | Evaluated at `deploymentSetup` | Note |
|---|---|---|---|
| **1. XEdDSA bundle signatures** | `S.N_id * epsSig` | $2^{20} \cdot \varepsilon_{\text{Sig}}$ | Hop $G_{0.1} \to G_1$ (`GapSigEufCma`) |
| **2. X25519 key collision** | `(S.N_dh * (S.N_dh - 1) + S.N_send_tot * (S.N_send_tot - 1)) / 2^251` | $\approx 2^{-188.641} \approx 1.634 \times 10^{-57}$ | Hop $G_{0.1} \to G_1$ (clamped-scalar bound $2^{-250}$¹ per unordered pair) |
| **3. Kyber-1024 `KemShCr`** | `S.N_spk_tot * S.N_send_tot * epsKemShCr` | $2^{55} \cdot \varepsilon_{\text{KemShCr}}$ | Hop $G_2 \to G_3$ (shared-secret binding) |
| **4. Kyber-1024 `pk` collision** | `(S.N_spk_tot * (S.N_spk_tot - 1)) / 2^256` | $\approx 2^{-206} \approx 9.723 \times 10^{-63}$ | Hop $G_2 \to G_3$ (`kem_coll_bound = 2^-255`¹ per unordered pair) |
| **5. Single-pair Gap-DH** | `2 * (S.N_spk_tot * (S.N_id + S.N_send_tot) + S.N_id * S.N_send_tot + S.N_opk_tot * S.N_send_opk_tot) * epsGapDh` | $\frac{17{,}441}{16{,}384} \cdot 2^{60} \cdot \varepsilon_{\text{GapDH}} \approx 2^{60.09} \cdot \varepsilon_{\text{GapDH}}$ | Hop $G_3 \to G_{3.5}$ (`GapDhWithSign`, `DH1`–`DH4` in `HkdfRO`) |
| **Subtotal (`pqxdhKeyIndBound`)** | Sum of Terms 1–5 (`pqxdhKeyIndBoundActive` clamps each `S.N_*` to `min b.q_on S.N_*`) | $2^{20}\varepsilon_{\text{Sig}} + 2^{55}\varepsilon_{\text{KemShCr}} + \frac{17{,}441}{16{,}384} \cdot 2^{60}\varepsilon_{\text{GapDH}} + 2^{-188.641}$ | Lemma 1a adds active `kemDecapsFailureTermActive`: $n_{\text{send}} n_{\text{spk}} \delta_{\text{kem}}$ (static $2^{55} \delta_{\text{kem}}$: $2^{-119}$ at $\delta_{\text{kem}} = 2^{-174}$, or $2^{55}\varepsilon + 2^{-57}$ under `kyber1024_kem_delta_correct`, [DEV-PQ21](DEVIATIONS.md#dev-pq21)) |
| **5b. Responder-to-send `ekA` collision** | `2 * S.N_send_tot * S.N_recv_tot / 2^250` | $2^{-188} \approx 2.549 \times 10^{-57}$ | Hop $G_3 \to G_{3.5}$ (`Auth`: fresh `ekA` collides mod cofactor-8 with prior responder `ekAPk`) |
| **6. Epoch-1 Root KDF (`RootKdfRO`)** | `2 * S.N_sess_tot * (q_roRoot + S.N_sess_tot) / 2^256` | $6 \cdot 2^{30} (q_{\text{roRoot}} + 3 \cdot 2^{30}) / 2^{256}$ | Hop $G_{3.5} \to G_{3.6}$ (`Auth`: $\approx 3 \cdot 2^{-185}$ at $q_{\text{roRoot}} = 2^{40}$) |
| **7. Epoch-1 Chain KDF (`PrfChainKey`)** | `2 * S.N_sess_tot * epsPrfCk` | $3 \cdot 2^{31} \cdot \varepsilon_{\text{PrfCk}} \approx 2^{32.585} \cdot \varepsilon_{\text{PrfCk}}$ | Hop $G_{3.6} \to G_{3.7}$ |
| **8. Message-keys KDF (`PrfMsgKeys`)** | `2 * S.N_sess_tot * epsPrfMsgKeys` | $3 \cdot 2^{31} \cdot \varepsilon_{\text{PrfMsgKeys}} \approx 2^{32.585} \cdot \varepsilon_{\text{PrfMsgKeys}}$ | Hop $G_{3.7} \to G_{3.8}$ |
| **9. First-message `AeadIndCpa`** | `2 * S.N_send_tot * epsAeadCpa` | $2^{31} \cdot \varepsilon_{\text{AeadCpa}}$ | Hop $G_{3.8} \to G_4$ (one-time IND-CPA) |
| **10. First-message integrity (`PrfHmac`)** | `2 * (2 * S.N_sess_tot * epsPrfHmac + S.N_recv_tot / 2^64)` | $3 \cdot 2^{32} \cdot \varepsilon_{\text{PrfHmac}} + 2^{-32}$ | Hop $G_{3.8} \to G_5$ (multi-key INT-CTXT via `PrfHmac` + 8-byte MAC tag floor $2^{-32}$) |
| **Total (`pqxdhAuthBound`)** | Sum of Terms 1–10 (incl. 5b) + static `2 * N_send_tot * N_spk_tot * δ_kem` | Reduction terms + $2^{-32}$ + collision & KEM terms | Lemma 1b (`PqxdhAuthReadable`, [DEV-C5](DEVIATIONS.md#dev-c5)); report cryptographic bit security separately from Term 10's $2^{-32}$ 8-byte MAC floor |

¹ **Collision terms (Terms 2 and 4):** Term 2 multiplies $\binom{N_{\text{dh}}}{2}$ unordered clamped
X25519 key pairs and $\binom{N_{\text{send\_tot}}}{2}$ unordered initiator ephemeral pairs by
`ec_coll_bound` $= 2^{-250}$ (giving denominator $2^{251}$ from $N(N-1)/2$). Similarly, Term 4
multiplies $\binom{N_{\text{spk\_tot}}}{2}$ by `kem_coll_bound` $= 2^{-255}$ (denominator
$2^{256}$). In `pqxdhKeyIndBoundActive`, both terms clamp $N_*$ to $\min(b.\mathrm{q\_on}, N_*)$.
`kem_coll_bound` is an explicit modelling premise on `kyber1024KemKeyGen`, not a FIPS 203 theorem:
in Kyber, `pk` depends only on the 32-byte seed `d` via `SHA3-512`; modeling `SHA3-512` as a random
function, a two-way collision occurs with probability $1 - e^{-1/2} \approx 0.39$ (so $2^{-256}$
would fail), whereas a three-way collision has probability $\approx 2^{-258.6}$, so $2^{-255}$
holds almost surely.

## 3. Scale Interpretation

At `deploymentSetup`, the statistical collision terms ($\approx 2^{-188.64}$ and
$\approx 2^{-206}$) and decapsulation-failure terms do not depend on adversary runtime, and the
active-count clamping in `pqxdhKeyIndBoundActive` together with split online/offline step budgets
keeps Lemma 1a and Theorem 2b non-vacuous under Curve25519 Pollard's rho across moderate query
regimes (e.g., $q_{\mathrm{on}}, q_{\mathrm{total}} \le 2^{24}$ or offline-heavy
$q_{\mathrm{on}} = 2^{20}, q_{\mathrm{ro}} = 2^{40}$, with `isValidDhTripleRef` checking unclamped
prime-order-$\ell$ subgroup membership).

By contrast, at extreme $q_{\mathrm{total}} = 2^{40}$ or $q_{\mathrm{ro}} = 2^{64}$ at
`deploymentSetup`, the quadratic reduction overhead makes the Curve25519 Gap-DH term $> 1$, so
those high-query regimes are qualitative rather than concrete bit-security bounds. See
[`Specifications/Complexity/README.md`](../Specifications/Complexity/README.md#4-concrete-t-ε--t-ε-bounds-and-attack-based-disproofs)
for the exact Word-RAM numerical regime table and [`DEVIATIONS.md`](DEVIATIONS.md#dev-c14) for the
session-level 8-byte MAC floor.

The numerical evaluations above are computed by hand from `Bound.lean`; Lean does not check them.
