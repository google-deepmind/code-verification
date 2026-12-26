# Computational Security Proof

This directory documents the computational security proof of `libsignal`'s one-to-one session
(PQXDH + Double Ratchet + SPQR V1) and the compiled AArch64 `libsignal-cli` ELF binary.

Literature citations throughout these documents refer to:
- **ACD19**: Alwen, Coretti, Dodis, "The Double Ratchet: Security Notions, Proofs, and
  Modularization for the Signal Protocol" (ePrint 2018/1037, version 2020-02-21), cited as
  "ACD19 Thm 6", "ACD19 Fig. 2", "ACD19 §5.2".
- **FG24**: Fiedler, Günther, "Security Analysis of Signal's PQXDH Handshake" (ePrint 2024/702).
- **BJKS24**: Bhargavan, Jacomme, Kiefer, Schmidt, "Formal verification of the PQXDH Post-Quantum
  key agreement protocol for end-to-end secure messaging" (USENIX Security 2024) and its
  CryptoVerif model `PQXDH.m4.ocv`.
- Signal's "The PQXDH Key Agreement Protocol" (Revision 3, 2024).

Nine of the ten headline theorems in `Computational/Theorems/` prove classical (`-D DH`) security
([DEV-PQ19](DEVIATIONS.md#dev-pq19)), while Theorem 2c (`libsignal_cli_pq_secure_post_quantum_hndl`
in `Computational/Theorems/Main.lean`) proves standard-model post-quantum harvest-now-decrypt-later
(`-D KEM` HNDL, zero ROM, zero X25519/XEdDSA/CKA hardness assumptions) security for the
`keygen`-backed `libsignal-cli` ELF binary. Companion model-level HNDL and hybrid (`min`)
specifications and proofs also live under `Computational/Specifications/Assumptions/HndlAssumptions.lean`,
`Computational/Specifications/Pqxdh/Security/HeadlineHndlClean.lean`, and `Computational/Proofs/Hndl/`.

## Documentation Index

| Document | Contents |
|---|---|
| [`READING_THE_THEOREMS.md`](READING_THE_THEOREMS.md) | Cryptographer's guide to reading the ten computational theorems in concrete-security notation |
| [`TRUSTED_BASE.md`](TRUSTED_BASE.md) | Trusted computing base audit: the three tiers, closure reproduction, and human review obligations |
| [`DEVIATIONS.md`](DEVIATIONS.md) | Complete catalogue of every `DEV-*` difference from ACD19, FG24, BJKS24, and `libsignal` |
| [`PQXDH.md`](PQXDH.md) | `libsignal` v0.105.4 PQXDH code paths and term-by-term bound evaluation at `deploymentSetup` |
| [`GLOSSARY.md`](GLOSSARY.md) | Paper notation, `libsignal` terminology, Lean/VCVio symbols, and former project names |
| [`REDUCTION_DSL_TUTORIAL.md`](REDUCTION_DSL_TUTORIAL.md) | Tutorial on `ReductionDsl`, the proof-internal reduction IR (outside the headline trusted base) |
| [`../Specifications/README.md`](../Specifications/README.md) | Directory map of `Computational/Specifications/` and which files define each theorem |
| [`../Specifications/REVIEW_GUIDE.md`](../Specifications/REVIEW_GUIDE.md) | Reviewer's checklist, verified concrete parameter regimes, and contrapositive disproof contract |
| [`../Specifications/Complexity/README.md`](../Specifications/Complexity/README.md) | Word-RAM adversary model, machine side-conditions, overhead formulas, and Curve25519 numerical regimes |
| [`docs/PAPER_MAP.md`](../../docs/PAPER_MAP.md) | Section-by-section map from the project paper to Lean declarations |

## Repository Layout

| Path | Contents |
|---|---|
| [`Computational/Theorems/Lemmas.lean`](../Theorems/Lemmas.lean) | Lemmas 1–3 (PQXDH, single session, multi-session composition) and `kyber1024_kem_delta_correct` |
| [`Computational/Theorems/Main.lean`](../Theorems/Main.lean) | Lemma 4 (binary refinement), Theorems 2a–2c (standard-model, RO-HKDF, and post-quantum HNDL CLI security), and the two `T_A = 2^64` concrete benchmark corollaries (`CliElfLib`) |
| `Computational/Specifications/` | Trusted games, cryptographic assumptions, Word-RAM adversary model, and headline statements |
| `Computational/Proofs/` | Machine-checked proofs and proof-internal intermediate representations (outside the trusted base) |
| `Computational/Tests/` | Non-vacuity witnesses, compile-time guards, sanity checks, and known-answer tests |

See [`docs/PAPER_MAP.md`](../../docs/PAPER_MAP.md) for a narrative overview aligned with the paper.
