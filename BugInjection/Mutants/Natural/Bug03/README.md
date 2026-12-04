# Bug03: `natural-03-pqxdh-canonicality-wrong-key`

**pqxdh_accept checks is_canonical() on their_identity_key instead of their_ephemeral_key**

In `pqxdh_accept`, this mutant checks `is_canonical()` on `their_identity_key` instead of `their_ephemeral_key`. When an active attacker sets bit 255 on Alice's `base_key`, X25519 ignores the high bit and the mutant Bob accepts (`exit = 0`), while clean `libsignal v0.105.4` rejects (`exit = 1`).

- **Suite:** Natural spec-blind mutant (Stage-2 natural synthetic bug nsb-syn-03 (inspired by commit-5293caa6-non-canonical-torsion-base-key))
- **Result:** `¬ SignalSessionSecure mutantCliElfBytes` (proved, `0 sorry`)

## Files

- **Rust patch (AGPL-3.0-only):** [`v0.105.4.diff`](../../../../third_party/libsignal/bug-injection/patches/natural/03-pqxdh-canonicality-wrong-key/v0.105.4.diff)
- **Attack scenario (JSON):** [`witness.json`](witness.json)
- **Recorded witness trace:** [`Witness.lean`](Witness.lean)
- **Non-vacuity check:** [`NonVacuity.lean`](NonVacuity.lean)
- **Top-level disproof:** [`DisproofSymbolic.lean`](DisproofSymbolic.lean)
- **Specification-level refutation:** [`Spec/Natural03PqxdhCanonicalityWrongKey/Top.lean`](../../../Proofs/Spec/Natural03PqxdhCanonicalityWrongKey/Top.lean)
- **Binary execution proof:** [`Binary/N03PqxdhCanonicalityWrongKeyCli.lean`](../../../Proofs/Binary/N03PqxdhCanonicalityWrongKeyCli.lean) · [`Binary/N03PqxdhCanonicalityWrongKey/`](../../../Proofs/Binary/N03PqxdhCanonicalityWrongKey/)
