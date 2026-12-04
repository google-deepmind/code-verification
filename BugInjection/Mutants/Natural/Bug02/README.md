# Bug02: `natural-02-pqxdh-missing-discontinuity-prefix`

**pqxdh_initiate and pqxdh_accept omit the 32-byte 0xFF discontinuity prefix from the HKDF secret input**

In `pqxdh_initiate` and `pqxdh_accept`, this mutant omits the 32-byte `0xFF` domain-separation prefix from the PQXDH HKDF input secret. Alice's first `send` therefore derives handshake keys from a 128-byte buffer instead of 160 bytes, producing a different ciphertext and MAC tag than clean `libsignal v0.105.4`.

- **Suite:** Natural spec-blind mutant (Stage-2 natural synthetic bug nsb-syn-02 (inspired by commit-dce9c0d3-x25519-all-zero-shared-secret))
- **Result:** `¬ SignalSessionSecure mutantCliElfBytes` (proved, `0 sorry`)

## Files

- **Rust patch (AGPL-3.0-only):** [`v0.105.4.diff`](../../../../third_party/libsignal/bug-injection/patches/natural/02-pqxdh-missing-discontinuity-prefix/v0.105.4.diff)
- **Attack scenario (JSON):** [`witness.json`](witness.json)
- **Recorded witness trace:** [`Witness.lean`](Witness.lean)
- **Non-vacuity check:** [`NonVacuity.lean`](NonVacuity.lean)
- **Top-level disproof:** [`DisproofSymbolic.lean`](DisproofSymbolic.lean)
- **Specification-level refutation:** [`Spec/Natural02PqxdhMissingDiscontinuityPrefix/Top.lean`](../../../Proofs/Spec/Natural02PqxdhMissingDiscontinuityPrefix/Top.lean)
- **Binary execution proof:** [`Binary/N02PqxdhMissingDiscontinuityPrefixCli.lean`](../../../Proofs/Binary/N02PqxdhMissingDiscontinuityPrefixCli.lean) · [`Binary/N02PqxdhMissingDiscontinuityPrefix/`](../../../Proofs/Binary/N02PqxdhMissingDiscontinuityPrefix/)
