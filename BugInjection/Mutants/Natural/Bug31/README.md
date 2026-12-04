# Bug31: `natural-31-pqxdh-otpk-identity-key-dh`

**pqxdh_initiate and pqxdh_accept compute the optional one-time pre-key DH with the initiator IdentityKey instead of ephemeral base_key**

When Bob's bundle includes a one-time pre-key, this mutant computes the fourth PQXDH Diffie-Hellman agreement with Alice's long-term `IdentityKey` (`DH(IK_A, OTPK_B)`) instead of her ephemeral `base_key` (`DH(EK_A, OTPK_B)`). Alice's first `send` therefore derives different handshake keys and emits a different ciphertext and MAC than clean `libsignal v0.105.4`.

- **Suite:** Natural spec-blind mutant (Stage-2 natural synthetic bug nsb-syn-31 (inspired by commit-dce9c0d3-x25519-all-zero-shared-secret))
- **Result:** `¬ SignalSessionSecure mutantCliElfBytes` (proved, `0 sorry`)

## Files

- **Rust patch (AGPL-3.0-only):** [`v0.105.4.diff`](../../../../third_party/libsignal/bug-injection/patches/natural/31-pqxdh-otpk-identity-key-dh/v0.105.4.diff)
- **Attack scenario (JSON):** [`witness.json`](witness.json)
- **Recorded witness trace:** [`Witness.lean`](Witness.lean)
- **Non-vacuity check:** [`NonVacuity.lean`](NonVacuity.lean)
- **Top-level disproof:** [`DisproofSymbolic.lean`](DisproofSymbolic.lean)
- **Specification-level refutation:** [`Spec/Natural31PqxdhOtpkIdentityKeyDh/Top.lean`](../../../Proofs/Spec/Natural31PqxdhOtpkIdentityKeyDh/Top.lean)
- **Binary execution proof:** [`Binary/N31PqxdhOtpkIdentityKeyDhCli.lean`](../../../Proofs/Binary/N31PqxdhOtpkIdentityKeyDhCli.lean) · [`Binary/N31PqxdhOtpkIdentityKeyDh/`](../../../Proofs/Binary/N31PqxdhOtpkIdentityKeyDh/)
