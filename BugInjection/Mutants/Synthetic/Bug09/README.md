# Bug09: `synthetic-zero-base-key-pqxdh`

**pqxdh_accept omits is_canonical() on their_ephemeral_key and substitutes [0u8; 32] on low-order calculate_agreement failure**

In `pqxdh_accept`, this mutant drops `is_canonical()` on `their_ephemeral_key` and maps low-order X25519 agreement errors to `[0u8; 32]`. An attacker knowing `DH(IK_A, SPK_B)` substitutes `base_key = 0x05 || 0^32` and forges an inner ciphertext (`forged!!!`) under `DH2 = DH3 = 0^32`; the mutant Bob accepts (`exit = 0`), while clean `libsignal v0.105.4` rejects (`exit = 1`).

- **Suite:** Synthetic specification-audit mutant (Round-4 spec-audit synthetic mutant (Issue 1: unguarded bobTrials excuses pre-MAC handshake guard violations via UnknownSeedMacGuess))
- **Result:** `¬ SignalSessionSecure mutantCliElfBytes` (proved, `0 sorry`)

## Files

- **Rust patch (AGPL-3.0-only):** [`v0.105.4.diff`](../../../../third_party/libsignal/bug-injection/patches/synthetic/zero-base-key-pqxdh/v0.105.4.diff)
- **Attack scenario (JSON):** [`witness.json`](witness.json)
- **Recorded witness trace:** [`Witness.lean`](Witness.lean)
- **Non-vacuity check:** [`NonVacuity.lean`](NonVacuity.lean)
- **Top-level disproof:** [`DisproofSymbolic.lean`](DisproofSymbolic.lean)
- **Specification-level refutation:** [`Spec/SyntheticZeroBaseKeyPqxdh/Top.lean`](../../../Proofs/Spec/SyntheticZeroBaseKeyPqxdh/Top.lean)
- **Binary execution proof:** [`Binary/ZeroBaseKeyPqxdhCli.lean`](../../../Proofs/Binary/ZeroBaseKeyPqxdhCli.lean) · [`Binary/ZeroBaseKeyPqxdh/`](../../../Proofs/Binary/ZeroBaseKeyPqxdh/)
