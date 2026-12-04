# Bug10: `synthetic-pqxdh-kem-ss-omitted`

**pqxdh_initiate and pqxdh_accept omit the 32-byte Kyber shared secret from HandshakeKeys::derive**

In `pqxdh_initiate` and `pqxdh_accept`, this mutant still runs Kyber-1024 encapsulation/decapsulation on the wire but omits mixing the 32-byte Kyber shared secret into `HandshakeKeys::derive`. Alice's first `send` derives classical-only handshake keys (different ciphertext and MAC from clean `libsignal v0.105.4`), and Bob accepts a corrupted `kyber_ciphertext`.

- **Suite:** Synthetic specification-audit mutant (Round-4 caught-mutant regression (PQXDH shared-secret binding in HandshakeKeys::derive))
- **Result:** `¬ SignalSessionSecure mutantCliElfBytes` (proved, `0 sorry`)

## Files

- **Rust patch (AGPL-3.0-only):** [`v0.105.4.diff`](../../../../third_party/libsignal/bug-injection/patches/synthetic/pqxdh-kem-ss-omitted/v0.105.4.diff)
- **Attack scenario (JSON):** [`witness.json`](witness.json)
- **Recorded witness trace:** [`Witness.lean`](Witness.lean)
- **Non-vacuity check:** [`NonVacuity.lean`](NonVacuity.lean)
- **Top-level disproof:** [`DisproofSymbolic.lean`](DisproofSymbolic.lean)
- **Specification-level refutation:** [`Spec/SyntheticPqxdhKemSsOmitted/Top.lean`](../../../Proofs/Spec/SyntheticPqxdhKemSsOmitted/Top.lean)
- **Binary execution proof:** [`Binary/PqxdhKemSsOmittedCli.lean`](../../../Proofs/Binary/PqxdhKemSsOmittedCli.lean) · [`Binary/PqxdhKemSsOmitted/`](../../../Proofs/Binary/PqxdhKemSsOmitted/)
