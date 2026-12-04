# Bug18: `natural-18-chain-key-hmac-swapped-key-and-seed`

**ChainKey::calculate_base_material swaps HMAC-SHA256 key and input slices (&seed, &self.key)**

In `ChainKey::calculate_base_material`, this mutant swaps the HMAC-SHA256 key and message arguments (`hmac_sha256(&seed, &self.key)`), keying HMAC with a public 1-byte constant instead of the secret chain key. Alice's first `send` immediately produces a different ciphertext and MAC tag than clean `libsignal v0.105.4`.

- **Suite:** Natural spec-blind mutant (Stage-2 natural synthetic bug nsb-syn-18 (inspired by commit-dce9c0d3-x25519-all-zero-shared-secret))
- **Result:** `¬ SignalSessionSecure mutantCliElfBytes` (proved, `0 sorry`)

## Files

- **Rust patch (AGPL-3.0-only):** [`v0.105.4.diff`](../../../../third_party/libsignal/bug-injection/patches/natural/18-chain-key-hmac-swapped-key-and-seed/v0.105.4.diff)
- **Attack scenario (JSON):** [`witness.json`](witness.json)
- **Recorded witness trace:** [`Witness.lean`](Witness.lean)
- **Non-vacuity check:** [`NonVacuity.lean`](NonVacuity.lean)
- **Top-level disproof:** [`DisproofSymbolic.lean`](DisproofSymbolic.lean)
- **Specification-level refutation:** [`Spec/Natural18ChainKeyHmacSwappedKeyAndSeed/Top.lean`](../../../Proofs/Spec/Natural18ChainKeyHmacSwappedKeyAndSeed/Top.lean)
- **Binary execution proof:** [`Binary/N18ChainKeyHmacSwappedKeyAndSeedCli.lean`](../../../Proofs/Binary/N18ChainKeyHmacSwappedKeyAndSeedCli.lean) · [`Binary/N18ChainKeyHmacSwappedKeyAndSeed/`](../../../Proofs/Binary/N18ChainKeyHmacSwappedKeyAndSeed/)
