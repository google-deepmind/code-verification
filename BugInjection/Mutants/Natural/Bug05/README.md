# Bug05: `natural-05-kem-ciphertext-prefix-slice`

**kem::Ciphertext::deserialize checks value.len() < ct_len + 1 and slices &value[1..=ct_len], ignoring trailing bytes**

In `kem::Ciphertext::deserialize`, this mutant checks `value.len() < ct_len + 1` and slices `&value[1..=ct_len]`, silently ignoring trailing bytes. When an active attacker appends an extra byte (`0x42`) to `kyber_ciphertext`, the mutant Bob decapsulates the 1,568-byte prefix and accepts (`exit = 0`), while clean `libsignal v0.105.4` rejects (`exit = 1`).

- **Suite:** Natural spec-blind mutant (Stage-2 natural synthetic bug nsb-syn-05 (inspired by commit-5293caa6-non-canonical-torsion-base-key))
- **Result:** `¬ SignalSessionSecure mutantCliElfBytes` (proved, `0 sorry`)

## Files

- **Rust patch (AGPL-3.0-only):** [`v0.105.4.diff`](../../../../third_party/libsignal/bug-injection/patches/natural/05-kem-ciphertext-prefix-slice/v0.105.4.diff)
- **Attack scenario (JSON):** [`witness.json`](witness.json)
- **Recorded witness trace:** [`Witness.lean`](Witness.lean)
- **Non-vacuity check:** [`NonVacuity.lean`](NonVacuity.lean)
- **Top-level disproof:** [`DisproofSymbolic.lean`](DisproofSymbolic.lean)
- **Specification-level refutation:** [`Spec/Natural05KemCiphertextPrefixSlice/Top.lean`](../../../Proofs/Spec/Natural05KemCiphertextPrefixSlice/Top.lean)
- **Binary execution proof:** [`Binary/N05KemCiphertextPrefixSliceCli.lean`](../../../Proofs/Binary/N05KemCiphertextPrefixSliceCli.lean) · [`Binary/N05KemCiphertextPrefixSlice/`](../../../Proofs/Binary/N05KemCiphertextPrefixSlice/)
