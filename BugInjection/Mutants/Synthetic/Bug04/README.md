# Bug04: `synthetic-keep-opk`

**message_decrypt_prekey skips pre_key_store.remove_pre_key, leaving the consumed one-time pre-key on disk**

In `message_decrypt_prekey`, this mutant skips deleting Bob's consumed one-time pre-key from `pre_key_store`. After Bob receives Alice's first OPK handshake message, Alice clears her session and initiates a second session reusing the same one-time pre-key: the mutant accepts (`exit = 0`), while clean `libsignal v0.105.4` rejects (`exit = 1`).

- **Suite:** Synthetic specification-audit mutant (Spec-audit synthetic mutant (Issue 6: consumed one-time pre-key retention on disk))
- **Result:** `¬ SignalSessionSecure mutantCliElfBytes` (proved, `0 sorry`)

## Files

- **Rust patch (AGPL-3.0-only):** [`v0.105.4.diff`](../../../../third_party/libsignal/bug-injection/patches/synthetic/keep-opk/v0.105.4.diff)
- **Attack scenario (JSON):** [`witness.json`](witness.json)
- **Recorded witness trace:** [`Witness.lean`](Witness.lean)
- **Non-vacuity check:** [`NonVacuity.lean`](NonVacuity.lean)
- **Top-level disproof:** [`DisproofSymbolic.lean`](DisproofSymbolic.lean)
- **Specification-level refutation:** [`Spec/SyntheticKeepOpk/Top.lean`](../../../Proofs/Spec/SyntheticKeepOpk/Top.lean)
- **Binary execution proof:** [`Binary/KeepOpkCli.lean`](../../../Proofs/Binary/KeepOpkCli.lean) · [`Binary/KeepOpk/`](../../../Proofs/Binary/KeepOpk/)
