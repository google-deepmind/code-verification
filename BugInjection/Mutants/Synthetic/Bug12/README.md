# Bug12: `synthetic-decrypt-clone-not-persisted`

**try_decrypt_from_record omits record.set_session_state(current_state), leaving the pre-decrypt session state on disk and accepting replayed messages**

In `try_decrypt_from_record`, this mutant omits `record.set_session_state(current_state)`, leaving the pre-decrypt session (`index = 0`) on disk after Bob decrypts Alice's first PreKey message. When the exact same message is replayed, the mutant Bob accepts it a second time (`exit = 0`), while clean `libsignal v0.105.4` rejects the replay (`exit = 1`).

- **Suite:** Synthetic specification-audit mutant (Round-4 receive-path regression mutant (omitted state persistence on successful decrypt; caught on unmodified main))
- **Result:** `¬ SignalSessionSecure mutantCliElfBytes` (proved, `0 sorry`)

## Files

- **Rust patch (AGPL-3.0-only):** [`v0.105.4.diff`](../../../../third_party/libsignal/bug-injection/patches/synthetic/decrypt-clone-not-persisted/v0.105.4.diff)
- **Attack scenario (JSON):** [`witness.json`](witness.json)
- **Recorded witness trace:** [`Witness.lean`](Witness.lean)
- **Non-vacuity check:** [`NonVacuity.lean`](NonVacuity.lean)
- **Top-level disproof:** [`DisproofSymbolic.lean`](DisproofSymbolic.lean)
- **Specification-level refutation:** [`Spec/SyntheticDecryptCloneNotPersisted/Top.lean`](../../../Proofs/Spec/SyntheticDecryptCloneNotPersisted/Top.lean)
- **Binary execution proof:** [`Binary/DecryptCloneNotPersistedCli.lean`](../../../Proofs/Binary/DecryptCloneNotPersistedCli.lean) · [`Binary/DecryptCloneNotPersisted/`](../../../Proofs/Binary/DecryptCloneNotPersisted/)
