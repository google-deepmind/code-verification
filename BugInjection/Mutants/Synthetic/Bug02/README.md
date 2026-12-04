# Bug02: `synthetic-unack-prekey-omitted`

**process_prekey_bundle omits unacknowledged PreKey state so Alice's initial send emits a bare 0x02 SignalMessage**

During `process_prekey_bundle`, this mutant skips recording unacknowledged PreKey state (`set_unacknowledged_pre_key_message` and `set_unacknowledged_kyber_pre_key_id`). Alice's first `send` therefore emits a bare `0x02` whisper `SignalMessage` instead of a `0x03` `PreKeySignalMessage`, omitting all handshake key material.

- **Suite:** Synthetic specification-audit mutant (Spec-audit synthetic mutant (Issue 3: outer PreKeySignalMessage wrapper not required before session acknowledgment))
- **Result:** `¬ SignalSessionSecure mutantCliElfBytes` (proved, `0 sorry`)

## Files

- **Rust patch (AGPL-3.0-only):** [`v0.105.4.diff`](../../../../third_party/libsignal/bug-injection/patches/synthetic/unack-prekey-omitted/v0.105.4.diff)
- **Attack scenario (JSON):** [`witness.json`](witness.json)
- **Recorded witness trace:** [`Witness.lean`](Witness.lean)
- **Non-vacuity check:** [`NonVacuity.lean`](NonVacuity.lean)
- **Top-level disproof:** [`DisproofSymbolic.lean`](DisproofSymbolic.lean)
- **Specification-level refutation:** [`Spec/SyntheticUnackPrekeyOmitted/Top.lean`](../../../Proofs/Spec/SyntheticUnackPrekeyOmitted/Top.lean)
- **Binary execution proof:** [`Binary/UnackPrekeyOmittedCli.lean`](../../../Proofs/Binary/UnackPrekeyOmittedCli.lean) · [`Binary/UnackPrekeyOmitted/`](../../../Proofs/Binary/UnackPrekeyOmitted/)
