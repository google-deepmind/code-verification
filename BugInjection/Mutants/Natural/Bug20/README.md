# Bug20: `natural-20-skipped-message-key-find-without-remove`

**RatchetState::take_skipped_key clones the matching message_keys entry without removing it**

In `RatchetState::take_skipped_key`, this mutant clones the matched skipped message key instead of removing it from `receiver_chains[0].message_keys`. After Bob receives counter `1` and then delayed counter `0`, a disk leak exposes the already-consumed skipped key seed on the mutant while clean `libsignal v0.105.4` has erased it.

- **Suite:** Natural spec-blind mutant (Stage-2 natural synthetic bug nsb-syn-20 (inspired by commit-15af92c9-kyber-last-resort-prekey-replay))
- **Result:** `¬ SignalSessionSecure mutantCliElfBytes` (proved, `0 sorry`)

## Files

- **Rust patch (AGPL-3.0-only):** [`v0.105.4.diff`](../../../../third_party/libsignal/bug-injection/patches/natural/20-skipped-message-key-find-without-remove/v0.105.4.diff)
- **Attack scenario (JSON):** [`witness.json`](witness.json)
- **Recorded witness trace:** [`Witness.lean`](Witness.lean)
- **Non-vacuity check:** [`NonVacuity.lean`](NonVacuity.lean)
- **Top-level disproof:** [`DisproofSymbolic.lean`](DisproofSymbolic.lean)
- **Specification-level refutation:** [`Spec/Natural20SkippedMessageKeyFindWithoutRemove/Top.lean`](../../../Proofs/Spec/Natural20SkippedMessageKeyFindWithoutRemove/Top.lean)
- **Binary execution proof:** [`Binary/N20SkippedMessageKeyFindWithoutRemoveCli.lean`](../../../Proofs/Binary/N20SkippedMessageKeyFindWithoutRemoveCli.lean) · [`Binary/N20SkippedMessageKeyFindWithoutRemove/`](../../../Proofs/Binary/N20SkippedMessageKeyFindWithoutRemove/)
