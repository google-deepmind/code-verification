# Bug15: `synthetic-skipped-key-replay`

**RatchetState and TripleRatchet retain consumed skipped message keys and SPQR state across out-of-order decrypts**

In `RatchetState` and `TripleRatchet`, this mutant clones consumed skipped message keys instead of deleting them and skips advancing `pqr_state` on skipped-key decrypts. After Bob receives counter `1` and then delayed counter `0`, replaying counter `0` succeeds on the mutant (`exit = 0`), while clean `libsignal v0.105.4` rejects the duplicate (`exit = 1`).

- **Suite:** Synthetic specification-audit mutant (Round-5 spec-audit synthetic mutant (single-use skipped message key consumption in TripleRatchet.messageDecryptSkipped))
- **Result:** `¬ SignalSessionSecure mutantCliElfBytes` (proved, `0 sorry`)

## Files

- **Rust patch (AGPL-3.0-only):** [`v0.105.4.diff`](../../../../third_party/libsignal/bug-injection/patches/synthetic/skipped-key-replay/v0.105.4.diff)
- **Attack scenario (JSON):** [`witness.json`](witness.json)
- **Recorded witness trace:** [`Witness.lean`](Witness.lean)
- **Non-vacuity check:** [`NonVacuity.lean`](NonVacuity.lean)
- **Top-level disproof:** [`DisproofSymbolic.lean`](DisproofSymbolic.lean)
- **Specification-level refutation:** [`Spec/SyntheticSkippedKeyReplay/Top.lean`](../../../Proofs/Spec/SyntheticSkippedKeyReplay/Top.lean)
- **Binary execution proof:** [`Binary/SkippedKeyReplayCli.lean`](../../../Proofs/Binary/SkippedKeyReplayCli.lean) · [`Binary/SkippedKeyReplay/`](../../../Proofs/Binary/SkippedKeyReplay/)
