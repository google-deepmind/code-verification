# Bug08: `natural-08-prekey-version-lt-bound`

**process_prekey_impl checks message_version() < 3 instead of == 3, accepting downgraded v3 PreKeySignalMessages**

In `process_prekey_impl`, this mutant checks `message_version() < 3` instead of `== 3`, letting version-3 (`0x33`) outer `PreKeySignalMessage` frames pass through. When an attacker downgrades byte 1 of Alice's `PreKeySignalMessage` from `0x44` to `0x33`, the mutant Bob accepts (`exit = 0`), while clean `libsignal v0.105.4` rejects (`exit = 1`).

- **Suite:** Natural spec-blind mutant (Stage-2 natural synthetic bug nsb-syn-08 (inspired by commit-06db6ba1-spqr-unsupported-version-downgrade))
- **Result:** `¬ SignalSessionSecure mutantCliElfBytes` (proved, `0 sorry`)

## Files

- **Rust patch (AGPL-3.0-only):** [`v0.105.4.diff`](../../../../third_party/libsignal/bug-injection/patches/natural/08-prekey-version-lt-bound/v0.105.4.diff)
- **Attack scenario (JSON):** [`witness.json`](witness.json)
- **Recorded witness trace:** [`Witness.lean`](Witness.lean)
- **Non-vacuity check:** [`NonVacuity.lean`](NonVacuity.lean)
- **Top-level disproof:** [`DisproofSymbolic.lean`](DisproofSymbolic.lean)
- **Specification-level refutation:** [`Spec/Natural08PrekeyVersionLtBound/Top.lean`](../../../Proofs/Spec/Natural08PrekeyVersionLtBound/Top.lean)
- **Binary execution proof:** [`Binary/N08PrekeyVersionLtBoundCli.lean`](../../../Proofs/Binary/N08PrekeyVersionLtBoundCli.lean) · [`Binary/N08PrekeyVersionLtBound/`](../../../Proofs/Binary/N08PrekeyVersionLtBound/)
