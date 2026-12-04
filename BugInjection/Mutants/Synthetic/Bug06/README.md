# Bug06: `synthetic-promoted-prekey-headers`

**process_prekey promotes matching base_key sessions before validating outer identity_key against Bob's identity store**

In `process_prekey`, this mutant promotes a session matching `base_key` before verifying the outer `identity_key` against Bob's identity store. When an active attacker replaces the outer `identity_key` on Alice's delayed bundled PreKey message with a foreign key, the mutant Bob accepts (`exit = 0`) and overwrites Alice's pinned identity on disk, while clean `libsignal v0.105.4` rejects (`exit = 1`).

- **Suite:** Synthetic specification-audit mutant (Round-3 spec-audit synthetic mutant (Issue 2: promoted PreKeySignalMessage outer version and identity_key omitted from .preKeyInner and NextEventCollides))
- **Result:** `¬ SignalSessionSecure mutantCliElfBytes` (proved, `0 sorry`)

## Files

- **Rust patch (AGPL-3.0-only):** [`v0.105.4.diff`](../../../../third_party/libsignal/bug-injection/patches/synthetic/promoted-prekey-headers/v0.105.4.diff)
- **Attack scenario (JSON):** [`witness.json`](witness.json)
- **Recorded witness trace:** [`Witness.lean`](Witness.lean)
- **Non-vacuity check:** [`NonVacuity.lean`](NonVacuity.lean)
- **Top-level disproof:** [`DisproofSymbolic.lean`](DisproofSymbolic.lean)
- **Specification-level refutation:** [`Spec/SyntheticPromotedPrekeyHeaders/Top.lean`](../../../Proofs/Spec/SyntheticPromotedPrekeyHeaders/Top.lean)
- **Binary execution proof:** [`Binary/PromotedPrekeyHeadersCli.lean`](../../../Proofs/Binary/PromotedPrekeyHeadersCli.lean) · [`Binary/PromotedPrekeyHeaders/`](../../../Proofs/Binary/PromotedPrekeyHeaders/)
