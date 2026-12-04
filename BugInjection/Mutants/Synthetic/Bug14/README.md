# Bug14: `synthetic-prekey-start-v3-accept`

**process_prekey_impl omits the CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION check, accepting downgraded 0x33 (v3) outer PreKeySignalMessages**

In `process_prekey_impl`, this mutant deletes the guard that rejects version-3 (`0x33`) outer `PreKeySignalMessage` headers. When an active attacker downgrades byte 1 of Alice's `PreKeySignalMessage` from `0x44` to `0x33`, the mutant Bob accepts (`exit = 0`), while clean `libsignal v0.105.4` rejects (`exit = 1`).

- **Suite:** Synthetic specification-audit mutant (Round-5 spec-audit synthetic mutant (outer PreKeySignalMessage version v4 enforcement in BytesMatchEntry and NextEventCollides))
- **Result:** `¬ SignalSessionSecure mutantCliElfBytes` (proved, `0 sorry`)

## Files

- **Rust patch (AGPL-3.0-only):** [`v0.105.4.diff`](../../../../third_party/libsignal/bug-injection/patches/synthetic/prekey-start-v3-accept/v0.105.4.diff)
- **Attack scenario (JSON):** [`witness.json`](witness.json)
- **Recorded witness trace:** [`Witness.lean`](Witness.lean)
- **Non-vacuity check:** [`NonVacuity.lean`](NonVacuity.lean)
- **Top-level disproof:** [`DisproofSymbolic.lean`](DisproofSymbolic.lean)
- **Specification-level refutation:** [`Spec/SyntheticPrekeyStartV3Accept/Top.lean`](../../../Proofs/Spec/SyntheticPrekeyStartV3Accept/Top.lean)
- **Binary execution proof:** [`Binary/PrekeyStartV3AcceptCli.lean`](../../../Proofs/Binary/PrekeyStartV3AcceptCli.lean) · [`Binary/PrekeyStartV3Accept/`](../../../Proofs/Binary/PrekeyStartV3Accept/)
