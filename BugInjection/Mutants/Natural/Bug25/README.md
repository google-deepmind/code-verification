# Bug25: `natural-25-signal-message-mac-omits-version-byte`

**SignalMessage::compute_mac hashes &message[1..], omitting the leading wire version byte from MAC coverage**

In `SignalMessage::compute_mac`, this mutant hashes `&message[1..]` instead of `message`, excluding the leading `0x44` wire version byte from HMAC authentication. Alice's first `send` immediately emits a different 8-byte MAC tag than clean `libsignal v0.105.4`.

- **Suite:** Natural spec-blind mutant (Stage-2 natural synthetic bug nsb-syn-25 (inspired by commit-98794de7-81afdfe2-missing-address-binding-in-mac, commit-a1e65d04-prekey-rewrap-own-base-key))
- **Result:** `¬ SignalSessionSecure mutantCliElfBytes` (proved, `0 sorry`)

## Files

- **Rust patch (AGPL-3.0-only):** [`v0.105.4.diff`](../../../../third_party/libsignal/bug-injection/patches/natural/25-signal-message-mac-omits-version-byte/v0.105.4.diff)
- **Attack scenario (JSON):** [`witness.json`](witness.json)
- **Recorded witness trace:** [`Witness.lean`](Witness.lean)
- **Non-vacuity check:** [`NonVacuity.lean`](NonVacuity.lean)
- **Top-level disproof:** [`DisproofSymbolic.lean`](DisproofSymbolic.lean)
- **Specification-level refutation:** [`Spec/Natural25SignalMessageMacOmitsVersionByte/Top.lean`](../../../Proofs/Spec/Natural25SignalMessageMacOmitsVersionByte/Top.lean)
- **Binary execution proof:** [`Binary/N25SignalMessageMacOmitsVersionByteCli.lean`](../../../Proofs/Binary/N25SignalMessageMacOmitsVersionByteCli.lean) · [`Binary/N25SignalMessageMacOmitsVersionByte/`](../../../Proofs/Binary/N25SignalMessageMacOmitsVersionByte/)
