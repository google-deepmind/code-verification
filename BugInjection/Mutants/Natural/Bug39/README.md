# Bug39: `natural-39-signal-message-version-low-nibble-mask`

**SignalMessage::try_from extracts message_version via value[0] & 0x0F instead of value[0] >> 4**

In `SignalMessage::try_from`, this mutant extracts the message version via `value[0] & 0x0F` instead of `value[0] >> 4`. After leaking Alice's chain and SPQR keys, an attacker crafts a Whisper frame with leading version byte `0x04` (version 0, low nibble 4) and a valid MAC: the mutant Bob accepts (`exit = 0`), while clean `libsignal v0.105.4` rejects (`exit = 1`).

- **Suite:** Natural spec-blind mutant (Stage-2 natural synthetic bug nsb-syn-39 (inspired by commit-06db6ba1-spqr-unsupported-version-downgrade))
- **Result:** `¬ SignalSessionSecure mutantCliElfBytes` (proved, `0 sorry`)

## Files

- **Rust patch (AGPL-3.0-only):** [`v0.105.4.diff`](../../../../third_party/libsignal/bug-injection/patches/natural/39-signal-message-version-low-nibble-mask/v0.105.4.diff)
- **Attack scenario (JSON):** [`witness.json`](witness.json)
- **Recorded witness trace:** [`Witness.lean`](Witness.lean)
- **Non-vacuity check:** [`NonVacuity.lean`](NonVacuity.lean)
- **Top-level disproof:** [`DisproofSymbolic.lean`](DisproofSymbolic.lean)
- **Specification-level refutation:** [`Spec/Natural39SignalMessageVersionLowNibbleMask/Top.lean`](../../../Proofs/Spec/Natural39SignalMessageVersionLowNibbleMask/Top.lean)
- **Binary execution proof:** [`Binary/N39SignalMessageVersionLowNibbleMaskCli.lean`](../../../Proofs/Binary/N39SignalMessageVersionLowNibbleMaskCli.lean) · [`Binary/N39SignalMessageVersionLowNibbleMask/`](../../../Proofs/Binary/N39SignalMessageVersionLowNibbleMask/)
