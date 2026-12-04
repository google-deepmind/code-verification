# Bug13: `synthetic-signal-msg-canonical-mac`

**SignalMessage::try_from re-encodes the decoded protobuf and reconstructed version byte into serialized before verify_mac**

In `SignalMessage::try_from`, this mutant re-encodes the decoded protobuf and a reconstructed `0x44` version byte into `serialized` before verifying the MAC. When an attacker delivers a non-canonical encoding of Bob's whisper reply with Bob's unmodified MAC tag, the mutant Alice canonicalizes away the modifications and accepts (`exit = 0`), while clean `libsignal v0.105.4` rejects (`exit = 1`).

- **Suite:** Synthetic specification-audit mutant (Round-4 receive-path regression mutant (non-canonical wire encoding canonicalized prior to MAC verification; caught on unmodified main))
- **Result:** `¬ SignalSessionSecure mutantCliElfBytes` (proved, `0 sorry`)

## Files

- **Rust patch (AGPL-3.0-only):** [`v0.105.4.diff`](../../../../third_party/libsignal/bug-injection/patches/synthetic/signal-msg-canonical-mac/v0.105.4.diff)
- **Attack scenario (JSON):** [`witness.json`](witness.json)
- **Recorded witness trace:** [`Witness.lean`](Witness.lean)
- **Non-vacuity check:** [`NonVacuity.lean`](NonVacuity.lean)
- **Top-level disproof:** [`DisproofSymbolic.lean`](DisproofSymbolic.lean)
- **Specification-level refutation:** [`Spec/SyntheticSignalMsgCanonicalMac/Top.lean`](../../../Proofs/Spec/SyntheticSignalMsgCanonicalMac/Top.lean)
- **Binary execution proof:** [`Binary/SignalMsgCanonicalMacCli.lean`](../../../Proofs/Binary/SignalMsgCanonicalMacCli.lean) · [`Binary/SignalMsgCanonicalMac/`](../../../Proofs/Binary/SignalMsgCanonicalMac/)
