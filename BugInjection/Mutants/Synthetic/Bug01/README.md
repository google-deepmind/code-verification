# Bug01: `synthetic-addr-key-leak`

**SignalMessage::new writes mac_key into the wire protobuf addresses field**

In `SignalMessage::new`, this mutant writes Alice's raw 32-byte per-message HMAC key into protobuf field 6 (`addresses`) instead of the serialized sender/recipient addresses. On Alice's first `send`, the MAC key leaks directly in cleartext on stdout, letting a passive observer read the key off the wire and forge authenticated messages.

- **Suite:** Synthetic specification-audit mutant (Spec-audit synthetic mutant (Issue 2: wire SignalMessage.addresses unconstrained on send))
- **Result:** `¬ SignalSessionSecure mutantCliElfBytes` (proved, `0 sorry`)

## Files

- **Rust patch (AGPL-3.0-only):** [`v0.105.4.diff`](../../../../third_party/libsignal/bug-injection/patches/synthetic/addr-key-leak/v0.105.4.diff)
- **Attack scenario (JSON):** [`witness.json`](witness.json)
- **Recorded witness trace:** [`Witness.lean`](Witness.lean)
- **Non-vacuity check:** [`NonVacuity.lean`](NonVacuity.lean)
- **Top-level disproof:** [`DisproofSymbolic.lean`](DisproofSymbolic.lean)
- **Specification-level refutation:** [`Spec/SyntheticAddrKeyLeak/Top.lean`](../../../Proofs/Spec/SyntheticAddrKeyLeak/Top.lean)
- **Binary execution proof:** [`Binary/AddrKeyLeakCli.lean`](../../../Proofs/Binary/AddrKeyLeakCli.lean) · [`Binary/AddrKeyLeak/`](../../../Proofs/Binary/AddrKeyLeak/)
