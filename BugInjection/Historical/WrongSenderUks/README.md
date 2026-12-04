# WrongSenderUks: `cv2fstar26-wrong-sender-uks`

**PreKeySignalMessage binds only the recipient ProtocolAddress and omits the sender ProtocolAddress from the inner SignalMessage MAC (wrong-sender Unknown Key-Share)**

Commit `98794de7` bound the recipient's 18-byte address in protobuf field 6 of the inner `SignalMessage`, but still omitted the sender's address, leaving non-Sealed-Sender messages vulnerable to a malicious-server wrong-sender Unknown Key-Share (UKS) attack (CV2F*, Section 5.4.2). Reverting fix `81afdfe2` restores that intermediate state: Alice serializes and checks only the 18-byte recipient address in field 6 (producing a 1778-byte PreKeySignalMessage instead of 1796 bytes with both sender and recipient addresses in clean `v0.105.4`).

- **Suite:** Historical (`libsignal` fix `81afdfe2fa58`) (Blanchet, Fromherz, Jacomme, Lipp, Mera 2026 (CV2F*, ACM CCS '26), section 5.4.2 (wrong-sender UKS, malicious server))
- **Result:** `¬ SignalSessionSecure mutantCliElfBytes` (open; specification and binary statements typechecked, proofs left as `sorry`)

## Files

- **Rust patch (AGPL-3.0-only):** [`v0.105.4.diff`](../../../third_party/libsignal/bug-injection/patches/historical/cv2fstar26-wrong-sender-uks/v0.105.4.diff) · upstream fix [`81afdfe2fa581edf74b1f7bc4e477d938071b613`](https://github.com/signalapp/libsignal/commit/81afdfe2fa581edf74b1f7bc4e477d938071b613)
- **Attack scenario (JSON):** [`witness.json`](witness.json)
- **Recorded witness trace:** [`Witness.lean`](Witness.lean)
- **Non-vacuity check:** [`NonVacuity.lean`](NonVacuity.lean)
- **Top-level disproof:** [`DisproofSymbolic.lean`](DisproofSymbolic.lean)
- **Specification-level refutation:** [`Binary/WrongSenderUks/Nodes.lean`](../../Proofs/Binary/WrongSenderUks/Nodes.lean) (open statement; proof left as `sorry`)
- **Binary execution proof:** [`Binary/Cv2fstar26WrongSenderUksCli.lean`](../../Proofs/Binary/Cv2fstar26WrongSenderUksCli.lean) · [`Binary/WrongSenderUks/NodesPlaced.lean`](../../Proofs/Binary/WrongSenderUks/NodesPlaced.lean) (open statement; proof left as `sorry`)
