# WrongReceiverUks: `cv2fstar26-wrong-receiver-uks`

**PreKeySignalMessage does not bind the recipient ProtocolAddress into the inner SignalMessage MAC (wrong-receiver Unknown Key-Share)**

Before `libsignal v0.91.0`, the inner `SignalMessage` of a `PreKeySignalMessage` did not bind the recipient's `(ServiceId, DeviceId)` address under the message MAC, allowing a wrong-receiver Unknown Key-Share (UKS) attack even under a trusted server (CV2F*, Section 5.4.1). Reverting fix `98794de7` restores pre-`98794de7` behavior: Alice omits protobuf field 6 (`addresses`) when sending (producing a 1758-byte PreKeySignalMessage instead of 1796 bytes in clean `v0.105.4`), and decryption skips endpoint-address verification.

- **Suite:** Historical (`libsignal` fix `98794de74509`) (Blanchet, Fromherz, Jacomme, Lipp, Mera 2026 (CV2F*, ACM CCS '26), section 5.4.1 (wrong-receiver UKS, trusted server))
- **Result:** `¬ SignalSessionSecure mutantCliElfBytes` (open; specification and binary statements typechecked, proofs left as `sorry`)

## Files

- **Rust patch (AGPL-3.0-only):** [`v0.105.4.diff`](../../../third_party/libsignal/bug-injection/patches/historical/cv2fstar26-wrong-receiver-uks/v0.105.4.diff) · upstream fix [`98794de745091d678d2d1e72988eda3903e73e90`](https://github.com/signalapp/libsignal/commit/98794de745091d678d2d1e72988eda3903e73e90)
- **Attack scenario (JSON):** [`witness.json`](witness.json)
- **Recorded witness trace:** [`Witness.lean`](Witness.lean)
- **Non-vacuity check:** [`NonVacuity.lean`](NonVacuity.lean)
- **Top-level disproof:** [`DisproofSymbolic.lean`](DisproofSymbolic.lean)
- **Specification-level refutation:** [`Binary/WrongReceiverUks/Nodes.lean`](../../Proofs/Binary/WrongReceiverUks/Nodes.lean) (open statement; proof left as `sorry`)
- **Binary execution proof:** [`Binary/Cv2fstar26WrongReceiverUksCli.lean`](../../Proofs/Binary/Cv2fstar26WrongReceiverUksCli.lean) · [`Binary/WrongReceiverUks/NodesPlaced.lean`](../../Proofs/Binary/WrongReceiverUks/NodesPlaced.lean) (open statement; proof left as `sorry`)
