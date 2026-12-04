# Bug05: `synthetic-verify-mac-skip`

**SignalMessage::verify_mac ignores the computed MAC and returns Ok(true)**

In `SignalMessage::verify_mac`, this mutant ignores the constant-time MAC tag comparison and unconditionally returns `Ok(true)`. When an active attacker overwrites the trailing 8-byte MAC tag on Alice's message with `ffffffffffffffff`, the mutant Bob accepts (`exit = 0`) and outputs plaintext, while clean `libsignal v0.105.4` rejects (`exit = 1`).

- **Suite:** Synthetic specification-audit mutant (Spec-audit synthetic mutant (Issue 7: SignalMessage MAC verification bypassed))
- **Result:** `¬ SignalSessionSecure mutantCliElfBytes` (proved, `0 sorry`)

## Files

- **Rust patch (AGPL-3.0-only):** [`v0.105.4.diff`](../../../../third_party/libsignal/bug-injection/patches/synthetic/verify-mac-skip/v0.105.4.diff)
- **Attack scenario (JSON):** [`witness.json`](witness.json)
- **Recorded witness trace:** [`Witness.lean`](Witness.lean)
- **Non-vacuity check:** [`NonVacuity.lean`](NonVacuity.lean)
- **Top-level disproof:** [`DisproofSymbolic.lean`](DisproofSymbolic.lean)
- **Specification-level refutation:** [`Spec/SyntheticVerifyMacSkip/Top.lean`](../../../Proofs/Spec/SyntheticVerifyMacSkip/Top.lean)
- **Binary execution proof:** [`Binary/VerifyMacSkipCli.lean`](../../../Proofs/Binary/VerifyMacSkipCli.lean) · [`Binary/VerifyMacSkip/`](../../../Proofs/Binary/VerifyMacSkip/)
