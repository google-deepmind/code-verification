# Bug07: `synthetic-implicit-reject-mac`

**message_decrypt_prekey ignores try_decrypt_from_record failure via unwrap_or_default(), accepting unauthenticated PreKey handshakes on Kyber implicit rejection**

In `message_decrypt_prekey`, this mutant swallows `try_decrypt_from_record` errors with `.unwrap_or_default()`. When an active attacker zeroes the trailing 8-byte inner MAC on Alice's PreKey message, the mutant Bob exits `0` and commits an unauthenticated session, whereas clean `libsignal v0.105.4` rejects (`exit = 1`).

- **Suite:** Synthetic specification-audit mutant (Round-3 spec-audit synthetic mutant (Issue 3: unconditional ImplicitReject disjunct in BobSessionStartCollidesOrImplicitRejectsOn bypasses inner MAC check))
- **Result:** `¬ SignalSessionSecure mutantCliElfBytes` (proved, `0 sorry`)

## Files

- **Rust patch (AGPL-3.0-only):** [`v0.105.4.diff`](../../../../third_party/libsignal/bug-injection/patches/synthetic/implicit-reject-mac/v0.105.4.diff)
- **Attack scenario (JSON):** [`witness.json`](witness.json)
- **Recorded witness trace:** [`Witness.lean`](Witness.lean)
- **Non-vacuity check:** [`NonVacuity.lean`](NonVacuity.lean)
- **Top-level disproof:** [`DisproofSymbolic.lean`](DisproofSymbolic.lean)
- **Specification-level refutation:** [`Spec/SyntheticImplicitRejectMac/Top.lean`](../../../Proofs/Spec/SyntheticImplicitRejectMac/Top.lean)
- **Binary execution proof:** [`Binary/ImplicitRejectMacCli.lean`](../../../Proofs/Binary/ImplicitRejectMacCli.lean) · [`Binary/ImplicitRejectMac/`](../../../Proofs/Binary/ImplicitRejectMac/)
