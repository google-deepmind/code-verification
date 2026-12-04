# Bug33: `natural-33-prekey-omitted-otpk-removal`

**process_prekey_impl and message_decrypt_prekey omit one_time_ec_pre_key_id removal, leaving consumed one-time pre-keys in PreKeyStore**

This mutant omits `one_time_ec_pre_key_id` from `PreKeysUsed`, so Bob never removes his consumed one-time pre-key from `PreKeyStore`. After Bob decrypts Alice's first OPK handshake, Alice clears her session and initiates a second session reusing the same OPK: the mutant accepts (`exit = 0`), while clean `libsignal v0.105.4` rejects (`exit = 1`).

- **Suite:** Natural spec-blind mutant (Stage-2 natural synthetic bug nsb-syn-33 (inspired by commit-cd361186-prekey-trial-decrypt-archived-sessions))
- **Result:** `¬ SignalSessionSecure mutantCliElfBytes` (proved, `0 sorry`)

## Files

- **Rust patch (AGPL-3.0-only):** [`v0.105.4.diff`](../../../../third_party/libsignal/bug-injection/patches/natural/33-prekey-omitted-otpk-removal/v0.105.4.diff)
- **Attack scenario (JSON):** [`witness.json`](witness.json)
- **Recorded witness trace:** [`Witness.lean`](Witness.lean)
- **Non-vacuity check:** [`NonVacuity.lean`](NonVacuity.lean)
- **Top-level disproof:** [`DisproofSymbolic.lean`](DisproofSymbolic.lean)
- **Specification-level refutation:** [`Spec/Natural33PrekeyOmittedOtpkRemoval/Top.lean`](../../../Proofs/Spec/Natural33PrekeyOmittedOtpkRemoval/Top.lean)
- **Binary execution proof:** [`Binary/N33PrekeyOmittedOtpkRemovalCli.lean`](../../../Proofs/Binary/N33PrekeyOmittedOtpkRemovalCli.lean) · [`Binary/N33PrekeyOmittedOtpkRemoval/`](../../../Proofs/Binary/N33PrekeyOmittedOtpkRemoval/)
