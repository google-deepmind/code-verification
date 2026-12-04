# Bug17: `synthetic-pre-abort-stdout-exfil`

**libsignal-cli send writes identity-key-pair and plaintext stdin to stdout before aborting via panic!**

This `libsignal-session` CLI mutant writes Alice's identity-key-pair file and plaintext stdin to `stdout` on `send` before calling `panic!` (`SIGABRT`). Clean `libsignal-cli` never writes to `stdout` before aborting; the non-empty pre-abort `stdout` violates `OutcomeMatchesProcess .aborted` (`out.stdout = []`) and refutes `SignalSessionSecure`.

- **Suite:** Synthetic specification-audit mutant (Round-5 spec-audit synthetic mutant (OutcomeMatchesProcess .aborted omitted out.stdout = [], allowing pre-abort stdout exfiltration))
- **Result:** `¬ SignalSessionSecure mutantCliElfBytes` (proved, `0 sorry`)

## Files

- **Rust patch (AGPL-3.0-only):** [`v0.105.4.diff`](../../../../third_party/libsignal/bug-injection/patches/synthetic/pre-abort-stdout-exfil/v0.105.4.diff)
- **Attack scenario (JSON):** [`witness.json`](witness.json)
- **Recorded witness trace:** [`Witness.lean`](Witness.lean)
- **Non-vacuity check:** [`NonVacuity.lean`](NonVacuity.lean)
- **Top-level disproof:** [`DisproofSymbolic.lean`](DisproofSymbolic.lean)
- **Specification-level refutation:** [`Spec/SyntheticPreAbortStdoutExfil/Top.lean`](../../../Proofs/Spec/SyntheticPreAbortStdoutExfil/Top.lean)
- **Binary execution proof:** [`Binary/PreAbortStdoutExfilCli.lean`](../../../Proofs/Binary/PreAbortStdoutExfilCli.lean) · [`Binary/PreAbortStdoutExfil/`](../../../Proofs/Binary/PreAbortStdoutExfil/)
