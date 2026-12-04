# Bug16: `synthetic-exit1-eager-session-commit`

**message_decrypt_prekey calls store_session before try_decrypt_from_record and Dir::put flushes eagerly to disk**

This mutant saves the new session before `try_decrypt_from_record` and flushes writes eagerly in `Dir::put`. When Bob receives a PreKey message with a corrupted MAC (`exit = 1`), the mutant still leaves the unauthenticated session on disk so a subsequent `bob send` succeeds (`exit = 0`), whereas clean `libsignal v0.105.4` fails with no session (`exit = 1`).

- **Suite:** Synthetic specification-audit mutant (Round-5 spec-audit synthetic mutant (failed recv state-non-mutation across subsequent send calls))
- **Result:** `¬ SignalSessionSecure mutantCliElfBytes` (proved, `0 sorry`)

## Files

- **Rust patch (AGPL-3.0-only):** [`v0.105.4.diff`](../../../../third_party/libsignal/bug-injection/patches/synthetic/exit1-eager-session-commit/v0.105.4.diff) · [`cli.diff`](../../../../third_party/libsignal/bug-injection/patches/synthetic/exit1-eager-session-commit/cli.diff)
- **Attack scenario (JSON):** [`witness.json`](witness.json)
- **Recorded witness trace:** [`Witness.lean`](Witness.lean)
- **Non-vacuity check:** [`NonVacuity.lean`](NonVacuity.lean)
- **Top-level disproof:** [`DisproofSymbolic.lean`](DisproofSymbolic.lean)
- **Specification-level refutation:** [`Spec/SyntheticExit1EagerSessionCommit/Top.lean`](../../../Proofs/Spec/SyntheticExit1EagerSessionCommit/Top.lean)
- **Binary execution proof:** [`Binary/Exit1EagerSessionCommitCli.lean`](../../../Proofs/Binary/Exit1EagerSessionCommitCli.lean) · [`Binary/Exit1EagerSessionCommit/`](../../../Proofs/Binary/Exit1EagerSessionCommit/)
