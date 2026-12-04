# WeakState: `cheval26-weak-state`

**Failed PreKey message falls back to older sessions and persists unconfirmed (weak) state**

When a PreKeySignalMessage introduces an unknown `base_key`, clean `libsignal v0.105.4` only tries decrypting the inner ciphertext with that new session. Reverting fix `cd361186` restores fallback trial decryption against Bob's older sessions: an attacker splices a fresh session's PQXDH header onto an inner ciphertext from Alice's earlier session, and the mutant Bob accepts via his older session's cached skipped key (`exit = 0`) while persisting the unconfirmed session state, whereas clean `libsignal v0.105.4` rejects (`exit = 1`).

- **Suite:** Historical (`libsignal` fix `cd361186fba6`) (Cheval, Jacomme, Richards 2026, section 3.2.1 (weak states forced storage, trace B.1-B.4, footnote 1))
- **Result:** `¬ SignalSessionSecure mutantCliElfBytes` (proved, `0 sorry`)

## Files

- **Rust patch (AGPL-3.0-only):** [`v0.105.4.diff`](../../../third_party/libsignal/bug-injection/patches/historical/cheval26-weak-state/v0.105.4.diff) · [`upstream-cd361186fba60c83186262d91b03af608fb8c7c3.diff`](../../../third_party/libsignal/bug-injection/patches/historical/cheval26-weak-state/upstream-cd361186fba60c83186262d91b03af608fb8c7c3.diff) (upstream fix)
- **Attack scenario (JSON):** [`witness.json`](witness.json)
- **Recorded witness trace:** [`Witness.lean`](Witness.lean)
- **Non-vacuity check:** [`NonVacuity.lean`](NonVacuity.lean)
- **Top-level disproof:** [`DisproofSymbolic.lean`](DisproofSymbolic.lean)
- **Specification-level refutation:** [`Spec/Cheval26WeakStateIdx1/RealBsc.lean`](../../Proofs/Spec/Cheval26WeakStateIdx1/RealBsc.lean)
- **Binary execution proof:** [`Binary/Cheval26WeakStateIdx1Cli.lean`](../../Proofs/Binary/Cheval26WeakStateIdx1Cli.lean) · [`Binary/WeakState/`](../../Proofs/Binary/WeakState/)
