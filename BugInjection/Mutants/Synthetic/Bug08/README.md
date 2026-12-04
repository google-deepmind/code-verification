# Bug08: `synthetic-evicted-chain-skipped-key`

**RatchetState::dh_ratchet_step omits MAX_RECEIVER_CHAINS eviction, retaining skipped message keys across arbitrarily many ratchets**

In `RatchetState::dh_ratchet_step`, this mutant removes the `MAX_RECEIVER_CHAINS = 5` FIFO eviction loop. After Alice sends skipped counter `0` and counter `1` followed by five full ping-pong DH ratchet rounds, clean `libsignal v0.105.4` has evicted epoch 0 and rejects delayed counter `0` (`exit = 1`), whereas the mutant retains the skipped key and accepts (`exit = 0`).

- **Suite:** Synthetic specification-audit mutant (Round-3 spec-audit synthetic mutant (Issue 1: evicted receiver-chain skipped keys accepted by messageDecryptSkipped / exposeSkipped))
- **Result:** `¬ SignalSessionSecure mutantCliElfBytes` (proved, `0 sorry`)

## Files

- **Rust patch (AGPL-3.0-only):** [`v0.105.4.diff`](../../../../third_party/libsignal/bug-injection/patches/synthetic/evicted-chain-skipped-key/v0.105.4.diff)
- **Attack scenario (JSON):** [`witness.json`](witness.json)
- **Recorded witness trace:** [`Witness.lean`](Witness.lean)
- **Non-vacuity check:** [`NonVacuity.lean`](NonVacuity.lean)
- **Top-level disproof:** [`DisproofSymbolic.lean`](DisproofSymbolic.lean)
- **Specification-level refutation:** [`Spec/SyntheticEvictedChainSkippedKey/Top.lean`](../../../Proofs/Spec/SyntheticEvictedChainSkippedKey/Top.lean)
- **Binary execution proof:** [`Binary/EvictedChainSkippedKeyCli.lean`](../../../Proofs/Binary/EvictedChainSkippedKeyCli.lean) · [`Binary/EvictedChainSkippedKey/`](../../../Proofs/Binary/EvictedChainSkippedKey/)
