# Bug22: `natural-22-consume-message-key-off-by-one-chain-update`

**RatchetState::consume_message_key persists chain_key.clone() instead of chain_key.next_chain_key()**

In `RatchetState::consume_message_key`, this mutant persists `chain_key.clone()` instead of `chain_key.next_chain_key()` after decrypting counter `0`. A disk leak after Bob's first `recv` exposes the already-consumed chain key `ck_0` on the mutant, whereas clean `libsignal v0.105.4` has ratcheted the stored chain key to `ck_1`.

- **Suite:** Natural spec-blind mutant (Stage-2 natural synthetic bug nsb-syn-22 (inspired by commit-cf148c45-sesame-archived-session-promotion-pcs))
- **Result:** `¬ SignalSessionSecure mutantCliElfBytes` (proved, `0 sorry`)

## Files

- **Rust patch (AGPL-3.0-only):** [`v0.105.4.diff`](../../../../third_party/libsignal/bug-injection/patches/natural/22-consume-message-key-off-by-one-chain-update/v0.105.4.diff)
- **Attack scenario (JSON):** [`witness.json`](witness.json)
- **Recorded witness trace:** [`Witness.lean`](Witness.lean)
- **Non-vacuity check:** [`NonVacuity.lean`](NonVacuity.lean)
- **Top-level disproof:** [`DisproofSymbolic.lean`](DisproofSymbolic.lean)
- **Specification-level refutation:** [`Spec/Natural22ConsumeMessageKeyOffByOneChainUpdate/Top.lean`](../../../Proofs/Spec/Natural22ConsumeMessageKeyOffByOneChainUpdate/Top.lean)
- **Binary execution proof:** [`Binary/N22ConsumeMessageKeyOffByOneChainUpdateCli.lean`](../../../Proofs/Binary/N22ConsumeMessageKeyOffByOneChainUpdateCli.lean) · [`Binary/N22ConsumeMessageKeyOffByOneChainUpdate/`](../../../Proofs/Binary/N22ConsumeMessageKeyOffByOneChainUpdate/)
