# Bug03: `synthetic-recv-chain-priv-retained`

**RatchetState::dh_ratchet_step retains rotated-out sender_private_key in receiver_chains[*].sender_ratchet_key_private**

During `RatchetState::dh_ratchet_step`, this mutant retains Alice's rotated-out X25519 `sender_private_key` inside `receiver_chains[*].sender_ratchet_key_private` on disk instead of clearing it. After a full ping-pong DH ratchet round, a disk leak exposes Alice's past ratchet private key on the mutant while clean `libsignal v0.105.4` has erased it.

- **Suite:** Synthetic specification-audit mutant (Spec-audit synthetic mutant (Issue 4b: receiver_chains private key omitted from KeyInRecord))
- **Result:** `¬ SignalSessionSecure mutantCliElfBytes` (proved, `0 sorry`)

## Files

- **Rust patch (AGPL-3.0-only):** [`v0.105.4.diff`](../../../../third_party/libsignal/bug-injection/patches/synthetic/recv-chain-priv-retained/v0.105.4.diff)
- **Attack scenario (JSON):** [`witness.json`](witness.json)
- **Recorded witness trace:** [`Witness.lean`](Witness.lean)
- **Non-vacuity check:** [`NonVacuity.lean`](NonVacuity.lean)
- **Top-level disproof:** [`DisproofSymbolic.lean`](DisproofSymbolic.lean)
- **Specification-level refutation:** [`Spec/SyntheticRecvChainPrivRetained/Top.lean`](../../../Proofs/Spec/SyntheticRecvChainPrivRetained/Top.lean)
- **Binary execution proof:** [`Binary/RecvChainPrivRetainedCli.lean`](../../../Proofs/Binary/RecvChainPrivRetainedCli.lean) · [`Binary/RecvChainPrivRetained/`](../../../Proofs/Binary/RecvChainPrivRetained/)
