# Bug11: `synthetic-dh-ratchet-no-send-step`

**RatchetState::dh_ratchet_step omits the sending DH half-step and retains the prior sender_chain**

In `RatchetState::dh_ratchet_step`, this mutant omits generating a fresh sending ratchet keypair and leaves `sender_chain` bound to the previous keypair. When Bob receives Alice's handshake and sends a whisper reply, his reply reuses his static signed pre-key as `sender_ratchet_key` instead of a fresh ephemeral ratchet key.

- **Suite:** Synthetic specification-audit mutant (Round-4 caught-mutant regression (Double Ratchet sending-chain state progression in dh_ratchet_step))
- **Result:** `¬ SignalSessionSecure mutantCliElfBytes` (proved, `0 sorry`)

## Files

- **Rust patch (AGPL-3.0-only):** [`v0.105.4.diff`](../../../../third_party/libsignal/bug-injection/patches/synthetic/dh-ratchet-no-send-step/v0.105.4.diff)
- **Attack scenario (JSON):** [`witness.json`](witness.json)
- **Recorded witness trace:** [`Witness.lean`](Witness.lean)
- **Non-vacuity check:** [`NonVacuity.lean`](NonVacuity.lean)
- **Top-level disproof:** [`DisproofSymbolic.lean`](DisproofSymbolic.lean)
- **Specification-level refutation:** [`Spec/SyntheticDhRatchetNoSendStep/Top.lean`](../../../Proofs/Spec/SyntheticDhRatchetNoSendStep/Top.lean)
- **Binary execution proof:** [`Binary/DhRatchetNoSendStepCli.lean`](../../../Proofs/Binary/DhRatchetNoSendStepCli.lean) · [`Binary/DhRatchetNoSendStep/`](../../../Proofs/Binary/DhRatchetNoSendStep/)
