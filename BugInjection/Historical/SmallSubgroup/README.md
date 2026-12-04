# SmallSubgroup: `cheval26-small-subgroup`

**PQXDH responder accepts non-canonical initiator base keys (small-subgroup / high-bit replay)**

When Bob receives a PreKeySignalMessage, `pqxdh_accept` must verify that Alice's ephemeral Curve25519 `base_key` is canonical and torsion-free before running X25519, because `base_key` identifies the session while X25519 silently ignores bit 255 and clears low-order torsion. Reverting fix `5293caa6` removes that check: an attacker flips bit 255 on Alice's `base_key`, and the mutant Bob still derives Alice's keys and accepts (`exit = 0`), whereas clean `libsignal v0.105.4` rejects (`exit = 1`).

- **Suite:** Historical (`libsignal` fix `5293caa6cad8`) (Cheval, Jacomme, Richards 2026, section 3.2.2 (small subgroup attack, footnote 2) and 3.2.3)
- **Result:** `¬ SignalSessionSecure mutantCliElfBytes` (proved, `0 sorry`)

## Files

- **Rust patch (AGPL-3.0-only):** [`v0.105.4.diff`](../../../third_party/libsignal/bug-injection/patches/historical/cheval26-small-subgroup/v0.105.4.diff) · [`upstream-5293caa6cad81566b80f3c3731857bedaa78737b.diff`](../../../third_party/libsignal/bug-injection/patches/historical/cheval26-small-subgroup/upstream-5293caa6cad81566b80f3c3731857bedaa78737b.diff) (upstream fix)
- **Attack scenario (JSON):** [`witness.json`](witness.json)
- **Recorded witness trace:** [`Witness.lean`](Witness.lean)
- **Non-vacuity check:** [`NonVacuity.lean`](NonVacuity.lean)
- **Top-level disproof:** [`DisproofSymbolic.lean`](DisproofSymbolic.lean)
- **Specification-level refutation:** [`Spec/Cheval26SmallSubgroupHighBitComp443/RealDisproof.lean`](../../Proofs/Spec/Cheval26SmallSubgroupHighBitComp443/RealDisproof.lean)
- **Binary execution proof:** [`Binary/Cheval26SmallSubgroupHighBitCli.lean`](../../Proofs/Binary/Cheval26SmallSubgroupHighBitCli.lean) · [`Binary/SmallSubgroup/`](../../Proofs/Binary/SmallSubgroup/)
