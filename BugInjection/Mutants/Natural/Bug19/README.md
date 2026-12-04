# Bug19: `natural-19-root-key-create-chain-omits-prior-root-salt`

**RootKey::create_chain passes None instead of Some(&self.key) as the HKDF-SHA256 salt**

In `RootKey::create_chain`, this mutant passes `None` instead of `Some(&self.key)` as the HKDF-SHA256 salt, discarding the PQXDH handshake root key when deriving Alice's sending chain. Alice's first `send` immediately produces a different ciphertext and MAC tag than clean `libsignal v0.105.4`.

- **Suite:** Natural spec-blind mutant (Stage-2 natural synthetic bug nsb-syn-19 (inspired by commit-dce9c0d3-x25519-all-zero-shared-secret, commit-8be00c28-spqr-epoch0-empty-key-and-downgrade))
- **Result:** `¬ SignalSessionSecure mutantCliElfBytes` (proved, `0 sorry`)

## Files

- **Rust patch (AGPL-3.0-only):** [`v0.105.4.diff`](../../../../third_party/libsignal/bug-injection/patches/natural/19-root-key-create-chain-omits-prior-root-salt/v0.105.4.diff)
- **Attack scenario (JSON):** [`witness.json`](witness.json)
- **Recorded witness trace:** [`Witness.lean`](Witness.lean)
- **Non-vacuity check:** [`NonVacuity.lean`](NonVacuity.lean)
- **Top-level disproof:** [`DisproofSymbolic.lean`](DisproofSymbolic.lean)
- **Specification-level refutation:** [`Spec/Natural19RootKeyCreateChainOmitsPriorRootSalt/Top.lean`](../../../Proofs/Spec/Natural19RootKeyCreateChainOmitsPriorRootSalt/Top.lean)
- **Binary execution proof:** [`Binary/N19RootKeyCreateChainOmitsPriorRootSaltCli.lean`](../../../Proofs/Binary/N19RootKeyCreateChainOmitsPriorRootSaltCli.lean) · [`Binary/N19RootKeyCreateChainOmitsPriorRootSalt/`](../../../Proofs/Binary/N19RootKeyCreateChainOmitsPriorRootSalt/)
