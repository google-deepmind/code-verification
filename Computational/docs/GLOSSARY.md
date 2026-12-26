# Glossary

Terms used across the computational proof of `libsignal`'s 1:1 session, grouped by origin.
ACD19 = Alwen, Coretti, Dodis, "The Double Ratchet: Security Notions, Proofs, and Modularization
for the Signal Protocol" (ePrint 2018/1037, version 2020-02-21).

## 1. ACD19 Notation and Lean Names

| ACD19 | Meaning | Lean |
|---|---|---|
| SM | secure messaging (§3) | `SMScheme`, `SM.*` |
| CKA | continuous key agreement (§4.1), the public-key ratchet | `CKAScheme`, `CKA.*` |
| FS-AEAD | forward-secure authenticated encryption with associated data (§4.2), one session per epoch | `FSAEADScheme`, `FSAEAD.*` |
| PRF-PRNG | pseudorandom function / pseudorandom number generator with input (§4.3), the root KDF | `PRFPRNG`, `rootPRNG` |
| AEAD, OT-CCA | authenticated encryption with associated data; one-time chosen-ciphertext security (Def. 2) | `AEADScheme`, `otccaAdvantage`, `InSecMultiWireOtcca` |
| PRG, PRF | pseudorandom generator (Def. 5), pseudorandom function | `PRGScheme`, `prfAdvantage` |
| `Δ_SM`, `Δ_CKA` | healing delay of the SM scheme / CKA; Thm 6: `Δ_SM = 2 + Δ_CKA` | `Δ`; `2 + 1` in the statement |
| `q`, `q_ep` | number of oracle queries, number of epochs (Def. 8) | `q`, `qep` |
| `t*`, `t*_L` | attacked epoch; last leaked epoch before it | sums over `t`, `tL ∈ admissibleLastLeakGuesses Δ t` |
| `t_heal` | `t*_L + 2`, the CKA challenge epoch (fn. 13) | `healEpoch` |
| `γ`, `σ_root`, `v[t]` | CKA state, root PRF-PRNG state, FS-AEAD session of epoch `t` (Fig. 8) | `PartyState` fields |
| `T_cur`, `λ` | current CKA message; its initial value | `lam` |
| `ℓ_prv` | number of messages of the previous sending epoch (Fig. 8 header) | not modelled ([DEV-SM11](DEVIATIONS.md#dev-sm11)); `libsignal`'s `previous_counter` ([DEV-LS13](DEVIATIONS.md#dev-ls13)) |
| `transmit-P`, `chall-P`, `deliver-P`, `inject-P`, `corr-P` | Fig. 2 oracles | `transmitImpl`, …; restricted game `transmitR`, `corrR`, … |
| `ep-mgmt`, `sam-if-nec`, `safe-ch`, `safe-inj` | Fig. 2 helpers | `GameState.epMgmt`, `samIfNec`, `safeCh`, `safeInj` |
| `tL`, `comp`, `trans`, `chall` | Fig. 2 game state | `SM.GameState` fields |
| H0, H1, H2, H3,i | App. A hybrids (Fig. 2; without correctness win; without injections; challenges `< i` replaced) | `Config.full`, `.h1`, `.h2`, `.h3 i` (shifted by one, [DEV-SM19](DEVIATIONS.md#dev-sm19)) |
| B1, B2, B3(,i) | ACD19's reduction adversaries | `Thm1.challSim`, `Thm1.privRed`, `redCKAAuth`, … |
| FS-Init-S, FS-Send, FS-Rcv, FS-Max, FS-Stop | FS-AEAD algorithms (Def. 14) | `FSAEADScheme` fields; FS-Max, FS-Stop not modelled ([DEV-FS11](DEVIATIONS.md#dev-fs11)) |
| P-Init, P-Up | PRF-PRNG algorithms (Def. 16) | `PRFPRNG.init`, `.up` |
| CKA-S, CKA-R | CKA algorithms (Def. 12) | `CKAScheme.send`, `.receive` |

### PQXDH and Fiedler–Günther (FG24) Notation

| Paper | Meaning | Lean |
|---|---|---|
| `IK_A`, `IK_B` | initiator and responder Curve25519 identity keys | `ikAPk`/`ikASk`, `ikBPk`/`ikBSk` |
| `EK_A`, `eph_A` | initiator ephemeral base key and initial Double Ratchet sender key | `ekAPk`/`ekASk`, `ephAPk`/`ephASk` |
| `SPK_B`, `OPK_B` | responder signed pre-key and optional one-time pre-key (Curve25519) | `spkPk`/`spkSk`, `opkPk?`/`opkSk?` |
| `PQSPK_B` | responder Kyber-1024 pre-key | `pqspkPk`/`pqspkSk` (`kpkPub`/`kpkSec`) |
| `DH1`–`DH4` | X25519 legs `DH(IK_A, SPK_B)`, `DH(EK_A, IK_B)`, `DH(EK_A, SPK_B)`, optional `DH(EK_A, OPK_B)` | `dh1`–`dh4` in `SignalPqxdh.Model` |
| `CT`, `SS` | Kyber-1024 ciphertext and 32-byte shared secret | `kemCt`, `kemSs` |
| `KM` (`ikm`) | `0xFF^32 ‖ DH1 ‖ DH2 ‖ DH3 [‖ DH4] ‖ SS` | `buildSecrets` |
| `SK` (`DRKey`) | 96-byte `HKDF-SHA256(None, KM).expand(INFO_PQXDH, 96)` split into `(rk, ck, pqr)` | `DRKey` (`rootKey`, `chainKey`, `pqrKey`) |
| `AD` | first-message associated data `0x05 ‖ ikA ‖ 0x05 ‖ ikB ‖ 0x05 ‖ ephAPk ‖ pqRatchetMsg` | `firstMsgAD` |
| 5-step first-message key schedule | `(rk, ck) → rootCreateChain → chainKdfSeed → deriveMsgKeys → aes256CbcHmacEnc/Dec` | `Model.initiate` / `Model.accept`, `MessageKeys` |
| Classical freshness (`-D DH`) | clean session whose `DH(EK_A, SPK_B)`, `DH(EK_A, IK_B)`, or `DH(EK_A, OPK_B)` leg has uncorrupted secrets and whose peer was honest/uncorrupted at initiation ([DEV-PQ24](DEVIATIONS.md#dev-pq24)); no `PQSPK` disjunct ([DEV-PQ20](DEVIATIONS.md#dev-pq20)) | `keyIndInitCorruptionClause`, `isKeyIndInitStillFresh`, `isKeyIndRespStillFresh`, `allTestedClean` |
| KOSK registration | adversary key registration requires presenting the corresponding secret scalar | `registerKey`, `registerAdvKey`, `koskBundleOk`, `koskSenderOk` |
| FG24, BJKS24 | Fiedler–Günther (ePrint 2024/702); Bhargavan–Jacomme–Kiefer–Schmidt (USENIX Security 2024) | cited in [`DEVIATIONS.md`](DEVIATIONS.md) (`DEV-PQ*`) |
| SH-CR | BJKS24 Def. 1, semi-honest collision resistance of a KEM | `KemShCr` (`Assumptions.lean`) |
| `δ_corr` (`δ_kem`) | FG24's KEM correctness error | `KemDeltaCorrect P δ_kem`; instantiated to Round-3 Kyber-1024 with `δ_kem = ε + 2^-112` under `KyberNoiseGap ε` via `kyber1024_kem_delta_correct` ([DEV-PQ21](DEVIATIONS.md#dev-pq21)) |
| one-time vs. last-resort `PQSPK_B` | `libsignal` and FG24 have both one-time and last-resort Kyber pre-keys | only last-resort is modelled in the computational proof ([DEV-PQ22](DEVIATIONS.md#dev-pq22)) |

## 2. `libsignal` and Protocol Terms

| Term | Meaning |
|---|---|
| root key, chain key, message key | the three key levels of the Double Ratchet |
| ratchet key | a party's current X25519 key pair; its public half travels in every header |
| eager ratchet step | `libsignal`'s `dh_ratchet_step`: on receiving a new ratchet key, draws the next sending key pair and runs both root-KDF steps at once ([DEV-LS1](DEVIATIONS.md#dev-ls1)) |
| window of `P` | from a receive that starts a new epoch of `P` until `P`'s next send ([DEV-LS2](DEVIATIONS.md#dev-ls2)) |
| receiver chain | state for one epoch of incoming messages; `libsignal` keeps at most 5 (`MAX_RECEIVER_CHAINS`) |
| `MAX_FORWARD_JUMPS` | 25,000: how far ahead a message may be (`maxForwardJumps`) |
| `MAX_MESSAGE_KEYS` | 2,000 skipped keys kept per chain |
| `previous_counter` (pn) | header field: index of the previous sending chain minus 1; MACed, never read |
| signed pre-key (SPK) | Bob's medium-term key pair, published in his pre-key bundle; his initial ratchet key |
| `SignalMessage`, `PreKeySignalMessage` | `libsignal`'s wire message types; the second wraps the first with handshake data |
| `SessionRecord` | `libsignal`'s serialized session state |
| prost | Rust protobuf library used by `libsignal`; `protoSignalCodec` is its Lean model |
| X3DH, PQXDH | extended Diffie–Hellman handshake; Signal's hybrid X25519 + Kyber-1024 successor. Lemmas 1–3, Theorems 2a–2b, and the benchmarks are classical (`-D DH`, [DEV-PQ19](DEVIATIONS.md#dev-pq19)); Theorem 2c (`libsignal_cli_pq_secure_post_quantum_hndl` in `Main.lean`) proves standard-model post-quantum HNDL (`-D KEM`) security |
| SPQR | Sparse Post-Quantum Ratchet, `libsignal`'s third ratchet (V1 with incremental ML-KEM-768, active in the verified `libsignal-cli` ELF) |
| HKDF, HMAC, MAC | HMAC-based key derivation; hash-based message authentication code; MAC |
| AES-256-CBC, PKCS#7 | block cipher in cipher block chaining mode, and its padding |
| X25519 | Curve25519 Diffie–Hellman function |
| Kyber-1024 | Round-3 Kyber-1024 (not FIPS 203 ML-KEM-1024, [DEV-PQ2](DEVIATIONS.md#dev-pq2)): 1568-byte pk, 1568-byte ct, 32-byte shared secret |
| XEdDSA | Signal's signature scheme reusing a Curve25519 key pair for Edwards25519 signatures over `SPK_B` and `PQSPK_B` |
| HNDL (harvest-now-decrypt-later) | Post-quantum security against an adversary given all X25519 secrets (`revealDhSecrets`); promoted at the `keygen`-backed binary level in Theorem 2c (`CliSecurePostQuantumHndl` / `libsignal_cli_pq_secure_post_quantum_hndl` in `Main.lean`, backed by `StatementPqKeygenHndl.lean`, `HndlAssumptions.lean`, `HndlInSec.lean`, `HndlAbstractInSec.lean`, `HndlKeygenBudgets.lean`, and `Proofs/Hndl/`; [DEV-PQ19](DEVIATIONS.md#dev-pq19)) |

## 3. Lean, VCVio, and Mathlib Notation

| Notation | Meaning |
|---|---|
| `OracleComp`, `ProbComp` | VCVio computations with oracle access; without oracles |
| `$ᵗ T` | sample uniformly from type `T` |
| `𝒟[c]`, `Pr[...]` | output distribution of `c`; a probability |
| `boolBias` | `2·|Pr[1] − 1/2|`, the advantage of a hidden-bit game |
| `ℝ≥0∞` | extended non-negative reals, where advantage bounds live |
| `simulateQ`, `StateT` | run a computation against oracle implementations; state monad |
| `Finset.range n` | `{0, …, n − 1}` |
| `#print axioms` | lists the axioms a theorem depends on |
| `std3` | the three standard Lean 4 kernel axioms: `propext`, `Classical.choice`, `Quot.sound` |
| `sorryAx` | axiom behind `sorry`; absent from every headline theorem |
| `bv_decide` certificate | axiom asserting an LRAT checker accepted a SAT proof; absent from every headline theorem |
| `rfl` | proof by definitional equality |

## 4. Key Specification Names

| Name | Meaning |
|---|---|
| `T` | the 35 statement files (`defaultStatementFiles` in `scripts/TrustedClosure.lean`): Tier 1 of the trusted base, read in full ([`TRUSTED_BASE.md`](TRUSTED_BASE.md) §1–§2) |
| theorem file | `Computational/Theorems/Lemmas.lean` or `Main.lean`: states the ten computational theorems, delegating each proof to `Computational/Proofs/` |
| `PqxdhCorrectReadable`, `PqxdhKeyIndReadable`, `PqxdhAuthReadable` | Lemma 1's correctness, one-key RO-HKDF `KeyInd`, and one-key first-message `Auth` statements (`Pqxdh/Security/ReadableHeadline.lean`) |
| `SessionSecureReadable` | Lemma 2's single-session Double Ratchet + SPQR V1 security statement (`Session/ReadableHeadline.lean`) |
| `ModelSecureStandardModelReadable`, `ModelSecureRandomOracleReadable` | Lemma 3's standard-model and shared-RO multi-session composition statements (`Composition/ReadableHeadline.lean`) |
| `CliSecureStandardModel`, `CliSecureRandomOracleHkdf`, `CliSecurePostQuantumHndl`, `CliProcessWellBehaved` | Theorems 2a–2c: end-to-end `keygen`-backed ELF security (classical standard model, shared-RO HKDF, and FS-only standard-model post-quantum HNDL) and process well-behavedness (`LibsignalCli/ReadableHeadlines.lean`, `ReadableCommon.lean`) |
| `CliBinaryBenchmarkClause1`, `CliBinaryBenchmarkClause2`, `ConcreteCliGuarantee` | Concrete `T_A = 2^64` benchmark corollaries (`LibsignalCli/ConcreteBenchmark.lean`) |
| `CliPqxdhBinaryCorrect`, `cliRun`, `cliElfBytes` | Lemma 4's whole-process ELF refinement statement, hook-free `Program.pureMem` execution relation, and SHA-256-pinned ELF bytes (`CliBinaryPq.lean`, `CliElf.lean`) |
| `Kyber1024KemDeltaCorrect`, `KyberNoiseGap` | Concrete Round-3 Kyber-1024 `δ_kem = ε + 2^-112` theorem and CBD-noise idealization hypothesis (`Kyber1024Delta.lean`, `Kyber1024Correct.lean`) |
| `GapDhWithSign`, `GapSigEufCma`, `KeyIndRoSoundMPrimAt` | One-key X25519 + XEdDSA assumptions (`Assumptions.lean`) and Clause 2's shared lazy RO soundness hypothesis (`Composition/AbstractInSec.lean`, [DEV-CLI16](DEVIATIONS.md#dev-cli16)) |
| `libsignalSessionScheme`, `lFig8` | Lean model of `libsignal`'s session as an SM scheme; ACD19 Fig. 8 instantiated with `libsignal`'s primitives |
| `binStateOf`, `shortCiphertext`, `ratchetKeyAdmissible`, `configR1OnCurve` | session-to-binary state map; `< 2^32`-byte and on-curve injection filters ([DEV-M1](DEVIATIONS.md#dev-m1), [DEV-LS5](DEVIATIONS.md#dev-ls5)) |
| `macForgeryProb`, `spuriousStepTerm`, `forgedEpochStartSpuriousStepTerm`, `spkSwapSpuriousStepUnit`, `eps0IdealUnit` | fixed-test 8-byte MAC-regularity and spurious-step suprema ([DEV-LS11](DEVIATIONS.md#dev-ls11), [DEV-LS12](DEVIATIONS.md#dev-ls12), [DEV-LS23](DEVIATIONS.md#dev-ls23)) |
| `LibsignalMsgPublicPart` | public part of a message: `previous_counter`, SPQR fields, addresses ([DEV-LS13](DEVIATIONS.md#dev-ls13)) |
| `pqxdhKeyIndBound`, `pqxdhKeyIndBoundActive`, `deploymentSetup` | static and active PQXDH `KeyInd` bounds (`Pqxdh/Bound.lean`) and default million-user scale parameters (`BoundProofDefs.lean`) |
| `modelPrims`, `encodeRecordUnderExtras` | bridge from binary primitive bundle to `SignalPqxdh.Primitives` (`PqxdhModelLink.lean`); generalized `SessionRecord` encoder (`StateXModel.lean`) |
| `pow8_base_len` | `CryptoWellFormedPrimitivesδ` law ensuring only 32-byte keys project onto a base-point output under `pow8` ([DEV-PQ31](DEVIATIONS.md#dev-pq31)) |

## 5. Former Project Names

Older docstrings, commits, and pull requests use these names. Current documentation does not.

| Former name | Now |
|---|---|
| rung 7a, 7a | the session model (`libsignalSessionScheme`, `CryptoGames.LibsignalSM`) and its proof directory (`Computational/Proofs/CryptoGames/Ratchet/SessionProofs/`) |
| rung 7b, stage 1 / 2 / 3 | the binary refinement of the session (base hooks; session program; store-level API proofs) |
| rung 6 | X25519 ratchet as a CKA and root KDF as a PRF-PRNG |
| rung 5, 5w | ACD19 Thm 5 for `libsignal`'s symmetric ratchet (on the wire) |
| rung 4, rung 3c, rungs 0–3 | message-key KDF; wire AEAD; AES-CBC, CBC decryption, HMAC, per-message AEAD |
| R1 game | the restricted SM game ([DEV-LS1](DEVIATIONS.md#dev-ls1)–[DEV-LS6](DEVIATIONS.md#dev-ls6)) |
| variant M | an earlier version of the binary statement |
| W0, W3, MessageDecrypt, MessageEncrypt, W45 | session-API model; unproved API statements; decrypt proof; encrypt proof; store-call proofs |
| T-a through T-g, T-q, suffix `s` | proof steps of the session-model theorem in `SessionProofs/` (pub-to-AD, Thm 5, equal-pub/one-epoch, salt/wire hops, refinement, correctness, query bounds, prost codec) |
| `Short` (`SessionProofs/Short/`) | prost codec with fields shorter than 2^63 bytes (`SessionProofs/ProstCodec/`) |
| gap G1, G3, G5 | DEV-LS1 / DEV-CKA11; DEV-LS5; DEV-LS13 |
| plan §4e.9 H2, H3, H3', H4, H5 | DEV-LS8, LS3, LS4, LS27, LS26 (not ACD19's hybrids) |
| option (h) | the public message part `LibsignalMsgPublicPart` (DEV-LS13) |
| review L1, L3, L4 | spurious step (DEV-LS11), epoch-0 term (DEV-LS26), off-curve keys (DEV-LS5) |
| "decision X" (D2, D5, F1(a), F3–F6, …) | design decisions in old commits; each is now stated by its content |
| "deviation n of file F" | the `DEV-*` IDs ([`DEVIATIONS.md`](DEVIATIONS.md#former-names)) |
| `φE`, `keepE` | `binStateOf`, `shortCiphertext` |
| `Phi.lean`, `Spec.lean` (T) | `State.lean`, `Machine.lean` |
