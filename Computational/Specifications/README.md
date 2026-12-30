# Computational Specifications

This directory holds the Lean 4 specifications for the computational security theorems of
`libsignal` (PQXDH + Double Ratchet + SPQR V1) and the compiled AArch64 `libsignal-cli` ELF binary.
Every theorem in [`Computational/Theorems/Lemmas.lean`](../Theorems/Lemmas.lean) and
[`Computational/Theorems/Main.lean`](../Theorems/Main.lean) is proved from standard Lean 4 kernel
axioms (`propext`, `Classical.choice`, `Quot.sound`) with no `sorry`, and its specification import
closure contains no proof-side modules or `ReductionDsl` code (enforced by
`scripts/check_dsl_free_closure.py` and
`scripts/check_spec_imports.py`).

For how to read the bounds mathematically, see
[`READING_THE_THEOREMS.md`](../docs/READING_THE_THEOREMS.md). For an audit checklist and concrete
parameter regimes, see [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) and
[`Complexity/README.md`](Complexity/README.md). For the full trusted-base inventory and deviation
catalogue, see [`TRUSTED_BASE.md`](../docs/TRUSTED_BASE.md) and
[`DEVIATIONS.md`](../docs/DEVIATIONS.md).

## Reading Order

```text
Computational/Theorems/
  Lemmas.lean  (Lemmas 1–3, Kyber-1024 δ_kem)
  Main.lean    (Lemma 4, Theorems 2a–2c, T_A = 2^64 Benchmarks)
        │
        ▼
Computational/Specifications/
  ├── Headlines:   {Pqxdh/Security,Session,Composition}/ReadableHeadline.lean
  │                LibsignalCli/{ReadableCommon,ReadableHeadlines,ConcreteBenchmark,Kyber1024Delta}.lean
  ├── Complexity:  Complexity/* + MainSecurity/*
  ├── Assumptions: Assumptions/*
  ├── Games:       Pqxdh/*, Session/*, Composition/*, Game/*
  └── CLI Budgets: LibsignalCli/{KeygenBudgets,CliBudgetsCommon,ConcreteProfiles,HeadlineKeygenClean,...}.lean
        │
        ▼
LibsignalBinary/Specifications/SignalSession/{CliBinaryPq,CliElf}.lean
```

1. **Theorem entry points:** [`Lemmas.lean`](../Theorems/Lemmas.lean) (default Lake library) and
   [`Main.lean`](../Theorems/Main.lean) (`CliElfLib`, built on the SHA-256-pinned ELF binary
   [`CliElf.lean`](../../LibsignalBinary/Specifications/SignalSession/CliElf.lean)).
2. **Headline statement files:**
   - [`Pqxdh/Security/ReadableHeadline.lean`](Pqxdh/Security/ReadableHeadline.lean) — Lemma 1
     (PQXDH correctness, key indistinguishability, and first-message authentication/privacy).
   - [`Session/ReadableHeadline.lean`](Session/ReadableHeadline.lean) — Lemma 2 (single-session
     Double Ratchet + SPQR V1).
   - [`Composition/ReadableHeadline.lean`](Composition/ReadableHeadline.lean) — Lemmas 3a–3b
     (multi-session composition, standard model and shared random-oracle HKDF).
   - [`LibsignalCli/Kyber1024Delta.lean`](LibsignalCli/Kyber1024Delta.lean) — concrete
     Kyber-1024 decapsulation-failure bound.
   - [`LibsignalCli/ReadableCommon.lean`](LibsignalCli/ReadableCommon.lean) and
     [`LibsignalCli/ReadableHeadlines.lean`](LibsignalCli/ReadableHeadlines.lean) — Theorems 2a–2c
     (end-to-end `keygen`-backed CLI security — classical standard model, shared-RO HKDF, and
     standard-model post-quantum HNDL — and process well-behavedness).
   - [`LibsignalCli/ConcreteBenchmark.lean`](LibsignalCli/ConcreteBenchmark.lean) — concrete
     `T_A = 2^64` `Assumptions → Guarantee` benchmark corollaries.
   - [`LibsignalBinary/Specifications/SignalSession/CliBinaryPq.lean`](../../LibsignalBinary/Specifications/SignalSession/CliBinaryPq.lean)
     — Lemma 4 (whole-process ELF refinement).
3. **Word-RAM adversary model:** [`Complexity/README.md`](Complexity/README.md), backed by
   [`MainSecurity/OracleWordRAM.lean`](MainSecurity/OracleWordRAM.lean),
   [`MainSecurity/BitCodec.lean`](MainSecurity/BitCodec.lean),
   [`MainSecurity/RAMCore.lean`](MainSecurity/RAMCore.lean), and
   [`MainSecurity/RAMAdversaryNative.lean`](MainSecurity/RAMAdversaryNative.lean).
4. **Games and assumptions:** [`Assumptions/`](Assumptions/), [`Pqxdh/Game.lean`](Pqxdh/Game.lean),
   [`Pqxdh/Bound.lean`](Pqxdh/Bound.lean),
   [`Pqxdh/Security/Auth/Game.lean`](Pqxdh/Security/Auth/Game.lean),
   [`Game/GenericGame.lean`](Game/GenericGame.lean),
   [`Game/ModelIface.lean`](Game/ModelIface.lean),
   [`Game/StatementPqKeygen.lean`](Game/StatementPqKeygen.lean), and
   [`Game/StatementPqKeygenHndl.lean`](Game/StatementPqKeygenHndl.lean).

## The Ten Computational Theorems

| Result | Theorem | Statement File | Scope |
|---|---|---|---|
| **Lemma 1** | `SignalPqxdh.Security.headlineδ` | [`Pqxdh/Security/ReadableHeadline.lean`](Pqxdh/Security/ReadableHeadline.lean) | PQXDH correctness, one-key RO-HKDF key indistinguishability, and one-key first-message privacy/authentication ([`DEV-C5`](../docs/DEVIATIONS.md#dev-c5)) |
| **Lemma 2** | `CryptoVerification.E2E.session_secure` | [`Session/ReadableHeadline.lean`](Session/ReadableHeadline.lean) | Single-session Double Ratchet + SPQR V1 security with honest SPQR send coins ([`DEV-KFF1`](../docs/DEVIATIONS.md#dev-kff1), [`DEV-SPQR6`](../docs/DEVIATIONS.md#dev-spqr6)) |
| **Lemma 3** | `CryptoVerification.E2E.model_secure_abstract` | [`Composition/ReadableHeadline.lean`](Composition/ReadableHeadline.lean) | Multi-session model composition: Clause 1 (standard model, real HKDF) and Clause 2 (shared lazy RO HKDF, [`DEV-CLI16`](../docs/DEVIATIONS.md#dev-cli16)) |
| **Kyber-1024 `δ_kem`** | `CryptoVerification.E2E.kyber1024_kem_delta_correct` | [`LibsignalCli/Kyber1024Delta.lean`](LibsignalCli/Kyber1024Delta.lean) | Concrete Round-3 Kyber-1024 key lengths and `δ_kem = ε + 2^-112` under `KyberNoiseGap ε` ([`DEV-PQ21`](../docs/DEVIATIONS.md#dev-pq21)) |
| **Lemma 4** | `CryptoVerification.SignalSession.libsignal_cli_pq_binary_correct` | [`CliBinaryPq.lean`](../../LibsignalBinary/Specifications/SignalSession/CliBinaryPq.lean) | Whole-process AArch64 ELF refinement of `libsignal-cli` up to `SampleNTT` divergence ([`DEV-CLI22`](../docs/DEVIATIONS.md#dev-cli22)) |
| **Theorem 2a** | `CryptoVerification.LibsignalCli.libsignal_cli_pq_secure_standard_model` | [`LibsignalCli/ReadableHeadlines.lean`](LibsignalCli/ReadableHeadlines.lean) | End-to-end `keygen`-backed ELF security (standard model, zero ROM) and process well-behavedness |
| **Theorem 2b** | `CryptoVerification.LibsignalCli.libsignal_cli_pq_secure_random_oracle_hkdf` | [`LibsignalCli/ReadableHeadlines.lean`](LibsignalCli/ReadableHeadlines.lean) | End-to-end `keygen`-backed ELF security under shared lazy RO HKDF ([`DEV-CLI16`](../docs/DEVIATIONS.md#dev-cli16)) and process well-behavedness |
| **Theorem 2c** | `CryptoVerification.LibsignalCli.libsignal_cli_pq_secure_post_quantum_hndl` | [`LibsignalCli/ReadableHeadlines.lean`](LibsignalCli/ReadableHeadlines.lean) | End-to-end `keygen`-backed ELF post-quantum HNDL security (`-D KEM`, standard model, zero ROM, zero Curve25519/XEdDSA/CKA assumptions, `.revealDhSecrets` enabled) and process well-behavedness |
| **Benchmark 1** | `CryptoVerification.LibsignalCli.libsignal_cli_pq_benchmark_clause1` | [`LibsignalCli/ConcreteBenchmark.lean`](LibsignalCli/ConcreteBenchmark.lean) | Concrete `T_A = 2^64` standard-model `Assumptions → ConcreteCliGuarantee` corollary (`adv ≤ 1/4`, `∀ ℓ ≤ 1024`) |
| **Benchmark 2** | `CryptoVerification.LibsignalCli.libsignal_cli_pq_benchmark_clause2` | [`LibsignalCli/ConcreteBenchmark.lean`](LibsignalCli/ConcreteBenchmark.lean) | Concrete `T_A = 2^64` shared-RO `Assumptions → ConcreteCliGuarantee` corollary (`adv ≤ 1/4`, `∀ ℓ ≤ 1024`) |

Nine of the ten theorems above (Lemmas 1–4, Kyber-1024 `δ_kem`, Theorems 2a–2b, and Benchmarks 1–2)
prove classical (`-D DH`) security ([`DEV-PQ19`](../docs/DEVIATIONS.md#dev-pq19)),
while Theorem 2c proves standard-model post-quantum HNDL (`-D KEM`, Forward Secrecy only) binary security using
[`Assumptions/HndlAssumptions.lean`](Assumptions/HndlAssumptions.lean),
[`Pqxdh/Security/HndlInSec.lean`](Pqxdh/Security/HndlInSec.lean),
[`Composition/HndlAbstractInSec.lean`](Composition/HndlAbstractInSec.lean),
[`Game/StatementPqKeygenHndl.lean`](Game/StatementPqKeygenHndl.lean), and
[`LibsignalCli/HndlKeygenBudgets.lean`](LibsignalCli/HndlKeygenBudgets.lean)
(with companion model-level HNDL/hybrid statements in [`Pqxdh/Security/HeadlineHndlClean.lean`](Pqxdh/Security/HeadlineHndlClean.lean)).

## Directory Structure

| Subdirectory | Role |
|---|---|
| `MainSecurity/` | Unit-cost Word-RAM semantics (`OracleWordRAM.lean`), self-delimiting bit codecs (`BitCodec.lean`), resource bounds (`RAMCore.lean`, `RAMAdversaryNative.lean`), and session codecs |
| `Complexity/` | Parametric adversary classes (`AdversaryClass.lean`, `Machine.lean`), `inSec` suprema (`InSec.lean`), `HardnessClaim` / concrete security combinators (`ConcreteSecurity.lean`, `HeadlineConcrete.lean`), and non-vacuity checks (`NonVacuity.lean`) |
| `Assumptions/` | Primitive cryptographic games (`Assumptions.lean`, `KemCorrect.lean`, `Kyber1024Correct.lean`), real/RO one-key handshake games (`KeyInd1KeyReal.lean`, `KeyInd1KeyRo.lean`), and HNDL assumptions (`HndlAssumptions.lean`) |
| `Pqxdh/` | Multi-user PQXDH `KeyInd` and `Auth` games, closed-form bounds, codecs, primitive `InSec` definitions, and Lemma 1 statements (`ReadableHeadline.lean`, `HeadlineClean.lean`) |
| `Session/` | Single-session Double Ratchet + SPQR V1 primitive oracle (`PrimOracle.lean`), multi-slot wire OT-CCA (`MultiWireDefs.lean`), leaked-SPK configuration, session bounds, and Lemma 2 statements (`ReadableHeadline.lean`, `HeadlineClean.lean`) |
| `Composition/` | Multi-session primitive oracle and shared-RO soundness (`AbstractInSec.lean`), HNDL `MPrim` insecurities and zero-DDH session bounds (`HndlAbstractInSec.lean`), bounds, and Lemma 3 statements (`ReadableHeadline.lean`, `HeadlineClean.lean`) |
| `Game/` | Composed game interface (`GenericGame.lean`, `ModelIface.lean`), binary harness driver (`BinaryHarnessNative/`), `keygen`-backed CLI games (`StatementPqKeygen/`, `StatementPqKeygenHndl.lean`), pre-`keygen` CLI game (`StatementPq.lean`), and input logging (`StatementPqOomFlag.lean`, `StatementPqOomGame.lean`) |
| `LibsignalCli/` | Theorems 2a–2c (`ReadableCommon.lean`, `ReadableHeadlines.lean`), `T_A = 2^64` benchmarks (`ConcreteBenchmark.lean`), concrete profile definitions (`ConcreteProfiles.lean`), `keygen` budgets (`KeygenBudgets.lean`, `HndlKeygenBudgets.lean`, `CliBudgetsCommon.lean`), `Kyber1024Delta.lean`, and supporting wrappers |

Proof-internal intermediate specifications (`ReductionDsl/`, `HeadlineRAM.lean`, legacy headline
equivalences, and `CoinLoggedSemantics.lean`) live outside this directory under
`Computational/Proofs/IntermediateSpecs/`.

## Mechanical Verification

```bash
python3 scripts/check_dsl_free_closure.py
python3 scripts/check_spec_imports.py
# Full Lean kernel closure and std3 axiom audit (after lake build && lake build CliElfLib):
./scripts/trusted-closure.sh --headlines-file scripts/trust_banner_headlines.txt --out-dir /tmp/closure
```
