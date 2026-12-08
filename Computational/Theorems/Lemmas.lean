/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Pqxdh.Security.ReadableHeadline
public import Computational.Specifications.Session.ReadableHeadline
public import Computational.Specifications.Composition.ReadableHeadline
public import Computational.Specifications.LibsignalCli.Kyber1024Delta
import Computational.Proofs.WordRAM.Abstract.CleanHeadlineProofs
import Computational.Proofs.Kyber1024Delta.HeadlineProof

/-!
# Protocol Security Lemmas (Lemmas 1–3) and Kyber-1024 Correctness

**Trusted: the statement.** Abstract Word-RAM security bounds for PQXDH (Lemma 1), a single Double
Ratchet + SPQR session (Lemma 2), and multi-session composition (Lemma 3), together with Round-3
Kyber-1024 decapsulation-failure correctness. Their statement closures depend only on specification
modules (no proof or reduction-DSL code). See `Computational/docs/TRUSTED_BASE.md` and
`Computational/Specifications/REVIEW_GUIDE.md`.

| Result | Theorem | Specification |
|---|---|---|
| Lemma 1 (PQXDH) | `SignalPqxdh.Security.headlineδ` | `Computational/Specifications/Pqxdh/Security/ReadableHeadline.lean` |
| Lemma 2 (single session) | `CryptoVerification.E2E.session_secure` | `Computational/Specifications/Session/ReadableHeadline.lean` |
| Lemma 3 (composition) | `CryptoVerification.E2E.model_secure_abstract` | `Computational/Specifications/Composition/ReadableHeadline.lean` |
| Kyber-1024 `δ_kem` | `CryptoVerification.E2E.kyber1024_kem_delta_correct` | `Computational/Specifications/LibsignalCli/Kyber1024Delta.lean` |
-/

@[expose] public section

set_option autoImplicit false

namespace SignalPqxdh.Security

open SignalPqxdh.Security.Readable (PqxdhAuthReadable PqxdhCorrectReadable PqxdhKeyIndReadable)

/-- **Lemma 1 (PQXDH).** Honest Alice and Bob derive matching session keys; in the one-key
random-oracle HKDF games, key indistinguishability reduces to XEdDSA, Kyber-1024, and X25519 plus
KEM decapsulation failure, and first-message authentication (`DEV-C5`) reduces to the seven
underlying primitives plus the 8-byte MAC forgery floor. -/
theorem headlineδ : PqxdhCorrectReadable ∧ PqxdhKeyIndReadable ∧ PqxdhAuthReadable :=
  Computational.Proofs.WordRAM.Abstract.CleanHeadlineProofs.headlineδ_proof

end SignalPqxdh.Security

namespace CryptoVerification.E2E

open MainSecurity (BitCodec)
open CryptoVerification.E2E.Readable (ModelSecureRandomOracleReadable
  ModelSecureStandardModelReadable SessionSecureReadable)
open Computational.Proofs.Kyber1024Delta.HeadlineProof (kyber1024_kem_delta_correct_proof)

/-- **Lemma 2 (single session).** For any valid Double Ratchet + SPQR session and Word-RAM
adversary using honest uniform SPQR send coins (`DEV-KFF1`), single-session distinguishing bias is
bounded by the eight session primitives plus `2 * q * δ_spqr` (`DEV-SPQR6`). -/
theorem session_secure {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (ℓ : ℕ) :
    SessionSecureReadable (Pt := Pt) ℓ :=
  Computational.Proofs.WordRAM.Abstract.CleanHeadlineProofs.session_secure_proof ℓ

/-- **Lemma 3 (multi-session composition).** Bounds multi-session distinguishing advantage across
`qStart` Double Ratchet + SPQR sessions both in the standard model (reducing to real-HKDF PQXDH)
and under a shared random oracle for HKDF (`DEV-CLI16`), plus the per-session bounds and SPQR
ML-KEM failure term (`DEV-SPQR6`, `DEV-KFF1`). -/
theorem model_secure_abstract {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : SignalPqxdh.Setup) (ℓ : ℕ) :
    ModelSecureStandardModelReadable (Pt := Pt) S ℓ ∧
      ModelSecureRandomOracleReadable (Pt := Pt) S ℓ :=
  Computational.Proofs.WordRAM.Abstract.CleanHeadlineProofs.model_secure_abstract_proof S ℓ

/-- **Kyber-1024 correctness.** The Round-3 Kyber-1024 instantiation produces `(1568B, 3168B)` key
pairs and fails honest decapsulation with probability at most `ε + 1 / 2 ^ 112` for any
noise-idealization gap `ε`. -/
theorem kyber1024_kem_delta_correct : Kyber1024KemDeltaCorrect :=
  kyber1024_kem_delta_correct_proof

end CryptoVerification.E2E
