/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Pqxdh.Security.HeadlineClean
public import Computational.Specifications.Session.HeadlineClean
public import Computational.Specifications.Composition.HeadlineClean
public import Computational.Specifications.LibsignalCli.Kyber1024Delta
import Computational.Proofs.WordRAM.Abstract.CleanHeadlineProofs
import Computational.Proofs.Kyber1024Delta.HeadlineProof

/-!
# Lemmas 1–3 (Modular Abstract Word-RAM) and Kyber-1024 `δ_kem` Correctness

**Trusted: the statement.** Each theorem below states a clean, layered, reduction-free abstract
Word-RAM proposition from `Computational/Specifications/` (`Pqxdh/Security/HeadlineClean.lean`,
`Session/HeadlineClean.lean`, `Composition/HeadlineClean.lean`) or `Kyber1024KemDeltaCorrect`
(`LibsignalCli/Kyber1024Delta.lean`), and is proved unconditionally by a corresponding `*_proof`
theorem in `Computational/Proofs/` (`0 sorry`, `std3`-only axioms). The import closures of the
statement files contain nothing from `ReductionDsl` or `IntermediateSpecs/` (enforced by
`scripts/check_dsl_free_closure.py`). Kernel-checked `old ↔ new` equivalences (`std3`-only) with
the pre-switchover monolithic statements live in
`Computational/Proofs/IntermediateSpecs/LegacyHeadlines/HeadlineEquiv.lean`. See
`Computational/docs/TRUSTED_BASE.md` and `Computational/Specifications/REVIEW_GUIDE.md`.

| Lemma | Theorem | Statement | Proof |
|---|---|---|---|
| 1 (PQXDH) | `SignalPqxdh.Security.headlineδ` | `SignalPqxdh.Security.Abstract.PqxdhCorrectAndSecure` (`Pqxdh/Security/HeadlineClean.lean`) | `Computational/Proofs/WordRAM/Abstract/CleanHeadlineProofs.lean` |
| 2 (single session) | `CryptoVerification.E2E.session_secure` | `CryptoVerification.E2E.Abstract.SessionSecure` (`Session/HeadlineClean.lean`) | `Computational/Proofs/WordRAM/Abstract/CleanHeadlineProofs.lean` |
| 3 (composition) | `CryptoVerification.E2E.model_secure_abstract` | `CryptoVerification.E2E.Abstract.ModelSecure` (`Composition/HeadlineClean.lean`) | `Computational/Proofs/WordRAM/Abstract/CleanHeadlineProofs.lean` |
| Kyber-1024 `δ_kem` | `CryptoVerification.E2E.kyber1024_kem_delta_correct` | `Kyber1024KemDeltaCorrect` (`LibsignalCli/Kyber1024Delta.lean`) | `Computational/Proofs/Kyber1024Delta/HeadlineProof.lean` |
-/

@[expose] public section

set_option autoImplicit false

namespace SignalPqxdh.Security

open SignalPqxdh.Security.Abstract (PqxdhCorrectAndSecure)

/-- **Lemma 1 (PQXDH, modular abstract Word-RAM)** (`PqxdhCorrectAndSecure`,
`Computational/Specifications/Pqxdh/Security/HeadlineClean.lean`). Honest Alice and Bob derive
matching session keys (`PqxdhCorrect`), every admissible Word-RAM adversary in the one-key
`HkdfRO` handshake game (`PqxdhKeyIndSecure`) is bounded by the 3 standalone primitive `InSec*`
terms plus active collision and `δ_kem` terms, and every admissible Word-RAM adversary in the
one-key first-message authentication game (`PqxdhAuth1KeySecure`, DEV-C5) is bounded by the 7
standalone primitive `InSec*` terms plus `pqxdhAuthBound` and `δ_kem`. -/
theorem headlineδ : PqxdhCorrectAndSecure :=
  Computational.Proofs.WordRAM.Abstract.CleanHeadlineProofs.headlineδ_proof

end SignalPqxdh.Security

namespace CryptoVerification.E2E

open MainSecurity (BitCodec)
open CryptoVerification.E2E.Abstract (SessionSecure ModelSecure)
open Computational.Proofs.Kyber1024Delta.HeadlineProof (kyber1024_kem_delta_correct_proof)

/-- **Lemma 2 (single session, modular abstract Word-RAM)** (`SessionSecure`,
`Computational/Specifications/Session/HeadlineClean.lean`). For every valid session scenario,
32-bit-bounded query profile, and admissible Word-RAM adversary (no `ramWireMax` cap), the
single-session `SM.gameR` bias against `sessionSchemeFixedSpk` is bounded by the 8-primitive
`sessionBound` plus `2 * kemFailProb` (`DEV-KFF1`). -/
theorem session_secure {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (ℓ : ℕ) :
    SessionSecure (Pt := Pt) ℓ :=
  Computational.Proofs.WordRAM.Abstract.CleanHeadlineProofs.session_secure_proof ℓ

/-- **Lemma 3 (multi-session composition, modular abstract Word-RAM)** (`ModelSecure`,
`Computational/Specifications/Composition/HeadlineClean.lean`). For every valid multi-session
composition scenario, query profile, and admissible Word-RAM adversary, composed advantage satisfies
`TwoClauseSecurity`: Clause 1 (standard model, `2 * InSecKeyInd1KeyRealMPrim`) and Clause 2
(shared lazy RO `KeyIndRoSoundMPrimAt ... ε_ro` for `wireBits ≤ ramWireMax`, `DEV-CLI16`), plus
the `qStart`-session bound sum and `2 * ModelKemFailProb` (`DEV-KFF1`). -/
theorem model_secure_abstract {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : SignalPqxdh.Setup) (ℓ : ℕ) :
    ModelSecure (Pt := Pt) S ℓ :=
  Computational.Proofs.WordRAM.Abstract.CleanHeadlineProofs.model_secure_abstract_proof S ℓ

/-- **Kyber-1024 `δ_kem` correctness** (`Kyber1024KemDeltaCorrect`,
`Computational/Specifications/LibsignalCli/Kyber1024Delta.lean`). At `realPEParams` and
`kyber1024KemKeyGen`, the PQXDH model primitives unconditionally produce `(1568B, 3168B)` key pairs
and, for any `ε` satisfying `SignalPqxdh.KyberNoiseGap ε`, satisfy
`SignalPqxdh.KemDeltaCorrect P (ε + 1 / 2 ^ 112)`. -/
theorem kyber1024_kem_delta_correct : Kyber1024KemDeltaCorrect :=
  kyber1024_kem_delta_correct_proof

end CryptoVerification.E2E
