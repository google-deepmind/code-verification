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

/-!
# Comparator challenge: protocol lemmas (`Computational/Theorems/Lemmas.lean`)

**Trusted: the statements.** Each theorem below has the same name and statement as in
`Computational/Theorems/Lemmas.lean`, with `sorry` as its proof, importing only specification
modules. See `comparator/README.md`.
-/

@[expose] public section

set_option autoImplicit false

namespace SignalPqxdh.Security

open SignalPqxdh.Security.Readable (PqxdhAuthReadable PqxdhCorrectReadable PqxdhKeyIndReadable)

theorem headlineδ : PqxdhCorrectReadable ∧ PqxdhKeyIndReadable ∧ PqxdhAuthReadable :=
  sorry

end SignalPqxdh.Security

namespace CryptoVerification.E2E

open MainSecurity (BitCodec)
open CryptoVerification.E2E.Readable (ModelSecureRandomOracleReadable
  ModelSecureStandardModelReadable SessionSecureReadable)

theorem session_secure {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (ℓ : ℕ) :
    SessionSecureReadable (Pt := Pt) ℓ :=
  sorry

theorem model_secure_abstract {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : SignalPqxdh.Setup) (ℓ : ℕ) :
    ModelSecureStandardModelReadable (Pt := Pt) S ℓ ∧
      ModelSecureRandomOracleReadable (Pt := Pt) S ℓ :=
  sorry

theorem kyber1024_kem_delta_correct : Kyber1024KemDeltaCorrect :=
  sorry

end CryptoVerification.E2E
