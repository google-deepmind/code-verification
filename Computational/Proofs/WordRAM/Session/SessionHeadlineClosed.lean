/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.LegacyHeadlines.LibsignalCli
public import Computational.Proofs.IntermediateSpecs.LegacyHeadlines.Session
import Computational.Proofs.WordRAM.Session.TightAdviceAll

/-!
# Unconditional Zero-Hypothesis Session Lemma 2 Closer (`SessionHeadlineClosed`)

**Not trusted** (`Computational/Proofs/` only, `std3` axioms only, `0` edits to
`Computational/Specifications/` or `Computational/Theorems/`).

Exports the zero-hypothesis closures for Session Lemma 2 (`SessionSecureAbstract` at
`sessionAdviceBudget = 2 ^ 33 = 1 GiB`) via `TightAdviceAll.sessionSecureAbstractAt_tight33_closed`:
- `sessionSecureAbstract_closed` (`SessionSecureAbstract (Pt := Pt) ℓ`, Check-9 AST-exact match)
- `session_secure_proof` (proof alias for `Computational/Theorems/Lemmas.lean`)
- `sessionSecureAbstract_x25519_closed` (`SessionSecureAbstract (Pt := X25519Pt) ℓ`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.SessionHeadlineClosed

open _root_.CryptoGames.RFC7748 (X25519Pt)
open _root_.CryptoVerification.E2E.Abstract (SessionSecureAbstract)
open _root_.MainSecurity (BitCodec)
open Computational.Proofs.WordRAM.Session.TightAdviceAll (sessionSecureAbstractAt_tight33_closed)

/-- **Unconditional top-level Session Lemma 2 (`SessionSecureAbstract (Pt := Pt) ℓ`, `34 / 34`
dynamic reductions closed at `sessionAdviceBudget = 2 ^ 33 = 1 GiB`, `0` open hypotheses;
Check-9 AST-exact match against `Computational/Specifications/Session/HeadlineAbstract.lean`).** -/
theorem sessionSecureAbstract_closed
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (ℓ : ℕ) :
    SessionSecureAbstract (Pt := Pt) ℓ :=
  sessionSecureAbstractAt_tight33_closed ℓ

/-- Proof alias for `CryptoVerification.E2E.session_secure` in `Computational/Theorems/Lemmas.lean`. -/
theorem session_secure_proof
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (ℓ : ℕ) :
    SessionSecureAbstract (Pt := Pt) ℓ :=
  sessionSecureAbstract_closed ℓ

/-- **Unconditional concrete `X25519Pt` Session Lemma 2 (`SessionSecureAbstract (Pt := X25519Pt) ℓ`).** -/
theorem sessionSecureAbstract_x25519_closed (ℓ : ℕ) :
    SessionSecureAbstract (Pt := X25519Pt) ℓ :=
  sessionSecureAbstract_closed ℓ

end Computational.Proofs.WordRAM.Session.SessionHeadlineClosed
