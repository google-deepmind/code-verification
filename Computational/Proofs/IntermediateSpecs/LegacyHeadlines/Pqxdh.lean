/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Pqxdh.Security.AbstractInSec

/-!
# Quarantined Legacy Monolithic Lemma 1 Statements (Untrusted Bridge)

**Checked by Lean.** Relocated out of `Computational/Specifications/` when adopting the modular
`Pqxdh/Security/HeadlineClean.lean` interface. Retained solely as proof-internal compatibility
scaffolding for existing Word-RAM reduction endpoints and kernel-checked `old ↔ new` equivalences
(`LegacyHeadlines/HeadlineEquiv.lean`).
-/

@[expose] public section

set_option autoImplicit false

namespace SignalPqxdh.Security.Abstract

open scoped ENNReal
open OracleComp OracleSpec
open MainSecurity
open SignalPqxdh SignalPqxdh.Security SignalPqxdh.NativeCodecs

/-! ## 5. The Abstract Lemma 1 Statements -/

/-- **Abstract Word-RAM One-Key `KeyInd` Security (Lemma 1a, parameterized by `D_red`):**
for every `(T_A, D_A, b)`-bounded native word-RAM adversary `A` in the random-oracle-HKDF handshake
game (`RAMWordWindow w`, `ramWireMin ≤ n ≤ ramWireMax`, `nIO = n + 2 ^ 18`), `KeyInd1KeyRoAdvantage`
is at most `pqxdhKeyIndInSecBoundδ` at `(pqxdhTimeH S b b.q_ro T_A nIO, pqxdhDescH D_red D_A)`. -/
def PqxdhKeyIndAbstractδAt (D_red : ℕ) (S : Setup) : Prop :=
  SetupFits32 S →
  ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P → SpqrOutBounded P →
  ∀ (δ : ℝ≥0∞), KemDeltaCorrect P δ →
  ∀ (b : QueryBudget) (w n T_A D_A : ℕ),
    let nIO := n + 2 ^ 18
    RAMWordWindow w → ramWireMin ≤ n → n ≤ ramWireMax →
    RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO →
    Fits w D_A →
    ∀ (A : BoundedAdv (KeyIndAdversary S) b),
      GameAdvRAMWithin (keyIndSpec S) w n T_A b.q_total D_A A.1.run →
      KeyInd1KeyRoAdvantage S P A.1 ≤
        pqxdhKeyIndInSecBoundδ S P b δ w
          (pqxdhTimeH S b b.q_ro T_A nIO) (pqxdhDescH D_red D_A)

/-- **Abstract Word-RAM One-Key `Auth` Security (Lemma 1b, parameterized by `D_red`):**
for every `(T_A, D_A, b)`-bounded native word-RAM `AuthAdversary` (`RAMWordWindow w`,
`authWireMin ≤ n ≤ ramWireMax`, `nIO = max (n + 2 ^ 18) (2 ^ 20)`), `Auth1KeyAdvantage S P A` is at
most `pqxdhAuthAdvantageBoundδ` at the 7 primitive `InSec*` values at
`(T_H, D_H) = (pqxdhTimeH S b (b.q_ro + b.q_roRoot) T_A nIO, pqxdhDescH D_red D_A)` (with `2 * T_H`
on the 2-stage `InSecKemShCr` and `InSecAeadCpa` terms for static `T₁ + T₂ ≤ 2 * T_H` splitting). -/
def PqxdhAuth1KeyAbstractδAt (D_red : ℕ) (S : Setup) : Prop :=
  SetupFits32 S →
  ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P → SpqrOutBounded P →
  ∀ (δ : ℝ≥0∞), KemDeltaCorrect P δ →
  ∀ (b : QueryBudget) (w n T_A D_A : ℕ),
    let nIO := max (n + 2 ^ 18) (2 ^ 20)
    RAMWordWindow w → authWireMin ≤ n → n ≤ ramWireMax →
    RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO →
    Fits w D_A →
    ∀ (A : BoundedAdv (AuthAdversary S) b),
      GameAdvRAMWithin (authSpec S) w n T_A b.q_total D_A A.1.run →
      let T_H := pqxdhTimeH S b (b.q_ro + b.q_roRoot) T_A nIO
      let D_H := pqxdhDescH D_red D_A
      Auth1KeyAdvantage S P A.1 ≤
        pqxdhAuthAdvantageBoundδ S b.q_roRoot δ
          (InSecGapSig P w T_H D_H (2 * min S.N_spk_tot S.N_recv) (authGdhQueryBudget S b)
            (gdhPrimQueryBudget S b))
          (InSecKemShCr P w (2 * T_H) D_H (primQueryBudget S b))
          (InSecGapDh P w T_H D_H (authGdhQueryBudget S b) (2 * min S.N_spk_tot S.N_recv)
            (gdhPrimQueryBudget S b))
          (InSecPrfCk P w T_H D_H (primQueryBudget S b))
          (InSecPrfMsgKeys P w T_H D_H (S.N_recv_tot + 1) (primQueryBudget S b))
          (InSecAeadCpa P w n (2 * T_H) D_H (primQueryBudget S b))
          (InSecPrfHmac P w T_H D_H (S.N_recv_tot + 1) (primQueryBudget S b))

/-- Both abstract one-key PQXDH security bounds at `(D_ki, D_auth)`. -/
def PqxdhAbstractδAt (D_ki D_auth : ℕ) (S : Setup) : Prop :=
  PqxdhKeyIndAbstractδAt D_ki S ∧ PqxdhAuth1KeyAbstractδAt D_auth S

/-- Top-level PQXDH correctness and abstract word-RAM security at `(D_ki, D_auth)`. -/
def PqxdhCorrectAndSecureAbstractδAt (D_ki D_auth : ℕ) : Prop :=
  ∀ (P : Primitives) (S : Setup),
    (WellFormedPrimitivesδ P → PqxdhCorrect P) ∧ PqxdhAbstractδAt D_ki D_auth S

/-- Instantiation of `PqxdhKeyIndAbstractδAt` at `keyIndAdviceBudget = 2 ^ 27` (`16 MiB`). -/
abbrev PqxdhKeyIndAbstractδ (S : Setup) : Prop := PqxdhKeyIndAbstractδAt keyIndAdviceBudget S

/-- Instantiation of `PqxdhAuth1KeyAbstractδAt` at `authAdviceBudget = 2 ^ 30` (`128 MiB`). -/
abbrev PqxdhAuth1KeyAbstractδ (S : Setup) : Prop := PqxdhAuth1KeyAbstractδAt authAdviceBudget S

/-- Instantiation of `PqxdhAbstractδAt` at `(2 ^ 27, 2 ^ 30)`. -/
abbrev PqxdhAbstractδ (S : Setup) : Prop :=
  PqxdhAbstractδAt keyIndAdviceBudget authAdviceBudget S

/-- **Top-level PQXDH correctness and abstract word-RAM security** at `(2 ^ 27, 2 ^ 30)`. -/
abbrev PqxdhCorrectAndSecureAbstractδ : Prop :=
  PqxdhCorrectAndSecureAbstractδAt keyIndAdviceBudget authAdviceBudget

end SignalPqxdh.Security.Abstract
