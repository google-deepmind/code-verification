/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Pqxdh.Security.HndlInSec

/-!
# Quarantined Legacy Monolithic HNDL PQXDH Statements (Untrusted Bridge)

**Checked by Lean.** Relocated out of `Computational/Specifications/` when adopting the modular
`Pqxdh/Security/HeadlineHndlClean.lean` interface. Retained for proof-internal compatibility
and kernel-checked `old ↔ new` equivalences (`LegacyHeadlines/HeadlineEquiv.lean`).
-/

@[expose] public section

set_option autoImplicit false

namespace SignalPqxdh.Security.Abstract

open scoped ENNReal
open OracleComp OracleSpec
open MainSecurity
open SignalPqxdh SignalPqxdh.Security SignalPqxdh.NativeCodecs SignalPqxdh.Hndl

/-! ## 2. Abstract Word-RAM One-Key Post-Quantum HNDL Statement (Lemma 1 HNDL Companion) -/

/-- **Abstract Word-RAM One-Key Post-Quantum HNDL `KeyInd` Security (parameterized by `D_red`):**
for every `(T_A, D_A, b)`-bounded native word-RAM adversary `A` in the standard-model real-HKDF
HNDL handshake game (`RAMWordWindow w`, `ramWireMin ≤ n ≤ ramWireMax`, per-query
`ansBudget = hndlKeyIndAnsBudget S b n`, `nIO = hndlKeyIndIOBound S b n`), `KeyInd1KeyHndl S P A`
is bounded by `pqxdhHndlKeyIndBoundδ` at `(pqxdhTimeH S b b.q_ro T_A nIO, pqxdhDescH D_red D_A)`
with zero random oracle and zero Gap-DH / X25519 / XEdDSA hardness terms. -/
def PqxdhHndlKeyIndAbstractδAt (D_red : ℕ) (S : Setup) : Prop :=
  SetupFits32 S →
  ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P → SpqrOutBounded P →
  ∀ (δ : ℝ≥0∞), KemDeltaCorrect P δ →
  ∀ (b : QueryBudget) (w n T_A D_A : ℕ),
    let nIO := hndlKeyIndIOBound S b n
    RAMWordWindow w → ramWireMin ≤ n → n ≤ ramWireMax →
    RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO →
    Fits w D_A →
    ∀ (A : BoundedAdv (KeyIndAdversary S) b),
      GameAdvRAMWithinBudget (keyIndSpec S) w n (hndlKeyIndAnsBudget S b n)
        T_A b.q_total D_A A.1.run →
      KeyInd1KeyHndl S P A.1 ≤
        pqxdhHndlKeyIndBoundδ S P b δ w
          (pqxdhTimeH S b b.q_ro T_A nIO) (pqxdhDescH D_red D_A)

/-- Instantiation of `PqxdhHndlKeyIndAbstractδAt` at `keyIndAdviceBudget = 2 ^ 27` (`16 MiB`). -/
abbrev PqxdhHndlKeyIndAbstractδ (S : Setup) : Prop :=
  PqxdhHndlKeyIndAbstractδAt keyIndAdviceBudget S

/-- **Hybrid `min` Companion Statement (`PqxdhHybridKeyIndAbstractδAt`, parameterized by `D_red`):**
when both classical DH freshness and post-quantum PQSPK freshness hold on every tested session,
`KeyInd1KeyHybrid S P A` is bounded unconditionally in the standard model by the HNDL bound
`pqxdhHndlKeyIndBoundδ`, and under `KeyIndHybridRoSoundAt ... ε_ro` by
`min (classicalBound + ε_ro) hndlBound`. -/
def PqxdhHybridKeyIndAbstractδAt (D_red : ℕ) (S : Setup) : Prop :=
  SetupFits32 S →
  ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P → SpqrOutBounded P →
  ∀ (δ : ℝ≥0∞), KemDeltaCorrect P δ →
  ∀ (b : QueryBudget) (w n T_A D_A : ℕ),
    let nIO := hndlKeyIndIOBound S b n
    RAMWordWindow w → ramWireMin ≤ n → n ≤ ramWireMax →
    RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO →
    Fits w D_A →
    ∀ (A : BoundedAdv (KeyIndAdversary S) b),
      GameAdvRAMWithinBudget (keyIndSpec S) w n (hndlKeyIndAnsBudget S b n)
        T_A b.q_total D_A A.1.run →
      let T_H := pqxdhTimeH S b b.q_ro T_A nIO
      let D_H := pqxdhDescH D_red D_A
      let classicalBound := pqxdhKeyIndInSecBoundδ S P b δ w T_H D_H
      let hndlBound := pqxdhHndlKeyIndBoundδ S P b δ w T_H D_H
      KeyInd1KeyHybrid S P A.1 ≤ hndlBound ∧
      ∀ (ε_ro : ℝ≥0∞),
        KeyIndHybridRoSoundAt S P w n T_A D_A b ε_ro →
        KeyInd1KeyHybrid S P A.1 ≤ min (classicalBound + ε_ro) hndlBound

/-- Instantiation of `PqxdhHybridKeyIndAbstractδAt` at `keyIndAdviceBudget = 2 ^ 27` (`16 MiB`). -/
abbrev PqxdhHybridKeyIndAbstractδ (S : Setup) : Prop :=
  PqxdhHybridKeyIndAbstractδAt keyIndAdviceBudget S

end SignalPqxdh.Security.Abstract
