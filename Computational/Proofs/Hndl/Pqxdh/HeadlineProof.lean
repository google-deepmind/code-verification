/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.Pqxdh.Defs
import Computational.Proofs.Hndl.Pqxdh.SamplingBase
import Computational.Proofs.Hndl.Pqxdh.HybridsDefs
import Computational.Proofs.Hndl.Pqxdh.Hop1Collisions
import Computational.Proofs.Hndl.Pqxdh.Hop2KemCca
import Computational.Proofs.Hndl.Pqxdh.Hop3HkdfPrf
import Computational.Proofs.Hndl.Pqxdh.Hop4FinalZero
import Computational.Proofs.GameHop.Advantage

/-!
# Standard-Model Post-Quantum HNDL Key-Indistinguishability Theorem for One-Key PQXDH

Assembles the full 3-hop standard-model computational security reduction (`useRo = false`,
real `P.hkdfDerive96`, `.revealDhSecrets` enabled exposing all X25519 scalars, non-zero Kyber
decapsulation failure `δ`, zero random oracle, zero Gap-DH/X25519 hardness):

- **Hop 0 → Hop 1** (`Hop1Collisions.hop1_hndl_bound`): static table pre-sampling & collision
  abort (PQSPK PK collisions, initiator ephemeral EC collisions, honest KEM ciphertext collisions
  via the 1-query `KemIndCca` adversary `ctCollAdv` + `KemDeltaCorrect P δ`).
- **Hop 1 → Hop 2** (`Hop2KemCca.hop2_kemCca_bound`): uniform-index hybrid over all
  `M = S.N_spk_tot * S.N_send_tot` honest `(pqspk, sendSlot)` pairs replacing real KEM shared
  secrets with independent uniform 32-byte keys under `KemIndCca` + `KemDeltaCorrect P δ`.
- **Hop 2 → Hop 3** (`Hop3HkdfPrf.evalDist_kemHybridFull_eq_prfHybrid0`,
  `Hop3HkdfPrf.hop3_hkdfPrf_bound`): uniform-index hybrid over all `M` honest pair slots
  replacing `P.hkdfDerive96 (dhPrefix ++ randSs idx)` with an independent lazy random function
  `evalPrfCache` under concrete `HkdfPrf`, even when the adversary observes all DH scalars via
  `.revealDhSecrets`.
- **Hop 4** (`Hop4FinalZero.hop4_final_zero`): information-theoretic zero advantage (`boolBias = 0`)
  of the final hybrid `F_M`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.Pqxdh.HeadlineProof

open scoped ENNReal
open OracleComp
open SignalPqxdh (Setup Primitives QueryBudget BoundedAdv KeyIndAdversary
  CryptoWellFormedPrimitivesδ KemDeltaCorrect)
open Computational.Proofs.GameHop.Advantage (boolBias_le_two_mul_boolDist_of_eq_zero)
open Computational.Proofs.Hndl.Pqxdh.Defs (KeyInd1KeyHndlAdvantage KemIndCca HkdfPrf
  hndlPqxdhAdvantageBound HndlPqxdhReductionFamily)
open Computational.Proofs.Hndl.Pqxdh.SamplingBase (ctCollAdv ctCollAdv_bounded)
open Computational.Proofs.Hndl.Pqxdh.HybridsDefs (hndlKemHybridExp hndlPrfHybridExp)
open Computational.Proofs.Hndl.Pqxdh.Hop1Collisions (hop1_hndl_bound)
open Computational.Proofs.Hndl.Pqxdh.Hop2KemCca (hndlKemCcaRed hndlKemCcaRed_bounded
  hop2_kemCca_bound)
open Computational.Proofs.Hndl.Pqxdh.Hop3HkdfPrf (evalDist_kemHybridFull_eq_prfHybrid0
  hndlHkdfPrfRed hndlHkdfPrfRed_bounded hop3_hkdfPrf_bound)
open Computational.Proofs.Hndl.Pqxdh.Hop4FinalZero (hop4_final_zero)

/-- Explicit straight-line, non-rewinding standard-model HNDL reduction family for PQXDH. -/
def hndlPqxdhReductionFamily (S : Setup) : HndlPqxdhReductionFamily S where
  ctColl  := ctCollAdv
  kemCca  := hndlKemCcaRed S
  hkdfPrf := hndlHkdfPrfRed S

/-- All reductions in `hndlPqxdhReductionFamily S` obey their explicit query and primitive budgets. -/
theorem hndlPqxdhReductionFamily_bounded (S : Setup) :
    (hndlPqxdhReductionFamily S).Bounded := by
  refine ⟨ctCollAdv_bounded, rfl, rfl, ?_, ?_⟩
  · intro b A
    exact hndlKemCcaRed_bounded S b A
  · intro b A
    exact hndlHkdfPrfRed_bounded S b A

/-- **Headline standard-model concrete HNDL PQXDH key-indistinguishability theorem:**
for any setup `S`, cryptographically well-formed primitives `P` with KEM decapsulation error `δ`,
and any query-bounded adversary `A`, the one-key HNDL key-indistinguishability advantage (with
real `P.hkdfDerive96`, zero random oracle, and `.revealDhSecrets` exposing all X25519 scalars)
is bounded by `hndlPqxdhAdvantageBound` in terms of `KemIndCca` and `HkdfPrf` alone. -/
theorem pqxdh_hndl_key_ind_1key_security (S : Setup) (P : Primitives)
    (hWf : CryptoWellFormedPrimitivesδ P) (δ : ℝ≥0∞) (hδ : KemDeltaCorrect P δ)
    (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b) :
    KeyInd1KeyHndlAdvantage S P A.1 ≤
      hndlPqxdhAdvantageBound S δ
        (KemIndCca P (hndlPqxdhReductionFamily S).ctColl)
        (KemIndCca P ((hndlPqxdhReductionFamily S).kemCca b A))
        (HkdfPrf P ((hndlPqxdhReductionFamily S).hkdfPrf b A)) := by
  let M : ℕ := S.N_spk_tot * S.N_send_tot
  let H0 : ProbComp Bool := hndlKemHybridExp S P 0 A.1
  let HM : ProbComp Bool := hndlKemHybridExp S P M A.1
  let F0 : ProbComp Bool := hndlPrfHybridExp S P 0 A.1
  let FM : ProbComp Bool := hndlPrfHybridExp S P M A.1
  have h1 := hop1_hndl_bound S P hWf δ hδ A.1
  have h2 := hop2_kemCca_bound S P δ hWf.toWellFormedKemδ hδ b A
  have hBridge : 𝒟[HM] = 𝒟[F0] := evalDist_kemHybridFull_eq_prfHybrid0 S P A.1
  have h3 := hop3_hkdfPrf_bound S P b A
  have h4 : 𝒟[FM].boolBias = 0 := hop4_final_zero S P hWf A.1
  have hBias : 𝒟[H0].boolBias ≤ 2 * 𝒟[H0].boolDist 𝒟[FM] :=
    boolBias_le_two_mul_boolDist_of_eq_zero 𝒟[H0] 𝒟[FM] h4
  have hTri : 𝒟[H0].boolDist 𝒟[FM] ≤ 𝒟[H0].boolDist 𝒟[HM] + 𝒟[HM].boolDist 𝒟[FM] :=
    ENNReal.absDiff_triangle (𝒟[H0] {true}) (𝒟[HM] {true}) (𝒟[FM] {true})
  have hDist : 𝒟[H0].boolDist 𝒟[FM] ≤
      (M : ℝ≥0∞) * (KemIndCca P (hndlKemCcaRed S b A) + δ) +
      (M : ℝ≥0∞) * HkdfPrf P (hndlHkdfPrfRed S b A) := by
    calc 𝒟[H0].boolDist 𝒟[FM]
        ≤ 𝒟[H0].boolDist 𝒟[HM] + 𝒟[HM].boolDist 𝒟[FM] := hTri
      _ = 𝒟[H0].boolDist 𝒟[HM] + 𝒟[F0].boolDist 𝒟[FM] := by rw [hBridge]
      _ ≤ (M : ℝ≥0∞) * (KemIndCca P (hndlKemCcaRed S b A) + δ) +
          (M : ℝ≥0∞) * HkdfPrf P (hndlHkdfPrfRed S b A) := add_le_add h2 h3
  have hH0 : 𝒟[H0].boolBias ≤
      2 * (M : ℝ≥0∞) * (KemIndCca P (hndlKemCcaRed S b A) + δ) +
      2 * (M : ℝ≥0∞) * HkdfPrf P (hndlHkdfPrfRed S b A) := by
    calc 𝒟[H0].boolBias
        ≤ 2 * 𝒟[H0].boolDist 𝒟[FM] := hBias
      _ ≤ 2 * ((M : ℝ≥0∞) * (KemIndCca P (hndlKemCcaRed S b A) + δ) +
               (M : ℝ≥0∞) * HkdfPrf P (hndlHkdfPrfRed S b A)) := by gcongr
      _ = 2 * (M : ℝ≥0∞) * (KemIndCca P (hndlKemCcaRed S b A) + δ) +
          2 * (M : ℝ≥0∞) * HkdfPrf P (hndlHkdfPrfRed S b A) := by
          rw [mul_add, ← mul_assoc, ← mul_assoc]
  unfold hndlPqxdhAdvantageBound hndlPqxdhReductionFamily
  dsimp only
  calc KeyInd1KeyHndlAdvantage S P A.1
      ≤ 𝒟[H0].boolBias +
        ((S.N_spk_tot * (S.N_spk_tot - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 256 +
        ((S.N_send_tot * (S.N_send_tot - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 251 +
        ((S.N_spk_tot * (S.N_send_tot * (S.N_send_tot - 1) / 2) : ℕ) : ℝ≥0∞) *
          (KemIndCca P ctCollAdv + 1 / (2 : ℝ≥0∞) ^ 256) +
        (M : ℝ≥0∞) * δ := h1
    _ ≤ (2 * (M : ℝ≥0∞) * (KemIndCca P (hndlKemCcaRed S b A) + δ) +
         2 * (M : ℝ≥0∞) * HkdfPrf P (hndlHkdfPrfRed S b A)) +
        ((S.N_spk_tot * (S.N_spk_tot - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 256 +
        ((S.N_send_tot * (S.N_send_tot - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 251 +
        ((S.N_spk_tot * (S.N_send_tot * (S.N_send_tot - 1) / 2) : ℕ) : ℝ≥0∞) *
          (KemIndCca P ctCollAdv + 1 / (2 : ℝ≥0∞) ^ 256) +
        (M : ℝ≥0∞) * δ := by gcongr
    _ = ((S.N_spk_tot * (S.N_spk_tot - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 256 +
        ((S.N_send_tot * (S.N_send_tot - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 251 +
        ((S.N_spk_tot * (S.N_send_tot * (S.N_send_tot - 1) / 2) : ℕ) : ℝ≥0∞) *
          (KemIndCca P ctCollAdv + 1 / (2 : ℝ≥0∞) ^ 256) +
        2 * (M : ℝ≥0∞) * KemIndCca P (hndlKemCcaRed S b A) +
        3 * (M : ℝ≥0∞) * δ +
        2 * (M : ℝ≥0∞) * HkdfPrf P (hndlHkdfPrfRed S b A) := by ring

/-- Existentially bundled headline security theorem asserting the existence of a bounded,
straight-line HNDL reduction family `R` achieving `hndlPqxdhAdvantageBound`. -/
theorem hndlPqxdh_security_bundled (S : Setup) :
    ∃ R : HndlPqxdhReductionFamily S,
      R.Bounded ∧
      ∀ (P : Primitives) (δ : ℝ≥0∞),
        CryptoWellFormedPrimitivesδ P →
        KemDeltaCorrect P δ →
        ∀ (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b),
          KeyInd1KeyHndlAdvantage S P A.1 ≤
            hndlPqxdhAdvantageBound S δ
              (KemIndCca P R.ctColl)
              (KemIndCca P (R.kemCca b A))
              (HkdfPrf P (R.hkdfPrf b A)) :=
  ⟨hndlPqxdhReductionFamily S,
   hndlPqxdhReductionFamily_bounded S,
   fun P δ hWf hδ b A => pqxdh_hndl_key_ind_1key_security S P hWf δ hδ b A⟩

end Computational.Proofs.Hndl.Pqxdh.HeadlineProof
