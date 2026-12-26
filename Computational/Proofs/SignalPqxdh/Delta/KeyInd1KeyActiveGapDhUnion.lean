/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyGapDh
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShcrHop
public import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhLegs -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhUnionCore -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhEval
public import Computational.Proofs.SignalPqxdh.Security.FgGapDh1Key -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyDefs

/-!
# Active Creation-Order `GapDhWithSign` Averaging and Union Bound

Re-exports the DSL-free averaging and union bound from `KeyInd1KeyActiveGapDhUnionCore.lean` and
proves `ki1KeyActiveGapDh_of_four_legs` concluding `KI1KeyActiveG3BoundStmt` for
`(pqxdhKeyInd1KeyActiveCostedSims S).eval.gdh`.
-/

set_option autoImplicit false

open scoped ENNReal BigOperators
open OracleSpec OracleComp
open SignalPqxdh (
  Setup KeyIndAdversary QueryBudget BoundedAdv Primitives CryptoWellFormedPrimitivesδ
  GapDhWithSignReal activeIdCount activeSpkCount activeOpkCount activeSendCount activeSendOpkCount
)
open SignalPqxdh.Security (kemDecapsFailureTermActiveReal)
open Proofs.SignalPqxdh.Security (
  runKeyIndShCrSim1Key keyIndAdvG3_1Key_le_prob_badKeyIndFgAny4_add_corr_1Key
)
open Proofs.SignalPqxdh.Security.FgGapDh1Key (runKeyIndFgSim1Key)
open Proofs.SignalPqxdh.Security.PqxdhDelta (KI1KeyActiveG3BoundStmt)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (
  fgActiveTotalIndexCount pqxdhKeyInd1KeyActiveCostedSims
)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow (
  fgKeyInd1KeyGapDhActiveAdvAt fgKeyInd1KeyGapDhActiveAdvAtIk fgKeyInd1KeyGapDhActiveAdvAtOpk
)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhLegs (
  opkSessions badKeyIndFgDh1OrdAt badKeyIndFgDh3OrdAt badKeyIndFgDh2OrdAt badKeyIndFgDh4OrdAt
)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhEval (
  gapDhWithSignReal_fgKeyInd1KeyGapDhActiveAtomicProg_eq
)

namespace Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhUnion

public section

/-- Establishes `KI1KeyActiveG3BoundStmt` for `(pqxdhKeyInd1KeyActiveCostedSims S).eval.gdh` from
    active support length bounds and the four per-ordinal `GapDhWithSign` leg bounds. -/
theorem ki1KeyActiveGapDh_of_four_legs (S : Setup)
    (hLen : ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P →
      ∀ (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b),
      ∀ x ∈ support (runKeyIndFgSim1Key S P A.1),
        x.2.2.base.principals.length ≤ activeIdCount S b.q_on ∧
        x.2.2.base.spkBundles.length ≤ activeSpkCount S b.q_on ∧
        x.2.2.base.opkEntries.length ≤ activeOpkCount S b.q_on ∧
        x.2.2.base.sessions.length ≤ activeSendCount S b.q_on ∧
        (opkSessions x.2.2.base).length ≤ activeSendOpkCount S b.q_on)
    (hDh1 : ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P →
      ∀ (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b),
      ∀ pOrd < activeIdCount S b.q_on, ∀ spkOrd < activeSpkCount S b.q_on,
        (𝒟[runKeyIndFgSim1Key S P A.1 >>= fun x =>
          pure (badKeyIndFgDh1OrdAt P b.q_ro pOrd spkOrd x.2.2.base x.2.2.advRoLog)] {true}).toReal ≤
          GapDhWithSignReal P P.isValidDhTriple P.pow8 (fgKeyInd1KeyGapDhActiveAdvAt true pOrd spkOrd S b A))
    (hDh3 : ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P →
      ∀ (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b),
      ∀ sOrd < activeSendCount S b.q_on, ∀ spkOrd < activeSpkCount S b.q_on,
        (𝒟[runKeyIndFgSim1Key S P A.1 >>= fun x =>
          pure (badKeyIndFgDh3OrdAt P b.q_ro sOrd spkOrd x.2.2.base x.2.2.advRoLog)] {true}).toReal ≤
          GapDhWithSignReal P P.isValidDhTriple P.pow8 (fgKeyInd1KeyGapDhActiveAdvAt false sOrd spkOrd S b A))
    (hDh2 : ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P →
      ∀ (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b),
      ∀ sOrd < activeSendCount S b.q_on, ∀ pOrd < activeIdCount S b.q_on,
        (𝒟[runKeyIndFgSim1Key S P A.1 >>= fun x =>
          pure (badKeyIndFgDh2OrdAt P b.q_ro sOrd pOrd x.2.2.base x.2.2.advRoLog)] {true}).toReal ≤
          GapDhWithSignReal P P.isValidDhTriple P.pow8 (fgKeyInd1KeyGapDhActiveAdvAtIk sOrd pOrd S b A))
    (hDh4 : ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P →
      ∀ (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b),
      ∀ sOpkOrd < activeSendOpkCount S b.q_on, ∀ opkOrd < activeOpkCount S b.q_on,
        (𝒟[runKeyIndFgSim1Key S P A.1 >>= fun x =>
          pure (badKeyIndFgDh4OrdAt P b.q_ro sOpkOrd opkOrd x.2.2.base x.2.2.advRoLog)] {true}).toReal ≤
          GapDhWithSignReal P P.isValidDhTriple P.pow8 (fgKeyInd1KeyGapDhActiveAdvAtOpk sOpkOrd opkOrd S b A)) :
    KI1KeyActiveG3BoundStmt S (pqxdhKeyInd1KeyActiveCostedSims S).eval.gdh := by
  intro P hP δ hδ b A
  dsimp only
  rw [gapDhWithSignReal_fgKeyInd1KeyGapDhActiveAtomicProg_eq, keyInd1KeyAdvG3_eq_keyIndAdvG3_1Key]
  have hC := keyIndAdvG3_1Key_le_prob_badKeyIndFgAny4_add_corr_1Key S P hP b A
  have hG := prob_badKeyIndFgAny4_1Key_le_gapDhWithSign_active_of_four_legs S P b A
    (hLen P hP b A) (hDh1 P hP b A) (hDh3 P hP b A) (hDh2 P hP b A) (hDh4 P hP b A)
  have hCorr : (𝒟[runKeyIndShCrSim1Key S P A.1 >>= fun x =>
      pure (Proofs.SignalPqxdh.Security.PqxdhDelta.hasBadKemCorrRecords S P
        x.2.2.initKemRecs x.2.2.recvKemRecs)] {true}).toReal ≤
      (activeSendCount S b.q_on : ℝ) * (activeSpkCount S b.q_on : ℝ) * δ :=
    Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShcrHop.prob_hasBadKemCorrRecords_1Key_le_active
      S P δ hδ b A
  have hTot : (fgActiveTotalIndexCount S b.q_on : ℝ) =
      (activeSpkCount S b.q_on : ℝ) * ((activeIdCount S b.q_on : ℝ) + (activeSendCount S b.q_on : ℝ)) +
      (activeIdCount S b.q_on : ℝ) * (activeSendCount S b.q_on : ℝ) +
      (activeOpkCount S b.q_on : ℝ) * (activeSendOpkCount S b.q_on : ℝ) := by
    unfold fgActiveTotalIndexCount; push_cast; ring
  have hTerm : (activeSendCount S b.q_on : ℝ) * (activeSpkCount S b.q_on : ℝ) * δ =
      kemDecapsFailureTermActiveReal S b.q_on δ := rfl
  rw [hTot] at hG
  linarith

end

end Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhUnion
