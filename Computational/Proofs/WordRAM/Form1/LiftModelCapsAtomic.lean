/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.LiftModelCaps  -- proof-setup: allow-public-import ModelTblOK, modelE, liftRestRed2 and wQ appear in exported signatures
public import Computational.Proofs.WordRAM.Form1.Composition.Assembly  -- proof-setup: allow-public-import atomicFamily, CompositionCostedReductions and BhTargetAdvPerInstanceBounded appear in exported signatures

/-!
# Target-interface `fwdU` and adversary fuel `hQ` helpers (`LiftModelCapsAtomic`)

Untrusted, proofs only. Provides `fwdU_e2eKeyIndTargetIface_wQ`, `fwdU_e2eSessionTargetIface_wQ`,
`fwdU_e2eAdapterIface_wQ`, and `bhTargetAdvPerInstanceBounded_isRight`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.LiftModelCapsAtomic

open scoped BigOperators
open OracleSpec OracleComp
open CryptoVerification.E2E (bhTargetGameSpec)
open CryptoVerification.E2E.RAM (SessG)
open _root_.ReductionDsl (e2eKeyIndTargetIface e2eSessionTargetIface e2eAdapterIface isGameQuery)
open Computational.Proofs.WordRAM.Form1.ModelRunSim (wQ)
open Computational.Proofs.E2E.Dsl.M4ReductionsIface (BhTargetAdvPerInstanceBounded)

/-- `e2eKeyIndTargetIface.fwdU` makes zero `KeyInd` (`wQ`) queries. -/
theorem fwdU_e2eKeyIndTargetIface_wQ (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type) (n : ℕ) :
    ((e2eKeyIndTargetIface S ℓ Pt).fwdU n).IsQueryBoundP (wQ (SignalPqxdh.KeyIndQuery S)) 0 := by
  simp [wQ]

/-- `e2eSessionTargetIface.fwdU` makes zero `SM` (`wQ`) queries. -/
theorem fwdU_e2eSessionTargetIface_wQ (ℓ : ℕ) (Pt : Type) (n : ℕ) :
    ((e2eSessionTargetIface ℓ Pt).fwdU n).IsQueryBoundP (wQ (SessG ℓ).Domain) 0 := by
  simp [wQ]

/-- `e2eAdapterIface.fwdU` makes zero composed-game (`wQ`) queries. -/
theorem fwdU_e2eAdapterIface_wQ (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type) {Ctl : Type}
    (mkStart : SignalPqxdh.SessionId S → Ctl) (n : ℕ) :
    ((e2eAdapterIface S ℓ Pt mkStart).fwdU n).IsQueryBoundP
      (wQ (_root_.ReductionDsl.e2eComposedGameSpec S Ctl
        (CryptoGames.LibsignalSession.GhostState CryptoVerification.E2E.Bytes) ℓ).Domain) 0 := by
  simp [wQ]

/-- Total game-query bound `q.isRight = true` (`hQ`) from `BhTargetAdvPerInstanceBounded`. -/
theorem bhTargetAdvPerInstanceBounded_isRight {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool}
    {b : SignalPqxdh.QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
    (hB : BhTargetAdvPerInstanceBounded S B_A b qStart qs) :
    IsQueryBoundP B_A (fun q => q.isRight = true)
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) :=
  hB.isGameQuery_bound.of_imp fun q hq => by cases q <;> simp_all [isGameQuery]

end Computational.Proofs.WordRAM.Form1.LiftModelCapsAtomic
