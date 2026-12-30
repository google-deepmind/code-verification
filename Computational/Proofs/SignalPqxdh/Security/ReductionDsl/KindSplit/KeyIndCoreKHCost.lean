/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.PqAstSpecs
meta import Computational.Proofs.WordRAM.Compile.Auto.AstTactic

/-!
# Cost Bounds for the Hoisted `KemShCr` Session Legs (E8 lane A1)

`Comp.cost` bounds for the hoisted (`…H`) legacy legs of `KeyIndCoreKH`, proved via `PqAstSpecs`
(`comp_cost_eq_astW`) and `auto_ast`. Each bound has the same shape as its unhoisted counterpart in
`KeyIndCoreKCost`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKHCost

open _root_.SignalPqxdh (Setup)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (initQTy shcrStTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH (
  shcrAcceptPostRoCH shcrAcceptPreRoCH shcrInitiatePostRoCH shcrInitiatePreRoCH
  shcrResumePostRoCH tryPauseHC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.PqAstSpecs (comp_cost_eq_astW)

theorem shcrInitiatePreRoCH_cost_le (S : Setup) (K : ℕ) (opk : Bool) :
    (shcrInitiatePreRoCH S K opk).cost ≤ 9300 + 556 * min K S.N_dh + 321 * K := by
  rw [comp_cost_eq_astW]
  auto_ast

theorem tryPauseHC_cost_le (S : Setup) (K : ℕ) (opk : Bool) :
    (tryPauseHC S K opk
      (Γ₁ := [shcrStTy, initQTy]) (Γ₂ := [initQTy]) (Δ := [shcrStTy, initQTy]) .zero .zero).cost ≤
      3902 + 556 * min K S.N_dh + 321 * K := by
  rw [comp_cost_eq_astW]
  auto_ast

theorem shcrInitiatePostRoCH_cost_le (S : Setup) (K : ℕ) :
    (shcrInitiatePostRoCH S K).cost ≤
      5600 + 1050 * min K S.N_dh + 7362 * min K S.N_sess_tot + 3200 * K := by
  rw [comp_cost_eq_astW]
  auto_ast

theorem shcrResumePostRoCH_cost_le (S : Setup) (K : ℕ) :
    (shcrResumePostRoCH S K).cost ≤
      5800 + 1050 * min K S.N_dh + 7362 * min K S.N_sess_tot + 3200 * K := by
  rw [comp_cost_eq_astW]
  auto_ast

theorem shcrAcceptPreRoCH_cost_le (S : Setup) (K : ℕ) (opk : Bool) :
    (shcrAcceptPreRoCH S K opk).cost ≤ 15000 + 206 * min K S.N_dh + 400 * K := by
  rw [comp_cost_eq_astW]
  auto_ast

theorem shcrAcceptPostRoCH_cost_le (S : Setup) (K : ℕ) (opk : Bool) :
    (shcrAcceptPostRoCH S K opk).cost ≤ 5800 + 7774 * min K S.N_dh + 50 * K := by
  rw [comp_cost_eq_astW]
  auto_ast

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKHCost
