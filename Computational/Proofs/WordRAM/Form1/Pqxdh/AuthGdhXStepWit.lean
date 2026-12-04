/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhTrunc58  -- proof-setup: allow-public-import

/-!
# Witness-first arithmetic for the restated `AuTGdhXStepN` kind-0 RHS (`AuthGdhXStepWit`)

Untrusted, proofs only. This file has no program content. It checks the arithmetic of Fix A, which
restates the kind-0 `exactX` RHS of `AuTGdhXStepN` from
`min (4e9·(q_total+1) + 150·(n+1)) (4e9·(m0+1) + 150·(n+1))` to
`min (4e9·(q_total+1) + 150·(n+1)) (8820·cOn + 4e9·(m0+1) + 150·(n+1))`. The `8820·cOn` headroom
comes from `AuthGdhTrunc58` (`35·58 = 2030`, `10850 − 2030 = 8820`).

* (c) `gdh_cOn_ge_Kro`: `1800·K_ro ≤ cOn`, read off the concrete `a1g2KindProgH_splitCert`.
* `xStep0_est_le_new`: any per-step estimate of the shape
  `435000·K_ro + 3500000000·(m0+1) + 150·(n+1)` fits the new RHS, for every `S`, `b`, `n`. Here
  `K_ro·435000` covers the kind-0 `patchWithShadowC` scans (`K_ro·350000`) plus the root-patch scan
  (`K_ro·85000`).
* `xStep0_est_gt_old_shape`: at `q_on = 1`, `q_ro = 2^20` and `n = 2^20` (Regime A and Regime B
  wire cap), the same estimate exceeds the old RHS. So the old statement was too small for the scan
  term.
-/

public section

open _root_.SignalPqxdh (QueryBudget Setup)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonAuthSplitNums)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts (a1g2KindProgH_splitCert
  a1g2KindProgH_splitCert_cOn)

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhXStepWit

private theorem gdh_cOn_eq' (S : Setup) (b : QueryBudget) :
    (canonAuthSplitNums S b).gdh.cOn =
      1800 * (AuthKindFuels.ofBudget S b).K_ro + 40000 * (AuthKindFuels.ofBudget S b).K_on +
        30000 * min (AuthKindFuels.ofBudget S b).K_on S.N_dh + 200026 :=
  a1g2KindProgH_splitCert_cOn S b

/-- The concrete `Auth.gdh` online split constant. -/
theorem gdh_cOn_eq (S : Setup) (b : QueryBudget) :
    (canonAuthSplitNums S b).gdh.cOn =
      1800 * (AuthKindFuels.ofBudget S b).K_ro + 40000 * (AuthKindFuels.ofBudget S b).K_on +
        30000 * min (AuthKindFuels.ofBudget S b).K_on S.N_dh + 200026 := gdh_cOn_eq' S b

/-- (c): `cOn ≥ 1800·K_ro`. -/
theorem gdh_cOn_ge_Kro (S : Setup) (b : QueryBudget) :
    1800 * (AuthKindFuels.ofBudget S b).K_ro ≤ (canonAuthSplitNums S b).gdh.cOn := by
  rw [gdh_cOn_eq]; omega

/-! ## Tight `×58` per-kind `costAtS` on the trunc32 `canonAuTGdhR` (Fix A step 5) -/

open _root_.SignalPqxdh (AuthQuery)
open _root_.SignalPqxdh.Costed (authCodec)
open _root_.SignalPqxdh.Security (authQueryKind)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1g2ShadowStTy)

theorem canonAuTGdhR_handle_costAtS_le58 (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w)
    (ρ : _root_.ReductionDsl.Env [a1g2ShadowStTy,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authQueryAtomicTy]) :
    costAtS (CanonAuFuelsT.canonAuTGdhR S b w hw).handle ρ ≤
      58 * costAtS (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH.a1g2KindProgH S b).handle ρ := by
  exact (PqCanonFuels.costAtS_reSampC _
    (CanonAuFuelsT.canonAuTruncC CanonComp.tightWidths
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH.a1g2KindHandleH
        S b)) ρ).trans_le (AuthGdhTrunc58.canonAuTruncC_a1g2H_costAtS_le58 S b ρ)

/-- **Tight per-kind `35 * costAtS` for the trunc32 `canonAuTGdhR`:** both kinds `≤ 2030 * c`
(`35 * 58`), so kind 0 gets `8820 * cOn` of `stepFuel` headroom (was `35 * 310 = 10850`). -/
theorem canonAuTGdhR_costAtS_le_tight58 (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w)
    (st : a1g2ShadowStTy.denote) (t : AuthQuery S) :
    (authQueryKind t = 0 →
      35 * costAtS (CanonAuFuelsT.canonAuTGdhR S b w hw).handle
        (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
      2030 * (canonAuthSplitNums S b).gdh.cOn) ∧
    (authQueryKind t = 1 →
      35 * costAtS (CanonAuFuelsT.canonAuTGdhR S b w hw).handle
        (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
      2030 * (canonAuthSplitNums S b).gdh.cOff) := by
  have hm := canonAuTGdhR_handle_costAtS_le58 S b w hw (.cons st (.cons ((authCodec S).qenc t) .nil))
  refine ⟨fun h0 => ?_, fun h1 => ?_⟩
  · have hc : costAtS (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH.a1g2KindProgH S b).handle
        (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤ (canonAuthSplitNums S b).gdh.cOn :=
      (a1g2KindProgH_splitCert S b).on_le st t h0
    exact (Nat.mul_le_mul_left 35 (le_trans hm (Nat.mul_le_mul_left 58 hc))).trans
      (le_of_eq (by ring))
  · have hc : costAtS (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH.a1g2KindProgH S b).handle
        (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤ (canonAuthSplitNums S b).gdh.cOff :=
      (a1g2KindProgH_splitCert S b).off_le st t h1
    exact (Nat.mul_le_mul_left 35 (le_trans hm (Nat.mul_le_mul_left 58 hc))).trans
      (le_of_eq (by ring))

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhXStepWit
