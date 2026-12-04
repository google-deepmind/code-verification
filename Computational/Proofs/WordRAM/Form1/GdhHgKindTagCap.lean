/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.KindDispatchKeyInd  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.GdhHOnlineArms  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindGapDhBoundsArms  -- proof-setup: allow-public-import

/-!
# Per-Kind `costAtS` of the Hoisted Gap-DH Handler (`GdhHgKindTagCap`)

Untrusted. Provides `gdhHArmBound`, `gdhHArmBound_one_le`, `gdhHArmBound_zero`, and
`gdh1KeyKindHandleCH_costAtS_le`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.GdhHgKindTagCap

open _root_.ReductionDsl (pqKeyIndCodec)
open _root_.SignalPqxdh (Setup QueryBudget KeyIndQuery)
open _root_.SignalPqxdh.Security (keyIndQueryKind)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS)
open Computational.Proofs.WordRAM.Form1.KindDispatchKeyInd (dispatchKeyIndQ_ro_costAtS_le
  dispatchKeyIndQ_online_costAtS_le)
open Computational.Proofs.WordRAM.Form1.GdhHOnlineArms (gdhOnlineArmsH_all_cost_le)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (gdhKindRoArm
  gdh1KeyActiveKindStateTy)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (gdh1KeyKindHandleCH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK
  (keyIndKFuelsOfBudget)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindGapDhBoundsArms
  (gdhOnlineArmBudget gdhKindRoArm_cost_le)

/-- Per-kind static arm bound of `gdh1KeyKindHandleCH` (incl. the dispatch prefix): online
`gdhOnlineArmBudget + 26`, `.roQuery` `(gdhKindRoArm …).cost + 20`. -/
@[expose] def gdhHArmBound (S : Setup) (b : QueryBudget) (k : Fin 2) : Nat :=
  if k.val = 1 then (gdhKindRoArm S (keyIndKFuelsOfBudget S b)).cost + 20
  else gdhOnlineArmBudget S (keyIndKFuelsOfBudget S b) + 26

/-- The RO arm bound in closed form (via `gdhKindRoArm_cost_le`). -/
theorem gdhHArmBound_one_le (S : Setup) (b : QueryBudget) :
    gdhHArmBound S b 1 ≤ 4420 * _root_.ReductionDsl.bits (keyIndKFuelsOfBudget S b).kAvl +
      1345 * (keyIndKFuelsOfBudget S b).kOn + 8720 := by
  have h := gdhKindRoArm_cost_le S (keyIndKFuelsOfBudget S b)
  simp only [gdhHArmBound, Fin.val_one, ite_true]
  omega

theorem gdhHArmBound_zero (S : Setup) (b : QueryBudget) :
    gdhHArmBound S b 0 = gdhOnlineArmBudget S (keyIndKFuelsOfBudget S b) + 26 := rfl

/-- **Per-kind `costAtS` of the hoisted gap-DH handler** on a handle environment `(st, qenc t)`. -/
theorem gdh1KeyKindHandleCH_costAtS_le (S : Setup) (b : QueryBudget)
    (st : gdh1KeyActiveKindStateTy.denote) (t : KeyIndQuery S) :
    costAtS (gdh1KeyKindHandleCH S b) (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
      gdhHArmBound S b (keyIndQueryKind t) := by
  by_cases hk : keyIndQueryKind t = 1
  · obtain ⟨sec, rfl⟩ : ∃ sec, t = .roQuery sec := by
      cases t <;> first | exact ⟨_, rfl⟩ | exact absurd hk (by simp [keyIndQueryKind])
    rw [hk]
    simp only [gdhHArmBound, Fin.val_one, ite_true]
    unfold gdh1KeyKindHandleCH
    dsimp only
    exact dispatchKeyIndQ_ro_costAtS_le S st sec _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · have h0 : keyIndQueryKind t = 0 := by
      rcases hq : keyIndQueryKind t with ⟨_ | _ | _, _⟩
      · rfl
      · exact absurd hq hk
      · omega
    rw [h0, gdhHArmBound_zero]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h11, h12, h13, h14⟩ :=
      gdhOnlineArmsH_all_cost_le S (keyIndKFuelsOfBudget S b)
    unfold gdh1KeyKindHandleCH
    dsimp only
    exact dispatchKeyIndQ_online_costAtS_le S _ st t h0 _ _ _ _ _ _ _ _ _ _ _ _ _ _
      h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 h12 h13 h14

end Computational.Proofs.WordRAM.Form1.GdhHgKindTagCap
