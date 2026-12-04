/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.KindDispatchKeyInd  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigBoundsH  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigBoundsCost  -- proof-setup: allow-public-import

/-!
# Per-Kind `costAtS` of the Hoisted Sig Handler (`SigHKindHalts`)

Untrusted. Provides `sigHArmBound`, `sigHArmBound_one_le`, `sigHArmBound_zero`, and
`sig1KeyKindHandleCH_costAtS_le`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.SigHKindHalts

open _root_.ReductionDsl (pqKeyIndCodec)
open _root_.SignalPqxdh (Setup QueryBudget KeyIndQuery)
open _root_.SignalPqxdh.Security (keyIndQueryKind)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS)
open Computational.Proofs.WordRAM.Form1.KindDispatchKeyInd (dispatchKeyIndQ_ro_costAtS_le
  dispatchKeyIndQ_online_costAtS_le)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (sigKindRoArm
  sig1KeyActiveKindStTy)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (sig1KeyKindHandleCH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK
  (keyIndKFuelsOfBudget)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigBoundsCost
  (sigOnlineArmBudget sigOnlineArms_all_cost_le sigKindRoArm_cost_le)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigBoundsH
  (sigGenSpkArmH_cost_le sigSessArmsH_cost_le)

/-- Per-kind static arm bound of `sig1KeyKindHandleCH` (incl. the dispatch prefix): online
`sigOnlineArmBudget + 26`, `.roQuery` `(sigKindRoArm …).cost + 20`. -/
@[expose] def sigHArmBound (S : Setup) (b : QueryBudget) (k : Fin 2) : Nat :=
  if k.val = 1 then (sigKindRoArm S (keyIndKFuelsOfBudget S b)).cost + 20
  else sigOnlineArmBudget S (keyIndKFuelsOfBudget S b) + 26

/-- The RO arm bound in closed form (via `sigKindRoArm_cost_le`). -/
theorem sigHArmBound_one_le (S : Setup) (b : QueryBudget) :
    sigHArmBound S b 1 ≤ 4420 * _root_.ReductionDsl.bits (keyIndKFuelsOfBudget S b).kAvl +
      1345 * (keyIndKFuelsOfBudget S b).kOn + 8820 := by
  have h := sigKindRoArm_cost_le S (keyIndKFuelsOfBudget S b)
  simp only [sigHArmBound, Fin.val_one, ite_true]
  omega

theorem sigHArmBound_zero (S : Setup) (b : QueryBudget) :
    sigHArmBound S b 0 = sigOnlineArmBudget S (keyIndKFuelsOfBudget S b) + 26 := rfl

/-- **Per-kind `costAtS` of the hoisted sig handler** on a handle environment `(st, qenc t)`. -/
theorem sig1KeyKindHandleCH_costAtS_le (S : Setup) (b : QueryBudget)
    (st : sig1KeyActiveKindStTy.denote) (t : KeyIndQuery S) :
    costAtS (sig1KeyKindHandleCH S b) (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
      sigHArmBound S b (keyIndQueryKind t) := by
  by_cases hk : keyIndQueryKind t = 1
  · obtain ⟨sec, rfl⟩ : ∃ sec, t = .roQuery sec := by
      cases t <;> first | exact ⟨_, rfl⟩ | exact absurd hk (by simp [keyIndQueryKind])
    rw [hk]
    simp only [sigHArmBound, Fin.val_one, ite_true]
    unfold sig1KeyKindHandleCH
    dsimp only
    exact dispatchKeyIndQ_ro_costAtS_le S st sec _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · have h0 : keyIndQueryKind t = 0 := by
      rcases hq : keyIndQueryKind t with ⟨_ | _ | _, _⟩
      · rfl
      · exact absurd hq hk
      · omega
    rw [h0, sigHArmBound_zero]
    obtain ⟨h1, h2, -, h4, -, -, -, -, h9, h11, h12, h13, h14⟩ :=
      sigOnlineArms_all_cost_le S (keyIndKFuelsOfBudget S b)
    have h3 := sigGenSpkArmH_cost_le S (keyIndKFuelsOfBudget S b)
    obtain ⟨h5, h6, h7, h8⟩ := sigSessArmsH_cost_le S (keyIndKFuelsOfBudget S b)
    unfold sig1KeyKindHandleCH
    dsimp only
    exact dispatchKeyIndQ_online_costAtS_le S _ st t h0 _ _ _ _ _ _ _ _ _ _ _ _ _ _
      h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 h12 h13 h14

end Computational.Proofs.WordRAM.Form1.SigHKindHalts
