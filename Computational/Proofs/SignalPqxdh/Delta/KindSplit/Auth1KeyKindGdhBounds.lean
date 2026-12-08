/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindProgs -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSend
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvCost
public import Computational.Proofs.LegacySpec.Pqxdh.Security.Auth.Headline  -- proof-setup: allow-public-import

/-!
# Cost, Query, Block, and Per-Kind Bounds for One-Key Auth `gdhSend` and `gdhRecv`

Exports the `gdhSend` (`a1g2SendKindProg`) and `gdhRecv` (`a1g2RecvKindProg`) cost, query
(`sig`, `ddh`, `prim`), block-size, and per-query-kind step-cost bounds for
`pqxdhAuth1KeyKindCostedSims` at the `Auth1KeyCostedReductionBounds` field signatures.
-/

namespace Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindGdhBounds

public section

set_option autoImplicit false

open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.SignalPqxdh.Security (stepCostBudget stepCostBudgetSplit primQueryBudget
  GRedBlockBounded authQueryKind authKindCounts
  authChalIfaceSigQueryWeight authChalIfaceDdhQueryWeight authChalIfacePrimQueryWeight
  samplerZeroQueryWeight)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindProgs (
  pqxdhAuth1KeyKindCostedSims)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSend (
  a1g2SendKindProg_totalCost_le_stepCostBudget a1g2SendKindProg_totalSigQueries_le
  a1g2SendKindProg_totalDdhQueries_le a1g2SendKindProg_totalPrimQueries_le
  a1g2SendKindProg_blockBounded a1g2SendKindProg_costBoundedByKind)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvCost (
  a1g2RecvKindProg_totalCost_le_stepCostBudget a1g2RecvKindProg_totalSigQueries_le
  a1g2RecvKindProg_totalDdhQueries_le a1g2RecvKindProg_totalPrimQueries_le
  a1g2RecvKindProg_blockBounded a1g2RecvKindProg_costBoundedByKind)

theorem auth1KeyKindGdhSend_totalCost_le_stepCostBudget (S : Setup) (b : QueryBudget) :
    ((pqxdhAuth1KeyKindCostedSims S).gdhSend b).totalCost b.q_total ≤ stepCostBudget S b :=
  a1g2SendKindProg_totalCost_le_stepCostBudget S b

theorem auth1KeyKindGdhSend_q_sig (S : Setup) (b : QueryBudget) :
    ((pqxdhAuth1KeyKindCostedSims S).gdhSend b).totalQueries
      authChalIfaceSigQueryWeight samplerZeroQueryWeight b.q_total ≤ 2 * b.q_total :=
  a1g2SendKindProg_totalSigQueries_le S b

theorem auth1KeyKindGdhSend_q_ddh (S : Setup) (b : QueryBudget) :
    ((pqxdhAuth1KeyKindCostedSims S).gdhSend b).totalQueries
      authChalIfaceDdhQueryWeight samplerZeroQueryWeight b.q_total ≤
      5 * b.q_total ^ 2 + b.q_total + S.N_dh + S.N_sess_tot :=
  a1g2SendKindProg_totalDdhQueries_le S b

theorem auth1KeyKindGdhSend_q_prim (S : Setup) (b : QueryBudget) :
    ((pqxdhAuth1KeyKindCostedSims S).gdhSend b).totalQueries
      authChalIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤ primQueryBudget S b :=
  a1g2SendKindProg_totalPrimQueries_le S b

theorem auth1KeyKindGdhSend_blocks (S : Setup) (b : QueryBudget) (ℓ : Nat) :
    GRedBlockBounded S b ℓ ((pqxdhAuth1KeyKindCostedSims S).gdhSend b) :=
  a1g2SendKindProg_blockBounded S b ℓ

theorem auth1KeyKindGdhSend_costByKind (S : Setup) (b : QueryBudget) :
    ((pqxdhAuth1KeyKindCostedSims S).gdhSend b).CostBoundedByKind authQueryKind (authKindCounts b)
      (stepCostBudgetSplit S b (b.q_ro + b.q_roRoot)) :=
  a1g2SendKindProg_costBoundedByKind S b

theorem auth1KeyKindGdhRecv_totalCost_le_stepCostBudget (S : Setup) (b : QueryBudget) :
    ((pqxdhAuth1KeyKindCostedSims S).gdhRecv b).totalCost b.q_total ≤ stepCostBudget S b :=
  a1g2RecvKindProg_totalCost_le_stepCostBudget S b

theorem auth1KeyKindGdhRecv_q_sig (S : Setup) (b : QueryBudget) :
    ((pqxdhAuth1KeyKindCostedSims S).gdhRecv b).totalQueries
      authChalIfaceSigQueryWeight samplerZeroQueryWeight b.q_total ≤ 2 * b.q_total :=
  a1g2RecvKindProg_totalSigQueries_le S b

theorem auth1KeyKindGdhRecv_q_ddh (S : Setup) (b : QueryBudget) :
    ((pqxdhAuth1KeyKindCostedSims S).gdhRecv b).totalQueries
      authChalIfaceDdhQueryWeight samplerZeroQueryWeight b.q_total ≤
      5 * b.q_total ^ 2 + b.q_total + S.N_dh + S.N_sess_tot :=
  a1g2RecvKindProg_totalDdhQueries_le S b

theorem auth1KeyKindGdhRecv_q_prim (S : Setup) (b : QueryBudget) :
    ((pqxdhAuth1KeyKindCostedSims S).gdhRecv b).totalQueries
      authChalIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤ primQueryBudget S b :=
  a1g2RecvKindProg_totalPrimQueries_le S b

theorem auth1KeyKindGdhRecv_blocks (S : Setup) (b : QueryBudget) (ℓ : Nat) :
    GRedBlockBounded S b ℓ ((pqxdhAuth1KeyKindCostedSims S).gdhRecv b) :=
  a1g2RecvKindProg_blockBounded S b ℓ

theorem auth1KeyKindGdhRecv_costByKind (S : Setup) (b : QueryBudget) :
    ((pqxdhAuth1KeyKindCostedSims S).gdhRecv b).CostBoundedByKind authQueryKind (authKindCounts b)
      (stepCostBudgetSplit S b (b.q_ro + b.q_roRoot)) :=
  a1g2RecvKindProg_costBoundedByKind S b

end

end Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindGdhBounds
