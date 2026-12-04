/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.ReductionDsl.Soundness
import Computational.Proofs.SignalPqxdh.AtomicLift
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcrH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcrPostH
import Computational.Proofs.LegacySpec.Pqxdh.Security.Auth.Headline

/-!
# Structural primitive caps for the hoisted one-key Auth `shcr` program

Stage-wise `isPrimQuery₀` caps at `primQueryBudget` for `shcrAuth1KeyKindProgH`, mirroring
`Auth1KeyKindShcrBounds.pqxdhAuth1KeyKind_shcr_bounded` (route B (i)). The hoisted arms share the
per-arm prim-query bounds of the original program (`AuthCoreKCostShcrH`/`AuthCoreKCostShcrPostH`).
-/

namespace Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindShcrPrimBoundsH

public section

set_option autoImplicit false

open OracleComp (IsQueryBoundP isQueryBoundP_query_iff)
open _root_.SignalPqxdh (Setup QueryBudget AuthAdversary BoundedAdv PrimBaseSpec isPrimQuery₀)
open _root_.SignalPqxdh.Costed (pqAuthPrimIface)
open _root_.SignalPqxdh.Security (primQueryBudget authPrimIfacePrimQueryWeight samplerZeroQueryWeight)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (
  shcrKindInitC shcrKindHandlePreC shcrKindChDoneC shcrKindResumeC shcrKindHandlePostC
  shcrKindFinishC shcrAuth1KeyKindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCost (ofBudget_K_on_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcrH (
  shcrKindInitC_queries_prim_le shcrKindHandlePreC_queries_prim_le
  shcrKindChDoneC_queries_prim_le shcrKindFinishC_queries_prim_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcrPostH (
  shcrKindResumeC_queries_prim_le shcrKindHandlePostC_queries_prim_le)

theorem shcrAuth1KeyKindProgH_q_prim (S : Setup) (b : QueryBudget) :
    (shcrAuth1KeyKindProgH S b).totalQueries authPrimIfacePrimQueryWeight samplerZeroQueryWeight
      b.q_total ≤ primQueryBudget S b := by
  have hInit := shcrKindInitC_queries_prim_le S b
  have hPre := shcrKindHandlePreC_queries_prim_le S (AuthKindFuels.ofBudget S b)
  have hPost := shcrKindHandlePostC_queries_prim_le S (AuthKindFuels.ofBudget S b)
  have hDone := shcrKindChDoneC_queries_prim_le S (AuthKindFuels.ofBudget S b)
  have hRes := shcrKindResumeC_queries_prim_le S (AuthKindFuels.ofBudget S b)
  have hFin := shcrKindFinishC_queries_prim_le S (AuthKindFuels.ofBudget S b)
  have hKon : (AuthKindFuels.ofBudget S b).K_on ≤ b.q_total := ofBudget_K_on_le S b
  change (shcrKindInitC S b).queries
        authPrimIfacePrimQueryWeight samplerZeroQueryWeight +
      b.q_total * max
        ((shcrKindHandlePreC S (AuthKindFuels.ofBudget S b)).queries
          authPrimIfacePrimQueryWeight samplerZeroQueryWeight)
        ((shcrKindHandlePostC S (AuthKindFuels.ofBudget S b)).queries
          authPrimIfacePrimQueryWeight samplerZeroQueryWeight) +
      max
        ((shcrKindChDoneC S (AuthKindFuels.ofBudget S b)).queries
          authPrimIfacePrimQueryWeight samplerZeroQueryWeight)
        ((shcrKindResumeC S (AuthKindFuels.ofBudget S b)).queries
          authPrimIfacePrimQueryWeight samplerZeroQueryWeight) +
      (shcrKindFinishC S (AuthKindFuels.ofBudget S b)).queries
        authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
    16 * (b.q_total + 1) * (5 * S.N_dh + S.N_sess_tot + 12)
  generalize (shcrKindInitC S b).queries
    authPrimIfacePrimQueryWeight samplerZeroQueryWeight = qInit at hInit ⊢
  generalize (shcrKindHandlePreC S (AuthKindFuels.ofBudget S b)).queries
    authPrimIfacePrimQueryWeight samplerZeroQueryWeight = qPre at hPre ⊢
  generalize (shcrKindHandlePostC S (AuthKindFuels.ofBudget S b)).queries
    authPrimIfacePrimQueryWeight samplerZeroQueryWeight = qPost at hPost ⊢
  generalize (shcrKindChDoneC S (AuthKindFuels.ofBudget S b)).queries
    authPrimIfacePrimQueryWeight samplerZeroQueryWeight = qDone at hDone ⊢
  generalize (shcrKindResumeC S (AuthKindFuels.ofBudget S b)).queries
    authPrimIfacePrimQueryWeight samplerZeroQueryWeight = qRes at hRes ⊢
  generalize (shcrKindFinishC S (AuthKindFuels.ofBudget S b)).queries
    authPrimIfacePrimQueryWeight samplerZeroQueryWeight = qFin at hFin ⊢
  have hMaxH : max qPre qPost ≤ 40 + 30 * S.N_dh := by omega
  have hMulH := Nat.mul_le_mul_left b.q_total hMaxH
  have hMaxDR : max qDone qRes ≤ 20 := by omega
  nlinarith

/-- Stage-1 structural primitive cap of the hoisted `shcr` program. -/
theorem shcrAuth1KeyKindProgH_eval1_primBounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (x) :
    ((shcrAuth1KeyKindProgH S b).eval1 (fun _ => A.1.run) x b.q_total false).IsQueryBoundP
      (fun q => isPrimQuery₀ q = true) (primQueryBudget S b) := by
  have hTot := shcrAuth1KeyKindProgH_q_prim S b
  unfold _root_.ReductionDsl.TwoStageCostedReduction.totalQueries at hTot
  have hw : ∀ g x, isPrimQuery₀ (pqAuthPrimIface.enc g x) = true →
      1 ≤ authPrimIfacePrimQueryWeight g := fun _ _ _ => Nat.le_refl 1
  have hU : ∀ n, (pqAuthPrimIface.fwdU n).IsQueryBoundP (fun q => isPrimQuery₀ q = true) 0 :=
    fun n => (isQueryBoundP_query_iff (spec := PrimBaseSpec)
      (fun q => isPrimQuery₀ q = true) (Sum.inl n) 0).2 (fun h => by cases h)
  have h1 := (shcrAuth1KeyKindProgH S b).eval1_queryBound
    (fun q => isPrimQuery₀ q = true) authPrimIfacePrimQueryWeight samplerZeroQueryWeight
    hw hU (fun _ => A.1.run) x b.q_total false
  refine h1.mono ?_
  generalize (shcrAuth1KeyKindProgH S b).init.queries
    authPrimIfacePrimQueryWeight samplerZeroQueryWeight = qInit at hTot ⊢
  generalize (shcrAuth1KeyKindProgH S b).handlePre.queries
    authPrimIfacePrimQueryWeight samplerZeroQueryWeight = qPre at hTot ⊢
  generalize (shcrAuth1KeyKindProgH S b).handlePost.queries
    authPrimIfacePrimQueryWeight samplerZeroQueryWeight = qPost at hTot ⊢
  generalize (shcrAuth1KeyKindProgH S b).chDone.queries
    authPrimIfacePrimQueryWeight samplerZeroQueryWeight = qDone at hTot ⊢
  generalize (shcrAuth1KeyKindProgH S b).resume.queries
    authPrimIfacePrimQueryWeight samplerZeroQueryWeight = qRes at hTot ⊢
  generalize (shcrAuth1KeyKindProgH S b).finish.queries
    authPrimIfacePrimQueryWeight samplerZeroQueryWeight = qFin at hTot ⊢
  have hMaxH : qPre ≤ max qPre qPost := le_max_left _ _
  have hMulH := Nat.mul_le_mul_left b.q_total hMaxH
  have hMaxDR : qDone ≤ max qDone qRes := le_max_left _ _
  omega

/-- Stage-2 structural primitive cap of the hoisted `shcr` program (any stage-1 midpoint). -/
theorem shcrAuth1KeyKindProgH_eval2_primBounded (S : Setup) (b : QueryBudget) (m) (y) :
    ((shcrAuth1KeyKindProgH S b).eval2 m y b.q_total false).IsQueryBoundP
      (fun q => isPrimQuery₀ q = true) (primQueryBudget S b) := by
  have hTot := shcrAuth1KeyKindProgH_q_prim S b
  unfold _root_.ReductionDsl.TwoStageCostedReduction.totalQueries at hTot
  have hw : ∀ g x, isPrimQuery₀ (pqAuthPrimIface.enc g x) = true →
      1 ≤ authPrimIfacePrimQueryWeight g := fun _ _ _ => Nat.le_refl 1
  have hU : ∀ n, (pqAuthPrimIface.fwdU n).IsQueryBoundP (fun q => isPrimQuery₀ q = true) 0 :=
    fun n => (isQueryBoundP_query_iff (spec := PrimBaseSpec)
      (fun q => isPrimQuery₀ q = true) (Sum.inl n) 0).2 (fun h => by cases h)
  have h2 := (shcrAuth1KeyKindProgH S b).eval2_queryBound
    (fun q => isPrimQuery₀ q = true) authPrimIfacePrimQueryWeight samplerZeroQueryWeight
    hw hU m y b.q_total false
  refine h2.mono ?_
  generalize (shcrAuth1KeyKindProgH S b).init.queries
    authPrimIfacePrimQueryWeight samplerZeroQueryWeight = qInit at hTot ⊢
  generalize (shcrAuth1KeyKindProgH S b).handlePre.queries
    authPrimIfacePrimQueryWeight samplerZeroQueryWeight = qPre at hTot ⊢
  generalize (shcrAuth1KeyKindProgH S b).handlePost.queries
    authPrimIfacePrimQueryWeight samplerZeroQueryWeight = qPost at hTot ⊢
  generalize (shcrAuth1KeyKindProgH S b).chDone.queries
    authPrimIfacePrimQueryWeight samplerZeroQueryWeight = qDone at hTot ⊢
  generalize (shcrAuth1KeyKindProgH S b).resume.queries
    authPrimIfacePrimQueryWeight samplerZeroQueryWeight = qRes at hTot ⊢
  generalize (shcrAuth1KeyKindProgH S b).finish.queries
    authPrimIfacePrimQueryWeight samplerZeroQueryWeight = qFin at hTot ⊢
  have hMaxH : qPost ≤ max qPre qPost := le_max_right _ _
  have hMulH := Nat.mul_le_mul_left b.q_total hMaxH
  have hMaxDR : qRes ≤ max qDone qRes := le_max_right _ _
  omega

end

end Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindShcrPrimBoundsH
