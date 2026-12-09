/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSend -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHRefine -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHCost

/-!
# Hoisted Shadow-Indexed Kind-Split Program for One-Key Auth `gdhSend` (`AuthGapDhKSendH`)

Defines `a1g2SendKindProgH`, the hoisted counterpart of `a1g2SendKindProg` (`AuthGapDhKSend`).
It shares `σ = a1g2ShadowStTy`, `handle = a1g2KindHandleH S b`, and `finish = a1g2KindFinish S b`
definitionally (`rfl`) with `a1g2KindProgH`, differing only in the 0-query initializer
`a1g2SendKindInit S b`. Proves `a1g2SendKindProgH_elim` (`AuthCoinDropRel` after primitive
elimination) by reusing `a1g2KindHandleH_step` and `a1g2KindFinish_scrub_eq` verbatim.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSendH

open OracleSpec OracleComp
open _root_.SignalPqxdh (Setup QueryBudget Primitives CryptoWellFormedPrimitivesδ authSpec
  sigAndDdhSpec)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface authCodec)
open _root_.ReductionDsl (Ty Comp Expr Env CostedReduction pqAtomicOps pqAtomicSig PB)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (embedVal projVal projVal_embedVal)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp_eval)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (a1gParams2Ty fgSimTy a1g2StTy emptySimE
  emptyAuthStE a1g2SendInitDsl fgInitSend2Dsl bindV)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim
  (primElimL)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK
  (a1g2ShadowStTy a1g2KindHandle a1g2KindFinish)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH
  (a1g2KindHandleH)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSend
  (a1g2SendKindInit a1g2SendKindProg)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHRefine
  (AuthCoinDropRel AuthSpecC AuthBaseStInv AuthSimBaseInv AuthSimFullInv A1gFullShadowInv
   scrubA1gSt scrubSimAtom scrubSimAtom_embedVal scrubSim_emptySimE
   mem_mapCompC mem_support_liftGdhToSign a1g2KindHandleH_step a1g2KindFinish_scrub_eq
   costedReduction_auth_elim_scrub)

/-- Hoisted kind-split shadow-indexed `CostedReduction` for one-key `Auth` `gdhSend`
(Case-C, `DH3`-only). Shares `σ`, `handle`, and `finish` definitionally with `a1g2KindProgH`. -/
@[expose] def a1g2SendKindProgH (S : Setup) (b : QueryBudget) :
    CostedReduction pqAtomicOps pqAuthSigAndDdhIface (authSpec S) (authCodec S)
      (.prod (PB 32) (PB 32)) .unit .bool (PB 32) where
  σ      := a1g2ShadowStTy
  init   := a1g2SendKindInit S b
  handle := a1g2KindHandleH S b
  finish := a1g2KindFinish S b

private theorem mem_support_simulateQ_oc {ι ι' α : Type} {S₀ : OracleSpec ι} {S₁ : OracleSpec ι'}
    (impl : QueryImpl S₀ (OracleComp S₁)) (oa : OracleComp S₀ α) :
    ∀ x ∈ support (simulateQ impl oa), x ∈ support oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro x hx; simpa using hx
  | query_bind q k ih =>
    intro x hx
    rw [simulateQ_query_bind, mem_support_bind_iff] at hx
    rcases hx with ⟨u, _, hx⟩
    exact (mem_support_bind_iff ..).mpr ⟨u, mem_support_query .., ih u x hx⟩

/-- Initializer invariant for `a1g2SendKindInit`: identical to `a1g2KindInit_inv` since both
produce `((U, V, role, spk?), emptySimE secb, emptyFgAuthShadowAuxE)` with 0 oracle queries. -/
theorem a1g2SendKindInit_inv (P : Primitives) (S : Setup) (b : QueryBudget)
    (uv : (Ty.prod (PB 32) (PB 32) : Ty pqAtomicSig).denote)
    (hUV : (∃ u, uv.1 = P.x25519Base u) ∧ (∃ v, uv.2 = P.x25519Base v)) :
    ∀ as ∈ support (simulateQ (primElimL AuthSpecC P)
        ((a1g2SendKindInit S b).eval (.cons uv .nil))),
      A1gFullShadowInv P as.2 ∧ scrubA1gSt as.2 = as.2 := by
  intro as has
  have has0 := mem_support_simulateQ_oc _ _ as has
  dsimp only [a1g2SendKindInit, Comp.eval] at has0
  rw [mem_support_bind_iff] at has0
  obtain ⟨_, hmap, has0⟩ := has0
  obtain ⟨rL, hrL, hwEq⟩ := mem_mapCompC _ hmap
  rw [support_pure, Set.mem_singleton_iff] at has0
  subst has0
  rw [← hwEq]
  unfold a1g2SendInitDsl fgInitSend2Dsl at hrL
  dsimp only [bindV, Comp.eval] at hrL
  rw [liftGdhComp_eval, mem_support_bind_iff] at hrL
  obtain ⟨r0, hr0, hrL⟩ := hrL
  rw [support_pure, Set.mem_singleton_iff] at hrL
  have hr0' := mem_support_liftGdhToSign hr0
  dsimp only [bindV, Comp.eval] at hr0'
  rw [mem_support_bind_iff] at hr0'
  obtain ⟨role, -, hr0'⟩ := hr0'
  rw [mem_support_bind_iff] at hr0'
  obtain ⟨spk?, -, hr0'⟩ := hr0'
  rw [mem_support_bind_iff] at hr0'
  obtain ⟨secb, -, hr0'⟩ := hr0'
  rw [support_pure, Set.mem_singleton_iff] at hr0'
  have hr0Sim : r0.2.2 = (emptySimE (.litBool secb)).eval (.nil : Env []) := by
    rw [hr0']; rfl
  have hr0Pa : r0.2.1 = (uv.1, (uv.2, (role, spk?))) := by
    rw [hr0']; rfl
  have hrLSnd : rL.2 = (r0.2, min b.q_total (min S.N_spk_tot S.N_recv)) := by
    rw [hrL]; rfl
  dsimp only [Expr.eval, Expr.v0]
  simp only [Env.get]
  have hStSim : (embedVal (.prod .unit a1g2StTy) rL).2.1.2 = embedVal fgSimTy r0.2.2 := by
    change (embedVal a1g2StTy rL.2).1.2 = _
    rw [hrLSnd]; rfl
  have hStPa : (embedVal (.prod .unit a1g2StTy) rL).2.1.1 = embedVal a1gParams2Ty r0.2.1 := by
    change (embedVal a1g2StTy rL.2).1.1 = _
    rw [hrLSnd]; rfl
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · dsimp only [A1gFullShadowInv]
    rw [hStPa, projVal_embedVal, hr0Pa]
    exact hUV
  · dsimp only [AuthSimFullInv]
    rw [hStSim, projVal_embedVal, hr0Sim]
    refine ⟨?_, ⟨(fun _ h => by simp [emptySimE, Expr.eval] at h),
      (fun _ h => by simp [emptySimE, Expr.eval] at h)⟩⟩
    simp [AuthSimBaseInv, AuthBaseStInv, emptySimE, emptyAuthStE, Expr.eval]
  · intro _ h; nomatch h
  · dsimp only [scrubA1gSt]
    rw [hStSim]
    have hScrubEmpty :
        scrubSimAtom (embedVal fgSimTy r0.2.2) = embedVal fgSimTy r0.2.2 := by
      rw [hr0Sim, scrubSimAtom_embedVal, scrubSim_emptySimE]
    rw [hScrubEmpty, ← hStSim]

/-- **Advantage side (`gdhSend`)**: `AuthCoinDropRel` between hoisted `a1g2SendKindProgH` and
unhoisted `a1g2SendKindProg` after pure primitive elimination on challenger base-point inputs. -/
theorem a1g2SendKindProgH_elim (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P)
    (A : (Ty.unit : Ty pqAtomicSig).denote →
      OracleComp (unifSpec + authSpec S) (Ty.bool : Ty pqAtomicSig).denote)
    (x : (Ty.prod (PB 32) (PB 32) : Ty pqAtomicSig).denote)
    (hUV : (∃ u, x.1 = P.x25519Base u) ∧ (∃ v, x.2 = P.x25519Base v)) :
    AuthCoinDropRel
      (simulateQ (primElimL sigAndDdhSpec P) ((a1g2SendKindProgH S b).eval A x))
      (simulateQ (primElimL sigAndDdhSpec P) ((a1g2SendKindProg S b).eval A x)) :=
  costedReduction_auth_elim_scrub S P
    (a1g2SendKindInit S b) (a1g2KindHandleH S b) (a1g2KindHandle S b)
    (a1g2KindFinish S b) scrubA1gSt (A1gFullShadowInv P) A x
    (a1g2SendKindInit_inv P S b x hUV) (a1g2KindHandleH_step hP S b)
    (a1g2KindFinish_scrub_eq S b)

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSendH
