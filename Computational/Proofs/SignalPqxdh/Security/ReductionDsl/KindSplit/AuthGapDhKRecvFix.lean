/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKFixG
import Computational.Proofs.WordRAM.Compile.LenAIRfl
import Computational.Proofs.SignalPqxdh.PqFixLift
import Computational.Proofs.SignalPqxdh.PqFixRename
import Computational.Proofs.SignalPqxdh.LegFixOkBase

/-!
# `allOpsE pqFixOkE` for `a1g2RecvKindProg`

**Checked by Lean.** Transfers the eight shared arms of `a1g2RecvKindProg` directly from
`AuthGapDhKFixG.a1g2KindProg_fix` via `PqFixRename.compRename_allOpsE_pqFixOkE`, and verifies
`init`, `send`, `recv`, and `finish` with `PqFixLift.mapComp_allOpsE` + `kernel_rfl`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvFix

open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.ReductionDsl (Ty Expr Comp Iface CostedReduction pqAtomicSig pqAtomicOps PB)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (tlAuthSigDdh)
open _root_.Computational.Proofs.SignalPqxdh.PqFixFacts (pqFixOkE)
open _root_.Computational.Proofs.SignalPqxdh.PqFixRename (compRename_allOpsE_pqFixOkE)
open _root_.Computational.Proofs.SignalPqxdh.LegFixOkBase (allOpsE_bind_of)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels dispatchAuthQ authSendQAtomicTy authRecvQAtomicTy authRespAtomicTy authQueryAtomicTy)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (
  a1g2ShadowStTy a1g2KindProg a1g2KindHandle liftGdh1 liftCs1)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKFixG (
  a1g2KindProg_fix)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv (
  a1g2RecvShadowStTy a1gRecvLiftA1gArm sampleRoleRecv2C fgInitRecv2Dsl a1g2RecvInitDsl
  a1gRecvArm_send a1gRecvArm_recv
  a1g2RecvKindInit a1g2RecvKindHandle a1g2RecvKindFinish a1g2RecvKindProg)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (sampleSpkPair2C bindV)

private theorem queryFixOk_tlAuthSigDdh : PqFixLift.QueryFixOk tlAuthSigDdh := by
  intro Γ g e he
  rcases g with t | (m | u) <;> (try cases t) <;> exact he

private theorem a1gRecvLiftA1gArm_allOpsE {qTy : Ty pqAtomicSig}
    (arm : Comp pqAtomicOps pqAuthSigAndDdhIface [qTy, a1g2ShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy a1g2ShadowStTy))
    (h : arm.allOpsE pqFixOkE = true) :
    (a1gRecvLiftA1gArm arm).allOpsE pqFixOkE = true := by
  simp only [a1gRecvLiftA1gArm, Comp.allOpsE, Expr.allOpsE, Expr.v0, Expr.v1,
    compRename_allOpsE_pqFixOkE, h, Bool.and_self]

theorem dispatchAuthQ_allOpsE_iff {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    (qE : Expr pqAtomicOps Γ authQueryAtomicTy)
    (a1 : Comp pqAtomicOps I (.nat :: Γ) out)
    (a2 : Comp pqAtomicOps I (.nat :: Γ) out)
    (a3 : Comp pqAtomicOps I (.prod .nat .nat :: Γ) out)
    (a4 : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: Γ) out)
    (a5 : Comp pqAtomicOps I (authSendQAtomicTy :: Γ) out)
    (a6 : Comp pqAtomicOps I (authSendQAtomicTy :: Γ) out)
    (a7 : Comp pqAtomicOps I (authRecvQAtomicTy :: Γ) out)
    (a8 : Comp pqAtomicOps I (authRecvQAtomicTy :: Γ) out)
    (a9 : Comp pqAtomicOps I (PB 192 :: Γ) out)
    (a10 : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: Γ) out)
    (a11 : Comp pqAtomicOps I (.unit :: Γ) out)
    (a12 : Comp pqAtomicOps I (PB 32 :: Γ) out) :
    (dispatchAuthQ qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12).allOpsE pqFixOkE = true ↔
      qE.allOpsE pqFixOkE = true ∧
      a1.allOpsE pqFixOkE = true ∧ a2.allOpsE pqFixOkE = true ∧ a3.allOpsE pqFixOkE = true ∧
      a4.allOpsE pqFixOkE = true ∧ a5.allOpsE pqFixOkE = true ∧ a6.allOpsE pqFixOkE = true ∧
      a7.allOpsE pqFixOkE = true ∧ a8.allOpsE pqFixOkE = true ∧ a9.allOpsE pqFixOkE = true ∧
      a10.allOpsE pqFixOkE = true ∧ a11.allOpsE pqFixOkE = true ∧ a12.allOpsE pqFixOkE = true := by
  simp only [dispatchAuthQ, Comp.allOpsE, Expr.allOpsE, Expr.v0, compRename_allOpsE_pqFixOkE,
    Bool.true_and, Bool.and_eq_true]

private theorem allOpsE_ite_of {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    {b : Expr pqAtomicOps Γ .bool}
    {c₁ c₂ : Comp pqAtomicOps pqAuthSigAndDdhIface Γ out}
    (hb : b.allOpsE pqFixOkE = true)
    (h₁ : c₁.allOpsE pqFixOkE = true) (h₂ : c₂.allOpsE pqFixOkE = true) :
    (Comp.ite b c₁ c₂).allOpsE pqFixOkE = true := by
  simp only [Comp.allOpsE, Bool.and_eq_true]
  exact ⟨hb, h₁, h₂⟩

private theorem allOpsE_liftGdh1_of {a out : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    {Γ : List (Ty pqAtomicSig)}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface [a] out)
    (argE : Expr pqAtomicOps Γ (_root_.Computational.Proofs.SignalPqxdh.AtomicLift.embedTy a))
    (hArg : argE.allOpsE pqFixOkE = true)
    (hc : (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp c).allOpsE
        PqFixLift.legFixOkE = true) :
    (liftGdh1 c argE).allOpsE pqFixOkE = true := by
  simp only [liftGdh1, liftCs1, Comp.allOpsE, Bool.and_eq_true]
  refine ⟨hArg, ?_⟩
  exact (compRename_allOpsE_pqFixOkE _ _).trans
    (PqFixLift.mapComp_allOpsE queryFixOk_tlAuthSigDdh _ hc)

private theorem a1gRecv_init (S : Setup) (b : QueryBudget) :
    (a1g2RecvKindInit S b).allOpsE pqFixOkE = true := by
  refine allOpsE_bind_of (PqFixLift.mapComp_allOpsE queryFixOk_tlAuthSigDdh _ ?_) rfl
  simp only [a1g2RecvInitDsl, fgInitRecv2Dsl, sampleRoleRecv2C, sampleSpkPair2C, bindV]
  repeat' split
  all_goals rfl

private theorem a1gRecv_send_arm (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (a1gRecvArm_send S F opk).allOpsE pqFixOkE = true := by
  unfold a1gRecvArm_send
  refine allOpsE_ite_of (by as_aux_lemma => kernel_rfl) rfl ?_
  refine allOpsE_bind_of ?_ (by as_aux_lemma => kernel_rfl)
  refine allOpsE_liftGdh1_of _ _ (by as_aux_lemma => kernel_rfl) ?_
  cases opk
  · as_aux_lemma => kernel_rfl
  · as_aux_lemma => kernel_rfl

private theorem a1gRecv_recv_arm (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (a1gRecvArm_recv S F opk).allOpsE pqFixOkE = true := by
  unfold a1gRecvArm_recv
  refine allOpsE_ite_of (by as_aux_lemma => kernel_rfl) rfl ?_
  refine allOpsE_bind_of ?_ (by as_aux_lemma => kernel_rfl)
  refine allOpsE_liftGdh1_of _ _ (by as_aux_lemma => kernel_rfl) ?_
  cases opk
  · as_aux_lemma => kernel_rfl
  · as_aux_lemma => kernel_rfl

private theorem a1gRecv_handle (S : Setup) (b : QueryBudget) :
    (a1g2RecvKindHandle S b).allOpsE pqFixOkE = true := by
  have hFix : (a1g2KindHandle S b).allOpsE pqFixOkE = true := by
    have h := a1g2KindProg_fix S b
    simp only [CostedReduction.allOpsE, a1g2KindProg, Bool.and_eq_true] at h
    exact h.2.1
  unfold a1g2KindHandle at hFix
  rw [dispatchAuthQ_allOpsE_iff] at hFix
  rcases hFix with ⟨_, h1, h2, h3, h4, _, _, _, _, h9, h10, h11, h12⟩
  unfold a1g2RecvKindHandle
  rw [dispatchAuthQ_allOpsE_iff]
  exact ⟨rfl,
    a1gRecvLiftA1gArm_allOpsE _ h1, a1gRecvLiftA1gArm_allOpsE _ h2,
    a1gRecvLiftA1gArm_allOpsE _ h3, a1gRecvLiftA1gArm_allOpsE _ h4,
    a1gRecv_send_arm S _ true, a1gRecv_send_arm S _ false,
    a1gRecv_recv_arm S _ true, a1gRecv_recv_arm S _ false,
    a1gRecvLiftA1gArm_allOpsE _ h9, a1gRecvLiftA1gArm_allOpsE _ h10,
    a1gRecvLiftA1gArm_allOpsE _ h11, a1gRecvLiftA1gArm_allOpsE _ h12⟩

private theorem a1gRecv_finish (S : Setup) (b : QueryBudget) :
    (a1g2RecvKindFinish S b).allOpsE pqFixOkE = true := by
  unfold a1g2RecvKindFinish
  exact allOpsE_liftGdh1_of _ _ rfl (by as_aux_lemma => kernel_rfl)

theorem a1g2RecvKindProg_fix (S : Setup) (b : QueryBudget) :
    (a1g2RecvKindProg S b).allOpsE pqFixOkE = true := by
  simp only [CostedReduction.allOpsE, a1g2RecvKindProg, Bool.and_eq_true]
  exact ⟨a1gRecv_init S b, a1gRecv_handle S b, a1gRecv_finish S b⟩

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvFix
