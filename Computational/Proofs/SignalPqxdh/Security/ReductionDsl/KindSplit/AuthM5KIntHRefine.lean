/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.StepSimUnder -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseHRefine -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntH -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaHRefine
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendHRefine
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfMkHmArmsElim
meta import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfMkHmArmsElim
meta import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseHRefine

/-!
# Program-Level `primElimL prfHmacSpec` Refinement for `AuthM5KIntH` (`AuthM5KIntHRefine`)

Proves `ForgetSimUnder (primElimL prfHmacSpec P)` between `prfHmacM5_1KeyKindProg S b` and its
`pow8`-hoisted counterpart `prfHmacM5_1KeyKindProgH S b`, exporting:
* `prfHmacM5_1KeyKindProgH_forgetSim`
* `prfHmacM5_1KeyKindProgH_elim` (exact hypothesis required by `AuthM5WBase.authM5_int_adv_eq`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntHRefine

open OracleSpec OracleComp
open _root_.SignalPqxdh (Setup QueryBudget AuthQuery AuthAdversary BoundedAdv
  Primitives prfHmacSpec authMaxWireLen)
open _root_.SignalPqxdh.Costed (authCodec pqPrfHmacIface)
open _root_.SignalPqxdh.LegacyCosted (pqxdhOps hmacPrfOracle B)
open _root_.SignalPqxdh.Security.FgGapDh (embedPrim)
open _root_.ReductionDsl (Ty Var Expr Comp Env pqAtomicSig)
open _root_.Computational.Proofs.ReductionDsl.StepSim (mem_support_simulateQ)
open _root_.Computational.Proofs.ReductionDsl.StepSimUnder (ForgetSimUnder)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  embedTy embedVal projVal tlPrfHmac aiPrfHmac)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  PT Ext v bindV caseSumV firstMsgADE idealAuthSessionTy idealShadowTy sendQTy recvQTy
  eval_liftPrimComp)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfShadowRefine (
  ShElimInv ext_refl_wk get_cons_zero get_cons_succ)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfRecvShadowRefine (
  ext_step_wk)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfSendShadowRefine (shOf)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim (
  primElim0 primElimL)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (
  shadowArmC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (
  authM5StateTy RSM5 preparedM5SendTy finishAuthM5SendNoPE preparedM5RecvTy pmrTag)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseHRefine (
  m5IdealS m5AtomicIdealS m5ShadowIdealS simulateQ_primElimL_liftPrimComp
  embedPrim_map mem_support_embedPrim tlPrfHmac_unsup projVal_pair projVal_embedVal_m5
  eval_letV ceG_liftPrimComp
  supp_ret supp_letV supp_bindV supp_bind_caseOptV
  simMap_ret simMap_letV simMap_bindV simMap_ite simMap_caseOptV simMap_caseSumV
  finishAuthM5SendNoPE_ce firstMsgADE_eval_eq m5PersistPreparedSendE_ce
  prepareAuthM5SendHC_elim finishAuthM5SendNoPHC_elim finishNonIdealSendHC_elim
  finishUnifSendHC_elim m5IdealS_m5PersistPreparedSendE prepareAuthM5RecvHC_elim
  shadowInitC_mapComp_empty_elim_lift shadowFstC_elim_lift shadowArmC_bind_ret_elim_lift
  m5BaseArm_primChal1_shadow_elim_lift
  shadowBindC_liftM5Comp1_elim shadowBindC_liftM5Comp1_presSh_elim)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendHRefine (
  dispatchAuthQ_m5_elim_lift roM5ShadowArmC_idealS roRootM5ShadowArmC_idealS
  prepareAuthM5SendKC_ce prepareAuthM5RecvKC_ce finishAuthM5RecvKC_ce
  evalIdealRootCacheKC_ce evalCorruptedTailKC_ce)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaHRefine (
  syncM5ShadowRespC_bind_ret_idealS
  prepareAuthM5RecvKC_idealS finishAuthM5RecvKC_idealS)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt (
  armAStTy armSStTy armBStTy intArmStateTy intShadowStTy RSIntArm
  m5IntASendTailC m5IntSSendTailC m5IntBSendTailC
  m5IntARecvSchedC m5IntSRecvSchedC m5IntBRecvPreC
  m5IntSendKC m5IntRecvKC m5IntInitLegC
  m5IntBaseArmC m5IntSendArmC m5IntRecvArmC prfHmacM5HandleC prfHmacM5FinishC
  prfHmacM5_1KeyKindProg)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntH (
  intShadowStHTy
  m5IntASendTailHC m5IntSSendTailHC m5IntBSendTailHC m5IntSendHC m5IntRecvHC
  m5IntSendArmHC m5IntRecvArmHC prfHmacM5HandleHC prfHmacM5_1KeyKindProgH)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfMkHmArmsElim (
  hkdfRoC_ce rootRoC_ce)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac (hmForgeC)

local macro "unfold_vhelpers" : tactic => `(tactic| (
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseSumV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC))

private abbrev φHm (P : Primitives) := primElimL hmacPrfOracle.spec P

/-! ## Section 1: State Lifting and `m5IntRecvKC` Invariant -/

/-- Projection of raw `idealSessions` from `intShadowStTy.denote`. -/
@[expose, reducible] def m5IntIdealS (sR : intShadowStTy.denote) :
    List idealAuthSessionTy.denote :=
  m5ShadowIdealS sR.1

/-- Canonical shadow lift `intShadowStTy.denote → intShadowStHTy.denote`. -/
@[expose, reducible] def liftM5Int (P : Primitives) (sR : intShadowStTy.denote) :
    intShadowStHTy.denote :=
  (sR, embedVal idealShadowTy (shOf P (m5IntIdealS sR)))

private theorem m5IntRecvKC_idealS (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (mst : authM5StateTy.denote) (arm : intArmStateTy.denote) (x : recvQTy.denote) :
    ∀ r ∈ support ((m5IntRecvKC S F opk).eval (.cons ((mst, arm), x) .nil)),
      m5IdealS r.1.2 = m5IdealS mst := by
  unfold m5IntRecvKC
  iterate 3 apply supp_letV
  refine supp_bind_caseOptV (fun _ => supp_ret rfl) fun p hp => ?_
  rw [eval_liftPrimComp] at hp
  have hp' := prepareAuthM5RecvKC_idealS false S F.K_on opk _ _ _ (some p) (mem_support_embedPrim _ hp)
  refine supp_bindV fun _ _ => supp_letV (supp_bindV fun rsm hrsm => supp_ret ?_)
  rw [eval_liftPrimComp] at hrsm
  have hrsm' := finishAuthM5RecvKC_idealS false S F.K_on _ _ _ rsm (mem_support_embedPrim _ hrsm)
  simpa only [pmrTag, v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using
    hrsm'.trans hp'.2

/-! ## Section 2: `AuthM5KInt`-Specific Cross-Context Congruence (`ceAuto`) -/

section CrossCtx

attribute [local irreducible] firstMsgADE

variable {Δ₁ Δ₂ : List PT} {ρ₁ : Env Δ₁} {ρ₂ : Env Δ₂}

private theorem hmForgeC_ce (K : ℕ) {a₁ : Expr pqxdhOps Δ₁ _} {a₂ : Expr pqxdhOps Δ₂ _}
    (ha : a₁.eval ρ₁ = a₂.eval ρ₂) :
    (hmForgeC K a₁).eval ρ₁ = (hmForgeC K a₂).eval ρ₂ := by
  unfold hmForgeC
  unfold_vhelpers
  ceAuto []

private theorem m5IntSCheckDecC_ce
    {k₁ c₁ : Expr pqxdhOps Δ₁ (B 32)} {k₂ c₂ : Expr pqxdhOps Δ₂ (B 32)}
    {ad₁ : Expr pqxdhOps Δ₁ (B 8318)} {ad₂ : Expr pqxdhOps Δ₂ (B 8318)}
    {pqm₁ ct₁ : Expr pqxdhOps Δ₁ (B authMaxWireLen)}
    {pqm₂ ct₂ : Expr pqxdhOps Δ₂ (B authMaxWireLen)}
    (hk : k₁.eval ρ₁ = k₂.eval ρ₂) (hc : c₁.eval ρ₁ = c₂.eval ρ₂)
    (had : ad₁.eval ρ₁ = ad₂.eval ρ₂) (hpq : pqm₁.eval ρ₁ = pqm₂.eval ρ₂)
    (hct : ct₁.eval ρ₁ = ct₂.eval ρ₂) :
    (AuthM5KInt.m5IntSCheckDecC k₁ c₁ ad₁ pqm₁ ct₁).eval ρ₁ =
      (AuthM5KInt.m5IntSCheckDecC k₂ c₂ ad₂ pqm₂ ct₂).eval ρ₂ := by
  unfold AuthM5KInt.m5IntSCheckDecC
  unfold_vhelpers
  ceAuto []

section RecvSchedCe
variable (K_on K_ro : ℕ) {Γ₁ Γ₂ Γ₃ Γ₁' Γ₂' Γ₃' : List PT}
  {mst₁ : Var Γ₁ authM5StateTy} {p₁ : Var Γ₂ preparedM5RecvTy}
  {mst₂ : Var Γ₁' authM5StateTy} {p₂ : Var Γ₂' preparedM5RecvTy}
  [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₁] [Ext Γ₃ Δ₁] [Ext Γ₁' Δ₂] [Ext Γ₂' Δ₂] [Ext Γ₃' Δ₂]

set_option maxHeartbeats 600000 in
private theorem m5IntARecvSchedC_ce {aSt₁ : Var Γ₃ armAStTy} {aSt₂ : Var Γ₃' armAStTy}
    (hm : (v mst₁).eval ρ₁ = (v mst₂).eval ρ₂) (hp : (v p₁).eval ρ₁ = (v p₂).eval ρ₂)
    (ha : (v aSt₁).eval ρ₁ = (v aSt₂).eval ρ₂) :
    (m5IntARecvSchedC K_on K_ro mst₁ p₁ aSt₁).eval ρ₁ =
      (m5IntARecvSchedC K_on K_ro mst₂ p₂ aSt₂).eval ρ₂ := by
  unfold m5IntARecvSchedC
  unfold_vhelpers
  ceAuto [hkdfRoC_ce, rootRoC_ce, evalCorruptedTailKC_ce, evalIdealRootCacheKC_ce, hmForgeC_ce]

set_option maxHeartbeats 600000 in
private theorem m5IntSRecvSchedC_ce {sSt₁ : Var Γ₃ armSStTy} {sSt₂ : Var Γ₃' armSStTy}
    (hm : (v mst₁).eval ρ₁ = (v mst₂).eval ρ₂) (hp : (v p₁).eval ρ₁ = (v p₂).eval ρ₂)
    (hs : (v sSt₁).eval ρ₁ = (v sSt₂).eval ρ₂) :
    (m5IntSRecvSchedC K_on K_ro mst₁ p₁ sSt₁).eval ρ₁ =
      (m5IntSRecvSchedC K_on K_ro mst₂ p₂ sSt₂).eval ρ₂ := by
  unfold m5IntSRecvSchedC
  unfold_vhelpers
  ceAuto [hkdfRoC_ce, rootRoC_ce, evalCorruptedTailKC_ce, evalIdealRootCacheKC_ce,
    m5IntSCheckDecC_ce]

set_option maxHeartbeats 600000 in
private theorem m5IntBRecvPreC_ce {bSt₁ : Var Γ₃ armBStTy} {bSt₂ : Var Γ₃' armBStTy}
    (hm : (v mst₁).eval ρ₁ = (v mst₂).eval ρ₂) (hp : (v p₁).eval ρ₁ = (v p₂).eval ρ₂)
    (hb : (v bSt₁).eval ρ₁ = (v bSt₂).eval ρ₂) :
    (m5IntBRecvPreC K_on K_ro mst₁ p₁ bSt₁).eval ρ₁ =
      (m5IntBRecvPreC K_on K_ro mst₂ p₂ bSt₂).eval ρ₂ := by
  unfold m5IntBRecvPreC
  unfold_vhelpers
  ceAuto [hkdfRoC_ce, rootRoC_ce, evalCorruptedTailKC_ce, evalIdealRootCacheKC_ce]

end RecvSchedCe

end CrossCtx

/-! ## Section 3: Hoisted 3-Arm Send and Recv `primElimL prfHmacSpec` Refinements -/

section IntSendTails
variable (P : Primitives) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
  (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) (sh : Var Γ₄ idealShadowTy)
  [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] (ρ : Env Δ)
  (hSh : ShElimInv P ((v sh).eval ρ) (m5IdealS ((v mst).eval ρ)))

include hSh

private theorem m5IntBSendTailHC_elim (bSt : Var Γ₃ armBStTy) :
    simulateQ (primElim0 P) ((m5IntBSendTailHC p mst bSt sh (Δ := Δ)).eval ρ) =
      (fun r => (r, shOf P (m5IdealS r.1.2))) <$>
        simulateQ (primElim0 P) ((m5IntBSendTailC p mst bSt (Δ := Δ)).eval ρ) := by
  unfold m5IntBSendTailHC m5IntBSendTailC
  unfold_vhelpers
  simp only [Comp.eval, pure_bind, simulateQ_bind, simulateQ_pure, map_bind, map_pure]
  rw [finishUnifSendHC_elim P p mst _ sh _
    (by simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hSh),
    bind_map_left]
  rfl

private theorem m5IntASendTailHC_elim (K_on : ℕ) (aSt : Var Γ₃ armAStTy) :
    simulateQ (φHm P) ((m5IntASendTailHC K_on p mst aSt sh (Δ := Δ)).eval ρ) =
      (fun r => (r, shOf P (m5IdealS r.1.2))) <$>
        simulateQ (φHm P) ((m5IntASendTailC K_on p mst aSt (Δ := Δ)).eval ρ) := by
  unfold m5IntASendTailHC m5IntASendTailC
  refine simMap_ite (φHm P) _ rfl ?_ ?_
  · refine simMap_bindV (φHm P) _ rfl fun _ =>
      simMap_bindV (φHm P) _ rfl fun _ =>
      simMap_bindV (φHm P) _ rfl fun _ =>
      simMap_caseOptV (φHm P) _ rfl ?_ fun _ =>
      simMap_letV (φHm P) _ rfl fun _ =>
      simMap_letV (φHm P) _ rfl fun _ =>
      simMap_bindV (φHm P) _ rfl fun _ =>
      simMap_bindV (φHm P) _ rfl fun _ =>
      simMap_caseOptV (φHm P) _ rfl ?_ fun _ => ?_
    on_goal 3 =>
      simp only [bindV, Comp.eval, simulateQ_bind, simulateQ_pure]
      rw [simulateQ_primElimL_liftPrimComp P, finishAuthM5SendNoPHC_elim P]
      · rw [eval_letV, Comp.eval, simulateQ_pure]
        generalize (finishAuthM5SendNoPE _ _ _ _ _ _ _ _ _ _).eval _ = rsm
        rfl
      · simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hSh
    all_goals
      refine simMap_ret (φHm P) _ (Prod.ext rfl ?_)
      simpa only [ShElimInv, shOf, m5IdealS_m5PersistPreparedSendE, v, Expr.eval,
        ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hSh
  · simp only [bindV, Comp.eval, simulateQ_bind, simulateQ_pure, map_bind, map_pure]
    rw [simulateQ_primElimL_liftPrimComp P, simulateQ_primElimL_liftPrimComp P,
      finishNonIdealSendHC_elim P p mst sh ρ hSh, embedPrim_map, bind_map_left]
    rfl

private theorem m5IntSSendTailHC_elim (sSt : Var Γ₃ armSStTy) :
    simulateQ (φHm P) ((m5IntSSendTailHC p mst sSt sh (Δ := Δ)).eval ρ) =
      (fun r => (r, shOf P (m5IdealS r.1.2))) <$>
        simulateQ (φHm P) ((m5IntSSendTailC p mst sSt (Δ := Δ)).eval ρ) := by
  unfold m5IntSSendTailHC m5IntSSendTailC
  refine simMap_letV (φHm P) _ rfl fun _ =>
    simMap_letV (φHm P) _ rfl fun _ =>
    simMap_bindV (φHm P) _ rfl fun _ =>
    simMap_bindV (φHm P) _ rfl fun _ =>
    simMap_caseOptV (φHm P) _ rfl ?_ fun _ =>
    simMap_letV (φHm P) _ rfl fun _ =>
    simMap_ite (φHm P) _ rfl ?_ ?_
  · refine simMap_ret (φHm P) _ (Prod.ext rfl ?_)
    simpa only [ShElimInv, shOf, m5IdealS_m5PersistPreparedSendE, v, Expr.eval,
      ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hSh
  on_goal 1 =>
    refine simMap_bindV (φHm P) _ rfl fun _ => ?_
  all_goals
    refine simMap_bindV (φHm P) _ rfl fun _ =>
      simMap_bindV (φHm P) _ rfl fun _ => ?_
    simp only [bindV, Comp.eval, simulateQ_bind, simulateQ_pure]
    rw [simulateQ_primElimL_liftPrimComp P, finishAuthM5SendNoPHC_elim P]
    · dsimp only [Expr.eval]
      generalize (finishAuthM5SendNoPE _ _ _ _ _ _ _ _ _ _).eval _ = rsm
      rfl
    · simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hSh

end IntSendTails

attribute [local irreducible] firstMsgADE in
private theorem m5IntSendHC_elim (P : Primitives) (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (mst : authM5StateTy.denote) (arm : intArmStateTy.denote) (x : sendQTy.denote)
    (sh : idealShadowTy.denote) (hSh : ShElimInv P sh (m5IdealS mst)) :
    simulateQ (φHm P) ((m5IntSendHC S F opk).eval (.cons (((mst, arm), x), sh) .nil)) =
      (fun r => (r, shOf P (m5IdealS r.1.2))) <$>
        simulateQ (φHm P) ((m5IntSendKC S F opk).eval (.cons ((mst, arm), x) .nil)) := by
  unfold m5IntSendHC m5IntSendKC
  simp only [eval_letV, Expr.eval, v, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero]
  refine simMap_ite (φHm P) _ (by
    cases opk
    · rfl
    · rfl) ?_ ?_
  on_goal 2 =>
    refine simMap_bindV (φHm P) _ ?_ fun _ =>
      simMap_caseOptV (φHm P) _ rfl ?_ fun _ =>
      simMap_caseSumV (φHm P) _ (by simp only [Expr.eval, get_cons_succ, get_cons_zero]) ?_ fun _ =>
      simMap_caseSumV (φHm P) _ rfl ?_ ?_
    on_goal 1 =>
      rw [simulateQ_primElimL_liftPrimComp P, simulateQ_primElimL_liftPrimComp P,
        prepareAuthM5SendHC_elim P false S F.K_on F.K_ro]
      exact congrArg (fun c => embedPrim (simulateQ (primElim0 P) c))
        (prepareAuthM5SendKC_ce rfl
          (by simp only [ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero])
          (by simp only [ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero]))
    on_goal 2 =>
      intro aSt
      simp only [bindV, Comp.eval, simulateQ_bind, simulateQ_pure, map_bind, map_pure]
      rw [m5IntASendTailHC_elim P _ _ _ _
        (by simpa only [Expr.eval, v, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hSh)
        F.K_on _, bind_map_left]
      exact congrArg (fun c => (simulateQ (φHm P) c) >>=
        fun (r : RSM5.denote × armAStTy.denote) =>
          pure ((r.1, Sum.inl r.2), shOf P (m5IdealS r.1.2)))
        (by ceAutoG [m5PersistPreparedSendE_ce, finishAuthM5SendNoPE_ce, firstMsgADE_eval_eq])
    on_goal 2 =>
      intro sSt
      simp only [bindV, Comp.eval, simulateQ_bind, simulateQ_pure, map_bind, map_pure]
      rw [m5IntSSendTailHC_elim P _ _ _ _
        (by simpa only [Expr.eval, v, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hSh)
        _, bind_map_left]
      exact congrArg (fun c => (simulateQ (φHm P) c) >>=
        fun (r : RSM5.denote × armSStTy.denote) =>
          pure ((r.1, Sum.inr (Sum.inl r.2)), shOf P (m5IdealS r.1.2)))
        (by ceAutoG [m5PersistPreparedSendE_ce, finishAuthM5SendNoPE_ce, firstMsgADE_eval_eq])
    on_goal 2 =>
      intro bSt
      simp only [bindV, Comp.eval, simulateQ_bind, simulateQ_pure, map_bind, map_pure]
      rw [simulateQ_primElimL_liftPrimComp P, simulateQ_primElimL_liftPrimComp P,
        m5IntBSendTailHC_elim P _ _ _ _
        (by simpa only [Expr.eval, v, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hSh)
        _, embedPrim_map, bind_map_left]
      exact congrArg (fun c => embedPrim (simulateQ (primElim0 P) c) >>=
        fun (r : RSM5.denote × armBStTy.denote) =>
          pure ((r.1, Sum.inr (Sum.inr r.2)), shOf P (m5IdealS r.1.2)))
        (by ceAutoG [m5PersistPreparedSendE_ce, finishAuthM5SendNoPE_ce, firstMsgADE_eval_eq])
  all_goals
    refine simMap_ret (φHm P) _ (Prod.ext ?_ ?_)
    · refine Prod.ext (Prod.ext rfl (by simp only [Expr.eval, get_cons_succ, get_cons_zero])) ?_
      rcases arm with _ | _ | _
      all_goals rfl
    · simpa only [ShElimInv, shOf, Expr.eval, v, ext_step_wk, ext_refl_wk,
        get_cons_succ, get_cons_zero] using hSh

private theorem m5IntRecvHC_elim (P : Primitives) (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (mst : authM5StateTy.denote) (arm : intArmStateTy.denote) (x : recvQTy.denote)
    (sh : idealShadowTy.denote) (hSh : ShElimInv P sh (m5IdealS mst)) :
    simulateQ (φHm P) ((m5IntRecvHC S F opk).eval (.cons (((mst, arm), x), sh) .nil)) =
      simulateQ (φHm P) ((m5IntRecvKC S F opk).eval (.cons ((mst, arm), x) .nil)) := by
  rw [← id_map (simulateQ (φHm P) ((m5IntRecvKC S F opk).eval _))]
  unfold m5IntRecvHC m5IntRecvKC
  simp only [eval_letV, Expr.eval, v, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero]
  refine simMap_bindV (φHm P) id ?_ fun _ =>
    simMap_caseOptV (φHm P) id rfl
      (simMap_ret (φHm P) id (by
        simp only [Expr.eval, get_cons_succ, get_cons_zero]
        rfl))
      fun _ =>
    simMap_bindV (φHm P) id ?_ fun _ =>
    simMap_letV (φHm P) id rfl fun _ =>
    simMap_bindV (φHm P) id ?_ fun _ =>
    simMap_ret (φHm P) id rfl
  · rw [simulateQ_primElimL_liftPrimComp P, simulateQ_primElimL_liftPrimComp P,
      prepareAuthM5RecvHC_elim P false S F.K_on opk _ _ _ _
        (by simpa only [Expr.eval, v, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hSh)]
    exact congrArg (fun c => embedPrim (simulateQ (primElim0 P) c))
      (prepareAuthM5RecvKC_ce
        (by simp only [ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero])
        (by simp only [ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero]))
  · simp only [caseSumV, Comp.eval, Expr.eval, get_cons_succ, get_cons_zero]
    rcases arm with aSt | sSt | bSt
    all_goals
      simp only [bindV, Comp.eval, simulateQ_bind, simulateQ_pure]
      refine congrArg (fun c => (simulateQ (φHm P) c) >>= _) ?_
    · exact ceG_liftPrimComp (m5IntARecvSchedC_ce F.K_on F.K_ro
        (by simp only [Expr.eval, v, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero]) rfl rfl)
    · exact ceG_liftPrimComp (m5IntSRecvSchedC_ce F.K_on F.K_ro
        (by simp only [Expr.eval, v, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero]) rfl rfl)
    · ceAutoG [m5IntBRecvPreC_ce]
  · exact congrArg (simulateQ (φHm P)) (ceG_liftPrimComp (finishAuthM5RecvKC_ce rfl rfl))

/-! ## Section 4: Atomic Arm Lifts and `ForgetSimUnder` Assembly -/

attribute [local irreducible] AuthM5KBase.syncM5ShadowRespC AuthM5KBase.roM5ShadowArmC
  AuthM5KBase.roRootM5ShadowArmC AuthM5KInt.m5IntRecvKC AuthM5KInt.m5IntSendKC
  AuthM5KIntH.m5IntRecvHC AuthM5KIntH.m5IntSendHC AuthM5KInt.addNonB2IfSBAtomicE

private theorem prfHmacM5HandleHC_elim_lift (S : Setup) (F : AuthKindFuels) (P : Primitives)
    (sR : intShadowStTy.denote) (t : AuthQuery S) :
    simulateQ (φHm P)
        ((prfHmacM5HandleHC S F).eval
          (.cons (liftM5Int P sR) (.cons ((authCodec S).qenc t) .nil))) =
      Prod.map id (liftM5Int P) <$>
        simulateQ (φHm P)
          ((prfHmacM5HandleC S F).eval (.cons sR (.cons ((authCodec S).qenc t) .nil))) := by
  have hSync : ∀ {a : Ty pqAtomicSig} (xv : a.denote) (u : (embedTy RSIntArm).denote)
      (q : (Ty.prod (authCodec S).R intShadowStTy).denote),
      q ∈ support (simulateQ (φHm P)
        ((Comp.bind (AuthM5KBase.syncM5ShadowRespC (I := pqPrfHmacIface) F.K_cap (.fst .v0)
            (.snd (.fst .v2)))
          (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v1))))).eval
            (.cons u (.cons xv (.cons sR (.cons ((authCodec S).qenc t) .nil)))))) →
      m5IntIdealS q.2 = m5AtomicIdealS u.1.2 :=
    fun xv u q hq => syncM5ShadowRespC_bind_ret_idealS F.K_cap (.fst .v0) (.snd (.fst .v2))
      (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v1)))
      (.cons u (.cons xv (.cons sR (.cons ((authCodec S).qenc t) .nil))))
      (P := fun (q : (Ty.prod (authCodec S).R intShadowStTy).denote) =>
        m5IntIdealS q.2 = m5AtomicIdealS u.1.2)
      (fun _ hw => hw) q (mem_support_simulateQ (φHm P) _ hq)
  dsimp only [prfHmacM5HandleHC, prfHmacM5HandleC]
  refine dispatchAuthQ_m5_elim_lift (φHm P) (Prod.map id (liftM5Int P))
    false F.K_on t ?_ ?_
    (fun step => shadowArmC (m5IntBaseArmC S (fun mst x => step mst x)))
    (fun step => m5IntBaseArmC S (fun mst x => step mst x))
    (m5IntSendArmHC S F) (m5IntSendArmC S F) (m5IntRecvArmHC S F) (m5IntRecvArmC S F)
    ?_ ?_ ?_ ?_ ?_ ?_
  · rfl
  · rfl
  · intro _ step hStep xv
    unfold m5IntBaseArmC
    refine m5BaseArm_primChal1_shadow_elim_lift P m5IntIdealS (fun mst x => step mst x)
      (.fst (.fst .v1)) xv sR (.cons ((authCodec S).qenc t) .nil)
      hStep rfl ?_ tlPrfHmac tlPrfHmac_unsup (φHm P)
    exact fun _ => rfl
  · intro opk xv
    unfold m5IntSendArmHC m5IntSendArmC
    refine shadowBindC_liftM5Comp1_elim tlPrfHmac tlPrfHmac_unsup (φHm P) P
      m5IntIdealS (resL := RSIntArm) (fun r => r.1.2) (fun u => u.1.2) xv sR
      (.cons ((authCodec S).qenc t) .nil) rfl
      (fun _ => congrArg m5IdealS (projVal_embedVal_m5 _)) ?_ (fun u _ q hq => hSync xv u q hq)
    dsimp only [Expr.eval, Expr.v0, Expr.v1, Env.get, m5IntIdealS, m5ShadowIdealS, m5AtomicIdealS]
    rw [projVal_pair, projVal_pair]
    exact m5IntSendHC_elim P S F opk
      (projVal authM5StateTy sR.1.1) (projVal intArmStateTy sR.2) (projVal sendQTy xv) _ rfl
  · intro opk xv
    unfold m5IntRecvArmHC m5IntRecvArmC
    refine shadowBindC_liftM5Comp1_presSh_elim tlPrfHmac tlPrfHmac_unsup
      (φHm P) P m5IntIdealS (resL := RSIntArm)
      (fun r => r.1.2) (fun u => u.1.2) xv sR (.cons ((authCodec S).qenc t) .nil) rfl
      (fun _ => congrArg m5IdealS (projVal_embedVal_m5 _)) ?_ ?_ (fun u _ q hq => hSync xv u q hq)
    · dsimp only [Expr.eval, Expr.v0, Expr.v1, Env.get, m5IntIdealS, m5ShadowIdealS, m5AtomicIdealS]
      rw [projVal_pair, projVal_pair]
      exact m5IntRecvHC_elim P S F opk
        (projVal authM5StateTy sR.1.1) (projVal intArmStateTy sR.2) (projVal recvQTy xv) _ rfl
    · dsimp only [Expr.eval, Expr.v0, Expr.v1, Env.get, m5IntIdealS, m5ShadowIdealS, m5AtomicIdealS]
      rw [projVal_pair, projVal_pair]
      exact m5IntRecvKC_idealS S F opk
        (projVal authM5StateTy sR.1.1) (projVal intArmStateTy sR.2) (projVal recvQTy xv)
  · exact fun sec => shadowArmC_bind_ret_elim_lift (φHm P) P m5IntIdealS _ _ sec sR _
      fun _ hq => roM5ShadowArmC_idealS aiPrfHmac false F.K_cap _ _ _ hq
  · exact fun inp => shadowArmC_bind_ret_elim_lift (φHm P) P m5IntIdealS _ _ inp sR _
      fun _ hq => roRootM5ShadowArmC_idealS aiPrfHmac false F.K_cap _ _ _ hq
  · simp only [Comp.eval, Expr.eval, Env.get, Expr.v1]
    rfl

/-- One-stage `ForgetSimUnder (primElimL hmacPrfOracle.spec P)` witness from `prfHmacM5_1KeyKindProg S b`
to `prfHmacM5_1KeyKindProgH S b` via `forget := liftM5Int P`. -/
theorem prfHmacM5_1KeyKindProgH_forgetSim (S : Setup) (b : QueryBudget) (P : Primitives) :
    ForgetSimUnder (primElimL hmacPrfOracle.spec P)
      (prfHmacM5_1KeyKindProg S b)
      (prfHmacM5_1KeyKindProgH S b)
      (liftM5Int P) (m := 0) (fun _ _ => False) (fun _ => 0) () (fun _ _ => True) where
  hInit :=
    ⟨by
       rw [simulateQ_map]
       exact (shadowInitC_mapComp_empty_elim_lift tlPrfHmac tlPrfHmac_unsup
         (primElimL hmacPrfOracle.spec P) P m5IntIdealS (m5IntInitLegC S b) _ () fun v0 hv0 => by
           simp only [m5IntInitLegC, bindV, eval_letV, Comp.eval, mem_support_bind_iff,
             mem_support_pure_iff] at hv0
           obtain ⟨_, _, _, _, rfl⟩ := hv0
           rfl).symm,
     fun _ _ => trivial⟩
  hHandle _ sR t _ _ _ :=
    ⟨by
       rw [simulateQ_map]
       exact (prfHmacM5HandleHC_elim_lift S (AuthKindFuels.ofBudget S b) P sR t).symm,
     fun _ _ => trivial⟩
  hFinish _ sR bOut _ _ :=
    (shadowFstC_elim_lift (primElimL hmacPrfOracle.spec P) (prfHmacM5FinishC _) sR _
      (.cons bOut .nil)).symm

/-- Exact `primElimL prfHmacSpec P` equality between `prfHmacM5_1KeyKindProgH S b` and
`prfHmacM5_1KeyKindProg S b`, matching `AuthM5WBase.authM5_int_adv_eq`. -/
theorem prfHmacM5_1KeyKindProgH_elim (S : Setup) (b : QueryBudget) (P : Primitives)
    (A : BoundedAdv (AuthAdversary S) b) :
    simulateQ (primElimL prfHmacSpec P)
        ((prfHmacM5_1KeyKindProgH S b).eval (fun _ => A.1.run) ()) =
      simulateQ (primElimL prfHmacSpec P)
        ((prfHmacM5_1KeyKindProg S b).eval (fun _ => A.1.run) ()) :=
  ((prfHmacM5_1KeyKindProgH_forgetSim S b P).eval_eq (primElimL hmacPrfOracle.spec P)
    (fun _ => A.1.run) (fun _ j => Fin.elim0 j)).symm

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntHRefine
