/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotH -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendHRefine -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfMkHmArmsElim
meta import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfMkHmArmsElim
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseHRefine
meta import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseHRefine

/-!
# Elimination Refinement for Hoisted `ckRecv` and `mkRecv` (`AuthM5KSlotHRefine`)

Proves `ForgetSimUnderPhi` and `simulateQ` elimination equivalence between the hoisted slot-PRF
reductions (`prfCkRecv1KeyKindProgH`, `prfMkRecv1KeyKindProgH`) and their unhoisted counterparts
(`prfCkRecv1KeyKindProg`, `prfMkRecv1KeyKindProg`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotHRefine

open OracleSpec OracleComp
open _root_.SignalPqxdh (Setup QueryBudget AuthQuery Bytes Primitives prfMsgKeysSpec authSpec)
open _root_.SignalPqxdh.Costed (authCodec)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps msgKeyPrfOracle)
open _root_.SignalPqxdh.Security.FgGapDh (embedPrim)
open _root_.ReductionDsl (Ty Var Expr Env Comp Iface pqAtomicSig pqAtomicOps PB)
open _root_.Computational.Proofs.ReductionDsl.StepSim (mem_support_simulateQ)
open _root_.Computational.Proofs.ReductionDsl.StepSimUnderPhi (ForgetSimUnderPhi)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  AtomicIface TagLift embedTy embedVal projVal projVal_embedVal tlAuthPrim tlPrfMk aiAuthPrim aiPrfMk)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  PT Ext v isSomeE boolOr pkbOpkB? aNone firstMsgADE
  idealAuthSessionTy idealShadowTy sendQTy recvQTy)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfShadowRefine (
  ShElimInv ext_refl_wk get_cons_zero get_cons_succ)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfRecvShadowRefine (
  ext_step_wk)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfSendShadowRefine (shOf)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim (
  primElim0 primElimL)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels authRespAtomicTy)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfMkHmArmsElim (
  hkdfRoC_ce rootRoC_ce)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (
  authM5StateTy preparedM5RecvTy
  roM5ShadowArmC roRootM5ShadowArmC liftM5Comp1 liftM5PrimChal1
  prepareAuthM5SendKC finishUnifSendKC prepareAuthM5RecvKC finishAuthM5RecvKC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH (shA)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseHRefine (
  m5IdealS m5AtomicIdealS m5ShadowIdealS
  simulateQ_primElimL_embedPrim simulateQ_primElimL_liftPrimComp mem_support_sim_liftPrimComp
  embedPrim_map tlAuthPrim_unsup tlPrfMk_unsup projVal_pair projVal_embedVal_m5
  eval_ite_bool sim_ite_map supp_ret_bind_ret_eq ceG_liftPrimComp
  finishAuthM5SendNoPE_ce firstMsgADE_eval_eq m5PersistPreparedSendE_ce
  prepareAuthM5SendHC_elim finishUnifSendHC_elim prepareAuthM5RecvHC_elim
  shadowArmC_elim_lift shadowArmC_ret_snd_elim_lift shadowArmC_bind_ret_elim_lift
  shadowBindC_elim_lift m5BaseArm_comp1_shadow_elim_lift m5BaseArm_primChal1_shadow_elim_lift
  shadowBindC_liftM5Comp1_elim mkShadowForgetSimPhi)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendHRefine (
  roM5ShadowArmC_idealS roRootM5ShadowArmC_idealS syncM5ShadowRespC_idealS
  prepareAuthM5RecvKC_idealS finishAuthM5RecvKC_idealS dispatchAuthQ_m5_elim_lift
  liftM5PrimChal1_eval bind_congr_eq mem_support_embedPrim
  prepareAuthM5SendKC_ce prepareAuthM5RecvKC_ce finishAuthM5RecvKC_ce
  evalIdealRootCacheKC_ce)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot (
  m5SlotMetaTy m5SlotResLegTy m5SlotShadowStTy
  m5SlotSendKC evalSlotRecvSchedPreKC
  evalSlotTargetForgedPrimKC evalSlotTargetForgedChalKC
  m5SlotRecvPrimKC m5SlotRecvChalKC
  slotSyncMetaC slotRoArmC slotRoRootArmC slotBaseArmPrimC slotBaseArmChalC
  m5SlotSendClosedKC m5SlotRecvPrimClosedKC m5SlotRecvChalClosedKC
  prfCkRecvInitLegC prfCkRecvKindHandleC prfCkRecv1KeyKindProg
  prfMkRecvInitLegC prfMkRecvKindHandleC prfMkRecv1KeyKindProg)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotH (
  m5SlotSendHC m5SlotRecvPrimHC m5SlotRecvChalHC
  m5SlotSendClosedHC m5SlotRecvPrimClosedHC m5SlotRecvChalClosedHC
  ckRecvArm_sendH ckRecvArm_recvH prfCkRecvKindHandleCH prfCkRecv1KeyKindProgH
  mkRecvArm_sendH mkRecvArm_recvH prfMkRecvKindHandleCH prfMkRecv1KeyKindProgH)

local macro "unfold_v" : tactic => `(tactic| (
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC))

private abbrev φMk (P : Primitives) :=
  primElimL _root_.SignalPqxdh.Costed.msgKeyPrfOracle.spec P

private abbrev φMkL (P : Primitives) :=
  primElimL msgKeyPrfOracle.spec P

/-- The raw ideal-session list inside `m5SlotShadowStTy`. -/
@[expose, reducible] def slotIdealS (s : m5SlotShadowStTy.denote) :
    List idealAuthSessionTy.denote :=
  m5ShadowIdealS s.1

/-! ## Section 1: Cross-Context Evaluation & Legacy Hoisted Leg Elimination Lemmas -/

set_option maxHeartbeats 800000 in
private theorem evalSlotRecvSchedPreKC_ce {K_on K_ro : ℕ}
    {Δ' Δ Γ₁' Γ₁ Γ₂' Γ₂ Γ₃' Γ₃ : List PT} {ρ' : Env Δ'} {ρ : Env Δ}
    {mst' : Var Γ₁' authM5StateTy} {mst : Var Γ₁ authM5StateTy}
    {metaV' : Var Γ₂' m5SlotMetaTy} {metaV : Var Γ₂ m5SlotMetaTy}
    {p' : Var Γ₃' preparedM5RecvTy} {p : Var Γ₃ preparedM5RecvTy}
    [Ext Γ₁' Δ'] [Ext Γ₁ Δ] [Ext Γ₂' Δ'] [Ext Γ₂ Δ] [Ext Γ₃' Δ'] [Ext Γ₃ Δ]
    (h1 : ρ'.get (Ext.wk mst') = ρ.get (Ext.wk mst))
    (h2 : ρ'.get (Ext.wk metaV') = ρ.get (Ext.wk metaV))
    (h3 : ρ'.get (Ext.wk p') = ρ.get (Ext.wk p)) :
    (evalSlotRecvSchedPreKC K_on K_ro mst' metaV' p').eval ρ' =
      (evalSlotRecvSchedPreKC K_on K_ro mst metaV p).eval ρ := by
  ceAuto [hkdfRoC_ce, rootRoC_ce, evalIdealRootCacheKC_ce]

attribute [local irreducible] firstMsgADE
  prepareAuthM5SendKC finishUnifSendKC
  prepareAuthM5RecvKC finishAuthM5RecvKC
  evalSlotRecvSchedPreKC evalSlotTargetForgedPrimKC evalSlotTargetForgedChalKC
  roM5ShadowArmC roRootM5ShadowArmC

private theorem m5SlotSendClosedHC_elim (P : Primitives) (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    (mst : authM5StateTy.denote) (metaV : m5SlotMetaTy.denote) (x : sendQTy.denote) :
    simulateQ (primElim0 P)
      ((m5SlotSendClosedHC S K_on K_ro opk).eval
        (.cons (((mst, metaV), x), shOf P (m5IdealS mst)) .nil)) =
      (fun r => (r, shOf P (m5IdealS r.1.2))) <$>
        simulateQ (primElim0 P)
          ((m5SlotSendClosedKC S K_on K_ro opk).eval (.cons ((mst, metaV), x) .nil)) := by
  unfold m5SlotSendClosedHC m5SlotSendClosedKC m5SlotSendHC m5SlotSendKC
  unfold_v
  simp only [Comp.eval, pure_bind, eval_ite_bool, v, Expr.eval,
    isSomeE, pkbOpkB?, aNone, ext_step_wk, ext_refl_wk, get_cons_zero, get_cons_succ]
  refine sim_ite_map _ _ _ _ _ _ _ (by simp only [simulateQ_pure, map_pure]) ?_
  simp only [simulateQ_bind, map_bind]
  rw [prepareAuthM5SendHC_elim P false S K_on K_ro]
  refine bind_congr_eq (congrArg (simulateQ (primElim0 P)) (prepareAuthM5SendKC_ce rfl rfl rfl))
    fun p? _ => ?_
  cases p? with
  | none => simp only [simulateQ_pure, map_pure]
  | some p =>
    dsimp only
    rw [show (AuthM5KBase.isTargetB2RootKeyE _ _).eval _ =
      (AuthM5KBase.isTargetB2RootKeyE _ (.fst (AuthM5KBase.pmsDrKey (.var .zero)))).eval _ by
        ceAutoG []]
    refine sim_ite_map _ _ _ _ _ _ _ (by simp only [simulateQ_pure, map_pure]) ?_
    simp only [simulateQ_bind, map_bind]
    rw [finishUnifSendHC_elim P _ _ _ _ _
      (by simp only [ShElimInv, shOf, v, Expr.eval, ext_step_wk, ext_refl_wk,
        get_cons_zero, get_cons_succ]), bind_map_left]
    refine bind_congr_eq (congrArg (simulateQ (primElim0 P)) (by
        unfold finishUnifSendKC
        ceAutoG [m5PersistPreparedSendE_ce, finishAuthM5SendNoPE_ce, firstMsgADE_eval_eq]))
      fun _ _ => by simp only [simulateQ_pure, map_pure]

private theorem m5SlotRecvPrimClosedHC_elim (P : Primitives) (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    (mst : authM5StateTy.denote) (metaV : m5SlotMetaTy.denote) (x : recvQTy.denote) :
    simulateQ (primElim0 P)
      ((m5SlotRecvPrimClosedHC S K_on K_ro opk).eval
        (.cons (((mst, metaV), x), shOf P (m5IdealS mst)) .nil)) =
      (fun r => (r, shOf P (m5IdealS r.1.2))) <$>
        simulateQ (primElim0 P)
          ((m5SlotRecvPrimClosedKC S K_on K_ro opk).eval (.cons ((mst, metaV), x) .nil)) := by
  unfold m5SlotRecvPrimClosedHC m5SlotRecvPrimClosedKC m5SlotRecvPrimHC m5SlotRecvPrimKC
  unfold_v
  simp only [Comp.eval, pure_bind, Expr.eval, aNone, simulateQ_bind, map_bind,
    v, ext_step_wk, ext_refl_wk, get_cons_zero, get_cons_succ]
  rw [prepareAuthM5RecvHC_elim P false S K_on opk _ _ _ _
    (by simp only [ShElimInv, shOf, v, Expr.eval, ext_step_wk, ext_refl_wk,
      get_cons_zero, get_cons_succ])]
  refine bind_congr_eq (congrArg (simulateQ (primElim0 P)) (prepareAuthM5RecvKC_ce rfl rfl))
    fun p? hp? => ?_
  cases p? with
  | none => simp only [simulateQ_pure, map_pure]
  | some p =>
    have hTag := prepareAuthM5RecvKC_idealS false S K_on opk (Var.zero : Var [authM5StateTy, _] _)
      (Var.zero : Var [recvQTy, m5SlotMetaTy, authM5StateTy, _] _) _
      (by with_reducible exact mem_support_simulateQ _ _ hp?)
    simp only [simulateQ_bind, map_bind]
    refine bind_congr_eq (congrArg (simulateQ (primElim0 P)) (evalSlotRecvSchedPreKC_ce rfl rfl rfl))
      fun pre? _ => ?_
    cases pre? with
    | none => simp only [simulateQ_pure, map_pure]
    | some pre =>
      simp only [simulateQ_bind, map_bind]
      refine bind_congr_eq (by
        cases pre.2.2 with
        | none => rfl
        | some _ =>
          exact congrArg (simulateQ (primElim0 P)) (by
            unfold evalSlotTargetForgedPrimKC
            ceAutoG []))
        fun _ _ => ?_
      refine bind_congr_eq (congrArg (simulateQ (primElim0 P)) (finishAuthM5RecvKC_ce rfl rfl))
        fun r hfin => ?_
      have hR := finishAuthM5RecvKC_idealS false S K_on _ _ _ (mem_support_simulateQ _ _ hfin)
      simp only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_zero, get_cons_succ] at hTag hR
      dsimp only [AuthM5KSlot.smForged, boolOr,
        Expr.eval, get_cons_zero, get_cons_succ]
      simp only [simulateQ_pure, map_pure, hR, hTag]
      rfl

set_option maxHeartbeats 600000 in
private theorem m5SlotRecvChalClosedHC_elim (P : Primitives) (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    (mst : authM5StateTy.denote) (metaV : m5SlotMetaTy.denote) (x : recvQTy.denote) :
    simulateQ (φMkL P)
      ((m5SlotRecvChalClosedHC S K_on K_ro opk).eval
        (.cons (((mst, metaV), x), shOf P (m5IdealS mst)) .nil)) =
      (fun r => (r, shOf P (m5IdealS r.1.2))) <$>
        simulateQ (φMkL P)
          ((m5SlotRecvChalClosedKC S K_on K_ro opk).eval (.cons ((mst, metaV), x) .nil)) := by
  unfold m5SlotRecvChalClosedHC m5SlotRecvChalClosedKC m5SlotRecvChalHC m5SlotRecvChalKC
  unfold_v
  simp only [Comp.eval, pure_bind, Expr.eval, aNone, simulateQ_bind, map_bind,
    v, ext_step_wk, ext_refl_wk, get_cons_zero, get_cons_succ]
  rw [simulateQ_primElimL_liftPrimComp, simulateQ_primElimL_liftPrimComp,
    prepareAuthM5RecvHC_elim P false S K_on opk _ _ _ _
      (by simp only [ShElimInv, shOf, v, Expr.eval, ext_step_wk, ext_refl_wk,
        get_cons_zero, get_cons_succ])]
  refine bind_congr_eq
    (congrArg (fun c => embedPrim
        (spec := msgKeyPrfOracle.spec) (simulateQ (primElim0 P) c))
      (prepareAuthM5RecvKC_ce rfl rfl))
    fun p? hp? => ?_
  cases p? with
  | none => simp only [simulateQ_pure, map_pure]
  | some p =>
    have hTag := prepareAuthM5RecvKC_idealS false S K_on opk (Var.zero : Var [authM5StateTy, _] _)
      (Var.zero : Var [recvQTy, m5SlotMetaTy, authM5StateTy, _] _) _
      (mem_support_simulateQ _ _ (mem_support_embedPrim _ hp?))
    simp only [simulateQ_bind, map_bind]
    refine bind_congr_eq
      (congrArg (simulateQ (φMkL P)) (ceG_liftPrimComp (evalSlotRecvSchedPreKC_ce rfl rfl rfl)))
      fun pre? _ => ?_
    cases pre? with
    | none => simp only [simulateQ_pure, map_pure]
    | some pre =>
      simp only [simulateQ_bind, map_bind]
      refine bind_congr_eq (by
        cases pre.2.2 with
        | none => rfl
        | some _ =>
          exact congrArg (simulateQ (φMkL P)) (by
            unfold evalSlotTargetForgedChalKC
            ceAutoG []))
        fun _ _ => ?_
      refine bind_congr_eq
        (congrArg (simulateQ (φMkL P)) (ceG_liftPrimComp (finishAuthM5RecvKC_ce rfl rfl)))
        fun r hfin => ?_
      have hR := finishAuthM5RecvKC_idealS false S K_on _ _ _
        (mem_support_sim_liftPrimComp P _ _ hfin)
      simp only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_zero, get_cons_succ] at hTag hR
      dsimp only [AuthM5KSlot.smForged, boolOr,
        Expr.eval, get_cons_zero, get_cons_succ]
      simp only [simulateQ_pure, map_pure, hR, hTag]
      rfl

/-! ## Section 2: Shared Atomic Shadow-Preservation, Leg-Arm & Dispatch Helpers -/

private theorem slotRoRootArmC_idealS {ι : Type} {T : OracleSpec.{0, 0} ι} (A : AtomicIface T)
    (cap : ℕ) {Γ : List (Ty pqAtomicSig)} (xv : ((PB 32).prod (PB 32)).denote)
    (sR : m5SlotShadowStTy.denote) (rest : Env Γ)
    {p : (authRespAtomicTy.prod m5SlotShadowStTy).denote}
    (hp : p ∈ support ((slotRoRootArmC A cap (Γ := Γ)).eval (.cons xv (.cons sR rest)))) :
    slotIdealS p.2 = slotIdealS sR := by
  unfold slotRoRootArmC at hp
  simp only [Comp.eval] at hp
  split_ifs at hp
  · simp only [support_pure, Set.mem_singleton_iff] at hp
    subst hp
    rfl
  · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
    rcases hp with ⟨q, hq, rfl⟩
    simp only [slotIdealS, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get]
    simpa only [Expr.eval, Expr.v1, Env.get] using roRootM5ShadowArmC_idealS A false cap _ _ _ hq

attribute [local irreducible] slotRoRootArmC slotSyncMetaC AuthM5KBase.syncM5ShadowRespC
  AuthCoreK.syncRoBothC m5SlotSendClosedHC m5SlotSendClosedKC
  m5SlotRecvPrimClosedHC m5SlotRecvPrimClosedKC m5SlotRecvChalClosedHC m5SlotRecvChalClosedKC

private theorem slotSyncMetaC_idealS {ι : Type} {T : OracleSpec.{0, 0} ι} {I : Iface pqAtomicSig T}
    (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (resE : Expr pqAtomicOps Γ (embedTy m5SlotResLegTy))
    (roBothE : Expr pqAtomicOps Γ AuthCoreK.roBothAvlTy) (ρ : Env Γ)
    {p : (authRespAtomicTy.prod m5SlotShadowStTy).denote}
    (hp : p ∈ support ((slotSyncMetaC (I := I) cap resE roBothE).eval ρ)) :
    slotIdealS p.2 = m5AtomicIdealS (resE.eval ρ).1.2 := by
  unfold slotSyncMetaC at hp
  exact supp_ret_bind_ret_eq (P := fun p => slotIdealS p.2 = m5AtomicIdealS (resE.eval ρ).1.2) hp
    fun ⟨_, _⟩ hv => syncM5ShadowRespC_idealS cap _ _ _ hv

private theorem slotLegArm_elim {ι : Type} {T : OracleSpec.{0, 0} ι}
    {IL : Iface pqSig T} {A : AtomicIface T} (tl : TagLift IL A) (hZero : ∀ g, tl.unsupportedW g = 0)
    (φ : QueryImpl T (OracleComp T)) (P : Primitives) (S : Setup) (F : AuthKindFuels) {arg : PT}
    {legH : Comp pqxdhOps IL [.prod (.prod (.prod authM5StateTy m5SlotMetaTy) arg) idealShadowTy]
      (.prod m5SlotResLegTy idealShadowTy)}
    {legO : Comp pqxdhOps IL [.prod (.prod authM5StateTy m5SlotMetaTy) arg] m5SlotResLegTy}
    (xv : (embedTy arg).denote) (sR : m5SlotShadowStTy.denote) (t : AuthQuery S)
    (hLeg : ∀ mst metaV x,
      simulateQ φ (legH.eval (.cons (((mst, metaV), x), shOf P (m5IdealS mst)) .nil)) =
        (fun r => (r, shOf P (m5IdealS r.1.2))) <$>
          simulateQ φ (legO.eval (.cons ((mst, metaV), x) .nil))) :
    simulateQ φ ((AuthShadowWrapH.shadowBindC
        (liftM5Comp1 tl legH (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2))
        (slotSyncMetaC F.K_cap .v0 (.snd (.fst .v2)))).eval
          (.cons xv (.cons (sR, embedVal idealShadowTy (shOf P (slotIdealS sR)))
            (.cons ((authCodec S).qenc t) .nil)))) =
      Prod.map id (fun s' => (s', embedVal idealShadowTy (shOf P (slotIdealS s')))) <$>
        simulateQ φ ((Comp.bind (liftM5Comp1 tl legO (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0))
          (slotSyncMetaC F.K_cap .v0 (.snd (.fst .v2)))).eval
            (.cons xv (.cons sR (.cons ((authCodec S).qenc t) .nil)))) := by
  refine shadowBindC_liftM5Comp1_elim tl hZero φ P slotIdealS (legH := legH)
    (fun r => r.1.2) (fun u => u.1.2) xv sR (.cons ((authCodec S).qenc t) .nil) rfl
    (fun _ => congrArg m5IdealS (projVal_embedVal_m5 _)) ?_
    (fun u _ _ hq => slotSyncMetaC_idealS F.K_cap .v0 (.snd (.fst .v2))
      (.cons u (.cons xv (.cons sR (.cons ((authCodec S).qenc t) .nil))))
      (mem_support_simulateQ φ _ hq))
  dsimp only [Expr.eval, Expr.v0, Expr.v1, Env.get, slotIdealS, m5ShadowIdealS, m5AtomicIdealS]
  rw [projVal_pair, projVal_pair]
  exact hLeg (projVal authM5StateTy sR.1.1) (projVal m5SlotMetaTy sR.2) (projVal arg xv)

/-! ## Section 3: `prfCkRecv1KeyKindProgH` and `prfMkRecv1KeyKindProgH` Elimination Refinements -/

private theorem prfCkRecvKindHandleCH_step (P : Primitives) (S : Setup) (F : AuthKindFuels)
    (sR : m5SlotShadowStTy.denote) (t : AuthQuery S) :
    simulateQ (primElim0 P)
      ((prfCkRecvKindHandleCH S F).eval
        (.cons (sR, embedVal idealShadowTy (shOf P (slotIdealS sR)))
          (.cons ((authCodec S).qenc t) .nil))) =
    Prod.map id (fun s' => (s', embedVal idealShadowTy (shOf P (slotIdealS s')))) <$>
      simulateQ (primElim0 P)
        ((prfCkRecvKindHandleC S F).eval (.cons sR (.cons ((authCodec S).qenc t) .nil))) := by
  unfold prfCkRecvKindHandleCH prfCkRecvKindHandleC
  simp only [Comp.eval, Expr.eval, Expr.v0, Env.get]
  split_ifs
  · simp only [simulateQ_pure, map_pure, Prod.map, id]
    rfl
  · refine dispatchAuthQ_m5_elim_lift (primElim0 P) _ false F.K_on t ?_ ?_
      (fun step => AuthShadowWrapH.shadowArmC (sh := shA) (slotBaseArmPrimC (fun mst x => step mst x)))
      (fun step => slotBaseArmPrimC (fun mst x => step mst x))
      (ckRecvArm_sendH S F)
      (fun opk => (liftM5Comp1 tlAuthPrim (m5SlotSendClosedKC S F.K_on F.K_ro opk)
        (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) (.var .zero))).bind
        (slotSyncMetaC F.K_cap (.var .zero) (.snd (.fst .v2))))
      (ckRecvArm_recvH S F)
      (fun opk => (liftM5Comp1 tlAuthPrim (m5SlotRecvPrimClosedKC S F.K_on F.K_ro opk)
        (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) (.var .zero))).bind
        (slotSyncMetaC F.K_cap (.var .zero) (.snd (.fst .v2))))
      (fun step hPres xv => by
        unfold slotBaseArmPrimC
        exact m5BaseArm_comp1_shadow_elim_lift P slotIdealS
          (fun mst x => step mst x) (.fst (.fst .v1)) xv sR _ hPres rfl (fun _ => rfl))
      (fun opk xv => slotLegArm_elim tlAuthPrim tlAuthPrim_unsup (primElim0 P) P S F xv sR t
        (m5SlotSendClosedHC_elim P S F.K_on F.K_ro opk))
      (fun opk xv => slotLegArm_elim tlAuthPrim tlAuthPrim_unsup (primElim0 P) P S F xv sR t
        (m5SlotRecvPrimClosedHC_elim P S F.K_on F.K_ro opk))
      (fun sec => by
        unfold slotRoArmC
        exact shadowArmC_bind_ret_elim_lift (primElim0 P) P slotIdealS _ _ sec sR _
          fun _ hq => roM5ShadowArmC_idealS aiAuthPrim false F.K_cap _ _ _ hq)
      (fun inp => shadowArmC_elim_lift (primElim0 P) P slotIdealS _ inp sR _
        fun _ hp => slotRoRootArmC_idealS aiAuthPrim F.K_cap inp sR _ (mem_support_simulateQ _ _ hp))
      (shadowArmC_ret_snd_elim_lift (primElim0 P) P slotIdealS
        (a := .unit) AuthCoreK.aNoneAtomicE () sR _)
    · rfl
    · rfl

theorem prfCkRecv1KeyKindProgH_forgetSim (P : Primitives) (S : Setup) (b : QueryBudget)
    (x : (Ty.prod (PB 32) (PB 32)).denote) :
    ForgetSimUnderPhi (primElim0 P) (prfCkRecv1KeyKindProgH S b) (prfCkRecv1KeyKindProg S b)
      Prod.fst (m := 0) (fun _ _ => False) (fun _ => 0) x
      (fun _ s => s.2 = embedVal idealShadowTy (shOf P (slotIdealS s.1))) :=
  mkShadowForgetSimPhi tlAuthPrim tlAuthPrim_unsup (primElim0 P) P slotIdealS
    (prfCkRecvInitLegC S b) x
    (by
      unfold prfCkRecvInitLegC
      supp_walk)
    (fun sR t => prfCkRecvKindHandleCH_step P S (AuthKindFuels.ofBudget S b) sR t)

theorem prfCkRecv1KeyKindProgH_elim (P : Primitives) (S : Setup) (b : QueryBudget)
    (A : Unit → OracleComp (unifSpec + authSpec S) Bool) (a c : Bytes) :
    simulateQ (primElim0 P) ((prfCkRecv1KeyKindProgH S b).eval A (a, c)) =
      simulateQ (primElim0 P) ((prfCkRecv1KeyKindProg S b).eval A (a, c)) :=
  (prfCkRecv1KeyKindProgH_forgetSim P S b (a, c)).eval_eq (primElim0 P) A (fun _ j => j.elim0)

private theorem prfMkRecvKindHandleCH_step (P : Primitives) (S : Setup) (F : AuthKindFuels)
    (sR : m5SlotShadowStTy.denote) (t : AuthQuery S) :
    simulateQ (φMk P)
      ((prfMkRecvKindHandleCH S F).eval
        (.cons (sR, embedVal idealShadowTy (shOf P (slotIdealS sR)))
          (.cons ((authCodec S).qenc t) .nil))) =
    Prod.map id (fun s' => (s', embedVal idealShadowTy (shOf P (slotIdealS s')))) <$>
      simulateQ (φMk P)
        ((prfMkRecvKindHandleC S F).eval (.cons sR (.cons ((authCodec S).qenc t) .nil))) := by
  unfold prfMkRecvKindHandleCH prfMkRecvKindHandleC
  simp only [Comp.eval, Expr.eval, Expr.v0, Env.get]
  split_ifs
  · simp only [simulateQ_pure, map_pure, Prod.map, id]
    rfl
  · refine dispatchAuthQ_m5_elim_lift (φMk P) _ false F.K_on t ?_ ?_
      (fun step => AuthShadowWrapH.shadowArmC (sh := shA) (slotBaseArmChalC (fun mst x => step mst x)))
      (fun step => slotBaseArmChalC (fun mst x => step mst x))
      (mkRecvArm_sendH S F)
      (fun opk => (liftM5PrimChal1 tlPrfMk (m5SlotSendClosedKC S F.K_on F.K_ro opk)
        (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) (.var .zero))).bind
        (slotSyncMetaC F.K_cap (.var .zero) (.snd (.fst .v2))))
      (mkRecvArm_recvH S F)
      (fun opk => (liftM5Comp1 tlPrfMk (m5SlotRecvChalClosedKC S F.K_on F.K_ro opk)
        (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) (.var .zero))).bind
        (slotSyncMetaC F.K_cap (.var .zero) (.snd (.fst .v2))))
      (fun step hPres xv => by
        unfold slotBaseArmChalC
        refine m5BaseArm_primChal1_shadow_elim_lift P slotIdealS
          (fun mst x => step mst x) (.fst (.fst .v1)) xv sR _ hPres rfl ?_
          tlPrfMk tlPrfMk_unsup (φMk P)
        exact fun _ => rfl)
      ?_
      (fun opk xv => slotLegArm_elim tlPrfMk tlPrfMk_unsup (φMk P) P S F xv sR t
        (m5SlotRecvChalClosedHC_elim P S F.K_on F.K_ro opk))
      (fun sec => by
        unfold slotRoArmC
        exact shadowArmC_bind_ret_elim_lift (φMk P) P slotIdealS _ _ sec sR _
          fun _ hq => roM5ShadowArmC_idealS aiPrfMk false F.K_cap _ _ _ hq)
      (fun inp => shadowArmC_elim_lift (φMk P) P slotIdealS _ inp sR _
        fun _ hp => slotRoRootArmC_idealS aiPrfMk F.K_cap inp sR _ (mem_support_simulateQ _ _ hp))
      (shadowArmC_ret_snd_elim_lift (φMk P) P slotIdealS
        (a := .unit) AuthCoreK.aNoneAtomicE () sR _)
    · rfl
    · rfl
    · intro opk xv
      unfold mkRecvArm_sendH
      refine shadowBindC_elim_lift (φMk P) P slotIdealS _ _ _
        (fun (u : (embedTy m5SlotResLegTy).denote) => m5AtomicIdealS u.1.2)
        xv sR (.cons ((authCodec S).qenc t) .nil) ?_
        (fun u _ _ hq => slotSyncMetaC_idealS F.K_cap .v0 (.snd (.fst .v2))
          (.cons u (.cons xv (.cons sR (.cons ((authCodec S).qenc t) .nil))))
          (mem_support_simulateQ (φMk P) _ hq))
      erw [liftM5PrimChal1_eval tlPrfMk tlPrfMk_unsup, liftM5PrimChal1_eval tlPrfMk tlPrfMk_unsup,
        simulateQ_map, simulateQ_map, simulateQ_primElimL_embedPrim, simulateQ_primElimL_embedPrim]
      simp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get,
        slotIdealS, m5ShadowIdealS, m5AtomicIdealS]
      rw [projVal_pair, projVal_pair, projVal_pair, projVal_embedVal]
      rw [m5SlotSendClosedHC_elim P S F.K_on F.K_ro opk, embedPrim_map,
        Functor.map_map, Functor.map_map]
      refine congrArg (fun f => f <$> _) (funext fun r => Prod.ext rfl ?_)
      exact congrArg (fun l => embedVal idealShadowTy (shOf P l))
        (congrArg m5IdealS (projVal_embedVal_m5 r.1.2)).symm

theorem prfMkRecv1KeyKindProgH_forgetSim (P : Primitives) (S : Setup) (b : QueryBudget) :
    ForgetSimUnderPhi (primElimL prfMsgKeysSpec P) (prfMkRecv1KeyKindProgH S b)
      (prfMkRecv1KeyKindProg S b) Prod.fst (m := 0) (fun _ _ => False) (fun _ => 0) ()
      (fun _ s => s.2 = embedVal idealShadowTy (shOf P (slotIdealS s.1))) :=
  mkShadowForgetSimPhi tlPrfMk tlPrfMk_unsup (φMk P) P slotIdealS
    (prfMkRecvInitLegC S b) ()
    (by
      unfold prfMkRecvInitLegC
      supp_walk)
    (fun sR t => prfMkRecvKindHandleCH_step P S (AuthKindFuels.ofBudget S b) sR t)

theorem prfMkRecv1KeyKindProgH_elim (P : Primitives) (S : Setup) (b : QueryBudget)
    (A : Unit → OracleComp (unifSpec + authSpec S) Bool) :
    simulateQ (primElimL prfMsgKeysSpec P) ((prfMkRecv1KeyKindProgH S b).eval A ()) =
      simulateQ (primElimL prfMsgKeysSpec P) ((prfMkRecv1KeyKindProg S b).eval A ()) :=
  (prfMkRecv1KeyKindProgH_forgetSim P S b).eval_eq (primElimL prfMsgKeysSpec P) A
    (fun _ j => j.elim0)

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotHRefine
