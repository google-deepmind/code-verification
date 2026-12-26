/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.StepSimUnder -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseHRefine -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaH -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseSim
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableSpec
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfMkHmArmsElim
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendHRefine
meta import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseHRefine

/-!
# Program-Level `primElim0` Refinement & Shared `m5IdealS` Invariants (`AuthM5KCpaHRefine`)

1. Exports reusable `m5IdealS` preservation lemmas for all shared Audit M5 base building blocks
   (`m5InitPrin1KeyB`, `m5CorruptB`, `m5GenSpkB`, `m5GenOpkB`, `m5RegisterB`, `roM5ShadowArmC`,
   `roRootM5ShadowArmC`, `syncM5ShadowRespC`, `prepareAuthM5RecvKC`, `finishAuthM5RecvKC`) so
   both `AuthM5KCpaHRefine` and `AuthM5KIntHRefine` reuse them directly.
2. Proves the full two-stage `TwoStageForgetSimUnder (primElim0 P)` refinement between
   `aeadCpaM5_1KeyKindProg S b` and `aeadCpaM5_1KeyKindProgH S b`, exporting
   `aeadCpaM5_1KeyKindProgH_eval1_elim` and `aeadCpaM5_1KeyKindProgH_eval2_elim`.
3. Proves the pure-DSL stage-1 plaintext-length bound `aeadCpaM5_1KeyKindProg_choose_msgs_pred`
   needed by `AuthM5WBase.authM5_cpa_adv_eq`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaHRefine

open OracleSpec OracleComp
open _root_.SignalPqxdh (Setup QueryBudget AuthQuery Primitives authSpec authMaxWireLen)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface)
open _root_.SignalPqxdh.LegacyCosted (pqxdhOps B)
open _root_.ReductionDsl (Ty Var Expr Comp Env Iface Mid TwoStageCostedReduction
  pqAtomicSig pqAtomicOps PB)
open _root_.Computational.Proofs.ReductionDsl.StepSim (mem_support_simulateQ)
open _root_.Computational.Proofs.ReductionDsl.StepSimTwoStage (MidSimInv forgetMid forgetPreOut)
open _root_.Computational.Proofs.ReductionDsl.StepSimUnder (TwoStageForgetSimUnder)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  AtomicIface embedVal projVal projVal_embedVal tlAuthPrim aiAuthPrim)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  PT Ext v bindV idealAuthSessionTy idealShadowTy sendQTy recvQTy recvFinishTagTy)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfShadowRefine (
  ShElimInv ext_refl_wk get_cons_zero get_cons_succ)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfRecvShadowRefine (
  ext_step_wk)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfSendShadowRefine (shOf)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim (
  primElim0)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels roBothAvlTy authSendQAtomicTy authRecvQAtomicTy authRespAtomicTy aNoneAtomicE)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase (
  dispatchAuthQ_eval_qenc)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (
  shadowArmC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (
  authM5StateTy RSM5 authM5AtomicTy authM5ShadowStTy
  roM5ShadowArmC roRootM5ShadowArmC syncM5ShadowRespC
  m5InitPrin1KeyB m5CorruptB m5GenSpkB m5GenOpkB m5RegisterB
  preparedM5SendTy pmsM01 pmsMsgPlain prepareAuthM5SendKC
  m5RecvSchedResTy prepareAuthM5RecvKC finishAuthM5RecvKC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseSim (
  liftM5Comp1_eval)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseHRefine (
  m5IdealS m5AtomicIdealS m5ShadowIdealS
  tlAuthPrim_unsup projVal_pair projVal_embedVal_m5
  eval_letV
  supp_ret supp_letV supp_bindV supp_bind_any supp_ite_any supp_bind_caseOptV
  supp_bind_ret_eval_mem finishAuthM5SendNoPE_ce
  simMap_ret simMap_letV simMap_bindV simMap_ite simMap_caseOptV
  prepareAuthM5SendHC_elim finishAuthM5SendNoPHC_elim m5IdealS_m5PersistPreparedSendE
  prepareAuthM5RecvHC_elim
  shadowInitC_elim_lift shadowFstC_elim_lift shadowArmC_bind_ret_elim_lift
  m5BaseArm_comp1_shadow_elim_lift
  shadowBindC_liftM5Comp1_elim shadowBindC_liftM5Comp1_presSh_elim)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendHRefine (
  dispatchAuthQ_m5_elim_lift bind_congr_eq
  prepareAuthM5SendKC_ce prepareAuthM5RecvKC_ce finishAuthM5RecvKC_ce
  evalIdealRootCacheKC_ce finishRecvG3_7TailKC_ce)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpa (
  m5CpaMetaTy m5CpaShadowStTy m5CpaPayloadTy m5CpaPayloadAtomTy m5CpaChOutAtomTy
  m5CpaResLegTy m5CpaPreLegTy
  m5CpaEraseEventsE m5GetDBytesE
  m5CpaRecvKC m5CpaRecvClosedKC
  m5CpaFinishNormalSendKC m5CpaFinishPreSendKC m5CpaSendPreKC m5CpaSendPostKC
  m5CpaSendPreClosedKC m5CpaSendPostClosedKC m5CpaInitLegC m5CpaChDoneLegC m5CpaResumeLegC
  cpaM5WrapInl cpaM5BaseArmC cpaM5RoArmC cpaM5RoRootArmC cpaM5RecvArmC
  cpaM5SendPreArmC cpaM5SendPostArmC
  cpaM5KindInitC cpaM5KindHandlePreC cpaM5KindChDoneC cpaM5KindResumeC
  cpaM5KindHandlePostC cpaM5KindFinishC aeadCpaM5_1KeyKindProg)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaH (
  m5CpaShadowStHTy m5CpaResLegHTy m5CpaPreLegHTy
  m5CpaRecvHC m5CpaRecvClosedHC
  m5CpaFinishNormalSendHC m5CpaFinishPreSendHC m5CpaSendPreHC m5CpaSendPostHC
  m5CpaSendPreClosedHC m5CpaSendPostClosedHC m5CpaResumeLegHC
  cpaM5WrapInlH cpaM5RecvArmHC cpaM5SendPostArmHC cpaM5SendPreArmHC
  cpaM5KindHandlePreHC cpaM5KindChDoneHC cpaM5KindResumeHC
  cpaM5KindHandlePostHC cpaM5KindFinishHC aeadCpaM5_1KeyKindProgH)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfMkHmArmsElim (
  hkdfRoC_ce rootRoC_ce)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (
  avlTy avlSearchResTy avlInsertAtPathC avlSearchB192C avlSearchPair32C
  avlRootE avlShapeE avlKvE orBoolE)

local macro "unfold_vhelpers" : tactic => `(tactic| (
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseSumV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC))

/-! ## Section 1: Reusable `m5IdealS` Preservation Lemmas for Shared M5 Building Blocks -/

/-- Projection of `idealSessions` from `recvFinishTagTy.denote`. -/
@[expose, reducible] def recvTagIdealS : recvFinishTagTy.denote → List idealAuthSessionTy.denote
  | .inl t => t.2.2.2.2.2.2.2.2.2
  | .inr t => t.2.2.2.2.2.2.2.2

theorem m5InitPrin1KeyB_idealS (checkAuth : Bool) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (u : Var Γ₂ .nat) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ) :
    ∀ r ∈ support ((m5InitPrin1KeyB checkAuth K mst u (Δ := Δ)).eval ρ),
      m5IdealS r.2 = m5IdealS ((v mst).eval ρ) :=
  fun _ hr => AuthM5KSendHRefine.m5InitPrin1KeyB_idealS checkAuth K mst u ρ hr

theorem m5CorruptB_idealS (checkAuth : Bool) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (u : Var Γ₂ .nat) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ) :
    ∀ r ∈ support ((m5CorruptB checkAuth K mst u (Δ := Δ)).eval ρ),
      m5IdealS r.2 = m5IdealS ((v mst).eval ρ) :=
  fun _ hr => AuthM5KSendHRefine.m5CorruptB_idealS checkAuth K mst u ρ hr

theorem m5GenSpkB_idealS (checkAuth : Bool) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ (.prod .nat .nat)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ) :
    ∀ r ∈ support ((m5GenSpkB checkAuth K mst x (Δ := Δ)).eval ρ),
      m5IdealS r.2 = m5IdealS ((v mst).eval ρ) :=
  fun _ hr => AuthM5KSendHRefine.m5GenSpkB_idealS checkAuth K mst x ρ hr

theorem m5GenOpkB_idealS (checkAuth : Bool) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ (.prod .nat (.prod .nat .nat)))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ) :
    ∀ r ∈ support ((m5GenOpkB checkAuth K mst x (Δ := Δ)).eval ρ),
      m5IdealS r.2 = m5IdealS ((v mst).eval ρ) :=
  fun _ hr => AuthM5KSendHRefine.m5GenOpkB_idealS checkAuth K mst x ρ hr

theorem m5RegisterB_idealS (checkAuth : Bool) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (sk : Var Γ₂ (B 32)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ) :
    ∀ r ∈ support ((m5RegisterB checkAuth mst sk (Δ := Δ)).eval ρ),
      m5IdealS r.2 = m5IdealS ((v mst).eval ρ) :=
  fun _ hr => AuthM5KSendHRefine.m5RegisterB_idealS checkAuth mst sk ρ hr

theorem roM5ShadowArmC_idealS {ι : Type} {T : OracleSpec.{0, 0} ι} (A : AtomicIface T)
    (checkAuth : Bool) (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy) (secE : Expr pqAtomicOps Γ (PB 192)) (ρ : Env Γ) :
    ∀ p ∈ support ((roM5ShadowArmC A checkAuth cap msE secE).eval ρ),
      m5ShadowIdealS p.2 = m5ShadowIdealS (msE.eval ρ) :=
  fun _ hp => AuthM5KSendHRefine.roM5ShadowArmC_idealS A checkAuth cap msE secE ρ hp

theorem roRootM5ShadowArmC_idealS {ι : Type} {T : OracleSpec.{0, 0} ι} (A : AtomicIface T)
    (checkAuth : Bool) (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy)
    (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) (ρ : Env Γ) :
    ∀ p ∈ support ((roRootM5ShadowArmC A checkAuth cap msE inpE).eval ρ),
      m5ShadowIdealS p.2 = m5ShadowIdealS (msE.eval ρ) :=
  fun _ hp => AuthM5KSendHRefine.roRootM5ShadowArmC_idealS A checkAuth cap msE inpE ρ hp

attribute [local irreducible] AuthM5KBase.syncM5ShadowRespC AuthM5KBase.roM5ShadowArmC
  AuthM5KBase.roRootM5ShadowArmC

set_option linter.constructorNameAsVariable false in
theorem syncM5ShadowRespC_idealS {ι : Type} {T : OracleSpec.{0, 0} ι} {I : Iface pqAtomicSig T}
    (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (rsmE : Expr pqAtomicOps Γ (.prod authRespAtomicTy authM5AtomicTy))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) (ρ : Env Γ) :
    ∀ p ∈ support ((syncM5ShadowRespC (I := I) cap rsmE roBothE).eval ρ),
      m5ShadowIdealS p.2 = m5AtomicIdealS (rsmE.eval ρ).2 := by
  rintro ⟨_, _⟩ hp
  exact AuthM5KSendHRefine.syncM5ShadowRespC_idealS (I := I) cap rsmE roBothE ρ hp

attribute [local irreducible] avlInsertAtPathC in
private theorem syncRoHead_eval_eq {ι : Type} {T : OracleSpec.{0, 0} ι}
    {I : Iface pqAtomicSig T} (cap : ℕ) {Γ₁ Γ₂ : List (Ty pqAtomicSig)}
    {kTy vTy eTy : Ty pqAtomicSig}
    (l1 : Expr pqAtomicOps Γ₁ (.list eTy)) (t1 : Expr pqAtomicOps Γ₁ (avlTy kTy vTy))
    (l2 : Expr pqAtomicOps Γ₂ (.list eTy)) (t2 : Expr pqAtomicOps Γ₂ (avlTy kTy vTy))
    (kv1 : Expr pqAtomicOps (eTy :: .prod (.list eTy) (avlTy kTy vTy) :: Γ₁)
      (.prod (avlTy kTy vTy) (.prod kTy vTy)))
    (kv2 : Expr pqAtomicOps (eTy :: .prod (.list eTy) (avlTy kTy vTy) :: Γ₂)
      (.prod (avlTy kTy vTy) (.prod kTy vTy)))
    (s1 : Comp pqAtomicOps I
      (.prod (avlTy kTy vTy) (.prod kTy vTy) :: eTy :: .prod (.list eTy) (avlTy kTy vTy) :: Γ₁)
      (avlSearchResTy vTy))
    (s2 : Comp pqAtomicOps I
      (.prod (avlTy kTy vTy) (.prod kTy vTy) :: eTy :: .prod (.list eTy) (avlTy kTy vTy) :: Γ₂)
      (avlSearchResTy vTy))
    (ρ₁ : Env Γ₁) (ρ₂ : Env Γ₂) (hl : l1.eval ρ₁ = l2.eval ρ₂) (ht : t1.eval ρ₁ = t2.eval ρ₂)
    (hkv : ∀ h, kv1.eval (.cons h (.cons (l2.eval ρ₂, t2.eval ρ₂) ρ₁)) =
      kv2.eval (.cons h (.cons (l2.eval ρ₂, t2.eval ρ₂) ρ₂)))
    (hs : ∀ h,
      let v := kv2.eval (.cons h (.cons (l2.eval ρ₂, t2.eval ρ₂) ρ₂))
      s1.eval (.cons v (.cons h (.cons (l2.eval ρ₂, t2.eval ρ₂) ρ₁))) =
        s2.eval (.cons v (.cons h (.cons (l2.eval ρ₂, t2.eval ρ₂) ρ₂)))) :
    (Comp.bind (.ret (.pair l1 t1))
      (.caseOpt (AuthCoreK.listHeadOptE (.fst .v0)) (.ret (.snd .v0))
        (.bind (.ret kv1) (.bind s1 (.caseOpt (.fst .v0)
          (avlInsertAtPathC cap (.fst .v1) (.snd .v0) (.fst (.snd .v1)) (.snd (.snd .v1)))
          (.ret (.fst .v2))))))).eval ρ₁ =
    (Comp.bind (.ret (.pair l2 t2))
      (.caseOpt (AuthCoreK.listHeadOptE (.fst .v0)) (.ret (.snd .v0))
        (.bind (.ret kv2) (.bind s2 (.caseOpt (.fst .v0)
          (avlInsertAtPathC cap (.fst .v1) (.snd .v0) (.fst (.snd .v1)) (.snd (.snd .v1)))
          (.ret (.fst .v2))))))).eval ρ₂ := by
  rw [Comp.eval, Comp.eval, Comp.eval, Comp.eval, pure_bind, pure_bind]
  dsimp only [Expr.eval]
  rw [hl, ht]
  dsimp only [Comp.eval, AuthCoreK.listHeadOptE, Expr.eval, Expr.v0, Env.get]
  cases hl2 : l2.eval ρ₂ with
  | nil => rfl
  | cons hd _ =>
    rw [hl2] at hkv hs
    simp only [List.take, List.find?, pure_bind, Env.get, hkv hd]
    refine congrArg₂ Bind.bind (hs hd) (funext fun sr => ?_)
    cases sr.1 with
    | some _ => rfl
    | none =>
      rw [SplitRo.AvlRoTableSpec.avlInsertAtPathC_eval_congr]
      symm
      rw [SplitRo.AvlRoTableSpec.avlInsertAtPathC_eval_congr]
      congr 1

theorem syncM5ShadowRespC_eval_eq {ι : Type} {T : OracleSpec.{0, 0} ι} {I : Iface pqAtomicSig T}
    (cap : ℕ) {Γ₁ Γ₂ : List (Ty pqAtomicSig)}
    (rsm1 : Expr pqAtomicOps Γ₁ (.prod authRespAtomicTy authM5AtomicTy))
    (rb1 : Expr pqAtomicOps Γ₁ roBothAvlTy)
    (rsm2 : Expr pqAtomicOps Γ₂ (.prod authRespAtomicTy authM5AtomicTy))
    (rb2 : Expr pqAtomicOps Γ₂ roBothAvlTy)
    (ρ₁ : Env Γ₁) (ρ₂ : Env Γ₂)
    (hrsm : rsm1.eval ρ₁ = rsm2.eval ρ₂)
    (hrb : rb1.eval ρ₁ = rb2.eval ρ₂) :
    (syncM5ShadowRespC (I := I) cap rsm1 rb1).eval ρ₁ =
      (syncM5ShadowRespC (I := I) cap rsm2 rb2).eval ρ₂ := by
  unfold syncM5ShadowRespC AuthCoreK.syncRoBothC
  rw [Comp.eval, Comp.eval, Comp.eval, Comp.eval, pure_bind, pure_bind]
  dsimp only [Expr.eval]
  rw [hrsm, hrb]
  simp only [Comp.eval, Expr.eval, pure_bind]
  rw [show (AuthM5KBase.m5RoCacheE (.snd (.fst Expr.v0))).eval (.cons (rsm2.eval ρ₂, rb2.eval ρ₂) ρ₁) =
        (AuthM5KBase.m5RoCacheE (.snd (.fst Expr.v0))).eval (.cons (rsm2.eval ρ₂, rb2.eval ρ₂) ρ₂) by
      rw [AuthM5KBaseSim.m5RoCacheE_eval, AuthM5KBaseSim.m5RoCacheE_eval]
      rfl,
    show (AuthM5KBase.m5RootRoCacheE (.snd (.fst Expr.v0))).eval (.cons (rsm2.eval ρ₂, rb2.eval ρ₂) ρ₁) =
        (AuthM5KBase.m5RootRoCacheE (.snd (.fst Expr.v0))).eval (.cons (rsm2.eval ρ₂, rb2.eval ρ₂) ρ₂) by
      rw [AuthM5KBaseSim.m5RootRoCacheE_eval, AuthM5KBaseSim.m5RootRoCacheE_eval]
      rfl]
  refine congrArg₂ Bind.bind ?_ (funext fun _ => rfl)
  refine congrArg₂ Bind.bind ?_ (funext fun _ => ?_)
  · exact syncRoHead_eval_eq cap _ _ _ _ _ _ _ _ _ _ rfl rfl (fun _ => rfl) fun _ => by
      simp only [avlSearchB192C, Comp.eval, Expr.eval, pure_bind, Env.get,
        Expr.v0, Expr.v1, Expr.v2, avlRootE, avlShapeE, avlKvE]
  · refine congrArg₂ Bind.bind ?_ (funext fun _ => rfl)
    exact syncRoHead_eval_eq cap _ _ _ _ _ _ _ _ _ _ rfl rfl (fun _ => rfl) fun _ => by
      simp only [avlSearchPair32C, Comp.eval, Expr.eval, pure_bind, Env.get,
        Expr.v0, Expr.v1, Expr.v2, avlRootE, avlShapeE, avlKvE, orBoolE]

theorem syncM5ShadowRespC_bind_ret_idealS {ι : Type} {T : OracleSpec.{0, 0} ι}
    {I : Iface pqAtomicSig T} (cap : ℕ) {Γ : List (Ty pqAtomicSig)} {b : Ty pqAtomicSig}
    (rsmE : Expr pqAtomicOps Γ (.prod authRespAtomicTy authM5AtomicTy))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy)
    (e : Expr pqAtomicOps (.prod authRespAtomicTy authM5ShadowStTy :: Γ) b) (ρ : Env Γ)
    {P : b.denote → Prop}
    (h : ∀ w : (Ty.prod authRespAtomicTy authM5ShadowStTy).denote,
      m5ShadowIdealS w.2 = m5AtomicIdealS (rsmE.eval ρ).2 → P (e.eval (.cons w ρ))) :
    ∀ p ∈ support ((Comp.bind (syncM5ShadowRespC (I := I) cap rsmE roBothE) (.ret e)).eval ρ), P p :=
  supp_bind_ret_eval_mem (syncM5ShadowRespC (I := I) cap rsmE roBothE) e ρ
    (fun w hw => h w (syncM5ShadowRespC_idealS (I := I) cap rsmE roBothE ρ w hw))

theorem roM5ShadowArmC_bind_ret_idealS {ι : Type} {T : OracleSpec.{0, 0} ι} (A : AtomicIface T)
    (checkAuth : Bool) (cap : ℕ) {Γ : List (Ty pqAtomicSig)} {b : Ty pqAtomicSig}
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy) (secE : Expr pqAtomicOps Γ (PB 192))
    (e : Expr pqAtomicOps (.prod authRespAtomicTy authM5ShadowStTy :: Γ) b) (ρ : Env Γ)
    {P : b.denote → Prop}
    (h : ∀ w : (Ty.prod authRespAtomicTy authM5ShadowStTy).denote,
      m5ShadowIdealS w.2 = m5ShadowIdealS (msE.eval ρ) → P (e.eval (.cons w ρ))) :
    ∀ p ∈ support ((Comp.bind (roM5ShadowArmC A checkAuth cap msE secE) (.ret e)).eval ρ), P p :=
  supp_bind_ret_eval_mem (roM5ShadowArmC A checkAuth cap msE secE) e ρ
    (fun w hw => h w (roM5ShadowArmC_idealS A checkAuth cap msE secE ρ w hw))

theorem roRootM5ShadowArmC_bind_ret_idealS {ι : Type} {T : OracleSpec.{0, 0} ι} (A : AtomicIface T)
    (checkAuth : Bool) (cap : ℕ) {Γ : List (Ty pqAtomicSig)} {b : Ty pqAtomicSig}
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy)
    (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32)))
    (e : Expr pqAtomicOps (.prod authRespAtomicTy authM5ShadowStTy :: Γ) b) (ρ : Env Γ)
    {P : b.denote → Prop}
    (h : ∀ w : (Ty.prod authRespAtomicTy authM5ShadowStTy).denote,
      m5ShadowIdealS w.2 = m5ShadowIdealS (msE.eval ρ) → P (e.eval (.cons w ρ))) :
    ∀ p ∈ support ((Comp.bind (roRootM5ShadowArmC A checkAuth cap msE inpE) (.ret e)).eval ρ), P p :=
  supp_bind_ret_eval_mem (roRootM5ShadowArmC A checkAuth cap msE inpE) e ρ
    (fun w hw => h w (roRootM5ShadowArmC_idealS A checkAuth cap msE inpE ρ w hw))

theorem prepareAuthM5RecvKC_idealS (checkAuth : Bool) (S : Setup) (K_on : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT} (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ) :
    ∀ p? ∈ support ((prepareAuthM5RecvKC checkAuth S K_on opk mst x (Δ := Δ)).eval ρ),
      match p? with
      | none => True
      | some p =>
        p.2.2.2.2.2.2.2.2.2.2.1.2.2.2 = m5IdealS ((v mst).eval ρ) ∧
        recvTagIdealS p.2.2.2.2.2.2.2.2.2.2.2 = m5IdealS ((v mst).eval ρ) :=
  AuthM5KSendHRefine.prepareAuthM5RecvKC_idealS_pair checkAuth S K_on opk mst x ρ

theorem finishAuthM5RecvKC_idealS (checkAuth : Bool) (S : Setup) (K_on : ℕ)
    {Γ₁ Δ : List PT} (tag : Var Γ₁ recvFinishTagTy)
    (schedRes : Expr pqxdhOps Δ m5RecvSchedResTy) [Ext Γ₁ Δ] (ρ : Env Δ) :
    ∀ r ∈ support ((finishAuthM5RecvKC checkAuth S K_on tag schedRes (Δ := Δ)).eval ρ),
      m5IdealS r.2 = recvTagIdealS ((v tag).eval ρ) :=
  fun _ hr => AuthM5KSendHRefine.finishAuthM5RecvKC_idealS checkAuth S K_on tag schedRes ρ hr

/-! ## Section 2: CPA Subroutine `primElim0` Refinements -/

private theorem m5IdealS_m5CpaEraseEventsE {Γ : List PT}
    (m : Expr pqxdhOps Γ authM5StateTy) (ρ : Env Γ) :
    m5IdealS ((m5CpaEraseEventsE m).eval ρ) = m5IdealS (m.eval ρ) := rfl

private theorem m5CpaEraseEventsE_ce {Γ₁ Γ₂ : List PT} {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    {m₁ : Expr pqxdhOps Γ₁ authM5StateTy} {m₂ : Expr pqxdhOps Γ₂ authM5StateTy}
    (h : m₁.eval ρ₁ = m₂.eval ρ₂) :
    (m5CpaEraseEventsE m₁).eval ρ₁ = (m5CpaEraseEventsE m₂).eval ρ₂ := by
  unfold m5CpaEraseEventsE
  ceAutoG []

attribute [local irreducible] AuthM5KBase.finishAuthM5SendNoPE AuthM5KBaseH.finishAuthM5SendNoPHC
  AuthM5KCpa.m5CpaEraseEventsE

section CpaSub
variable {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] (ρ : Env Δ)

private theorem m5CpaRecvKC_idealS (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy) :
    ∀ r ∈ support ((m5CpaRecvKC S K_on K_ro opk mst x (Δ := Δ)).eval ρ),
      m5IdealS r.2 = m5IdealS ((v mst).eval ρ) := by
  unfold m5CpaRecvKC
  refine supp_bind_caseOptV (fun _ => supp_ret rfl) fun prep hprep => ?_
  have hPrep := prepareAuthM5RecvKC_idealS false S K_on opk mst x ρ (some prep) hprep
  refine supp_letV (supp_bind_any fun _ => supp_letV (supp_bindV fun res hres => supp_ret ?_))
  have hFin := finishAuthM5RecvKC_idealS false S K_on _ _ _ res hres
  simp only [m5IdealS_m5CpaEraseEventsE, Expr.eval, v, ext_step_wk, ext_refl_wk,
    get_cons_succ, get_cons_zero] at hFin ⊢
  exact hFin.trans hPrep.2

private theorem m5CpaRecvHC_elim (P : Primitives) (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy) (sh : Var Γ₃ idealShadowTy)
    (hSh : ShElimInv P ((v sh).eval ρ) (m5IdealS ((v mst).eval ρ))) :
    simulateQ (primElim0 P) ((m5CpaRecvHC S K_on K_ro opk mst x sh (Δ := Δ)).eval ρ) =
      simulateQ (primElim0 P) ((m5CpaRecvKC S K_on K_ro opk mst x (Δ := Δ)).eval ρ) := by
  unfold m5CpaRecvHC m5CpaRecvKC
  unfold_vhelpers
  simp only [Comp.eval, simulateQ_bind]
  rw [prepareAuthM5RecvHC_elim P false S K_on opk mst x sh ρ hSh]

private theorem m5CpaErase_pair_congr (P : Primitives) {Γa Γb : List PT} {ρ₁ : Env Γa} {ρ₂ : Env Γb}
    {e₁ : Expr pqxdhOps Γa authM5StateTy} {e₂ : Expr pqxdhOps Γb authM5StateTy}
    {r₁ r₂ : RSM5.denote} (hr : r₁ = r₂) (he₁ : e₁.eval ρ₁ = r₁.2) (he₂ : e₂.eval ρ₂ = r₂.2)
    (mt : m5CpaMetaTy.denote) :
    (((r₁.1, (m5CpaEraseEventsE e₁).eval ρ₁), mt), shOf P (m5IdealS r₁.2)) =
    (((r₂.1, (m5CpaEraseEventsE e₂).eval ρ₂), mt),
      shOf P (m5IdealS ((m5CpaEraseEventsE e₂).eval ρ₂))) := by
  subst hr
  rw [m5IdealS_m5CpaEraseEventsE, he₂]
  exact Prod.ext (Prod.ext (Prod.ext rfl (m5CpaEraseEventsE_ce (he₁.trans he₂.symm))) rfl) rfl

private theorem m5CpaFinishNormalSendHC_elim (P : Primitives)
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy)
    (metaV : Var Γ₃ m5CpaMetaTy) (sh : Var Γ₄ idealShadowTy)
    (hSh : ShElimInv P ((v sh).eval ρ) (m5IdealS ((v mst).eval ρ))) :
    simulateQ (primElim0 P) ((m5CpaFinishNormalSendHC p mst metaV sh (Δ := Δ)).eval ρ) =
      (fun r => (r, shOf P (m5IdealS r.1.2))) <$>
        simulateQ (primElim0 P) ((m5CpaFinishNormalSendKC p mst metaV (Δ := Δ)).eval ρ) := by
  unfold m5CpaFinishNormalSendHC m5CpaFinishNormalSendKC
  refine simMap_bindV (primElim0 P) _ rfl fun _ =>
    simMap_bindV (primElim0 P) _ rfl fun _ =>
    simMap_caseOptV (primElim0 P) _ rfl ?_ fun _ =>
    simMap_bindV (primElim0 P) _ rfl fun _ =>
    simMap_letV (primElim0 P) _ rfl fun _ =>
    simMap_bindV (primElim0 P) _ rfl fun _ => ?_
  · refine simMap_ret (primElim0 P) _ (Prod.ext rfl ?_)
    simpa only [ShElimInv, shOf, m5IdealS_m5PersistPreparedSendE,
      v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hSh
  · rw [bindV, Comp.eval, eval_letV, simulateQ_bind,
      finishAuthM5SendNoPHC_elim P _ _ _ _ _ _ _ _ _ _ _ _
        (by simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hSh)]
    simp only [pure_bind, Comp.eval, simulateQ_pure, map_pure]
    exact congrArg pure (m5CpaErase_pair_congr P rfl rfl rfl _)

private theorem m5CpaFinishPreSendHC_elim (P : Primitives)
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy)
    (metaV : Var Γ₃ m5CpaMetaTy) (sh : Var Γ₄ idealShadowTy)
    (hSh : ShElimInv P ((v sh).eval ρ) (m5IdealS ((v mst).eval ρ))) :
    simulateQ (primElim0 P) ((m5CpaFinishPreSendHC p mst metaV sh (Δ := Δ)).eval ρ) =
      Sum.map (fun r => (r, shOf P (m5IdealS r.1.2))) id <$>
        simulateQ (primElim0 P) ((m5CpaFinishPreSendKC p mst metaV (Δ := Δ)).eval ρ) := by
  unfold m5CpaFinishPreSendHC m5CpaFinishPreSendKC
  let f : m5CpaPreLegTy.denote → m5CpaPreLegHTy.denote :=
    Sum.map (fun r => (r, shOf P (m5IdealS r.1.2))) id
  refine simMap_bindV (primElim0 P) f rfl fun _ =>
    simMap_bindV (primElim0 P) f rfl fun _ =>
    simMap_caseOptV (primElim0 P) f rfl ?_ fun _ =>
    simMap_letV (primElim0 P) f rfl fun _ => ?_
  · refine simMap_ret (primElim0 P) f (congrArg Sum.inl (Prod.ext rfl ?_))
    simpa only [ShElimInv, shOf, m5IdealS_m5PersistPreparedSendE,
      v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hSh
  · refine simMap_ite (primElim0 P) f rfl (simMap_ret (primElim0 P) f rfl)
      (simMap_bindV (primElim0 P) f rfl fun _ =>
       simMap_bindV (primElim0 P) f rfl fun _ => ?_)
    rw [bindV, Comp.eval, eval_letV, simulateQ_bind,
      finishAuthM5SendNoPHC_elim P _ _ _ _ _ _ _ _ _ _ _ _
        (by simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hSh)]
    simp only [pure_bind, Comp.eval, simulateQ_pure, map_pure]
    exact congrArg (fun x => pure (Sum.inl x)) (m5CpaErase_pair_congr P rfl rfl rfl _)

private theorem m5CpaSendPreHC_elim (P : Primitives) (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    (mst : Var Γ₁ authM5StateTy) (metaV : Var Γ₂ m5CpaMetaTy)
    (x : Var Γ₃ sendQTy) (sh : Var Γ₄ idealShadowTy)
    (hSh : ShElimInv P ((v sh).eval ρ) (m5IdealS ((v mst).eval ρ))) :
    simulateQ (primElim0 P) ((m5CpaSendPreHC S K_on K_ro opk mst metaV x sh (Δ := Δ)).eval ρ) =
      Sum.map (fun r => (r, shOf P (m5IdealS r.1.2))) id <$>
        simulateQ (primElim0 P) ((m5CpaSendPreKC S K_on K_ro opk mst metaV x (Δ := Δ)).eval ρ) := by
  unfold m5CpaSendPreHC m5CpaSendPreKC
  let f : m5CpaPreLegTy.denote → m5CpaPreLegHTy.denote :=
    Sum.map (fun r => (r, shOf P (m5IdealS r.1.2))) id
  refine simMap_letV (primElim0 P) f rfl fun _ =>
    simMap_ite (primElim0 P) f rfl ?_
      (simMap_bindV (primElim0 P) f (prepareAuthM5SendHC_elim P false S K_on K_ro _ _ mst x _) fun _ =>
       simMap_caseOptV (primElim0 P) f rfl ?_ fun _ =>
         m5CpaFinishPreSendHC_elim _ P _ mst metaV sh
           (by simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hSh))
  all_goals
    refine simMap_ret (primElim0 P) f (congrArg Sum.inl (Prod.ext rfl ?_))
    simpa only [ShElimInv, shOf, v, Expr.eval, ext_step_wk, ext_refl_wk,
      get_cons_succ, get_cons_zero] using hSh

private theorem m5CpaSendPostHC_elim (P : Primitives) (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    (mst : Var Γ₁ authM5StateTy) (metaV : Var Γ₂ m5CpaMetaTy)
    (x : Var Γ₃ sendQTy) (sh : Var Γ₄ idealShadowTy)
    (hSh : ShElimInv P ((v sh).eval ρ) (m5IdealS ((v mst).eval ρ))) :
    simulateQ (primElim0 P) ((m5CpaSendPostHC S K_on K_ro opk mst metaV x sh (Δ := Δ)).eval ρ) =
      (fun r => (r, shOf P (m5IdealS r.1.2))) <$>
        simulateQ (primElim0 P) ((m5CpaSendPostKC S K_on K_ro opk mst metaV x (Δ := Δ)).eval ρ) := by
  unfold m5CpaSendPostHC m5CpaSendPostKC
  refine simMap_letV (primElim0 P) _ rfl fun _ =>
    simMap_ite (primElim0 P) _ rfl ?_
      (simMap_bindV (primElim0 P) _ (prepareAuthM5SendHC_elim P false S K_on K_ro _ _ mst x _) fun _ =>
       simMap_caseOptV (primElim0 P) _ rfl ?_ fun _ =>
         m5CpaFinishNormalSendHC_elim _ P _ mst metaV sh
           (by simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hSh))
  all_goals
    refine simMap_ret (primElim0 P) _ (Prod.ext rfl ?_)
    simpa only [ShElimInv, shOf, v, Expr.eval, ext_step_wk, ext_refl_wk,
      get_cons_succ, get_cons_zero] using hSh

end CpaSub

private theorem m5CpaResumeLegHC_elim (P : Primitives)
    (mst : authM5StateTy.denote) (mt : m5CpaMetaTy.denote)
    (pd : m5CpaPayloadTy.denote) (ct? : (Ty.opt (B authMaxWireLen)).denote)
    (sh : idealShadowTy.denote) (hSh : ShElimInv P sh (m5IdealS mst)) :
    simulateQ (primElim0 P)
        (m5CpaResumeLegHC.eval (.cons (((mst, mt), (pd, ct?)), sh) .nil)) =
      (fun r => (r, shOf P (m5IdealS r.1.2))) <$>
        simulateQ (primElim0 P)
          (m5CpaResumeLegC.eval (.cons ((mst, mt), (pd, ct?)) .nil)) := by
  unfold m5CpaResumeLegHC m5CpaResumeLegC
  simp only [eval_letV, v, ext_step_wk, ext_refl_wk, Expr.eval, get_cons_zero, get_cons_succ,
    bindV, Comp.eval, simulateQ_bind]
  rw [finishAuthM5SendNoPHC_elim P _ _ _ _ _ _ _ _ _ _ _ _
    (by simpa only [Expr.eval, get_cons_zero, get_cons_succ] using hSh)]
  simp only [pure_bind, simulateQ_pure, map_pure]
  refine congrArg pure (m5CpaErase_pair_congr P ?_ rfl rfl (mt.1, mt.2.1 + 1, mt.2.2))
  refine finishAuthM5SendNoPE_ce rfl rfl rfl rfl rfl rfl rfl ?_ rfl rfl
  unfold m5GetDBytesE
  ceAutoG []

/-! ## Section 3: Atomic Arm Lifts & Two-Stage `TwoStageForgetSimUnder` -/

attribute [local irreducible] AuthM5KCpa.m5CpaRecvKC
  AuthM5KCpa.m5CpaResumeLegC AuthM5KCpaH.m5CpaResumeLegHC
  AuthM5KCpa.m5CpaRecvClosedKC AuthM5KCpaH.m5CpaRecvClosedHC
  AuthM5KCpa.m5CpaSendPostClosedKC AuthM5KCpaH.m5CpaSendPostClosedHC
  AuthM5KCpa.m5CpaSendPreClosedKC AuthM5KCpaH.m5CpaSendPreClosedHC

/-- Ideal-session list stored in `m5CpaShadowStTy.denote`. -/
@[expose, reducible] def m5CpaIdealS (sR : m5CpaShadowStTy.denote) :
    List idealAuthSessionTy.denote :=
  m5ShadowIdealS sR.1

/-- Shadow-state lift `m5CpaShadowStTy → m5CpaShadowStHTy`. -/
@[expose, reducible] def liftM5Cpa (P : Primitives) (sR : m5CpaShadowStTy.denote) :
    m5CpaShadowStHTy.denote :=
  (sR, embedVal idealShadowTy (shOf P (m5CpaIdealS sR)))

section CpaArms
variable (S : Setup) (F : AuthKindFuels) (P : Primitives) (sR : m5CpaShadowStTy.denote)

private theorem cpaM5WrapInl_elim_lift {a : Ty pqAtomicSig}
    (m : Comp pqAtomicOps pqAuthPrimIface [a, m5CpaShadowStTy, (authCodec S).Q]
      (.prod authRespAtomicTy m5CpaShadowStTy))
    (mH : Comp pqAtomicOps pqAuthPrimIface [a, m5CpaShadowStHTy, (authCodec S).Q]
      (.prod authRespAtomicTy m5CpaShadowStHTy))
    (xv : a.denote) (qv : ((authCodec S).Q).denote)
    (hm : simulateQ (primElim0 P) (mH.eval (.cons xv (.cons (liftM5Cpa P sR) (.cons qv .nil)))) =
      Prod.map id (liftM5Cpa P) <$>
        simulateQ (primElim0 P) (m.eval (.cons xv (.cons sR (.cons qv .nil))))) :
    simulateQ (primElim0 P)
        ((cpaM5WrapInlH mH).eval (.cons xv (.cons (liftM5Cpa P sR) (.cons qv .nil)))) =
      forgetPreOut id (liftM5Cpa P) <$>
        simulateQ (primElim0 P) ((cpaM5WrapInl m).eval (.cons xv (.cons sR (.cons qv .nil)))) := by
  simp only [cpaM5WrapInlH, cpaM5WrapInl, Comp.eval, simulateQ_bind, simulateQ_pure,
    Expr.eval, Env.get, Expr.v0, hm, bind_map_left, map_bind, map_pure]
  rfl

private theorem cpaM5RecvArmHC_elim_lift (opk : Bool) (xv : authRecvQAtomicTy.denote)
    (qv : ((authCodec S).Q).denote) :
    simulateQ (primElim0 P)
        ((cpaM5RecvArmHC S F opk).eval (.cons xv (.cons (liftM5Cpa P sR) (.cons qv .nil)))) =
      Prod.map id (liftM5Cpa P) <$>
        simulateQ (primElim0 P)
          ((cpaM5RecvArmC S F opk).eval (.cons xv (.cons sR (.cons qv .nil)))) := by
  unfold cpaM5RecvArmHC cpaM5RecvArmC
  refine shadowBindC_liftM5Comp1_presSh_elim tlAuthPrim tlAuthPrim_unsup (primElim0 P) P
    m5CpaIdealS (resL := RSM5) Prod.snd Prod.snd xv sR (.cons qv .nil) rfl
    (fun _ => congrArg m5IdealS (projVal_embedVal_m5 _)) ?_ ?_ ?_
  · simp only [m5CpaRecvClosedHC, m5CpaRecvClosedKC, eval_letV, Expr.eval, Env.get,
      Expr.v0, Expr.v1]
    rw [projVal_pair, m5CpaRecvHC_elim _ P S F.K_on F.K_ro opk]
    swap
    · rfl
    exact congrArg (simulateQ (primElim0 P)) (by
      unfold m5CpaRecvKC
      ceAutoG [prepareAuthM5RecvKC_ce, hkdfRoC_ce, rootRoC_ce, evalIdealRootCacheKC_ce,
        finishRecvG3_7TailKC_ce, finishAuthM5RecvKC_ce, m5CpaEraseEventsE_ce])
  · intro rsm hrsm
    simp only [m5CpaRecvClosedKC, eval_letV, Expr.eval, Env.get, Expr.v0, Expr.v1] at hrsm
    rw [projVal_pair] at hrsm
    exact m5CpaRecvKC_idealS _ S F.K_on F.K_ro opk _ _ rsm hrsm
  · intro u _ q hq
    exact syncM5ShadowRespC_bind_ret_idealS F.K_cap .v0 (.snd (.fst .v2))
      (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v3)))
      (.cons u (.cons xv (.cons sR (.cons qv .nil))))
      (P := fun (q : (Ty.prod authRespAtomicTy m5CpaShadowStTy).denote) =>
        m5CpaIdealS q.2 = m5AtomicIdealS u.2)
      (fun _ hw => hw) q (mem_support_simulateQ (primElim0 P) _ hq)

private theorem cpaM5SendPostArmHC_elim_lift (opk : Bool) (xv : authSendQAtomicTy.denote)
    (qv : ((authCodec S).Q).denote) :
    simulateQ (primElim0 P)
        ((cpaM5SendPostArmHC S F opk).eval (.cons xv (.cons (liftM5Cpa P sR) (.cons qv .nil)))) =
      Prod.map id (liftM5Cpa P) <$>
        simulateQ (primElim0 P)
          ((cpaM5SendPostArmC S F opk).eval (.cons xv (.cons sR (.cons qv .nil)))) := by
  unfold cpaM5SendPostArmHC cpaM5SendPostArmC
  refine shadowBindC_liftM5Comp1_elim tlAuthPrim tlAuthPrim_unsup (primElim0 P) P
    m5CpaIdealS (resL := m5CpaResLegTy) (fun r => r.1.2) (fun u => u.1.2) xv sR (.cons qv .nil) rfl
    (fun _ => congrArg m5IdealS (projVal_embedVal_m5 _)) ?_ ?_
  · simp only [m5CpaSendPostClosedHC, m5CpaSendPostClosedKC, eval_letV, Expr.eval, Env.get,
      Expr.v0, Expr.v1]
    rw [projVal_pair, projVal_pair, m5CpaSendPostHC_elim _ P S F.K_on F.K_ro opk]
    swap
    · rfl
    exact congrArg (Functor.map _) (congrArg (simulateQ (primElim0 P)) (by
      ceAutoG [prepareAuthM5SendKC_ce, finishAuthM5SendNoPE_ce, m5CpaEraseEventsE_ce]))
  · intro u _ q hq
    exact syncM5ShadowRespC_bind_ret_idealS F.K_cap (.fst .v0) (.snd (.fst .v2))
      (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v1)))
      (.cons u (.cons xv (.cons sR (.cons qv .nil))))
      (P := fun (q : (Ty.prod authRespAtomicTy m5CpaShadowStTy).denote) =>
        m5CpaIdealS q.2 = m5AtomicIdealS u.1.2)
      (fun _ hw => hw) q (mem_support_simulateQ (primElim0 P) _ hq)

private theorem cpaM5SendPreArmHC_elim_lift (opk : Bool) (xv : authSendQAtomicTy.denote)
    (qv : ((authCodec S).Q).denote) :
    simulateQ (primElim0 P)
        ((cpaM5SendPreArmHC S F opk).eval (.cons xv (.cons (liftM5Cpa P sR) (.cons qv .nil)))) =
      forgetPreOut id (liftM5Cpa P) <$>
        simulateQ (primElim0 P)
          ((cpaM5SendPreArmC S F opk).eval (.cons xv (.cons sR (.cons qv .nil)))) := by
  unfold cpaM5SendPreArmHC cpaM5SendPreArmC
  simp only [Comp.eval, simulateQ_bind, map_bind]
  rw [liftM5Comp1_eval tlAuthPrim tlAuthPrim_unsup, liftM5Comp1_eval tlAuthPrim tlAuthPrim_unsup,
    simulateQ_map, simulateQ_map, bind_map_left, bind_map_left]
  simp only [m5CpaSendPreClosedHC, m5CpaSendPreClosedKC, eval_letV,
    Expr.eval, Env.get, Expr.v0, Expr.v1]
  rw [projVal_pair, projVal_pair, projVal_pair, projVal_embedVal,
    m5CpaSendPreHC_elim _ P S F.K_on F.K_ro opk]
  swap
  · rfl
  rw [bind_map_left]
  refine bind_congr_eq (congrArg (simulateQ (primElim0 P)) (by
      ceAutoG [prepareAuthM5SendKC_ce, finishAuthM5SendNoPE_ce, m5CpaEraseEventsE_ce]))
    fun res _ => ?_
  rcases res with r | chp
  · rw [Sum.map_inl,
      show embedVal m5CpaPreLegHTy (Sum.inl (r, shOf P (m5IdealS r.1.2))) =
        Sum.inl (embedVal m5CpaResLegHTy (r, shOf P (m5IdealS r.1.2))) from rfl,
      show embedVal m5CpaPreLegTy (Sum.inl r) = Sum.inl (embedVal m5CpaResLegTy r) from rfl]
    simp only [simulateQ_bind, map_bind]
    refine bind_congr_eq (congrArg (simulateQ (primElim0 P))
      (syncM5ShadowRespC_eval_eq (I := pqAuthPrimIface) F.K_cap _ _ _ _ _ _ rfl rfl)) fun w hw => ?_
    have hId := syncM5ShadowRespC_idealS F.K_cap (.fst (.fst (.var .zero)))
      (.snd (.fst (.fst .v3))) _ w (mem_support_simulateQ (primElim0 P) _ hw)
    rw [simulateQ_pure, simulateQ_pure, map_pure]
    have hId' : m5CpaIdealS (w.2, embedVal m5CpaMetaTy r.2) = m5IdealS r.1.2 := by
      simpa only [m5CpaIdealS, m5ShadowIdealS, m5AtomicIdealS, Expr.eval, Env.get,
        show projVal authM5StateTy
            (embedVal m5CpaResLegHTy (r, shOf P (m5IdealS r.1.2))).1.1.2 = r.1.2 from
          projVal_embedVal authM5StateTy r.1.2] using hId
    change pure (Sum.inl (w.1, ((w.2, embedVal m5CpaMetaTy r.2),
        embedVal idealShadowTy (shOf P (m5IdealS r.1.2))))) =
      pure (Sum.inl (w.1, liftM5Cpa P (w.2, embedVal m5CpaMetaTy r.2)))
    rw [liftM5Cpa, hId']
  · simp only [Sum.map_inr, id_eq, embedVal, Expr.eval, Env.get, Expr.v3,
      simulateQ_pure, map_pure]
    rfl

private theorem cpaM5KindResumeHC_elim_lift (plA : m5CpaPayloadAtomTy.denote)
    (ctA : (Ty.opt (PB authMaxWireLen)).denote) :
    simulateQ (primElim0 P)
        ((cpaM5KindResumeHC S).eval (.cons (liftM5Cpa P sR) (.cons plA (.cons ctA .nil)))) =
      Prod.map id (liftM5Cpa P) <$>
        simulateQ (primElim0 P)
          ((cpaM5KindResumeC S).eval (.cons sR (.cons plA (.cons ctA .nil)))) := by
  unfold cpaM5KindResumeHC cpaM5KindResumeC
  simp only [Comp.eval, simulateQ_bind, simulateQ_pure, map_bind, map_pure]
  rw [liftM5Comp1_eval tlAuthPrim tlAuthPrim_unsup, liftM5Comp1_eval tlAuthPrim tlAuthPrim_unsup,
    simulateQ_map, simulateQ_map, bind_map_left, bind_map_left]
  simp only [Expr.eval, Env.get, Expr.v0, Expr.v1, Expr.v2]
  rw [projVal_pair (b := idealShadowTy),
    projVal_pair (a := .prod authM5StateTy m5CpaMetaTy),
    projVal_pair (a := authM5StateTy) (b := m5CpaMetaTy),
    projVal_pair (a := m5CpaPayloadTy), projVal_embedVal]
  dsimp only [m5CpaIdealS, m5ShadowIdealS, m5AtomicIdealS]
  erw [m5CpaResumeLegHC_elim P _ _ _ _ _ rfl, bind_map_left]
  refine bind_congr fun r => ?_
  change pure (embedVal _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authRespTy r.1.1,
      (((embedVal authM5StateTy r.1.2, sR.1.2), embedVal m5CpaMetaTy r.2),
        embedVal idealShadowTy (shOf P (m5IdealS r.1.2)))) =
    pure (embedVal _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authRespTy r.1.1,
      liftM5Cpa P ((embedVal authM5StateTy r.1.2, sR.1.2), embedVal m5CpaMetaTy r.2))
  simp only [liftM5Cpa, m5CpaIdealS, m5ShadowIdealS, m5AtomicIdealS, projVal_embedVal]

private theorem cpaM5RoArm_shadow_elim_lift (qv : ((authCodec S).Q).denote) :
    (∀ sec, simulateQ (primElim0 P) ((shadowArmC (cpaM5RoArmC F.K_cap)).eval
        (.cons sec (.cons (liftM5Cpa P sR) (.cons qv .nil)))) =
      Prod.map id (liftM5Cpa P) <$>
        simulateQ (primElim0 P) ((cpaM5RoArmC F.K_cap).eval (.cons sec (.cons sR (.cons qv .nil))))) ∧
    (∀ inp, simulateQ (primElim0 P) ((shadowArmC (cpaM5RoRootArmC F.K_cap)).eval
        (.cons inp (.cons (liftM5Cpa P sR) (.cons qv .nil)))) =
      Prod.map id (liftM5Cpa P) <$>
        simulateQ (primElim0 P) ((cpaM5RoRootArmC F.K_cap).eval (.cons inp (.cons sR (.cons qv .nil))))) :=
  ⟨fun sec => shadowArmC_bind_ret_elim_lift (primElim0 P) P m5CpaIdealS _ _ sec sR (.cons qv .nil)
      fun _ hq => roM5ShadowArmC_idealS aiAuthPrim false F.K_cap _ _ _ _ hq,
   fun inp => shadowArmC_bind_ret_elim_lift (primElim0 P) P m5CpaIdealS _ _ inp sR (.cons qv .nil)
      fun _ hq => roRootM5ShadowArmC_idealS aiAuthPrim false F.K_cap _ _ _ _ hq⟩

attribute [local irreducible] cpaM5WrapInlH cpaM5WrapInl cpaM5BaseArmC cpaM5RoArmC cpaM5RoRootArmC
  cpaM5RecvArmHC cpaM5RecvArmC cpaM5SendPreArmHC cpaM5SendPreArmC cpaM5SendPostArmHC cpaM5SendPostArmC

private theorem cpaM5KindHandlePreHC_elim_lift (t : AuthQuery S) :
    simulateQ (primElim0 P)
        ((cpaM5KindHandlePreHC S F).eval
          (.cons (liftM5Cpa P sR) (.cons ((authCodec S).qenc t) .nil))) =
      forgetPreOut id (liftM5Cpa P) <$>
        simulateQ (primElim0 P)
          ((cpaM5KindHandlePreC S F).eval (.cons sR (.cons ((authCodec S).qenc t) .nil))) := by
  dsimp only [cpaM5KindHandlePreHC, cpaM5KindHandlePreC]
  refine dispatchAuthQ_m5_elim_lift (primElim0 P) (forgetPreOut id (liftM5Cpa P)) false F.K_on t
    ?_ ?_
    (fun step => cpaM5WrapInlH (shadowArmC (cpaM5BaseArmC (fun mst x => step mst x))))
    (fun step => cpaM5WrapInl (cpaM5BaseArmC (fun mst x => step mst x)))
    (fun opk => cpaM5SendPreArmHC S F opk) (fun opk => cpaM5SendPreArmC S F opk)
    (fun opk => cpaM5WrapInlH (cpaM5RecvArmHC S F opk)) (fun opk => cpaM5WrapInl (cpaM5RecvArmC S F opk))
    ?_
    (fun opk xv => cpaM5SendPreArmHC_elim_lift S F P sR opk xv _)
    (fun opk xv => cpaM5WrapInl_elim_lift S P sR _ _ xv _ (cpaM5RecvArmHC_elim_lift S F P sR opk xv _))
    (fun sec => cpaM5WrapInl_elim_lift S P sR _ _ sec _ ((cpaM5RoArm_shadow_elim_lift S F P sR _).1 sec))
    (fun inp => cpaM5WrapInl_elim_lift S P sR _ _ inp _ ((cpaM5RoArm_shadow_elim_lift S F P sR _).2 inp))
    ?_
  · rfl
  · rfl
  · intro _ step hStep xv
    refine cpaM5WrapInl_elim_lift S P sR _ _ xv _ ?_
    unfold cpaM5BaseArmC
    exact m5BaseArm_comp1_shadow_elim_lift P m5CpaIdealS (fun mst x => step mst x) (.fst (.fst .v1))
      xv sR (.cons ((authCodec S).qenc t) .nil) hStep rfl (fun _ => rfl)
  · simp only [Comp.eval, simulateQ_pure, map_pure, forgetPreOut, Sum.map,
      aNoneAtomicE, Expr.eval, Env.get, Expr.v1]
    rfl

private theorem cpaM5KindHandlePostHC_elim_lift (t : AuthQuery S) :
    simulateQ (primElim0 P)
        ((cpaM5KindHandlePostHC S F).eval
          (.cons (liftM5Cpa P sR) (.cons ((authCodec S).qenc t) .nil))) =
      Prod.map id (liftM5Cpa P) <$>
        simulateQ (primElim0 P)
          ((cpaM5KindHandlePostC S F).eval (.cons sR (.cons ((authCodec S).qenc t) .nil))) := by
  dsimp only [cpaM5KindHandlePostHC, cpaM5KindHandlePostC]
  refine dispatchAuthQ_m5_elim_lift (primElim0 P) (Prod.map id (liftM5Cpa P)) false F.K_on t
    ?_ ?_
    (fun step => shadowArmC (cpaM5BaseArmC (fun mst x => step mst x)))
    (fun step => cpaM5BaseArmC (fun mst x => step mst x))
    (fun opk => cpaM5SendPostArmHC S F opk) (fun opk => cpaM5SendPostArmC S F opk)
    (fun opk => cpaM5RecvArmHC S F opk) (fun opk => cpaM5RecvArmC S F opk)
    ?_
    (fun opk xv => cpaM5SendPostArmHC_elim_lift S F P sR opk xv _)
    (fun opk xv => cpaM5RecvArmHC_elim_lift S F P sR opk xv _)
    (cpaM5RoArm_shadow_elim_lift S F P sR _).1 (cpaM5RoArm_shadow_elim_lift S F P sR _).2
    ?_
  · rfl
  · rfl
  · intro _ step hStep xv
    unfold cpaM5BaseArmC
    exact m5BaseArm_comp1_shadow_elim_lift P m5CpaIdealS (fun mst x => step mst x)
      (.fst (.fst .v1)) xv sR (.cons ((authCodec S).qenc t) .nil) hStep rfl (fun _ => rfl)
  · dsimp only [Comp.eval, aNoneAtomicE, Expr.eval, Env.get, Expr.v1]
    erw [simulateQ_pure, simulateQ_pure, map_pure]
    rfl

end CpaArms

/-- Unhoisted stage-1 outcome (`Mid`) type of `aeadCpaM5_1KeyKindProg S b`. -/
abbrev AuthM5CpaMid (S : Setup) : Type :=
  Mid (authSpec S) (Ty.bool : Ty pqAtomicSig).denote m5CpaPayloadAtomTy.denote
    m5CpaShadowStTy.denote m5CpaChOutAtomTy.denote

/-- Two-stage `TwoStageForgetSimUnder (primElim0 P)` witness from
`aeadCpaM5_1KeyKindProg S b` to `aeadCpaM5_1KeyKindProgH S b` via
`forgetπ := id` and `forgetσ := liftM5Cpa P`. -/
theorem aeadCpaM5_1KeyKindProgH_forgetSim (S : Setup) (b : QueryBudget) (P : Primitives)
    (x : Unit) :
    TwoStageForgetSimUnder (primElim0 P)
      (aeadCpaM5_1KeyKindProg S b)
      (aeadCpaM5_1KeyKindProgH S b)
      id (liftM5Cpa P) (m := 0) (fun _ _ => False) (fun _ => 0) x
      (fun _ _ => True) (fun _ _ _ => True) where
  hInit :=
    ⟨by
       rw [simulateQ_map]
       refine (shadowInitC_elim_lift (primElim0 P) P m5CpaIdealS (cpaM5KindInitC S b) (.cons x .nil)
         fun p hp => ?_).symm
       refine supp_bind_ret_eval_mem (P := fun (p : (Ty.prod _ m5CpaShadowStTy).denote) =>
           m5CpaIdealS p.2 = []) _ _ _ (fun u hu => ?_) p (mem_support_simulateQ (primElim0 P) _ hp)
       rw [liftM5Comp1_eval tlAuthPrim tlAuthPrim_unsup, support_map, Set.mem_image] at hu
       obtain ⟨v0, hv0, rfl⟩ := hu
       simp only [m5CpaInitLegC, bindV, Comp.eval, mem_support_bind_iff, mem_support_pure_iff] at hv0
       obtain ⟨_, _, _, _, rfl⟩ := hv0
       rfl,
     fun _ _ => trivial⟩
  hPre _ sR t _ _ _ :=
    ⟨by
       rw [simulateQ_map]
       exact (cpaM5KindHandlePreHC_elim_lift S (AuthKindFuels.ofBudget S b) P sR t).symm,
     fun _ _ _ => trivial, fun _ _ _ _ => trivial⟩
  hChDone _ sR bOut _ _ := by
    dsimp only [aeadCpaM5_1KeyKindProg, aeadCpaM5_1KeyKindProgH, cpaM5KindChDoneHC]
    exact (shadowFstC_elim_lift (primElim0 P) cpaM5KindChDoneC sR _ (.cons bOut .nil)).symm
  hResume _ plA sR ctA _ _ :=
    ⟨by
       rw [simulateQ_map]
       exact (cpaM5KindResumeHC_elim_lift S P sR plA ctA).symm,
     fun _ _ => trivial⟩
  hPost _ sR t _ _ _ :=
    ⟨by
       rw [simulateQ_map]
       exact (cpaM5KindHandlePostHC_elim_lift S (AuthKindFuels.ofBudget S b) P sR t).symm,
     fun _ _ => trivial⟩
  hFinish _ sR bOut ctA _ _ := by
    dsimp only [aeadCpaM5_1KeyKindProg, aeadCpaM5_1KeyKindProgH, cpaM5KindFinishHC]
    exact (shadowFstC_elim_lift (primElim0 P) (cpaM5KindFinishC S _) sR _
      (.cons bOut (.cons ctA .nil))).symm

/-- Stage-1 `primElim0 P` equality for `aeadCpaM5_1KeyKindProgH` up to `forgetMid id (liftM5Cpa P)`. -/
theorem aeadCpaM5_1KeyKindProgH_eval1_elim (S : Setup) (b : QueryBudget) (P : Primitives)
    (Adv : Unit → OracleComp (unifSpec + authSpec S) Bool)
    (x : Unit) (fuel : Nat) (dflt : Bool) :
    simulateQ (primElim0 P) ((aeadCpaM5_1KeyKindProgH S b).eval1 Adv x fuel dflt) =
      Prod.map id (forgetMid (G := authSpec S) id (liftM5Cpa P)) <$>
        simulateQ (primElim0 P) ((aeadCpaM5_1KeyKindProg S b).eval1 Adv x fuel dflt) := by
  have h := ((aeadCpaM5_1KeyKindProgH_forgetSim S b P x).eval1_eq Adv
    (fun _ j => j.elim0) fuel dflt).1
  exact h.symm.trans (simulateQ_map (primElim0 P) _ _)

/-- Stage-2 `primElim0 P` equality for `aeadCpaM5_1KeyKindProgH` from any stage-1 outcome `m`. -/
theorem aeadCpaM5_1KeyKindProgH_eval2_elim (S : Setup) (b : QueryBudget) (P : Primitives)
    (m : AuthM5CpaMid S)
    (y : (Ty.opt (PB authMaxWireLen) : Ty pqAtomicSig).denote) (fuel : Nat) (dflt : Bool) :
    simulateQ (primElim0 P)
        ((aeadCpaM5_1KeyKindProgH S b).eval2
          (forgetMid (G := authSpec S) id (liftM5Cpa P) m) y fuel dflt) =
      simulateQ (primElim0 P) ((aeadCpaM5_1KeyKindProg S b).eval2 m y fuel dflt) := by
  have hm : MidSimInv (G := authSpec S) (m := 0) (fun _ _ => False) (fun _ => 0)
      (fun _ _ => True) (fun _ _ _ => True) m := by
    cases m with
    | done _ _ => exact ⟨fun j => j.elim0, fun j => j.elim0, trivial⟩
    | paused _ _ _ _ _ =>
      exact ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, trivial, fun _ j => j.elim0⟩
  exact ((aeadCpaM5_1KeyKindProgH_forgetSim S b P ()).eval2_eq m hm y fuel dflt).symm

/-! ## Section 4: Pure-DSL Stage-1 Challenge Plaintext-Length Bound -/

private theorem prepareAuthM5SendKC_msgs_eq (checkAuth : Bool) (S : Setup) (K_on K_ro : ℕ)
    (opk : Bool) {Γ₁ Γ₂ Δ : List PT} (idAead : Expr pqxdhOps Δ .bool)
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ) :
    ∀ p? ∈ support ((prepareAuthM5SendKC checkAuth S K_on K_ro opk idAead mst x).eval ρ),
      match p? with
      | none => True
      | some p =>
        let m0 := ((v x (Δ := Δ)).eval ρ).2.2.2.1
        let m1 := ((v x (Δ := Δ)).eval ρ).2.2.2.2
        p.2.2.2.2.2.1.1 = m0 ∧ (p.2.2.2.2.2.2.2.2.2.1 = m0 ∨ p.2.2.2.2.2.2.2.2.2.1 = m1) := by
  unfold prepareAuthM5SendKC
  supp_walk
  simp only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero]
  refine ⟨trivial, ?_⟩
  repeat (first | exact Or.inl rfl | exact Or.inr rfl | split)

private theorem m5CpaSendPreKC_paused_msgs_eq (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (metaV : Var Γ₂ m5CpaMetaTy) (x : Var Γ₃ sendQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] (ρ : Env Δ) :
    ∀ out ∈ support ((m5CpaSendPreKC S K_on K_ro opk mst metaV x (Δ := Δ)).eval ρ),
      match out with
      | .inl _ => True
      | .inr chp =>
        let m0 := ((v x (Δ := Δ)).eval ρ).2.2.2.1
        let m1 := ((v x (Δ := Δ)).eval ρ).2.2.2.2
        chp.1.2.1 = m0 ∧ (chp.1.2.2 = m0 ∨ chp.1.2.2 = m1) := by
  unfold m5CpaSendPreKC
  refine supp_letV (supp_ite_any (supp_ret trivial)
    (supp_bind_caseOptV (fun _ => supp_ret trivial) fun p hp => ?_))
  have hP := prepareAuthM5SendKC_msgs_eq false S K_on K_ro opk _ mst x _ (some p) hp
  unfold m5CpaFinishPreSendKC
  supp_walk
  simpa only [pmsM01, pmsMsgPlain, v, Expr.eval, ext_step_wk, ext_refl_wk,
    get_cons_succ, get_cons_zero] using hP

attribute [local irreducible] cpaM5WrapInl cpaM5BaseArmC cpaM5RoArmC cpaM5RoRootArmC
  cpaM5RecvArmC cpaM5SendPreArmC in
private theorem cpaM5KindHandlePreC_paused_msgs_pred (S : Setup) (F : AuthKindFuels)
    (Q : _root_.SignalPqxdh.Bytes → Prop)
    (sR : m5CpaShadowStTy.denote) (t : AuthQuery S)
    (ht : match t with
      | .sendOPK _ _ _ m0 m1 | .sendNoOPK _ _ _ m0 m1 => Q m0 ∧ Q m1
      | _ => True) :
    ∀ out ∈ support ((cpaM5KindHandlePreC S F).eval (.cons sR (.cons ((authCodec S).qenc t) .nil))),
      match out with
      | .inl _ => True
      | .inr chp => Q chp.1.2.1 ∧ Q chp.1.2.2 := by
  dsimp only [cpaM5KindHandlePreC]
  rw [dispatchAuthQ_eval_qenc _ _ t rfl]
  have hInl {a : Ty pqAtomicSig}
      (m : Comp pqAtomicOps pqAuthPrimIface [a, m5CpaShadowStTy, (authCodec S).Q]
        (.prod authRespAtomicTy m5CpaShadowStTy)) (xv : a.denote) (qv : ((authCodec S).Q).denote) :
      ∀ out ∈ support ((cpaM5WrapInl m).eval (.cons xv (.cons sR (.cons qv .nil)))),
        match out with
        | .inl _ => True
        | .inr chp => Q chp.1.2.1 ∧ Q chp.1.2.2 := by
    unfold cpaM5WrapInl
    exact supp_bind_ret_eval_mem m _ _ fun _ _ => trivial
  have hSend (opk : Bool) (xv : authSendQAtomicTy.denote) (qv : ((authCodec S).Q).denote)
      (hxv : Q xv.2.2.2.1 ∧ Q xv.2.2.2.2) :
      ∀ out ∈ support ((cpaM5SendPreArmC S F opk).eval (.cons xv (.cons sR (.cons qv .nil)))),
        match out with
        | .inl _ => True
        | .inr chp => Q chp.1.2.1 ∧ Q chp.1.2.2 := by
    intro out hout
    unfold cpaM5SendPreArmC at hout
    simp only [Comp.eval, mem_support_bind_iff] at hout
    obtain ⟨preA, hpreA, hout⟩ := hout
    rw [liftM5Comp1_eval tlAuthPrim tlAuthPrim_unsup, support_map, Set.mem_image] at hpreA
    obtain ⟨preL, hpreL, rfl⟩ := hpreA
    simp only [m5CpaSendPreClosedKC, eval_letV, Expr.eval, Env.get, Expr.v0, Expr.v1] at hpreL
    rw [projVal_pair (a := .prod authM5StateTy m5CpaMetaTy) (b := sendQTy),
      projVal_pair (a := authM5StateTy) (b := m5CpaMetaTy)] at hpreL
    have hM := m5CpaSendPreKC_paused_msgs_eq S F.K_on F.K_ro opk _ _ _ _ preL hpreL
    rcases preL with r | chp
    · rw [show embedVal m5CpaPreLegTy (Sum.inl r) = Sum.inl (embedVal m5CpaResLegTy r) from rfl] at hout
      simp only [Expr.eval, Env.get, Expr.v0, mem_support_bind_iff, mem_support_pure_iff] at hout
      obtain ⟨_, _, rfl⟩ := hout
      trivial
    · rw [show embedVal m5CpaPreLegTy (Sum.inr chp) =
          Sum.inr ((chp.1, embedVal _ chp.2)) from rfl] at hout
      simp only [Expr.eval, Env.get, Expr.v0, mem_support_pure_iff] at hout
      subst hout
      change Q chp.1.2.1 ∧ Q chp.1.2.2
      simp only [v, Expr.eval, ext_refl_wk, get_cons_zero] at hM
      have hxv' : Q (projVal sendQTy xv).2.2.2.1 ∧ Q (projVal sendQTy xv).2.2.2.2 := hxv
      obtain ⟨h1, h2 | h2⟩ := hM
      · exact ⟨by simpa [h1] using hxv'.1, by simpa [h2] using hxv'.1⟩
      · exact ⟨by simpa [h1] using hxv'.1, by simpa [h2] using hxv'.2⟩
  cases t with
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | recvOPK _ _ _ _
  | recvNoOPK _ _ _ _ | roQuery _ | roRootQuery _ _ | registerKey _ =>
    exact hInl _ _ _
  | sendOPK _ _ _ _ _ => exact hSend true _ _ ht
  | sendNoOPK _ _ _ _ _ => exact hSend false _ _ ht
  | revealDhSecrets =>
    intro out hout
    dsimp only [AuthCoreKSimBase.dispatchAuthQEval, authCodec, _root_.SignalPqxdh.Costed.authQenc,
      Comp.eval] at hout
    erw [mem_support_pure_iff] at hout
    subst hout
    trivial

/-- Structural predicate asserting every game query in `oa : OracleComp (unifSpec + G) α`
satisfies `P`. -/
@[expose] def AllGameQueriesM5 {κ : Type} {G : OracleSpec κ} (P : G.Domain → Prop) :
    {α : Type} → OracleComp (unifSpec + G) α → Prop :=
  fun oa =>
    OracleComp.construct (C := fun _ => Prop)
      (fun _ => True)
      (fun q _ r => match q with
        | .inl _ => ∀ u, r u
        | .inr t => P t ∧ ∀ u, r u)
      oa

/-- Pure-DSL stage-1 plaintext predicate for `aeadCpaM5_1KeyKindProg S b`: every challenge
plaintext pair `(m0, m1)` output by `eval1` satisfies `Q m0 ∧ Q m1` whenever `Q []` and all
`sendOPK`/`sendNoOPK` queries issued by `oa` satisfy `Q m0 ∧ Q m1`. -/
theorem aeadCpaM5_1KeyKindProg_choose_msgs_pred (S : Setup) (b : QueryBudget)
    (Q : _root_.SignalPqxdh.Bytes → Prop) (hNil : Q []) (fuel : ℕ)
    (oa : OracleComp (unifSpec + authSpec S) Bool)
    (hAll : AllGameQueriesM5 (fun t : AuthQuery S => match t with
      | .sendOPK _ _ _ m0 m1 | .sendNoOPK _ _ _ m0 m1 => Q m0 ∧ Q m1
      | _ => True) oa) :
    ∀ cm ∈ support ((aeadCpaM5_1KeyKindProg S b).eval1 (fun _ => oa) () fuel false),
      Q cm.1.2.1 ∧ Q cm.1.2.2 := by
  intro cm hcm
  unfold TwoStageCostedReduction.eval1 at hcm
  simp only [mem_support_bind_iff] at hcm
  obtain ⟨⟨_, s0⟩, _, m, hm, hcm⟩ := hcm
  let Pq : AuthQuery S → Prop := fun t => match t with
    | .sendOPK _ _ _ m0 m1 | .sendNoOPK _ _ _ m0 m1 => Q m0 ∧ Q m1
    | _ => True
  have hRun : ∀ (oa' : OracleComp (unifSpec + authSpec S) Bool), AllGameQueriesM5 Pq oa' →
      ∀ (k : ℕ) (s : m5CpaShadowStTy.denote) (m'),
        m' ∈ support ((aeadCpaM5_1KeyKindProg S b).run1 false oa' k s) →
        match m' with
        | .done _ _ => True
        | .paused _ c _ _ _ => Q c.2.1 ∧ Q c.2.2 := by
    intro oa'
    induction oa' using OracleComp.inductionOn with
    | pure bOut =>
      intro _ k s m' hm'
      simp only [TwoStageCostedReduction.run1, construct_pure, mem_support_pure_iff] at hm'
      subst hm'
      trivial
    | query_bind q kCont ih =>
      intro hAll' k s m' hm'
      simp only [AllGameQueriesM5, construct_query_bind] at hAll'
      rcases q with uq | t
      · simp only [TwoStageCostedReduction.run1, construct_query_bind, mem_support_bind_iff] at hm'
        obtain ⟨u, _, hm'⟩ := hm'
        exact ih u (hAll' u) k s m' hm'
      · cases k with
        | zero =>
          simp only [TwoStageCostedReduction.run1, construct_query_bind, mem_support_pure_iff] at hm'
          subst hm'
          trivial
        | succ k' =>
          simp only [TwoStageCostedReduction.run1, construct_query_bind, mem_support_bind_iff] at hm'
          obtain ⟨out, hout, hm'⟩ := hm'
          have hOut := cpaM5KindHandlePreC_paused_msgs_pred S (AuthKindFuels.ofBudget S b) Q s t
            hAll'.1 out hout
          rcases out with ⟨resp, s'⟩ | ⟨ch, pl, s'⟩
          · exact ih ((authCodec S).rdec t resp) (hAll'.2 _) k' s' m' hm'
          · rw [mem_support_pure_iff] at hm'
            subst hm'
            exact hOut
  have hm' := hRun oa hAll fuel s0 m hm
  cases m with
  | done bOut s' =>
    simp only [mem_support_bind_iff, mem_support_pure_iff] at hcm
    obtain ⟨c, hc, rfl⟩ := hcm
    dsimp only [aeadCpaM5_1KeyKindProg, cpaM5KindChDoneC] at hc
    erw [liftM5Comp1_eval tlAuthPrim tlAuthPrim_unsup, support_map, Set.mem_image] at hc
    obtain ⟨chL, hchL, rfl⟩ := hc
    simp only [m5CpaChDoneLegC, Comp.eval, mem_support_pure_iff] at hchL
    subst hchL
    exact ⟨hNil, hNil⟩
  | paused t c p s' k =>
    simp only [mem_support_pure_iff] at hcm
    subst hcm
    exact hm'

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaHRefine
