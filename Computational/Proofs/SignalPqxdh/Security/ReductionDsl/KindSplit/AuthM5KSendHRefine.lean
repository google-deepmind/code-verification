/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseHRefine -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendH -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseSim
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfHmKHRefine
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfMkHmArmsElim
meta import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfMkHmArmsElim
meta import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseHRefine

/-!
# Elimination Refinement for Hoisted `ckSend` and `mkSend` (`AuthM5KSendHRefine`)

Proves `primElim0` / `primElimL` equivalence between the hoisted and unhoisted send-side Audit M5
PRF reductions, plus shared `m5IdealS` preservation, cross-context congruence (`*_ce`), and
12-arm `dispatchAuthQ_m5_elim_lift` lemmas reused by `AuthM5KSlotHRefine`, `AuthM5KCpaHRefine`,
and `AuthM5KIntHRefine`:
- `prfCkSend1KeyKindProgH_elim`
- `prfMkSend1KeyKindProgH_elim`
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendHRefine

open OracleSpec OracleComp
open _root_.SignalPqxdh (AuthQuery Bytes PrimBaseSpec Primitives QueryBudget Setup
  authSpec prfMsgKeysSpec authMaxWireLen)
open _root_.SignalPqxdh.Costed (authCodec)
open _root_.SignalPqxdh.LegacyCosted (pqxdhOps pqPrimIface pqPrfMkIface msgKeyPrfOracle B U32)
open _root_.SignalPqxdh.Security.FgGapDh (embedPrim)
open _root_.ReductionDsl (Ty Var Expr Comp Env Iface pqAtomicSig pqAtomicOps PB)
open _root_.Computational.Proofs.ReductionDsl.StepSim (bind_congr_support mem_support_simulateQ)
open _root_.Computational.Proofs.ReductionDsl.StepSimUnderPhi (ForgetSimUnderPhi)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  AtomicIface TagLift embedTy embedVal projVal projVal_embedVal embedEnv
  mapComp mapComp_eval tlAuthPrim tlPrfMk aiAuthPrim aiPrfMk)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  PT Ext v isSomeE pkbOpkB? aNone firstMsgADE optU32Eq
  idealAuthSessionTy idealShadowTy recvFinishTagTy sendQTy recvQTy sessionIdTy drKeyTy
  authRespTy authStateTy authHybridStateTy ahsIdealSessions ahsUpd ahsMk)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfShadowRefine (
  ShElimInv ext_refl_wk get_cons_zero get_cons_succ)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfRecvShadowRefine (
  ext_step_wk)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfSendShadowRefine (shOf)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim (
  primElim0 primElimL)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels authSendQAtomicTy authRecvQAtomicTy authQueryAtomicTy dispatchAuthQ)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase (
  dispatchAuthQ_eval_qenc)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfHmKHRefine (
  checkBundleProvenanceExactC_ce)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfMkHmArmsElim (
  findHonestC_ce koskBundleOkC_ce resolveSigPkC_ce
  checkBundleSpkHonIdealC_ce koskSenderOkC_ce matchIdealAuthHandshakeC_ce hkdfRoC_ce rootRoC_ce
  matchSentOPKC_ce matchSentNoOPKC_ce)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (
  authM5StateTy RSM5 authM5AtomicTy authM5ShadowStTy
  preparedM5SendTy preparedM5RecvTy m5RecvSchedResTy idealRootCacheTy m5MkSaltCacheTy
  roCacheLegTy rootRoCacheLegTy
  m5SetRoCacheE m5SetRootRoCacheE roM5ShadowArmC roRootM5ShadowArmC syncM5ShadowRespC
  liftM5Comp1 liftM5PrimChal1
  m5InitPrin1KeyB m5CorruptB m5GenSpkB m5GenOpkB m5RegisterB
  prepareAuthM5SendKC prepareAuthM5RecvKC finishAuthM5RecvKC
  evalIdealRootCacheKC evalMkSaltCacheKC evalCorruptedTailKC finishRecvG3_7TailKC
  evalRecvScheduleG3_7KC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseSim (
  liftExpr2_eval)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH (shA)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseHRefine (
  m5IdealS m5AtomicIdealS m5ShadowIdealS m5IdealS_m5PersistPreparedSendE
  simulateQ_primElimL_liftPrimComp mem_support_sim_liftPrimComp
  tlAuthPrim_unsup tlPrfMk_unsup projVal_pair projVal_embedVal_m5
  eval_ite_bool sim_ite_map
  supp_letV_any supp_letV_eq supp_caseSumV supp_ret_bind_ret_eq
  ceG_query ceG_liftPrimComp
  simMap_ret simMap_letV simMap_bindV simMap_caseOptV
  finishAuthM5SendNoPE_ce firstMsgADE_eval_eq m5PersistPreparedSendE_ce
  prepareAuthM5SendHC_elim finishAuthM5SendNoPHC_elim prepareAuthM5RecvHC_elim
  shadowArmC_ret_snd_elim_lift shadowArmC_bind_ret_elim_lift
  m5BaseArm_comp1_shadow_elim_lift m5BaseArm_primChal1_shadow_elim_lift
  shadowBindC_liftM5Comp1_elim mkShadowForgetSimPhi)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend (
  ckSendStTy ckSendShadowStTy ckAtomMstE ckAtomSetMstE ckAtomRebuildShadowE
  finishPreparedSendCkKC ckSendLegSendC ckSendLegRecvC ckSendInitDslK
  syncCkSendShadowRespC ckSendBaseArmC
  ckSendArm_send ckSendArm_recv ckSendKindHandleC prfCkSend1KeyKindProg
  mkSendStTy mkSendShadowStTy mkAtomMstE
  evalRecvScheduleMkChalKC finishPreparedSendMkChalKC mkSendLegSendC mkSendLegRecvC mkSendInitDslK
  syncMkSendShadowRespC mkSendBaseArmC
  mkSendArm_send mkSendArm_recv mkSendKindHandleC prfMkSend1KeyKindProg)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendH (
  finishPreparedSendCkHC ckSendLegSendHC ckSendLegRecvHC
  ckSendArm_sendH ckSendArm_recvH ckSendKindHandleCH prfCkSend1KeyKindProgH
  finishPreparedSendMkChalHC mkSendLegSendHC mkSendLegRecvHC
  mkSendArm_sendH mkSendArm_recvH mkSendKindHandleCH prfMkSend1KeyKindProgH)

local macro "unfold_v" : tactic => `(tactic| (
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseSumV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC))

private abbrev φMkL (P : Primitives) := primElimL msgKeyPrfOracle.spec P
private abbrev φMk (P : Primitives) := primElimL _root_.SignalPqxdh.Costed.msgKeyPrfOracle.spec P

private theorem projVal_ckSendStTy_mst (s : (embedTy ckSendStTy).denote) :
    (projVal ckSendStTy s).2.2.2.2 = projVal authM5StateTy s.2.2.2.2 := rfl

private theorem projVal_mkSendStTy_mst (s : (embedTy mkSendStTy).denote) :
    (projVal mkSendStTy s).2.2.2.2 = projVal authM5StateTy s.2.2.2.2 := rfl

/-! ## Section 1: Shared `m5IdealS` Preservation & Cross-Context Congruence Lemmas -/

/-- The `ahsIdealSessions` list carried inside `recvFinishTagTy`. -/
@[expose, reducible] def recvTagIdealS : recvFinishTagTy.denote → List idealAuthSessionTy.denote
  | .inl t => t.2.2.2.2.2.2.2.2.2
  | .inr t => t.2.2.2.2.2.2.2.2

theorem m5InitPrin1KeyB_idealS (checkAuth : Bool) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (u : Var Γ₂ .nat) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (env : Env Δ)
    {r : RSM5.denote} (hr : r ∈ support ((m5InitPrin1KeyB checkAuth K mst u (Δ := Δ)).eval env)) :
    m5IdealS r.2 = m5IdealS ((v mst).eval env) := by
  revert r hr
  unfold m5InitPrin1KeyB
  supp_walk

theorem m5CorruptB_idealS (checkAuth : Bool) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (u : Var Γ₂ .nat) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (env : Env Δ)
    {r : RSM5.denote} (hr : r ∈ support ((m5CorruptB checkAuth K mst u (Δ := Δ)).eval env)) :
    m5IdealS r.2 = m5IdealS ((v mst).eval env) := by
  revert r hr
  unfold m5CorruptB
  supp_walk

theorem m5GenSpkB_idealS (checkAuth : Bool) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ (.prod .nat .nat)) [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (env : Env Δ) {r : RSM5.denote}
    (hr : r ∈ support ((m5GenSpkB checkAuth K mst x (Δ := Δ)).eval env)) :
    m5IdealS r.2 = m5IdealS ((v mst).eval env) := by
  revert r hr
  unfold m5GenSpkB
  supp_walk

theorem m5GenOpkB_idealS (checkAuth : Bool) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ (.prod .nat (.prod .nat .nat)))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (env : Env Δ) {r : RSM5.denote}
    (hr : r ∈ support ((m5GenOpkB checkAuth K mst x (Δ := Δ)).eval env)) :
    m5IdealS r.2 = m5IdealS ((v mst).eval env) := by
  revert r hr
  unfold m5GenOpkB
  supp_walk

theorem m5RegisterB_idealS (checkAuth : Bool) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (sk : Var Γ₂ (B 32))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (env : Env Δ) {r : RSM5.denote}
    (hr : r ∈ support ((m5RegisterB checkAuth mst sk (Δ := Δ)).eval env)) :
    m5IdealS r.2 = m5IdealS ((v mst).eval env) := by
  revert r hr
  unfold m5RegisterB
  supp_walk

theorem m5SetRoCacheE_idealS {Γ : List (Ty pqAtomicSig)}
    (mstE : Expr pqAtomicOps Γ authM5AtomicTy)
    (roE : Expr pqAtomicOps Γ AuthCoreK.roListAtomicTy) (ρ : Env Γ) :
    m5AtomicIdealS ((m5SetRoCacheE mstE roE).eval ρ) = m5AtomicIdealS (mstE.eval ρ) := by
  simp only [m5AtomicIdealS, m5IdealS, m5SetRoCacheE, liftExpr2_eval,
    projVal_embedVal, AuthM5KBase.m5SetBase, AuthM5KBase.m5Upd, AuthM5KBase.m5Hyb,
    ahsUpd, ahsMk, ahsIdealSessions, Expr.eval, Env.get]

theorem m5SetRootRoCacheE_idealS {Γ : List (Ty pqAtomicSig)}
    (mstE : Expr pqAtomicOps Γ authM5AtomicTy)
    (rootE : Expr pqAtomicOps Γ AuthCoreK.roRootListAtomicTy) (ρ : Env Γ) :
    m5AtomicIdealS ((m5SetRootRoCacheE mstE rootE).eval ρ) = m5AtomicIdealS (mstE.eval ρ) := by
  simp only [m5AtomicIdealS, m5IdealS, m5SetRootRoCacheE, liftExpr2_eval,
    projVal_embedVal, AuthM5KBase.m5SetBase, AuthM5KBase.m5Upd, AuthM5KBase.m5Hyb,
    ahsUpd, ahsMk, ahsIdealSessions, Expr.eval, Env.get]

private theorem roArm_idealS_core {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {arg mid : Ty pqAtomicSig} (checkAuth : Bool)
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy) (argE : Expr pqAtomicOps Γ arg)
    (condE : Expr pqAtomicOps (.prod authM5ShadowStTy arg :: Γ) .bool)
    (stepC : Comp pqAtomicOps I (.prod authM5ShadowStTy arg :: Γ) mid)
    (retE : Expr pqAtomicOps (mid :: .prod authM5ShadowStTy arg :: Γ)
      (.prod AuthCoreK.authRespAtomicTy authM5ShadowStTy)) (ρ : Env Γ)
    {p : AuthCoreK.authRespAtomicTy.denote × authM5ShadowStTy.denote}
    (hp : p ∈ support ((Comp.bind (.ret (.pair msE argE))
      (if checkAuth then
        .ite condE (.ret (.pair AuthCoreK.aNoneAtomicE (.fst .v0))) (.bind stepC (.ret retE))
       else .bind stepC (.ret retE))).eval ρ))
    (hRet : ∀ u, m5ShadowIdealS (retE.eval (.cons u (.cons (msE.eval ρ, argE.eval ρ) ρ))).2 =
      m5ShadowIdealS (msE.eval ρ)) :
    m5ShadowIdealS p.2 = m5ShadowIdealS (msE.eval ρ) := by
  have hBody : ∀ q ∈ support ((Comp.bind stepC (.ret retE)).eval (.cons (msE.eval ρ, argE.eval ρ) ρ)),
      m5ShadowIdealS q.2 = m5ShadowIdealS (msE.eval ρ) := by
    intro q hq
    simp only [Comp.eval, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hq
    rcases hq with ⟨_, _, rfl⟩
    exact hRet _
  cases checkAuth
  · exact hBody p (by simpa only [Bool.false_eq_true, ↓reduceIte, Comp.eval, pure_bind, Expr.eval] using hp)
  · simp only [↓reduceIte, Comp.eval, pure_bind, Expr.eval] at hp
    split_ifs at hp
    · rw [support_pure, Set.mem_singleton_iff] at hp
      subst hp
      rfl
    · exact hBody p hp

attribute [local irreducible] AuthCoreK.roShadowStepC AuthCoreK.roRootShadowStepC in
theorem roM5ShadowArmC_idealS {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (checkAuth : Bool) (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy) (secE : Expr pqAtomicOps Γ (PB 192))
    (ρ : Env Γ) {p : AuthCoreK.authRespAtomicTy.denote × authM5ShadowStTy.denote}
    (hp : p ∈ support ((roM5ShadowArmC A checkAuth cap msE secE).eval ρ)) :
    m5ShadowIdealS p.2 = m5ShadowIdealS (msE.eval ρ) := by
  unfold roM5ShadowArmC at hp
  exact roArm_idealS_core checkAuth msE secE _ _ _ ρ hp (fun _ => m5SetRoCacheE_idealS _ _ _)

attribute [local irreducible] AuthCoreK.roShadowStepC AuthCoreK.roRootShadowStepC in
theorem roRootM5ShadowArmC_idealS {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (checkAuth : Bool) (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy)
    (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32)))
    (ρ : Env Γ) {p : AuthCoreK.authRespAtomicTy.denote × authM5ShadowStTy.denote}
    (hp : p ∈ support ((roRootM5ShadowArmC A checkAuth cap msE inpE).eval ρ)) :
    m5ShadowIdealS p.2 = m5ShadowIdealS (msE.eval ρ) := by
  unfold roRootM5ShadowArmC at hp
  exact roArm_idealS_core checkAuth msE inpE _ _ _ ρ hp (fun _ => m5SetRootRoCacheE_idealS _ _ _)

attribute [local irreducible] AuthCoreK.syncRoBothC in
set_option linter.constructorNameAsVariable false in
theorem syncM5ShadowRespC_idealS {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (rsmE : Expr pqAtomicOps Γ (.prod AuthCoreK.authRespAtomicTy authM5AtomicTy))
    (roE : Expr pqAtomicOps Γ AuthCoreK.roBothAvlTy) (ρ : Env Γ)
    {outA : AuthCoreK.authRespAtomicTy.denote} {outS : authM5ShadowStTy.denote}
    (hp : (outA, outS) ∈ support ((syncM5ShadowRespC (I := I) cap rsmE roE).eval ρ)) :
    m5ShadowIdealS outS = m5AtomicIdealS (rsmE.eval ρ).2 := by
  unfold syncM5ShadowRespC at hp
  exact supp_ret_bind_ret_eq (P := fun q => m5ShadowIdealS q.2 = m5AtomicIdealS (rsmE.eval ρ).2) hp
    fun _ _ => rfl

/-- `prepareAuthM5RecvKC` preserves `m5IdealS` inside both `pmrHstDec` and `pmrTag`. -/
theorem prepareAuthM5RecvKC_idealS_pair (checkAuth : Bool) (S : Setup) (K_on : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT} (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ) :
    ∀ p? ∈ support ((prepareAuthM5RecvKC checkAuth S K_on opk mst x (Δ := Δ)).eval ρ),
      match p? with
      | none => True
      | some p =>
        p.2.2.2.2.2.2.2.2.2.2.1.2.2.2 = m5IdealS ((v mst).eval ρ) ∧
        recvTagIdealS p.2.2.2.2.2.2.2.2.2.2.2 = m5IdealS ((v mst).eval ρ) := by
  unfold prepareAuthM5RecvKC
  supp_walk

theorem prepareAuthM5RecvKC_idealS (checkAuth : Bool) (S : Setup) (K_on : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT} (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (env : Env Δ) {p : preparedM5RecvTy.denote}
    (hp : some p ∈ support ((prepareAuthM5RecvKC checkAuth S K_on opk mst x (Δ := Δ)).eval env)) :
    recvTagIdealS p.2.2.2.2.2.2.2.2.2.2.2 = m5IdealS ((v mst).eval env) :=
  (prepareAuthM5RecvKC_idealS_pair checkAuth S K_on opk mst x env (some p) hp).2

private theorem m5IdealS_ret_ahsUpd {Γ : List PT} {a : PT} (rE : Expr pqxdhOps Γ a)
    (hstE : Expr pqxdhOps Γ authHybridStateTy) (bE : Expr pqxdhOps Γ authStateTy)
    (tailE : Expr pqxdhOps Γ (.prod idealRootCacheTy m5MkSaltCacheTy)) (ρ : Env Γ) :
    m5IdealS ((Expr.pair rE (Expr.pair (ahsUpd hstE (base := bE)) tailE)).eval ρ).2 =
      (hstE.eval ρ).2.2.2 := rfl

theorem finishAuthM5RecvKC_idealS (checkAuth : Bool) (S : Setup) (K_on : ℕ)
    {Γ₁ Δ : List PT} (tag : Var Γ₁ recvFinishTagTy)
    (schedRes : Expr pqxdhOps Δ m5RecvSchedResTy) [Ext Γ₁ Δ] (env : Env Δ)
    {r : RSM5.denote}
    (hr : r ∈ support ((finishAuthM5RecvKC checkAuth S K_on tag schedRes (Δ := Δ)).eval env)) :
    m5IdealS r.2 = recvTagIdealS ((v tag).eval env) := by
  revert r hr
  unfold finishAuthM5RecvKC
  iterate 6
    apply supp_letV_any
    intro _
  apply supp_caseSumV
  on_goal 1 =>
    intro t ht
    simp only [v, Expr.eval, ext_step_wk, get_cons_succ] at ht
    rw [show recvTagIdealS ((v tag).eval env) = t.2.2.2.2.2.2.2.2.2 by
      simp only [v, Expr.eval, ht, recvTagIdealS]]
    iterate 6
      apply supp_letV_any
      intro _
  on_goal 2 =>
    intro t ht
    simp only [v, Expr.eval, ext_step_wk, get_cons_succ] at ht
    rw [show recvTagIdealS ((v tag).eval env) = t.2.2.2.2.2.2.2.2 by
      simp only [v, Expr.eval, ht, recvTagIdealS]]
    iterate 5
      apply supp_letV_any
      intro _
  all_goals
    apply supp_letV_eq
    intro hstDec hhstDec
    simp only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_zero, get_cons_succ] at hhstDec
    supp_walk_any
    all_goals
      rw [m5IdealS_ret_ahsUpd, hhstDec]
      rfl

/-- Generic 12-arm M5 `dispatchAuthQ` elimination-lifting combinator: discharges all 5 base arms
    (`initPrin`, `corruptIK`, `genSPK`, `genOPK`, `registerKey`) from a single polymorphic base-arm
    obligation, plus the `send`, `recv`, `ro`, `roRoot`, and `revealDh` arms. -/
theorem dispatchAuthQ_m5_elim_lift
    {ι₁ ι₂ : Type} {T₁ : OracleSpec.{0, 0} ι₁} {T₂ : OracleSpec.{0, 0} ι₂}
    {I : Iface pqAtomicSig T₁} (φ : QueryImpl T₁ (OracleComp T₂))
    {S : Setup} {Γ₁ Γ₂ : List (Ty pqAtomicSig)} {out₁ out₂ : Ty pqAtomicSig}
    (f : out₂.denote → out₁.denote) (checkAuth : Bool) (K_on : ℕ)
    {qE₁ : Expr pqAtomicOps Γ₁ authQueryAtomicTy}
    {qE₂ : Expr pqAtomicOps Γ₂ authQueryAtomicTy}
    {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂} (t : AuthQuery S)
    (hQ₁ : qE₁.eval ρ₁ = (authCodec S).qenc t)
    (hQ₂ : qE₂.eval ρ₂ = (authCodec S).qenc t)
    (baseH : ∀ {arg : PT},
      (∀ {Γa Γb Δ : List PT} [Ext Γa Δ] [Ext Γb Δ],
        Var Γa authM5StateTy → Var Γb arg → Comp pqxdhOps pqPrimIface Δ RSM5) →
      Comp pqAtomicOps I (embedTy arg :: Γ₁) out₁)
    (baseO : ∀ {arg : PT},
      (∀ {Γa Γb Δ : List PT} [Ext Γa Δ] [Ext Γb Δ],
        Var Γa authM5StateTy → Var Γb arg → Comp pqxdhOps pqPrimIface Δ RSM5) →
      Comp pqAtomicOps I (embedTy arg :: Γ₂) out₂)
    (sendH : Bool → Comp pqAtomicOps I (authSendQAtomicTy :: Γ₁) out₁)
    (sendO : Bool → Comp pqAtomicOps I (authSendQAtomicTy :: Γ₂) out₂)
    (recvH : Bool → Comp pqAtomicOps I (authRecvQAtomicTy :: Γ₁) out₁)
    (recvO : Bool → Comp pqAtomicOps I (authRecvQAtomicTy :: Γ₂) out₂)
    {roH : Comp pqAtomicOps I (PB 192 :: Γ₁) out₁}
    {roO : Comp pqAtomicOps I (PB 192 :: Γ₂) out₂}
    {roRootH : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: Γ₁) out₁}
    {roRootO : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: Γ₂) out₂}
    {revH : Comp pqAtomicOps I (.unit :: Γ₁) out₁}
    {revO : Comp pqAtomicOps I (.unit :: Γ₂) out₂}
    (hBase : ∀ {arg : PT}
      (step : ∀ {Γa Γb Δ : List PT} [Ext Γa Δ] [Ext Γb Δ],
        Var Γa authM5StateTy → Var Γb arg → Comp pqxdhOps pqPrimIface Δ RSM5),
      (∀ (mv : authM5StateTy.denote) (a : arg.denote),
        ∀ res ∈ support ((step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
            (.zero : Var [authM5StateTy, .prod authM5StateTy arg] _)
            (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] _)).eval
          (.cons a (.cons mv (.cons (mv, a) .nil)))),
          m5IdealS res.2 = m5IdealS mv) →
      ∀ (xv : (embedTy arg).denote),
        simulateQ φ ((baseH step).eval (.cons xv ρ₁)) =
          f <$> simulateQ φ ((baseO step).eval (.cons xv ρ₂)))
    (hSend : ∀ (opk : Bool) (xv : authSendQAtomicTy.denote),
      simulateQ φ ((sendH opk).eval (.cons xv ρ₁)) =
        f <$> simulateQ φ ((sendO opk).eval (.cons xv ρ₂)))
    (hRecv : ∀ (opk : Bool) (xv : authRecvQAtomicTy.denote),
      simulateQ φ ((recvH opk).eval (.cons xv ρ₁)) =
        f <$> simulateQ φ ((recvO opk).eval (.cons xv ρ₂)))
    (hRo : ∀ (sec : (PB 192).denote),
      simulateQ φ (roH.eval (.cons sec ρ₁)) = f <$> simulateQ φ (roO.eval (.cons sec ρ₂)))
    (hRoRoot : ∀ (inp : (Ty.prod (PB 32) (PB 32)).denote),
      simulateQ φ (roRootH.eval (.cons inp ρ₁)) = f <$> simulateQ φ (roRootO.eval (.cons inp ρ₂)))
    (hRev : simulateQ φ (revH.eval (.cons () ρ₁)) = f <$> simulateQ φ (revO.eval (.cons () ρ₂))) :
    simulateQ φ ((dispatchAuthQ qE₁
        (baseH (fun mst u => m5InitPrin1KeyB checkAuth K_on mst u))
        (baseH (fun mst u => m5CorruptB checkAuth K_on mst u))
        (baseH (fun mst x => m5GenSpkB checkAuth K_on mst x))
        (baseH (fun mst x => m5GenOpkB checkAuth K_on mst x))
        (sendH true) (sendH false) (recvH true) (recvH false)
        roH roRootH revH
        (baseH (fun mst sk => m5RegisterB checkAuth mst sk))).eval ρ₁) =
      f <$> simulateQ φ ((dispatchAuthQ qE₂
        (baseO (fun mst u => m5InitPrin1KeyB checkAuth K_on mst u))
        (baseO (fun mst u => m5CorruptB checkAuth K_on mst u))
        (baseO (fun mst x => m5GenSpkB checkAuth K_on mst x))
        (baseO (fun mst x => m5GenOpkB checkAuth K_on mst x))
        (sendO true) (sendO false) (recvO true) (recvO false)
        roO roRootO revO
        (baseO (fun mst sk => m5RegisterB checkAuth mst sk))).eval ρ₂) := by
  rw [dispatchAuthQ_eval_qenc qE₁ ρ₁ t hQ₁, dispatchAuthQ_eval_qenc qE₂ ρ₂ t hQ₂]
  cases t with
  | initPrin _ =>
    exact hBase _ (fun _ _ _ hr => m5InitPrin1KeyB_idealS checkAuth K_on _ _ _ hr) _
  | corruptIK _ =>
    exact hBase _ (fun _ _ _ hr => m5CorruptB_idealS checkAuth K_on _ _ _ hr) _
  | genSPK _ _ =>
    exact hBase _ (fun _ _ _ hr => m5GenSpkB_idealS checkAuth K_on _ _ _ hr) _
  | genOPK _ _ _ =>
    exact hBase _ (fun _ _ _ hr => m5GenOpkB_idealS checkAuth K_on _ _ _ hr) _
  | sendOPK _ _ _ _ _ => exact hSend true _
  | sendNoOPK _ _ _ _ _ => exact hSend false _
  | recvOPK _ _ _ _ => exact hRecv true _
  | recvNoOPK _ _ _ _ => exact hRecv false _
  | roQuery sec => exact hRo sec
  | roRootQuery rk dh => exact hRoRoot (rk, dh)
  | revealDhSecrets => exact hRev
  | registerKey _ =>
    exact hBase _ (fun _ _ _ hr => m5RegisterB_idealS checkAuth _ _ _ hr) _

theorem liftM5PrimChal1_eval {C : _root_.SignalPqxdh.LegacyCosted.ChallengerOracle}
    {A : AtomicIface (PrimBaseSpec + C.spec)}
    (tl : TagLift (_root_.SignalPqxdh.LegacyCosted.pqChalIface C) A)
    (hZero : ∀ g, tl.unsupportedW g = 0)
    {a r : PT} (c : Comp pqxdhOps pqPrimIface [a] r) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) :
    (liftM5PrimChal1 tl c e).eval ρ =
      embedVal r <$> _root_.SignalPqxdh.Security.FgGapDh.embedPrim (spec := C.spec)
        (c.eval (.cons (projVal a (e.eval ρ)) .nil)) :=
  AuthM5KBaseSim.liftM5PrimChal1_eval tl hZero c e ρ

theorem mapComp_tlPrfMk_eval {Γ : List PT} {r : PT}
    (c : Comp pqxdhOps pqPrfMkIface Γ r)
    (hQ : c.queries tlPrfMk.unsupportedW (fun _ => 0) = 0) (ρ : Env Γ) :
    (mapComp tlPrfMk c).eval (embedEnv ρ) =
      (embedVal r <$> c.eval ρ :
        OracleComp (PrimBaseSpec + _root_.SignalPqxdh.Costed.msgKeyPrfOracle.spec)
          (embedTy r).denote) :=
  mapComp_eval tlPrfMk c hQ ρ

theorem liftM5PrimChal1_tlPrfMk_eval {a r : PT} (c : Comp pqxdhOps pqPrimIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) :
    (liftM5PrimChal1 tlPrfMk c e).eval ρ =
      (embedVal r <$> _root_.SignalPqxdh.Security.FgGapDh.embedPrim
        (spec := _root_.SignalPqxdh.Costed.msgKeyPrfOracle.spec)
        (c.eval (.cons (projVal a (e.eval ρ)) .nil)) :
        OracleComp (PrimBaseSpec + _root_.SignalPqxdh.Costed.msgKeyPrfOracle.spec)
          (embedTy r).denote) :=
  liftM5PrimChal1_eval tlPrfMk tlPrfMk_unsup c e ρ

theorem bind_congr_eq {ι : Type} {S : OracleSpec ι} {α β : Type}
    {m₁ m₂ : OracleComp S α} {k₁ k₂ : α → OracleComp S β}
    (hm : m₁ = m₂) (hk : ∀ a ∈ support m₁, k₁ a = k₂ a) :
    (m₁ >>= k₁) = (m₂ >>= k₂) := by
  subst hm
  exact bind_congr_support m₁ k₁ k₂ hk

theorem bind_congr_map_eq {ι : Type} {S : OracleSpec ι} {α α' β : Type}
    {m₁ : OracleComp S α'} {m₂ : OracleComp S α} {f : α → α'}
    {k₁ : α' → OracleComp S β} {k₂ : α → OracleComp S β}
    (hm : m₁ = f <$> m₂) (hk : ∀ a ∈ support m₂, k₁ (f a) = k₂ a) :
    (m₁ >>= k₁) = (m₂ >>= k₂) := by
  rw [hm, bind_map_left]
  exact bind_congr_support m₂ _ _ hk

theorem mem_support_embedPrim {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    (m : OracleComp _root_.SignalPqxdh.PrimBaseSpec α) {y : α}
    (hy : y ∈ support (_root_.SignalPqxdh.Security.FgGapDh.embedPrim (spec := spec) m)) :
    y ∈ support m :=
  AuthM5KBaseHRefine.mem_support_embedPrim m hy

/-! ### Shared Cross-Context Congruence Lemmas via `ceAuto` -/

attribute [local irreducible] firstMsgADE

private theorem buildSecretsE_eval_eq {Γ1 Γ2 : List PT} {ρ1 : Env Γ1} {ρ2 : Env Γ2}
    {d11 d21 d31 ss1 : Expr pqxdhOps Γ1 (B 32)} {d41 : Expr pqxdhOps Γ1 (.opt (B 32))}
    {d12 d22 d32 ss2 : Expr pqxdhOps Γ2 (B 32)} {d42 : Expr pqxdhOps Γ2 (.opt (B 32))}
    (h1 : d11.eval ρ1 = d12.eval ρ2) (h2 : d21.eval ρ1 = d22.eval ρ2)
    (h3 : d31.eval ρ1 = d32.eval ρ2) (h4 : d41.eval ρ1 = d42.eval ρ2)
    (h5 : ss1.eval ρ1 = ss2.eval ρ2) :
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.buildSecretsE d11 d21 d31 d41 ss1).eval ρ1 =
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.buildSecretsE d12 d22 d32 d42 ss2).eval ρ2 := by
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.buildSecretsE,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet2,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eCaseOpt,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.catB,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.widenB,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.litB,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v,
    Expr.eval, ext_step_wk, ext_refl_wk, get_cons_zero, get_cons_succ]
  rw [h1, h2, h3, h4, h5]

private theorem optU32Eq_eval_eq {Γ1 Γ2 : List PT} {ρ1 : Env Γ1} {ρ2 : Env Γ2}
    {a1 b1 : Expr pqxdhOps Γ1 (.opt U32)}
    {a2 b2 : Expr pqxdhOps Γ2 (.opt U32)}
    (ha : a1.eval ρ1 = a2.eval ρ2) (hb : b1.eval ρ1 = b2.eval ρ2) :
    (optU32Eq a1 b1).eval ρ1 = (optU32Eq a2 b2).eval ρ2 := by
  let f : (Ty.opt U32).denote → (Ty.opt U32).denote → _ :=
    fun a b => (optU32Eq (.var .zero) (.var (.succ .zero))).eval (.cons a (.cons b .nil))
  change f (a1.eval ρ1) (b1.eval ρ1) = f (a2.eval ρ2) (b2.eval ρ2)
  rw [ha, hb]

section M5CrossCtx

variable {S : Setup} {K K_on K_ro : ℕ} {checkAuth opk : Bool}
  {Δ' Δ Γ₁' Γ₁ Γ₂' Γ₂ Γ₃' Γ₃ Γ₄' Γ₄ Γ₅' Γ₅ : List PT} {ρ' : Env Δ'} {ρ : Env Δ}

set_option maxHeartbeats 800000 in
theorem prepareAuthM5SendKC_ce
    {idAead' : Expr pqxdhOps Δ' .bool} {idAead : Expr pqxdhOps Δ .bool}
    {mst' : Var Γ₁' authM5StateTy} {mst : Var Γ₁ authM5StateTy}
    {x' : Var Γ₂' sendQTy} {x : Var Γ₂ sendQTy}
    [Ext Γ₁' Δ'] [Ext Γ₁ Δ] [Ext Γ₂' Δ'] [Ext Γ₂ Δ]
    (hid : idAead'.eval ρ' = idAead.eval ρ)
    (hmst : ρ'.get (Ext.wk mst') = ρ.get (Ext.wk mst))
    (hx : ρ'.get (Ext.wk x') = ρ.get (Ext.wk x)) :
    (prepareAuthM5SendKC checkAuth S K_on K_ro opk idAead' mst' x').eval ρ' =
      (prepareAuthM5SendKC checkAuth S K_on K_ro opk idAead mst x).eval ρ := by
  cases checkAuth
  all_goals
    unfold prepareAuthM5SendKC
    simp only [Bool.false_eq_true, ↓reduceIte, id_eq]
    ceAutoG [findHonestC_ce, koskBundleOkC_ce, resolveSigPkC_ce, checkBundleProvenanceExactC_ce,
      checkBundleSpkHonIdealC_ce, hkdfRoC_ce, rootRoC_ce, buildSecretsE_eval_eq]

set_option maxHeartbeats 800000 in
theorem prepareAuthM5RecvKC_ce
    {mst' : Var Γ₁' authM5StateTy} {mst : Var Γ₁ authM5StateTy}
    {x' : Var Γ₂' recvQTy} {x : Var Γ₂ recvQTy}
    [Ext Γ₁' Δ'] [Ext Γ₁ Δ] [Ext Γ₂' Δ'] [Ext Γ₂ Δ]
    (hmst : ρ'.get (Ext.wk mst') = ρ.get (Ext.wk mst))
    (hx : ρ'.get (Ext.wk x') = ρ.get (Ext.wk x)) :
    (prepareAuthM5RecvKC checkAuth S K_on opk mst' x').eval ρ' =
      (prepareAuthM5RecvKC checkAuth S K_on opk mst x).eval ρ := by
  cases checkAuth
  all_goals
    unfold prepareAuthM5RecvKC
    simp only [Bool.false_eq_true, ↓reduceIte, id_eq]
    ceAutoG [koskSenderOkC_ce, findHonestC_ce, matchIdealAuthHandshakeC_ce,
      buildSecretsE_eval_eq, firstMsgADE_eval_eq, optU32Eq_eval_eq]

set_option maxHeartbeats 600000 in
theorem finishAuthM5RecvKC_ce
    {tag' : Var Γ₁' recvFinishTagTy} {tag : Var Γ₁ recvFinishTagTy}
    [Ext Γ₁' Δ'] [Ext Γ₁ Δ]
    {sr' : Expr pqxdhOps Δ' m5RecvSchedResTy} {sr : Expr pqxdhOps Δ m5RecvSchedResTy}
    (htag : ρ'.get (Ext.wk tag') = ρ.get (Ext.wk tag)) (hsr : sr'.eval ρ' = sr.eval ρ) :
    (finishAuthM5RecvKC checkAuth S K_on tag' sr').eval ρ' =
      (finishAuthM5RecvKC checkAuth S K_on tag sr).eval ρ := by
  ceAutoG [findHonestC_ce, matchSentOPKC_ce, matchSentNoOPKC_ce]

theorem evalIdealRootCacheKC_ce
    {irc' : Expr pqxdhOps Δ' idealRootCacheTy} {irc : Expr pqxdhOps Δ idealRootCacheTy}
    {sid' : Expr pqxdhOps Δ' sessionIdTy} {sid : Expr pqxdhOps Δ sessionIdTy}
    {dhR' : Expr pqxdhOps Δ' (B 32)} {dhR : Expr pqxdhOps Δ (B 32)}
    (h1 : irc'.eval ρ' = irc.eval ρ) (h2 : sid'.eval ρ' = sid.eval ρ)
    (h3 : dhR'.eval ρ' = dhR.eval ρ) :
    (evalIdealRootCacheKC K irc' sid' dhR').eval ρ' =
      (evalIdealRootCacheKC K irc sid dhR).eval ρ := by
  ceAuto []

theorem evalMkSaltCacheKC_ce
    {mkc' : Expr pqxdhOps Δ' m5MkSaltCacheTy} {mkc : Expr pqxdhOps Δ m5MkSaltCacheTy}
    {sid' : Expr pqxdhOps Δ' sessionIdTy} {sid : Expr pqxdhOps Δ sessionIdTy}
    {salt' : Expr pqxdhOps Δ' (B 32)} {salt : Expr pqxdhOps Δ (B 32)}
    (h1 : mkc'.eval ρ' = mkc.eval ρ) (h2 : sid'.eval ρ' = sid.eval ρ)
    (h3 : salt'.eval ρ' = salt.eval ρ) :
    (evalMkSaltCacheKC K mkc' sid' salt').eval ρ' =
      (evalMkSaltCacheKC K mkc sid salt).eval ρ := by
  ceAuto []

theorem evalCorruptedTailKC_ce
    {drKey' : Expr pqxdhOps Δ' drKeyTy} {drKey : Expr pqxdhOps Δ drKeyTy}
    {rk1' ck1_0' : Expr pqxdhOps Δ' (B 32)} {rk1 ck1_0 : Expr pqxdhOps Δ (B 32)}
    {ad' : Expr pqxdhOps Δ' (B 8318)} {ad : Expr pqxdhOps Δ (B 8318)}
    {pqMsg' aeadCt' : Expr pqxdhOps Δ' (B authMaxWireLen)}
    {pqMsg aeadCt : Expr pqxdhOps Δ (B authMaxWireLen)}
    (h1 : drKey'.eval ρ' = drKey.eval ρ) (h2 : rk1'.eval ρ' = rk1.eval ρ)
    (h3 : ck1_0'.eval ρ' = ck1_0.eval ρ) (h4 : ad'.eval ρ' = ad.eval ρ)
    (h5 : pqMsg'.eval ρ' = pqMsg.eval ρ) (h6 : aeadCt'.eval ρ' = aeadCt.eval ρ) :
    (evalCorruptedTailKC drKey' rk1' ck1_0' ad' pqMsg' aeadCt').eval ρ' =
      (evalCorruptedTailKC drKey rk1 ck1_0 ad pqMsg aeadCt).eval ρ := by
  ceAuto []

theorem finishRecvG3_7TailKC_ce
    {drKey' : Expr pqxdhOps Δ' drKeyTy} {drKey : Expr pqxdhOps Δ drKeyTy}
    {rk1' mkSeed' ck11' : Expr pqxdhOps Δ' (B 32)} {rk1 mkSeed ck11 : Expr pqxdhOps Δ (B 32)}
    {ad' : Expr pqxdhOps Δ' (B 8318)} {ad : Expr pqxdhOps Δ (B 8318)}
    {pqMsg' aeadCt' : Expr pqxdhOps Δ' (B authMaxWireLen)}
    {pqMsg aeadCt : Expr pqxdhOps Δ (B authMaxWireLen)}
    {roC' : Expr pqxdhOps Δ' roCacheLegTy} {roC : Expr pqxdhOps Δ roCacheLegTy}
    {rootC' : Expr pqxdhOps Δ' rootRoCacheLegTy} {rootC : Expr pqxdhOps Δ rootRoCacheLegTy}
    {irc' : Expr pqxdhOps Δ' idealRootCacheTy} {irc : Expr pqxdhOps Δ idealRootCacheTy}
    {mkc' : Expr pqxdhOps Δ' m5MkSaltCacheTy} {mkc : Expr pqxdhOps Δ m5MkSaltCacheTy}
    (h1 : drKey'.eval ρ' = drKey.eval ρ) (h2 : rk1'.eval ρ' = rk1.eval ρ)
    (h3 : mkSeed'.eval ρ' = mkSeed.eval ρ) (h4 : ck11'.eval ρ' = ck11.eval ρ)
    (h5 : ad'.eval ρ' = ad.eval ρ) (h6 : pqMsg'.eval ρ' = pqMsg.eval ρ)
    (h7 : aeadCt'.eval ρ' = aeadCt.eval ρ) (h8 : roC'.eval ρ' = roC.eval ρ)
    (h9 : rootC'.eval ρ' = rootC.eval ρ) (h10 : irc'.eval ρ' = irc.eval ρ)
    (h11 : mkc'.eval ρ' = mkc.eval ρ) :
    (finishRecvG3_7TailKC drKey' rk1' mkSeed' ck11' ad' pqMsg' aeadCt' roC' rootC' irc' mkc').eval ρ' =
      (finishRecvG3_7TailKC drKey rk1 mkSeed ck11 ad pqMsg aeadCt roC rootC irc mkc).eval ρ := by
  ceAuto []

theorem evalRecvScheduleG3_7KC_ce
    {mst' : Var Γ₁' authM5StateTy} {mst : Var Γ₁ authM5StateTy}
    {p' : Var Γ₂' preparedM5RecvTy} {p : Var Γ₂ preparedM5RecvTy}
    [Ext Γ₁' Δ'] [Ext Γ₁ Δ] [Ext Γ₂' Δ'] [Ext Γ₂ Δ]
    (hmst : ρ'.get (Ext.wk mst') = ρ.get (Ext.wk mst))
    (hp : ρ'.get (Ext.wk p') = ρ.get (Ext.wk p)) :
    (evalRecvScheduleG3_7KC K_on K_ro mst' p').eval ρ' =
      (evalRecvScheduleG3_7KC K_on K_ro mst p).eval ρ := by
  ceAuto [hkdfRoC_ce, rootRoC_ce, evalIdealRootCacheKC_ce, evalMkSaltCacheKC_ce,
    evalCorruptedTailKC_ce, finishRecvG3_7TailKC_ce]

private theorem evalRecvScheduleMkChalKC_ce
    {idx' : Var Γ₁' .nat} {idx : Var Γ₁ .nat}
    {slots' : Var Γ₂' AuthM5KSend.slotOfSidTy} {slots : Var Γ₂ AuthM5KSend.slotOfSidTy}
    {mst' : Var Γ₃' authM5StateTy} {mst : Var Γ₃ authM5StateTy}
    {p' : Var Γ₄' preparedM5RecvTy} {p : Var Γ₄ preparedM5RecvTy}
    [Ext Γ₁' Δ'] [Ext Γ₁ Δ] [Ext Γ₂' Δ'] [Ext Γ₂ Δ] [Ext Γ₃' Δ'] [Ext Γ₃ Δ] [Ext Γ₄' Δ'] [Ext Γ₄ Δ]
    (h1 : ρ'.get (Ext.wk idx') = ρ.get (Ext.wk idx))
    (h2 : ρ'.get (Ext.wk slots') = ρ.get (Ext.wk slots))
    (h3 : ρ'.get (Ext.wk mst') = ρ.get (Ext.wk mst))
    (h4 : ρ'.get (Ext.wk p') = ρ.get (Ext.wk p)) :
    (evalRecvScheduleMkChalKC K_on K_ro idx' slots' mst' p').eval ρ' =
      (evalRecvScheduleMkChalKC K_on K_ro idx slots mst p).eval ρ := by
  ceAutoG [evalMkSaltCacheKC_ce, evalRecvScheduleG3_7KC_ce]

end M5CrossCtx

attribute [local irreducible] finishAuthM5RecvKC AuthM5KBase.finishAuthM5SendNoPE

/-! ## Section 2: `prfCkSend1KeyKindProgH` Elimination Refinement -/

/-- The raw ideal-session list inside `ckSendShadowStTy`. -/
@[expose, reducible] def ckSendIdealS (s : ckSendShadowStTy.denote) :
    List idealAuthSessionTy.denote :=
  m5AtomicIdealS s.1.2.2.2.2

private theorem finishPreparedSendCkHC_elim (P : Primitives)
    {Γ₁' Γ₂' Γ₃' Γ₄' Δ' Γ₁ Γ₂ Γ₃ Δ : List PT}
    (p' : Var Γ₁' preparedM5SendTy) (p : Var Γ₁ preparedM5SendTy)
    (ckPair' : Var Γ₂' (.prod (B 32) (B 32))) (ckPair : Var Γ₂ (.prod (B 32) (B 32)))
    (mst' : Var Γ₃' authM5StateTy) (mst : Var Γ₃ authM5StateTy) (sh : Var Γ₄' idealShadowTy)
    [Ext Γ₁' Δ'] [Ext Γ₂' Δ'] [Ext Γ₃' Δ'] [Ext Γ₄' Δ'] [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ]
    (env' : Env Δ') (env : Env Δ)
    (hp : env'.get (Ext.wk p') = env.get (Ext.wk p))
    (hck : env'.get (Ext.wk ckPair') = env.get (Ext.wk ckPair))
    (hmst : env'.get (Ext.wk mst') = env.get (Ext.wk mst))
    (hSh : ShElimInv P ((v sh).eval env') (m5IdealS ((v mst).eval env))) :
    simulateQ (primElim0 P) ((finishPreparedSendCkHC p' ckPair' mst' sh (Δ := Δ')).eval env') =
      (fun rsm => (rsm, shOf P (m5IdealS rsm.2))) <$>
        simulateQ (primElim0 P) ((finishPreparedSendCkKC p ckPair mst (Δ := Δ)).eval env) := by
  unfold finishPreparedSendCkHC finishPreparedSendCkKC
  refine simMap_bindV (primElim0 P) _
    (congrArg (simulateQ (primElim0 P)) (ceG_query (by ceAuto []))) fun sp? => ?_
  refine simMap_caseOptV (primElim0 P) _ rfl ?_ fun sp => ?_
  · refine simMap_ret (primElim0 P) _ (Prod.ext (Prod.ext rfl ?_) ?_)
    · exact m5PersistPreparedSendE_ce (by ceAuto []) (by ceAuto [])
    · simp only [Expr.eval, m5IdealS_m5PersistPreparedSendE]
      simpa only [ShElimInv, shOf, v, Expr.eval, ext_step_wk, get_cons_succ] using hSh
  · refine simMap_letV (primElim0 P) _ rfl fun _ =>
      simMap_letV (primElim0 P) _ rfl fun _ =>
      simMap_bindV (primElim0 P) _
        (congrArg (simulateQ (primElim0 P)) (ceG_query (by ceAuto []))) fun _ =>
      simMap_letV (primElim0 P) _
        (firstMsgADE_eval_eq (by ceAuto []) (by ceAuto []) (by ceAuto []) rfl) fun _ =>
      simMap_bindV (primElim0 P) _
        (congrArg (simulateQ (primElim0 P)) (ceG_query (by ceAuto []))) fun _ => ?_
    rw [finishAuthM5SendNoPHC_elim P _ _ _ _ _ _ _ _ _ _ _ _
      (by simpa only [ShElimInv, shOf, hmst, v, Expr.eval, ext_step_wk, get_cons_succ] using hSh)]
    simp only [Comp.eval, simulateQ_pure, map_pure]
    exact congrArg (fun r : RSM5.denote => pure (r, shOf P (m5IdealS r.2)))
      (finishAuthM5SendNoPE_ce (by ceAuto []) (by ceAuto []) (by ceAuto []) rfl rfl rfl rfl rfl
        (by ceAuto []) (by ceAuto []))

private theorem ckSendLegSendHC_elim (P : Primitives) (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    (s : ckSendStTy.denote) (x : sendQTy.denote) :
    simulateQ (primElim0 P)
      ((ckSendLegSendHC S K_on K_ro opk).eval (.cons ((s, x), shOf P (m5IdealS s.2.2.2.2)) .nil)) =
      (fun r => (r, shOf P (m5IdealS r.2.2.2.2.2))) <$>
        simulateQ (primElim0 P) ((ckSendLegSendC S K_on K_ro opk).eval (.cons (s, x) .nil)) := by
  unfold ckSendLegSendHC ckSendLegSendC
  unfold_v
  simp only [Comp.eval, pure_bind, eval_ite_bool, v, Expr.eval, isSomeE, pkbOpkB?, aNone,
    ext_step_wk, ext_refl_wk, get_cons_zero, get_cons_succ]
  refine sim_ite_map _ _ _ _ _ _ _ (by simp only [simulateQ_pure, map_pure]) ?_
  simp only [simulateQ_bind, map_bind]
  rw [prepareAuthM5SendHC_elim P true S K_on K_ro]
  refine bind_congr_eq (congrArg (simulateQ (primElim0 P)) (prepareAuthM5SendKC_ce rfl rfl rfl))
    fun p? _ => ?_
  cases p? with
  | none => simp only [simulateQ_pure, map_pure]
  | some _ =>
    simp only [simulateQ_bind, map_bind]
    refine bind_congr_eq (congrArg (simulateQ (primElim0 P)) (by ceAutoG []))
      fun _ _ => ?_
    simp only [simulateQ_pure, map_pure]
    exact bind_congr_map_eq
      (finishPreparedSendCkHC_elim P _ _ _ _ _ _ _ _ _ rfl rfl rfl
        (by simp only [ShElimInv, shOf, v, Expr.eval, ext_step_wk, ext_refl_wk,
          get_cons_zero, get_cons_succ]))
      fun _ _ => rfl

private theorem ckSendLegRecvHC_elim (P : Primitives) (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    (mst : authM5StateTy.denote) (x : recvQTy.denote) :
    simulateQ (primElim0 P)
      ((ckSendLegRecvHC S K_on K_ro opk).eval (.cons ((mst, x), shOf P (m5IdealS mst)) .nil)) =
      (fun r => (r, shOf P (m5IdealS r.2))) <$>
        simulateQ (primElim0 P) ((ckSendLegRecvC S K_on K_ro opk).eval (.cons (mst, x) .nil)) := by
  unfold ckSendLegRecvHC ckSendLegRecvC
  unfold_v
  simp only [Comp.eval, pure_bind, Expr.eval, aNone, simulateQ_bind, map_bind,
    v, ext_step_wk, ext_refl_wk, get_cons_zero, get_cons_succ]
  rw [prepareAuthM5RecvHC_elim P true S K_on opk (Var.zero : Var [authM5StateTy, _] _)
    (Var.zero : Var [recvQTy, authM5StateTy, _] _)
    (Var.zero : Var [idealShadowTy, recvQTy, authM5StateTy, _] _) _
    (by simp only [ShElimInv, shOf, v, Expr.eval, ext_step_wk, ext_refl_wk,
      get_cons_zero, get_cons_succ])]
  refine bind_congr_eq (congrArg (simulateQ (primElim0 P)) (prepareAuthM5RecvKC_ce rfl rfl))
    fun p? hp? => ?_
  cases p? with
  | none => simp only [simulateQ_pure, map_pure]
  | some p =>
    have hTag := prepareAuthM5RecvKC_idealS true S K_on opk (Var.zero : Var [authM5StateTy, _] _)
      (Var.zero : Var [recvQTy, authM5StateTy, _] _) _ (mem_support_simulateQ _ _ hp?)
    simp only [simulateQ_bind, map_bind]
    refine bind_congr_eq (congrArg (simulateQ (primElim0 P)) (evalRecvScheduleG3_7KC_ce rfl rfl))
      fun _ _ => ?_
    rw [map_eq_bind_pure_comp]
    refine bind_congr_eq (congrArg (simulateQ (primElim0 P)) (finishAuthM5RecvKC_ce (by simp) rfl))
      fun r hr => ?_
    have hR := finishAuthM5RecvKC_idealS true S K_on _ _ _ (mem_support_simulateQ _ _ hr)
    simp only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_zero, get_cons_succ] at hTag hR
    simp only [simulateQ_pure, Function.comp_apply, hR, hTag]

attribute [local irreducible] syncCkSendShadowRespC syncMkSendShadowRespC
  AuthM5KBase.syncM5ShadowRespC AuthCoreK.syncRoBothC roM5ShadowArmC roRootM5ShadowArmC
  ckSendLegSendHC ckSendLegSendC ckSendLegRecvHC ckSendLegRecvC

private theorem ckSendKindHandleCH_step (P : Primitives) (S : Setup) (F : AuthKindFuels)
    (sR : ckSendShadowStTy.denote) (t : AuthQuery S) :
    simulateQ (primElim0 P)
      ((ckSendKindHandleCH S F).eval
        (.cons (sR, embedVal idealShadowTy (shOf P (ckSendIdealS sR)))
          (.cons ((authCodec S).qenc t) .nil))) =
    Prod.map id (fun s' => (s', embedVal idealShadowTy (shOf P (ckSendIdealS s')))) <$>
      simulateQ (primElim0 P)
        ((ckSendKindHandleC S F).eval (.cons sR (.cons ((authCodec S).qenc t) .nil))) := by
  unfold ckSendKindHandleCH ckSendKindHandleC
  refine dispatchAuthQ_m5_elim_lift (primElim0 P) _ true F.K_on t rfl rfl
    (fun step => AuthShadowWrapH.shadowArmC (sh := shA) (ckSendBaseArmC S step))
    (fun step => ckSendBaseArmC S step)
    (ckSendArm_sendH S F) (ckSendArm_send S F)
    (ckSendArm_recvH S F) (ckSendArm_recv S F) ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ step hPres xv
    unfold ckSendBaseArmC
    exact m5BaseArm_comp1_shadow_elim_lift P ckSendIdealS step (ckAtomMstE (.fst .v1))
      xv sR _ hPres rfl (fun _ => rfl)
  · intro opk xv
    unfold ckSendArm_sendH ckSendArm_send
    refine shadowBindC_liftM5Comp1_elim tlAuthPrim tlAuthPrim_unsup (primElim0 P) P ckSendIdealS
      (resL := .prod authRespTy ckSendStTy)
      (fun r => r.2.2.2.2.2) (fun u => u.2.2.2.2.2) xv sR _ rfl
      (fun _ => congrArg m5IdealS (projVal_embedVal_m5 _)) ?_
      (fun u _ _ hq => by
        have hq' := mem_support_simulateQ (primElim0 P) _ hq
        unfold syncCkSendShadowRespC at hq'
        exact supp_ret_bind_ret_eq (P := fun q => ckSendIdealS q.2 = m5AtomicIdealS u.2.2.2.2.2) hq'
          fun _ _ => rfl)
    dsimp only [Expr.eval, Expr.v0, Expr.v1, Env.get, ckSendIdealS, m5AtomicIdealS]
    rw [projVal_pair, ← projVal_ckSendStTy_mst]
    exact ckSendLegSendHC_elim P S F.K_on F.K_ro opk (projVal ckSendStTy sR.1) (projVal sendQTy xv)
  · intro opk xv
    unfold ckSendArm_recvH ckSendArm_recv
    refine shadowBindC_liftM5Comp1_elim tlAuthPrim tlAuthPrim_unsup (primElim0 P) P ckSendIdealS
      (resL := RSM5) Prod.snd Prod.snd xv sR _ rfl
      (fun _ => congrArg m5IdealS (projVal_embedVal_m5 _)) ?_ fun u _ _ hq => ?_
    · dsimp only [ckAtomMstE, Expr.eval, Expr.v0, Expr.v1, Env.get, ckSendIdealS, m5AtomicIdealS]
      rw [projVal_pair]
      exact ckSendLegRecvHC_elim P S F.K_on F.K_ro opk
        (projVal authM5StateTy sR.1.2.2.2.2) (projVal recvQTy xv)
    · have hq' := mem_support_simulateQ (primElim0 P) _ hq
      simp only [Comp.eval, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hq'
      rcases hq' with ⟨⟨_, _⟩, hv, rfl⟩
      exact syncM5ShadowRespC_idealS F.K_cap .v0 (.snd .v2) _ hv
  · exact fun sec => shadowArmC_bind_ret_elim_lift (primElim0 P) P ckSendIdealS _ _ sec sR _
      fun _ hq => by
        have h := roM5ShadowArmC_idealS aiAuthPrim true F.K_cap _ _ _ hq
        dsimp only [ckSendIdealS, m5ShadowIdealS, ckAtomRebuildShadowE, ckAtomSetMstE, ckAtomMstE,
          Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get] at h ⊢
        exact h
  · exact fun inp => shadowArmC_bind_ret_elim_lift (primElim0 P) P ckSendIdealS _ _ inp sR _
      fun _ hq => by
        have h := roRootM5ShadowArmC_idealS aiAuthPrim true F.K_cap _ _ _ hq
        dsimp only [ckSendIdealS, m5ShadowIdealS, ckAtomRebuildShadowE, ckAtomSetMstE, ckAtomMstE,
          Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get] at h ⊢
        exact h
  · exact shadowArmC_ret_snd_elim_lift (primElim0 P) P ckSendIdealS
      (a := .unit) AuthCoreK.aNoneAtomicE () sR _

theorem prfCkSend1KeyKindProgH_forgetSim (P : Primitives) (S : Setup) (b : QueryBudget)
    (x : (Ty.prod (PB 32) (PB 32)).denote) :
    ForgetSimUnderPhi (primElim0 P) (prfCkSend1KeyKindProgH S b) (prfCkSend1KeyKindProg S b)
      Prod.fst (m := 0) (fun _ _ => False) (fun _ => 0) x
      (fun _ s => s.2 = embedVal idealShadowTy (shOf P (ckSendIdealS s.1))) :=
  mkShadowForgetSimPhi tlAuthPrim tlAuthPrim_unsup (primElim0 P) P ckSendIdealS
    (ckSendInitDslK S b.q_total) x
    (by
      unfold ckSendInitDslK
      supp_walk)
    (fun sR t => ckSendKindHandleCH_step P S (AuthKindFuels.ofBudget S b) sR t)

theorem prfCkSend1KeyKindProgH_elim (P : Primitives) (S : Setup) (b : QueryBudget)
    (A : Unit → OracleComp (unifSpec + authSpec S) Bool) (a c : Bytes) :
    simulateQ (primElim0 P) ((prfCkSend1KeyKindProgH S b).eval A (a, c)) =
      simulateQ (primElim0 P) ((prfCkSend1KeyKindProg S b).eval A (a, c)) :=
  (prfCkSend1KeyKindProgH_forgetSim P S b (a, c)).eval_eq (primElim0 P) A (fun _ j => j.elim0)

/-! ## Section 3: `prfMkSend1KeyKindProgH` Elimination Refinement -/

/-- The raw ideal-session list inside `mkSendShadowStTy`. -/
@[expose, reducible] def mkSendIdealS (s : mkSendShadowStTy.denote) :
    List idealAuthSessionTy.denote :=
  m5AtomicIdealS s.1.2.2.2.2

private theorem finishPreparedSendMkChalHC_elim (P : Primitives)
    {Γ₁' Γ₂' Γ₃' Γ₄' Γ₅' Δ' Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (s' : Var Γ₁' mkSendStTy) (s : Var Γ₁ mkSendStTy)
    (p' : Var Γ₂' preparedM5SendTy) (p : Var Γ₂ preparedM5SendTy)
    (mkSeed' : Var Γ₃' (B 32)) (mkSeed : Var Γ₃ (B 32))
    (ck1_1' : Var Γ₄' (B 32)) (ck1_1 : Var Γ₄ (B 32)) (sh : Var Γ₅' idealShadowTy)
    [Ext Γ₁' Δ'] [Ext Γ₂' Δ'] [Ext Γ₃' Δ'] [Ext Γ₄' Δ'] [Ext Γ₅' Δ']
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (env' : Env Δ') (env : Env Δ)
    (hs : env'.get (Ext.wk s') = env.get (Ext.wk s))
    (hp : env'.get (Ext.wk p') = env.get (Ext.wk p))
    (hms : env'.get (Ext.wk mkSeed') = env.get (Ext.wk mkSeed))
    (hck : env'.get (Ext.wk ck1_1') = env.get (Ext.wk ck1_1))
    (hSh : ShElimInv P ((v sh).eval env') (m5IdealS ((v s).eval env).2.2.2.2)) :
    simulateQ (φMkL P) ((finishPreparedSendMkChalHC s' p' mkSeed' ck1_1' sh (Δ := Δ')).eval env') =
      (fun r => (r, shOf P (m5IdealS r.2.2.2.2.2))) <$>
        simulateQ (φMkL P) ((finishPreparedSendMkChalKC s p mkSeed ck1_1 (Δ := Δ)).eval env) := by
  unfold finishPreparedSendMkChalHC finishPreparedSendMkChalKC
  unfold_v
  simp only [Comp.eval, pure_bind, simulateQ_bind, map_bind]
  refine bind_congr_eq (congrArg (simulateQ (φMkL P)) (ceG_liftPrimComp (ceG_query (by
    simp only [v, Expr.eval, ext_step_wk, get_cons_succ, hp]
    rfl)))) fun sp? _ => ?_
  simp only [v, Expr.eval, aNone, ext_step_wk, ext_refl_wk, get_cons_zero, get_cons_succ]
  let sv := env.get (Ext.wk s)
  let pv := env.get (Ext.wk p)
  cases sp? with
  | none =>
    simp only [simulateQ_pure, map_pure]
    refine congrArg pure (Prod.ext (Prod.ext rfl (by
      simp only [hs]
      refine congrArg (fun m => (sv.1, sv.2.1, sv.2.2.1 + 1, sv.2.2.2.1, m)) ?_
      exact m5PersistPreparedSendE_ce (by simp only [Expr.eval, get_cons_zero, get_cons_succ])
        (by simp only [Expr.eval, get_cons_succ, hp]))) ?_)
    dsimp only
    rw [m5IdealS_m5PersistPreparedSendE]
    simpa only [ShElimInv, shOf, v, Expr.eval, ext_step_wk, get_cons_zero, get_cons_succ] using hSh
  | some sp =>
    simp only [simulateQ_bind, map_bind]
    refine bind_congr_eq (congrArg (simulateQ (φMkL P)) (by ceAutoG [])) fun mk _ => ?_
    refine bind_congr_eq (congrArg (simulateQ (φMkL P)) (by
      apply ceG_liftPrimComp
      apply ceG_query
      dsimp only [Expr.eval, get_cons_zero, get_cons_succ]
      simp only [hp]
      refine congrArg (fun a => (mk, a, pv.2.2.2.2.2.2.2.2.2.1)) ?_
      ceAutoG [firstMsgADE_eval_eq])) fun aeadCt _ => ?_
    rw [simulateQ_primElimL_liftPrimComp P, finishAuthM5SendNoPHC_elim P _ _ _ _ _ _ _ _ _ _ _ _
      (by simpa only [ShElimInv, shOf, hs, v, Expr.eval, ext_step_wk,
        get_cons_zero, get_cons_succ] using hSh)]
    simp only [simulateQ_pure, map_pure, embedPrim,
      OracleComp.construct_pure, pure_bind, hs, hp]
    refine congrArg (fun r : RSM5.denote =>
      (pure ((r.1, (sv.1, sv.2.1, sv.2.2.1 + 1,
        if pv.2.2.2.1.2.1 = true then (pv.1, sv.2.2.1) :: sv.2.2.2.1 else sv.2.2.2.1, r.2)),
        shOf P (m5IdealS r.2)) : OracleComp (PrimBaseSpec + msgKeyPrfOracle.spec) _)) ?_
    refine finishAuthM5SendNoPE_ce hp hms hck rfl rfl rfl ?_ rfl
      (by simp only [Expr.eval, get_cons_succ, hp]) rfl
    dsimp only [Expr.eval, get_cons_zero, get_cons_succ]
    ceAutoG [firstMsgADE_eval_eq]

private theorem mkSendLegSendHC_elim (P : Primitives) (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    (s : mkSendStTy.denote) (x : sendQTy.denote) :
    simulateQ (φMkL P)
      ((mkSendLegSendHC S K_on K_ro opk).eval (.cons ((s, x), shOf P (m5IdealS s.2.2.2.2)) .nil)) =
      (fun r => (r, shOf P (m5IdealS r.2.2.2.2.2))) <$>
        simulateQ (φMkL P) ((mkSendLegSendC S K_on K_ro opk).eval (.cons (s, x) .nil)) := by
  unfold mkSendLegSendHC mkSendLegSendC
  unfold_v
  simp only [Comp.eval, pure_bind, eval_ite_bool, v, Expr.eval, isSomeE, pkbOpkB?, aNone,
    ext_step_wk, ext_refl_wk, get_cons_zero, get_cons_succ]
  refine sim_ite_map _ _ _ _ _ _ _ (by simp only [simulateQ_pure, map_pure]) ?_
  simp only [simulateQ_bind, map_bind]
  rw [simulateQ_primElimL_liftPrimComp, simulateQ_primElimL_liftPrimComp,
      prepareAuthM5SendHC_elim P true S K_on K_ro]
  refine bind_congr_eq
    (congrArg (fun c => embedPrim
        (spec := msgKeyPrfOracle.spec) (simulateQ (primElim0 P) c))
      (prepareAuthM5SendKC_ce rfl rfl rfl))
    fun p? _ => ?_
  cases p? with
  | none => simp only [simulateQ_pure, map_pure]
  | some _ =>
    simp only [simulateQ_bind, map_bind]
    refine bind_congr_eq (congrArg (simulateQ (φMkL P)) (by ceAutoG [])) fun _ _ => ?_
    exact finishPreparedSendMkChalHC_elim P _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl
      (by simp only [ShElimInv, shOf, v, Expr.eval, ext_step_wk, ext_refl_wk,
        get_cons_zero, get_cons_succ])

set_option maxHeartbeats 400000 in
private theorem mkSendLegRecvHC_elim (P : Primitives) (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    (s : mkSendStTy.denote) (x : recvQTy.denote) :
    simulateQ (φMkL P)
      ((mkSendLegRecvHC S K_on K_ro opk).eval (.cons ((s, x), shOf P (m5IdealS s.2.2.2.2)) .nil)) =
      (fun r => (r, shOf P (m5IdealS r.2.2.2.2.2))) <$>
        simulateQ (φMkL P) ((mkSendLegRecvC S K_on K_ro opk).eval (.cons (s, x) .nil)) := by
  unfold mkSendLegRecvHC mkSendLegRecvC
  unfold_v
  simp only [Comp.eval, pure_bind, Expr.eval, aNone, simulateQ_bind, map_bind,
    v, ext_step_wk, ext_refl_wk, get_cons_zero, get_cons_succ]
  rw [simulateQ_primElimL_liftPrimComp, simulateQ_primElimL_liftPrimComp,
    prepareAuthM5RecvHC_elim P true S K_on opk _ _ _ _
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
    have hTag := prepareAuthM5RecvKC_idealS true S K_on opk
      (Var.zero : Var [authM5StateTy, _, _, _, _, _, _, _, _] _)
      (Var.zero : Var [recvQTy, _, _] _) _ (mem_support_simulateQ _ _ (mem_support_embedPrim _ hp?))
    simp only [simulateQ_bind, map_bind]
    refine bind_congr_eq (congrArg (simulateQ (φMkL P)) (evalRecvScheduleMkChalKC_ce rfl rfl rfl rfl))
      fun _ _ => ?_
    refine bind_congr_eq
      (congrArg (simulateQ (φMkL P)) (ceG_liftPrimComp (finishAuthM5RecvKC_ce rfl rfl)))
      fun r hr => ?_
    have hR := finishAuthM5RecvKC_idealS true S K_on _ (.var (.succ .zero)) _
      (mem_support_sim_liftPrimComp P _ _ hr)
    simp only [v, Expr.eval, ext_refl_wk, get_cons_zero] at hTag hR
    simp only [simulateQ_pure, map_pure, hR, hTag]

private theorem mkSendArm_legH_elim (P : Primitives) (F : AuthKindFuels) {arg : PT}
    (legH : Comp pqxdhOps pqPrfMkIface
      [.prod (.prod mkSendStTy arg) idealShadowTy]
      (.prod (.prod authRespTy mkSendStTy)
        idealShadowTy))
    (legC : Comp pqxdhOps pqPrfMkIface [.prod mkSendStTy arg]
      (.prod authRespTy mkSendStTy))
    (hLeg : ∀ s x, simulateQ (φMkL P) (legH.eval (.cons ((s, x), shOf P (m5IdealS s.2.2.2.2)) .nil)) =
      (fun r => (r, shOf P (m5IdealS r.2.2.2.2.2))) <$>
        simulateQ (φMkL P) (legC.eval (.cons (s, x) .nil)))
    (xv : (embedTy arg).denote) (sR : mkSendShadowStTy.denote)
    (qv : AuthCoreK.authQueryAtomicTy.denote) :
    simulateQ (φMk P) ((AuthShadowWrapH.shadowBindC
        (liftM5Comp1 tlPrfMk legH (.pair (.pair (.fst .v1) .v0) .v2))
        (syncMkSendShadowRespC F.K_cap .v0 (.snd .v2))).eval
          (.cons xv (.cons (sR, embedVal idealShadowTy (shOf P (mkSendIdealS sR)))
            (.cons qv .nil)))) =
    Prod.map id (fun s' => (s', embedVal idealShadowTy (shOf P (mkSendIdealS s')))) <$>
      simulateQ (φMk P) ((Comp.bind (liftM5Comp1 tlPrfMk legC (.pair (.fst .v1) .v0))
        (syncMkSendShadowRespC F.K_cap .v0 (.snd .v2))).eval (.cons xv (.cons sR (.cons qv .nil)))) := by
  refine shadowBindC_liftM5Comp1_elim tlPrfMk tlPrfMk_unsup (φMk P) P mkSendIdealS (legH := legH)
    (fun r => r.2.2.2.2.2) (fun u => u.2.2.2.2.2) xv sR (.cons qv .nil) rfl
    (fun _ => congrArg m5IdealS (projVal_embedVal_m5 _)) ?_ fun u _ _ hq => ?_
  · dsimp only [φMkL, φMk, Expr.eval, Expr.v0, Expr.v1, Env.get, mkSendIdealS, m5AtomicIdealS]
    rw [projVal_pair, ← projVal_mkSendStTy_mst]
    exact hLeg (projVal mkSendStTy sR.1) (projVal arg xv)
  · have hq' : _ ∈ support ((syncMkSendShadowRespC F.K_cap .v0 (.snd .v2)).eval _) :=
      mem_support_simulateQ (φMk P) _ hq
    unfold syncMkSendShadowRespC at hq'
    exact supp_ret_bind_ret_eq (P := fun q => mkSendIdealS q.2 = m5AtomicIdealS u.2.2.2.2.2) hq'
      fun _ _ => rfl

attribute [local irreducible] mkSendLegSendHC mkSendLegSendC mkSendLegRecvHC mkSendLegRecvC

private theorem mkSendKindHandleCH_step (P : Primitives) (S : Setup) (F : AuthKindFuels)
    (sR : mkSendShadowStTy.denote) (t : AuthQuery S) :
    simulateQ (φMk P)
      ((mkSendKindHandleCH S F).eval
        (.cons (sR, embedVal idealShadowTy (shOf P (mkSendIdealS sR)))
          (.cons ((authCodec S).qenc t) .nil))) =
    Prod.map id (fun s' => (s', embedVal idealShadowTy (shOf P (mkSendIdealS s')))) <$>
      simulateQ (φMk P)
        ((mkSendKindHandleC S F).eval (.cons sR (.cons ((authCodec S).qenc t) .nil))) := by
  unfold mkSendKindHandleCH mkSendKindHandleC
  refine dispatchAuthQ_m5_elim_lift (φMk P) _ true F.K_on t rfl rfl
    (fun step => AuthShadowWrapH.shadowArmC (sh := shA) (mkSendBaseArmC S step))
    (fun step => mkSendBaseArmC S step)
    (mkSendArm_sendH S F) (mkSendArm_send S F)
    (mkSendArm_recvH S F) (mkSendArm_recv S F) ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ step hPres xv
    unfold mkSendBaseArmC
    refine m5BaseArm_primChal1_shadow_elim_lift P mkSendIdealS step (mkAtomMstE (.fst .v1))
      xv sR _ hPres rfl ?_ tlPrfMk tlPrfMk_unsup (φMk P)
    exact fun _ => rfl
  · intro opk xv
    unfold mkSendArm_sendH mkSendArm_send
    exact mkSendArm_legH_elim P F _ _ (mkSendLegSendHC_elim P S F.K_on F.K_ro opk) xv sR _
  · intro opk xv
    unfold mkSendArm_recvH mkSendArm_recv
    exact mkSendArm_legH_elim P F _ _ (mkSendLegRecvHC_elim P S F.K_on F.K_ro opk) xv sR _
  · exact fun sec => shadowArmC_bind_ret_elim_lift (φMk P) P mkSendIdealS _ _ sec sR _
      fun _ hq => by
        have h := roM5ShadowArmC_idealS aiPrfMk true F.K_cap _ _ _ hq
        dsimp only [mkSendIdealS, m5ShadowIdealS, AuthM5KSend.mkAtomRebuildShadowE,
          AuthM5KSend.mkAtomSetMstE, mkAtomMstE, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get] at h ⊢
        exact h
  · exact fun inp => shadowArmC_bind_ret_elim_lift (φMk P) P mkSendIdealS _ _ inp sR _
      fun _ hq => by
        have h := roRootM5ShadowArmC_idealS aiPrfMk true F.K_cap _ _ _ hq
        dsimp only [mkSendIdealS, m5ShadowIdealS, AuthM5KSend.mkAtomRebuildShadowE,
          AuthM5KSend.mkAtomSetMstE, mkAtomMstE, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get] at h ⊢
        exact h
  · exact shadowArmC_ret_snd_elim_lift (φMk P) P mkSendIdealS
      (a := .unit) AuthCoreK.aNoneAtomicE () sR _

theorem prfMkSend1KeyKindProgH_forgetSim (P : Primitives) (S : Setup) (b : QueryBudget) :
    ForgetSimUnderPhi (primElimL prfMsgKeysSpec P) (prfMkSend1KeyKindProgH S b)
      (prfMkSend1KeyKindProg S b) Prod.fst (m := 0) (fun _ _ => False) (fun _ => 0) ()
      (fun _ s => s.2 = embedVal idealShadowTy (shOf P (mkSendIdealS s.1))) :=
  mkShadowForgetSimPhi tlPrfMk tlPrfMk_unsup (φMk P) P mkSendIdealS
    (mkSendInitDslK S b.q_total) ()
    (by
      unfold mkSendInitDslK
      supp_walk)
    (fun sR t => mkSendKindHandleCH_step P S (AuthKindFuels.ofBudget S b) sR t)

theorem prfMkSend1KeyKindProgH_elim (P : Primitives) (S : Setup) (b : QueryBudget)
    (A : Unit → OracleComp (unifSpec + authSpec S) Bool) :
    simulateQ (primElimL prfMsgKeysSpec P) ((prfMkSend1KeyKindProgH S b).eval A ()) =
      simulateQ (primElimL prfMsgKeysSpec P) ((prfMkSend1KeyKindProg S b).eval A ()) :=
  (prfMkSend1KeyKindProgH_forgetSim P S b).eval_eq (primElimL prfMsgKeysSpec P) A
    (fun _ j => j.elim0)

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendHRefine
