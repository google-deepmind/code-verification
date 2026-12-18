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

/-!
# Elimination Refinement for Hoisted `ckSend` and `mkSend` (`AuthM5KSendHRefine`)

Proves `primElim0` / `primElimL` equivalence between the hoisted and unhoisted send-side Audit M5
PRF reductions, plus shared `m5IdealS` preservation and cross-context congruence lemmas reused by
`AuthM5KSlotHRefine`:
- `prfCkSend1KeyKindProgH_elim`
- `prfMkSend1KeyKindProgH_elim`
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendHRefine

open OracleSpec OracleComp
open _root_.SignalPqxdh (AuthQuery Bytes PrimBaseSpec Primitives QueryBudget Setup
  authSpec prfMsgKeysSpec authMaxMsgLen authMaxWireLen)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface pqPrfMkIface)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface msgKeyPrfOracle B)
open _root_.ReductionDsl (Ty Var Expr Comp Env Iface pqAtomicSig pqAtomicOps PB)
open _root_.Computational.Proofs.ReductionDsl.StepSim (bind_congr_support mem_support_simulateQ)
open _root_.Computational.Proofs.ReductionDsl.StepSimUnderPhi (ForgetSimUnderPhi)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  AtomicIface TagLift embedTy embedVal projVal projVal_embedVal embedVal_projVal embedEnv
  mapComp mapComp_eval mapExpr exprRename_eval tlAuthPrim tlPrfMk aiAuthPrim aiPrfMk)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  PT Ext v bindV letV caseOptV caseSumV liftPrimComp eval_liftPrimComp
  samplePrim sampleChal queryPrim isSomeE pkbOpkB? aNone
  idealAuthSessionTy idealShadowTy recvFinishTagTy sendQTy recvQTy sessionIdTy drKeyTy)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfShadowRefine (
  ShElimInv ext_refl_wk get_cons_zero get_cons_succ)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfRecvShadowRefine (
  ext_step_wk)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfSendShadowRefine (shOf)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim (
  primElim0 primElimL)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels liftExpr2)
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
  liftM5Comp1_eval)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH (shA)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseHRefine (
  m5IdealS m5AtomicIdealS m5ShadowIdealS m5IdealS_m5PersistPreparedSendE
  simulateQ_primElimL_embedPrim simulateQ_primElimL_liftPrimComp
  prepareAuthM5SendHC_elim finishAuthM5SendNoPHC_elim prepareAuthM5RecvHC_elim
  shadowInitC_elim_lift shadowFstC_elim_lift shadowArmC_elim_lift shadowBindC_elim_lift)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend (
  ckSendStTy ckSendShadowStTy ckStMk ckStSecb ckStIdx ckStCount ckStChal ckStMst
  ckAtomMstE ckAtomSetMstE ckAtomRebuildShadowE
  sampleCkSendKC finishPreparedSendCkKC ckSendLegSendC ckSendLegRecvC ckSendInitDslK
  ckSendKindInitC syncCkSendShadowRespC ckSendBaseArmC
  ckSendArm_send ckSendArm_recv ckSendArm_roQuery ckSendArm_roRootQuery
  ckSendKindHandleC ckSendKindFinishC prfCkSend1KeyKindProg
  mkSendStTy mkSendShadowStTy mkStMk mkStSecb mkStIdx mkStCount mkStSlots mkStMst
  mkAtomMstE mkAtomSetMstE mkAtomRebuildShadowE
  sampleCkG3_7KC sampleMkSendChalKC evalRecvScheduleMkChalKC
  finishPreparedSendMkChalKC mkSendLegSendC mkSendLegRecvC mkSendInitDslK
  mkSendKindInitC syncMkSendShadowRespC mkSendBaseArmC
  mkSendArm_send mkSendArm_recv mkSendArm_roQuery mkSendArm_roRootQuery
  mkSendKindHandleC mkSendKindFinishC prfMkSend1KeyKindProg)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendH (
  ckSendShadowStHTy finishPreparedSendCkHC ckSendLegSendHC ckSendLegRecvHC
  ckSendArm_sendH ckSendArm_recvH ckSendKindInitCH ckSendKindHandleCH ckSendKindFinishCH
  prfCkSend1KeyKindProgH
  mkSendShadowStHTy finishPreparedSendMkChalHC mkSendLegSendHC mkSendLegRecvHC
  mkSendArm_sendH mkSendArm_recvH mkSendKindInitCH mkSendKindHandleCH mkSendKindFinishCH
  prfMkSend1KeyKindProgH)

local macro "unfold_v" : tactic => `(tactic| (
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseSumV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC))

private abbrev φMkL (P : Primitives) := primElimL msgKeyPrfOracle.spec P
private abbrev φMk (P : Primitives) := primElimL _root_.SignalPqxdh.Costed.msgKeyPrfOracle.spec P
private theorem tlAuthPrim_unsup : ∀ g, tlAuthPrim.unsupportedW g = 0 := fun _ => rfl
private theorem tlPrfMk_unsup : ∀ g, tlPrfMk.unsupportedW g = 0 := fun g => by cases g <;> rfl

private theorem liftExpr2_eval {a b c : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqxdhOps [a, b] c) (arg0 : Expr pqAtomicOps Γ (embedTy a))
    (arg1 : Expr pqAtomicOps Γ (embedTy b)) (ρ : Env Γ) :
    (liftExpr2 e arg0 arg1).eval ρ =
      (mapExpr e : Expr pqAtomicOps [embedTy a, embedTy b] (embedTy c)).eval
        (.cons (arg0.eval ρ) (.cons (arg1.eval ρ) .nil)) := by
  dsimp only [liftExpr2, Expr.eval]
  rw [show (AtomicLift.exprRename Var.succ arg0).eval (.cons (arg1.eval ρ) ρ) = arg0.eval ρ from
    exprRename_eval _ _ _ _ fun _ => rfl]
  exact exprRename_eval _ _ _ _ fun | .zero => rfl | .succ .zero => rfl | .succ (.succ v') => nomatch v'

private theorem m5AtomicIdealS_eq_proj (x : authM5AtomicTy.denote) :
    m5AtomicIdealS x = projVal (.list idealAuthSessionTy) x.1.2.2.2 := rfl
private theorem projVal_embedVal_m5 (x : authM5StateTy.denote) :
    projVal authM5StateTy (embedVal authM5StateTy x) = x := projVal_embedVal authM5StateTy x
private theorem embedVal_ckSendInit (x : (Ty.unit.prod ckSendStTy).denote) :
    (embedVal (Ty.unit.prod ckSendStTy) x).2.2.2.2.2 = embedVal authM5StateTy x.2.2.2.2.2 := rfl
private theorem embedVal_mkSendInit (x : (Ty.unit.prod mkSendStTy).denote) :
    (embedVal (Ty.unit.prod mkSendStTy) x).2.2.2.2.2 = embedVal authM5StateTy x.2.2.2.2.2 := rfl
private theorem embedVal_rsm5_snd (r : RSM5.denote) :
    (embedVal RSM5 r).2 = embedVal authM5StateTy r.2 := rfl
private theorem projVal_prod (a b : PT) (p : (embedTy (.prod a b)).denote) :
    projVal (.prod a b) p = (projVal a p.1, projVal b p.2) := rfl

private theorem supp_ret {Γ : List PT} {t : PT} {e : Expr pqxdhOps Γ t} {ρ : Env Γ} {P : t.denote → Prop}
    (h : P (e.eval ρ)) : ∀ x ∈ support ((Comp.ret (I := pqPrimIface) e).eval ρ), P x := fun x hx => by
  simp only [Comp.eval, support_pure, Set.mem_singleton_iff] at hx; exact hx ▸ h

private theorem supp_letV {Γ : List PT} {a t : PT} {e : Expr pqxdhOps Γ a}
    {k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) t} {ρ : Env Γ} {P : t.denote → Prop}
    (h : ∀ x ∈ support ((k .zero).eval (.cons (e.eval ρ) ρ)), P x) :
    ∀ x ∈ support ((letV e k).eval ρ), P x := fun x hx =>
  h x (by simpa only [letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.eval, pure_bind] using hx)

private theorem supp_bind_any {Γ : List PT} {a t : PT} {c : Comp pqxdhOps pqPrimIface Γ a}
    {k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) t} {ρ : Env Γ} {P : t.denote → Prop}
    (h : ∀ u, ∀ x ∈ support ((k .zero).eval (.cons u ρ)), P x) :
    ∀ x ∈ support ((bindV c k).eval ρ), P x := fun x hx => by
  simp only [bindV, Comp.eval, mem_support_bind_iff] at hx; rcases hx with ⟨u, _, hxu⟩; exact h u x hxu

private theorem supp_ite {Γ : List PT} {t : PT} {b : Expr pqxdhOps Γ .bool}
    {c₁ c₂ : Comp pqxdhOps pqPrimIface Γ t} {ρ : Env Γ} {P : t.denote → Prop}
    (h₁ : ∀ x ∈ support (c₁.eval ρ), P x) (h₂ : ∀ x ∈ support (c₂.eval ρ), P x) :
    ∀ x ∈ support ((Comp.ite b c₁ c₂).eval ρ), P x := fun x hx => by
  simp only [Comp.eval] at hx; split_ifs at hx; exact h₁ x hx; exact h₂ x hx

private theorem supp_caseOptV {Γ : List PT} {a t : PT} {e : Expr pqxdhOps Γ (.opt a)}
    {cN : Comp pqxdhOps pqPrimIface Γ t} {cS : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) t}
    {ρ : Env Γ} {P : t.denote → Prop}
    (hN : ∀ x ∈ support (cN.eval ρ), P x)
    (hS : ∀ u, ∀ x ∈ support ((cS .zero).eval (.cons u ρ)), P x) :
    ∀ x ∈ support ((caseOptV e cN cS).eval ρ), P x := fun x hx => by
  simp only [caseOptV, Comp.eval] at hx
  cases he : e.eval ρ <;> rw [he] at hx
  · exact hN x hx
  · exact hS _ x hx

private theorem supp_caseSumV {Γ : List PT} {a b t : PT} {e : Expr pqxdhOps Γ (.sum a b)}
    {cL : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) t}
    {cR : Var (b :: Γ) b → Comp pqxdhOps pqPrimIface (b :: Γ) t} {ρ : Env Γ} {P : t.denote → Prop}
    (hL : ∀ u, e.eval ρ = .inl u → ∀ x ∈ support ((cL .zero).eval (.cons u ρ)), P x)
    (hR : ∀ u, e.eval ρ = .inr u → ∀ x ∈ support ((cR .zero).eval (.cons u ρ)), P x) :
    ∀ x ∈ support ((caseSumV e cL cR).eval ρ), P x := fun x hx => by
  simp only [caseSumV, Comp.eval] at hx
  cases he : e.eval ρ <;> rw [he] at hx
  · exact hL _ he x hx
  · exact hR _ he x hx

private theorem supp_if_checkAuth (checkAuth : Bool) {Γ : List PT} {t : PT}
    {b : Expr pqxdhOps Γ .bool} {c₁ c₂ : Comp pqxdhOps pqPrimIface Γ t} {ρ : Env Γ} {P : t.denote → Prop}
    (h₁ : ∀ x ∈ support (c₁.eval ρ), P x) (h₂ : ∀ x ∈ support (c₂.eval ρ), P x) :
    ∀ x ∈ support (((if checkAuth then fun body => Comp.ite b c₁ body else id) c₂).eval ρ), P x := by
  cases checkAuth; exact h₂; exact supp_ite h₁ h₂

private theorem supp_letV_any {Γ : List PT} {a t : PT} {e : Expr pqxdhOps Γ a}
    {k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) t} {ρ : Env Γ} {P : t.denote → Prop}
    (h : ∀ u, ∀ x ∈ support ((k .zero).eval (.cons u ρ)), P x) :
    ∀ x ∈ support ((letV e k).eval ρ), P x := fun x hx =>
  h (e.eval ρ) x (by simpa only [letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.eval, pure_bind] using hx)

private theorem supp_letV_eq {Γ : List PT} {a t : PT} {e : Expr pqxdhOps Γ a}
    {k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) t} {ρ : Env Γ} {P : t.denote → Prop}
    (h : ∀ u, u = e.eval ρ → ∀ x ∈ support ((k .zero).eval (.cons u ρ)), P x) :
    ∀ x ∈ support ((letV e k).eval ρ), P x := fun x hx =>
  h (e.eval ρ) rfl x (by simpa only [letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.eval, pure_bind] using hx)

private theorem m5IdealS_pair_snd {Γ : List PT} {a : PT} (e1 : Expr pqxdhOps Γ a)
    (e2 : Expr pqxdhOps Γ authM5StateTy) (ρ : Env Γ) :
    m5IdealS ((Expr.pair e1 e2).eval ρ).2 = m5IdealS (e2.eval ρ) := rfl

private theorem m5SetBase_idealS {Γ : List PT} (mstE : Expr pqxdhOps Γ authM5StateTy)
    (bE : Expr pqxdhOps Γ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateTy) (ρ : Env Γ) :
    m5IdealS ((AuthM5KBase.m5SetBase mstE bE).eval ρ) = m5IdealS (mstE.eval ρ) := rfl

local macro "supp_ret_close" : tactic => `(tactic| first
  | trivial
  | ((try rw [m5IdealS_pair_snd])
     (try rw [m5SetBase_idealS])
     simp only [v, ext_step_wk, ext_refl_wk, Expr.eval, get_cons_succ, get_cons_zero])
  | rfl)

local macro "supp_peel" : tactic => `(tactic|
  repeat' (first
    | (apply supp_letV_any; intro _)
    | apply supp_if_checkAuth
    | apply supp_ite
    | (apply supp_caseOptV; rotate_left; intro _)
    | (apply supp_bind_any; intro _)
    | (apply supp_ret; supp_ret_close)))

private theorem comp_query_eval_congr {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ' Γ : List PT} (g : I.Tag) {e' : Expr pqxdhOps Γ' (I.dom g)} {e : Expr pqxdhOps Γ (I.dom g)}
    {ρ' : Env Γ'} {ρ : Env Γ} (h : e'.eval ρ' = e.eval ρ) :
    (Comp.query (I := I) g e').eval ρ' = (Comp.query (I := I) g e).eval ρ := by
  simp only [Comp.eval]; generalize e'.eval ρ' = a at h ⊢; subst h; rfl

private theorem comp_ite_eval_congr {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ' Γ : List PT} {r : PT}
    {c' : Expr pqxdhOps Γ' .bool} {c : Expr pqxdhOps Γ .bool}
    {t' f' : Comp pqxdhOps I Γ' r} {t f : Comp pqxdhOps I Γ r} {ρ' : Env Γ'} {ρ : Env Γ}
    (hc : c'.eval ρ' = c.eval ρ) (ht : t'.eval ρ' = t.eval ρ) (hf : f'.eval ρ' = f.eval ρ) :
    (Comp.ite c' t' f').eval ρ' = (Comp.ite c t f).eval ρ := by
  simp only [Comp.eval, hc, ht, hf]

/-! ## Section 1: Shared `m5IdealS` Preservation & Cross-Context Congruence Lemmas -/

/-- The `ahsIdealSessions` list carried inside `recvFinishTagTy`. -/
@[expose, reducible] def recvTagIdealS : recvFinishTagTy.denote → List idealAuthSessionTy.denote
  | .inl t => t.2.2.2.2.2.2.2.2.2
  | .inr t => t.2.2.2.2.2.2.2.2

theorem m5InitPrin1KeyB_idealS (checkAuth : Bool) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (u : Var Γ₂ .nat) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (env : Env Δ)
    {r : RSM5.denote} (hr : r ∈ support ((m5InitPrin1KeyB checkAuth K mst u (Δ := Δ)).eval env)) :
    m5IdealS r.2 = m5IdealS ((v mst).eval env) := by
  revert r hr; unfold m5InitPrin1KeyB; supp_peel

theorem m5CorruptB_idealS (checkAuth : Bool) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (u : Var Γ₂ .nat) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (env : Env Δ)
    {r : RSM5.denote} (hr : r ∈ support ((m5CorruptB checkAuth K mst u (Δ := Δ)).eval env)) :
    m5IdealS r.2 = m5IdealS ((v mst).eval env) := by
  revert r hr; unfold m5CorruptB; supp_peel

theorem m5GenSpkB_idealS (checkAuth : Bool) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ (.prod .nat .nat)) [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (env : Env Δ) {r : RSM5.denote}
    (hr : r ∈ support ((m5GenSpkB checkAuth K mst x (Δ := Δ)).eval env)) :
    m5IdealS r.2 = m5IdealS ((v mst).eval env) := by
  cases checkAuth <;>
    (simp only [m5GenSpkB, bindV, letV, caseOptV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      ↓reduceIte, Bool.false_eq_true, id, Comp.eval, pure_bind] at hr
     repeat (first | split_ifs at hr |
       (split at hr) |
       (rw [mem_support_bind_iff] at hr; rcases hr with ⟨_, _, hr⟩) |
       (rw [support_pure, Set.mem_singleton_iff] at hr; subst hr
        simp only [m5IdealS, AuthM5KBase.m5Hyb,
          _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsIdealSessions,
          v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_zero, get_cons_succ])))

theorem m5GenOpkB_idealS (checkAuth : Bool) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ (.prod .nat (.prod .nat .nat)))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (env : Env Δ) {r : RSM5.denote}
    (hr : r ∈ support ((m5GenOpkB checkAuth K mst x (Δ := Δ)).eval env)) :
    m5IdealS r.2 = m5IdealS ((v mst).eval env) := by
  revert r hr; unfold m5GenOpkB; supp_peel

theorem m5RegisterB_idealS (checkAuth : Bool) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (sk : Var Γ₂ (B 32))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (env : Env Δ) {r : RSM5.denote}
    (hr : r ∈ support ((m5RegisterB checkAuth mst sk (Δ := Δ)).eval env)) :
    m5IdealS r.2 = m5IdealS ((v mst).eval env) := by
  cases checkAuth <;>
    (simp only [m5RegisterB, bindV, letV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      ↓reduceIte, Bool.false_eq_true, id, Comp.eval, pure_bind] at hr
     repeat (first | split_ifs at hr |
       (rw [mem_support_bind_iff] at hr; rcases hr with ⟨_, _, hr⟩) |
       (rw [support_pure, Set.mem_singleton_iff] at hr; subst hr
        simp only [m5IdealS, AuthM5KBase.m5Hyb,
          _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsIdealSessions,
          v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_zero, get_cons_succ])))

theorem m5SetRoCacheE_idealS {Γ : List (Ty pqAtomicSig)}
    (mstE : Expr pqAtomicOps Γ authM5AtomicTy)
    (roE : Expr pqAtomicOps Γ AuthCoreK.roListAtomicTy) (ρ : Env Γ) :
    m5AtomicIdealS ((m5SetRoCacheE mstE roE).eval ρ) = m5AtomicIdealS (mstE.eval ρ) := by
  rw [m5AtomicIdealS_eq_proj, m5AtomicIdealS_eq_proj, m5SetRoCacheE, liftExpr2_eval]; rfl

theorem m5SetRootRoCacheE_idealS {Γ : List (Ty pqAtomicSig)}
    (mstE : Expr pqAtomicOps Γ authM5AtomicTy)
    (rootE : Expr pqAtomicOps Γ AuthCoreK.roRootListAtomicTy) (ρ : Env Γ) :
    m5AtomicIdealS ((m5SetRootRoCacheE mstE rootE).eval ρ) = m5AtomicIdealS (mstE.eval ρ) := by
  rw [m5AtomicIdealS_eq_proj, m5AtomicIdealS_eq_proj, m5SetRootRoCacheE, liftExpr2_eval]; rfl

theorem roM5ShadowArmC_idealS {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (checkAuth : Bool) (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy) (secE : Expr pqAtomicOps Γ (PB 192))
    (ρ : Env Γ) {p : AuthCoreK.authRespAtomicTy.denote × authM5ShadowStTy.denote}
    (hp : p ∈ support ((roM5ShadowArmC A checkAuth cap msE secE).eval ρ)) :
    m5ShadowIdealS p.2 = m5ShadowIdealS (msE.eval ρ) := by
  cases checkAuth <;>
    (unfold roM5ShadowArmC at hp; simp only [↓reduceIte, Bool.false_eq_true, Comp.eval, pure_bind] at hp)
  · rw [mem_support_bind_iff] at hp; rcases hp with ⟨_, _, hp⟩
    rw [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact m5SetRoCacheE_idealS _ _ _
  · split_ifs at hp
    · rw [support_pure, Set.mem_singleton_iff] at hp; subst hp; rfl
    · rw [mem_support_bind_iff] at hp; rcases hp with ⟨_, _, hp⟩
      rw [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact m5SetRoCacheE_idealS _ _ _

theorem roRootM5ShadowArmC_idealS {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (checkAuth : Bool) (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy)
    (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32)))
    (ρ : Env Γ) {p : AuthCoreK.authRespAtomicTy.denote × authM5ShadowStTy.denote}
    (hp : p ∈ support ((roRootM5ShadowArmC A checkAuth cap msE inpE).eval ρ)) :
    m5ShadowIdealS p.2 = m5ShadowIdealS (msE.eval ρ) := by
  cases checkAuth <;>
    (unfold roRootM5ShadowArmC at hp; simp only [↓reduceIte, Bool.false_eq_true, Comp.eval, pure_bind] at hp)
  · rw [mem_support_bind_iff] at hp; rcases hp with ⟨_, _, hp⟩
    rw [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact m5SetRootRoCacheE_idealS _ _ _
  · split_ifs at hp
    · rw [support_pure, Set.mem_singleton_iff] at hp; subst hp; rfl
    · rw [mem_support_bind_iff] at hp; rcases hp with ⟨_, _, hp⟩
      rw [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact m5SetRootRoCacheE_idealS _ _ _

set_option linter.constructorNameAsVariable false in
theorem syncM5ShadowRespC_idealS {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (rsmE : Expr pqAtomicOps Γ (.prod AuthCoreK.authRespAtomicTy authM5AtomicTy))
    (roE : Expr pqAtomicOps Γ AuthCoreK.roBothAvlTy) (ρ : Env Γ)
    {outA : AuthCoreK.authRespAtomicTy.denote} {outS : authM5ShadowStTy.denote}
    (hp : (outA, outS) ∈ support ((syncM5ShadowRespC (I := I) cap rsmE roE).eval ρ)) :
    m5ShadowIdealS outS = m5AtomicIdealS (rsmE.eval ρ).2 := by
  unfold syncM5ShadowRespC at hp
  simp only [Comp.eval, pure_bind, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
  rcases hp with ⟨_, _, hEq⟩
  exact congrArg (fun q : AuthCoreK.authRespAtomicTy.denote × authM5ShadowStTy.denote => m5ShadowIdealS q.2) hEq

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
theorem prepareAuthM5RecvKC_idealS (checkAuth : Bool) (S : Setup) (K_on : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT} (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (env : Env Δ) {p : preparedM5RecvTy.denote}
    (hp : some p ∈ support ((prepareAuthM5RecvKC checkAuth S K_on opk mst x (Δ := Δ)).eval env)) :
    recvTagIdealS p.2.2.2.2.2.2.2.2.2.2.2 = m5IdealS ((v mst).eval env) := by
  suffices h : ∀ p? ∈ support ((prepareAuthM5RecvKC checkAuth S K_on opk mst x (Δ := Δ)).eval env),
      match p? with | none => True | some q => recvTagIdealS q.2.2.2.2.2.2.2.2.2.2.2 = m5IdealS ((v mst).eval env) from
    h (some p) hp
  unfold prepareAuthM5RecvKC
  apply supp_letV_eq; intro hst hhst
  apply supp_letV_any; intro _
  apply supp_if_checkAuth
  · apply supp_ret; trivial
  iterate 3 (apply supp_letV_any; intro _)
  apply supp_ite; · apply supp_ret; trivial
  apply supp_ite; · apply supp_ret; trivial
  · apply supp_bind_any; intro _; apply supp_ite
    · apply supp_ret; trivial
    · apply supp_caseOptV; · apply supp_ret; trivial
      intro _; apply supp_caseOptV; · apply supp_ret; trivial
      intro _; iterate 3 (apply supp_letV_any; intro _)
      cases opk
      · simp only [Bool.false_eq_true, ↓reduceIte]
        iterate 2 (apply supp_bind_any; intro _)
        apply supp_ite; · apply supp_ret; trivial
        apply supp_bind_any; intro _; apply supp_caseOptV; · apply supp_ret; trivial
        intro _; apply supp_letV_any; intro _
        apply supp_letV_eq; intro hstDec hhstDec
        have hDec : hstDec.2.2.2 = m5IdealS ((v mst).eval env) := by
          simp only [hhstDec, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsUpd,
            _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsMk,
            _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsIdealSessions,
            Expr.eval, v, ext_step_wk, ext_refl_wk, get_cons_zero, get_cons_succ, hhst, AuthM5KBase.m5Hyb, m5IdealS]
        iterate 3 (apply supp_bind_any; intro _)
        apply supp_letV_any; intro _
        iterate 2 (apply supp_bind_any; intro _)
        iterate 5 (apply supp_letV_any; intro _)
        iterate 2 (apply supp_bind_any; intro _)
        apply supp_letV_any; intro _
        apply supp_letV_eq; intro fTag hfTag
        apply supp_ret
        simp only [Expr.eval, v, ext_step_wk, ext_refl_wk, get_cons_zero, get_cons_succ, hfTag, recvTagIdealS, hDec]
      · simp only [↓reduceIte]
        apply supp_caseOptV; · apply supp_ret; trivial
        intro _; apply supp_letV_any; intro _
        apply supp_ite; · apply supp_ret; trivial
        iterate 2 (apply supp_bind_any; intro _)
        apply supp_ite; · apply supp_ret; trivial
        apply supp_bind_any; intro _; apply supp_caseOptV; · apply supp_ret; trivial
        intro _; apply supp_letV_any; intro _
        apply supp_letV_eq; intro hstDec hhstDec
        have hDec : hstDec.2.2.2 = m5IdealS ((v mst).eval env) := by
          simp only [hhstDec, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsUpd,
            _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsMk,
            _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsIdealSessions,
            Expr.eval, v, ext_step_wk, ext_refl_wk, get_cons_zero, get_cons_succ, hhst, AuthM5KBase.m5Hyb, m5IdealS]
        iterate 4 (apply supp_bind_any; intro _)
        apply supp_letV_any; intro _
        iterate 2 (apply supp_bind_any; intro _)
        iterate 5 (apply supp_letV_any; intro _)
        iterate 2 (apply supp_bind_any; intro _)
        apply supp_letV_any; intro _
        apply supp_letV_eq; intro fTag hfTag
        apply supp_ret
        simp only [Expr.eval, v, ext_step_wk, ext_refl_wk, get_cons_zero, get_cons_succ, hfTag, recvTagIdealS, hDec]

private theorem m5IdealS_ret_ahsUpd {Γ : List PT} {a : PT} (rE : Expr pqxdhOps Γ a)
    (hstE : Expr pqxdhOps Γ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authHybridStateTy)
    (bE : Expr pqxdhOps Γ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateTy)
    (tailE : Expr pqxdhOps Γ (.prod idealRootCacheTy m5MkSaltCacheTy)) (ρ : Env Γ) :
    m5IdealS ((Expr.pair rE (Expr.pair (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsUpd hstE (base := bE)) tailE)).eval ρ).2 =
      (hstE.eval ρ).2.2.2 := rfl

set_option linter.unusedSimpArgs false in
theorem finishAuthM5RecvKC_idealS (checkAuth : Bool) (S : Setup) (K_on : ℕ)
    {Γ₁ Δ : List PT} (tag : Var Γ₁ recvFinishTagTy)
    (schedRes : Expr pqxdhOps Δ m5RecvSchedResTy) [Ext Γ₁ Δ] (env : Env Δ)
    {r : RSM5.denote}
    (hr : r ∈ support ((finishAuthM5RecvKC checkAuth S K_on tag schedRes (Δ := Δ)).eval env)) :
    m5IdealS r.2 = recvTagIdealS ((v tag).eval env) := by
  revert r hr; unfold finishAuthM5RecvKC
  iterate 6 (apply supp_letV_any; intro _)
  apply supp_caseSumV
  · intro t ht
    have hT : env.get (Ext.wk tag) = .inl t := by
      simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using ht
    have hR : recvTagIdealS ((v tag).eval env) = t.2.2.2.2.2.2.2.2.2 := by
      simp only [v, Expr.eval, hT, recvTagIdealS]
    rw [hR]
    iterate 6 (apply supp_letV_any; intro _)
    apply supp_letV_eq; intro hstDec hhstDec
    have hh : hstDec.2.2.2 = t.2.2.2.2.2.2.2.2.2 := by
      have h1 : hstDec = t.2.2.2.2.2.2 := by
        simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_zero, get_cons_succ] using hhstDec
      rw [h1]
    apply supp_letV_any; intro _
    apply supp_caseOptV
    · apply supp_ret; rw [m5IdealS_ret_ahsUpd]; exact hh
    · intro _
      iterate 5 (apply supp_letV_any; intro _)
      apply supp_bind_any; intro _
      apply supp_caseOptV
      · apply supp_ret; rw [m5IdealS_ret_ahsUpd]; exact hh
      · intro _; apply supp_ite
        · apply supp_letV_any; intro _; apply supp_bind_any; intro _; apply supp_letV_any; intro _
          apply supp_ret; rw [m5IdealS_ret_ahsUpd]; exact hh
        · apply supp_ret; rw [m5IdealS_ret_ahsUpd]; exact hh
  · intro t ht
    have hT : env.get (Ext.wk tag) = .inr t := by
      simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using ht
    have hR : recvTagIdealS ((v tag).eval env) = t.2.2.2.2.2.2.2.2 := by
      simp only [v, Expr.eval, hT, recvTagIdealS]
    rw [hR]
    iterate 5 (apply supp_letV_any; intro _)
    apply supp_letV_eq; intro hstDec hhstDec
    have hh : hstDec.2.2.2 = t.2.2.2.2.2.2.2.2 := by
      have h1 : hstDec = t.2.2.2.2.2 := by
        simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_zero, get_cons_succ] using hhstDec
      rw [h1]
    apply supp_letV_any; intro _
    apply supp_caseOptV
    · apply supp_ret; rw [m5IdealS_ret_ahsUpd]; exact hh
    · intro _
      iterate 4 (apply supp_letV_any; intro _)
      apply supp_bind_any; intro _
      apply supp_caseOptV
      · apply supp_ret; rw [m5IdealS_ret_ahsUpd]; exact hh
      · intro _; apply supp_ite
        · apply supp_letV_any; intro _; apply supp_bind_any; intro _; apply supp_letV_any; intro _
          apply supp_ret; rw [m5IdealS_ret_ahsUpd]; exact hh
        · apply supp_ret; rw [m5IdealS_ret_ahsUpd]; exact hh

theorem liftM5PrimChal1_eval {C : _root_.SignalPqxdh.LegacyCosted.ChallengerOracle}
    {A : AtomicIface (PrimBaseSpec + C.spec)}
    (tl : TagLift (_root_.SignalPqxdh.LegacyCosted.pqChalIface C) A)
    (hZero : ∀ g, tl.unsupportedW g = 0)
    {a r : PT} (c : Comp pqxdhOps pqPrimIface [a] r) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) :
    (liftM5PrimChal1 tl c e).eval ρ =
      embedVal r <$> _root_.SignalPqxdh.Security.FgGapDh.embedPrim (spec := C.spec)
        (c.eval (.cons (projVal a (e.eval ρ)) .nil)) := by
  unfold liftM5PrimChal1; rw [liftM5Comp1_eval tl hZero, eval_liftPrimComp]

theorem mapComp_tlPrfMk_eval {Γ : List PT} {r : PT}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ r)
    (hQ : c.queries tlPrfMk.unsupportedW (fun _ => 0) = 0) (ρ : Env Γ) :
    (mapComp tlPrfMk c).eval (embedEnv ρ) =
      (embedVal r <$> c.eval ρ :
        OracleComp (PrimBaseSpec + _root_.SignalPqxdh.Costed.msgKeyPrfOracle.spec) (embedTy r).denote) :=
  mapComp_eval tlPrfMk c hQ ρ

theorem liftM5PrimChal1_tlPrfMk_eval {a r : PT} (c : Comp pqxdhOps pqPrimIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) :
    (liftM5PrimChal1 tlPrfMk c e).eval ρ =
      (embedVal r <$> _root_.SignalPqxdh.Security.FgGapDh.embedPrim
        (spec := _root_.SignalPqxdh.Costed.msgKeyPrfOracle.spec)
        (c.eval (.cons (projVal a (e.eval ρ)) .nil)) :
        OracleComp (PrimBaseSpec + _root_.SignalPqxdh.Costed.msgKeyPrfOracle.spec) (embedTy r).denote) :=
  liftM5PrimChal1_eval tlPrfMk tlPrfMk_unsup c e ρ

theorem bind_congr_eq {ι : Type} {S : OracleSpec ι} {α β : Type}
    {m₁ m₂ : OracleComp S α} {k₁ k₂ : α → OracleComp S β}
    (hm : m₁ = m₂) (hk : ∀ a ∈ support m₁, k₁ a = k₂ a) :
    (m₁ >>= k₁) = (m₂ >>= k₂) := by
  subst hm; exact bind_congr_support m₁ k₁ k₂ hk

theorem bind_congr_map_eq {ι : Type} {S : OracleSpec ι} {α α' β : Type}
    {m₁ : OracleComp S α'} {m₂ : OracleComp S α} {f : α → α'}
    {k₁ : α' → OracleComp S β} {k₂ : α → OracleComp S β}
    (hm : m₁ = f <$> m₂) (hk : ∀ a ∈ support m₂, k₁ (f a) = k₂ a) :
    (m₁ >>= k₁) = (m₂ >>= k₂) := by
  rw [hm, bind_map_left]; exact bind_congr_support m₂ _ _ hk

theorem mem_support_embedPrim {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    (m : OracleComp _root_.SignalPqxdh.PrimBaseSpec α) {y : α}
    (hy : y ∈ support (_root_.SignalPqxdh.Security.FgGapDh.embedPrim (spec := spec) m)) :
    y ∈ support m := by
  induction m using OracleComp.inductionOn with
  | pure a =>
    simpa only [_root_.SignalPqxdh.Security.FgGapDh.embedPrim, OracleComp.construct_pure,
      support_pure, Set.mem_singleton_iff] using hy
  | query_bind q k ih =>
    simp only [_root_.SignalPqxdh.Security.FgGapDh.embedPrim, OracleComp.construct_query_bind,
      mem_support_bind_iff] at hy ⊢
    rcases hy with ⟨u, _, hu⟩; exact ⟨u, mem_support_query q u, ih u hu⟩

/-! ### Shared Cross-Context Congruence Lemmas via `ceAuto` -/

private theorem letV_eval_congr {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ' Γ : List PT} {a r : PT}
    {e' : Expr pqxdhOps Γ' a} {e : Expr pqxdhOps Γ a}
    {k' : Var (a :: Γ') a → Comp pqxdhOps I (a :: Γ') r}
    {k : Var (a :: Γ) a → Comp pqxdhOps I (a :: Γ) r}
    {ρ' : Env Γ'} {ρ : Env Γ}
    (he : e'.eval ρ' = e.eval ρ)
    (hk : ∀ x : a.denote, (k' .zero).eval (.cons x ρ') = (k .zero).eval (.cons x ρ)) :
    (letV e' k').eval ρ' = (letV e k).eval ρ := by
  simp only [letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.eval, pure_bind, he]
  exact hk (e.eval ρ)

private theorem if_checkAuth_ce {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    (checkAuth : Bool) {Γ' Γ : List PT} {r : PT}
    {b' : Expr pqxdhOps Γ' .bool} {b : Expr pqxdhOps Γ .bool}
    {t' f' : Comp pqxdhOps I Γ' r} {t f : Comp pqxdhOps I Γ r}
    {ρ' : Env Γ'} {ρ : Env Γ}
    (hb : b'.eval ρ' = b.eval ρ) (ht : t'.eval ρ' = t.eval ρ) (hf : f'.eval ρ' = f.eval ρ) :
    ((if checkAuth then fun body => Comp.ite b' t' body else id) f').eval ρ' =
      ((if checkAuth then fun body => Comp.ite b t body else id) f).eval ρ := by
  cases checkAuth
  · exact hf
  · exact comp_ite_eval_congr hb ht hf

private theorem if_bool_expr_ce (flag : Bool) {Γ' Γ : List PT} {a : PT}
    {e1' e2' : Expr pqxdhOps Γ' a} {e1 e2 : Expr pqxdhOps Γ a} {ρ' : Env Γ'} {ρ : Env Γ}
    (h1 : e1'.eval ρ' = e1.eval ρ) (h2 : e2'.eval ρ' = e2.eval ρ) :
    (if flag then e1' else e2').eval ρ' = (if flag then e1 else e2).eval ρ := by
  cases flag
  · exact h2
  · exact h1

private theorem eval_ite_bool {Γ : List PT} {a : PT} (flag : Bool)
    (e1 e2 : Expr pqxdhOps Γ a) (ρ : Env Γ) :
    (if flag then e1 else e2).eval ρ = if flag then e1.eval ρ else e2.eval ρ := by
  cases flag <;> rfl

private theorem sim_ite_map {ι₁ ι₂ : Type} {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂}
    (φ : QueryImpl T₁ (OracleComp T₂)) {α β : Type} (f : α → β) (c : Bool)
    (t₁ e₁ : OracleComp T₁ β) (t₂ e₂ : OracleComp T₁ α)
    (ht : simulateQ φ t₁ = f <$> simulateQ φ t₂)
    (he : simulateQ φ e₁ = f <$> simulateQ φ e₂) :
    simulateQ φ (if c = true then t₁ else e₁) = f <$> simulateQ φ (if c = true then t₂ else e₂) := by
  cases c
  · simpa only [Bool.false_eq_true, ↓reduceIte] using he
  · simpa only [↓reduceIte] using ht

private theorem firstMsgADE_eval_eq {Γ1 Γ2 : List PT} {ρ1 : Env Γ1} {ρ2 : Env Γ2}
    {ikA1 ikB1 eph1 : Expr pqxdhOps Γ1 (B 32)} {pq1 : Expr pqxdhOps Γ1 (B authMaxWireLen)}
    {ikA2 ikB2 eph2 : Expr pqxdhOps Γ2 (B 32)} {pq2 : Expr pqxdhOps Γ2 (B authMaxWireLen)}
    (h1 : ikA1.eval ρ1 = ikA2.eval ρ2) (h2 : ikB1.eval ρ1 = ikB2.eval ρ2)
    (h3 : eph1.eval ρ1 = eph2.eval ρ2) (h4 : pq1.eval ρ1 = pq2.eval ρ2) :
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.firstMsgADE ikA1 ikB1 eph1 pq1).eval ρ1 =
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.firstMsgADE ikA2 ikB2 eph2 pq2).eval ρ2 := by
  let f : (B 32).denote → (B 32).denote → (B 32).denote → (B authMaxWireLen).denote → _ := fun a b e p =>
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.firstMsgADE
      (.var .zero) (.var (.succ .zero)) (.var (.succ (.succ .zero))) (.var (.succ (.succ (.succ .zero))))).eval
      (.cons a (.cons b (.cons e (.cons p .nil))))
  change f (ikA1.eval ρ1) (ikB1.eval ρ1) (eph1.eval ρ1) (pq1.eval ρ1) =
    f (ikA2.eval ρ2) (ikB2.eval ρ2) (eph2.eval ρ2) (pq2.eval ρ2)
  rw [h1, h2, h3, h4]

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
    {a1 b1 : Expr pqxdhOps Γ1 (.opt _root_.SignalPqxdh.LegacyCosted.U32)}
    {a2 b2 : Expr pqxdhOps Γ2 (.opt _root_.SignalPqxdh.LegacyCosted.U32)}
    (ha : a1.eval ρ1 = a2.eval ρ2) (hb : b1.eval ρ1 = b2.eval ρ2) :
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.optU32Eq a1 b1).eval ρ1 =
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.optU32Eq a2 b2).eval ρ2 := by
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.optU32Eq,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eCaseOpt,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet2,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.u32Beq,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v,
    Expr.eval, ext_step_wk, ext_refl_wk, get_cons_zero, get_cons_succ]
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
  unfold prepareAuthM5SendKC
  refine letV_eval_congr hid fun _ => ?_
  refine letV_eval_congr (by simp only [AuthM5KBase.m5Base, AuthM5KBase.m5Hyb,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsBase, v, Expr.eval, ext_step_wk, get_cons_succ, hmst]) fun _ => ?_
  refine if_checkAuth_ce checkAuth (by simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asHasWonAuth, v, Expr.eval, ext_refl_wk, get_cons_zero]) rfl ?_
  refine letV_eval_congr (by simp only [v, Expr.eval, ext_step_wk, get_cons_succ, hx]) fun _ => ?_
  refine letV_eval_congr (by simp only [v, Expr.eval, ext_step_wk, get_cons_succ, hx]) fun _ => ?_
  refine letV_eval_congr (by simp only [v, Expr.eval, ext_step_wk, get_cons_succ, hx]) fun _ => ?_
  refine letV_eval_congr (by simp only [v, Expr.eval, ext_step_wk, get_cons_succ, hx]) fun _ => ?_
  refine letV_eval_congr (by simp only [v, Expr.eval, ext_step_wk, get_cons_succ, hx]) fun _ => ?_
  refine letV_eval_congr (if_bool_expr_ce opk
    (by simp only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_zero, get_cons_succ])
    (by simp only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_zero, get_cons_succ])) fun _ => ?_
  ceAuto [findHonestC_ce, koskBundleOkC_ce, resolveSigPkC_ce, checkBundleProvenanceExactC_ce,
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
  unfold prepareAuthM5RecvKC
  refine letV_eval_congr (by simp only [v, Expr.eval, hmst]) fun _ => ?_
  refine letV_eval_congr (by simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsBase, v, Expr.eval, ext_refl_wk, get_cons_zero]) fun _ => ?_
  refine if_checkAuth_ce checkAuth (by simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asHasWonAuth, v, Expr.eval, ext_refl_wk, get_cons_zero]) rfl ?_
  cases opk <;> ceAuto [koskSenderOkC_ce, findHonestC_ce, matchIdealAuthHandshakeC_ce,
    buildSecretsE_eval_eq, firstMsgADE_eval_eq, optU32Eq_eval_eq]

set_option maxHeartbeats 600000 in
theorem finishAuthM5RecvKC_ce
    {tag' : Var Γ₁' recvFinishTagTy} {tag : Var Γ₁ recvFinishTagTy}
    [Ext Γ₁' Δ'] [Ext Γ₁ Δ]
    {sr' : Expr pqxdhOps Δ' m5RecvSchedResTy} {sr : Expr pqxdhOps Δ m5RecvSchedResTy}
    (htag : ρ'.get (Ext.wk tag') = ρ.get (Ext.wk tag)) (hsr : sr'.eval ρ' = sr.eval ρ) :
    (finishAuthM5RecvKC checkAuth S K_on tag' sr').eval ρ' =
      (finishAuthM5RecvKC checkAuth S K_on tag sr).eval ρ := by
  ceAuto [findHonestC_ce, matchSentOPKC_ce, matchSentNoOPKC_ce, if_bool_expr_ce]

theorem evalIdealRootCacheKC_ce
    {irc' : Expr pqxdhOps Δ' idealRootCacheTy} {irc : Expr pqxdhOps Δ idealRootCacheTy}
    {sid' : Expr pqxdhOps Δ' sessionIdTy} {sid : Expr pqxdhOps Δ sessionIdTy}
    {dhR' : Expr pqxdhOps Δ' (B 32)} {dhR : Expr pqxdhOps Δ (B 32)}
    (h1 : irc'.eval ρ' = irc.eval ρ) (h2 : sid'.eval ρ' = sid.eval ρ)
    (h3 : dhR'.eval ρ' = dhR.eval ρ) :
    (evalIdealRootCacheKC K irc' sid' dhR').eval ρ' =
      (evalIdealRootCacheKC K irc sid dhR).eval ρ := by ceAuto []

theorem evalMkSaltCacheKC_ce
    {mkc' : Expr pqxdhOps Δ' m5MkSaltCacheTy} {mkc : Expr pqxdhOps Δ m5MkSaltCacheTy}
    {sid' : Expr pqxdhOps Δ' sessionIdTy} {sid : Expr pqxdhOps Δ sessionIdTy}
    {salt' : Expr pqxdhOps Δ' (B 32)} {salt : Expr pqxdhOps Δ (B 32)}
    (h1 : mkc'.eval ρ' = mkc.eval ρ) (h2 : sid'.eval ρ' = sid.eval ρ)
    (h3 : salt'.eval ρ' = salt.eval ρ) :
    (evalMkSaltCacheKC K mkc' sid' salt').eval ρ' =
      (evalMkSaltCacheKC K mkc sid salt).eval ρ := by ceAuto []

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
      (evalCorruptedTailKC drKey rk1 ck1_0 ad pqMsg aeadCt).eval ρ := by ceAuto []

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
      (finishRecvG3_7TailKC drKey rk1 mkSeed ck11 ad pqMsg aeadCt roC rootC irc mkc).eval ρ := by ceAuto []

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

private theorem sampleCkSendKC_ce
    {idx' : Var Γ₁' .nat} {idx : Var Γ₁ .nat} {sc' : Var Γ₂' .nat} {sc : Var Γ₂ .nat}
    {chalP' : Var Γ₃' (.prod (B 32) (B 32))} {chalP : Var Γ₃ (.prod (B 32) (B 32))}
    {p' : Var Γ₄' preparedM5SendTy} {p : Var Γ₄ preparedM5SendTy}
    [Ext Γ₁' Δ'] [Ext Γ₁ Δ] [Ext Γ₂' Δ'] [Ext Γ₂ Δ] [Ext Γ₃' Δ'] [Ext Γ₃ Δ] [Ext Γ₄' Δ'] [Ext Γ₄ Δ]
    (h1 : ρ'.get (Ext.wk idx') = ρ.get (Ext.wk idx)) (h2 : ρ'.get (Ext.wk sc') = ρ.get (Ext.wk sc))
    (h3 : ρ'.get (Ext.wk chalP') = ρ.get (Ext.wk chalP)) (h4 : ρ'.get (Ext.wk p') = ρ.get (Ext.wk p)) :
    (sampleCkSendKC idx' sc' chalP' p').eval ρ' = (sampleCkSendKC idx sc chalP p).eval ρ := by ceAuto []

private theorem sampleCkG3_7KC_ce
    {isId' : Var Γ₁' .bool} {isId : Var Γ₁ .bool} {ck' : Var Γ₂' (B 32)} {ck : Var Γ₂ (B 32)}
    [Ext Γ₁' Δ'] [Ext Γ₁ Δ] [Ext Γ₂' Δ'] [Ext Γ₂ Δ]
    (h1 : ρ'.get (Ext.wk isId') = ρ.get (Ext.wk isId)) (h2 : ρ'.get (Ext.wk ck') = ρ.get (Ext.wk ck)) :
    (sampleCkG3_7KC isId' ck').eval ρ' = (sampleCkG3_7KC isId ck).eval ρ := by ceAuto []

private theorem sampleMkSendChalKC_ce
    {idx' : Var Γ₁' .nat} {idx : Var Γ₁ .nat} {sc' : Var Γ₂' .nat} {sc : Var Γ₂ .nat}
    {isId' : Var Γ₃' .bool} {isId : Var Γ₃ .bool} {ms' : Var Γ₄' (B 32)} {ms : Var Γ₄ (B 32)}
    {salt' : Var Γ₅' (.opt (B 32))} {salt : Var Γ₅ (.opt (B 32))}
    [Ext Γ₁' Δ'] [Ext Γ₁ Δ] [Ext Γ₂' Δ'] [Ext Γ₂ Δ] [Ext Γ₃' Δ'] [Ext Γ₃ Δ]
    [Ext Γ₄' Δ'] [Ext Γ₄ Δ] [Ext Γ₅' Δ'] [Ext Γ₅ Δ]
    (h1 : ρ'.get (Ext.wk idx') = ρ.get (Ext.wk idx)) (h2 : ρ'.get (Ext.wk sc') = ρ.get (Ext.wk sc))
    (h3 : ρ'.get (Ext.wk isId') = ρ.get (Ext.wk isId)) (h4 : ρ'.get (Ext.wk ms') = ρ.get (Ext.wk ms))
    (h5 : ρ'.get (Ext.wk salt') = ρ.get (Ext.wk salt)) :
    (sampleMkSendChalKC idx' sc' isId' ms' salt').eval ρ' = (sampleMkSendChalKC idx sc isId ms salt).eval ρ := by
  unfold sampleMkSendChalKC
  refine comp_ite_eval_congr (by simpa [v, Expr.eval] using h3)
    (comp_ite_eval_congr (by simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.natLt, v, Expr.eval, h1, h2]; rfl) rfl
      (comp_ite_eval_congr (by simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.natEq, v, Expr.eval, h1, h2]; rfl)
        (comp_query_eval_congr _ (by dsimp only [v, Expr.eval]; exact h5))
        (by rw [eval_liftPrimComp, eval_liftPrimComp]; exact congrArg _ (comp_query_eval_congr _ (by simp only [v, Expr.eval, h4, h5]; rfl)))))
    (by rw [eval_liftPrimComp, eval_liftPrimComp]; exact congrArg _ (comp_query_eval_congr _ (by simp only [v, Expr.eval, h4, h5]; rfl)))

private theorem evalTypeAMkChalKC_ce
    {idx' : Var Γ₁' .nat} {idx : Var Γ₁ .nat}
    {slots' : Var Γ₂' AuthM5KSend.slotOfSidTy} {slots : Var Γ₂ AuthM5KSend.slotOfSidTy}
    {mst' : Var Γ₃' authM5StateTy} {mst : Var Γ₃ authM5StateTy}
    {sess' : Var Γ₄' idealAuthSessionTy} {sess : Var Γ₄ idealAuthSessionTy}
    {salt' : Var Γ₅' (.opt (B 32))} {salt : Var Γ₅ (.opt (B 32))}
    [Ext Γ₁' Δ'] [Ext Γ₁ Δ] [Ext Γ₂' Δ'] [Ext Γ₂ Δ] [Ext Γ₃' Δ'] [Ext Γ₃ Δ]
    [Ext Γ₄' Δ'] [Ext Γ₄ Δ] [Ext Γ₅' Δ'] [Ext Γ₅ Δ]
    (h1 : ρ'.get (Ext.wk idx') = ρ.get (Ext.wk idx)) (h2 : ρ'.get (Ext.wk slots') = ρ.get (Ext.wk slots))
    (h3 : ρ'.get (Ext.wk mst') = ρ.get (Ext.wk mst)) (h4 : ρ'.get (Ext.wk sess') = ρ.get (Ext.wk sess))
    (h5 : ρ'.get (Ext.wk salt') = ρ.get (Ext.wk salt)) :
    (AuthM5KSend.evalTypeAMkChalKC K_on idx' slots' mst' sess' salt').eval ρ' =
      (AuthM5KSend.evalTypeAMkChalKC K_on idx slots mst sess salt).eval ρ := by
  unfold AuthM5KSend.evalTypeAMkChalKC; unfold_v; simp only [Comp.eval]
  have hF : (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eFind K_on (v slots')
      fun e => _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sidEq (.fst (v e))
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasSid (v sess'))).eval ρ' =
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eFind K_on (v slots)
      fun e => _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sidEq (.fst (v e))
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasSid (v sess))).eval ρ := by ceAuto []
  rw [hF]
  cases (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eFind K_on (v slots)
      fun e => _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sidEq (.fst (v e))
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasSid (v sess))).eval ρ with
  | none =>
    refine bind_congr_eq (by
      rw [eval_liftPrimComp, eval_liftPrimComp]
      exact congrArg _ (comp_query_eval_congr _ (by
        simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasMkSeed, v, Expr.eval, h4, h5]; rfl)))
      fun _ _ => by simp only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_zero, get_cons_succ, h3]
  | some sp =>
    simp only [pure_bind]
    have hSame : (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sameSaltKeyE (.var (Ext.wk salt').succ.succ)
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasSpqrSalt? (.var
            (Ext.wk sess').succ.succ))).eval (.cons sp.2 (.cons sp ρ')) =
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sameSaltKeyE (.var (Ext.wk salt).succ.succ)
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasSpqrSalt? (.var (Ext.wk sess).succ.succ))).eval (.cons sp.2 (.cons sp ρ)) := by
      ceAuto []
    simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.natLt,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.natEq,
      v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_zero, get_cons_succ, h1]; rw [hSame]
    by_cases hlt : sp.2 < ρ.get (Ext.wk idx)
    · simp only [hlt, decide_true, ↓reduceIte]
      split_ifs
      · simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasMsgKeys, Expr.eval, get_cons_succ, h3, h4]
      · rw [eval_liftPrimComp, eval_liftPrimComp]
        exact congrArg _ (evalMkSaltCacheKC_ce (by simp only [Expr.eval, get_cons_succ, h3])
          (by simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasSid, Expr.eval, get_cons_succ, h4]) (by ceAuto []))
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases heq : sp.2 = ρ.get (Ext.wk idx)
      · simp only [heq, decide_true, ↓reduceIte]
        exact bind_congr_eq (comp_query_eval_congr _ (by change ρ'.get (Ext.wk salt') = ρ.get (Ext.wk salt); exact h5))
          fun _ _ => by simp only [h3]
      · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bind_congr_eq (by
          rw [eval_liftPrimComp, eval_liftPrimComp]
          exact congrArg _ (comp_query_eval_congr _ (by
            simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasMkSeed, Expr.eval, get_cons_succ, h4, h5]
            rfl)))
          fun _ _ => by simp only [h3]

private theorem evalTypeARecvMkChalKC_ce
    {idx' : Var Γ₁' .nat} {idx : Var Γ₁ .nat}
    {slots' : Var Γ₂' AuthM5KSend.slotOfSidTy} {slots : Var Γ₂ AuthM5KSend.slotOfSidTy}
    {mst' : Var Γ₃' authM5StateTy} {mst : Var Γ₃ authM5StateTy}
    {p' : Var Γ₄' preparedM5RecvTy} {p : Var Γ₄ preparedM5RecvTy}
    {sess' : Var Γ₅' idealAuthSessionTy} {sess : Var Γ₅ idealAuthSessionTy}
    [Ext Γ₁' Δ'] [Ext Γ₁ Δ] [Ext Γ₂' Δ'] [Ext Γ₂ Δ] [Ext Γ₃' Δ'] [Ext Γ₃ Δ]
    [Ext Γ₄' Δ'] [Ext Γ₄ Δ] [Ext Γ₅' Δ'] [Ext Γ₅ Δ]
    (h1 : ρ'.get (Ext.wk idx') = ρ.get (Ext.wk idx)) (h2 : ρ'.get (Ext.wk slots') = ρ.get (Ext.wk slots))
    (h3 : ρ'.get (Ext.wk mst') = ρ.get (Ext.wk mst)) (h4 : ρ'.get (Ext.wk p') = ρ.get (Ext.wk p))
    (h5 : ρ'.get (Ext.wk sess') = ρ.get (Ext.wk sess)) :
    (AuthM5KSend.evalTypeARecvMkChalKC K_on idx' slots' mst' p' sess').eval ρ' =
      (AuthM5KSend.evalTypeARecvMkChalKC K_on idx slots mst p sess).eval ρ := by
  unfold AuthM5KSend.evalTypeARecvMkChalKC; unfold_v; simp only [Comp.eval, pure_bind]
  refine bind_congr_eq (by
    rw [eval_liftPrimComp, eval_liftPrimComp]
    exact congrArg _ (comp_query_eval_congr _ (by
      simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasDrKey,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkmPqRatchetMsg, v, Expr.eval, ext_step_wk, get_cons_succ, h4, h5]; rfl))) fun sp? _ => ?_
  simp only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_zero]
  cases sp? with
  | none =>
    simp only [AuthM5KBase.m5Base, AuthM5KBase.m5Hyb, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsBase,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asRoCache, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asRootRoCache,
      Expr.eval, get_cons_zero, get_cons_succ, h3]
  | some sp =>
    refine bind_congr_eq (evalTypeAMkChalKC_ce
      (by simp only [ext_step_wk, get_cons_succ, h1]) (by simp only [ext_step_wk, get_cons_succ, h2])
      (by simp only [ext_step_wk, get_cons_succ, h3]) (by simp only [ext_step_wk, get_cons_succ, h5]) rfl) fun _ _ => ?_
    refine bind_congr_eq (by
      rw [eval_liftPrimComp, eval_liftPrimComp]
      exact congrArg _ (comp_query_eval_congr _ (by
        simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkmAeadCt,
          Expr.eval, get_cons_zero, get_cons_succ, h4]; rfl))) fun pt? _ => ?_
    cases pt? <;> simp only [AuthM5KBase.m5Base, AuthM5KBase.m5Hyb, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsBase,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asRoCache, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asRootRoCache,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasDrKey, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasRk1,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasCk1_1, Expr.eval, get_cons_zero, get_cons_succ, h3, h5]

private theorem evalRecvScheduleMkChalKC_ce
    {idx' : Var Γ₁' .nat} {idx : Var Γ₁ .nat}
    {slots' : Var Γ₂' AuthM5KSend.slotOfSidTy} {slots : Var Γ₂ AuthM5KSend.slotOfSidTy}
    {mst' : Var Γ₃' authM5StateTy} {mst : Var Γ₃ authM5StateTy}
    {p' : Var Γ₄' preparedM5RecvTy} {p : Var Γ₄ preparedM5RecvTy}
    [Ext Γ₁' Δ'] [Ext Γ₁ Δ] [Ext Γ₂' Δ'] [Ext Γ₂ Δ] [Ext Γ₃' Δ'] [Ext Γ₃ Δ] [Ext Γ₄' Δ'] [Ext Γ₄ Δ]
    (h1 : ρ'.get (Ext.wk idx') = ρ.get (Ext.wk idx)) (h2 : ρ'.get (Ext.wk slots') = ρ.get (Ext.wk slots))
    (h3 : ρ'.get (Ext.wk mst') = ρ.get (Ext.wk mst)) (h4 : ρ'.get (Ext.wk p') = ρ.get (Ext.wk p)) :
    (evalRecvScheduleMkChalKC K_on K_ro idx' slots' mst' p').eval ρ' =
      (evalRecvScheduleMkChalKC K_on K_ro idx slots mst p).eval ρ := by
  unfold evalRecvScheduleMkChalKC; unfold_v
  simp only [Comp.eval, pure_bind, v, Expr.eval, ext_step_wk, get_cons_succ, h3, h4]
  cases (ρ.get (Ext.wk p)).2.2.2.2.2.2.2.2.1 with
  | none =>
    simp only [eval_liftPrimComp]
    exact congrArg _ (evalRecvScheduleG3_7KC_ce rfl (by simpa only [ext_step_wk, get_cons_succ] using h4))
  | some sess =>
    split_ifs
    · exact evalTypeARecvMkChalKC_ce (by simpa only [ext_step_wk, get_cons_succ] using h1)
        (by simpa only [ext_step_wk, get_cons_succ] using h2) (by simpa only [ext_step_wk, get_cons_succ] using h3)
        (by simpa only [ext_step_wk, get_cons_succ] using h4) rfl
    · simp only [eval_liftPrimComp]
      exact congrArg _ (evalRecvScheduleG3_7KC_ce rfl (by simpa only [ext_step_wk, get_cons_succ] using h4))

end M5CrossCtx

private theorem eLet_eval_congr {Γ' Γ : List PT} {a b : PT}
    {e' : Expr pqxdhOps Γ' a} {e : Expr pqxdhOps Γ a}
    {k' : Var (a :: Γ') a → Expr pqxdhOps (a :: Γ') b}
    {k : Var (a :: Γ) a → Expr pqxdhOps (a :: Γ) b}
    {ρ' : Env Γ'} {ρ : Env Γ}
    (he : e'.eval ρ' = e.eval ρ)
    (hk : ∀ x : a.denote, (k' .zero).eval (.cons x ρ') = (k .zero).eval (.cons x ρ)) :
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet e' k').eval ρ' =
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet e k).eval ρ := by
  simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet, Expr.eval, he]
  exact hk (e.eval ρ)

private theorem finishAuthM5SendNoPE_eq {Δ' Δ : List PT}
    {p' : Expr pqxdhOps Δ' preparedM5SendTy} {p : Expr pqxdhOps Δ preparedM5SendTy}
    {ms' ck1' : Expr pqxdhOps Δ' (B 32)} {ms ck1 : Expr pqxdhOps Δ (B 32)}
    {salt' : Expr pqxdhOps Δ' (.opt (B 32))} {salt : Expr pqxdhOps Δ (.opt (B 32))}
    {pq' ct' : Expr pqxdhOps Δ' (B authMaxWireLen)} {pq ct : Expr pqxdhOps Δ (B authMaxWireLen)}
    {mk' : Expr pqxdhOps Δ' _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.msgKeysTy}
    {mk : Expr pqxdhOps Δ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.msgKeysTy}
    {ad' : Expr pqxdhOps Δ' (B 8318)} {ad : Expr pqxdhOps Δ (B 8318)}
    {mp' : Expr pqxdhOps Δ' (B authMaxMsgLen)} {mp : Expr pqxdhOps Δ (B authMaxMsgLen)}
    {mst' : Expr pqxdhOps Δ' authM5StateTy} {mst : Expr pqxdhOps Δ authM5StateTy}
    {ρ' : Env Δ'} {ρ : Env Δ}
    (h1 : p'.eval ρ' = p.eval ρ) (h2 : ms'.eval ρ' = ms.eval ρ)
    (h3 : ck1'.eval ρ' = ck1.eval ρ) (h4 : salt'.eval ρ' = salt.eval ρ)
    (h5 : pq'.eval ρ' = pq.eval ρ) (h6 : mk'.eval ρ' = mk.eval ρ)
    (h7 : ad'.eval ρ' = ad.eval ρ) (h8 : ct'.eval ρ' = ct.eval ρ)
    (h9 : mp'.eval ρ' = mp.eval ρ) (h10 : mst'.eval ρ' = mst.eval ρ) :
    (AuthM5KBase.finishAuthM5SendNoPE p' ms' ck1' salt' pq' mk' ad' ct' mp' mst').eval ρ' =
      (AuthM5KBase.finishAuthM5SendNoPE p ms ck1 salt pq mk ad ct mp mst).eval ρ := by
  ceAuto []

attribute [local irreducible] finishAuthM5RecvKC AuthM5KBase.finishAuthM5SendNoPE

private theorem m5PersistPreparedSendE_eq {Δ' Δ : List PT}
    {mst' : Expr pqxdhOps Δ' authM5StateTy} {mst : Expr pqxdhOps Δ authM5StateTy}
    {p' : Expr pqxdhOps Δ' preparedM5SendTy} {p : Expr pqxdhOps Δ preparedM5SendTy}
    {ρ' : Env Δ'} {ρ : Env Δ} (h1 : mst'.eval ρ' = mst.eval ρ) (h2 : p'.eval ρ' = p.eval ρ) :
    (AuthM5KBase.m5PersistPreparedSendE mst' p').eval ρ' = (AuthM5KBase.m5PersistPreparedSendE mst p).eval ρ := by
  unfold AuthM5KBase.m5PersistPreparedSendE
  refine eLet_eval_congr (by simp only [Expr.eval, h1, h2]) fun _ => ?_
  simp only [v, Expr.eval, ext_refl_wk, get_cons_zero]; rfl

private theorem mkShadowForgetSim {ι₁ ι₂ : Type} {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂}
    {I : Iface pqAtomicSig T₁} {S : Setup} {σ inp aIn aOut out : Ty pqAtomicSig}
    (φ : QueryImpl T₁ (OracleComp T₂)) (P : Primitives)
    (idealS : σ.denote → List idealAuthSessionTy.denote)
    (initH : Comp pqAtomicOps I [inp] (.prod aIn (.prod σ shA)))
    (handleH : Comp pqAtomicOps I [.prod σ shA, (authCodec S).Q] (.prod (authCodec S).R (.prod σ shA)))
    (finishH : Comp pqAtomicOps I [.prod σ shA, aOut] out)
    (init : Comp pqAtomicOps I [inp] (.prod aIn σ))
    (handle : Comp pqAtomicOps I [σ, (authCodec S).Q] (.prod (authCodec S).R σ))
    (finish : Comp pqAtomicOps I [σ, aOut] out)
    (x : inp.denote)
    (hInit : simulateQ φ (initH.eval (.cons x .nil)) =
      Prod.map id (fun s => (s, embedVal idealShadowTy (shOf P (idealS s)))) <$>
        simulateQ φ (init.eval (.cons x .nil)))
    (hHandle : ∀ sR t, simulateQ φ (handleH.eval (.cons (sR, embedVal idealShadowTy (shOf P (idealS sR))) (.cons
        ((authCodec S).qenc t) .nil))) =
      Prod.map id (fun s' => (s', embedVal idealShadowTy (shOf P (idealS s')))) <$>
        simulateQ φ (handle.eval (.cons sR (.cons ((authCodec S).qenc t) .nil))))
    (hFinish : ∀ sR sh bv, simulateQ φ (finishH.eval (.cons (sR, sh) (.cons bv .nil))) =
      simulateQ φ (finish.eval (.cons sR (.cons bv .nil)))) :
    ForgetSimUnderPhi φ
      ({ σ := .prod σ shA, init := initH, handle := handleH, finish := finishH } :
        _root_.ReductionDsl.CostedReduction pqAtomicOps I (authSpec S) (authCodec S) inp aIn aOut out)
      ({ σ := σ, init := init, handle := handle, finish := finish } :
        _root_.ReductionDsl.CostedReduction pqAtomicOps I (authSpec S) (authCodec S) inp aIn aOut out)
      Prod.fst (m := 0) (fun _ _ => False) (fun _ => 0) x
      (fun _ s => s.2 = embedVal idealShadowTy (shOf P (idealS s.1))) where
  hInit := ⟨by rw [simulateQ_map, hInit, Functor.map_map]; simp [Prod.map],
    fun p hp => by rw [hInit, support_map] at hp; rcases hp with ⟨_, _, rfl⟩; rfl⟩
  hHandle := fun _ ⟨sR, sh⟩ t _ _ hInv => by
    dsimp only at hInv; subst hInv
    exact ⟨by rw [simulateQ_map, hHandle sR t, Functor.map_map]; simp [Prod.map],
      fun p hp => by rw [hHandle sR t, support_map] at hp; rcases hp with ⟨_, _, rfl⟩; rfl⟩
  hFinish := fun _ ⟨sR, sh⟩ bv _ _ => hFinish sR sh bv

/-! ## Section 2: `prfCkSend1KeyKindProgH` Elimination Refinement -/

/-- The raw ideal-session list inside `ckSendShadowStTy`. -/
@[expose, reducible] def ckSendIdealS (s : ckSendShadowStTy.denote) : List idealAuthSessionTy.denote :=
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
  unfold finishPreparedSendCkHC finishPreparedSendCkKC; unfold_v
  simp only [Comp.eval, simulateQ_bind, map_bind]
  refine bind_congr_eq (congrArg (simulateQ (primElim0 P)) (by
    simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim, AuthM5KBase.pmsDrKey,
      AuthM5KBase.pmsSpqrCoins, Comp.eval, v, Expr.eval]; rw [hp])) fun sp? _ => ?_
  simp only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_zero]
  cases sp? with
  | none =>
    simp only [simulateQ_pure, map_pure]
    have hPers := m5PersistPreparedSendE_eq
      (ρ' := (Env.cons Option.none env' : Env
          ((_root_.SignalPqxdh.LegacyCosted.PTag.spqrInitSend 1024 authMaxWireLen).cod :: Δ')))
      (ρ := (Env.cons Option.none env : Env
          ((_root_.SignalPqxdh.LegacyCosted.PTag.spqrInitSend 1024 authMaxWireLen).cod :: Δ)))
      (mst' := v mst') (mst := v mst) (p' := v p') (p := v p)
      (by simp only [v, Expr.eval, ext_step_wk, get_cons_succ, hmst])
      (by simp only [v, Expr.eval, ext_step_wk, get_cons_succ, hp])
    refine congrArg pure (Prod.ext (Prod.ext rfl hPers) ?_)
    simpa only [ShElimInv, shOf, m5IdealS_m5PersistPreparedSendE, v, Expr.eval, ext_step_wk, get_cons_succ] using hSh
  | some sp =>
    simp only [pure_bind, simulateQ_bind, map_bind]
    refine bind_congr_eq (congrArg (simulateQ (primElim0 P)) (by
      simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim, Comp.eval, Expr.eval, get_cons_zero,
          get_cons_succ]; rw [hck])) fun mk _ => ?_
    have hAdEq : (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.firstMsgADE
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.peIkAPk (AuthM5KBase.pmsUEntry (v p')))
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbIkB (AuthM5KBase.pmsBundle (v p')))
        (AuthM5KBase.pmsEphAPk (v p')) (.var (.succ .zero))).eval
        (.cons mk (.cons sp.2.2 (.cons sp.2.1 (.cons sp (Env.cons (Option.some sp) env' : Env
            ((_root_.SignalPqxdh.LegacyCosted.PTag.spqrInitSend 1024 authMaxWireLen).cod :: Δ')))))) =
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.firstMsgADE
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.peIkAPk (AuthM5KBase.pmsUEntry (v p)))
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbIkB (AuthM5KBase.pmsBundle (v p)))
        (AuthM5KBase.pmsEphAPk (v p)) (.var (.succ .zero))).eval
        (.cons mk (.cons sp.2.2 (.cons sp.2.1 (.cons sp (Env.cons (Option.some sp) env : Env ((_root_.SignalPqxdh.LegacyCosted.PTag.spqrInitSend 1024 authMaxWireLen).cod :: Δ)))))) :=
      firstMsgADE_eval_eq
        (by simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.peIkAPk, AuthM5KBase.pmsUEntry, v, Expr.eval, ext_step_wk, get_cons_succ, hp])
        (by simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbIkB, AuthM5KBase.pmsBundle, v, Expr.eval, ext_step_wk, get_cons_succ, hp])
        (by simp only [v, Expr.eval, ext_step_wk, get_cons_succ, hp])
        (by simp only [Expr.eval, get_cons_zero, get_cons_succ])
    refine bind_congr_eq (congrArg (simulateQ (primElim0 P)) (comp_query_eval_congr _ (by
        simp only [Expr.eval, get_cons_zero, get_cons_succ, hp]
        exact congrArg (fun a => (mk, a, (env.get (Ext.wk p)).2.2.2.2.2.2.2.2.2.1))
          (by simpa only [v, ext_step_wk, ext_refl_wk, get_cons_zero, get_cons_succ] using hAdEq)))) fun aeadCt _ => ?_
    rw [finishAuthM5SendNoPHC_elim P _ _ _ _ _ _ _ _ _ _ _ _
      (by simpa only [ShElimInv, shOf, hmst, v, Expr.eval, ext_step_wk, get_cons_succ] using hSh)]
    simp only [simulateQ_pure, map_pure]
    refine congrArg (fun r : RSM5.denote => pure (r, shOf P (m5IdealS r.2))) ?_
    exact finishAuthM5SendNoPE_eq
      (by simp only [Expr.eval, get_cons_zero, get_cons_succ, hp])
      (by simp only [Expr.eval, get_cons_zero, get_cons_succ, hck])
      (by simp only [Expr.eval, get_cons_zero, get_cons_succ, hck])
      (by simp only [Expr.eval, get_cons_zero, get_cons_succ])
      (by simp only [Expr.eval, get_cons_zero, get_cons_succ])
      (by simp only [Expr.eval, get_cons_zero, get_cons_succ])
      (by simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_zero, get_cons_succ] using hAdEq)
      (by simp only [Expr.eval, get_cons_zero, get_cons_succ])
      (by simp only [Expr.eval, get_cons_zero, get_cons_succ, hp])
      (by simp only [Expr.eval, get_cons_zero, get_cons_succ, hmst])

private theorem ckSendLegSendHC_elim (P : Primitives) (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    (s : ckSendStTy.denote) (x : sendQTy.denote) :
    simulateQ (primElim0 P) ((ckSendLegSendHC S K_on K_ro opk).eval (.cons ((s, x), shOf P
        (m5IdealS s.2.2.2.2)) .nil)) =
      (fun r => (r, shOf P (m5IdealS r.2.2.2.2.2))) <$>
        simulateQ (primElim0 P) ((ckSendLegSendC S K_on K_ro opk).eval (.cons (s, x) .nil)) := by
  unfold ckSendLegSendHC ckSendLegSendC; unfold_v
  simp only [Comp.eval, pure_bind, eval_ite_bool, v, Expr.eval, isSomeE, pkbOpkB?, aNone,
    ext_step_wk, ext_refl_wk, get_cons_zero, get_cons_succ]
  refine sim_ite_map _ _ _ _ _ _ _ ?_ ?_
  · simp only [simulateQ_pure, map_pure]
  · simp only [simulateQ_bind, map_bind]
    rw [prepareAuthM5SendHC_elim P true S K_on K_ro]
    refine bind_congr_eq (congrArg (simulateQ (primElim0 P)) (prepareAuthM5SendKC_ce rfl rfl rfl)) fun p? _ => ?_
    cases p? with
    | none => simp only [simulateQ_pure, map_pure]
    | some _ =>
      simp only [simulateQ_bind, map_bind]
      refine bind_congr_eq (congrArg (simulateQ (primElim0 P)) (sampleCkSendKC_ce rfl rfl rfl rfl)) fun _ _ => ?_
      simp only [simulateQ_pure, map_pure]
      exact bind_congr_map_eq (finishPreparedSendCkHC_elim P _ _ _ _ _ _ _ _ _ rfl rfl rfl
        (by simp only [ShElimInv, shOf, v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_zero, get_cons_succ])) fun _ _ => rfl

private theorem ckSendLegRecvHC_elim (P : Primitives) (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    (mst : authM5StateTy.denote) (x : recvQTy.denote) :
    simulateQ (primElim0 P) ((ckSendLegRecvHC S K_on K_ro opk).eval (.cons ((mst, x), shOf P (m5IdealS mst)) .nil)) =
      (fun r => (r, shOf P (m5IdealS r.2))) <$>
        simulateQ (primElim0 P) ((ckSendLegRecvC S K_on K_ro opk).eval (.cons (mst, x) .nil)) := by
  unfold ckSendLegRecvHC ckSendLegRecvC; unfold_v
  simp only [Comp.eval, pure_bind, Expr.eval, Env.get, simulateQ_bind, map_bind]
  rw [prepareAuthM5RecvHC_elim P true S K_on opk (Var.zero : Var [authM5StateTy, _] _)
    (Var.zero : Var [recvQTy, authM5StateTy, _] _) (Var.zero : Var [idealShadowTy, recvQTy, authM5StateTy, _] _) _
    (by simp only [ShElimInv, shOf, v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_zero, get_cons_succ])]
  refine bind_congr_eq (congrArg (simulateQ (primElim0 P)) (prepareAuthM5RecvKC_ce rfl rfl)) fun p? hp? => ?_
  cases p? with
  | none => simp only [simulateQ_pure, map_pure, v, Expr.eval, aNone, ext_step_wk, ext_refl_wk, get_cons_zero, get_cons_succ]
  | some p =>
    simp only [simulateQ_bind, map_bind, v, Expr.eval, ext_refl_wk, get_cons_zero]
    have hTag := prepareAuthM5RecvKC_idealS true S K_on opk (Var.zero : Var [authM5StateTy, _] _)
      (Var.zero : Var [recvQTy, authM5StateTy, _] _) _ (mem_support_simulateQ _ _ hp?)
    refine bind_congr_eq (congrArg (simulateQ (primElim0 P)) (evalRecvScheduleG3_7KC_ce rfl rfl)) fun sr _ => ?_
    simp only [map_eq_bind_pure_comp, Function.comp_def]
    refine bind_congr_eq (congrArg (simulateQ (primElim0 P)) (finishAuthM5RecvKC_ce (by simp) rfl)) fun r hr => ?_
    have hR := finishAuthM5RecvKC_idealS true S K_on _ _ _ (mem_support_simulateQ _ _ hr)
    simp only [simulateQ_pure]
    exact congrArg pure (Prod.ext rfl (by simp only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_zero, get_cons_succ, hR, hTag]))

attribute [local irreducible] syncCkSendShadowRespC syncMkSendShadowRespC AuthM5KBase.syncM5ShadowRespC

private theorem syncCkSendShadowRespC_idealS (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (resE : Expr pqAtomicOps Γ (embedTy (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authRespTy ckSendStTy)))
    (roBothE : Expr pqAtomicOps Γ AuthCoreK.roBothAvlTy) (env : Env Γ)
    {q : (AuthCoreK.authRespAtomicTy.prod ckSendShadowStTy).denote}
    (hq : q ∈ support ((syncCkSendShadowRespC cap resE roBothE).eval env)) :
    ckSendIdealS q.2 = m5AtomicIdealS (resE.eval env).2.2.2.2.2 := by
  unfold syncCkSendShadowRespC at hq
  simp only [Comp.eval, pure_bind, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hq
  rcases hq with ⟨_, _, rfl⟩; rfl

private theorem ckSendArm_sendH_elim (P : Primitives) (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (xv : AuthCoreK.authSendQAtomicTy.denote) (sR : ckSendShadowStTy.denote) (qv : AuthCoreK.authQueryAtomicTy.denote) :
    simulateQ (primElim0 P) ((ckSendArm_sendH S F opk).eval (.cons xv (.cons (sR, embedVal idealShadowTy (shOf P
        (ckSendIdealS sR))) (.cons qv .nil)))) =
    Prod.map id (fun s' => (s', embedVal idealShadowTy (shOf P (ckSendIdealS s')))) <$>
      simulateQ (primElim0 P) ((ckSendArm_send S F opk).eval (.cons xv (.cons sR (.cons qv .nil)))) := by
  unfold ckSendArm_sendH ckSendArm_send
  exact shadowBindC_elim_lift (primElim0 P) P ckSendIdealS
    (liftM5Comp1 tlAuthPrim (ckSendLegSendHC S F.K_on F.K_ro opk) (.pair (.pair (.fst .v1) .v0) .v2))
    (liftM5Comp1 tlAuthPrim (ckSendLegSendC S F.K_on F.K_ro opk) (.pair (.fst .v1) .v0))
    (syncCkSendShadowRespC F.K_cap .v0 (.snd .v2))
    (fun u : (embedTy (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authRespTy ckSendStTy)).denote => m5AtomicIdealS u.2.2.2.2.2)
    xv sR (.cons qv .nil) (by
      rw [liftM5Comp1_eval tlAuthPrim tlAuthPrim_unsup, liftM5Comp1_eval tlAuthPrim tlAuthPrim_unsup]
      simp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get, simulateQ_map]
      rw [projVal_prod, projVal_prod, projVal_embedVal]; dsimp only
      change embedVal _ <$> simulateQ (primElim0 P) ((ckSendLegSendHC S F.K_on F.K_ro opk).eval
        (.cons ((projVal ckSendStTy sR.1, projVal sendQTy xv), shOf P (m5IdealS
            (projVal ckSendStTy sR.1).2.2.2.2)) .nil)) = _
      rw [ckSendLegSendHC_elim P S F.K_on F.K_ro opk]; simp only [Functor.map_map]; congr 1; funext r
      exact Prod.ext rfl (congrArg (fun x => embedVal idealShadowTy (shOf P x))
        (by change m5IdealS r.2.2.2.2.2 = m5IdealS (projVal authM5StateTy (embedVal authM5StateTy r.2.2.2.2.2)); rw [projVal_embedVal])))
    (fun u _ _ hq => syncCkSendShadowRespC_idealS F.K_cap .v0 (.snd .v2) (.cons u (.cons xv (.cons sR
        (.cons qv .nil)))) (mem_support_simulateQ (primElim0 P) _ hq))

private theorem ckSendArm_recvH_elim (P : Primitives) (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (xv : AuthCoreK.authRecvQAtomicTy.denote) (sR : ckSendShadowStTy.denote) (qv : AuthCoreK.authQueryAtomicTy.denote) :
    simulateQ (primElim0 P) ((ckSendArm_recvH S F opk).eval (.cons xv (.cons (sR, embedVal idealShadowTy (shOf P
        (ckSendIdealS sR))) (.cons qv .nil)))) =
    Prod.map id (fun s' => (s', embedVal idealShadowTy (shOf P (ckSendIdealS s')))) <$>
      simulateQ (primElim0 P) ((ckSendArm_recv S F opk).eval (.cons xv (.cons sR (.cons qv .nil)))) := by
  unfold ckSendArm_recvH ckSendArm_recv
  exact shadowBindC_elim_lift (primElim0 P) P ckSendIdealS
    (liftM5Comp1 tlAuthPrim (ckSendLegRecvHC S F.K_on F.K_ro opk) (.pair (.pair (ckAtomMstE (.fst .v1)) .v0) .v2))
    (liftM5Comp1 tlAuthPrim (ckSendLegRecvC S F.K_on F.K_ro opk) (.pair (ckAtomMstE (.fst .v1)) .v0))
    (.bind (AuthM5KBase.syncM5ShadowRespC F.K_cap .v0 (.snd .v2)) (.ret (.pair (.fst .v0) (ckAtomRebuildShadowE
        (.fst .v3) (.snd .v0)))))
    (fun u : (embedTy RSM5).denote => m5AtomicIdealS u.2) xv sR (.cons qv .nil) (by
      rw [liftM5Comp1_eval tlAuthPrim tlAuthPrim_unsup, liftM5Comp1_eval tlAuthPrim tlAuthPrim_unsup]
      simp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get, simulateQ_map]
      rw [projVal_prod, projVal_prod, projVal_embedVal]; dsimp only
      change embedVal _ <$> simulateQ (primElim0 P) ((ckSendLegRecvHC S F.K_on F.K_ro opk).eval
        (.cons ((projVal authM5StateTy sR.1.2.2.2.2, projVal recvQTy xv), shOf P (m5IdealS
            (projVal authM5StateTy sR.1.2.2.2.2))) .nil)) = _
      rw [ckSendLegRecvHC_elim P S F.K_on F.K_ro opk]; simp only [Functor.map_map]; congr 1; funext r
      exact Prod.ext rfl (congrArg (fun x => embedVal idealShadowTy (shOf P x))
        (by change m5IdealS r.2 = m5IdealS (projVal authM5StateTy (embedVal authM5StateTy r.2)); rw [projVal_embedVal])))
    (fun u _ _ hq => by
      have hq' := mem_support_simulateQ (primElim0 P) _ hq
      simp only [Comp.eval, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hq'
      rcases hq' with ⟨⟨_, _⟩, hv, rfl⟩
      exact syncM5ShadowRespC_idealS F.K_cap .v0 (.snd .v2) (.cons u (.cons xv (.cons sR (.cons qv .nil)))) hv)

set_option maxHeartbeats 600000 in
private theorem ckSendKindHandleCH_step (P : Primitives) (S : Setup) (F : AuthKindFuels)
    (sR : ckSendShadowStTy.denote) (t : AuthQuery S) :
    simulateQ (primElim0 P) ((ckSendKindHandleCH S F).eval (.cons (sR, embedVal idealShadowTy (shOf P
        (ckSendIdealS sR))) (.cons ((authCodec S).qenc t) .nil))) =
    Prod.map id (fun s' => (s', embedVal idealShadowTy (shOf P (ckSendIdealS s')))) <$>
      simulateQ (primElim0 P) ((ckSendKindHandleC S F).eval (.cons sR (.cons ((authCodec S).qenc t) .nil))) := by
  unfold ckSendKindHandleCH ckSendKindHandleC
  erw [dispatchAuthQ_eval_qenc (Γ := [ckSendShadowStHTy, (authCodec S).Q]) (.var (.succ .zero)) _ t rfl,
      dispatchAuthQ_eval_qenc (Γ := [ckSendShadowStTy, (authCodec S).Q]) (.var (.succ .zero)) _ t rfl]
  have hBaseArm : ∀ {arg : PT}
      (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ], Var Γ₁ authM5StateTy → Var Γ₂ arg →
        Comp pqxdhOps pqPrimIface Δ RSM5),
      (∀ (mst : authM5StateTy.denote) (xv : arg.denote) (r : RSM5.denote),
        r ∈ support ((step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
          (.zero : Var [authM5StateTy, .prod authM5StateTy arg] _) (.zero : Var [arg, authM5StateTy,
              .prod authM5StateTy arg] _)).eval
            (.cons xv (.cons mst (.cons (mst, xv) .nil)))) → m5IdealS r.2 = m5IdealS mst) →
      ∀ (xv : (embedTy arg).denote),
        simulateQ (primElim0 P) ((AuthShadowWrapH.shadowArmC (sh := shA) (ckSendBaseArmC S step)).eval
            (.cons xv (.cons (sR, embedVal idealShadowTy (shOf P (ckSendIdealS sR))) (.cons
                ((authCodec S).qenc t) .nil)))) =
        Prod.map id (fun s' => (s', embedVal idealShadowTy (shOf P (ckSendIdealS s')))) <$>
          simulateQ (primElim0 P) ((ckSendBaseArmC S step).eval (.cons xv (.cons sR (.cons ((authCodec S).qenc t) .nil)))) := by
    intro arg step hPres xv
    refine shadowArmC_elim_lift (primElim0 P) P ckSendIdealS _ xv sR _ fun p hp => ?_
    have hp' := mem_support_simulateQ _ _ hp; unfold ckSendBaseArmC at hp'
    simp only [Comp.eval, liftM5Comp1_eval tlAuthPrim tlAuthPrim_unsup, mem_support_bind_iff,
      support_pure, Set.mem_singleton_iff, support_map, Set.mem_image] at hp'
    rcases hp' with ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    simp only [letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.eval, pure_bind] at hr
    simpa only [ckSendIdealS, m5AtomicIdealS, embedVal_rsm5_snd, projVal_embedVal_m5,
      ckAtomSetMstE, Expr.eval, Expr.v0, Env.get] using hPres (projVal authM5StateTy sR.1.2.2.2.2) (projVal arg xv) r hr
  cases t with
  | initPrin _ => exact hBaseArm _ (fun _ _ _ h => m5InitPrin1KeyB_idealS true F.K_on _ _ _ h) _
  | corruptIK _ => exact hBaseArm _ (fun _ _ _ h => m5CorruptB_idealS true F.K_on _ _ _ h) _
  | genSPK _ _ => exact hBaseArm _ (fun _ _ _ h => m5GenSpkB_idealS true F.K_on _ _ _ h) _
  | genOPK _ _ _ => exact hBaseArm _ (fun _ _ _ h => m5GenOpkB_idealS true F.K_on _ _ _ h) _
  | registerKey _ => exact hBaseArm _ (fun _ _ _ h => m5RegisterB_idealS true _ _ _ h) _
  | revealDhSecrets =>
    exact shadowArmC_elim_lift (primElim0 P) P ckSendIdealS _ _ sR _ fun _ hp => by
      have hp' := mem_support_simulateQ _ _ hp
      simp only [Comp.eval, support_pure, Set.mem_singleton_iff] at hp'
      subst hp'
      rfl
  | roQuery sec =>
    exact shadowArmC_elim_lift (primElim0 P) P ckSendIdealS (ckSendArm_roQuery S F) sec sR _ fun _ hp => by
      have hp' := mem_support_simulateQ _ _ hp; unfold ckSendArm_roQuery at hp'
      simp only [Comp.eval, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp'; rcases hp' with ⟨_, hq, rfl⟩
      have h := roM5ShadowArmC_idealS aiAuthPrim true F.K_cap _ _ _ hq
      dsimp only [ckSendIdealS, m5ShadowIdealS, ckAtomRebuildShadowE, ckAtomSetMstE, ckAtomMstE,
        Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get] at h ⊢; exact h
  | roRootQuery rk dh =>
    exact shadowArmC_elim_lift (primElim0 P) P ckSendIdealS (ckSendArm_roRootQuery S F) (rk, dh) sR _ fun _ hp => by
      have hp' := mem_support_simulateQ _ _ hp; unfold ckSendArm_roRootQuery at hp'
      simp only [Comp.eval, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp'; rcases hp' with ⟨_, hq, rfl⟩
      have h := roRootM5ShadowArmC_idealS aiAuthPrim true F.K_cap _ _ _ hq
      dsimp only [ckSendIdealS, m5ShadowIdealS, ckAtomRebuildShadowE, ckAtomSetMstE, ckAtomMstE,
        Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get] at h ⊢; exact h
  | sendOPK _ _ _ _ _ => exact ckSendArm_sendH_elim P S F true _ sR _
  | sendNoOPK _ _ _ _ _ => exact ckSendArm_sendH_elim P S F false _ sR _
  | recvOPK _ _ _ _ => exact ckSendArm_recvH_elim P S F true _ sR _
  | recvNoOPK _ _ _ _ => exact ckSendArm_recvH_elim P S F false _ sR _

theorem prfCkSend1KeyKindProgH_forgetSim (P : Primitives) (S : Setup) (b : QueryBudget)
    (x : (Ty.prod (PB 32) (PB 32)).denote) :
    ForgetSimUnderPhi (primElim0 P) (prfCkSend1KeyKindProgH S b) (prfCkSend1KeyKindProg S b)
      Prod.fst (m := 0) (fun _ _ => False) (fun _ => 0) x
      (fun _ s => s.2 = embedVal idealShadowTy (shOf P (ckSendIdealS s.1))) :=
  mkShadowForgetSim (primElim0 P) P ckSendIdealS _ _ _ _ _ _ x
    (shadowInitC_elim_lift (primElim0 P) P ckSendIdealS (ckSendKindInitC S b) (.cons x .nil) fun _ hp => by
      have hp' := mem_support_simulateQ _ _ hp; unfold ckSendKindInitC at hp'; simp only [Comp.eval] at hp'
      have hEnv : Env.cons x Env.nil = embedEnv (.cons (projVal (.prod (B 32) (B 32)) x) .nil) := by simp [embedEnv, embedVal_projVal]
      rw [hEnv, mapComp_eval tlAuthPrim (ckSendInitDslK S b.q_total) (by simp [ckSendInitDslK, bindV, samplePrim, Comp.queries])] at hp'
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff, support_map, Set.mem_image] at hp'
      rcases hp' with ⟨_, ⟨_, h1, rfl⟩, rfl⟩
      simp only [ckSendInitDslK, bindV, Comp.eval, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h1
      rcases h1 with ⟨_, _, _, _, rfl⟩
      simp only [ckSendIdealS, m5AtomicIdealS, m5IdealS, Expr.eval, Expr.v0, Env.get, embedVal_ckSendInit,
        projVal_embedVal_m5, AuthM5KBase.emptyAuthM5StateE, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.emptyAuthHybridStE,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsMk])
    (fun sR t => ckSendKindHandleCH_step P S (AuthKindFuels.ofBudget S b) sR t)
    (fun sR sh bv => shadowFstC_elim_lift (primElim0 P) (ckSendKindFinishC S (AuthKindFuels.ofBudget S b)) sR sh
        (.cons bv .nil))

theorem prfCkSend1KeyKindProgH_elim (P : Primitives) (S : Setup) (b : QueryBudget)
    (A : Unit → OracleComp (unifSpec + authSpec S) Bool) (a c : Bytes) :
    simulateQ (primElim0 P) ((prfCkSend1KeyKindProgH S b).eval A (a, c)) =
      simulateQ (primElim0 P) ((prfCkSend1KeyKindProg S b).eval A (a, c)) :=
  (prfCkSend1KeyKindProgH_forgetSim P S b (a, c)).eval_eq (primElim0 P) A (fun _ j => j.elim0)

/-! ## Section 3: `prfMkSend1KeyKindProgH` Elimination Refinement -/

/-- The raw ideal-session list inside `mkSendShadowStTy`. -/
@[expose, reducible] def mkSendIdealS (s : mkSendShadowStTy.denote) : List idealAuthSessionTy.denote :=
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
    (hs : env'.get (Ext.wk s') = env.get (Ext.wk s)) (hp : env'.get (Ext.wk p') = env.get (Ext.wk p))
    (hms : env'.get (Ext.wk mkSeed') = env.get (Ext.wk mkSeed)) (hck : env'.get (Ext.wk ck1_1') = env.get
        (Ext.wk ck1_1))
    (hSh : ShElimInv P ((v sh).eval env') (m5IdealS ((v s).eval env).2.2.2.2)) :
    simulateQ (φMkL P) ((finishPreparedSendMkChalHC s' p' mkSeed' ck1_1' sh (Δ := Δ')).eval env') =
      (fun r => (r, shOf P (m5IdealS r.2.2.2.2.2))) <$>
        simulateQ (φMkL P) ((finishPreparedSendMkChalKC s p mkSeed ck1_1 (Δ := Δ)).eval env) := by
  unfold finishPreparedSendMkChalHC finishPreparedSendMkChalKC; unfold_v
  simp only [Comp.eval, pure_bind, simulateQ_bind, map_bind]
  refine bind_congr_eq (congrArg (simulateQ (φMkL P)) (by
    rw [eval_liftPrimComp, eval_liftPrimComp]; exact congrArg _ (comp_query_eval_congr _ (by
      simp only [v, Expr.eval, ext_step_wk, get_cons_succ, hp]; rfl)))) fun sp? _ => ?_
  simp only [v, Expr.eval, aNone, ext_step_wk, ext_refl_wk, get_cons_zero, get_cons_succ]
  cases sp? with
  | none =>
    simp only [simulateQ_pure, map_pure]
    have hPers := m5PersistPreparedSendE_eq
      (ρ' := (Env.cons Option.none (.cons ((env.get (Ext.wk s)).2.2.1 + 1) (.cons (env.get (Ext.wk s)).2.2.2.2
        (.cons (env.get (Ext.wk s)).2.2.2.1 (.cons (env.get (Ext.wk s)).2.2.1 (.cons (env.get (Ext.wk s)).2.1 (.cons
            (env.get (Ext.wk s)).1 env')))))) : Env ((_root_.SignalPqxdh.LegacyCosted.PTag.spqrInitSend 1024 authMaxWireLen).cod :: _)))
      (ρ := (Env.cons Option.none (.cons ((env.get (Ext.wk s)).2.2.1 + 1) (.cons (env.get (Ext.wk s)).2.2.2.2
        (.cons (env.get (Ext.wk s)).2.2.2.1 (.cons (env.get (Ext.wk s)).2.2.1 (.cons (env.get (Ext.wk s)).2.1 (.cons
            (env.get (Ext.wk s)).1 env)))))) : Env ((_root_.SignalPqxdh.LegacyCosted.PTag.spqrInitSend 1024 authMaxWireLen).cod :: _)))
      (mst' := .var (.succ (.succ .zero))) (mst := .var (.succ (.succ .zero))) (p' := v p') (p := v p)
      rfl (by simp only [v, Expr.eval, ext_step_wk, get_cons_succ, hp])
    refine congrArg pure (Prod.ext (Prod.ext rfl (by
      simp only [hs]
      exact congrArg (fun m => ((env.get (Ext.wk s)).1, (env.get (Ext.wk s)).2.1,
        (env.get (Ext.wk s)).2.2.1 + 1, (env.get (Ext.wk s)).2.2.2.1, m)) hPers)) ?_)
    have hPersId : m5IdealS ((AuthM5KBase.m5PersistPreparedSendE (.var (.succ (.succ .zero))) (v p)).eval
        (Env.cons Option.none (.cons ((env.get (Ext.wk s)).2.2.1 + 1) (.cons (env.get (Ext.wk s)).2.2.2.2
          (.cons (env.get (Ext.wk s)).2.2.2.1 (.cons (env.get (Ext.wk s)).2.2.1 (.cons (env.get (Ext.wk s)).2.1 (.cons
              (env.get (Ext.wk s)).1 env)))))) : Env ((_root_.SignalPqxdh.LegacyCosted.PTag.spqrInitSend 1024 authMaxWireLen).cod :: _))) =
        m5IdealS (env.get (Ext.wk s)).2.2.2.2 := by rw [m5IdealS_m5PersistPreparedSendE]; rfl
    simp only [v, ext_step_wk] at hPersId
    simpa only [ShElimInv, shOf, hPersId, v, Expr.eval, ext_step_wk, get_cons_succ] using hSh
  | some sp =>
    simp only [simulateQ_bind, map_bind]
    refine bind_congr_eq (congrArg (simulateQ (φMkL P)) (sampleMkSendChalKC_ce
      (by simp only [hs, ext_step_wk, ext_refl_wk, get_cons_zero, get_cons_succ])
      (by simp only [hs, ext_step_wk, ext_refl_wk, get_cons_zero, get_cons_succ])
      (by simp only [hp, ext_refl_wk, get_cons_zero]) (by simp only [hms, ext_step_wk, get_cons_succ]) rfl)) fun mk _ => ?_
    have hAdEq :
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.firstMsgADE
          (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.peIkAPk (AuthM5KBase.pmsUEntry (v p')))
          (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbIkB (AuthM5KBase.pmsBundle (v p')))
          (AuthM5KBase.pmsEphAPk (v p')) (.var (.succ (.succ .zero)))).eval
          (.cons mk (.cons (env.get (Ext.wk p)).2.2.2.1.2.1 (.cons sp.2.2 (.cons sp.2.1 (.cons sp (Env.cons (Option.some sp)
            (.cons ((env'.get (Ext.wk s')).2.2.1 + 1) (.cons (env'.get (Ext.wk s')).2.2.2.2
            (.cons (env'.get (Ext.wk s')).2.2.2.1 (.cons (env'.get (Ext.wk s')).2.2.1 (.cons (env'.get (Ext.wk s')).2.1 (.cons
                (env'.get (Ext.wk s')).1 env')))))) : Env ((_root_.SignalPqxdh.LegacyCosted.PTag.spqrInitSend 1024 authMaxWireLen).cod :: _))))))) =
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.firstMsgADE
          (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.peIkAPk (AuthM5KBase.pmsUEntry (v p)))
          (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbIkB (AuthM5KBase.pmsBundle (v p)))
          (AuthM5KBase.pmsEphAPk (v p)) (.var (.succ (.succ .zero)))).eval
          (.cons mk (.cons (env.get (Ext.wk p)).2.2.2.1.2.1 (.cons sp.2.2 (.cons sp.2.1 (.cons sp (Env.cons (Option.some sp)
            (.cons ((env.get (Ext.wk s)).2.2.1 + 1) (.cons (env.get (Ext.wk s)).2.2.2.2
            (.cons (env.get (Ext.wk s)).2.2.2.1 (.cons (env.get (Ext.wk s)).2.2.1 (.cons (env.get (Ext.wk s)).2.1 (.cons
                (env.get (Ext.wk s)).1 env)))))) : Env ((_root_.SignalPqxdh.LegacyCosted.PTag.spqrInitSend 1024 authMaxWireLen).cod :: _))))))) :=
      firstMsgADE_eval_eq
        (by simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.peIkAPk, AuthM5KBase.pmsUEntry, v, Expr.eval, ext_step_wk, get_cons_succ, hp])
        (by simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbIkB, AuthM5KBase.pmsBundle, v, Expr.eval, ext_step_wk, get_cons_succ, hp])
        (by simp only [v, Expr.eval, ext_step_wk, get_cons_succ, hp])
        (by simp only [Expr.eval, get_cons_zero, get_cons_succ])
    refine bind_congr_eq (congrArg (simulateQ (φMkL P)) (by
      rw [eval_liftPrimComp, eval_liftPrimComp]; exact congrArg _ (comp_query_eval_congr _ (by
        simp only [Expr.eval, get_cons_zero, get_cons_succ, hp]
        exact congrArg (fun a => (mk, a, (env.get (Ext.wk p)).2.2.2.2.2.2.2.2.2.1))
          (by simpa only [v, ext_step_wk, ext_refl_wk, get_cons_zero, get_cons_succ] using hAdEq))))) fun aeadCt _ => ?_
    rw [simulateQ_primElimL_liftPrimComp, finishAuthM5SendNoPHC_elim P _ _ _ _ _ _ _ _ _ _ _ _
      (by simpa only [ShElimInv, shOf, hs, v, Expr.eval, ext_step_wk, get_cons_succ, get_cons_zero] using hSh)]
    simp only [simulateQ_pure, map_pure, _root_.SignalPqxdh.Security.FgGapDh.embedPrim, OracleComp.construct_pure,
        pure_bind, hs, hp]
    refine congrArg (fun r : RSM5.denote => (pure ((r.1, ((env.get (Ext.wk s)).1, (env.get (Ext.wk s)).2.1,
      (env.get (Ext.wk s)).2.2.1 + 1,
      if (env.get (Ext.wk p)).2.2.2.1.2.1 = true then ((env.get (Ext.wk p)).1, (env.get (Ext.wk s)).2.2.1) :: (env.get
          (Ext.wk s)).2.2.2.1
      else (env.get (Ext.wk s)).2.2.2.1, r.2)), shOf P (m5IdealS r.2)) : OracleComp (PrimBaseSpec + msgKeyPrfOracle.spec) _)) ?_
    exact finishAuthM5SendNoPE_eq
      (by simp only [Expr.eval, get_cons_succ, hp]) (by simp only [Expr.eval, get_cons_succ, hms])
      (by simp only [Expr.eval, get_cons_succ, hck])
      (by simp only [Expr.eval, get_cons_zero, get_cons_succ])
      (by simp only [Expr.eval, get_cons_zero, get_cons_succ])
      (by simp only [Expr.eval, get_cons_zero, get_cons_succ])
      (by simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_zero, get_cons_succ, hs] using hAdEq)
      (by simp only [Expr.eval, get_cons_zero])
      (by simp only [Expr.eval, get_cons_succ, hp])
      (by simp only [Expr.eval, get_cons_zero, get_cons_succ])

private theorem mkSendLegSendHC_elim (P : Primitives) (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    (s : mkSendStTy.denote) (x : sendQTy.denote) :
    simulateQ (φMkL P) ((mkSendLegSendHC S K_on K_ro opk).eval (.cons ((s, x), shOf P (m5IdealS s.2.2.2.2)) .nil)) =
      (fun r => (r, shOf P (m5IdealS r.2.2.2.2.2))) <$>
        simulateQ (φMkL P) ((mkSendLegSendC S K_on K_ro opk).eval (.cons (s, x) .nil)) := by
  unfold mkSendLegSendHC mkSendLegSendC; unfold_v
  simp only [Comp.eval, pure_bind, eval_ite_bool, v, Expr.eval, isSomeE, pkbOpkB?, aNone,
    ext_step_wk, ext_refl_wk, get_cons_zero, get_cons_succ]
  refine sim_ite_map _ _ _ _ _ _ _ ?_ ?_
  · simp only [simulateQ_pure, map_pure]
  · simp only [simulateQ_bind, map_bind]
    rw [simulateQ_primElimL_liftPrimComp, simulateQ_primElimL_liftPrimComp,
        prepareAuthM5SendHC_elim P true S K_on K_ro]
    refine bind_congr_eq (congrArg (fun c => _root_.SignalPqxdh.Security.FgGapDh.embedPrim (spec := msgKeyPrfOracle.spec) (simulateQ (primElim0 P) c))
      (prepareAuthM5SendKC_ce rfl rfl rfl)) fun p? _ => ?_
    cases p? with
    | none => simp only [simulateQ_pure, map_pure]
    | some _ =>
      simp only [simulateQ_bind, map_bind]
      refine bind_congr_eq (by
        rw [eval_liftPrimComp, eval_liftPrimComp]
        exact congrArg (fun c => simulateQ (φMkL P) (_root_.SignalPqxdh.Security.FgGapDh.embedPrim (spec := msgKeyPrfOracle.spec) c))
          (sampleCkG3_7KC_ce rfl rfl)) fun _ _ => ?_
      exact finishPreparedSendMkChalHC_elim P _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl
        (by simp only [ShElimInv, shOf, v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_zero, get_cons_succ])

set_option maxHeartbeats 400000 in
private theorem mkSendLegRecvHC_elim (P : Primitives) (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    (s : mkSendStTy.denote) (x : recvQTy.denote) :
    simulateQ (φMkL P) ((mkSendLegRecvHC S K_on K_ro opk).eval (.cons ((s, x), shOf P (m5IdealS s.2.2.2.2)) .nil)) =
      (fun r => (r, shOf P (m5IdealS r.2.2.2.2.2))) <$>
        simulateQ (φMkL P) ((mkSendLegRecvC S K_on K_ro opk).eval (.cons (s, x) .nil)) := by
  unfold mkSendLegRecvHC mkSendLegRecvC; unfold_v
  simp only [Comp.eval, pure_bind, Expr.eval, Env.get, simulateQ_bind, map_bind]
  rw [simulateQ_primElimL_liftPrimComp, simulateQ_primElimL_liftPrimComp,
    prepareAuthM5RecvHC_elim P true S K_on opk _ _ _ _ (by simp only [ShElimInv, shOf, v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_zero, get_cons_succ])]
  refine bind_congr_eq (congrArg (fun c => _root_.SignalPqxdh.Security.FgGapDh.embedPrim (spec := msgKeyPrfOracle.spec) (simulateQ (primElim0 P) c))
    (prepareAuthM5RecvKC_ce rfl rfl)) fun p? hp? => ?_
  cases p? with
  | none => simp only [simulateQ_pure, map_pure, v, Expr.eval, aNone, ext_step_wk, ext_refl_wk, get_cons_zero, get_cons_succ]
  | some p =>
    simp only [simulateQ_bind, map_bind, v, Expr.eval, ext_refl_wk, get_cons_zero]
    have hTag := prepareAuthM5RecvKC_idealS true S K_on opk (Var.zero : Var [authM5StateTy, _, _, _, _, _, _, _, _] _)
      (Var.zero : Var [recvQTy, _, _] _) _ (mem_support_simulateQ _ _ (mem_support_embedPrim _ hp?))
    refine bind_congr_eq (congrArg (simulateQ (φMkL P)) (evalRecvScheduleMkChalKC_ce rfl rfl rfl rfl)) fun sr _ => ?_
    simp only [map_eq_bind_pure_comp, Function.comp_def]
    rw [simulateQ_primElimL_liftPrimComp, simulateQ_primElimL_liftPrimComp]
    refine bind_congr_eq (congrArg (fun c => _root_.SignalPqxdh.Security.FgGapDh.embedPrim (spec := msgKeyPrfOracle.spec) (simulateQ (primElim0 P) c))
      (finishAuthM5RecvKC_ce rfl rfl)) fun r hr => ?_
    have hR := finishAuthM5RecvKC_idealS true S K_on
      (Var.zero : Var [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvFinishTagTy, m5RecvSchedResTy,
          preparedM5RecvTy, .opt preparedM5RecvTy,
        authM5StateTy, AuthM5KSend.slotOfSidTy, .nat, .nat, .bool, idealShadowTy, recvQTy, mkSendStTy, .prod (.prod mkSendStTy recvQTy) idealShadowTy] _)
      (.var (.succ .zero)) _ (mem_support_simulateQ _ _ (mem_support_embedPrim _ hr))
    simp only [simulateQ_pure]
    exact congrArg pure (Prod.ext (by simp only [ext_step_wk, ext_refl_wk, get_cons_zero, get_cons_succ])
      (by simp only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_zero, get_cons_succ, hR, hTag]))

private theorem syncMkSendShadowRespC_idealS (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (resE : Expr pqAtomicOps Γ (embedTy (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authRespTy mkSendStTy)))
    (roBothE : Expr pqAtomicOps Γ AuthCoreK.roBothAvlTy) (env : Env Γ)
    {q : (AuthCoreK.authRespAtomicTy.prod mkSendShadowStTy).denote}
    (hq : q ∈ support ((syncMkSendShadowRespC cap resE roBothE).eval env)) :
    mkSendIdealS q.2 = m5AtomicIdealS (resE.eval env).2.2.2.2.2 := by
  unfold syncMkSendShadowRespC at hq
  simp only [Comp.eval, pure_bind, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hq
  rcases hq with ⟨_, _, rfl⟩; rfl

private theorem mkSendArm_legH_elim (P : Primitives) (_S : Setup) (F : AuthKindFuels) {arg : PT}
    (legH : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface [.prod (.prod mkSendStTy arg) idealShadowTy]
      (.prod (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authRespTy mkSendStTy) idealShadowTy))
    (legC : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface [.prod mkSendStTy arg]
      (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authRespTy mkSendStTy))
    (hLeg : ∀ s x, simulateQ (φMkL P) (legH.eval (.cons ((s, x), shOf P (m5IdealS s.2.2.2.2)) .nil)) =
      (fun r => (r, shOf P (m5IdealS r.2.2.2.2.2))) <$> simulateQ (φMkL P) (legC.eval (.cons (s, x) .nil)))
    (xv : (embedTy arg).denote) (sR : mkSendShadowStTy.denote) (qv : AuthCoreK.authQueryAtomicTy.denote) :
    simulateQ (φMk P) ((AuthShadowWrapH.shadowBindC
        (liftM5Comp1 tlPrfMk legH (.pair (.pair (.fst .v1) .v0) .v2))
        (syncMkSendShadowRespC F.K_cap .v0 (.snd .v2))).eval
          (.cons xv (.cons (sR, embedVal idealShadowTy (shOf P (mkSendIdealS sR))) (.cons qv .nil)))) =
    Prod.map id (fun s' => (s', embedVal idealShadowTy (shOf P (mkSendIdealS s')))) <$>
      simulateQ (φMk P) ((Comp.bind (liftM5Comp1 tlPrfMk legC (.pair (.fst .v1) .v0))
        (syncMkSendShadowRespC F.K_cap .v0 (.snd .v2))).eval (.cons xv (.cons sR (.cons qv .nil)))) :=
  shadowBindC_elim_lift (φMk P) P mkSendIdealS
    (liftM5Comp1 tlPrfMk legH (.pair (.pair (.fst .v1) .v0) .v2))
    (liftM5Comp1 tlPrfMk legC (.pair (.fst .v1) .v0))
    (syncMkSendShadowRespC F.K_cap .v0 (.snd .v2))
    (fun u : (embedTy (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authRespTy mkSendStTy)).denote => m5AtomicIdealS u.2.2.2.2.2)
    xv sR (.cons qv .nil) (by
      have hL1 := liftM5Comp1_eval tlPrfMk tlPrfMk_unsup legH (.pair (.pair (.fst .v1) .v0) .v2)
        (.cons xv (.cons sR (.cons (embedVal idealShadowTy (shOf P (mkSendIdealS sR))) (.cons qv .nil))))
      have hL2 := liftM5Comp1_eval tlPrfMk tlPrfMk_unsup legC (.pair (.fst .v1) .v0) (.cons xv (.cons sR
          (.cons qv .nil)))
      erw [hL1, hL2, simulateQ_map, simulateQ_map]; simp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get]
      rw [projVal_prod, projVal_prod, projVal_embedVal]; dsimp only
      change embedVal _ <$> simulateQ (φMkL P) (legH.eval
        (.cons ((projVal mkSendStTy sR.1, projVal arg xv), shOf P (m5IdealS
            (projVal mkSendStTy sR.1).2.2.2.2)) .nil)) = _
      rw [hLeg]; simp only [Functor.map_map]; congr 1; funext r
      exact Prod.ext rfl (congrArg (fun x => embedVal idealShadowTy (shOf P x))
        (by change m5IdealS r.2.2.2.2.2 = m5IdealS (projVal authM5StateTy (embedVal authM5StateTy r.2.2.2.2.2)); rw [projVal_embedVal])))
    (fun u _ _ hq => syncMkSendShadowRespC_idealS F.K_cap .v0 (.snd .v2) (.cons u (.cons xv (.cons sR
        (.cons qv .nil)))) (mem_support_simulateQ (φMk P) _ hq))

attribute [local irreducible] mkSendLegRecvHC mkSendLegRecvC

set_option maxHeartbeats 600000 in
private theorem mkSendKindHandleCH_step (P : Primitives) (S : Setup) (F : AuthKindFuels)
    (sR : mkSendShadowStTy.denote) (t : AuthQuery S) :
    simulateQ (φMk P) ((mkSendKindHandleCH S F).eval (.cons (sR, embedVal idealShadowTy (shOf P (mkSendIdealS sR)))
        (.cons ((authCodec S).qenc t) .nil))) =
    Prod.map id (fun s' => (s', embedVal idealShadowTy (shOf P (mkSendIdealS s')))) <$>
      simulateQ (φMk P) ((mkSendKindHandleC S F).eval (.cons sR (.cons ((authCodec S).qenc t) .nil))) := by
  unfold mkSendKindHandleCH mkSendKindHandleC
  erw [dispatchAuthQ_eval_qenc (Γ := [mkSendShadowStHTy, (authCodec S).Q]) (.var (.succ .zero)) _ t rfl,
      dispatchAuthQ_eval_qenc (Γ := [mkSendShadowStTy, (authCodec S).Q]) (.var (.succ .zero)) _ t rfl]
  have hBaseArm : ∀ {arg : PT}
      (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ], Var Γ₁ authM5StateTy → Var Γ₂ arg →
        Comp pqxdhOps pqPrimIface Δ RSM5),
      (∀ (mst : authM5StateTy.denote) (xv : arg.denote) (r : RSM5.denote),
        r ∈ support ((step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
          (.zero : Var [authM5StateTy, .prod authM5StateTy arg] _) (.zero : Var [arg, authM5StateTy,
              .prod authM5StateTy arg] _)).eval
            (.cons xv (.cons mst (.cons (mst, xv) .nil)))) → m5IdealS r.2 = m5IdealS mst) →
      ∀ (xv : (embedTy arg).denote),
        simulateQ (φMk P) ((AuthShadowWrapH.shadowArmC (sh := shA) (mkSendBaseArmC S step)).eval
            (.cons xv (.cons (sR, embedVal idealShadowTy (shOf P (mkSendIdealS sR))) (.cons
                ((authCodec S).qenc t) .nil)))) =
        Prod.map id (fun s' => (s', embedVal idealShadowTy (shOf P (mkSendIdealS s')))) <$>
          simulateQ (φMk P) ((mkSendBaseArmC S step).eval (.cons xv (.cons sR (.cons ((authCodec S).qenc t) .nil)))) := by
    intro arg step hPres xv
    refine shadowArmC_elim_lift (φMk P) P mkSendIdealS _ xv sR _ fun p hp => ?_
    unfold mkSendBaseArmC at hp
    simp only [Comp.eval, simulateQ_bind, simulateQ_pure, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at hp
    rcases hp with ⟨w, hw, rfl⟩
    erw [liftM5PrimChal1_tlPrfMk_eval (letV (.fst (.var .zero)) fun mst => letV (.snd (.var
        (.succ .zero))) fun x => step mst x)
      (.pair (mkAtomMstE (.fst .v1)) .v0) (.cons xv (.cons sR (.cons ((authCodec S).qenc t) .nil)))] at hw
    rw [simulateQ_map, simulateQ_primElimL_embedPrim, support_map, Set.mem_image] at hw
    rcases hw with ⟨r, hr, rfl⟩
    have hr1 := mem_support_simulateQ _ _ (mem_support_embedPrim _ hr)
    simp only [letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.eval, pure_bind] at hr1
    simpa only [mkSendIdealS, m5AtomicIdealS, embedVal_rsm5_snd, projVal_embedVal_m5,
      mkAtomSetMstE, Expr.eval, Expr.v0, Env.get] using hPres (projVal authM5StateTy sR.1.2.2.2.2) (projVal arg xv) r hr1
  cases t with
  | initPrin _ => exact hBaseArm _ (fun _ _ _ h => m5InitPrin1KeyB_idealS true F.K_on _ _ _ h) _
  | corruptIK _ => exact hBaseArm _ (fun _ _ _ h => m5CorruptB_idealS true F.K_on _ _ _ h) _
  | genSPK _ _ => exact hBaseArm _ (fun _ _ _ h => m5GenSpkB_idealS true F.K_on _ _ _ h) _
  | genOPK _ _ _ => exact hBaseArm _ (fun _ _ _ h => m5GenOpkB_idealS true F.K_on _ _ _ h) _
  | registerKey _ => exact hBaseArm _ (fun _ _ _ h => m5RegisterB_idealS true _ _ _ h) _
  | revealDhSecrets =>
    exact shadowArmC_elim_lift (φMk P) P mkSendIdealS _ _ sR _ fun _ hp => by
      have hp' := mem_support_simulateQ _ _ hp
      simp only [Comp.eval, support_pure, Set.mem_singleton_iff] at hp'
      subst hp'
      rfl
  | roQuery sec =>
    exact shadowArmC_elim_lift (φMk P) P mkSendIdealS (mkSendArm_roQuery S F) sec sR _ fun _ hp => by
      have hp' := mem_support_simulateQ _ _ hp; unfold mkSendArm_roQuery at hp'
      simp only [Comp.eval, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp'; rcases hp' with ⟨_, hq, rfl⟩
      have h := roM5ShadowArmC_idealS aiPrfMk true F.K_cap _ _ _ hq
      dsimp only [mkSendIdealS, m5ShadowIdealS, mkAtomRebuildShadowE, mkAtomSetMstE, mkAtomMstE,
        Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get] at h ⊢; exact h
  | roRootQuery rk dh =>
    exact shadowArmC_elim_lift (φMk P) P mkSendIdealS (mkSendArm_roRootQuery S F) (rk, dh) sR _ fun _ hp => by
      have hp' := mem_support_simulateQ _ _ hp; unfold mkSendArm_roRootQuery at hp'
      simp only [Comp.eval, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp'; rcases hp' with ⟨_, hq, rfl⟩
      have h := roRootM5ShadowArmC_idealS aiPrfMk true F.K_cap _ _ _ hq
      dsimp only [mkSendIdealS, m5ShadowIdealS, mkAtomRebuildShadowE, mkAtomSetMstE, mkAtomMstE,
        Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get] at h ⊢; exact h
  | sendOPK _ _ _ _ _ => exact mkSendArm_legH_elim P S F _ _ (mkSendLegSendHC_elim P S F.K_on F.K_ro true) _ sR _
  | sendNoOPK _ _ _ _ _ => exact mkSendArm_legH_elim P S F _ _ (mkSendLegSendHC_elim P S F.K_on F.K_ro false) _ sR _
  | recvOPK _ _ _ _ => exact mkSendArm_legH_elim P S F _ _ (mkSendLegRecvHC_elim P S F.K_on F.K_ro true) _ sR _
  | recvNoOPK _ _ _ _ => exact mkSendArm_legH_elim P S F _ _ (mkSendLegRecvHC_elim P S F.K_on F.K_ro false) _ sR _

theorem prfMkSend1KeyKindProgH_forgetSim (P : Primitives) (S : Setup) (b : QueryBudget) :
    ForgetSimUnderPhi (primElimL prfMsgKeysSpec P) (prfMkSend1KeyKindProgH S b)
      (prfMkSend1KeyKindProg S b) Prod.fst (m := 0) (fun _ _ => False) (fun _ => 0) ()
      (fun _ s => s.2 = embedVal idealShadowTy (shOf P (mkSendIdealS s.1))) :=
  mkShadowForgetSim (φMk P) P mkSendIdealS
    (mkSendKindInitCH S b) (mkSendKindHandleCH S (AuthKindFuels.ofBudget S b)) (mkSendKindFinishCH S
        (AuthKindFuels.ofBudget S b))
    (mkSendKindInitC S b) (mkSendKindHandleC S (AuthKindFuels.ofBudget S b)) (mkSendKindFinishC S
        (AuthKindFuels.ofBudget S b)) ()
    (shadowInitC_elim_lift (φMk P) P mkSendIdealS (mkSendKindInitC S b) (.cons () .nil) fun _ hp => by
      have hp' := mem_support_simulateQ _ _ hp; unfold mkSendKindInitC at hp'; simp only [Comp.eval] at hp'
      erw [mapComp_tlPrfMk_eval (mkSendInitDslK S b.q_total) (by simp [mkSendInitDslK, bindV, sampleChal, Comp.queries]) (.cons () .nil)] at hp'
      rw [mem_support_bind_iff] at hp'; rcases hp' with ⟨_, hx, hp'⟩
      erw [support_map, Set.mem_image] at hx; rcases hx with ⟨y, h1, rfl⟩
      simp only [support_pure, Set.mem_singleton_iff] at hp'; subst hp'
      change y ∈ support ((mkSendInitDslK S b.q_total).eval (.cons () .nil)) at h1
      simp only [mkSendInitDslK, bindV, Comp.eval, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h1
      rcases h1 with ⟨_, _, _, _, rfl⟩
      simp only [mkSendIdealS, m5AtomicIdealS, m5IdealS, Expr.eval, Expr.v0, Env.get, embedVal_mkSendInit,
        projVal_embedVal_m5, AuthM5KBase.emptyAuthM5StateE, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.emptyAuthHybridStE,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsMk])
    (fun sR t => mkSendKindHandleCH_step P S (AuthKindFuels.ofBudget S b) sR t)
    (fun sR sh bv => shadowFstC_elim_lift (φMk P) (mkSendKindFinishC S (AuthKindFuels.ofBudget S b)) sR sh
        (.cons bv .nil))

theorem prfMkSend1KeyKindProgH_elim (P : Primitives) (S : Setup) (b : QueryBudget)
    (A : Unit → OracleComp (unifSpec + authSpec S) Bool) :
    simulateQ (primElimL prfMsgKeysSpec P) ((prfMkSend1KeyKindProgH S b).eval A ()) =
      simulateQ (primElimL prfMsgKeysSpec P) ((prfMkSend1KeyKindProg S b).eval A ()) :=
  (prfMkSend1KeyKindProgH_forgetSim P S b).eval_eq (primElimL prfMsgKeysSpec P) A (fun _ j => j.elim0)

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendHRefine
