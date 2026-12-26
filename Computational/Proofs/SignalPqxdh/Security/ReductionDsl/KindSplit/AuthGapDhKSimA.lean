/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.StepSim -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSimBase -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.AtomicLift
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhEvalEq
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSimMisc
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSimRecv
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSimRo
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSimRoRoot
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSimSend
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableSpec

/-!
# Forgetful Step Simulation for One-Key `Auth` Gap-DH and EUF-CMA Reductions

Assembles the per-arm `FgArmSim` contracts into handler step simulations for `a1g2KindProg` and
`a1s2KindProg`, yielding `a1g2KindProg_forgetSim` and `a1s2KindProg_forgetSim`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSimA

open _root_.Computational.Proofs.ReductionDsl.StepSim
  (ForgetSim bumpPred)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift
  (authQenc_eq compRename compRename_eval comp_queries_zero_of_zero embedEnv embedTy embedVal
   embedVal_projVal exprRename exprRename_eval liftAuth1Stage liftAuthHandle_eval liftRen
   mapComp mapComp_eval mapExpr mapExpr_eval projVal projVal_embedVal tlAuthSigDdh)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
  (AuthKindFuels aNoneAtomicE authQueryAtomicTy authRecvQAtomicTy authSendQAtomicTy liftExpr1
   liftExpr2 wk1 wk2)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase
  (AuthBaseAtomOnlineBounded authSimBounds authSimPred dispatchAuthQEval dispatchAuthQ_eval_qenc)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK
  (a1g2KindProg a1g2ShadowStTy a1gArm_corrupt a1gArm_genOPK a1gArm_genSPK a1gArm_initPrin
   a1gArm_recv a1gArm_registerKey a1gArm_revealDh a1gArm_roQuery a1gArm_roRootQuery a1gArm_send
   a1gHaltGuard2E a1gWrapCoreArm a1s2KindProg a1s2ShadowStTy a1sArm_corrupt a1sArm_genOPK
   a1sArm_genSPK a1sArm_initPrin a1sArm_recv a1sArm_registerKey a1sArm_revealDh a1sArm_roQuery
   a1sArm_roRootQuery a1sArm_send a1sCaseAPa2AtomicE a1sDelegateCoreArm a1sIsFrozenE
   a1sPutSimSigBE a1sSendCheckLegC a1sSigBAtomicE a1sSimAtomicE a1sWrapNonSendArm auxFgCtrE
   auxFgRoAvlE auxFgRootCtrE auxFgRootRoAvlE auxFgRootSessE auxFgSessE auxPutSessSliceE
   auxRawAvlE auxSessSliceE fgAuthShadowAuxTy fgAuxMkE fgCoreArm_corrupt fgCoreArm_genOPK
   fgCoreArm_genSPK fgCoreArm_initPrin fgCoreArm_recv fgCoreArm_registerKey fgCoreArm_revealDh
   fgCoreArm_roQuery fgCoreArm_roRootQuery fgCoreArm_send fgCoreOutTy liftCs1 liftGdh0 liftGdh1)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSimBase
  (AllFgArmsSim AuthSigDdhSpec FgArmSim FgSimShadowInv GdhAuthInv SigAuthInv SigSendCheckSim
   armEval_corruptIK armEval_genOPK armEval_genSPK armEval_initPrin armEval_registerKey forgetGdh
   forgetSig gdhOldAtomicProg legacyCoreArmComp legacyCoreArmEval sigOldAtomicProg)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSimMisc
  (a1g2KindProg_finish_sim a1g2KindProg_init_sim a1s2KindProg_finish_sim a1s2KindProg_init_sim
   fgArmSim_corruptIK fgArmSim_genOPK fgArmSim_genSPK fgArmSim_initPrin fgArmSim_registerKey
   fgArmSim_revealDhSecrets)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSimRecv
  (fgArmSim_recvNoOPK fgArmSim_recvOPK)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSimRo
  (fgArmSim_roQuery)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSimRoRoot
  (fgArmSim_roRootQuery liftGdh0_eval liftGdh1_eval)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSimSend
  (fgArmSim_sendNoOPK fgArmSim_sendOPK sigSendCheckK_sim)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs
  (aop avlInsertAtPathC avlKvE avlRootE avlSearchB192C avlSearchPair32C avlShapeE avlTy orBoolE)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableSpec
  (avlInsertAtPathC_eval_congr)
open _root_.ReductionDsl
  (Comp Env Expr Iface PB Ty Var bundleV pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh
  (AuthQuery Bytes PreKeyBundleInput QueryBudget Setup)
open _root_.SignalPqxdh.Costed
  (authCodec pqAuthSigAndDdhIface preKeyMsgV)
open _root_.SignalPqxdh.LegacyCosted
  (B pqGapDhIface pqSig pqSigAndDdhIface pqxdhOps)
open _root_.SignalPqxdh.Security.ReductionDsl
  (authQueryTy authRespTy authStateTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs
  (Ext a1g2HandleDsl a1g2StTy a1gParams2Ty a1gPre2C a1gStep2C a1sCaseAPa2 a1sDelegate2C a1sFg
   a1sG a1sHandle2Dsl a1sPreC a1sRS a1sSendCheckC a1sStTy a1sStep2C a1sTp a1sTpk aNone bindV
   caseOptV caseSumV eCaseOpt eCaseSum eFind fgAuth1KeyGapDhProg fgRecvB fgRecvC fgRegisterC
   fgSend2C fgSimTy fgStep2C fsBase isSomeE letV natEq pa2Role peCorrupted recvQTy sendQTy
   sigAuth1KeyDslProg stPrin v)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh
  (liftGdhComp_eval)

/-! ## Lifted expressions and halt-guard equivalence -/

private theorem liftExpr1_eval {a b : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqxdhOps [a] b) (argE : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) :
    (liftExpr1 e argE).eval ρ =
      embedVal b (e.eval (.cons (projVal a (argE.eval ρ)) .nil)) := by
  simp only [liftExpr1, Expr.eval]
  rw [exprRename_eval (mapExpr e) wk1 (.cons (argE.eval ρ) .nil) (.cons (argE.eval ρ) ρ)
    (fun v => by
      cases v with
      | zero => rfl
      | succ w => cases w)]
  conv_lhs => rw [← embedVal_projVal a (argE.eval ρ)]
  exact mapExpr_eval e (.cons (projVal a (argE.eval ρ)) .nil)

private theorem liftExpr2_eval {a b c : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqxdhOps [a, b] c)
    (arg0 : Expr pqAtomicOps Γ (embedTy a))
    (arg1 : Expr pqAtomicOps Γ (embedTy b)) (ρ : Env Γ) :
    (liftExpr2 e arg0 arg1).eval ρ =
      embedVal c (e.eval (.cons (projVal a (arg0.eval ρ))
        (.cons (projVal b (arg1.eval ρ)) .nil))) := by
  simp only [liftExpr2, Expr.eval]
  rw [exprRename_eval arg0 Var.succ ρ (.cons (arg1.eval ρ) ρ) (fun _ => rfl),
    exprRename_eval (mapExpr e) wk2 (.cons (arg0.eval ρ) (.cons (arg1.eval ρ) .nil))
      (.cons (arg0.eval ρ) (.cons (arg1.eval ρ) ρ))
      (fun v => by
        cases v with
        | zero => rfl
        | succ w =>
          cases w with
          | zero => rfl
          | succ u => cases u)]
  conv_lhs => rw [← embedVal_projVal a (arg0.eval ρ), ← embedVal_projVal b (arg1.eval ρ)]
  exact mapExpr_eval e (.cons (projVal a (arg0.eval ρ)) (.cons (projVal b (arg1.eval ρ)) .nil))

/-- Canonical 2-variable legacy target-principal corruption halt guard bounded by `K`. -/
abbrev legHaltGuardE (K : ℕ) : Expr pqxdhOps [a1gParams2Ty, fgSimTy] .bool :=
  eCaseSum (pa2Role (v (.vz : Var [a1gParams2Ty, fgSimTy] a1gParams2Ty)))
    (fun uT =>
      eCaseOpt
        (eFind K (stPrin (fsBase (v (.vs .vz : Var [a1gParams2Ty, fgSimTy] fgSimTy))))
          fun e => natEq (.fst (v e)) (v uT))
        (.litBool false) fun e => peCorrupted (.snd (v e)))
    (fun _ => .litBool false)

/-- Evaluates the atomic `K_on`-clamped halt guard `a1gHaltGuard2E` to the legacy `q_total`
halt guard `legHaltGuardE` under `FgSimShadowInv`. -/
theorem a1gHaltGuard2E_eval_eq (S : Setup) (b : QueryBudget)
    {c : Fin 4 → ℕ} {Γ : List (Ty pqAtomicSig)}
    (paE : Expr pqAtomicOps Γ (embedTy a1gParams2Ty))
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (ρ : Env Γ) {aux : fgAuthShadowAuxTy.denote}
    (hInv : FgSimShadowInv S b c (simE.eval ρ) aux) :
    (a1gHaltGuard2E (AuthKindFuels.ofBudget S b).K_on paE simE).eval ρ =
      (legHaltGuardE b.q_total).eval
        (.cons (projVal a1gParams2Ty (paE.eval ρ))
          (.cons (projVal fgSimTy (simE.eval ρ)) .nil)) := by
  simp only [a1gHaltGuard2E, legHaltGuardE, liftExpr2_eval]
  have hPrinLen : (projVal authStateTy (simE.eval ρ).1).2.2.1.length ≤ c 0 :=
    ((AuthBaseAtomOnlineBounded.iff_embedVal _).mp
      ((embedVal_projVal authStateTy (simE.eval ρ).1).symm ▸ hInv.base_online)).principals_le
  have hOnLe := hInv.counter_inv.on_le
  have hKon : (projVal authStateTy (simE.eval ρ).1).2.2.1.length ≤
      (AuthKindFuels.ofBudget S b).K_on := by
    dsimp only [AuthKindFuels.ofBudget]
    omega
  have hProj1 : (projVal fgSimTy (simE.eval ρ)).1 = projVal authStateTy (simE.eval ρ).1 := rfl
  simp only [embedVal, eCaseSum, eCaseOpt, eFind, Expr.findBounded, pa2Role, stPrin, fsBase,
    natEq, peCorrupted, v, Var.vz, Var.vs, Ext.wk, Expr.eval, Env.get, hProj1,
    List.take_of_length_le hKon, List.take_of_length_le (hPrinLen.trans (by omega : c 0 ≤ b.q_total))]

/-! ## Legacy step splitting via context renamings -/

private abbrev AExpr (Γ : List (Ty pqAtomicSig)) (t : Ty pqAtomicSig) := Expr pqAtomicOps Γ t
private abbrev AComp (Γ : List (Ty pqAtomicSig)) (t : Ty pqAtomicSig) :=
  Comp pqAtomicOps pqAuthSigAndDdhIface Γ t
private abbrev LGdhComp (Γ : List (Ty pqSig)) (t : Ty pqSig) := Comp pqxdhOps pqGapDhIface Γ t

private structure EnvAgree {Γ₁ Γ₂ : List (Ty pqSig)}
    (r : ∀ {t}, Var Γ₂ t → Var Γ₁ t) (e₁ : Env Γ₁) (e₂ : Env Γ₂) : Prop where
  get : ∀ {t} (w : Var Γ₂ t), e₁.get (r w) = e₂.get w

private def renNil {Δ : List (Ty pqSig)} : ∀ {t}, Var [] t → Var Δ t
  | _, v => nomatch v

private def renCons {A : Ty pqSig} {Γ Δ : List (Ty pqSig)}
    (a : Var Δ A) (r : ∀ {t}, Var Γ t → Var Δ t) : ∀ {t}, Var (A :: Γ) t → Var Δ t
  | _, .zero => a
  | _, .succ w => r w

private def twoVarRen {A B : Ty pqSig} {Δ : List (Ty pqSig)}
    (a : Var Δ A) (b : Var Δ B) : ∀ {t}, Var [A, B] t → Var Δ t :=
  renCons a (renCons b renNil)

private def threeVarRen {A B C : Ty pqSig} {Δ : List (Ty pqSig)}
    (a : Var Δ A) (b : Var Δ B) (c : Var Δ C) : ∀ {t}, Var [A, B, C] t → Var Δ t :=
  renCons a (twoVarRen b c)

private def fourVarRen {A B C D : Ty pqSig} {Δ : List (Ty pqSig)}
    (a : Var Δ A) (b : Var Δ B) (c : Var Δ C) (d : Var Δ D) :
    ∀ {t}, Var [A, B, C, D] t → Var Δ t :=
  renCons a (threeVarRen b c d)

private theorem renCons_agree {A : Ty pqSig} {Γ Δ : List (Ty pqSig)}
    {a : Var Δ A} {r : ∀ {t}, Var Γ t → Var Δ t} {e₁ : Env Δ} {e₂ : Env Γ} {x : A.denote}
    (ha : e₁.get a = x) (hr : EnvAgree r e₁ e₂) :
    EnvAgree (renCons a r) e₁ (.cons x e₂) :=
  ⟨fun w => by
    cases w with
    | zero => exact ha
    | succ w => exact hr.get w⟩

private theorem renNil_agree {Δ : List (Ty pqSig)} {e₁ : Env Δ} :
    EnvAgree (renNil (Δ := Δ)) e₁ .nil :=
  ⟨fun w => nomatch w⟩

private theorem twoVarRen_agree {A B : Ty pqSig} {Δ : List (Ty pqSig)}
    (a : Var Δ A) (b : Var Δ B) (e : Env Δ) :
    EnvAgree (twoVarRen a b) e (.cons (e.get a) (.cons (e.get b) .nil)) :=
  renCons_agree rfl (renCons_agree rfl renNil_agree)

private theorem threeVarRen_agree {A B C : Ty pqSig} {Δ : List (Ty pqSig)}
    (a : Var Δ A) (b : Var Δ B) (c : Var Δ C) (e : Env Δ) :
    EnvAgree (threeVarRen a b c) e (.cons (e.get a) (.cons (e.get b) (.cons (e.get c) .nil))) :=
  renCons_agree rfl (twoVarRen_agree b c e)

private theorem fourVarRen_agree {A B C D : Ty pqSig} {Δ : List (Ty pqSig)}
    (a : Var Δ A) (b : Var Δ B) (c : Var Δ C) (d : Var Δ D) (e : Env Δ) :
    EnvAgree (fourVarRen a b c d) e
      (.cons (e.get a) (.cons (e.get b) (.cons (e.get c) (.cons (e.get d) .nil)))) :=
  renCons_agree rfl (threeVarRen_agree b c d e)

private theorem env_agree_lift {A : Ty pqSig} {Γ₁ Γ₂ : List (Ty pqSig)}
    {r : ∀ {t}, Var Γ₂ t → Var Γ₁ t} {e₁ : Env Γ₁} {e₂ : Env Γ₂}
    (h : EnvAgree r e₁ e₂) (a : A.denote) :
    EnvAgree (liftRen r) (.cons a e₁) (.cons a e₂) :=
  ⟨fun w => by
    cases w with
    | zero => rfl
    | succ w => exact h.get w⟩

private def gdhStepRen {Γq Δ : List (Ty pqSig)} [hq : Ext Γq Δ] (q : Var Γq authQueryTy)
    {a : Ty pqSig} :
    Var [a1gParams2Ty, fgSimTy, .nat, authQueryTy] a →
      Var (.nat :: fgSimTy :: a1gParams2Ty :: Δ) a :=
  fourVarRen (.succ (.succ .zero)) (.succ .zero) .zero (.succ (.succ (.succ (hq.wk q))))

private abbrev a1gPreOutTy : Ty pqSig :=
  .sum (.prod authRespTy (.prod fgSimTy .nat)) .unit

private theorem compRename_bind_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {a b : Ty pqSig} {Δ₁ Δ₂ : List (Ty pqSig)} (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    {c₁ : Comp pqxdhOps I Δ₁ a} {c₂ : Comp pqxdhOps I Δ₂ a}
    {k₁ : Comp pqxdhOps I (a :: Δ₁) b} {k₂ : Comp pqxdhOps I (a :: Δ₂) b}
    (hc : compRename ξ c₁ = c₂) (hk : compRename (liftRen ξ) k₁ = k₂) :
    compRename ξ (.bind c₁ k₁) = .bind c₂ k₂ := by
  simp only [compRename, hc, hk]

private theorem compRename_ite_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {b : Ty pqSig} {Δ₁ Δ₂ : List (Ty pqSig)} (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    {c₁ : Expr pqxdhOps Δ₁ .bool} {c₂ : Expr pqxdhOps Δ₂ .bool}
    {t₁ e₁ : Comp pqxdhOps I Δ₁ b} {t₂ e₂ : Comp pqxdhOps I Δ₂ b}
    (hc : exprRename ξ c₁ = c₂) (ht : compRename ξ t₁ = t₂) (he : compRename ξ e₁ = e₂) :
    compRename ξ (.ite c₁ t₁ e₁) = .ite c₂ t₂ e₂ := by
  simp only [compRename, hc, ht, he]

private theorem compRename_caseOpt_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {a b : Ty pqSig} {Δ₁ Δ₂ : List (Ty pqSig)} (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    {e₁ : Expr pqxdhOps Δ₁ (.opt a)} {e₂ : Expr pqxdhOps Δ₂ (.opt a)}
    {n₁ : Comp pqxdhOps I Δ₁ b} {n₂ : Comp pqxdhOps I Δ₂ b}
    {s₁ : Comp pqxdhOps I (a :: Δ₁) b} {s₂ : Comp pqxdhOps I (a :: Δ₂) b}
    (he : exprRename ξ e₁ = e₂) (hn : compRename ξ n₁ = n₂)
    (hs : compRename (liftRen ξ) s₁ = s₂) :
    compRename ξ (.caseOpt e₁ n₁ s₁) = .caseOpt e₂ n₂ s₂ := by
  simp only [compRename, he, hn, hs]

private theorem fgSend2C_ren3 (S : Setup) (K : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ]
    (pa : Var Γ₁ a1gParams2Ty) (sim : Var Γ₂ fgSimTy) (x : Var Γ₃ sendQTy) :
    compRename (threeVarRen (Ext.wk x) (Ext.wk pa) (Ext.wk sim))
      (fgSend2C S K opk (Δ := [sendQTy, a1gParams2Ty, fgSimTy])
        (.succ .zero : Var [sendQTy, a1gParams2Ty, fgSimTy] _)
        (.succ (.succ .zero) : Var [sendQTy, a1gParams2Ty, fgSimTy] _)
        (.zero : Var [sendQTy, a1gParams2Ty, fgSimTy] _)) =
    fgSend2C S K opk (Δ := Δ) pa sim x := by
  cases opk
  all_goals
    dsimp only [fgSend2C, letV, bindV, caseOptV, Comp.letC, Comp.iteC, Comp.caseOptC]
    refine compRename_ite_eq _ rfl rfl ?_
    iterate 6 refine compRename_bind_eq _ rfl ?_
    iterate 2 refine compRename_ite_eq _ rfl rfl ?_
    refine compRename_caseOpt_eq _ rfl rfl ?_
    iterate 2 refine compRename_bind_eq _ rfl ?_
    refine compRename_ite_eq _ rfl rfl ?_
    refine compRename_bind_eq _ rfl ?_
    refine compRename_ite_eq _ rfl rfl ?_
    iterate 8 refine compRename_bind_eq _ rfl ?_
    refine compRename_ite_eq _ rfl rfl ?_
    refine compRename_bind_eq _ rfl ?_
    refine compRename_caseOpt_eq _ rfl rfl ?_
    iterate 17 refine compRename_bind_eq _ rfl ?_
    refine compRename_caseOpt_eq _ rfl rfl ?_
    rfl

private theorem fgRecvB_ren2 (S : Setup) (K : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (sim : Var Γ₁ fgSimTy) (x : Var Γ₂ recvQTy) :
    compRename (twoVarRen (Ext.wk x) (Ext.wk sim))
      (fgRecvB S K opk (Δ := [recvQTy, fgSimTy])
        (.succ .zero : Var [recvQTy, fgSimTy] _)
        (.zero : Var [recvQTy, fgSimTy] _)) =
    fgRecvB S K opk (Δ := Δ) sim x := by
  cases opk
  all_goals
    dsimp only [fgRecvB, fgRecvC, letV, bindV, caseOptV, Comp.letC, Comp.iteC, Comp.caseOptC]
    refine compRename_ite_eq _ rfl rfl ?_
    iterate 6 refine compRename_bind_eq _ rfl ?_
    iterate 2 refine compRename_ite_eq _ rfl rfl ?_
    refine compRename_bind_eq _ rfl ?_
    refine compRename_ite_eq _ rfl rfl ?_
    iterate 2 refine compRename_caseOpt_eq _ rfl rfl ?_
    refine compRename_bind_eq _ rfl ?_
    refine compRename_caseOpt_eq _ rfl rfl ?_
    rfl

private theorem eval_congr_of_ren2 {A B R : Ty pqSig} {Δ₁ Δ₂ : List (Ty pqSig)}
    {a₁ : Var Δ₁ A} {b₁ : Var Δ₁ B} {a₂ : Var Δ₂ A} {b₂ : Var Δ₂ B}
    {c₀ : LGdhComp [A, B] R} {c₁ : LGdhComp Δ₁ R} {c₂ : LGdhComp Δ₂ R}
    {e₁ : Env Δ₁} {e₂ : Env Δ₂}
    (hc₁ : compRename (twoVarRen a₁ b₁) c₀ = c₁) (hc₂ : compRename (twoVarRen a₂ b₂) c₀ = c₂)
    (ha : e₁.get a₁ = e₂.get a₂) (hb : e₁.get b₁ = e₂.get b₂) :
    c₁.eval e₁ = c₂.eval e₂ := by
  let e₀ : Env [A, B] := .cons (e₂.get a₂) (.cons (e₂.get b₂) .nil)
  rw [← hc₁, ← hc₂,
    compRename_eval c₀ (twoVarRen a₁ b₁) e₀ e₁ (renCons_agree ha (renCons_agree hb renNil_agree)).get,
    compRename_eval c₀ (twoVarRen a₂ b₂) e₀ e₂ (twoVarRen_agree a₂ b₂ e₂).get]

private theorem eval_congr_of_ren3 {A B C R : Ty pqSig} {Δ₁ Δ₂ : List (Ty pqSig)}
    {a₁ : Var Δ₁ A} {b₁ : Var Δ₁ B} {c₁' : Var Δ₁ C}
    {a₂ : Var Δ₂ A} {b₂ : Var Δ₂ B} {c₂' : Var Δ₂ C}
    {c₀ : LGdhComp [A, B, C] R} {c₁ : LGdhComp Δ₁ R} {c₂ : LGdhComp Δ₂ R}
    {e₁ : Env Δ₁} {e₂ : Env Δ₂}
    (hc₁ : compRename (threeVarRen a₁ b₁ c₁') c₀ = c₁)
    (hc₂ : compRename (threeVarRen a₂ b₂ c₂') c₀ = c₂)
    (ha : e₁.get a₁ = e₂.get a₂) (hb : e₁.get b₁ = e₂.get b₂) (hc : e₁.get c₁' = e₂.get c₂') :
    c₁.eval e₁ = c₂.eval e₂ := by
  let e₀ : Env [A, B, C] := .cons (e₂.get a₂) (.cons (e₂.get b₂) (.cons (e₂.get c₂') .nil))
  rw [← hc₁, ← hc₂,
    compRename_eval c₀ (threeVarRen a₁ b₁ c₁') e₀ e₁
      (renCons_agree ha (renCons_agree hb (renCons_agree hc renNil_agree))).get,
    compRename_eval c₀ (threeVarRen a₂ b₂ c₂') e₀ e₂ (threeVarRen_agree a₂ b₂ c₂' e₂).get]

private theorem eval_caseSumV_congr_gdh {A B C : Ty pqSig} {Γ₁ Γ₂ : List (Ty pqSig)}
    {s₁ : Expr pqxdhOps Γ₁ (A.sum B)} {s₂ : Expr pqxdhOps Γ₂ (A.sum B)}
    {f₁ : Var (A :: Γ₁) A → LGdhComp (A :: Γ₁) C} {f₂ : Var (A :: Γ₂) A → LGdhComp (A :: Γ₂) C}
    {g₁ : Var (B :: Γ₁) B → LGdhComp (B :: Γ₁) C} {g₂ : Var (B :: Γ₂) B → LGdhComp (B :: Γ₂) C}
    {e₁ : Env Γ₁} {e₂ : Env Γ₂} (hs : s₁.eval e₁ = s₂.eval e₂)
    (hf : ∀ a, (f₁ .zero).eval (.cons a e₁) = (f₂ .zero).eval (.cons a e₂))
    (hg : ∀ b, (g₁ .zero).eval (.cons b e₁) = (g₂ .zero).eval (.cons b e₂)) :
    (caseSumV s₁ f₁ g₁).eval e₁ = (caseSumV s₂ f₂ g₂).eval e₂ := by
  simp only [caseSumV, Comp.caseSumC, Comp.eval, hs]
  cases s₂.eval e₂ with
  | inl a => exact hf a
  | inr b => exact hg b

private theorem eval_caseSumV_step_rfl {A B C : Ty pqSig} {Γ₁ Γ₂ : List (Ty pqSig)}
    {r : ∀ {t}, Var Γ₂ t → Var Γ₁ t}
    {s₁ : Expr pqxdhOps Γ₁ (A.sum B)} {s₂ : Expr pqxdhOps Γ₂ (A.sum B)}
    {f₁ : Var (A :: Γ₁) A → LGdhComp (A :: Γ₁) C} {f₂ : Var (A :: Γ₂) A → LGdhComp (A :: Γ₂) C}
    {g₁ : Var (B :: Γ₁) B → LGdhComp (B :: Γ₁) C} {g₂ : Var (B :: Γ₂) B → LGdhComp (B :: Γ₂) C}
    {e₁ : Env Γ₁} {e₂ : Env Γ₂} (hs : s₁.eval e₁ = s₂.eval e₂) (hEnv : EnvAgree r e₁ e₂)
    (hf : compRename (liftRen r) (f₂ .zero) = f₁ .zero)
    (hg : ∀ b, EnvAgree (liftRen r) (.cons b e₁) (.cons b e₂) →
      (g₁ .zero).eval (.cons b e₁) = (g₂ .zero).eval (.cons b e₂)) :
    (caseSumV s₁ f₁ g₁).eval e₁ = (caseSumV s₂ f₂ g₂).eval e₂ :=
  eval_caseSumV_congr_gdh hs
    (fun a => hf ▸ compRename_eval (f₂ .zero) (liftRen r) (.cons a e₂) (.cons a e₁)
      (env_agree_lift hEnv a).get)
    (fun b => hg b (env_agree_lift hEnv b))

section SetupBudgetHelpers

variable (S : Setup) (b : QueryBudget)

attribute [local irreducible] fgSend2C fgRecvB in
private theorem fgStep2C_eval_congr_step (K : ℕ)
    {Γq Δ : List (Ty pqSig)} [Ext Γq Δ] (q : Var Γq authQueryTy)
    (ρ₁ : Env (.unit :: a1gPreOutTy :: .nat :: fgSimTy :: a1gParams2Ty :: Δ))
    (ρ₂ : Env (.unit :: a1gPreOutTy :: [a1gParams2Ty, fgSimTy, .nat, authQueryTy]))
    (hEnv : EnvAgree (liftRen (liftRen (gdhStepRen (Δ := Δ) q))) ρ₁ ρ₂) :
    (fgStep2C S K (Δ := .unit :: a1gPreOutTy :: .nat :: fgSimTy :: a1gParams2Ty :: Δ)
      (.zero : Var (a1gParams2Ty :: Δ) _) (.zero : Var (fgSimTy :: a1gParams2Ty :: Δ) _)
      q).eval ρ₁ =
    (fgStep2C S K (Δ := .unit :: a1gPreOutTy :: [a1gParams2Ty, fgSimTy, .nat, authQueryTy])
      (.zero : Var [a1gParams2Ty, fgSimTy, .nat, authQueryTy] _)
      (.succ .zero : Var [a1gParams2Ty, fgSimTy, .nat, authQueryTy] _)
      (.succ (.succ (.succ .zero)) :
        Var [a1gParams2Ty, fgSimTy, .nat, authQueryTy] _)).eval ρ₂ := by
  have hpa : ρ₁.get (.succ (.succ (.succ (.succ .zero)))) = ρ₂.get (.succ (.succ .zero)) :=
    hEnv.get (.succ (.succ .zero))
  have hsim : ρ₁.get (.succ (.succ (.succ .zero))) = ρ₂.get (.succ (.succ (.succ .zero))) :=
    hEnv.get (.succ (.succ (.succ .zero)))
  have hq : (v q).eval ρ₁ =
      (v (.succ (.succ (.succ .zero)) :
        Var [a1gParams2Ty, fgSimTy, .nat, authQueryTy] _)).eval ρ₂ :=
    hEnv.get (.succ (.succ (.succ (.succ (.succ .zero)))))
  dsimp only [fgStep2C]
  refine eval_caseSumV_step_rfl hq hEnv rfl fun _ h1 => ?_
  refine eval_caseSumV_step_rfl rfl h1 rfl fun _ h2 => ?_
  refine eval_caseSumV_step_rfl rfl h2 rfl fun _ h3 => ?_
  refine eval_caseSumV_step_rfl rfl h3 rfl fun _ h4 => ?_
  refine eval_caseSumV_congr_gdh rfl
    (fun _ => eval_congr_of_ren3 (fgSend2C_ren3 S K true _ _ _) (fgSend2C_ren3 S K true _ _ _)
      rfl hpa hsim)
    fun a5 => eval_caseSumV_congr_gdh rfl
      (fun _ => eval_congr_of_ren3 (fgSend2C_ren3 S K false _ _ _) (fgSend2C_ren3 S K false _ _ _)
        rfl hpa hsim)
      fun a6 => eval_caseSumV_congr_gdh rfl
        (fun _ => eval_congr_of_ren2 (fgRecvB_ren2 S K true _ _) (fgRecvB_ren2 S K true _ _)
          rfl hsim)
        fun a7 => eval_caseSumV_congr_gdh rfl
          (fun _ => eval_congr_of_ren2 (fgRecvB_ren2 S K false _ _) (fgRecvB_ren2 S K false _ _)
            rfl hsim)
          fun a8 => ?_
  have h8 := env_agree_lift (env_agree_lift (env_agree_lift (env_agree_lift h4 a5) a6) a7) a8
  refine eval_caseSumV_step_rfl rfl h8 rfl fun _ h9 => ?_
  refine eval_caseSumV_step_rfl rfl h9 rfl fun _ h10 => ?_
  exact eval_caseSumV_step_rfl rfl h10 rfl fun _ _ =>
    eval_congr_of_ren2
      (a₁ := .zero) (b₁ := Ext.wk (.zero : Var (fgSimTy :: a1gParams2Ty :: Δ) _))
      (a₂ := .zero) (b₂ := Ext.wk (.succ .zero : Var [a1gParams2Ty, fgSimTy, .nat, authQueryTy] _))
      (c₀ := fgRegisterC (Δ := [B 32, fgSimTy])
        (.succ .zero : Var [B 32, fgSimTy] _) (.zero : Var [B 32, fgSimTy] _))
      rfl rfl rfl hsim

private theorem a1gStep2C_eval_split
    {Γs Γq Δ : List (Ty pqSig)} [hst : Ext Γs Δ] [hq : Ext Γq Δ]
    (st : Var Γs a1g2StTy) (q : Var Γq authQueryTy) (env : Env Δ) :
    let stv := env.get (hst.wk st)
    let qv  := env.get (hq.wk q)
    (a1gStep2C S b.q_total (Δ := Δ) st q).eval env =
      if (legHaltGuardE b.q_total).eval (.cons stv.1.1 (.cons stv.1.2 .nil)) = true then
        pure ((aNone (Γ := [a1g2StTy])).eval (.cons stv .nil), stv)
      else
        (fun out => (out.1, ((stv.1.1, out.2.1), out.2.2))) <$>
          (legacyCoreArmComp S b).eval
            (.cons stv.1.1 (.cons stv.1.2 (.cons stv.2 (.cons qv .nil)))) := by
  intro stv qv
  let env' : Env (.nat :: fgSimTy :: a1gParams2Ty :: Δ) :=
    .cons stv.2 (.cons stv.1.2 (.cons stv.1.1 env))
  dsimp only [a1gStep2C, letV, Comp.letC]
  rw [Comp.eval, Comp.eval, pure_bind, Comp.eval, Comp.eval, pure_bind, Comp.eval, Comp.eval,
    pure_bind]
  change (Comp.iteC _ _ _).eval env' = _
  simp only [Comp.eval]
  erw [exprRename_eval (legHaltGuardE b.q_total) (twoVarRen (.succ (.succ .zero)) (.succ .zero))
    (.cons stv.1.1 (.cons stv.1.2 .nil)) env'
    (twoVarRen_agree (.succ (.succ .zero)) (.succ .zero) env').get]
  split
  · rfl
  · let ρ₀ : Env [a1gParams2Ty, fgSimTy, .nat, authQueryTy] :=
      .cons stv.1.1 (.cons stv.1.2 (.cons stv.2 (.cons qv .nil)))
    have hEnv0 : EnvAgree (gdhStepRen (Δ := Δ) q) env' ρ₀ :=
      fourVarRen_agree (.succ (.succ .zero)) (.succ .zero) .zero
        (.succ (.succ (.succ (hq.wk q)))) env'
    let cPre := a1gPre2C b.q_total (Δ := [a1gParams2Ty, fgSimTy, .nat, authQueryTy])
      (.zero : Var [a1gParams2Ty, fgSimTy, .nat, authQueryTy] _)
      (.succ .zero : Var [a1gParams2Ty, fgSimTy, .nat, authQueryTy] _)
      (.succ (.succ .zero) : Var [a1gParams2Ty, fgSimTy, .nat, authQueryTy] _)
      (.succ (.succ (.succ .zero)) : Var [a1gParams2Ty, fgSimTy, .nat, authQueryTy] _)
    have hPre :
        (a1gPre2C b.q_total (Δ := .nat :: fgSimTy :: a1gParams2Ty :: Δ)
          (.zero : Var (a1gParams2Ty :: Δ) _) (.zero : Var (fgSimTy :: a1gParams2Ty :: Δ) _)
          (.zero : Var (.nat :: fgSimTy :: a1gParams2Ty :: Δ) _) q).eval env' = cPre.eval ρ₀ :=
      compRename_eval cPre (gdhStepRen q) ρ₀ env' hEnv0.get
    simp only [legacyCoreArmComp, bindV, caseSumV, Comp.caseSumC, Comp.eval, map_bind]
    rw [hPre]
    refine bind_congr fun pre => ?_
    cases pre with
    | inl r =>
      simp only [Expr.eval, v, Ext.wk, Env.get, map_pure]
      rfl
    | inr u =>
      simp only [Expr.eval, v, Ext.wk, Env.get, map_bind, liftGdhComp_eval]
      rw [fgStep2C_eval_congr_step S b.q_total q
        (.cons u (.cons (Sum.inr u : a1gPreOutTy.denote) env'))
        (.cons u (.cons (Sum.inr u : a1gPreOutTy.denote) ρ₀))
        (env_agree_lift (A := .unit) (env_agree_lift (A := a1gPreOutTy) hEnv0 (Sum.inr u)) u)]
      refine bind_congr fun _ => ?_
      simp only [map_pure]
      rfl

private theorem legacyCoreArmEval_eq_map
    (pa : (embedTy a1gParams2Ty).denote) (sim : (embedTy fgSimTy).denote) (sigB : ℕ)
    (t : AuthQuery S) :
    legacyCoreArmEval S b pa sim sigB t =
      embedVal (.prod authRespTy (.prod fgSimTy .nat)) <$>
        (legacyCoreArmComp S b).eval
          (.cons (projVal a1gParams2Ty pa)
            (.cons (projVal fgSimTy sim)
              (.cons sigB (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc t) .nil)))) := by
  dsimp only [legacyCoreArmEval]
  have hpa := (embedVal_projVal a1gParams2Ty pa).symm
  have hsim := (embedVal_projVal fgSimTy sim).symm
  have hsigB : sigB = embedVal .nat sigB := rfl
  conv_lhs => rw [hpa, hsim, hsigB, authQenc_eq t]
  exact mapComp_eval tlAuthSigDdh (legacyCoreArmComp S b)
    (comp_queries_zero_of_zero (fun _ => rfl) _)
    (.cons (projVal a1gParams2Ty pa)
      (.cons (projVal fgSimTy sim)
        (.cons sigB (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc t) .nil))))

/-! ## Core-arm evaluation congruence helpers -/

private theorem exprRename_succ_eval {a b : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (e : AExpr Γ b) (x : a.denote) (ρ : Env Γ) :
    (exprRename Var.succ e).eval (.cons x ρ) = e.eval ρ :=
  exprRename_eval e Var.succ ρ (.cons x ρ) (fun _ => rfl)

private theorem liftCs1_eval {a b : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqSigAndDdhIface [a] b) (e : AExpr Γ (embedTy a)) (ρ : Env Γ) :
    (liftCs1 c e).eval ρ = (mapComp tlAuthSigDdh c).eval (.cons (e.eval ρ) .nil) := by
  simp only [liftCs1, Comp.eval, pure_bind]
  exact compRename_eval (mapComp tlAuthSigDdh c) wk1 (.cons (e.eval ρ) .nil) (.cons (e.eval ρ) ρ)
    (fun v => by
      cases v with
      | zero => rfl
      | succ w => nomatch w)

private theorem avlSearchB192C_eval_congr {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : ℕ) {Γ₁ Γ₂ : List (Ty pqAtomicSig)} {V : Ty pqAtomicSig}
    {tbl₁ : AExpr Γ₁ (avlTy (_root_.ReductionDsl.B 192) V)}
    {key₁ : AExpr Γ₁ (_root_.ReductionDsl.B 192)} {ρ₁ : Env Γ₁}
    {tbl₂ : AExpr Γ₂ (avlTy (_root_.ReductionDsl.B 192) V)}
    {key₂ : AExpr Γ₂ (_root_.ReductionDsl.B 192)} {ρ₂ : Env Γ₂}
    (ht : tbl₁.eval ρ₁ = tbl₂.eval ρ₂) (hk : key₁.eval ρ₁ = key₂.eval ρ₂) :
    (avlSearchB192C (I := I) cap tbl₁ key₁).eval ρ₁ =
      (avlSearchB192C (I := I) cap tbl₂ key₂).eval ρ₂ := by
  simp only [avlSearchB192C, Comp.eval, Expr.eval, pure_bind, Env.get,
    Expr.v0, Expr.v1, Expr.v2, avlRootE, avlShapeE, avlKvE, aop, ht, hk]

private theorem avlSearchPair32C_eval_congr {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : ℕ) {Γ₁ Γ₂ : List (Ty pqAtomicSig)} {V : Ty pqAtomicSig}
    {tbl₁ : AExpr Γ₁ (avlTy (.prod (_root_.ReductionDsl.B 32) (_root_.ReductionDsl.B 32)) V)}
    {key₁ : AExpr Γ₁ (.prod (_root_.ReductionDsl.B 32) (_root_.ReductionDsl.B 32))} {ρ₁ : Env Γ₁}
    {tbl₂ : AExpr Γ₂ (avlTy (.prod (_root_.ReductionDsl.B 32) (_root_.ReductionDsl.B 32)) V)}
    {key₂ : AExpr Γ₂ (.prod (_root_.ReductionDsl.B 32) (_root_.ReductionDsl.B 32))} {ρ₂ : Env Γ₂}
    (ht : tbl₁.eval ρ₁ = tbl₂.eval ρ₂) (hk : key₁.eval ρ₁ = key₂.eval ρ₂) :
    (avlSearchPair32C (I := I) cap tbl₁ key₁).eval ρ₁ =
      (avlSearchPair32C (I := I) cap tbl₂ key₂).eval ρ₂ := by
  simp only [avlSearchPair32C, Comp.eval, Expr.eval, pure_bind, Env.get,
    Expr.v0, Expr.v1, Expr.v2, avlRootE, avlShapeE, avlKvE, aop, orBoolE, ht, hk]

private theorem avlInsertAtPathC_eval_congr2 {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} (cap : ℕ) {Γ₁ Γ₂ : List (Ty pqAtomicSig)} {K V : Ty pqAtomicSig}
    {tbl₁ : AExpr Γ₁ (avlTy K V)} {path₁ : AExpr Γ₁ _} {key₁ : AExpr Γ₁ K} {val₁ : AExpr Γ₁ V}
    {ρ₁ : Env Γ₁} {tbl₂ : AExpr Γ₂ (avlTy K V)} {path₂ : AExpr Γ₂ _} {key₂ : AExpr Γ₂ K}
    {val₂ : AExpr Γ₂ V} {ρ₂ : Env Γ₂}
    (ht : tbl₁.eval ρ₁ = tbl₂.eval ρ₂) (hp : path₁.eval ρ₁ = path₂.eval ρ₂)
    (hk : key₁.eval ρ₁ = key₂.eval ρ₂) (hv : val₁.eval ρ₁ = val₂.eval ρ₂) :
    (avlInsertAtPathC (I := I) cap tbl₁ path₁ key₁ val₁).eval ρ₁ =
      (avlInsertAtPathC (I := I) cap tbl₂ path₂ key₂ val₂).eval ρ₂ := by
  rw [avlInsertAtPathC_eval_congr cap tbl₁ path₁ key₁ val₁ ρ₁,
    avlInsertAtPathC_eval_congr cap tbl₂ path₂ key₂ val₂ ρ₂, ht, hp, hk, hv]

private theorem liftExpr1_eval_congr {a b : Ty pqSig} {Γ₁ Γ₂ : List (Ty pqAtomicSig)}
    (e : Expr pqxdhOps [a] b) {x₁ : AExpr Γ₁ (embedTy a)} {ρ₁ : Env Γ₁}
    {x₂ : AExpr Γ₂ (embedTy a)} {ρ₂ : Env Γ₂} (hx : x₁.eval ρ₁ = x₂.eval ρ₂) :
    (liftExpr1 e x₁).eval ρ₁ = (liftExpr1 e x₂).eval ρ₂ := by
  rw [liftExpr1_eval, liftExpr1_eval, hx]

private theorem liftExpr2_eval_congr {a b c : Ty pqSig} {Γ₁ Γ₂ : List (Ty pqAtomicSig)}
    (e : Expr pqxdhOps [a, b] c)
    {x₁ : AExpr Γ₁ (embedTy a)} {y₁ : AExpr Γ₁ (embedTy b)} {ρ₁ : Env Γ₁}
    {x₂ : AExpr Γ₂ (embedTy a)} {y₂ : AExpr Γ₂ (embedTy b)} {ρ₂ : Env Γ₂}
    (hx : x₁.eval ρ₁ = x₂.eval ρ₂) (hy : y₁.eval ρ₁ = y₂.eval ρ₂) :
    (liftExpr2 e x₁ y₁).eval ρ₁ = (liftExpr2 e x₂ y₂).eval ρ₂ := by
  rw [liftExpr2_eval, liftExpr2_eval, hx, hy]

private theorem liftGdh1_eval_congr {a b : Ty pqSig} {Γ₁ Γ₂ : List (Ty pqAtomicSig)}
    (c : LGdhComp [a] b) {e₁ : AExpr Γ₁ (embedTy a)} {ρ₁ : Env Γ₁}
    {e₂ : AExpr Γ₂ (embedTy a)} {ρ₂ : Env Γ₂} (he : e₁.eval ρ₁ = e₂.eval ρ₂) :
    (liftGdh1 c e₁).eval ρ₁ = (liftGdh1 c e₂).eval ρ₂ := by
  rw [liftGdh1_eval, liftGdh1_eval, he]

private theorem eval_bind_congr_at {Γ₁ Γ₂ : List (Ty pqAtomicSig)} {A B : Ty pqAtomicSig}
    {c₁ : AComp Γ₁ A} {c₂ : AComp Γ₂ A} {k₁ : AComp (A :: Γ₁) B} {k₂ : AComp (A :: Γ₂) B}
    {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂} (hc : c₁.eval ρ₁ = c₂.eval ρ₂)
    (hk : ∀ a, k₁.eval (.cons a ρ₁) = k₂.eval (.cons a ρ₂)) :
    (Comp.bind c₁ k₁).eval ρ₁ = (Comp.bind c₂ k₂).eval ρ₂ := by
  simp only [Comp.eval, hc]
  exact congrArg (_ >>= ·) (funext hk)

private theorem eval_caseOpt_congr_at {Γ₁ Γ₂ : List (Ty pqAtomicSig)} {A B : Ty pqAtomicSig}
    {e₁ : AExpr Γ₁ (.opt A)} {e₂ : AExpr Γ₂ (.opt A)}
    {n₁ : AComp Γ₁ B} {n₂ : AComp Γ₂ B} {s₁ : AComp (A :: Γ₁) B} {s₂ : AComp (A :: Γ₂) B}
    {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂} (he : e₁.eval ρ₁ = e₂.eval ρ₂)
    (hn : n₁.eval ρ₁ = n₂.eval ρ₂) (hs : ∀ a, s₁.eval (.cons a ρ₁) = s₂.eval (.cons a ρ₂)) :
    (Comp.caseOpt e₁ n₁ s₁).eval ρ₁ = (Comp.caseOpt e₂ n₂ s₂).eval ρ₂ := by
  simp only [Comp.eval, he]
  cases e₂.eval ρ₂ with
  | none => exact hn
  | some a => exact hs a

private theorem ret_roOut_congr {a b c : Ty pqSig} {Γ₁ Γ₂ : List (Ty pqAtomicSig)}
    (eResp : Expr pqxdhOps [a] authRespTy) (eSim : Expr pqxdhOps [b, c] fgSimTy)
    {r₁ : AExpr Γ₁ (embedTy a)} {r₂ : AExpr Γ₂ (embedTy a)}
    {x₁ : AExpr Γ₁ (embedTy b)} {x₂ : AExpr Γ₂ (embedTy b)}
    {y₁ : AExpr Γ₁ (embedTy c)} {y₂ : AExpr Γ₂ (embedTy c)}
    {s₁ : AExpr Γ₁ .nat} {s₂ : AExpr Γ₂ .nat}
    {u₁ : AExpr Γ₁ fgAuthShadowAuxTy} {u₂ : AExpr Γ₂ fgAuthShadowAuxTy}
    {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    (hr : r₁.eval ρ₁ = r₂.eval ρ₂) (hx : x₁.eval ρ₁ = x₂.eval ρ₂)
    (hy : y₁.eval ρ₁ = y₂.eval ρ₂) (hs : s₁.eval ρ₁ = s₂.eval ρ₂)
    (hu : u₁.eval ρ₁ = u₂.eval ρ₂) :
    (Comp.ret (I := pqAuthSigAndDdhIface)
      (.pair (liftExpr1 eResp r₁) (.pair (.pair (liftExpr2 eSim x₁ y₁) s₁) u₁))).eval ρ₁ =
    (Comp.ret (I := pqAuthSigAndDdhIface)
      (.pair (liftExpr1 eResp r₂) (.pair (.pair (liftExpr2 eSim x₂ y₂) s₂) u₂))).eval ρ₂ :=
  congrArg pure (Prod.ext (liftExpr1_eval_congr eResp hr)
    (Prod.ext (Prod.ext (liftExpr2_eval_congr eSim hx hy) hs) hu))

attribute [local irreducible] avlSearchB192C avlSearchPair32C avlInsertAtPathC liftGdh1 liftGdh0 in
private theorem fgCoreArm_roQuery_eval_congr (F : AuthKindFuels) {Γ₁ Γ₂ : List (Ty pqAtomicSig)}
    {simE₁ : AExpr Γ₁ (embedTy fgSimTy)} {sigBE₁ : AExpr Γ₁ .nat}
    {auxE₁ : AExpr Γ₁ fgAuthShadowAuxTy} {secE₁ : AExpr Γ₁ (PB 192)} {ρ₁ : Env Γ₁}
    {simE₂ : AExpr Γ₂ (embedTy fgSimTy)} {sigBE₂ : AExpr Γ₂ .nat}
    {auxE₂ : AExpr Γ₂ fgAuthShadowAuxTy} {secE₂ : AExpr Γ₂ (PB 192)} {ρ₂ : Env Γ₂}
    (hSim : simE₁.eval ρ₁ = simE₂.eval ρ₂) (hSigB : sigBE₁.eval ρ₁ = sigBE₂.eval ρ₂)
    (hAux : auxE₁.eval ρ₁ = auxE₂.eval ρ₂) (hSec : secE₁.eval ρ₁ = secE₂.eval ρ₂) :
    (fgCoreArm_roQuery F simE₁ sigBE₁ auxE₁ secE₁).eval ρ₁ =
      (fgCoreArm_roQuery F simE₂ sigBE₂ auxE₂ secE₂).eval ρ₂ := by
  dsimp only [fgCoreArm_roQuery]
  refine eval_bind_congr_at (by simp only [Comp.eval, Expr.eval, hSim, hSigB, hAux, hSec]) fun _ =>
    eval_bind_congr_at (liftGdh1_eval_congr _ rfl) fun _ =>
    eval_caseOpt_congr_at rfl ?_ fun _ => ?_
  · refine eval_bind_congr_at (avlSearchB192C_eval_congr F.K_cap rfl rfl) fun _ =>
      eval_caseOpt_congr_at rfl ?_ fun _ => ret_roOut_congr _ _ rfl rfl rfl rfl rfl
    refine eval_bind_congr_at (by rw [liftGdh0_eval, liftGdh0_eval]) fun _ =>
      eval_bind_congr_at (avlInsertAtPathC_eval_congr2 F.K_cap rfl rfl rfl rfl) fun _ =>
        ret_roOut_congr _ _ rfl rfl rfl rfl rfl
  · refine eval_bind_congr_at (avlSearchB192C_eval_congr F.K_cap rfl rfl) fun _ =>
      eval_bind_congr_at (liftGdh1_eval_congr _ rfl) fun _ =>
      eval_caseOpt_congr_at rfl ?_ fun _ => ret_roOut_congr _ _ rfl rfl rfl rfl rfl
    refine eval_caseOpt_congr_at rfl ?_ fun _ => ret_roOut_congr _ _ rfl rfl rfl rfl rfl
    refine eval_bind_congr_at (by rw [liftGdh0_eval, liftGdh0_eval]) fun _ =>
      eval_bind_congr_at (avlInsertAtPathC_eval_congr2 F.K_cap rfl rfl rfl rfl) fun _ =>
        ret_roOut_congr _ _ rfl rfl rfl rfl rfl

attribute [local irreducible] avlSearchB192C avlSearchPair32C avlInsertAtPathC liftGdh1 liftGdh0 in
private theorem fgCoreArm_roRootQuery_eval_congr (F : AuthKindFuels) {Γ₁ Γ₂ : List (Ty pqAtomicSig)}
    {simE₁ : AExpr Γ₁ (embedTy fgSimTy)} {sigBE₁ : AExpr Γ₁ .nat}
    {auxE₁ : AExpr Γ₁ fgAuthShadowAuxTy} {inpE₁ : AExpr Γ₁ (.prod (PB 32) (PB 32))} {ρ₁ : Env Γ₁}
    {simE₂ : AExpr Γ₂ (embedTy fgSimTy)} {sigBE₂ : AExpr Γ₂ .nat}
    {auxE₂ : AExpr Γ₂ fgAuthShadowAuxTy} {inpE₂ : AExpr Γ₂ (.prod (PB 32) (PB 32))} {ρ₂ : Env Γ₂}
    (hSim : simE₁.eval ρ₁ = simE₂.eval ρ₂) (hSigB : sigBE₁.eval ρ₁ = sigBE₂.eval ρ₂)
    (hAux : auxE₁.eval ρ₁ = auxE₂.eval ρ₂) (hInp : inpE₁.eval ρ₁ = inpE₂.eval ρ₂) :
    (fgCoreArm_roRootQuery F simE₁ sigBE₁ auxE₁ inpE₁).eval ρ₁ =
      (fgCoreArm_roRootQuery F simE₂ sigBE₂ auxE₂ inpE₂).eval ρ₂ := by
  dsimp only [fgCoreArm_roRootQuery]
  refine eval_bind_congr_at
    (by simp only [Comp.eval, Expr.eval, Expr.v0, Env.get, hSim, hSigB, hAux, hInp]) fun _ =>
    eval_bind_congr_at (liftGdh1_eval_congr _ rfl) fun _ =>
    eval_bind_congr_at (avlSearchPair32C_eval_congr F.K_cap rfl rfl) fun _ =>
    eval_bind_congr_at (liftGdh1_eval_congr _ rfl) fun _ =>
    eval_caseOpt_congr_at rfl ?_ (fun _ => congrArg pure (Prod.ext (liftExpr1_eval_congr _ rfl) rfl))
  refine eval_caseOpt_congr_at rfl ?_
    (fun _ => congrArg pure (Prod.ext (liftExpr1_eval_congr _ rfl) rfl))
  refine eval_bind_congr_at (by rw [liftGdh0_eval, liftGdh0_eval]) fun _ =>
    eval_bind_congr_at (avlInsertAtPathC_eval_congr2 F.K_cap rfl rfl rfl rfl) fun _ =>
      ret_roOut_congr _ _ rfl rfl rfl rfl rfl

private theorem eval_bind_pair_liftGdh1_congr {a out : Ty pqSig} {P : Ty pqAtomicSig}
    {Γ₁ Γ₂ : List (Ty pqAtomicSig)} (c : LGdhComp [a] out)
    {p₁ : AExpr Γ₁ P} {p₂ : AExpr Γ₂ P}
    {arg₁ : AExpr (P :: Γ₁) (embedTy a)} {arg₂ : AExpr (P :: Γ₂) (embedTy a)}
    {ret₁ : AExpr (embedTy out :: P :: Γ₁) fgCoreOutTy}
    {ret₂ : AExpr (embedTy out :: P :: Γ₂) fgCoreOutTy}
    {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    (harg : arg₁.eval (.cons (p₁.eval ρ₁) ρ₁) = arg₂.eval (.cons (p₂.eval ρ₂) ρ₂))
    (hret : ∀ r, ret₁.eval (.cons r (.cons (p₁.eval ρ₁) ρ₁)) =
      ret₂.eval (.cons r (.cons (p₂.eval ρ₂) ρ₂))) :
    (Comp.bind (.ret p₁) (.bind (liftGdh1 c arg₁) (.ret ret₁))).eval ρ₁ =
      (Comp.bind (.ret p₂) (.bind (liftGdh1 c arg₂) (.ret ret₂))).eval ρ₂ := by
  simp only [Comp.eval, pure_bind, liftGdh1_eval, harg]
  exact bind_congr fun r => congrArg pure (hret r)

private theorem fgCoreArm_send_eval_congr (F : AuthKindFuels) (opk : Bool)
    {Γ₁ Γ₂ : List (Ty pqAtomicSig)}
    {paE₁ : AExpr Γ₁ (embedTy a1gParams2Ty)} {simE₁ : AExpr Γ₁ (embedTy fgSimTy)}
    {sigBE₁ : AExpr Γ₁ .nat} {auxE₁ : AExpr Γ₁ fgAuthShadowAuxTy}
    {xE₁ : AExpr Γ₁ authSendQAtomicTy} {ρ₁ : Env Γ₁}
    {paE₂ : AExpr Γ₂ (embedTy a1gParams2Ty)} {simE₂ : AExpr Γ₂ (embedTy fgSimTy)}
    {sigBE₂ : AExpr Γ₂ .nat} {auxE₂ : AExpr Γ₂ fgAuthShadowAuxTy}
    {xE₂ : AExpr Γ₂ authSendQAtomicTy} {ρ₂ : Env Γ₂}
    (hPa : paE₁.eval ρ₁ = paE₂.eval ρ₂) (hSim : simE₁.eval ρ₁ = simE₂.eval ρ₂)
    (hSigB : sigBE₁.eval ρ₁ = sigBE₂.eval ρ₂) (hAux : auxE₁.eval ρ₁ = auxE₂.eval ρ₂)
    (hX : xE₁.eval ρ₁ = xE₂.eval ρ₂) :
    (fgCoreArm_send S F opk paE₁ simE₁ sigBE₁ auxE₁ xE₁).eval ρ₁ =
      (fgCoreArm_send S F opk paE₂ simE₂ sigBE₂ auxE₂ xE₂).eval ρ₂ :=
  eval_bind_pair_liftGdh1_congr _
    (by simp only [Expr.eval, exprRename_succ_eval, auxSessSliceE,
      auxFgSessE, auxFgCtrE, auxFgRootSessE, auxFgRootCtrE, Expr.v0, Env.get, hPa, hSim, hAux, hX])
    (fun _ => by
      simp only [Expr.eval, auxPutSessSliceE, fgAuxMkE, auxFgRoAvlE, auxFgRootRoAvlE, auxRawAvlE,
        Expr.v0, Expr.v1, Env.get, hSigB, hAux])

private theorem fgCoreArm_recv_eval_congr (F : AuthKindFuels) (opk : Bool)
    {Γ₁ Γ₂ : List (Ty pqAtomicSig)}
    {simE₁ : AExpr Γ₁ (embedTy fgSimTy)} {sigBE₁ : AExpr Γ₁ .nat}
    {auxE₁ : AExpr Γ₁ fgAuthShadowAuxTy} {xE₁ : AExpr Γ₁ authRecvQAtomicTy} {ρ₁ : Env Γ₁}
    {simE₂ : AExpr Γ₂ (embedTy fgSimTy)} {sigBE₂ : AExpr Γ₂ .nat}
    {auxE₂ : AExpr Γ₂ fgAuthShadowAuxTy} {xE₂ : AExpr Γ₂ authRecvQAtomicTy} {ρ₂ : Env Γ₂}
    (hSim : simE₁.eval ρ₁ = simE₂.eval ρ₂) (hSigB : sigBE₁.eval ρ₁ = sigBE₂.eval ρ₂)
    (hAux : auxE₁.eval ρ₁ = auxE₂.eval ρ₂) (hX : xE₁.eval ρ₁ = xE₂.eval ρ₂) :
    (fgCoreArm_recv S F opk simE₁ sigBE₁ auxE₁ xE₁).eval ρ₁ =
      (fgCoreArm_recv S F opk simE₂ sigBE₂ auxE₂ xE₂).eval ρ₂ :=
  eval_bind_pair_liftGdh1_congr _
    (by simp only [Expr.eval, exprRename_succ_eval, auxSessSliceE,
      auxFgSessE, auxFgCtrE, auxFgRootSessE, auxFgRootCtrE, Expr.v0, Env.get, hSim, hAux, hX])
    (fun _ => by
      simp only [Expr.eval, auxPutSessSliceE, fgAuxMkE, auxFgRoAvlE, auxFgRootRoAvlE, auxRawAvlE,
        Expr.v0, Expr.v1, Env.get, hSigB, hAux])

/-! ## Shared halt-guard core wrapping and `a1g` handler step -/

private theorem fgHaltGuard_core_sim
    {Payload : Type} {Γ : List (Ty pqAtomicSig)} {Guard : Ty pqAtomicSig}
    {StNew : Type} {StLeg : Ty pqSig} {mkQ : Payload → AuthQuery S}
    {armEvalNew : (embedTy a1gParams2Ty).denote → (embedTy fgSimTy).denote → ℕ →
      fgAuthShadowAuxTy.denote → Payload → OracleComp AuthSigDdhSpec fgCoreOutTy.denote}
    (hArm : FgArmSim S b mkQ armEvalNew)
    (paE : AExpr Γ (embedTy a1gParams2Ty)) (simE : AExpr Γ (embedTy fgSimTy))
    (core : AComp Γ fgCoreOutTy) (ρ : Env Γ) (gVal : Guard.denote)
    (c : Fin 4 → ℕ) (s' : StNew) (pa : (embedTy a1gParams2Ty).denote)
    (sim : (embedTy fgSimTy).denote) (sigB : ℕ) (aux : fgAuthShadowAuxTy.denote) (x : Payload)
    (hc : ∀ j, c j ≤ authSimBounds b j)
    (hroom : ∀ j, authSimPred S j (mkQ x) → c j + 1 ≤ authSimBounds b j)
    (hPa : paE.eval ρ = pa) (hSim : simE.eval ρ = sim)
    (hInvSim : FgSimShadowInv S b c sim aux)
    (forget : StNew → (embedTy StLeg).denote) (invNew : (Fin 4 → ℕ) → StNew → Prop)
    (mkNew : fgCoreOutTy.denote → StNew) (mkLeg : fgSimTy.denote × ℕ → StLeg.denote)
    (hForgetS : forget s' = embedVal StLeg (projVal StLeg (forget s')))
    (hInvBump : invNew (bumpPred (authSimPred S) c (mkQ x)) s')
    (hCore : core.eval ρ = armEvalNew pa sim sigB aux x)
    (hProj : ∀ r : fgCoreOutTy.denote,
      forget (mkNew r) = embedVal StLeg (mkLeg (projVal fgSimTy r.2.1.1, r.2.1.2)))
    (hInvLift : ∀ r : fgCoreOutTy.denote,
      FgSimShadowInv S b (bumpPred (authSimPred S) c (mkQ x)) r.2.1.1 r.2.2 →
      invNew (bumpPred (authSimPred S) c (mkQ x)) (mkNew r)) :
    let compNew : OracleComp AuthSigDdhSpec ((embedTy authRespTy).denote × StNew) :=
      if (a1gHaltGuard2E (AuthKindFuels.ofBudget S b).K_on paE simE).eval ρ = true then
        pure (Sum.inl (), s')
      else (compRename Var.succ core).eval (.cons gVal ρ) >>= fun r => pure (r.1, mkNew r)
    let compLeg : OracleComp AuthSigDdhSpec (authRespTy.denote × StLeg.denote) :=
      if (legHaltGuardE b.q_total).eval
          (.cons (projVal a1gParams2Ty pa) (.cons (projVal fgSimTy sim) .nil)) = true then
        pure (Sum.inl (), projVal StLeg (forget s'))
      else
        (fun out => (out.1, mkLeg out.2)) <$>
          (legacyCoreArmComp S b).eval
            (.cons (projVal a1gParams2Ty pa) (.cons (projVal fgSimTy sim)
              (.cons sigB (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc (mkQ x))
                .nil))))
    Prod.map id forget <$> compNew = embedVal (.prod authRespTy StLeg) <$> compLeg ∧
    ∀ p ∈ support compNew, invNew (bumpPred (authSimPred S) c (mkQ x)) p.2 := by
  dsimp only
  rw [a1gHaltGuard2E_eval_eq S b paE simE ρ (hSim ▸ hInvSim), hPa, hSim]
  split
  · refine ⟨?_, fun p hp => ?_⟩
    · simp only [map_pure, Prod.map, id]
      exact congrArg pure (Prod.ext rfl hForgetS)
    · simp only [support_pure, Set.mem_singleton_iff] at hp
      exact hp ▸ hInvBump
  · rw [(compRename_eval core Var.succ ρ (.cons gVal ρ) (fun _ => rfl)).trans hCore]
    obtain ⟨hMapArm, hSupArm⟩ := hArm c pa sim sigB aux x hc hroom hInvSim
    refine ⟨?_, fun p hp => ?_⟩
    · have hFactor :
          (Prod.map id forget <$>
            (armEvalNew pa sim sigB aux x >>= fun r => pure (r.1, mkNew r))) =
          (fun q => (q.1, embedVal StLeg (mkLeg (projVal fgSimTy q.2.1, q.2.2)))) <$>
            (Prod.map id Prod.fst <$> armEvalNew pa sim sigB aux x) := by
        simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply, Prod.map, id]
        exact bind_congr fun r => congrArg pure (Prod.ext rfl (hProj r))
      rw [hFactor, hMapArm, legacyCoreArmEval_eq_map]
      erw [Functor.map_map, Functor.map_map]
      congr 1
      funext out
      exact congrArg (fun s => (embedVal authRespTy out.1, embedVal StLeg (mkLeg (s, out.2.2))))
        (projVal_embedVal fgSimTy out.2.1)
    · rw [mem_support_bind_iff] at hp
      rcases hp with ⟨r, hr, hp⟩
      rw [support_pure, Set.mem_singleton_iff] at hp
      exact hp ▸ hInvLift r (hSupArm r hr)

private theorem a1gWrapCoreArm_sim
    {Payload : Type} {X : Ty pqAtomicSig} {mkQ : Payload → AuthQuery S}
    {armEvalNew : (embedTy a1gParams2Ty).denote → (embedTy fgSimTy).denote → ℕ →
      fgAuthShadowAuxTy.denote → Payload → OracleComp AuthSigDdhSpec fgCoreOutTy.denote}
    (hArm : FgArmSim S b mkQ armEvalNew)
    (core : AComp [X, a1g2ShadowStTy, authQueryAtomicTy] fgCoreOutTy)
    (c : Fin 4 → ℕ) (s' : a1g2ShadowStTy.denote) (x : Payload) (xVal : X.denote)
    (q : AuthQuery S) (hq : q = mkQ x)
    (hc : ∀ j, c j ≤ authSimBounds b j)
    (hroom : ∀ j, authSimPred S j q → c j + 1 ≤ authSimBounds b j)
    (hInv : GdhAuthInv S b c s')
    (hCore : core.eval (.cons xVal (.cons s' (.cons ((authCodec S).qenc q) .nil))) =
      armEvalNew s'.1.1.1 s'.1.1.2 s'.1.2 s'.2 x) :
    Prod.map id forgetGdh <$>
        (a1gWrapCoreArm (AuthKindFuels.ofBudget S b) .v1 core).eval
          (.cons xVal (.cons s' (.cons ((authCodec S).qenc q) .nil))) =
      (gdhOldAtomicProg S b).handle.eval (.cons (forgetGdh s') (.cons ((authCodec S).qenc q) .nil)) ∧
    ∀ p ∈ support ((a1gWrapCoreArm (AuthKindFuels.ofBudget S b) .v1 core).eval
        (.cons xVal (.cons s' (.cons ((authCodec S).qenc q) .nil)))),
      GdhAuthInv S b (bumpPred (authSimPred S) c q) p.2 := by
  subst hq
  let ρ : Env [X, a1g2ShadowStTy, authQueryAtomicTy] :=
    .cons xVal (.cons s' (.cons ((authCodec S).qenc (mkQ x)) .nil))
  have hs1 : forgetGdh s' = embedVal a1g2StTy (projVal a1g2StTy s'.1) :=
    (embedVal_projVal a1g2StTy s'.1).symm
  dsimp only [gdhOldAtomicProg, liftAuth1Stage, fgAuth1KeyGapDhProg]
  rw [hs1]
  erw [liftAuthHandle_eval tlAuthSigDdh S (fun _ => rfl) (a1g2HandleDsl S b.q_total) _ (mkQ x)]
  dsimp only [a1g2HandleDsl, _root_.SignalPqxdh.LegacyCosted.authCodec]
  rw [a1gStep2C_eval_split S b]
  exact fgHaltGuard_core_sim (Guard := .prod a1g2ShadowStTy .unit) S b hArm
    (.fst (.fst (.fst .v1))) (.snd (.fst (.fst .v1))) core ρ
    (s', ()) c s' s'.1.1.1 s'.1.1.2 s'.1.2 s'.2 x hc hroom rfl rfl hInv forgetGdh (GdhAuthInv S b)
    (fun r => (((s'.1.1.1, r.2.1.1), r.2.1.2), r.2.2))
    (fun p => ((projVal a1gParams2Ty s'.1.1.1, p.1), p.2))
    hs1 (hInv.bump_unchanged (mkQ x) hroom) hCore
    (fun r => Prod.ext (Prod.ext (embedVal_projVal a1gParams2Ty s'.1.1.1).symm
      (embedVal_projVal fgSimTy r.2.1.1).symm) rfl)
    (fun _ h => h)

private def isNonSendAuthQ {S : Setup} : AuthQuery S → Bool
  | .sendOPK .. | .sendNoOPK .. => false
  | _ => true

attribute [local irreducible] fgCoreArm_send fgCoreArm_recv fgCoreArm_roQuery
  fgCoreArm_roRootQuery in
private theorem fgCoreArm_nonSend_dispatch_sim {StTy : Ty pqAtomicSig}
    (paE : ∀ {X}, AExpr [X, StTy, authQueryAtomicTy] (embedTy a1gParams2Ty))
    (simE : ∀ {X}, AExpr [X, StTy, authQueryAtomicTy] (embedTy fgSimTy))
    (sigBE : ∀ {X}, AExpr [X, StTy, authQueryAtomicTy] .nat)
    (auxE : ∀ {X}, AExpr [X, StTy, authQueryAtomicTy] fgAuthShadowAuxTy)
    (s' : StTy.denote) (t : AuthQuery S) (paVal : (embedTy a1gParams2Ty).denote)
    (simVal : (embedTy fgSimTy).denote) (sigBVal : ℕ) (auxVal : fgAuthShadowAuxTy.denote)
    (hPa : ∀ {X} (xVal : X.denote),
      (paE (X := X)).eval (.cons xVal (.cons s' (.cons ((authCodec S).qenc t) .nil))) = paVal)
    (hSim : ∀ {X} (xVal : X.denote),
      (simE (X := X)).eval (.cons xVal (.cons s' (.cons ((authCodec S).qenc t) .nil))) = simVal)
    (hSigB : ∀ {X} (xVal : X.denote),
      (sigBE (X := X)).eval (.cons xVal (.cons s' (.cons ((authCodec S).qenc t) .nil))) = sigBVal)
    (hAux : ∀ {X} (xVal : X.denote),
      (auxE (X := X)).eval (.cons xVal (.cons s' (.cons ((authCodec S).qenc t) .nil))) = auxVal)
    (wrap : ∀ {X}, AComp [X, StTy, authQueryAtomicTy] fgCoreOutTy →
      AComp [X, StTy, authQueryAtomicTy] (.prod (embedTy authRespTy) StTy))
    (armSendOpk armSendNoOpk :
      AComp [authSendQAtomicTy, StTy, authQueryAtomicTy] (.prod (embedTy authRespTy) StTy))
    (Goal : OracleComp AuthSigDdhSpec ((embedTy authRespTy).denote × StTy.denote) → Prop)
    (hArms : AllFgArmsSim S b) (hNS : isNonSendAuthQ t = true)
    (hWrap : ∀ {Payload : Type} {X : Ty pqAtomicSig} {mkQ : Payload → AuthQuery S}
      {armEvalNew : (embedTy a1gParams2Ty).denote → (embedTy fgSimTy).denote → ℕ →
        fgAuthShadowAuxTy.denote → Payload → OracleComp AuthSigDdhSpec fgCoreOutTy.denote},
      FgArmSim S b mkQ armEvalNew →
      ∀ (core : AComp [X, StTy, authQueryAtomicTy] fgCoreOutTy) (x : Payload) (xVal : X.denote),
      t = mkQ x →
      core.eval (.cons xVal (.cons s' (.cons ((authCodec S).qenc t) .nil))) =
        armEvalNew paVal simVal sigBVal auxVal x →
      Goal ((wrap core).eval (.cons xVal (.cons s' (.cons ((authCodec S).qenc t) .nil))))) :
    let F := AuthKindFuels.ofBudget S b
    Goal (dispatchAuthQEval (.cons s' (.cons ((authCodec S).qenc t) .nil)) t
      (wrap (fgCoreArm_initPrin F paE simE sigBE auxE .v0))
      (wrap (fgCoreArm_corrupt F simE sigBE auxE .v0))
      (wrap (fgCoreArm_genSPK F paE simE sigBE auxE .v0))
      (wrap (fgCoreArm_genOPK F simE sigBE auxE .v0))
      armSendOpk armSendNoOpk
      (wrap (fgCoreArm_recv S F true simE sigBE auxE .v0))
      (wrap (fgCoreArm_recv S F false simE sigBE auxE .v0))
      (wrap (fgCoreArm_roQuery F simE sigBE auxE .v0))
      (wrap (fgCoreArm_roRootQuery F simE sigBE auxE .v0))
      (wrap (fgCoreArm_revealDh simE sigBE auxE))
      (wrap (fgCoreArm_registerKey simE sigBE auxE .v0))) := by
  dsimp only [dispatchAuthQEval]
  cases t with
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ => cases hNS
  | initPrin u =>
    refine hWrap (X := .nat) hArms.initPrin _ u u.val rfl ?_
    simp only [fgCoreArm_initPrin, armEval_initPrin, Comp.eval, Expr.eval, pure_bind, Env.get,
      Expr.v0, Expr.v1, exprRename_succ_eval, liftGdh1_eval, hPa, hSim, hSigB, hAux]
  | corruptIK u =>
    refine hWrap (X := .nat) hArms.corruptIK _ u u.val rfl ?_
    simp only [fgCoreArm_corrupt, armEval_corruptIK, Comp.eval, Expr.eval, pure_bind, Env.get,
      Expr.v0, Expr.v1, exprRename_succ_eval, liftGdh1_eval, hSim, hSigB, hAux]
  | genSPK u j =>
    refine hWrap (X := .prod .nat .nat) hArms.genSPK _ (u, j) (u.val, j.val) rfl ?_
    simp only [fgCoreArm_genSPK, armEval_genSPK, Comp.eval, Expr.eval, pure_bind, Env.get,
      Expr.v0, Expr.v1, exprRename_succ_eval, liftCs1_eval, hPa, hSim, hSigB, hAux]
  | genOPK u j o =>
    refine hWrap (X := .prod .nat (.prod .nat .nat)) hArms.genOPK _ (u, j, o)
      (u.val, (j.val, o.val)) rfl ?_
    simp only [fgCoreArm_genOPK, armEval_genOPK, Comp.eval, Expr.eval, pure_bind, Env.get,
      Expr.v0, Expr.v1, exprRename_succ_eval, liftGdh1_eval, hSim, hSigB, hAux]
  | recvOPK k j o msg =>
    refine hWrap (X := authRecvQAtomicTy) hArms.recvOPK _ (k, j, o, msg)
      (k.val, (j.val, (o.val, preKeyMsgV msg))) rfl ?_
    exact fgCoreArm_recv_eval_congr S _ _ (hSim _) (hSigB _) (hAux _) rfl
  | recvNoOPK k j n msg =>
    refine hWrap (X := authRecvQAtomicTy) hArms.recvNoOPK _ (k, j, n, msg)
      (k.val, (j.val, (n.val, preKeyMsgV msg))) rfl ?_
    exact fgCoreArm_recv_eval_congr S _ _ (hSim _) (hSigB _) (hAux _) rfl
  | roQuery sec =>
    refine hWrap (X := PB 192) hArms.roQuery _ sec sec rfl ?_
    exact fgCoreArm_roQuery_eval_congr _ (hSim _) (hSigB _) (hAux _) rfl
  | roRootQuery rk dh =>
    refine hWrap (X := .prod (PB 32) (PB 32)) hArms.roRootQuery _ (rk, dh) (rk, dh) rfl ?_
    exact fgCoreArm_roRootQuery_eval_congr _ (hSim _) (hSigB _) (hAux _) rfl
  | revealDhSecrets =>
    refine hWrap (X := .unit) hArms.revealDhSecrets _ () () rfl ?_
    simp only [fgCoreArm_revealDh, Comp.eval, Expr.eval, hSim, hSigB, hAux]
    rfl
  | registerKey sk =>
    refine hWrap (X := PB 32) hArms.registerKey _ sk sk rfl ?_
    simp only [fgCoreArm_registerKey, armEval_registerKey, Comp.eval, Expr.eval, pure_bind,
      Env.get, Expr.v0, Expr.v1, exprRename_succ_eval, liftGdh1_eval, hSim, hSigB, hAux]

attribute [local irreducible] a1gWrapCoreArm fgCoreArm_send fgCoreArm_recv fgCoreArm_roQuery
  fgCoreArm_roRootQuery in
private theorem a1g2KindHandle_step_of_arms
    (hArms : AllFgArmsSim S b) (c : Fin 4 → ℕ) (s' : a1g2ShadowStTy.denote) (t : AuthQuery S)
    (hc : ∀ j, c j ≤ authSimBounds b j)
    (hroom : ∀ j, authSimPred S j t → c j + 1 ≤ authSimBounds b j)
    (hInv : GdhAuthInv S b c s') :
    Prod.map id forgetGdh <$>
        (a1g2KindProg S b).handle.eval (.cons s' (.cons ((authCodec S).qenc t) .nil)) =
      (gdhOldAtomicProg S b).handle.eval
        (.cons (forgetGdh s') (.cons ((authCodec S).qenc t) .nil)) ∧
    ∀ p ∈ support ((a1g2KindProg S b).handle.eval (.cons s' (.cons ((authCodec S).qenc t) .nil))),
      GdhAuthInv S b (bumpPred (authSimPred S) c t) p.2 := by
  rw [show (a1g2KindProg S b).handle.eval (.cons s' (.cons ((authCodec S).qenc t) .nil)) = _ from
    dispatchAuthQ_eval_qenc .v1
      (.cons s' (.cons ((authCodec S).qenc t) .nil) : Env [a1g2ShadowStTy, authQueryAtomicTy])
      t rfl _ _ _ _ _ _ _ _ _ _ _ _]
  by_cases hNS : isNonSendAuthQ t = true
  · dsimp only [a1gArm_initPrin, a1gArm_corrupt, a1gArm_genSPK, a1gArm_genOPK, a1gArm_recv,
      a1gArm_roQuery, a1gArm_roRootQuery, a1gArm_revealDh, a1gArm_registerKey]
    exact fgCoreArm_nonSend_dispatch_sim S b
      (fun {_} => .fst (.fst (.fst .v1))) (fun {_} => .snd (.fst (.fst .v1)))
      (fun {_} => .snd (.fst .v1)) (fun {_} => .snd .v1)
      s' t s'.1.1.1 s'.1.1.2 s'.1.2 s'.2
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun {_} => a1gWrapCoreArm (AuthKindFuels.ofBudget S b) .v1) _ _
      (fun m => Prod.map id forgetGdh <$> m =
          (gdhOldAtomicProg S b).handle.eval
            (.cons (forgetGdh s') (.cons ((authCodec S).qenc t) .nil)) ∧
        ∀ p ∈ support m, GdhAuthInv S b (bumpPred (authSimPred S) c t) p.2)
      hArms hNS (fun hArm core x xVal hq hCore =>
        a1gWrapCoreArm_sim S b hArm core c s' x xVal t hq hc hroom hInv hCore)
  · dsimp only [dispatchAuthQEval]
    cases t with
    | sendOPK u i bu m0 m1 =>
      dsimp only [a1gArm_send]
      exact a1gWrapCoreArm_sim (X := authSendQAtomicTy) S b hArms.sendOPK _ c s'
        (u, i, bu, m0, m1) (u.val, (i.val, (bundleV (ℓ := 0) (Pt := Empty) bu, (m0, m1))))
        (.sendOPK u i bu m0 m1) rfl hc hroom hInv
        (fgCoreArm_send_eval_congr S _ _ rfl rfl rfl rfl rfl)
    | sendNoOPK u i bu m0 m1 =>
      dsimp only [a1gArm_send]
      exact a1gWrapCoreArm_sim (X := authSendQAtomicTy) S b hArms.sendNoOPK _ c s'
        (u, i, bu, m0, m1) (u.val, (i.val, (bundleV (ℓ := 0) (Pt := Empty) bu, (m0, m1))))
        (.sendNoOPK u i bu m0 m1) rfl hc hroom hInv
        (fgCoreArm_send_eval_congr S _ _ rfl rfl rfl rfl rfl)
    | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _
    | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ | roQuery _ | roRootQuery _ _
    | revealDhSecrets | registerKey _ => exact absurd rfl hNS

/-! ## `a1s` EUF-CMA delegation, send-check, and handler step -/

private theorem a1sIsFrozenE_false_imp_none {Γ : List (Ty pqAtomicSig)}
    (sLegE : AExpr Γ (embedTy a1sStTy)) (ρ : Env Γ) (s1 : (embedTy a1sStTy).denote)
    (hs : sLegE.eval ρ = s1) (hFalse : (a1sIsFrozenE sLegE).eval ρ = false) :
    s1.2.2.2 = none := by
  rw [show (a1sIsFrozenE sLegE).eval ρ =
      (isSomeE (a1sFg (.var .vz))).eval (.cons (projVal a1sStTy (sLegE.eval ρ)) .nil) from
    liftExpr1_eval _ sLegE ρ, hs] at hFalse
  rcases s1 with ⟨g, tp, tpk, fg⟩
  cases fg with
  | none => rfl
  | some _ => cases hFalse

private theorem a1sPutSimSigBE_eval_eq {Γ : List (Ty pqAtomicSig)}
    (sLegE : AExpr Γ (embedTy a1sStTy)) (simSigBE : AExpr Γ (.prod (embedTy fgSimTy) .nat))
    (ρ : Env Γ) :
    (a1sPutSimSigBE sLegE simSigBE).eval ρ =
      embedVal a1sStTy
        ((((projVal a1sStTy (sLegE.eval ρ)).1.1.1, projVal fgSimTy (simSigBE.eval ρ).1),
          (simSigBE.eval ρ).2),
          (projVal a1sStTy (sLegE.eval ρ)).2) := by
  dsimp only [a1sPutSimSigBE]
  rw [liftExpr2_eval]
  rfl

private theorem ite_bind_pure_map {ι : Type} {spec : OracleSpec ι} {α β γ : Type}
    (p : Prop) [Decidable p] (a : α) (m : OracleComp spec β) (f : β → α) (g : α → γ) :
    ((if p then pure a else f <$> m) >>= fun r => pure (g r)) =
      if p then pure (g a) else (g ∘ f) <$> m := by
  split
  · rw [pure_bind]
  · simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    rfl

private theorem a1sDelegateCoreArm_sim
    {Payload : Type} {Γ : List (Ty pqAtomicSig)} {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    {mkQ : Payload → AuthQuery S}
    {armEvalNew : (embedTy a1gParams2Ty).denote → (embedTy fgSimTy).denote → ℕ →
      fgAuthShadowAuxTy.denote → Payload → OracleComp AuthSigDdhSpec fgCoreOutTy.denote}
    (hArm : FgArmSim S b mkQ armEvalNew) (stE : AExpr Γ a1s2ShadowStTy)
    (core : AComp Γ fgCoreOutTy) (ρ : Env Γ) (env : Env Δ)
    (s : Var Γ₁ a1sStTy) (qv : Var Γ₂ authQueryTy)
    (c : Fin 4 → ℕ) (s' : a1s2ShadowStTy.denote) (x : Payload) (q : AuthQuery S)
    (hq : q = mkQ x) (hst : stE.eval ρ = s')
    (hsLeg : env.get (Ext.wk s) = projVal a1sStTy s'.1)
    (hqLeg : env.get (Ext.wk qv) = (_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc q)
    (hc : ∀ j, c j ≤ authSimBounds b j)
    (hroom : ∀ j, authSimPred S j q → c j + 1 ≤ authSimBounds b j)
    (hInv : SigAuthInv S b c s')
    (hCore : core.eval ρ =
      armEvalNew ((a1sCaseAPa2AtomicE (.fst stE)).eval ρ) s'.1.1.1.2 s'.1.1.2 s'.2 x) :
    Prod.map id forgetSig <$>
        (a1sDelegateCoreArm (AuthKindFuels.ofBudget S b) stE core).eval ρ =
      embedVal a1sRS <$> (a1sDelegate2C S b.q_total (Δ := Δ) s qv).eval env ∧
    ∀ p ∈ support ((a1sDelegateCoreArm (AuthKindFuels.ofBudget S b) stE core).eval ρ),
      SigAuthInv S b (bumpPred (authSimPred S) c q) p.2 := by
  subst hq
  have hPaProj0 :
      projVal a1gParams2Ty ((a1sCaseAPa2AtomicE (.fst stE)).eval ρ) =
        (a1sCaseAPa2 (a1sTpk (v s)) (a1sTp (v s))).eval env := by
    dsimp only [a1sCaseAPa2AtomicE]
    rw [liftExpr1_eval, projVal_embedVal]
    simp only [v, Var.vz, Expr.eval, Env.get, hst, hsLeg]
  generalize hPaVal : (a1sCaseAPa2AtomicE (.fst stE)).eval ρ = paVal at hPaProj0 hCore
  let g2Val : a1g2StTy.denote :=
    ((projVal a1gParams2Ty paVal, projVal fgSimTy s'.1.1.1.2), s'.1.1.2)
  have hLetG2 :
      (Expr.pair (.pair (a1sCaseAPa2 (a1sTpk (v s)) (a1sTp (v s))) (.snd (.fst (a1sG (v s)))))
        (.snd (a1sG (v s)))).eval env = g2Val :=
    Prod.ext
      (Prod.ext hPaProj0.symm (by
        simp only [v, Expr.eval, hsLeg]
        rfl))
      (by
        simp only [v, Expr.eval, hsLeg]
        rfl)
  have hDelRhs :
      (a1sDelegate2C S b.q_total (Δ := Δ) s qv).eval env =
        (a1gStep2C S b.q_total (Δ := a1g2StTy :: Δ) (.zero : Var (a1g2StTy :: Δ) _) qv).eval
          (.cons g2Val env) >>= fun r =>
          pure (r.1, ((((projVal a1sStTy s'.1).1.1.1, r.2.1.2), r.2.2),
            (projVal a1sStTy s'.1).2)) := by
    dsimp only [a1sDelegate2C, letV, Comp.letC, bindV]
    simp only [Comp.eval, hLetG2, pure_bind]
    exact bind_congr fun _ => by simp only [v, Ext.wk, Expr.eval, Env.get, hsLeg]
  rw [hDelRhs, a1gStep2C_eval_split S b (.zero : Var (a1g2StTy :: Δ) _) qv (.cons g2Val env)]
  simp only [Ext.wk, Env.get, hqLeg]
  erw [ite_bind_pure_map]
  let ρ₁ : Env (Ty.prod a1s2ShadowStTy .unit :: Γ) := .cons (s', ()) ρ
  have hNewEq :
      (a1sDelegateCoreArm (AuthKindFuels.ofBudget S b) stE core).eval ρ =
      if (a1gHaltGuard2E (AuthKindFuels.ofBudget S b).K_on
          (a1sCaseAPa2AtomicE (.fst stE)) (a1sSimAtomicE (.fst stE))).eval ρ = true then
        pure (Sum.inl (), s')
      else (compRename Var.succ core).eval ρ₁ >>= fun r =>
        pure (r.1, ((a1sPutSimSigBE (.fst (.fst .v1)) (.fst (.snd .v0))).eval (.cons r ρ₁),
          r.2.2)) := by
    dsimp only [a1sDelegateCoreArm]
    change (if _ = true then _ else _) = _
    split
    · simp only [Comp.eval, Expr.eval, aNoneAtomicE, hst]
    · simp only [Comp.eval, Expr.eval, pure_bind, hst]
      rfl
  rw [hNewEq]
  exact fgHaltGuard_core_sim (Guard := .prod a1s2ShadowStTy .unit) S b hArm
    (a1sCaseAPa2AtomicE (.fst stE)) (a1sSimAtomicE (.fst stE))
    core ρ (s', ()) c s' paVal s'.1.1.1.2 s'.1.1.2 s'.2 x hc hroom hPaVal
    (by simp only [a1sSimAtomicE, Expr.eval, hst]) hInv forgetSig (SigAuthInv S b)
    (fun r => ((a1sPutSimSigBE (.fst (.fst .v1)) (.fst (.snd .v0))).eval (.cons r ρ₁), r.2.2))
    (fun p => ((((projVal a1sStTy s'.1).1.1.1, p.1), p.2), (projVal a1sStTy s'.1).2))
    (embedVal_projVal a1sStTy s'.1).symm (hInv.bump_unchanged (mkQ x) hroom) hCore
    (fun r => a1sPutSimSigBE_eval_eq _ _ (.cons r ρ₁))
    (fun r hSup => by
      have hPutSim : ((a1sPutSimSigBE (.fst (.fst .v1)) (.fst (.snd .v0))).eval
          (.cons r ρ₁)).1.1.2 = r.2.1.1 := by
        rw [a1sPutSimSigBE_eval_eq]
        exact embedVal_projVal fgSimTy r.2.1.1
      dsimp only [SigAuthInv]
      rwa [hPutSim])

private theorem sigOldAtomicProg_handle_eval (s' : a1s2ShadowStTy.denote) (q : AuthQuery S) :
    (sigOldAtomicProg S b).handle.eval
      (.cons (forgetSig s') (.cons ((authCodec S).qenc q) .nil)) =
    embedVal a1sRS <$>
      (a1sStep2C S b.q_total (Δ := [a1sStTy, authQueryTy])
        (.vz : Var [a1sStTy, authQueryTy] a1sStTy)
        (.vs .vz : Var [a1sStTy, authQueryTy] authQueryTy)).eval
        (.cons (projVal a1sStTy s'.1)
          (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc q) .nil)) := by
  dsimp only [sigOldAtomicProg, liftAuth1Stage, sigAuth1KeyDslProg]
  conv_lhs =>
    rw [show forgetSig s' = embedVal a1sStTy (projVal a1sStTy s'.1) from
      (embedVal_projVal a1sStTy s'.1).symm]
  exact liftAuthHandle_eval tlAuthSigDdh S (fun _ => rfl) (a1sHandle2Dsl S b.q_total)
    (projVal a1sStTy s'.1) q

private theorem a1sPreC_eval_nonSend (K : ℕ) (sLeg : a1sStTy.denote) (q : AuthQuery S)
    (hNS : isNonSendAuthQ q = true) :
    (a1sPreC S K (Δ := [a1sStTy, authQueryTy])
      (.vz : Var [a1sStTy, authQueryTy] a1sStTy)
      (.vs .vz : Var [a1sStTy, authQueryTy] authQueryTy)).eval
      (.cons sLeg (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc q) .nil)) =
    pure (Sum.inr ()) := by
  cases q with
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ => cases hNS
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _
  | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ | roQuery _ | roRootQuery _ _
  | revealDhSecrets | registerKey _ => rfl

private theorem eval_bindV_caseSumV {Δ : List (Ty pqSig)} {α β : Ty pqSig}
    (c1 : Comp pqxdhOps pqSigAndDdhIface Δ (.sum α β))
    (cInr : Comp pqxdhOps pqSigAndDdhIface (β :: .sum α β :: Δ) α)
    (ρ : Env Δ) :
    (bindV c1 fun pre => caseSumV (v pre) (fun r => .ret (v r)) fun _ => cInr).eval ρ =
      c1.eval ρ >>= fun pre => match pre with
        | .inl a => pure a
        | .inr b => cInr.eval (.cons b (.cons (.inr b) ρ)) := by
  change (c1.eval ρ >>= fun pre => _) = _
  refine bind_congr fun pre => ?_
  cases pre with
  | inl _ => rfl
  | inr _ => rfl

attribute [local irreducible] a1sPreC a1sDelegate2C in
private theorem a1sFrozen_ite_sim {X : Ty pqAtomicSig}
    (body : AComp [X, a1s2ShadowStTy, authQueryAtomicTy] (.prod (embedTy authRespTy) a1s2ShadowStTy))
    (c : Fin 4 → ℕ) (s' : a1s2ShadowStTy.denote) (xVal : X.denote) (q : AuthQuery S)
    (hroom : ∀ j, authSimPred S j q → c j + 1 ≤ authSimBounds b j) (hInv : SigAuthInv S b c s')
    (hNotFrozen : s'.1.2.2.2 = none →
      Prod.map id forgetSig <$> body.eval
          (.cons xVal (.cons s' (.cons ((authCodec S).qenc q) .nil))) =
        embedVal a1sRS <$>
          (bindV (a1sPreC S b.q_total (Δ := [a1sStTy, authQueryTy])
              (.vz : Var [a1sStTy, authQueryTy] _) (.vs .vz : Var [a1sStTy, authQueryTy] _))
            fun pre =>
            caseSumV (v pre) (fun r => .ret (v r)) fun _ =>
              a1sDelegate2C S b.q_total
                (.vz : Var [a1sStTy, authQueryTy] _) (.vs .vz : Var [a1sStTy, authQueryTy] _)).eval
            (.cons (projVal a1sStTy s'.1)
              (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc q) .nil)) ∧
      ∀ p ∈ support (body.eval (.cons xVal (.cons s' (.cons ((authCodec S).qenc q) .nil)))),
        SigAuthInv S b (bumpPred (authSimPred S) c q) p.2) :
    Prod.map id forgetSig <$>
        (Comp.ite (a1sIsFrozenE (.fst .v1)) (.ret (.pair aNoneAtomicE .v1)) body).eval
          (.cons xVal (.cons s' (.cons ((authCodec S).qenc q) .nil))) =
      (sigOldAtomicProg S b).handle.eval
        (.cons (forgetSig s') (.cons ((authCodec S).qenc q) .nil)) ∧
    ∀ p ∈ support ((Comp.ite (a1sIsFrozenE (.fst .v1)) (.ret (.pair aNoneAtomicE .v1)) body).eval
        (.cons xVal (.cons s' (.cons ((authCodec S).qenc q) .nil)))),
      SigAuthInv S b (bumpPred (authSimPred S) c q) p.2 := by
  let ρ : Env [X, a1s2ShadowStTy, authQueryAtomicTy] :=
    .cons xVal (.cons s' (.cons ((authCodec S).qenc q) .nil))
  let ρLeg : Env [a1sStTy, authQueryTy] :=
    .cons (projVal a1sStTy s'.1) (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc q) .nil)
  rw [sigOldAtomicProg_handle_eval S b s' q]
  have hFrzEq :
      (a1sIsFrozenE (.fst (.v1 : AExpr [X, a1s2ShadowStTy, authQueryAtomicTy] _))).eval ρ =
      (isSomeE (a1sFg (v (.vz : Var [a1sStTy, authQueryTy] _)))).eval ρLeg :=
    liftExpr1_eval _ (.fst .v1) ρ
  dsimp only [a1sStep2C, Comp.iteC, Comp.eval]
  rw [hFrzEq]
  split
  · refine ⟨?_, fun p hp => ?_⟩
    · simp only [Expr.eval, Expr.v1, v, Ext.wk, Var.vz, Env.get, aNoneAtomicE, aNone,
        forgetSig, map_pure, Prod.map, id]
      exact congrArg pure (congrArg (Prod.mk (Sum.inl ())) (embedVal_projVal a1sStTy s'.1).symm)
    · simp only [Expr.eval, Expr.v1, Env.get, support_pure, Set.mem_singleton_iff] at hp
      exact hp ▸ hInv.bump_unchanged q hroom
  · rename_i hFrzFalse
    exact hNotFrozen (a1sIsFrozenE_false_imp_none (.fst .v1) ρ s'.1 rfl
      (Bool.eq_false_iff.mpr (by rwa [hFrzEq])))

attribute [local irreducible] a1sPreC a1sDelegate2C a1sDelegateCoreArm in
private theorem a1sWrapNonSendArm_sim
    {Payload : Type} {X : Ty pqAtomicSig} {mkQ : Payload → AuthQuery S}
    {armEvalNew : (embedTy a1gParams2Ty).denote → (embedTy fgSimTy).denote → ℕ →
      fgAuthShadowAuxTy.denote → Payload → OracleComp AuthSigDdhSpec fgCoreOutTy.denote}
    (hArm : FgArmSim S b mkQ armEvalNew)
    (core : AComp [X, a1s2ShadowStTy, authQueryAtomicTy] fgCoreOutTy)
    (c : Fin 4 → ℕ) (s' : a1s2ShadowStTy.denote) (x : Payload) (xVal : X.denote)
    (q : AuthQuery S) (hq : q = mkQ x) (hNS : isNonSendAuthQ q = true)
    (hc : ∀ j, c j ≤ authSimBounds b j)
    (hroom : ∀ j, authSimPred S j q → c j + 1 ≤ authSimBounds b j)
    (hInv : SigAuthInv S b c s')
    (hCore : core.eval (.cons xVal (.cons s' (.cons ((authCodec S).qenc q) .nil))) =
      armEvalNew ((a1sCaseAPa2AtomicE (.fst .v1)).eval
        (.cons xVal (.cons s' (.cons ((authCodec S).qenc q) .nil)))) s'.1.1.1.2 s'.1.1.2 s'.2 x) :
    Prod.map id forgetSig <$>
        (a1sWrapNonSendArm (AuthKindFuels.ofBudget S b) .v1 core).eval
          (.cons xVal (.cons s' (.cons ((authCodec S).qenc q) .nil))) =
      (sigOldAtomicProg S b).handle.eval
        (.cons (forgetSig s') (.cons ((authCodec S).qenc q) .nil)) ∧
    ∀ p ∈ support ((a1sWrapNonSendArm (AuthKindFuels.ofBudget S b) .v1 core).eval
        (.cons xVal (.cons s' (.cons ((authCodec S).qenc q) .nil)))),
      SigAuthInv S b (bumpPred (authSimPred S) c q) p.2 := by
  dsimp only [a1sWrapNonSendArm]
  refine a1sFrozen_ite_sim S b _ c s' xVal q hroom hInv fun _ => ?_
  erw [eval_bindV_caseSumV]
  rw [a1sPreC_eval_nonSend S b.q_total (projVal a1sStTy s'.1) q hNS, pure_bind]
  exact a1sDelegateCoreArm_sim S b hArm .v1 core _ _ .vz (.vs .vz)
    c s' x q hq rfl rfl rfl hc hroom hInv hCore

private abbrev sendIdxVal {S : Setup} (opk : Bool)
    (i : if opk then Fin S.N_send_opk else Fin S.N_send_no_opk) : ℕ :=
  match opk, i with
  | true, i => i.val
  | false, i => i.val

private abbrev sendAuthQ {S : Setup} (opk : Bool) (u : Fin S.N_id)
    (i : if opk then Fin S.N_send_opk else Fin S.N_send_no_opk)
    (bu : PreKeyBundleInput) (m0 m1 : Bytes) : AuthQuery S :=
  match opk, i with
  | true, i => .sendOPK u i bu m0 m1
  | false, i => .sendNoOPK u i bu m0 m1

private theorem a1sPreC_eval_send (K : ℕ) (opk : Bool) (sLeg : a1sStTy.denote) (u : Fin S.N_id)
    (i : if opk then Fin S.N_send_opk else Fin S.N_send_no_opk)
    (bu : PreKeyBundleInput) (m0 m1 : Bytes) :
    let q : AuthQuery S := match opk, i with
      | true, i => .sendOPK u i bu m0 m1
      | false, i => .sendNoOPK u i bu m0 m1
    let xLeg : sendQTy.denote :=
      (u.val, (sendIdxVal opk i,
        (_root_.SignalPqxdh.LegacyCosted.bundleV bu, (m0, m1))))
    (a1sPreC S K (Δ := [a1sStTy, authQueryTy])
      (.vz : Var [a1sStTy, authQueryTy] a1sStTy)
      (.vs .vz : Var [a1sStTy, authQueryTy] authQueryTy)).eval
      (.cons sLeg (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc q) .nil)) =
    (a1sSendCheckC (Δ := [a1sStTy, sendQTy]) S K
      (.vz : Var [a1sStTy, sendQTy] a1sStTy)
      (.vs .vz : Var [a1sStTy, sendQTy] sendQTy)).eval
      (.cons sLeg (.cons xLeg .nil)) := by
  cases opk
  all_goals
    dsimp only [a1sPreC, caseSumV, Comp.caseSumC,
      _root_.SignalPqxdh.LegacyCosted.authCodec, _root_.SignalPqxdh.LegacyCosted.authQenc]
    simp only [Comp.eval, Expr.eval, v, Ext.wk, Var.vz, Var.vs, Env.get]
    exact compRename_eval
      (a1sSendCheckC (Δ := [a1sStTy, sendQTy]) S K
        (.vz : Var [a1sStTy, sendQTy] _) (.vs .vz : Var [a1sStTy, sendQTy] _))
      (twoVarRen (Ext.wk (.vz : Var [a1sStTy, authQueryTy] a1sStTy)) (Ext.wk .zero))
      _ _ (twoVarRen_agree _ _ _).get

private theorem map_bind_eq_of_ptwise {ι : Type} {spec : OracleSpec ι} {α β γ δ ε : Type}
    (pL : γ → ε) (pR : δ → ε) (emb : α → β)
    (m : OracleComp spec α) (kL : β → OracleComp spec γ) (kR : α → OracleComp spec δ)
    (h : ∀ a, pL <$> kL (emb a) = pR <$> kR a) :
    pL <$> ((emb <$> m) >>= kL) = pR <$> (m >>= kR) := by
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
  refine bind_congr fun a => ?_
  simpa only [map_eq_bind_pure_comp] using h a

private theorem eval_bind_caseSum {Γ : List (Ty pqAtomicSig)} {α β γ : Ty pqAtomicSig}
    (c1 : AComp Γ (.sum α β)) (eInl : AExpr (α :: .sum α β :: Γ) γ)
    (cInr : AComp (β :: .sum α β :: Γ) γ) (ρ : Env Γ) :
    (Comp.bind c1 (.caseSum .v0 (.ret eInl) cInr)).eval ρ =
      c1.eval ρ >>= fun pre => match pre with
        | .inl a => pure (eInl.eval (.cons a (.cons (.inl a) ρ)))
        | .inr b => cInr.eval (.cons b (.cons (.inr b) ρ)) := by
  change (c1.eval ρ >>= fun pre => _) = _
  refine bind_congr fun pre => ?_
  cases pre with
  | inl _ => rfl
  | inr _ => rfl

attribute [local irreducible] liftCs1 a1sSendCheckLegC a1sPreC a1sSendCheckC a1sDelegate2C
  a1sDelegateCoreArm fgCoreArm_send in
private theorem a1sArm_send_core_sim (opk : Bool)
    (hArms : AllFgArmsSim S b) (hSendChk : SigSendCheckSim S b)
    (c : Fin 4 → ℕ) (s' : a1s2ShadowStTy.denote) (u : Fin S.N_id)
    (i : if opk then Fin S.N_send_opk else Fin S.N_send_no_opk)
    (bu : PreKeyBundleInput) (m0 m1 : Bytes)
    (hc : ∀ j, c j ≤ authSimBounds b j)
    (hroom : ∀ j, authSimPred S j (sendAuthQ opk u i bu m0 m1) → c j + 1 ≤ authSimBounds b j)
    (hInv : SigAuthInv S b c s') :
    Prod.map id forgetSig <$>
        (a1sArm_send S (AuthKindFuels.ofBudget S b) opk).eval
          (.cons (u.val, (sendIdxVal opk i, (bundleV (ℓ := 0) (Pt := Empty) bu, (m0, m1))))
            (.cons s' (.cons ((authCodec S).qenc (sendAuthQ opk u i bu m0 m1)) .nil))) =
      (sigOldAtomicProg S b).handle.eval
        (.cons (forgetSig s') (.cons ((authCodec S).qenc (sendAuthQ opk u i bu m0 m1)) .nil)) ∧
    ∀ p ∈ support ((a1sArm_send S (AuthKindFuels.ofBudget S b) opk).eval
        (.cons (u.val, (sendIdxVal opk i, (bundleV (ℓ := 0) (Pt := Empty) bu, (m0, m1))))
          (.cons s' (.cons ((authCodec S).qenc (sendAuthQ opk u i bu m0 m1)) .nil)))),
      SigAuthInv S b (bumpPred (authSimPred S) c (sendAuthQ opk u i bu m0 m1)) p.2 := by
  dsimp only [a1sArm_send]
  refine a1sFrozen_ite_sim S b _ c s' _ (sendAuthQ opk u i bu m0 m1) hroom hInv fun hFrzNone => ?_
  let q : AuthQuery S := sendAuthQ opk u i bu m0 m1
  let xVal : authSendQAtomicTy.denote :=
    (u.val, (sendIdxVal opk i, (bundleV (ℓ := 0) (Pt := Empty) bu, (m0, m1))))
  let xLeg : sendQTy.denote :=
    (u.val, (sendIdxVal opk i, (_root_.SignalPqxdh.LegacyCosted.bundleV bu, (m0, m1))))
  let ρ : Env [authSendQAtomicTy, a1s2ShadowStTy, authQueryAtomicTy] :=
    .cons xVal (.cons s' (.cons ((authCodec S).qenc q) .nil))
  let ρLeg : Env [a1sStTy, authQueryTy] :=
    .cons (projVal a1sStTy s'.1) (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc q) .nil)
  have hMapChk :
      (mapComp tlAuthSigDdh
        (a1sSendCheckC (Δ := [a1sStTy, sendQTy]) S b.q_total
          (.zero : Var [a1sStTy, sendQTy] _) (.succ .zero : Var [a1sStTy, sendQTy] _))).eval
          (.cons s'.1 (.cons xVal .nil)) =
      embedVal (.sum a1sRS .unit) <$>
        (a1sSendCheckC (Δ := [a1sStTy, sendQTy]) S b.q_total
          (.vz : Var [a1sStTy, sendQTy] _) (.vs .vz : Var [a1sStTy, sendQTy] _)).eval
          (.cons (projVal a1sStTy s'.1) (.cons xLeg .nil)) := by
    have hx1 : xVal = embedVal sendQTy xLeg := by
      rcases bu with ⟨_, _, _, _, opkB?, _, _, _⟩
      cases opkB?
      all_goals rfl
    rw [show (Env.cons s'.1 (.cons xVal .nil) : Env [embedTy a1sStTy, embedTy sendQTy]) =
        embedEnv (.cons (projVal a1sStTy s'.1) (.cons xLeg .nil)) by
      conv_lhs => rw [← embedVal_projVal a1sStTy s'.1, hx1]]
    exact mapComp_eval tlAuthSigDdh _ (comp_queries_zero_of_zero (fun _ => rfl) _) _
  obtain ⟨hChkEq, hChkSup⟩ := hSendChk opk c s' u i bu m0 m1 hc hroom hInv hFrzNone
  have hChkAll :
      (liftCs1 (a1sSendCheckLegC S (AuthKindFuels.ofBudget S b)) (.pair (.fst .v1) .v0)).eval ρ =
      embedVal (.sum a1sRS .unit) <$>
        (a1sPreC S b.q_total (Δ := [a1sStTy, authQueryTy])
          (.vz : Var [a1sStTy, authQueryTy] _) (.vs .vz : Var [a1sStTy, authQueryTy] _)).eval
          ρLeg :=
    (hChkEq.trans hMapChk).trans (congrArg (Functor.map _)
      (a1sPreC_eval_send S b.q_total opk (projVal a1sStTy s'.1) u i bu m0 m1).symm)
  let ρInrA : Env (.unit :: embedTy (.sum a1sRS .unit) ::
      [authSendQAtomicTy, a1s2ShadowStTy, authQueryAtomicTy]) :=
    .cons () (.cons (Sum.inr ()) ρ)
  let ρInrL : Env (.unit :: .sum a1sRS .unit :: [a1sStTy, authQueryTy]) :=
    .cons () (.cons (Sum.inr ()) ρLeg)
  let cDel : AComp (.unit :: embedTy (.sum a1sRS .unit) ::
      [authSendQAtomicTy, a1s2ShadowStTy, authQueryAtomicTy]) _ :=
    a1sDelegateCoreArm (AuthKindFuels.ofBudget S b) .v3
      (fgCoreArm_send S (AuthKindFuels.ofBudget S b) opk
        (a1sCaseAPa2AtomicE (.fst .v3)) (a1sSimAtomicE (.fst .v3))
        (a1sSigBAtomicE (.fst .v3)) (.snd .v3) .v2)
  have hDelBoth :
      Prod.map id forgetSig <$> cDel.eval ρInrA =
      embedVal a1sRS <$>
        (a1sDelegate2C S b.q_total (Δ := .unit :: .sum a1sRS .unit :: [a1sStTy, authQueryTy])
          (.vz : Var [a1sStTy, authQueryTy] _) (.vs .vz : Var [a1sStTy, authQueryTy] _)).eval
          ρInrL ∧
      ∀ p ∈ support (cDel.eval ρInrA), SigAuthInv S b (bumpPred (authSimPred S) c q) p.2 := by
    cases opk with
    | true =>
      exact a1sDelegateCoreArm_sim S b hArms.sendOPK .v3 _ _ _ .vz (.vs .vz) c s'
        (u, i, bu, m0, m1) q rfl rfl rfl rfl hc hroom hInv
        (fgCoreArm_send_eval_congr S _ true rfl rfl rfl rfl rfl)
    | false =>
      exact a1sDelegateCoreArm_sim S b hArms.sendNoOPK .v3 _ _ _ .vz (.vs .vz) c s'
        (u, i, bu, m0, m1) q rfl rfl rfl rfl hc hroom hInv
        (fgCoreArm_send_eval_congr S _ false rfl rfl rfl rfl rfl)
  refine ⟨?_, fun p hp => ?_⟩
  · erw [eval_bind_caseSum, eval_bindV_caseSumV]
    rw [hChkAll]
    refine map_bind_eq_of_ptwise _ _ _ _ _ _ fun preLeg => ?_
    cases preLeg with
    | inl _ => rfl
    | inr uUnit =>
      cases uUnit
      exact hDelBoth.1
  · erw [eval_bind_caseSum, mem_support_bind_iff] at hp
    rcases hp with ⟨pre, hPreMem, hp⟩
    cases pre with
    | inl rs =>
      dsimp only [Expr.eval, Expr.v0, Expr.v3, Env.get, ρ] at hp
      rw [support_pure, Set.mem_singleton_iff] at hp
      exact hp ▸ hChkSup rs hPreMem
    | inr uUnit =>
      cases uUnit
      exact hDelBoth.2 p hp

attribute [local irreducible] a1sWrapNonSendArm liftCs1 a1sSendCheckLegC a1sPreC a1sSendCheckC
  fgCoreArm_send fgCoreArm_recv fgCoreArm_roQuery fgCoreArm_roRootQuery in
private theorem a1s2KindHandle_step_of_arms
    (hArms : AllFgArmsSim S b) (hSendChk : SigSendCheckSim S b)
    (c : Fin 4 → ℕ) (s' : a1s2ShadowStTy.denote) (t : AuthQuery S)
    (hc : ∀ j, c j ≤ authSimBounds b j)
    (hroom : ∀ j, authSimPred S j t → c j + 1 ≤ authSimBounds b j)
    (hInv : SigAuthInv S b c s') :
    Prod.map id forgetSig <$>
        (a1s2KindProg S b).handle.eval (.cons s' (.cons ((authCodec S).qenc t) .nil)) =
      (sigOldAtomicProg S b).handle.eval
        (.cons (forgetSig s') (.cons ((authCodec S).qenc t) .nil)) ∧
    ∀ p ∈ support ((a1s2KindProg S b).handle.eval (.cons s' (.cons ((authCodec S).qenc t) .nil))),
      SigAuthInv S b (bumpPred (authSimPred S) c t) p.2 := by
  rw [show (a1s2KindProg S b).handle.eval (.cons s' (.cons ((authCodec S).qenc t) .nil)) = _ from
    dispatchAuthQ_eval_qenc .v1
      (.cons s' (.cons ((authCodec S).qenc t) .nil) : Env [a1s2ShadowStTy, authQueryAtomicTy])
      t rfl _ _ _ _ _ _ _ _ _ _ _ _]
  by_cases hNS : isNonSendAuthQ t = true
  · dsimp only [a1sArm_initPrin, a1sArm_corrupt, a1sArm_genSPK, a1sArm_genOPK, a1sArm_recv,
      a1sArm_roQuery, a1sArm_roRootQuery, a1sArm_revealDh, a1sArm_registerKey]
    exact fgCoreArm_nonSend_dispatch_sim S b
      (fun {_} => a1sCaseAPa2AtomicE (.fst .v1)) (fun {_} => a1sSimAtomicE (.fst .v1))
      (fun {_} => a1sSigBAtomicE (.fst .v1)) (fun {_} => .snd .v1)
      s' t ((a1sCaseAPa2AtomicE (.fst .v0)).eval (.cons s' .nil)) s'.1.1.1.2 s'.1.1.2 s'.2
      (fun _ => liftExpr1_eval_congr _ rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun {_} => a1sWrapNonSendArm (AuthKindFuels.ofBudget S b) .v1) _ _
      (fun m => Prod.map id forgetSig <$> m =
          (sigOldAtomicProg S b).handle.eval
            (.cons (forgetSig s') (.cons ((authCodec S).qenc t) .nil)) ∧
        ∀ p ∈ support m, SigAuthInv S b (bumpPred (authSimPred S) c t) p.2)
      hArms hNS (fun hArm core x xVal hq hCore =>
        a1sWrapNonSendArm_sim S b hArm core c s' x xVal t hq hNS hc hroom hInv
          (hCore.trans (congrFun (congrFun (congrFun (congrFun (congrArg _
            (liftExpr1_eval_congr _ rfl)) _) _) _) _)))
  · dsimp only [dispatchAuthQEval]
    cases t with
    | sendOPK u i bu m0 m1 =>
      exact a1sArm_send_core_sim S b true hArms hSendChk c s' u i bu m0 m1 hc hroom hInv
    | sendNoOPK u i bu m0 m1 =>
      exact a1sArm_send_core_sim S b false hArms hSendChk c s' u i bu m0 m1 hc hroom hInv
    | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _
    | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ | roQuery _ | roRootQuery _ _
    | revealDhSecrets | registerKey _ => exact absurd rfl hNS

private theorem allFgArmsSim : AllFgArmsSim S b where
  initPrin        := fgArmSim_initPrin S b
  corruptIK       := fgArmSim_corruptIK S b
  genSPK          := fgArmSim_genSPK S b
  genOPK          := fgArmSim_genOPK S b
  sendOPK         := fgArmSim_sendOPK S b
  sendNoOPK       := fgArmSim_sendNoOPK S b
  recvOPK         := fgArmSim_recvOPK S b
  recvNoOPK       := fgArmSim_recvNoOPK S b
  roQuery         := fgArmSim_roQuery S b
  roRootQuery     := fgArmSim_roRootQuery S b
  revealDhSecrets := fgArmSim_revealDhSecrets S b
  registerKey     := fgArmSim_registerKey S b

end SetupBudgetHelpers

/-- Forgetful simulation between `a1g2KindProg` and `gdhOldAtomicProg`. -/
theorem a1g2KindProg_forgetSim (S : Setup) (b : QueryBudget)
    (uv : (Ty.prod (PB 32) (PB 32)).denote) :
    ForgetSim (a1g2KindProg S b) (gdhOldAtomicProg S b) forgetGdh
      (authSimPred S) (authSimBounds b) uv (GdhAuthInv S b) where
  hInit   := a1g2KindProg_init_sim S b uv
  hHandle := a1g2KindHandle_step_of_arms S b (allFgArmsSim S b)
  hFinish := a1g2KindProg_finish_sim S b

/-- Forgetful simulation between `a1s2KindProg` and `sigOldAtomicProg`. -/
theorem a1s2KindProg_forgetSim (S : Setup) (b : QueryBudget)
    (pk : (PB 32).denote) :
    ForgetSim (a1s2KindProg S b) (sigOldAtomicProg S b) forgetSig
      (authSimPred S) (authSimBounds b) pk (SigAuthInv S b) where
  hInit   := a1s2KindProg_init_sim S b pk
  hHandle := a1s2KindHandle_step_of_arms S b (allFgArmsSim S b) (sigSendCheckK_sim S b)
  hFinish := a1s2KindProg_finish_sim S b

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSimA
