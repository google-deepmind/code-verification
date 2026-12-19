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
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSimMisc
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSimRecv
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSimRo
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSimRoRoot
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSimSend
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableSpec
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhEvalEq

/-!
# Forgetful Step Simulation for One-Key `Auth` Gap-DH and EUF-CMA Reductions

Assembles the per-arm `FgArmSim` contracts into handler step simulations for `a1g2KindProg` and
`a1s2KindProg`, yielding `a1g2KindProg_forgetSim` and `a1s2KindProg_forgetSim`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSimA

open OracleSpec OracleComp
open _root_.ReductionDsl
  (Ty Var Expr Comp Env Iface CostedReduction pqAtomicSig pqAtomicOps PB bundleV)
open _root_.Computational.Proofs.ReductionDsl.StepSim (ForgetSim bumpPred)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift
  (embedTy embedVal embedEnv projVal embedVal_projVal projVal_embedVal
   liftRen exprRename exprRename_eval compRename compRename_eval
   mapExpr mapExpr_eval mapComp mapComp_eval comp_queries_zero_of_zero
   tlAuthSigDdh liftAuthHandle liftAuthHandle_eval liftAuth1Stage authQenc_eq)
open _root_.SignalPqxdh
  (Setup QueryBudget AuthQuery PreKeyBundleInput PreKeyMsg Bytes)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqGapDhIface pqSigAndDdhIface)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface authCodec preKeyMsgV)
open _root_.SignalPqxdh.Security.ReductionDsl (authStateTy authQueryTy authRespTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs
  (Ext v letV bindV caseSumV
   eCaseSum eCaseOpt eFind natEq isSomeE stPrin peCorrupted aNone
   sendQTy recvQTy fgSimTy a1gParams2Ty a1g2StTy a1sStTy a1sRS
   fsBase pa2Role
   fgSend2C fgRecvB a1gPre2C fgStep2C a1gStep2C a1g2HandleDsl
   a1sG a1sTp a1sTpk a1sFg a1sMk a1sCaseAPa2
   a1sSendCheckC a1sPreC a1sDelegate2C a1sStep2C a1sHandle2Dsl
   fgAuth1KeyGapDhProg sigAuth1KeyDslProg)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs
  (aop avlTy avlRootE avlShapeE avlKvE orBoolE
   avlSearchB192C avlSearchPair32C avlInsertAtPathC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableSpec
  (avlInsertAtPathC_eval_congr)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
  (AuthKindFuels authSendQAtomicTy authRecvQAtomicTy authRespAtomicTy authQueryAtomicTy
   aNoneAtomicE aDrKeyAtomicE aRootKdfAtomicE wk1 wk2 liftExpr1 liftExpr2 dispatchAuthQ)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase
  (authSimPred authSimBounds AuthBaseAtomOnlineBounded dispatchAuthQEval dispatchAuthQ_eval_qenc)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK
  (fgAuthShadowAuxTy a1g2ShadowStTy a1s2ShadowStTy fgCoreOutTy
   auxFgSessE auxFgCtrE auxFgRoAvlE auxFgRootSessE auxFgRootCtrE auxFgRootRoAvlE auxRawAvlE fgAuxMkE
   auxSessSliceE auxPutSessSliceE
   wk0 liftCs0 liftCs1 liftGdh0 liftGdh1 a1sSendCheckLegC
   simPrependLogE simPrependRawAndLogE simPrependFgAndLogE simPrependRootE
   a1gHaltGuard2E
   fgCoreArm_roQuery fgCoreArm_roRootQuery fgCoreArm_initPrin fgCoreArm_corrupt
   fgCoreArm_genSPK fgCoreArm_genOPK fgCoreArm_send fgCoreArm_recv
   fgCoreArm_revealDh fgCoreArm_registerKey
   a1gWrapCoreArm a1gArm_initPrin a1gArm_corrupt a1gArm_genSPK a1gArm_genOPK
   a1gArm_send a1gArm_recv a1gArm_roQuery a1gArm_roRootQuery a1gArm_revealDh a1gArm_registerKey
   a1sIsFrozenE a1sCaseAPa2AtomicE a1sSimAtomicE a1sSigBAtomicE a1sPutSimSigBE
   a1sDelegateCoreArm a1sWrapNonSendArm
   a1sArm_initPrin a1sArm_corrupt a1sArm_genSPK a1sArm_genOPK a1sArm_send a1sArm_recv
   a1sArm_roQuery a1sArm_roRootQuery a1sArm_revealDh a1sArm_registerKey
   a1g2KindHandle a1s2KindHandle a1g2KindProg a1s2KindProg)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSimBase
  (forgetGdh forgetSig gdhOldAtomicProg sigOldAtomicProg
   legacyCoreArmComp FgSimShadowInv GdhAuthInv SigAuthInv
   AuthSigDdhSpec legacyCoreArmEval
   armEval_initPrin armEval_corruptIK armEval_genSPK armEval_genOPK
   armEval_sendOPK armEval_sendNoOPK armEval_recvOPK armEval_recvNoOPK
   armEval_roQuery armEval_roRootQuery armEval_revealDhSecrets armEval_registerKey
   FgArmSim AllFgArmsSim SigSendCheckSim)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSimMisc
  (a1g2KindProg_init_sim a1s2KindProg_init_sim a1g2KindProg_finish_sim a1s2KindProg_finish_sim
   fgArmSim_initPrin fgArmSim_corruptIK fgArmSim_genSPK fgArmSim_genOPK
   fgArmSim_revealDhSecrets fgArmSim_registerKey)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSimRecv
  (fgArmSim_recvOPK fgArmSim_recvNoOPK)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSimRo
  (fgArmSim_roQuery)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSimRoRoot
  (fgArmSim_roRootQuery)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSimSend
  (sigSendCheckK_sim fgArmSim_sendOPK fgArmSim_sendNoOPK)

private theorem liftExpr1_eval {a b : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqxdhOps [a] b) (argE : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) :
    (liftExpr1 e argE).eval ρ =
      embedVal b (e.eval (.cons (projVal a (argE.eval ρ)) .nil)) := by
  simp only [liftExpr1, Expr.eval]
  rw [exprRename_eval (mapExpr e) wk1 (.cons (argE.eval ρ) .nil) (.cons (argE.eval ρ) ρ)
    (fun v => by cases v with | zero => rfl | succ w => cases w)]
  have hx : argE.eval ρ = embedVal a (projVal a (argE.eval ρ)) :=
    (embedVal_projVal a (argE.eval ρ)).symm
  conv_lhs => rw [hx]
  exact mapExpr_eval e (.cons (projVal a (argE.eval ρ)) .nil)

private theorem liftExpr2_eval {a b c : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqxdhOps [a, b] c)
    (arg0 : Expr pqAtomicOps Γ (embedTy a))
    (arg1 : Expr pqAtomicOps Γ (embedTy b)) (ρ : Env Γ) :
    (liftExpr2 e arg0 arg1).eval ρ =
      embedVal c (e.eval (.cons (projVal a (arg0.eval ρ))
        (.cons (projVal b (arg1.eval ρ)) .nil))) := by
  simp only [liftExpr2, Expr.eval]
  have harg0 : (exprRename Var.succ arg0).eval (.cons (arg1.eval ρ) ρ) = arg0.eval ρ :=
    exprRename_eval arg0 Var.succ ρ (.cons (arg1.eval ρ) ρ) (fun _ => rfl)
  rw [harg0]
  rw [exprRename_eval (mapExpr e) wk2 (.cons (arg0.eval ρ) (.cons (arg1.eval ρ) .nil))
    (.cons (arg0.eval ρ) (.cons (arg1.eval ρ) ρ))
    (fun v => by
      cases v with
      | zero => rfl
      | succ w => cases w with | zero => rfl | succ u => cases u)]
  have hx0 : arg0.eval ρ = embedVal a (projVal a (arg0.eval ρ)) :=
    (embedVal_projVal a (arg0.eval ρ)).symm
  have hx1 : arg1.eval ρ = embedVal b (projVal b (arg1.eval ρ)) :=
    (embedVal_projVal b (arg1.eval ρ)).symm
  conv_lhs => rw [hx0, hx1]
  exact mapExpr_eval e (.cons (projVal a (arg0.eval ρ)) (.cons (projVal b (arg1.eval ρ)) .nil))

private abbrev legHaltGuardE (K : ℕ) : Expr pqxdhOps [a1gParams2Ty, fgSimTy] .bool :=
  eCaseSum (pa2Role (v (.vz : Var [a1gParams2Ty, fgSimTy] a1gParams2Ty)))
    (fun uT =>
      eCaseOpt
        (eFind K (stPrin (fsBase (v (.vs .vz : Var [a1gParams2Ty, fgSimTy] fgSimTy))))
          fun e => natEq (.fst (v e)) (v uT))
        (.litBool false) fun e => peCorrupted (.snd (v e)))
    (fun _ => .litBool false)

private theorem a1gHaltGuard2E_eval_eq (S : Setup) (b : QueryBudget)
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
  have hid : (embedVal .bool : Bool → Bool) = id := rfl
  rw [hid, id]
  have hBaseVal : _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase.AuthBaseValOnlineBounded
      (c 0) (projVal authStateTy (simE.eval ρ).1) := by
    rw [← AuthBaseAtomOnlineBounded.iff_embedVal, embedVal_projVal]
    exact hInv.base_online
  have hPrinLen := hBaseVal.principals_le
  have hOnLe := hInv.counter_inv.on_le
  have hKon : c 0 ≤ (AuthKindFuels.ofBudget S b).K_on := by
    dsimp only [AuthKindFuels.ofBudget]; omega
  have hQt : c 0 ≤ b.q_total := by omega
  have hProj1 : (projVal fgSimTy (simE.eval ρ)).1 = projVal authStateTy (simE.eval ρ).1 := rfl
  have hTake1 : List.take (AuthKindFuels.ofBudget S b).K_on (projVal authStateTy (simE.eval ρ).1).2.2.1 =
      (projVal authStateTy (simE.eval ρ).1).2.2.1 :=
    List.take_of_length_le (hPrinLen.trans hKon)
  have hTake2 : List.take b.q_total (projVal authStateTy (simE.eval ρ).1).2.2.1 =
      (projVal authStateTy (simE.eval ρ).1).2.2.1 :=
    List.take_of_length_le (hPrinLen.trans hQt)
  simp only [eCaseSum, eCaseOpt, eFind, Expr.findBounded, pa2Role, stPrin, fsBase,
    natEq, peCorrupted, v, Var.vz, Var.vs, Ext.wk, Expr.eval, Env.get, hProj1, hTake1, hTake2]

private theorem compRename_liftGdhComp {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqGapDhIface Γ t) :
    ∀ {Δ : List (Ty pqSig)} (ξ : ∀ {a}, Var Γ a → Var Δ a),
      compRename ξ (liftGdhComp c) = liftGdhComp (compRename ξ c) := by
  induction c <;> intro Δ ξ <;> simp only [liftGdhComp, compRename, *]
  · rfl
  · rename_i g _
    rcases g with _ | ⟨⟩ <;> rfl

private def gdhGuardRen {Δ : List (Ty pqSig)} {a : Ty pqSig}
    (x : Var [a1gParams2Ty, fgSimTy] a) :
    Var (.nat :: fgSimTy :: a1gParams2Ty :: Δ) a :=
  match x with
  | .zero => .succ (.succ .zero)
  | .succ x => match x with
    | .zero => .succ .zero

private theorem legHaltGuardE_ren (K : ℕ) {Δ : List (Ty pqSig)} :
    exprRename (gdhGuardRen (Δ := Δ)) (legHaltGuardE K) =
    (eCaseSum (pa2Role (v (.zero : Var (a1gParams2Ty :: Δ) _)))
      (fun uT =>
        eCaseOpt
          (eFind K (stPrin (fsBase (v (.zero : Var (fgSimTy :: a1gParams2Ty :: Δ) _))))
            fun e => natEq (.fst (v e)) (v uT))
          (.litBool false) fun e => peCorrupted (.snd (v e)))
      (fun _ => .litBool false) :
        Expr pqxdhOps (.nat :: fgSimTy :: a1gParams2Ty :: Δ) .bool) := rfl

private def gdhStepRen {Γq Δ : List (Ty pqSig)} [hq : Ext Γq Δ] (q : Var Γq authQueryTy)
    {a : Ty pqSig} (x : Var [a1gParams2Ty, fgSimTy, .nat, authQueryTy] a) :
    Var (.nat :: fgSimTy :: a1gParams2Ty :: Δ) a :=
  match x with
  | .zero => .succ (.succ .zero)
  | .succ x => match x with
    | .zero => .succ .zero
    | .succ x => match x with
      | .zero => .zero
      | .succ x => match x with
        | .zero => .succ (.succ (.succ (hq.wk q)))

private theorem liftRen_zero {Δ₁ Δ₂ : List (Ty pqSig)} {b : Ty pqSig}
    (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t) :
    liftRen (u := b) ξ .zero = .zero := rfl

private theorem liftRen_succ {Δ₁ Δ₂ : List (Ty pqSig)} {a b : Ty pqSig}
    (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t) (x : Var Δ₁ a) :
    liftRen (u := b) ξ (.succ x) = .succ (ξ x) := rfl

private theorem ext_step_wk {Γ Δ : List (Ty pqSig)} {a b : Ty pqSig} [h : Ext Γ Δ] (x : Var Γ a) :
    (@Ext.step Γ Δ b h).wk x = .succ (h.wk x) := rfl

private theorem ext_refl_wk {Γ : List (Ty pqSig)} {a : Ty pqSig} (x : Var Γ a) :
    (@Ext.refl Γ).wk x = x := rfl

private theorem compRename_ret {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {a : Ty pqSig} {Δ₁ Δ₂ : List (Ty pqSig)} (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    {e₁ : Expr pqxdhOps Δ₁ a} {e₂ : Expr pqxdhOps Δ₂ a} (he : exprRename ξ e₁ = e₂) :
    compRename (I := I) ξ (.ret e₁) = .ret e₂ :=
  congrArg Comp.ret he

private theorem compRename_letV {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {a b : Ty pqSig} {Δ₁ Δ₂ : List (Ty pqSig)} (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    {e₁ : Expr pqxdhOps Δ₁ a} {e₂ : Expr pqxdhOps Δ₂ a}
    {k₁ : Var (a :: Δ₁) a → Comp pqxdhOps I (a :: Δ₁) b}
    {k₂ : Var (a :: Δ₂) a → Comp pqxdhOps I (a :: Δ₂) b}
    (he : exprRename ξ e₁ = e₂)
    (hk : compRename (liftRen ξ) (k₁ .zero) = k₂ .zero) :
    compRename ξ (letV e₁ k₁) = letV e₂ k₂ := by
  simp only [letV, Comp.letC, compRename, he, hk]

private theorem compRename_bindV {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {a b : Ty pqSig} {Δ₁ Δ₂ : List (Ty pqSig)} (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    {c₁ : Comp pqxdhOps I Δ₁ a} {c₂ : Comp pqxdhOps I Δ₂ a}
    {k₁ : Var (a :: Δ₁) a → Comp pqxdhOps I (a :: Δ₁) b}
    {k₂ : Var (a :: Δ₂) a → Comp pqxdhOps I (a :: Δ₂) b}
    (hc : compRename ξ c₁ = c₂)
    (hk : compRename (liftRen ξ) (k₁ .zero) = k₂ .zero) :
    compRename ξ (bindV c₁ k₁) = bindV c₂ k₂ := by
  simp only [bindV, compRename, hc, hk]

private theorem compRename_iteC {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {b : Ty pqSig} {Δ₁ Δ₂ : List (Ty pqSig)} (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    {c₁ : Expr pqxdhOps Δ₁ .bool} {c₂ : Expr pqxdhOps Δ₂ .bool}
    {t₁ e₁ : Comp pqxdhOps I Δ₁ b} {t₂ e₂ : Comp pqxdhOps I Δ₂ b}
    (hc : exprRename ξ c₁ = c₂)
    (ht : compRename ξ t₁ = t₂) (he : compRename ξ e₁ = e₂) :
    compRename ξ (Comp.iteC c₁ t₁ e₁) = Comp.iteC c₂ t₂ e₂ := by
  simp only [Comp.iteC, compRename, hc, ht, he]

private theorem compRename_caseOptV {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {a b : Ty pqSig} {Δ₁ Δ₂ : List (Ty pqSig)} (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    {e₁ : Expr pqxdhOps Δ₁ (.opt a)} {e₂ : Expr pqxdhOps Δ₂ (.opt a)}
    {n₁ : Comp pqxdhOps I Δ₁ b} {n₂ : Comp pqxdhOps I Δ₂ b}
    {s₁ : Var (a :: Δ₁) a → Comp pqxdhOps I (a :: Δ₁) b}
    {s₂ : Var (a :: Δ₂) a → Comp pqxdhOps I (a :: Δ₂) b}
    (he : exprRename ξ e₁ = e₂) (hn : compRename ξ n₁ = n₂)
    (hs : compRename (liftRen ξ) (s₁ .zero) = s₂ .zero) :
    compRename ξ (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseOptV e₁ n₁ s₁) =
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseOptV e₂ n₂ s₂ := by
  simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseOptV, Comp.caseOptC, compRename,
    he, hn, hs]

private theorem compRename_caseSumV {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {a b c : Ty pqSig} {Δ₁ Δ₂ : List (Ty pqSig)} (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    {e₁ : Expr pqxdhOps Δ₁ (.sum a b)} {e₂ : Expr pqxdhOps Δ₂ (.sum a b)}
    {l₁ : Var (a :: Δ₁) a → Comp pqxdhOps I (a :: Δ₁) c}
    {l₂ : Var (a :: Δ₂) a → Comp pqxdhOps I (a :: Δ₂) c}
    {r₁ : Var (b :: Δ₁) b → Comp pqxdhOps I (b :: Δ₁) c}
    {r₂ : Var (b :: Δ₂) b → Comp pqxdhOps I (b :: Δ₂) c}
    (he : exprRename ξ e₁ = e₂)
    (hl : compRename (liftRen ξ) (l₁ .zero) = l₂ .zero)
    (hr : compRename (liftRen ξ) (r₁ .zero) = r₂ .zero) :
    compRename ξ (caseSumV e₁ l₁ r₁) = caseSumV e₂ l₂ r₂ := by
  simp only [caseSumV, Comp.caseSumC, compRename, he, hl, hr]

private theorem compRename_findMV {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {a : Ty pqSig} {Δ₁ Δ₂ : List (Ty pqSig)} {K : ℕ} (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    {l₁ : Expr pqxdhOps Δ₁ (.list a)} {l₂ : Expr pqxdhOps Δ₂ (.list a)}
    {p₁ : Var (a :: Δ₁) a → Comp pqxdhOps I (a :: Δ₁) .bool}
    {p₂ : Var (a :: Δ₂) a → Comp pqxdhOps I (a :: Δ₂) .bool}
    (hl : exprRename ξ l₁ = l₂)
    (hp : compRename (liftRen ξ) (p₁ .zero) = p₂ .zero) :
    compRename ξ (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.findMV K l₁ p₁) =
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.findMV K l₂ p₂ := by
  simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.findMV, Comp.findBoundedM, compRename,
    hl, hp]

private theorem compRename_anyMV {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {a : Ty pqSig} {Δ₁ Δ₂ : List (Ty pqSig)} {K : ℕ} (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    {l₁ : Expr pqxdhOps Δ₁ (.list a)} {l₂ : Expr pqxdhOps Δ₂ (.list a)}
    {p₁ : Var (a :: Δ₁) a → Comp pqxdhOps I (a :: Δ₁) .bool}
    {p₂ : Var (a :: Δ₂) a → Comp pqxdhOps I (a :: Δ₂) .bool}
    (hl : exprRename ξ l₁ = l₂)
    (hp : compRename (liftRen ξ) (p₁ .zero) = p₂ .zero) :
    compRename ξ (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.anyMV K l₁ p₁) =
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.anyMV K l₂ p₂ := by
  simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.anyMV, Comp.anyBoundedM, compRename,
    hl, hp]

private theorem compRename_queryPrimC {C : _root_.SignalPqxdh.LegacyCosted.ChallengerOracle}
    {Δ₁ Δ₂ : List (Ty pqSig)} (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    {op : _root_.SignalPqxdh.LegacyCosted.PTag}
    {e₁ : Expr pqxdhOps Δ₁ op.dom} {e₂ : Expr pqxdhOps Δ₂ op.dom} (he : exprRename ξ e₁ = e₂) :
    compRename ξ (Comp.queryPrimC (C := C) op e₁) = Comp.queryPrimC (C := C) op e₂ := by
  subst he; rfl

private theorem compRename_queryPrim
    {Δ₁ Δ₂ : List (Ty pqSig)} (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    {op : _root_.SignalPqxdh.LegacyCosted.PTag}
    {e₁ : Expr pqxdhOps Δ₁ op.dom} {e₂ : Expr pqxdhOps Δ₂ op.dom} (he : exprRename ξ e₁ = e₂) :
    compRename ξ (Comp.queryPrim op e₁) = Comp.queryPrim op e₂ := by
  subst he; rfl

private theorem compRename_queryDdh
    {Δ₁ Δ₂ : List (Ty pqSig)} (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    {e₁ : Expr pqxdhOps Δ₁ _} {e₂ : Expr pqxdhOps Δ₂ _} (he : exprRename ξ e₁ = e₂) :
    compRename ξ (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Comp.queryDdh e₁) =
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Comp.queryDdh e₂ := by
  subst he; rfl

private theorem compRename_liftChal {C : _root_.SignalPqxdh.LegacyCosted.ChallengerOracle}
    {Δ₁ Δ₂ : List (Ty pqSig)} (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    {t : Ty pqSig} (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Δ₁ t) :
    compRename ξ (Comp.liftChal (C := C) c) = Comp.liftChal (C := C) (compRename ξ c) := by
  induction c generalizing Δ₂ with
  | ret e => rfl
  | bind c k ihc ihk => simp only [Comp.liftChal, compRename, ihc, ihk]
  | ite b c d ihc ihd => simp only [Comp.liftChal, compRename, ihc, ihd]
  | caseOpt e n s ihn ihs => simp only [Comp.liftChal, compRename, ihn, ihs]
  | caseSum e l r ihl ihr => simp only [Comp.liftChal, compRename, ihl, ihr]
  | sample s e => rfl
  | query g e => rfl
  | iter n e b ihb => simp only [Comp.liftChal, compRename, ihb]
  | findM K l p ihp => simp only [Comp.liftChal, compRename, ihp]
  | anyM K l p ihp => simp only [Comp.liftChal, compRename, ihp]
  | mapM K l f ihf => simp only [Comp.liftChal, compRename, ihf]
  | consumeFirstM K l p mk ihp => simp only [Comp.liftChal, compRename, ihp]
  | foldM K l z f ihf => simp only [Comp.liftChal, compRename, ihf]

local macro "ren_expr" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  try dsimp only [
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.pkP1,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.pkP2,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.pkP3,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.pkP4,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.pkSs,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.feSs,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.feP1,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.feP2,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.feP3,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.feP4,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.feDk,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.reRk,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.rePos,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.reRk1,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.reCk,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fsBase,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fsPows,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fsL,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fsRootL,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fsRaw,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fsLog,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fsResp,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fsUpd,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fsMk,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.pa2Role,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.pa2U,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.pa2V,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.pa2TS,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sendGuardE,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.buIkB,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.buSpkB,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.buOpkB,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.stPrin,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.stSpks,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.stOpks,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.stAdv,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.stUsedS,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.stUsedO,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.stUsedN,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.stKyb,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.stSess,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.stSecb,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.stHasWon,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.stSOE,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.stSNE,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.stROE,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.stRNE,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.stRo,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.stRoot,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.stUpd,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.stMk,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.buSpkId,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.buSpkSig,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.buPqspkId,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.buPqspkB,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.buPqspkSig,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.kyberCheckE,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.kyberEq,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.hdIkAPk,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.hdEkAPk,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.hdSpkId,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.hdPqspkId,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.hdOpkId,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.hdKemCt,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.hdMk,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.pmHdr,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.pmEphAPk,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.pmPqMsg,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.pmAeadCt,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.pmMk,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.seMk,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.eFind,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.eAny,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.eMap,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.eLet,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.eLet2,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.peMk,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.peIkAPk,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.peSecIKA0,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.peSecIKAsign,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sbMk,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sbSpkSk,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sbSpkPk,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sbPqspkSk,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sbPqspkPk,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.oeUpd,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.oeMk,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.aInitPrin,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.aBundle,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.aPk,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.aSendFresh,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.aSendUnfresh,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.aRecvHonest,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.aRecvUnfresh,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.aDrKey,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.aRootKdf,
    eCaseOpt, eCaseSum, natEq, isSomeE,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.nat2Eq,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.nat3Eq,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sidEq,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.optU32Eq,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.optFst,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.optSnd,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.encEC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.encKEM,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.zero32,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bytesEmpty,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.aNone,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.slice32,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.firstMsgADE,
    Expr.bytesBeq, Expr.bytesLen, Expr.bytesTakeK, Expr.bytesDrop,
    Expr.bytesAppend, Expr.bytesCons, Expr.bytesWiden, Expr.bytesVarint,
    Expr.boolAnd, Expr.boolOr, Expr.boolNot,
    Expr.litUnit, Expr.litBool, Expr.litNat, Expr.litBytes, Expr.u32OfNat, Expr.u32Beq,
    Expr.noneE, Expr.someE, Expr.listNil,
    Expr.listCons, Expr.findBounded, Expr.anyBounded, Expr.mapBounded, v, Var.vz, Var.vs]
  try simp only [exprRename, ext_step_wk, ext_refl_wk, Bool.false_eq_true, ↓reduceIte]
  repeat first | rw [liftRen_zero] | rw [liftRen_succ]
  try simp only [$hs,*]))

section
set_option linter.unusedSimpArgs false

private theorem mkSecretPosC_ren {Δ₁ Δ₂ : List (Ty pqSig)} (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    {e₁ : Expr pqxdhOps Δ₁ _} {e₂ : Expr pqxdhOps Δ₂ _} (he : exprRename ξ e₁ = e₂) :
    compRename ξ (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.mkSecretPosC e₁) =
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.mkSecretPosC e₂ := by
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.mkSecretPosC]
  exact compRename_letV ξ he (compRename_bindV _ (compRename_queryPrimC _ rfl) rfl)

private theorem mkPairPosC_ren {Δ₁ Δ₂ : List (Ty pqSig)} (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    {a₁ : Expr pqxdhOps Δ₁ _} {a₂ : Expr pqxdhOps Δ₂ _}
    {b₁ : Expr pqxdhOps Δ₁ _} {b₂ : Expr pqxdhOps Δ₂ _}
    (ha : exprRename ξ a₁ = a₂) (hb : exprRename ξ b₁ = b₂) :
    compRename ξ (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.mkPairPosC a₁ b₁) =
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.mkPairPosC a₂ b₂ := by
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.mkPairPosC]
  exact compRename_letV ξ (by simp only [exprRename, ha, hb])
    (compRename_bindV _ (compRename_queryPrimC _ rfl)
      (compRename_bindV _ (compRename_queryPrimC _ rfl) rfl))

private theorem twoSideC_ren {Δ₁ Δ₂ : List (Ty pqSig)} (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    {e₁ : Expr pqxdhOps Δ₁ _} {e₂ : Expr pqxdhOps Δ₂ _} (he : exprRename ξ e₁ = e₂) :
    compRename ξ (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.twoSideC e₁) =
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.twoSideC e₂ := by
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.twoSideC]
  exact compRename_letV ξ he (compRename_iteC _ rfl
    (compRename_bindV _ (compRename_queryPrimC _ rfl) (mkSecretPosC_ren _ rfl))
    (compRename_iteC _ rfl
      (compRename_bindV _ (compRename_queryPrimC _ rfl) (mkSecretPosC_ren _ rfl))
      (mkPairPosC_ren _ rfl rfl)))

private theorem twoSideOptC_ren {Δ₁ Δ₂ : List (Ty pqSig)} (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    {e₁ : Expr pqxdhOps Δ₁ _} {e₂ : Expr pqxdhOps Δ₂ _} (he : exprRename ξ e₁ = e₂) :
    compRename ξ (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.twoSideOptC e₁) =
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.twoSideOptC e₂ := by
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.twoSideOptC]
  exact compRename_caseOptV ξ he rfl (compRename_bindV _ (twoSideC_ren _ rfl) rfl)

private theorem ddhEqC_ren {Δ₁ Δ₂ : List (Ty pqSig)} (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    {a₁ : Expr pqxdhOps Δ₁ _} {a₂ : Expr pqxdhOps Δ₂ _}
    {b₁ : Expr pqxdhOps Δ₁ _} {b₂ : Expr pqxdhOps Δ₂ _}
    (ha : exprRename ξ a₁ = a₂) (hb : exprRename ξ b₁ = b₂) :
    compRename ξ (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.ddhEqC a₁ b₁) =
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.ddhEqC a₂ b₂ := by
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.ddhEqC]
  exact compRename_letV ξ (by simp only [exprRename, ha, hb])
    (compRename_caseSumV _ rfl
      (compRename_caseSumV _ rfl rfl (compRename_iteC _ rfl (compRename_queryDdh _ rfl) rfl))
      (compRename_caseSumV _ rfl (compRename_iteC _ rfl (compRename_queryDdh _ rfl) rfl) rfl))

private theorem ddhEqOptC_ren {Δ₁ Δ₂ : List (Ty pqSig)} (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    {a₁ : Expr pqxdhOps Δ₁ _} {a₂ : Expr pqxdhOps Δ₂ _}
    {b₁ : Expr pqxdhOps Δ₁ _} {b₂ : Expr pqxdhOps Δ₂ _}
    (ha : exprRename ξ a₁ = a₂) (hb : exprRename ξ b₁ = b₂) :
    compRename ξ (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.ddhEqOptC a₁ b₁) =
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.ddhEqOptC a₂ b₂ := by
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.ddhEqOptC]
  exact compRename_letV ξ (by simp only [exprRename, ha, hb])
    (compRename_caseOptV _ rfl rfl
      (compRename_caseOptV _ rfl rfl (ddhEqC_ren _ rfl rfl)))

private theorem patchC_ren (K : ℕ) {Γ₁ Γ₂ Δ₁ Δ₂ : List (Ty pqSig)}
    (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    {pk₁ : Var Γ₁ _} {pk₂ : Var Γ₂ _} [h₁ : Ext Γ₁ Δ₁] [h₂ : Ext Γ₂ Δ₂]
    {l₁ : Expr pqxdhOps Δ₁ _} {l₂ : Expr pqxdhOps Δ₂ _}
    (hpk : ξ (h₁.wk pk₁) = h₂.wk pk₂) (hl : exprRename ξ l₁ = l₂) :
    compRename ξ (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.patchC K pk₁ l₁) =
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.patchC K pk₂ l₂ := by
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.patchC]
  refine compRename_letV ξ hl
    (compRename_bindV _ (compRename_findMV _ rfl ?_)
      (compRename_caseOptV _ rfl
        (compRename_bindV _ rfl (compRename_ret _ (by ren_expr [hpk]))) rfl))
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.entryMatchesC]
  exact compRename_iteC _ (by ren_expr [hpk]) rfl
    (compRename_bindV _ (ddhEqC_ren _ (by ren_expr [hpk]) rfl)
      (compRename_bindV _ (ddhEqC_ren _ (by ren_expr [hpk]) rfl)
        (compRename_bindV _ (ddhEqC_ren _ (by ren_expr [hpk]) rfl)
          (compRename_bindV _ (ddhEqOptC_ren _ (by ren_expr [hpk]) rfl) rfl))))

private theorem rootPatchC_ren (K : ℕ) {Δ₁ Δ₂ : List (Ty pqSig)}
    (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    {rk₁ : Expr pqxdhOps Δ₁ _} {rk₂ : Expr pqxdhOps Δ₂ _}
    {pos₁ : Expr pqxdhOps Δ₁ _} {pos₂ : Expr pqxdhOps Δ₂ _}
    {l₁ : Expr pqxdhOps Δ₁ _} {l₂ : Expr pqxdhOps Δ₂ _}
    (hrk : exprRename ξ rk₁ = rk₂)
    (hpos : exprRename ξ pos₁ = pos₂) (hl : exprRename ξ l₁ = l₂) :
    compRename ξ (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.rootPatchC K rk₁ pos₁ l₁) =
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.rootPatchC K rk₂ pos₂ l₂ := by
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.rootPatchC]
  exact compRename_letV ξ (by simp only [exprRename, hrk, hpos, hl])
    (compRename_bindV _ (compRename_findMV _ rfl
        (compRename_iteC _ rfl rfl (ddhEqC_ren _ rfl rfl)))
      (compRename_caseOptV _ rfl
        (compRename_bindV _ rfl (compRename_bindV _ rfl rfl)) rfl))

private theorem findHonestC_ren (S : Setup) (K : ℕ)
    {Γ₁ Γ₁' Δ₁ Δ₂ : List (Ty pqSig)} (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    {st₁ : Var Γ₁ authStateTy} [h₁ : Ext Γ₁ Δ₁]
    {st₂ : Var Γ₁' authStateTy} [h₁' : Ext Γ₁' Δ₂]
    {pk₁ : Expr pqxdhOps Δ₁ _} {pk₂ : Expr pqxdhOps Δ₂ _}
    (hst : ξ (h₁.wk st₁) = h₁'.wk st₂) (hpk : exprRename ξ pk₁ = pk₂) :
    compRename ξ (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.findHonestC S K st₁ pk₁) =
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.findHonestC S K st₂ pk₂ := by
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.findHonestC]
  exact compRename_letV ξ hpk
    (compRename_findMV _ (by ren_expr [hst])
      (compRename_bindV _ (compRename_queryPrim _ rfl)
        (compRename_bindV _ (compRename_queryPrim _ rfl) rfl)))

private theorem isAdvPowsC_ren (K : ℕ)
    {Γ₂ Γ₂' Δ₁ Δ₂ : List (Ty pqSig)} (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    {pows₁ : Var Γ₂ _} [h₂ : Ext Γ₂ Δ₁]
    {pows₂ : Var Γ₂' _} [h₂' : Ext Γ₂' Δ₂]
    {pk₁ : Expr pqxdhOps Δ₁ _} {pk₂ : Expr pqxdhOps Δ₂ _}
    (hpows : ξ (h₂.wk pows₁) = h₂'.wk pows₂) (hpk : exprRename ξ pk₁ = pk₂) :
    compRename ξ (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.isAdvPowsC K pows₁ pk₁) =
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.isAdvPowsC K pows₂ pk₂ := by
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.isAdvPowsC]
  exact compRename_bindV ξ (compRename_queryPrim ξ hpk) (compRename_ret _ (by ren_expr [hpows]))

private theorem isGameSpkC_ren (S : Setup) (K : ℕ)
    {Γ₁ Γ₁' Δ₁ Δ₂ : List (Ty pqSig)} (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    {st₁ : Var Γ₁ authStateTy} [h₁ : Ext Γ₁ Δ₁]
    {st₂ : Var Γ₁' authStateTy} [h₁' : Ext Γ₁' Δ₂]
    {pk₁ : Expr pqxdhOps Δ₁ _} {pk₂ : Expr pqxdhOps Δ₂ _}
    (hst : ξ (h₁.wk st₁) = h₁'.wk st₂) (hpk : exprRename ξ pk₁ = pk₂) :
    compRename ξ (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.isGameSpkC S K st₁ pk₁) =
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.isGameSpkC S K st₂ pk₂ := by
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.isGameSpkC]
  exact compRename_letV ξ hpk
    (compRename_anyMV _ (by ren_expr [hst])
      (compRename_bindV _ (compRename_queryPrim _ rfl)
        (compRename_bindV _ (compRename_queryPrim _ rfl) rfl)))

private theorem isGameOpkC_ren (S : Setup) (K : ℕ)
    {Γ₁ Γ₁' Δ₁ Δ₂ : List (Ty pqSig)} (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    {st₁ : Var Γ₁ authStateTy} [h₁ : Ext Γ₁ Δ₁]
    {st₂ : Var Γ₁' authStateTy} [h₁' : Ext Γ₁' Δ₂]
    {pk₁ : Expr pqxdhOps Δ₁ _} {pk₂ : Expr pqxdhOps Δ₂ _}
    (hst : ξ (h₁.wk st₁) = h₁'.wk st₂) (hpk : exprRename ξ pk₁ = pk₂) :
    compRename ξ (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.isGameOpkC S K st₁ pk₁) =
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.isGameOpkC S K st₂ pk₂ := by
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.isGameOpkC]
  exact compRename_letV ξ hpk
    (compRename_anyMV _ (by ren_expr [hst])
      (compRename_bindV _ (compRename_queryPrim _ rfl)
        (compRename_bindV _ (compRename_queryPrim _ rfl) rfl)))

private theorem koskBundleOkPowsC_ren (S : Setup) (K : ℕ)
    {Γ₁ Γ₂ Γ₃ Γ₁' Γ₂' Γ₃' Δ₁ Δ₂ : List (Ty pqSig)} (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    {st₁ : Var Γ₁ authStateTy} {pows₁ : Var Γ₂ _} {bu₁ : Var Γ₃ _}
    [h₁ : Ext Γ₁ Δ₁] [h₂ : Ext Γ₂ Δ₁] [h₃ : Ext Γ₃ Δ₁]
    {st₂ : Var Γ₁' authStateTy} {pows₂ : Var Γ₂' _} {bu₂ : Var Γ₃' _}
    [h₁' : Ext Γ₁' Δ₂] [h₂' : Ext Γ₂' Δ₂] [h₃' : Ext Γ₃' Δ₂]
    (hst : ξ (h₁.wk st₁) = h₁'.wk st₂)
    (hpows : ξ (h₂.wk pows₁) = h₂'.wk pows₂)
    (hbu : ξ (h₃.wk bu₁) = h₃'.wk bu₂) :
    compRename ξ (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.koskBundleOkPowsC S K st₁ pows₁ bu₁) =
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.koskBundleOkPowsC S K st₂ pows₂ bu₂ := by
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.koskBundleOkPowsC]
  exact compRename_bindV ξ (findHonestC_ren S K ξ hst (by ren_expr [hbu]))
    (compRename_bindV _ (isAdvPowsC_ren K _ (by simp only [liftRen_succ, ext_step_wk, hpows]) (by ren_expr [hbu]))
      (compRename_bindV _ (isGameSpkC_ren S K _ (by simp only [liftRen_succ, ext_step_wk, hst]) (by ren_expr [hbu]))
        (compRename_bindV _ (isAdvPowsC_ren K _ (by simp only [liftRen_succ, ext_step_wk, hpows]) (by ren_expr [hbu]))
          (compRename_caseOptV _ (by ren_expr [hbu]) rfl
            (compRename_bindV _ (isGameOpkC_ren S K _ (by simp only [liftRen_succ, ext_step_wk, hst]) rfl)
              (compRename_bindV _ (isAdvPowsC_ren K _ (by simp only [liftRen_succ, ext_step_wk, hpows]) rfl) rfl))))))

private theorem koskSenderOkPowsC_ren (S : Setup) (K : ℕ)
    {Γ₁ Γ₂ Γ₁' Γ₂' Δ₁ Δ₂ : List (Ty pqSig)} (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    {st₁ : Var Γ₁ authStateTy} {pows₁ : Var Γ₂ _} [h₁ : Ext Γ₁ Δ₁] [h₂ : Ext Γ₂ Δ₁]
    {st₂ : Var Γ₁' authStateTy} {pows₂ : Var Γ₂' _} [h₁' : Ext Γ₁' Δ₂] [h₂' : Ext Γ₂' Δ₂]
    {ik₁ : Expr pqxdhOps Δ₁ _} {ik₂ : Expr pqxdhOps Δ₂ _}
    (hst : ξ (h₁.wk st₁) = h₁'.wk st₂)
    (hpows : ξ (h₂.wk pows₁) = h₂'.wk pows₂)
    (hik : exprRename ξ ik₁ = ik₂) :
    compRename ξ (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.koskSenderOkPowsC S K st₁ pows₁ ik₁) =
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.koskSenderOkPowsC S K st₂ pows₂ ik₂ := by
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.koskSenderOkPowsC]
  exact compRename_letV ξ hik
    (compRename_bindV _ (findHonestC_ren S K _ (by simp only [liftRen_succ, ext_step_wk, hst]) rfl)
      (compRename_bindV _ (isAdvPowsC_ren K _ (by simp only [liftRen_succ, ext_step_wk, hpows]) rfl) rfl))

private theorem resolveSigPkC_ren (S : Setup) (K : ℕ)
    {Γ₁ Γ₁' Δ₁ Δ₂ : List (Ty pqSig)} (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    {st₁ : Var Γ₁ authStateTy} [h₁ : Ext Γ₁ Δ₁]
    {st₂ : Var Γ₁' authStateTy} [h₁' : Ext Γ₁' Δ₂]
    {ik₁ : Expr pqxdhOps Δ₁ _} {ik₂ : Expr pqxdhOps Δ₂ _}
    (hst : ξ (h₁.wk st₁) = h₁'.wk st₂) (hik : exprRename ξ ik₁ = ik₂) :
    compRename ξ (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.resolveSigPkC S K st₁ ik₁) =
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.resolveSigPkC S K st₂ ik₂ := by
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.resolveSigPkC]
  exact compRename_letV ξ hik
    (compRename_bindV _ (findHonestC_ren S K _ (by simp only [liftRen_succ, ext_step_wk, hst]) rfl) rfl)

private theorem lookupSpkSkC_ren (S : Setup) (K : ℕ)
    {Γ₁ Γ₂ Γ₁' Γ₂' Δ₁ Δ₂ : List (Ty pqSig)} (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    {st₁ : Var Γ₁ authStateTy} {pows₁ : Var Γ₂ _} [h₁ : Ext Γ₁ Δ₁] [h₂ : Ext Γ₂ Δ₁]
    {st₂ : Var Γ₁' authStateTy} {pows₂ : Var Γ₂' _} [h₁' : Ext Γ₁' Δ₂] [h₂' : Ext Γ₂' Δ₂]
    {pk₁ : Expr pqxdhOps Δ₁ _} {pk₂ : Expr pqxdhOps Δ₂ _}
    (hst : ξ (h₁.wk st₁) = h₁'.wk st₂)
    (hpows : ξ (h₂.wk pows₁) = h₂'.wk pows₂)
    (hpk : exprRename ξ pk₁ = pk₂) :
    compRename ξ (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.lookupSpkSkC S K st₁ pows₁ pk₁) =
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.lookupSpkSkC S K st₂ pows₂ pk₂ := by
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.lookupSpkSkC]
  exact compRename_bindV ξ (compRename_queryPrim ξ hpk)
    (compRename_bindV _ (compRename_findMV _ (by ren_expr [hst])
        (compRename_bindV _ (compRename_queryPrim _ rfl) rfl))
      (compRename_ret _ (by ren_expr [hpows])))

private theorem a1gPre2C_ren (K : ℕ) {Γq Δ : List (Ty pqSig)} [hq : Ext Γq Δ]
    (q : Var Γq authQueryTy) :
    let pa₀   : Var [a1gParams2Ty, fgSimTy, .nat, authQueryTy] a1gParams2Ty := .zero
    let sim₀  : Var [a1gParams2Ty, fgSimTy, .nat, authQueryTy] fgSimTy := .succ .zero
    let sigB₀ : Var [a1gParams2Ty, fgSimTy, .nat, authQueryTy] .nat := .succ (.succ .zero)
    let q₀    : Var [a1gParams2Ty, fgSimTy, .nat, authQueryTy] authQueryTy := .succ (.succ (.succ .zero))
    compRename (gdhStepRen q)
      (a1gPre2C K (Δ := [a1gParams2Ty, fgSimTy, .nat, authQueryTy]) pa₀ sim₀ sigB₀ q₀) =
    a1gPre2C K (Δ := .nat :: fgSimTy :: a1gParams2Ty :: Δ)
      (.zero : Var (a1gParams2Ty :: Δ) _)
      (.zero : Var (fgSimTy :: a1gParams2Ty :: Δ) _)
      (.zero : Var (.nat :: fgSimTy :: a1gParams2Ty :: Δ) _)
      q := rfl

private abbrev a1gPreOutTy : Ty pqSig :=
  .sum (.prod authRespTy (.prod fgSimTy .nat)) .unit

private def gdhStepRen2 {Γq Δ : List (Ty pqSig)} [hq : Ext Γq Δ] (q : Var Γq authQueryTy)
    {a : Ty pqSig}
    (x : Var (.unit :: a1gPreOutTy :: [a1gParams2Ty, fgSimTy, .nat, authQueryTy]) a) :
    Var (.unit :: a1gPreOutTy :: .nat :: fgSimTy :: a1gParams2Ty :: Δ) a :=
  match x with
  | .zero => .zero
  | .succ x => match x with
    | .zero => .succ .zero
    | .succ x => .succ (.succ (gdhStepRen q x))

local macro "prove_fgSend2C_ren" : tactic => `(tactic| (
  dsimp only [fgSend2C]
  refine compRename_iteC _ rfl (compRename_ret _ rfl) ?_
  refine compRename_letV _ rfl ?_
  refine compRename_letV _ rfl ?_
  refine compRename_letV _ rfl ?_
  refine compRename_letV _ rfl ?_
  refine compRename_letV _ rfl ?_
  refine compRename_letV _ rfl ?_
  refine compRename_iteC _ rfl (compRename_ret _ rfl) ?_
  refine compRename_iteC _ rfl (compRename_ret _ rfl) ?_
  refine compRename_caseOptV _ rfl (compRename_ret _ rfl) ?_
  refine compRename_bindV _ (by rw [compRename_liftChal]; exact congrArg Comp.liftChal (findHonestC_ren _ _ _ rfl rfl)) ?_
  refine compRename_letV _ rfl ?_
  refine compRename_iteC _ rfl (compRename_ret _ rfl) ?_
  refine compRename_bindV _ (by rw [compRename_liftChal]; exact congrArg Comp.liftChal (koskBundleOkPowsC_ren _ _ _ rfl rfl rfl)) ?_
  refine compRename_iteC _ rfl (compRename_ret _ rfl) ?_
  refine compRename_letV _ rfl ?_
  refine compRename_bindV _ rfl ?_
  refine compRename_bindV _ rfl ?_
  refine compRename_bindV _ rfl ?_
  refine compRename_bindV _ rfl ?_
  refine compRename_bindV _ (by rw [compRename_liftChal]; exact congrArg Comp.liftChal (resolveSigPkC_ren _ _ _ rfl rfl)) ?_
  refine compRename_bindV _ (compRename_queryPrimC _ rfl) ?_
  refine compRename_bindV _ (compRename_queryPrimC _ rfl) ?_
  refine compRename_iteC _ rfl (compRename_ret _ rfl) ?_
  refine compRename_bindV _ (compRename_queryPrimC _ rfl) ?_
  refine compRename_caseOptV _ rfl (compRename_ret _ rfl) ?_
  refine compRename_bindV _ (compRename_queryPrimC _ rfl) ?_
  refine compRename_letV _ rfl ?_
  refine compRename_letV _ rfl ?_
  refine compRename_bindV _ (by rw [compRename_liftChal]; exact congrArg Comp.liftChal (lookupSpkSkC_ren _ _ _ rfl rfl rfl)) ?_
  refine compRename_bindV _ (twoSideC_ren _ rfl) ?_
  refine compRename_bindV _ (twoSideC_ren _ rfl) ?_
  refine compRename_bindV _ (twoSideC_ren _ rfl) ?_
  refine compRename_bindV _ (twoSideOptC_ren _ rfl) ?_
  refine compRename_letV _ rfl ?_
  refine compRename_bindV _ (patchC_ren _ _ rfl rfl) ?_
  refine compRename_bindV _ (compRename_queryPrimC _ rfl) ?_
  refine compRename_bindV _ (compRename_queryPrimC _ rfl) ?_
  refine compRename_bindV _ (mkSecretPosC_ren _ rfl) ?_
  refine compRename_bindV _ (rootPatchC_ren _ _ rfl rfl rfl) ?_
  refine compRename_bindV _ (compRename_queryPrimC _ rfl) ?_
  refine compRename_bindV _ (compRename_queryPrimC _ rfl) ?_
  refine compRename_bindV _ (compRename_queryPrimC _ rfl) ?_
  refine compRename_caseOptV _ rfl (compRename_ret _ rfl) ?_
  refine compRename_bindV _ (compRename_queryPrimC _ rfl) ?_
  refine compRename_letV _ rfl ?_
  refine compRename_bindV _ (compRename_queryPrimC _ rfl) ?_
  refine compRename_letV _ rfl ?_
  refine compRename_letV _ rfl ?_
  refine compRename_letV _ rfl ?_
  exact compRename_ret _ rfl))

local macro "prove_fgRecvB_ren" : tactic => `(tactic| (
  dsimp only [fgRecvB]
  refine compRename_iteC _ rfl (compRename_ret _ rfl) ?_
  refine compRename_letV _ rfl ?_
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fgRecvC]
  refine compRename_letV _ rfl ?_
  refine compRename_letV _ rfl ?_
  refine compRename_letV _ rfl ?_
  refine compRename_letV _ rfl ?_
  refine compRename_letV _ rfl ?_
  refine compRename_iteC _ rfl (compRename_ret _ rfl) ?_
  refine compRename_iteC _ rfl (compRename_ret _ rfl) ?_
  refine compRename_bindV _ (by rw [compRename_liftChal]; exact congrArg Comp.liftChal (koskSenderOkPowsC_ren _ _ _ rfl rfl rfl)) ?_
  refine compRename_iteC _ rfl (compRename_ret _ rfl) ?_
  refine compRename_caseOptV _ rfl (compRename_ret _ rfl) ?_
  refine compRename_caseOptV _ rfl (compRename_ret _ rfl) ?_
  refine compRename_bindV _ rfl ?_
  refine compRename_caseOptV _ rfl (compRename_ret _ rfl) ?_
  refine compRename_letV _ rfl ?_
  refine compRename_bindV _ (compRename_queryPrimC _ rfl) ?_
  refine compRename_bindV _ (compRename_queryPrimC _ rfl) ?_
  refine compRename_iteC _ rfl (compRename_ret _ rfl) ?_
  refine compRename_bindV _ (compRename_queryPrimC _ rfl) ?_
  refine compRename_caseOptV _ rfl (compRename_ret _ rfl) ?_
  refine compRename_bindV _ (twoSideOptC_ren _ rfl) ?_
  refine compRename_letV _ rfl ?_
  refine compRename_letV _ rfl ?_
  refine compRename_bindV _ (twoSideC_ren _ rfl) ?_
  refine compRename_bindV _ (twoSideC_ren _ rfl) ?_
  refine compRename_bindV _ (twoSideC_ren _ rfl) ?_
  refine compRename_letV _ rfl ?_
  refine compRename_bindV _ (patchC_ren _ _ rfl rfl) ?_
  refine compRename_bindV _ (twoSideC_ren _ rfl) ?_
  refine compRename_bindV _ (rootPatchC_ren _ _ rfl rfl rfl) ?_
  refine compRename_bindV _ (compRename_queryPrimC _ rfl) ?_
  refine compRename_bindV _ (compRename_queryPrimC _ rfl) ?_
  refine compRename_bindV _ (compRename_queryPrimC _ rfl) ?_
  refine compRename_caseOptV _ rfl (compRename_ret _ rfl) ?_
  refine compRename_bindV _ (compRename_queryPrimC _ rfl) ?_
  refine compRename_bindV _ (compRename_queryPrimC _ rfl) ?_
  refine compRename_caseOptV _ rfl (compRename_ret _ rfl) ?_
  refine compRename_bindV _ (by rw [compRename_liftChal]; exact congrArg Comp.liftChal (findHonestC_ren _ _ _ rfl rfl)) ?_
  refine compRename_letV _ rfl ?_
  exact compRename_ret _ rfl))

private def send3Ren {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ]
    (pa : Var Γ₁ a1gParams2Ty) (sim : Var Γ₂ fgSimTy) (x : Var Γ₃ sendQTy)
    {a : Ty pqSig} (w : Var [sendQTy, a1gParams2Ty, fgSimTy] a) : Var Δ a :=
  match w with
  | .zero => h₃.wk x
  | .succ w => match w with
    | .zero => h₁.wk pa
    | .succ w => match w with
      | .zero => h₂.wk sim

private def recv2Ren {Γ₁ Γ₂ Δ : List (Ty pqSig)} [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ]
    (sim : Var Γ₁ fgSimTy) (x : Var Γ₂ recvQTy)
    {a : Ty pqSig} (w : Var [recvQTy, fgSimTy] a) : Var Δ a :=
  match w with
  | .zero => h₂.wk x
  | .succ w => match w with
    | .zero => h₁.wk sim

attribute [local irreducible]
  _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.findHonestC
  _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.koskBundleOkPowsC
  _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.koskSenderOkPowsC
  _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.resolveSigPkC
  _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.lookupSpkSkC
  _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.twoSideC
  _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.twoSideOptC
  _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.mkSecretPosC
  _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.patchC
  _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.rootPatchC in
private theorem fgSend2C_ren3 (S : Setup) (K : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ]
    (pa : Var Γ₁ a1gParams2Ty) (sim : Var Γ₂ fgSimTy) (x : Var Γ₃ sendQTy) :
    compRename (send3Ren pa sim x)
      (fgSend2C S K opk (Δ := [sendQTy, a1gParams2Ty, fgSimTy])
        (.succ .zero : Var [sendQTy, a1gParams2Ty, fgSimTy] _)
        (.succ (.succ .zero) : Var [sendQTy, a1gParams2Ty, fgSimTy] _)
        (.zero : Var [sendQTy, a1gParams2Ty, fgSimTy] _)) =
    fgSend2C S K opk (Δ := Δ) pa sim x := by
  cases opk <;> prove_fgSend2C_ren

attribute [local irreducible]
  _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.findHonestC
  _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.koskBundleOkPowsC
  _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.koskSenderOkPowsC
  _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.resolveSigPkC
  _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.lookupSpkSkC
  _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.twoSideC
  _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.twoSideOptC
  _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.mkSecretPosC
  _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.patchC
  _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.rootPatchC in
private theorem fgRecvB_ren2 (S : Setup) (K : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (sim : Var Γ₁ fgSimTy) (x : Var Γ₂ recvQTy) :
    compRename (recv2Ren sim x)
      (fgRecvB S K opk (Δ := [recvQTy, fgSimTy])
        (.succ .zero : Var [recvQTy, fgSimTy] _)
        (.zero : Var [recvQTy, fgSimTy] _)) =
    fgRecvB S K opk (Δ := Δ) sim x := by
  cases opk <;> prove_fgRecvB_ren

private theorem eval_caseSumV_congr_gdh {Δ₁ Δ₂ : List (Ty pqSig)} {A B R : Ty pqSig}
    {e₁ : Expr pqxdhOps Δ₁ (.sum A B)} {e₂ : Expr pqxdhOps Δ₂ (.sum A B)}
    {l₁ : Var (A :: Δ₁) A → Comp pqxdhOps pqGapDhIface (A :: Δ₁) R}
    {l₂ : Var (A :: Δ₂) A → Comp pqxdhOps pqGapDhIface (A :: Δ₂) R}
    {r₁ : Var (B :: Δ₁) B → Comp pqxdhOps pqGapDhIface (B :: Δ₁) R}
    {r₂ : Var (B :: Δ₂) B → Comp pqxdhOps pqGapDhIface (B :: Δ₂) R}
    {ρ₁ : Env Δ₁} {ρ₂ : Env Δ₂}
    (he : e₁.eval ρ₁ = e₂.eval ρ₂)
    (hl : ∀ a, (l₁ .zero).eval (.cons a ρ₁) = (l₂ .zero).eval (.cons a ρ₂))
    (hr : ∀ b, (r₁ .zero).eval (.cons b ρ₁) = (r₂ .zero).eval (.cons b ρ₂)) :
    (caseSumV e₁ l₁ r₁).eval ρ₁ = (caseSumV e₂ l₂ r₂).eval ρ₂ := by
  simp only [caseSumV, Comp.caseSumC, Comp.eval, he]
  cases e₂.eval ρ₂ with
  | inl a => exact hl a
  | inr b => exact hr b

private def twoVarRenT {A B : Ty pqSig} {Δ : List (Ty pqSig)}
    (a : Var Δ A) (b : Var Δ B) : ∀ {t}, Var [A, B] t → Var Δ t
  | _, .zero => a
  | _, .succ .zero => b

attribute [local irreducible]
  _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.mkSecretPosC
  _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.patchC
  _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.rootPatchC in
private theorem fgRoC_ren2 (K : ℕ) {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (sim : Var Γ₁ fgSimTy) (x : Var Γ₂ (_root_.SignalPqxdh.LegacyCosted.B 192)) :
    compRename (twoVarRenT (Ext.wk x) (Ext.wk sim))
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fgRoC K
        (Δ := [_root_.SignalPqxdh.LegacyCosted.B 192, fgSimTy])
        (.succ .zero : Var [_root_.SignalPqxdh.LegacyCosted.B 192, fgSimTy] _)
        (.zero : Var [_root_.SignalPqxdh.LegacyCosted.B 192, fgSimTy] _)) =
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fgRoC K (Δ := Δ) sim x := by
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fgRoC]
  refine compRename_letV _ rfl ?_
  refine compRename_iteC _ rfl ?_ rfl
  refine compRename_bindV _ (mkSecretPosC_ren _ rfl) ?_
  refine compRename_bindV _ (mkSecretPosC_ren _ rfl) ?_
  refine compRename_bindV _ (mkSecretPosC_ren _ rfl) ?_
  refine compRename_bindV _ (compRename_iteC _ rfl (compRename_bindV _ (mkSecretPosC_ren _ rfl) rfl) rfl) ?_
  refine compRename_letV _ rfl ?_
  refine compRename_bindV _ (patchC_ren _ _ rfl rfl) ?_
  rfl

attribute [local irreducible]
  _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.mkSecretPosC
  _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.rootPatchC in
private theorem fgRoRootC_ren2 (K : ℕ) {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (sim : Var Γ₁ fgSimTy) (x : Var Γ₂ (.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32))) :
    compRename (twoVarRenT (Ext.wk x) (Ext.wk sim))
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fgRoRootC K
        (Δ := [.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32), fgSimTy])
        (.succ .zero : Var [.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32), fgSimTy] _)
        (.zero : Var [.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32), fgSimTy] _)) =
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fgRoRootC K (Δ := Δ) sim x := by
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fgRoRootC]
  refine compRename_bindV _ (mkSecretPosC_ren _ rfl) ?_
  refine compRename_bindV _ (rootPatchC_ren _ _ rfl rfl rfl) ?_
  rfl

private def arm3RenT {X : Ty pqSig} {Δ' : List (Ty pqSig)}
    (x : Var Δ' X) (p : Var Δ' a1gParams2Ty) (s : Var Δ' fgSimTy)
    {t : Ty pqSig} (w : Var [X, a1gParams2Ty, fgSimTy] t) : Var Δ' t :=
  match w with
  | .zero => x
  | .succ w => match w with
    | .zero => p
    | .succ w => match w with
      | .zero => s

private theorem caseSumV_inl_gdh {Δ : List (Ty pqSig)} {A B R : Ty pqSig}
    {e : Expr pqxdhOps Δ (.sum A B)} {a : A.denote}
    (l : Var (A :: Δ) A → Comp pqxdhOps pqGapDhIface (A :: Δ) R)
    (r : Var (B :: Δ) B → Comp pqxdhOps pqGapDhIface (B :: Δ) R)
    (ρ : Env Δ) (he : e.eval ρ = .inl a) :
    (caseSumV e l r).eval ρ = (l .zero).eval (.cons a ρ) := by
  simp only [caseSumV, Comp.caseSumC, Comp.eval, he]

private theorem caseSumV_inr_gdh {Δ : List (Ty pqSig)} {A B R : Ty pqSig}
    {e : Expr pqxdhOps Δ (.sum A B)} {b : B.denote}
    (l : Var (A :: Δ) A → Comp pqxdhOps pqGapDhIface (A :: Δ) R)
    (r : Var (B :: Δ) B → Comp pqxdhOps pqGapDhIface (B :: Δ) R)
    (ρ : Env Δ) (he : e.eval ρ = .inr b) :
    (caseSumV e l r).eval ρ = (r .zero).eval (.cons b ρ) := by
  simp only [caseSumV, Comp.caseSumC, Comp.eval, he]

attribute [local irreducible]
  fgSend2C fgRecvB
  _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fgRoC
  _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fgRoRootC in
private theorem fgStep2C_eval_congr_step (S : Setup) (K : ℕ)
    {Γq Δ : List (Ty pqSig)} [Ext Γq Δ]
    (q : Var Γq authQueryTy)
    (ρ₁ : Env (.unit :: a1gPreOutTy :: .nat :: fgSimTy :: a1gParams2Ty :: Δ))
    (ρ₂ : Env (.unit :: a1gPreOutTy :: [a1gParams2Ty, fgSimTy, .nat, authQueryTy]))
    (hEnv : ∀ {t} (w : Var (.unit :: a1gPreOutTy :: [a1gParams2Ty, fgSimTy, .nat, authQueryTy]) t),
      ρ₁.get (liftRen (liftRen (gdhStepRen (Δ := Δ) q)) w) = ρ₂.get w) :
    (fgStep2C S K (Δ := .unit :: a1gPreOutTy :: .nat :: fgSimTy :: a1gParams2Ty :: Δ)
      (.zero : Var (a1gParams2Ty :: Δ) _) (.zero : Var (fgSimTy :: a1gParams2Ty :: Δ) _) q).eval ρ₁ =
    (fgStep2C S K (Δ := .unit :: a1gPreOutTy :: [a1gParams2Ty, fgSimTy, .nat, authQueryTy])
      (.zero : Var [a1gParams2Ty, fgSimTy, .nat, authQueryTy] _)
      (.succ .zero : Var [a1gParams2Ty, fgSimTy, .nat, authQueryTy] _)
      (.succ (.succ (.succ .zero)) : Var [a1gParams2Ty, fgSimTy, .nat, authQueryTy] _)).eval ρ₂ := by
  let r0 : ∀ {t}, Var (.unit :: a1gPreOutTy :: [a1gParams2Ty, fgSimTy, .nat, authQueryTy]) t →
      Var (.unit :: a1gPreOutTy :: .nat :: fgSimTy :: a1gParams2Ty :: Δ) t :=
    liftRen (liftRen (gdhStepRen (Δ := Δ) q))
  have hLift : ∀ {A : Ty pqSig} {Γ₁ Γ₂ : List (Ty pqSig)}
      (r : ∀ {t}, Var Γ₂ t → Var Γ₁ t) (e₁ : Env Γ₁) (e₂ : Env Γ₂),
      (∀ {t} (w : Var Γ₂ t), e₁.get (r w) = e₂.get w) →
      ∀ (a : A.denote) {t} (w : Var (A :: Γ₂) t),
        (Env.cons a e₁).get (liftRen r w) = (Env.cons a e₂).get w := by
    intro A Γ₁ Γ₂ r e₁ e₂ h a t w
    cases w with | zero => rfl | succ w => exact h w
  have hArm : ∀ {Γ₁ Γ₂ : List (Ty pqSig)} (r : ∀ {t}, Var Γ₂ t → Var Γ₁ t)
      {c₁ : Comp pqxdhOps pqGapDhIface Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.RSF}
      {c₂ : Comp pqxdhOps pqGapDhIface Γ₂ _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.RSF}
      (e₁ : Env Γ₁) (e₂ : Env Γ₂),
      compRename r c₂ = c₁ →
      (∀ {t} (w : Var Γ₂ t), e₁.get (r w) = e₂.get w) →
      c₁.eval e₁ = c₂.eval e₂ := by
    intro Γ₁ Γ₂ r c₁ c₂ e₁ e₂ hc he
    rw [← hc]
    exact compRename_eval c₂ r e₂ e₁ he
  have hSend : ∀ (opk : Bool) {Δ₁' Δ₂' : List (Ty pqSig)}
      [Ext (a1gParams2Ty :: Δ) Δ₁'] [Ext (fgSimTy :: a1gParams2Ty :: Δ) Δ₁']
      [Ext [a1gParams2Ty, fgSimTy, .nat, authQueryTy] Δ₂']
      (x : sendQTy.denote) (e₁ : Env Δ₁') (e₂ : Env Δ₂'),
      (v (.zero : Var (a1gParams2Ty :: Δ) _)).eval e₁ =
        (v (.zero : Var [a1gParams2Ty, fgSimTy, .nat, authQueryTy] _)).eval e₂ →
      (v (.zero : Var (fgSimTy :: a1gParams2Ty :: Δ) _)).eval e₁ =
        (v (.succ .zero : Var [a1gParams2Ty, fgSimTy, .nat, authQueryTy] _)).eval e₂ →
      (fgSend2C S K opk (Γ₃ := sendQTy :: Δ₁') (Δ := sendQTy :: Δ₁')
        (.zero : Var (a1gParams2Ty :: Δ) _) (.zero : Var (fgSimTy :: a1gParams2Ty :: Δ) _) .zero).eval (.cons x e₁) =
      (fgSend2C S K opk (Γ₃ := sendQTy :: Δ₂') (Δ := sendQTy :: Δ₂')
        (.zero : Var [a1gParams2Ty, fgSimTy, .nat, authQueryTy] _)
        (.succ .zero : Var [a1gParams2Ty, fgSimTy, .nat, authQueryTy] _) .zero).eval (.cons x e₂) := by
    intro opk Δ₁' Δ₂' _ _ _ x e₁ e₂ hp hs
    rw [← fgSend2C_ren3 S K opk (Γ₃ := sendQTy :: Δ₁') _ _ .zero,
        ← fgSend2C_ren3 S K opk (Γ₃ := sendQTy :: Δ₂') _ _ .zero]
    rw [compRename_eval _ _ (.cons x (.cons ((v (.zero : Var (a1gParams2Ty :: Δ) _)).eval e₁) (.cons ((v (.zero : Var (fgSimTy :: a1gParams2Ty :: Δ) _)).eval e₁) .nil))) (.cons x e₁)
          (fun w => by cases w with | zero => rfl | succ w => cases w with | zero => rfl | succ w => cases w with | zero => rfl | succ z => nomatch z),
        compRename_eval _ _ (.cons x (.cons ((v (.zero : Var [a1gParams2Ty, fgSimTy, .nat, authQueryTy] _)).eval e₂) (.cons ((v (.succ .zero : Var [a1gParams2Ty, fgSimTy, .nat, authQueryTy] _)).eval e₂) .nil))) (.cons x e₂)
          (fun w => by cases w with | zero => rfl | succ w => cases w with | zero => rfl | succ w => cases w with | zero => rfl | succ z => nomatch z),
        hp, hs]
  have hRecv : ∀ (opk : Bool) {Δ₁' Δ₂' : List (Ty pqSig)}
      [Ext (fgSimTy :: a1gParams2Ty :: Δ) Δ₁'] [Ext [a1gParams2Ty, fgSimTy, .nat, authQueryTy] Δ₂']
      (x : recvQTy.denote) (e₁ : Env Δ₁') (e₂ : Env Δ₂'),
      (v (.zero : Var (fgSimTy :: a1gParams2Ty :: Δ) _)).eval e₁ =
        (v (.succ .zero : Var [a1gParams2Ty, fgSimTy, .nat, authQueryTy] _)).eval e₂ →
      (fgRecvB S K opk (Γ₂ := recvQTy :: Δ₁') (Δ := recvQTy :: Δ₁')
        (.zero : Var (fgSimTy :: a1gParams2Ty :: Δ) _) .zero).eval (.cons x e₁) =
      (fgRecvB S K opk (Γ₂ := recvQTy :: Δ₂') (Δ := recvQTy :: Δ₂')
        (.succ .zero : Var [a1gParams2Ty, fgSimTy, .nat, authQueryTy] _) .zero).eval (.cons x e₂) := by
    intro opk Δ₁' Δ₂' _ _ x e₁ e₂ hs
    rw [← fgRecvB_ren2 S K opk (Γ₂ := recvQTy :: Δ₁') _ .zero,
        ← fgRecvB_ren2 S K opk (Γ₂ := recvQTy :: Δ₂') _ .zero]
    rw [compRename_eval _ _ (.cons x (.cons ((v (.zero : Var (fgSimTy :: a1gParams2Ty :: Δ) _)).eval e₁) .nil)) (.cons x e₁)
          (fun w => by cases w with | zero => rfl | succ w => cases w with | zero => rfl | succ z => nomatch z),
        compRename_eval _ _ (.cons x (.cons ((v (.succ .zero : Var [a1gParams2Ty, fgSimTy, .nat, authQueryTy] _)).eval e₂) .nil)) (.cons x e₂)
          (fun w => by cases w with | zero => rfl | succ w => cases w with | zero => rfl | succ z => nomatch z),
        hs]
  have hRo : ∀ {Δ₁' Δ₂' : List (Ty pqSig)}
      [Ext (fgSimTy :: a1gParams2Ty :: Δ) Δ₁'] [Ext [a1gParams2Ty, fgSimTy, .nat, authQueryTy] Δ₂']
      (x : (_root_.SignalPqxdh.LegacyCosted.B 192).denote) (e₁ : Env Δ₁') (e₂ : Env Δ₂'),
      (v (.zero : Var (fgSimTy :: a1gParams2Ty :: Δ) _)).eval e₁ =
        (v (.succ .zero : Var [a1gParams2Ty, fgSimTy, .nat, authQueryTy] _)).eval e₂ →
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fgRoC K
        (Γ₂ := _root_.SignalPqxdh.LegacyCosted.B 192 :: Δ₁')
        (Δ := _root_.SignalPqxdh.LegacyCosted.B 192 :: Δ₁')
        (.zero : Var (fgSimTy :: a1gParams2Ty :: Δ) _) .zero).eval (.cons x e₁) =
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fgRoC K
        (Γ₂ := _root_.SignalPqxdh.LegacyCosted.B 192 :: Δ₂')
        (Δ := _root_.SignalPqxdh.LegacyCosted.B 192 :: Δ₂')
        (.succ .zero : Var [a1gParams2Ty, fgSimTy, .nat, authQueryTy] _) .zero).eval (.cons x e₂) := by
    intro Δ₁' Δ₂' _ _ x e₁ e₂ hs
    rw [← fgRoC_ren2 K (Γ₂ := _root_.SignalPqxdh.LegacyCosted.B 192 :: Δ₁') _ .zero,
        ← fgRoC_ren2 K (Γ₂ := _root_.SignalPqxdh.LegacyCosted.B 192 :: Δ₂') _ .zero]
    rw [compRename_eval _ _ (.cons x (.cons ((v (.zero : Var (fgSimTy :: a1gParams2Ty :: Δ) _)).eval e₁) .nil)) (.cons x e₁)
          (fun w => by cases w with | zero => rfl | succ w => cases w with | zero => rfl | succ z => nomatch z),
        compRename_eval _ _ (.cons x (.cons ((v (.succ .zero : Var [a1gParams2Ty, fgSimTy, .nat, authQueryTy] _)).eval e₂) .nil)) (.cons x e₂)
          (fun w => by cases w with | zero => rfl | succ w => cases w with | zero => rfl | succ z => nomatch z),
        hs]
  have hRoRoot : ∀ {Δ₁' Δ₂' : List (Ty pqSig)}
      [Ext (fgSimTy :: a1gParams2Ty :: Δ) Δ₁'] [Ext [a1gParams2Ty, fgSimTy, .nat, authQueryTy] Δ₂']
      (x : (Ty.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32)).denote)
      (e₁ : Env Δ₁') (e₂ : Env Δ₂'),
      (v (.zero : Var (fgSimTy :: a1gParams2Ty :: Δ) _)).eval e₁ =
        (v (.succ .zero : Var [a1gParams2Ty, fgSimTy, .nat, authQueryTy] _)).eval e₂ →
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fgRoRootC K
        (Γ₂ := .prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32) :: Δ₁')
        (Δ := .prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32) :: Δ₁')
        (.zero : Var (fgSimTy :: a1gParams2Ty :: Δ) _) .zero).eval (.cons x e₁) =
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fgRoRootC K
        (Γ₂ := .prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32) :: Δ₂')
        (Δ := .prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32) :: Δ₂')
        (.succ .zero : Var [a1gParams2Ty, fgSimTy, .nat, authQueryTy] _) .zero).eval (.cons x e₂) := by
    intro Δ₁' Δ₂' _ _ x e₁ e₂ hs
    rw [← fgRoRootC_ren2 K (Γ₂ := .prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32) :: Δ₁') _ .zero,
        ← fgRoRootC_ren2 K (Γ₂ := .prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32) :: Δ₂') _ .zero]
    rw [compRename_eval _ _ (.cons x (.cons ((v (.zero : Var (fgSimTy :: a1gParams2Ty :: Δ) _)).eval e₁) .nil)) (.cons x e₁)
          (fun w => by cases w with | zero => rfl | succ w => cases w with | zero => rfl | succ z => nomatch z),
        compRename_eval _ _ (.cons x (.cons ((v (.succ .zero : Var [a1gParams2Ty, fgSimTy, .nat, authQueryTy] _)).eval e₂) .nil)) (.cons x e₂)
          (fun w => by cases w with | zero => rfl | succ w => cases w with | zero => rfl | succ z => nomatch z),
        hs]
  have hpa : (v (.zero : Var (a1gParams2Ty :: Δ) _)).eval ρ₁ =
      (v (.zero : Var [a1gParams2Ty, fgSimTy, .nat, authQueryTy] _)).eval ρ₂ :=
    hEnv (.succ (.succ .zero))
  have hsim : (v (.zero : Var (fgSimTy :: a1gParams2Ty :: Δ) _)).eval ρ₁ =
      (v (.succ .zero : Var [a1gParams2Ty, fgSimTy, .nat, authQueryTy] _)).eval ρ₂ :=
    hEnv (.succ (.succ (.succ .zero)))
  have hq : (v q).eval ρ₁ =
      (v (.succ (.succ (.succ .zero)) : Var [a1gParams2Ty, fgSimTy, .nat, authQueryTy] _)).eval ρ₂ :=
    hEnv (.succ (.succ (.succ (.succ (.succ .zero)))))
  have hCase : ∀ {A B C : Ty pqSig} {Γ₁ Γ₂ : List (Ty pqSig)}
      {s₁ : Expr pqxdhOps Γ₁ (A.sum B)} {s₂ : Expr pqxdhOps Γ₂ (A.sum B)}
      {f₁ : Var (A :: Γ₁) A → Comp pqxdhOps pqGapDhIface (A :: Γ₁) C}
      {f₂ : Var (A :: Γ₂) A → Comp pqxdhOps pqGapDhIface (A :: Γ₂) C}
      {g₁ : Var (B :: Γ₁) B → Comp pqxdhOps pqGapDhIface (B :: Γ₁) C}
      {g₂ : Var (B :: Γ₂) B → Comp pqxdhOps pqGapDhIface (B :: Γ₂) C}
      {e₁ : Env Γ₁} {e₂ : Env Γ₂},
      s₁.eval e₁ = s₂.eval e₂ →
      (∀ a, (f₁ .zero).eval (.cons a e₁) = (f₂ .zero).eval (.cons a e₂)) →
      (∀ b, (g₁ .zero).eval (.cons b e₁) = (g₂ .zero).eval (.cons b e₂)) →
      (caseSumV s₁ f₁ g₁).eval e₁ = (caseSumV s₂ f₂ g₂).eval e₂ := by
    intro A B C Γ₁ Γ₂ s₁ s₂ f₁ f₂ g₁ g₂ e₁ e₂ hs hf hg
    rcases h : s₁.eval e₁ with a | b
    · rw [caseSumV_inl_gdh _ _ _ h, caseSumV_inl_gdh _ _ _ (hs.symm.trans h)]; exact hf a
    · rw [caseSumV_inr_gdh _ _ _ h, caseSumV_inr_gdh _ _ _ (hs.symm.trans h)]; exact hg b
  dsimp only [fgStep2C]
  refine hCase hq
    (fun u => hArm (liftRen r0) _ _ rfl (fun {t} w => hLift r0 _ _ hEnv u (t := t) w))
    (fun q1 => ?_)
  have h1 := fun {t} w => hLift r0 _ _ hEnv q1 (t := t) w
  refine hCase rfl
    (fun u => hArm (liftRen (liftRen r0)) _ _ rfl (fun {t} w => hLift _ _ _ h1 u (t := t) w))
    (fun q2 => ?_)
  have h2 := fun {t} w => hLift _ _ _ h1 q2 (t := t) w
  refine hCase rfl
    (fun x => hArm (liftRen (liftRen (liftRen r0))) _ _ rfl (fun {t} w => hLift _ _ _ h2 x (t := t) w))
    (fun q3 => ?_)
  have h3 := fun {t} w => hLift _ _ _ h2 q3 (t := t) w
  refine hCase rfl
    (fun x => hArm (liftRen (liftRen (liftRen (liftRen r0)))) _ _ rfl (fun {t} w => hLift _ _ _ h3 x (t := t) w))
    (fun q4 => ?_)
  have h4 := fun {t} w => hLift _ _ _ h3 q4 (t := t) w
  refine hCase rfl (fun x => hSend true x _ _ hpa hsim) (fun q5 => ?_)
  have h5 := fun {t} w => hLift _ _ _ h4 q5 (t := t) w
  refine hCase rfl (fun x => hSend false x _ _ hpa hsim) (fun q6 => ?_)
  have h6 := fun {t} w => hLift _ _ _ h5 q6 (t := t) w
  refine hCase rfl (fun x => hRecv true x _ _ hsim) (fun q7 => ?_)
  have h7 := fun {t} w => hLift _ _ _ h6 q7 (t := t) w
  refine hCase rfl (fun x => hRecv false x _ _ hsim) (fun q8 => ?_)
  have h8 := fun {t} w => hLift _ _ _ h7 q8 (t := t) w
  refine hCase rfl (fun x => hRo x _ _ hsim) (fun q9 => ?_)
  have h9 := fun {t} w => hLift _ _ _ h8 q9 (t := t) w
  refine hCase rfl (fun x => hRoRoot x _ _ hsim) (fun q10 => ?_)
  have h10 := fun {t} w => hLift _ _ _ h9 q10 (t := t) w
  refine hCase rfl
    (fun x => hArm (liftRen (liftRen (liftRen (liftRen (liftRen (liftRen (liftRen (liftRen (liftRen (liftRen (liftRen r0))))))))))) _ _ rfl (fun {t} w => hLift _ _ _ h10 x (t := t) w))
    (fun x => hArm (liftRen (liftRen (liftRen (liftRen (liftRen (liftRen (liftRen (liftRen (liftRen (liftRen (liftRen r0))))))))))) _ _ rfl (fun {t} w => hLift _ _ _ h10 x (t := t) w))

end

private theorem a1gStep2C_eval_split (S : Setup) (b : QueryBudget)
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
  simp only [a1gStep2C, letV, Comp.letC, Comp.eval, pure_bind]
  let env' : Env (.nat :: fgSimTy :: a1gParams2Ty :: Δ) :=
    .cons stv.2 (.cons stv.1.2 (.cons stv.1.1 env))
  have hEnv :
      Env.cons (((Expr.snd (v st)).eval (Env.cons (((Expr.snd (Expr.fst (v st))).eval
        (Env.cons (((Expr.fst (Expr.fst (v st))).eval env)) env)))
        (Env.cons (((Expr.fst (Expr.fst (v st))).eval env)) env))))
        (Env.cons (((Expr.snd (Expr.fst (v st))).eval
          (Env.cons (((Expr.fst (Expr.fst (v st))).eval env)) env)))
          (Env.cons (((Expr.fst (Expr.fst (v st))).eval env)) env)) = env' := rfl
  rw [hEnv]
  have hGuard :
      (eCaseSum (pa2Role (v (.zero : Var (a1gParams2Ty :: Δ) _)))
        (fun uT =>
          eCaseOpt
            (eFind b.q_total (stPrin (fsBase (v (.zero : Var (fgSimTy :: a1gParams2Ty :: Δ) _))))
              fun e => natEq (.fst (v e)) (v uT))
            (.litBool false) fun e => peCorrupted (.snd (v e)))
        (fun _ => .litBool false)).eval env' =
      (legHaltGuardE b.q_total).eval (.cons stv.1.1 (.cons stv.1.2 .nil)) := by
    rw [← legHaltGuardE_ren b.q_total (Δ := Δ)]
    exact exprRename_eval (legHaltGuardE b.q_total) (gdhGuardRen (Δ := Δ))
      (.cons stv.1.1 (.cons stv.1.2 .nil)) env'
      (fun w => by cases w with | zero => rfl | succ u => cases u with | zero => rfl | succ z => nomatch z)
  rw [hGuard]
  split
  · simp only [Expr.eval, aNone, v, Ext.wk]; rfl
  · let ρ₀ : Env [a1gParams2Ty, fgSimTy, .nat, authQueryTy] :=
      .cons stv.1.1 (.cons stv.1.2 (.cons stv.2 (.cons qv .nil)))
    let pa₀   : Var [a1gParams2Ty, fgSimTy, .nat, authQueryTy] a1gParams2Ty := .zero
    let sim₀  : Var [a1gParams2Ty, fgSimTy, .nat, authQueryTy] fgSimTy := .succ .zero
    let sigB₀ : Var [a1gParams2Ty, fgSimTy, .nat, authQueryTy] .nat := .succ (.succ .zero)
    let q₀    : Var [a1gParams2Ty, fgSimTy, .nat, authQueryTy] authQueryTy := .succ (.succ (.succ .zero))
    have hPre :
        (a1gPre2C b.q_total (Δ := .nat :: fgSimTy :: a1gParams2Ty :: Δ)
          (.zero : Var (a1gParams2Ty :: Δ) _)
          (.zero : Var (fgSimTy :: a1gParams2Ty :: Δ) _)
          (.zero : Var (.nat :: fgSimTy :: a1gParams2Ty :: Δ) _) q).eval env' =
        (a1gPre2C b.q_total (Δ := [a1gParams2Ty, fgSimTy, .nat, authQueryTy])
          pa₀ sim₀ sigB₀ q₀).eval ρ₀ := by
      rw [← a1gPre2C_ren b.q_total q]
      exact compRename_eval _ (gdhStepRen q) ρ₀ env' (fun w => by
        cases w with
        | zero => rfl
        | succ w => cases w with
          | zero => rfl
          | succ w => cases w with
            | zero => rfl
            | succ w => cases w with | zero => rfl | succ z => nomatch z)
    simp only [legacyCoreArmComp, bindV, caseSumV, Comp.caseSumC, Comp.eval, map_bind]
    rw [hPre]
    refine bind_congr fun pre => ?_
    cases pre with
    | inl r =>
      simp only [Expr.eval, v, Ext.wk, Env.get, map_pure]; rfl
    | inr u =>
      simp only [Expr.eval, v, Ext.wk, Env.get, map_bind]
      have hStep :
          (liftGdhComp (fgStep2C S b.q_total
            (Δ := .unit :: a1gPreOutTy :: .nat :: fgSimTy :: a1gParams2Ty :: Δ)
            (.zero : Var (a1gParams2Ty :: Δ) _)
            (.zero : Var (fgSimTy :: a1gParams2Ty :: Δ) _) q)).eval
            (.cons u (.cons (Sum.inr u) env')) =
          (liftGdhComp (fgStep2C S b.q_total
            (Δ := .unit :: a1gPreOutTy :: [a1gParams2Ty, fgSimTy, .nat, authQueryTy])
            pa₀ sim₀ q₀)).eval (.cons u (.cons (Sum.inr u) ρ₀)) := by
        rw [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp_eval,
            _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp_eval]
        exact congrArg _
          (fgStep2C_eval_congr_step S b.q_total q
          (.cons u (.cons (Sum.inr u : a1gPreOutTy.denote) env'))
          (.cons u (.cons (Sum.inr u : a1gPreOutTy.denote) ρ₀)) (fun w => by
            cases w with
            | zero => rfl
            | succ w => cases w with
              | zero => rfl
              | succ w => cases w with
                | zero => rfl
                | succ w => cases w with
                  | zero => rfl
                  | succ w => cases w with
                    | zero => rfl
                    | succ w => cases w with
                      | zero => rfl
                      | succ z => nomatch z))
      rw [hStep]
      refine bind_congr fun r => ?_
      simp only [map_pure]; rfl

private theorem legacyCoreArmEval_eq_map (S : Setup) (b : QueryBudget)
    (pa : (embedTy a1gParams2Ty).denote) (sim : (embedTy fgSimTy).denote) (sigB : ℕ)
    (t : AuthQuery S) :
    legacyCoreArmEval S b pa sim sigB t =
      embedVal (.prod authRespTy (.prod fgSimTy .nat)) <$>
        (legacyCoreArmComp S b).eval
          (.cons (projVal a1gParams2Ty pa)
            (.cons (projVal fgSimTy sim)
              (.cons sigB (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc t) .nil)))) := by
  dsimp only [legacyCoreArmEval]
  have hpa : pa = embedVal a1gParams2Ty (projVal a1gParams2Ty pa) :=
    (embedVal_projVal a1gParams2Ty pa).symm
  have hsim : sim = embedVal fgSimTy (projVal fgSimTy sim) :=
    (embedVal_projVal fgSimTy sim).symm
  have hsigB : sigB = embedVal .nat sigB := rfl
  conv_lhs => rw [hpa, hsim, hsigB, authQenc_eq t]
  exact mapComp_eval tlAuthSigDdh (legacyCoreArmComp S b)
    (comp_queries_zero_of_zero (fun _ => rfl) _)
    (.cons (projVal a1gParams2Ty pa) (.cons (projVal fgSimTy sim)
      (.cons sigB (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc t) .nil))))

private theorem exprRename_succ_eval {a b : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ b) (x : a.denote) (ρ : Env Γ) :
    (exprRename Var.succ e).eval (.cons x ρ) = e.eval ρ :=
  exprRename_eval e Var.succ ρ (.cons x ρ) (fun _ => rfl)

private theorem liftCs0_eval {b : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqSigAndDdhIface [] b) (ρ : Env Γ) :
    (liftCs0 c).eval ρ = (mapComp tlAuthSigDdh c).eval .nil :=
  compRename_eval (mapComp tlAuthSigDdh c) wk0 .nil ρ (fun v => nomatch v)

private theorem liftCs1_eval {a b : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqSigAndDdhIface [a] b)
    (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) :
    (liftCs1 c e).eval ρ = (mapComp tlAuthSigDdh c).eval (.cons (e.eval ρ) .nil) := by
  simp only [liftCs1, Comp.eval, pure_bind]
  exact compRename_eval (mapComp tlAuthSigDdh c) wk1 (.cons (e.eval ρ) .nil) (.cons (e.eval ρ) ρ)
    (fun v => by cases v with | zero => rfl | succ w => nomatch w)

private theorem liftGdh0_eval {b : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqGapDhIface [] b) (ρ : Env Γ) :
    (liftGdh0 c).eval ρ = (mapComp tlAuthSigDdh (liftGdhComp c)).eval .nil :=
  liftCs0_eval (liftGdhComp c) ρ

private theorem liftGdh1_eval {a b : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqGapDhIface [a] b)
    (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) :
    (liftGdh1 c e).eval ρ = (mapComp tlAuthSigDdh (liftGdhComp c)).eval (.cons (e.eval ρ) .nil) :=
  liftCs1_eval (liftGdhComp c) e ρ

private theorem avlSearchB192C_eval_nil {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : ℕ) {Γ : List (Ty pqAtomicSig)} {V : Ty pqAtomicSig}
    (tblE : Expr pqAtomicOps Γ (avlTy (_root_.ReductionDsl.B 192) V))
    (keyE : Expr pqAtomicOps Γ (_root_.ReductionDsl.B 192)) (ρ : Env Γ) :
    (avlSearchB192C (I := I) cap tblE keyE).eval ρ =
      (avlSearchB192C (I := I) cap (.var .zero) (.var (.succ .zero))).eval
        (.cons (tblE.eval ρ) (.cons (keyE.eval ρ) .nil)) := by
  simp only [avlSearchB192C, Comp.eval, Expr.eval, pure_bind, Env.get,
    Expr.v0, Expr.v1, Expr.v2, avlRootE, avlShapeE, avlKvE, aop]

private theorem avlSearchPair32C_eval_nil {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : ℕ) {Γ : List (Ty pqAtomicSig)} {V : Ty pqAtomicSig}
    (tblE : Expr pqAtomicOps Γ (avlTy (.prod (_root_.ReductionDsl.B 32) (_root_.ReductionDsl.B 32)) V))
    (keyE : Expr pqAtomicOps Γ (.prod (_root_.ReductionDsl.B 32) (_root_.ReductionDsl.B 32))) (ρ : Env Γ) :
    (avlSearchPair32C (I := I) cap tblE keyE).eval ρ =
      (avlSearchPair32C (I := I) cap (.var .zero) (.var (.succ .zero))).eval
        (.cons (tblE.eval ρ) (.cons (keyE.eval ρ) .nil)) := by
  simp only [avlSearchPair32C, Comp.eval, Expr.eval, pure_bind, Env.get,
    Expr.v0, Expr.v1, Expr.v2, avlRootE, avlShapeE, avlKvE, aop, orBoolE]

private theorem avlSearchB192C_eval_congr {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : ℕ) {Γ₁ Γ₂ : List (Ty pqAtomicSig)} {V : Ty pqAtomicSig}
    {tbl₁ : Expr pqAtomicOps Γ₁ (avlTy (_root_.ReductionDsl.B 192) V)}
    {key₁ : Expr pqAtomicOps Γ₁ (_root_.ReductionDsl.B 192)} {ρ₁ : Env Γ₁}
    {tbl₂ : Expr pqAtomicOps Γ₂ (avlTy (_root_.ReductionDsl.B 192) V)}
    {key₂ : Expr pqAtomicOps Γ₂ (_root_.ReductionDsl.B 192)} {ρ₂ : Env Γ₂}
    (ht : tbl₁.eval ρ₁ = tbl₂.eval ρ₂) (hk : key₁.eval ρ₁ = key₂.eval ρ₂) :
    (avlSearchB192C (I := I) cap tbl₁ key₁).eval ρ₁ =
      (avlSearchB192C (I := I) cap tbl₂ key₂).eval ρ₂ := by
  rw [avlSearchB192C_eval_nil cap tbl₁ key₁ ρ₁, avlSearchB192C_eval_nil cap tbl₂ key₂ ρ₂, ht, hk]

private theorem avlSearchPair32C_eval_congr {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : ℕ) {Γ₁ Γ₂ : List (Ty pqAtomicSig)} {V : Ty pqAtomicSig}
    {tbl₁ : Expr pqAtomicOps Γ₁ (avlTy (.prod (_root_.ReductionDsl.B 32) (_root_.ReductionDsl.B 32)) V)}
    {key₁ : Expr pqAtomicOps Γ₁ (.prod (_root_.ReductionDsl.B 32) (_root_.ReductionDsl.B 32))} {ρ₁ : Env Γ₁}
    {tbl₂ : Expr pqAtomicOps Γ₂ (avlTy (.prod (_root_.ReductionDsl.B 32) (_root_.ReductionDsl.B 32)) V)}
    {key₂ : Expr pqAtomicOps Γ₂ (.prod (_root_.ReductionDsl.B 32) (_root_.ReductionDsl.B 32))} {ρ₂ : Env Γ₂}
    (ht : tbl₁.eval ρ₁ = tbl₂.eval ρ₂) (hk : key₁.eval ρ₁ = key₂.eval ρ₂) :
    (avlSearchPair32C (I := I) cap tbl₁ key₁).eval ρ₁ =
      (avlSearchPair32C (I := I) cap tbl₂ key₂).eval ρ₂ := by
  rw [avlSearchPair32C_eval_nil cap tbl₁ key₁ ρ₁, avlSearchPair32C_eval_nil cap tbl₂ key₂ ρ₂, ht, hk]

private theorem avlInsertAtPathC_eval_congr2 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : ℕ) {Γ₁ Γ₂ : List (Ty pqAtomicSig)} {K V : Ty pqAtomicSig}
    {tbl₁ : Expr pqAtomicOps Γ₁ (avlTy K V)} {path₁ : Expr pqAtomicOps Γ₁ _}
    {key₁ : Expr pqAtomicOps Γ₁ K} {val₁ : Expr pqAtomicOps Γ₁ V} {ρ₁ : Env Γ₁}
    {tbl₂ : Expr pqAtomicOps Γ₂ (avlTy K V)} {path₂ : Expr pqAtomicOps Γ₂ _}
    {key₂ : Expr pqAtomicOps Γ₂ K} {val₂ : Expr pqAtomicOps Γ₂ V} {ρ₂ : Env Γ₂}
    (ht : tbl₁.eval ρ₁ = tbl₂.eval ρ₂) (hp : path₁.eval ρ₁ = path₂.eval ρ₂)
    (hk : key₁.eval ρ₁ = key₂.eval ρ₂) (hv : val₁.eval ρ₁ = val₂.eval ρ₂) :
    (avlInsertAtPathC (I := I) cap tbl₁ path₁ key₁ val₁).eval ρ₁ =
      (avlInsertAtPathC (I := I) cap tbl₂ path₂ key₂ val₂).eval ρ₂ := by
  rw [avlInsertAtPathC_eval_congr cap tbl₁ path₁ key₁ val₁ ρ₁,
    avlInsertAtPathC_eval_congr cap tbl₂ path₂ key₂ val₂ ρ₂, ht, hp, hk, hv]

private theorem liftGdh1_eval_congr {a b : Ty pqSig} {Γ₁ Γ₂ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqGapDhIface [a] b)
    {e₁ : Expr pqAtomicOps Γ₁ (embedTy a)} {ρ₁ : Env Γ₁}
    {e₂ : Expr pqAtomicOps Γ₂ (embedTy a)} {ρ₂ : Env Γ₂}
    (he : e₁.eval ρ₁ = e₂.eval ρ₂) :
    (liftGdh1 c e₁).eval ρ₁ = (liftGdh1 c e₂).eval ρ₂ := by
  rw [liftGdh1_eval, liftGdh1_eval, he]

private theorem liftGdh0_eval_congr {b : Ty pqSig} {Γ₁ Γ₂ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqGapDhIface [] b) (ρ₁ : Env Γ₁) (ρ₂ : Env Γ₂) :
    (liftGdh0 c).eval ρ₁ = (liftGdh0 c).eval ρ₂ := by
  rw [liftGdh0_eval, liftGdh0_eval]

private theorem simPrependLogE_eval_congr {Γ₁ Γ₂ : List (Ty pqAtomicSig)}
    {s₁ : Expr pqAtomicOps Γ₁ (embedTy fgSimTy)} {e₁ : Expr pqAtomicOps Γ₁ (PB 192)} {ρ₁ : Env Γ₁}
    {s₂ : Expr pqAtomicOps Γ₂ (embedTy fgSimTy)} {e₂ : Expr pqAtomicOps Γ₂ (PB 192)} {ρ₂ : Env Γ₂}
    (hs : s₁.eval ρ₁ = s₂.eval ρ₂) (he : e₁.eval ρ₁ = e₂.eval ρ₂) :
    (simPrependLogE s₁ e₁).eval ρ₁ = (simPrependLogE s₂ e₂).eval ρ₂ := by
  dsimp only [simPrependLogE]; rw [liftExpr2_eval, liftExpr2_eval, hs, he]

private theorem simPrependRawAndLogE_eval_congr {Γ₁ Γ₂ : List (Ty pqAtomicSig)}
    {s₁ : Expr pqAtomicOps Γ₁ (embedTy fgSimTy)} {e₁ : Expr pqAtomicOps Γ₁ _} {ρ₁ : Env Γ₁}
    {s₂ : Expr pqAtomicOps Γ₂ (embedTy fgSimTy)} {e₂ : Expr pqAtomicOps Γ₂ _} {ρ₂ : Env Γ₂}
    (hs : s₁.eval ρ₁ = s₂.eval ρ₂) (he : e₁.eval ρ₁ = e₂.eval ρ₂) :
    (simPrependRawAndLogE s₁ e₁).eval ρ₁ = (simPrependRawAndLogE s₂ e₂).eval ρ₂ := by
  dsimp only [simPrependRawAndLogE]; rw [liftExpr2_eval, liftExpr2_eval, hs, he]

private theorem simPrependFgAndLogE_eval_congr {Γ₁ Γ₂ : List (Ty pqAtomicSig)}
    {s₁ : Expr pqAtomicOps Γ₁ (embedTy fgSimTy)} {e₁ : Expr pqAtomicOps Γ₁ _} {ρ₁ : Env Γ₁}
    {s₂ : Expr pqAtomicOps Γ₂ (embedTy fgSimTy)} {e₂ : Expr pqAtomicOps Γ₂ _} {ρ₂ : Env Γ₂}
    (hs : s₁.eval ρ₁ = s₂.eval ρ₂) (he : e₁.eval ρ₁ = e₂.eval ρ₂) :
    (simPrependFgAndLogE s₁ e₁).eval ρ₁ = (simPrependFgAndLogE s₂ e₂).eval ρ₂ := by
  dsimp only [simPrependFgAndLogE]; rw [liftExpr2_eval, liftExpr2_eval, hs, he]

private theorem simPrependRootE_eval_congr {Γ₁ Γ₂ : List (Ty pqAtomicSig)}
    {s₁ : Expr pqAtomicOps Γ₁ (embedTy fgSimTy)} {e₁ : Expr pqAtomicOps Γ₁ _} {ρ₁ : Env Γ₁}
    {s₂ : Expr pqAtomicOps Γ₂ (embedTy fgSimTy)} {e₂ : Expr pqAtomicOps Γ₂ _} {ρ₂ : Env Γ₂}
    (hs : s₁.eval ρ₁ = s₂.eval ρ₂) (he : e₁.eval ρ₁ = e₂.eval ρ₂) :
    (simPrependRootE s₁ e₁).eval ρ₁ = (simPrependRootE s₂ e₂).eval ρ₂ := by
  dsimp only [simPrependRootE]; rw [liftExpr2_eval, liftExpr2_eval, hs, he]

private theorem eval_bind_congr_at {Γ₁ Γ₂ : List (Ty pqAtomicSig)} {A B : Ty pqAtomicSig}
    {c₁ : Comp pqAtomicOps pqAuthSigAndDdhIface Γ₁ A} {c₂ : Comp pqAtomicOps pqAuthSigAndDdhIface Γ₂ A}
    {k₁ : Comp pqAtomicOps pqAuthSigAndDdhIface (A :: Γ₁) B} {k₂ : Comp pqAtomicOps pqAuthSigAndDdhIface (A :: Γ₂) B}
    {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    (hc : c₁.eval ρ₁ = c₂.eval ρ₂)
    (hk : ∀ a, k₁.eval (.cons a ρ₁) = k₂.eval (.cons a ρ₂)) :
    (Comp.bind c₁ k₁).eval ρ₁ = (Comp.bind c₂ k₂).eval ρ₂ := by
  simp only [Comp.eval, hc]; exact congrArg (_ >>= ·) (funext hk)

private theorem eval_bind_ret_congr_at {Γ₁ Γ₂ : List (Ty pqAtomicSig)} {A B : Ty pqAtomicSig}
    {e₁ : Expr pqAtomicOps Γ₁ A} {e₂ : Expr pqAtomicOps Γ₂ A}
    {k₁ : Comp pqAtomicOps pqAuthSigAndDdhIface (A :: Γ₁) B} {k₂ : Comp pqAtomicOps pqAuthSigAndDdhIface (A :: Γ₂) B}
    {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    (he : e₁.eval ρ₁ = e₂.eval ρ₂)
    (hk : ∀ a, k₁.eval (.cons a ρ₁) = k₂.eval (.cons a ρ₂)) :
    (Comp.bind (.ret e₁) k₁).eval ρ₁ = (Comp.bind (.ret e₂) k₂).eval ρ₂ := by
  simp only [Comp.eval, pure_bind, he]; exact hk _

private theorem eval_caseOpt_congr_at {Γ₁ Γ₂ : List (Ty pqAtomicSig)} {A B : Ty pqAtomicSig}
    {e₁ : Expr pqAtomicOps Γ₁ (.opt A)} {e₂ : Expr pqAtomicOps Γ₂ (.opt A)}
    {n₁ : Comp pqAtomicOps pqAuthSigAndDdhIface Γ₁ B} {n₂ : Comp pqAtomicOps pqAuthSigAndDdhIface Γ₂ B}
    {s₁ : Comp pqAtomicOps pqAuthSigAndDdhIface (A :: Γ₁) B} {s₂ : Comp pqAtomicOps pqAuthSigAndDdhIface (A :: Γ₂) B}
    {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    (he : e₁.eval ρ₁ = e₂.eval ρ₂)
    (hn : n₁.eval ρ₁ = n₂.eval ρ₂)
    (hs : ∀ a, s₁.eval (.cons a ρ₁) = s₂.eval (.cons a ρ₂)) :
    (Comp.caseOpt e₁ n₁ s₁).eval ρ₁ = (Comp.caseOpt e₂ n₂ s₂).eval ρ₂ := by
  simp only [Comp.eval, he]; cases e₂.eval ρ₂ with
  | none => exact hn
  | some a => exact hs a

attribute [local irreducible] avlSearchB192C avlSearchPair32C avlInsertAtPathC liftGdh1 liftGdh0
  simPrependLogE simPrependRawAndLogE simPrependFgAndLogE simPrependRootE in
private theorem fgCoreArm_roQuery_eval_congr (F : AuthKindFuels)
    {Γ₁ Γ₂ : List (Ty pqAtomicSig)}
    (simE₁ : Expr pqAtomicOps Γ₁ (embedTy fgSimTy)) (sigBE₁ : Expr pqAtomicOps Γ₁ .nat)
    (auxE₁ : Expr pqAtomicOps Γ₁ fgAuthShadowAuxTy) (secE₁ : Expr pqAtomicOps Γ₁ (PB 192))
    (ρ₁ : Env Γ₁)
    (simE₂ : Expr pqAtomicOps Γ₂ (embedTy fgSimTy)) (sigBE₂ : Expr pqAtomicOps Γ₂ .nat)
    (auxE₂ : Expr pqAtomicOps Γ₂ fgAuthShadowAuxTy) (secE₂ : Expr pqAtomicOps Γ₂ (PB 192))
    (ρ₂ : Env Γ₂)
    (hSim : simE₁.eval ρ₁ = simE₂.eval ρ₂) (hSigB : sigBE₁.eval ρ₁ = sigBE₂.eval ρ₂)
    (hAux : auxE₁.eval ρ₁ = auxE₂.eval ρ₂) (hSec : secE₁.eval ρ₁ = secE₂.eval ρ₂) :
    (fgCoreArm_roQuery F simE₁ sigBE₁ auxE₁ secE₁).eval ρ₁ =
      (fgCoreArm_roQuery F simE₂ sigBE₂ auxE₂ secE₂).eval ρ₂ := by
  dsimp only [fgCoreArm_roQuery]
  refine eval_bind_ret_congr_at (by simp only [Expr.eval, hSim, hSigB, hAux, hSec]) fun tup => ?_
  refine eval_bind_congr_at (liftGdh1_eval_congr _ rfl) fun pos? => ?_
  refine eval_caseOpt_congr_at rfl ?_ fun pos => ?_
  · refine eval_bind_congr_at (avlSearchB192C_eval_congr F.K_cap rfl rfl) fun sr => ?_
    refine eval_caseOpt_congr_at rfl ?_ fun dk => ?_
    · refine eval_bind_congr_at (liftGdh0_eval_congr _ _ _) fun dk => ?_
      refine eval_bind_congr_at (avlInsertAtPathC_eval_congr2 F.K_cap rfl rfl rfl rfl) fun tbl' => ?_
      dsimp only [Comp.eval, Expr.eval, aDrKeyAtomicE, fgAuxMkE, auxFgSessE, auxFgCtrE, auxFgRoAvlE,
        auxFgRootSessE, auxFgRootCtrE, auxFgRootRoAvlE, auxRawAvlE, Expr.v1, Expr.v4, Expr.v0, Env.get]
      exact congrArg pure (Prod.ext rfl (Prod.ext (Prod.ext (simPrependRawAndLogE_eval_congr rfl rfl) rfl) rfl))
    · dsimp only [Comp.eval, Expr.eval, aDrKeyAtomicE, Expr.v0, Expr.v3, Env.get]
      exact congrArg pure (Prod.ext rfl (Prod.ext (Prod.ext (simPrependLogE_eval_congr rfl rfl) rfl) rfl))
  · refine eval_bind_congr_at (avlSearchB192C_eval_congr F.K_cap rfl rfl) fun sr => ?_
    refine eval_bind_congr_at (liftGdh1_eval_congr _ rfl) fun hit? => ?_
    refine eval_caseOpt_congr_at rfl ?_ fun hit => ?_
    · refine eval_caseOpt_congr_at rfl ?_ fun hit => ?_
      · refine eval_bind_congr_at (liftGdh0_eval_congr _ _ _) fun dk => ?_
        refine eval_bind_congr_at (avlInsertAtPathC_eval_congr2 F.K_cap rfl rfl rfl rfl) fun tbl' => ?_
        dsimp only [Comp.eval, Expr.eval, aDrKeyAtomicE, fgAuxMkE, auxFgSessE, auxFgCtrE, auxFgRoAvlE,
          auxFgRootSessE, auxFgRootCtrE, auxFgRootRoAvlE, auxRawAvlE, Expr.v1, Expr.v4, Expr.v0, Env.get]
        exact congrArg pure (Prod.ext rfl (Prod.ext (Prod.ext (simPrependFgAndLogE_eval_congr rfl rfl) rfl) rfl))
      · dsimp only [Comp.eval, Expr.eval, aDrKeyAtomicE, Expr.v0, Expr.v5, Env.get]
        exact congrArg pure (Prod.ext rfl (Prod.ext (Prod.ext (simPrependLogE_eval_congr rfl rfl) rfl) rfl))
    · dsimp only [Comp.eval, Expr.eval, aDrKeyAtomicE, Expr.v0, Expr.v5, Env.get]
      exact congrArg pure (Prod.ext rfl (Prod.ext (Prod.ext (simPrependLogE_eval_congr rfl rfl) rfl) rfl))

attribute [local irreducible] avlSearchB192C avlSearchPair32C avlInsertAtPathC liftGdh1 liftGdh0
  simPrependLogE simPrependRawAndLogE simPrependFgAndLogE simPrependRootE in
private theorem fgCoreArm_roRootQuery_eval_congr (F : AuthKindFuels)
    {Γ₁ Γ₂ : List (Ty pqAtomicSig)}
    (simE₁ : Expr pqAtomicOps Γ₁ (embedTy fgSimTy)) (sigBE₁ : Expr pqAtomicOps Γ₁ .nat)
    (auxE₁ : Expr pqAtomicOps Γ₁ fgAuthShadowAuxTy)
    (inpE₁ : Expr pqAtomicOps Γ₁ (.prod (PB 32) (PB 32))) (ρ₁ : Env Γ₁)
    (simE₂ : Expr pqAtomicOps Γ₂ (embedTy fgSimTy)) (sigBE₂ : Expr pqAtomicOps Γ₂ .nat)
    (auxE₂ : Expr pqAtomicOps Γ₂ fgAuthShadowAuxTy)
    (inpE₂ : Expr pqAtomicOps Γ₂ (.prod (PB 32) (PB 32))) (ρ₂ : Env Γ₂)
    (hSim : simE₁.eval ρ₁ = simE₂.eval ρ₂) (hSigB : sigBE₁.eval ρ₁ = sigBE₂.eval ρ₂)
    (hAux : auxE₁.eval ρ₁ = auxE₂.eval ρ₂) (hInp : inpE₁.eval ρ₁ = inpE₂.eval ρ₂) :
    (fgCoreArm_roRootQuery F simE₁ sigBE₁ auxE₁ inpE₁).eval ρ₁ =
      (fgCoreArm_roRootQuery F simE₂ sigBE₂ auxE₂ inpE₂).eval ρ₂ := by
  dsimp only [fgCoreArm_roRootQuery]
  refine eval_bind_ret_congr_at (by simp only [Expr.eval, Expr.v0, Env.get, hSim, hSigB, hAux, hInp]) fun tup => ?_
  refine eval_bind_congr_at (liftGdh1_eval_congr _ rfl) fun pos => ?_
  refine eval_bind_congr_at (avlSearchPair32C_eval_congr F.K_cap rfl rfl) fun sr => ?_
  refine eval_bind_congr_at (liftGdh1_eval_congr _ rfl) fun hit? => ?_
  refine eval_caseOpt_congr_at rfl ?_ (fun _ => rfl)
  refine eval_caseOpt_congr_at rfl ?_ (fun _ => rfl)
  refine eval_bind_congr_at (liftGdh0_eval_congr _ _ _) fun pair64 => ?_
  refine eval_bind_congr_at (avlInsertAtPathC_eval_congr2 F.K_cap rfl rfl rfl rfl) fun tbl' => ?_
  dsimp only [Comp.eval, Expr.eval, aRootKdfAtomicE, fgAuxMkE, auxFgSessE, auxFgCtrE, auxFgRoAvlE,
    auxFgRootSessE, auxFgRootCtrE, auxFgRootRoAvlE, auxRawAvlE, Expr.v1, Expr.v4, Expr.v5, Expr.v0, Env.get]
  exact congrArg pure (Prod.ext rfl (Prod.ext (Prod.ext (simPrependRootE_eval_congr rfl rfl) rfl) rfl))

attribute [local irreducible] liftGdh1 in
private theorem fgCoreArm_send_eval_congr (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ₁ Γ₂ : List (Ty pqAtomicSig)}
    (paE₁ : Expr pqAtomicOps Γ₁ (embedTy a1gParams2Ty))
    (simE₁ : Expr pqAtomicOps Γ₁ (embedTy fgSimTy)) (sigBE₁ : Expr pqAtomicOps Γ₁ .nat)
    (auxE₁ : Expr pqAtomicOps Γ₁ fgAuthShadowAuxTy) (xE₁ : Expr pqAtomicOps Γ₁ authSendQAtomicTy)
    (ρ₁ : Env Γ₁)
    (paE₂ : Expr pqAtomicOps Γ₂ (embedTy a1gParams2Ty))
    (simE₂ : Expr pqAtomicOps Γ₂ (embedTy fgSimTy)) (sigBE₂ : Expr pqAtomicOps Γ₂ .nat)
    (auxE₂ : Expr pqAtomicOps Γ₂ fgAuthShadowAuxTy) (xE₂ : Expr pqAtomicOps Γ₂ authSendQAtomicTy)
    (ρ₂ : Env Γ₂)
    (hPa : paE₁.eval ρ₁ = paE₂.eval ρ₂) (hSim : simE₁.eval ρ₁ = simE₂.eval ρ₂)
    (hSigB : sigBE₁.eval ρ₁ = sigBE₂.eval ρ₂) (hAux : auxE₁.eval ρ₁ = auxE₂.eval ρ₂)
    (hX : xE₁.eval ρ₁ = xE₂.eval ρ₂) :
    (fgCoreArm_send S F opk paE₁ simE₁ sigBE₁ auxE₁ xE₁).eval ρ₁ =
      (fgCoreArm_send S F opk paE₂ simE₂ sigBE₂ auxE₂ xE₂).eval ρ₂ := by
  dsimp only [fgCoreArm_send]
  rw [Comp.eval, Comp.eval, Comp.eval, Comp.eval, pure_bind, pure_bind]
  have h1 : (Expr.pair sigBE₁ auxE₁).eval ρ₁ = (Expr.pair sigBE₂ auxE₂).eval ρ₂ := by
    simp only [Expr.eval, hSigB, hAux]
  rw [h1]
  rw [Comp.eval, Comp.eval]
  refine congrArg₂ Bind.bind (liftGdh1_eval_congr _ (by
    simp only [Expr.eval, exprRename_succ_eval, auxSessSliceE,
      auxFgSessE, auxFgCtrE, auxFgRootSessE, auxFgRootCtrE,
      Expr.v0, Env.get, hPa, hSim, hX])) (funext fun _ => rfl)

attribute [local irreducible] liftGdh1 in
private theorem fgCoreArm_recv_eval_congr (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ₁ Γ₂ : List (Ty pqAtomicSig)}
    (simE₁ : Expr pqAtomicOps Γ₁ (embedTy fgSimTy)) (sigBE₁ : Expr pqAtomicOps Γ₁ .nat)
    (auxE₁ : Expr pqAtomicOps Γ₁ fgAuthShadowAuxTy) (xE₁ : Expr pqAtomicOps Γ₁ authRecvQAtomicTy)
    (ρ₁ : Env Γ₁)
    (simE₂ : Expr pqAtomicOps Γ₂ (embedTy fgSimTy)) (sigBE₂ : Expr pqAtomicOps Γ₂ .nat)
    (auxE₂ : Expr pqAtomicOps Γ₂ fgAuthShadowAuxTy) (xE₂ : Expr pqAtomicOps Γ₂ authRecvQAtomicTy)
    (ρ₂ : Env Γ₂)
    (hSim : simE₁.eval ρ₁ = simE₂.eval ρ₂) (hSigB : sigBE₁.eval ρ₁ = sigBE₂.eval ρ₂)
    (hAux : auxE₁.eval ρ₁ = auxE₂.eval ρ₂) (hX : xE₁.eval ρ₁ = xE₂.eval ρ₂) :
    (fgCoreArm_recv S F opk simE₁ sigBE₁ auxE₁ xE₁).eval ρ₁ =
      (fgCoreArm_recv S F opk simE₂ sigBE₂ auxE₂ xE₂).eval ρ₂ := by
  dsimp only [fgCoreArm_recv]
  rw [Comp.eval, Comp.eval, Comp.eval, Comp.eval, pure_bind, pure_bind]
  have h1 : (Expr.pair sigBE₁ auxE₁).eval ρ₁ = (Expr.pair sigBE₂ auxE₂).eval ρ₂ := by
    simp only [Expr.eval, hSigB, hAux]
  rw [h1]
  rw [Comp.eval, Comp.eval]
  refine congrArg₂ Bind.bind (liftGdh1_eval_congr _ (by
    simp only [Expr.eval, exprRename_succ_eval, auxSessSliceE,
      auxFgSessE, auxFgCtrE, auxFgRootSessE, auxFgRootCtrE,
      Expr.v0, Env.get, hSim, hX])) (funext fun _ => rfl)

private theorem a1gWrapCoreArm_sim (S : Setup) (b : QueryBudget)
    {Payload : Type} {X : Ty pqAtomicSig}
    {mkQ : Payload → AuthQuery S}
    {armEvalNew : (embedTy a1gParams2Ty).denote → (embedTy fgSimTy).denote → ℕ →
      fgAuthShadowAuxTy.denote → Payload → OracleComp AuthSigDdhSpec fgCoreOutTy.denote}
    (hArm : FgArmSim S b mkQ armEvalNew)
    (core : Comp pqAtomicOps pqAuthSigAndDdhIface [X, a1g2ShadowStTy, authQueryAtomicTy] fgCoreOutTy)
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
  have hOld :
      (gdhOldAtomicProg S b).handle.eval
        (.cons (forgetGdh s') (.cons ((authCodec S).qenc (mkQ x)) .nil)) =
      embedVal (.prod authRespTy a1g2StTy) <$>
        (a1g2HandleDsl S b.q_total).eval
          (.cons (projVal a1g2StTy s'.1)
            (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc (mkQ x)) .nil)) := by
    dsimp only [gdhOldAtomicProg, liftAuth1Stage, fgAuth1KeyGapDhProg]
    rw [hs1]
    exact liftAuthHandle_eval tlAuthSigDdh S (fun _ => rfl) (a1g2HandleDsl S b.q_total)
      (projVal a1g2StTy s'.1) (mkQ x)
  rw [hOld]
  dsimp only [a1g2HandleDsl]
  rw [a1gStep2C_eval_split S b]
  have hGet0 :
      ((Env.cons (projVal a1g2StTy s'.1)
        (Env.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc (mkQ x)) Env.nil) :
          Env [a1g2StTy, authQueryTy]).get Var.zero) = projVal a1g2StTy s'.1 := rfl
  have hGet1 :
      ((Env.cons (projVal a1g2StTy s'.1)
        (Env.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc (mkQ x)) Env.nil) :
          Env [a1g2StTy, authQueryTy]).get Var.zero.succ) =
        (_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc (mkQ x) := rfl
  have hProjPa : (projVal a1g2StTy s'.1).1.1 = projVal a1gParams2Ty s'.1.1.1 := rfl
  have hProjSim : (projVal a1g2StTy s'.1).1.2 = projVal fgSimTy s'.1.1.2 := rfl
  have hProjSigB : (projVal a1g2StTy s'.1).2 = s'.1.2 := rfl
  have hGuardEq :
      (a1gHaltGuard2E (AuthKindFuels.ofBudget S b).K_on
        (.fst (.fst (.fst (.v1 : Expr pqAtomicOps [X, a1g2ShadowStTy, authQueryAtomicTy] a1g2ShadowStTy))))
        (.snd (.fst (.fst .v1)))).eval
          (.cons xVal (.cons s' (.cons ((authCodec S).qenc (mkQ x)) .nil))) =
      (legHaltGuardE b.q_total).eval
        (.cons (projVal a1gParams2Ty s'.1.1.1) (.cons (projVal fgSimTy s'.1.1.2) .nil)) :=
    a1gHaltGuard2E_eval_eq S b _ _ ρ hInv
  dsimp only [Ext.wk, Var.vz, Var.vs, a1gWrapCoreArm]
  simp only [hGet0, hGet1, hProjPa, hProjSim, hProjSigB, Comp.eval, hGuardEq]
  split
  · refine ⟨?_, ?_⟩
    · simp only [Expr.eval, Expr.v1, Env.get, aNoneAtomicE, aNone, map_pure, Prod.map, id]
      rw [hs1]; rfl
    · intro p hp
      simp only [Expr.eval, Expr.v1, Env.get, support_pure, Set.mem_singleton_iff] at hp
      subst hp
      exact hInv.bump_unchanged (mkQ x) hroom
  · let ρ₁ : Env (Ty.prod a1g2ShadowStTy .unit :: [X, a1g2ShadowStTy, authQueryAtomicTy]) :=
      .cons (s', ()) ρ
    have hRen :
        (compRename Var.succ core).eval ρ₁ =
          armEvalNew s'.1.1.1 s'.1.1.2 s'.1.2 s'.2 x := by
      rw [compRename_eval core Var.succ ρ ρ₁ (fun _ => rfl)]
      exact hCore
    obtain ⟨hMapArm, hSupArm⟩ := hArm c s'.1.1.1 s'.1.1.2 s'.1.2 s'.2 x hc hroom hInv
    change Prod.map id forgetGdh <$>
        ((compRename Var.succ core).eval ρ₁ >>= fun r =>
          pure (r.1, ((s'.1.1.1, r.2.1.1), r.2.1.2), r.2.2)) = _ ∧
      ∀ p ∈ support ((compRename Var.succ core).eval ρ₁ >>= fun r =>
        pure (r.1, ((s'.1.1.1, r.2.1.1), r.2.1.2), r.2.2)), _
    rw [hRen]
    refine ⟨?_, ?_⟩
    · have hFactor :
          (Prod.map id forgetGdh <$>
            (armEvalNew s'.1.1.1 s'.1.1.2 s'.1.2 s'.2 x >>= fun r =>
              pure (r.1, ((s'.1.1.1, r.2.1.1), r.2.1.2), r.2.2))) =
          (fun q => (q.1, ((s'.1.1.1, q.2.1), q.2.2))) <$>
            (Prod.map id Prod.fst <$> armEvalNew s'.1.1.1 s'.1.1.2 s'.1.2 s'.2 x) := by
        simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply,
          Prod.map, id, forgetGdh]
      rw [hFactor, hMapArm, legacyCoreArmEval_eq_map]
      erw [Functor.map_map, Functor.map_map]
      congr 1; funext out
      have hpa : embedVal a1gParams2Ty (projVal a1gParams2Ty s'.1.1.1) = s'.1.1.1 :=
        embedVal_projVal a1gParams2Ty s'.1.1.1
      exact congrArg (fun p => (embedVal authRespTy out.1, ((p, embedVal fgSimTy out.2.1), out.2.2)))
        hpa.symm
    · intro p hp
      rw [mem_support_bind_iff] at hp
      rcases hp with ⟨out, hout, hp⟩
      rw [support_pure, Set.mem_singleton_iff] at hp
      subst hp
      exact hSupArm out hout

private theorem dispatchAuthQ_eval_match {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {S : Setup} {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    (qE : Expr pqAtomicOps Γ authQueryAtomicTy) (ρ : Env Γ) (t : AuthQuery S)
    (hQ : qE.eval ρ = (authCodec S).qenc t)
    (armInitPrin armCorrupt : Comp pqAtomicOps I (.nat :: Γ) out)
    (armGenSpk : Comp pqAtomicOps I (.prod .nat .nat :: Γ) out)
    (armGenOpk : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: Γ) out)
    (armSendOpk armSendNoOpk : Comp pqAtomicOps I (authSendQAtomicTy :: Γ) out)
    (armRecvOpk armRecvNoOpk : Comp pqAtomicOps I (authRecvQAtomicTy :: Γ) out)
    (armRo : Comp pqAtomicOps I (PB 192 :: Γ) out)
    (armRoRoot : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: Γ) out)
    (armRevealDh : Comp pqAtomicOps I (.unit :: Γ) out)
    (armRegister : Comp pqAtomicOps I (PB 32 :: Γ) out) :
    (dispatchAuthQ qE armInitPrin armCorrupt armGenSpk armGenOpk
      armSendOpk armSendNoOpk armRecvOpk armRecvNoOpk
      armRo armRoRoot armRevealDh armRegister).eval ρ =
    match t with
    | .initPrin u => armInitPrin.eval (.cons u.val ρ)
    | .corruptIK u => armCorrupt.eval (.cons u.val ρ)
    | .genSPK u j => armGenSpk.eval (.cons (u.val, j.val) ρ)
    | .genOPK u j o => armGenOpk.eval (.cons (u.val, (j.val, o.val)) ρ)
    | .sendOPK u i bu m0 m1 =>
        armSendOpk.eval (.cons (u.val, (i.val, (bundleV (ℓ := 0) (Pt := Empty) bu, (m0, m1)))) ρ)
    | .sendNoOPK u i bu m0 m1 =>
        armSendNoOpk.eval (.cons (u.val, (i.val, (bundleV (ℓ := 0) (Pt := Empty) bu, (m0, m1)))) ρ)
    | .recvOPK k j o msg => armRecvOpk.eval (.cons (k.val, (j.val, (o.val, preKeyMsgV msg))) ρ)
    | .recvNoOPK k j n msg => armRecvNoOpk.eval (.cons (k.val, (j.val, (n.val, preKeyMsgV msg))) ρ)
    | .roQuery sec => armRo.eval (.cons sec ρ)
    | .roRootQuery rk dh => armRoRoot.eval (.cons (rk, dh) ρ)
    | .revealDhSecrets => armRevealDh.eval (.cons () ρ)
    | .registerKey sk => armRegister.eval (.cons sk ρ) := by
  rw [dispatchAuthQ_eval_qenc qE ρ t hQ]
  cases t <;> rfl

attribute [local irreducible] a1gArm_initPrin a1gArm_corrupt a1gArm_genSPK a1gArm_genOPK
  a1gArm_send a1gArm_recv a1gArm_roQuery a1gArm_roRootQuery a1gArm_revealDh a1gArm_registerKey in
private theorem a1g2KindProg_handle_eval_match (S : Setup) (b : QueryBudget)
    (s' : a1g2ShadowStTy.denote) (t : AuthQuery S) :
    let F := AuthKindFuels.ofBudget S b
    let ρ : Env [a1g2ShadowStTy, authQueryAtomicTy] := .cons s' (.cons ((authCodec S).qenc t) .nil)
    (a1g2KindProg S b).handle.eval (.cons (t := (a1g2KindProg S b).σ) s' (.cons ((authCodec S).qenc t) .nil)) =
      match t with
      | .initPrin u => (a1gArm_initPrin F).eval (.cons u.val ρ)
      | .corruptIK u => (a1gArm_corrupt F).eval (.cons u.val ρ)
      | .genSPK u j => (a1gArm_genSPK F).eval (.cons (u.val, j.val) ρ)
      | .genOPK u j o => (a1gArm_genOPK F).eval (.cons (u.val, (j.val, o.val)) ρ)
      | .sendOPK u i bu m0 m1 =>
          (a1gArm_send S F true).eval (.cons (u.val, (i.val, (bundleV (ℓ := 0) (Pt := Empty) bu, (m0, m1)))) ρ)
      | .sendNoOPK u i bu m0 m1 =>
          (a1gArm_send S F false).eval (.cons (u.val, (i.val, (bundleV (ℓ := 0) (Pt := Empty) bu, (m0, m1)))) ρ)
      | .recvOPK k j o msg => (a1gArm_recv S F true).eval (.cons (k.val, (j.val, (o.val, preKeyMsgV msg))) ρ)
      | .recvNoOPK k j n msg => (a1gArm_recv S F false).eval (.cons (k.val, (j.val, (n.val, preKeyMsgV msg))) ρ)
      | .roQuery sec => (a1gArm_roQuery F).eval (.cons sec ρ)
      | .roRootQuery rk dh => (a1gArm_roRootQuery F).eval (.cons (rk, dh) ρ)
      | .revealDhSecrets => (a1gArm_revealDh F).eval (.cons () ρ)
      | .registerKey sk => (a1gArm_registerKey F).eval (.cons sk ρ) := by
  dsimp only [a1g2KindProg, a1g2KindHandle]
  exact (dispatchAuthQ_eval_match .v1 (.cons s' (.cons ((authCodec S).qenc t) .nil)) t rfl
    (a1gArm_initPrin (AuthKindFuels.ofBudget S b))
    (a1gArm_corrupt (AuthKindFuels.ofBudget S b))
    (a1gArm_genSPK (AuthKindFuels.ofBudget S b))
    (a1gArm_genOPK (AuthKindFuels.ofBudget S b))
    (a1gArm_send S (AuthKindFuels.ofBudget S b) true)
    (a1gArm_send S (AuthKindFuels.ofBudget S b) false)
    (a1gArm_recv S (AuthKindFuels.ofBudget S b) true)
    (a1gArm_recv S (AuthKindFuels.ofBudget S b) false)
    (a1gArm_roQuery (AuthKindFuels.ofBudget S b))
    (a1gArm_roRootQuery (AuthKindFuels.ofBudget S b))
    (a1gArm_revealDh (AuthKindFuels.ofBudget S b))
    (a1gArm_registerKey (AuthKindFuels.ofBudget S b))).trans (by cases t <;> rfl)

private theorem a1g2KindHandle_step_of_arms (S : Setup) (b : QueryBudget)
    (hArms : AllFgArmsSim S b)
    (c : Fin 4 → ℕ) (s' : a1g2ShadowStTy.denote) (t : AuthQuery S)
    (hc : ∀ j, c j ≤ authSimBounds b j)
    (hroom : ∀ j, authSimPred S j t → c j + 1 ≤ authSimBounds b j)
    (hInv : GdhAuthInv S b c s') :
    Prod.map id forgetGdh <$>
        (a1g2KindProg S b).handle.eval (.cons s' (.cons ((authCodec S).qenc t) .nil)) =
      (gdhOldAtomicProg S b).handle.eval
        (.cons (forgetGdh s') (.cons ((authCodec S).qenc t) .nil)) ∧
    ∀ p ∈ support ((a1g2KindProg S b).handle.eval (.cons s' (.cons ((authCodec S).qenc t) .nil))),
      GdhAuthInv S b (bumpPred (authSimPred S) c t) p.2 := by
  rw [a1g2KindProg_handle_eval_match S b s' t]
  cases t with
  | initPrin u =>
    dsimp only [a1gArm_initPrin]
    refine a1gWrapCoreArm_sim (X := .nat) S b hArms.initPrin _ c s' u u.val (.initPrin u) rfl hc hroom hInv ?_
    simp only [fgCoreArm_initPrin, armEval_initPrin, Comp.eval, Expr.eval, pure_bind, Env.get, Expr.v0, Expr.v1,
        exprRename_succ_eval, liftGdh1_eval]
  | corruptIK u =>
    dsimp only [a1gArm_corrupt]
    refine a1gWrapCoreArm_sim (X := .nat) S b hArms.corruptIK _ c s' u u.val (.corruptIK u) rfl hc hroom hInv ?_
    simp only [fgCoreArm_corrupt, armEval_corruptIK, Comp.eval, Expr.eval, pure_bind, Env.get, Expr.v0, Expr.v1,
        exprRename_succ_eval, liftGdh1_eval]
  | genSPK u j =>
    dsimp only [a1gArm_genSPK]
    refine a1gWrapCoreArm_sim (X := .prod .nat .nat) S b hArms.genSPK _ c s' (u, j) (u.val,
        j.val) (.genSPK u j) rfl hc hroom hInv ?_
    simp only [fgCoreArm_genSPK, armEval_genSPK, Comp.eval, Expr.eval, pure_bind, Env.get, Expr.v0, Expr.v1,
        exprRename_succ_eval, liftCs1_eval]
  | genOPK u j o =>
    dsimp only [a1gArm_genOPK]
    refine a1gWrapCoreArm_sim (X := .prod .nat (.prod .nat .nat)) S b hArms.genOPK _ c s' (u, j, o) (u.val, (j.val,
        o.val)) (.genOPK u j o) rfl hc hroom hInv ?_
    simp only [fgCoreArm_genOPK, armEval_genOPK, Comp.eval, Expr.eval, pure_bind, Env.get, Expr.v0, Expr.v1,
        exprRename_succ_eval, liftGdh1_eval]
  | sendOPK u i bu m0 m1 =>
    dsimp only [a1gArm_send]
    refine a1gWrapCoreArm_sim (X := authSendQAtomicTy) S b hArms.sendOPK _ c s' (u, i, bu, m0, m1)
      (u.val, (i.val, (bundleV (ℓ := 0) (Pt := Empty) bu, (m0, m1)))) (.sendOPK u i bu m0 m1) rfl hc hroom hInv ?_
    dsimp only [armEval_sendOPK]
    exact fgCoreArm_send_eval_congr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl
  | sendNoOPK u i bu m0 m1 =>
    dsimp only [a1gArm_send]
    refine a1gWrapCoreArm_sim (X := authSendQAtomicTy) S b hArms.sendNoOPK _ c s' (u, i, bu, m0, m1)
      (u.val, (i.val, (bundleV (ℓ := 0) (Pt := Empty) bu, (m0, m1)))) (.sendNoOPK u i bu m0 m1) rfl hc hroom hInv ?_
    dsimp only [armEval_sendNoOPK]
    exact fgCoreArm_send_eval_congr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl
  | recvOPK k j o msg =>
    dsimp only [a1gArm_recv]
    refine a1gWrapCoreArm_sim (X := authRecvQAtomicTy) S b hArms.recvOPK _ c s' (k, j, o, msg)
      (k.val, (j.val, (o.val, preKeyMsgV msg))) (.recvOPK k j o msg) rfl hc hroom hInv ?_
    dsimp only [armEval_recvOPK]
    exact fgCoreArm_recv_eval_congr _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl
  | recvNoOPK k j n msg =>
    dsimp only [a1gArm_recv]
    refine a1gWrapCoreArm_sim (X := authRecvQAtomicTy) S b hArms.recvNoOPK _ c s' (k, j, n, msg)
      (k.val, (j.val, (n.val, preKeyMsgV msg))) (.recvNoOPK k j n msg) rfl hc hroom hInv ?_
    dsimp only [armEval_recvNoOPK]
    exact fgCoreArm_recv_eval_congr _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl
  | roQuery sec =>
    dsimp only [a1gArm_roQuery]
    refine a1gWrapCoreArm_sim (X := PB 192) S b hArms.roQuery _ c s' sec sec (.roQuery sec) rfl hc hroom hInv ?_
    dsimp only [armEval_roQuery]
    exact fgCoreArm_roQuery_eval_congr _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl
  | roRootQuery rk dh =>
    dsimp only [a1gArm_roRootQuery]
    refine a1gWrapCoreArm_sim (X := .prod (PB 32) (PB 32)) S b hArms.roRootQuery _ c s' (rk, dh) (rk, dh)
      (.roRootQuery rk dh) rfl hc hroom hInv ?_
    dsimp only [armEval_roRootQuery]
    exact fgCoreArm_roRootQuery_eval_congr _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl
  | revealDhSecrets =>
    dsimp only [a1gArm_revealDh]
    exact a1gWrapCoreArm_sim (X := .unit) S b hArms.revealDhSecrets _ c s' () () .revealDhSecrets rfl hc hroom hInv rfl
  | registerKey sk =>
    dsimp only [a1gArm_registerKey]
    refine a1gWrapCoreArm_sim (X := PB 32) S b hArms.registerKey _ c s' sk sk (.registerKey sk) rfl hc hroom hInv ?_
    simp only [fgCoreArm_registerKey, armEval_registerKey, Comp.eval, Expr.eval, pure_bind, Env.get, Expr.v0, Expr.v1,
        exprRename_succ_eval, liftGdh1_eval]

private theorem a1sIsFrozenE_eval_eq {Γ : List (Ty pqAtomicSig)}
    (sLegE : Expr pqAtomicOps Γ (embedTy a1sStTy)) (ρ : Env Γ) :
    (a1sIsFrozenE sLegE).eval ρ =
      (isSomeE (a1sFg (.var .vz))).eval (.cons (projVal a1sStTy (sLegE.eval ρ)) .nil) := by
  dsimp only [a1sIsFrozenE]
  rw [liftExpr1_eval]; rfl

private theorem a1sIsFrozenE_false_imp_none {Γ : List (Ty pqAtomicSig)}
    (sLegE : Expr pqAtomicOps Γ (embedTy a1sStTy)) (ρ : Env Γ)
    (s1 : (embedTy a1sStTy).denote) (hs : sLegE.eval ρ = s1)
    (hFalse : (a1sIsFrozenE sLegE).eval ρ = false) :
    s1.2.2.2 = none := by
  rw [a1sIsFrozenE_eval_eq, hs] at hFalse
  rcases s1 with ⟨g, tp, tpk, fg⟩
  cases fg with
  | none => rfl
  | some fv =>
    have hTrue : (isSomeE (a1sFg (.var .vz))).eval
        (.cons (projVal a1sStTy (g, tp, tpk, some fv)) .nil) = true := rfl
    rw [hTrue] at hFalse
    cases hFalse

private theorem a1sPutSimSigBE_eval_eq {Γ : List (Ty pqAtomicSig)}
    (sLegE : Expr pqAtomicOps Γ (embedTy a1sStTy))
    (simSigBE : Expr pqAtomicOps Γ (.prod (embedTy fgSimTy) .nat)) (ρ : Env Γ) :
    (a1sPutSimSigBE sLegE simSigBE).eval ρ =
      embedVal a1sStTy
        ((((projVal a1sStTy (sLegE.eval ρ)).1.1.1, projVal fgSimTy (simSigBE.eval ρ).1),
          (simSigBE.eval ρ).2),
          (projVal a1sStTy (sLegE.eval ρ)).2) := by
  dsimp only [a1sPutSimSigBE]
  rw [liftExpr2_eval]
  rfl

private theorem a1sDelegateCoreArm_sim (S : Setup) (b : QueryBudget)
    {Payload : Type} {Γ : List (Ty pqAtomicSig)} {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    {mkQ : Payload → AuthQuery S}
    {armEvalNew : (embedTy a1gParams2Ty).denote → (embedTy fgSimTy).denote → ℕ →
      fgAuthShadowAuxTy.denote → Payload → OracleComp AuthSigDdhSpec fgCoreOutTy.denote}
    (hArm : FgArmSim S b mkQ armEvalNew)
    (stE : Expr pqAtomicOps Γ a1s2ShadowStTy)
    (core : Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy)
    (ρ : Env Γ) (env : Env Δ)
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
    dsimp only [a1sCaseAPa2, a1sTpk, a1sTp, v, Var.vz, Ext.wk]
    simp only [Expr.eval, Env.get, hst, hsLeg]
  have hInvSim : FgSimShadowInv S b c ((a1sSimAtomicE (.fst stE)).eval ρ) s'.2 := by
    have hSimEval : (a1sSimAtomicE (.fst stE)).eval ρ = s'.1.1.1.2 := by
      simp only [a1sSimAtomicE, Expr.eval, hst]
    rw [hSimEval]; exact hInv
  have hGuardEq0 :
      (a1gHaltGuard2E (AuthKindFuels.ofBudget S b).K_on
        (a1sCaseAPa2AtomicE (.fst stE)) (a1sSimAtomicE (.fst stE))).eval ρ =
      (legHaltGuardE b.q_total).eval
        (.cons (projVal a1gParams2Ty ((a1sCaseAPa2AtomicE (.fst stE)).eval ρ))
          (.cons (projVal fgSimTy s'.1.1.1.2) .nil)) := by
    have hSimEval : (a1sSimAtomicE (.fst stE)).eval ρ = s'.1.1.1.2 := by
      simp only [a1sSimAtomicE, Expr.eval, hst]
    simpa only [hSimEval] using
      a1gHaltGuard2E_eval_eq S b (a1sCaseAPa2AtomicE (.fst stE)) (a1sSimAtomicE (.fst stE)) ρ hInvSim
  dsimp only [a1sDelegateCoreArm]
  generalize hPaVal : (a1sCaseAPa2AtomicE (.fst stE)).eval ρ = paVal at hPaProj0 hGuardEq0 hCore
  let g2Val : a1g2StTy.denote :=
    ((projVal a1gParams2Ty paVal, projVal fgSimTy s'.1.1.1.2), s'.1.1.2)
  have hLetG2 :
      (Expr.pair (.pair (a1sCaseAPa2 (a1sTpk (v s)) (a1sTp (v s))) (.snd (.fst (a1sG (v s)))))
        (.snd (a1sG (v s)))).eval env = g2Val := by
    have h1 : (a1sCaseAPa2 (a1sTpk (v s)) (a1sTp (v s))).eval env = projVal a1gParams2Ty paVal :=
      hPaProj0.symm
    have h2 : (Expr.snd (.fst (a1sG (v s)))).eval env = projVal fgSimTy s'.1.1.1.2 := by
      dsimp only [a1sG, v, Ext.wk]; simp only [Expr.eval, hsLeg]; rfl
    have h3 : (Expr.snd (a1sG (v s))).eval env = s'.1.1.2 := by
      dsimp only [a1sG, v, Ext.wk]; simp only [Expr.eval, hsLeg]; rfl
    exact Prod.ext (Prod.ext h1 h2) h3
  have hDelRhs :
      (a1sDelegate2C S b.q_total (Δ := Δ) s qv).eval env =
        (a1gStep2C S b.q_total (Δ := a1g2StTy :: Δ)
          (.zero : Var (a1g2StTy :: Δ) a1g2StTy) qv).eval (.cons g2Val env) >>= fun r =>
          pure (r.1,
            ((((projVal a1sStTy s'.1).1.1.1, r.2.1.2), r.2.2), (projVal a1sStTy s'.1).2)) := by
    dsimp only [a1sDelegate2C, letV, Comp.letC, bindV]
    simp only [Comp.eval, hLetG2, pure_bind]
    exact bind_congr fun r => by
      simp only [v, Ext.wk, Expr.eval, Env.get, hsLeg]
  rw [hDelRhs, a1gStep2C_eval_split S b (.zero : Var (a1g2StTy :: Δ) a1g2StTy) qv (.cons g2Val env)]
  have hGetG2 : (Env.cons g2Val env).get (Ext.wk (.zero : Var (a1g2StTy :: Δ) a1g2StTy)) = g2Val := rfl
  have hGetQv : (Env.cons g2Val env).get (Ext.wk (Δ := a1g2StTy :: Δ) qv) =
      (_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc (mkQ x) := hqLeg
  simp only [hGetG2, hGetQv, Comp.eval, hGuardEq0]
  split
  · refine ⟨?_, ?_⟩
    · simp only [Expr.eval, aNoneAtomicE, aNone, hst, forgetSig, pure_bind, map_pure, Prod.map, id]
      have hs1 : embedVal a1sStTy (projVal a1sStTy s'.1) = s'.1 := embedVal_projVal a1sStTy s'.1
      exact congrArg pure (congrArg (Prod.mk (Sum.inl ())) hs1.symm)
    · intro p hp
      simp only [Expr.eval, hst, support_pure, Set.mem_singleton_iff] at hp
      subst hp
      exact hInv.bump_unchanged (mkQ x) hroom
  · let ρ₁ : Env (Ty.prod a1s2ShadowStTy .unit :: Γ) := .cons (s', ()) ρ
    have hRen :
        (compRename Var.succ core).eval ρ₁ =
          armEvalNew paVal s'.1.1.1.2 s'.1.1.2 s'.2 x := by
      rw [compRename_eval core Var.succ ρ ρ₁ (fun _ => rfl)]
      exact hCore
    obtain ⟨hMapArm, hSupArm⟩ := hArm c paVal s'.1.1.1.2 s'.1.1.2 s'.2 x hc hroom hInv
    simp only [Expr.eval, pure_bind, hst]
    change Prod.map id forgetSig <$>
        ((compRename Var.succ core).eval ρ₁ >>= fun r =>
          pure (r.1,
            ((a1sPutSimSigBE (.fst (.fst .v1)) (.fst (.snd .v0))).eval (.cons r ρ₁),
              r.2.2))) = _ ∧
      ∀ p ∈ support ((compRename Var.succ core).eval ρ₁ >>= fun r =>
        pure (r.1,
          ((a1sPutSimSigBE (.fst (.fst .v1)) (.fst (.snd .v0))).eval (.cons r ρ₁),
            r.2.2))), _
    rw [hRen]
    refine ⟨?_, ?_⟩
    · have hPut : ∀ r : fgCoreOutTy.denote,
          (a1sPutSimSigBE (.fst (.fst .v1)) (.fst (.snd .v0))).eval (.cons r ρ₁) =
            embedVal a1sStTy
              ((((projVal a1sStTy s'.1).1.1.1, projVal fgSimTy r.2.1.1), r.2.1.2),
                (projVal a1sStTy s'.1).2) := fun r =>
        a1sPutSimSigBE_eval_eq _ _ (.cons r ρ₁)
      simp_rw [hPut]
      have hFactor :
          (Prod.map id forgetSig <$>
            (armEvalNew paVal s'.1.1.1.2 s'.1.1.2 s'.2 x >>= fun r =>
              pure (r.1,
                (embedVal a1sStTy
                  ((((projVal a1sStTy s'.1).1.1.1, projVal fgSimTy r.2.1.1), r.2.1.2),
                    (projVal a1sStTy s'.1).2), r.2.2)))) =
          (fun q => (q.1,
            embedVal a1sStTy
              ((((projVal a1sStTy s'.1).1.1.1, projVal fgSimTy q.2.1), q.2.2),
                (projVal a1sStTy s'.1).2))) <$>
            (Prod.map id Prod.fst <$> armEvalNew paVal s'.1.1.1.2 s'.1.1.2 s'.2 x) := by
        simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply,
          Prod.map, id, forgetSig]
      rw [hFactor, hMapArm, legacyCoreArmEval_eq_map]
      have hRhsCollapse :
          ∀ {M : Type → Type} [Monad M] [LawfulMonad M]
            (m : M (authRespTy.prod (fgSimTy.prod .nat)).denote),
            ((fun out => (out.1, (projVal a1gParams2Ty paVal, out.2.1), out.2.2)) <$> m >>= fun r =>
              pure (r.1,
                ((((projVal a1sStTy s'.1).1.1.1, r.2.1.2), r.2.2), (projVal a1sStTy s'.1).2))) =
            (fun out => (out.1,
              ((((projVal a1sStTy s'.1).1.1.1, out.2.1), out.2.2), (projVal a1sStTy s'.1).2))) <$> m := by
        intro M _ _ m
        simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
        rfl
      dsimp only [g2Val]
      rw [hRhsCollapse]
      erw [Functor.map_map, Functor.map_map]
      congr 1; funext out
      have hSimRT : projVal fgSimTy (embedVal fgSimTy out.2.1) = out.2.1 :=
        projVal_embedVal fgSimTy out.2.1
      exact congrArg (fun x =>
        (embedVal authRespTy out.1,
          embedVal a1sStTy ((((projVal a1sStTy s'.1).1.1.1, x), out.2.2), (projVal a1sStTy s'.1).2)))
        hSimRT
    · intro p hp
      rw [mem_support_bind_iff] at hp
      rcases hp with ⟨r, hr, hp⟩
      rw [support_pure, Set.mem_singleton_iff] at hp
      subst hp
      have hPutSim :
          ((a1sPutSimSigBE (.fst (.fst .v1)) (.fst (.snd .v0))).eval (.cons r ρ₁)).1.1.2 =
            r.2.1.1 := by
        rw [a1sPutSimSigBE_eval_eq]
        exact embedVal_projVal fgSimTy r.2.1.1
      dsimp only [SigAuthInv]
      rw [hPutSim]
      exact hSupArm r hr

private theorem sigOldAtomicProg_handle_eval (S : Setup) (b : QueryBudget)
    (s' : a1s2ShadowStTy.denote) (q : AuthQuery S) :
    (sigOldAtomicProg S b).handle.eval
      (.cons (forgetSig s') (.cons ((authCodec S).qenc q) .nil)) =
    embedVal a1sRS <$>
      (a1sStep2C S b.q_total (Δ := [a1sStTy, authQueryTy])
        (.vz : Var [a1sStTy, authQueryTy] a1sStTy)
        (.vs .vz : Var [a1sStTy, authQueryTy] authQueryTy)).eval
        (.cons (projVal a1sStTy s'.1)
          (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc q) .nil)) := by
  have hs1 : forgetSig s' = embedVal a1sStTy (projVal a1sStTy s'.1) :=
    (embedVal_projVal a1sStTy s'.1).symm
  dsimp only [sigOldAtomicProg, liftAuth1Stage, sigAuth1KeyDslProg, a1sHandle2Dsl]
  rw [hs1]
  exact liftAuthHandle_eval tlAuthSigDdh S (fun _ => rfl)
    (a1sStep2C S b.q_total (Δ := [a1sStTy, authQueryTy])
      (.vz : Var [a1sStTy, authQueryTy] a1sStTy)
      (.vs .vz : Var [a1sStTy, authQueryTy] authQueryTy))
    (projVal a1sStTy s'.1) q

private def isNonSendAuthQ {S : Setup} : AuthQuery S → Bool
  | .sendOPK .. | .sendNoOPK .. => false
  | _ => true

private theorem a1sPreC_eval_nonSend (S : Setup) (K : ℕ)
    (sLeg : a1sStTy.denote) (q : AuthQuery S) (hNS : isNonSendAuthQ q = true) :
    (a1sPreC S K (Δ := [a1sStTy, authQueryTy])
      (.vz : Var [a1sStTy, authQueryTy] a1sStTy)
      (.vs .vz : Var [a1sStTy, authQueryTy] authQueryTy)).eval
      (.cons sLeg (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc q) .nil)) =
    pure (Sum.inr ()) := by
  cases q <;> cases hNS
  all_goals rfl

attribute [local irreducible] a1sPreC a1sDelegate2C in
private theorem a1sStep2C_eval_ite (S : Setup) (K : ℕ)
    (s₀ : Var [a1sStTy, authQueryTy] a1sStTy) (q₀ : Var [a1sStTy, authQueryTy] authQueryTy)
    (ρLeg : Env [a1sStTy, authQueryTy]) :
    (a1sStep2C S K (Δ := [a1sStTy, authQueryTy]) s₀ q₀).eval ρLeg =
      if (isSomeE (a1sFg (v s₀))).eval ρLeg = true then
        (Comp.ret (I := pqSigAndDdhIface) (.pair aNone (v s₀))).eval ρLeg
      else
        (bindV (a1sPreC S K s₀ q₀) fun pre =>
          caseSumV (v pre) (fun r => .ret (v r)) fun _ =>
            a1sDelegate2C S K s₀ q₀).eval ρLeg := by
  unfold a1sStep2C; rfl

attribute [local irreducible] a1sDelegateCoreArm in
private theorem a1sWrapNonSendArm_eval_ite {X : Ty pqAtomicSig} (F : AuthKindFuels)
    (core : Comp pqAtomicOps pqAuthSigAndDdhIface [X, a1s2ShadowStTy, authQueryAtomicTy] fgCoreOutTy)
    (ρ : Env [X, a1s2ShadowStTy, authQueryAtomicTy]) :
    (a1sWrapNonSendArm F .v1 core).eval ρ =
      if (a1sIsFrozenE (.fst .v1)).eval ρ = true then
        (Comp.ret (I := pqAuthSigAndDdhIface) (.pair aNoneAtomicE .v1)).eval ρ
      else
        (a1sDelegateCoreArm F .v1 core).eval ρ := by
  unfold a1sWrapNonSendArm; rfl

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
  cases pre <;> rfl

attribute [local irreducible] a1sPreC a1sDelegate2C a1sDelegateCoreArm in
private theorem a1sWrapNonSendArm_sim (S : Setup) (b : QueryBudget)
    {Payload : Type} {X : Ty pqAtomicSig}
    {mkQ : Payload → AuthQuery S}
    {armEvalNew : (embedTy a1gParams2Ty).denote → (embedTy fgSimTy).denote → ℕ →
      fgAuthShadowAuxTy.denote → Payload → OracleComp AuthSigDdhSpec fgCoreOutTy.denote}
    (hArm : FgArmSim S b mkQ armEvalNew)
    (core : Comp pqAtomicOps pqAuthSigAndDdhIface [X, a1s2ShadowStTy, authQueryAtomicTy] fgCoreOutTy)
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
      (sigOldAtomicProg S b).handle.eval (.cons (forgetSig s') (.cons ((authCodec S).qenc q) .nil)) ∧
    ∀ p ∈ support ((a1sWrapNonSendArm (AuthKindFuels.ofBudget S b) .v1 core).eval
        (.cons xVal (.cons s' (.cons ((authCodec S).qenc q) .nil)))),
      SigAuthInv S b (bumpPred (authSimPred S) c q) p.2 := by
  let ρ : Env [X, a1s2ShadowStTy, authQueryAtomicTy] :=
    .cons xVal (.cons s' (.cons ((authCodec S).qenc q) .nil))
  let ρLeg : Env [a1sStTy, authQueryTy] :=
    .cons (projVal a1sStTy s'.1) (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc q) .nil)
  let s₀ : Var [a1sStTy, authQueryTy] a1sStTy := .vz
  let q₀ : Var [a1sStTy, authQueryTy] authQueryTy := .vs .vz
  rw [sigOldAtomicProg_handle_eval S b s' q]
  have hFrzEq :
      (a1sIsFrozenE (.fst (.v1 : Expr pqAtomicOps [X, a1s2ShadowStTy, authQueryAtomicTy] a1s2ShadowStTy))).eval ρ =
      (isSomeE (a1sFg (v s₀))).eval ρLeg := by
    rw [a1sIsFrozenE_eval_eq]
    rfl
  change Prod.map id forgetSig <$> (a1sWrapNonSendArm (AuthKindFuels.ofBudget S b) .v1 core).eval ρ =
      embedVal a1sRS <$> (a1sStep2C S b.q_total (Δ := [a1sStTy, authQueryTy]) s₀ q₀).eval ρLeg ∧
    ∀ p ∈ support ((a1sWrapNonSendArm (AuthKindFuels.ofBudget S b) .v1 core).eval ρ),
      SigAuthInv S b (bumpPred (authSimPred S) c q) p.2
  rw [a1sWrapNonSendArm_eval_ite, a1sStep2C_eval_ite, hFrzEq]
  split
  · refine ⟨?_, ?_⟩
    · dsimp only [Comp.eval, Expr.eval, Expr.v1, v, Ext.wk, s₀, Var.vz, Env.get,
        aNoneAtomicE, aNone, forgetSig, Prod.map, id, ρ, ρLeg]
      rw [map_pure, map_pure]
      have hs1 : embedVal a1sStTy (projVal a1sStTy s'.1) = s'.1 := embedVal_projVal a1sStTy s'.1
      exact congrArg pure (congrArg (Prod.mk (Sum.inl ())) hs1.symm)
    · intro p hp
      dsimp only [Comp.eval, Expr.eval, Expr.v1, Env.get, ρ] at hp
      rw [support_pure, Set.mem_singleton_iff] at hp
      subst hp
      exact hInv.bump_unchanged q hroom
  · let ρLeg₂ : Env (.unit :: .sum a1sRS .unit :: [a1sStTy, authQueryTy]) :=
      .cons () (.cons (Sum.inr ()) ρLeg)
    have hPre := a1sPreC_eval_nonSend S b.q_total (projVal a1sStTy s'.1) q hNS
    have hStepRhs :
        (bindV (a1sPreC S b.q_total s₀ q₀) fun pre =>
          caseSumV (v pre) (fun r => .ret (v r)) fun _ =>
            a1sDelegate2C S b.q_total s₀ q₀).eval ρLeg =
        (a1sDelegate2C S b.q_total
          (Δ := .unit :: .sum a1sRS .unit :: [a1sStTy, authQueryTy]) s₀ q₀).eval ρLeg₂ := by
      rw [eval_bindV_caseSumV, hPre, pure_bind]
    rw [hStepRhs]
    exact a1sDelegateCoreArm_sim S b hArm .v1 core ρ ρLeg₂ s₀ q₀
      c s' x q hq rfl rfl rfl hc hroom hInv hCore

private def sigSendRen {Γ₁ Γ₂ Δ : List (Ty pqSig)} [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ]
    (s : Var Γ₁ a1sStTy) (x : Var Γ₂ sendQTy)
    {τ : Ty pqSig} (w : Var [a1sStTy, sendQTy] τ) : Var Δ τ :=
  match w with
  | .zero => h₁.wk s
  | .succ w => match w with
    | .zero => h₂.wk x

private theorem a1sSendCheckC_ren (S : Setup) (K : ℕ) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (s : Var Γ₁ a1sStTy) (x : Var Γ₂ sendQTy) :
    compRename (sigSendRen s x)
      (a1sSendCheckC (Δ := [a1sStTy, sendQTy]) S K
        (.vz : Var [a1sStTy, sendQTy] a1sStTy)
        (.vs .vz : Var [a1sStTy, sendQTy] sendQTy)) =
      a1sSendCheckC S K (Δ := Δ) s x := rfl

private theorem a1sPreC_eval_send (S : Setup) (K : ℕ) (opk : Bool)
    (sLeg : a1sStTy.denote) (u : Fin S.N_id)
    (i : if opk then Fin S.N_send_opk else Fin S.N_send_no_opk)
    (bu : PreKeyBundleInput) (m0 m1 : Bytes) :
    let q : AuthQuery S := match opk, i with
      | true, i => .sendOPK u i bu m0 m1
      | false, i => .sendNoOPK u i bu m0 m1
    let xLeg : sendQTy.denote :=
      (u.val, ((match opk, i with | true, i => i.val | false, i => i.val),
        (_root_.SignalPqxdh.LegacyCosted.bundleV bu, (m0, m1))))
    (a1sPreC S K (Δ := [a1sStTy, authQueryTy])
      (.vz : Var [a1sStTy, authQueryTy] a1sStTy)
      (.vs .vz : Var [a1sStTy, authQueryTy] authQueryTy)).eval
      (.cons sLeg (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc q) .nil)) =
    (a1sSendCheckC (Δ := [a1sStTy, sendQTy]) S K
      (.vz : Var [a1sStTy, sendQTy] a1sStTy)
      (.vs .vz : Var [a1sStTy, sendQTy] sendQTy)).eval
      (.cons sLeg (.cons xLeg .nil)) := by
  cases opk <;>
  · dsimp only [a1sPreC, caseSumV, Comp.caseSumC,
      _root_.SignalPqxdh.LegacyCosted.authCodec, _root_.SignalPqxdh.LegacyCosted.authQenc]
    simp only [Comp.eval, Expr.eval, v, Ext.wk, Var.vz, Var.vs, Env.get]
    rw [← a1sSendCheckC_ren S K]
    exact compRename_eval _ _ _ _ (fun w => by
      cases w with
      | zero => rfl
      | succ y => cases y with | zero => rfl | succ z => nomatch z)

private theorem map_bind_eq_of_ptwise {ι : Type} {spec : OracleSpec ι} {α β γ δ ε : Type}
    (pL : γ → ε) (pR : δ → ε) (emb : α → β)
    (m : OracleComp spec α) (kL : β → OracleComp spec γ) (kR : α → OracleComp spec δ)
    (h : ∀ a, pL <$> kL (emb a) = pR <$> kR a) :
    pL <$> ((emb <$> m) >>= kL) = pR <$> (m >>= kR) := by
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
  refine bind_congr fun a => ?_
  have ha := h a
  simp only [map_eq_bind_pure_comp] at ha
  exact ha

private theorem eval_bind_caseSum {Γ : List (Ty pqAtomicSig)} {α β γ : Ty pqAtomicSig}
    (c1 : Comp pqAtomicOps pqAuthSigAndDdhIface Γ (.sum α β))
    (eInl : Expr pqAtomicOps (α :: .sum α β :: Γ) γ)
    (cInr : Comp pqAtomicOps pqAuthSigAndDdhIface (β :: .sum α β :: Γ) γ)
    (ρ : Env Γ) :
    (Comp.bind c1 (.caseSum .v0 (.ret eInl) cInr)).eval ρ =
      c1.eval ρ >>= fun pre => match pre with
        | .inl a => pure (eInl.eval (.cons a (.cons (.inl a) ρ)))
        | .inr b => cInr.eval (.cons b (.cons (.inr b) ρ)) := by
  change (c1.eval ρ >>= fun pre => _) = _
  refine bind_congr fun pre => ?_
  cases pre <;> rfl

private theorem comp_eval_ite_eq {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (b : Expr pqAtomicOps Γ .bool)
    (c d : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) (ρ : Env Γ) :
    (Comp.ite b c d).eval ρ = if b.eval ρ = true then c.eval ρ else d.eval ρ := rfl

section
attribute [local irreducible] liftCs1 a1sSendCheckLegC a1sPreC a1sDelegate2C a1sDelegateCoreArm fgCoreArm_send

private theorem a1sArm_send_eval_ite (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (ρ : Env [authSendQAtomicTy, a1s2ShadowStTy, authQueryAtomicTy]) :
    (a1sArm_send S F opk).eval ρ =
      if (a1sIsFrozenE (.fst .v1)).eval ρ = true then
        (Comp.ret (I := pqAuthSigAndDdhIface) (.pair aNoneAtomicE .v1)).eval ρ
      else (Comp.bind (liftCs1 (a1sSendCheckLegC S F) (.pair (.fst .v1) .v0))
        (.caseSum .v0 (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v3))))
          (a1sDelegateCoreArm F .v3
            (fgCoreArm_send S F opk (a1sCaseAPa2AtomicE (.fst .v3))
              (a1sSimAtomicE (.fst .v3)) (a1sSigBAtomicE (.fst .v3)) (.snd .v3) .v2)))).eval ρ := by
  exact comp_eval_ite_eq _ _ _ ρ

private theorem a1sArm_send_sim (S : Setup) (b : QueryBudget) (opk : Bool)
    (hArms : AllFgArmsSim S b) (hSendChk : SigSendCheckSim S b)
    (c : Fin 4 → ℕ) (s' : a1s2ShadowStTy.denote)
    (u : Fin S.N_id) (i : if opk then Fin S.N_send_opk else Fin S.N_send_no_opk)
    (bu : PreKeyBundleInput) (m0 m1 : Bytes)
    (q : AuthQuery S)
    (hq : q = match opk, i with
      | true, i => .sendOPK u i bu m0 m1
      | false, i => .sendNoOPK u i bu m0 m1)
    (xVal : authSendQAtomicTy.denote)
    (hxVal : xVal = (u.val, ((match opk, i with | true, i => i.val | false, i => i.val),
      (bundleV (ℓ := 0) (Pt := Empty) bu, (m0, m1)))))
    (hc : ∀ j, c j ≤ authSimBounds b j)
    (hroom : ∀ j, authSimPred S j q → c j + 1 ≤ authSimBounds b j)
    (hInv : SigAuthInv S b c s') :
    Prod.map id forgetSig <$>
        (a1sArm_send S (AuthKindFuels.ofBudget S b) opk).eval
          (.cons xVal (.cons s' (.cons ((authCodec S).qenc q) .nil))) =
      (sigOldAtomicProg S b).handle.eval (.cons (forgetSig s') (.cons ((authCodec S).qenc q) .nil)) ∧
    ∀ p ∈ support ((a1sArm_send S (AuthKindFuels.ofBudget S b) opk).eval
        (.cons xVal (.cons s' (.cons ((authCodec S).qenc q) .nil)))),
      SigAuthInv S b (bumpPred (authSimPred S) c q) p.2 := by
  cases opk <;>
  · dsimp only at i hq hxVal
    let ρ : Env [authSendQAtomicTy, a1s2ShadowStTy, authQueryAtomicTy] :=
      .cons xVal (.cons s' (.cons ((authCodec S).qenc q) .nil))
    let ρLeg : Env [a1sStTy, authQueryTy] :=
      .cons (projVal a1sStTy s'.1) (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc q) .nil)
    let xLeg : sendQTy.denote := (u.val, (i.val, (_root_.SignalPqxdh.LegacyCosted.bundleV bu, (m0, m1))))
    let s₀ : Var [a1sStTy, authQueryTy] a1sStTy := .vz
    let q₀ : Var [a1sStTy, authQueryTy] authQueryTy := .vs .vz
    rw [sigOldAtomicProg_handle_eval S b s' q]
    have hFrzEq :
        (a1sIsFrozenE (.fst (.v1 : Expr pqAtomicOps [authSendQAtomicTy, a1s2ShadowStTy, authQueryAtomicTy] a1s2ShadowStTy))).eval ρ =
        (isSomeE (a1sFg (v s₀))).eval ρLeg := by
      rw [a1sIsFrozenE_eval_eq]; rfl
    change (Prod.map id forgetSig <$> (a1sArm_send S (AuthKindFuels.ofBudget S b) _).eval ρ =
        embedVal a1sRS <$> (a1sStep2C S b.q_total (Δ := [a1sStTy, authQueryTy]) s₀ q₀).eval ρLeg) ∧
      ∀ p ∈ support ((a1sArm_send S (AuthKindFuels.ofBudget S b) _).eval ρ),
        SigAuthInv S b (bumpPred (authSimPred S) c q) p.2
    rw [a1sArm_send_eval_ite, a1sStep2C_eval_ite, hFrzEq]
    split
    · refine ⟨?_, ?_⟩
      · simp only [Comp.eval, Expr.eval, Expr.v1, v, Ext.wk, s₀, Var.vz, Env.get,
          aNoneAtomicE, aNone, forgetSig, map_pure, Prod.map, id, ρ, ρLeg]
        exact congrArg pure (congrArg (Prod.mk (Sum.inl ())) (embedVal_projVal a1sStTy s'.1).symm)
      · intro p hp
        simp only [Comp.eval, Expr.eval, Expr.v1, Env.get,
          support_pure, Set.mem_singleton_iff, ρ] at hp
        subst hp
        exact hInv.bump_unchanged q hroom
    · rename_i hFrzFalse
      have hFrzFalseL : (a1sIsFrozenE (.fst (.v1 : Expr pqAtomicOps [authSendQAtomicTy, a1s2ShadowStTy, authQueryAtomicTy] a1s2ShadowStTy))).eval ρ = true ↔ False := by
        rw [hFrzEq]; exact ⟨hFrzFalse, False.elim⟩
      have hFrzNone : s'.1.2.2.2 = none :=
        a1sIsFrozenE_false_imp_none
          (.fst (.v1 : Expr pqAtomicOps [authSendQAtomicTy, a1s2ShadowStTy, authQueryAtomicTy] a1s2ShadowStTy))
          ρ s'.1 rfl (Bool.eq_false_iff.mpr hFrzFalseL.mp)
      have hEnvEmb :
          (Env.cons s'.1 (Env.cons xVal Env.nil) : Env [embedTy a1sStTy, embedTy sendQTy]) =
          embedEnv (.cons (projVal a1sStTy s'.1) (.cons xLeg .nil)) := by
        subst hxVal
        have hs1 : s'.1 = embedVal a1sStTy (projVal a1sStTy s'.1) := (embedVal_projVal a1sStTy s'.1).symm
        have hx1 : (u.val, (i.val, (bundleV (ℓ := 0) (Pt := Empty) bu, (m0, m1)))) = embedVal sendQTy xLeg := by
          rcases bu with ⟨_, _, _, _, _ | ⟨_, _⟩, _, _, _⟩ <;> rfl
        conv_lhs => rw [hs1, hx1]
      have hMapChk :
          (mapComp tlAuthSigDdh
            (a1sSendCheckC (Δ := [a1sStTy, sendQTy]) S b.q_total
              (.zero : Var [a1sStTy, sendQTy] a1sStTy)
              (.succ .zero : Var [a1sStTy, sendQTy] sendQTy))).eval (.cons s'.1 (.cons xVal .nil)) =
          embedVal (.sum a1sRS .unit) <$>
            (a1sSendCheckC (Δ := [a1sStTy, sendQTy]) S b.q_total
              (.vz : Var [a1sStTy, sendQTy] a1sStTy)
              (.vs .vz : Var [a1sStTy, sendQTy] sendQTy)).eval
              (.cons (projVal a1sStTy s'.1) (.cons xLeg .nil)) := by
        rw [hEnvEmb]
        exact mapComp_eval tlAuthSigDdh _ (comp_queries_zero_of_zero (fun _ => rfl) _) _
      let ρ₂ : Env [.unit, embedTy (.sum a1sRS .unit), authSendQAtomicTy, a1s2ShadowStTy, authQueryAtomicTy] :=
        .cons () (.cons (Sum.inr ()) ρ)
      let ρLeg₂ : Env [.unit, .sum a1sRS .unit, a1sStTy, authQueryTy] :=
        .cons () (.cons (Sum.inr ()) ρLeg)
      subst hq; subst hxVal
      first
      | (obtain ⟨hChkEq, hChkSup⟩ := hSendChk false c s' u i bu m0 m1 hc hroom hInv hFrzNone
         have hPreLeg := a1sPreC_eval_send S b.q_total false (projVal a1sStTy s'.1) u i bu m0 m1
         have hDelBoth := a1sDelegateCoreArm_sim S b hArms.sendNoOPK .v3
           (fgCoreArm_send S (AuthKindFuels.ofBudget S b) false
             (a1sCaseAPa2AtomicE (.fst .v3)) (a1sSimAtomicE (.fst .v3))
             (a1sSigBAtomicE (.fst .v3)) (.snd .v3) .v2)
           ρ₂ ρLeg₂ s₀ q₀
           c s' (u, i, bu, m0, m1) (.sendNoOPK u i bu m0 m1) rfl rfl rfl rfl hc hroom hInv
           (fgCoreArm_send_eval_congr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl))
      | (obtain ⟨hChkEq, hChkSup⟩ := hSendChk true c s' u i bu m0 m1 hc hroom hInv hFrzNone
         have hPreLeg := a1sPreC_eval_send S b.q_total true (projVal a1sStTy s'.1) u i bu m0 m1
         have hDelBoth := a1sDelegateCoreArm_sim S b hArms.sendOPK .v3
           (fgCoreArm_send S (AuthKindFuels.ofBudget S b) true
             (a1sCaseAPa2AtomicE (.fst .v3)) (a1sSimAtomicE (.fst .v3))
             (a1sSigBAtomicE (.fst .v3)) (.snd .v3) .v2)
           ρ₂ ρLeg₂ s₀ q₀
           c s' (u, i, bu, m0, m1) (.sendOPK u i bu m0 m1) rfl rfl rfl rfl hc hroom hInv
           (fgCoreArm_send_eval_congr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl))
      dsimp only at hChkEq hChkSup hPreLeg
      have hChkAll :
          (liftCs1 (a1sSendCheckLegC S (AuthKindFuels.ofBudget S b)) (.pair (.fst .v1) .v0)).eval ρ =
          embedVal (.sum a1sRS .unit) <$>
            (a1sPreC S b.q_total (Δ := [a1sStTy, authQueryTy]) s₀ q₀).eval ρLeg :=
        (hChkEq.trans hMapChk).trans
          (congrArg (Functor.map (embedVal (.sum a1sRS .unit))) hPreLeg.symm)
      refine ⟨?_, ?_⟩
      · rw [eval_bind_caseSum, eval_bindV_caseSumV, hChkAll]
        refine map_bind_eq_of_ptwise _ _ _ _ _ _ fun preLeg => ?_
        cases preLeg with
        | inl rsLeg => rfl
        | inr uUnit =>
          cases uUnit
          exact hDelBoth.1
      · intro p hp
        rw [eval_bind_caseSum, mem_support_bind_iff] at hp
        rcases hp with ⟨pre, hPreMem, hp⟩
        cases pre with
        | inl rs =>
          dsimp only [Expr.eval, Expr.v0, Expr.v3, Env.get, ρ] at hp
          rw [support_pure, Set.mem_singleton_iff] at hp
          subst hp
          exact hChkSup rs hPreMem
        | inr uUnit =>
          cases uUnit
          exact hDelBoth.2 p hp

end

attribute [local irreducible] a1sArm_initPrin a1sArm_corrupt a1sArm_genSPK a1sArm_genOPK
  a1sArm_send a1sArm_recv a1sArm_roQuery a1sArm_roRootQuery a1sArm_revealDh a1sArm_registerKey in
private theorem a1s2KindProg_handle_eval_match (S : Setup) (b : QueryBudget)
    (s' : a1s2ShadowStTy.denote) (t : AuthQuery S) :
    let F := AuthKindFuels.ofBudget S b
    let ρ : Env [a1s2ShadowStTy, authQueryAtomicTy] := .cons s' (.cons ((authCodec S).qenc t) .nil)
    (a1s2KindProg S b).handle.eval (.cons (t := (a1s2KindProg S b).σ) s' (.cons ((authCodec S).qenc t) .nil)) =
      match t with
      | .initPrin u => (a1sArm_initPrin F).eval (.cons u.val ρ)
      | .corruptIK u => (a1sArm_corrupt F).eval (.cons u.val ρ)
      | .genSPK u j => (a1sArm_genSPK F).eval (.cons (u.val, j.val) ρ)
      | .genOPK u j o => (a1sArm_genOPK F).eval (.cons (u.val, (j.val, o.val)) ρ)
      | .sendOPK u i bu m0 m1 =>
          (a1sArm_send S F true).eval (.cons (u.val, (i.val, (bundleV (ℓ := 0) (Pt := Empty) bu, (m0, m1)))) ρ)
      | .sendNoOPK u i bu m0 m1 =>
          (a1sArm_send S F false).eval (.cons (u.val, (i.val, (bundleV (ℓ := 0) (Pt := Empty) bu, (m0, m1)))) ρ)
      | .recvOPK k j o msg => (a1sArm_recv S F true).eval (.cons (k.val, (j.val, (o.val, preKeyMsgV msg))) ρ)
      | .recvNoOPK k j n msg => (a1sArm_recv S F false).eval (.cons (k.val, (j.val, (n.val, preKeyMsgV msg))) ρ)
      | .roQuery sec => (a1sArm_roQuery F).eval (.cons sec ρ)
      | .roRootQuery rk dh => (a1sArm_roRootQuery F).eval (.cons (rk, dh) ρ)
      | .revealDhSecrets => (a1sArm_revealDh F).eval (.cons () ρ)
      | .registerKey sk => (a1sArm_registerKey F).eval (.cons sk ρ) := by
  dsimp only [a1s2KindProg, a1s2KindHandle]
  exact (dispatchAuthQ_eval_match .v1 (.cons s' (.cons ((authCodec S).qenc t) .nil)) t rfl
    (a1sArm_initPrin (AuthKindFuels.ofBudget S b))
    (a1sArm_corrupt (AuthKindFuels.ofBudget S b))
    (a1sArm_genSPK (AuthKindFuels.ofBudget S b))
    (a1sArm_genOPK (AuthKindFuels.ofBudget S b))
    (a1sArm_send S (AuthKindFuels.ofBudget S b) true)
    (a1sArm_send S (AuthKindFuels.ofBudget S b) false)
    (a1sArm_recv S (AuthKindFuels.ofBudget S b) true)
    (a1sArm_recv S (AuthKindFuels.ofBudget S b) false)
    (a1sArm_roQuery (AuthKindFuels.ofBudget S b))
    (a1sArm_roRootQuery (AuthKindFuels.ofBudget S b))
    (a1sArm_revealDh (AuthKindFuels.ofBudget S b))
    (a1sArm_registerKey (AuthKindFuels.ofBudget S b))).trans (by cases t <;> rfl)

private theorem a1s2KindHandle_step_of_arms (S : Setup) (b : QueryBudget)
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
  rw [a1s2KindProg_handle_eval_match S b s' t]
  cases t with
  | initPrin u =>
    dsimp only [a1sArm_initPrin]
    refine a1sWrapNonSendArm_sim (X := .nat) S b hArms.initPrin _ c s' u u.val (.initPrin u) rfl rfl hc hroom hInv ?_
    simp only [fgCoreArm_initPrin, armEval_initPrin, a1sSimAtomicE, a1sSigBAtomicE, Comp.eval, Expr.eval, pure_bind,
        Env.get, Expr.v0, Expr.v1, exprRename_succ_eval, liftGdh1_eval]
    rfl
  | corruptIK u =>
    dsimp only [a1sArm_corrupt]
    refine a1sWrapNonSendArm_sim (X := .nat) S b hArms.corruptIK _ c s' u u.val (.corruptIK u) rfl rfl hc hroom hInv ?_
    simp only [fgCoreArm_corrupt, armEval_corruptIK, a1sSimAtomicE, a1sSigBAtomicE, Comp.eval, Expr.eval, pure_bind,
        Env.get, Expr.v0, Expr.v1, exprRename_succ_eval, liftGdh1_eval]
  | genSPK u j =>
    dsimp only [a1sArm_genSPK]
    refine a1sWrapNonSendArm_sim (X := .prod .nat .nat) S b hArms.genSPK _ c s' (u, j) (u.val,
        j.val) (.genSPK u j) rfl rfl hc hroom hInv ?_
    simp only [fgCoreArm_genSPK, armEval_genSPK, a1sSimAtomicE, a1sSigBAtomicE, Comp.eval, Expr.eval, pure_bind,
        Env.get, Expr.v0, Expr.v1, exprRename_succ_eval, liftCs1_eval]
    rfl
  | genOPK u j o =>
    dsimp only [a1sArm_genOPK]
    refine a1sWrapNonSendArm_sim (X := .prod .nat (.prod .nat .nat)) S b hArms.genOPK _ c s' (u, j, o) (u.val, (j.val,
        o.val)) (.genOPK u j o) rfl rfl hc hroom hInv ?_
    simp only [fgCoreArm_genOPK, armEval_genOPK, a1sSimAtomicE, a1sSigBAtomicE, Comp.eval, Expr.eval, pure_bind,
        Env.get, Expr.v0, Expr.v1, exprRename_succ_eval, liftGdh1_eval]
  | sendOPK u i bu m0 m1 =>
    exact a1sArm_send_sim S b true hArms hSendChk c s' u i bu m0 m1 (.sendOPK u i bu m0 m1) rfl
      (u.val, (i.val, (bundleV (ℓ := 0) (Pt := Empty) bu, (m0, m1)))) rfl hc hroom hInv
  | sendNoOPK u i bu m0 m1 =>
    exact a1sArm_send_sim S b false hArms hSendChk c s' u i bu m0 m1 (.sendNoOPK u i bu m0 m1) rfl
      (u.val, (i.val, (bundleV (ℓ := 0) (Pt := Empty) bu, (m0, m1)))) rfl hc hroom hInv
  | recvOPK k j o msg =>
    dsimp only [a1sArm_recv]
    refine a1sWrapNonSendArm_sim (X := authRecvQAtomicTy) S b hArms.recvOPK _ c s' (k, j, o, msg)
      (k.val, (j.val, (o.val, preKeyMsgV msg))) (.recvOPK k j o msg) rfl rfl hc hroom hInv ?_
    dsimp only [armEval_recvOPK]
    exact fgCoreArm_recv_eval_congr _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl
  | recvNoOPK k j n msg =>
    dsimp only [a1sArm_recv]
    refine a1sWrapNonSendArm_sim (X := authRecvQAtomicTy) S b hArms.recvNoOPK _ c s' (k, j, n, msg)
      (k.val, (j.val, (n.val, preKeyMsgV msg))) (.recvNoOPK k j n msg) rfl rfl hc hroom hInv ?_
    dsimp only [armEval_recvNoOPK]
    exact fgCoreArm_recv_eval_congr _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl
  | roQuery sec =>
    dsimp only [a1sArm_roQuery]
    refine a1sWrapNonSendArm_sim (X := PB 192) S b hArms.roQuery _ c s' sec sec (.roQuery sec) rfl rfl hc hroom hInv ?_
    dsimp only [armEval_roQuery]
    exact fgCoreArm_roQuery_eval_congr _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl
  | roRootQuery rk dh =>
    dsimp only [a1sArm_roRootQuery]
    refine a1sWrapNonSendArm_sim (X := .prod (PB 32) (PB 32)) S b hArms.roRootQuery _ c s' (rk, dh) (rk, dh)
      (.roRootQuery rk dh) rfl rfl hc hroom hInv ?_
    dsimp only [armEval_roRootQuery]
    exact fgCoreArm_roRootQuery_eval_congr _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl
  | revealDhSecrets =>
    dsimp only [a1sArm_revealDh]
    exact a1sWrapNonSendArm_sim (X := .unit) S b hArms.revealDhSecrets _ c s' () () .revealDhSecrets rfl rfl hc hroom hInv rfl
  | registerKey sk =>
    dsimp only [a1sArm_registerKey]
    refine a1sWrapNonSendArm_sim (X := PB 32) S b hArms.registerKey _ c s' sk sk (.registerKey sk) rfl rfl hc hroom hInv ?_
    simp only [fgCoreArm_registerKey, armEval_registerKey, a1sSimAtomicE, a1sSigBAtomicE, Comp.eval, Expr.eval,
        pure_bind, Env.get, Expr.v0, Expr.v1, exprRename_succ_eval, liftGdh1_eval]

private theorem allFgArmsSim (S : Setup) (b : QueryBudget) : AllFgArmsSim S b where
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
