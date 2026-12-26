/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LegacySpec.Pqxdh.Security.CostedBudgets -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Pqxdh.Security.Headline -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.StepSim -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.StepSimTwoStage -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.AtomicLift -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKSimArms -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKSimBase -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKSimHelpers

/-!
# Session Arm Forgetful Simulation Lemmas

Proves forgetful simulation and `ShcrSimInv` / `ShcrPauseInv` preservation for the session-related
arms of `shcrKindHandlePostC true` and `shcrKindHandlePreC true` (`initiateOPK`, `initiateNoOPK`,
`acceptOPK`, `acceptNoOPK`, `testSession`, and `revealSessionKey`).
-/

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKSimArmsSess

open Computational.Proofs.ReductionDsl.StepSim (bind_congr_support bumpPred)
open Computational.Proofs.ReductionDsl.StepSimTwoStage (forgetPreOut)
open Computational.Proofs.SignalPqxdh.AtomicLift (
  compRename compRename_eval embedTy embedVal embedVal_projVal exprRename finSidToNatExpr mapComp
  mapComp_eval projVal projVal_embedVal tlPrimKeyInd
)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (
  shcr1KeyActivePostC shcr1KeyActivePreC shcrActivePostTailC
)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (
  accPayToNatE atomicRNoneE coreAcceptPreRoC initFinishPostRoC initFinishPreRoC initPayToNatE
  keyIndCoreFuels roAvlTy roListLegacyTy roShadowQueryC runAt2 runAt4 runAt5 shcrAccArmPostK shcrAccMidTy
  shcrAcceptPostRoC shcrAcceptPreRoC shcrInitArmPostK shcrInitArmPreK shcrInitMidTy shcrInitiatePostRoC
  shcrInitiatePreRoC shcrKindStTy shcrLiftLegArmK shcrRevSessLeg shcrRoListAtomicE shcrTestLeg wkTop3
)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKSimArms (
  BaseOnlineLenInv.mono_online activePostEval activePreEval bumpPred_online shcrOnBaseArm_sim
)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKSimBase (
  BaseOnlineLenInv RoCacheAvlInv ShcrPauseInv ShcrSimInv beq_fixSent_of_le_mOn checkSigsC_min_eq
  findHonestC_min_eq fixSent forgetShcrKindActive keyIndSimBounds keyIndSimPred koskSenderOkC_min_eq
  kyberCheckE_min_eq preCheckC_min_eq recordRespC_min_eq revealB_min_eq roShadowQueryC_eval_sim
  runAt2_eval runAt4_eval runAt5_eval stAdvList stKybList stOpksList stPrinList stRespsList stRoList
  stSessList stSpksList stUsedNList stUsedOList testB_min_eq
)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKSimHelpers (
  eAny_eq_of_le eFind_eq_of_le eMap_eq_of_le embedVal_roList_eq fixShcrLegacySent
  forgetShcrKindActive_eq_embed hkdfOrRoC_eval_congr hkdfOrRoC_unsup initFinishC_true_eq_split
  initFinishPostRoC_fuel_eq initFinishPostRoC_mem_support ro_bounds_of_le shcrAcceptPostRoC_unsup
  shcrAcceptPreRoC_unsup shcrInitiatePostRoC_fixSent_comm shcrInitiatePostRoC_unsup
  shcrInitiatePreRoC_unsup shcrRevSessLeg_unsup shcrRoListAtomicE_eval shcrTestLeg_unsup tryPauseC_unsup
  v_eval_cons v_zero_eval
)
open _root_.ReductionDsl (
  Comp Env Expr Iface PB Ty Var bundleT bundleV hdrT hdrV pqAtomicOps pqAtomicSig pqKeyIndCodec
  pqPrimIface sidV
)
open _root_.SignalPqxdh (
  HandshakeHdr KeyIndQuery PreKeyBundleInput PrimBaseSpec QueryBudget SessionId Setup
  isKeyIndOnlineQuery
)
open _root_.SignalPqxdh.LegacyCosted (B U32 drKeyT keyIndCodec keyIndQenc pqSig pqxdhOps sidT)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (
  Ext PT RS SCS accInpTy accQTy acceptKeysC acceptNoOpkB acceptOpkB bindV caseOptV caseSumV checkSigsC
  eCaseOpt eCaseSum eFind eMap findHonestC findMV hdIkAPk hdKemCt hkdfOrRoC initGuardE initQTy initSidE
  isNoneRespE isSomeE keyIndLoopBound keyIndQueryTy keyIndRespEntryTy keyIndRespTy keyIndStateTy
  kyberCheckE letV nat2Eq nat3Eq natEq onBase partnerC pauseCheckC pauseTy peIkAPk preCheckC
  principalEntryTy qHdr qJ qK qKJO qKemDecaps qKemEncaps qO rAccFresh rDrKey rNone reMk reUpd recordRespC
  revealB rs sBytes32 sDrKey96 sbPqspkPk sbPqspkSk sbSpkPk scBase scChosen scCnt scIR scRR scSIdx scTB
  scTPk scTSk scUpd seDrRand shcrAcceptB shcrFinE shcrInitiateC shcrStTy spkBundleEntryTy stAdv stKyb stMk
  stOpks stPrin stResps stRo stSecb stSess stSpks stUpd stUsedN stUsedO testB tryPauseC v
)

private abbrev E := Expr pqxdhOps
private abbrev CP := Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface
private abbrev CA := Comp pqAtomicOps pqPrimIface

/-! ## 1. Fuel bounds, variable-list renaming, and DSL evaluation combinators -/

private theorem online_fuel_bounds (S : Setup) (b : QueryBudget) (c : Fin 3 → ℕ)
    {t : KeyIndQuery S} (hOn : isKeyIndOnlineQuery (.inr t) = true)
    (hBound : ∀ j, bumpPred (keyIndSimPred S) c t j ≤ keyIndSimBounds b j) :
    c 0 + 1 ≤ (keyIndCoreFuels S b).M_on ∧ (keyIndCoreFuels S b).M_on ≤ keyIndLoopBound b := by
  obtain ⟨h0, _, _⟩ := bumpPred_online S c hOn
  have hb0 := hBound 0
  rw [h0] at hb0
  simp only [keyIndSimBounds, keyIndCoreFuels, keyIndLoopBound] at hb0 ⊢
  omega

private inductive VarList (Δ : List PT) : List PT → Type
  | nil : VarList Δ []
  | cons {A : PT} {Γ : List PT} : Var Δ A → VarList Δ Γ → VarList Δ (A :: Γ)

private def VarList.ren {Δ : List PT} : {Γ : List PT} → VarList Δ Γ → ∀ {τ}, Var Γ τ → Var Δ τ
  | _, .cons x _, _, .zero => x
  | _, .cons _ xs, _, .succ y => xs.ren y

private def VarList.eval {Δ : List PT} : {Γ : List PT} → VarList Δ Γ → Env Δ → Env Γ
  | _, .nil, _ => .nil
  | _, .cons x xs, env => .cons (env.get x) (xs.eval env)

private theorem VarList.get_ren {Δ : List PT} :
    {Γ : List PT} → (vs : VarList Δ Γ) → (env : Env Δ) → ∀ {τ} (x : Var Γ τ),
      env.get (vs.ren x) = (vs.eval env).get x
  | _, .cons _ _, _, _, .zero => rfl
  | _, .cons _ xs, env, _, .succ y => xs.get_ren env y

private theorem eval_congr_vars {Γ Δ : List PT} {R : PT} {c0 : CP Γ R} {c : CP Δ R}
    (vs : VarList Δ Γ) (env : Env Δ) (hRen : compRename vs.ren c0 = c) :
    c.eval env = c0.eval (vs.eval env) := by
  rw [← hRen]
  exact compRename_eval c0 vs.ren _ env (vs.get_ren env)

private theorem eval_congr2 {A β R : PT} {Γ₁ Γ₂ Δ : List PT}
    (aV : Var Γ₁ A) (bV : Var Γ₂ β) [Ext Γ₁ Δ] [Ext Γ₂ Δ] {c0 : CP [A, β] R} {c : CP Δ R}
    (env : Env Δ)
    (hRen : compRename (VarList.cons (Ext.wk aV) (.cons (Ext.wk bV) .nil)).ren c0 = c) :
    c.eval env = c0.eval (.cons ((v aV).eval env) (.cons ((v bV).eval env) .nil)) :=
  eval_congr_vars (.cons (Ext.wk aV) (.cons (Ext.wk bV) .nil)) env hRen

private theorem eval_congr2_head {A β R : PT} {Δ : List PT} {a : A.denote} {b : β.denote}
    {c0 : CP [A, β] R} {c : CP (β :: Δ) R} {env : Env (β :: Δ)} (aV : Var (β :: Δ) A)
    (hRen : compRename (VarList.cons aV (.cons .zero .nil)).ren c0 = c)
    (ha : env.get aV = a) (hb : env.get .zero = b) :
    c.eval env = c0.eval (.cons a (.cons b .nil)) := by
  rw [eval_congr_vars (.cons aV (.cons .zero .nil)) env hRen]
  simp only [VarList.eval, ha, hb]

private theorem eval_congr4 {A β C D R : PT} {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (aV : Var Γ₁ A) (bV : Var Γ₂ β) (cV : Var Γ₃ C) (dV : Var Γ₄ D)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] {c0 : CP [A, β, C, D] R} {c : CP Δ R}
    (env : Env Δ)
    (hRen : compRename (VarList.cons (Ext.wk aV) (.cons (Ext.wk bV)
      (.cons (Ext.wk cV) (.cons (Ext.wk dV) .nil)))).ren c0 = c) :
    c.eval env = c0.eval (.cons ((v aV).eval env) (.cons ((v bV).eval env)
      (.cons ((v cV).eval env) (.cons ((v dV).eval env) .nil)))) :=
  eval_congr_vars (.cons (Ext.wk aV) (.cons (Ext.wk bV)
    (.cons (Ext.wk cV) (.cons (Ext.wk dV) .nil)))) env hRen

section DslHelpers

variable {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
variable {Γ Δ : List PT} {A β R σ τ τ₁ τ₂ : PT}

private theorem letV_eval_step (e : E Γ σ) (k : Var (σ :: Γ) σ → CP (σ :: Γ) τ) (env : Env Γ) :
    (letV e k).eval env = (k .zero).eval (.cons (e.eval env) env) := by
  simp [letV, Comp.eval]

private theorem bindV_eval (m : Comp pqxdhOps I Γ τ₁)
    (k : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps I (τ₁ :: Γ) τ₂) (env : Env Γ) :
    (bindV m k).eval env = (m.eval env >>= fun x => (k .zero).eval (.cons x env)) := rfl

private theorem ite_eval (c : E Γ .bool) (t e : Comp pqxdhOps I Γ R) (env : Env Γ) :
    (Comp.ite c t e).eval env = if c.eval env = true then t.eval env else e.eval env := rfl

private theorem caseOptV_eval (o : E Γ (.opt τ₁)) (kn : Comp pqxdhOps I Γ τ₂)
    (ks : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps I (τ₁ :: Γ) τ₂) (env : Env Γ) :
    (caseOptV o kn ks).eval env =
      match o.eval env with
      | none => kn.eval env
      | some a => (ks .zero).eval (.cons a env) := by
  cases h : o.eval env
  all_goals simp only [caseOptV, Comp.eval, h]

private theorem v_succ_eval {u : PT} (x : Var Γ τ) (a : u.denote) (env : Env Γ) :
    (@v (u :: Γ) (u :: Γ) τ Ext.refl (.succ x)).eval (.cons a env) =
      (@v Γ Γ τ Ext.refl x).eval env := rfl

private theorem caseSumV_eval_inl {a b r : PT} (e : E Δ (.sum a b))
    (l : Var (a :: Δ) a → CP (a :: Δ) r) (rr : Var (b :: Δ) b → CP (b :: Δ) r)
    (env : Env Δ) (x : a.denote) (he : e.eval env = Sum.inl x) :
    (caseSumV e l rr).eval env = (l .zero).eval (.cons x env) := by simp only [caseSumV, Comp.eval, he]

private theorem caseSumV_eval_inr {a b r : PT} (e : E Δ (.sum a b))
    (l : Var (a :: Δ) a → CP (a :: Δ) r) (rr : Var (b :: Δ) b → CP (b :: Δ) r)
    (env : Env Δ) (x : b.denote) (he : e.eval env = Sum.inr x) :
    (caseSumV e l rr).eval env = (rr .zero).eval (.cons x env) := by simp only [caseSumV, Comp.eval, he]

private theorem onBase_eval {Γ₁ : List PT} (s : Var Γ₁ shcrStTy) [Ext Γ₁ Δ]
    (br : (g : Var (keyIndStateTy :: Δ) keyIndStateTy) → CP (keyIndStateTy :: Δ) RS) (env : Env Δ) :
    (onBase s br).eval env =
      (br .zero).eval (.cons ((v s).eval env).1 env) >>= fun r => pure (r.1, (r.2, ((v s).eval env).2)) := by
  simp only [onBase, bindV_eval, letV_eval_step, Comp.eval, Expr.eval, v_eval_cons, v_zero_eval]

/-- Single-pass simulation + support-invariant predicate for legacy DSL steps. -/
private abbrev PreSim (c₁ c₂ : CP Γ τ) (ρ₁ ρ₂ : Env Γ)
    (f : τ.denote → τ.denote) (P : τ.denote → Prop) : Prop :=
  f <$> c₁.eval ρ₁ = c₂.eval ρ₂ ∧ ∀ y ∈ support (c₁.eval ρ₁), P y

section PreSimCombinators

variable {ρ₁ ρ₂ : Env Γ} {f : τ.denote → τ.denote} {P : τ.denote → Prop}

private theorem preSim_ret {e₁ e₂ : E Γ τ}
    (he : f (e₁.eval ρ₁) = e₂.eval ρ₂) (hp : P (e₁.eval ρ₁)) :
    PreSim (.ret e₁) (.ret e₂) ρ₁ ρ₂ f P :=
  ⟨by simpa only [Comp.eval, map_pure] using congrArg pure he,
    fun _ hy => by
      simp only [Comp.eval, support_pure, Set.mem_singleton_iff] at hy
      exact hy ▸ hp⟩

private theorem preSim_letV_eq {e₁ e₂ : E Γ σ} {k₁ k₂ : Var (σ :: Γ) σ → CP (σ :: Γ) τ}
    (he : e₁.eval ρ₁ = e₂.eval ρ₂)
    (hk : ∀ x, x = e₁.eval ρ₁ → PreSim (k₁ .zero) (k₂ .zero) (.cons x ρ₁) (.cons x ρ₂) f P) :
    PreSim (letV e₁ k₁) (letV e₂ k₂) ρ₁ ρ₂ f P := by
  rw [PreSim, letV_eval_step, letV_eval_step, ← he]
  exact hk _ rfl

private theorem preSim_bindV {m₁ m₂ : CP Γ σ} {k₁ k₂ : Var (σ :: Γ) σ → CP (σ :: Γ) τ}
    (hm : m₁.eval ρ₁ = m₂.eval ρ₂)
    (hk : ∀ x, PreSim (k₁ .zero) (k₂ .zero) (.cons x ρ₁) (.cons x ρ₂) f P) :
    PreSim (bindV m₁ k₁) (bindV m₂ k₂) ρ₁ ρ₂ f P :=
  ⟨(map_bind _ _ _).trans (hm ▸ congrArg (_ >>= ·) (funext fun x => (hk x).1)),
    fun y hy => by
      simp only [bindV_eval, mem_support_bind_iff] at hy
      rcases hy with ⟨x, _, hy⟩
      exact (hk x).2 y hy⟩

private theorem preSim_ite {c₁ c₂ : E Γ .bool} {t₁ t₂ e₁ e₂ : CP Γ τ}
    (hc : c₁.eval ρ₁ = c₂.eval ρ₂)
    (ht : PreSim t₁ t₂ ρ₁ ρ₂ f P) (he : PreSim e₁ e₂ ρ₁ ρ₂ f P) :
    PreSim (.ite c₁ t₁ e₁) (.ite c₂ t₂ e₂) ρ₁ ρ₂ f P := by
  rw [PreSim, ite_eval, ite_eval, hc]
  split_ifs
  · exact ht
  · exact he

private theorem preSim_caseOptV {o₁ o₂ : E Γ (.opt σ)} {n₁ n₂ : CP Γ τ}
    {s₁ s₂ : Var (σ :: Γ) σ → CP (σ :: Γ) τ} (ho : o₁.eval ρ₁ = o₂.eval ρ₂)
    (hn : PreSim n₁ n₂ ρ₁ ρ₂ f P)
    (hs : ∀ a, PreSim (s₁ .zero) (s₂ .zero) (.cons a ρ₁) (.cons a ρ₂) f P) :
    PreSim (caseOptV o₁ n₁ s₁) (caseOptV o₂ n₂ s₂) ρ₁ ρ₂ f P := by
  rw [PreSim, caseOptV_eval, caseOptV_eval, ho]
  cases o₂.eval ρ₂
  · exact hn
  · exact hs _

private theorem preSim_bind_opt {m₁ m₂ : CP Γ (.opt σ)} {e₁ e₂ : E (.opt σ :: Γ) τ}
    {s₁ s₂ : Var (σ :: .opt σ :: Γ) σ → CP (σ :: .opt σ :: Γ) τ} (hm : m₁.eval ρ₁ = m₂.eval ρ₂)
    (hn : ∀ o, PreSim (.ret e₁) (.ret e₂) (.cons o ρ₁) (.cons o ρ₂) f P)
    (hs : ∀ o a, PreSim (s₁ .zero) (s₂ .zero) (.cons a (.cons o ρ₁))
      (.cons a (.cons o ρ₂)) f P) :
    PreSim (bindV m₁ fun o => caseOptV (v o) (.ret e₁) s₁)
      (bindV m₂ fun o => caseOptV (v o) (.ret e₂) s₂) ρ₁ ρ₂ f P :=
  preSim_bindV hm fun o => preSim_caseOptV rfl (hn o) (hs o)

end PreSimCombinators

private theorem kyberCheckE_snd_len_le (K : ℕ)
    (used : E Γ (.list (.prod .nat (.prod U32 (.prod U32 (B 32))))))
    (entry : E Γ (.prod .nat (.prod U32 (.prod U32 (B 32))))) (env : Env Γ) :
    ((kyberCheckE K used entry).eval env).2.length ≤ (used.eval env).length + 1 := by
  have hIte : ∀ {α : Type} (c : Bool) (xs : List α) (e : α),
      ((if c = true then (false, xs) else (true, e :: xs)).2).length ≤ xs.length + 1 := fun c _ _ => by
    cases c
    · exact Nat.le_refl _
    · exact Nat.le_succ _
  exact hIte _ _ _

private theorem eMap_len_le (K : ℕ) (xs : E Γ (.list τ₁))
    (f : Var (τ₁ :: Γ) τ₁ → E (τ₁ :: Γ) τ₂) (env : Env Γ) :
    ((eMap K xs f).eval env).length ≤ (xs.eval env).length := by
  simp only [eMap, Expr.eval, List.length_map, List.length_take, Nat.min_le_right]

end DslHelpers

private theorem bind_map_left' {α β γ : Type} (g : α → β) (m : OracleComp PrimBaseSpec α)
    (k : β → OracleComp PrimBaseSpec γ) :
    (g <$> m) >>= k = m >>= fun a => k (g a) := by
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]

private theorem bind_sim_inv {α β γ δ : Type} {f₁ : β → δ} {f₂ : γ → δ} {P : β → Prop}
    {m : OracleComp PrimBaseSpec α} {k : α → OracleComp PrimBaseSpec β}
    {kR : α → OracleComp PrimBaseSpec γ}
    (h : ∀ a ∈ support m, f₁ <$> k a = f₂ <$> kR a ∧ ∀ y ∈ support (k a), P y) :
    f₁ <$> (m >>= k) = f₂ <$> (m >>= kR) ∧ ∀ y ∈ support (m >>= k), P y :=
  ⟨(map_bind _ _ _).trans ((bind_congr_support _ _ _ fun a ha => (h a ha).1).trans
      (map_bind _ _ _).symm),
    fun y hy => by
      rw [mem_support_bind_iff] at hy
      rcases hy with ⟨a, ha, hy⟩
      exact (h a ha).2 y hy⟩

private theorem fixShcrLegacySent_fst (S : Setup) (b : QueryBudget) (sL : shcrStTy.denote) :
    (fixShcrLegacySent S b sL).1 = sL.1 := by
  rcases sL with ⟨_, _, _, _, _, _, _, _, _⟩
  rfl

private abbrev SameBasePost (sL : shcrStTy.denote) (rsOut : SCS.denote) : Prop :=
  rsOut.2.1 = sL.1 ∧ rsOut.2.2.2.2.2.1 ≤ sL.2.2.2.2.1 + 1 ∧
  rsOut.2.2.2.2.2.2.1 = sL.2.2.2.2.2.1 ∧ rsOut.2.2.2.2.2.2.2.1 = sL.2.2.2.2.2.2.1

private abbrev initPayA (S : Setup) (N_s : ℕ) : Ty pqAtomicSig :=
  .prod (.base (.fin S.N_id)) (.prod (.base (.fin N_s)) (bundleT (ℓ := 0) (Pt := Empty)))

private abbrev accPayA (S : Setup) (N_o : ℕ) : Ty pqAtomicSig :=
  .prod (.base (.fin S.N_id))
    (.prod (.base (.fin S.N_recv)) (.prod (.base (.fin N_o)) (hdrT (ℓ := 0) (Pt := Empty))))

private def initQuery (S : Setup) (opk : Bool) (u : Fin S.N_id)
    (i : Fin (if opk then S.N_send_opk else S.N_send_no_opk))
    (bu : PreKeyBundleInput) : KeyIndQuery S :=
  match opk, i with
  | true, i => .initiateOPK u i bu
  | false, i => .initiateNoOPK u i bu

private theorem initQuery_online (S : Setup) (opk : Bool) (u : Fin S.N_id)
    (i : Fin (if opk then S.N_send_opk else S.N_send_no_opk))
    (bu : PreKeyBundleInput) :
    isKeyIndOnlineQuery (.inr (initQuery S opk u i bu)) = true := by
  cases opk
  all_goals simp [initQuery, isKeyIndOnlineQuery]

private def accQuery (S : Setup) (opk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv)
    (o : Fin (if opk then S.N_opk else S.N_no_opk))
    (hdr : HandshakeHdr) : KeyIndQuery S :=
  match opk, o with
  | true, o => .acceptOPK k j o hdr
  | false, o => .acceptNoOPK k j o hdr

/-! ## 2. Shared RO-shadow + post-RO branch simulation engine -/

attribute [local irreducible] roShadowQueryC

section SharedSim

variable {S : Setup} {b : QueryBudget} {c : Fin 3 → ℕ} {t : KeyIndQuery S}

private structure ShcrOnlineCtx (S : Setup) (b : QueryBudget) (c : Fin 3 → ℕ)
    (t : KeyIndQuery S) (sK : shcrKindStTy.denote) : Prop where
  hsK1 : sK.1 = embedVal shcrStTy (projVal shcrStTy sK.1)
  hbSt : projVal keyIndStateTy sK.1.1 = (projVal shcrStTy sK.1).1
  hc0 : c 0 ≤ (keyIndCoreFuels S b).M_on
  hM_le : (keyIndCoreFuels S b).M_on ≤ keyIndLoopBound b
  h0 : bumpPred (keyIndSimPred S) c t 0 = c 0 + 1
  h2 : bumpPred (keyIndSimPred S) c t 2 = c 2 + 1
  hCoreOnline : BaseOnlineLenInv c (projVal shcrStTy sK.1).1
  hRoLen : (stRoList (projVal shcrStTy sK.1).1).length ≤ c 2
  hLtK : (stRoList (projVal shcrStTy sK.1).1).length < keyIndLoopBound b
  hRoom : (stRoList (projVal shcrStTy sK.1).1).length < (keyIndCoreFuels S b).roCap

private theorem mkShcrOnlineCtx {sK : shcrKindStTy.denote}
    (hOn : isKeyIndOnlineQuery (.inr t) = true) (hInv : ShcrSimInv S b c sK)
    (hBound : ∀ k, bumpPred (keyIndSimPred S) c t k ≤ keyIndSimBounds b k) :
    ShcrOnlineCtx S b c t sK := by
  obtain ⟨hc0_1, hM_le⟩ := online_fuel_bounds S b c hOn hBound
  obtain ⟨h0, _, h2⟩ := bumpPred_online S c hOn
  obtain ⟨hLtK, hRoom⟩ := ro_bounds_of_le S b
    (fun j => Nat.le_trans (by simp [bumpPred]) (hBound j))
    hInv.core_inv.online_len.counts_eq hInv.core_inv.ro_len
  exact ⟨(embedVal_projVal shcrStTy sK.1).symm, rfl, Nat.le_of_succ_le hc0_1, hM_le, h0, h2,
    hInv.core_inv.online_len, hInv.core_inv.ro_len, hLtK, hRoom⟩

private theorem baseOnlineLenInv_of_le (hOn : isKeyIndOnlineQuery (.inr t) = true)
    {bSt bSt' : keyIndStateTy.denote} (hInv : BaseOnlineLenInv c bSt)
    (hP : (stPrinList bSt').length ≤ (stPrinList bSt).length + 1)
    (hSp : (stSpksList bSt').length ≤ (stSpksList bSt).length + 1)
    (hOp : (stOpksList bSt').length ≤ (stOpksList bSt).length + 1)
    (hSe : (stSessList bSt').length ≤ (stSessList bSt).length + 1)
    (hRe : (stRespsList bSt').length ≤ (stRespsList bSt).length + 1)
    (hUO : (stUsedOList bSt').length ≤ (stUsedOList bSt).length + 1)
    (hUN : (stUsedNList bSt').length ≤ (stUsedNList bSt).length + 1)
    (hKy : (stKybList bSt').length ≤ (stKybList bSt).length + 1)
    (hAd : (stAdvList bSt').length ≤ (stAdvList bSt).length + 1) :
    BaseOnlineLenInv (bumpPred (keyIndSimPred S) c t) bSt' := by
  obtain ⟨h0, h1, h2⟩ := bumpPred_online S c hOn
  have := hInv.counts_eq
  let step {x y : ℕ} (h : x ≤ y + 1) (hy : y ≤ c 0) : x ≤ bumpPred (keyIndSimPred S) c t 0 :=
    h0.symm ▸ Nat.le_trans h (Nat.succ_le_succ hy)
  exact ⟨step hP hInv.prin_le, step hSp hInv.spks_le, step hOp hInv.opks_le,
    step hSe hInv.sess_le, step hRe hInv.resps_le, step hUO hInv.usedO_le,
    step hUN hInv.usedN_le, step hKy hInv.kyb_le, step hAd hInv.adv_le, by omega⟩

private theorem shcrSimInv_of_postRo (hOn : isKeyIndOnlineQuery (.inr t) = true)
    {sL : shcrStTy.denote} {rsOut : SCS.denote}
    {outRo : (embedTy roListLegacyTy).denote} {outAvl : roAvlTy.denote}
    (hRoLen : (stRoList sL.1).length ≤ c 2)
    (hAvlOut : RoCacheAvlInv (keyIndLoopBound b) (keyIndCoreFuels S b).roCap outRo outAvl)
    (hLenOut : outRo.length ≤ (stRoList sL.1).length + 1)
    (hOnline : BaseOnlineLenInv (bumpPred (keyIndSimPred S) c t) rsOut.2.1)
    (hRo' : stRoList rsOut.2.1 = projVal roListLegacyTy outRo)
    (hCnt : rsOut.2.2.2.2.2.1 ≤ c 0 + 1) (hIr : rsOut.2.2.2.2.2.2.1.length ≤ c 0 + 1)
    (hRr : rsOut.2.2.2.2.2.2.2.1.length ≤ c 0 + 1) :
    ShcrSimInv S b (bumpPred (keyIndSimPred S) c t) ((embedVal SCS rsOut).2, outAvl) := by
  obtain ⟨h0, _, h2⟩ := bumpPred_online S c hOn
  have hProjS' : projVal shcrStTy (embedVal SCS rsOut).2 = rsOut.2 := projVal_embedVal shcrStTy rsOut.2
  have hProjB' : projVal keyIndStateTy (embedVal SCS rsOut).2.1 = rsOut.2.1 :=
    projVal_embedVal keyIndStateTy rsOut.2.1
  have hRoLen' : (projVal roListLegacyTy outRo).length = outRo.length :=
    congrArg List.length ((embedVal_roList_eq _).symm.trans (embedVal_projVal roListLegacyTy outRo))
  exact ⟨⟨hProjB'.symm ▸ hOnline, hProjB'.symm ▸ hRo'.symm ▸ h2.symm ▸ by omega,
      hProjB'.symm ▸ hRo'.symm ▸ (embedVal_projVal roListLegacyTy outRo).symm ▸ hAvlOut⟩,
    hProjS'.symm ▸ h0.symm ▸ hCnt, hProjS'.symm ▸ h0.symm ▸ hIr, hProjS'.symm ▸ h0.symm ▸ hRr⟩

private theorem runAt2_shcr_eval {Γ : List (Ty pqAtomicSig)} {P R : PT}
    (sK : shcrKindStTy.denote) (p : P.denote) (env : Env Γ)
    (eS : Expr pqAtomicOps Γ (embedTy shcrStTy)) (eP : Expr pqAtomicOps Γ (embedTy P))
    (c : CP [shcrStTy, P] R) (hUnsup : c.queries tlPrimKeyInd.unsupportedW (fun _ => 0) = 0)
    (hS : eS.eval env = sK.1) (hP : eP.eval env = embedVal P p) :
    (runAt2 eS eP (mapComp tlPrimKeyInd c)).eval env =
      embedVal R <$> c.eval (.cons (projVal shcrStTy sK.1) (.cons p .nil)) := by
  rw [runAt2_eval, hS, hP]
  conv_lhs => rw [(embedVal_projVal shcrStTy sK.1).symm]
  exact mapComp_eval tlPrimKeyInd c hUnsup (.cons (projVal shcrStTy sK.1) (.cons p .nil))

private theorem shcrSimInv_of_sameBase {sK : shcrKindStTy.denote} {rsOut : SCS.denote}
    (hOn : isKeyIndOnlineQuery (.inr t) = true) (hInv : ShcrSimInv S b c sK)
    (ctx : ShcrOnlineCtx S b c t sK) (hSame : SameBasePost (projVal shcrStTy sK.1) rsOut) :
    ShcrSimInv S b (bumpPred (keyIndSimPred S) c t) ((embedVal SCS rsOut).2, sK.2) := by
  have hProjS' : projVal shcrStTy (embedVal SCS rsOut).2 = rsOut.2 := projVal_embedVal shcrStTy rsOut.2
  have hProjB' : projVal keyIndStateTy (embedVal SCS rsOut).2.1 = (projVal shcrStTy sK.1).1 :=
    hSame.1 ▸ projVal_embedVal keyIndStateTy rsOut.2.1
  exact ⟨⟨hProjB'.symm ▸ BaseOnlineLenInv.mono_online hOn ctx.hCoreOnline,
      hProjB'.symm ▸ ctx.h2.symm ▸ Nat.le_succ_of_le ctx.hRoLen,
      hProjB'.symm ▸ (by simpa only [ctx.hbSt] using hInv.core_inv.ro_avl)⟩,
    hProjS'.symm ▸ ctx.h0.symm ▸ Nat.le_trans hSame.2.1 (Nat.succ_le_succ hInv.cnt_le),
    hProjS'.symm ▸ hSame.2.2.1.symm ▸ ctx.h0.symm ▸ Nat.le_succ_of_le hInv.ir_le,
    hProjS'.symm ▸ hSame.2.2.2.symm ▸ ctx.h0.symm ▸ Nat.le_succ_of_le hInv.rr_le⟩

private theorem forgetShcrKindActive_embed (rsOut : SCS.denote) (avl : roAvlTy.denote) :
    Prod.map id (forgetShcrKindActive S b) ((embedVal SCS rsOut).1, ((embedVal SCS rsOut).2, avl)) =
      embedVal SCS (rsOut.1, fixShcrLegacySent S b rsOut.2) := by
  dsimp only [Prod.map_apply, id_eq]
  rw [forgetShcrKindActive_eq_embed]
  change ((embedVal SCS rsOut).1,
    embedVal shcrStTy (fixShcrLegacySent S b (projVal shcrStTy (embedVal shcrStTy rsOut.2)))) = _
  rw [projVal_embedVal]
  rfl

private abbrev RoOutA : Type :=
  (embedTy drKeyT).denote × ((embedTy roListLegacyTy).denote × roAvlTy.denote)

/-- Unified simulation and `ShcrSimInv` preservation for `roShadowQueryC` followed by a
post-RO lifted legacy step, shared by both `shcrInitArmPostK` and `shcrAccArmPostK`. -/
private theorem shcrRoPostBranch_sim {PayA MidWrapA : Ty pqAtomicSig} {MidRestT : PT}
    {sK : shcrKindStTy.denote} (hInv : ShcrSimInv S b c sK) (ctx : ShcrOnlineCtx S b c t sK)
    (payA : PayA.denote) (wrapMid : MidWrapA.denote) (mid0 : (B 192).denote) (midRest : MidRestT.denote)
    (postAtom : CA (.prod (embedTy drKeyT) (.prod (embedTy roListLegacyTy) roAvlTy) ::
        embedTy (.prod (B 192) MidRestT) :: MidWrapA :: PayA :: shcrKindStTy ::
        [(pqKeyIndCodec S).Q]) (embedTy SCS))
    (postK postQ : drKeyT.denote → roListLegacyTy.denote → OracleComp PrimBaseSpec SCS.denote)
    (hPostEval : ∀ out : RoOutA,
      postAtom.eval (.cons out (.cons (embedVal (.prod (B 192) MidRestT) (mid0, midRest))
        (.cons wrapMid (.cons payA (.cons sK (.cons ((pqKeyIndCodec S).qenc t) .nil)))))) =
        embedVal SCS <$> postK (projVal drKeyT out.1) (projVal roListLegacyTy out.2.1))
    (hPostSim : ∀ dk roNew, Prod.map id (fixShcrLegacySent S b) <$> postK dk roNew = postQ dk roNew)
    (hPostInv : ∀ out : RoOutA,
      RoCacheAvlInv (keyIndLoopBound b) (keyIndCoreFuels S b).roCap out.2.1 out.2.2 →
      out.2.1.length ≤ (stRoList (projVal shcrStTy sK.1).1).length + 1 →
      ∀ rsOut ∈ support (postK (projVal drKeyT out.1) (projVal roListLegacyTy out.2.1)),
        ShcrSimInv S b (bumpPred (keyIndSimPred S) c t) ((embedVal SCS rsOut).2, out.2.2)) :
    let envMid := Env.cons (t := embedTy (.prod (B 192) MidRestT))
      (embedVal (.prod (B 192) MidRestT) (mid0, midRest))
      (.cons wrapMid (.cons payA (.cons sK (.cons ((pqKeyIndCodec S).qenc t) .nil))))
    let branch : CA _ (.prod (pqKeyIndCodec S).R shcrKindStTy) :=
      .bind (roShadowQueryC tlPrimKeyInd (keyIndCoreFuels S b).roCap
          (shcrRoListAtomicE (.fst .v3)) (.snd .v3) (.fst .v0))
        (.bind postAtom (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd (.snd .v1))))))
    Prod.map id (forgetShcrKindActive S b) <$> branch.eval envMid =
      embedVal SCS <$>
        ((hkdfOrRoC (keyIndLoopBound b) true
          (Γ := [keyIndStateTy, B 192]) (Δ := [keyIndStateTy, B 192])
          .zero (.var (.succ .zero))).eval (.cons (projVal shcrStTy sK.1).1 (.cons mid0 .nil)) >>=
          fun dr => postQ dr.1 dr.2) ∧
    ∀ vs' ∈ support (branch.eval envMid),
      ShcrSimInv S b (bumpPred (keyIndSimPred S) c t) vs'.2 := by
  intro envMid branch
  have hList : (shcrRoListAtomicE (.fst .v3)).eval envMid =
      embedVal roListLegacyTy (stRoList (projVal shcrStTy sK.1).1) := shcrRoListAtomicE_eval _ envMid
  have hLenEq : ((shcrRoListAtomicE (.fst .v3)).eval envMid).length =
      (stRoList (projVal shcrStTy sK.1).1).length := by rw [hList, embedVal_roList_eq]
  obtain ⟨hSimRoRaw, hMemRo⟩ := roShadowQueryC_eval_sim tlPrimKeyInd envMid
    (keyIndLoopBound b) (keyIndCoreFuels S b).roCap
    (shcrRoListAtomicE (.fst .v3)) (.snd .v3) (.fst .v0) (projVal shcrStTy sK.1).1
    (hkdfOrRoC_unsup (keyIndLoopBound b)) hList (hList.symm ▸ hInv.core_inv.ro_avl)
    (hLenEq.symm ▸ ctx.hLtK) (hLenEq.symm ▸ ctx.hRoom)
  refine ⟨by
      have hBody (out : RoOutA) :
          Prod.map id (forgetShcrKindActive S b) <$>
            (postAtom.eval (.cons out envMid) >>= fun x => pure (x.1, (x.2, out.2.2))) =
          embedVal SCS <$> postQ (projVal drKeyT out.1) (projVal roListLegacyTy out.2.1) := by
        rw [hPostEval out, ← hPostSim]
        simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
        exact congrArg (_ >>= ·) (funext fun r =>
          congrArg pure (forgetShcrKindActive_embed r out.2.2))
      dsimp only [branch, Comp.eval, Expr.eval, Env.get, Expr.v0, Expr.v1]
      rw [map_bind]
      refine (congrArg (_ >>= ·) (funext hBody)).trans ?_
      erw [← bind_map_left' (Prod.map id Prod.fst) _
          (fun dr : (embedTy drKeyT).denote × (embedTy roListLegacyTy).denote =>
            embedVal SCS <$> postQ (projVal drKeyT dr.1) (projVal roListLegacyTy dr.2)),
        hSimRoRaw.trans (mapComp_eval tlPrimKeyInd _ (hkdfOrRoC_unsup (keyIndLoopBound b))
          (.cons (projVal shcrStTy sK.1).1 (.cons mid0 .nil))), bind_map_left', map_bind]
      exact congrArg (_ >>= ·) (funext fun y => by
        change embedVal SCS <$> postQ (projVal drKeyT (embedVal drKeyT y.1))
          (projVal roListLegacyTy (embedVal roListLegacyTy y.2)) = _
        simp only [projVal_embedVal]),
    fun vs' hvs' => by
      simp only [branch, Comp.eval, mem_support_bind_iff, Expr.eval, Env.get, Expr.v0, Expr.v1,
        support_pure, Set.mem_singleton_iff] at hvs'
      rcases hvs' with ⟨out, hOutMem, v0, hv0Mem, rfl⟩
      obtain ⟨hAvlOut, hLenOut⟩ := hMemRo out hOutMem
      rw [hPostEval out, support_map, Set.mem_image] at hv0Mem
      rcases hv0Mem with ⟨rsOut, hrsMem, rfl⟩
      exact hPostInv out hAvlOut (hLenEq ▸ hLenOut) rsOut hrsMem⟩

end SharedSim

/-! ## 3. Initiate post arms (`initiateOPK`, `initiateNoOPK`) -/

section InitiatePostHelpers

variable (S : Setup)

private theorem initPayToNatE_v0_eval (N_s : ℕ) {β C : Ty pqAtomicSig}
    (u : Fin S.N_id) (i : Fin N_s) (bu : PreKeyBundleInput)
    (bVal : β.denote) (cVal : C.denote) :
    (initPayToNatE N_s S (Γ := [initPayA S N_s, β, C]) .v0).eval
        (.cons (u, (i, bundleV bu)) (.cons bVal (.cons cVal .nil))) =
      embedVal initQTy (u.val, (i.val, _root_.SignalPqxdh.LegacyCosted.bundleV bu)) := by
  rcases bu with ⟨_, _, _, _, _ | ⟨_, _⟩, _, _, _⟩
  all_goals rfl

private theorem initGuard_fixSent (opk : Bool) {Γ Γx : List PT} [h : Ext Γx Γ] {ρ₁ ρ₂ : Env Γ}
    {x : Var Γx initQTy} (hx : ρ₁.get (h.wk x) = ρ₂.get (h.wk x)) :
    (initGuardE opk (v x)).eval ρ₁ = (initGuardE opk (v x)).eval ρ₂ := by
  cases opk
  all_goals simp [initGuardE, isSomeE, Expr.eval, v, hx]

private theorem initSid_fixSent (opk : Bool) {Γ Γx : List PT} [h : Ext Γx Γ] {ρ₁ ρ₂ : Env Γ}
    {x : Var Γx initQTy} (hx : ρ₁.get (h.wk x) = ρ₂.get (h.wk x)) :
    (initSidE opk (v x)).eval ρ₁ = (initSidE opk (v x)).eval ρ₂ := by
  cases opk
  all_goals simp [initSidE, Expr.eval, v, hx]

private abbrev preCheckCtx : List PT :=
  [keyIndStateTy, sidT, .nat, _root_.SignalPqxdh.LegacyCosted.bundleT]

private theorem preCheckC_eval_congr (K : ℕ) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (st : Var Γ₁ keyIndStateTy) (sid : Var Γ₂ sidT)
    (u : Var Γ₃ .nat) (bu : Var Γ₄ _root_.SignalPqxdh.LegacyCosted.bundleT)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] (env : Env Δ) :
    (preCheckC S K (Δ := Δ) st sid u bu).eval env =
      (preCheckC S K (Γ₁ := preCheckCtx) (Γ₂ := preCheckCtx) (Γ₃ := preCheckCtx)
        (Γ₄ := preCheckCtx) (Δ := preCheckCtx)
        .zero (.succ .zero) (.succ (.succ .zero)) (.succ (.succ (.succ .zero)))).eval
        (.cons ((v st).eval env) (.cons ((v sid).eval env)
          (.cons ((v u).eval env) (.cons ((v bu).eval env) .nil)))) :=
  eval_congr4 st sid u bu env rfl

private theorem checkSigsC_eval_congr (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (st : Var Γ₁ keyIndStateTy) (bu : Var Γ₂ _root_.SignalPqxdh.LegacyCosted.bundleT)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (env : Env Δ) :
    (checkSigsC S K (Δ := Δ) st bu).eval env =
      (checkSigsC S K (Γ₁ := [keyIndStateTy, _root_.SignalPqxdh.LegacyCosted.bundleT])
        (Γ₂ := [keyIndStateTy, _root_.SignalPqxdh.LegacyCosted.bundleT])
        (Δ := [keyIndStateTy, _root_.SignalPqxdh.LegacyCosted.bundleT]) .zero (.succ .zero)).eval
        (.cons ((v st).eval env) (.cons ((v bu).eval env) .nil)) :=
  eval_congr2 st bu env rfl

private abbrev initPreCtx : List PT :=
  [_root_.SignalPqxdh.LegacyCosted.bundleT, .prod .nat principalEntryTy, B 32,
   .prod (B 32) (B 1568)]

private theorem initFinishPreRoC_eval_congr {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (bu : Var Γ₁ _root_.SignalPqxdh.LegacyCosted.bundleT)
    (uE : Var Γ₂ (.prod .nat principalEntryTy))
    (ekSk : Var Γ₃ (B 32)) (sc : Var Γ₄ (.prod (B 32) (B 1568)))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] (env : Env Δ) :
    (initFinishPreRoC (Δ := Δ) bu uE ekSk sc).eval env =
      (initFinishPreRoC (Γ₁ := initPreCtx) (Γ₂ := initPreCtx) (Γ₃ := initPreCtx)
        (Γ₄ := initPreCtx) (Δ := initPreCtx)
        .zero (.succ .zero) (.succ (.succ .zero)) (.succ (.succ (.succ .zero)))).eval
        (.cons ((v bu).eval env) (.cons ((v uE).eval env)
          (.cons ((v ekSk).eval env) (.cons ((v sc).eval env) .nil)))) :=
  eval_congr4 bu uE ekSk sc env rfl

private theorem shcrInitiatePreRoC_fuel_eq {K₁ K₂ : ℕ} {c : Fin 3 → ℕ}
    (opk : Bool) (sL : shcrStTy.denote) (p : initQTy.denote)
    (hInv : BaseOnlineLenInv c sL.1) (hc0 : c 0 ≤ K₁) (hLe : K₁ ≤ K₂) :
    (shcrInitiatePreRoC S K₁ opk).eval (.cons sL (.cons p .nil)) =
      (shcrInitiatePreRoC S K₂ opk).eval (.cons sL (.cons p .nil)) := by
  have hPrin : (stPrinList sL.1).length ≤ K₁ := Nat.le_trans hInv.prin_le hc0
  simp only [shcrInitiatePreRoC, letV, bindV, caseOptV, Comp.eval, pure_bind]
  split_ifs
  · rfl
  · rw [preCheckC_min_eq S _ _ _ _ _ (by simpa [scBase, Expr.eval, v, Ext.wk, Env.get] using hInv)
      hc0 hLe]
    refine congrArg₂ Bind.bind rfl (funext fun pc => ?_)
    cases pc
    · simp [Expr.eval, v_zero_eval]
    · simp only [Expr.eval, v_zero_eval]
      refine congrArg₂ Bind.bind rfl (funext fun _ => congrArg₂ Bind.bind rfl (funext fun _ => ?_))
      rw [checkSigsC_min_eq S _ _ _ (by simpa [scBase, Expr.eval, v, Ext.wk, Env.get] using hPrin) hLe]

private theorem shcrInitiatePreRoC_fixSent_comm (b : QueryBudget) (K : ℕ) (opk : Bool)
    (sL : shcrStTy.denote) (p : initQTy.denote) :
    Sum.map (Prod.map id (fixShcrLegacySent S b)) id <$>
        (shcrInitiatePreRoC S K opk).eval (.cons sL (.cons p .nil)) =
      (shcrInitiatePreRoC S K opk).eval (.cons (fixShcrLegacySent S b sL) (.cons p .nil)) := by
  rcases sL with ⟨bSt, tb, tpk, tsk, cnt, ir, rr, sidx, ch⟩
  have hRNone : ∀ {Γ} (ρ : Env Γ), (rNone (Γ := Γ)).eval ρ = Sum.inl () := fun _ => rfl
  have hSB : ∀ {Γ₁ Γ₂} (ρ₁ : Env Γ₁) (ρ₂ : Env Γ₂),
      (sBytes32 (Γ := Γ₁)).eval ρ₁ = (sBytes32 (Γ := Γ₂)).eval ρ₂ := fun _ _ => rfl
  have hKem : ∀ {Γ₁ Γ₂} (e₁ : E Γ₁ _) (e₂ : E Γ₂ _) (ρ₁ : Env Γ₁) (ρ₂ : Env Γ₂),
      e₁.eval ρ₁ = e₂.eval ρ₂ → (qKemEncaps e₁).eval ρ₁ = (qKemEncaps e₂).eval ρ₂ :=
    fun _ _ _ _ h => congrArg (fun x => (qKemEncaps (Γ := [_]) (.var .zero)).eval (.cons x .nil)) h
  have hGuard : (initGuardE opk (.var (.succ .zero))).eval
        (.cons (t := shcrStTy) (bSt, tb, tpk, tsk, cnt, ir, rr, fixSent S b sidx, ch) (.cons p .nil)) =
      (initGuardE opk (.var (.succ .zero))).eval
        (.cons (t := shcrStTy) (bSt, tb, tpk, tsk, cnt, ir, rr, sidx, ch) (.cons p .nil)) := by
    cases opk
    all_goals rfl
  have hSid : ∀ sidx' : ℕ, (initSidE opk (.var (.succ (.succ .zero)))).eval
        (.cons p.2.2 (.cons (t := shcrStTy) (bSt, tb, tpk, tsk, cnt, ir, rr, sidx', ch) (.cons p .nil))) =
      (initSidE opk (.var .zero)).eval (.cons p .nil) := fun _ => by
    cases opk
    all_goals rfl
  dsimp only [shcrInitiatePreRoC, fixShcrLegacySent]
  simp only [Comp.eval, map_eq_bind_pure_comp, Function.comp_def, hGuard, v, Ext.wk]
  by_cases hG : (initGuardE opk (.var (.succ .zero))).eval
      (.cons (t := shcrStTy) (bSt, tb, tpk, tsk, cnt, ir, rr, sidx, ch) (.cons p .nil)) = true
  · simp [hG, Expr.eval, hRNone, fixShcrLegacySent]
  · have hGf : (initGuardE opk (.var (.succ .zero))).eval
        (.cons (t := shcrStTy) (bSt, tb, tpk, tsk, cnt, ir, rr, sidx, ch) (.cons p .nil)) = false :=
      Bool.eq_false_iff.mpr hG
    simp only [hGf, Bool.false_eq_true, ↓reduceIte, letV_eval_step, bindV, caseOptV, Comp.eval,
      bind_assoc, scBase, Expr.eval, Env.get, hSid]
    rw [preCheckC_eval_congr S K, eq_comm, preCheckC_eval_congr S K, eq_comm]
    simp only [v, Ext.wk, Expr.eval, Env.get]
    refine congrArg₂ Bind.bind rfl (funext fun pc => ?_)
    cases pc with
    | none => simp [hRNone, fixShcrLegacySent]
    | some _ =>
      simp only [bind_assoc]
      refine congrArg₂ Bind.bind (hSB _ _) (funext fun _ =>
        congrArg₂ Bind.bind (hSB _ _) (funext fun _ => ?_))
      rw [checkSigsC_eval_congr S K, eq_comm, checkSigsC_eval_congr S K, eq_comm]
      simp only [v, Ext.wk, Expr.eval, Env.get]
      refine congrArg₂ Bind.bind rfl (funext fun ok => ?_)
      cases ok with
      | false => simp [hRNone, fixShcrLegacySent]
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_assoc]
        refine congrArg₂ Bind.bind (hKem _ _ _ _ (by simp only [Expr.eval, Env.get]))
          (funext fun enc => ?_)
        cases enc with
        | none => simp [hRNone, fixShcrLegacySent]
        | some _ =>
          simp only [bind_assoc]
          rw [initFinishPreRoC_eval_congr, eq_comm, initFinishPreRoC_eval_congr, eq_comm]
          simp only [v, Ext.wk, Expr.eval, Env.get]
          exact congrArg₂ Bind.bind rfl (funext fun _ => by simp)

private theorem shcrInitiatePreRoC_inl_mem (K : ℕ) (opk : Bool) (sL : shcrStTy.denote)
    (p : initQTy.denote) {rsOut : SCS.denote}
    (hMem : Sum.inl rsOut ∈ support ((shcrInitiatePreRoC S K opk).eval (.cons sL (.cons p .nil)))) :
    SameBasePost sL rsOut := by
  rcases sL with ⟨bSt, tb, tpk, tsk, cnt, ir, rr, sidx, ch⟩
  simp only [shcrInitiatePreRoC, letV, bindV, caseOptV, Comp.eval, pure_bind] at hMem
  split_ifs at hMem
  · simp only [support_pure, Set.mem_singleton_iff, Sum.inl.injEq, Expr.eval, v_zero_eval] at hMem
    exact hMem ▸ ⟨rfl, Nat.le_succ _, rfl, rfl⟩
  · simp only [mem_support_bind_iff] at hMem
    rcases hMem with ⟨_ | _, _, hMem⟩
    · simp only [support_pure, Set.mem_singleton_iff, Sum.inl.injEq, Expr.eval, v_eval_cons,
        v_zero_eval] at hMem
      exact hMem ▸ ⟨rfl, Nat.le_succ _, rfl, rfl⟩
    · simp only [Expr.eval, v_zero_eval, mem_support_bind_iff] at hMem
      rcases hMem with ⟨_, _, _, _, ok, _, hMem⟩
      cases ok with
      | false =>
        simp only [Bool.not_false, ↓reduceIte, support_pure, Set.mem_singleton_iff, Sum.inl.injEq,
          v_eval_cons, v_zero_eval] at hMem
        exact hMem ▸ ⟨rfl, Nat.le_succ _, rfl, rfl⟩
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, mem_support_bind_iff] at hMem
        rcases hMem with ⟨_ | _, _, hMem⟩
        · simp only [v_zero_eval, support_pure, Set.mem_singleton_iff, Sum.inl.injEq,
            v_eval_cons] at hMem
          exact hMem ▸ ⟨rfl, Nat.le_refl _, rfl, rfl⟩
        · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hMem
          rcases hMem with ⟨_, _, hEq⟩
          exact nomatch hEq

section Ren9

variable {T₁ T₂ T₃ T₄ T₅ T₆ T₇ T₈ T₉ : PT} {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Γ₇ Γ₈ Γ₉ Δ : List PT}
variable (v₁ : Var Γ₁ T₁) (v₂ : Var Γ₂ T₂) (v₃ : Var Γ₃ T₃) (v₄ : Var Γ₄ T₄) (v₅ : Var Γ₅ T₅)
  (v₆ : Var Γ₆ T₆) (v₇ : Var Γ₇ T₇) (v₈ : Var Γ₈ T₈) (v₉ : Var Γ₉ T₉)
variable [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] [Ext Γ₆ Δ] [Ext Γ₇ Δ] [Ext Γ₈ Δ] [Ext Γ₉ Δ]

private def ren9Var : ∀ {τ}, Var [T₉, T₈, T₇, T₆, T₅, T₄, T₃, T₂, T₁] τ → Var Δ τ
  | _, .zero => Ext.wk v₉
  | _, .succ .zero => Ext.wk v₈
  | _, .succ (.succ .zero) => Ext.wk v₇
  | _, .succ (.succ (.succ .zero)) => Ext.wk v₆
  | _, .succ (.succ (.succ (.succ .zero))) => Ext.wk v₅
  | _, .succ (.succ (.succ (.succ (.succ .zero)))) => Ext.wk v₄
  | _, .succ (.succ (.succ (.succ (.succ (.succ .zero))))) => Ext.wk v₃
  | _, .succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) => Ext.wk v₂
  | _, .succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))) => Ext.wk v₁

private theorem ren9Var_env_get (env : Env Δ) :
    ∀ {τ} (x : Var [T₉, T₈, T₇, T₆, T₅, T₄, T₃, T₂, T₁] τ),
      env.get (ren9Var (Δ := Δ) v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ x) =
        (Env.cons ((v v₉).eval env) (.cons ((v v₈).eval env) (.cons ((v v₇).eval env)
          (.cons ((v v₆).eval env) (.cons ((v v₅).eval env) (.cons ((v v₄).eval env)
            (.cons ((v v₃).eval env) (.cons ((v v₂).eval env) (.cons ((v v₁).eval env) .nil))))))))).get x
  | _, .zero | _, .succ .zero | _, .succ (.succ .zero) | _, .succ (.succ (.succ .zero))
  | _, .succ (.succ (.succ (.succ .zero))) | _, .succ (.succ (.succ (.succ (.succ .zero))))
  | _, .succ (.succ (.succ (.succ (.succ (.succ .zero)))))
  | _, .succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))
  | _, .succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))) => rfl

end Ren9

private abbrev initPostCtx : List PT :=
  [roListLegacyTy, drKeyT, B 32, .prod (B 32) (B 1568), B 32, .prod .nat principalEntryTy,
   _root_.SignalPqxdh.LegacyCosted.bundleT, sidT, keyIndStateTy]

private abbrev initFinishPostRo0 (K : ℕ) : CP initPostCtx RS :=
  initFinishPostRoC S K (Γ₁ := initPostCtx) (Γ₂ := initPostCtx) (Γ₃ := initPostCtx)
    (Γ₄ := initPostCtx) (Γ₅ := initPostCtx) (Γ₆ := initPostCtx) (Γ₇ := initPostCtx)
    (Γ₈ := initPostCtx) (Γ₉ := initPostCtx) (Δ := initPostCtx)
    (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))
    (.succ (.succ (.succ (.succ (.succ .zero))))) (.succ (.succ (.succ (.succ .zero))))
    (.succ (.succ (.succ .zero))) (.succ (.succ .zero)) (.succ .zero) .zero

private theorem initFinishPostRoC_eval_congr (K : ℕ) {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Γ₇ Γ₈ Γ₉ Δ : List PT}
    (st : Var Γ₁ keyIndStateTy) (sid : Var Γ₂ sidT)
    (bu : Var Γ₃ _root_.SignalPqxdh.LegacyCosted.bundleT) (uE : Var Γ₄ (.prod .nat principalEntryTy))
    (ekSk : Var Γ₅ (B 32)) (sc : Var Γ₆ (.prod (B 32) (B 1568))) (ekPk : Var Γ₇ (B 32))
    (dk : Var Γ₈ drKeyT) (roNew : Var Γ₉ roListLegacyTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] [Ext Γ₆ Δ] [Ext Γ₇ Δ] [Ext Γ₈ Δ] [Ext Γ₉ Δ]
    (env : Env Δ) :
    (initFinishPostRoC (Δ := Δ) S K st sid bu uE ekSk sc ekPk dk roNew).eval env =
      (initFinishPostRo0 S K).eval
        (.cons ((v roNew).eval env) (.cons ((v dk).eval env) (.cons ((v ekPk).eval env)
          (.cons ((v sc).eval env) (.cons ((v ekSk).eval env) (.cons ((v uE).eval env)
            (.cons ((v bu).eval env) (.cons ((v sid).eval env) (.cons ((v st).eval env) .nil))))))))) := by
  have hRen : compRename (ren9Var (Δ := Δ) st sid bu uE ekSk sc ekPk dk roNew) (initFinishPostRo0 S K) =
      initFinishPostRoC (Δ := Δ) S K st sid bu uE ekSk sc ekPk dk roNew := rfl
  rw [← hRen]
  exact compRename_eval (initFinishPostRo0 S K) (ren9Var (Δ := Δ) st sid bu uE ekSk sc ekPk dk roNew)
    _ env (ren9Var_env_get st sid bu uE ekSk sc ekPk dk roNew env)

private theorem shcrInitiateC_eq_pre_ro_post (K : ℕ) (opk : Bool)
    (sF : shcrStTy.denote) (p : initQTy.denote) :
    (shcrInitiateC S K opk (Γ₁ := [shcrStTy, initQTy]) (Γ₂ := [shcrStTy, initQTy])
      (Δ := [shcrStTy, initQTy]) .zero (.succ .zero)).eval (.cons sF (.cons p .nil)) =
    (shcrInitiatePreRoC S K opk).eval (.cons sF (.cons p .nil)) >>= fun pre =>
      match pre with
      | .inl rsOut => pure rsOut
      | .inr mid =>
          (hkdfOrRoC K true (Γ := [keyIndStateTy, B 192]) (Δ := [keyIndStateTy, B 192])
            .zero (.var (.succ .zero))).eval (.cons sF.1 (.cons mid.1 .nil)) >>= fun dr =>
            (shcrInitiatePostRoC S K).eval (.cons dr.1 (.cons dr.2 (.cons mid (.cons sF .nil)))) := by
  simp only [shcrInitiateC, shcrInitiatePreRoC, letV, bindV, caseOptV, Comp.eval, pure_bind]
  split_ifs
  · rfl
  · simp only [bind_assoc]
    refine congrArg₂ Bind.bind rfl (funext fun pc => ?_)
    cases pc
    · simp [Expr.eval, v_zero_eval]
    · simp only [Expr.eval, v_zero_eval, bind_assoc]
      refine congrArg₂ Bind.bind rfl (funext fun _ => congrArg₂ Bind.bind rfl (funext fun _ =>
        congrArg₂ Bind.bind rfl (funext fun ok => ?_)))
      cases ok
      · simp [pure_bind, Expr.eval, v_eval_cons, v_zero_eval]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_assoc]
        refine congrArg₂ Bind.bind rfl (funext fun enc => ?_)
        cases enc
        · simp [Expr.eval, v_eval_cons, v_zero_eval]
        · simp only [bind_assoc, initFinishC_true_eq_split S K]
          exact congrArg₂ Bind.bind
            (by rw [initFinishPreRoC_eval_congr, eq_comm, initFinishPreRoC_eval_congr])
            (funext fun _ => by
              simp only [pure_bind, v, Ext.wk, Expr.eval, Env.get, shcrInitiatePostRoC, letV, bindV, Comp.eval]
              exact congrArg₂ Bind.bind (by simp [Ext.wk, Expr.eval]) (funext fun _ =>
                congrArg₂ Bind.bind (by
                  rw [initFinishPostRoC_eval_congr S K, eq_comm, initFinishPostRoC_eval_congr S K]
                  simp [v, Ext.wk, Expr.eval]) (funext fun _ => by
                  simp [shcrFinE, scUpd, scTB, scTPk, scTSk, scCnt, scIR, scRR, scSIdx, scChosen, Expr.eval])))

private theorem shcr1KeyActivePostC_init_eq (K : ℕ) (opk : Bool) {Δ : List PT}
    [Ext [shcrStTy, keyIndQueryTy] Δ] [Ext [keyIndQueryTy] Δ]
    (ρ : Env Δ) (sF : shcrStTy.denote) (u : Fin S.N_id)
    (i : Fin (if opk then S.N_send_opk else S.N_send_no_opk))
    (bu : PreKeyBundleInput)
    (hS : (v (.zero : Var [shcrStTy, keyIndQueryTy] shcrStTy)).eval ρ = sF)
    (hQ : (v (.zero : Var [keyIndQueryTy] keyIndQueryTy)).eval ρ =
      (keyIndCodec S).qenc (initQuery S opk u i bu)) :
    (shcr1KeyActivePostC S K (Γ₁ := [shcrStTy, keyIndQueryTy]) (Γ₂ := [keyIndQueryTy]) (Δ := Δ)
        .zero .zero).eval ρ =
      (shcrInitiateC S K opk (Γ₁ := [shcrStTy, initQTy]) (Γ₂ := [shcrStTy, initQTy])
        (Δ := [shcrStTy, initQTy]) .zero (.succ .zero)).eval
        (.cons sF (.cons (u.val, (i.val, _root_.SignalPqxdh.LegacyCosted.bundleV bu)) .nil)) := by
  cases opk
  all_goals
    simp only [shcr1KeyActivePostC, shcrActivePostTailC, caseSumV, hQ, initQuery, keyIndCodec,
      keyIndQenc, Comp.eval, v_zero_eval]
    refine eval_congr2_head ?_ ?_ ?_ rfl
    · exact Ext.wk (.zero : Var [shcrStTy, keyIndQueryTy] shcrStTy)
    · rfl
    · simpa only [v, Expr.eval, Env.get, Ext.wk] using hS

private theorem shcrInitArmPost_sim_gen (b : QueryBudget) (c : Fin 3 → ℕ) (opk : Bool)
    (sK : shcrKindStTy.denote) (u : Fin S.N_id)
    (i : Fin (if opk then S.N_send_opk else S.N_send_no_opk))
    (bu : PreKeyBundleInput) (hInv : ShcrSimInv S b c sK)
    (hBound : ∀ k, bumpPred (keyIndSimPred S) c (initQuery S opk u i bu) k ≤ keyIndSimBounds b k) :
    let f := keyIndCoreFuels S b
    let t := initQuery S opk u i bu
    let arm := shcrInitArmPostK S f.M_on f.roCap (if opk then S.N_send_opk else S.N_send_no_opk) opk
    Prod.map id (forgetShcrKindActive S b) <$>
        arm.eval (.cons (u, (i, bundleV bu)) (.cons sK (.cons ((pqKeyIndCodec S).qenc t) .nil))) =
      activePostEval S b sK t ∧
    ∀ vs' ∈ support (arm.eval
        (.cons (u, (i, bundleV bu)) (.cons sK (.cons ((pqKeyIndCodec S).qenc t) .nil)))),
      ShcrSimInv S b (bumpPred (keyIndSimPred S) c t) vs'.2 := by
  dsimp only
  set f := keyIndCoreFuels S b
  set t := initQuery S opk u i bu
  set p : initQTy.denote := (u.val, (i.val, _root_.SignalPqxdh.LegacyCosted.bundleV bu))
  set sL : shcrStTy.denote := projVal shcrStTy sK.1
  have hOn := initQuery_online S opk u i bu
  have ctx := mkShcrOnlineCtx hOn hInv hBound
  rw [show activePostEval S b sK t = embedVal SCS <$> (shcrInitiateC S (keyIndLoopBound b) opk
        (Γ₁ := [shcrStTy, initQTy]) (Γ₂ := [shcrStTy, initQTy]) (Δ := [shcrStTy, initQTy])
        .zero (.succ .zero)).eval (.cons (fixShcrLegacySent S b sL) (.cons p .nil)) from
      congrArg (embedVal SCS <$> ·) (shcr1KeyActivePostC_init_eq S (keyIndLoopBound b) opk _ _ u i bu rfl rfl),
    shcrInitiateC_eq_pre_ro_post,
    ← shcrInitiatePreRoC_fuel_eq S opk (fixShcrLegacySent S b sL) p
      ((fixShcrLegacySent_fst S b sL).symm ▸ ctx.hCoreOnline) ctx.hc0 ctx.hM_le,
    ← shcrInitiatePreRoC_fixSent_comm S b f.M_on opk sL p]
  dsimp only [shcrInitArmPostK, Comp.eval]
  rw [runAt2_shcr_eval sK p _ (.fst .v1) (initPayToNatE _ S .v0) (shcrInitiatePreRoC S f.M_on opk)
      (shcrInitiatePreRoC_unsup S f.M_on opk) rfl (initPayToNatE_v0_eval S _ u i bu sK _),
    bind_map_left', bind_map_left']
  refine bind_sim_inv fun pre hPreMem => ?_
  cases pre with
  | inl rsOut =>
    simp only [embedVal, Expr.eval, Env.get, Expr.v0, Expr.v3, Sum.map_inl, map_pure,
      support_pure, Set.mem_singleton_iff]
    exact ⟨congrArg pure (forgetShcrKindActive_embed rsOut sK.2),
      fun _ hvs' => hvs' ▸ shcrSimInv_of_sameBase hOn hInv ctx
        (shcrInitiatePreRoC_inl_mem S f.M_on opk sL p hPreMem)⟩
  | inr mid =>
    rcases mid with ⟨mid0, midRest⟩
    rw [fixShcrLegacySent_fst,
      show embedVal (.sum SCS shcrInitMidTy) (.inr (mid0, midRest)) =
        .inr (embedVal shcrInitMidTy (mid0, midRest)) from rfl]
    dsimp only [Expr.eval, Env.get, Expr.v0, Sum.map_inr]
    exact shcrRoPostBranch_sim (PayA := initPayA S (if opk then S.N_send_opk else S.N_send_no_opk))
      (MidWrapA := .sum (embedTy SCS) (embedTy shcrInitMidTy)) (t := t) hInv ctx
      (u, (i, bundleV bu)) (Sum.inr (embedVal shcrInitMidTy (mid0, midRest))) mid0 midRest
      (runAt4 (.fst .v0) (.fst (.snd .v0)) .v1 (.fst .v4) (mapComp tlPrimKeyInd (shcrInitiatePostRoC S f.M_on)))
      (fun dk roNew => (shcrInitiatePostRoC S f.M_on).eval
        (.cons dk (.cons roNew (.cons (mid0, midRest) (.cons sL .nil)))))
      (fun dk roNew => (shcrInitiatePostRoC S (keyIndLoopBound b)).eval
        (.cons dk (.cons roNew (.cons (mid0, midRest) (.cons (fixShcrLegacySent S b sL) .nil)))))
      (fun out => by
        rw [runAt4_eval]
        simp only [Expr.eval, Env.get, Expr.v0, Expr.v1, Expr.v4]
        conv_lhs => rw [ctx.hsK1, ← embedVal_projVal drKeyT out.1, ← embedVal_projVal roListLegacyTy out.2.1]
        exact mapComp_eval tlPrimKeyInd _ (shcrInitiatePostRoC_unsup S f.M_on)
          (.cons (projVal drKeyT out.1) (.cons (projVal roListLegacyTy out.2.1)
            (.cons (mid0, midRest) (.cons sL .nil)))))
      (fun dk roNew => by
        rw [shcrInitiatePostRoC_fixSent_comm S b f.M_on dk roNew (mid0, midRest) sL]
        simp only [shcrInitiatePostRoC, letV, bindV, Comp.eval, pure_bind]
        rw [initFinishPostRoC_fuel_eq S _ _ _ _ _ _ _ _ _ _
          (by simpa [scBase, Expr.eval, v, Ext.wk, Env.get, fixShcrLegacySent_fst] using ctx.hCoreOnline)
          ctx.hc0 ctx.hM_le])
      (fun out hAvlOut hLenOut _ hrsMem => by
        simp only [shcrInitiatePostRoC, letV, bindV, Comp.eval, pure_bind,
          mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hrsMem
        rcases hrsMem with ⟨_, hrMem, rfl⟩
        obtain ⟨hP, hSp, hOp, hSe, hRe, hUO, hUN, hKy, hRo', hAd⟩ :=
          initFinishPostRoC_mem_support S f.M_on _ _ _ _ _ _ _ _ _ _ hrMem
        simp only [Expr.eval, Env.get, v, Ext.wk] at hP hSp hOp hSe hRe hUO hUN hKy hRo' hAd
        exact shcrSimInv_of_postRo hOn ctx.hRoLen hAvlOut hLenOut
          (baseOnlineLenInv_of_le hOn ctx.hCoreOnline (hP ▸ Nat.le_succ _) (hSp ▸ Nat.le_succ _)
            (hOp ▸ Nat.le_succ _) (hSe ▸ Nat.le_refl _) (hRe ▸ Nat.le_succ _) (hUO ▸ Nat.le_succ _)
            (hUN ▸ Nat.le_succ _) (hKy ▸ Nat.le_succ _) (hAd ▸ Nat.le_succ _))
          hRo' (Nat.succ_le_succ hInv.cnt_le) (Nat.succ_le_succ hInv.ir_le) (Nat.le_succ_of_le hInv.rr_le))

end InitiatePostHelpers

public section

theorem shcrInitOpkArmPost_sim (S : Setup) (b : QueryBudget) (c : Fin 3 → ℕ)
    (sK : shcrKindStTy.denote) (u : Fin S.N_id) (i : Fin S.N_send_opk)
    (bu : _root_.SignalPqxdh.PreKeyBundleInput)
    (hInv : ShcrSimInv S b c sK)
    (hBound : ∀ k, bumpPred (keyIndSimPred S) c (.initiateOPK u i bu) k ≤ keyIndSimBounds b k) :
    let f := keyIndCoreFuels S b
    let t : KeyIndQuery S := .initiateOPK u i bu
    let arm := shcrInitArmPostK S f.M_on f.roCap S.N_send_opk true
    Prod.map id (forgetShcrKindActive S b) <$>
        arm.eval (.cons (u, (i, bundleV bu)) (.cons sK (.cons ((pqKeyIndCodec S).qenc t) .nil))) =
      activePostEval S b sK t ∧
    ∀ vs' ∈ support (arm.eval
        (.cons (u, (i, bundleV bu)) (.cons sK (.cons ((pqKeyIndCodec S).qenc t) .nil)))),
      ShcrSimInv S b (bumpPred (keyIndSimPred S) c t) vs'.2 :=
  shcrInitArmPost_sim_gen S b c true sK u i bu hInv hBound

theorem shcrInitNoOpkArmPost_sim (S : Setup) (b : QueryBudget) (c : Fin 3 → ℕ)
    (sK : shcrKindStTy.denote) (u : Fin S.N_id) (i : Fin S.N_send_no_opk)
    (bu : _root_.SignalPqxdh.PreKeyBundleInput)
    (hInv : ShcrSimInv S b c sK)
    (hBound : ∀ k, bumpPred (keyIndSimPred S) c (.initiateNoOPK u i bu) k ≤ keyIndSimBounds b k) :
    let f := keyIndCoreFuels S b
    let t : KeyIndQuery S := .initiateNoOPK u i bu
    let arm := shcrInitArmPostK S f.M_on f.roCap S.N_send_no_opk false
    Prod.map id (forgetShcrKindActive S b) <$>
        arm.eval (.cons (u, (i, bundleV bu)) (.cons sK (.cons ((pqKeyIndCodec S).qenc t) .nil))) =
      activePostEval S b sK t ∧
    ∀ vs' ∈ support (arm.eval
        (.cons (u, (i, bundleV bu)) (.cons sK (.cons ((pqKeyIndCodec S).qenc t) .nil)))),
      ShcrSimInv S b (bumpPred (keyIndSimPred S) c t) vs'.2 :=
  shcrInitArmPost_sim_gen S b c false sK u i bu hInv hBound

end

/-! ## 4. Accept post arms (`acceptOPK`, `acceptNoOPK`) -/

section AcceptPostHelpers

variable (S : Setup)

private theorem accPayToNatE_eval (N_o : ℕ) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (accPayA S N_o))
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin N_o)
    (hdr : HandshakeHdr) (ρ : Env Γ)
    (he : e.eval ρ = (k, (j, (o, hdrV hdr)))) :
    (accPayToNatE N_o S e).eval ρ =
      embedVal accQTy (k.val, (j.val, (o.val, _root_.SignalPqxdh.LegacyCosted.hdrV hdr))) := by
  dsimp only [accPayToNatE, Expr.eval]
  rw [he]
  rcases hdr with ⟨_, _, _, _ | _, _, _⟩
  all_goals rfl

private theorem compRename_acceptKeysC {Γ Δ : List PT} (r : ∀ {a}, Var Γ a → Var Δ a)
    (inp : E Γ accInpTy) :
    compRename r (acceptKeysC inp) = acceptKeysC (exprRename r inp) := rfl

private theorem compRename_recordRespC (K : ℕ) {Γ Δ : List PT}
    (r : ∀ {a}, Var Γ a → Var Δ a) (pE : E Γ (.prod keyIndRespEntryTy keyIndStateTy)) :
    compRename r (recordRespC S K pE) = recordRespC S K (exprRename r pE) := rfl

attribute [local irreducible] acceptKeysC recordRespC in
private theorem shcrAcceptB_eval_congr (K : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List PT}
    (sV : Var Γ₁ shcrStTy) (xV : Var Γ₂ accQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (env : Env Δ) :
    (shcrAcceptB S K opk (Δ := Δ) sV xV).eval env =
      (shcrAcceptB S K opk (Γ₁ := [shcrStTy, accQTy]) (Γ₂ := [shcrStTy, accQTy])
        (Δ := [shcrStTy, accQTy]) .zero (.succ .zero)).eval
        (.cons ((v sV).eval env) (.cons ((v xV).eval env) .nil)) := by
  refine eval_congr2 sV xV env ?_
  cases opk
  all_goals
    simp only [shcrAcceptB, onBase, acceptOpkB, acceptNoOpkB, Bool.false_eq_true, ↓reduceIte,
      bindV, letV, caseOptV, compRename, compRename_acceptKeysC, compRename_recordRespC]
    rfl

private abbrev findHonestQHdr (K : ℕ) : CP [keyIndStateTy, accQTy] (.opt (.prod .nat principalEntryTy)) :=
  findHonestC S K (Γ := [keyIndStateTy, accQTy]) (Δ := [keyIndStateTy, accQTy])
    .zero (hdIkAPk (qHdr (.var (.succ .zero))))

private theorem findHonestC_qHdr_eval (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (stV : Var Γ₁ keyIndStateTy) (xV : Var Γ₂ accQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (env : Env Δ) :
    (findHonestC S K (Δ := Δ) stV (hdIkAPk (qHdr (v xV)))).eval env =
      (findHonestQHdr S K).eval (.cons ((v stV).eval env) (.cons ((v xV).eval env) .nil)) :=
  eval_congr2 stV xV env rfl

private abbrev respPairTy : PT := .prod keyIndRespEntryTy keyIndStateTy

private def recordRespBody (K : ℕ) {Γ0 : List PT} : CP (respPairTy :: Γ0) keyIndStateTy :=
  letV (.fst (v (.zero : Var (respPairTy :: Γ0) respPairTy))) fun r =>
  bindV (findMV (min K S.N_dh) (stSess (.snd (v (.zero : Var (respPairTy :: Γ0) respPairTy))))
    fun s => partnerC s r) fun found =>
  bindV (caseOptV (v found) sDrKey96 fun s => .ret (seDrRand (v s))) fun dr =>
  .ret (stUpd (.snd (v (.zero : Var (respPairTy :: Γ0) respPairTy)))
    (resps := .cons (reUpd (v r) (drRand := v dr))
      (stResps (.snd (v (.zero : Var (respPairTy :: Γ0) respPairTy))))))

private theorem recordRespC_eval_congr (K : ℕ) {Δ : List PT}
    (pE : E Δ respPairTy) (env : Env Δ) :
    (recordRespC S K pE).eval env =
      (recordRespC S K (Δ := [respPairTy]) (.var .zero)).eval (.cons (pE.eval env) .nil) := by
  dsimp only [recordRespC]
  conv_lhs => rw [letV_eval_step]
  conv_rhs => rw [letV_eval_step]
  change (recordRespBody S K (Γ0 := Δ)).eval _ = (recordRespBody S K (Γ0 := [respPairTy])).eval _
  exact eval_congr2 (Γ₁ := respPairTy :: Δ) (Γ₂ := respPairTy :: Δ) (Δ := respPairTy :: Δ)
    (c0 := recordRespBody S K (Γ0 := [respPairTy])) (c := recordRespBody S K (Γ0 := Δ))
    .zero .zero (.cons (pE.eval env) env) rfl

private theorem recordRespC_mem_support (K : ℕ) {Δ : List PT}
    (pE : E Δ respPairTy) (env : Env Δ) {st2 : keyIndStateTy.denote}
    (hMem : st2 ∈ support ((recordRespC S K pE).eval env)) :
    let st1 := (pE.eval env).2
    stPrinList st2 = stPrinList st1 ∧ stSpksList st2 = stSpksList st1 ∧
    stOpksList st2 = stOpksList st1 ∧ stSessList st2 = stSessList st1 ∧
    (stRespsList st2).length = (stRespsList st1).length + 1 ∧
    stUsedOList st2 = stUsedOList st1 ∧ stUsedNList st2 = stUsedNList st1 ∧
    stKybList st2 = stKybList st1 ∧ stRoList st2 = stRoList st1 ∧
    stAdvList st2 = stAdvList st1 := by
  dsimp only [recordRespC] at hMem
  rw [letV_eval_step, letV_eval_step, bindV_eval, mem_support_bind_iff] at hMem
  rcases hMem with ⟨_, _, hMem⟩
  rw [bindV_eval, mem_support_bind_iff] at hMem
  rcases hMem with ⟨_, _, hMem⟩
  rw [Comp.eval, support_pure, Set.mem_singleton_iff] at hMem
  dsimp only [stUpd, stSecb, stPrin, stSpks, stOpks, stSess, stResps, stUsedO, stUsedN, stKyb, stRo,
    stAdv, v, Ext.wk, Expr.eval] at hMem
  simp only [Env.get] at hMem
  rw [hMem]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Canonical post-recording tail shared by `shcrAcceptB` and `shcrAcceptPostRoC`. -/
private def shcrAccTailC (K : ℕ) {Γ₁ Γ₂ Δ : List PT} (r : Var Γ₁ SCS) (x : Var Γ₂ accQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] : CP Δ SCS :=
  .ite (isNoneRespE (.fst (v r))) (.ret (v r)) <|
  caseOptV (eFind K (stSpks (scBase (.snd (v r)))) fun e =>
      nat2Eq (.fst (v e)) (.pair (qK (v x)) (qJ (v x))))
    (.ret (v r)) fun bE =>
  bindV (qKemDecaps (.pair (sbPqspkSk (.snd (v bE))) (hdKemCt (qHdr (v x))))) fun ss? =>
  caseOptV (v ss?) (.ret (v r)) fun ss =>
  .ret (.pair (.fst (v r)) (scUpd (.snd (v r)) (rR := .cons
    (.pair (.nat 0)
      (.pair (qK (v x)) (.pair (qJ (v x)) (.pair (sbPqspkPk (.snd (v bE)))
        (.pair (sbPqspkSk (.snd (v bE))) (.pair (hdKemCt (qHdr (v x))) (v ss)))))))
    (scRR (.snd (v r))))))

private abbrev shcrAccTail0 (K : ℕ) : CP [SCS, accQTy] SCS :=
  shcrAccTailC K (Γ₁ := [SCS, accQTy]) (Γ₂ := [SCS, accQTy]) (Δ := [SCS, accQTy]) .zero (.succ .zero)

private theorem shcrAccTailC_eval_congr (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (r : Var Γ₁ SCS) (x : Var Γ₂ accQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (env : Env Δ) :
    (shcrAccTailC K r x).eval env =
      (shcrAccTail0 K).eval (.cons ((v r).eval env) (.cons ((v x).eval env) .nil)) :=
  eval_congr2 (c0 := shcrAccTail0 K) r x env rfl

private theorem shcrAccTailC_sim (b : QueryBudget) {K₁ K₂ : ℕ}
    (resp : keyIndRespTy.denote) (sL : shcrStTy.denote) (p : accQTy.denote)
    (hFind : (stSpksList sL.1).take K₁ = (stSpksList sL.1).take K₂) :
    PreSim (shcrAccTail0 K₁) (shcrAccTail0 K₂)
      (.cons (resp, sL) (.cons p .nil)) (.cons (resp, fixShcrLegacySent S b sL) (.cons p .nil))
      (Prod.map id (fixShcrLegacySent S b))
      (fun out => out.2.1 = sL.1 ∧ out.2.2.2.2.2.1 = sL.2.2.2.2.1 ∧
        out.2.2.2.2.2.2.1 = sL.2.2.2.2.2.1 ∧
        out.2.2.2.2.2.2.2.1.length ≤ sL.2.2.2.2.2.2.1.length + 1) := by
  let Q (out : SCS.denote) : Prop := out.2.1 = sL.1 ∧ out.2.2.2.2.2.1 = sL.2.2.2.2.1 ∧
    out.2.2.2.2.2.2.1 = sL.2.2.2.2.2.1 ∧ out.2.2.2.2.2.2.2.1.length ≤ sL.2.2.2.2.2.2.1.length + 1
  have hRet : ∀ {Γ' : List PT} [Ext [SCS, accQTy] Γ'] {ρ₁ ρ₂ : Env Γ'},
      (v (.zero : Var [SCS, accQTy] SCS)).eval ρ₁ = (resp, sL) →
      (v (.zero : Var [SCS, accQTy] SCS)).eval ρ₂ = (resp, fixShcrLegacySent S b sL) →
      PreSim (.ret (v (.zero : Var [SCS, accQTy] SCS))) (.ret (v (.zero : Var [SCS, accQTy] SCS)))
        ρ₁ ρ₂ (Prod.map id (fixShcrLegacySent S b)) Q := fun h1 h2 =>
    preSim_ret (by simp only [h1, h2, Prod.map_apply, id_eq]) (h1 ▸ ⟨rfl, rfl, rfl, Nat.le_succ _⟩)
  unfold shcrAccTail0 shcrAccTailC
  exact preSim_ite (by simp only [isNoneRespE, eCaseSum, Expr.eval, v_zero_eval])
    (hRet (v_zero_eval _ _) (v_zero_eval _ _)) (preSim_caseOptV (by
      simp only [eFind, stSpks, nat2Eq, Expr.eval, v_zero_eval, fixShcrLegacySent_fst]
      exact congrArg (List.find? _) hFind)
    (hRet (v_zero_eval _ _) (v_zero_eval _ _)) fun _ => preSim_bindV (by
      simp only [qKemDecaps, Comp.eval]
      exact congrArg _ (by simp only [qHdr, Expr.eval, v_eval_cons, v_succ_eval, v_zero_eval])) fun _ =>
    preSim_caseOptV (by simp only [v_zero_eval])
      (hRet (by simp only [v_eval_cons, v_zero_eval]) (by simp only [v_eval_cons, v_zero_eval])) fun _ => by
        rcases sL with ⟨_, _, _, _, _, _, _, _, _⟩
        exact preSim_ret
          (by simp only [Prod.map_apply, id_eq, qK, qJ, qHdr, Expr.eval, v_eval_cons, v_succ_eval,
            v_zero_eval, fixShcrLegacySent])
          (by simp only [Expr.eval, v_eval_cons, v_zero_eval, List.length_cons, Nat.le_refl, and_self]))

private abbrev withRo (st : keyIndStateTy.denote) (ro : roListLegacyTy.denote) :
    keyIndStateTy.denote :=
  (st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2.1,
   st.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.1, ro, st.2.2.2.2.2.2.2.2.2.2)

private def mkAccRespEntry (opk : Bool) (p : accQTy.denote)
    (kE : (Ty.prod .nat principalEntryTy).denote)
    (bE : (Ty.prod (.prod .nat .nat) spkBundleEntryTy).denote)
    (opkPk? : (Ty.opt (B 32)).denote)
    (sh : (Ty.opt (.prod .nat principalEntryTy)).denote) (dk : drKeyT.denote) :
    keyIndRespEntryTy.denote :=
  let sid : sidT.denote :=
    if opk then .inr (.inr (.inl (p.1, (p.2.1, p.2.2.1))))
    else .inr (.inr (.inr (p.1, (p.2.1, p.2.2.1))))
  (sid, (kE.2.2.1, (bE.2.2.1, (opkPk?, (bE.2.2.2.2.2.1, (p.2.2.2,
    (sh.isSome, (dk, (dk, (false, false))))))))))

private def mkAccResp (sh2 : (Ty.opt (.prod .nat principalEntryTy)).denote)
    (dk : drKeyT.denote) : keyIndRespTy.denote :=
  match sh2 with
  | none => (rDrKey (Γ := [drKeyT]) (.var .zero)).eval (.cons dk .nil)
  | some _ => (rAccFresh (Γ := [])).eval .nil

private theorem shcrAcceptPostRoC_eval (K : ℕ) (opk : Bool)
    (dk : drKeyT.denote) (roNew : roListLegacyTy.denote)
    (mid : shcrAccMidTy.denote) (sL : shcrStTy.denote) (p : accQTy.denote) :
    (shcrAcceptPostRoC S K opk).eval
      (.cons dk (.cons roNew (.cons mid (.cons sL (.cons p .nil))))) =
    (findHonestQHdr S K).eval (.cons sL.1 (.cons p .nil)) >>= fun sh =>
      (recordRespC S K (Δ := [respPairTy]) (.var .zero)).eval
        (.cons (mkAccRespEntry opk p mid.2.2.1 mid.2.2.2.1 mid.2.2.2.2 sh dk,
          withRo mid.2.1 roNew) .nil) >>= fun st2 =>
      (findHonestQHdr S K).eval (.cons sL.1 (.cons p .nil)) >>= fun sh2 =>
      (shcrAccTail0 K).eval (.cons (mkAccResp sh2 dk, (st2, sL.2)) (.cons p .nil)) := by
  rcases sL with ⟨_, _, _, _, _, _, _, _, _⟩
  rcases mid with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _⟩, _, _, _⟩
  dsimp only [shcrAcceptPostRoC]
  iterate 5 rw [letV_eval_step]
  rw [bindV_eval]
  refine congrArg₂ Bind.bind (findHonestC_qHdr_eval S K _ _ _) (funext fun sh => ?_)
  rw [bindV_eval]
  refine congrArg₂ Bind.bind (by
      rw [recordRespC_eval_congr S K]
      refine congrArg ((recordRespC S K _).eval) ?_
      cases opk
      all_goals cases sh
      all_goals
        simp only [withRo, mkAccRespEntry, Bool.false_eq_true, ↓reduceIte, Option.isSome, qKJO, qK,
          qJ, qO, qHdr, isSomeE, Expr.eval, Env.get, v, Ext.wk])
    (funext fun _ => by
      rw [bindV_eval]
      refine congrArg₂ Bind.bind (findHonestC_qHdr_eval S K _ _ _) (funext fun sh2 => by
        rw [letV_eval_step]
        refine (shcrAccTailC_eval_congr K (.zero : Var (_ :: _) SCS) (.zero : Var [accQTy] accQTy) _).trans ?_
        cases sh2
        all_goals rfl))

private theorem shcrAcceptPreRoC_sim {K₁ K₂ : ℕ} {c : Fin 3 → ℕ}
    (opk : Bool) (sL : shcrStTy.denote) (p : accQTy.denote)
    (hInv : BaseOnlineLenInv c sL.1) (hc0 : c 0 ≤ K₁) (hLe : K₁ ≤ K₂) :
    PreSim (shcrAcceptPreRoC S K₁ opk) (shcrAcceptPreRoC S K₂ opk)
      (.cons sL (.cons p .nil)) (.cons sL (.cons p .nil)) id
      (fun o => match o with
        | none => True
        | some mid => stPrinList mid.2.1 = stPrinList sL.1 ∧ stSpksList mid.2.1 = stSpksList sL.1 ∧
            (stOpksList mid.2.1).length ≤ (stOpksList sL.1).length ∧
            stSessList mid.2.1 = stSessList sL.1 ∧ stRespsList mid.2.1 = stRespsList sL.1 ∧
            (stUsedOList mid.2.1).length ≤ (stUsedOList sL.1).length + 1 ∧
            (stUsedNList mid.2.1).length ≤ (stUsedNList sL.1).length + 1 ∧
            (stKybList mid.2.1).length ≤ (stKybList sL.1).length + 1 ∧
            stAdvList mid.2.1 = stAdvList sL.1) := by
  have hPrin := Nat.le_trans hInv.prin_le hc0
  have hSpks := Nat.le_trans hInv.spks_le hc0
  have hOpks := Nat.le_trans hInv.opks_le hc0
  have hKyb := Nat.le_trans hInv.kyb_le hc0
  cases opk
  all_goals
    simp only [shcrAcceptPreRoC, coreAcceptPreRoC, Bool.false_eq_true, ↓reduceIte]
    refine preSim_letV_eq rfl fun st hst => preSim_ite rfl (preSim_ret rfl trivial) ?_
    have hst' : st = sL.1 := hst
    subst hst'
    refine preSim_ite (eAny_eq_of_le _ _ _ (by
          first
          | exact Nat.le_trans hInv.usedN_le hc0
          | exact Nat.le_trans hInv.usedO_le hc0) hLe)
      (preSim_ret rfl trivial)
      (preSim_bindV (koskSenderOkC_min_eq S _ _ _ hInv hc0 hLe) fun _ =>
      preSim_ite rfl (preSim_ret rfl trivial)
        (preSim_caseOptV (eFind_eq_of_le _ _ _ hPrin hLe) (preSim_ret rfl trivial) fun _ =>
        preSim_caseOptV (eFind_eq_of_le _ _ _ hSpks hLe) (preSim_ret rfl trivial) fun _ => ?_))
    try refine preSim_caseOptV (eFind_eq_of_le _ _ _ hOpks hLe) (preSim_ret rfl trivial) fun _ =>
      preSim_ite rfl (preSim_ret rfl trivial) ?_
    refine preSim_letV_eq (kyberCheckE_min_eq _ _ _ hKyb hLe) fun _ hkc =>
      preSim_bind_opt rfl (fun _ => preSim_ret rfl trivial) fun _ _ =>
      preSim_bind_opt rfl (fun _ => preSim_ret rfl trivial) fun _ _ =>
      preSim_bindV rfl fun _ => preSim_bindV rfl fun _ => preSim_bindV rfl fun _ => ?_
  · refine preSim_ret rfl ?_
    simp only [stKyb, v, Ext.wk, Expr.eval, Env.get, hkc]
    exact ⟨rfl, rfl, Nat.le_refl _, rfl, rfl, Nat.le_succ _, Nat.le_refl _,
      kyberCheckE_snd_len_le K₁ _ _ _, rfl⟩
  · refine preSim_bindV rfl fun _ => preSim_ret (by
        dsimp only [id, Expr.eval, stUpd, stMk]
        rw [eMap_eq_of_le _ _ _ hOpks hLe]) ?_
    simp only [stOpks, stKyb, v, Ext.wk, Expr.eval, Env.get, hkc]
    exact ⟨rfl, rfl, eMap_len_le K₁ _ _ _, rfl, rfl, Nat.le_refl _,
      Nat.le_succ _, kyberCheckE_snd_len_le K₁ _ _ _, rfl⟩

private theorem shcrAcceptPostRoC_sim (b : QueryBudget) {K₁ K₂ : ℕ} (opk : Bool)
    (dk : drKeyT.denote) (roNew : roListLegacyTy.denote)
    (mid : shcrAccMidTy.denote) (sL : shcrStTy.denote) (p : accQTy.denote)
    (hPrin : (stPrinList sL.1).length ≤ K₁) (hSess : (stSessList mid.2.1).length ≤ K₁)
    (hSpks : (stSpksList mid.2.1).length ≤ K₁) (hLe : K₁ ≤ K₂) :
    Prod.map id (fixShcrLegacySent S b) <$>
        (shcrAcceptPostRoC S K₁ opk).eval (.cons dk (.cons roNew (.cons mid (.cons sL (.cons p .nil))))) =
      (shcrAcceptPostRoC S K₂ opk).eval
        (.cons dk (.cons roNew (.cons mid (.cons (fixShcrLegacySent S b sL) (.cons p .nil))))) := by
  rw [shcrAcceptPostRoC_eval, shcrAcceptPostRoC_eval, fixShcrLegacySent_fst,
    findHonestC_min_eq S _ _ _ (by simpa only [v, Ext.wk, Expr.eval, Env.get] using hPrin) hLe, map_bind]
  refine congrArg₂ Bind.bind rfl (funext fun _ => ?_)
  rw [recordRespC_min_eq S _ _ (by simpa only [stSessList, Expr.eval, Env.get] using hSess) hLe, map_bind]
  refine bind_congr_support _ _ _ fun st2 hst2 => ?_
  have hSp2 := (recordRespC_mem_support S K₂ _ _ hst2).2.1
  dsimp only [Expr.eval, Env.get] at hSp2
  rw [map_bind]
  refine congrArg₂ Bind.bind rfl (funext fun sh2 => ?_)
  rw [show (st2, (fixShcrLegacySent S b sL).2) = fixShcrLegacySent S b (st2, sL.2) by
    rcases sL with ⟨_, _, _, _, _, _, _, _, _⟩
    rfl]
  exact (shcrAccTailC_sim S b (mkAccResp sh2 dk) (st2, sL.2) p (by
    rw [List.take_of_length_le (hSp2.symm ▸ hSpks),
      List.take_of_length_le (Nat.le_trans (hSp2.symm ▸ hSpks) hLe)])).1

section AccStepCombinators

variable {Γ : List PT} {σ : PT} {env : Env Γ}
variable {tail : RS.denote → OracleComp PrimBaseSpec SCS.denote}
variable {cont : Option shcrAccMidTy.denote → OracleComp PrimBaseSpec SCS.denote}

private theorem accStep_letV {e : E Γ σ} {k₁ : Var (σ :: Γ) σ → CP (σ :: Γ) RS}
    {k₂ : Var (σ :: Γ) σ → CP (σ :: Γ) (.opt shcrAccMidTy)}
    (hk : (k₁ .zero).eval (.cons (e.eval env) env) >>= tail =
      (k₂ .zero).eval (.cons (e.eval env) env) >>= cont) :
    (letV e k₁).eval env >>= tail = (letV e k₂).eval env >>= cont :=
  letV_eval_step e k₁ env ▸ letV_eval_step e k₂ env ▸ hk

private theorem accStep_bindV {m : CP Γ σ} {k₁ : Var (σ :: Γ) σ → CP (σ :: Γ) RS}
    {k₂ : Var (σ :: Γ) σ → CP (σ :: Γ) (.opt shcrAccMidTy)}
    (hk : ∀ x, (k₁ .zero).eval (.cons x env) >>= tail = (k₂ .zero).eval (.cons x env) >>= cont) :
    (bindV m k₁).eval env >>= tail = (bindV m k₂).eval env >>= cont := by
  simpa only [bindV_eval, bind_assoc] using congrArg (m.eval env >>= ·) (funext hk)

private theorem accStep_ite_none {c : E Γ .bool} {stE : E Γ keyIndStateTy}
    {f₁ : CP Γ RS} {f₂ : CP Γ (.opt shcrAccMidTy)} (hNone : tail (Sum.inl (), stE.eval env) = cont none)
    (hf : f₁.eval env >>= tail = f₂.eval env >>= cont) :
    (Comp.ite c (.ret (rs rNone stE)) f₁).eval env >>= tail =
      (Comp.ite c (.ret .none) f₂).eval env >>= cont := by
  rw [ite_eval, ite_eval]
  split_ifs
  · simpa only [Comp.eval, Expr.eval, rs, rNone, pure_bind] using hNone
  · exact hf

private theorem accStep_caseOptV_none {o : E Γ (.opt σ)} {stE : E Γ keyIndStateTy}
    {s₁ : Var (σ :: Γ) σ → CP (σ :: Γ) RS} {s₂ : Var (σ :: Γ) σ → CP (σ :: Γ) (.opt shcrAccMidTy)}
    (hNone : tail (Sum.inl (), stE.eval env) = cont none)
    (hs : ∀ a, (s₁ .zero).eval (.cons a env) >>= tail = (s₂ .zero).eval (.cons a env) >>= cont) :
    (caseOptV o (.ret (rs rNone stE)) s₁).eval env >>= tail =
      (caseOptV o (.ret .none) s₂).eval env >>= cont := by
  rw [caseOptV_eval, caseOptV_eval]
  cases o.eval env
  · simpa only [Comp.eval, Expr.eval, rs, rNone, pure_bind] using hNone
  · exact hs _

private theorem accStep_bind_opt_none {m : CP Γ (.opt σ)} {stE : E (.opt σ :: Γ) keyIndStateTy}
    {s₁ : Var (σ :: .opt σ :: Γ) σ → CP (σ :: .opt σ :: Γ) RS}
    {s₂ : Var (σ :: .opt σ :: Γ) σ → CP (σ :: .opt σ :: Γ) (.opt shcrAccMidTy)}
    (hNone : ∀ o, tail (Sum.inl (), stE.eval (.cons o env)) = cont none)
    (hs : ∀ o a, (s₁ .zero).eval (.cons a (.cons o env)) >>= tail =
      (s₂ .zero).eval (.cons a (.cons o env)) >>= cont) :
    (bindV m fun o => caseOptV (v o) (.ret (rs rNone stE)) s₁).eval env >>= tail =
      (bindV m fun o => caseOptV (v o) (.ret .none) s₂).eval env >>= cont :=
  accStep_bindV fun o => accStep_caseOptV_none (hNone o) (hs o)

end AccStepCombinators

private theorem shcrAccept_roPost_eq (K : ℕ) (opk : Bool) (sF : shcrStTy.denote) (p : accQTy.denote)
    (kE : (Ty.prod .nat principalEntryTy).denote)
    (bE : (Ty.prod (.prod .nat .nat) spkBundleEntryTy).denote)
    (opkPk? : (Ty.opt (B 32)).denote) (stMid : keyIndStateTy.denote)
    {Γ Γs Γx Γk Γb : List PT} [Ext Γs Γ] [Ext Γx Γ] [Ext Γk Γ] [Ext Γb Γ]
    (secE : E Γ (B 192)) (st1E : E (.prod drKeyT roListLegacyTy :: Γ) keyIndStateTy)
    (stV : Var Γs keyIndStateTy) (xV : Var Γx accQTy)
    (kEV : Var Γk (.prod .nat principalEntryTy))
    (bEV : Var Γb (.prod (.prod .nat .nat) spkBundleEntryTy))
    (opkPkE : E (.opt (.prod .nat principalEntryTy) :: keyIndStateTy :: .prod drKeyT roListLegacyTy :: Γ)
      (.opt (B 32)))
    (env : Env Γ) (hSt1 : ∀ dr, st1E.eval (.cons dr env) = withRo stMid dr.2)
    (hVars : (v stV).eval env = sF.1 ∧ (v xV).eval env = p ∧ (v kEV).eval env = kE ∧
      (v bEV).eval env = bE := by exact ⟨rfl, rfl, rfl, rfl⟩)
    (hOpkPk : ∀ dr st1 sh, opkPkE.eval (.cons sh (.cons st1 (.cons dr env))) = opkPk? :=
      by exact fun _ _ _ => rfl) :
    let body : CP Γ RS :=
      bindV (hkdfOrRoC K true stV secE) fun dr => letV st1E fun st1 =>
      bindV (findHonestC S K stV (hdIkAPk (qHdr (v xV)))) fun sh =>
      bindV (recordRespC S K (.pair (reMk
        (if opk then .inr (.inr (.inl (qKJO (v xV)))) else .inr (.inr (.inr (qKJO (v xV)))))
        (peIkAPk (.snd (v kEV))) (sbSpkPk (.snd (v bEV))) opkPkE (sbPqspkPk (.snd (v bEV)))
        (qHdr (v xV)) (isSomeE (v sh)) (.fst (v dr)) (.fst (v dr)) (.bool false) (.bool false))
        (v st1))) fun st2 =>
      bindV (findHonestC S K stV (hdIkAPk (qHdr (v xV)))) fun sh2 =>
      .ret (rs (eCaseOpt (v sh2) (rDrKey (.fst (v dr))) fun _ => rAccFresh) (v st2))
    let mid : shcrAccMidTy.denote := (secE.eval env, (stMid, (kE, (bE, opkPk?))))
    (body.eval env >>= fun g1 => (shcrAccTail0 K).eval (.cons (g1.1, (g1.2, sF.2)) (.cons p .nil))) =
    (hkdfOrRoC K true (Γ := [keyIndStateTy, B 192]) (Δ := [keyIndStateTy, B 192])
        .zero (.var (.succ .zero))).eval (.cons sF.1 (.cons mid.1 .nil)) >>= fun dr =>
      (shcrAcceptPostRoC S K opk).eval (.cons dr.1 (.cons dr.2 (.cons mid (.cons sF (.cons p .nil))))) := by
  obtain ⟨hStV, hXV, hKE, hBE⟩ := hVars
  dsimp only
  rw [bindV_eval, bind_assoc, hkdfOrRoC_eval_congr K, hStV]
  refine congrArg₂ Bind.bind rfl (funext fun dr => ?_)
  rw [letV_eval_step, shcrAcceptPostRoC_eval, bindV_eval, bind_assoc]
  have hFH : ∀ {Δ' : List PT} [Ext Γs Δ'] [Ext Γx Δ'] {ρ : Env Δ'},
      (v stV).eval ρ = sF.1 → (v xV).eval ρ = p →
      (findHonestC S K stV (hdIkAPk (qHdr (v xV)))).eval ρ =
        (findHonestQHdr S K).eval (.cons sF.1 (.cons p .nil)) := fun h1 h2 => by
    rw [findHonestC_qHdr_eval S K, h1, h2]
  refine congrArg₂ Bind.bind (hFH hStV hXV) (funext fun sh => by
    rw [bindV_eval, bind_assoc]
    refine congrArg₂ Bind.bind (by
        rw [recordRespC_eval_congr S K]
        refine congrArg ((recordRespC S K _).eval) ?_
        cases opk
        all_goals cases sh
        all_goals
          simp only [mkAccRespEntry, Bool.false_eq_true, ↓reduceIte, Option.isSome, qKJO, qK,
            qJ, qO, qHdr, isSomeE, Expr.eval, v_eval_cons, v_zero_eval, hXV, hKE, hBE, hOpkPk, hSt1])
      (funext fun _ => by
        rw [bindV_eval, bind_assoc]
        refine congrArg₂ Bind.bind (hFH hStV hXV) (funext fun sh2 => by
          simp only [Comp.eval, pure_bind]
          cases sh2
          all_goals simp [mkAccResp, rs, eCaseOpt, rDrKey, rAccFresh, Expr.eval, v_eval_cons, v_zero_eval])))

private theorem shcrAcceptB_eq_pre_ro_post (K : ℕ) (opk : Bool)
    (sF : shcrStTy.denote) (p : accQTy.denote) :
    (shcrAcceptB S K opk (Γ₁ := [shcrStTy, accQTy]) (Γ₂ := [shcrStTy, accQTy])
      (Δ := [shcrStTy, accQTy]) .zero (.succ .zero)).eval (.cons sF (.cons p .nil)) =
    (shcrAcceptPreRoC S K opk).eval (.cons sF (.cons p .nil)) >>= fun pre =>
      match pre with
      | none => pure (Sum.inl (), sF)
      | some mid =>
          (hkdfOrRoC K true (Γ := [keyIndStateTy, B 192]) (Δ := [keyIndStateTy, B 192])
            .zero (.var (.succ .zero))).eval (.cons sF.1 (.cons mid.1 .nil)) >>= fun dr =>
            (shcrAcceptPostRoC S K opk).eval
              (.cons dr.1 (.cons dr.2 (.cons mid (.cons sF (.cons p .nil))))) := by
  let tail : RS.denote → OracleComp PrimBaseSpec SCS.denote :=
    fun g1 => (shcrAccTail0 K).eval (.cons (g1.1, (g1.2, sF.2)) (.cons p .nil))
  have hN : ∀ {Γ' : List PT} {ρ : Env Γ'} {stE : E Γ' keyIndStateTy},
      stE.eval ρ = sF.1 → tail (Sum.inl (), stE.eval ρ) = pure (Sum.inl (), sF) := fun h => by
    rw [h]
    rcases sF with ⟨_, _, _, _, _, _, _, _, _⟩
    simp only [tail, shcrAccTail0, shcrAccTailC, Comp.eval, isNoneRespE, eCaseSum, Expr.eval,
      v_zero_eval, ↓reduceIte]
  rw [show (shcrAcceptB S K opk (Γ₁ := [shcrStTy, accQTy]) (Γ₂ := [shcrStTy, accQTy])
        (Δ := [shcrStTy, accQTy]) .zero (.succ .zero)).eval (.cons sF (.cons p .nil)) =
      (letV (scBase (v (.zero : Var [shcrStTy, accQTy] shcrStTy))) fun g =>
        if opk then acceptOpkB true S K g (.succ .zero : Var [shcrStTy, accQTy] accQTy)
        else acceptNoOpkB true S K g (.succ .zero : Var [shcrStTy, accQTy] accQTy)).eval
        (.cons sF (.cons p .nil)) >>= tail by
      dsimp only [shcrAcceptB, onBase, tail]
      rw [bindV_eval, bindV_eval, bind_assoc]
      refine congrArg₂ Bind.bind rfl (funext fun _ => (pure_bind _ _).trans ?_)
      refine (shcrAccTailC_eval_congr K (.zero : Var (_ :: _) SCS)
        (.zero : Var [accQTy] accQTy) _).trans ?_
      rcases sF with ⟨_, _, _, _, _, _, _, _, _⟩
      rfl]
  dsimp only [shcrAcceptPreRoC]
  refine accStep_letV ?_
  cases opk
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte, acceptNoOpkB, acceptOpkB, coreAcceptPreRoC]
    refine accStep_ite_none (hN rfl) (accStep_ite_none (hN rfl) (accStep_bindV fun _ =>
      accStep_ite_none (hN rfl) (accStep_caseOptV_none (hN rfl) fun kE =>
      accStep_caseOptV_none (hN rfl) fun bE => ?_)))
    try refine accStep_caseOptV_none (hN rfl) fun oE => accStep_ite_none (hN rfl) ?_
    refine accStep_letV (accStep_bind_opt_none (fun _ => hN rfl) fun _ _ =>
      accStep_bind_opt_none (fun _ => hN rfl) fun _ _ =>
      accStep_bindV fun _ => accStep_bindV fun _ => accStep_bindV fun _ => ?_)
  · conv_rhs => simp only [Comp.eval, Expr.eval, pure_bind]
    exact shcrAccept_roPost_eq S K false sF p kE bE none _ _ _ _ _ _ _ _ _
      (fun _ => by simp only [withRo, stKyb, qKJO, qK, qJ, qO, v, Ext.wk, Expr.eval, Env.get])
  · refine accStep_bindV fun _ => ?_
    conv_rhs => simp only [Comp.eval, Expr.eval, pure_bind]
    exact shcrAccept_roPost_eq S K true sF p kE bE (some oE.2.2.1) _ _ _ _ _ _ _ _ _
      (fun _ => by
        simp only [withRo, stOpks, stKyb, qKJO, qK, qJ, qO, eMap, nat3Eq, nat2Eq, natEq,
          v, Ext.wk, Expr.eval, Env.get])

private theorem shcrAccArmPost_sim_gen (b : QueryBudget) (c : Fin 3 → ℕ) (opk : Bool)
    (sK : shcrKindStTy.denote) (k : Fin S.N_id) (j : Fin S.N_recv)
    (o : Fin (if opk then S.N_opk else S.N_no_opk)) (hdr : HandshakeHdr)
    (hInv : ShcrSimInv S b c sK)
    (hBound : ∀ idx, bumpPred (keyIndSimPred S) c (accQuery S opk k j o hdr) idx ≤
      keyIndSimBounds b idx) :
    let f := keyIndCoreFuels S b
    let t := accQuery S opk k j o hdr
    let arm := shcrAccArmPostK S f.M_on f.roCap (if opk then S.N_opk else S.N_no_opk) opk
    Prod.map id (forgetShcrKindActive S b) <$>
        arm.eval (.cons (k, (j, (o, hdrV hdr))) (.cons sK (.cons ((pqKeyIndCodec S).qenc t) .nil))) =
      activePostEval S b sK t ∧
    ∀ vs' ∈ support (arm.eval
        (.cons (k, (j, (o, hdrV hdr))) (.cons sK (.cons ((pqKeyIndCodec S).qenc t) .nil)))),
      ShcrSimInv S b (bumpPred (keyIndSimPred S) c t) vs'.2 := by
  dsimp only
  set f := keyIndCoreFuels S b
  set t := accQuery S opk k j o hdr
  set p : accQTy.denote := (k.val, (j.val, (o.val, _root_.SignalPqxdh.LegacyCosted.hdrV hdr)))
  set sL : shcrStTy.denote := projVal shcrStTy sK.1
  have hOn : isKeyIndOnlineQuery (.inr t) = true := by
    cases opk
    all_goals simp [t, accQuery, isKeyIndOnlineQuery]
  have ctx := mkShcrOnlineCtx hOn hInv hBound
  have hRhs : activePostEval S b sK t =
      embedVal SCS <$> (shcrAcceptB S (keyIndLoopBound b) opk
        (Γ₁ := [shcrStTy, accQTy]) (Γ₂ := [shcrStTy, accQTy]) (Δ := [shcrStTy, accQTy])
        .zero (.succ .zero)).eval (.cons (fixShcrLegacySent S b sL) (.cons p .nil)) := by
    cases opk
    all_goals
      simp only [activePostEval, shcr1KeyActivePostC, shcrActivePostTailC, caseSumV, t, accQuery,
        keyIndCodec, keyIndQenc, Comp.eval, v_eval_cons, v_zero_eval]
      exact congrArg (embedVal SCS <$> ·) (shcrAcceptB_eval_congr S (keyIndLoopBound b) _ _ _ _)
  have hPreFix (s : shcrStTy.denote) :
      (shcrAcceptPreRoC S (keyIndLoopBound b) opk).eval (.cons s (.cons p .nil)) =
      (coreAcceptPreRoC S (keyIndLoopBound b) opk (Γ₁ := [keyIndStateTy, accQTy])
        (Γ₂ := [keyIndStateTy, accQTy]) (Δ := [keyIndStateTy, accQTy]) .zero (.succ .zero)).eval
        (.cons s.1 (.cons p .nil)) := by
    simp only [shcrAcceptPreRoC, letV_eval_step]
    refine eval_congr2 (Δ := [keyIndStateTy, shcrStTy, accQTy])
      (.zero : Var [keyIndStateTy, shcrStTy, accQTy] keyIndStateTy)
      (.succ (.succ .zero) : Var [keyIndStateTy, shcrStTy, accQTy] accQTy) _ ?_
    cases opk
    all_goals
      simp only [coreAcceptPreRoC, Bool.false_eq_true, ↓reduceIte, bindV, letV, caseOptV,
        compRename, compRename_acceptKeysC]
      rfl
  have hPreSim := shcrAcceptPreRoC_sim S opk sL p ctx.hCoreOnline ctx.hc0 ctx.hM_le
  rw [hRhs, shcrAcceptB_eq_pre_ro_post, hPreFix (fixShcrLegacySent S b sL), fixShcrLegacySent_fst,
    ← hPreFix sL, ← (id_map _).symm.trans hPreSim.1]
  dsimp only [shcrAccArmPostK, Comp.eval]
  rw [runAt2_shcr_eval sK p _ (.fst .v1) (accPayToNatE _ S .v0) (shcrAcceptPreRoC S f.M_on opk)
      (shcrAcceptPreRoC_unsup S f.M_on opk) rfl (accPayToNatE_eval S _ .v0 k j o hdr _ rfl),
    bind_map_left']
  refine bind_sim_inv fun pre hPreMem => ?_
  cases pre with
  | none =>
    rw [show embedVal (.opt shcrAccMidTy) none = none from rfl]
    simp only [Expr.eval, Env.get, Expr.v0, Expr.v2, atomicRNoneE, map_pure, Prod.map_apply, id_eq]
    exact ⟨forgetShcrKindActive_eq_embed S b sK ▸ rfl, fun _ hvs' => by
      rw [support_pure, Set.mem_singleton_iff] at hvs'
      exact hvs' ▸ ⟨⟨BaseOnlineLenInv.mono_online hOn hInv.core_inv.online_len,
          ctx.h2.symm ▸ Nat.le_succ_of_le hInv.core_inv.ro_len, hInv.core_inv.ro_avl⟩,
        ctx.h0.symm ▸ Nat.le_succ_of_le hInv.cnt_le, ctx.h0.symm ▸ Nat.le_succ_of_le hInv.ir_le,
        ctx.h0.symm ▸ Nat.le_succ_of_le hInv.rr_le⟩⟩
  | some mid =>
    obtain ⟨hMP, hMSp, hMOp, hMSe, hMRe, hMUO, hMUN, hMKy, hMAd⟩ := hPreSim.2 (some mid) hPreMem
    rcases mid with ⟨mid0, midRest⟩
    rw [show embedVal (.opt shcrAccMidTy) (some (mid0, midRest)) =
      some (embedVal shcrAccMidTy (mid0, midRest)) from rfl]
    dsimp only [Expr.eval, Env.get, Expr.v0]
    exact shcrRoPostBranch_sim (PayA := accPayA S (if opk then S.N_opk else S.N_no_opk))
      (MidWrapA := .opt (embedTy shcrAccMidTy)) (t := t) hInv ctx (k, (j, (o, hdrV hdr)))
      (some (embedVal shcrAccMidTy (mid0, midRest))) mid0 midRest
      (runAt5 (.fst .v0) (.fst (.snd .v0)) .v1 (.fst .v4) (accPayToNatE _ S .v3)
        (mapComp tlPrimKeyInd (shcrAcceptPostRoC S f.M_on opk)))
      (fun dk roNew => (shcrAcceptPostRoC S f.M_on opk).eval
        (.cons dk (.cons roNew (.cons (mid0, midRest) (.cons sL (.cons p .nil))))))
      (fun dk roNew => (shcrAcceptPostRoC S (keyIndLoopBound b) opk).eval
        (.cons dk (.cons roNew (.cons (mid0, midRest) (.cons (fixShcrLegacySent S b sL) (.cons p .nil))))))
      (fun out => by
        rw [runAt5_eval, accPayToNatE_eval S _ .v3 k j o hdr _ rfl]
        simp only [Expr.eval, Env.get, Expr.v0, Expr.v1, Expr.v4]
        conv_lhs => rw [ctx.hsK1, ← embedVal_projVal drKeyT out.1, ← embedVal_projVal roListLegacyTy out.2.1]
        exact mapComp_eval tlPrimKeyInd _ (shcrAcceptPostRoC_unsup S f.M_on opk)
          (.cons (projVal drKeyT out.1) (.cons (projVal roListLegacyTy out.2.1)
            (.cons (mid0, midRest) (.cons sL (.cons p .nil))))))
      (fun dk roNew => shcrAcceptPostRoC_sim S b opk dk roNew (mid0, midRest) sL p
        (Nat.le_trans ctx.hCoreOnline.prin_le ctx.hc0)
        (hMSe.symm ▸ Nat.le_trans ctx.hCoreOnline.sess_le ctx.hc0)
        (hMSp.symm ▸ Nat.le_trans ctx.hCoreOnline.spks_le ctx.hc0) ctx.hM_le)
      (fun out hAvlOut hLenOut _ hrsMem => by
        rw [shcrAcceptPostRoC_eval] at hrsMem
        simp only [mem_support_bind_iff] at hrsMem
        rcases hrsMem with ⟨_, _, _, hst2Mem, _, _, hTailMem⟩
        obtain ⟨hP, hSp, hOp, hSe, hRe, hUO, hUN, hKy, hRo', hAd⟩ :=
          recordRespC_mem_support S f.M_on _ _ hst2Mem
        obtain ⟨hRBase, hRCnt, hRIr, hRRr⟩ :=
          (shcrAccTailC_sim S b (K₁ := f.M_on) (K₂ := f.M_on) _ _ p rfl).2 _ hTailMem
        dsimp only at hRBase
        rw [← hRBase] at hP hSp hOp hSe hRe hUO hUN hKy hRo' hAd
        exact shcrSimInv_of_postRo hOn ctx.hRoLen hAvlOut hLenOut
          (baseOnlineLenInv_of_le hOn ctx.hCoreOnline (hP ▸ hMP ▸ Nat.le_succ _)
            (hSp ▸ hMSp ▸ Nat.le_succ _) (hOp ▸ Nat.le_succ_of_le hMOp) (hSe ▸ hMSe ▸ Nat.le_succ _)
            (hRe ▸ hMRe ▸ Nat.le_refl _) (hUO ▸ hMUO) (hUN ▸ hMUN) (hKy ▸ hMKy) (hAd ▸ hMAd ▸ Nat.le_succ _))
          hRo' (hRCnt ▸ Nat.le_succ_of_le hInv.cnt_le) (hRIr ▸ Nat.le_succ_of_le hInv.ir_le)
          (Nat.le_trans hRRr (Nat.succ_le_succ hInv.rr_le)))

end AcceptPostHelpers

public section

attribute [local irreducible] shcrAccArmPostK activePostEval

theorem shcrAccOpkArmPost_sim (S : Setup) (b : QueryBudget) (c : Fin 3 → ℕ)
    (sK : shcrKindStTy.denote) (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk)
    (hdr : _root_.SignalPqxdh.HandshakeHdr)
    (hInv : ShcrSimInv S b c sK)
    (hBound : ∀ idx, bumpPred (keyIndSimPred S) c (.acceptOPK k j o hdr) idx ≤ keyIndSimBounds b idx) :
    let f := keyIndCoreFuels S b
    let t : KeyIndQuery S := .acceptOPK k j o hdr
    let arm := shcrAccArmPostK S f.M_on f.roCap S.N_opk true
    Prod.map id (forgetShcrKindActive S b) <$>
        arm.eval (.cons (k, (j, (o, hdrV hdr))) (.cons sK (.cons ((pqKeyIndCodec S).qenc t) .nil))) =
      activePostEval S b sK t ∧
    ∀ vs' ∈ support (arm.eval
        (.cons (k, (j, (o, hdrV hdr))) (.cons sK (.cons ((pqKeyIndCodec S).qenc t) .nil)))),
      ShcrSimInv S b (bumpPred (keyIndSimPred S) c t) vs'.2 :=
  shcrAccArmPost_sim_gen S b c true sK k j o hdr hInv hBound

theorem shcrAccNoOpkArmPost_sim (S : Setup) (b : QueryBudget) (c : Fin 3 → ℕ)
    (sK : shcrKindStTy.denote) (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk)
    (hdr : _root_.SignalPqxdh.HandshakeHdr)
    (hInv : ShcrSimInv S b c sK)
    (hBound : ∀ idx, bumpPred (keyIndSimPred S) c (.acceptNoOPK k j l hdr) idx ≤ keyIndSimBounds b idx) :
    let f := keyIndCoreFuels S b
    let t : KeyIndQuery S := .acceptNoOPK k j l hdr
    let arm := shcrAccArmPostK S f.M_on f.roCap S.N_no_opk false
    Prod.map id (forgetShcrKindActive S b) <$>
        arm.eval (.cons (k, (j, (l, hdrV hdr))) (.cons sK (.cons ((pqKeyIndCodec S).qenc t) .nil))) =
      activePostEval S b sK t ∧
    ∀ vs' ∈ support (arm.eval
        (.cons (k, (j, (l, hdrV hdr))) (.cons sK (.cons ((pqKeyIndCodec S).qenc t) .nil)))),
      ShcrSimInv S b (bumpPred (keyIndSimPred S) c t) vs'.2 :=
  shcrAccArmPost_sim_gen S b c false sK k j l hdr hInv hBound

end

/-! ## 5. Test and reveal-session arms (`testSession`, `revealSessionKey`) -/

section SidArmHelpers

private abbrev keySidCtx : List PT := [keyIndStateTy, sidT]
private abbrev shcrSidCtx : List PT := [shcrStTy, sidT]
private abbrev testRevCtx : List PT := [keyIndStateTy, shcrStTy, sidT]

private abbrev sidOp (isTest : Bool) (K : ℕ) {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (st : Var Γ₁ keyIndStateTy) (sid : Var Γ₂ sidT) : CP Δ RS :=
  if isTest then testB K st sid else revealB K st sid

private theorem sidArm_mem_support {S : Setup} {c : Fin 3 → ℕ} {t : KeyIndQuery S} (K : ℕ)
    (isTest : Bool) (hOn : isKeyIndOnlineQuery (.inr t) = true) (bSt : keyIndStateTy.denote)
    (sL : shcrStTy.denote) (p : sidT.denote)
    (hBInv : BaseOnlineLenInv c bSt) :
    ∀ r ∈ support ((sidOp isTest K (.zero : Var testRevCtx _)
        (.succ (.succ .zero) : Var testRevCtx _)).eval
        (.cons bSt (.cons sL (.cons p .nil)))),
      BaseOnlineLenInv (bumpPred (keyIndSimPred S) c t) r.2 ∧ stRoList r.2 = stRoList bSt := by
  have hMono := BaseOnlineLenInv.mono_online hOn hBInv
  have hUpd : ∀ {r : RS.denote} {resp : keyIndRespTy.denote} {se' re'},
      se'.length ≤ (stSessList bSt).length → re'.length ≤ (stRespsList bSt).length →
      r ∈ support (pure (resp, (bSt.1, bSt.2.1, bSt.2.2.1, bSt.2.2.2.1, se', re', bSt.2.2.2.2.2.2)) :
        OracleComp PrimBaseSpec RS.denote) →
      BaseOnlineLenInv (bumpPred (keyIndSimPred S) c t) r.2 ∧ stRoList r.2 = stRoList bSt :=
    fun hSe hRe hr => by
      rw [support_pure, Set.mem_singleton_iff] at hr
      exact hr ▸ ⟨{ hMono with
        sess_le := Nat.le_trans hSe hMono.sess_le,
        resps_le := Nat.le_trans hRe hMono.resps_le }, rfl⟩
  intro r hr
  cases isTest
  all_goals
    simp only [sidOp, Bool.false_eq_true, ↓reduceIte, testB, revealB, caseOptV, Comp.eval] at hr
    try
      split_ifs at hr
      · exact hUpd (Nat.le_refl _) (Nat.le_refl _) hr
    rcases hF1 : (eFind K _ _).eval _ with _ | _
    · rw [hF1] at hr
      rcases hF2 : (eFind K _ _).eval _ with _ | _
      · exact hUpd (Nat.le_refl _) (Nat.le_refl _) (hF2 ▸ hr)
      · rw [hF2] at hr
        dsimp only at hr
        try
          split_ifs at hr
          · exact hUpd (Nat.le_refl _) (Nat.le_refl _) hr
        exact hUpd (Nat.le_refl _) (eMap_len_le K _ _ _) hr
    · rw [hF1] at hr
      dsimp only at hr
      try
        split_ifs at hr
        · exact hUpd (Nat.le_refl _) (Nat.le_refl _) hr
      exact hUpd (eMap_len_le K _ _ _) (Nat.le_refl _) hr

private theorem sidOp_eval_congr (isTest : Bool) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (st : Var Γ₁ keyIndStateTy) (sid : Var Γ₂ sidT)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (env : Env Δ) :
    (sidOp isTest K (Δ := Δ) st sid).eval env =
      (sidOp isTest K (Γ₁ := keySidCtx) (Γ₂ := keySidCtx) (Δ := keySidCtx) .zero (.succ .zero)).eval
        (.cons ((v st).eval env) (.cons ((v sid).eval env) .nil)) := by
  cases isTest
  all_goals exact eval_congr2 st sid env rfl

attribute [local irreducible] testB revealB shcrLiftLegArmK activePostEval

private theorem shcrSidArm_core (S : Setup) (b : QueryBudget) (c : Fin 3 → ℕ)
    (sK : shcrKindStTy.denote) (sid : SessionId S) (isTest : Bool)
    (hInv : ShcrSimInv S b c sK)
    (hBound : ∀ k,
      bumpPred (keyIndSimPred S) c (if isTest then .testSession sid else .revealSessionKey sid) k ≤
        keyIndSimBounds b k) :
    let f := keyIndCoreFuels S b
    let t : KeyIndQuery S := if isTest then .testSession sid else .revealSessionKey sid
    let arm := shcrLiftLegArmK S (P := sidT)
      (finSidToNatExpr S .v0) (if isTest then shcrTestLeg f.M_on else shcrRevSessLeg f.M_on)
    Prod.map id (forgetShcrKindActive S b) <$>
        arm.eval (.cons (sidV sid) (.cons sK (.cons ((pqKeyIndCodec S).qenc t) .nil))) =
      activePostEval S b sK t ∧
    ∀ vs' ∈ support (arm.eval
        (.cons (sidV sid) (.cons sK (.cons ((pqKeyIndCodec S).qenc t) .nil)))),
      ShcrSimInv S b (bumpPred (keyIndSimPred S) c t) vs'.2 := by
  have hOn : isKeyIndOnlineQuery
      (.inr (if isTest then .testSession sid else .revealSessionKey sid)) = true := by
    cases isTest
    all_goals simp [isKeyIndOnlineQuery]
  obtain ⟨hc0Succ, hLeK⟩ := online_fuel_bounds S b c hOn hBound
  have hSim := shcrOnBaseArm_sim S b c (finSidToNatExpr S .v0)
    (fun g => sidOp isTest (keyIndCoreFuels S b).M_on g (.succ (.succ .zero) : Var testRevCtx _))
    (fun g => sidOp isTest (keyIndLoopBound b) g (.succ (.succ .zero) : Var testRevCtx _))
    (by
      cases isTest
      · exact shcrRevSessLeg_unsup _
      · exact shcrTestLeg_unsup _)
    (sidV sid) sK _ (_root_.SignalPqxdh.LegacyCosted.sidV sid)
    (by
      cases sid
      all_goals rfl) hOn hInv
    (by
      refine (sidOp_eval_congr isTest (keyIndCoreFuels S b).M_on _ _ _).trans
        (Eq.trans ?_ (sidOp_eval_congr isTest (keyIndLoopBound b) _ _ _).symm)
      simp only [v_succ_eval, v_zero_eval]
      cases isTest
      · exact revealB_min_eq _ _ _ hInv.core_inv.online_len (Nat.le_of_succ_le hc0Succ) hLeK
      · exact testB_min_eq _ _ _ hInv.core_inv.online_len (Nat.le_of_succ_le hc0Succ) hLeK)
    (sidArm_mem_support _ isTest hOn _ _ _ hInv.core_inv.online_len)
  have hLegEq : (if isTest then shcrTestLeg (keyIndCoreFuels S b).M_on
        else shcrRevSessLeg (keyIndCoreFuels S b).M_on) =
      onBase (Γ₁ := shcrSidCtx) (Δ := shcrSidCtx) .zero
        (fun g => sidOp isTest (keyIndCoreFuels S b).M_on g (.succ (.succ .zero) : Var testRevCtx _)) := by
    cases isTest
    all_goals rfl
  refine ⟨by
      unfold activePostEval
      rw [hLegEq]
      refine hSim.1.trans (congrArg (Functor.map (embedVal SCS)) ?_)
      cases isTest
      all_goals
        first
        | (have hq : (v (Δ := [shcrStTy, keyIndQueryTy]) (.zero : Var [keyIndQueryTy] keyIndQueryTy)).eval
              (.cons (fixShcrLegacySent S b (projVal shcrStTy sK.1)) (.cons (t := keyIndQueryTy)
                ((keyIndCodec S).qenc (if false = true then .testSession sid else .revealSessionKey sid))
                .nil)) =
              Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
                (Sum.inr (Sum.inl (_root_.SignalPqxdh.LegacyCosted.sidV sid)))))))))))) := rfl
           rw [shcr1KeyActivePostC, caseSumV_eval_inr _ _ _ _ _ hq, shcrActivePostTailC])
        | (have hq : (v (Δ := [shcrStTy, keyIndQueryTy]) (.zero : Var [keyIndQueryTy] keyIndQueryTy)).eval
              (.cons (fixShcrLegacySent S b (projVal shcrStTy sK.1)) (.cons (t := keyIndQueryTy)
                ((keyIndCodec S).qenc (if true = true then .testSession sid else .revealSessionKey sid))
                .nil)) =
              Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
                (Sum.inl (_root_.SignalPqxdh.LegacyCosted.sidV sid))))))))) := rfl
           rw [shcr1KeyActivePostC, caseSumV_eval_inr _ _ _ _ _ hq, shcrActivePostTailC])
        repeat rw [caseSumV_eval_inr _ _ _ _ _ (v_zero_eval _ _)]
        rw [caseSumV_eval_inl _ _ _ _ _ (v_zero_eval _ _), onBase_eval, onBase_eval]
        simp only [v_eval_cons, v_zero_eval]
        refine congrArg (· >>= _) ?_
        first
        | refine (sidOp_eval_congr false _ _ _ _).trans (Eq.trans ?_ (sidOp_eval_congr false _ _ _ _).symm)
        | refine (sidOp_eval_congr true _ _ _ _).trans (Eq.trans ?_ (sidOp_eval_congr true _ _ _ _).symm)
        simp only [v_eval_cons, v_succ_eval, v_zero_eval],
    hLegEq ▸ hSim.2⟩

end SidArmHelpers

public section

attribute [local irreducible] shcrLiftLegArmK activePostEval

theorem shcrTestArm_sim (S : Setup) (b : QueryBudget) (c : Fin 3 → ℕ)
    (sK : shcrKindStTy.denote) (sid : _root_.SignalPqxdh.SessionId S)
    (hInv : ShcrSimInv S b c sK)
    (hBound : ∀ k, bumpPred (keyIndSimPred S) c (.testSession sid) k ≤ keyIndSimBounds b k) :
    let f := keyIndCoreFuels S b
    let t : KeyIndQuery S := .testSession sid
    let arm := shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.sidT)
      (finSidToNatExpr S .v0) (shcrTestLeg f.M_on)
    Prod.map id (forgetShcrKindActive S b) <$>
        arm.eval (.cons (sidV sid) (.cons sK (.cons ((pqKeyIndCodec S).qenc t) .nil))) =
      activePostEval S b sK t ∧
    ∀ vs' ∈ support (arm.eval
        (.cons (sidV sid) (.cons sK (.cons ((pqKeyIndCodec S).qenc t) .nil)))),
      ShcrSimInv S b (bumpPred (keyIndSimPred S) c t) vs'.2 :=
  shcrSidArm_core S b c sK sid true hInv hBound

theorem shcrRevSessArm_sim (S : Setup) (b : QueryBudget) (c : Fin 3 → ℕ)
    (sK : shcrKindStTy.denote) (sid : _root_.SignalPqxdh.SessionId S)
    (hInv : ShcrSimInv S b c sK)
    (hBound : ∀ k, bumpPred (keyIndSimPred S) c (.revealSessionKey sid) k ≤ keyIndSimBounds b k) :
    let f := keyIndCoreFuels S b
    let t : KeyIndQuery S := .revealSessionKey sid
    let arm := shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.sidT)
      (finSidToNatExpr S .v0) (shcrRevSessLeg f.M_on)
    Prod.map id (forgetShcrKindActive S b) <$>
        arm.eval (.cons (sidV sid) (.cons sK (.cons ((pqKeyIndCodec S).qenc t) .nil))) =
      activePostEval S b sK t ∧
    ∀ vs' ∈ support (arm.eval
        (.cons (sidV sid) (.cons sK (.cons ((pqKeyIndCodec S).qenc t) .nil)))),
      ShcrSimInv S b (bumpPred (keyIndSimPred S) c t) vs'.2 :=
  shcrSidArm_core S b c sK sid false hInv hBound

end

/-! ## 6. Initiate pre arms (`initiateOPK`, `initiateNoOPK`) -/

section InitiatePreHelpers

variable (S : Setup)

private theorem tryPauseC_sim (b : QueryBudget) {K₁ K₂ : ℕ} {c : Fin 3 → ℕ}
    (opk : Bool) (sL : shcrStTy.denote) (p : initQTy.denote)
    (hInv : BaseOnlineLenInv c sL.1) (hc0 : c 0 ≤ K₁) (hLe : K₁ ≤ K₂)
    (hCnt : sL.2.2.2.2.1 ≤ min b.q_on b.q_total) :
    (tryPauseC S K₁ opk (Γ₁ := [shcrStTy, initQTy]) (Γ₂ := [initQTy])
      (Δ := [shcrStTy, initQTy]) .zero .zero).eval (.cons sL (.cons p .nil)) =
    (tryPauseC S K₂ opk (Γ₁ := [shcrStTy, initQTy]) (Γ₂ := [initQTy])
      (Δ := [shcrStTy, initQTy]) .zero .zero).eval
      (.cons (fixShcrLegacySent S b sL) (.cons p .nil)) := by
  rcases sL with ⟨bSt, tb, tpk, tsk, cnt, ir, rr, sIdx, ch⟩
  have hPrin : (stPrinList bSt).length ≤ K₁ := Nat.le_trans hInv.prin_le hc0
  refine (id_map _).symm.trans (?_ : PreSim _ _ _ _ id (fun _ => True)).1
  unfold tryPauseC
  refine preSim_ite (initGuard_fixSent opk (by simp only [Ext.wk, Env.get]))
    (preSim_ret (by simp only [id_eq, Expr.eval]) trivial)
    (preSim_letV_eq (by simp only [Expr.eval, v_eval_cons, v_zero_eval]) fun bu _ =>
    preSim_letV_eq (initSid_fixSent opk (by simp only [Ext.wk, Env.get])) fun sid _ =>
    preSim_letV_eq (by simp only [Expr.eval, v_eval_cons, v_zero_eval, fixShcrLegacySent])
      fun st hst =>
    preSim_letV_eq (by simp only [Expr.eval, v_eval_cons, v_zero_eval]) fun _ _ =>
    preSim_bindV (by
        rw [preCheckC_eval_congr S K₁, preCheckC_eval_congr S K₂]
        simp only [v_eval_cons, v_zero_eval]
        exact preCheckC_min_eq S _ _ _ _ _
          (by simpa [hst, scBase, Expr.eval, v_eval_cons, v_zero_eval] using hInv) hc0 hLe) fun _ =>
    preSim_caseOptV (by simp only [v_zero_eval])
      (preSim_ret (by simp only [id_eq, Expr.eval]) trivial) fun uE =>
    preSim_bindV (by
        rw [checkSigsC_eval_congr S K₁, checkSigsC_eval_congr S K₂]
        simp only [v_eval_cons, v_zero_eval]
        exact checkSigsC_min_eq S _ _ _
          (by simpa [hst, scBase, Expr.eval, v_eval_cons, v_zero_eval] using hPrin) hLe) fun ok =>
    preSim_ret (by
        have hBeq := beq_fixSent_of_le_mOn (S := S) (n := sIdx) hCnt
        have hDec : decide (cnt = sIdx) = decide (cnt = fixSent S b sIdx) :=
          decide_eq_decide.mpr ⟨fun h => beq_iff_eq.mp (hBeq ▸ beq_iff_eq.mpr h),
            fun h => beq_iff_eq.mp (hBeq.symm ▸ beq_iff_eq.mpr h)⟩
        simp only [id_eq, natEq, Expr.eval, v_eval_cons, v_zero_eval, fixShcrLegacySent]
        exact congrArg
          (fun d => if (!ok) = true then none else if d = true then some (sid, bu, uE) else none)
          hDec)
      trivial)

private theorem pauseCheckC_init_eq (K : ℕ) (opk : Bool) (sF : shcrStTy.denote) (u : Fin S.N_id)
    (i : Fin (if opk then S.N_send_opk else S.N_send_no_opk))
    (bu : PreKeyBundleInput) :
    (pauseCheckC S K (Γ₁ := [shcrStTy, keyIndQueryTy]) (Γ₂ := [keyIndQueryTy])
      (Δ := [shcrStTy, keyIndQueryTy]) .zero .zero).eval
      (.cons sF (.cons ((keyIndCodec S).qenc (initQuery S opk u i bu) : keyIndQueryTy.denote) .nil)) =
    (tryPauseC S K opk (Γ₁ := [shcrStTy, initQTy]) (Γ₂ := [initQTy]) (Δ := [shcrStTy, initQTy])
      .zero .zero).eval
      (.cons sF (.cons (u.val, (i.val, _root_.SignalPqxdh.LegacyCosted.bundleV bu)) .nil)) := by
  cases opk
  all_goals
    simp only [pauseCheckC, caseSumV, initQuery, keyIndCodec,
      keyIndQenc, Comp.eval, v_eval_cons, v_zero_eval]
    refine eval_congr2_head ?_ ?_ ?_ rfl
    · exact Ext.wk (.zero : Var [shcrStTy, keyIndQueryTy] shcrStTy)
    · rfl
    · rfl

private theorem wkTop3_env_get {A B C D : Ty pqAtomicSig} (x : D.denote) (env : Env [A, B, C]) :
    ∀ {τ} (w : Var [A, B, C] τ), (Env.cons x env).get (wkTop3 w) = env.get w
  | _, .zero => rfl
  | _, .succ .zero => rfl
  | _, .succ (.succ .zero) => rfl

attribute [local irreducible] shcrInitArmPostK shcr1KeyActivePostC pauseCheckC

private theorem shcrInitArmPre_sim_gen (b : QueryBudget) (c : Fin 3 → ℕ) (opk : Bool)
    (sK : shcrKindStTy.denote) (u : Fin S.N_id)
    (i : Fin (if opk then S.N_send_opk else S.N_send_no_opk))
    (bu : PreKeyBundleInput) (hInv : ShcrSimInv S b c sK)
    (hBound : ∀ k, bumpPred (keyIndSimPred S) c (initQuery S opk u i bu) k ≤ keyIndSimBounds b k) :
    let f := keyIndCoreFuels S b
    let t := initQuery S opk u i bu
    let arm := shcrInitArmPreK S f.M_on f.roCap (if opk then S.N_send_opk else S.N_send_no_opk) opk
    forgetPreOut id (forgetShcrKindActive S b) <$>
        arm.eval (.cons (u, (i, bundleV bu)) (.cons sK (.cons ((pqKeyIndCodec S).qenc t) .nil))) =
      activePreEval S b sK t ∧
    (∀ vs' : (pqKeyIndCodec S).R.denote × shcrKindStTy.denote,
      Sum.inl vs' ∈ support (arm.eval
        (.cons (u, (i, bundleV bu)) (.cons sK (.cons ((pqKeyIndCodec S).qenc t) .nil)))) →
      ShcrSimInv S b (bumpPred (keyIndSimPred S) c t) vs'.2) ∧
    (∀ cp : (PB (ℓ := 0) (Pt := Empty) 1568).denote ×
        ((embedTy pauseTy).denote × shcrKindStTy.denote),
      Sum.inr cp ∈ support (arm.eval
        (.cons (u, (i, bundleV bu)) (.cons sK (.cons ((pqKeyIndCodec S).qenc t) .nil)))) →
      ShcrPauseInv S b (bumpPred (keyIndSimPred S) c t) cp.2.1 cp.2.2) := by
  dsimp only
  set f := keyIndCoreFuels S b
  set t := initQuery S opk u i bu
  set env0 : Env [initPayA S (if opk then S.N_send_opk else S.N_send_no_opk),
      shcrKindStTy, (pqKeyIndCodec S).Q] :=
    .cons (u, (i, bundleV bu)) (.cons sK (.cons ((pqKeyIndCodec S).qenc t) .nil))
  set p : initQTy.denote := (u.val, (i.val, _root_.SignalPqxdh.LegacyCosted.bundleV bu))
  set sL : shcrStTy.denote := projVal shcrStTy sK.1
  have hOn := initQuery_online S opk u i bu
  have ctx := mkShcrOnlineCtx hOn hInv hBound
  have hPostSim := shcrInitArmPost_sim_gen S b c opk sK u i bu hInv hBound
  have hPreEval : (shcrInitArmPreK S f.M_on f.roCap _ opk).eval env0 =
      (tryPauseC S f.M_on opk (Γ₁ := [shcrStTy, initQTy]) (Γ₂ := [initQTy])
          (Δ := [shcrStTy, initQTy]) .zero .zero).eval (.cons sL (.cons p .nil)) >>= fun optP =>
        match optP with
        | none => Sum.inl <$> (shcrInitArmPostK S f.M_on f.roCap _ opk).eval env0
        | some d => pure (.inr ((embedVal pauseTy d).2.1.2.2.2.2.2.2.1, (embedVal pauseTy d, sK))) := by
    simp only [shcrInitArmPreK, Comp.eval,
      runAt2_shcr_eval sK p env0 (.fst .v1) (initPayToNatE _ S .v0)
        (tryPauseC S f.M_on opk (Γ₁ := [shcrStTy, initQTy]) (Γ₂ := [initQTy])
          (Δ := [shcrStTy, initQTy]) .zero .zero) (tryPauseC_unsup S f.M_on opk) rfl
        (initPayToNatE_v0_eval S _ u i bu sK _),
      map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    refine congrArg (_ >>= ·) (funext fun optP => ?_)
    cases optP with
    | none =>
      rw [show embedVal (.opt pauseTy) none = none from rfl]
      simp only [Expr.v0, Expr.eval, Env.get]
      rw [compRename_eval _ wkTop3 _ (.cons _ env0) (wkTop3_env_get _ env0)]
    | some d =>
      rw [show embedVal (.opt pauseTy) (some d) = some (embedVal pauseTy d) from rfl]
      simp only [Expr.v0, Expr.v3, Expr.eval, Env.get, env0]
  have hSupp : ∀ out ∈ support ((shcrInitArmPreK S f.M_on f.roCap _ opk).eval env0),
      match out with
      | .inl vs' => ShcrSimInv S b (bumpPred (keyIndSimPred S) c t) vs'.2
      | .inr cp => ShcrPauseInv S b (bumpPred (keyIndSimPred S) c t) cp.2.1 cp.2.2 := by
    intro out hMem
    rw [hPreEval, mem_support_bind_iff] at hMem
    rcases hMem with ⟨_ | _, _, hMem⟩
    · rw [support_map, Set.mem_image] at hMem
      rcases hMem with ⟨vs', hvs', rfl⟩
      exact hPostSim.2 vs' hvs'
    · rw [support_pure, Set.mem_singleton_iff] at hMem
      subst hMem
      exact ⟨BaseOnlineLenInv.mono_online hOn hInv.core_inv.online_len,
        ctx.h0.symm ▸ Nat.succ_le_succ hInv.core_inv.online_len.sess_le,
        ctx.h2.symm ▸ Nat.succ_le_succ hInv.core_inv.ro_len, hInv.core_inv.ro_avl,
        ctx.h0.symm ▸ Nat.succ_le_succ hInv.cnt_le, ctx.h0.symm ▸ Nat.succ_le_succ hInv.ir_le,
        ctx.h0.symm ▸ Nat.le_succ_of_le hInv.rr_le⟩
  refine ⟨?_, fun vs' h => hSupp (.inl vs') h, fun cp h => hSupp (.inr cp) h⟩
  rw [hPreEval, map_bind]
  simp only [activePreEval, shcr1KeyActivePreC, bindV, caseOptV, Comp.eval,
    map_eq_bind_pure_comp, bind_assoc, Function.comp_def]
  rw [pauseCheckC_init_eq S (keyIndLoopBound b) opk (fixShcrLegacySent S b sL) u i bu,
    ← tryPauseC_sim S b opk sL p ctx.hCoreOnline ctx.hc0 ctx.hM_le (Nat.le_trans hInv.cnt_le ctx.hc0)]
  refine congrArg (_ >>= ·) (funext fun optP => ?_)
  cases optP with
  | none =>
    simp only [v_zero_eval, Expr.eval, bind_assoc, pure_bind, forgetPreOut, Sum.map_inl]
    rw [(shcr1KeyActivePostC_init_eq S (keyIndLoopBound b) opk _ (fixShcrLegacySent S b sL)
        u i bu rfl rfl).trans (shcr1KeyActivePostC_init_eq S (keyIndLoopBound b) opk
        (.cons (fixShcrLegacySent S b sL)
          (Env.cons (t := keyIndQueryTy) ((keyIndCodec S).qenc t) .nil))
        (fixShcrLegacySent S b sL) u i bu rfl rfl).symm]
    have hInl := congrArg (Sum.inl (β := (PB (ℓ := 0) (Pt := Empty) 1568).denote ×
      ((embedTy pauseTy).denote × (embedTy shcrStTy).denote)) <$> ·) hPostSim.1
    change _ = (shcr1KeyActivePostC S (keyIndLoopBound b) .zero .zero).eval
        (.cons (fixShcrLegacySent S b sL)
          (Env.cons (t := keyIndQueryTy) ((keyIndCodec S).qenc t) .nil)) >>=
      fun x => pure (Sum.inl (embedVal SCS x))
    simp only [activePostEval, map_eq_bind_pure_comp, bind_assoc, pure_bind,
      Function.comp_def] at hInl
    exact hInl
  | some d =>
    simp only [forgetPreOut, Sum.map_inr, Prod.map_apply, id_eq, pure_bind,
      Expr.eval, Env.get, v, Ext.wk]
    rw [show embedVal (.sum SCS (.prod (B 1568) (.prod pauseTy shcrStTy)))
          (.inr (d.2.1.2.2.2.2.2.2.1, (d, fixShcrLegacySent S b sL))) =
        .inr ((embedVal pauseTy d).2.1.2.2.2.2.2.2.1,
          (embedVal pauseTy d, embedVal shcrStTy (fixShcrLegacySent S b sL))) from rfl,
      forgetShcrKindActive_eq_embed]

end InitiatePreHelpers

public section

attribute [local irreducible] shcrInitArmPreK activePreEval

theorem shcrInitOpkArmPre_sim (S : Setup) (b : QueryBudget) (c : Fin 3 → ℕ)
    (sK : shcrKindStTy.denote) (u : Fin S.N_id) (i : Fin S.N_send_opk)
    (bu : _root_.SignalPqxdh.PreKeyBundleInput)
    (hInv : ShcrSimInv S b c sK)
    (hBound : ∀ k, bumpPred (keyIndSimPred S) c (.initiateOPK u i bu) k ≤ keyIndSimBounds b k) :
    let f := keyIndCoreFuels S b
    let t : KeyIndQuery S := .initiateOPK u i bu
    let arm := shcrInitArmPreK S f.M_on f.roCap S.N_send_opk true
    forgetPreOut id (forgetShcrKindActive S b) <$>
        arm.eval (.cons (u, (i, bundleV bu)) (.cons sK (.cons ((pqKeyIndCodec S).qenc t) .nil))) =
      activePreEval S b sK t ∧
    (∀ vs' : (pqKeyIndCodec S).R.denote × shcrKindStTy.denote,
      Sum.inl vs' ∈ support (arm.eval
        (.cons (u, (i, bundleV bu)) (.cons sK (.cons ((pqKeyIndCodec S).qenc t) .nil)))) →
      ShcrSimInv S b (bumpPred (keyIndSimPred S) c t) vs'.2) ∧
    (∀ cp : (PB (ℓ := 0) (Pt := Empty) 1568).denote ×
        ((embedTy pauseTy).denote × shcrKindStTy.denote),
      Sum.inr cp ∈ support (arm.eval
        (.cons (u, (i, bundleV bu)) (.cons sK (.cons ((pqKeyIndCodec S).qenc t) .nil)))) →
      ShcrPauseInv S b (bumpPred (keyIndSimPred S) c t) cp.2.1 cp.2.2) :=
  shcrInitArmPre_sim_gen S b c true sK u i bu hInv hBound

theorem shcrInitNoOpkArmPre_sim (S : Setup) (b : QueryBudget) (c : Fin 3 → ℕ)
    (sK : shcrKindStTy.denote) (u : Fin S.N_id) (i : Fin S.N_send_no_opk)
    (bu : _root_.SignalPqxdh.PreKeyBundleInput)
    (hInv : ShcrSimInv S b c sK)
    (hBound : ∀ k, bumpPred (keyIndSimPred S) c (.initiateNoOPK u i bu) k ≤ keyIndSimBounds b k) :
    let f := keyIndCoreFuels S b
    let t : KeyIndQuery S := .initiateNoOPK u i bu
    let arm := shcrInitArmPreK S f.M_on f.roCap S.N_send_no_opk false
    forgetPreOut id (forgetShcrKindActive S b) <$>
        arm.eval (.cons (u, (i, bundleV bu)) (.cons sK (.cons ((pqKeyIndCodec S).qenc t) .nil))) =
      activePreEval S b sK t ∧
    (∀ vs' : (pqKeyIndCodec S).R.denote × shcrKindStTy.denote,
      Sum.inl vs' ∈ support (arm.eval
        (.cons (u, (i, bundleV bu)) (.cons sK (.cons ((pqKeyIndCodec S).qenc t) .nil)))) →
      ShcrSimInv S b (bumpPred (keyIndSimPred S) c t) vs'.2) ∧
    (∀ cp : (PB (ℓ := 0) (Pt := Empty) 1568).denote ×
        ((embedTy pauseTy).denote × shcrKindStTy.denote),
      Sum.inr cp ∈ support (arm.eval
        (.cons (u, (i, bundleV bu)) (.cons sK (.cons ((pqKeyIndCodec S).qenc t) .nil)))) →
      ShcrPauseInv S b (bumpPred (keyIndSimPred S) c t) cp.2.1 cp.2.2) :=
  shcrInitArmPre_sim_gen S b c false sK u i bu hInv hBound

end

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKSimArmsSess
