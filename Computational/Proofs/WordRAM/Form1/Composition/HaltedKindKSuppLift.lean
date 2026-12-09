/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KSupp` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp
-- proof-setup: allow-public-import (`liftE2ECoinComp`, `liftE2EExpr`, `liftSampleComp`, `castExprTy`, `emptyTargetE2EIface` in exported signatures)
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter
-- proof-setup: allow-public-import (`appLiftC` in exported signatures)
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux
-- proof-setup: allow-public-import (`renExpr`, `renComp`, `wk1Comp`, `liftRen`, `liftVar` in exported signatures)
public import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppRen

/-!
# `KSupp` transports through the e2e lifter (`HaltedKindKSuppLift`, #66 Track B, P3b-2)

Untrusted, proofs only.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppLift

open _root_.MainSecurity (BitCodec)
open _root_.SignalPqxdh (Setup Primitives)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E.Costed (e2eSig e2eOps)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open OracleSpec
open _root_.ReductionDsl (Sig Ty Var Env Ops Iface Expr Comp atomicSig atomicE2EOps
  atomicBaseSamplers e2eKeyIndTargetIface)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftTy liftCtx liftVar
  liftRen renExpr renComp wk1Ren wk1Comp)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (stepAIface)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (emptyTargetE2EIface liftE2ECoinComp
  liftE2EExpr liftSampleComp castExprTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux (appLiftC)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW gsupp wireEval)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd wireEval_renameM)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (lowerKindC)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (KSupp KSuppNF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (renComp_eq_renameM
  lowerKindC_renameM)

/-! ## §1. The lifter commutes with context renaming -/

section LiftRen

private theorem renExpr_castExprTy {S₀ : Sig} {O : Ops S₀} {Γ Δ : List (Ty S₀)} {t u : Ty S₀}
    (g : ∀ {v}, Var Γ v → Var Δ v) (h : t = u) (e : Expr O Γ t) :
    renExpr g (castExprTy h e) = castExprTy h (renExpr g e) := by
  cases h; rfl

variable {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

private theorem liftRen_agree {Γ₁ Γ₂ : List (Ty (e2eSig ℓ))} {a : Ty (e2eSig ℓ)}
    (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u)
    (g : ∀ {u}, Var (liftCtx (Pt := Pt) Γ₁) u → Var (liftCtx (Pt := Pt) Γ₂) u)
    (hg : ∀ {u} (v : Var Γ₁ u), g (liftVar v) = liftVar (f v)) :
    ∀ {u} (v : Var (a :: Γ₁) u),
      liftRen (u := liftTy (Pt := Pt) a) g (liftVar v) = liftVar (liftRen f v)
  | _, .zero => rfl
  | _, .succ v => congrArg Var.succ (hg v)

theorem liftE2EExpr_renExpr :
    ∀ {Γ₁ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (e : Expr (e2eOps ℓ P C K decT encT) Γ₁ t) {Γ₂ : List (Ty (e2eSig ℓ))}
      (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u)
      (g : ∀ {u}, Var (liftCtx (Pt := Pt) Γ₁) u → Var (liftCtx (Pt := Pt) Γ₂) u),
      (∀ {u} (v : Var Γ₁ u), g (liftVar v) = liftVar (f v)) →
      liftE2EExpr (Pt := Pt) (renExpr f e) = renExpr g (liftE2EExpr (Pt := Pt) e) := by
  intro Γ₁ t e
  induction e with
  | var v => intro _ _ _ hg; exact congrArg Expr.var (hg v).symm
  | unit | bool _ | nat _ | none | nil => intro _ _ _ _; rfl
  | mulK _ _ iha | divK _ _ iha | modK _ _ iha | not _ iha | fst _ iha | snd _ iha
  | inl _ iha | inr _ iha | some _ iha | len _ iha | tconst _ iha =>
    intro _ f g hg; simp only [renExpr, liftE2EExpr, iha f g hg]
  | op _ _ iha =>
    intro _ f g hg; simp only [renExpr, liftE2EExpr, iha f g hg, renExpr_castExprTy]
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb
  | and _ _ iha ihb | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb
  | appendL _ _ _ iha ihb | tget _ _ iha ihb =>
    intro _ f g hg; simp only [renExpr, liftE2EExpr, iha f g hg, ihb f g hg]
  | letE _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb =>
    intro _ f g hg
    simp only [renExpr, liftE2EExpr, iha f g hg, ihb (liftRen f) (liftRen g) (liftRen_agree f g hg)]
  | ite _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc =>
    intro _ f g hg; simp only [renExpr, liftE2EExpr, iha f g hg, ihb f g hg, ihc f g hg]
  | caseOpt _ _ _ iha ihb ihc =>
    intro _ f g hg
    simp only [renExpr, liftE2EExpr, iha f g hg, ihb f g hg,
      ihc (liftRen f) (liftRen g) (liftRen_agree f g hg)]
  | caseSum _ _ _ iha ihb ihc =>
    intro _ f g hg
    simp only [renExpr, liftE2EExpr, iha f g hg,
      ihb (liftRen f) (liftRen g) (liftRen_agree f g hg),
      ihc (liftRen f) (liftRen g) (liftRen_agree f g hg)]
  | foldrB _ _ _ _ iha ihb ihc =>
    intro _ f g hg
    simp only [renExpr, liftE2EExpr, iha f g hg, ihb f g hg,
      ihc (liftRen (liftRen f)) (liftRen (liftRen g))
        (liftRen_agree (liftRen f) (liftRen g) (liftRen_agree f g hg))]

theorem liftE2ECoinComp_renComp {ι : Type} {T : OracleSpec ι} (I : Iface (atomicSig ℓ Pt) T)
    (hsmp : I.smp = atomicBaseSamplers ℓ Pt) :
    ∀ {Γ₁ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (c : Comp (e2eOps ℓ P C K decT encT) (stepAIface ℓ (emptyTargetE2EIface ℓ)) Γ₁ t)
      {Γ₂ : List (Ty (e2eSig ℓ))}
      (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u)
      (g : ∀ {u}, Var (liftCtx (Pt := Pt) Γ₁) u → Var (liftCtx (Pt := Pt) Γ₂) u),
      (∀ {u} (v : Var Γ₁ u), g (liftVar v) = liftVar (f v)) →
      liftE2ECoinComp I hsmp (renComp f c) = renComp g (liftE2ECoinComp I hsmp c) := by
  intro Γ₁ t c
  induction c with
  | ret e => intro _ f g hg; simp only [renComp, liftE2ECoinComp, liftE2EExpr_renExpr e f g hg]
  | bind _ _ ihc ihk =>
    intro _ f g hg
    simp only [renComp, liftE2ECoinComp, ihc f g hg, ihk (liftRen f) (liftRen g) (liftRen_agree f g hg)]
  | ite b _ _ ihc ihd =>
    intro _ f g hg
    simp only [renComp, liftE2ECoinComp, liftE2EExpr_renExpr b f g hg, ihc f g hg, ihd f g hg]
  | caseOpt e _ _ ihn ihs =>
    intro _ f g hg
    simp only [renComp, liftE2ECoinComp, liftE2EExpr_renExpr e f g hg, ihn f g hg,
      ihs (liftRen f) (liftRen g) (liftRen_agree f g hg)]
  | caseSum e _ _ ihl ihr =>
    intro _ f g hg
    simp only [renComp, liftE2ECoinComp, liftE2EExpr_renExpr e f g hg,
      ihl (liftRen f) (liftRen g) (liftRen_agree f g hg),
      ihr (liftRen f) (liftRen g) (liftRen_agree f g hg)]
  | query q _ => exact Empty.elim q
  | sample s a =>
    intro _ f g hg; simp only [renComp, liftE2ECoinComp, liftE2EExpr_renExpr a f g hg]
    rcases I with ⟨_, _, _, _, _, _, _, _, _⟩; dsimp only at hsmp; subst hsmp
    rcases s with _ | _ | (_ | _) <;> rfl
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
    intro _ f g hg
    simp only [renComp, liftE2ECoinComp, liftE2EExpr_renExpr e f g hg,
      ih (liftRen f) (liftRen g) (liftRen_agree f g hg)]
  | consumeFirstM _ l _ mk ih =>
    intro _ f g hg
    simp only [renComp, liftE2ECoinComp, liftE2EExpr_renExpr l f g hg,
      liftE2EExpr_renExpr mk (liftRen f) (liftRen g) (liftRen_agree f g hg),
      ih (liftRen f) (liftRen g) (liftRen_agree f g hg)]
  | foldM _ l z _ ih =>
    intro _ f g hg
    simp only [renComp, liftE2ECoinComp, liftE2EExpr_renExpr l f g hg,
      liftE2EExpr_renExpr z f g hg,
      ih (liftRen (liftRen f)) (liftRen (liftRen g))
        (liftRen_agree (liftRen f) (liftRen g) (liftRen_agree f g hg))]

theorem liftE2ECoinComp_wk1Comp {ι : Type} {T : OracleSpec ι} (I : Iface (atomicSig ℓ Pt) T)
    (hsmp : I.smp = atomicBaseSamplers ℓ Pt) {a b : Ty (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))}
    (c : Comp (e2eOps ℓ P C K decT encT) (stepAIface ℓ (emptyTargetE2EIface ℓ)) [a] b) :
    liftE2ECoinComp I hsmp (wk1Comp (Γ := Γ) c) =
      wk1Comp (Γ := liftCtx (Pt := Pt) Γ) (liftE2ECoinComp I hsmp c) :=
  liftE2ECoinComp_renComp I hsmp c wk1Ren wk1Ren fun | .zero => rfl | .succ v' => nomatch v'

end LiftRen

/-! ## §2. `KSupp` & `KSuppNF` transports -/

section Kind

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {w : ℕ}
  {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}

theorem KSupp.ren {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (f : ∀ {u}, Var Γ u → Var Δ u) {P : Env Γ → Prop} {P' : Env Δ → Prop}
    {c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ t}
    {R : Env Γ → t.denote → Prop} {R' : Env Δ → t.denote → Prop}
    (hc : KSupp S ℓ MP w hw A P c R)
    (hpull : ∀ ρ', P' ρ' → EnvFitsW w (aEnc ℓ Pt) ρ' →
      ∃ ρ, P ρ ∧ EnvFitsW w (aEnc ℓ Pt) ρ ∧
        (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (f v) = ρ.get v) ∧ (∀ y, R ρ y → R' ρ' y)) :
    KSupp S ℓ MP w hw A P' (renComp f c) R' := by
  intro ρ' hP' hfit' y hy
  obtain ⟨ρ, hP, hfit, hget, hR⟩ := hpull ρ' hP' hfit'
  rw [renComp_eq_renameM, lowerKindC_renameM, wireEval_renameM _ _ ρ ρ' (fun _ v => hget v)] at hy
  exact hR y (hc ρ hP hfit y hy)

theorem KSupp.lift_wk1Comp {a b : Ty (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))}
    {c : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (stepAIface ℓ (emptyTargetE2EIface ℓ)) [a] b}
    {P1 : Env [liftTy (Pt := Pt) a] → Prop}
    {R1 : Env [liftTy (Pt := Pt) a] → (liftTy (Pt := Pt) b).denote → Prop}
    {P : Env (liftCtx (Pt := Pt) (a :: Γ)) → Prop}
    {R : Env (liftCtx (Pt := Pt) (a :: Γ)) → (liftTy (Pt := Pt) b).denote → Prop}
    (hc : KSupp S ℓ MP w hw A P1 (liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl c) R1)
    (hpull : ∀ ρ', P ρ' → EnvFitsW w (aEnc ℓ Pt) ρ' →
      P1 (.cons (envHd ρ') .nil) ∧ ∀ y, R1 (.cons (envHd ρ') .nil) y → R ρ' y) :
    KSupp S ℓ MP w hw A P
      (liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl (wk1Comp (Γ := Γ) c)) R := by
  rw [liftE2ECoinComp_wk1Comp _ rfl c]
  refine KSupp.ren wk1Ren hc fun ρ' hP hfit' => ?_
  match ρ', hP, hfit' with
  | .cons x ρ, hP, hfit' =>
    obtain ⟨hP1, hR⟩ := hpull (.cons x ρ) hP hfit'
    refine ⟨.cons x .nil, hP1, ⟨hfit'.1, trivial⟩, ?_, hR⟩
    intro _ v; cases v with | zero => rfl | succ v' => exact nomatch v'

theorem KSupp.appLiftC {a b : Ty (e2eSig ℓ)} {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {c : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (stepAIface ℓ (emptyTargetE2EIface ℓ)) [a] b}
    {argE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (liftTy (Pt := Pt) a)}
    {Ra : Env Γ → (liftTy (Pt := Pt) a).denote → Prop}
    {Rb : Env [liftTy (Pt := Pt) a] → (liftTy (Pt := Pt) b).denote → Prop}
    {R : Env Γ → (liftTy (Pt := Pt) b).denote → Prop}
    (harg : KSupp S ℓ MP w hw A P (.ret argE) Ra)
    (hfit : ∀ ρ x, P ρ → Ra ρ x → ValFitsW w (aEnc ℓ Pt) (liftTy (Pt := Pt) a) x)
    (hc : KSupp S ℓ MP w hw A (fun ρ1 => ∃ ρ, P ρ ∧ Ra ρ (envHd ρ1))
      (liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl c) Rb)
    (hq : ∀ ρ x y, P ρ → Ra ρ x → Rb (.cons x .nil) y → R ρ y) :
    KSupp S ℓ MP w hw A P (appLiftC (e2eKeyIndTargetIface S ℓ Pt) rfl c argE) R :=
  HaltedKindKSupp.KSupp.bind harg (fun ρ hp hρ x hx => hfit ρ x hp (harg ρ hp hρ x hx))
    (by
      refine KSupp.ren wk1Ren hc fun ρ' hP hfit' => ?_
      match ρ', hP, hfit' with
      | .cons x ρ, ⟨hP, hRa⟩, hfit' =>
        refine ⟨.cons x .nil, ⟨ρ, hP, hRa⟩, ⟨hfit'.1, trivial⟩, ?_,
          fun y hRb => hq ρ x y hP hRa hRb⟩
        intro _ v; cases v with | zero => rfl | succ v' => exact nomatch v')

theorem KSuppNF.lift_wk1Comp {a b : Ty (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))}
    {c : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (stepAIface ℓ (emptyTargetE2EIface ℓ)) [a] b}
    {P1 : Env [liftTy (Pt := Pt) a] → Prop}
    {R1 : Env [liftTy (Pt := Pt) a] → (liftTy (Pt := Pt) b).denote → Prop}
    (hc : KSuppNF S ℓ MP w hw A P1 (liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl c) R1) :
    KSuppNF S ℓ MP w hw A (fun ρ' : Env (liftCtx (Pt := Pt) (a :: Γ)) => P1 (.cons (envHd ρ') .nil))
      (liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl (wk1Comp (Γ := Γ) c))
      (fun ρ' y => R1 (.cons (envHd ρ') .nil) y) := by
  rw [liftE2ECoinComp_wk1Comp _ rfl c]; exact HaltedKindKSuppRen.KSuppNF.wk1Comp hc

theorem KSuppNF.appLiftC {a b : Ty (e2eSig ℓ)} {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {c : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (stepAIface ℓ (emptyTargetE2EIface ℓ)) [a] b}
    {argE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (liftTy (Pt := Pt) a)}
    {Ra : Env Γ → (liftTy (Pt := Pt) a).denote → Prop}
    {Rb : Env [liftTy (Pt := Pt) a] → (liftTy (Pt := Pt) b).denote → Prop}
    {R : Env Γ → (liftTy (Pt := Pt) b).denote → Prop}
    (harg : KSuppNF S ℓ MP w hw A P (.ret argE) Ra)
    (hc : KSuppNF S ℓ MP w hw A (fun ρ1 => ∃ ρ, P ρ ∧ Ra ρ (envHd ρ1))
      (liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl c) Rb)
    (hq : ∀ ρ x y, P ρ → Ra ρ x → Rb (.cons x .nil) y → R ρ y) :
    KSuppNF S ℓ MP w hw A P (appLiftC (e2eKeyIndTargetIface S ℓ Pt) rfl c argE) R :=
  KSuppNF.bind harg fun ρ' hp y hy => by
    rcases ρ' with _ | ⟨x, ρ⟩
    exact hq ρ x y hp.1 hp.2 (HaltedKindKSuppRen.KSuppNF.wk1Comp (Γ := Γ) hc (.cons x ρ) ⟨ρ, hp.1, hp.2⟩ y hy)

end Kind

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppLift
