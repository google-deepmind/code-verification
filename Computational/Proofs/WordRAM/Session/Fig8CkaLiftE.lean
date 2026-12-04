/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Fig8LiftReSOK  -- proof-setup: allow-public-import liftReC, LiftQFree, SessOK, PureAuxBundle, and compilePureAuxComp appear in exported signatures
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE
import Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK

/-!
# Unconditional `liftReE` / `liftReC` `SessOK` Combinators (`Fig8CkaLiftE`, C7C lane)

**Not trusted.** Generalizes `Fig8LiftReSOK`'s `LiftQFree`-gated `liftReC` transfer combinators to
**unconditional** `SessOK` combinators over `atomicFig8Ops` expressions and computations that may
contain tabled cryptographic primitive ops (`AtomicPtEncOp`, `AtomicSymOp`, `AtomicGroupOp`), such
as `ckaOpMacro` (`ckaInitA`, `ckaSend`, `ckaReceive`, `prngUp`, `fsSend`, `fsReceive`, `eqT`,
`eqI`) and non-boolean samplers (`.base .pt` routed via `ptStbl` to `.query (.inr (.inl _))`,
`.base .bv128`, `.base .bv256`, `.index n`).

Everything is parametric in the target interface `I`, answer predicate `A`, and dynamic site
cost table `Wd : SiteD`, independent of concrete `Fig8RedParamsInst` / `Fig8TightCodecs` constants.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (AtomicGroupOp AtomicPtEncOp AtomicPureOp AtomicSymOp Comp Env Expr Iface Ops
  Sig Ty UniformSamplerTag Var atomicFig8Ops atomicSessionOps atomicSig liftRen)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork foldrX)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar callMacroAux mapCtx mapTy)
open Computational.Proofs.ReductionDsl.OpQuery (OpQ OpQTbl SampQTbl TEmbed guardQ liftC liftE qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle callPureMacroAux
  compilePureAuxComp compilePureAuxExpr)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.ExprCompile (loopX)
open Computational.Proofs.WordRAM.Compile.Fits (envFitsW_get exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  opFitsK wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC inlOpsC inlOpsE isSamplePt
  noSamp noSamplePt_liftC ptStbl sessBaseIface sessReSampFn withAtomicSmp withBaseSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (LiftQFree liftReC_ret_of_qFree liftReX)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReC_renameM liftReE
  liftReE_renameM)

namespace Computational.Proofs.WordRAM.Session.Fig8CkaLiftE

/-! ## §1. Private renaming & `reDrop` congruence helpers -/

section Helpers

private theorem mem_gsupp_pure_self {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (A : AnsPred I) {α : Type} (a : α) :
    a ∈ gsupp I A (pure a : OracleComp (unifSpec + wireSpec I) α) := by
  simp [gsupp]

private theorem dropSamplePtC_renameM {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
      (c : Comp O (withAtomicSmp J) Γ t) (h : noSamp isSamplePt c = true)
      (h' : noSamp isSamplePt (c.renameM ξ) = true),
      dropSamplePtC (c.renameM ξ) h' = (dropSamplePtC c h).renameM ξ
  | _, _, _, _, .ret _, _, _ | _, _, _, _, .query _ _, _, _ => rfl
  | _, _, _, _, .sample s _, h, _ => by
      rcases s with _ | _ | (_ | _ | _ | _)
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact nomatch h
  | _, _, _, ξ, .bind c k, h, h' =>
      congrArg₂ Comp.bind
        (dropSamplePtC_renameM ξ c _ _) (dropSamplePtC_renameM (liftRen ξ) k _ _)
  | _, _, _, ξ, .ite b c d, h, h' =>
      congrArg₂ (Comp.ite (b.renameM ξ))
        (dropSamplePtC_renameM ξ c _ _) (dropSamplePtC_renameM ξ d _ _)
  | _, _, _, ξ, .caseOpt e n s, h, h' =>
      congrArg₂ (Comp.caseOpt (e.renameM ξ))
        (dropSamplePtC_renameM ξ n _ _) (dropSamplePtC_renameM (liftRen ξ) s _ _)
  | _, _, _, ξ, .caseSum e l r, h, h' =>
      congrArg₂ (Comp.caseSum (e.renameM ξ))
        (dropSamplePtC_renameM (liftRen ξ) l _ _) (dropSamplePtC_renameM (liftRen ξ) r _ _)
  | _, _, _, ξ, .iter n e body, h, h' =>
      congrArg (Comp.iter n (e.renameM ξ)) (dropSamplePtC_renameM (liftRen ξ) body _ _)
  | _, _, _, ξ, .findM K l p, h, h' =>
      congrArg (Comp.findM K (l.renameM ξ)) (dropSamplePtC_renameM (liftRen ξ) p _ _)
  | _, _, _, ξ, .anyM K l p, h, h' =>
      congrArg (Comp.anyM K (l.renameM ξ)) (dropSamplePtC_renameM (liftRen ξ) p _ _)
  | _, _, _, ξ, .mapM K l f, h, h' =>
      congrArg (Comp.mapM K (l.renameM ξ)) (dropSamplePtC_renameM (liftRen ξ) f _ _)
  | _, _, _, ξ, .consumeFirstM K l p mk, h, h' =>
      congrArg (fun p' => Comp.consumeFirstM K (l.renameM ξ) p' (mk.renameM (liftRen ξ)))
        (dropSamplePtC_renameM (liftRen ξ) p _ _)
  | _, _, _, ξ, .foldM K l z f, h, h' =>
      congrArg (Comp.foldM K (l.renameM ξ) (z.renameM ξ))
        (dropSamplePtC_renameM (liftRen (liftRen ξ)) f _ _)

private theorem reSampC_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      reSampC f (c.renameM ξ) = (reSampC f c).renameM ξ
  | _, _, _, _, .ret _ | _, _, _, _, .query _ _ | _, _, _, _, .sample _ _ => rfl
  | _, _, _, ξ, .bind c k =>
      congrArg₂ Comp.bind (reSampC_renameM f ξ c) (reSampC_renameM f (liftRen ξ) k)
  | _, _, _, ξ, .ite b c d =>
      congrArg₂ (Comp.ite (b.renameM ξ)) (reSampC_renameM f ξ c) (reSampC_renameM f ξ d)
  | _, _, _, ξ, .caseOpt e n s =>
      congrArg₂ (Comp.caseOpt (e.renameM ξ))
        (reSampC_renameM f ξ n) (reSampC_renameM f (liftRen ξ) s)
  | _, _, _, ξ, .caseSum e l r =>
      congrArg₂ (Comp.caseSum (e.renameM ξ))
        (reSampC_renameM f (liftRen ξ) l) (reSampC_renameM f (liftRen ξ) r)
  | _, _, _, ξ, .iter n e body =>
      congrArg (Comp.iter n (e.renameM ξ)) (reSampC_renameM f (liftRen ξ) body)
  | _, _, _, ξ, .findM K l p =>
      congrArg (Comp.findM K (l.renameM ξ)) (reSampC_renameM f (liftRen ξ) p)
  | _, _, _, ξ, .anyM K l p =>
      congrArg (Comp.anyM K (l.renameM ξ)) (reSampC_renameM f (liftRen ξ) p)
  | _, _, _, ξ, .mapM K l g =>
      congrArg (Comp.mapM K (l.renameM ξ)) (reSampC_renameM f (liftRen ξ) g)
  | _, _, _, ξ, .consumeFirstM K l p mk =>
      congrArg (fun p' => Comp.consumeFirstM K (l.renameM ξ) p' (mk.renameM (liftRen ξ)))
        (reSampC_renameM f (liftRen ξ) p)
  | _, _, _, ξ, .foldM K l z g =>
      congrArg (Comp.foldM K (l.renameM ξ) (z.renameM ξ))
        (reSampC_renameM f (liftRen (liftRen ξ)) g)

private theorem reDrop_congr {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T} (f : SampFn (withBaseSmp J))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c₁ c₂ : Comp O (withAtomicSmp J) Γ t} (hc : c₁ = c₂)
    (h₁ : noSamp isSamplePt c₁ = true) :
    reSampC f (dropSamplePtC c₁ h₁) = reSampC f (dropSamplePtC c₂ (hc ▸ h₁)) := by
  subst hc; rfl

private theorem reDrop_renameM {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T} (f : SampFn (withBaseSmp J))
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    (c : Comp O (withAtomicSmp J) Γ t)
    (h : noSamp isSamplePt c = true) (h' : noSamp isSamplePt (c.renameM ξ) = true) :
    reSampC f (dropSamplePtC (c.renameM ξ) h') =
      (reSampC f (dropSamplePtC c h)).renameM ξ := by
  rw [dropSamplePtC_renameM ξ c h h', reSampC_renameM f ξ (dropSamplePtC c h)]

private theorem sessOK_wk1 {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {W : SiteD O I}
    {Γ : List (Ty S)} {a t : Ty S} {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    {c : Comp O I Γ t} (h : SessOK w enc A W P c Q B) :
    SessOK w enc A W (fun ρ : Env (a :: Γ) => P (envTl ρ))
      (c.renameM (fun ⦃_⦄ v => .succ v)) (fun ρ y => Q (envTl ρ) y) B :=
  SessOK.renameM _ h fun ρ' hp hρ' => by
    cases ρ' with
    | cons _ ρ => exact ⟨ρ, hp, hρ'.2, fun _ _ => rfl, fun _ hy => hy⟩

private theorem sessOK_wk2 {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {W : SiteD O I}
    {Γ : List (Ty S)} {a b t : Ty S} {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    {c : Comp O I Γ t} (h : SessOK w enc A W P c Q B) :
    SessOK w enc A W (fun ρ : Env (a :: b :: Γ) => P (envTl (envTl ρ)))
      (c.renameM (fun ⦃_⦄ v => .succ (.succ v)))
      (fun ρ y => Q (envTl (envTl ρ)) y) B :=
  SessOK.renameM _ h fun ρ' hp hρ' => by
    rcases ρ' with _ | ⟨_, _ | ⟨_, ρ⟩⟩
    exact ⟨ρ, hp, hρ'.2.2, fun _ _ => rfl, fun _ hy => hy⟩

private theorem sessOK_liftWk1 {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {W : SiteD O I} {Γ : List (Ty S)} {a b t : Ty S}
    {P : Env (a :: Γ) → Prop} {Q : Env (a :: Γ) → t.denote → Prop} {B : ℕ}
    {c : Comp O I (a :: Γ) t} (h : SessOK w enc A W P c Q B) :
    SessOK w enc A W
      (fun ρ : Env (a :: b :: Γ) => P (.cons (envHd ρ) (envTl (envTl ρ))))
      (c.renameM (liftRen (fun ⦃_⦄ v => .succ v)))
      (fun ρ y => Q (.cons (envHd ρ) (envTl (envTl ρ))) y) B :=
  SessOK.renameM _ h fun ρ' hp hρ' => by
    rcases ρ' with _ | ⟨x, _ | ⟨_, ρ⟩⟩
    refine ⟨.cons x ρ, hp, ⟨hρ'.1, hρ'.2.2⟩, ?_, fun _ hy => hy⟩
    intro _ v; cases v <;> rfl


private theorem sum_take_le_mul {α : Type} (c : ℕ) :
    ∀ (xs : List α) (f : α → ℕ), (∀ x ∈ xs, f x ≤ c) → (xs.map f).sum ≤ xs.length * c
  | [], _, _ => by simp
  | x :: xs, f, h => by
    have h1 := h x List.mem_cons_self
    have h2 := sum_take_le_mul c xs f fun y hy => h y (List.mem_cons_of_mem x hy)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

private theorem loopX_le_len_mul {α : Type} (K M c : ℕ) (xs : List α) (f : α → ℕ)
    (hM : (xs.take K).length ≤ M) (hf : ∀ x ∈ xs.take K, f x ≤ c) :
    loopX K xs f ≤ M * c := by
  dsimp only [loopX]
  exact (sum_take_le_mul c (xs.take K) f hf).trans (Nat.mul_le_mul_right c hM)

section Extract

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}

/-- `liftReE` of a tabled-op-free expression is `.ret (liftReX e)`. -/
theorem liftReE_eq_ret_of_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t)
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam e) :
    liftReE C K Dh encPt encT decT lam I hw0 e =
      .ret (liftReX C K Dh encPt encT decT lam e) :=
  liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 e hq

/-- Extract `exprFitsW`, value postcondition, and `exprWork` from `SessOK` on a tabled-op-free
lifted expression. -/
theorem expr_of_liftReE_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t)
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam e)
    (he : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 e) Q B)
    {ρ : Env Γ} (hp : P ρ) (hρ : EnvFitsW w enc ρ) :
    exprFitsW w enc (liftReX C K Dh encPt encT decT lam e) ρ ∧
      Q ρ ((liftReX C K Dh encPt encT decT lam e).eval ρ) ∧
      exprWork Wd.f (liftReX C K Dh encPt encT decT lam e) ρ ≤ B := by
  have hret := liftReE_eq_ret_of_qFree (I := I) (hw0 := hw0) e hq
  have h1 := he.fits ρ hp hρ; rw [hret] at h1
  have h2 := he.post ρ hp hρ ((liftReX C K Dh encPt encT decT lam e).eval ρ)
    (by rw [hret]; exact mem_gsupp_pure_self A _)
  have h3 := he.dyn ρ hp hρ; rw [hret] at h3
  exact ⟨h1, h2, h3⟩

/-- `SessOK` renaming transfer for `liftReC`. -/
theorem SessOK.liftReC_renameM {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t}
    {P : Env Γ → Prop} {P' : Env Δ → Prop}
    {Q : Env Γ → t.denote → Prop} {Q' : Env Δ → t.denote → Prop} {B : ℕ}
    (h : SessOK w enc A Wd P (liftReC C K Dh encPt encT decT lam I hw0 c) Q B)
    (hpull : ∀ ρ', P' ρ' → EnvFitsW w enc ρ' →
      ∃ ρ, P ρ ∧ EnvFitsW w enc ρ ∧
        (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) ∧
        (∀ y, Q ρ y → Q' ρ' y)) :
    SessOK w enc A Wd P' (liftReC C K Dh encPt encT decT lam I hw0 (c.renameM ξ)) Q' B := by
  rw [LiftReC.liftReC_renameM C K Dh encPt encT decT lam I hw0 ξ c]
  exact SessOK.renameM ξ h hpull

/-- `SessOK` renaming transfer for `liftReE`. -/
theorem SessOK.liftReE_renameM {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t}
    {P : Env Γ → Prop} {P' : Env Δ → Prop}
    {Q : Env Γ → t.denote → Prop} {Q' : Env Δ → t.denote → Prop} {B : ℕ}
    (h : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 e) Q B)
    (hpull : ∀ ρ', P' ρ' → EnvFitsW w enc ρ' →
      ∃ ρ, P ρ ∧ EnvFitsW w enc ρ ∧
        (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) ∧
        (∀ y, Q ρ y → Q' ρ' y)) :
    SessOK w enc A Wd P' (liftReE C K Dh encPt encT decT lam I hw0 (e.renameM ξ)) Q' B := by
  rw [LiftReC.liftReE_renameM C K Dh encPt encT decT lam I hw0 ξ e]
  exact SessOK.renameM ξ h hpull

/-- Pull `SessOK` of a 2-slot expression macro (`opMacro o : Expr ... [a, auxT] b`) across
`callPureMacroAux`. -/
theorem SessOK.liftReE_callPureMacroAux {S₁ : Sig} (f : S₁.Base → Ty (atomicSig ℓ Pt))
    (auxT : Ty (atomicSig ℓ Pt)) (Γ₁ : List (Ty S₁)) {a b : Ty (atomicSig ℓ Pt)}
    {e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [a, auxT] b}
    {P : Env [a, auxT] → Prop} {Q : Env [a, auxT] → b.denote → Prop} {B : ℕ}
    (h : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 e) Q B) :
    SessOK w enc A Wd
      (fun ρ : Env (a :: mapCtx f auxT Γ₁) =>
        P (.cons (envHd ρ) (.cons ((envTl ρ).get (auxVar f auxT Γ₁)) .nil)))
      (liftReE C K Dh encPt encT decT lam I hw0 (callPureMacroAux f auxT Γ₁ e))
      (fun ρ y => Q (.cons (envHd ρ) (.cons ((envTl ρ).get (auxVar f auxT Γ₁)) .nil)) y) B :=
  SessOK.liftReE_renameM _ h fun ρ' hp hρ' => by
    rcases ρ' with _ | ⟨x, ρ⟩
    exact ⟨_, hp, ⟨hρ'.1, envFitsW_get w enc ρ _ hρ'.2, trivial⟩,
      fun u v => by rcases v with _ | _ | ⟨⟨⟩⟩ <;> rfl, fun _ hy => hy⟩

/-- Pull `SessOK` of a 2-slot computation macro (`sampMacro s` / `queryMacro g`) across
`callMacroAux`. -/
theorem SessOK.liftReC_callMacroAux {S₁ : Sig} (f : S₁.Base → Ty (atomicSig ℓ Pt))
    (auxT : Ty (atomicSig ℓ Pt)) (Γ₁ : List (Ty S₁)) {a b : Ty (atomicSig ℓ Pt)}
    {c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) [a, auxT] b}
    {P : Env [a, auxT] → Prop} {Q : Env [a, auxT] → b.denote → Prop} {B : ℕ}
    (h : SessOK w enc A Wd P (liftReC C K Dh encPt encT decT lam I hw0 c) Q B) :
    SessOK w enc A Wd
      (fun ρ : Env (a :: mapCtx f auxT Γ₁) =>
        P (.cons (envHd ρ) (.cons ((envTl ρ).get (auxVar f auxT Γ₁)) .nil)))
      (liftReC C K Dh encPt encT decT lam I hw0 (callMacroAux f auxT Γ₁ c))
      (fun ρ y => Q (.cons (envHd ρ) (.cons ((envTl ρ).get (auxVar f auxT Γ₁)) .nil)) y) B :=
  SessOK.liftReC_renameM _ h fun ρ' hp hρ' => by
    rcases ρ' with _ | ⟨x, ρ⟩
    exact ⟨_, hp, ⟨hρ'.1, envFitsW_get w enc ρ _ hρ'.2, trivial⟩,
      fun u v => by rcases v with _ | _ | ⟨⟨⟩⟩ <;> rfl, fun _ hy => hy⟩

/-- Fast path: any `LiftQFree` expression with `exprFitsW` + `exprWork ≤ B` lifts directly. -/
theorem liftReE_of_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t)
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam e)
    (hfits : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc e ρ)
    (hpost : ∀ ρ, P ρ → EnvFitsW w enc ρ → Q ρ (e.eval ρ))
    (hdyn : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprWork (fun o x => Wd.f (.inl (.inl o)) x) e ρ ≤ B) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 e) Q B :=
  Fig8LiftReSOK.SessOK.liftRe_ret e hq hfits hpost hdyn

end Extract

end Helpers

/-! ## §2. Unconditional `liftReE` `SessOK` rules -/

section LiftReERules

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}

omit [BitCodec Pt] [SampleableType Pt] in
private theorem qFree_eq_false {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t}
    (hq : ¬ LiftQFree (W := W) C K Dh encPt encT decT lam e) :
    qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (liftReX C K Dh encPt encT decT lam e) = false :=
  Bool.eq_false_iff.mpr hq

/-- Lift an equation at `liftC` level directly to `liftReC`. -/
private theorem liftReC_eq_reDrop {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t}
    {rhs : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (Fig8Compile.sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)) Γ t}
    (heq : liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
      (inlOpsC (inlOpsC c)) = rhs) :
    liftReC C K Dh encPt encT decT lam I hw0 c =
      reSampC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
        (dropSamplePtC rhs (heq ▸ noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (inlOpsC (inlOpsC c)))) :=
  reDrop_congr _ heq _

theorem liftReE_var {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (P : Env Γ → Prop) (v : Var Γ t) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.var v))
      (fun ρ y => y = ρ.get v) 0 :=
  Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE.liftReE_var P v

theorem liftReE_unit {Γ : List (Ty (atomicSig ℓ Pt))} (P : Env Γ → Prop) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 .unit)
      (fun _ y => y = ()) 0 :=
  Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE.liftReE_unit P

theorem liftReE_bool {Γ : List (Ty (atomicSig ℓ Pt))} (P : Env Γ → Prop) (b : Bool) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.bool b))
      (fun _ y => y = b) 0 :=
  Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE.liftReE_bool P b

theorem liftReE_nat {Γ : List (Ty (atomicSig ℓ Pt))} (P : Env Γ → Prop) (n : ℕ) (hn : Fits w n) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.nat n))
      (fun _ y => y = n) 0 :=
  Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE.liftReE_nat P n hn

theorem liftReE_none {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (P : Env Γ → Prop) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.none (t := t)))
      (fun _ y => y = none) 0 :=
  Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE.liftReE_none P

theorem liftReE_nil {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (P : Env Γ → Prop) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.nil (t := t)))
      (fun _ y => y = []) 0 :=
  Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE.liftReE_nil P

theorem liftReE_not {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {Qa : Env Γ → Bool → Prop} {Ba : ℕ}
    {a : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .bool}
    (ha : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 a) Qa Ba) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.not a))
      (fun ρ y => ∃ x, Qa ρ x ∧ y = !x) Ba :=
  Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE.liftReE_not ha

theorem liftReE_fst {Γ : List (Ty (atomicSig ℓ Pt))} {t₁ t₂ : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qa : Env Γ → t₁.denote × t₂.denote → Prop} {Ba : ℕ}
    {a : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.prod t₁ t₂)}
    (ha : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 a) Qa Ba) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.fst a))
      (fun ρ y => ∃ x, Qa ρ x ∧ y = x.1) Ba :=
  Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE.liftReE_fst ha

theorem liftReE_snd {Γ : List (Ty (atomicSig ℓ Pt))} {t₁ t₂ : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qa : Env Γ → t₁.denote × t₂.denote → Prop} {Ba : ℕ}
    {a : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.prod t₁ t₂)}
    (ha : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 a) Qa Ba) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.snd a))
      (fun ρ y => ∃ x, Qa ρ x ∧ y = x.2) Ba :=
  Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE.liftReE_snd ha

theorem liftReE_inl {Γ : List (Ty (atomicSig ℓ Pt))} {t₁ t₂ : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qa : Env Γ → t₁.denote → Prop} {Ba : ℕ}
    {a : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t₁}
    (ha : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 a) Qa Ba) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.inl (u := t₂) a))
      (fun ρ y => ∃ x, Qa ρ x ∧ y = Sum.inl x) Ba :=
  Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE.liftReE_inl ha

theorem liftReE_inr {Γ : List (Ty (atomicSig ℓ Pt))} {t₁ t₂ : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qa : Env Γ → t₂.denote → Prop} {Ba : ℕ}
    {a : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t₂}
    (ha : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 a) Qa Ba) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.inr (t := t₁) a))
      (fun ρ y => ∃ x, Qa ρ x ∧ y = Sum.inr x) Ba :=
  Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE.liftReE_inr ha

theorem liftReE_some {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qa : Env Γ → t.denote → Prop} {Ba : ℕ}
    {a : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t}
    (ha : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 a) Qa Ba) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.some a))
      (fun ρ y => ∃ x, Qa ρ x ∧ y = some x) Ba :=
  Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE.liftReE_some ha

theorem liftReE_len {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qa : Env Γ → List t.denote → Prop} {Ba : ℕ}
    {a : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.list t)}
    (ha : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 a) Qa Ba) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.len a))
      (fun ρ y => ∃ xs, Qa ρ xs ∧ y = xs.length) Ba :=
  Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE.liftReE_len ha

theorem liftReE_tconst {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qa : Env Γ → t.denote → Prop} {Ba : ℕ}
    {a : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t}
    (ha : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 a) Qa Ba) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.tconst a))
      (fun ρ m => ∃ x, Qa ρ x ∧ m = fun _ => x) Ba :=
  Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE.liftReE_tconst ha

theorem liftReE_mulK {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {Qa : Env Γ → ℕ → Prop} {Ba : ℕ} (k : ℕ) (hk : Fits w k)
    {a : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .nat}
    (ha : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 a) Qa Ba)
    (hfit : ∀ ρ x, P ρ → Qa ρ x → Fits w (k * x)) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.mulK k a))
      (fun ρ y => ∃ x, Qa ρ x ∧ y = k * x) Ba :=
  Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE.liftReE_mulK k hk ha hfit

theorem liftReE_divK {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {Qa : Env Γ → ℕ → Prop} {Ba : ℕ} (k : ℕ) (hk : Fits w k)
    {a : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .nat}
    (ha : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 a) Qa Ba) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.divK k a))
      (fun ρ y => ∃ x, Qa ρ x ∧ y = x / k) Ba :=
  Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE.liftReE_divK k hk ha

theorem liftReE_modK {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {Qa : Env Γ → ℕ → Prop} {Ba : ℕ} (k : ℕ) (hk : Fits w k)
    {a : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .nat}
    (ha : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 a) Qa Ba) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.modK k a))
      (fun ρ y => ∃ x, Qa ρ x ∧ y = x % k) Ba :=
  Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE.liftReE_modK k hk ha

theorem liftReE_add {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {Qa Qb : Env Γ → ℕ → Prop} {Ba Bb : ℕ}
    {a b : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .nat}
    (ha : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 a) Qa Ba)
    (hb : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 b) Qb Bb)
    (hfit : ∀ ρ x y, P ρ → Qa ρ x → Qb ρ y → Fits w (x + y)) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.add a b))
      (fun ρ z => ∃ x y, Qa ρ x ∧ Qb ρ y ∧ z = x + y) (Ba + Bb) :=
  Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE.liftReE_add ha hb hfit

theorem liftReE_sub {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {Qa Qb : Env Γ → ℕ → Prop} {Ba Bb : ℕ}
    {a b : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .nat}
    (ha : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 a) Qa Ba)
    (hb : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 b) Qb Bb) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.sub a b))
      (fun ρ z => ∃ x y, Qa ρ x ∧ Qb ρ y ∧ z = x - y) (Ba + Bb) :=
  Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE.liftReE_sub ha hb

theorem liftReE_lt {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {Qa Qb : Env Γ → ℕ → Prop} {Ba Bb : ℕ}
    {a b : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .nat}
    (ha : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 a) Qa Ba)
    (hb : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 b) Qb Bb) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.lt a b))
      (fun ρ z => ∃ x y, Qa ρ x ∧ Qb ρ y ∧ z = decide (x < y)) (Ba + Bb) :=
  Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE.liftReE_lt ha hb

theorem liftReE_eqN {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {Qa Qb : Env Γ → ℕ → Prop} {Ba Bb : ℕ}
    {a b : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .nat}
    (ha : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 a) Qa Ba)
    (hb : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 b) Qb Bb) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.eqN a b))
      (fun ρ z => ∃ x y, Qa ρ x ∧ Qb ρ y ∧ z = decide (x = y)) (Ba + Bb) :=
  Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE.liftReE_eqN ha hb

theorem liftReE_and {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {Qa Qb : Env Γ → Bool → Prop} {Ba Bb : ℕ}
    {a b : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .bool}
    (ha : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 a) Qa Ba)
    (hb : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 b) Qb Bb) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.and a b))
      (fun ρ z => ∃ x y, Qa ρ x ∧ Qb ρ y ∧ z = (x && y)) (Ba + Bb) :=
  Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE.liftReE_and ha hb

theorem liftReE_pair {Γ : List (Ty (atomicSig ℓ Pt))} {ta tb : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qa : Env Γ → ta.denote → Prop} {Qb : Env Γ → tb.denote → Prop}
    {Ba Bb : ℕ}
    {a : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ ta}
    {b : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ tb}
    (ha : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 a) Qa Ba)
    (hb : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 b) Qb Bb) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.pair a b))
      (fun ρ z => Qa ρ z.1 ∧ Qb ρ z.2) (Ba + Bb) :=
  Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE.liftReE_pair ha hb

theorem liftReE_cons {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qx : Env Γ → t.denote → Prop} {Ql : Env Γ → List t.denote → Prop}
    {Bx Bl : ℕ}
    {x : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t}
    {l : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.list t)}
    (hx : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 x) Qx Bx)
    (hl : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 l) Ql Bl)
    (hfit : ∀ ρ ys, P ρ → Ql ρ ys → Fits w (ys.length + 1)) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.cons x l))
      (fun ρ z => ∃ v ys, Qx ρ v ∧ Ql ρ ys ∧ z = v :: ys) (Bx + Bl) :=
  Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE.liftReE_cons hx hl hfit

theorem liftReE_take {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qn : Env Γ → ℕ → Prop} {Ql : Env Γ → List t.denote → Prop}
    {Bn Bl : ℕ}
    {n : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .nat}
    {l : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.list t)}
    (hn : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 n) Qn Bn)
    (hl : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 l) Ql Bl) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.take n l))
      (fun ρ z => ∃ k ys, Qn ρ k ∧ Ql ρ ys ∧ z = ys.take k) (Bn + Bl) :=
  Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE.liftReE_take hn hl

theorem liftReE_appendL {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qa Qb : Env Γ → List t.denote → Prop} {Ba Bb : ℕ} (Kc : ℕ)
    (hK : Fits w Kc)
    {a b : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.list t)}
    (ha : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 a) Qa Ba)
    (hb : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 b) Qb Bb) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.appendL Kc a b))
      (fun ρ z => ∃ xs ys, Qa ρ xs ∧ Qb ρ ys ∧ z = (xs ++ ys).take Kc) (Ba + Bb) :=
  Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE.liftReE_appendL Kc hK ha hb

theorem liftReE_tget {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qm : Env Γ → (ℕ → t.denote) → Prop} {Qi : Env Γ → ℕ → Prop}
    {Bm Bi : ℕ}
    {m : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.tbl t)}
    {i : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .nat}
    (hm : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 m) Qm Bm)
    (hi : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 i) Qi Bi) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.tget m i))
      (fun ρ z => ∃ f k, Qm ρ f ∧ Qi ρ k ∧ z = f k) (Bm + Bi) :=
  Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE.liftReE_tget hm hi

theorem liftReE_tset {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qm : Env Γ → (ℕ → t.denote) → Prop} {Qi : Env Γ → ℕ → Prop}
    {Qa : Env Γ → t.denote → Prop} {Bm Bi Ba : ℕ}
    {m : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.tbl t)}
    {i : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .nat}
    {a : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t}
    (hm : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 m) Qm Bm)
    (hi : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 i) Qi Bi)
    (ha : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 a) Qa Ba) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.tset m i a))
      (fun ρ f' => ∃ f k v, Qm ρ f ∧ Qi ρ k ∧ Qa ρ v ∧
        f' = fun j => if j = k then v else f j) (Bm + Bi + Ba) :=
  (Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE.liftReE_tset hm hi ha).conseq (fun _ h => h)
    (fun _ _ _ ⟨f, k, v, hf, hk, hv, hz⟩ => ⟨f, k, v, hf, hk, hv, by
      subst hz; funext j; simp [Function.update]⟩) (by omega)

theorem liftReE_letE {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop}
    {Be Bb : ℕ}
    {e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ a}
    {body : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (a :: Γ) b}
    (he : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 e) Qa Be)
    (hb : SessOK w enc A Wd (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (liftReE C K Dh encPt encT decT lam I hw0 body) (fun ρ' y => Qb (envTl ρ') y) Bb) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.letE e body)) Qb (Be + Bb) :=
  Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE.liftReE_letE he hb

theorem liftReE_ite {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qc : Env Γ → Bool → Prop} {Q : Env Γ → t.denote → Prop}
    {Bc Bbody : ℕ}
    {c : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .bool}
    {a b : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t}
    (hc : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 c) Qc Bc)
    (ha : SessOK w enc A Wd (fun ρ => P ρ ∧ Qc ρ true)
      (liftReE C K Dh encPt encT decT lam I hw0 a) Q Bbody)
    (hb : SessOK w enc A Wd (fun ρ => P ρ ∧ Qc ρ false)
      (liftReE C K Dh encPt encT decT lam I hw0 b) Q Bbody)
    (haDyn : LiftQFree (W := W) C K Dh encPt encT decT lam (.ite c a b) →
      ∀ ρ, P ρ → EnvFitsW w enc ρ →
        exprWork Wd.f (liftReX C K Dh encPt encT decT lam a) ρ ≤ Bbody)
    (hbDyn : LiftQFree (W := W) C K Dh encPt encT decT lam (.ite c a b) →
      ∀ ρ, P ρ → EnvFitsW w enc ρ →
        exprWork Wd.f (liftReX C K Dh encPt encT decT lam b) ρ ≤ Bbody) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.ite c a b)) Q (Bc + Bbody) := by
  by_cases hq : LiftQFree (W := W) C K Dh encPt encT decT lam (.ite c a b)
  · have hqabc := hq; simp only [LiftQFree, liftReX, inlOpsE, qFree, Bool.and_eq_true] at hqabc
    rw [liftReE_eq_ret_of_qFree (.ite c a b) hq]
    refine SessOK.ret A Wd ?_ ?_ ?_
    · intro ρ hp hρ
      have h1 := expr_of_liftReE_qFree c hqabc.1.1 hc hp hρ
      refine ⟨h1.1, ?_⟩
      cases hcv : (liftReX C K Dh encPt encT decT lam c).eval ρ
      · exact (expr_of_liftReE_qFree b hqabc.2 hb ⟨hp, hcv ▸ h1.2.1⟩ hρ).1
      · exact (expr_of_liftReE_qFree a hqabc.1.2 ha ⟨hp, hcv ▸ h1.2.1⟩ hρ).1
    · intro ρ hp hρ
      have h1 := expr_of_liftReE_qFree c hqabc.1.1 hc hp hρ
      show Q ρ (if (liftReX C K Dh encPt encT decT lam c).eval ρ then _ else _)
      cases hcv : (liftReX C K Dh encPt encT decT lam c).eval ρ
      · exact (expr_of_liftReE_qFree b hqabc.2 hb ⟨hp, hcv ▸ h1.2.1⟩ hρ).2.1
      · exact (expr_of_liftReE_qFree a hqabc.1.2 ha ⟨hp, hcv ▸ h1.2.1⟩ hρ).2.1
    · intro ρ hp hρ
      have h1 := expr_of_liftReE_qFree c hqabc.1.1 hc hp hρ
      exact Nat.add_le_add h1.2.2 (Nat.max_le.mpr ⟨haDyn hq ρ hp hρ, hbDyn hq ρ hp hρ⟩)
  · have hqf := qFree_eq_false (W := W) hq
    have heq : liftReE C K Dh encPt encT decT lam I hw0 (.ite c a b) =
        .bind (liftReE C K Dh encPt encT decT lam I hw0 c)
          (.ite (.var .zero)
            ((liftReE C K Dh encPt encT decT lam I hw0 a).renameM (fun ⦃_⦄ v => .succ v))
            ((liftReE C K Dh encPt encT decT lam I hw0 b).renameM (fun ⦃_⦄ v => .succ v))) := by
      have h1 := liftReC_eq_reDrop (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := I) (hw0 := hw0) (c := .ret (.ite c a b)) (by
          dsimp only [liftReX, inlOpsE] at hqf
          simp only [inlOpsC, inlOpsE, liftC, liftE, guardQ, hqf, Bool.false_eq_true, ↓reduceIte]; rfl)
      change liftReC C K Dh encPt encT decT lam I hw0 (.ret (.ite c a b)) = _
      rw [h1]
      exact congrArg₂ Comp.bind rfl (congrArg₂ (Comp.ite (.var .zero))
        (reDrop_renameM _ (fun ⦃_⦄ v => .succ v) _ (noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (inlOpsC (inlOpsC (.ret a)))) _)
        (reDrop_renameM _ (fun ⦃_⦄ v => .succ v) _ (noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (inlOpsC (inlOpsC (.ret b)))) _))
    rw [heq]
    have ha' := (sessOK_wk1 ha).conseq
      (P' := fun ρ' : Env (.bool :: Γ) => (P (envTl ρ') ∧ Qc (envTl ρ') (envHd ρ')) ∧
        (Expr.var .zero : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (.bool :: Γ) .bool).eval ρ' = true)
      (fun ρ' h => by rcases ρ' with _ | ⟨v, ρ⟩; dsimp only [Expr.eval, Env.get] at h; exact ⟨h.1.1, h.2 ▸ h.1.2⟩)
      (fun _ _ _ h => h) le_rfl
    have hb' := (sessOK_wk1 hb).conseq
      (P' := fun ρ' : Env (.bool :: Γ) => (P (envTl ρ') ∧ Qc (envTl ρ') (envHd ρ')) ∧
        (Expr.var .zero : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (.bool :: Γ) .bool).eval ρ' = false)
      (fun ρ' h => by rcases ρ' with _ | ⟨v, ρ⟩; dsimp only [Expr.eval, Env.get] at h; exact ⟨h.1.1, h.2 ▸ h.1.2⟩)
      (fun _ _ _ h => h) le_rfl
    exact (SessOK.bind hc (SessOK.ite (b := (.var .zero : Expr _ (.bool :: Γ) .bool)) (Bb := 0) (fun _ _ _ => ⟨trivial, le_rfl⟩) ha' hb')).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- Simpler `liftReE_ite` when both branches already hold under `P` unconditionally. -/
theorem liftReE_ite_u {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} {Bc Bbody : ℕ}
    {c : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .bool}
    {a b : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t}
    (hc : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 c) (fun _ _ => True) Bc)
    (ha : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 a) Q Bbody)
    (hb : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 b) Q Bbody) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.ite c a b)) Q (Bc + Bbody) :=
  liftReE_ite hc
    (ha.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
    (hb.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
    (fun hq ρ hp hρ => by
      simp only [LiftQFree, liftReX, inlOpsE, qFree, Bool.and_eq_true] at hq
      exact (expr_of_liftReE_qFree a hq.1.2 ha hp hρ).2.2)
    (fun hq ρ hp hρ => by
      simp only [LiftQFree, liftReX, inlOpsE, qFree, Bool.and_eq_true] at hq
      exact (expr_of_liftReE_qFree b hq.2 hb hp hρ).2.2)

theorem liftReE_caseOpt {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qe : Env Γ → Option a.denote → Prop}
    {Qa : Env Γ → a.denote → Prop} {Q : Env Γ → t.denote → Prop} {Be Bbody : ℕ}
    {e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.opt a)}
    {n : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t}
    {s : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (a :: Γ) t}
    (he : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 e) Qe Be)
    (hSome : ∀ ρ x, P ρ → Qe ρ (some x) → Qa ρ x)
    (hn : SessOK w enc A Wd (fun ρ => P ρ ∧ Qe ρ none)
      (liftReE C K Dh encPt encT decT lam I hw0 n) Q Bbody)
    (hs : SessOK w enc A Wd (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (liftReE C K Dh encPt encT decT lam I hw0 s) (fun ρ' y => Q (envTl ρ') y) Bbody) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.caseOpt e n s)) Q
      (Be + Bbody) :=
  Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE.liftReE_caseOpt he hSome hn hs

theorem liftReE_caseSum {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qe : Env Γ → (a.denote ⊕ b.denote) → Prop}
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop}
    {Q : Env Γ → t.denote → Prop} {Be Bbody : ℕ}
    {e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.sum a b)}
    {l : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (a :: Γ) t}
    {r : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (b :: Γ) t}
    (he : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 e) Qe Be)
    (hInl : ∀ ρ x, P ρ → Qe ρ (.inl x) → Qa ρ x)
    (hInr : ∀ ρ y, P ρ → Qe ρ (.inr y) → Qb ρ y)
    (hl : SessOK w enc A Wd (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (liftReE C K Dh encPt encT decT lam I hw0 l) (fun ρ' z => Q (envTl ρ') z) Bbody)
    (hr : SessOK w enc A Wd (fun ρ' => P (envTl ρ') ∧ Qb (envTl ρ') (envHd ρ'))
      (liftReE C K Dh encPt encT decT lam I hw0 r) (fun ρ' z => Q (envTl ρ') z) Bbody) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.caseSum e l r)) Q
      (Be + Bbody) :=
  Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE.liftReE_caseSum he hInl hInr hl hr

theorem liftReE_op_pure {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op)
    (hUntbl : (sessTblL ℓ Pt W C K Dh encPt encT decT lam (Sum.inl (Sum.inl o))).isSome = false)
    {Qa : Env Γ → ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o).denote → Prop}
    {Q : Env Γ → ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).cod o).denote → Prop}
    {Ba Bo : ℕ}
    {a : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ
      ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o)}
    (ha : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 a) Qa Ba)
    (hop : ∀ ρ x, P ρ → Qa ρ x → ValFitsW w enc _ x →
      ValFitsW w enc ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).cod o)
        ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).eval o x) ∧
      Fits w (opFitsK * w * ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).ioW o x + 1)) ∧
      Wd.f (Sum.inl (Sum.inl o)) x ≤ Bo ∧
      Q ρ ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).eval o x)) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.op o a)) Q (Ba + Bo) := by
  by_cases hqa : LiftQFree (W := W) C K Dh encPt encT decT lam a
  · have hqo : LiftQFree (W := W) C K Dh encPt encT decT lam (.op o a) := by
      simp only [LiftQFree, liftReX, inlOpsE, qFree, Bool.and_eq_true]
      exact ⟨by simp [hUntbl], hqa⟩
    rw [liftReE_eq_ret_of_qFree (.op o a) hqo]
    refine SessOK.ret A Wd ?_ ?_ ?_
    · intro ρ hp hρ
      have h1 := expr_of_liftReE_qFree a hqa ha hp hρ
      have hva := exprFitsW_val w enc _ ρ hρ h1.1
      have h2 := hop ρ _ hp h1.2.1 hva
      exact ⟨h1.1, h2.1, h2.2.1⟩
    · intro ρ hp hρ
      have h1 := expr_of_liftReE_qFree a hqa ha hp hρ
      have hva := exprFitsW_val w enc _ ρ hρ h1.1
      exact (hop ρ _ hp h1.2.1 hva).2.2.2
    · intro ρ hp hρ
      have h1 := expr_of_liftReE_qFree a hqa ha hp hρ
      have hva := exprFitsW_val w enc _ ρ hρ h1.1
      exact Nat.add_le_add h1.2.2 (hop ρ _ hp h1.2.1 hva).2.2.1
  · have hqf := qFree_eq_false (W := W) hqa
    have hqof : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
        (.op (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (Sum.inl (Sum.inl o))
          (liftReX C K Dh encPt encT decT lam a)) = false := by
      show (!(sessTblL ℓ Pt W C K Dh encPt encT decT lam (Sum.inl (Sum.inl o))).isSome &&
        qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (liftReX C K Dh encPt encT decT lam a)) = false
      rw [hqf, Bool.and_false]
    have h1 : liftE (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
        (liftReX C K Dh encPt encT decT lam (.op o a)) =
        .bind (liftE (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
          (liftReX C K Dh encPt encT decT lam a))
          (.ret (Expr.op (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (Sum.inl (Sum.inl o)) (.var .zero))) := by
      show liftE _ _ _ _ (Expr.op (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (Sum.inl (Sum.inl o)) (liftReX C K Dh encPt encT decT lam a)) = _
      change (if h : (sessTblL ℓ Pt W C K Dh encPt encT decT lam (Sum.inl (Sum.inl o))).isSome = true then _ else _) = _
      rw [dite_eq_right_iff.mpr (fun h => absurd (hUntbl ▸ h) Bool.false_ne_true)]
      change guardQ _ _ _ = _
      simp only [guardQ, hqof, Bool.false_eq_true, ↓reduceIte]
      rfl
    have heq : liftReE C K Dh encPt encT decT lam I hw0 (.op o a) =
        .bind (liftReE C K Dh encPt encT decT lam I hw0 a)
          (.ret (Expr.op (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (Sum.inl (Sum.inl o)) (.var .zero))) :=
      reDrop_congr (J := Fig8Compile.sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0) h1
        (noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (inlOpsC (inlOpsC (.ret (.op o a)))))
    rw [heq]
    exact SessOK.bind ha (SessOK.ret A Wd
      (fun ρ' hp hρ' => by
        rcases ρ' with _ | ⟨x, ρ⟩
        let h := hop ρ x hp.1 hp.2 hρ'.1
        exact ⟨trivial, h.1, h.2.1⟩)
      (fun ρ' hp hρ' => by
        rcases ρ' with _ | ⟨x, ρ⟩
        exact (hop ρ x hp.1 hp.2 hρ'.1).2.2.2)
      (fun ρ' hp hρ' => by
        rcases ρ' with _ | ⟨x, ρ⟩
        change 0 + Wd.f (Sum.inl (Sum.inl o)) x ≤ Bo
        rw [Nat.zero_add]
        exact (hop ρ x hp.1 hp.2 hρ'.1).2.2.1))

/-- Specialized `liftReE_op_pure` for **`AtomicPureOp`**. -/
theorem liftReE_op_atomicPure {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (p : AtomicPureOp)
    {Qa : Env Γ → (AtomicPureOp.dom ℓ Pt p).denote → Prop}
    {Q : Env Γ → (AtomicPureOp.cod ℓ Pt p).denote → Prop}
    {Ba Bo : ℕ}
    {a : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (AtomicPureOp.dom ℓ Pt p)}
    (ha : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 a) Qa Ba)
    (hop : ∀ ρ x, P ρ → Qa ρ x → ValFitsW w enc _ x →
      ValFitsW w enc (AtomicPureOp.cod ℓ Pt p) (AtomicPureOp.eval ℓ Pt p x) ∧
      Fits w (opFitsK * w * ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).ioW (Sum.inl (Sum.inl p)) x + 1)) ∧
      Wd.f (Sum.inl (Sum.inl (Sum.inl (Sum.inl p)))) x ≤ Bo ∧
      Q ρ (AtomicPureOp.eval ℓ Pt p x)) :
    SessOK w enc A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0 (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Sum.inl (Sum.inl p)) a)) Q (Ba + Bo) :=
  liftReE_op_pure (Sum.inl (Sum.inl p)) rfl ha hop

/-- Generic **tabled** primitive operation (`sessTblL (.inl (.inl o))` is `some`):
lifts `.op o a` to `liftReE a >>= query (.inl ⟨.inl (.inl o), h⟩) (.var .zero) >>= ret postE`. -/
theorem liftReE_op_tbl {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op)
    (htbl : (sessTblL ℓ Pt W C K Dh encPt encT decT lam (Sum.inl (Sum.inl o))).isSome = true)
    (hpost : ∀ (y : (((sessTblL ℓ Pt W C K Dh encPt encT decT lam (Sum.inl (Sum.inl o))).get htbl).raw).denote)
      (x : ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o).denote) (ρ : Env Γ),
      exprFitsW w enc
        (((sessTblL ℓ Pt W C K Dh encPt encT decT lam (Sum.inl (Sum.inl o))).get htbl).postE Γ)
        (.cons y (.cons x ρ)) ∧
      exprWork Wd.f
        (((sessTblL ℓ Pt W C K Dh encPt encT decT lam (Sum.inl (Sum.inl o))).get htbl).postE Γ)
        (.cons y (.cons x ρ)) = 0)
    {Qa : Env Γ → ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o).denote → Prop}
    {Q : Env Γ → ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).cod o).denote → Prop}
    {Ba Bq : ℕ}
    {a : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ
      ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o)}
    (ha : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 a) Qa Ba)
    (hqw : ∀ ρ x, P ρ → Qa ρ x → ValFitsW w enc _ x →
      Wd.q (Sum.inl ⟨Sum.inl (Sum.inl o), htbl⟩) x ≤ Bq)
    (hans : ∀ ρ x y, P ρ → Qa ρ x → ValFitsW w enc _ x →
      A (Sum.inl ⟨Sum.inl (Sum.inl o), htbl⟩) x y →
      ValFitsW w enc _ y ∧
      Q ρ ((((sessTblL ℓ Pt W C K Dh encPt encT decT lam (Sum.inl (Sum.inl o))).get htbl).postE Γ).eval
        (.cons y (.cons x ρ)))) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.op o a)) Q (Ba + Bq) := by
  have heq : liftReE C K Dh encPt encT decT lam I hw0 (.op o a) =
      .bind (liftReE C K Dh encPt encT decT lam I hw0 a)
        (.bind (Comp.query (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
            (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))
            (Sum.inl ⟨Sum.inl (Sum.inl o), htbl⟩) (.var .zero))
          (.ret (((sessTblL ℓ Pt W C K Dh encPt encT decT lam (Sum.inl (Sum.inl o))).get htbl).postE Γ))) := by
    exact reDrop_congr (J := Fig8Compile.sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
      (c₁ := liftE _ _ _ _ (liftReX C K Dh encPt encT decT lam (.op o a)))
      (c₂ := .bind (liftE _ _ _ _ (liftReX C K Dh encPt encT decT lam a))
        (.bind (Comp.query (I := withAtomicSmp (Fig8Compile.sessPtIface ℓ Pt W C K Dh encPt encT decT lam I))
            (Sum.inl ⟨Sum.inl (Sum.inl o), htbl⟩) (.var .zero))
          (.ret (((sessTblL ℓ Pt W C K Dh encPt encT decT lam (Sum.inl (Sum.inl o))).get htbl).postE Γ))))
      (by
        change (if h : (sessTblL ℓ Pt W C K Dh encPt encT decT lam (Sum.inl (Sum.inl o))).isSome = true then _ else _) = _
        have hd : ∀ (p : Prop) [Decidable p] {α : Sort _} (t : p → α) (e : ¬p → α) (hp : p),
            (if h : p then t h else e h) = t hp := fun _ inst _ _ _ hp => by
          cases inst with
          | isTrue _ => rfl
          | isFalse hn => exact absurd hp hn
        exact hd _ _ _ htbl)
      (noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (inlOpsC (inlOpsC (.ret (.op o a)))))
  rw [heq]
  have hqNode : SessOK w enc A Wd
      (fun ρ' : Env (((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) :: Γ) =>
        P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (.query (Sum.inl ⟨Sum.inl (Sum.inl o), htbl⟩) (.var .zero))
      (fun ρ' y => A (Sum.inl ⟨Sum.inl (Sum.inl o), htbl⟩) (envHd ρ') y) Bq :=
    (SessOK.query (A := A) (W := Wd) (Be := 0) (Bq := Bq)
      (Sum.inl ⟨Sum.inl (Sum.inl o), htbl⟩) (.var .zero)
      (fun ρ' hp hρ' => by
        rcases ρ' with _ | ⟨x, ρ⟩
        exact ⟨trivial, le_rfl, hqw ρ x hp.1 hp.2 hρ'.1⟩)
      (fun ρ' hp hρ' y hy => by
        rcases ρ' with _ | ⟨x, ρ⟩
        exact ⟨(hans ρ x y hp.1 hp.2 hρ'.1 hy).1, hy⟩)).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hpostNode : SessOK w enc A Wd
      (fun ρ'' : Env ((((sessTblL ℓ Pt W C K Dh encPt encT decT lam (Sum.inl (Sum.inl o))).get htbl).raw) ::
          ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) :: Γ) =>
        (P (envTl (envTl ρ'')) ∧ Qa (envTl (envTl ρ'')) (envHd (envTl ρ''))) ∧
        A (Sum.inl ⟨Sum.inl (Sum.inl o), htbl⟩) (envHd (envTl ρ'')) (envHd ρ''))
      (.ret (((sessTblL ℓ Pt W C K Dh encPt encT decT lam (Sum.inl (Sum.inl o))).get htbl).postE Γ))
      (fun ρ'' z => Q (envTl (envTl ρ'')) z) 0 :=
    SessOK.ret A Wd
      (fun ρ'' _ _ => by rcases ρ'' with _ | ⟨y, _ | ⟨x, ρ⟩⟩; exact (hpost y x ρ).1)
      (fun ρ'' hp hρ'' => by
        rcases ρ'' with _ | ⟨y, _ | ⟨x, ρ⟩⟩
        exact (hans ρ x y hp.1.1 hp.1.2 hρ''.2.1 hp.2).2)
      (fun ρ'' _ _ => by rcases ρ'' with _ | ⟨y, _ | ⟨x, ρ⟩⟩; exact Nat.le_of_eq (hpost y x ρ).2)
  exact (SessOK.bind ha (SessOK.bind hqNode hpostNode)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by change Ba + (Bq + 0) ≤ Ba + Bq; omega)

/-- Typed specialization for **`AtomicPtEncOp.ptEncPk`**. -/
theorem liftReE_op_ptEncPk {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {Qa : Env Γ → Pt → Prop} {Q : Env Γ → PublicKey → Prop} {Ba Bq : ℕ}
    {a : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.base .pt)}
    (ha : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 a) Qa Ba)
    (hqw : ∀ ρ x, P ρ → Qa ρ x → ValFitsW w enc (.base .pt) x →
      Wd.q (Sum.inl ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl .ptEncPk)))), rfl⟩) x ≤ Bq)
    (hans : ∀ ρ x y, P ρ → Qa ρ x → ValFitsW w enc (.base .pt) x →
      A (Sum.inl ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl .ptEncPk)))), rfl⟩) x y →
      ValFitsW w enc (.base .pk) y ∧ Q ρ y) :
    SessOK w enc A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0 (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Sum.inl (Sum.inr (Sum.inl AtomicPtEncOp.ptEncPk))) a))
      Q (Ba + Bq) :=
  liftReE_op_tbl (Sum.inl (Sum.inr (Sum.inl AtomicPtEncOp.ptEncPk))) rfl
    (fun _ _ _ => ⟨by change exprFitsW w enc (.var .zero) _; exact trivial,
      by change exprWork Wd.f (.var .zero) _ = 0; rfl⟩) ha hqw hans

/-- Typed specialization for any **`AtomicSymOp`**. -/
theorem liftReE_op_sym {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} (o : AtomicSymOp)
    {Qa : Env Γ → (AtomicSymOp.dom ℓ Pt o).denote → Prop}
    {Q : Env Γ → (AtomicSymOp.cod ℓ Pt o).denote → Prop} {Ba Bq : ℕ}
    {a : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (AtomicSymOp.dom ℓ Pt o)}
    (ha : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 a) Qa Ba)
    (hqw : ∀ ρ x, P ρ → Qa ρ x → ValFitsW w enc _ x →
      Wd.q (Sum.inl ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr o)))), rfl⟩) x ≤ Bq)
    (hans : ∀ ρ x y, P ρ → Qa ρ x → ValFitsW w enc _ x →
      A (Sum.inl ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr o)))), rfl⟩) x y →
      ValFitsW w enc (AtomicSymOp.cod ℓ Pt o) y ∧ Q ρ y) :
    SessOK w enc A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0 (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Sum.inl (Sum.inr (Sum.inr o))) a))
      Q (Ba + Bq) :=
  liftReE_op_tbl (Sum.inl (Sum.inr (Sum.inr o))) rfl
    (fun _ _ _ => ⟨by change exprFitsW w enc (.var .zero) _; exact trivial,
      by change exprWork Wd.f (.var .zero) _ = 0; rfl⟩) ha hqw hans

/-- Typed specialization for any **`AtomicGroupOp`**. -/
theorem liftReE_op_grp {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} (o : AtomicGroupOp)
    {Qa : Env Γ → (AtomicGroupOp.dom ℓ Pt o).denote → Prop}
    {Q : Env Γ → (AtomicGroupOp.cod ℓ Pt o).denote → Prop} {Ba Bq : ℕ}
    {a : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (AtomicGroupOp.dom ℓ Pt o)}
    (ha : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 a) Qa Ba)
    (hqw : ∀ ρ x, P ρ → Qa ρ x → ValFitsW w enc _ x →
      Wd.q (Sum.inl ⟨Sum.inl (Sum.inl (Sum.inr o)), rfl⟩) x ≤ Bq)
    (hans : ∀ ρ x y, P ρ → Qa ρ x → ValFitsW w enc _ x →
      A (Sum.inl ⟨Sum.inl (Sum.inl (Sum.inr o)), rfl⟩) x y →
      ValFitsW w enc (AtomicGroupOp.cod ℓ Pt o) y ∧ Q ρ y) :
    SessOK w enc A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0 (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Sum.inr o) a))
      Q (Ba + Bq) :=
  liftReE_op_tbl (Sum.inr o) rfl
    (fun _ _ _ => ⟨by change exprFitsW w enc (.var .zero) _; exact trivial,
      by change exprWork Wd.f (.var .zero) _ = 0; rfl⟩) ha hqw hans

/-! ### Bounded expression loops (`findB`, `anyB`, `mapB`, `foldrB`) -/

theorem liftReE_findB {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (Kc Mc : ℕ) (hK : Fits w Kc)
    {ElemOK : Env Γ → a.denote → Prop} {Bl Bp : ℕ}
    {l : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.list a)}
    {p : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (a :: Γ) .bool}
    (hl : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 l)
      (fun ρ xs => (xs.take Kc).length ≤ Mc ∧ ∀ x ∈ xs.take Kc, ElemOK ρ x) Bl)
    (hp : SessOK w enc A Wd (fun ρ' => P (envTl ρ') ∧ ElemOK (envTl ρ') (envHd ρ'))
      (liftReE C K Dh encPt encT decT lam I hw0 p) (fun _ _ => True) Bp) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.findB Kc l p))
      (fun ρ y => ∀ x, y = some x → ElemOK ρ x) (Bl + Mc * Bp) :=
  Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE.liftReE_findB Kc Mc hK hl hp

theorem liftReE_anyB {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (Kc Mc : ℕ) (hK : Fits w Kc)
    {ElemOK : Env Γ → a.denote → Prop} {Bl Bp : ℕ}
    {l : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.list a)}
    {p : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (a :: Γ) .bool}
    (hl : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 l)
      (fun ρ xs => (xs.take Kc).length ≤ Mc ∧ ∀ x ∈ xs.take Kc, ElemOK ρ x) Bl)
    (hp : SessOK w enc A Wd (fun ρ' => P (envTl ρ') ∧ ElemOK (envTl ρ') (envHd ρ'))
      (liftReE C K Dh encPt encT decT lam I hw0 p) (fun _ _ => True) Bp) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.anyB Kc l p))
      (fun _ _ => True) (Bl + Mc * Bp) :=
  Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE.liftReE_anyB Kc Mc hK hl hp


/-- Unconditional **`liftReE` rule for `foldrB`**: works identically when `qFree = true` and when
`qFree = false` (list reversal step adds `0` dynamic cost). Requires `Fits w (Kc + 1)`. -/
theorem liftReE_foldrB {Γ : List (Ty (atomicSig ℓ Pt))} {a u : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (Kc : ℕ) (hK : Fits w Kc) (hK1 : Fits w (Kc + 1))
    (ElemOK : Env Γ → a.denote → Prop) (Inv : Env Γ → ℕ → u.denote → Prop)
    {Bl Bz Bf : ℕ}
    {l : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.list a)}
    {z : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ u}
    {f : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (a :: u :: Γ) u}
    (hl : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 l)
      (fun ρ xs => ∀ x ∈ xs.take Kc, ElemOK ρ x) Bl)
    (hz : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 z)
      (fun ρ acc0 => Inv ρ 0 acc0) Bz)
    (hf : ∀ j < Kc,
      SessOK w enc A Wd
        (fun ρ' => P (envTl (envTl ρ')) ∧ ElemOK (envTl (envTl ρ')) (envHd ρ') ∧
          Inv (envTl (envTl ρ')) j (envHd (envTl ρ')))
        (liftReE C K Dh encPt encT decT lam I hw0 f)
        (fun ρ' y => Inv (envTl (envTl ρ')) (j + 1) y) Bf) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.foldrB Kc l z f))
      (fun ρ y => ∃ m ≤ Kc, Inv ρ m y) (Bl + Bz + Kc * Bf) :=
  (Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK.liftReE_foldrB Kc hK
    (fun j hj => Nat.lt_of_le_of_lt (Nat.le_succ_of_le hj) hK1) hl hz hf).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

end LiftReERules

/-! ## §3. Unconditional `liftReC` `SessOK` rules -/

section LiftReCRules

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}

private theorem liftReC_eq_reDrop' {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t}
    {rhs : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (Fig8Compile.sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)) Γ t}
    (heq : liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
      (inlOpsC (inlOpsC c)) = rhs) :
    liftReC C K Dh encPt encT decT lam I hw0 c =
      reSampC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
        (dropSamplePtC rhs (heq ▸ noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (inlOpsC (inlOpsC c)))) :=
  reDrop_congr _ heq _

theorem liftReC_ite {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qb : Env Γ → Bool → Prop} {Q : Env Γ → t.denote → Prop}
    {Bb Bbody : ℕ}
    {b : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .bool}
    {c d : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t}
    (hb : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 b) Qb Bb)
    (hc : SessOK w enc A Wd (fun ρ => P ρ ∧ Qb ρ true)
      (liftReC C K Dh encPt encT decT lam I hw0 c) Q Bbody)
    (hd : SessOK w enc A Wd (fun ρ => P ρ ∧ Qb ρ false)
      (liftReC C K Dh encPt encT decT lam I hw0 d) Q Bbody) :
    SessOK w enc A Wd P (liftReC C K Dh encPt encT decT lam I hw0 (.ite b c d)) Q
      (Bb + Bbody) :=
  Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE.liftReC_ite hb hc hd

theorem liftReC_caseOpt {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qe : Env Γ → Option a.denote → Prop}
    {Qa : Env Γ → a.denote → Prop} {Q : Env Γ → t.denote → Prop} {Be Bbody : ℕ}
    {e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.opt a)}
    {n : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t}
    {s : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: Γ) t}
    (he : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 e) Qe Be)
    (hSome : ∀ ρ x, P ρ → Qe ρ (some x) → Qa ρ x)
    (hn : SessOK w enc A Wd (fun ρ => P ρ ∧ Qe ρ none)
      (liftReC C K Dh encPt encT decT lam I hw0 n) Q Bbody)
    (hs : SessOK w enc A Wd (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (liftReC C K Dh encPt encT decT lam I hw0 s) (fun ρ' y => Q (envTl ρ') y) Bbody) :
    SessOK w enc A Wd P (liftReC C K Dh encPt encT decT lam I hw0 (.caseOpt e n s)) Q
      (Be + Bbody) :=
  Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE.liftReC_caseOpt he hSome hn hs

theorem liftReC_caseSum {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qe : Env Γ → (a.denote ⊕ b.denote) → Prop}
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop}
    {Q : Env Γ → t.denote → Prop} {Be Bbody : ℕ}
    {e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.sum a b)}
    {l : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: Γ) t}
    {r : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (b :: Γ) t}
    (he : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 e) Qe Be)
    (hInl : ∀ ρ x, P ρ → Qe ρ (.inl x) → Qa ρ x)
    (hInr : ∀ ρ y, P ρ → Qe ρ (.inr y) → Qb ρ y)
    (hl : SessOK w enc A Wd (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (liftReC C K Dh encPt encT decT lam I hw0 l) (fun ρ' z => Q (envTl ρ') z) Bbody)
    (hr : SessOK w enc A Wd (fun ρ' => P (envTl ρ') ∧ Qb (envTl ρ') (envHd ρ'))
      (liftReC C K Dh encPt encT decT lam I hw0 r) (fun ρ' z => Q (envTl ρ') z) Bbody) :
    SessOK w enc A Wd P (liftReC C K Dh encPt encT decT lam I hw0 (.caseSum e l r)) Q
      (Be + Bbody) :=
  Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE.liftReC_caseSum he hInl hInr hl hr

theorem liftReC_query {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} (g : I.Tag)
    {Qe : Env Γ → (I.dom g).denote → Prop} {Q : Env Γ → (I.cod g).denote → Prop} {Be Bq : ℕ}
    {e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (I.dom g)}
    (he : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 e) Qe Be)
    (hqw : ∀ ρ x, P ρ → Qe ρ x → ValFitsW w enc (I.dom g) x → Wd.q (Sum.inr (Sum.inr g)) x ≤ Bq)
    (hans : ∀ ρ x y, P ρ → Qe ρ x → ValFitsW w enc (I.dom g) x →
      A (Sum.inr (Sum.inr g)) x y → ValFitsW w enc (I.cod g) y ∧ Q ρ y) :
    SessOK w enc A Wd P
      (liftReC C K Dh encPt encT decT lam I hw0 (.query (I := withAtomicSmp I) g e)) Q
      (Be + Bq) :=
  Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE.liftReC_query g he hqw hans

theorem liftReC_sample_pt {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {Qe : Env Γ → Unit → Prop} {Q : Env Γ → Pt → Prop} {Be Bq : ℕ}
    {e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .unit}
    (he : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 e) Qe Be)
    (hqw : ∀ ρ, P ρ → Qe ρ () → Wd.q (Sum.inr (Sum.inl ⟨UniformSamplerTag.base .pt, rfl⟩)) () ≤ Bq)
    (hans : ∀ ρ y, P ρ → Qe ρ () →
      A (Sum.inr (Sum.inl ⟨UniformSamplerTag.base .pt, rfl⟩)) () y →
      ValFitsW w enc (.base .pt) y ∧ Q ρ y) :
    SessOK w enc A Wd P
      (liftReC C K Dh encPt encT decT lam I hw0
        (.sample (I := withAtomicSmp I) (UniformSamplerTag.base .pt) e)) Q (Be + Bq) := by
  have hs : (ptStbl ℓ Pt W I (UniformSamplerTag.base .pt)).isSome = true := rfl
  by_cases hq : LiftQFree (W := W) C K Dh encPt encT decT lam e
  · rw [liftReC_eq_reDrop' (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := I) (hw0 := hw0) (c := .sample (I := withAtomicSmp I) (UniformSamplerTag.base .pt) e) (by
      simp only [inlOpsC, liftC, hs, ↓reduceDIte, hq, ↓reduceIte]; rfl)]
    exact SessOK.query (A := A) (W := Wd) (Sum.inr (Sum.inl ⟨UniformSamplerTag.base .pt, rfl⟩))
      (liftReX C K Dh encPt encT decT lam e)
      (fun ρ hp hρ =>
        let h1 := expr_of_liftReE_qFree e hq he hp hρ
        ⟨h1.1, h1.2.2, hqw ρ hp h1.2.1⟩)
      (fun ρ hp hρ y hy => hans ρ y hp (expr_of_liftReE_qFree e hq he hp hρ).2.1 hy)
  · have hqf : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
        (liftReX C K Dh encPt encT decT lam e) = false := Bool.eq_false_iff.mpr hq
    rw [liftReC_eq_reDrop' (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := I) (hw0 := hw0) (c := .sample (I := withAtomicSmp I) (UniformSamplerTag.base .pt) e) (by
      simp only [inlOpsC, liftC, hs, ↓reduceDIte, hqf, Bool.false_eq_true, ↓reduceIte]; rfl)]
    exact (SessOK.bind he (SessOK.query (A := A) (W := Wd) (Be := 0) (Bq := Bq)
      (Sum.inr (Sum.inl ⟨UniformSamplerTag.base .pt, rfl⟩)) (.var .zero)
      (fun ρ' hp _ => ⟨trivial, le_rfl, hqw (envTl ρ') hp.1 hp.2⟩)
      (fun ρ' hp _ y hy => hans (envTl ρ') y hp.1 hp.2 hy))).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)


theorem liftReC_iter {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (n : ℕ) (hn : Fits w n)
    (Inv : Env Γ → ℕ → t.denote → Prop) {Be Bb : ℕ}
    {e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t}
    {body : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (t :: Γ) t}
    (he : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 e)
      (fun ρ v => Inv ρ 0 v) Be)
    (hb : ∀ j < n, SessOK w enc A Wd (fun ρ' => P (envTl ρ') ∧ Inv (envTl ρ') j (envHd ρ'))
      (liftReC C K Dh encPt encT decT lam I hw0 body)
      (fun ρ' y => Inv (envTl ρ') (j + 1) y) Bb) :
    SessOK w enc A Wd P (liftReC C K Dh encPt encT decT lam I hw0 (.iter n e body))
      (fun ρ y => Inv ρ n y) (Be + n * Bb) := by
  by_cases hq : LiftQFree (W := W) C K Dh encPt encT decT lam e
  · rw [Fig8LiftReSOK.liftReC_iter_of_qFree C K Dh encPt encT decT lam I hw0 n e body hq]
    exact SessOK.iter n _ _ Inv hn
      (fun ρ hp hρ => let h1 := expr_of_liftReE_qFree e hq he hp hρ; ⟨h1.1, h1.2.2, h1.2.1⟩) hb
  · have hqf : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
        (liftReX C K Dh encPt encT decT lam e) = false := Bool.eq_false_iff.mpr hq
    have heq : liftReC C K Dh encPt encT decT lam I hw0 (.iter n e body) =
        .bind (liftReE C K Dh encPt encT decT lam I hw0 e)
          (.iter n (.var .zero)
            ((liftReC C K Dh encPt encT decT lam I hw0 body).renameM (liftRen (fun ⦃_⦄ v => .succ v)))) := by
      rw [liftReC_eq_reDrop' (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := I) (hw0 := hw0) (c := .iter n e body) (by
        simp only [inlOpsC, liftC, hqf, Bool.false_eq_true, ↓reduceIte]; rfl)]
      exact congrArg₂ Comp.bind rfl (congrArg (Comp.iter n (.var .zero))
        (reDrop_renameM _ (liftRen (fun ⦃_⦄ v => .succ v)) _ (noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (inlOpsC (inlOpsC body))) _))
    rw [heq]
    exact (SessOK.bind he (SessOK.iter (Be := 0) (Bb := Bb) n (e := (.var .zero : Expr _ (t :: Γ) t)) _
      (fun ρ' j v => Inv (envTl ρ') j v) hn
      (fun ρ' hp _ => by rcases ρ' with _ | ⟨v, ρ⟩; exact ⟨trivial, le_rfl, hp.2⟩)
      (fun j hj => (sessOK_liftWk1 (hb j hj)).conseq
        (fun _ h => ⟨h.1.1, h.2⟩) (fun _ _ _ h => h) le_rfl))).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)

theorem liftReC_findM {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (Kc Mc : ℕ) (hK : Fits w Kc)
    {ElemOK : Env Γ → a.denote → Prop} {Bl Bp : ℕ}
    {l : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.list a)}
    {p : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: Γ) .bool}
    (hl : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 l)
      (fun ρ xs => (xs.take Kc).length ≤ Mc ∧ ∀ x ∈ xs.take Kc, ElemOK ρ x) Bl)
    (hp : SessOK w enc A Wd (fun ρ' => P (envTl ρ') ∧ ElemOK (envTl ρ') (envHd ρ'))
      (liftReC C K Dh encPt encT decT lam I hw0 p) (fun _ _ => True) Bp) :
    SessOK w enc A Wd P (liftReC C K Dh encPt encT decT lam I hw0 (.findM Kc l p))
      (fun ρ y => ∀ x, y = some x → ElemOK ρ x) (Bl + Mc * Bp) :=
  Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE.liftReC_findM Kc Mc hK hl hp

theorem liftReC_anyM {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (Kc Mc : ℕ) (hK : Fits w Kc)
    {ElemOK : Env Γ → a.denote → Prop} {Bl Bp : ℕ}
    {l : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.list a)}
    {p : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: Γ) .bool}
    (hl : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 l)
      (fun ρ xs => (xs.take Kc).length ≤ Mc ∧ ∀ x ∈ xs.take Kc, ElemOK ρ x) Bl)
    (hp : SessOK w enc A Wd (fun ρ' => P (envTl ρ') ∧ ElemOK (envTl ρ') (envHd ρ'))
      (liftReC C K Dh encPt encT decT lam I hw0 p) (fun _ _ => True) Bp) :
    SessOK w enc A Wd P (liftReC C K Dh encPt encT decT lam I hw0 (.anyM Kc l p))
      (fun _ _ => True) (Bl + Mc * Bp) :=
  Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE.liftReC_anyM Kc Mc hK hl hp


end LiftReCRules

/-! ## §4. Unconditional `compilePureAuxExpr` / `ULiftMacroCert` helpers -/

section CompilePureAux

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {S₁ : Sig} {O₁ : Ops S₁} {I₁ : Iface S₁ (unifSpec + W)} {auxT : Ty (atomicSig ℓ Pt)}

/-- Lifted operator call site `compilePureAuxExpr M (.op o a)` (pure or tabled `M.opMacro o`!). -/
theorem liftReE_compilePureAuxExpr_op
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁
      (withAtomicSmp I) auxT)
    {Γ : List (Ty S₁)} (o : O₁.Op) (a : Expr O₁ Γ (O₁.dom o))
    {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Qa : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort (O₁.dom o)).denote → Prop}
    {OpPre : (mapTy M.fSort (O₁.dom o)).denote → auxT.denote → Prop}
    {OpPost : (mapTy M.fSort (O₁.dom o)).denote → auxT.denote →
      (mapTy M.fSort (O₁.cod o)).denote → Prop}
    {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort (O₁.cod o)).denote → Prop}
    {Ba Bo : ℕ}
    (ha : SessOK w enc A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M a)) Qa Ba)
    (hop : SessOK w enc A Wd (fun ρ => OpPre (envHd ρ) (envHd (envTl ρ)))
      (liftReE C K Dh encPt encT decT lam I hw0 (M.opMacro o))
      (fun ρ y => OpPost (envHd ρ) (envHd (envTl ρ)) y) Bo)
    (hpre : ∀ ρ x, P ρ → Qa ρ x → OpPre x (ρ.get (auxVar M.fSort auxT Γ)))
    (hpost : ∀ ρ x y, P ρ → Qa ρ x → OpPost x (ρ.get (auxVar M.fSort auxT Γ)) y → Q ρ y) :
    SessOK w enc A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M (.op o a))) Q (Ba + Bo) :=
  liftReE_letE ha
    ((SessOK.liftReE_callPureMacroAux M.fSort auxT Γ hop).conseq
      (fun ρ' hp => hpre (envTl ρ') (envHd ρ') hp.1 hp.2)
      (fun ρ' y hp hy => hpost (envTl ρ') (envHd ρ') y hp.1 hp.2 hy) le_rfl)

/-- Lifted sampler call site `compilePureAuxComp M (.sample s e)` (unconditional on `e`!). -/
theorem liftReC_compilePureAuxComp_sample
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁
      (withAtomicSmp I) auxT)
    {Γ : List (Ty S₁)} (s : I₁.smp.Samp) (e : Expr O₁ Γ (I₁.smp.sDom s))
    {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Qe : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort (I₁.smp.sDom s)).denote → Prop}
    {SPre : (mapTy M.fSort (I₁.smp.sDom s)).denote → auxT.denote → Prop}
    {SPost : (mapTy M.fSort (I₁.smp.sDom s)).denote → auxT.denote →
      (mapTy M.fSort (I₁.smp.sTy s)).denote → Prop}
    {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort (I₁.smp.sTy s)).denote → Prop}
    {Be Bs : ℕ}
    (he : SessOK w enc A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M e)) Qe Be)
    (hsamp : SessOK w enc A Wd (fun ρ => SPre (envHd ρ) (envHd (envTl ρ)))
      (liftReC C K Dh encPt encT decT lam I hw0 (M.sampMacro s))
      (fun ρ y => SPost (envHd ρ) (envHd (envTl ρ)) y) Bs)
    (hpre : ∀ ρ x, P ρ → Qe ρ x → SPre x (ρ.get (auxVar M.fSort auxT Γ)))
    (hpost : ∀ ρ x y, P ρ → Qe ρ x → SPost x (ρ.get (auxVar M.fSort auxT Γ)) y → Q ρ y) :
    SessOK w enc A Wd P
      (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M (.sample s e))) Q
      (Be + Bs) :=
  SessOK.bind he
    ((SessOK.liftReC_callMacroAux M.fSort auxT Γ hsamp).conseq
      (fun ρ' hp => hpre (envTl ρ') (envHd ρ') hp.1 hp.2)
      (fun ρ' y hp hy => hpost (envTl ρ') (envHd ρ') y hp.1 hp.2 hy) le_rfl)

/-- Lifted query call site `compilePureAuxComp M (.query g e)` (unconditional on `e`!). -/
theorem liftReC_compilePureAuxComp_query
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁
      (withAtomicSmp I) auxT)
    {Γ : List (Ty S₁)} (g : I₁.Tag) (e : Expr O₁ Γ (I₁.dom g))
    {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Qe : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort (I₁.dom g)).denote → Prop}
    {QPre : (mapTy M.fSort (I₁.dom g)).denote → auxT.denote → Prop}
    {QPost : (mapTy M.fSort (I₁.dom g)).denote → auxT.denote →
      (mapTy M.fSort (I₁.cod g)).denote → Prop}
    {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort (I₁.cod g)).denote → Prop}
    {Be Bq : ℕ}
    (he : SessOK w enc A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M e)) Qe Be)
    (hqry : SessOK w enc A Wd (fun ρ => QPre (envHd ρ) (envHd (envTl ρ)))
      (liftReC C K Dh encPt encT decT lam I hw0 (M.queryMacro g))
      (fun ρ y => QPost (envHd ρ) (envHd (envTl ρ)) y) Bq)
    (hpre : ∀ ρ x, P ρ → Qe ρ x → QPre x (ρ.get (auxVar M.fSort auxT Γ)))
    (hpost : ∀ ρ x y, P ρ → Qe ρ x → QPost x (ρ.get (auxVar M.fSort auxT Γ)) y → Q ρ y) :
    SessOK w enc A Wd P
      (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M (.query g e))) Q
      (Be + Bq) :=
  SessOK.bind he
    ((SessOK.liftReC_callMacroAux M.fSort auxT Γ hqry).conseq
      (fun ρ' hp => hpre (envTl ρ') (envHd ρ') hp.1 hp.2)
      (fun ρ' y hp hy => hpost (envTl ρ') (envHd ρ') y hp.1 hp.2 hy) le_rfl)

/-- **Unconditional `MacroCert`** (`SessOK` for `opMacro`, `sampMacro`, and `queryMacro`) allowing
tabled crypto primitives in `opMacro`. -/
structure ULiftMacroCert
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁
      (withAtomicSmp I) auxT)
    (OpPre : (o : O₁.Op) → (mapTy M.fSort (O₁.dom o)).denote → auxT.denote → Prop)
    (OpPost : (o : O₁.Op) → (mapTy M.fSort (O₁.dom o)).denote → auxT.denote →
      (mapTy M.fSort (O₁.cod o)).denote → Prop)
    (SPre : (s : I₁.smp.Samp) → (mapTy M.fSort (I₁.smp.sDom s)).denote → auxT.denote → Prop)
    (SPost : (s : I₁.smp.Samp) → (mapTy M.fSort (I₁.smp.sDom s)).denote → auxT.denote →
      (mapTy M.fSort (I₁.smp.sTy s)).denote → Prop)
    (QPre : (g : I₁.Tag) → (mapTy M.fSort (I₁.dom g)).denote → auxT.denote → Prop)
    (QPost : (g : I₁.Tag) → (mapTy M.fSort (I₁.dom g)).denote → auxT.denote →
      (mapTy M.fSort (I₁.cod g)).denote → Prop)
    (opB : O₁.Op → ℕ) (sB : I₁.smp.Samp → ℕ) (qB : I₁.Tag → ℕ) : Prop where
  op : ∀ o, SessOK w enc A Wd (fun ρ => OpPre o (envHd ρ) (envHd (envTl ρ)))
    (liftReE C K Dh encPt encT decT lam I hw0 (M.opMacro o))
    (fun ρ y => OpPost o (envHd ρ) (envHd (envTl ρ)) y) (opB o)
  samp : ∀ s, SessOK w enc A Wd (fun ρ => SPre s (envHd ρ) (envHd (envTl ρ)))
    (liftReC C K Dh encPt encT decT lam I hw0 (M.sampMacro s))
    (fun ρ y => SPost s (envHd ρ) (envHd (envTl ρ)) y) (sB s)
  query : ∀ g, SessOK w enc A Wd (fun ρ => QPre g (envHd ρ) (envHd (envTl ρ)))
    (liftReC C K Dh encPt encT decT lam I hw0 (M.queryMacro g))
    (fun ρ y => QPost g (envHd ρ) (envHd (envTl ρ)) y) (qB g)

end CompilePureAux

end Computational.Proofs.WordRAM.Session.Fig8CkaLiftE
