/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Fig8LiftReSOK  -- proof-setup: allow-public-import SessOK, LiftQFree, liftReX, and liftReC appear in exported signatures
public import Computational.Proofs.WordRAM.Session.KitLiftRe  -- proof-setup: allow-public-import SessOK.kitLiftC_renameM appears in rename transfers
public import Computational.Proofs.WordRAM.Compile.NatRange  -- proof-setup: allow-public-import OpHooks, AEnv, Shp, Sat, EnvSat, aExpr appear in exported signatures
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.Fits

/-!
# Tabled-Op & Full-Sampler `SessOK` Combinators over `liftReC` / `liftReE` (`LiftReTabledSOK`)

**Not trusted.** Extends `Fig8LiftReSOK`'s `LiftQFree`-only rules to:

1. **All 6 `atomicSamplers ℓ Pt` tags**: `bool`, `index N`, `.base .bv128`, `.base .bv256`,
   `.base .bv512`, and `.base .pt` (which `ptStbl` rewrites to query `.inr (.inl ⟨.base .pt, rfl⟩)`).
2. **Non-`qFree` (`liftReE`) `Comp` head combinators**: `ite`, `caseOpt`, `caseSum`, `query`,
   `sample`, `iter`, `findM`, `anyM`, `mapM`, `foldM`, working uniformly whether the head
   expression is tabled-op-free (`LiftQFree`) or contains tabled ops (`ptEnc`, `sym`, `grp`).
3. **`SessOK.liftReE` helpers**: `postE` facts on `sessTblL` and expression-lift combinators.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec)
open ReductionDsl (AtomicBaseUnif AtomicUnifBase Comp Env Expr Iface Ops Sig Ty UniformSamplerTag
  Var atomicFig8Ops atomicSessionOps atomicSig liftRen)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.LiftReTabledSOK

open _root_.MainSecurity (Fits)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed liftC qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  wireEval)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC inlOpsC isSamplePt noSamp
  ptStbl sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl envHd_cons envTl_cons)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (LiftQFree exprFitsW_liftReX
  exprWork_liftReX liftReX liftReX_eval liftReC_ret_of_qFree liftReC_ite_of_qFree
  liftReC_caseOpt_of_qFree liftReC_caseSum_of_qFree liftReC_query_of_qFree
  liftReC_sample_bool_of_qFree liftReC_iter_of_qFree liftReC_findM_of_qFree
  liftReC_anyM_of_qFree liftReC_mapM_of_qFree liftReC_foldM_of_qFree SessOK.mapM)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE)

/-! ## 1. Generic `SessOK` weakening & `dropSamplePtC` / `reSampC` rename lemmas -/

section GenericSess

/-- Fit-aware consequence rule: `P' → P` and `Q → Q'` may assume `EnvFitsW w enc ρ`. -/
theorem SessOK.conseqF {w : ℕ} {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred J}
    {Wd : SiteD O J} {Γ : List (Ty S)} {t : Ty S} {P P' : Env Γ → Prop} {c : Comp O J Γ t}
    {Q Q' : Env Γ → t.denote → Prop} {B B' : ℕ}
    (h : SessOK w enc A Wd P c Q B)
    (hP : ∀ ρ, P' ρ → EnvFitsW w enc ρ → P ρ)
    (hQ : ∀ ρ y, P' ρ → EnvFitsW w enc ρ → Q ρ y → Q' ρ y)
    (hB : B ≤ B') :
    SessOK w enc A Wd P' c Q' B' where
  fits ρ hp hρ := h.fits ρ (hP ρ hp hρ) hρ
  post ρ hp hρ y hy := hQ ρ y hp hρ (h.post ρ (hP ρ hp hρ) hρ y hy)
  dyn ρ hp hρ := (h.dyn ρ (hP ρ hp hρ) hρ).trans hB

/-- Extract `exprFitsW`, `exprWork ≤ B`, and post from `SessOK` on `.ret e`. -/
theorem SessOK.ret_dest {w : ℕ} {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred J}
    {Wd : SiteD O J} {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop}
    {Q : Env Γ → t.denote → Prop} {B : ℕ} {e : Expr O Γ t}
    (h : SessOK w enc A Wd P (.ret e) Q B) (ρ : Env Γ) (hp : P ρ) (hρ : EnvFitsW w enc ρ) :
    exprFitsW w enc e ρ ∧ exprWork Wd.f e ρ ≤ B ∧ Q ρ (e.eval ρ) :=
  ⟨h.fits ρ hp hρ, h.dyn ρ hp hρ, h.post ρ hp hρ (e.eval ρ) (by simp [wireEval, gsupp])⟩

/-- Weakening of a `SessOK` certificate via `Comp.wk1` (`envTl` pullback). -/
theorem SessOK.wk1 {w : ℕ} {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred J}
    {Wd : SiteD O J} {Γ : List (Ty S)} {a t : Ty S} {P : Env Γ → Prop}
    {Q : Env Γ → t.denote → Prop} {c : Comp O J Γ t} {B : ℕ}
    (h : SessOK w enc A Wd P c Q B) :
    SessOK w enc A Wd (fun ρ : Env (a :: Γ) => P (envTl ρ))
      c.wk1 (fun ρ y => Q (envTl ρ) y) B :=
  SessOK.renameM _ h fun ρ' hp hρ' => by
    rcases ρ' with _ | ⟨_, ρ⟩
    exact ⟨ρ, hp, hρ'.2, fun _ _ => rfl, fun _ hy => hy⟩

/-- Weakening `SessOK` under `Comp.wk2` (two prepended variables). -/
theorem SessOK.wk2 {w : ℕ} {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred J}
    {Wd : SiteD O J} {Γ : List (Ty S)} {a b t : Ty S} {P : Env Γ → Prop}
    {Q : Env Γ → t.denote → Prop} {c : Comp O J Γ t} {B : ℕ}
    (h : SessOK w enc A Wd P c Q B) :
    SessOK w enc A Wd (fun ρ : Env (a :: b :: Γ) => P (envTl (envTl ρ)))
      c.wk2 (fun ρ y => Q (envTl (envTl ρ)) y) B :=
  SessOK.renameM _ h fun ρ' hp hρ' => by
    rcases ρ' with _ | ⟨_, _ | ⟨_, ρ⟩⟩
    exact ⟨ρ, hp, hρ'.2.2, fun _ _ => rfl, fun _ hy => hy⟩

/-- Pulling back `SessOK` under `liftRen (fun _ v => .succ v)` (dropping var 1). -/
theorem SessOK.liftWk1 {w : ℕ} {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred J}
    {Wd : SiteD O J} {Γ : List (Ty S)} {x a t : Ty S}
    {P : Env (x :: Γ) → Prop} {Q : Env (x :: Γ) → t.denote → Prop}
    {c : Comp O J (x :: Γ) t} {B : ℕ}
    (h : SessOK w enc A Wd P c Q B) :
    SessOK w enc A Wd
      (fun ρ : Env (x :: a :: Γ) => P (.cons (envHd ρ) (envTl (envTl ρ))))
      (c.renameM (liftRen (fun ⦃_⦄ v => .succ v)))
      (fun ρ y => Q (.cons (envHd ρ) (envTl (envTl ρ))) y) B :=
  SessOK.renameM _ h fun ρ' hp hρ' => by
    rcases ρ' with _ | ⟨v, _ | ⟨_, ρ⟩⟩
    exact ⟨.cons v ρ, hp, ⟨hρ'.1, hρ'.2.2⟩,
      fun _ u => by cases u <;> rfl, fun _ hy => hy⟩

/-- Pulling back `SessOK` under `liftRen (liftRen (fun _ v => .succ (.succ v)))`. -/
theorem SessOK.lift2Wk2 {w : ℕ} {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred J}
    {Wd : SiteD O J} {Γ : List (Ty S)} {x y a b t : Ty S}
    {P : Env (x :: y :: Γ) → Prop} {Q : Env (x :: y :: Γ) → t.denote → Prop}
    {c : Comp O J (x :: y :: Γ) t} {B : ℕ}
    (h : SessOK w enc A Wd P c Q B) :
    SessOK w enc A Wd
      (fun ρ : Env (x :: y :: a :: b :: Γ) =>
        P (.cons (envHd ρ) (.cons (envHd (envTl ρ)) (envTl (envTl (envTl (envTl ρ)))))))
      (c.renameM (liftRen (liftRen (fun ⦃_⦄ v => .succ (.succ v)))))
      (fun ρ r =>
        Q (.cons (envHd ρ) (.cons (envHd (envTl ρ)) (envTl (envTl (envTl (envTl ρ)))))) r) B :=
  SessOK.renameM _ h fun ρ' hp hρ' => by
    rcases ρ' with _ | ⟨vx, _ | ⟨vy, _ | ⟨_, _ | ⟨_, ρ⟩⟩⟩⟩
    exact ⟨.cons vx (.cons vy ρ), hp, ⟨hρ'.1, hρ'.2.1, hρ'.2.2.2.2⟩,
      fun _ u => by rcases u with _ | _ | u <;> rfl, fun _ hy => hy⟩

/-- Pulling back `SessOK` under `liftRen (liftRen (fun _ v => .succ (.succ (.succ v))))`. -/
theorem SessOK.lift2Wk3 {w : ℕ} {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred J}
    {Wd : SiteD O J} {Γ : List (Ty S)} {x y a b d t : Ty S}
    {P : Env (x :: y :: Γ) → Prop} {Q : Env (x :: y :: Γ) → t.denote → Prop}
    {c : Comp O J (x :: y :: Γ) t} {B : ℕ}
    (h : SessOK w enc A Wd P c Q B) :
    SessOK w enc A Wd
      (fun ρ : Env (x :: y :: a :: b :: d :: Γ) =>
        P (.cons (envHd ρ) (.cons (envHd (envTl ρ))
          (envTl (envTl (envTl (envTl (envTl ρ))))))))
      (c.renameM (liftRen (liftRen (fun ⦃_⦄ v => .succ (.succ (.succ v))))))
      (fun ρ r =>
        Q (.cons (envHd ρ) (.cons (envHd (envTl ρ))
          (envTl (envTl (envTl (envTl (envTl ρ))))))) r) B :=
  SessOK.renameM _ h fun ρ' hp hρ' => by
    rcases ρ' with _ | ⟨vx, _ | ⟨vy, _ | ⟨_, _ | ⟨_, _ | ⟨_, ρ⟩⟩⟩⟩⟩
    exact ⟨.cons vx (.cons vy ρ), hp, ⟨hρ'.1, hρ'.2.1, hρ'.2.2.2.2.2⟩,
      fun _ u => by rcases u with _ | _ | u <;> rfl, fun _ hy => hy⟩

private theorem dropSamplePtC_renameM_local {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O (withAtomicSmp J) Γ t)
      (h : noSamp isSamplePt c = true) (h' : noSamp isSamplePt (c.renameM ξ) = true),
      dropSamplePtC (c.renameM ξ) h' = (dropSamplePtC c h).renameM ξ
  | _, _, _, _, .ret _, _, _ => rfl
  | _, _, _, ξ, .bind c k, h, h' => by
    dsimp only [Comp.renameM, dropSamplePtC]
    congr 1
    · exact dropSamplePtC_renameM_local ξ c _ _
    · exact dropSamplePtC_renameM_local (liftRen ξ) k _ _
  | _, _, _, ξ, .ite _ c d, h, h' => by
    dsimp only [Comp.renameM, dropSamplePtC]
    congr 1
    · exact dropSamplePtC_renameM_local ξ c _ _
    · exact dropSamplePtC_renameM_local ξ d _ _
  | _, _, _, ξ, .caseOpt _ n s, h, h' => by
    dsimp only [Comp.renameM, dropSamplePtC]
    congr 1
    · exact dropSamplePtC_renameM_local ξ n _ _
    · exact dropSamplePtC_renameM_local (liftRen ξ) s _ _
  | _, _, _, ξ, .caseSum _ l r, h, h' => by
    dsimp only [Comp.renameM, dropSamplePtC]
    congr 1
    · exact dropSamplePtC_renameM_local (liftRen ξ) l _ _
    · exact dropSamplePtC_renameM_local (liftRen ξ) r _ _
  | _, _, _, _, .sample s _, h, _ => by
    rcases s with _ | _ | (_ | _ | _ | _)
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · simp [noSamp, isSamplePt] at h
  | _, _, _, _, .query _ _, _, _ => rfl
  | _, _, _, ξ, .iter _ _ body, h, h' => by
    dsimp only [Comp.renameM, dropSamplePtC]
    congr 1; exact dropSamplePtC_renameM_local (liftRen ξ) body _ _
  | _, _, _, ξ, .findM _ _ p, h, h' => by
    dsimp only [Comp.renameM, dropSamplePtC]
    congr 1; exact dropSamplePtC_renameM_local (liftRen ξ) p _ _
  | _, _, _, ξ, .anyM _ _ p, h, h' => by
    dsimp only [Comp.renameM, dropSamplePtC]
    congr 1; exact dropSamplePtC_renameM_local (liftRen ξ) p _ _
  | _, _, _, ξ, .mapM _ _ f, h, h' => by
    dsimp only [Comp.renameM, dropSamplePtC]
    congr 1; exact dropSamplePtC_renameM_local (liftRen ξ) f _ _
  | _, _, _, ξ, .consumeFirstM _ _ p _, h, h' => by
    dsimp only [Comp.renameM, dropSamplePtC]
    congr 1; exact dropSamplePtC_renameM_local (liftRen ξ) p _ _
  | _, _, _, ξ, .foldM _ _ _ f, h, h' => by
    dsimp only [Comp.renameM, dropSamplePtC]
    congr 1; exact dropSamplePtC_renameM_local (liftRen (liftRen ξ)) f _ _

private theorem reSampC_renameM_local {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} (f : SampFn J) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O J Γ t),
      reSampC f (c.renameM ξ) = (reSampC f c).renameM ξ
  | _, _, _, _, .ret _ => rfl
  | _, _, _, ξ, .bind c k => by
    dsimp only [Comp.renameM, reSampC]
    rw [reSampC_renameM_local f ξ c, reSampC_renameM_local f (liftRen ξ) k]
  | _, _, _, ξ, .ite _ c d => by
    dsimp only [Comp.renameM, reSampC]
    rw [reSampC_renameM_local f ξ c, reSampC_renameM_local f ξ d]
  | _, _, _, ξ, .caseOpt _ n s => by
    dsimp only [Comp.renameM, reSampC]
    rw [reSampC_renameM_local f ξ n, reSampC_renameM_local f (liftRen ξ) s]
  | _, _, _, ξ, .caseSum _ l r => by
    dsimp only [Comp.renameM, reSampC]
    rw [reSampC_renameM_local f (liftRen ξ) l, reSampC_renameM_local f (liftRen ξ) r]
  | _, _, _, _, .sample _ _ => rfl
  | _, _, _, _, .query _ _ => rfl
  | _, _, _, ξ, .iter _ _ body => by
    dsimp only [Comp.renameM, reSampC]
    rw [reSampC_renameM_local f (liftRen ξ) body]
  | _, _, _, ξ, .findM _ _ p => by
    dsimp only [Comp.renameM, reSampC]
    rw [reSampC_renameM_local f (liftRen ξ) p]
  | _, _, _, ξ, .anyM _ _ p => by
    dsimp only [Comp.renameM, reSampC]
    rw [reSampC_renameM_local f (liftRen ξ) p]
  | _, _, _, ξ, .mapM _ _ g => by
    dsimp only [Comp.renameM, reSampC]
    rw [reSampC_renameM_local f (liftRen ξ) g]
  | _, _, _, ξ, .consumeFirstM _ _ p _ => by
    dsimp only [Comp.renameM, reSampC]
    rw [reSampC_renameM_local f (liftRen ξ) p]
  | _, _, _, ξ, .foldM _ _ _ g => by
    dsimp only [Comp.renameM, reSampC]
    rw [reSampC_renameM_local f (liftRen (liftRen ξ)) g]

/-- Renaming commutes with `reSampC ∘ dropSamplePtC`. -/
theorem liftRe_rename_aux {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hw0 : 0 < w)
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (withOpQ (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I))) Γ t)
    (h : noSamp isSamplePt c = true) (h' : noSamp isSamplePt (c.renameM ξ) = true) :
    reSampC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
        (dropSamplePtC (c.renameM ξ) h') =
      (reSampC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
        (dropSamplePtC c h)).renameM ξ := by
  rw [dropSamplePtC_renameM_local ξ c h h', reSampC_renameM_local]

/-- Weakening `SessOK` for a `liftReC` computation along an arbitrary renaming. -/
theorem SessOK.liftRe_renameM {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {P : Env Γ → Prop} {P' : Env Δ → Prop}
    {c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t}
    {Q : Env Γ → t.denote → Prop} {Q' : Env Δ → t.denote → Prop} {B : ℕ}
    (h : SessOK w enc A Wd P (liftReC C K Dh encPt encT decT lam I hw0 c) Q B)
    (hpull : ∀ ρ', P' ρ' → EnvFitsW w enc ρ' →
      ∃ ρ, P ρ ∧ EnvFitsW w enc ρ ∧
        (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) ∧ (∀ y, Q ρ y → Q' ρ' y)) :
    SessOK w enc A Wd P' (liftReC C K Dh encPt encT decT lam I hw0 (c.renameM ξ)) Q' B :=
  KitLiftRe.SessOK.kitLiftC_renameM ξ h hpull

/-- Every tabled `atomicFig8Ops` op in `sessTblL` has trivial identity post-expression:
`exprFitsW`, `exprWork = 0`, and `eval = envHd` (modulo raw-to-cod equality `rfl`). -/
theorem sessTblL_postE_props {ℓ w : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
    (wf : (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op) →
      ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom o).denote → ℕ)
    (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op)
    (h : (sessTblL ℓ Pt W C K Dh encPt encT decT lam (.inl (.inl o))).isSome = true)
    (Γ : List (Ty (atomicSig ℓ Pt)))
    (ρ : Env (((sessTblL ℓ Pt W C K Dh encPt encT decT lam (.inl (.inl o))).get h).raw ::
      (atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o :: Γ)) :
    let pe := ((sessTblL ℓ Pt W C K Dh encPt encT decT lam (.inl (.inl o))).get h).postE Γ
    exprFitsW w enc pe ρ ∧ exprWork wf pe ρ = 0 := by
  rcases o with ((_ | (pe | s)) | g)
  · simp [sessTblL, Computational.Proofs.ReductionDsl.OpQuerySess.sessTbl,
      Computational.Proofs.ReductionDsl.OpQuerySess.fig8Tbl,
      Computational.Proofs.ReductionDsl.OpQuerySess.fsTbl,
      Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum,
      Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.none'] at h
  · cases pe
    exact ⟨trivial, rfl⟩
  · exact ⟨trivial, rfl⟩
  · exact ⟨trivial, rfl⟩

end GenericSess

/-! ## 2. Full `atomicSamplers` `SessOK` rules (`bool`, `index`, `bv128`, `bv256`, `bv512`, `pt`) -/

section Samplers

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

theorem liftReC_sample_index_of_qFree (N : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .unit)
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam e) :
    liftReC C K Dh encPt encT decT lam I hw0
        (.sample (I := withAtomicSmp I) (UniformSamplerTag.index N) e) =
      .sample (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
          (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))
        (UniformSamplerTag.index N) (liftReX C K Dh encPt encT decT lam e) := by
  have hs : (ptStbl ℓ Pt W I (UniformSamplerTag.index N)).isSome = false := rfl
  simp only [liftReC, inlOpsC, liftC, hs, Bool.false_eq_true, ↓reduceDIte, hq, ↓reduceIte]
  rfl

theorem liftReC_sample_bv128_of_qFree {Γ : List (Ty (atomicSig ℓ Pt))}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .unit)
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam e) :
    liftReC C K Dh encPt encT decT lam I hw0
        (.sample (I := withAtomicSmp I) (UniformSamplerTag.base AtomicUnifBase.bv128) e) =
      .sample (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
          (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))
        (UniformSamplerTag.base AtomicBaseUnif.bv128) (liftReX C K Dh encPt encT decT lam e) := by
  have hs : (ptStbl ℓ Pt W I (.base .bv128)).isSome = false := rfl
  simp only [liftReC, inlOpsC, liftC, hs, Bool.false_eq_true, ↓reduceDIte, hq, ↓reduceIte]
  rfl

theorem liftReC_sample_bv256_of_qFree {Γ : List (Ty (atomicSig ℓ Pt))}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .unit)
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam e) :
    liftReC C K Dh encPt encT decT lam I hw0
        (.sample (I := withAtomicSmp I) (UniformSamplerTag.base AtomicUnifBase.bv256) e) =
      .sample (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
          (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))
        (UniformSamplerTag.base AtomicBaseUnif.bv256) (liftReX C K Dh encPt encT decT lam e) := by
  have hs : (ptStbl ℓ Pt W I (.base .bv256)).isSome = false := rfl
  simp only [liftReC, inlOpsC, liftC, hs, Bool.false_eq_true, ↓reduceDIte, hq, ↓reduceIte]
  rfl

theorem liftReC_sample_bv512_of_qFree {Γ : List (Ty (atomicSig ℓ Pt))}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .unit)
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam e) :
    liftReC C K Dh encPt encT decT lam I hw0
        (.sample (I := withAtomicSmp I) (UniformSamplerTag.base AtomicUnifBase.bv512) e) =
      .sample (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
          (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))
        (UniformSamplerTag.base AtomicBaseUnif.bv512) (liftReX C K Dh encPt encT decT lam e) := by
  have hs : (ptStbl ℓ Pt W I (.base .bv512)).isSome = false := rfl
  simp only [liftReC, inlOpsC, liftC, hs, Bool.false_eq_true, ↓reduceDIte, hq, ↓reduceIte]
  rfl

/-- `.sample (.base .pt) e` is lowered by `ptStbl` into the oracle query
`Sum.inr (Sum.inl ⟨.base .pt, rfl⟩)`. -/
theorem liftReC_sample_pt_of_qFree {Γ : List (Ty (atomicSig ℓ Pt))}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .unit)
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam e) :
    liftReC C K Dh encPt encT decT lam I hw0
        (.sample (I := withAtomicSmp I) (UniformSamplerTag.base AtomicUnifBase.pt) e) =
      .query (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
          (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))
        (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩))
        (liftReX C K Dh encPt encT decT lam e) := by
  have hs : (ptStbl ℓ Pt W I (.base .pt)).isSome = true := rfl
  simp only [liftReC, inlOpsC, liftC, hs, ↓reduceDIte, hq, ↓reduceIte]
  rfl

/-- `SessOK` for `.sample (.base .bv128) e` (`LiftQFree` head). -/
theorem SessOK.liftRe_sample_bv128 {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop} (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .unit)
    {Q : Env Γ → BitVec 128 → Prop} {Be Bs : ℕ}
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam e)
    (he : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc e ρ ∧
      exprWork (fun o x => Wd.f (.inl (.inl o)) x) e ρ ≤ Be ∧
      Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv128) (e.eval ρ) ≤ Bs)
    (hsmp : ∀ ρ, P ρ → EnvFitsW w enc ρ →
      ∀ y ∈ support ((reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
          (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)).smp.samp
          (UniformSamplerTag.base AtomicBaseUnif.bv128) (e.eval ρ)),
        ValFitsW w enc (.base .bv128) y ∧ Q ρ y) :
    SessOK w enc A Wd P
      (liftReC C K Dh encPt encT decT lam I hw0
        (.sample (I := withAtomicSmp I) (UniformSamplerTag.base AtomicUnifBase.bv128) e))
      Q (Be + Bs) := by
  rw [liftReC_sample_bv128_of_qFree e hq]
  refine SessOK.sample (A := A) (W := Wd) (Q := Q) (Be := Be) (Bs := Bs)
    (UniformSamplerTag.base AtomicBaseUnif.bv128)
    (liftReX C K Dh encPt encT decT lam e)
    (fun ρ hp hρ => ⟨(exprFitsW_liftReX C K Dh encPt encT decT lam enc e ρ).2 (he ρ hp hρ).1,
      (exprWork_liftReX C K Dh encPt encT decT lam _ e ρ).trans_le (he ρ hp hρ).2.1,
      by erw [liftReX_eval C K Dh encPt encT decT lam e ρ]; exact (he ρ hp hρ).2.2⟩)
    (fun ρ hp hρ y hy => hsmp ρ hp hρ y
      (by erw [liftReX_eval C K Dh encPt encT decT lam e ρ] at hy; exact hy))

/-- `SessOK` for `.sample (.base .bv256) e` (`LiftQFree` head). -/
theorem SessOK.liftRe_sample_bv256 {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop} (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .unit)
    {Q : Env Γ → BitVec 256 → Prop} {Be Bs : ℕ}
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam e)
    (he : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc e ρ ∧
      exprWork (fun o x => Wd.f (.inl (.inl o)) x) e ρ ≤ Be ∧
      Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) (e.eval ρ) ≤ Bs)
    (hsmp : ∀ ρ, P ρ → EnvFitsW w enc ρ →
      ∀ y ∈ support ((reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
          (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)).smp.samp
          (UniformSamplerTag.base AtomicBaseUnif.bv256) (e.eval ρ)),
        ValFitsW w enc (.base .bv256) y ∧ Q ρ y) :
    SessOK w enc A Wd P
      (liftReC C K Dh encPt encT decT lam I hw0
        (.sample (I := withAtomicSmp I) (UniformSamplerTag.base AtomicUnifBase.bv256) e))
      Q (Be + Bs) := by
  rw [liftReC_sample_bv256_of_qFree e hq]
  refine SessOK.sample (A := A) (W := Wd) (Q := Q) (Be := Be) (Bs := Bs)
    (UniformSamplerTag.base AtomicBaseUnif.bv256)
    (liftReX C K Dh encPt encT decT lam e)
    (fun ρ hp hρ => ⟨(exprFitsW_liftReX C K Dh encPt encT decT lam enc e ρ).2 (he ρ hp hρ).1,
      (exprWork_liftReX C K Dh encPt encT decT lam _ e ρ).trans_le (he ρ hp hρ).2.1,
      by erw [liftReX_eval C K Dh encPt encT decT lam e ρ]; exact (he ρ hp hρ).2.2⟩)
    (fun ρ hp hρ y hy => hsmp ρ hp hρ y
      (by erw [liftReX_eval C K Dh encPt encT decT lam e ρ] at hy; exact hy))

/-- `SessOK` for `.sample (.base .pt) e` (`LiftQFree` head; lowered to query `samplePt`). -/
theorem SessOK.liftRe_sample_pt {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop} (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .unit)
    {Q : Env Γ → Pt → Prop} {Be Bq : ℕ}
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam e)
    (he : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc e ρ ∧
      exprWork (fun o x => Wd.f (.inl (.inl o)) x) e ρ ≤ Be ∧
      Wd.q (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)) (e.eval ρ) ≤ Bq)
    (hans : ∀ ρ, P ρ → EnvFitsW w enc ρ →
      ∀ y, A (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)) (e.eval ρ) y →
        ValFitsW w enc (.base .pt) y ∧ Q ρ y) :
    SessOK w enc A Wd P
      (liftReC C K Dh encPt encT decT lam I hw0
        (.sample (I := withAtomicSmp I) (UniformSamplerTag.base AtomicUnifBase.pt) e))
      Q (Be + Bq) := by
  rw [liftReC_sample_pt_of_qFree e hq]
  refine SessOK.query (A := A) (W := Wd) (Q := Q) (Be := Be) (Bq := Bq)
    (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩))
    (liftReX C K Dh encPt encT decT lam e)
    (fun ρ hp hρ => ⟨(exprFitsW_liftReX C K Dh encPt encT decT lam enc e ρ).2 (he ρ hp hρ).1,
      (exprWork_liftReX C K Dh encPt encT decT lam _ e ρ).trans_le (he ρ hp hρ).2.1,
      by erw [liftReX_eval C K Dh encPt encT decT lam e ρ]; exact (he ρ hp hρ).2.2⟩)
    (fun ρ hp hρ y hy => hans ρ hp hρ y
      (by erw [liftReX_eval C K Dh encPt encT decT lam e ρ] at hy; exact hy))

/-- General non-`qFree` `.sample` for any `UniformSamplerTag AtomicUnifBase` (including `.pt`). -/
theorem SessOK.liftRe_sample_any {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop} (s : UniformSamplerTag AtomicUnifBase)
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .unit)
    {Qe : Env Γ → Unit → Prop}
    {Q : Env Γ → ((withAtomicSmp I).smp.sTy s).denote → Prop} {Be Bs : ℕ}
    (he : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 e) Qe Be)
    (hs : match s with
      | .bool =>
          (∀ ρ, P ρ → EnvFitsW w enc ρ → Wd.s UniformSamplerTag.bool () ≤ Bs) ∧
          (∀ ρ, P ρ → EnvFitsW w enc ρ → Qe ρ () →
            ∀ y ∈ support ((reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
              (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)).smp.samp
              UniformSamplerTag.bool ()),
              ValFitsW w enc .bool y ∧ Q ρ y)
      | .index N =>
          (∀ ρ, P ρ → EnvFitsW w enc ρ → Wd.s (UniformSamplerTag.index N) () ≤ Bs) ∧
          (∀ ρ, P ρ → EnvFitsW w enc ρ → Qe ρ () →
            ∀ y ∈ support ((reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
              (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)).smp.samp
              (UniformSamplerTag.index N) ()),
              ValFitsW w enc .nat y ∧ Q ρ y)
      | .base .bv128 =>
          (∀ ρ, P ρ → EnvFitsW w enc ρ →
            Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv128) () ≤ Bs) ∧
          (∀ ρ, P ρ → EnvFitsW w enc ρ → Qe ρ () →
            ∀ y ∈ support ((reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
              (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)).smp.samp
              (UniformSamplerTag.base AtomicBaseUnif.bv128) ()),
              ValFitsW w enc (.base .bv128) y ∧ Q ρ y)
      | .base .bv256 =>
          (∀ ρ, P ρ → EnvFitsW w enc ρ →
            Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ Bs) ∧
          (∀ ρ, P ρ → EnvFitsW w enc ρ → Qe ρ () →
            ∀ y ∈ support ((reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
              (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)).smp.samp
              (UniformSamplerTag.base AtomicBaseUnif.bv256) ()),
              ValFitsW w enc (.base .bv256) y ∧ Q ρ y)
      | .base .bv512 =>
          (∀ ρ, P ρ → EnvFitsW w enc ρ →
            Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv512) () ≤ Bs) ∧
          (∀ ρ, P ρ → EnvFitsW w enc ρ → Qe ρ () →
            ∀ y ∈ support ((reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
              (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)).smp.samp
              (UniformSamplerTag.base AtomicBaseUnif.bv512) ()),
              ValFitsW w enc (.base .bv512) y ∧ Q ρ y)
      | .base .pt =>
          (∀ ρ, P ρ → EnvFitsW w enc ρ →
            Wd.q (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)) () ≤ Bs) ∧
          (∀ ρ, P ρ → EnvFitsW w enc ρ → Qe ρ () →
            ∀ y, A (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)) () y →
              ValFitsW w enc (.base .pt) y ∧ Q ρ y)) :
    SessOK w enc A Wd P
      (liftReC C K Dh encPt encT decT lam I hw0 (.sample (I := withAtomicSmp I) s e)) Q (Be + Bs) := by
  let J := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
  cases hq : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (liftReX C K Dh encPt encT decT lam e) with
  | true =>
    have heRet := liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 e hq
    have he' : SessOK w enc A Wd P (.ret (liftReX C K Dh encPt encT decT lam e)) Qe Be := by
      simpa only [liftReE, heRet] using he
    rcases s with _ | N | (_ | _ | _ | _)
    · rw [liftReC_sample_bool_of_qFree C K Dh encPt encT decT lam I hw0 e hq]
      exact SessOK.sample (I := J) UniformSamplerTag.bool _
        (fun ρ hp hρ => let r := SessOK.ret_dest he' ρ hp hρ; ⟨r.1, r.2.1, hs.1 ρ hp hρ⟩)
        (fun ρ hp hρ y hy => hs.2 ρ hp hρ (SessOK.ret_dest he' ρ hp hρ).2.2 y hy)
    · rw [liftReC_sample_index_of_qFree N e hq]
      exact SessOK.sample (I := J) (UniformSamplerTag.index N) _
        (fun ρ hp hρ => let r := SessOK.ret_dest he' ρ hp hρ; ⟨r.1, r.2.1, hs.1 ρ hp hρ⟩)
        (fun ρ hp hρ y hy => hs.2 ρ hp hρ (SessOK.ret_dest he' ρ hp hρ).2.2 y hy)
    · rw [liftReC_sample_bv128_of_qFree e hq]
      exact SessOK.sample (I := J) (UniformSamplerTag.base AtomicBaseUnif.bv128) _
        (fun ρ hp hρ => let r := SessOK.ret_dest he' ρ hp hρ; ⟨r.1, r.2.1, hs.1 ρ hp hρ⟩)
        (fun ρ hp hρ y hy => hs.2 ρ hp hρ (SessOK.ret_dest he' ρ hp hρ).2.2 y hy)
    · rw [liftReC_sample_bv256_of_qFree e hq]
      exact SessOK.sample (I := J) (UniformSamplerTag.base AtomicBaseUnif.bv256) _
        (fun ρ hp hρ => let r := SessOK.ret_dest he' ρ hp hρ; ⟨r.1, r.2.1, hs.1 ρ hp hρ⟩)
        (fun ρ hp hρ y hy => hs.2 ρ hp hρ (SessOK.ret_dest he' ρ hp hρ).2.2 y hy)
    · rw [liftReC_sample_bv512_of_qFree e hq]
      exact SessOK.sample (I := J) (UniformSamplerTag.base AtomicBaseUnif.bv512) _
        (fun ρ hp hρ => let r := SessOK.ret_dest he' ρ hp hρ; ⟨r.1, r.2.1, hs.1 ρ hp hρ⟩)
        (fun ρ hp hρ y hy => hs.2 ρ hp hρ (SessOK.ret_dest he' ρ hp hρ).2.2 y hy)
    · rw [liftReC_sample_pt_of_qFree e hq]
      exact SessOK.query (I := J)
        (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)) _
        (fun ρ hp hρ => let r := SessOK.ret_dest he' ρ hp hρ; ⟨r.1, r.2.1, hs.1 ρ hp hρ⟩)
        (fun ρ hp hρ y hy => hs.2 ρ hp hρ (SessOK.ret_dest he' ρ hp hρ).2.2 y hy)
  | false =>
    rcases s with _ | N | (_ | _ | _ | _)
    · have hsf : (ptStbl ℓ Pt W I .bool).isSome = false := rfl
      have hEq : liftReC C K Dh encPt encT decT lam I hw0 (.sample (I := withAtomicSmp I) .bool e) =
          .bind (liftReE C K Dh encPt encT decT lam I hw0 e)
            (.sample (I := J) UniformSamplerTag.bool (.var .zero)) := by
        simp only [liftReC, liftReE, inlOpsC, liftC, hsf, Bool.false_eq_true, ↓reduceDIte,
          hq, ↓reduceIte]; rfl
      rw [hEq]
      exact SessOK.bind he ((SessOK.sample (I := J) (Be := 0) (Bs := Bs) UniformSamplerTag.bool
        (.var .zero)
        (fun ρ ⟨hp, _⟩ hρ => ⟨trivial, Nat.zero_le _, by cases ρ; exact hs.1 _ hp hρ.2⟩)
        (fun ρ ⟨hp, hqe⟩ hρ y hy => by cases ρ; exact hs.2 _ hp hρ.2 hqe y hy)).conseq
          (fun _ h => h) (fun _ _ _ h => h) (by omega))
    · have hsf : (ptStbl ℓ Pt W I (.index N)).isSome = false := rfl
      have hEq : liftReC C K Dh encPt encT decT lam I hw0
            (.sample (I := withAtomicSmp I) (.index N) e) =
          .bind (liftReE C K Dh encPt encT decT lam I hw0 e)
            (.sample (I := J) (UniformSamplerTag.index N) (.var .zero)) := by
        simp only [liftReC, liftReE, inlOpsC, liftC, hsf, Bool.false_eq_true, ↓reduceDIte,
          hq, ↓reduceIte]; rfl
      rw [hEq]
      exact SessOK.bind he ((SessOK.sample (I := J) (Be := 0) (Bs := Bs)
        (UniformSamplerTag.index N) (.var .zero)
        (fun ρ ⟨hp, _⟩ hρ => ⟨trivial, Nat.zero_le _, by cases ρ; exact hs.1 _ hp hρ.2⟩)
        (fun ρ ⟨hp, hqe⟩ hρ y hy => by cases ρ; exact hs.2 _ hp hρ.2 hqe y hy)).conseq
          (fun _ h => h) (fun _ _ _ h => h) (by omega))
    · have hsf : (ptStbl ℓ Pt W I (.base .bv128)).isSome = false := rfl
      have hEq : liftReC C K Dh encPt encT decT lam I hw0
            (.sample (I := withAtomicSmp I) (.base .bv128) e) =
          .bind (liftReE C K Dh encPt encT decT lam I hw0 e)
            (.sample (I := J) (UniformSamplerTag.base AtomicBaseUnif.bv128) (.var .zero)) := by
        simp only [liftReC, liftReE, inlOpsC, liftC, hsf, Bool.false_eq_true, ↓reduceDIte,
          hq, ↓reduceIte]; rfl
      rw [hEq]
      exact SessOK.bind he ((SessOK.sample (I := J) (Be := 0) (Bs := Bs)
        (UniformSamplerTag.base AtomicBaseUnif.bv128) (.var .zero)
        (fun ρ ⟨hp, _⟩ hρ => ⟨trivial, Nat.zero_le _, by cases ρ; exact hs.1 _ hp hρ.2⟩)
        (fun ρ ⟨hp, hqe⟩ hρ y hy => by cases ρ; exact hs.2 _ hp hρ.2 hqe y hy)).conseq
          (fun _ h => h) (fun _ _ _ h => h) (by omega))
    · have hsf : (ptStbl ℓ Pt W I (.base .bv256)).isSome = false := rfl
      have hEq : liftReC C K Dh encPt encT decT lam I hw0
            (.sample (I := withAtomicSmp I) (.base .bv256) e) =
          .bind (liftReE C K Dh encPt encT decT lam I hw0 e)
            (.sample (I := J) (UniformSamplerTag.base AtomicBaseUnif.bv256) (.var .zero)) := by
        simp only [liftReC, liftReE, inlOpsC, liftC, hsf, Bool.false_eq_true, ↓reduceDIte,
          hq, ↓reduceIte]; rfl
      rw [hEq]
      exact SessOK.bind he ((SessOK.sample (I := J) (Be := 0) (Bs := Bs)
        (UniformSamplerTag.base AtomicBaseUnif.bv256) (.var .zero)
        (fun ρ ⟨hp, _⟩ hρ => ⟨trivial, Nat.zero_le _, by cases ρ; exact hs.1 _ hp hρ.2⟩)
        (fun ρ ⟨hp, hqe⟩ hρ y hy => by cases ρ; exact hs.2 _ hp hρ.2 hqe y hy)).conseq
          (fun _ h => h) (fun _ _ _ h => h) (by omega))
    · have hsf : (ptStbl ℓ Pt W I (.base .bv512)).isSome = false := rfl
      have hEq : liftReC C K Dh encPt encT decT lam I hw0
            (.sample (I := withAtomicSmp I) (.base .bv512) e) =
          .bind (liftReE C K Dh encPt encT decT lam I hw0 e)
            (.sample (I := J) (UniformSamplerTag.base AtomicBaseUnif.bv512) (.var .zero)) := by
        simp only [liftReC, liftReE, inlOpsC, liftC, hsf, Bool.false_eq_true, ↓reduceDIte,
          hq, ↓reduceIte]; rfl
      rw [hEq]
      exact SessOK.bind he ((SessOK.sample (I := J) (Be := 0) (Bs := Bs)
        (UniformSamplerTag.base AtomicBaseUnif.bv512) (.var .zero)
        (fun ρ ⟨hp, _⟩ hρ => ⟨trivial, Nat.zero_le _, by cases ρ; exact hs.1 _ hp hρ.2⟩)
        (fun ρ ⟨hp, hqe⟩ hρ y hy => by cases ρ; exact hs.2 _ hp hρ.2 hqe y hy)).conseq
          (fun _ h => h) (fun _ _ _ h => h) (by omega))
    · have hst : (ptStbl ℓ Pt W I (.base .pt)).isSome = true := rfl
      have hEq : liftReC C K Dh encPt encT decT lam I hw0
            (.sample (I := withAtomicSmp I) (.base .pt) e) =
          .bind (liftReE C K Dh encPt encT decT lam I hw0 e)
            (.query (I := J)
              (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩))
              (.var .zero)) := by
        simp only [liftReC, liftReE, inlOpsC, liftC, hst, ↓reduceDIte, hq]; rfl
      rw [hEq]
      exact SessOK.bind he ((SessOK.query (I := J) (Be := 0) (Bq := Bs)
        (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)) (.var .zero)
        (fun ρ ⟨hp, _⟩ hρ => ⟨trivial, Nat.zero_le _, by cases ρ; exact hs.1 _ hp hρ.2⟩)
        (fun ρ ⟨hp, hqe⟩ hρ y hy => by cases ρ; exact hs.2 _ hp hρ.2 hqe y hy)).conseq
          (fun _ h => h) (fun _ _ _ h => h) (by omega))

end Samplers

/-! ## 3. Non-`qFree` (`liftReE` head) `SessOK` combinators through `liftReC` -/

section AnyHead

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

private theorem liftReC_ite_eq_nonQFree {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (b : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .bool)
    (c d : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t)
    (hnq : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (liftReX C K Dh encPt encT decT lam b) = false) :
    liftReC C K Dh encPt encT decT lam I hw0 (.ite b c d) =
      .bind (liftReE C K Dh encPt encT decT lam I hw0 b)
        (.ite (.var .zero)
          (liftReC C K Dh encPt encT decT lam I hw0 c).wk1
          (liftReC C K Dh encPt encT decT lam I hw0 d).wk1) := by
  simp only [liftReC, liftReE, inlOpsC, liftC, hnq, Bool.false_eq_true, ↓reduceIte,
    dropSamplePtC, reSampC]
  congr 1
  simp only [Comp.wk1]
  congr 1
  · exact liftRe_rename_aux hw0 (fun _ v => .succ v) _ _ _
  · exact liftRe_rename_aux hw0 (fun _ v => .succ v) _ _ _

/-- `ite` with an arbitrary (`qFree` or tabled-op) condition `b`. -/
theorem SessOK.liftRe_ite_any {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qb : Env Γ → Bool → Prop} {Q : Env Γ → t.denote → Prop} {Bb Bc Bd : ℕ}
    (b : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .bool)
    {c d : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t}
    (hb : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 b) Qb Bb)
    (hc : SessOK w enc A Wd (fun ρ => P ρ ∧ Qb ρ true)
      (liftReC C K Dh encPt encT decT lam I hw0 c) Q Bc)
    (hd : SessOK w enc A Wd (fun ρ => P ρ ∧ Qb ρ false)
      (liftReC C K Dh encPt encT decT lam I hw0 d) Q Bd) :
    SessOK w enc A Wd P (liftReC C K Dh encPt encT decT lam I hw0 (.ite b c d)) Q
      (Bb + max Bc Bd) := by
  cases hq : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (liftReX C K Dh encPt encT decT lam b) with
  | true =>
    have hbRet := liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 b hq
    have hb' : SessOK w enc A Wd P (.ret (liftReX C K Dh encPt encT decT lam b)) Qb Bb := by
      simpa only [liftReE, hbRet] using hb
    rw [liftReC_ite_of_qFree C K Dh encPt encT decT lam I hw0 b c d hq]
    refine SessOK.ite (Bb := Bb) (Bbody := max Bc Bd)
      (fun ρ hp hρ => let r := SessOK.ret_dest hb' ρ hp hρ; ⟨r.1, r.2.1⟩)
      (SessOK.conseqF hc (fun ρ ⟨hp, ht⟩ hρ => ⟨hp, by
          have := (SessOK.ret_dest hb' ρ hp hρ).2.2; rwa [ht] at this⟩)
        (fun _ _ _ _ h => h) (le_max_left _ _))
      (SessOK.conseqF hd (fun ρ ⟨hp, hf⟩ hρ => ⟨hp, by
          have := (SessOK.ret_dest hb' ρ hp hρ).2.2; rwa [hf] at this⟩)
        (fun _ _ _ _ h => h) (le_max_right _ _))
  | false =>
    rw [liftReC_ite_eq_nonQFree b c d hq]
    refine SessOK.bind (Qb := Q) hb ?_
    refine (SessOK.ite (Bb := 0) (Bbody := max Bc Bd)
      (fun _ _ _ => ⟨by simp [exprFitsW], by simp [exprWork]⟩)
      ((SessOK.wk1 hc).conseq
        (fun ρ h => by
          rcases ρ with _ | ⟨bv, ρ⟩
          simp only [envHd_cons, envTl_cons, Expr.eval, Env.get] at h ⊢
          rcases h with ⟨⟨hp, hqb⟩, rfl⟩; exact ⟨hp, hqb⟩)
        (fun _ _ _ h => h) (le_max_left _ _))
      ((SessOK.wk1 hd).conseq
        (fun ρ h => by
          rcases ρ with _ | ⟨bv, ρ⟩
          simp only [envHd_cons, envTl_cons, Expr.eval, Env.get] at h ⊢
          rcases h with ⟨⟨hp, hqb⟩, rfl⟩; exact ⟨hp, hqb⟩)
        (fun _ _ _ h => h) (le_max_right _ _))).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)

private theorem liftReC_caseOpt_eq_nonQFree {Γ : List (Ty (atomicSig ℓ Pt))}
    {a t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.opt a))
    (n : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t)
    (s : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: Γ) t)
    (hnq : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (liftReX C K Dh encPt encT decT lam e) = false) :
    liftReC C K Dh encPt encT decT lam I hw0 (.caseOpt e n s) =
      .bind (liftReE C K Dh encPt encT decT lam I hw0 e)
        (.caseOpt (.var .zero)
          (liftReC C K Dh encPt encT decT lam I hw0 n).wk1
          ((liftReC C K Dh encPt encT decT lam I hw0 s).renameM
            (liftRen (fun ⦃_⦄ v => .succ v)))) := by
  simp only [liftReC, liftReE, inlOpsC, liftC, hnq, Bool.false_eq_true, ↓reduceIte,
    dropSamplePtC, reSampC]
  congr 1
  simp only [Comp.wk1]
  congr 1
  · exact liftRe_rename_aux hw0 (fun _ v => .succ v) _ _ _
  · exact liftRe_rename_aux hw0 (liftRen (fun _ v => .succ v)) _ _ _

/-- `caseOpt` with an arbitrary (`qFree` or tabled-op) scrutinee `e`. -/
theorem SessOK.liftRe_caseOpt_any {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qe : Env Γ → Option a.denote → Prop} {Q : Env Γ → t.denote → Prop}
    {Be Bn Bs : ℕ}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.opt a))
    {n : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t}
    {s : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: Γ) t}
    (he : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 e) Qe Be)
    (hn : SessOK w enc A Wd (fun ρ => P ρ ∧ Qe ρ none)
      (liftReC C K Dh encPt encT decT lam I hw0 n) Q Bn)
    (hs : SessOK w enc A Wd
      (fun ρ' : Env (a :: Γ) => P (envTl ρ') ∧ Qe (envTl ρ') (some (envHd ρ')))
      (liftReC C K Dh encPt encT decT lam I hw0 s) (fun ρ' y => Q (envTl ρ') y) Bs) :
    SessOK w enc A Wd P (liftReC C K Dh encPt encT decT lam I hw0 (.caseOpt e n s)) Q
      (Be + max Bn Bs) := by
  cases hq : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (liftReX C K Dh encPt encT decT lam e) with
  | true =>
    have heRet := liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 e hq
    have he' : SessOK w enc A Wd P (.ret (liftReX C K Dh encPt encT decT lam e)) Qe Be := by
      simpa only [liftReE, heRet] using he
    rw [liftReC_caseOpt_of_qFree C K Dh encPt encT decT lam I hw0 e n s hq]
    refine SessOK.caseOpt (Be := Be) (Bbody := max Bn Bs) (Qa := fun ρ x => Qe ρ (some x))
      (fun ρ hp hρ =>
        let r := SessOK.ret_dest he' ρ hp hρ
        ⟨r.1, r.2.1, fun x hx => by rw [← hx]; exact r.2.2⟩)
      (SessOK.conseqF hn (fun ρ ⟨hp, hnone⟩ hρ => ⟨hp, by
          have := (SessOK.ret_dest he' ρ hp hρ).2.2; rwa [hnone] at this⟩)
        (fun _ _ _ _ h => h) (le_max_left _ _))
      (hs.conseq (fun _ h => h) (fun _ _ _ h => h) (le_max_right _ _))
  | false =>
    rw [liftReC_caseOpt_eq_nonQFree e n s hq]
    refine SessOK.bind (Qb := Q) he ?_
    refine (SessOK.caseOpt (Be := 0) (Bbody := max Bn Bs)
      (Qa := fun ρ x => Qe (envTl ρ) (some x))
      (fun ρ ⟨_, hqe⟩ _ => ⟨by simp [exprFitsW], by simp [exprWork], fun x hx => by
        rcases ρ with _ | ⟨ov, ρ⟩
        simp only [Expr.eval, Env.get, envHd_cons, envTl_cons] at hqe hx ⊢
        rw [← hx]; exact hqe⟩)
      ((SessOK.wk1 hn).conseq
        (fun ρ h => by
          rcases ρ with _ | ⟨ov, ρ⟩
          rcases h with ⟨⟨hp, hqe⟩, hnone⟩
          simp only [envHd_cons, envTl_cons, Expr.eval, Env.get] at hqe hnone ⊢
          rw [hnone] at hqe; exact ⟨hp, hqe⟩)
        (fun _ _ _ h => h) (le_max_left _ _))
      ((SessOK.liftWk1 hs).conseq
        (fun ρ h => by
          rcases ρ with _ | ⟨x, _ | ⟨ov, ρ⟩⟩
          exact ⟨h.1.1, h.2⟩)
        (fun _ _ _ h => by simpa only [envTl_cons] using h) (le_max_right _ _))).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)

private theorem liftReC_caseSum_eq_nonQFree {Γ : List (Ty (atomicSig ℓ Pt))}
    {a b t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.sum a b))
    (l : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: Γ) t)
    (r : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (b :: Γ) t)
    (hnq : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (liftReX C K Dh encPt encT decT lam e) = false) :
    liftReC C K Dh encPt encT decT lam I hw0 (.caseSum e l r) =
      .bind (liftReE C K Dh encPt encT decT lam I hw0 e)
        (.caseSum (.var .zero)
          ((liftReC C K Dh encPt encT decT lam I hw0 l).renameM
            (liftRen (fun ⦃_⦄ v => .succ v)))
          ((liftReC C K Dh encPt encT decT lam I hw0 r).renameM
            (liftRen (fun ⦃_⦄ v => .succ v)))) := by
  simp only [liftReC, liftReE, inlOpsC, liftC, hnq, Bool.false_eq_true, ↓reduceIte,
    dropSamplePtC, reSampC]
  congr 1; congr 1
  · exact liftRe_rename_aux hw0 (liftRen (fun _ v => .succ v)) _ _ _
  · exact liftRe_rename_aux hw0 (liftRen (fun _ v => .succ v)) _ _ _

/-- `caseSum` with an arbitrary (`qFree` or tabled-op) scrutinee `e`. -/
theorem SessOK.liftRe_caseSum_any {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qe : Env Γ → (a.denote ⊕ b.denote) → Prop} {Q : Env Γ → t.denote → Prop}
    {Be Bl Br : ℕ}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.sum a b))
    {l : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: Γ) t}
    {r : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (b :: Γ) t}
    (he : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 e) Qe Be)
    (hl : SessOK w enc A Wd
      (fun ρ' : Env (a :: Γ) => P (envTl ρ') ∧ Qe (envTl ρ') (.inl (envHd ρ')))
      (liftReC C K Dh encPt encT decT lam I hw0 l) (fun ρ' y => Q (envTl ρ') y) Bl)
    (hr : SessOK w enc A Wd
      (fun ρ' : Env (b :: Γ) => P (envTl ρ') ∧ Qe (envTl ρ') (.inr (envHd ρ')))
      (liftReC C K Dh encPt encT decT lam I hw0 r) (fun ρ' y => Q (envTl ρ') y) Br) :
    SessOK w enc A Wd P (liftReC C K Dh encPt encT decT lam I hw0 (.caseSum e l r)) Q
      (Be + max Bl Br) := by
  cases hq : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (liftReX C K Dh encPt encT decT lam e) with
  | true =>
    have heRet := liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 e hq
    have he' : SessOK w enc A Wd P (.ret (liftReX C K Dh encPt encT decT lam e)) Qe Be := by
      simpa only [liftReE, heRet] using he
    rw [liftReC_caseSum_of_qFree C K Dh encPt encT decT lam I hw0 e l r hq]
    refine SessOK.caseSum (Be := Be) (Bbody := max Bl Br)
      (Qa := fun ρ x => Qe ρ (.inl x)) (Qb := fun ρ y => Qe ρ (.inr y))
      (fun ρ hp hρ =>
        let r := SessOK.ret_dest he' ρ hp hρ
        ⟨r.1, r.2.1, fun x hx => by rw [← hx]; exact r.2.2,
          fun y hy => by rw [← hy]; exact r.2.2⟩)
      (hl.conseq (fun _ h => h) (fun _ _ _ h => h) (le_max_left _ _))
      (hr.conseq (fun _ h => h) (fun _ _ _ h => h) (le_max_right _ _))
  | false =>
    rw [liftReC_caseSum_eq_nonQFree e l r hq]
    refine SessOK.bind (Qb := Q) he ?_
    refine (SessOK.caseSum (Be := 0) (Bbody := max Bl Br)
      (Qa := fun ρ x => Qe (envTl ρ) (.inl x)) (Qb := fun ρ y => Qe (envTl ρ) (.inr y))
      (fun ρ ⟨_, hqe⟩ _ => ⟨by simp [exprFitsW], by simp [exprWork],
        fun x hx => by
          rcases ρ with _ | ⟨sv, ρ⟩
          simp only [Expr.eval, Env.get, envHd_cons, envTl_cons] at hqe hx ⊢
          rw [← hx]; exact hqe,
        fun y hy => by
          rcases ρ with _ | ⟨sv, ρ⟩
          simp only [Expr.eval, Env.get, envHd_cons, envTl_cons] at hqe hy ⊢
          rw [← hy]; exact hqe⟩)
      ((SessOK.liftWk1 hl).conseq
        (fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨h.1.1, h.2⟩)
        (fun _ _ _ h => by simpa only [envTl_cons] using h) (le_max_left _ _))
      ((SessOK.liftWk1 hr).conseq
        (fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨h.1.1, h.2⟩)
        (fun _ _ _ h => by simpa only [envTl_cons] using h) (le_max_right _ _))).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- `iter` with an arbitrary (`qFree` or tabled-op) initial expression `e`. -/
theorem SessOK.liftRe_iter_any {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (n : ℕ)
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t)
    {body : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (t :: Γ) t}
    (Inv : Env Γ → ℕ → t.denote → Prop) {Be Bb : ℕ} (hn : Fits w n)
    (he : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 e)
      (fun ρ v => Inv ρ 0 v) Be)
    (hb : ∀ j < n, SessOK w enc A Wd
      (fun ρ' => P (envTl ρ') ∧ Inv (envTl ρ') j (envHd ρ'))
      (liftReC C K Dh encPt encT decT lam I hw0 body)
      (fun ρ' y => Inv (envTl ρ') (j + 1) y) Bb) :
    SessOK w enc A Wd P (liftReC C K Dh encPt encT decT lam I hw0 (.iter n e body))
      (fun ρ y => Inv ρ n y) (Be + n * Bb) := by
  cases hq : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (liftReX C K Dh encPt encT decT lam e) with
  | true =>
    have heRet := liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 e hq
    have he' : SessOK w enc A Wd P (.ret (liftReX C K Dh encPt encT decT lam e))
        (fun ρ v => Inv ρ 0 v) Be := by simpa only [liftReE, heRet] using he
    rw [liftReC_iter_of_qFree C K Dh encPt encT decT lam I hw0 n e body hq]
    exact SessOK.iter n _ _ Inv hn (fun ρ hp hρ => SessOK.ret_dest he' ρ hp hρ) hb
  | false =>
    have hEq : liftReC C K Dh encPt encT decT lam I hw0 (.iter n e body) =
        .bind (liftReE C K Dh encPt encT decT lam I hw0 e)
          (.iter n (.var .zero) ((liftReC C K Dh encPt encT decT lam I hw0 body).renameM
            (liftRen (fun ⦃_⦄ v => .succ v)))) := by
      simp only [liftReC, liftReE, inlOpsC, liftC, hq, Bool.false_eq_true, ↓reduceIte,
        dropSamplePtC, reSampC]
      congr 1; congr 1
      exact liftRe_rename_aux hw0 (liftRen (fun _ v => .succ v)) _ _ _
    rw [hEq]
    exact SessOK.bind he ((SessOK.iter (Be := 0) (Bb := Bb) n (.var .zero) _
      (fun ρ' j v => Inv (envTl ρ') j v) hn
      (fun ρ' h _ => ⟨by simp [exprFitsW], by simp [exprWork], by cases ρ'; exact h.2⟩)
      (fun j hj => (SessOK.liftWk1 (hb j hj)).conseq
        (fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨h.1.1, h.2⟩)
        (fun _ _ _ h => h) le_rfl)).conseq
        (fun _ h => h) (fun _ _ _ h => h) (by omega))

/-- `findM` with an arbitrary (`qFree` or tabled-op) list expression `l`. -/
theorem SessOK.liftRe_findM_any {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (Kc Mc : ℕ)
    (l : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.list a))
    {p : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: Γ) .bool}
    {ElemOK : Env Γ → a.denote → Prop} {Bl Bp : ℕ} (hK : Fits w Kc)
    (hl : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 l)
      (fun ρ lv => (lv.take Kc).length ≤ Mc ∧ ∀ x ∈ lv.take Kc, ElemOK ρ x) Bl)
    (hp : SessOK w enc A Wd (fun ρ' => P (envTl ρ') ∧ ElemOK (envTl ρ') (envHd ρ'))
      (liftReC C K Dh encPt encT decT lam I hw0 p) (fun _ _ => True) Bp) :
    SessOK w enc A Wd P (liftReC C K Dh encPt encT decT lam I hw0 (.findM Kc l p))
      (fun ρ y => ∀ x, y = some x → ElemOK ρ x) (Bl + Mc * Bp) := by
  cases hq : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (liftReX C K Dh encPt encT decT lam l) with
  | true =>
    have hlRet := liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 l hq
    have hl' : SessOK w enc A Wd P (.ret (liftReX C K Dh encPt encT decT lam l))
        (fun ρ lv => (lv.take Kc).length ≤ Mc ∧ ∀ x ∈ lv.take Kc, ElemOK ρ x) Bl := by
      simpa only [liftReE, hlRet] using hl
    rw [liftReC_findM_of_qFree C K Dh encPt encT decT lam I hw0 Kc l p hq]
    exact SessOK.findM Kc Mc _ _ hK (fun ρ hP hρ => SessOK.ret_dest hl' ρ hP hρ) hp
  | false =>
    have hEq : liftReC C K Dh encPt encT decT lam I hw0 (.findM Kc l p) =
        .bind (liftReE C K Dh encPt encT decT lam I hw0 l)
          (.findM Kc (.var .zero) ((liftReC C K Dh encPt encT decT lam I hw0 p).renameM
            (liftRen (fun ⦃_⦄ v => .succ v)))) := by
      simp only [liftReC, liftReE, inlOpsC, liftC, hq, Bool.false_eq_true, ↓reduceIte,
        dropSamplePtC, reSampC]
      congr 1; congr 1
      exact liftRe_rename_aux hw0 (liftRen (fun _ v => .succ v)) _ _ _
    rw [hEq]
    exact SessOK.bind hl ((SessOK.findM (Bl := 0) (Bp := Bp)
      (ElemOK := fun ρ' x => ElemOK (envTl ρ') x) Kc Mc (.var .zero) _ hK
      (fun ρ' h _ => ⟨by simp [exprFitsW], by simp [exprWork], by
        rcases ρ' with _ | ⟨_, _⟩; exact h.2⟩)
      ((SessOK.liftWk1 hp).conseq
        (fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨h.1.1, h.2⟩)
        (fun _ _ _ h => h) le_rfl)).conseq
        (fun _ h => h) (fun _ _ _ h => h) (by omega))

/-- `anyM` with an arbitrary (`qFree` or tabled-op) list expression `l`. -/
theorem SessOK.liftRe_anyM_any {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (Kc Mc : ℕ)
    (l : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.list a))
    {p : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: Γ) .bool}
    {ElemOK : Env Γ → a.denote → Prop} {Bl Bp : ℕ} (hK : Fits w Kc)
    (hl : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 l)
      (fun ρ lv => (lv.take Kc).length ≤ Mc ∧ ∀ x ∈ lv.take Kc, ElemOK ρ x) Bl)
    (hp : SessOK w enc A Wd (fun ρ' => P (envTl ρ') ∧ ElemOK (envTl ρ') (envHd ρ'))
      (liftReC C K Dh encPt encT decT lam I hw0 p) (fun _ _ => True) Bp) :
    SessOK w enc A Wd P (liftReC C K Dh encPt encT decT lam I hw0 (.anyM Kc l p))
      (fun _ _ => True) (Bl + Mc * Bp) := by
  cases hq : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (liftReX C K Dh encPt encT decT lam l) with
  | true =>
    have hlRet := liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 l hq
    have hl' : SessOK w enc A Wd P (.ret (liftReX C K Dh encPt encT decT lam l))
        (fun ρ lv => (lv.take Kc).length ≤ Mc ∧ ∀ x ∈ lv.take Kc, ElemOK ρ x) Bl := by
      simpa only [liftReE, hlRet] using hl
    rw [liftReC_anyM_of_qFree C K Dh encPt encT decT lam I hw0 Kc l p hq]
    exact SessOK.anyM Kc Mc _ _ hK (fun ρ hP hρ => SessOK.ret_dest hl' ρ hP hρ) hp
  | false =>
    have hEq : liftReC C K Dh encPt encT decT lam I hw0 (.anyM Kc l p) =
        .bind (liftReE C K Dh encPt encT decT lam I hw0 l)
          (.anyM Kc (.var .zero) ((liftReC C K Dh encPt encT decT lam I hw0 p).renameM
            (liftRen (fun ⦃_⦄ v => .succ v)))) := by
      simp only [liftReC, liftReE, inlOpsC, liftC, hq, Bool.false_eq_true, ↓reduceIte,
        dropSamplePtC, reSampC]
      congr 1; congr 1
      exact liftRe_rename_aux hw0 (liftRen (fun _ v => .succ v)) _ _ _
    rw [hEq]
    exact SessOK.bind hl ((SessOK.anyM (Bl := 0) (Bp := Bp)
      (ElemOK := fun ρ' x => ElemOK (envTl ρ') x) Kc Mc (.var .zero) _ hK
      (fun ρ' h _ => ⟨by simp [exprFitsW], by simp [exprWork], by
        rcases ρ' with _ | ⟨_, _⟩; exact h.2⟩)
      ((SessOK.liftWk1 hp).conseq
        (fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨h.1.1, h.2⟩)
        (fun _ _ _ h => h) le_rfl)).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) (by omega))

/-- `mapM` with an arbitrary (`qFree` or tabled-op) list expression `l`. -/
theorem SessOK.liftRe_mapM_any {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (Kc Mc : ℕ)
    (l : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.list a))
    {f : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: Γ) b}
    {ElemOK : Env Γ → a.denote → Prop} {R : Env Γ → b.denote → Prop} {Bl Bf : ℕ}
    (hK : Fits w Kc)
    (hl : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 l)
      (fun ρ lv => (lv.take Kc).length ≤ Mc ∧ ∀ x ∈ lv.take Kc, ElemOK ρ x) Bl)
    (hf : SessOK w enc A Wd (fun ρ' => P (envTl ρ') ∧ ElemOK (envTl ρ') (envHd ρ'))
      (liftReC C K Dh encPt encT decT lam I hw0 f) (fun ρ' y => R (envTl ρ') y) Bf) :
    SessOK w enc A Wd P (liftReC C K Dh encPt encT decT lam I hw0 (.mapM Kc l f))
      (fun ρ ys => ys.length ≤ Mc ∧ ∀ y ∈ ys, R ρ y) (Bl + Mc * Bf) := by
  cases hq : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (liftReX C K Dh encPt encT decT lam l) with
  | true =>
    have hlRet := liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 l hq
    have hl' : SessOK w enc A Wd P (.ret (liftReX C K Dh encPt encT decT lam l))
        (fun ρ lv => (lv.take Kc).length ≤ Mc ∧ ∀ x ∈ lv.take Kc, ElemOK ρ x) Bl := by
      simpa only [liftReE, hlRet] using hl
    rw [liftReC_mapM_of_qFree C K Dh encPt encT decT lam I hw0 Kc l f hq]
    exact SessOK.conseqF (SessOK.mapM Kc Mc _ _ hK (fun ρ hP hρ => SessOK.ret_dest hl' ρ hP hρ) hf)
      (fun _ h _ => h)
      (fun ρ ys hP hρ ⟨hlen, hmem⟩ =>
        ⟨hlen ▸ (SessOK.ret_dest hl' ρ hP hρ).2.2.1, hmem⟩) le_rfl
  | false =>
    have hEq : liftReC C K Dh encPt encT decT lam I hw0 (.mapM Kc l f) =
        .bind (liftReE C K Dh encPt encT decT lam I hw0 l)
          (.mapM Kc (.var .zero) ((liftReC C K Dh encPt encT decT lam I hw0 f).renameM
            (liftRen (fun ⦃_⦄ v => .succ v)))) := by
      simp only [liftReC, liftReE, inlOpsC, liftC, hq, Bool.false_eq_true, ↓reduceIte,
        dropSamplePtC, reSampC]
      congr 1; congr 1
      exact liftRe_rename_aux hw0 (liftRen (fun _ v => .succ v)) _ _ _
    rw [hEq]
    refine SessOK.bind hl ?_
    exact (SessOK.mapM (Bl := 0) (Bf := Bf) (ElemOK := fun ρ' x => ElemOK (envTl ρ') x)
      (R := fun ρ' y => R (envTl ρ') y) Kc Mc (.var .zero) _ hK
      (fun ρ' h _ => ⟨by simp [exprFitsW], by simp [exprWork], by
        rcases ρ' with _ | ⟨_, _⟩; exact h.2⟩)
      ((SessOK.liftWk1 hf).conseq
        (fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨h.1.1, h.2⟩)
        (fun _ _ _ h => h) le_rfl)).conseq
      (fun _ h => h) (fun ρ' ys h ⟨heq, hmem⟩ => by
        rcases ρ' with _ | ⟨lv, _⟩; exact ⟨heq ▸ h.2.1, hmem⟩) (by omega)

/-- `foldM` with arbitrary (`qFree` or tabled-op) `l` and `z` expressions. -/
theorem SessOK.liftRe_foldM_any {Γ : List (Ty (atomicSig ℓ Pt))} {a u : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (Kc : ℕ)
    (l : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.list a))
    (z : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ u)
    {f : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: u :: Γ) u}
    (ElemOK : Env Γ → a.denote → Prop) (Inv : Env Γ → ℕ → u.denote → Prop)
    {Bl Bz Bf : ℕ} (hK : Fits w Kc)
    (hl : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 l)
      (fun ρ lv => ∀ x ∈ lv.take Kc, ElemOK ρ x) Bl)
    (hz : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 z)
      (fun ρ zv => Inv ρ 0 zv) Bz)
    (hf : ∀ j < Kc, SessOK w enc A Wd
      (fun ρ' => P (envTl (envTl ρ')) ∧ ElemOK (envTl (envTl ρ')) (envHd ρ') ∧
        Inv (envTl (envTl ρ')) j (envHd (envTl ρ')))
      (liftReC C K Dh encPt encT decT lam I hw0 f)
      (fun ρ' y => Inv (envTl (envTl ρ')) (j + 1) y) Bf) :
    SessOK w enc A Wd P (liftReC C K Dh encPt encT decT lam I hw0 (.foldM Kc l z f))
      (fun ρ y => ∃ m ≤ Kc, Inv ρ m y) (Bl + Bz + Kc * Bf) := by
  by_cases hqz : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (liftReX C K Dh encPt encT decT lam l) = true ∧
      qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
        (liftReX C K Dh encPt encT decT lam z) = true
  · have hlRet := liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 l hqz.1
    have hzRet := liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 z hqz.2
    have hl' : SessOK w enc A Wd P (.ret (liftReX C K Dh encPt encT decT lam l))
        (fun ρ lv => ∀ x ∈ lv.take Kc, ElemOK ρ x) Bl := by simpa only [liftReE, hlRet] using hl
    have hz' : SessOK w enc A Wd P (.ret (liftReX C K Dh encPt encT decT lam z))
        (fun ρ zv => Inv ρ 0 zv) Bz := by simpa only [liftReE, hzRet] using hz
    rw [liftReC_foldM_of_qFree C K Dh encPt encT decT lam I hw0 Kc l z f hqz.1 hqz.2]
    exact (SessOK.foldM Kc _ _ _ ElemOK Inv hK
      (fun ρ hp hρ => SessOK.ret_dest hl' ρ hp hρ)
      (fun ρ hp hρ => SessOK.ret_dest hz' ρ hp hρ) hf).conseq
      (fun _ h => h) (fun ρ y _ hy => ⟨min Kc _, Nat.min_le_left _ _, hy⟩) le_rfl
  · have hflag : (qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
        (liftReX C K Dh encPt encT decT lam l) &&
        qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
          (liftReX C K Dh encPt encT decT lam z)) = false := by
      by_cases h1 : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
          (liftReX C K Dh encPt encT decT lam l) = true <;>
        by_cases h2 : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
          (liftReX C K Dh encPt encT decT lam z) = true
      · exact absurd ⟨h1, h2⟩ hqz
      · simp [h1, Bool.eq_false_iff.mpr h2]
      · simp [Bool.eq_false_iff.mpr h1]
      · simp [Bool.eq_false_iff.mpr h1]
    have hEq : liftReC C K Dh encPt encT decT lam I hw0 (.foldM Kc l z f) =
        .bind (liftReE C K Dh encPt encT decT lam I hw0 l)
          (.bind (liftReE C K Dh encPt encT decT lam I hw0 z).wk1
            (.foldM Kc (.var (.succ .zero)) (.var .zero)
              ((liftReC C K Dh encPt encT decT lam I hw0 f).renameM
                (liftRen (liftRen (fun ⦃_⦄ v => .succ (.succ v))))))) := by
      simp only [liftReC, liftReE, inlOpsC, liftC, hflag, Bool.false_eq_true, ↓reduceIte,
        dropSamplePtC, reSampC]
      congr 1; congr 1
      · exact liftRe_rename_aux hw0 (fun _ v => .succ v) _ _ _
      · congr 1
        exact liftRe_rename_aux hw0 (liftRen (liftRen (fun _ v => .succ (.succ v)))) _ _ _
    rw [hEq]
    have hloop := SessOK.foldM (Bl := 0) (Bz := 0) (Bf := Bf) Kc
      (.var (.succ .zero)) (.var .zero)
      ((liftReC C K Dh encPt encT decT lam I hw0 f).renameM
        (liftRen (liftRen (fun ⦃_⦄ v => .succ (.succ v)))))
      (fun ρ' : Env (u :: .list a :: Γ) => fun x => ElemOK (envTl (envTl ρ')) x)
      (fun ρ' j v => Inv (envTl (envTl ρ')) j v) hK
      (fun ρ' (h : (P (envTl (envTl ρ')) ∧ ∀ x ∈ (envHd (envTl ρ')).take Kc,
          ElemOK (envTl (envTl ρ')) x) ∧ Inv (envTl (envTl ρ')) 0 (envHd ρ')) _ =>
        ⟨by simp [exprFitsW], by simp [exprWork], by
          rcases ρ' with _ | ⟨_, _ | ⟨_, _⟩⟩; exact h.1.2⟩)
      (fun ρ' h _ => ⟨by simp [exprFitsW], by simp [exprWork], by
        rcases ρ' with _ | ⟨_, _ | ⟨_, _⟩⟩; exact h.2⟩)
      (fun j hj => (SessOK.lift2Wk2 (hf j hj)).conseq
        (fun ρ h => by
          rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
          exact ⟨h.1.1.1, h.2.1, h.2.2⟩)
        (fun _ _ _ h => h) le_rfl)
    have hinner : SessOK w enc A Wd
        (fun ρ' : Env (Ty.list a :: Γ) =>
          P (envTl ρ') ∧ ∀ x ∈ (envHd ρ').take Kc, ElemOK (envTl ρ') x)
        (.bind (liftReE C K Dh encPt encT decT lam I hw0 z).wk1
          (.foldM Kc (.var (.succ .zero)) (.var .zero)
            ((liftReC C K Dh encPt encT decT lam I hw0 f).renameM
              (liftRen (liftRen (fun ⦃_⦄ v => .succ (.succ v)))))))
        (fun (ρ' : Env (Ty.list a :: Γ)) y => Inv (envTl ρ') (min Kc (envHd ρ').length) y)
        (Bz + (0 + 0 + Kc * Bf)) :=
      SessOK.bind
        (P := fun ρ' : Env (Ty.list a :: Γ) =>
          P (envTl ρ') ∧ ∀ x ∈ (envHd ρ').take Kc, ElemOK (envTl ρ') x)
        (Qa := fun ρ' zv => Inv (envTl ρ') 0 zv)
        (Qb := fun (ρ' : Env (Ty.list a :: Γ)) y => Inv (envTl ρ') (min Kc (envHd ρ').length) y)
        ((SessOK.wk1 hz).conseq
          (P' := fun ρ' : Env (Ty.list a :: Γ) =>
            P (envTl ρ') ∧ ∀ x ∈ (envHd ρ').take Kc, ElemOK (envTl ρ') x)
          (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
        (hloop.conseq (fun _ h => h) (fun ρ' y _ hy => by
          rcases ρ' with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hy) le_rfl)
    refine (SessOK.bind hl (hinner.conseq (fun _ h => h)
      (fun (ρ' : Env (Ty.list a :: Γ)) y _ hy =>
        ⟨min Kc (envHd ρ').length, Nat.min_le_left _ _, hy⟩)
      le_rfl)).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

end AnyHead

end Computational.Proofs.WordRAM.Session.LiftReTabledSOK
