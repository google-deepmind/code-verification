/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.ChallSimDFHandlerSrcOK  -- proof-setup: allow-public-import SrcOK, SrcInv, SrcPost, and LiftReC appear in exported statements
public import Computational.Proofs.WordRAM.Session.ChallSimDFLeafKit  -- proof-setup: allow-public-import smOpMacro and PureAuxBundle helpers appear in exported statements
public import Computational.Proofs.WordRAM.Session.ChallSimDFMirrorReach  -- proof-setup: allow-public-import MirrorReach appears in exported statements

/-!
# Interface-parametric `SessOK` / `SrcOK` for `smEqCtExpr` and `mInTransitE` (`ChallSimEqCt`, C7B)

**Not trusted.** Discharges the sole non-`LiftQFree` expression `mInTransitE` (`SMOp.eqCt` →
`smEqCtExpr` → `optPtEqExpr` → `.ptEq`) parametrically in the target interface `I`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart)
open CryptoGames.Ratchet.LibsignalSim (Fig8C Fig8St)
open CryptoGames.SM (SMOp boolEq mInTransitE mTrans mirrorEnc mirrorTy posSender recCt recEnc
  recPos recTy smSig)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (AtomicGroupOp AtomicPureOp Comp Env Expr Iface Ops PtT Sig Ty Var
  atomicFig8Ops atomicSessionOps atomicSig fig8CtT IdKey liftRen)

namespace Computational.Proofs.WordRAM.Session.ChallSimEqCt

open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.Fig8Atomic (lctEqBody opGrp opPure optPtEqExpr smEqCtExpr)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar mapCtx mapEnvAux mapTy toVal)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed guardQ liftC liftE qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle compilePureAuxComp
  compilePureAuxExpr)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fSortSM toDenSM)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (fig8SmOpsShallow smOpMacro)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Fits (envFitsW_get)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW exprFitsW opFitsK)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Session.ChallSimDFHandlerSrcOK (SrcInv SrcPost)
open Computational.Proofs.WordRAM.Session.ChallSimDFLeafKit (qFree_inl2_renameM)
open Computational.Proofs.WordRAM.Session.ChallSimDFMirrorReach (MirrorReach)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC inlOpsC inlOpsE inlOpsE_eval
  isSamplePt noSamp noSamplePt_liftC ptStbl sessBaseIface sessPtIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (LiftQFree SrcOK liftReX)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl exprFitsW_inlOpsE
  exprWork_inlOpsE)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE liftReE_renameM)

/-- Source signature of the `SM` simulators (reducible alias). -/
@[expose, reducible] def SmSrcSig (ℓ : ℕ) (Pt : Type) : Sig :=
  smSig Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) Unit (Fig8C Pt)

/-- The `.ptEq` group-op query tag inside `sessBaseIface`. -/
@[expose, reducible] def ptEqTag {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} :
    (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag :=
  .inl ⟨.inl (.inl (.inr AtomicGroupOp.ptEq)), by
    simp [sessTblL, Computational.Proofs.ReductionDsl.OpQuerySess.sessTbl,
      Computational.Proofs.ReductionDsl.OpQuerySess.fig8Tbl,
      Computational.Proofs.ReductionDsl.OpQuerySess.grpTbl,
      Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum]⟩

/-- The `lctEqBody` pure-op fit and work hypothesis on a pair of lifted `fig8CtT` ciphertexts. -/
@[expose] def LctEqOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (hw0 : 0 < w)
    (Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    (c1 c2 : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote) (Blct : ℕ) : Prop :=
  let b1 := c1.2.2.1.1; let b2 := c2.2.2.1.1
  Fits w (opFitsK * w * ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).ioW (.inl (.inl (.bytesEq 32 32))) (b1, b2) + 1)) ∧
    Fits w (opFitsK * w * ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).ioW (.inl (.inl .u64Eq)) (c1.2.2.1.2, c2.2.2.1.2) + 1)) ∧
    Fits w (opFitsK * w * ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).ioW (.inl (.inl .bv256Eq)) (c1.2.2.2, c2.2.2.2) + 1)) ∧
    Wd.f (.inl (.inl (.inl (.inl (.bytesEq 32 32))))) (b1, b2) +
      Wd.f (.inl (.inl (.inl (.inl .u64Eq)))) (c1.2.2.1.2, c2.2.2.1.2) +
      Wd.f (.inl (.inl (.inl (.inl .bv256Eq)))) (c1.2.2.2, c2.2.2.2) ≤ Blct

section LiftReHelpers

private theorem dropSamplePtC_renameM' {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O (withAtomicSmp J) Γ t)
      (h : noSamp isSamplePt c = true) (h' : noSamp isSamplePt (c.renameM ξ) = true),
      dropSamplePtC (c.renameM ξ) h' = (dropSamplePtC c h).renameM ξ
  | _, _, _, _, .ret _, _, _ | _, _, _, _, .query _ _, _, _ => rfl
  | _, _, _, _, .sample s _, h, _ => by rcases s with _ | _ | (_ | _ | _ | _) <;> first | rfl | exact nomatch h
  | _, _, _, ξ, .bind c k, _, _ => congrArg₂ Comp.bind (dropSamplePtC_renameM' ξ c _ _) (dropSamplePtC_renameM' (liftRen ξ) k _ _)
  | _, _, _, ξ, .ite b c d, _, _ => congrArg₂ (Comp.ite (b.renameM ξ)) (dropSamplePtC_renameM' ξ c _ _) (dropSamplePtC_renameM' ξ d _ _)
  | _, _, _, ξ, .caseOpt e n s, _, _ => congrArg₂ (Comp.caseOpt (e.renameM ξ)) (dropSamplePtC_renameM' ξ n _ _) (dropSamplePtC_renameM' (liftRen ξ) s _ _)
  | _, _, _, ξ, .caseSum e l r, _, _ => congrArg₂ (Comp.caseSum (e.renameM ξ)) (dropSamplePtC_renameM' (liftRen ξ) l _ _) (dropSamplePtC_renameM' (liftRen ξ) r _ _)
  | _, _, _, ξ, .iter n e b, _, _ => congrArg (Comp.iter n (e.renameM ξ)) (dropSamplePtC_renameM' (liftRen ξ) b _ _)
  | _, _, _, ξ, .findM K l p, _, _ => congrArg (Comp.findM K (l.renameM ξ)) (dropSamplePtC_renameM' (liftRen ξ) p _ _)
  | _, _, _, ξ, .anyM K l p, _, _ => congrArg (Comp.anyM K (l.renameM ξ)) (dropSamplePtC_renameM' (liftRen ξ) p _ _)
  | _, _, _, ξ, .mapM K l f, _, _ => congrArg (Comp.mapM K (l.renameM ξ)) (dropSamplePtC_renameM' (liftRen ξ) f _ _)
  | _, _, _, ξ, .consumeFirstM K l p mk, _, _ =>
      congrArg (fun p' => Comp.consumeFirstM K (l.renameM ξ) p' (mk.renameM (liftRen ξ))) (dropSamplePtC_renameM' (liftRen ξ) p _ _)
  | _, _, _, ξ, .foldM K l z f, _, _ => congrArg (Comp.foldM K (l.renameM ξ) (z.renameM ξ)) (dropSamplePtC_renameM' (liftRen (liftRen ξ)) f _ _)

private theorem reSampC_renameM' {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} (f : SampFn I) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      reSampC f (c.renameM ξ) = (reSampC f c).renameM ξ
  | _, _, _, _, .ret _ | _, _, _, _, .query _ _ | _, _, _, _, .sample _ _ => rfl
  | _, _, _, ξ, .bind c k => congrArg₂ Comp.bind (reSampC_renameM' f ξ c) (reSampC_renameM' f (liftRen ξ) k)
  | _, _, _, ξ, .ite b c d => congrArg₂ (Comp.ite (b.renameM ξ)) (reSampC_renameM' f ξ c) (reSampC_renameM' f ξ d)
  | _, _, _, ξ, .caseOpt e n s => congrArg₂ (Comp.caseOpt (e.renameM ξ)) (reSampC_renameM' f ξ n) (reSampC_renameM' f (liftRen ξ) s)
  | _, _, _, ξ, .caseSum e l r => congrArg₂ (Comp.caseSum (e.renameM ξ)) (reSampC_renameM' f (liftRen ξ) l) (reSampC_renameM' f (liftRen ξ) r)
  | _, _, _, ξ, .iter n e b => congrArg (Comp.iter n (e.renameM ξ)) (reSampC_renameM' f (liftRen ξ) b)
  | _, _, _, ξ, .findM K l p => congrArg (Comp.findM K (l.renameM ξ)) (reSampC_renameM' f (liftRen ξ) p)
  | _, _, _, ξ, .anyM K l p => congrArg (Comp.anyM K (l.renameM ξ)) (reSampC_renameM' f (liftRen ξ) p)
  | _, _, _, ξ, .mapM K l g => congrArg (Comp.mapM K (l.renameM ξ)) (reSampC_renameM' f (liftRen ξ) g)
  | _, _, _, ξ, .consumeFirstM K l p mk =>
      congrArg (fun p' => Comp.consumeFirstM K (l.renameM ξ) p' (mk.renameM (liftRen ξ))) (reSampC_renameM' f (liftRen ξ) p)
  | _, _, _, ξ, .foldM K l z g => congrArg (Comp.foldM K (l.renameM ξ) (z.renameM ξ)) (reSampC_renameM' f (liftRen (liftRen ξ)) g)

private theorem dropSamplePtC_congr {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {c₁ c₂ : Comp O (withAtomicSmp J) Γ t}
    (h : c₁ = c₂) (h₁ : noSamp isSamplePt c₁ = true) (h₂ : noSamp isSamplePt c₂ = true) :
    dropSamplePtC c₁ h₁ = dropSamplePtC c₂ h₂ := by subst h; rfl

private theorem sessOK_wk1_gen {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {Wd : SiteD O I}
    {b : Ty S} {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop}
    {c : Comp O I Γ t} {B : ℕ} (hc : SessOK w enc A Wd P c Q B) :
    SessOK w enc A Wd (fun ρ : Env (b :: Γ) => P (envTl ρ)) c.wk1 (fun ρ y => Q (envTl ρ) y) B :=
  hc.renameM (fun _ v => .succ v) fun ρ' h hρ' => by
    cases ρ' with | cons _ rest => exact ⟨rest, h, hρ'.2, fun _ _ => rfl, fun _ hy => hy⟩

private theorem sessOK_renameM_drop2_gen {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {Wd : SiteD O I}
    {a b : Ty S} {Γ : List (Ty S)} {t : Ty S} {P : Env (a :: Γ) → Prop} {Q : Env (a :: Γ) → t.denote → Prop}
    {c : Comp O I (a :: Γ) t} {B : ℕ} (hc : SessOK w enc A Wd P c Q B) :
    SessOK w enc A Wd (fun ρ : Env (a :: b :: Γ) => P (.cons (envHd ρ) (envTl (envTl ρ))))
      (c.renameM (liftRen (fun ⦃_⦄ v => .succ v)))
      (fun ρ y => Q (.cons (envHd ρ) (envTl (envTl ρ))) y) B :=
  hc.renameM (liftRen (fun ⦃_⦄ v => .succ v)) fun ρ' h hρ' => by
    rcases ρ' with _ | ⟨x, _ | ⟨_, rest⟩⟩
    exact ⟨.cons x rest, h, ⟨hρ'.1, hρ'.2.2⟩, fun _ v => by cases v <;> rfl, fun _ hy => hy⟩

end LiftReHelpers

section MainProofs

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}

local notation "FOps" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "STbl" => sessTblL ℓ Pt W C K Dh encPt encT decT lam
local notation "LReC" => liftReC C K Dh encPt encT decT lam I hw0
local notation "LReE" => liftReE C K Dh encPt encT decT lam I hw0
local notation "LcLift" c:max =>
  liftC (withAtomicSmp I) (TEmbed.mid (SessionPrim.sessPrimSpec ℓ Pt) W) STbl (ptStbl ℓ Pt W I) (inlOpsC (inlOpsC c))
local notation "LeLift" e:max =>
  liftE (withAtomicSmp I) (TEmbed.mid (SessionPrim.sessPrimSpec ℓ Pt) W) STbl (ptStbl ℓ Pt W I) (inlOpsE (inlOpsE e))
local notation "PtEqT" =>
  ptEqTag (W := W) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := I)

local notation "PtIface" => sessPtIface ℓ Pt W C K Dh encPt encT decT lam I

private theorem reSamp_drop_ren {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp FOps (withAtomicSmp I) Γ t)
    (h' : noSamp isSamplePt ((LcLift c).renameM ξ) = true) :
    reSampC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
      (dropSamplePtC (J := PtIface) ((LcLift c).renameM ξ) h') =
    (LReC c).renameM ξ :=
  (congrArg (reSampC _) (dropSamplePtC_renameM' (J := PtIface) ξ (LcLift c) (noSamplePt_liftC W I _ _) h')).trans (reSampC_renameM' _ _ _)

private theorem liftReE_and_neg {Γ : List (Ty (atomicSig ℓ Pt))} (a b : Expr FOps Γ .bool)
    (hq : qFree STbl (inlOpsE (inlOpsE (.and a b))) = false) :
    LReE (.and a b) = .bind (LReE a) (.bind (LReE b).wk1 (.ret (.and (.var (.succ .zero)) (.var .zero)))) := by
  have hL : LcLift (.ret (.and a b)) = .bind (LeLift a) (.bind (LeLift b).wk1 (.ret (.and (.var (.succ .zero)) (.var .zero)))) := by
    simp only [inlOpsC, liftC, inlOpsE, liftE, guardQ] at hq ⊢; rw [hq]; rfl
  simp only [liftReE, liftReC]
  rw [dropSamplePtC_congr (J := PtIface) hL (noSamplePt_liftC W I _ _) (by have h0 := noSamplePt_liftC W I STbl (inlOpsC (inlOpsC (.ret (.and a b)))); rw [hL] at h0; exact h0)]
  dsimp only [dropSamplePtC, reSampC, Comp.wk1]
  exact congrArg (Comp.bind _) (congrArg (fun x => Comp.bind x _) (reSamp_drop_ren (fun ⦃_⦄ v => .succ v) (.ret b) _))

private theorem liftReE_caseOpt_neg {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    (e : Expr FOps Γ (.opt a)) (n : Expr FOps Γ t) (s : Expr FOps (a :: Γ) t)
    (hq : qFree STbl (inlOpsE (inlOpsE (.caseOpt e n s))) = false) :
    LReE (.caseOpt e n s) = .bind (LReE e) (.caseOpt (.var .zero) (LReE n).wk1 ((LReE s).renameM (liftRen (fun ⦃_⦄ v => .succ v)))) := by
  have hL : LcLift (.ret (.caseOpt e n s)) = .bind (LeLift e) (.caseOpt (.var .zero) (LeLift n).wk1 ((LeLift s).renameM (liftRen (fun ⦃_⦄ v => .succ v)))) := by
    simp only [inlOpsC, liftC, inlOpsE, liftE, guardQ] at hq ⊢; rw [hq]; rfl
  simp only [liftReE, liftReC]
  rw [dropSamplePtC_congr (J := PtIface) hL (noSamplePt_liftC W I _ _) (by have h0 := noSamplePt_liftC W I STbl (inlOpsC (inlOpsC (.ret (.caseOpt e n s)))); rw [hL] at h0; exact h0)]
  dsimp only [dropSamplePtC, reSampC, Comp.wk1]
  exact congrArg (Comp.bind _) (congrArg₂ (Comp.caseOpt (.var .zero)) (reSamp_drop_ren (fun ⦃_⦄ v => .succ v) (.ret n) _) (reSamp_drop_ren (liftRen (fun ⦃_⦄ v => .succ v)) (.ret s) _))

private theorem liftReE_letE_neg {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    (e : Expr FOps Γ a) (b : Expr FOps (a :: Γ) t) (hq : qFree STbl (inlOpsE (inlOpsE (.letE e b))) = false) :
    LReE (.letE e b) = .bind (LReE e) (LReE b) := by
  have hL : LcLift (.ret (.letE e b)) = .bind (LeLift e) (LeLift b) := by
    simp only [inlOpsC, liftC, inlOpsE, liftE, guardQ] at hq ⊢; rw [hq]; rfl
  simp only [liftReE, liftReC]
  rw [dropSamplePtC_congr (J := PtIface) hL (noSamplePt_liftC W I _ _) (by have h0 := noSamplePt_liftC W I STbl (inlOpsC (inlOpsC (.ret (.letE e b)))); rw [hL] at h0; exact h0)]; rfl

private theorem liftReE_findB_neg {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)} (Kc : ℕ)
    (l : Expr FOps Γ (.list a)) (p : Expr FOps (a :: Γ) .bool) (hq : qFree STbl (inlOpsE (inlOpsE (.findB Kc l p))) = false) :
    LReE (.findB Kc l p) = .bind (LReE l) (.findM Kc (.var .zero) ((LReE p).renameM (liftRen (fun ⦃_⦄ v => .succ v)))) := by
  have hL : LcLift (.ret (.findB Kc l p)) = .bind (LeLift l) (.findM Kc (.var .zero) ((LeLift p).renameM (liftRen (fun ⦃_⦄ v => .succ v)))) := by
    simp only [inlOpsC, liftC, inlOpsE, liftE, guardQ] at hq ⊢; rw [hq]; rfl
  simp only [liftReE, liftReC]
  rw [dropSamplePtC_congr (J := PtIface) hL (noSamplePt_liftC W I _ _) (by have h0 := noSamplePt_liftC W I STbl (inlOpsC (inlOpsC (.ret (.findB Kc l p)))); rw [hL] at h0; exact h0)]
  dsimp only [dropSamplePtC, reSampC]
  exact congrArg (Comp.bind _) (congrArg (Comp.findM Kc (.var .zero)) (reSamp_drop_ren (liftRen (fun ⦃_⦄ v => .succ v)) (.ret p) _))

private theorem liftReC_caseOpt_neg {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    (e : Expr FOps Γ (.opt a)) (n : Comp FOps (withAtomicSmp I) Γ t) (s : Comp FOps (withAtomicSmp I) (a :: Γ) t)
    (hq : qFree STbl (inlOpsE (inlOpsE e)) = false) :
    LReC (.caseOpt e n s) = .bind (LReE e) (.caseOpt (.var .zero) (LReC n).wk1 ((LReC s).renameM (liftRen (fun ⦃_⦄ v => .succ v)))) := by
  have hL : LcLift (.caseOpt e n s) = .bind (LeLift e) (.caseOpt (.var .zero) (LcLift n).wk1 ((LcLift s).renameM (liftRen (fun ⦃_⦄ v => .succ v)))) := by
    simp only [inlOpsC, liftC, hq, Bool.false_eq_true, ↓reduceIte]
  simp only [liftReE, liftReC]
  rw [dropSamplePtC_congr (J := PtIface) hL (noSamplePt_liftC W I _ _) (by have h0 := noSamplePt_liftC W I STbl (inlOpsC (inlOpsC (.caseOpt e n s))); rw [hL] at h0; exact h0)]
  dsimp only [dropSamplePtC, reSampC, Comp.wk1]
  exact congrArg (Comp.bind _) (congrArg₂ (Comp.caseOpt (.var .zero)) (reSamp_drop_ren (fun ⦃_⦄ v => .succ v) n _) (reSamp_drop_ren (liftRen (fun ⦃_⦄ v => .succ v)) s _))

private theorem sessOK_liftReE_callPureMacroAux {S₁ : Sig} (f : S₁.Base → Ty (atomicSig ℓ Pt))
    (auxT : Ty (atomicSig ℓ Pt)) (Γ : List (Ty S₁)) {a t : Ty (atomicSig ℓ Pt)}
    (e : Expr FOps [a, auxT] t) {P : a.denote → Prop} {B : ℕ}
    (hc : SessOK w enc A Wd (fun ρ => P (envHd ρ)) (LReE e) (fun _ _ => True) B) :
    SessOK w enc A Wd (fun ρ : Env (a :: mapCtx f auxT Γ) => P (envHd ρ))
      (LReE (ReductionDsl.PureAuxMacroLift.callPureMacroAux f auxT Γ e)) (fun _ _ => True) B := by
  dsimp only [ReductionDsl.PureAuxMacroLift.callPureMacroAux]; rw [liftReE_renameM]
  exact hc.renameM _ fun ρ' h hρ' => by
    cases ρ' with | cons p rest =>
      exact ⟨.cons p (.cons (rest.get (auxVar f auxT Γ)) .nil), h, ⟨hρ'.1, envFitsW_get w enc rest (auxVar f auxT Γ) hρ'.2, trivial⟩,
        fun _ v => by rcases v with _ | _ | ⟨⟨⟩⟩ <;> rfl, fun _ _ => trivial⟩

omit [BitCodec Pt] [SampleableType Pt] in
private theorem qFree_ptEq_op {Γ : List (Ty (atomicSig ℓ Pt))} (a : Expr FOps Γ (.prod PtT PtT)) :
    qFree STbl (inlOpsE (inlOpsE (opGrp ℓ Pt C Dh encPt encT lam .ptEq a))) = false := by
  simp [opGrp, inlOpsE, qFree, sessTblL, Computational.Proofs.ReductionDsl.OpQuerySess.sessTbl,
    Computational.Proofs.ReductionDsl.OpQuerySess.fig8Tbl, Computational.Proofs.ReductionDsl.OpQuerySess.grpTbl,
    Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum]

omit [BitCodec Pt] [SampleableType Pt] in
private theorem qFree_optPtEq {Γ : List (Ty (atomicSig ℓ Pt))} (x y : Expr FOps Γ (.opt PtT)) :
    qFree STbl (inlOpsE (inlOpsE (optPtEqExpr ℓ Pt C Dh encPt encT lam x y))) = false := by
  simp [optPtEqExpr, inlOpsE, qFree, qFree_ptEq_op]

omit [BitCodec Pt] [SampleableType Pt] in
private theorem qFree_smEqCt :
    qFree STbl (inlOpsE (inlOpsE (smEqCtExpr ℓ Pt C Dh encPt encT lam))) = false := by
  simp [smEqCtExpr, inlOpsE, qFree, qFree_optPtEq]

private theorem sessOK_liftReE_ptEq (Γ : List (Ty (atomicSig ℓ Pt))) {BptEq : ℕ}
    (hPtEq : ∀ x : Pt × Pt, Wd.q PtEqT x ≤ BptEq) :
    SessOK w enc A Wd (fun _ : Env (PtT :: PtT :: Γ) => True)
      (LReE (opGrp ℓ Pt C Dh encPt encT lam .ptEq (.pair (.var (.succ .zero)) (.var .zero)))) (fun _ _ => True) BptEq := by
  have hpair : SessOK w enc A Wd (fun _ : Env (PtT :: PtT :: Γ) => True) (.ret (.pair (.var (.succ .zero)) (.var .zero))) (fun _ _ => True) 0 :=
    SessOK.ret A Wd (fun _ _ _ => by simp [exprFitsW]) (fun _ _ _ => trivial) (fun _ _ _ => by simp [exprWork])
  have hqry : SessOK w enc A Wd (fun _ : Env (.prod PtT PtT :: PtT :: PtT :: Γ) => True)
      (Comp.query (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) PtEqT (.var .zero))
      (fun _ _ => True) BptEq := by
    refine SessOK.conseq (P := fun _ => True) (Q := fun _ _ => True) (B := 0 + BptEq)
      ?_ (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add BptEq).le
    exact SessOK.query (w := w) (enc := enc) (A := A) (W := Wd)
      (P := fun _ : Env (.prod PtT PtT :: PtT :: PtT :: Γ) => True) (Q := fun _ _ => True) (Be := 0) (Bq := BptEq)
      PtEqT (.var .zero) (fun ρ _ _ => ⟨by simp [exprFitsW], by simp [exprWork], hPtEq (ρ.get .zero)⟩) (fun _ _ _ _ _ => ⟨trivial, trivial⟩)
  have hret : SessOK w enc A Wd (fun _ : Env (.bool :: .prod PtT PtT :: PtT :: PtT :: Γ) => True) (.ret (.var .zero)) (fun _ _ => True) 0 :=
    SessOK.ret A Wd (fun _ _ _ => by simp [exprFitsW]) (fun _ _ _ => trivial) (fun _ _ _ => by simp [exprWork])
  exact (SessOK.bind (Qb := fun _ _ => True) hpair (SessOK.bind (Qb := fun _ _ => True)
    (hqry.conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl)
    (hret.conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl))).conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) (by omega)

private theorem sessOK_liftReE_optPtEq_pure {Γ : List (Ty (atomicSig ℓ Pt))} (x y : Expr FOps Γ (.opt PtT))
    (hqx : LiftQFree (W := W) C K Dh encPt encT decT lam x) (hqy : LiftQFree (W := W) C K Dh encPt encT decT lam y)
    (hfx : ∀ ρ, exprFitsW w enc x ρ) (hfy : ∀ ρ, exprFitsW w enc y ρ)
    (hwx : ∀ ρ, exprWork (fun o v => Wd.f (.inl (.inl o)) v) x ρ = 0)
    (hwy : ∀ ρ, exprWork (fun o v => Wd.f (.inl (.inl o)) v) y ρ = 0)
    {BptEq : ℕ} (hPtEq : ∀ p : Pt × Pt, Wd.q PtEqT p ≤ BptEq) :
    SessOK w enc A Wd (fun _ : Env Γ => True) (LReE (optPtEqExpr ℓ Pt C Dh encPt encT lam x y)) (fun _ _ => True) BptEq := by
  have hx : SessOK w enc A Wd (fun _ : Env Γ => True) (LReE x) (fun _ _ => True) 0 :=
    Fig8LiftReSOK.SessOK.liftRe_ret (P := fun _ : Env Γ => True) (Q := fun _ _ => True)
      x hqx (fun ρ _ _ => hfx ρ) (fun _ _ _ => trivial) (fun ρ _ _ => (hwx ρ).le)
  have hNoneY : SessOK w enc A Wd (fun _ : Env Γ => True) (LReE (.caseOpt y (.bool true) (.bool false))) (fun _ _ => True) BptEq :=
    (Fig8LiftReSOK.SessOK.liftRe_ret (P := fun _ : Env Γ => True) (Q := fun _ _ => True) (.caseOpt y (.bool true) (.bool false))
      (by simpa [LiftQFree, liftReX, inlOpsE, qFree] using hqy)
      (fun ρ _ _ => ⟨hfy ρ, by cases y.eval ρ <;> exact trivial⟩) (fun _ _ _ => trivial)
      (fun ρ _ _ => by dsimp only [exprWork]; rw [hwy ρ]; cases y.eval ρ <;> exact le_rfl)).conseq
      (fun _ _ => trivial) (fun _ _ _ _ => trivial) (Nat.zero_le _)
  have hy1 : SessOK w enc A Wd (fun _ : Env (PtT :: Γ) => True) (LReE (Expr.renameM (Δ := PtT :: Γ) (fun _ v => Var.succ v) y)) (fun _ _ => True) 0 :=
    Fig8LiftReSOK.SessOK.liftRe_ret _ (by rw [LiftQFree, liftReX, qFree_inl2_renameM]; exact hqy)
      (fun ρ _ _ => by cases ρ with | cons _ rest => exact (Fig8LiftSOK.exprFitsW_renameM w enc y (fun _ v => Var.succ v) rest (.cons _ rest) (fun _ _ => rfl)).mpr (hfy rest))
      (fun _ _ _ => trivial)
      (fun ρ _ _ => by cases ρ with | cons _ rest => rw [Fig8LiftSOK.exprWork_renameM _ y (fun _ v => Var.succ v) rest (.cons _ rest) (fun _ _ => rfl)]; exact (hwy rest).le)
  have hFalse : SessOK w enc A Wd (fun _ : Env (.opt PtT :: PtT :: Γ) => True) (.ret (.bool false)) (fun _ _ => True) BptEq :=
    SessOK.ret A Wd (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => Nat.zero_le BptEq)
  have hPt := sessOK_renameM_drop2_gen (b := .opt PtT) (sessOK_liftReE_ptEq (A := A) (Wd := Wd) (enc := enc) Γ hPtEq)
  have hSome : SessOK w enc A Wd (fun _ : Env (PtT :: Γ) => True)
      (LReE (.caseOpt (Expr.renameM (Δ := PtT :: Γ) (fun _ v => Var.succ v) y) (.bool false)
        (opGrp ℓ Pt C Dh encPt encT lam .ptEq (.pair (.var (.succ .zero)) (.var .zero))))) (fun _ _ => True) BptEq := by
    rw [liftReE_caseOpt_neg (hq := by simp [inlOpsE, qFree, qFree_ptEq_op])]
    exact (SessOK.bind (Qb := fun _ _ => True) hy1 ((SessOK.caseOpt (w := w) (enc := enc) (A := A) (W := Wd) (P := fun _ => True)
      (Qa := fun _ _ => True) (Q := fun _ _ => True) (e := (.var .zero)) (Be := 0) (Bbody := BptEq)
      (fun _ _ _ => ⟨by simp [exprFitsW], by simp [exprWork], fun _ _ => trivial⟩)
      (hFalse.conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl)
      (hPt.conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl)).conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) (Nat.zero_add _).le)).conseq
      (fun _ _ => trivial) (fun _ _ _ _ => trivial) (by omega)
  change SessOK w enc A Wd _ (LReE (.caseOpt x _ _)) _ _
  rw [liftReE_caseOpt_neg (hq := qFree_optPtEq (W := W) x y)]
  exact (SessOK.bind (Qb := fun _ _ => True) hx ((SessOK.caseOpt (w := w) (enc := enc) (A := A) (W := Wd) (P := fun _ => True)
    (Qa := fun _ _ => True) (Q := fun _ _ => True) (e := (.var .zero)) (Be := 0) (Bbody := BptEq)
    (fun _ _ _ => ⟨by simp [exprFitsW], by simp [exprWork], fun _ _ => trivial⟩)
    ((sessOK_wk1_gen (b := .opt PtT) hNoneY).conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl)
    ((sessOK_renameM_drop2_gen (b := .opt PtT) hSome).conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl)).conseq
    (fun _ _ => trivial) (fun _ _ _ _ => trivial) (Nat.zero_add _).le)).conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) (by omega)

private theorem sessOK_liftReE_smEqCtExpr {BptEq Blct : ℕ} (hPtEq : ∀ x : Pt × Pt, Wd.q PtEqT x ≤ BptEq) :
    SessOK w enc A Wd (fun ρ : Env [.prod (fig8CtT (ℓ := ℓ) (Pt := Pt)) fig8CtT, .prod IdKey IdKey] => LctEqOK hw0 Wd (envHd ρ).1 (envHd ρ).2 Blct)
      (LReE (smEqCtExpr ℓ Pt C Dh encPt encT lam)) (fun _ _ => True) (BptEq + Blct) := by
  let Γ₀ : List (Ty (atomicSig ℓ Pt)) := [.prod (fig8CtT (ℓ := ℓ) (Pt := Pt)) fig8CtT, .prod IdKey IdKey]
  have h1 : SessOK w enc A Wd (fun ρ : Env Γ₀ => LctEqOK hw0 Wd (envHd ρ).1 (envHd ρ).2 Blct)
      (LReE (.eqN (.fst (.fst (.fst (.var .zero)))) (.fst (.fst (.snd (.var .zero)))))) (fun _ _ => True) 0 :=
    Fig8LiftReSOK.SessOK.liftRe_ret _ rfl (fun _ _ _ => by simp [exprFitsW]) (fun _ _ _ => trivial) (fun _ _ _ => by simp [exprWork])
  have hOpt0 := sessOK_liftReE_optPtEq_pure (A := A) (Wd := Wd) (enc := enc) (Γ := Γ₀)
    (.snd (.fst (.fst (.var .zero)))) (.snd (.fst (.snd (.var .zero))))
    rfl rfl (fun _ => by simp [exprFitsW]) (fun _ => by simp [exprFitsW]) (fun _ => by simp [exprWork]) (fun _ => by simp [exprWork]) hPtEq
  have hLct0 : SessOK w enc A Wd (fun ρ : Env Γ₀ => LctEqOK hw0 Wd (envHd ρ).1 (envHd ρ).2 Blct)
      (LReE (lctEqBody ℓ Pt C Dh encPt encT lam (.snd (.fst (.var .zero))) (.snd (.snd (.var .zero))))) (fun _ _ => True) Blct :=
    Fig8LiftReSOK.SessOK.liftRe_ret _ (show qFree STbl (inlOpsE (inlOpsE (Γ := Γ₀) _)) = true from rfl)
      (fun ρ h _ => by dsimp only [Γ₀] at ρ; rcases ρ with _ | ⟨⟨c1, c2⟩, _ | ⟨aux, _⟩⟩; simp only [lctEqBody, opPure, exprFitsW, Expr.eval, Env.get_cons_zero]
                       exact ⟨⟨trivial, trivial⟩, ⟨⟨⟨trivial, trivial⟩, trivial, h.1⟩, ⟨⟨⟨trivial, trivial⟩, trivial, h.2.1⟩, ⟨⟨trivial, trivial⟩, trivial, h.2.2.1⟩⟩⟩⟩)
      (fun _ _ _ => trivial)
      (fun ρ h _ => by dsimp only [Γ₀] at ρ; rcases ρ with _ | ⟨⟨c1, c2⟩, _ | ⟨aux, _⟩⟩; have hle := h.2.2.2
                       simp only [envHd] at hle; simp only [lctEqBody, opPure, exprWork, Expr.eval, Env.get_cons_zero, zero_add, add_zero]; omega)
  have hAnd : SessOK w enc A Wd (fun _ : Env (.bool :: .bool :: Γ₀) => True) (.ret (.and (.var (.succ .zero)) (.var .zero))) (fun _ _ => True) 0 :=
    SessOK.ret A Wd (fun _ _ _ => by simp [exprFitsW]) (fun _ _ _ => trivial) (fun _ _ _ => by simp [exprWork])
  have hInner : SessOK w enc A Wd (fun ρ : Env Γ₀ => LctEqOK hw0 Wd (envHd ρ).1 (envHd ρ).2 Blct)
      (LReE (.and (optPtEqExpr ℓ Pt C Dh encPt encT lam (.snd (.fst (.fst (.var .zero)))) (.snd (.fst (.snd (.var .zero)))))
        (lctEqBody ℓ Pt C Dh encPt encT lam (.snd (.fst (.var .zero))) (.snd (.snd (.var .zero))))))
      (fun _ _ => True) (BptEq + Blct) := by
    rw [liftReE_and_neg (hq := by simp [inlOpsE, qFree, qFree_optPtEq])]
    exact (SessOK.bind (Qb := fun _ _ => True) (hOpt0.conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl)
      (SessOK.bind (Qb := fun _ _ => True) ((sessOK_wk1_gen (b := .bool) hLct0).conseq (fun _ h => h.1) (fun _ _ _ _ => trivial) le_rfl)
        (hAnd.conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl))).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  change SessOK w enc A Wd _ (LReE (.and _ _)) _ _
  rw [liftReE_and_neg (hq := qFree_smEqCt (W := W))]
  exact (SessOK.bind (Qb := fun _ _ => True) h1
    (SessOK.bind (Qb := fun _ _ => True) ((sessOK_wk1_gen (b := .bool) hInner).conseq (fun _ h => h.1) (fun _ _ _ _ => trivial) le_rfl)
      (hAnd.conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl))).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

set_option maxHeartbeats 800000 in
/-- **`SrcOK` for `.caseOpt (mInTransitE Kc s qParty c) n someB` via `SrcOK.lifted`**,
parametric in the target interface `I`. -/
theorem srcOK_caseOpt_mInTransitE
    {I₁ : Iface (SmSrcSig ℓ Pt) (unifSpec + W)}
    (smpMac : (s : I₁.smp.Samp) → Comp FOps (withAtomicSmp I)
      [mapTy (fSortSM ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey] (mapTy (fSortSM ℓ Pt) (I₁.smp.sTy s)))
    (qMac : (g : I₁.Tag) → Comp FOps (withAtomicSmp I)
      [mapTy (fSortSM ℓ Pt) (I₁.dom g), .prod IdKey IdKey] (mapTy (fSortSM ℓ Pt) (I₁.cod g)))
    {Γ : List (Ty (SmSrcSig ℓ Pt))} {t : Ty (SmSrcSig ℓ Pt)} {Kc M_len BptEq Blct Bb : ℕ}
    (s : Expr (fig8SmOpsShallow ℓ Pt) Γ mirrorTy) (qParty : Expr (fig8SmOpsShallow ℓ Pt) Γ .bool)
    (c : Expr (fig8SmOpsShallow ℓ Pt) Γ (.base .ct)) (n : Comp (fig8SmOpsShallow ℓ Pt) I₁ Γ t)
    (someB : Comp (fig8SmOpsShallow ℓ Pt) I₁ (recTy :: Γ) t)
    {R : (Ty.prod (IdKey (ℓ := ℓ) (Pt := Pt)) IdKey).denote → Env Γ → Prop}
    {S : (Ty.prod (IdKey (ℓ := ℓ) (Pt := Pt)) IdKey).denote → Env Γ → t.denote → Prop}
    {MsgOK : (LibsignalMsgPublicPart × Plain ℓ) → Prop} {CtOK : Fig8C Pt → Prop} {B₀ qep qFuel k : ℕ}
    (stOf : Env Γ → CryptoGames.SM.Thm1.Mirror (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (hKc : Fits w Kc) (hPtEq : ∀ x : Pt × Pt, Wd.q PtEqT x ≤ BptEq)
    (hqs : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr ({ fSort := fSortSM ℓ Pt, opMacro := smOpMacro ℓ Pt C Dh encPt encT lam, sampMacro := smpMac, queryMacro := qMac } :
        PureAuxBundle (SmSrcSig ℓ Pt) (atomicSig ℓ Pt) (fig8SmOpsShallow ℓ Pt) FOps I₁ (withAtomicSmp I) (.prod IdKey IdKey)) s))
    (hqp : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr ({ fSort := fSortSM ℓ Pt, opMacro := smOpMacro ℓ Pt C Dh encPt encT lam, sampMacro := smpMac, queryMacro := qMac } :
        PureAuxBundle (SmSrcSig ℓ Pt) (atomicSig ℓ Pt) (fig8SmOpsShallow ℓ Pt) FOps I₁ (withAtomicSmp I) (.prod IdKey IdKey)) qParty))
    (hqc : LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr ({ fSort := fSortSM ℓ Pt, opMacro := smOpMacro ℓ Pt C Dh encPt encT lam, sampMacro := smpMac, queryMacro := qMac } :
        PureAuxBundle (SmSrcSig ℓ Pt) (atomicSig ℓ Pt) (fig8SmOpsShallow ℓ Pt) FOps I₁ (withAtomicSmp I) (.prod IdKey IdKey)) c))
    (hS : ∀ aux ρs, R aux ρs →
      let M : PureAuxBundle (SmSrcSig ℓ Pt) (atomicSig ℓ Pt) (fig8SmOpsShallow ℓ Pt) FOps I₁ (withAtomicSmp I) (.prod IdKey IdKey) :=
        { fSort := fSortSM ℓ Pt, opMacro := smOpMacro ℓ Pt C Dh encPt encT lam, sampMacro := smpMac, queryMacro := qMac }
      let ρ := mapEnvAux (fSortSM ℓ Pt) (toDenSM ℓ Pt) aux ρs
      (compilePureAuxExpr M s).eval ρ = toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) mirrorTy (mirrorEnc (stOf ρs)) ∧
      exprFitsW w enc (compilePureAuxExpr M s) ρ ∧ exprWork (fun o x => Wd.f (.inl (.inl o)) x) (compilePureAuxExpr M s) ρ = 0 ∧
      exprFitsW w enc (compilePureAuxExpr M qParty) ρ ∧ exprWork (fun o x => Wd.f (.inl (.inl o)) x) (compilePureAuxExpr M qParty) ρ = 0 ∧
      exprFitsW w enc (compilePureAuxExpr M c) ρ ∧ exprWork (fun o x => Wd.f (.inl (.inl o)) x) (compilePureAuxExpr M c) ρ = 0 ∧
      MirrorReach MsgOK CtOK B₀ qep qFuel k (stOf ρs) ∧ ((stOf ρs).trans.take Kc).length ≤ M_len ∧
      ∀ r₀ ∈ (stOf ρs).trans, LctEqOK hw0 Wd (toDenSM ℓ Pt .ct r₀.ct) ((compilePureAuxExpr M c).eval ρ) Blct)
    (hn : SrcOK K decT hw0 enc A Wd
      ({ fSort := fSortSM ℓ Pt, opMacro := smOpMacro ℓ Pt C Dh encPt encT lam, sampMacro := smpMac, queryMacro := qMac } :
        PureAuxBundle (SmSrcSig ℓ Pt) (atomicSig ℓ Pt) (fig8SmOpsShallow ℓ Pt) FOps I₁ (withAtomicSmp I) (.prod IdKey IdKey))
      (SrcInv (fSortSM ℓ Pt) (toDenSM ℓ Pt) R) n (SrcPost (fSortSM ℓ Pt) (toDenSM ℓ Pt) R S) Bb)
    (hs : SrcOK K decT hw0 enc A Wd
      ({ fSort := fSortSM ℓ Pt, opMacro := smOpMacro ℓ Pt C Dh encPt encT lam, sampMacro := smpMac, queryMacro := qMac } :
        PureAuxBundle (SmSrcSig ℓ Pt) (atomicSig ℓ Pt) (fig8SmOpsShallow ℓ Pt) FOps I₁ (withAtomicSmp I) (.prod IdKey IdKey))
      (SrcInv (fSortSM ℓ Pt) (toDenSM ℓ Pt) (fun aux ρs' => R aux (envTl ρs') ∧ ∃ r₀ ∈ (stOf (envTl ρs')).trans, envHd ρs' = recEnc r₀))
      someB (SrcPost (fSortSM ℓ Pt) (toDenSM ℓ Pt)
        (fun aux ρs' => R aux (envTl ρs') ∧ ∃ r₀ ∈ (stOf (envTl ρs')).trans, envHd ρs' = recEnc r₀)
        (fun aux ρs' v => S aux (envTl ρs') v)) Bb) :
    SrcOK K decT hw0 enc A Wd
      ({ fSort := fSortSM ℓ Pt, opMacro := smOpMacro ℓ Pt C Dh encPt encT lam, sampMacro := smpMac, queryMacro := qMac } :
        PureAuxBundle (SmSrcSig ℓ Pt) (atomicSig ℓ Pt) (fig8SmOpsShallow ℓ Pt) FOps I₁ (withAtomicSmp I) (.prod IdKey IdKey))
      (SrcInv (fSortSM ℓ Pt) (toDenSM ℓ Pt) R) (.caseOpt (mInTransitE Kc s qParty c) n someB)
      (SrcPost (fSortSM ℓ Pt) (toDenSM ℓ Pt) R S) (M_len * (BptEq + Blct) + Bb) := by
  let M : PureAuxBundle (SmSrcSig ℓ Pt) (atomicSig ℓ Pt) (fig8SmOpsShallow ℓ Pt) FOps I₁ (withAtomicSmp I) (.prod IdKey IdKey) :=
    { fSort := fSortSM ℓ Pt, opMacro := smOpMacro ℓ Pt C Dh encPt encT lam, sampMacro := smpMac, queryMacro := qMac }
  refine .lifted ?_
  let pairT : Ty (SmSrcSig ℓ Pt) := .prod mirrorTy (.prod .bool (.base .ct))
  let pairE : Expr (fig8SmOpsShallow ℓ Pt) Γ pairT := .pair s (.pair qParty c)
  let eqE : Expr (fig8SmOpsShallow ℓ Pt) (recTy :: pairT :: Γ) .bool :=
    .op (O := fig8SmOpsShallow ℓ Pt) SMOp.eqCt (.pair (recCt (O' := fig8SmOpsShallow ℓ Pt) .v0) (.snd (.snd .v1)))
  let predE : Expr (fig8SmOpsShallow ℓ Pt) (recTy :: pairT :: Γ) .bool := .and (boolEq (posSender (recPos .v0)) (.fst (.snd .v1))) eqE
  have hqEqE : qFree STbl (inlOpsE (inlOpsE (compilePureAuxExpr M eqE))) = false := by
    simp only [eqE, compilePureAuxExpr, M, smOpMacro, ReductionDsl.PureAuxMacroLift.callPureMacroAux, inlOpsE, qFree]
    rw [qFree_inl2_renameM, qFree_smEqCt, Bool.and_false]
  have hqPred : qFree STbl (inlOpsE (inlOpsE (compilePureAuxExpr M predE))) = false := by
    simp only [predE, compilePureAuxExpr, inlOpsE, qFree, hqEqE, Bool.and_false]
  have hqFind : qFree STbl (inlOpsE (inlOpsE (compilePureAuxExpr M (.findB Kc (mTrans (.fst .v0)) predE)))) = false := by
    simp only [compilePureAuxExpr, inlOpsE, qFree, hqPred, Bool.and_false]
  have hqInT : qFree STbl (inlOpsE (inlOpsE (compilePureAuxExpr M (mInTransitE Kc s qParty c)))) = false := by
    simp only [mInTransitE, compilePureAuxExpr, inlOpsE, qFree]; exact Bool.and_eq_false_iff.mpr (Or.inr hqFind)
  have hqPair : LiftQFree (W := W) C K Dh encPt encT decT lam (compilePureAuxExpr M pairE) := by
    simp only [LiftQFree, liftReX, pairE, compilePureAuxExpr, inlOpsE, qFree]
    rw [show qFree _ (inlOpsE (inlOpsE (compilePureAuxExpr M s))) = true from hqs,
      show qFree _ (inlOpsE (inlOpsE (compilePureAuxExpr M qParty))) = true from hqp,
      show qFree _ (inlOpsE (inlOpsE (compilePureAuxExpr M c))) = true from hqc]; rfl
  have hPair : SessOK w enc A Wd (SrcInv (fSortSM ℓ Pt) (toDenSM ℓ Pt) R) (LReE (compilePureAuxExpr M pairE))
      (fun ρ (v : (mapTy (fSortSM ℓ Pt) mirrorTy).denote × (Bool × (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote)) =>
        ∃ aux ρs, ρ = mapEnvAux (fSortSM ℓ Pt) (toDenSM ℓ Pt) aux ρs ∧ R aux ρs ∧
        v.1 = toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) mirrorTy (mirrorEnc (stOf ρs)) ∧ v.2.2 = (compilePureAuxExpr M c).eval ρ) 0 :=
    Fig8LiftReSOK.SessOK.liftRe_ret _ hqPair
      (fun ρ ⟨aux, ρs, heq, hR⟩ _ => by subst heq; have h0 := hS aux ρs hR; exact ⟨h0.2.1, h0.2.2.2.1, h0.2.2.2.2.2.1⟩)
      (fun ρ ⟨aux, ρs, heq, hR⟩ _ => by subst heq; exact ⟨aux, ρs, rfl, hR, (hS aux ρs hR).1, rfl⟩)
      (fun ρ ⟨aux, ρs, heq, hR⟩ _ => by
        subst heq; have h0 := hS aux ρs hR
        change exprWork _ (compilePureAuxExpr M s) _ + (exprWork _ (compilePureAuxExpr M qParty) _ + exprWork _ (compilePureAuxExpr M c) _) ≤ 0
        rw [h0.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2.2.1])
  let Ppred : Env (mapCtx (fSortSM ℓ Pt) (.prod IdKey IdKey) (recTy :: pairT :: Γ)) → Prop := fun ρ =>
    ∃ aux ρs r₀, envTl (envTl ρ) = mapEnvAux (fSortSM ℓ Pt) (toDenSM ℓ Pt) aux ρs ∧ R aux ρs ∧
      r₀ ∈ (stOf ρs).trans ∧ envHd ρ = toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) recTy (recEnc r₀) ∧
      (envHd (envTl ρ)).2.2 = (compilePureAuxExpr M c).eval (envTl (envTl ρ))
  have hBool : SessOK w enc A Wd Ppred (LReE (compilePureAuxExpr M (boolEq (posSender (recPos .v0)) (.fst (.snd .v1))))) (fun _ _ => True) 0 :=
    Fig8LiftReSOK.SessOK.liftRe_ret _ rfl
      (fun _ _ _ => ⟨trivial, by dsimp only [boolEq, posSender, recPos, Expr.v0, Expr.v1, compilePureAuxExpr, exprFitsW]; exact ite_self True |>.mpr trivial⟩)
      (fun _ _ _ => trivial) (fun _ _ _ => by simp [boolEq, posSender, recPos, Expr.v0, Expr.v1, compilePureAuxExpr, exprWork])
  have hPairCt : SessOK w enc A Wd Ppred (LReE (compilePureAuxExpr M (.pair (recCt (O' := fig8SmOpsShallow ℓ Pt) .v0) (.snd (.snd .v1)))))
      (fun _ p => LctEqOK hw0 Wd p.1 p.2 Blct) 0 :=
    Fig8LiftReSOK.SessOK.liftRe_ret _ rfl (fun _ _ _ => by simp [recCt, Expr.v0, Expr.v1, compilePureAuxExpr, exprFitsW])
      (fun ρ ⟨aux, ρs, r₀, heq, hR, hmem, hhd, hc2⟩ _ => by
        rcases ρ with _ | ⟨r, _ | ⟨pr, rest⟩⟩; change rest = _ at heq; change r = _ at hhd; change pr.2.2 = _ at hc2
        have h1 : r.2.2 = toDenSM ℓ Pt .ct r₀.ct := by rw [hhd]; rfl
        have h2 : pr.2.2 = (compilePureAuxExpr M c).eval (mapEnvAux (fSortSM ℓ Pt) (toDenSM ℓ Pt) aux ρs) := by rw [hc2, heq]; rfl
        change LctEqOK hw0 Wd r.2.2 pr.2.2 Blct; rw [h1, h2]; exact (hS aux ρs hR).2.2.2.2.2.2.2.2.2 r₀ hmem)
      (fun _ _ _ => by simp [recCt, Expr.v0, Expr.v1, compilePureAuxExpr, exprWork])
  have hEqE : SessOK w enc A Wd Ppred (LReE (compilePureAuxExpr M eqE)) (fun _ _ => True) (BptEq + Blct) := by
    change SessOK w enc A Wd Ppred (LReE (.letE _ _)) _ _
    rw [liftReE_letE_neg (hq := hqEqE)]
    exact (SessOK.bind (Qb := fun _ _ => True) hPairCt
      ((sessOK_liftReE_callPureMacroAux (A := A) (Wd := Wd) (enc := enc) (P := fun p => LctEqOK hw0 Wd p.1 p.2 Blct)
        (fSortSM ℓ Pt) (.prod IdKey IdKey) (recTy :: pairT :: Γ) (smEqCtExpr ℓ Pt C Dh encPt encT lam)
        (sessOK_liftReE_smEqCtExpr (A := A) (Wd := Wd) (enc := enc) (Blct := Blct) hPtEq)).conseq
        (fun _ h => h.2) (fun _ _ _ _ => trivial) le_rfl)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
  have hPredBase : SessOK w enc A Wd Ppred (LReE (compilePureAuxExpr M predE)) (fun _ _ => True) (BptEq + Blct) := by
    change SessOK w enc A Wd Ppred (LReE (.and _ _)) _ _
    rw [liftReE_and_neg (hq := hqPred)]
    have hAndRet : SessOK w enc A Wd (fun _ : Env (.bool :: .bool :: mapCtx (fSortSM ℓ Pt) (.prod IdKey IdKey) (recTy :: pairT :: Γ)) => True)
        (.ret (.and (.var (.succ .zero)) (.var .zero))) (fun _ _ => True) 0 :=
      SessOK.ret A Wd (fun _ _ _ => by simp [exprFitsW]) (fun _ _ _ => trivial) (fun _ _ _ => by simp [exprWork])
    exact (SessOK.bind (Qb := fun _ _ => True) hBool (SessOK.bind (Qb := fun _ _ => True)
      ((sessOK_wk1_gen (b := .bool) hEqE).conseq (fun _ h => h.1) (fun _ _ _ _ => trivial) le_rfl)
      (hAndRet.conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl))).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  let transE : Expr (fig8SmOpsShallow ℓ Pt) (pairT :: Γ) (.list recTy) := mTrans (.fst .v0)
  have hList : SessOK w enc A Wd
      (fun ρ : Env (.prod (mapTy (fSortSM ℓ Pt) mirrorTy) (.prod .bool (fig8CtT (ℓ := ℓ) (Pt := Pt))) :: mapCtx (fSortSM ℓ Pt) (.prod IdKey IdKey) Γ) =>
        ∃ aux ρs, envTl ρ = mapEnvAux (fSortSM ℓ Pt) (toDenSM ℓ Pt) aux ρs ∧ R aux ρs ∧
        (envHd ρ).1 = toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) mirrorTy (mirrorEnc (stOf ρs)) ∧ (envHd ρ).2.2 = (compilePureAuxExpr M c).eval (envTl ρ))
      (LReE (compilePureAuxExpr M transE))
      (fun ρ l => ∃ aux ρs, envTl ρ = mapEnvAux (fSortSM ℓ Pt) (toDenSM ℓ Pt) aux ρs ∧ R aux ρs ∧
        l = (stOf ρs).trans.map (fun r₀ => toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) recTy (recEnc r₀)) ∧ (envHd ρ).2.2 = (compilePureAuxExpr M c).eval (envTl ρ)) 0 :=
    Fig8LiftReSOK.SessOK.liftRe_ret (compilePureAuxExpr M transE) rfl
      (fun _ _ _ => by simp [transE, mTrans, Expr.v0, compilePureAuxExpr, exprFitsW])
      (fun ρ ⟨aux, ρs, heq, hR, hst, hc2⟩ _ => by
        cases ρ with | cons pr rest =>
          refine ⟨aux, ρs, heq, hR, ?_, hc2⟩; change pr.1.2.2.2.2.2.2.1 = _; change pr.1 = _ at hst
          rw [hst]; simp [mirrorEnc, CryptoGames.SM.gsEnc, toVal, List.map_map, Function.comp_def])
      (fun _ _ _ => by simp [transE, mTrans, Expr.v0, compilePureAuxExpr, exprWork])
  have hFind : SessOK w enc A Wd
      (fun ρ : Env (.list (mapTy (fSortSM ℓ Pt) recTy) :: .prod (mapTy (fSortSM ℓ Pt) mirrorTy) (.prod .bool (fig8CtT (ℓ := ℓ) (Pt := Pt))) ::
          mapCtx (fSortSM ℓ Pt) (.prod IdKey IdKey) Γ) =>
        ∃ aux ρs, envTl (envTl ρ) = mapEnvAux (fSortSM ℓ Pt) (toDenSM ℓ Pt) aux ρs ∧ R aux ρs ∧
        envHd ρ = (stOf ρs).trans.map (fun r₀ => toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) recTy (recEnc r₀)) ∧
        (envHd (envTl ρ)).2.2 = (compilePureAuxExpr M c).eval (envTl (envTl ρ)))
      (.findM Kc (.var .zero) ((LReE (compilePureAuxExpr M predE)).renameM (liftRen (fun _ v => .succ v))))
      (fun ρ y => ∀ r, y = some r → ∃ aux ρs r₀, envTl (envTl ρ) = mapEnvAux (fSortSM ℓ Pt) (toDenSM ℓ Pt) aux ρs ∧ R aux ρs ∧
        r₀ ∈ (stOf ρs).trans ∧ r = toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) recTy (recEnc r₀))
      (M_len * (BptEq + Blct)) :=
    (SessOK.findM (w := w) (A := A) (W := Wd) (enc := enc) Kc M_len (.var .zero) _ (Bl := 0) (Bp := BptEq + Blct)
      (ElemOK := fun (ρ : Env (.list (mapTy (fSortSM ℓ Pt) recTy) :: .prod (mapTy (fSortSM ℓ Pt) mirrorTy) (.prod .bool (fig8CtT (ℓ := ℓ) (Pt := Pt))) ::
          mapCtx (fSortSM ℓ Pt) (.prod IdKey IdKey) Γ)) r => ∃ aux ρs r₀, envTl (envTl ρ) = mapEnvAux (fSortSM ℓ Pt) (toDenSM ℓ Pt) aux ρs ∧ R aux ρs ∧
        r₀ ∈ (stOf ρs).trans ∧ r = toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) recTy (recEnc r₀) ∧
        (envHd (envTl ρ)).2.2 = (compilePureAuxExpr M c).eval (envTl (envTl ρ))) hKc
      (fun ρ ⟨aux, ρs, heq, hR, hhd, hc2⟩ _ => by
        refine ⟨by simp [exprFitsW], by simp [exprWork], ?_, ?_⟩
        · cases ρ with | cons l _ =>
            change (l.take Kc).length ≤ M_len; change l = _ at hhd; rw [hhd, List.length_take, List.length_map]
            simpa only [List.length_take] using (hS aux ρs hR).2.2.2.2.2.2.2.2.1
        · intro r hr; cases ρ with | cons l _ =>
            change r ∈ l.take Kc at hr; change l = _ at hhd; rw [hhd] at hr
            obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hr)
            exact ⟨aux, ρs, r₀, heq, hR, hr₀, rfl, hc2⟩)
      ((sessOK_renameM_drop2_gen (b := .list (mapTy (fSortSM ℓ Pt) (recTy : Ty (SmSrcSig ℓ Pt)))) hPredBase).conseq
        (fun ρ' h => by rcases ρ' with _ | ⟨r, _ | ⟨l, _ | ⟨pr, rest⟩⟩⟩; exact h.2) (fun _ _ _ _ => trivial) le_rfl)).conseq
      (fun _ h => h) (fun _ _ _ hy r hr => by obtain ⟨aux, ρs, r₀, h1, h2, h3, h4, _⟩ := hy r hr; exact ⟨aux, ρs, r₀, h1, h2, h3, h4⟩) (Nat.zero_add _).le
  have hInT : SessOK w enc A Wd (SrcInv (fSortSM ℓ Pt) (toDenSM ℓ Pt) R) (LReE (compilePureAuxExpr M (mInTransitE Kc s qParty c)))
      (fun ρ y => ∀ r, y = some r → ∃ aux ρs r₀, ρ = mapEnvAux (fSortSM ℓ Pt) (toDenSM ℓ Pt) aux ρs ∧ R aux ρs ∧
        r₀ ∈ (stOf ρs).trans ∧ r = toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) recTy (recEnc r₀)) (M_len * (BptEq + Blct)) := by
    change SessOK w enc A Wd _ (LReE (.letE (compilePureAuxExpr M pairE) (compilePureAuxExpr M (.findB Kc transE predE)))) _ _
    rw [(liftReE_letE_neg (compilePureAuxExpr M pairE) (compilePureAuxExpr M (.findB Kc transE predE)) hqInT).trans
      (congrArg (Comp.bind _) (liftReE_findB_neg Kc (compilePureAuxExpr M transE) (compilePureAuxExpr M predE) hqFind))]
    exact (SessOK.bind hPair (SessOK.bind (hList.conseq (fun _ h => h.2) (fun _ _ _ h => h) le_rfl)
      (hFind.conseq (fun _ h => h.2) (fun _ _ _ h => h) le_rfl))).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hsW : SessOK w enc A Wd
      (fun ρ' : Env (mapTy (fSortSM ℓ Pt) (recTy : Ty (SmSrcSig ℓ Pt)) :: .opt (mapTy (fSortSM ℓ Pt) (recTy : Ty (SmSrcSig ℓ Pt))) ::
          mapCtx (fSortSM ℓ Pt) (.prod IdKey IdKey) Γ) =>
        ∃ aux ρs r₀, envTl (envTl ρ') = mapEnvAux (fSortSM ℓ Pt) (toDenSM ℓ Pt) aux ρs ∧ R aux ρs ∧
          r₀ ∈ (stOf ρs).trans ∧ envHd ρ' = toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) (recTy : Ty (SmSrcSig ℓ Pt)) (recEnc r₀))
      ((LReC (compilePureAuxComp M someB)).renameM (liftRen (fun ⦃_⦄ v => .succ v)))
      (fun ρ' y => SrcPost (fSortSM ℓ Pt) (toDenSM ℓ Pt) R S (envTl (envTl ρ')) y) Bb :=
    (sessOK_renameM_drop2_gen (b := .opt (mapTy (fSortSM ℓ Pt) (recTy : Ty (SmSrcSig ℓ Pt)))) hs.sessOK).conseq
      (fun ρ' ⟨aux, ρs, r₀, heq, hR, hmem, hhd⟩ => by
        rcases ρ' with _ | ⟨r, _ | ⟨o, rest⟩⟩; change rest = _ at heq; change r = _ at hhd
        exact ⟨aux, .cons (recEnc r₀) ρs, by rw [hhd, heq]; rfl, hR, r₀, hmem, rfl⟩)
      (fun ρ' y _ ⟨aux', ρs', v, h1, hR', hv, hS'⟩ => by
        rcases ρ' with _ | ⟨r, _ | ⟨o, rest⟩⟩; cases ρs' with | cons _ ρs'' => exact ⟨aux', ρs'', v, congrArg envTl h1, hR'.1, hv, hS'⟩) le_rfl
  change SessOK w enc A Wd _ (LReC (.caseOpt (compilePureAuxExpr M (mInTransitE Kc s qParty c)) (compilePureAuxComp M n) (compilePureAuxComp M someB))) _ _
  rw [liftReC_caseOpt_neg (compilePureAuxExpr M (mInTransitE Kc s qParty c)) (compilePureAuxComp M n) (compilePureAuxComp M someB) hqInT]
  exact (SessOK.bind hInT ((SessOK.caseOpt (w := w) (A := A) (W := Wd) (enc := enc) (e := (.var .zero)) (Be := 0) (Bbody := Bb)
    (Qa := fun ρ r => ∃ aux ρs r₀, envTl ρ = mapEnvAux (fSortSM ℓ Pt) (toDenSM ℓ Pt) aux ρs ∧ R aux ρs ∧
      r₀ ∈ (stOf ρs).trans ∧ r = toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) recTy (recEnc r₀))
    (fun ρ h _ => ⟨by simp [exprFitsW], by simp [exprWork], fun r hr => by cases ρ; exact h.2 r hr⟩)
    ((sessOK_wk1_gen (b := .opt (mapTy (fSortSM ℓ Pt) (recTy : Ty (SmSrcSig ℓ Pt)))) hn.sessOK).conseq (fun _ h => h.1.1) (fun _ _ _ h => h) le_rfl)
    (hsW.conseq (fun _ h => h.2) (fun _ _ _ h => h) le_rfl)).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le)).conseq
    (fun _ h => h) (fun _ _ _ h => h) le_rfl

end MainProofs

end Computational.Proofs.WordRAM.Session.ChallSimEqCt
