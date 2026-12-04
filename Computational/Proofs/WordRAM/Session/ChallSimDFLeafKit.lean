/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.ChallSimDFHandlerSrcOK  -- proof-setup: allow-public-import LeafKit and LiftQFree appear in exported theorems
public import Computational.Proofs.SessionCostedFig8.BundlesCompilers  -- proof-setup: allow-public-import smDFPureAuxBundle and smOpMacro appear in exported theorems

/-!
# Concrete `LeafKit` for `smDFPureAuxBundle` (C8B-QC)

**Not trusted.** Instantiates `ChallSimDFHandlerSrcOK.LeafKit` at
`M := BundlesCompilers.smDFPureAuxBundle ℓ Pt C Dh encPt encT lam`, `toDen := toDenSM ℓ Pt`:

* `liftQFree_compilePureAuxExpr`: generic. If every operator macro of a `PureAuxBundle` into
  `atomicFig8Ops` is `LiftQFree`, then so is every compiled expression `compilePureAuxExpr M e`.
* `smOpMacro_liftQFree`: every `smOpMacro o` is `LiftQFree`.
* `liftQFree_smDF`: the two combined. This is the first conjunct of `SrcLeaf` for
  `smDFPureAuxBundle`, for every source expression.
* `smDFLeafKit idOf OpOK hOp`: the `LeafKit`, with `AuxOK := (· = (idOf .A, idOf .B))` and `hOpE`
  from `BundlesCompilers.smOpMacro_eval`. `OpOK`/`hOp` are parameters.
* `smDFLeafKit_auxOK`: the `AuxOK` witness holds at the challenger's aux `(idOf .A, idOf .B)`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey IdentityKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec)
open ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var atomicFig8Ops atomicSessionOps atomicSig
  fig8SmIfaceDF)

namespace Computational.Proofs.WordRAM.Session.ChallSimDFLeafKit

open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (LiftQFree liftReX)
open Computational.Proofs.WordRAM.Session.ChallSimDFHandlerSrcOK (LeafKit SrcLeaf)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle compilePureAuxExpr)
open Computational.Proofs.ReductionDsl.MacroLift (toVal)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl qFree)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork ExprOps exprWork_le_cost_on)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (exprFitsW)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Session.Fig8Compile (inlOpsE sessBaseIface sessReSampFn
  withAtomicSmp)
open Computational.Proofs.WordRAM.Session.PureAuxExprTransfer (srcFitsW)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (smDFPureAuxBundle smOpMacro
  smOpMacro_eval fig8SmOpsShallow)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fSortSM toDenSM)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.SM (SMOp)

/-! ## 1. Generic: `LiftQFree` of compiled expressions -/

section Generic

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

/-- `qFree` of the doubly-`inlOpsE`-lifted expression is invariant under renaming. -/
theorem qFree_inl2_renameM {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) T') :
    ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
      {t : Ty (atomicSig ℓ Pt)} (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t),
      qFree tbl (inlOpsE (inlOpsE (Expr.renameM ξ e))) = qFree tbl (inlOpsE (inlOpsE e)) := by
  intro Γ Δ ξ t e
  induction e generalizing Δ with
  | op o a ih =>
      simp only [Expr.renameM, inlOpsE, qFree]
      exact congrArg (fun z => (!(tbl (Sum.inl (Sum.inl o))).isSome && z)) (ih ξ)
  | _ => simp only [Expr.renameM, inlOpsE, qFree, *]

/-- Every operator occurring in `e` satisfies `p` (structural, mirroring `qFree`). -/
@[expose] def opsAll {S : Sig} {O : Ops S} (p : O.Op → Bool) :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .op o a => p o && opsAll p a
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => opsAll p a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => opsAll p a && opsAll p b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => opsAll p a && opsAll p b && opsAll p c

/-- **Generic, op-filtered**: if every operator macro admitted by `p` is `LiftQFree`, so is every
compiled expression all of whose operators satisfy `p`. -/
theorem liftQFree_compilePureAuxExpr_of {S₁ : Sig} {O₁ : Ops S₁} {ι : Type} {T : OracleSpec ι}
    {I₁ : Iface S₁ T} {I₂ : Iface (atomicSig ℓ Pt) T} {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ I₂ auxT)
    (p : O₁.Op → Bool)
    (hM : ∀ o, p o = true → LiftQFree (W := W) C K Dh encPt encT decT lam (M.opMacro o)) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t), opsAll p e = true →
      LiftQFree (W := W) C K Dh encPt encT decT lam (compilePureAuxExpr M e) := by
  intro Γ t e he
  simp only [LiftQFree, liftReX] at hM ⊢
  induction e with
  | op o a iha =>
      simp only [opsAll, Bool.and_eq_true] at he
      exact Bool.and_eq_true_iff.2
        ⟨iha he.2, (qFree_inl2_renameM _ _ (M.opMacro o)).trans (hM o he.1)⟩
  | _ => simp_all [opsAll, compilePureAuxExpr, inlOpsE, qFree]

theorem exprOps_of_opsAll_false {S : Sig} {O : Ops S} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), opsAll (fun _ => false) e = true →
      ExprOps (fun _ => False) e := by
  intro Γ t e he
  induction e with
  | op o a _ => simp [opsAll] at he
  | _ => simp_all [opsAll, ExprOps]

theorem exprWork_eq_zero_of_opsAll {S : Sig} {O : Ops S}
    {opX : (o : O.Op) → (O.dom o).denote → ℕ}
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (he : opsAll (fun _ => false) e = true)
    (ρ : Env Γ) : exprWork opX e ρ ≤ 0 := by
  simpa using exprWork_le_cost_on (opX := opX) (P := fun _ => False) (cOp := 0)
    (fun _ h => h.elim) e (exprOps_of_opsAll_false e he) ρ

theorem exprWork_eq_zero_of_opFree {S : Sig} {O : Ops S}
    (opX : (o : O.Op) → (O.dom o).denote → ℕ)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (he : opsAll (fun _ => false) e = true)
    (ρ : Env Γ) : exprWork opX e ρ = 0 :=
  Nat.eq_zero_of_le_zero (exprWork_eq_zero_of_opsAll e he ρ)

theorem opsAll_mono {S : Sig} {O : Ops S} {p q : O.Op → Bool}
    (hpq : ∀ o, p o = true → q o = true) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), opsAll p e = true → opsAll q e = true := by
  intro Γ t e
  induction e with
  | op o a iha => intro h; simp only [opsAll, Bool.and_eq_true] at h ⊢; exact ⟨hpq o h.1, iha h.2⟩
  | _ => intro h; simp_all [opsAll]

theorem opsAll_of_opFree {S : Sig} {O : Ops S} (p : O.Op → Bool)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (he : opsAll (fun _ => false) e = true) :
    opsAll p e = true :=
  opsAll_mono (fun _ h => by cases h) e he

end Generic

/-! ## 2. `smOpMacro` is `LiftQFree`; the concrete `LeafKit` -/

section SmDF

variable {ℓ w : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {ιW : Type} {W : OracleSpec ιW}

/-- `SMOp`s whose macro is tabled-op free: all but `eqCt` (whose `optPtEqExpr` uses the
tabled group op `.ptEq`). -/
@[expose] def smLiftQFreeOp : SMOp → Bool
  | .eqCt => false
  | _ => true

omit [SampleableType Pt] in
/-- Every `smOpMacro o` with `o ≠ .eqCt` is tabled-op free after lifting. -/
theorem smOpMacro_liftQFree (o : SMOp) (ho : smLiftQFreeOp o = true) :
    LiftQFree (W := W) C K Dh encPt encT decT lam (smOpMacro ℓ Pt C Dh encPt encT lam o) := by
  cases o
  case eqCt => cases ho
  all_goals rfl

/-- `LiftQFree` of every compiled `smDFPureAuxBundle` expression avoiding `eqCt`. -/
theorem liftQFree_smDF {Γ : List (Ty _)} {t : Ty _}
    (e : Expr (fig8SmOpsShallow ℓ Pt) Γ t) (he : opsAll smLiftQFreeOp e = true) :
    LiftQFree (W := W) C K Dh encPt encT decT lam
      (compilePureAuxExpr (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam) e) :=
  liftQFree_compilePureAuxExpr_of _ smLiftQFreeOp (smOpMacro_liftQFree (W := W)) e he

variable (w) in
/-- The concrete `LeafKit` for `smDFPureAuxBundle` / `toDenSM`. `AuxOK` pins the auxiliary
value to the challenger's identity pair; `hOpE` is `BundlesCompilers.smOpMacro_eval`. The fit
side (`OpOK`, `hOp`) is a parameter. -/
@[expose] def smDFLeafKit
    (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
    (idOf : Party → IdentityKey)
    (OpOK : IdentityKey × IdentityKey → (o : SMOp) →
      ((fig8SmOpsShallow ℓ Pt).dom o).denote → Prop)
    (hOp : ∀ aux o x, OpOK aux o x →
      exprFitsW w enc (smOpMacro ℓ Pt C Dh encPt encT lam o)
        (.cons (toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((fig8SmOpsShallow ℓ Pt).dom o) x)
          (.cons aux .nil))) :
    LeafKit (I := withAtomicSmp (fig8SmIfaceDF ℓ Pt)) w enc
      (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam) (toDenSM ℓ Pt) where
  AuxOK := (· = (idOf .A, idOf .B))
  OpOK := OpOK
  hOpE := by
    rintro _ rfl o x
    exact smOpMacro_eval (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) (idOf := idOf) o x
  hOp := hOp

/-- Any operator-free expression in `fig8SmOpsShallow` is a zero-work `SrcLeaf` at `smDFLeafKit`. -/
theorem srcLeaf_noOps [BitCodec Pt] {hw0 : 0 < w}
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt _ C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
        (sessReSampFn ℓ Pt _ C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0))}
    (idOf : Party → IdentityKey)
    (OpOK : IdentityKey × IdentityKey → (o : SMOp) →
      ((fig8SmOpsShallow ℓ Pt).dom o).denote → Prop)
    (hOp : ∀ aux o x, OpOK aux o x →
      exprFitsW w enc (smOpMacro ℓ Pt C Dh encPt encT lam o)
        (.cons (toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((fig8SmOpsShallow ℓ Pt).dom o) x)
          (.cons aux .nil)))
    {Γ : List (Ty _)} {t : Ty _}
    {R : (Ty.prod (.base .idKey) (.base .idKey) : Ty (atomicSig ℓ Pt)).denote → Env Γ → Prop}
    (e : Expr (fig8SmOpsShallow ℓ Pt) Γ t) (he : opsAll (fun _ => false) e = true)
    (hA : ∀ aux ρs, R aux ρs → aux = (idOf .A, idOf .B))
    (hF : ∀ aux ρs, R aux ρs → srcFitsW w (OpOK aux) e ρs) :
    SrcLeaf K decT hw0 Wd
      (smDFLeafKit (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) w enc
        idOf OpOK hOp) R e 0 :=
  ⟨liftQFree_smDF e (opsAll_of_opFree _ e he),
    fun aux ρs h => ⟨hA aux ρs h, hF aux ρs h, exprWork_eq_zero_of_opsAll e he ρs⟩⟩

end SmDF

end Computational.Proofs.WordRAM.Session.ChallSimDFLeafKit
