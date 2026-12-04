/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.LiftReTabledSOK  -- proof-setup: allow-public-import SessOK, liftReE, and LiftReTabledSOK helpers appear in exported signatures
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.NatRange

/-!
# Abstract Shape & Dynamic-Work Walker for `liftReE` (`LiftReExprSOK`)

**Not trusted.** Provides a structural, non-deterministic-answer-safe `SessOK` walker for arbitrary
`Expr (atomicFig8Ops …) Γ t` lowered through `liftReE` (`reSampC ∘ dropSamplePtC ∘ liftE ∘ inlOpsE`),
handling **both** untabled (`atomicPureOps`) and tabled (`atomicPtEncOps`, `atomicSymOps`,
`atomicGroupOps`) operations without relying on deterministic `O.eval` equations for tabled ops.

* `LiftOpHooks` (`opShp`, `pureIo`, `opW`) and `LiftOpHooks.Sound`: completely parametric in the
  interface `I`, answer predicate `A`, and dynamic site weights `Wd` (supporting byte-length `min`
  gates on `.bytesEq`/`.pbytesEq` and per-tag query weights on tabled ops).
* `aExprL w H ε e` & `aWorkL w H ε e`: computes the output `Shp t`, safety obligation `Prop`, and
  branch-`max` / list-bounded `dynX` upper bound over `ε : AEnv Γ`.
* `liftReE_sound`: if `(aExprL w H ε e).2` holds, then
  `SessOK w enc A Wd (fun ρ => EnvSat enc ε ρ) (liftReE … e) (fun _ y => Sat enc t (aExprL w H ε e).1 y) (aWorkL w H ε e)`.
* `mkFig8OpHooks` / `mkFig8OpHooks_sound`: one-line instantiation from `sessPureHooks ℓ Pt` (untabled
  pure ops) and arbitrary per-op shape bounds on tabled `ptEnc`/`sym`/`grp` answers (e.g.
  `ofCapAndNat capPrim capNat`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (AtomicPureOp Comp Env Expr Iface Ops Sig Ty Var atomicFig8Ops atomicPureOps
  atomicSessionOps atomicSig foldML liftRen)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.LiftReExprSOK

open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork foldrX loopX)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed guardQ liftC liftE qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (OpQTbl.none' OpQTbl.sum fig8Tbl fsTbl sessTbl
  sessTblL)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (foldML_append_single)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  opFitsK wireEval)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv Caps EnvSat OpHooks Sat Shp addMul_mono
  envSat_cons envSat_get foldr_idx le_addMul le_max_left le_max_right le_refl le_trans loopShp
  sat_max_left sat_max_right sat_mono valFitsW_of_sat)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC inlOpsC inlOpsE isSamplePt
  noSamp ptStbl sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (liftReC_ret_of_qFree liftReX
  SessOK.mapM)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl envHd_cons envTl_cons)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE)
open Computational.Proofs.WordRAM.Session.LiftReTabledSOK (liftRe_rename_aux
  sessTblL_postE_props)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (ofCapAndNat sessPureHooks
  sessPureHooks_sound)

/-! ## 1. Syntactic `qFree` & `sessTblL` Classification for `atomicFig8Ops` -/

section TblClass

/-- Whether an `atomicFig8Ops` operator is lowered to a query by `sessTblL` (`false` on
`atomicPureOps`, `true` on `atomicPtEncOps` / `atomicSymOps` / `atomicGroupOps`). -/
@[expose] def isFig8TblOp {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op → Bool
  | .inl (.inl _) => false
  | _ => true

/-- Pure `Bool` predicate: `true` iff `e` contains no tabled (`ptEnc`/`sym`/`grp`) operator. -/
@[expose] def exprFig8QFree {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} : {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
    Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .op o a => !(isFig8TblOp o) && exprFig8QFree a
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => exprFig8QFree a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => exprFig8QFree a && exprFig8QFree b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => exprFig8QFree a && exprFig8QFree b && exprFig8QFree c

@[simp] theorem sessTblL_isSome_fig8 {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ιW : Type} (W : OracleSpec ιW)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) :
    (sessTblL ℓ Pt W C K Dh encPt encT decT lam (.inl (.inl o))).isSome = isFig8TblOp o := by
  rcases o with ((_ | (pe | s)) | g)
  · rfl
  · cases pe; rfl
  · rfl
  · rfl

@[simp] theorem qFree_liftReX_eq {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ιW : Type} (W : OracleSpec ιW)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t),
      qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
        (liftReX C K Dh encPt encT decT lam e) = exprFig8QFree e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op o a => by
    change (!(sessTblL ℓ Pt W C K Dh encPt encT decT lam (.inl (.inl o))).isSome &&
        qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
          (liftReX C K Dh encPt encT decT lam a)) =
      (!isFig8TblOp o && exprFig8QFree a)
    rw [sessTblL_isSome_fig8, qFree_liftReX_eq W C K Dh encPt encT decT lam a]
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => qFree_liftReX_eq W C K Dh encPt encT decT lam a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
    change (qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
          (liftReX C K Dh encPt encT decT lam a) &&
        qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
          (liftReX C K Dh encPt encT decT lam b)) =
      (exprFig8QFree a && exprFig8QFree b)
    rw [qFree_liftReX_eq W C K Dh encPt encT decT lam a,
      qFree_liftReX_eq W C K Dh encPt encT decT lam b]
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => by
    change (qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
          (liftReX C K Dh encPt encT decT lam a) &&
        qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
          (liftReX C K Dh encPt encT decT lam b) &&
        qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
          (liftReX C K Dh encPt encT decT lam c)) =
      (exprFig8QFree a && exprFig8QFree b && exprFig8QFree c)
    rw [qFree_liftReX_eq W C K Dh encPt encT decT lam a,
      qFree_liftReX_eq W C K Dh encPt encT decT lam b,
      qFree_liftReX_eq W C K Dh encPt encT decT lam c]

/-- For any `atomicFig8Ops` op lowered by `sessTblL`, evaluating `postE` at `.cons y (.cons x ρ)`
depends only on `(y, x)` (it is `rfl`-equal to `postE []`). -/
theorem sessTblL_postE_eval_eq {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op)
    (h : (sessTblL ℓ Pt W C K Dh encPt encT decT lam (.inl (.inl o))).isSome = true)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (y : (((sessTblL ℓ Pt W C K Dh encPt encT decT lam (.inl (.inl o))).get h).raw).denote)
    (x : ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o).denote) (ρ : Env Γ) :
    (((sessTblL ℓ Pt W C K Dh encPt encT decT lam (.inl (.inl o))).get h).postE Γ).eval
        (.cons y (.cons x ρ)) =
      (((sessTblL ℓ Pt W C K Dh encPt encT decT lam (.inl (.inl o))).get h).postE []).eval
        (.cons y (.cons x .nil)) := by
  rcases o with ((_ | (pe | s)) | g)
  · simp [sessTblL, sessTbl, fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none'] at h
  · cases pe; rfl
  · rfl
  · rfl

end TblClass

/-! ## 2. Shape Helper & `loopOkE` -/

section LoopHelpers

private theorem addMul_sub_of_le {S : Sig} :
    ∀ (t : Ty S) (a b : Shp t) (n : ℕ), Shp.Le t b a →
      Shp.addMul t a n (Shp.sub t b a) = a
  | .base _, a, b, n, h => by
    simp only [Shp.Le, Shp.sub, Shp.addMul] at h ⊢
    exact Prod.ext (by simp [Nat.sub_eq_zero_of_le h.1]) (by simp [Nat.sub_eq_zero_of_le h.2])
  | .unit, (), (), _, _ => rfl
  | .bool, (), (), _, _ => rfl
  | .nat, a, b, n, h => by
    simp only [Shp.Le, Shp.sub, Shp.addMul] at h ⊢
    simp [Nat.sub_eq_zero_of_le h]
  | .opt t, a, b, n, h => addMul_sub_of_le t a b n h
  | .prod t u, a, b, n, h =>
    Prod.ext (addMul_sub_of_le t a.1 b.1 n h.1) (addMul_sub_of_le u a.2 b.2 n h.2)
  | .sum t u, a, b, n, h =>
    Prod.ext (addMul_sub_of_le t a.1 b.1 n h.1) (addMul_sub_of_le u a.2 b.2 n h.2)
  | .list t, a, b, n, h => by
    refine Prod.ext ?_ (addMul_sub_of_le t a.2 b.2 n h.2)
    simp only [Shp.Le, Shp.sub, Shp.addMul] at h ⊢
    simp [Nat.sub_eq_zero_of_le h.1]
  | .tbl t, a, b, n, h => addMul_sub_of_le t a b n h

/-- Loop obligation for `foldrB`: either a post-fixpoint `B(inv) ≤ inv` (giving `out = inv`),
or the bounded growth rule `∀ j < m, B(inv + j·δ) ≤ inv + (j+1)·δ` plus `B(out).2` so `dynX` can
evaluate `aWorkL` uniformly at `out`. -/
@[expose] def loopOkE {S : Sig} (u : Ty S) (B : Shp u → Shp u × Prop) (z : Shp u) (m : ℕ) : Prop :=
  let inv := Shp.max u z (B z).1
  let δ := Shp.sub u (B inv).1 inv
  ((B inv).2 ∧ Shp.Le u (B inv).1 inv) ∨
    ((B (loopShp u B z m)).2 ∧ ∀ j, j < m →
      (B (Shp.addMul u inv j δ)).2 ∧
        Shp.Le u (B (Shp.addMul u inv j δ)).1 (Shp.addMul u inv (j + 1) δ))

theorem loop_familyE {S : Sig} (u : Ty S) (B : Shp u → Shp u × Prop) (z : Shp u) (m : ℕ)
    (h : loopOkE u B z m) :
    ∃ (sh : ℕ → Shp u),
      Shp.Le u z (sh 0) ∧
      (∀ j, j < m → (B (sh j)).2 ∧ Shp.Le u (B (sh j)).1 (sh (j + 1))) ∧
      (∀ j, j ≤ m → Shp.Le u (sh j) (loopShp u B z m)) ∧
      (B (loopShp u B z m)).2 := by
  rcases h with ⟨hb, hle⟩ | ⟨hout, hj⟩
  · have heq : loopShp u B z m = Shp.max u z (B z).1 :=
      addMul_sub_of_le u (Shp.max u z (B z).1) (B (Shp.max u z (B z).1)).1 m hle
    exact ⟨fun _ => Shp.max u z (B z).1, le_max_left u _ _,
      fun _ _ => ⟨hb, hle⟩, fun _ _ => le_addMul u _ _ _, by rw [heq]; exact hb⟩
  · exact ⟨fun j => Shp.addMul u (Shp.max u z (B z).1) j
        (Shp.sub u (B (Shp.max u z (B z).1)).1 (Shp.max u z (B z).1)),
      le_trans u _ _ _ (le_max_left u _ _) (le_addMul u _ _ _),
      hj, fun j hj' => addMul_mono u _ _ j m hj', hout⟩

end LoopHelpers

/-! ## 3. `LiftOpHooks` & Soundness -/

/-- Shape, untabled `ioW`, and dynamic-weight hooks for `atomicFig8Ops` expressions.
Independent of the target interface `I`, answer predicate `A`, and `SiteD` weights so `aExprL`
and `aWorkL` are shared across every `I`. -/
structure LiftOpHooks (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (lam : Pt) where
  opShp : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
    Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) →
    Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).cod o)
  pureIo : (p : AtomicPureOp) → Shp ((atomicPureOps ℓ Pt).dom p) → ℕ
  opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
    Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ

/-- Soundness of `LiftOpHooks` against an encoding `enc`, answer predicate `A`, and dynamic site
weights `Wd` (no deterministic `O.eval` assumption is placed on tabled ops!). -/
structure LiftOpHooks.Sound {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    (Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    (H : LiftOpHooks ℓ Pt C Dh encPt encT lam) : Prop where
  pure_sound : ∀ (p : AtomicPureOp) (s : Shp ((atomicPureOps ℓ Pt).dom p))
      (x : ((atomicPureOps ℓ Pt).dom p).denote),
      Sat enc _ s x →
      Sat enc _ (H.opShp (.inl (.inl p)) s) ((atomicPureOps ℓ Pt).eval p x) ∧
        (atomicPureOps ℓ Pt).ioW p x ≤ H.pureIo p s
  pure_wt : ∀ (p : AtomicPureOp) (s : Shp ((atomicPureOps ℓ Pt).dom p))
      (x : ((atomicPureOps ℓ Pt).dom p).denote),
      Sat enc _ s x → ValFitsW w enc _ x →
      Wd.f (.inl (.inl (.inl (.inl p)))) x ≤ H.opW (.inl (.inl p)) s
  tbl_wt : ∀ (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op)
      (h : (sessTblL ℓ Pt W C K Dh encPt encT decT lam (.inl (.inl o))).isSome = true)
      (s : Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o))
      (x : ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o).denote),
      Sat enc _ s x → ValFitsW w enc _ x →
      Wd.q (.inl ⟨.inl (.inl o), h⟩) x ≤ H.opW o s
  tbl_ans : ∀ (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op)
      (h : (sessTblL ℓ Pt W C K Dh encPt encT decT lam (.inl (.inl o))).isSome = true)
      (s : Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o))
      (x : ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o).denote),
      Sat enc _ s x → ValFitsW w enc _ x →
      ∀ y, A (.inl ⟨.inl (.inl o), h⟩) x y →
        ValFitsW w enc _ y ∧
          Sat enc _ (H.opShp o s)
            ((((sessTblL ℓ Pt W C K Dh encPt encT decT lam (.inl (.inl o))).get h).postE []).eval
              (.cons y (.cons x .nil)))

/-! ## 4. Abstract Evaluator `aExprL` & Dynamic-Work Bound `aWorkL` -/

section Walk

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {lam : Pt}

/-- Operator obligation: checks `Caps` and `Fits` on untabled pure ops (`atomicPureOps`),
and is trivial (`True`) on tabled ops (whose answer fits are enforced by `tbl_ans`). -/
@[expose] def opObl (w : ℕ) (H : LiftOpHooks ℓ Pt C Dh encPt encT lam) :
    (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
    Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → Prop
  | .inl (.inl p), s => Caps w _ (H.opShp (.inl (.inl p)) s) ∧
      Fits w (opFitsK * w * (H.pureIo p s + 1))
  | _, _ => True

/-- Abstract evaluator on `Expr (atomicFig8Ops …) Γ t`: output shape and obligation. Matches
`NatRange.aExpr` on every pure node; omits `pureIo`/`Caps` on tabled `.op` (whose answer fit is
enforced directly by `tbl_ans`), and uses `loopOkE` on `foldrB`. -/
@[expose] def aExprL (w : ℕ) (H : LiftOpHooks ℓ Pt C Dh encPt encT lam) :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
    AEnv Γ → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t → Shp t × Prop
  | _, _, ε, .var v => (ε.get v, True)
  | _, _, _, .unit => ((), True)
  | _, _, _, .bool _ => ((), True)
  | _, _, _, .nat n => ((show Shp .nat from n), Fits w n)
  | _, _, ε, .add a b =>
    let ra := aExprL w H ε a; let rb := aExprL w H ε b
    ((show Shp .nat from (show ℕ from ra.1) + (show ℕ from rb.1)),
      ra.2 ∧ rb.2 ∧ Fits w ((show ℕ from ra.1) + (show ℕ from rb.1)))
  | _, _, ε, .sub a b =>
    let ra := aExprL w H ε a; let rb := aExprL w H ε b
    (ra.1, ra.2 ∧ rb.2)
  | _, _, ε, .mulK k a =>
    let ra := aExprL w H ε a
    ((show Shp .nat from k * (show ℕ from ra.1)),
      Fits w k ∧ ra.2 ∧ Fits w (k * (show ℕ from ra.1)))
  | _, _, ε, .divK k a => let ra := aExprL w H ε a; (ra.1, Fits w k ∧ ra.2)
  | _, _, ε, .modK k a => let ra := aExprL w H ε a; (ra.1, Fits w k ∧ ra.2)
  | _, _, ε, .lt a b => ((), (aExprL w H ε a).2 ∧ (aExprL w H ε b).2)
  | _, _, ε, .eqN a b => ((), (aExprL w H ε a).2 ∧ (aExprL w H ε b).2)
  | _, _, ε, .not a => ((), (aExprL w H ε a).2)
  | _, _, ε, .and a b => ((), (aExprL w H ε a).2 ∧ (aExprL w H ε b).2)
  | _, t, ε, .ite c a b =>
    let ra := aExprL w H ε a; let rb := aExprL w H ε b
    (Shp.max t ra.1 rb.1, (aExprL w H ε c).2 ∧ ra.2 ∧ rb.2)
  | _, _, ε, .pair a b =>
    let ra := aExprL w H ε a; let rb := aExprL w H ε b
    ((ra.1, rb.1), ra.2 ∧ rb.2)
  | _, _, ε, .fst a => let ra := aExprL w H ε a; (ra.1.1, ra.2)
  | _, _, ε, .snd a => let ra := aExprL w H ε a; (ra.1.2, ra.2)
  | _, .sum _ u, ε, .inl a => let ra := aExprL w H ε a; ((ra.1, Shp.zero u), ra.2)
  | _, .sum t _, ε, .inr a => let ra := aExprL w H ε a; ((Shp.zero t, ra.1), ra.2)
  | _, .opt t, _, .none => (Shp.zero t, True)
  | _, _, ε, .some a => let ra := aExprL w H ε a; (ra.1, ra.2)
  | _, u, ε, .caseOpt (t := t) e n s =>
    let re := aExprL w H ε e
    let rn := aExprL w H ε n; let rs := aExprL w H (.cons (show Shp t from re.1) ε) s
    (Shp.max u rn.1 rs.1, re.2 ∧ rn.2 ∧ rs.2)
  | _, v, ε, .caseSum e l r =>
    let re := aExprL w H ε e
    let rl := aExprL w H (.cons re.1.1 ε) l; let rr := aExprL w H (.cons re.1.2 ε) r
    (Shp.max v rl.1 rr.1, re.2 ∧ rl.2 ∧ rr.2)
  | _, _, ε, .letE e b =>
    let re := aExprL w H ε e; let rb := aExprL w H (.cons re.1 ε) b
    (rb.1, re.2 ∧ rb.2)
  | _, _, ε, .op o a =>
    let ra := aExprL w H ε a
    (H.opShp o ra.1, ra.2 ∧ opObl w H o ra.1)
  | _, .list t, _, .nil => (((0 : ℕ), Shp.zero t), True)
  | _, .list t, ε, .cons x l =>
    let rx := aExprL w H ε x; let rl := aExprL w H ε l
    ((rl.1.1 + 1, Shp.max t rx.1 rl.1.2), rx.2 ∧ rl.2 ∧ Fits w (rl.1.1 + 1))
  | _, _, ε, .len l => let rl := aExprL w H ε l; ((show Shp .nat from rl.1.1), rl.2)
  | _, _, ε, .take n l =>
    let rn := aExprL w H ε n; let rl := aExprL w H ε l
    ((min (show ℕ from rn.1) rl.1.1, rl.1.2), rn.2 ∧ rl.2)
  | _, .list t, ε, .appendL K a b =>
    let ra := aExprL w H ε a; let rb := aExprL w H ε b
    ((min K (ra.1.1 + rb.1.1), Shp.max t ra.1.2 rb.1.2), Fits w K ∧ ra.2 ∧ rb.2)
  | _, _, ε, .findB K l p =>
    let rl := aExprL w H ε l
    (rl.1.2, Fits w K ∧ rl.2 ∧ (aExprL w H (.cons rl.1.2 ε) p).2)
  | _, _, ε, .anyB K l p =>
    let rl := aExprL w H ε l
    ((), Fits w K ∧ rl.2 ∧ (aExprL w H (.cons rl.1.2 ε) p).2)
  | _, _, ε, .mapB K l f =>
    let rl := aExprL w H ε l; let rf := aExprL w H (.cons rl.1.2 ε) f
    ((min K rl.1.1, rf.1), Fits w K ∧ rl.2 ∧ rf.2)
  | _, u, ε, .foldrB K l z f =>
    let rl := aExprL w H ε l; let rz := aExprL w H ε z
    let B := fun s => aExprL w H (.cons rl.1.2 (.cons s ε)) f
    (loopShp u B rz.1 (min K rl.1.1),
      Fits w K ∧ rl.2 ∧ rz.2 ∧ loopOkE u B rz.1 (min K rl.1.1))
  | _, _, ε, .tconst a => let ra := aExprL w H ε a; (ra.1, ra.2)
  | _, _, ε, .tget m i => let rm := aExprL w H ε m; (rm.1, rm.2 ∧ (aExprL w H ε i).2)
  | _, .tbl t, ε, .tset m i a =>
    let rm := aExprL w H ε m; let ra := aExprL w H ε a
    (Shp.max t rm.1 ra.1, rm.2 ∧ (aExprL w H ε i).2 ∧ ra.2)

/-- Shape-indexed dynamic-work upper bound for `liftReE … e`. Uses `max` on `ite`/`caseOpt`/
`caseSum`, `min K rl.1.1` on `findB`/`anyB`/`mapB`, and `min K rl.1.1` (if `qFree`) vs `K`
(if non-`qFree`) on `foldrB`. -/
@[expose] def aWorkL (w : ℕ) (H : LiftOpHooks ℓ Pt C Dh encPt encT lam) :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
    AEnv Γ → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t → ℕ
  | _, _, _, .var _ | _, _, _, .unit | _, _, _, .bool _ | _, _, _, .nat _
  | _, _, _, .none | _, _, _, .nil => 0
  | _, _, ε, .mulK _ a | _, _, ε, .divK _ a | _, _, ε, .modK _ a | _, _, ε, .not a
  | _, _, ε, .fst a | _, _, ε, .snd a | _, _, ε, .inl a | _, _, ε, .inr a
  | _, _, ε, .some a | _, _, ε, .len a | _, _, ε, .tconst a => aWorkL w H ε a
  | _, _, ε, .add a b | _, _, ε, .sub a b | _, _, ε, .lt a b | _, _, ε, .eqN a b
  | _, _, ε, .and a b | _, _, ε, .pair a b | _, _, ε, .cons a b | _, _, ε, .take a b
  | _, _, ε, .appendL _ a b | _, _, ε, .tget a b => aWorkL w H ε a + aWorkL w H ε b
  | _, _, ε, .ite c a b => aWorkL w H ε c + max (aWorkL w H ε a) (aWorkL w H ε b)
  | _, _, ε, .caseOpt (t := t) e n s =>
    let re := aExprL w H ε e
    aWorkL w H ε e + max (aWorkL w H ε n) (aWorkL w H (.cons (show Shp t from re.1) ε) s)
  | _, _, ε, .caseSum e l r =>
    let re := aExprL w H ε e
    aWorkL w H ε e + max (aWorkL w H (.cons re.1.1 ε) l) (aWorkL w H (.cons re.1.2 ε) r)
  | _, _, ε, .letE e b =>
    let re := aExprL w H ε e
    aWorkL w H ε e + aWorkL w H (.cons re.1 ε) b
  | _, _, ε, .op o a =>
    let ra := aExprL w H ε a
    aWorkL w H ε a + H.opW o ra.1
  | _, _, ε, .findB K l p =>
    let rl := aExprL w H ε l
    aWorkL w H ε l + min K rl.1.1 * aWorkL w H (.cons rl.1.2 ε) p
  | _, _, ε, .anyB K l p =>
    let rl := aExprL w H ε l
    aWorkL w H ε l + min K rl.1.1 * aWorkL w H (.cons rl.1.2 ε) p
  | _, _, ε, .mapB K l f =>
    let rl := aExprL w H ε l
    aWorkL w H ε l + min K rl.1.1 * aWorkL w H (.cons rl.1.2 ε) f
  | _, u, ε, .foldrB K l z f =>
    let rl := aExprL w H ε l; let rz := aExprL w H ε z
    let B := fun s => aExprL w H (.cons rl.1.2 (.cons s ε)) f
    let out := loopShp u B rz.1 (min K rl.1.1)
    let mult := if exprFig8QFree l && exprFig8QFree z && exprFig8QFree f then min K rl.1.1 else K
    aWorkL w H ε l + aWorkL w H ε z + mult * aWorkL w H (.cons rl.1.2 (.cons out ε)) f
  | _, _, ε, .tset m i a => aWorkL w H ε m + aWorkL w H ε i + aWorkL w H ε a

end Walk

/-! ## 5. Soundness of `aExprL` / `aWorkL` on Tabled-Op-Free Expressions -/

section QFreeSound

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

private theorem sum_map_le_const {α : Type} (c : ℕ) (xs : List α) (f : α → ℕ)
    (h : ∀ x ∈ xs, f x ≤ c) : (xs.map f).sum ≤ xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h1 := h x List.mem_cons_self
    have h2 := ih fun y hy => h y (List.mem_cons_of_mem x hy)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

private theorem loopX_le {α : Type} (Kc M c : ℕ) (xs : List α) (f : α → ℕ)
    (hlen : (xs.take Kc).length ≤ M) (h : ∀ x ∈ xs.take Kc, f x ≤ c) :
    loopX Kc xs f ≤ M * c :=
  (sum_map_le_const c (xs.take Kc) f h).trans (Nat.mul_le_mul_right c hlen)

private theorem foldrX_le {α β : Type} (f : α → β → β) (g : α → β → ℕ)
    (Q : α → Prop) (P : ℕ → β → Prop) (m c : ℕ) (z : β)
    (h0 : P 0 z)
    (hs : ∀ j x b, j < m → Q x → P j b → P (j + 1) (f x b))
    (hg : ∀ j x b, j < m → Q x → P j b → g x b ≤ c) :
    ∀ (ys : List α), (∀ y ∈ ys, Q y) → ys.length ≤ m → foldrX f g ys z ≤ ys.length * c
  | [], _, _ => by simp [foldrX]
  | y :: ys, hq, hl => by
    have hys : ys.length < m := hl
    have hq' : ∀ u ∈ ys, Q u := fun u hu => hq u (List.mem_cons_of_mem y hu)
    have hpy : P ys.length (ys.foldr f z) :=
      foldr_idx P Q f m z h0 hs ys hq' (Nat.le_of_lt hys)
    have hgy : g y (ys.foldr f z) ≤ c := hg ys.length y _ hys (hq y List.mem_cons_self) hpy
    have hrec : foldrX f g ys z ≤ ys.length * c :=
      foldrX_le f g Q P m c z h0 hs hg ys hq' (Nat.le_of_lt hys)
    simp only [foldrX, List.length_cons, Nat.succ_mul]
    omega

private theorem bool_and_true {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true :=
  Bool.and_eq_true_iff.mp h

set_option maxHeartbeats 800000 in
/-- Joint soundness (`exprFitsW`, `Sat`, and `exprWork ≤ aWorkL`) for any `qFree`
`atomicFig8Ops` expression embedded via `liftReX`. -/
theorem aExprL_qFree_sound (H : LiftOpHooks ℓ Pt C Dh encPt encT lam)
    (hH : H.Sound I hw0 enc A Wd) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t),
      exprFig8QFree e = true → ∀ (ε : AEnv Γ) (ρ : Env Γ),
      EnvSat enc ε ρ → EnvFitsW w enc ρ → (aExprL w H ε e).2 →
      exprFitsW w enc (liftReX C K Dh encPt encT decT lam e) ρ ∧
        Sat enc t (aExprL w H ε e).1 ((liftReX C K Dh encPt encT decT lam e).eval ρ) ∧
        exprWork Wd.f (liftReX C K Dh encPt encT decT lam e) ρ ≤ aWorkL w H ε e := by
  intro Γ t e
  induction e with
  | var v =>
    intro _ ε ρ hρ _ _
    exact ⟨trivial, envSat_get enc ε ρ v hρ, Nat.zero_le _⟩
  | unit => intro _ _ _ _ _ _; exact ⟨trivial, trivial, Nat.zero_le _⟩
  | bool _ => intro _ _ _ _ _ _; exact ⟨trivial, trivial, Nat.zero_le _⟩
  | nat n => intro _ _ _ _ _ hok; exact ⟨hok, Nat.le_refl n, Nat.zero_le _⟩
  | none => intro _ _ _ _ _ _; exact ⟨trivial, trivial, Nat.zero_le _⟩
  | nil =>
    intro _ _ _ _ _ _
    exact ⟨trivial, ⟨Nat.zero_le _, fun _ h => absurd h List.not_mem_nil⟩, Nat.zero_le _⟩
  | add a b iha ihb =>
    intro hq ε ρ hρ hfit hok
    have ⟨hqa, hqb⟩ := bool_and_true hq
    obtain ⟨fa, sa, wa⟩ := iha hqa ε ρ hρ hfit hok.1
    obtain ⟨fb, sb, wb⟩ := ihb hqb ε ρ hρ hfit hok.2.1
    have hle : (liftReX C K Dh encPt encT decT lam a).eval ρ +
        (liftReX C K Dh encPt encT decT lam b).eval ρ ≤
        (show ℕ from (aExprL w H ε a).1) + (show ℕ from (aExprL w H ε b).1) :=
      Nat.add_le_add sa sb
    exact ⟨⟨fa, fb, Nat.lt_of_le_of_lt hle hok.2.2⟩, hle, Nat.add_le_add wa wb⟩
  | sub a b iha ihb =>
    intro hq ε ρ hρ hfit hok
    have ⟨hqa, hqb⟩ := bool_and_true hq
    obtain ⟨fa, sa, wa⟩ := iha hqa ε ρ hρ hfit hok.1
    obtain ⟨fb, _, wb⟩ := ihb hqb ε ρ hρ hfit hok.2
    exact ⟨⟨fa, fb⟩, Nat.le_trans (Nat.sub_le _ _) sa, Nat.add_le_add wa wb⟩
  | mulK k a iha =>
    intro hq ε ρ hρ hfit hok
    obtain ⟨fa, sa, wa⟩ := iha hq ε ρ hρ hfit hok.2.1
    have hle : k * (liftReX C K Dh encPt encT decT lam a).eval ρ ≤
        k * (show ℕ from (aExprL w H ε a).1) := Nat.mul_le_mul_left k sa
    exact ⟨⟨hok.1, fa, Nat.lt_of_le_of_lt hle hok.2.2⟩, hle, wa⟩
  | divK k a iha =>
    intro hq ε ρ hρ hfit hok
    obtain ⟨fa, sa, wa⟩ := iha hq ε ρ hρ hfit hok.2
    exact ⟨⟨hok.1, fa⟩, Nat.le_trans (Nat.div_le_self _ _) sa, wa⟩
  | modK k a iha =>
    intro hq ε ρ hρ hfit hok
    obtain ⟨fa, sa, wa⟩ := iha hq ε ρ hρ hfit hok.2
    exact ⟨⟨hok.1, fa⟩, Nat.le_trans (Nat.mod_le _ _) sa, wa⟩
  | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb =>
    intro hq ε ρ hρ hfit hok
    have ⟨hqa, hqb⟩ := bool_and_true hq
    obtain ⟨fa, _, wa⟩ := iha hqa ε ρ hρ hfit hok.1
    obtain ⟨fb, _, wb⟩ := ihb hqb ε ρ hρ hfit hok.2
    exact ⟨⟨fa, fb⟩, trivial, Nat.add_le_add wa wb⟩
  | not a iha =>
    intro hq ε ρ hρ hfit hok
    obtain ⟨fa, _, wa⟩ := iha hq ε ρ hρ hfit hok
    exact ⟨fa, trivial, wa⟩
  | ite c a b ihc iha ihb =>
    intro hq ε ρ hρ hfit hok
    have ⟨hqca, hqb⟩ := bool_and_true hq
    have ⟨hqc, hqa⟩ := bool_and_true hqca
    obtain ⟨fc, _, wc⟩ := ihc hqc ε ρ hρ hfit hok.1
    obtain ⟨fa, sa, wa⟩ := iha hqa ε ρ hρ hfit hok.2.1
    obtain ⟨fb, sb, wb⟩ := ihb hqb ε ρ hρ hfit hok.2.2
    refine ⟨⟨fc, ?_⟩, ?_, Nat.add_le_add wc (max_le_max wa wb)⟩
    · split <;> assumption
    · dsimp only [liftReX, inlOpsE, Expr.eval]
      split
      · exact sat_max_left enc _ _ _ _ sa
      · exact sat_max_right enc _ _ _ _ sb
  | pair a b iha ihb =>
    intro hq ε ρ hρ hfit hok
    have ⟨hqa, hqb⟩ := bool_and_true hq
    obtain ⟨fa, sa, wa⟩ := iha hqa ε ρ hρ hfit hok.1
    obtain ⟨fb, sb, wb⟩ := ihb hqb ε ρ hρ hfit hok.2
    exact ⟨⟨fa, fb⟩, ⟨sa, sb⟩, Nat.add_le_add wa wb⟩
  | fst a iha =>
    intro hq ε ρ hρ hfit hok
    obtain ⟨fa, sa, wa⟩ := iha hq ε ρ hρ hfit hok
    exact ⟨fa, sa.1, wa⟩
  | snd a iha =>
    intro hq ε ρ hρ hfit hok
    obtain ⟨fa, sa, wa⟩ := iha hq ε ρ hρ hfit hok
    exact ⟨fa, sa.2, wa⟩
  | inl a iha =>
    intro hq ε ρ hρ hfit hok
    obtain ⟨fa, sa, wa⟩ := iha hq ε ρ hρ hfit hok
    exact ⟨fa, sa, wa⟩
  | inr a iha =>
    intro hq ε ρ hρ hfit hok
    obtain ⟨fa, sa, wa⟩ := iha hq ε ρ hρ hfit hok
    exact ⟨fa, sa, wa⟩
  | some a iha =>
    intro hq ε ρ hρ hfit hok
    obtain ⟨fa, sa, wa⟩ := iha hq ε ρ hρ hfit hok
    exact ⟨fa, sa, wa⟩
  | caseOpt e n s ihe ihn ihs =>
    intro hq ε ρ hρ hfit hok
    have ⟨hqen, hqs⟩ := bool_and_true hq
    have ⟨hqe, hqn⟩ := bool_and_true hqen
    obtain ⟨fe, se, we⟩ := ihe hqe ε ρ hρ hfit hok.1
    have hve := exprFitsW_val w enc _ ρ hfit fe
    dsimp only [liftReX, inlOpsE, exprFitsW, Expr.eval, exprWork, aExprL, aWorkL]
    rcases hx : (liftReX C K Dh encPt encT decT lam e).eval ρ with _ | x
    · obtain ⟨fn, sn, wn⟩ := ihn hqn ε ρ hρ hfit hok.2.1
      exact ⟨⟨fe, fn⟩, sat_max_left enc _ _ _ _ sn,
        Nat.add_le_add we (wn.trans (le_max_left _ _))⟩
    · rw [hx] at se hve
      obtain ⟨fs, ss, ws⟩ := ihs hqs (.cons _ ε) (.cons x ρ) (envSat_cons enc se hρ)
        ⟨hve, hfit⟩ hok.2.2
      exact ⟨⟨fe, fs⟩, sat_max_right enc _ _ _ _ ss,
        Nat.add_le_add we (ws.trans (le_max_right _ _))⟩
  | caseSum e l r ihe ihl ihr =>
    intro hq ε ρ hρ hfit hok
    have ⟨hqel, hqr⟩ := bool_and_true hq
    have ⟨hqe, hql⟩ := bool_and_true hqel
    obtain ⟨fe, se, we⟩ := ihe hqe ε ρ hρ hfit hok.1
    have hve := exprFitsW_val w enc _ ρ hfit fe
    dsimp only [liftReX, inlOpsE, exprFitsW, Expr.eval, exprWork, aExprL, aWorkL]
    rcases hx : (liftReX C K Dh encPt encT decT lam e).eval ρ with x | x
    · rw [hx] at se hve
      obtain ⟨fl, sl, wl⟩ := ihl hql (.cons _ ε) (.cons x ρ) (envSat_cons enc se hρ)
        ⟨hve, hfit⟩ hok.2.1
      exact ⟨⟨fe, fl⟩, sat_max_left enc _ _ _ _ sl,
        Nat.add_le_add we (wl.trans (le_max_left _ _))⟩
    · rw [hx] at se hve
      obtain ⟨fr, sr, wr⟩ := ihr hqr (.cons _ ε) (.cons x ρ) (envSat_cons enc se hρ)
        ⟨hve, hfit⟩ hok.2.2
      exact ⟨⟨fe, fr⟩, sat_max_right enc _ _ _ _ sr,
        Nat.add_le_add we (wr.trans (le_max_right _ _))⟩
  | letE e b ihe ihb =>
    intro hq ε ρ hρ hfit hok
    have ⟨hqe, hqb⟩ := bool_and_true hq
    obtain ⟨fe, se, we⟩ := ihe hqe ε ρ hρ hfit hok.1
    have hve := exprFitsW_val w enc _ ρ hfit fe
    obtain ⟨fb, sb, wb⟩ := ihb hqb (.cons _ ε) (.cons _ ρ) (envSat_cons enc se hρ)
      ⟨hve, hfit⟩ hok.2
    exact ⟨⟨fe, fb⟩, sb, Nat.add_le_add we wb⟩
  | op o a iha =>
    intro hq ε ρ hρ hfit hok
    have ⟨hqo, hqa⟩ := bool_and_true hq
    rcases o with ((p | (_ | _)) | _)
    · obtain ⟨fa, sa, wa⟩ := iha hqa ε ρ hρ hfit hok.1
      have hva := exprFitsW_val w enc _ ρ hfit fa
      obtain ⟨so, hio⟩ := hH.pure_sound p _ _ sa
      have hwt := hH.pure_wt p _ _ sa hva
      refine ⟨⟨fa, valFitsW_of_sat enc w _ _ _ hok.2.1 so, ?_⟩, so, Nat.add_le_add wa hwt⟩
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.add_le_add_right hio 1)) hok.2.2
    · simp [isFig8TblOp] at hqo
    · simp [isFig8TblOp] at hqo
    · simp [isFig8TblOp] at hqo
  | cons x l ihx ihl =>
    intro hq ε ρ hρ hfit hok
    have ⟨hqx, hql⟩ := bool_and_true hq
    obtain ⟨fx, sx, wx⟩ := ihx hqx ε ρ hρ hfit hok.1
    obtain ⟨fl, sl, wl⟩ := ihl hql ε ρ hρ hfit hok.2.1
    refine ⟨⟨fx, fl, Nat.lt_of_le_of_lt (Nat.add_le_add_right sl.1 1) hok.2.2⟩,
      ⟨Nat.add_le_add_right sl.1 1, ?_⟩, Nat.add_le_add wx wl⟩
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact sat_max_left enc _ _ _ _ sx
    · exact sat_max_right enc _ _ _ _ (sl.2 y hy)
  | len l ihl =>
    intro hq ε ρ hρ hfit hok
    obtain ⟨fl, sl, wl⟩ := ihl hq ε ρ hρ hfit hok
    exact ⟨fl, sl.1, wl⟩
  | take n l ihn ihl =>
    intro hq ε ρ hρ hfit hok
    have ⟨hqn, hql⟩ := bool_and_true hq
    obtain ⟨fn, sn, wn⟩ := ihn hqn ε ρ hρ hfit hok.1
    obtain ⟨fl, sl, wl⟩ := ihl hql ε ρ hρ hfit hok.2
    refine ⟨⟨fn, fl⟩, ⟨?_, fun y hy => sl.2 y (List.mem_of_mem_take hy)⟩, Nat.add_le_add wn wl⟩
    simp only [liftReX, inlOpsE, Expr.eval, List.length_take]
    exact min_le_min sn sl.1
  | appendL Kc a b iha ihb =>
    intro hq ε ρ hρ hfit hok
    have ⟨hqa, hqb⟩ := bool_and_true hq
    obtain ⟨fa, sa, wa⟩ := iha hqa ε ρ hρ hfit hok.2.1
    obtain ⟨fb, sb, wb⟩ := ihb hqb ε ρ hρ hfit hok.2.2
    refine ⟨⟨hok.1, fa, fb⟩, ⟨?_, fun y hy => ?_⟩, Nat.add_le_add wa wb⟩
    · simp only [liftReX, inlOpsE, Expr.eval, List.length_take, List.length_append]
      exact min_le_min (Nat.le_refl Kc) (Nat.add_le_add sa.1 sb.1)
    · rcases List.mem_append.1 (List.mem_of_mem_take hy) with hy | hy
      · exact sat_max_left enc _ _ _ _ (sa.2 y hy)
      · exact sat_max_right enc _ _ _ _ (sb.2 y hy)
  | findB Kc l p ihl ihp =>
    intro hq ε ρ hρ hfit hok
    have ⟨hql, hqp⟩ := bool_and_true hq
    obtain ⟨fl, sl, wl⟩ := ihl hql ε ρ hρ hfit hok.2.1
    have hvl := exprFitsW_val w enc _ ρ hfit fl
    have hlen : ((liftReX C K Dh encPt encT decT lam l).eval ρ |>.take Kc).length ≤
        min Kc (aExprL w H ε l).1.1 := by
      simp only [List.length_take]; exact min_le_min (Nat.le_refl _) sl.1
    refine ⟨⟨hok.1, fl, fun x hx => (ihp hqp (.cons _ ε) (.cons x ρ)
        (envSat_cons enc (sl.2 x (List.mem_of_mem_take hx)) hρ)
        ⟨hvl.2 x (List.mem_of_mem_take hx), hfit⟩ hok.2.2).1⟩, ?_, ?_⟩
    · dsimp only [liftReX, inlOpsE, Expr.eval]
      rcases hf : (((liftReX C K Dh encPt encT decT lam l).eval ρ).take Kc).find?
          (fun x => (liftReX C K Dh encPt encT decT lam p).eval (.cons x ρ)) with _ | v
      · trivial
      · exact sl.2 v (List.mem_of_mem_take (List.mem_of_find?_eq_some hf))
    · exact Nat.add_le_add wl (loopX_le Kc _ _ _ _ hlen fun x hx =>
        (ihp hqp (.cons _ ε) (.cons x ρ)
          (envSat_cons enc (sl.2 x (List.mem_of_mem_take hx)) hρ)
          ⟨hvl.2 x (List.mem_of_mem_take hx), hfit⟩ hok.2.2).2.2)
  | anyB Kc l p ihl ihp =>
    intro hq ε ρ hρ hfit hok
    have ⟨hql, hqp⟩ := bool_and_true hq
    obtain ⟨fl, sl, wl⟩ := ihl hql ε ρ hρ hfit hok.2.1
    have hvl := exprFitsW_val w enc _ ρ hfit fl
    have hlen : ((liftReX C K Dh encPt encT decT lam l).eval ρ |>.take Kc).length ≤
        min Kc (aExprL w H ε l).1.1 := by
      simp only [List.length_take]; exact min_le_min (Nat.le_refl _) sl.1
    exact ⟨⟨hok.1, fl, fun x hx => (ihp hqp (.cons _ ε) (.cons x ρ)
        (envSat_cons enc (sl.2 x (List.mem_of_mem_take hx)) hρ)
        ⟨hvl.2 x (List.mem_of_mem_take hx), hfit⟩ hok.2.2).1⟩,
      trivial,
      Nat.add_le_add wl (loopX_le Kc _ _ _ _ hlen fun x hx =>
        (ihp hqp (.cons _ ε) (.cons x ρ)
          (envSat_cons enc (sl.2 x (List.mem_of_mem_take hx)) hρ)
          ⟨hvl.2 x (List.mem_of_mem_take hx), hfit⟩ hok.2.2).2.2)⟩
  | mapB Kc l f ihl ihf =>
    intro hq ε ρ hρ hfit hok
    have ⟨hql, hqf⟩ := bool_and_true hq
    obtain ⟨fl, sl, wl⟩ := ihl hql ε ρ hρ hfit hok.2.1
    have hvl := exprFitsW_val w enc _ ρ hfit fl
    have hlen : ((liftReX C K Dh encPt encT decT lam l).eval ρ |>.take Kc).length ≤
        min Kc (aExprL w H ε l).1.1 := by
      simp only [List.length_take]; exact min_le_min (Nat.le_refl _) sl.1
    refine ⟨⟨hok.1, fl, fun x hx => (ihf hqf (.cons _ ε) (.cons x ρ)
        (envSat_cons enc (sl.2 x (List.mem_of_mem_take hx)) hρ)
        ⟨hvl.2 x (List.mem_of_mem_take hx), hfit⟩ hok.2.2).1⟩, ⟨?_, ?_⟩, ?_⟩
    · simp only [liftReX, inlOpsE, Expr.eval, List.length_map, List.length_take]
      exact min_le_min (Nat.le_refl _) sl.1
    · intro y hy
      simp only [liftReX, inlOpsE, Expr.eval, List.mem_map] at hy
      rcases hy with ⟨x, hx, rfl⟩
      exact (ihf hqf (.cons _ ε) (.cons x ρ)
        (envSat_cons enc (sl.2 x (List.mem_of_mem_take hx)) hρ)
        ⟨hvl.2 x (List.mem_of_mem_take hx), hfit⟩ hok.2.2).2.1
    · exact Nat.add_le_add wl (loopX_le Kc _ _ _ _ hlen fun x hx =>
        (ihf hqf (.cons _ ε) (.cons x ρ)
          (envSat_cons enc (sl.2 x (List.mem_of_mem_take hx)) hρ)
          ⟨hvl.2 x (List.mem_of_mem_take hx), hfit⟩ hok.2.2).2.2)
  | foldrB Kc l z f ihl ihz ihf =>
    intro hq ε ρ hρ hfit hok
    have ⟨hqlz, hqf⟩ := bool_and_true hq
    have ⟨hql, hqz⟩ := bool_and_true hqlz
    obtain ⟨fl, sl, wl⟩ := ihl hql ε ρ hρ hfit hok.2.1
    obtain ⟨fz, sz, wz⟩ := ihz hqz ε ρ hρ hfit hok.2.2.1
    have hvl := exprFitsW_val w enc _ ρ hfit fl
    have hvz := exprFitsW_val w enc _ ρ hfit fz
    let rl := aExprL w H ε l
    let rz := aExprL w H ε z
    let m := min Kc rl.1.1
    let B := fun s => aExprL w H (.cons rl.1.2 (.cons s ε)) f
    let out := loopShp _ B rz.1 m
    obtain ⟨sh, hsh0, hshStep, hshOut, hBout⟩ := loop_familyE _ B rz.1 m hok.2.2.2
    let lx := liftReX C K Dh encPt encT decT lam l
    let zx := liftReX C K Dh encPt encT decT lam z
    let fx := liftReX C K Dh encPt encT decT lam f
    let lxs := (lx.eval ρ).take Kc
    have hlxsLen : lxs.length ≤ m := by
      simp only [lxs, List.length_take]; exact min_le_min (Nat.le_refl _) sl.1
    have hlxsQ : ∀ y ∈ lxs, Sat enc _ rl.1.2 y ∧ ValFitsW w enc _ y := fun y hy =>
      ⟨sl.2 y (List.mem_of_mem_take hy), hvl.2 y (List.mem_of_mem_take hy)⟩
    have hstep : ∀ j x acc, j < m → (Sat enc _ rl.1.2 x ∧ ValFitsW w enc _ x) →
        (Sat enc _ (sh j) acc ∧ ValFitsW w enc _ acc) →
        Sat enc _ (sh (j + 1)) (fx.eval (.cons x (.cons acc ρ))) ∧
          ValFitsW w enc _ (fx.eval (.cons x (.cons acc ρ))) := by
      intro j x acc hj ⟨hxs, hxf⟩ ⟨has, haf⟩
      have hb := hshStep j hj
      obtain ⟨ff, sf, _⟩ := ihf hqf (.cons rl.1.2 (.cons (sh j) ε)) (.cons x (.cons acc ρ))
        (envSat_cons enc hxs (envSat_cons enc has hρ)) ⟨hxf, haf, hfit⟩ hb.1
      exact ⟨sat_mono enc _ _ _ _ hb.2 sf,
        exprFitsW_val w enc fx (.cons x (.cons acc ρ)) ⟨hxf, haf, hfit⟩ ff⟩
    have hinv : ∀ ys : List _, (∀ y ∈ ys, Sat enc _ rl.1.2 y ∧ ValFitsW w enc _ y) →
        ys.length ≤ m →
        Sat enc _ (sh ys.length) (ys.foldr (fun y acc => fx.eval (.cons y (.cons acc ρ)))
          (zx.eval ρ)) ∧
          ValFitsW w enc _ (ys.foldr (fun y acc => fx.eval (.cons y (.cons acc ρ)))
            (zx.eval ρ)) :=
      fun ys hqys hlen => foldr_idx
        (fun j b => Sat enc _ (sh j) b ∧ ValFitsW w enc _ b)
        (fun y => Sat enc _ rl.1.2 y ∧ ValFitsW w enc _ y)
        (fun y acc => fx.eval (.cons y (.cons acc ρ))) m (zx.eval ρ)
        ⟨sat_mono enc _ _ _ _ hsh0 sz, hvz⟩ hstep ys hqys hlen
    have hstep_fits : ∀ (ys : List _) (x : _), (ys.length < m) →
        (∀ y ∈ ys, Sat enc _ rl.1.2 y ∧ ValFitsW w enc _ y) →
        (Sat enc _ rl.1.2 x ∧ ValFitsW w enc _ x) →
        exprFitsW w enc fx (.cons x (.cons (ys.foldr
          (fun y acc => fx.eval (.cons y (.cons acc ρ))) (zx.eval ρ)) ρ)) := by
      intro ys x hlen hqys ⟨hxs, hxf⟩
      have hsub := hinv ys hqys (Nat.le_of_lt hlen)
      have hb : (aExprL w H (.cons rl.1.2 (.cons (sh ys.length) ε)) f).2 := (hshStep _ hlen).1
      exact (ihf hqf (.cons rl.1.2 (.cons (sh ys.length) ε))
        (.cons x (.cons (ys.foldr (fun y acc => fx.eval (.cons y (.cons acc ρ))) (zx.eval ρ)) ρ))
        (envSat_cons enc hxs (envSat_cons enc hsub.1 hρ)) ⟨hxf, hsub.2, hfit⟩ hb).1
    have hfits : ∀ j x, lxs[j]? = some x →
        exprFitsW w enc fx (.cons x (.cons ((lxs.drop (j + 1)).foldr
          (fun y acc => fx.eval (.cons y (.cons acc ρ))) (zx.eval ρ)) ρ)) := by
      intro j x hget
      obtain ⟨hj, hx⟩ := List.getElem?_eq_some_iff.mp hget
      have hdropLen : (lxs.drop (j + 1)).length < m := by rw [List.length_drop]; omega
      exact hstep_fits (lxs.drop (j + 1)) x hdropLen
        (fun y hy => hlxsQ y (List.mem_of_mem_drop hy)) (hlxsQ x (hx ▸ List.getElem_mem hj))
    have hsat : Sat enc _ out (lxs.foldr (fun y acc => fx.eval (.cons y (.cons acc ρ)))
        (zx.eval ρ)) :=
      sat_mono enc _ _ _ _ (hshOut lxs.length hlxsLen) (hinv lxs hlxsQ hlxsLen).1
    have hfx : foldrX (fun y acc => fx.eval (.cons y (.cons acc ρ)))
        (fun y acc => exprWork Wd.f fx (.cons y (.cons acc ρ))) lxs (zx.eval ρ) ≤
        lxs.length * aWorkL w H (.cons rl.1.2 (.cons out ε)) f := by
      refine foldrX_le _ _ _ (fun j b => Sat enc _ (sh j) b ∧ ValFitsW w enc _ b) m _
        (zx.eval ρ) ⟨sat_mono enc _ _ _ _ hsh0 sz, hvz⟩ hstep ?_ lxs hlxsQ hlxsLen
      intro j y acc hj ⟨hys, hyf⟩ ⟨has, haf⟩
      have hasOut : Sat enc _ out acc := sat_mono enc _ _ _ _ (hshOut j (Nat.le_of_lt hj)) has
      exact (ihf hqf (.cons rl.1.2 (.cons out ε)) (.cons y (.cons acc ρ))
        (envSat_cons enc hys (envSat_cons enc hasOut hρ)) ⟨hyf, haf, hfit⟩ hBout).2.2
    have hmult : (if exprFig8QFree l && exprFig8QFree z && exprFig8QFree f then m else Kc) = m := by
      simp [hql, hqz, hqf]
    refine ⟨⟨hok.1, fl, fz, hfits⟩, hsat, ?_⟩
    dsimp only [liftReX, inlOpsE, exprWork, aWorkL]
    rw [hmult]
    exact Nat.add_le_add (Nat.add_le_add wl wz)
      (hfx.trans (Nat.mul_le_mul_right _ hlxsLen))
  | tconst a iha =>
    intro hq ε ρ hρ hfit hok
    obtain ⟨fa, sa, wa⟩ := iha hq ε ρ hρ hfit hok
    exact ⟨fa, fun _ => sa, wa⟩
  | tget m i ihm ihi =>
    intro hq ε ρ hρ hfit hok
    have ⟨hqm, hqi⟩ := bool_and_true hq
    obtain ⟨fm, sm, wm⟩ := ihm hqm ε ρ hρ hfit hok.1
    obtain ⟨fi, _, wi⟩ := ihi hqi ε ρ hρ hfit hok.2
    exact ⟨⟨fm, fi⟩, sm _, Nat.add_le_add wm wi⟩
  | tset m i a ihm ihi iha =>
    intro hq ε ρ hρ hfit hok
    have ⟨hqmi, hqa⟩ := bool_and_true hq
    have ⟨hqm, hqi⟩ := bool_and_true hqmi
    obtain ⟨fm, sm, wm⟩ := ihm hqm ε ρ hρ hfit hok.1
    obtain ⟨fi, _, wi⟩ := ihi hqi ε ρ hρ hfit hok.2.1
    obtain ⟨fa, sa, wa⟩ := iha hqa ε ρ hρ hfit hok.2.2
    refine ⟨⟨fm, fi, fa⟩, fun j => ?_, Nat.add_le_add (Nat.add_le_add wm wi) wa⟩
    dsimp only [liftReX, inlOpsE, Expr.eval]
    split
    · exact sat_max_right enc _ _ _ _ sa
    · exact sat_max_left enc _ _ _ _ (sm j)

/-- Lift a tabled-op-free expression directly into `SessOK` over `liftReE`. -/
theorem liftReE_sound_qFree (H : LiftOpHooks ℓ Pt C Dh encPt encT lam)
    (hH : H.Sound I hw0 enc A Wd) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t)
    (hq : exprFig8QFree e = true) (ε : AEnv Γ) (hok : (aExprL w H ε e).2) :
    SessOK w enc A Wd (fun ρ => EnvSat enc ε ρ)
      (liftReE C K Dh encPt encT decT lam I hw0 e)
      (fun _ y => Sat enc t (aExprL w H ε e).1 y) (aWorkL w H ε e) := by
  have hqf : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (liftReX C K Dh encPt encT decT lam e) = true := by rw [qFree_liftReX_eq]; exact hq
  rw [liftReE, liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 e hqf]
  exact SessOK.ret A Wd
    (fun ρ hρ hfit => (aExprL_qFree_sound H hH e hq ε ρ hρ hfit hok).1)
    (fun ρ hρ hfit => (aExprL_qFree_sound H hH e hq ε ρ hρ hfit hok).2.1)
    (fun ρ hρ hfit => (aExprL_qFree_sound H hH e hq ε ρ hρ hfit hok).2.2)

end QFreeSound

/-! ## 6. General `liftReE` `SessOK` Walker (Handles Tabled & Untabled Ops Uniformly) -/

section MainWalker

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

private theorem reSamp_drop_congr {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c₁ c₂ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (withOpQ (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I))) Γ t}
    (heq : c₁ = c₂) (h₁ : noSamp isSamplePt c₁ = true) :
    reSampC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0) (dropSamplePtC c₁ h₁) =
      reSampC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
        (dropSamplePtC c₂ (heq ▸ h₁)) := by
  subst heq; rfl

omit [BitCodec Pt] in
private theorem guardQ_eq_false {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t}
    {c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (withOpQ (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I))) Γ t}
    (hq : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) e = false) :
    guardQ (I' := withAtomicSmp (withOpQ (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)))
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) e c = c := by
  dsimp only [guardQ]; rw [hq]; rfl

private theorem liftReE_bind_un {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qa : Env Γ → a.denote → Prop} {Q : Env Γ → t.denote → Prop}
    {ca : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) Γ a}
    {Ba Bop : ℕ}
    (retE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (a :: Γ) t)
    (ha : SessOK w enc A Wd P ca Qa Ba)
    (hret : ∀ (ρ : Env Γ) (x : a.denote), P ρ → EnvFitsW w enc ρ → Qa ρ x → ValFitsW w enc a x →
      exprFitsW w enc retE (.cons x ρ) ∧ Q ρ (retE.eval (.cons x ρ)) ∧
        exprWork Wd.f retE (.cons x ρ) ≤ Bop) :
    SessOK w enc A Wd P (.bind ca (.ret retE)) Q (Ba + Bop) :=
  SessOK.bind ha (SessOK.ret A Wd
    (fun ρ' hp hρ' => by rcases ρ' with _ | ⟨x, ρ⟩; exact (hret ρ x hp.1 hρ'.2 hp.2 hρ'.1).1)
    (fun ρ' hp hρ' => by rcases ρ' with _ | ⟨x, ρ⟩; exact (hret ρ x hp.1 hρ'.2 hp.2 hρ'.1).2.1)
    (fun ρ' hp hρ' => by rcases ρ' with _ | ⟨x, ρ⟩; exact (hret ρ x hp.1 hρ'.2 hp.2 hρ'.1).2.2))

private theorem liftReE_bind_bin {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop}
    {Q : Env Γ → t.denote → Prop}
    {ca : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) Γ a}
    {cb : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) Γ b}
    {Ba Bb : ℕ}
    (retE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (b :: a :: Γ) t)
    (ha : SessOK w enc A Wd P ca Qa Ba) (hb : SessOK w enc A Wd P cb Qb Bb)
    (hret : ∀ (ρ : Env Γ) (x : a.denote) (y : b.denote),
      P ρ → EnvFitsW w enc ρ → Qa ρ x → Qb ρ y → ValFitsW w enc a x → ValFitsW w enc b y →
      exprFitsW w enc retE (.cons y (.cons x ρ)) ∧
        Q ρ (retE.eval (.cons y (.cons x ρ))) ∧
        exprWork Wd.f retE (.cons y (.cons x ρ)) = 0) :
    SessOK w enc A Wd P (.bind ca (.bind cb.wk1 (.ret retE))) Q (Ba + Bb) := by
  have hb' : SessOK w enc A Wd
      (fun ρ' : Env (a :: Γ) => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      cb.wk1 (fun ρ' y => Qb (envTl ρ') y) Bb :=
    (LiftReTabledSOK.SessOK.wk1 hb).conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl
  refine (SessOK.bind ha (SessOK.bind hb' (SessOK.ret A Wd (B := 0)
    (fun ρ'' hp hρ'' => by
      rcases ρ'' with _ | ⟨y, _ | ⟨x, ρ⟩⟩
      exact (hret ρ x y hp.1.1 hρ''.2.2 hp.1.2 hp.2 hρ''.2.1 hρ''.1).1)
    (fun ρ'' hp hρ'' => by
      rcases ρ'' with _ | ⟨y, _ | ⟨x, ρ⟩⟩
      exact (hret ρ x y hp.1.1 hρ''.2.2 hp.1.2 hp.2 hρ''.2.1 hρ''.1).2.1)
    (fun ρ'' hp hρ'' => by
      rcases ρ'' with _ | ⟨y, _ | ⟨x, ρ⟩⟩
      exact (hret ρ x y hp.1.1 hρ''.2.2 hp.1.2 hp.2 hρ''.2.1 hρ''.1).2.2.le)))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- Unfold `liftReE` on any non-`qFree` unary expression whose `liftE` arm is
`guardQ tbl _ (.bind (liftE a) (.ret retE))`. -/
private theorem liftReE_un_eq {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t)
    (ea : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ a)
    (retE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (a :: Γ) t)
    (hq : exprFig8QFree e = false)
    (hdef : liftE (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
        (liftReX C K Dh encPt encT decT lam e) =
      guardQ (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
        (liftReX C K Dh encPt encT decT lam e)
        (.bind (liftE (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
          (liftReX C K Dh encPt encT decT lam ea)) (.ret retE))) :
    liftReE C K Dh encPt encT decT lam I hw0 e =
      .bind (liftReE C K Dh encPt encT decT lam I hw0 ea) (.ret retE) := by
  have hqf : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (liftReX C K Dh encPt encT decT lam e) = false := by rw [qFree_liftReX_eq]; exact hq
  exact reSamp_drop_congr (hdef.trans (guardQ_eq_false hqf)) _

/-- Unfold `liftReE` on any non-`qFree` binary expression whose `liftE` arm is
`guardQ tbl _ (.bind (liftE a) (.bind (liftE b).wk1 (.ret retE)))`. -/
private theorem liftReE_bin_eq {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t)
    (ea : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ a)
    (eb : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ b)
    (retE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (b :: a :: Γ) t)
    (hq : exprFig8QFree e = false)
    (hdef : liftE (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
        (liftReX C K Dh encPt encT decT lam e) =
      guardQ (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
        (liftReX C K Dh encPt encT decT lam e)
        (.bind (liftE (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
          (liftReX C K Dh encPt encT decT lam ea))
          (.bind (liftE (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
            (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
            (liftReX C K Dh encPt encT decT lam eb)).wk1 (.ret retE)))) :
    liftReE C K Dh encPt encT decT lam I hw0 e =
      .bind (liftReE C K Dh encPt encT decT lam I hw0 ea)
        (.bind (liftReE C K Dh encPt encT decT lam I hw0 eb).wk1 (.ret retE)) := by
  have hqf : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (liftReX C K Dh encPt encT decT lam e) = false := by rw [qFree_liftReX_eq]; exact hq
  refine (reSamp_drop_congr (hdef.trans (guardQ_eq_false hqf)) _).trans ?_
  dsimp only [dropSamplePtC, reSampC]
  congr 1; congr 1
  exact liftRe_rename_aux hw0 (fun _ v => .succ v) _ _ _

set_option maxHeartbeats 800000 in
/-- **`SessOK` on a lifted `atomicFig8Ops` expression `liftReE … e`** — works uniformly for both
untabled (`qFree`) and tabled (`ptEnc`/`sym`/`grp`) expressions. -/
theorem liftReE_sound (H : LiftOpHooks ℓ Pt C Dh encPt encT lam)
    (hH : H.Sound I hw0 enc A Wd) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t) (ε : AEnv Γ),
      (aExprL w H ε e).2 →
      SessOK w enc A Wd (fun ρ => EnvSat enc ε ρ)
        (liftReE C K Dh encPt encT decT lam I hw0 e)
        (fun _ y => Sat enc t (aExprL w H ε e).1 y)
        (aWorkL w H ε e) := by
  intro Γ t e
  induction e with
  | var v =>
    intro ε _; exact liftReE_sound_qFree H hH (.var v) rfl ε trivial
  | unit =>
    intro ε _; exact liftReE_sound_qFree H hH .unit rfl ε trivial
  | bool b =>
    intro ε _; exact liftReE_sound_qFree H hH (.bool b) rfl ε trivial
  | nat n =>
    intro ε hok; exact liftReE_sound_qFree H hH (.nat n) rfl ε hok
  | none =>
    intro ε _; exact liftReE_sound_qFree H hH .none rfl ε trivial
  | nil =>
    intro ε _; exact liftReE_sound_qFree H hH .nil rfl ε trivial
  | add a b iha ihb =>
    intro ε hok
    cases hq : exprFig8QFree (.add a b) with
    | true => exact liftReE_sound_qFree H hH _ hq ε hok
    | false =>
      rw [liftReE_bin_eq (.add a b) a b _ hq rfl]
      exact liftReE_bind_bin _ (iha ε hok.1) (ihb ε hok.2.1) fun _ x y _ _ sx sy _ _ => by
        have hle : x + y ≤ (show ℕ from (aExprL w H ε a).1) + (show ℕ from (aExprL w H ε b).1) :=
          Nat.add_le_add sx sy
        exact ⟨⟨trivial, trivial, Nat.lt_of_le_of_lt hle hok.2.2⟩, hle, rfl⟩
  | sub a b iha ihb =>
    intro ε hok
    cases hq : exprFig8QFree (.sub a b) with
    | true => exact liftReE_sound_qFree H hH _ hq ε hok
    | false =>
      rw [liftReE_bin_eq (.sub a b) a b _ hq rfl]
      exact liftReE_bind_bin _ (iha ε hok.1) (ihb ε hok.2) fun _ x y _ _ sx _ _ _ =>
        ⟨⟨trivial, trivial⟩, Nat.le_trans (Nat.sub_le x y) sx, rfl⟩
  | mulK k a iha =>
    intro ε hok
    cases hq : exprFig8QFree (.mulK k a) with
    | true => exact liftReE_sound_qFree H hH _ hq ε hok
    | false =>
      rw [liftReE_un_eq (.mulK k a) a _ hq rfl]
      exact (liftReE_bind_un (Bop := 0) (.mulK k (.var .zero)) (iha ε hok.2.1) fun _ x _ _ sx _ => by
        have hle : k * x ≤ k * (show ℕ from (aExprL w H ε a).1) := Nat.mul_le_mul_left k sx
        exact ⟨⟨hok.1, trivial, Nat.lt_of_le_of_lt hle hok.2.2⟩, hle, Nat.zero_le _⟩).conseq
          (fun _ h => h) (fun _ _ _ h => h) (by dsimp [aWorkL]; omega)
  | divK k a iha =>
    intro ε hok
    cases hq : exprFig8QFree (.divK k a) with
    | true => exact liftReE_sound_qFree H hH _ hq ε hok
    | false =>
      rw [liftReE_un_eq (.divK k a) a _ hq rfl]
      exact (liftReE_bind_un (Bop := 0) (Q := fun _ y => Sat enc .nat (aExprL w H ε a).1 y)
        (.divK k (.var .zero)) (iha ε hok.2) fun _ x _ _ sx _ =>
        ⟨⟨hok.1, trivial⟩, Nat.le_trans (Nat.div_le_self x k) sx, Nat.zero_le _⟩).conseq
          (fun _ h => h) (fun _ _ _ h => h) (by dsimp [aWorkL]; omega)
  | modK k a iha =>
    intro ε hok
    cases hq : exprFig8QFree (.modK k a) with
    | true => exact liftReE_sound_qFree H hH _ hq ε hok
    | false =>
      rw [liftReE_un_eq (.modK k a) a _ hq rfl]
      exact (liftReE_bind_un (Bop := 0) (Q := fun _ y => Sat enc .nat (aExprL w H ε a).1 y)
        (.modK k (.var .zero)) (iha ε hok.2) fun _ x _ _ sx _ =>
        ⟨⟨hok.1, trivial⟩, Nat.le_trans (Nat.mod_le x k) sx, Nat.zero_le _⟩).conseq
          (fun _ h => h) (fun _ _ _ h => h) (by dsimp [aWorkL]; omega)
  | lt a b iha ihb =>
    intro ε hok
    cases hq : exprFig8QFree (.lt a b) with
    | true => exact liftReE_sound_qFree H hH _ hq ε hok
    | false =>
      rw [liftReE_bin_eq (.lt a b) a b _ hq rfl]
      exact liftReE_bind_bin _ (iha ε hok.1) (ihb ε hok.2) fun _ _ _ _ _ _ _ _ _ =>
        ⟨⟨trivial, trivial⟩, trivial, rfl⟩
  | eqN a b iha ihb =>
    intro ε hok
    cases hq : exprFig8QFree (.eqN a b) with
    | true => exact liftReE_sound_qFree H hH _ hq ε hok
    | false =>
      rw [liftReE_bin_eq (.eqN a b) a b _ hq rfl]
      exact liftReE_bind_bin _ (iha ε hok.1) (ihb ε hok.2) fun _ _ _ _ _ _ _ _ _ =>
        ⟨⟨trivial, trivial⟩, trivial, rfl⟩
  | and a b iha ihb =>
    intro ε hok
    cases hq : exprFig8QFree (.and a b) with
    | true => exact liftReE_sound_qFree H hH _ hq ε hok
    | false =>
      rw [liftReE_bin_eq (.and a b) a b _ hq rfl]
      exact liftReE_bind_bin _ (iha ε hok.1) (ihb ε hok.2) fun _ _ _ _ _ _ _ _ _ =>
        ⟨⟨trivial, trivial⟩, trivial, rfl⟩
  | not a iha =>
    intro ε hok
    cases hq : exprFig8QFree (.not a) with
    | true => exact liftReE_sound_qFree H hH _ hq ε hok
    | false =>
      rw [liftReE_un_eq (.not a) a _ hq rfl]
      exact (liftReE_bind_un (Bop := 0) (.not (.var .zero)) (iha ε hok) fun _ _ _ _ _ _ =>
        ⟨trivial, trivial, Nat.zero_le _⟩).conseq
          (fun _ h => h) (fun _ _ _ h => h) (by dsimp [aWorkL]; omega)
  | ite c a b ihc iha ihb =>
    intro ε hok
    cases hq : exprFig8QFree (.ite c a b) with
    | true => exact liftReE_sound_qFree H hH _ hq ε hok
    | false =>
      have hqf : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
          (liftReX C K Dh encPt encT decT lam (.ite c a b)) = false := by
        rw [qFree_liftReX_eq]; exact hq
      have hEq : liftReE C K Dh encPt encT decT lam I hw0 (.ite c a b) =
          .bind (liftReE C K Dh encPt encT decT lam I hw0 c)
            (.ite (.var .zero) (liftReE C K Dh encPt encT decT lam I hw0 a).wk1
              (liftReE C K Dh encPt encT decT lam I hw0 b).wk1) := by
        refine (reSamp_drop_congr (guardQ_eq_false hqf) _).trans ?_
        dsimp only [dropSamplePtC, reSampC]
        congr 1; congr 1
        · exact liftRe_rename_aux hw0 (fun _ v => .succ v) _ _ _
        · exact liftRe_rename_aux hw0 (fun _ v => .succ v) _ _ _
      rw [hEq]
      refine SessOK.bind (ihc ε hok.1) ?_
      exact (SessOK.ite (b := .var .zero) (Bb := 0)
        (Bbody := max (aWorkL w H ε a) (aWorkL w H ε b))
        (fun _ _ _ => ⟨by simp [exprFitsW], by simp [exprWork]⟩)
        ((LiftReTabledSOK.SessOK.wk1 (iha ε hok.2.1)).conseq
          (fun _ h => h.1.1) (fun _ y _ hy => sat_max_left enc _ _ _ y hy) (le_max_left _ _))
        ((LiftReTabledSOK.SessOK.wk1 (ihb ε hok.2.2)).conseq
          (fun _ h => h.1.1) (fun _ y _ hy => sat_max_right enc _ _ _ y hy)
          (le_max_right _ _))).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  | pair a b iha ihb =>
    intro ε hok
    cases hq : exprFig8QFree (.pair a b) with
    | true => exact liftReE_sound_qFree H hH _ hq ε hok
    | false =>
      rw [liftReE_bin_eq (.pair a b) a b _ hq rfl]
      exact liftReE_bind_bin _ (iha ε hok.1) (ihb ε hok.2) fun _ _ _ _ _ sx sy _ _ =>
        ⟨⟨trivial, trivial⟩, ⟨sx, sy⟩, rfl⟩
  | fst a iha =>
    intro ε hok
    cases hq : exprFig8QFree (.fst a) with
    | true => exact liftReE_sound_qFree H hH _ hq ε hok
    | false =>
      rw [liftReE_un_eq (.fst a) a _ hq rfl]
      exact (liftReE_bind_un (Bop := 0) (.fst (.var .zero)) (iha ε hok) fun _ _ _ _ sx _ =>
        ⟨trivial, sx.1, Nat.zero_le _⟩).conseq
          (fun _ h => h) (fun _ _ _ h => h) (by dsimp [aWorkL]; omega)
  | snd a iha =>
    intro ε hok
    cases hq : exprFig8QFree (.snd a) with
    | true => exact liftReE_sound_qFree H hH _ hq ε hok
    | false =>
      rw [liftReE_un_eq (.snd a) a _ hq rfl]
      exact (liftReE_bind_un (Bop := 0) (.snd (.var .zero)) (iha ε hok) fun _ _ _ _ sx _ =>
        ⟨trivial, sx.2, Nat.zero_le _⟩).conseq
          (fun _ h => h) (fun _ _ _ h => h) (by dsimp [aWorkL]; omega)
  | inl a iha =>
    intro ε hok
    cases hq : exprFig8QFree (.inl a) with
    | true => exact liftReE_sound_qFree H hH _ hq ε hok
    | false =>
      rw [liftReE_un_eq (.inl a) a _ hq rfl]
      exact (liftReE_bind_un (Bop := 0) (.inl (.var .zero)) (iha ε hok) fun _ _ _ _ sx _ =>
        ⟨by simp [exprFitsW], sx, Nat.zero_le _⟩).conseq
          (fun _ h => h) (fun _ _ _ h => h) (by dsimp [aWorkL]; omega)
  | inr a iha =>
    intro ε hok
    cases hq : exprFig8QFree (.inr a) with
    | true => exact liftReE_sound_qFree H hH _ hq ε hok
    | false =>
      rw [liftReE_un_eq (.inr a) a _ hq rfl]
      exact (liftReE_bind_un (Bop := 0) (.inr (.var .zero)) (iha ε hok) fun _ _ _ _ sx _ =>
        ⟨by simp [exprFitsW], sx, Nat.zero_le _⟩).conseq
          (fun _ h => h) (fun _ _ _ h => h) (by dsimp [aWorkL]; omega)
  | some a iha =>
    intro ε hok
    cases hq : exprFig8QFree (.some a) with
    | true => exact liftReE_sound_qFree H hH _ hq ε hok
    | false =>
      rw [liftReE_un_eq (.some a) a _ hq rfl]
      exact (liftReE_bind_un (Bop := 0) (.some (.var .zero)) (iha ε hok) fun _ _ _ _ sx _ =>
        ⟨trivial, sx, Nat.zero_le _⟩).conseq
          (fun _ h => h) (fun _ _ _ h => h) (by dsimp [aWorkL]; omega)
  | @caseOpt _ t0 u0 e n s ihe ihn ihs =>
    intro ε hok
    cases hq : exprFig8QFree (.caseOpt e n s) with
    | true => exact liftReE_sound_qFree H hH _ hq ε hok
    | false =>
      have hqf : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
          (liftReX C K Dh encPt encT decT lam (.caseOpt e n s)) = false := by
        rw [qFree_liftReX_eq]; exact hq
      have hEq : liftReE C K Dh encPt encT decT lam I hw0 (.caseOpt e n s) =
          .bind (liftReE C K Dh encPt encT decT lam I hw0 e)
            (.caseOpt (.var .zero) (liftReE C K Dh encPt encT decT lam I hw0 n).wk1
              ((liftReE C K Dh encPt encT decT lam I hw0 s).renameM
                (liftRen (fun ⦃_⦄ v => .succ v)))) := by
        refine (reSamp_drop_congr (guardQ_eq_false hqf) _).trans ?_
        dsimp only [dropSamplePtC, reSampC]
        congr 1; congr 1
        · exact liftRe_rename_aux hw0 (fun _ v => .succ v) _ _ _
        · exact liftRe_rename_aux hw0 (liftRen (fun _ v => .succ v)) _ _ _
      rw [hEq]
      let re : Shp t0 := (aExprL w H ε e).1
      refine SessOK.bind (ihe ε hok.1) ?_
      exact (SessOK.caseOpt (e := .var .zero) (Be := 0)
        (Bbody := max (aWorkL w H ε n) (aWorkL w H (.cons re ε) s))
        (Qa := fun _ x => Sat enc t0 re x)
        (fun ρ h _ => ⟨by simp [exprFitsW], by simp [exprWork], fun x hx => by
          rcases ρ with _ | ⟨ov, ρ⟩
          simp only [Expr.eval, Env.get, envHd_cons] at h hx
          rw [hx] at h; exact h.2⟩)
        ((LiftReTabledSOK.SessOK.wk1 (ihn ε hok.2.1)).conseq
          (fun _ h => h.1.1) (fun _ y _ hy => sat_max_left enc _ _ _ y hy) (le_max_left _ _))
        ((LiftReTabledSOK.SessOK.liftWk1 (ihs (.cons re ε) hok.2.2)).conseq
          (fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨h.2, h.1.1⟩)
          (fun _ y _ hy => sat_max_right enc _ _ _ y hy)
          (le_max_right _ _))).conseq (fun _ h => h) (fun _ _ _ h => h)
        (by dsimp only [aWorkL, re]; omega)
  | caseSum e l r ihe ihl ihr =>
    intro ε hok
    cases hq : exprFig8QFree (.caseSum e l r) with
    | true => exact liftReE_sound_qFree H hH _ hq ε hok
    | false =>
      have hqf : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
          (liftReX C K Dh encPt encT decT lam (.caseSum e l r)) = false := by
        rw [qFree_liftReX_eq]; exact hq
      have hEq : liftReE C K Dh encPt encT decT lam I hw0 (.caseSum e l r) =
          .bind (liftReE C K Dh encPt encT decT lam I hw0 e)
            (.caseSum (.var .zero)
              ((liftReE C K Dh encPt encT decT lam I hw0 l).renameM
                (liftRen (fun ⦃_⦄ v => .succ v)))
              ((liftReE C K Dh encPt encT decT lam I hw0 r).renameM
                (liftRen (fun ⦃_⦄ v => .succ v)))) := by
        refine (reSamp_drop_congr (guardQ_eq_false hqf) _).trans ?_
        dsimp only [dropSamplePtC, reSampC]
        congr 1; congr 1
        · exact liftRe_rename_aux hw0 (liftRen (fun _ v => .succ v)) _ _ _
        · exact liftRe_rename_aux hw0 (liftRen (fun _ v => .succ v)) _ _ _
      rw [hEq]
      let re := aExprL w H ε e
      refine SessOK.bind (ihe ε hok.1) ?_
      exact (SessOK.caseSum (Be := 0)
        (Bbody := max (aWorkL w H (.cons re.1.1 ε) l) (aWorkL w H (.cons re.1.2 ε) r))
        (Qa := fun _ x => Sat enc _ re.1.1 x) (Qb := fun _ y => Sat enc _ re.1.2 y)
        (fun ρ h _ => ⟨by simp [exprFitsW], by simp [exprWork],
          fun x hx => by
            rcases ρ with _ | ⟨sv, ρ⟩
            simp only [Expr.eval, Env.get, envHd_cons] at h hx
            rw [hx] at h; exact h.2,
          fun y hy => by
            rcases ρ with _ | ⟨sv, ρ⟩
            simp only [Expr.eval, Env.get, envHd_cons] at h hy
            rw [hy] at h; exact h.2⟩)
        ((LiftReTabledSOK.SessOK.liftWk1 (ihl (.cons re.1.1 ε) hok.2.1)).conseq
          (fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨h.2, h.1.1⟩)
          (fun _ y _ hy => sat_max_left enc _ _ _ y hy) (le_max_left _ _))
        ((LiftReTabledSOK.SessOK.liftWk1 (ihr (.cons re.1.2 ε) hok.2.2)).conseq
          (fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨h.2, h.1.1⟩)
          (fun _ y _ hy => sat_max_right enc _ _ _ y hy)
          (le_max_right _ _))).conseq (fun _ h => h) (fun _ _ _ h => h)
        (by dsimp only [aWorkL, re]; omega)
  | letE e b ihe ihb =>
    intro ε hok
    cases hq : exprFig8QFree (.letE e b) with
    | true => exact liftReE_sound_qFree H hH _ hq ε hok
    | false =>
      have hqf : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
          (liftReX C K Dh encPt encT decT lam (.letE e b)) = false := by
        rw [qFree_liftReX_eq]; exact hq
      have hEq : liftReE C K Dh encPt encT decT lam I hw0 (.letE e b) =
          .bind (liftReE C K Dh encPt encT decT lam I hw0 e)
            (liftReE C K Dh encPt encT decT lam I hw0 b) :=
        reSamp_drop_congr (guardQ_eq_false hqf) _
      rw [hEq]
      exact SessOK.bind (ihe ε hok.1) ((ihb (.cons (aExprL w H ε e).1 ε) hok.2).conseq
        (fun ρ h => by rcases ρ with _ | ⟨x, ρ⟩; exact ⟨h.2, h.1⟩) (fun _ _ _ h => h) le_rfl)
  | op o a iha =>
    intro ε hok
    cases ht : isFig8TblOp o with
    | false =>
      rcases o with ((p | (_ | _)) | _)
      · cases hqa : exprFig8QFree a with
        | true =>
          have hq : exprFig8QFree
              (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Sum.inl (Sum.inl p)) a) =
              true := by
            simp [exprFig8QFree, isFig8TblOp, hqa]
          exact liftReE_sound_qFree H hH _ hq ε hok
        | false =>
          have hq : exprFig8QFree
              (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Sum.inl (Sum.inl p)) a) =
              false := by
            simp [exprFig8QFree, isFig8TblOp, hqa]
          have hdef : liftE (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
              (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
              (liftReX C K Dh encPt encT decT lam
                (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Sum.inl (Sum.inl p)) a)) =
            guardQ (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
              (liftReX C K Dh encPt encT decT lam
                (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Sum.inl (Sum.inl p)) a))
              (.bind (liftE (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
                (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
                (liftReX C K Dh encPt encT decT lam a))
                (.ret (Expr.op (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
                  (Sum.inl (Sum.inl (Sum.inl (Sum.inl p)))) (.var .zero)))) := rfl
          rw [liftReE_un_eq
            (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Sum.inl (Sum.inl p)) a)
            a _ hq hdef]
          exact liftReE_bind_un (Bop := H.opW (Sum.inl (Sum.inl p)) (aExprL w H ε a).1)
            (.op (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
              (Sum.inl (Sum.inl (Sum.inl (Sum.inl p)))) (.var .zero))
            (iha ε hok.1)
            fun _ x _ _ sx fx => by
              obtain ⟨so, hio⟩ := hH.pure_sound p _ x sx
              have hwt := hH.pure_wt p _ x sx fx
              exact ⟨⟨trivial, valFitsW_of_sat enc w _ _ _ hok.2.1 so,
                  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.add_le_add_right hio 1))
                    hok.2.2⟩,
                so, by simpa only [exprWork, Expr.eval, Env.get, Nat.zero_add] using hwt⟩
      · simp [isFig8TblOp] at ht
      · simp [isFig8TblOp] at ht
      · simp [isFig8TblOp] at ht
    | true =>
      have hs : (sessTblL ℓ Pt W C K Dh encPt encT decT lam (.inl (.inl o))).isSome = true := by
        rw [sessTblL_isSome_fig8]; exact ht
      have hok_a : (aExprL w H ε a).2 := hok.1
      have hShp_eq : (aExprL w H ε (.op o a)).1 = H.opShp o (aExprL w H ε a).1 := rfl
      let J := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
      have hdef : liftE (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
          (liftReX C K Dh encPt encT decT lam (.op o a)) =
        .bind (liftE (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
          (liftReX C K Dh encPt encT decT lam a))
          (.bind (.query (I := withOpQ (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
            (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I))
            (.inl ⟨.inl (.inl o), hs⟩) (.var .zero))
            (.ret (((sessTblL ℓ Pt W C K Dh encPt encT decT lam (.inl (.inl o))).get hs).postE
              _))) := by
        rcases o with ((_ | (pe | _)) | _)
        · exact absurd ht (by simp [isFig8TblOp])
        · cases pe; rfl
        · rfl
        · rfl
      have hEq : liftReE C K Dh encPt encT decT lam I hw0 (.op o a) =
          .bind (liftReE C K Dh encPt encT decT lam I hw0 a)
            (.bind (.query (I := J) (.inl ⟨.inl (.inl o), hs⟩) (.var .zero))
              (.ret (((sessTblL ℓ Pt W C K Dh encPt encT decT lam (.inl (.inl o))).get hs).postE
                _))) :=
        reSamp_drop_congr hdef _
      rw [hEq, hShp_eq]
      have haOk := iha ε hok_a
      have hqOk : SessOK w enc A Wd
          (fun ρ' : Env ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o :: _) =>
            EnvSat enc ε (envTl ρ') ∧ Sat enc _ (aExprL w H ε a).1 (envHd ρ'))
          (.query (I := J) (.inl ⟨.inl (.inl o), hs⟩) (.var .zero))
          (fun ρ' y => Sat enc _ (H.opShp o (aExprL w H ε a).1)
            ((((sessTblL ℓ Pt W C K Dh encPt encT decT lam (.inl (.inl o))).get hs).postE []).eval
              (.cons y (.cons (envHd ρ') .nil))))
          (H.opW o (aExprL w H ε a).1) :=
        (SessOK.query (I := J) (Be := 0) (Bq := H.opW o (aExprL w H ε a).1)
          (.inl ⟨.inl (.inl o), hs⟩) (.var .zero)
          (fun ρ' hp hρ' => by
            rcases ρ' with _ | ⟨x, ρ⟩
            exact ⟨trivial, Nat.zero_le _, hH.tbl_wt o hs (aExprL w H ε a).1 x hp.2 hρ'.1⟩)
          (fun ρ' hp hρ' y hy => by
            rcases ρ' with _ | ⟨x, ρ⟩
            exact hH.tbl_ans o hs (aExprL w H ε a).1 x hp.2 hρ'.1 y hy)).conseq
          (fun _ h => h) (fun _ _ _ h => h) (by omega)
      have hpOk : SessOK w enc A Wd
          (fun ρ'' =>
            (EnvSat enc ε (envTl (envTl ρ'')) ∧
                Sat enc _ (aExprL w H ε a).1 (envHd (envTl ρ''))) ∧
              Sat enc _ (H.opShp o (aExprL w H ε a).1)
                ((((sessTblL ℓ Pt W C K Dh encPt encT decT lam (.inl (.inl o))).get hs).postE []).eval
                  (.cons (envHd ρ'') (.cons (envHd (envTl ρ'')) .nil))))
          (.ret (((sessTblL ℓ Pt W C K Dh encPt encT decT lam (.inl (.inl o))).get hs).postE _))
          (fun _ y => Sat enc _ (H.opShp o (aExprL w H ε a).1) y) 0 :=
        SessOK.ret A Wd
          (fun ρ'' _ _ => (sessTblL_postE_props enc Wd.f o hs _ ρ'').1)
          (fun ρ'' hp _ => by
            rcases ρ'' with _ | ⟨y, _ | ⟨x, ρ⟩⟩
            have hev := sessTblL_postE_eval_eq o hs y x ρ
            exact hev ▸ hp.2)
          (fun ρ'' _ _ => (sessTblL_postE_props (w := w) enc Wd.f o hs _ ρ'').2.le)
      have hqpOk : SessOK w enc A Wd
          (fun ρ' : Env ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o :: _) =>
            EnvSat enc ε (envTl ρ') ∧ Sat enc _ (aExprL w H ε a).1 (envHd ρ'))
          (.bind (.query (I := J) (.inl ⟨.inl (.inl o), hs⟩) (.var .zero))
            (.ret (((sessTblL ℓ Pt W C K Dh encPt encT decT lam (.inl (.inl o))).get hs).postE _)))
          (fun _ y => Sat enc _ (H.opShp o (aExprL w H ε a).1) y)
          (H.opW o (aExprL w H ε a).1 + 0) :=
        SessOK.bind (Qb := fun _ y => Sat enc _ (H.opShp o (aExprL w H ε a).1) y) hqOk
          (hpOk.conseq (fun _ h => h) (fun _ _ _ h => h) le_rfl)
      exact (SessOK.bind (Qb := fun _ y => Sat enc _ (H.opShp o (aExprL w H ε a).1) y)
        haOk hqpOk).conseq
        (fun _ h => h) (fun _ _ _ h => h) (by dsimp only [aWorkL]; omega)
  | cons x l ihx ihl =>
    intro ε hok
    cases hq : exprFig8QFree (.cons x l) with
    | true => exact liftReE_sound_qFree H hH _ hq ε hok
    | false =>
      rw [liftReE_bin_eq (.cons x l) x l _ hq rfl]
      exact liftReE_bind_bin _ (ihx ε hok.1) (ihl ε hok.2.1) fun _ xv lv _ _ sx sl _ _ => by
        refine ⟨⟨trivial, trivial, Nat.lt_of_le_of_lt (Nat.add_le_add_right sl.1 1) hok.2.2⟩,
          ⟨Nat.add_le_add_right sl.1 1, fun y hy => ?_⟩, rfl⟩
        rcases List.mem_cons.1 hy with rfl | hy
        · exact sat_max_left enc _ _ _ _ sx
        · exact sat_max_right enc _ _ _ _ (sl.2 y hy)
  | len l ihl =>
    intro ε hok
    cases hq : exprFig8QFree (.len l) with
    | true => exact liftReE_sound_qFree H hH _ hq ε hok
    | false =>
      rw [liftReE_un_eq (.len l) l _ hq rfl]
      exact (liftReE_bind_un (Bop := 0) (.len (.var .zero)) (ihl ε hok) fun _ _ _ _ sl _ =>
        ⟨trivial, sl.1, Nat.zero_le _⟩).conseq
          (fun _ h => h) (fun _ _ _ h => h) (by dsimp [aWorkL]; omega)
  | take n l ihn ihl =>
    intro ε hok
    cases hq : exprFig8QFree (.take n l) with
    | true => exact liftReE_sound_qFree H hH _ hq ε hok
    | false =>
      rw [liftReE_bin_eq (.take n l) n l _ hq rfl]
      exact liftReE_bind_bin _ (ihn ε hok.1) (ihl ε hok.2) fun _ nv lv _ _ sn sl _ _ =>
        ⟨⟨trivial, trivial⟩, by
          simp only [Expr.eval, Env.get, Sat, List.length_take]
          exact ⟨min_le_min sn sl.1, fun y hy => sl.2 y (List.mem_of_mem_take hy)⟩, rfl⟩
  | appendL Kc a b iha ihb =>
    intro ε hok
    cases hq : exprFig8QFree (.appendL Kc a b) with
    | true => exact liftReE_sound_qFree H hH _ hq ε hok
    | false =>
      rw [liftReE_bin_eq (.appendL Kc a b) a b _ hq rfl]
      exact liftReE_bind_bin _ (iha ε hok.2.1) (ihb ε hok.2.2) fun _ av bv _ _ sa sb _ _ => by
        refine ⟨⟨hok.1, trivial, trivial⟩, ⟨?_, fun y hy => ?_⟩, rfl⟩
        · simp only [Expr.eval, Env.get, List.length_take, List.length_append]
          exact min_le_min (Nat.le_refl Kc) (Nat.add_le_add sa.1 sb.1)
        · simp only [Expr.eval, Env.get] at hy
          rcases List.mem_append.1 (List.mem_of_mem_take hy) with hy | hy
          · exact sat_max_left enc _ _ _ _ (sa.2 y hy)
          · exact sat_max_right enc _ _ _ _ (sb.2 y hy)
  | findB Kc l p ihl ihp =>
    intro ε hok
    cases hq : exprFig8QFree (.findB Kc l p) with
    | true => exact liftReE_sound_qFree H hH _ hq ε hok
    | false =>
      have hqf : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
          (liftReX C K Dh encPt encT decT lam (.findB Kc l p)) = false := by
        rw [qFree_liftReX_eq]; exact hq
      have hEq : liftReE C K Dh encPt encT decT lam I hw0 (.findB Kc l p) =
          .bind (liftReE C K Dh encPt encT decT lam I hw0 l)
            (.findM Kc (.var .zero) ((liftReE C K Dh encPt encT decT lam I hw0 p).renameM
              (liftRen (fun ⦃_⦄ v => .succ v)))) := by
        refine (reSamp_drop_congr (guardQ_eq_false hqf) _).trans ?_
        dsimp only [dropSamplePtC, reSampC]
        congr 1; congr 1
        exact liftRe_rename_aux hw0 (liftRen (fun _ v => .succ v)) _ _ _
      rw [hEq]
      let rl := aExprL w H ε l
      refine SessOK.bind (ihl ε hok.2.1) ?_
      exact (SessOK.findM (Bl := 0) (Bp := aWorkL w H (.cons rl.1.2 ε) p)
        (ElemOK := fun _ x => Sat enc _ rl.1.2 x) Kc (min Kc rl.1.1) (.var .zero) _ hok.1
        (fun ρ' h _ => ⟨by simp [exprFitsW], by simp [exprWork], by
          rcases ρ' with _ | ⟨lv, _⟩
          simp only [Expr.eval, Env.get, List.length_take]
          exact min_le_min (Nat.le_refl Kc) h.2.1,
          fun x hx => by
            rcases ρ' with _ | ⟨lv, _⟩
            exact h.2.2 x (List.mem_of_mem_take hx)⟩)
        ((LiftReTabledSOK.SessOK.liftWk1 (ihp (.cons rl.1.2 ε) hok.2.2)).conseq
          (fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨h.2, h.1.1⟩)
          (fun _ _ _ _ => trivial) le_rfl)).conseq
        (fun _ h => h)
        (fun _ ov _ hov => by
          rcases ov with _ | v
          · trivial
          · exact hov v rfl) (by dsimp only [aWorkL, rl]; omega)
  | anyB Kc l p ihl ihp =>
    intro ε hok
    cases hq : exprFig8QFree (.anyB Kc l p) with
    | true => exact liftReE_sound_qFree H hH _ hq ε hok
    | false =>
      have hqf : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
          (liftReX C K Dh encPt encT decT lam (.anyB Kc l p)) = false := by
        rw [qFree_liftReX_eq]; exact hq
      have hEq : liftReE C K Dh encPt encT decT lam I hw0 (.anyB Kc l p) =
          .bind (liftReE C K Dh encPt encT decT lam I hw0 l)
            (.anyM Kc (.var .zero) ((liftReE C K Dh encPt encT decT lam I hw0 p).renameM
              (liftRen (fun ⦃_⦄ v => .succ v)))) := by
        refine (reSamp_drop_congr (guardQ_eq_false hqf) _).trans ?_
        dsimp only [dropSamplePtC, reSampC]
        congr 1; congr 1
        exact liftRe_rename_aux hw0 (liftRen (fun _ v => .succ v)) _ _ _
      rw [hEq]
      let rl := aExprL w H ε l
      refine SessOK.bind (ihl ε hok.2.1) ?_
      exact (SessOK.anyM (Bl := 0) (Bp := aWorkL w H (.cons rl.1.2 ε) p)
        (ElemOK := fun _ x => Sat enc _ rl.1.2 x) Kc (min Kc rl.1.1) (.var .zero) _ hok.1
        (fun ρ' h _ => ⟨by simp [exprFitsW], by simp [exprWork], by
          rcases ρ' with _ | ⟨lv, _⟩
          simp only [Expr.eval, Env.get, List.length_take]
          exact min_le_min (Nat.le_refl Kc) h.2.1,
          fun x hx => by
            rcases ρ' with _ | ⟨lv, _⟩
            exact h.2.2 x (List.mem_of_mem_take hx)⟩)
        ((LiftReTabledSOK.SessOK.liftWk1 (ihp (.cons rl.1.2 ε) hok.2.2)).conseq
          (fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨h.2, h.1.1⟩)
          (fun _ _ _ _ => trivial) le_rfl)).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) (by dsimp only [aWorkL, rl]; omega)
  | mapB Kc l f ihl ihf =>
    intro ε hok
    cases hq : exprFig8QFree (.mapB Kc l f) with
    | true => exact liftReE_sound_qFree H hH _ hq ε hok
    | false =>
      have hqf : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
          (liftReX C K Dh encPt encT decT lam (.mapB Kc l f)) = false := by
        rw [qFree_liftReX_eq]; exact hq
      have hEq : liftReE C K Dh encPt encT decT lam I hw0 (.mapB Kc l f) =
          .bind (liftReE C K Dh encPt encT decT lam I hw0 l)
            (.mapM Kc (.var .zero) ((liftReE C K Dh encPt encT decT lam I hw0 f).renameM
              (liftRen (fun ⦃_⦄ v => .succ v)))) := by
        refine (reSamp_drop_congr (guardQ_eq_false hqf) _).trans ?_
        dsimp only [dropSamplePtC, reSampC]
        congr 1; congr 1
        exact liftRe_rename_aux hw0 (liftRen (fun _ v => .succ v)) _ _ _
      rw [hEq]
      let rl := aExprL w H ε l
      let rf := aExprL w H (.cons rl.1.2 ε) f
      refine SessOK.bind (ihl ε hok.2.1) ?_
      exact (SessOK.mapM (Bl := 0) (Bf := aWorkL w H (.cons rl.1.2 ε) f)
        (ElemOK := fun _ x => Sat enc _ rl.1.2 x) (R := fun _ y => Sat enc _ rf.1 y)
        Kc (min Kc rl.1.1) (.var .zero) _ hok.1
        (fun ρ' h _ => ⟨by simp [exprFitsW], by simp [exprWork], by
          rcases ρ' with _ | ⟨lv, _⟩
          simp only [Expr.eval, Env.get, List.length_take]
          exact min_le_min (Nat.le_refl Kc) h.2.1,
          fun x hx => by
            rcases ρ' with _ | ⟨lv, _⟩
            exact h.2.2 x (List.mem_of_mem_take hx)⟩)
        ((LiftReTabledSOK.SessOK.liftWk1 (ihf (.cons rl.1.2 ε) hok.2.2)).conseq
          (fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨h.2, h.1.1⟩)
          (fun _ _ _ h => h) le_rfl)).conseq
        (fun _ h => h)
        (fun ρ' ys h ⟨heq, hmem⟩ => by
          rcases ρ' with _ | ⟨lv, _⟩
          refine ⟨heq.le.trans ?_, hmem⟩
          simp only [Expr.eval, Env.get, List.length_take]
          exact min_le_min (Nat.le_refl Kc) h.2.1) (by dsimp only [aWorkL, rl]; omega)
  | @foldrB Γ0 t0 u0 Kc l z f ihl ihz ihf =>
    intro ε hok
    cases hq : exprFig8QFree (.foldrB Kc l z f) with
    | true => exact liftReE_sound_qFree H hH _ hq ε hok
    | false =>
      have hqf : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
          (liftReX C K Dh encPt encT decT lam (.foldrB Kc l z f)) = false := by
        rw [qFree_liftReX_eq]; exact hq
      have hEq : liftReE C K Dh encPt encT decT lam I hw0 (.foldrB Kc l z f) =
          .bind (liftReE C K Dh encPt encT decT lam I hw0 l)
            (.bind (.foldM Kc (.var .zero) .nil
                (.ret (.cons (.var .zero) (.var (.succ .zero)))))
              (.bind (liftReE C K Dh encPt encT decT lam I hw0 z).wk2
                (.foldM Kc (.var (.succ .zero)) (.var .zero)
                  ((liftReE C K Dh encPt encT decT lam I hw0 f).renameM
                    (liftRen (liftRen (fun ⦃_⦄ v => .succ (.succ (.succ v))))))))) := by
        refine (reSamp_drop_congr (guardQ_eq_false hqf) _).trans ?_
        dsimp only [dropSamplePtC, reSampC]
        congr 1; congr 1; congr 1
        · exact liftRe_rename_aux hw0 (fun _ v => .succ (.succ v)) _ _ _
        · congr 1
          exact liftRe_rename_aux hw0
            (liftRen (liftRen (fun _ v => .succ (.succ (.succ v))))) _ _ _
      rw [hEq]
      let rl := aExprL w H ε l
      let rz := aExprL w H ε z
      let m := min Kc rl.1.1
      let B := fun s => aExprL w H (.cons rl.1.2 (.cons s ε)) f
      let out := loopShp _ B rz.1 m
      obtain ⟨sh, hsh0, hshStep, hshOut, hBout⟩ := loop_familyE _ B rz.1 m hok.2.2.2
      let fx : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
          (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
            (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))
          (t0 :: u0 :: u0 :: .list t0 :: .list t0 :: Γ0) u0 :=
        (liftReE C K Dh encPt encT decT lam I hw0 f).renameM
          (liftRen (liftRen (fun ⦃_⦄ (v : Var Γ0 _) => Var.succ (.succ (.succ v)))))
      let Bf := aWorkL w H (.cons rl.1.2 (.cons out ε)) f
      have hfStep : ∀ j (hj : j < m),
          SessOK w enc A Wd
            (fun ρf => EnvSat enc ε (envTl (envTl (envTl (envTl (envTl ρf))))) ∧
              Sat enc _ rl.1.2 (envHd ρf) ∧ Sat enc _ (sh j) (envHd (envTl ρf)))
            fx (fun _ y => Sat enc _ (sh (j + 1)) y)
            (aWorkL w H (.cons rl.1.2 (.cons (sh j) ε)) f) := fun j hj =>
        (LiftReTabledSOK.SessOK.lift2Wk3
          (ihf (.cons rl.1.2 (.cons (sh j) ε)) (hshStep j hj).1)).conseq
          (fun ρf ⟨he, hx, ha⟩ => ⟨hx, ha, he⟩)
          (fun _ y _ hy => sat_mono enc _ _ _ y (hshStep j hj).2 hy) le_rfl
      have hfOut : SessOK w enc A Wd
          (fun ρf => EnvSat enc ε (envTl (envTl (envTl (envTl (envTl ρf))))) ∧
            Sat enc _ rl.1.2 (envHd ρf) ∧ Sat enc _ out (envHd (envTl ρf)))
          fx (fun _ _ => True) Bf :=
        (LiftReTabledSOK.SessOK.lift2Wk3 (ihf (.cons rl.1.2 (.cons out ε)) hBout)).conseq
          (fun ρf ⟨he, hx, ha⟩ => ⟨hx, ha, he⟩) (fun _ _ _ _ => trivial) le_rfl
      -- Step 1: reversal loop `.foldM Kc (.var .zero) .nil (.ret (.cons 0 1))`
      have hrev : SessOK w enc A Wd
          (fun ρ' : Env (.list t0 :: Γ0) => EnvSat enc ε (envTl ρ') ∧
            (envHd ρ').length ≤ rl.1.1 ∧ ∀ x ∈ envHd ρ', Sat enc _ rl.1.2 x)
          (.foldM Kc (.var .zero) .nil (.ret (.cons (.var .zero) (.var (.succ .zero)))))
          (fun _ rv => rv.length ≤ m ∧ ∀ x ∈ rv, Sat enc _ rl.1.2 x) 0 := by
        refine (SessOK.foldM (Bl := 0) (Bz := 0) (Bf := 0) Kc (.var .zero) .nil
          (.ret (.cons (.var .zero) (.var (.succ .zero))))
          (fun _ x => Sat enc _ rl.1.2 x)
          (fun _ j acc => acc.length = j ∧ ∀ x ∈ acc, Sat enc _ rl.1.2 x) hok.1
          (fun ρ' hp _ => by
            rcases ρ' with _ | ⟨lv, ρ⟩
            exact ⟨by simp [exprFitsW], by simp [exprWork],
              fun x hx => hp.2.2 x (List.mem_of_mem_take hx)⟩)
          (fun _ _ _ => ⟨by simp [exprFitsW], by simp [exprWork], rfl,
            fun _ h => absurd h List.not_mem_nil⟩)
          fun j hj => SessOK.ret A Wd (B := 0)
            (fun ρf hp _ => by
              rcases ρf with _ | ⟨x, _ | ⟨acc, _ | ⟨lv, ρ⟩⟩⟩
              have hfit : Kc < 2 ^ w := hok.1
              have heq : acc.length = j := hp.2.2.1
              exact ⟨trivial, trivial, by
                show acc.length + 1 < 2 ^ w; omega⟩)
            (fun ρf hp _ => by
              rcases ρf with _ | ⟨x, _ | ⟨acc, _ | ⟨lv, ρ⟩⟩⟩
              refine ⟨by
                change (x :: acc).length = j + 1
                simpa [List.length_cons] using congrArg Nat.succ hp.2.2.1, fun y hy => ?_⟩
              rcases List.mem_cons.1 hy with rfl | hy
              · exact hp.2.1
              · exact hp.2.2.2 y hy)
            (fun _ _ _ => by simp [exprWork])).conseq
          (fun _ h => h) (fun ρ' rv hp ⟨hlen, hmem⟩ => by
            rcases ρ' with _ | ⟨lv, ρ⟩
            refine ⟨hlen ▸ min_le_min (Nat.le_refl Kc) hp.2.1, hmem⟩) (by omega)
      -- Step 2: inner `.foldM Kc (.var (.succ .zero)) (.var .zero) fx`
      let P2 : Env (u0 :: .list t0 :: .list t0 :: Γ0) → Prop := fun ρ3 =>
        (EnvSat enc ε (envTl (envTl (envTl ρ3))) ∧
          (envHd (envTl ρ3)).length ≤ m ∧
          ∀ x ∈ envHd (envTl ρ3), Sat enc _ rl.1.2 x) ∧
        Sat enc _ rz.1 (envHd ρ3)
      have hfold_inv : ∀ (z0 : u0.denote) (rv lv : (Ty.list t0).denote) (ρ : Env Γ0),
          P2 (.cons z0 (.cons rv (.cons lv ρ))) →
          EnvFitsW w enc (.cons z0 (.cons rv (.cons lv ρ))) →
          ∀ j ≤ min Kc rv.length,
            ∀ acc ∈ gsupp _ A
              (foldML (fun x acc => wireEval fx
                (Env.cons x (Env.cons acc (Env.cons z0 (Env.cons (t := .list t0) rv (Env.cons (t := .list t0) lv ρ))))))
                z0 (rv.take j)),
              ValFitsW w enc _ acc ∧ Sat enc _ (sh j) acc := by
        intro z0 rv lv ρ hP3 hfit3 j hj
        induction j with
        | zero =>
          intro acc hacc
          cases mem_gsupp_pure hacc
          exact ⟨hfit3.1, sat_mono enc _ _ _ _ hsh0 hP3.2⟩
        | succ j ih =>
          intro acc hacc
          have hjLen : j < rv.length := Nat.lt_of_succ_le (hj.trans (Nat.min_le_right _ _))
          have hjm : j < m := Nat.lt_of_lt_of_le hjLen hP3.1.2.1
          rw [List.take_succ_eq_append_getElem hjLen, foldML_append_single] at hacc
          obtain ⟨acc0, hacc0, hacc1⟩ := mem_gsupp_bind hacc
          obtain ⟨hva0, hsa0⟩ := ih (Nat.le_of_succ_le hj) acc0 hacc0
          let x := rv[j]
          have hxMem : x ∈ rv := List.getElem_mem hjLen
          have hvx : ValFitsW w enc _ x := hfit3.2.1.2 x hxMem
          have hsx : Sat enc _ rl.1.2 x := hP3.1.2.2 x hxMem
          have hfj := hfStep j hjm
          exact ⟨hfj.valFitsW (ρ := .cons x (.cons acc0 (.cons z0 (.cons rv (.cons lv ρ)))))
              ⟨hP3.1.1, hsx, hsa0⟩ ⟨hvx, hva0, hfit3⟩ hacc1,
            hfj.post (.cons x (.cons acc0 (.cons z0 (.cons rv (.cons lv ρ)))))
              ⟨hP3.1.1, hsx, hsa0⟩ ⟨hvx, hva0, hfit3⟩ acc hacc1⟩
      have hfold : SessOK w enc A Wd P2
          (.foldM Kc (.var (.succ .zero)) (.var .zero) fx)
          (fun _ y => Sat enc _ out y) (Kc * Bf) :=
        { fits := fun ρ3 hP3 hfit3 => by
            rcases ρ3 with _ | ⟨z0, _ | ⟨rv, _ | ⟨lv, ρ⟩⟩⟩
            refine ⟨hok.1, by simp [exprFitsW], by simp [exprFitsW], fun j hjK x hx acc hacc => ?_⟩
            obtain ⟨hjLen, hget⟩ := List.getElem?_eq_some_iff.mp hx
            have hjm : j < m := Nat.lt_of_lt_of_le hjLen hP3.1.2.1
            have hxMem : x ∈ rv := hget ▸ List.getElem_mem hjLen
            obtain ⟨hva, hsa⟩ := hfold_inv z0 rv lv ρ hP3 hfit3 j
              (Nat.le_min.mpr ⟨Nat.le_of_lt hjK, Nat.le_of_lt hjLen⟩) acc hacc
            exact ⟨hva, (hfStep j hjm).fits
              (.cons x (.cons acc (.cons z0 (.cons rv (.cons lv ρ)))))
              ⟨hP3.1.1, hP3.1.2.2 x hxMem, hsa⟩ ⟨hfit3.2.1.2 x hxMem, hva, hfit3⟩⟩
          post := fun ρ3 hP3 hfit3 y hy => by
            rcases ρ3 with _ | ⟨z0, _ | ⟨rv, _ | ⟨lv, ρ⟩⟩⟩
            dsimp only [wireEval, Expr.eval, Env.get] at hy
            have htake : rv.take (min Kc rv.length) = rv.take Kc := by
              rcases Nat.le_total Kc rv.length with hle | hge
              · rw [Nat.min_eq_left hle]
              · rw [Nat.min_eq_right hge, List.take_length, List.take_of_length_le hge]
            have hleM : min Kc rv.length ≤ m := (Nat.min_le_right _ _).trans hP3.1.2.1
            exact sat_mono enc _ _ _ _ (hshOut _ hleM)
              (hfold_inv z0 rv lv ρ hP3 hfit3 _ le_rfl y (htake.symm ▸ hy)).2
          dyn := fun ρ3 hP3 hfit3 => by
            rcases ρ3 with _ | ⟨z0, _ | ⟨rv, _ | ⟨lv, ρ⟩⟩⟩
            change 0 + 0 + Kc * sSup _ ≤ Kc * Bf
            simp only [Nat.zero_add, Expr.eval, Env.get]
            refine Nat.mul_le_mul_left Kc ?_
            let S_vals := {v | ∃ k < Kc, ∃ x ∈ rv.take Kc,
              ∃ acc ∈ gsupp _ A
                (foldML (fun x acc => wireEval fx (.cons x (.cons acc (.cons z0 (.cons rv (.cons lv ρ))))))
                  z0 (rv.take k)),
                v = dynX A Wd fx (.cons x (.cons acc (.cons z0 (.cons rv (.cons lv ρ)))))}
            by_cases hne : S_vals.Nonempty
            · refine csSup_le hne ?_
              rintro _ ⟨k, hk, x, hx, acc, hacc, rfl⟩
              have hxMem : x ∈ rv := List.mem_of_mem_take hx
              have hle : min k rv.length ≤ min Kc rv.length :=
                min_le_min (Nat.le_of_lt hk) le_rfl
              have htake : rv.take k = rv.take (min k rv.length) := by
                rcases Nat.le_total k rv.length with h1 | h2
                · rw [Nat.min_eq_left h1]
                · rw [Nat.min_eq_right h2, List.take_length, List.take_of_length_le h2]
              rw [htake] at hacc
              obtain ⟨hva, hsa⟩ := hfold_inv z0 rv lv ρ hP3 hfit3 (min k rv.length) hle acc hacc
              have hsaOut : Sat enc _ out acc := sat_mono enc _ _ _ _
                (hshOut _ ((Nat.min_le_right _ _).trans hP3.1.2.1)) hsa
              exact hfOut.dyn (.cons x (.cons acc (.cons z0 (.cons rv (.cons lv ρ)))))
                ⟨hP3.1.1, hP3.1.2.2 x hxMem, hsaOut⟩ ⟨hfit3.2.1.2 x hxMem, hva, hfit3⟩
            · have hemp : S_vals = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
              change sSup S_vals ≤ Bf
              rw [hemp]; simp }
      have hzWk : SessOK w enc A Wd
          (fun ρ2 : Env (.list t0 :: .list t0 :: Γ0) =>
            EnvSat enc ε (envTl (envTl ρ2)) ∧ (envHd ρ2).length ≤ m ∧
              ∀ x ∈ envHd ρ2, Sat enc _ rl.1.2 x)
          (liftReE C K Dh encPt encT decT lam I hw0 z).wk2
          (fun _ zv => Sat enc _ rz.1 zv) (aWorkL w H ε z) :=
        (LiftReTabledSOK.SessOK.wk2 (ihz ε hok.2.2.1)).conseq
          (fun _ h => h.1) (fun _ _ _ h => h) le_rfl
      have hmid : SessOK w enc A Wd
          (fun ρ2 : Env (.list t0 :: .list t0 :: Γ0) =>
            EnvSat enc ε (envTl (envTl ρ2)) ∧ (envHd ρ2).length ≤ m ∧
              ∀ x ∈ envHd ρ2, Sat enc _ rl.1.2 x)
          (Comp.bind (liftReE C K Dh encPt encT decT lam I hw0 z).wk2
            (Comp.foldM Kc (.var (.succ .zero)) (.var .zero) fx))
          (fun _ y => Sat enc _ out y) (aWorkL w H ε z + Kc * Bf) :=
        SessOK.bind hzWk (hfold.conseq
          (fun ρ3 h => by rcases ρ3 with _ | ⟨z0, _ | ⟨rv, _ | ⟨lv, ρ⟩⟩⟩; exact h)
          (fun _ _ _ h => h) le_rfl)
      have hflag : (exprFig8QFree l && exprFig8QFree z && exprFig8QFree f) = false := hq
      have hmult : aWorkL w H ε (.foldrB Kc l z f) = aWorkL w H ε l + aWorkL w H ε z + Kc * Bf := by
        simp [aWorkL, hflag, Bf, out, B, m, rl, rz]
      rw [hmult]
      exact (SessOK.bind (ihl ε hok.2.1)
        (SessOK.bind hrev (hmid.conseq
          (fun ρ2 ⟨h1, h2⟩ => ⟨h1.1, h2.1, h2.2⟩) (fun _ _ _ h => h) le_rfl))).conseq
        (fun _ h => h) (fun _ _ _ h => h) (by omega)
  | tconst a iha =>
    intro ε hok
    cases hq : exprFig8QFree (.tconst a) with
    | true => exact liftReE_sound_qFree H hH _ hq ε hok
    | false =>
      rw [liftReE_un_eq (.tconst a) a _ hq rfl]
      exact (liftReE_bind_un (Bop := 0) (.tconst (.var .zero)) (iha ε hok) fun _ _ _ _ sa _ =>
        ⟨trivial, fun _ => sa, Nat.zero_le _⟩).conseq
          (fun _ h => h) (fun _ _ _ h => h) (by dsimp [aWorkL]; omega)
  | tget m i ihm ihi =>
    intro ε hok
    cases hq : exprFig8QFree (.tget m i) with
    | true => exact liftReE_sound_qFree H hH _ hq ε hok
    | false =>
      rw [liftReE_bin_eq (.tget m i) m i _ hq rfl]
      exact liftReE_bind_bin _ (ihm ε hok.1) (ihi ε hok.2) fun _ _ iv _ _ sm _ _ _ =>
        ⟨⟨trivial, trivial⟩, sm iv, rfl⟩
  | tset m i a ihm ihi iha =>
    intro ε hok
    cases hq : exprFig8QFree (.tset m i a) with
    | true => exact liftReE_sound_qFree H hH _ hq ε hok
    | false =>
      have hqf : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
          (liftReX C K Dh encPt encT decT lam (.tset m i a)) = false := by
        rw [qFree_liftReX_eq]; exact hq
      have hEq : liftReE C K Dh encPt encT decT lam I hw0 (.tset m i a) =
          .bind (liftReE C K Dh encPt encT decT lam I hw0 m)
            (.bind (liftReE C K Dh encPt encT decT lam I hw0 i).wk1
              (.bind (liftReE C K Dh encPt encT decT lam I hw0 a).wk2
                (.ret (.tset (.var (.succ (.succ .zero))) (.var (.succ .zero)) (.var .zero))))) := by
        refine (reSamp_drop_congr (guardQ_eq_false hqf) _).trans ?_
        dsimp only [dropSamplePtC, reSampC]
        congr 1; congr 1
        · exact liftRe_rename_aux hw0 (fun _ v => .succ v) _ _ _
        · congr 1; exact liftRe_rename_aux hw0 (fun _ v => .succ (.succ v)) _ _ _
      rw [hEq]
      refine (SessOK.bind (ihm ε hok.1)
        (SessOK.bind ((LiftReTabledSOK.SessOK.wk1 (ihi ε hok.2.1)).conseq
            (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
          (SessOK.bind ((LiftReTabledSOK.SessOK.wk2 (iha ε hok.2.2)).conseq
              (fun _ h => h.1.1) (fun _ _ _ h => h) le_rfl)
            (SessOK.ret A Wd (B := 0)
              (e := (.tset (.var (.succ (.succ .zero))) (.var (.succ .zero)) (.var .zero)))
              (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
              (fun ρ''' hp _ j => by
                rcases ρ''' with _ | ⟨av, _ | ⟨iv, _ | ⟨mv, ρ⟩⟩⟩
                change Sat enc _ _ (if j = iv then av else mv j)
                by_cases hji : j = iv
                · rw [ite_eq_left_of_eq_true _ _ (eq_true hji)]
                  exact sat_max_right enc _ _ _ _ hp.2
                · rw [ite_eq_right_of_eq_false _ _ (eq_false hji)]
                  exact sat_max_left enc _ _ _ _ (hp.1.1.2 j))
              (fun _ _ _ => by simp [exprWork]))))).conseq
        (fun _ h => h) (fun _ _ _ h => h) (by dsimp [aWorkL]; omega)

/-- Convenience wrapper for `liftReE_sound` with an explicit precondition `P`, output shape `U`,
and budget `B`. -/
theorem liftReE_sound_le (H : LiftOpHooks ℓ Pt C Dh encPt encT lam)
    (hH : H.Sound I hw0 enc A Wd)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t)
    (ε : AEnv Γ) (U : Shp t) (B : ℕ)
    (hP : ∀ ρ, P ρ → EnvFitsW w enc ρ → EnvSat enc ε ρ)
    (hok : (aExprL w H ε e).2)
    (hLe : Shp.Le t (aExprL w H ε e).1 U)
    (hB : aWorkL w H ε e ≤ B) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 e)
      (fun _ y => Sat enc t U y) B :=
  LiftReTabledSOK.SessOK.conseqF (liftReE_sound H hH e ε hok) hP
    (fun _ y _ _ hy => sat_mono enc t _ U y hLe hy) hB

end MainWalker

/-! ## 7. Default `sessPureHooks` + `ofCapAndNat` Hook Constructor -/

section PureAndCapHooks

/-- Build `LiftOpHooks` over `atomicFig8Ops` combining `sessPureHooks ℓ Pt` on untabled pure ops
with a caller-provided shape function `tblShp` on tabled (`ptEnc`/`sym`/`grp`) ops (default:
`ofCapAndNat capPrim capNat`). -/
@[expose] def mkFig8OpHooks (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (lam : Pt)
    (tblShp : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).cod o))
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ) :
    LiftOpHooks ℓ Pt C Dh encPt encT lam where
  opShp
    | .inl (.inl p), s => (sessPureHooks ℓ Pt).opShp p s
    | o, s => tblShp o s
  pureIo p s := (sessPureHooks ℓ Pt).opIo p s
  opW := opW

/-- Uniform bit/nat cap version using `ofCapAndNat capPrim capNat` for all tabled op codomains. -/
@[expose] def mkFig8CapHooks (ℓ capPrim capNat : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (lam : Pt)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ) :
    LiftOpHooks ℓ Pt C Dh encPt encT lam :=
  mkFig8OpHooks ℓ Pt C Dh encPt encT lam
    (fun o _ => ofCapAndNat capPrim capNat ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).cod o)) opW

theorem mkFig8OpHooks_sound {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    (Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    (tblShp : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).cod o))
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (hpureW : ∀ (p : AtomicPureOp) s x,
      Sat (aEnc ℓ Pt) _ s x → ValFitsW w (aEnc ℓ Pt) _ x →
      Wd.f (.inl (.inl (.inl (.inl p)))) x ≤ opW (.inl (.inl p)) s)
    (htblW : ∀ (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op)
      (h : (sessTblL ℓ Pt W C K Dh encPt encT decT lam (.inl (.inl o))).isSome = true) s x,
      Sat (aEnc ℓ Pt) _ s x → ValFitsW w (aEnc ℓ Pt) _ x →
      Wd.q (.inl ⟨.inl (.inl o), h⟩) x ≤ opW o s)
    (htblA : ∀ (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op)
      (h : (sessTblL ℓ Pt W C K Dh encPt encT decT lam (.inl (.inl o))).isSome = true) s x,
      Sat (aEnc ℓ Pt) _ s x → ValFitsW w (aEnc ℓ Pt) _ x →
      ∀ y, A (.inl ⟨.inl (.inl o), h⟩) x y →
        ValFitsW w (aEnc ℓ Pt) _ y ∧
          Sat (aEnc ℓ Pt) _ (tblShp o s)
            ((((sessTblL ℓ Pt W C K Dh encPt encT decT lam (.inl (.inl o))).get h).postE []).eval
              (.cons y (.cons x .nil)))) :
    (mkFig8OpHooks ℓ Pt C Dh encPt encT lam tblShp opW).Sound I hw0 (aEnc ℓ Pt) A Wd where
  pure_sound p s x hx := sessPureHooks_sound ℓ Pt hPt p s x hx
  pure_wt := hpureW
  tbl_wt := htblW
  tbl_ans o h s x hx hfx y hy := by
    rcases o with ((_ | (pe | sm)) | grp)
    · simp [sessTblL, sessTbl, fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none'] at h
    · exact htblA (.inl (.inr (.inl pe))) h s x hx hfx y hy
    · exact htblA (.inl (.inr (.inr sm))) h s x hx hfx y hy
    · exact htblA (.inr grp) h s x hx hfx y hy

end PureAndCapHooks

end Computational.Proofs.WordRAM.Session.LiftReExprSOK
