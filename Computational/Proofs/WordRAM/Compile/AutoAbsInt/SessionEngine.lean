/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.OpQuery -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Auto.AbsDomain -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Auto.AbsShape -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Auto.Analyzer -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.AutoAbsInt.RefinedAnalyzer -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.NatRange -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.ReSamp -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFits

/-!
# Session-Scale `AutoAbsInt` Soundness & Compositional Engine (`Compile/AutoAbsInt/SessionEngine`)

Untrusted, proof-only, `std3`-axiom-clean extension to `Compile/AutoAbsInt` scaling abstract
interpretation and proof-producing Hoare/shape walking onto Session reductions (`WordRAM/Session/*`):

1. **`shpBaseAbs` & `NatRange.Shp` ↔ `AutoAbsInt.AbsVal` Isomorphism (§1)**:
   - Exact bridge between `NatRange.Shp` / `NatRange.Sat` / `NatRange.Caps` / `NatRange.AEnv` and
     `AutoAbsInt.AbsVal (shpBaseAbs S enc)` / `AutoOK` / `ShapeOK` / `compQFit`.
2. **Complete Work-Normalized `AutoExprOK` & 13-Constructor `AutoOKAcc` Rules (§2)**:
   - Adds `mulK`, `divK`, `modK`, `appendL`, `mapB`, sharp `min K L` `anyB`/`findB`, and `foldrB`
     for `AutoExprOK`, plus `autoOKAcc_bind_val` (no `AbsVal.Caps` needed — uses `compFitsW_val`),
     standalone `query`, `sample`, `bind_sample`, `iter`, `findM`, `anyM`, `mapM`, `consumeFirstM`,
     `foldM`, and `renameM` for `AutoOKAcc`.
3. **Context-Renaming & `reSampC` Invariance (§3)**:
   - Generic `exprFitsW_renameM`, `wireEval_renameM`, `compFitsW_renameM`, `exprWork_renameM`,
     `dynX_renameM`, `compQFit_renameM`, and `reSampC_renameM` (eliminating per-file duplication).
4. **Fast-Path `noOpB` / `noGrowB` / `noGrowNatB` & Full `ExprShapeOK` / `ShapeOKAcc` Suite (§4)**:
   - O(1) `rfl`-decidable width/work/qFree fast paths (`noOpB`, `noGrowB`, `noGrowNatB`),
   - Complete `ExprShapeOK` rules for pure expression ASTs,
   - Zero-`ValFitsW`-obligation `ShapeOK` / `ShapeOKAcc` rules via `compFitsW_val` (`bind`, `ite`,
     `caseOpt`, `caseSum`, `iter`, `findM`, `anyM`, `mapM`, `consumeFirstM`, `foldM`, `renameM`),
     1-to-1 isomorphic to `Session`'s `SessOK`.
5. **Generic `LiftPipe` & `CompQFit` / `GPost` Compositional Rules (§5)**:
   - Packages any `liftSessReC` / `liftSessReE` / `liftReC` / `liftReE` pipeline into a uniform
     compositional algebra consumed by `SessionWalker.lean`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.AutoAbsInt.SessionEngine

open OracleComp OracleSpec
open _root_.MainSecurity (Fits)
open _root_.ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var consumeFirstML findML anyML foldML
  iterM liftRen mapML)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork foldrX loopX)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl qFree)
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (AbsEnv AbsVal BaseAbs BoolAbs NatAbs
  OptTag SumTag)
open Computational.Proofs.WordRAM.Compile.Auto.AbsShape (ExprShapeOK ShapeOK ShapeOKAcc envHd
  envTl shapeOKAcc_of_shapeOK shapeOK_of_acc)
open Computational.Proofs.WordRAM.Compile.Auto.Analyzer (AutoExprOK AutoOK AutoOKAcc IfAbsHooks
  OpAbsHooks autoExpr_anyB autoExpr_findB autoOKAcc_of_autoOK autoOK_of_acc autoOK_query_hook
  autoOK_sample_hook)
open Computational.Proofs.WordRAM.Compile.AutoAbsInt.RefinedAnalyzer (autoExpr_work_le
  autoOKAcc_used_le)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_val foldML_append_single
  iterM_succ_right)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_coins_subset gsupp_consumeFirstML_mem
  gsupp_findML_mem gsupp_mapML_mem gsupp_query_inr_subset mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  wireEval)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv Caps EnvSat Sat Shp)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)

/-- Definitional reduction of `Env.get` at `Var.zero` (for `dsimp only` in `SessionWalker`). -/
theorem env_get_cons_zero {S : Sig} {a : Ty S} {Γ : List (Ty S)} (x : a.denote) (ρ : Env Γ) :
    (Env.cons x ρ).get Var.zero = x := rfl

/-- Definitional reduction of `Env.get` at `Var.succ` (for `dsimp only` in `SessionWalker`). -/
theorem env_get_cons_succ {S : Sig} {a b : Ty S} {Γ : List (Ty S)} (x : a.denote) (ρ : Env Γ)
    (v : Var Γ b) : (Env.cons x ρ).get v.succ = ρ.get v := rfl

/-- Branch-splitting rule for `NatRange.Sat` on `ite` (zero `split_ifs` dependency). -/
theorem sat_ite {S : Sig} {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S} {s : Shp t}
    {P : Prop} [Decidable P] {a b : t.denote}
    (ht : P → Sat enc t s a) (hf : ¬ P → Sat enc t s b) :
    Sat enc t s (if P then a else b) := by
  by_cases h : P
  · simp only [h, ↓reduceIte]; exact ht h
  · simp only [h, ↓reduceIte]; exact hf h

/-! ## §1. `shpBaseAbs` & Exact `NatRange.Shp` ↔ `AutoAbsInt.AbsVal` Bridge -/

section ShpBridge

variable {S : Sig} {enc : (b : S.Base) → S.den b → List Bool}

/-- Base-sort abstract domain mirroring `NatRange.Shp` (`Dom _ := Nat × Nat`: `(szCap, encCap)`). -/
@[expose] def shpBaseAbs (S : Sig) (enc : (b : S.Base) → S.den b → List Bool) : BaseAbs S enc where
  Dom := fun _ => Nat × Nat
  bot := fun _ => (0, 0)
  join := fun _ a b => (max a.1 b.1, max a.2 b.2)
  sub := fun _ a b => (a.1 - b.1, a.2 - b.2)
  addMul := fun _ a n d => (a.1 + n * d.1, a.2 + n * d.2)
  Le := fun _ a b => a.1 ≤ b.1 ∧ a.2 ≤ b.2
  encCap := fun _ a => a.2
  Sat := fun b a v => S.sz b v ≤ a.1 ∧ (enc b v).length ≤ a.2
  le_refl := fun _ _ => ⟨Nat.le_refl _, Nat.le_refl _⟩
  le_trans := fun _ _ _ _ h1 h2 => ⟨Nat.le_trans h1.1 h2.1, Nat.le_trans h1.2 h2.2⟩
  le_join_left := fun _ _ _ => ⟨Nat.le_max_left _ _, Nat.le_max_left _ _⟩
  le_join_right := fun _ _ _ => ⟨Nat.le_max_right _ _, Nat.le_max_right _ _⟩
  addMul_mono := fun _ _ d _ _ h =>
    ⟨Nat.add_le_add_left (Nat.mul_le_mul_right d.1 h) _,
     Nat.add_le_add_left (Nat.mul_le_mul_right d.2 h) _⟩
  le_addMul := fun _ a _ _ => ⟨Nat.le_add_right a.1 _, Nat.le_add_right a.2 _⟩
  sat_mono := fun _ _ _ _ h hv => ⟨Nat.le_trans hv.1 h.1, Nat.le_trans hv.2 h.2⟩
  enc_le := fun _ _ _ hv => hv.2

/-- Embed any `NatRange.Shp t` into `AbsVal (shpBaseAbs S enc) t`. -/
@[expose] def absValOfShp : (t : Ty S) → Shp t → AbsVal (shpBaseAbs S enc) t
  | .base _, s => s
  | .unit, _ => ()
  | .bool, _ => .top
  | .nat, n => ⟨n, false⟩
  | .opt t, s => (.any, absValOfShp t s)
  | .prod t u, s => (absValOfShp t s.1, absValOfShp u s.2)
  | .sum t u, s => (.any, absValOfShp t s.1, absValOfShp u s.2)
  | .list t, s => (s.1, absValOfShp t s.2)
  | .tbl t, s => absValOfShp t s

/-- Embed any `NatRange.AEnv Γ` into `AbsEnv (shpBaseAbs S enc) Γ`. -/
@[expose] def absEnvOfAEnv : {Γ : List (Ty S)} → AEnv Γ → AbsEnv (shpBaseAbs S enc) Γ
  | [], .nil => .nil
  | t :: _, .cons s ε => .cons (absValOfShp t s) (absEnvOfAEnv ε)

theorem sat_absValOfShp_of_natRange (w : Nat) :
    ∀ (t : Ty S) (s : Shp t) (v : t.denote),
      Sat enc t s v → AbsVal.Sat (shpBaseAbs S enc) w t (absValOfShp (enc := enc) t s) v
  | .base _, _, _, h => h
  | .unit, _, _, _ => trivial
  | .bool, _, _, _ => trivial
  | .nat, _, _, h => h
  | .opt _, _, none, _ => trivial
  | .opt t, s, some x, h => sat_absValOfShp_of_natRange w t s x h
  | .prod t u, s, v, h =>
      ⟨sat_absValOfShp_of_natRange w t s.1 v.1 h.1, sat_absValOfShp_of_natRange w u s.2 v.2 h.2⟩
  | .sum t _, s, .inl x, h => sat_absValOfShp_of_natRange w t s.1 x h
  | .sum _ u, s, .inr y, h => sat_absValOfShp_of_natRange w u s.2 y h
  | .list t, s, _, h => ⟨h.1, fun x hx => sat_absValOfShp_of_natRange w t s.2 x (h.2 x hx)⟩
  | .tbl t, s, m, h => fun i _ => sat_absValOfShp_of_natRange w t s (m i) (h i)

theorem natRange_of_sat_absValOfShp (w : Nat) :
    ∀ (t : Ty S) (s : Shp t) (v : t.denote),
      t.NoTbl → AbsVal.Sat (shpBaseAbs S enc) w t (absValOfShp (enc := enc) t s) v → Sat enc t s v
  | .base _, _, _, _, h => h
  | .unit, _, _, _, _ => trivial
  | .bool, _, _, _, _ => trivial
  | .nat, _, _, _, h => h
  | .opt _, _, none, _, _ => trivial
  | .opt t, s, some x, ht, h => natRange_of_sat_absValOfShp w t s x ht h
  | .prod t u, s, v, ht, h =>
      ⟨natRange_of_sat_absValOfShp w t s.1 v.1 ht.1 h.1,
       natRange_of_sat_absValOfShp w u s.2 v.2 ht.2 h.2⟩
  | .sum t _, s, .inl x, ht, h => natRange_of_sat_absValOfShp w t s.1 x ht.1 h
  | .sum _ u, s, .inr y, ht, h => natRange_of_sat_absValOfShp w u s.2 y ht.2 h
  | .list t, s, _, ht, h =>
      ⟨h.1, fun x hx => natRange_of_sat_absValOfShp w t s.2 x ht (h.2 x hx)⟩
  | .tbl _, _, _, ht, _ => nomatch ht

theorem caps_absValOfShp_iff (w : Nat) :
    ∀ (t : Ty S) (s : Shp t),
      AbsVal.Caps (shpBaseAbs S enc) w t (absValOfShp (enc := enc) t s) ↔ Caps w t s
  | .base _, _ => Iff.rfl
  | .unit, _ => Iff.rfl
  | .bool, _ => Iff.rfl
  | .nat, _ => Iff.rfl
  | .opt t, s => by
      dsimp only [absValOfShp, AbsVal.Caps, Caps]
      simp [caps_absValOfShp_iff w t s]
  | .prod t u, s => and_congr (caps_absValOfShp_iff w t s.1) (caps_absValOfShp_iff w u s.2)
  | .sum t u, s => by
      dsimp only [absValOfShp, AbsVal.Caps, Caps]
      simp [caps_absValOfShp_iff w t s.1, caps_absValOfShp_iff w u s.2]
  | .list t, s => and_congr Iff.rfl (caps_absValOfShp_iff w t s.2)
  | .tbl t, s => caps_absValOfShp_iff w t s

theorem le_absValOfShp_iff :
    ∀ (t : Ty S) (a b : Shp t),
      AbsVal.Le (shpBaseAbs S enc) t (absValOfShp (enc := enc) t a)
        (absValOfShp (enc := enc) t b) ↔ Shp.Le t a b
  | .base _, _, _ => Iff.rfl
  | .unit, _, _ => Iff.rfl
  | .bool, _, _ => Iff.rfl
  | .nat, _, _ => by
      dsimp only [absValOfShp, AbsVal.Le, NatAbs.Le, Shp.Le]
      simp
  | .opt t, a, b => by
      dsimp only [absValOfShp, AbsVal.Le, OptTag.Le, Shp.Le]
      simp [le_absValOfShp_iff t a b]
  | .prod t u, a, b => and_congr (le_absValOfShp_iff t a.1 b.1) (le_absValOfShp_iff u a.2 b.2)
  | .sum t u, a, b => by
      dsimp only [absValOfShp, AbsVal.Le, SumTag.Le, Shp.Le]
      simp [le_absValOfShp_iff t a.1 b.1, le_absValOfShp_iff u a.2 b.2]
  | .list t, a, b => and_congr Iff.rfl (le_absValOfShp_iff t a.2 b.2)
  | .tbl t, a, b => le_absValOfShp_iff t a b

theorem sat_absEnvOfAEnv_of_envSat (w : Nat) :
    ∀ {Γ : List (Ty S)} (ε : AEnv Γ) (ρ : Env Γ),
      EnvSat enc ε ρ → AbsEnv.Sat (shpBaseAbs S enc) w (absEnvOfAEnv (enc := enc) ε) ρ
  | [], .nil, .nil, _ => trivial
  | t :: _, .cons s ε, .cons v ρ, h =>
      ⟨sat_absValOfShp_of_natRange w t s v h.1, sat_absEnvOfAEnv_of_envSat w ε ρ h.2⟩

/-- Extract a `ShapeOK` with `NatRange.Sat` output directly from `AutoOK` over `shpBaseAbs`. -/
theorem shapeOK_of_autoOK_shp {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : Nat} {A : AnsPred I} {Qdom : ∀ g : I.Tag, (I.dom g).denote → Prop} {W : SiteD O I}
    {Γ : List (Ty S)} {t : Ty S} {ε : AEnv Γ} {c : Comp O I Γ t} {s : Shp t} {B : Nat}
    (ht : t.NoTbl)
    (h : AutoOK w enc (shpBaseAbs S enc) A Qdom W (absEnvOfAEnv ε) c (absValOfShp t s) B) :
    ShapeOK w enc A W (EnvSat enc ε) c (fun _ y => Sat enc t s y) B where
  fits ρ hP hF := (h ρ hF (sat_absEnvOfAEnv_of_envSat w ε ρ hP)).1
  post ρ hP hF y hy :=
    natRange_of_sat_absValOfShp w t s y ht ((h ρ hF (sat_absEnvOfAEnv_of_envSat w ε ρ hP)).2.1 y hy)
  dyn ρ hP hF := (h ρ hF (sat_absEnvOfAEnv_of_envSat w ε ρ hP)).2.2.2

end ShpBridge

/-! ## §2. Context-Renaming & `reSampC` Invariance -/

section RenameInvariance

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

private theorem env_liftRen {Γ Δ : List (Ty S)} {a : Ty S}
    {ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u} {ρ : Env Γ} {ρ' : Env Δ}
    (hξ : ∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) (x : a.denote) :
    ∀ ⦃u⦄ (v : Var (a :: Γ) u), (Env.cons x ρ').get (liftRen ξ v) = (Env.cons x ρ).get v
  | _, .zero => rfl
  | _, .succ v => hξ v

theorem exprFitsW_renameM (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) {Δ : List (Ty S)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (ρ : Env Γ) (ρ' : Env Δ),
      (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) →
      (exprFitsW w enc (e.renameM ξ) ρ' ↔ exprFitsW w enc e ρ)
  | _, _, .var _, _, _, _, _, _ | _, _, .unit, _, _, _, _, _
  | _, _, .bool _, _, _, _, _, _ | _, _, .nat _, _, _, _, _, _
  | _, _, .none, _, _, _, _, _ | _, _, .nil, _, _, _, _, _ => Iff.rfl
  | _, _, .add a b, _, ξ, ρ, ρ', hξ => by
      simp only [Expr.renameM, exprFitsW, Expr.renameM_eval a hξ, Expr.renameM_eval b hξ,
        exprFitsW_renameM w enc a ξ ρ ρ' hξ, exprFitsW_renameM w enc b ξ ρ ρ' hξ]
  | _, _, .sub a b, _, ξ, ρ, ρ', hξ | _, _, .lt a b, _, ξ, ρ, ρ', hξ
  | _, _, .eqN a b, _, ξ, ρ, ρ', hξ | _, _, .and a b, _, ξ, ρ, ρ', hξ
  | _, _, .pair a b, _, ξ, ρ, ρ', hξ | _, _, .take a b, _, ξ, ρ, ρ', hξ
  | _, _, .tget a b, _, ξ, ρ, ρ', hξ => by
      simp only [Expr.renameM, exprFitsW,
        exprFitsW_renameM w enc a ξ ρ ρ' hξ, exprFitsW_renameM w enc b ξ ρ ρ' hξ]
  | _, _, .cons a b, _, ξ, ρ, ρ', hξ => by
      simp only [Expr.renameM, exprFitsW, Expr.renameM_eval b hξ,
        exprFitsW_renameM w enc a ξ ρ ρ' hξ, exprFitsW_renameM w enc b ξ ρ ρ' hξ]
  | _, _, .appendL _ a b, _, ξ, ρ, ρ', hξ => by
      simp only [Expr.renameM, exprFitsW,
        exprFitsW_renameM w enc a ξ ρ ρ' hξ, exprFitsW_renameM w enc b ξ ρ ρ' hξ]
  | _, _, .mulK _ a, _, ξ, ρ, ρ', hξ => by
      simp only [Expr.renameM, exprFitsW, Expr.renameM_eval a hξ,
        exprFitsW_renameM w enc a ξ ρ ρ' hξ]
  | _, _, .divK _ a, _, ξ, ρ, ρ', hξ | _, _, .modK _ a, _, ξ, ρ, ρ', hξ
  | _, _, .not a, _, ξ, ρ, ρ', hξ | _, _, .fst a, _, ξ, ρ, ρ', hξ
  | _, _, .snd a, _, ξ, ρ, ρ', hξ | _, _, .inl a, _, ξ, ρ, ρ', hξ
  | _, _, .inr a, _, ξ, ρ, ρ', hξ | _, _, .some a, _, ξ, ρ, ρ', hξ
  | _, _, .len a, _, ξ, ρ, ρ', hξ | _, _, .tconst a, _, ξ, ρ, ρ', hξ => by
      simp only [Expr.renameM, exprFitsW, exprFitsW_renameM w enc a ξ ρ ρ' hξ]
  | _, _, .op _ a, _, ξ, ρ, ρ', hξ => by
      simp only [Expr.renameM, exprFitsW, Expr.renameM_eval a hξ,
        exprFitsW_renameM w enc a ξ ρ ρ' hξ]
  | _, _, .ite c a b, _, ξ, ρ, ρ', hξ => by
      simp only [Expr.renameM, exprFitsW, Expr.renameM_eval c hξ,
        exprFitsW_renameM w enc c ξ ρ ρ' hξ]
      cases c.eval ρ <;>
        simp [exprFitsW_renameM w enc a ξ ρ ρ' hξ, exprFitsW_renameM w enc b ξ ρ ρ' hξ]
  | _, _, .tset c a b, _, ξ, ρ, ρ', hξ => by
      simp only [Expr.renameM, exprFitsW,
        exprFitsW_renameM w enc c ξ ρ ρ' hξ, exprFitsW_renameM w enc a ξ ρ ρ' hξ,
        exprFitsW_renameM w enc b ξ ρ ρ' hξ]
  | _, _, .caseOpt e n s, _, ξ, ρ, ρ', hξ => by
      simp only [Expr.renameM, exprFitsW, Expr.renameM_eval e hξ,
        exprFitsW_renameM w enc e ξ ρ ρ' hξ]
      cases e.eval ρ with
      | none => simp [exprFitsW_renameM w enc n ξ ρ ρ' hξ]
      | some x => simp [exprFitsW_renameM w enc s (liftRen ξ) (.cons x ρ) (.cons x ρ')
          (env_liftRen hξ x)]
  | _, _, .caseSum e l r, _, ξ, ρ, ρ', hξ => by
      simp only [Expr.renameM, exprFitsW, Expr.renameM_eval e hξ,
        exprFitsW_renameM w enc e ξ ρ ρ' hξ]
      cases e.eval ρ with
      | inl x => simp [exprFitsW_renameM w enc l (liftRen ξ) (.cons x ρ) (.cons x ρ')
          (env_liftRen hξ x)]
      | inr y => simp [exprFitsW_renameM w enc r (liftRen ξ) (.cons y ρ) (.cons y ρ')
          (env_liftRen hξ y)]
  | _, _, .letE e b, _, ξ, ρ, ρ', hξ => by
      simp only [Expr.renameM, exprFitsW, Expr.renameM_eval e hξ,
        exprFitsW_renameM w enc e ξ ρ ρ' hξ,
        exprFitsW_renameM w enc b (liftRen ξ) (.cons (e.eval ρ) ρ) (.cons (e.eval ρ) ρ')
          (env_liftRen hξ _)]
  | _, _, .findB _ l p, _, ξ, ρ, ρ', hξ | _, _, .anyB _ l p, _, ξ, ρ, ρ', hξ
  | _, _, .mapB _ l p, _, ξ, ρ, ρ', hξ => by
      simp only [Expr.renameM, exprFitsW, Expr.renameM_eval l hξ,
        exprFitsW_renameM w enc l ξ ρ ρ' hξ]
      exact and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun x _ =>
        exprFitsW_renameM w enc p (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
  | _, _, .foldrB _ l z f, _, ξ, ρ, ρ', hξ => by
      have hf : (fun y acc => (f.renameM (liftRen (liftRen ξ))).eval (.cons y (.cons acc ρ'))) =
          (fun y acc => f.eval (.cons y (.cons acc ρ))) :=
        funext fun y => funext fun acc =>
          Expr.renameM_eval f (env_liftRen (env_liftRen hξ acc) y)
      simp only [Expr.renameM, exprFitsW, Expr.renameM_eval l hξ, Expr.renameM_eval z hξ, hf,
        exprFitsW_renameM w enc l ξ ρ ρ' hξ, exprFitsW_renameM w enc z ξ ρ ρ' hξ]
      exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        forall_congr' fun _ => forall_congr' fun x => imp_congr_right fun _ =>
          exprFitsW_renameM w enc f (liftRen (liftRen ξ)) _ _
            (env_liftRen (env_liftRen hξ _) x)

theorem exprWork_renameM (wf : (o : O.Op) → (O.dom o).denote → Nat) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) {Δ : List (Ty S)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (ρ : Env Γ) (ρ' : Env Δ),
      (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) →
      exprWork wf (e.renameM ξ) ρ' = exprWork wf e ρ
  | _, _, .var _, _, _, _, _, _ | _, _, .unit, _, _, _, _, _
  | _, _, .bool _, _, _, _, _, _ | _, _, .nat _, _, _, _, _, _
  | _, _, .none, _, _, _, _, _ | _, _, .nil, _, _, _, _, _ => rfl
  | _, _, .add a b, _, ξ, ρ, ρ', hξ | _, _, .sub a b, _, ξ, ρ, ρ', hξ
  | _, _, .lt a b, _, ξ, ρ, ρ', hξ | _, _, .eqN a b, _, ξ, ρ, ρ', hξ
  | _, _, .and a b, _, ξ, ρ, ρ', hξ | _, _, .pair a b, _, ξ, ρ, ρ', hξ
  | _, _, .cons a b, _, ξ, ρ, ρ', hξ | _, _, .take a b, _, ξ, ρ, ρ', hξ
  | _, _, .appendL _ a b, _, ξ, ρ, ρ', hξ | _, _, .tget a b, _, ξ, ρ, ρ', hξ => by
      simp only [Expr.renameM, exprWork,
        exprWork_renameM wf a ξ ρ ρ' hξ, exprWork_renameM wf b ξ ρ ρ' hξ]
  | _, _, .mulK _ a, _, ξ, ρ, ρ', hξ | _, _, .divK _ a, _, ξ, ρ, ρ', hξ
  | _, _, .modK _ a, _, ξ, ρ, ρ', hξ | _, _, .not a, _, ξ, ρ, ρ', hξ
  | _, _, .fst a, _, ξ, ρ, ρ', hξ | _, _, .snd a, _, ξ, ρ, ρ', hξ
  | _, _, .inl a, _, ξ, ρ, ρ', hξ | _, _, .inr a, _, ξ, ρ, ρ', hξ
  | _, _, .some a, _, ξ, ρ, ρ', hξ | _, _, .len a, _, ξ, ρ, ρ', hξ
  | _, _, .tconst a, _, ξ, ρ, ρ', hξ => by
      simp only [Expr.renameM, exprWork, exprWork_renameM wf a ξ ρ ρ' hξ]
  | _, _, .op _ a, _, ξ, ρ, ρ', hξ => by
      simp only [Expr.renameM, exprWork, Expr.renameM_eval a hξ, exprWork_renameM wf a ξ ρ ρ' hξ]
  | _, _, .ite c a b, _, ξ, ρ, ρ', hξ | _, _, .tset c a b, _, ξ, ρ, ρ', hξ => by
      simp only [Expr.renameM, exprWork,
        exprWork_renameM wf c ξ ρ ρ' hξ, exprWork_renameM wf a ξ ρ ρ' hξ,
        exprWork_renameM wf b ξ ρ ρ' hξ]
  | _, _, .caseOpt e n s, _, ξ, ρ, ρ', hξ => by
      simp only [Expr.renameM, exprWork, Expr.renameM_eval e hξ, exprWork_renameM wf e ξ ρ ρ' hξ]
      cases e.eval ρ with
      | none => simp [exprWork_renameM wf n ξ ρ ρ' hξ]
      | some x => simp [exprWork_renameM wf s (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)]
  | _, _, .caseSum e l r, _, ξ, ρ, ρ', hξ => by
      simp only [Expr.renameM, exprWork, Expr.renameM_eval e hξ, exprWork_renameM wf e ξ ρ ρ' hξ]
      cases e.eval ρ with
      | inl x => simp [exprWork_renameM wf l (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)]
      | inr y => simp [exprWork_renameM wf r (liftRen ξ) (.cons y ρ) (.cons y ρ') (env_liftRen hξ y)]
  | _, _, .letE e b, _, ξ, ρ, ρ', hξ => by
      simp only [Expr.renameM, exprWork, Expr.renameM_eval e hξ, exprWork_renameM wf e ξ ρ ρ' hξ,
        exprWork_renameM wf b (liftRen ξ) (.cons (e.eval ρ) ρ) (.cons (e.eval ρ) ρ') (env_liftRen hξ _)]
  | _, _, .findB _ l p, _, ξ, ρ, ρ', hξ | _, _, .anyB _ l p, _, ξ, ρ, ρ', hξ
  | _, _, .mapB _ l p, _, ξ, ρ, ρ', hξ => by
      have hp : (fun x => exprWork wf (p.renameM (liftRen ξ)) (.cons x ρ')) =
          (fun x => exprWork wf p (.cons x ρ)) :=
        funext fun x => exprWork_renameM wf p (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
      simp only [Expr.renameM, exprWork, Expr.renameM_eval l hξ, exprWork_renameM wf l ξ ρ ρ' hξ, hp]
  | _, _, .foldrB _ l z f, _, ξ, ρ, ρ', hξ => by
      have hfEval : (fun y acc => (f.renameM (liftRen (liftRen ξ))).eval (.cons y (.cons acc ρ'))) =
          (fun y acc => f.eval (.cons y (.cons acc ρ))) :=
        funext fun y => funext fun acc => Expr.renameM_eval f (env_liftRen (env_liftRen hξ acc) y)
      have hfWork : (fun y acc => exprWork wf (f.renameM (liftRen (liftRen ξ)))
            (.cons y (.cons acc ρ'))) =
          (fun y acc => exprWork wf f (.cons y (.cons acc ρ))) :=
        funext fun y => funext fun acc =>
          exprWork_renameM wf f (liftRen (liftRen ξ)) (.cons y (.cons acc ρ))
            (.cons y (.cons acc ρ')) (env_liftRen (env_liftRen hξ acc) y)
      simp only [Expr.renameM, exprWork, Expr.renameM_eval l hξ, Expr.renameM_eval z hξ,
        exprWork_renameM wf l ξ ρ ρ' hξ, exprWork_renameM wf z ξ ρ ρ' hξ, hfEval, hfWork]

theorem wireEval_renameM :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) {Δ : List (Ty S)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (ρ : Env Γ) (ρ' : Env Δ),
      (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) →
      wireEval (c.renameM ξ) ρ' = wireEval c ρ
  | _, _, .ret e, _, _, _, _, hξ => by simp only [Comp.renameM, wireEval, Expr.renameM_eval e hξ]
  | _, _, .sample _ e, _, _, _, _, hξ => by simp only [Comp.renameM, wireEval, Expr.renameM_eval e hξ]
  | _, _, .query _ e, _, _, _, _, hξ => by dsimp only [Comp.renameM, wireEval]; rw [Expr.renameM_eval e hξ]
  | _, _, .bind c k, _, ξ, ρ, ρ', hξ => by
      simp only [Comp.renameM, wireEval, wireEval_renameM c ξ ρ ρ' hξ]
      exact bind_congr fun x => wireEval_renameM k (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
  | _, _, .ite b c d, _, ξ, ρ, ρ', hξ => by
      simp only [Comp.renameM, wireEval, Expr.renameM_eval b hξ,
        wireEval_renameM c ξ ρ ρ' hξ, wireEval_renameM d ξ ρ ρ' hξ]
  | _, _, .caseOpt e n s, _, ξ, ρ, ρ', hξ => by
      simp only [Comp.renameM, wireEval, Expr.renameM_eval e hξ]
      cases e.eval ρ with
      | none => exact wireEval_renameM n ξ ρ ρ' hξ
      | some x => exact wireEval_renameM s (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
  | _, _, .caseSum e l r, _, ξ, ρ, ρ', hξ => by
      simp only [Comp.renameM, wireEval, Expr.renameM_eval e hξ]
      cases e.eval ρ with
      | inl x => exact wireEval_renameM l (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
      | inr y => exact wireEval_renameM r (liftRen ξ) (.cons y ρ) (.cons y ρ') (env_liftRen hξ y)
  | _, _, .iter _ e body, _, ξ, ρ, ρ', hξ => by
      have hb : (fun a => wireEval (body.renameM (liftRen ξ)) (.cons a ρ')) =
          (fun a => wireEval body (.cons a ρ)) :=
        funext fun a => wireEval_renameM body (liftRen ξ) (.cons a ρ) (.cons a ρ') (env_liftRen hξ a)
      simp only [Comp.renameM, wireEval, Expr.renameM_eval e hξ, hb]
  | _, _, .findM _ l p, _, ξ, ρ, ρ', hξ | _, _, .anyM _ l p, _, ξ, ρ, ρ', hξ
  | _, _, .mapM _ l p, _, ξ, ρ, ρ', hξ => by
      have hp : (fun x => wireEval (p.renameM (liftRen ξ)) (.cons x ρ')) =
          (fun x => wireEval p (.cons x ρ)) :=
        funext fun x => wireEval_renameM p (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
      simp only [Comp.renameM, wireEval, Expr.renameM_eval l hξ, hp]
  | _, _, .consumeFirstM _ l p mk, _, ξ, ρ, ρ', hξ => by
      have hp : (fun x => wireEval (p.renameM (liftRen ξ)) (.cons x ρ')) =
          (fun x => wireEval p (.cons x ρ)) :=
        funext fun x => wireEval_renameM p (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
      have hmk : (fun x => (mk.renameM (liftRen ξ)).eval (.cons x ρ')) =
          (fun x => mk.eval (.cons x ρ)) :=
        funext fun x => Expr.renameM_eval mk (env_liftRen hξ x)
      simp only [Comp.renameM, wireEval, Expr.renameM_eval l hξ, hp, hmk]
  | _, _, .foldM _ l z f, _, ξ, ρ, ρ', hξ => by
      have hf : (fun x acc => wireEval (f.renameM (liftRen (liftRen ξ))) (.cons x (.cons acc ρ'))) =
          (fun x acc => wireEval f (.cons x (.cons acc ρ))) :=
        funext fun x => funext fun acc =>
          wireEval_renameM f (liftRen (liftRen ξ)) (.cons x (.cons acc ρ))
            (.cons x (.cons acc ρ')) (env_liftRen (env_liftRen hξ acc) x)
      simp only [Comp.renameM, wireEval, Expr.renameM_eval l hξ, Expr.renameM_eval z hξ, hf]

theorem compFitsW_renameM (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) {Δ : List (Ty S)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (ρ : Env Γ) (ρ' : Env Δ),
      (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) →
      (compFitsW w enc A (c.renameM ξ) ρ' ↔ compFitsW w enc A c ρ)
  | _, _, .ret e, _, ξ, ρ, ρ', hξ => exprFitsW_renameM w enc e ξ ρ ρ' hξ
  | _, _, .sample _ e, _, ξ, ρ, ρ', hξ | _, _, .query _ e, _, ξ, ρ, ρ', hξ => by
      simp only [Comp.renameM, compFitsW, Expr.renameM_eval e hξ, exprFitsW_renameM w enc e ξ ρ ρ' hξ]
  | _, _, .bind c k, _, ξ, ρ, ρ', hξ => by
      simp only [Comp.renameM, compFitsW, wireEval_renameM c ξ ρ ρ' hξ,
        compFitsW_renameM w enc A c ξ ρ ρ' hξ]
      exact and_congr_right fun _ => forall₂_congr fun x _ => and_congr_right fun _ =>
        compFitsW_renameM w enc A k (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
  | _, _, .ite b c d, _, ξ, ρ, ρ', hξ => by
      simp only [Comp.renameM, compFitsW, Expr.renameM_eval b hξ, exprFitsW_renameM w enc b ξ ρ ρ' hξ]
      cases b.eval ρ <;>
        simp [compFitsW_renameM w enc A c ξ ρ ρ' hξ, compFitsW_renameM w enc A d ξ ρ ρ' hξ]
  | _, _, .caseOpt e n s, _, ξ, ρ, ρ', hξ => by
      simp only [Comp.renameM, compFitsW, Expr.renameM_eval e hξ, exprFitsW_renameM w enc e ξ ρ ρ' hξ]
      cases e.eval ρ with
      | none => simp [compFitsW_renameM w enc A n ξ ρ ρ' hξ]
      | some x => simp [compFitsW_renameM w enc A s (liftRen ξ) (.cons x ρ) (.cons x ρ')
          (env_liftRen hξ x)]
  | _, _, .caseSum e l r, _, ξ, ρ, ρ', hξ => by
      simp only [Comp.renameM, compFitsW, Expr.renameM_eval e hξ, exprFitsW_renameM w enc e ξ ρ ρ' hξ]
      cases e.eval ρ with
      | inl x => simp [compFitsW_renameM w enc A l (liftRen ξ) (.cons x ρ) (.cons x ρ')
          (env_liftRen hξ x)]
      | inr y => simp [compFitsW_renameM w enc A r (liftRen ξ) (.cons y ρ) (.cons y ρ')
          (env_liftRen hξ y)]
  | _, _, .iter _ e body, _, ξ, ρ, ρ', hξ => by
      have hb : (fun a => wireEval (body.renameM (liftRen ξ)) (.cons a ρ')) =
          (fun a => wireEval body (.cons a ρ)) :=
        funext fun a => wireEval_renameM body (liftRen ξ) (.cons a ρ) (.cons a ρ') (env_liftRen hξ a)
      simp only [Comp.renameM, compFitsW, Expr.renameM_eval e hξ, hb,
        exprFitsW_renameM w enc e ξ ρ ρ' hξ]
      exact and_congr_right fun _ => and_congr_right fun _ =>
        forall₂_congr fun _ _ => forall₂_congr fun a _ => and_congr_right fun _ =>
          compFitsW_renameM w enc A body (liftRen ξ) (.cons a ρ) (.cons a ρ') (env_liftRen hξ a)
  | _, _, .findM _ l p, _, ξ, ρ, ρ', hξ | _, _, .anyM _ l p, _, ξ, ρ, ρ', hξ => by
      simp only [Comp.renameM, compFitsW, Expr.renameM_eval l hξ, exprFitsW_renameM w enc l ξ ρ ρ' hξ]
      exact and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun x _ =>
        compFitsW_renameM w enc A p (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
  | _, _, .mapM _ l f, _, ξ, ρ, ρ', hξ => by
      simp only [Comp.renameM, compFitsW, Expr.renameM_eval l hξ, exprFitsW_renameM w enc l ξ ρ ρ' hξ]
      exact and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun x _ =>
        compFitsW_renameM w enc A f (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
  | _, _, .consumeFirstM _ l p mk, _, ξ, ρ, ρ', hξ => by
      simp only [Comp.renameM, compFitsW, Expr.renameM_eval l hξ, exprFitsW_renameM w enc l ξ ρ ρ' hξ]
      exact and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun x _ =>
        and_congr
          (compFitsW_renameM w enc A p (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x))
          (exprFitsW_renameM w enc mk (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x))
  | _, _, .foldM _ l z f, _, ξ, ρ, ρ', hξ => by
      have hf : (fun x acc => wireEval (f.renameM (liftRen (liftRen ξ))) (.cons x (.cons acc ρ'))) =
          (fun x acc => wireEval f (.cons x (.cons acc ρ))) :=
        funext fun x => funext fun acc =>
          wireEval_renameM f (liftRen (liftRen ξ)) (.cons x (.cons acc ρ))
            (.cons x (.cons acc ρ')) (env_liftRen (env_liftRen hξ acc) x)
      simp only [Comp.renameM, compFitsW, Expr.renameM_eval l hξ, Expr.renameM_eval z hξ, hf,
        exprFitsW_renameM w enc l ξ ρ ρ' hξ, exprFitsW_renameM w enc z ξ ρ ρ' hξ]
      exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        forall₂_congr fun _ _ => forall_congr' fun x => imp_congr_right fun _ =>
          forall₂_congr fun acc _ => and_congr_right fun _ =>
            compFitsW_renameM w enc A f (liftRen (liftRen ξ)) (.cons x (.cons acc ρ))
              (.cons x (.cons acc ρ')) (env_liftRen (env_liftRen hξ acc) x)

theorem dynX_renameM (A : AnsPred I) (W : SiteD O I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) {Δ : List (Ty S)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (ρ : Env Γ) (ρ' : Env Δ),
      (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) →
      dynX A W (c.renameM ξ) ρ' = dynX A W c ρ
  | _, _, .ret e, _, ξ, ρ, ρ', hξ => exprWork_renameM W.f e ξ ρ ρ' hξ
  | _, _, .sample _ e, _, ξ, ρ, ρ', hξ | _, _, .query _ e, _, ξ, ρ, ρ', hξ => by
      simp only [Comp.renameM, dynX, Expr.renameM_eval e hξ, exprWork_renameM W.f e ξ ρ ρ' hξ]
  | _, _, .bind c k, _, ξ, ρ, ρ', hξ => by
      have hk : (fun x => dynX A W (k.renameM (liftRen ξ)) (.cons x ρ')) =
          (fun x => dynX A W k (.cons x ρ)) :=
        funext fun x => dynX_renameM A W k (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
      simp only [Comp.renameM, dynX, wireEval_renameM c ξ ρ ρ' hξ,
        dynX_renameM A W c ξ ρ ρ' hξ, hk]
  | _, _, .ite b c d, _, ξ, ρ, ρ', hξ => by
      simp only [Comp.renameM, dynX, Expr.renameM_eval b hξ, exprWork_renameM W.f b ξ ρ ρ' hξ,
        dynX_renameM A W c ξ ρ ρ' hξ, dynX_renameM A W d ξ ρ ρ' hξ]
  | _, _, .caseOpt e n s, _, ξ, ρ, ρ', hξ => by
      simp only [Comp.renameM, dynX, Expr.renameM_eval e hξ, exprWork_renameM W.f e ξ ρ ρ' hξ]
      cases e.eval ρ with
      | none => simp [dynX_renameM A W n ξ ρ ρ' hξ]
      | some x => simp [dynX_renameM A W s (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)]
  | _, _, .caseSum e l r, _, ξ, ρ, ρ', hξ => by
      simp only [Comp.renameM, dynX, Expr.renameM_eval e hξ, exprWork_renameM W.f e ξ ρ ρ' hξ]
      cases e.eval ρ with
      | inl x => simp [dynX_renameM A W l (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)]
      | inr y => simp [dynX_renameM A W r (liftRen ξ) (.cons y ρ) (.cons y ρ') (env_liftRen hξ y)]
  | _, _, .iter _ e body, _, ξ, ρ, ρ', hξ => by
      have hbw : (fun a => wireEval (body.renameM (liftRen ξ)) (.cons a ρ')) =
          (fun a => wireEval body (.cons a ρ)) :=
        funext fun a => wireEval_renameM body (liftRen ξ) (.cons a ρ) (.cons a ρ') (env_liftRen hξ a)
      have hbd : ∀ a, dynX A W (body.renameM (liftRen ξ)) (.cons a ρ') = dynX A W body (.cons a ρ) :=
        fun a => dynX_renameM A W body (liftRen ξ) (.cons a ρ) (.cons a ρ') (env_liftRen hξ a)
      simp only [Comp.renameM, dynX, Expr.renameM_eval e hξ, exprWork_renameM W.f e ξ ρ ρ' hξ,
        hbw, hbd]
  | _, _, .findM _ l p, _, ξ, ρ, ρ', hξ | _, _, .anyM _ l p, _, ξ, ρ, ρ', hξ
  | _, _, .mapM _ l p, _, ξ, ρ, ρ', hξ => by
      have hp : (fun x => dynX A W (p.renameM (liftRen ξ)) (.cons x ρ')) =
          (fun x => dynX A W p (.cons x ρ)) :=
        funext fun x => dynX_renameM A W p (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
      simp only [Comp.renameM, dynX, Expr.renameM_eval l hξ, exprWork_renameM W.f l ξ ρ ρ' hξ, hp]
  | _, _, .consumeFirstM _ l p mk, _, ξ, ρ, ρ', hξ => by
      have hp : ∀ x, dynX A W (p.renameM (liftRen ξ)) (.cons x ρ') = dynX A W p (.cons x ρ) :=
        fun x => dynX_renameM A W p (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
      have hmk : ∀ x, exprWork W.f (mk.renameM (liftRen ξ)) (.cons x ρ') = exprWork W.f mk (.cons x ρ) :=
        fun x => exprWork_renameM W.f mk (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
      simp only [Comp.renameM, dynX, Expr.renameM_eval l hξ, exprWork_renameM W.f l ξ ρ ρ' hξ,
        hp, hmk]
  | _, _, .foldM _ l z f, _, ξ, ρ, ρ', hξ => by
      have hfw : (fun x acc => wireEval (f.renameM (liftRen (liftRen ξ))) (.cons x (.cons acc ρ'))) =
          (fun x acc => wireEval f (.cons x (.cons acc ρ))) :=
        funext fun x => funext fun acc =>
          wireEval_renameM f (liftRen (liftRen ξ)) (.cons x (.cons acc ρ))
            (.cons x (.cons acc ρ')) (env_liftRen (env_liftRen hξ acc) x)
      have hfd : ∀ x acc, dynX A W (f.renameM (liftRen (liftRen ξ))) (.cons x (.cons acc ρ')) =
          dynX A W f (.cons x (.cons acc ρ)) :=
        fun x acc =>
          dynX_renameM A W f (liftRen (liftRen ξ)) (.cons x (.cons acc ρ))
            (.cons x (.cons acc ρ')) (env_liftRen (env_liftRen hξ acc) x)
      simp only [Comp.renameM, dynX, Expr.renameM_eval l hξ, Expr.renameM_eval z hξ,
        exprWork_renameM W.f l ξ ρ ρ' hξ, exprWork_renameM W.f z ξ ρ ρ' hξ, hfw, hfd]

theorem compQFit_renameM (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) {Δ : List (Ty S)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (ρ : Env Γ) (ρ' : Env Δ),
      (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) →
      (compQFit A Q (c.renameM ξ) ρ' ↔ compQFit A Q c ρ)
  | _, _, .ret _, _, _, _, _, _ | _, _, .sample _ _, _, _, _, _, _ => Iff.rfl
  | _, _, .query _ e, _, _, _, _, hξ => by simp only [Comp.renameM, compQFit, Expr.renameM_eval e hξ]
  | _, _, .bind c k, _, ξ, ρ, ρ', hξ => by
      simp only [Comp.renameM, compQFit, wireEval_renameM c ξ ρ ρ' hξ,
        compQFit_renameM A Q c ξ ρ ρ' hξ]
      exact and_congr_right fun _ => forall₂_congr fun x _ =>
        compQFit_renameM A Q k (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
  | _, _, .ite b c d, _, ξ, ρ, ρ', hξ => by
      simp only [Comp.renameM, compQFit, Expr.renameM_eval b hξ]
      cases b.eval ρ <;>
        simp [compQFit_renameM A Q c ξ ρ ρ' hξ, compQFit_renameM A Q d ξ ρ ρ' hξ]
  | _, _, .caseOpt e n s, _, ξ, ρ, ρ', hξ => by
      simp only [Comp.renameM, compQFit, Expr.renameM_eval e hξ]
      cases e.eval ρ with
      | none => exact compQFit_renameM A Q n ξ ρ ρ' hξ
      | some x => exact compQFit_renameM A Q s (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
  | _, _, .caseSum e l r, _, ξ, ρ, ρ', hξ => by
      simp only [Comp.renameM, compQFit, Expr.renameM_eval e hξ]
      cases e.eval ρ with
      | inl x => exact compQFit_renameM A Q l (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
      | inr y => exact compQFit_renameM A Q r (liftRen ξ) (.cons y ρ) (.cons y ρ') (env_liftRen hξ y)
  | _, _, .iter _ e body, _, ξ, ρ, ρ', hξ => by
      have hb : (fun a => wireEval (body.renameM (liftRen ξ)) (.cons a ρ')) =
          (fun a => wireEval body (.cons a ρ)) :=
        funext fun a => wireEval_renameM body (liftRen ξ) (.cons a ρ) (.cons a ρ') (env_liftRen hξ a)
      simp only [Comp.renameM, compQFit, Expr.renameM_eval e hξ, hb]
      exact forall₂_congr fun _ _ => forall₂_congr fun a _ =>
        compQFit_renameM A Q body (liftRen ξ) (.cons a ρ) (.cons a ρ') (env_liftRen hξ a)
  | _, _, .findM _ l p, _, ξ, ρ, ρ', hξ | _, _, .anyM _ l p, _, ξ, ρ, ρ', hξ
  | _, _, .mapM _ l p, _, ξ, ρ, ρ', hξ | _, _, .consumeFirstM _ l p _, _, ξ, ρ, ρ', hξ => by
      simp only [Comp.renameM, compQFit, Expr.renameM_eval l hξ]
      exact forall₂_congr fun x _ =>
        compQFit_renameM A Q p (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
  | _, _, .foldM _ l z f, _, ξ, ρ, ρ', hξ => by
      have hf : (fun x acc => wireEval (f.renameM (liftRen (liftRen ξ))) (.cons x (.cons acc ρ'))) =
          (fun x acc => wireEval f (.cons x (.cons acc ρ))) :=
        funext fun x => funext fun acc =>
          wireEval_renameM f (liftRen (liftRen ξ)) (.cons x (.cons acc ρ))
            (.cons x (.cons acc ρ')) (env_liftRen (env_liftRen hξ acc) x)
      simp only [Comp.renameM, compQFit, Expr.renameM_eval l hξ, Expr.renameM_eval z hξ, hf]
      exact forall₂_congr fun _ _ => forall_congr' fun x => imp_congr_right fun _ =>
        forall₂_congr fun acc _ =>
          compQFit_renameM A Q f (liftRen (liftRen ξ)) (.cons x (.cons acc ρ))
            (.cons x (.cons acc ρ')) (env_liftRen (env_liftRen hξ acc) x)

theorem reSampC_renameM (f : SampFn I) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      reSampC f (c.renameM ξ) = (reSampC f c).renameM ξ
  | _, _, _, _, .ret _ | _, _, _, _, .query _ _ | _, _, _, _, .sample _ _ => rfl
  | _, _, _, ξ, .bind c k =>
      congrArg₂ Comp.bind (reSampC_renameM f ξ c) (reSampC_renameM f (liftRen ξ) k)
  | _, _, _, ξ, .ite b c d =>
      congrArg₂ (Comp.ite (b.renameM ξ)) (reSampC_renameM f ξ c) (reSampC_renameM f ξ d)
  | _, _, _, ξ, .caseOpt e n s =>
      congrArg₂ (Comp.caseOpt (e.renameM ξ)) (reSampC_renameM f ξ n) (reSampC_renameM f (liftRen ξ) s)
  | _, _, _, ξ, .caseSum e l r =>
      congrArg₂ (Comp.caseSum (e.renameM ξ)) (reSampC_renameM f (liftRen ξ) l)
        (reSampC_renameM f (liftRen ξ) r)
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

end RenameInvariance

/-! ## §3. Complete Work-Normalized `AutoExprOK` & 13-Constructor `AutoOKAcc` Rules -/

section FullAutoRules

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {B : BaseAbs S enc}
  {opW : (o : O.Op) → (O.dom o).denote → Nat}
  {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {W : SiteD O I}

private theorem loopX_le_min_mul {α : Type} (K M : Nat) (xs : List α) {f : α → Nat}
    (hf : ∀ x ∈ xs.take K, f x ≤ M) :
    loopX K xs f ≤ min K xs.length * M := by
  unfold loopX
  have hsum : ∀ (ys : List α), (∀ x ∈ ys, f x ≤ M) → (ys.map f).sum ≤ ys.length * M := by
    intro ys hys
    induction ys with
    | nil => simp
    | cons y ys ih =>
        have h1 := hys y List.mem_cons_self
        have h2 := ih fun x hx => hys x (List.mem_cons_of_mem y hx)
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        omega
  have h1 := hsum (xs.take K) hf
  rw [List.length_take] at h1
  exact h1

theorem autoExpr_mulK_work {Γ : List (Ty S)} {ε : AbsEnv B Γ} {k : Nat} {a : Expr O Γ .nat}
    {aa : NatAbs} {wa wOut : Nat}
    (hk : Fits w k) (ha : AutoExprOK w enc B opW ε a aa wa)
    (hf : Fits w (k * aa.cap)) (hw : wa ≤ wOut) :
    AutoExprOK w enc B opW ε (.mulK k a) ⟨k * aa.cap, false⟩ wOut := fun ρ hF hρ => by
  obtain ⟨fa, sa, hwa⟩ := ha ρ hF hρ
  exact ⟨⟨hk, fa, Nat.lt_of_le_of_lt (Nat.mul_le_mul_left k sa) hf⟩,
    Nat.mul_le_mul_left k sa, Nat.le_trans hwa hw⟩

theorem autoExpr_divK_work {Γ : List (Ty S)} {ε : AbsEnv B Γ} {k : Nat} {a : Expr O Γ .nat}
    {aa : NatAbs} {wa wOut : Nat}
    (hk : Fits w k) (ha : AutoExprOK w enc B opW ε a aa wa) (hw : wa ≤ wOut) :
    AutoExprOK w enc B opW ε (.divK k a) aa wOut := fun ρ hF hρ => by
  obtain ⟨fa, sa, hwa⟩ := ha ρ hF hρ
  exact ⟨⟨hk, fa⟩, Nat.le_trans (Nat.div_le_self _ k) sa, Nat.le_trans hwa hw⟩

theorem autoExpr_modK_work {Γ : List (Ty S)} {ε : AbsEnv B Γ} {k : Nat} {a : Expr O Γ .nat}
    {aa : NatAbs} {wa wOut : Nat}
    (hk : Fits w k) (ha : AutoExprOK w enc B opW ε a aa wa) (hw : wa ≤ wOut) :
    AutoExprOK w enc B opW ε (.modK k a) aa wOut := fun ρ hF hρ => by
  obtain ⟨fa, sa, hwa⟩ := ha ρ hF hρ
  exact ⟨⟨hk, fa⟩, Nat.le_trans (Nat.mod_le _ k) sa, Nat.le_trans hwa hw⟩

theorem autoExpr_appendL_work {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ}
    {K : Nat} {a b : Expr O Γ (.list t)} {La Lb wa wb wOut : Nat} {aa ab U : AbsVal B t}
    (hK : Fits w K)
    (ha : AutoExprOK w enc B opW ε a (La, aa) wa)
    (hb : AutoExprOK w enc B opW ε b (Lb, ab) wb)
    (hla : AbsVal.Le B t aa U) (hlb : AbsVal.Le B t ab U)
    (hw : wa + wb ≤ wOut) :
    AutoExprOK w enc B opW ε (.appendL K a b) (min K (La + Lb), U) wOut := fun ρ hF hρ => by
  obtain ⟨fa, sa, hwa⟩ := ha ρ hF hρ
  obtain ⟨fb, sb, hwb⟩ := hb ρ hF hρ
  refine ⟨⟨hK, fa, fb⟩, ⟨?_, fun x hx => ?_⟩, Nat.le_trans (Nat.add_le_add hwa hwb) hw⟩
  · dsimp only [Expr.eval]
    rw [List.length_take, List.length_append]
    exact min_le_min (Nat.le_refl K) (Nat.add_le_add sa.1 sb.1)
  · dsimp only [Expr.eval] at hx
    rcases List.mem_append.1 (List.mem_of_mem_take hx) with hxa | hxb
    · exact AbsVal.sat_mono B w t aa U x hla (sa.2 x hxa)
    · exact AbsVal.sat_mono B w t ab U x hlb (sb.2 x hxb)

theorem autoExpr_anyB_sharp_work {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ}
    {K : Nat} {l : Expr O Γ (.list t)} {p : Expr O (t :: Γ) .bool}
    {L wl wp wOut : Nat} {ae : AbsVal B t} {bp : BoolAbs}
    (hK : Fits w K)
    (hl : AutoExprOK w enc B opW ε l (L, ae) wl)
    (hp : AutoExprOK w enc B opW (.cons ae ε) p bp wp)
    (hw : wl + min K L * wp ≤ wOut) :
    AutoExprOK w enc B opW ε (.anyB K l p) .top wOut :=
  autoExpr_work_le (autoExpr_anyB hK hl hp) hw

theorem autoExpr_findB_sharp_work {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ}
    {K : Nat} {l : Expr O Γ (.list t)} {p : Expr O (t :: Γ) .bool}
    {L wl wp wOut : Nat} {ae : AbsVal B t} {bp : BoolAbs}
    (hK : Fits w K)
    (hl : AutoExprOK w enc B opW ε l (L, ae) wl)
    (hp : AutoExprOK w enc B opW (.cons ae ε) p bp wp)
    (hw : wl + min K L * wp ≤ wOut) :
    AutoExprOK w enc B opW ε (.findB K l p) (.any, ae) wOut :=
  autoExpr_work_le (autoExpr_findB hK hl hp) hw

theorem autoExpr_mapB_work {Γ : List (Ty S)} {t u : Ty S} {ε : AbsEnv B Γ}
    {K : Nat} {l : Expr O Γ (.list t)} {f : Expr O (t :: Γ) u}
    {L wl wf wOut : Nat} {ae : AbsVal B t} {au : AbsVal B u}
    (hK : Fits w K)
    (hl : AutoExprOK w enc B opW ε l (L, ae) wl)
    (hf : AutoExprOK w enc B opW (.cons ae ε) f au wf)
    (hw : wl + min K L * wf ≤ wOut) :
    AutoExprOK w enc B opW ε (.mapB K l f) (min K L, au) wOut := fun ρ hF hρ => by
  obtain ⟨fl, sl, hwl⟩ := hl ρ hF hρ
  have hvl := exprFitsW_val w enc l ρ hF fl
  refine ⟨⟨hK, fl, fun x hx => (hf (.cons x ρ) ⟨hvl.2 x (List.mem_of_mem_take hx), hF⟩
      ⟨sl.2 x (List.mem_of_mem_take hx), hρ⟩).1⟩,
    ⟨?_, fun y hy => ?_⟩, ?_⟩
  · dsimp only [Expr.eval]
    rw [List.length_map, List.length_take]
    exact min_le_min (Nat.le_refl K) sl.1
  · dsimp only [Expr.eval] at hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact (hf (.cons x ρ) ⟨hvl.2 x (List.mem_of_mem_take hx), hF⟩
      ⟨sl.2 x (List.mem_of_mem_take hx), hρ⟩).2.1
  · dsimp only [exprWork]
    have hloop := loopX_le_min_mul K wf (l.eval ρ) fun x hx =>
      (hf (.cons x ρ) ⟨hvl.2 x (List.mem_of_mem_take hx), hF⟩
        ⟨sl.2 x (List.mem_of_mem_take hx), hρ⟩).2.2
    have hmin : min K (l.eval ρ).length ≤ min K L := min_le_min (Nat.le_refl K) sl.1
    exact Nat.le_trans (Nat.add_le_add hwl (hloop.trans (Nat.mul_le_mul_right wf hmin))) hw

theorem autoExpr_foldrB_const_work {Γ : List (Ty S)} {t u : Ty S} {ε : AbsEnv B Γ}
    {K : Nat} {l : Expr O Γ (.list t)} {z : Expr O Γ u} {f : Expr O (t :: u :: Γ) u}
    {L wl wz wf wOut : Nat} {ae : AbsVal B t} {az U : AbsVal B u}
    (hK : Fits w K)
    (hl : AutoExprOK w enc B opW ε l (L, ae) wl)
    (hz : AutoExprOK w enc B opW ε z az wz)
    (hzLe : AbsVal.Le B u az U)
    (hf : AutoExprOK w enc B opW (.cons ae (.cons U ε)) f U wf)
    (hw : wl + wz + min K L * wf ≤ wOut) :
    AutoExprOK w enc B opW ε (.foldrB K l z f) U wOut := fun ρ hF hρ => by
  obtain ⟨fl, sl, hwl⟩ := hl ρ hF hρ
  obtain ⟨fz, sz, hwz⟩ := hz ρ hF hρ
  have hvl := exprFitsW_val w enc l ρ hF fl
  have hvz := exprFitsW_val w enc z ρ hF fz
  have hStep : ∀ (ys : List t.denote),
      (∀ x ∈ ys, ValFitsW w enc t x ∧ AbsVal.Sat B w t ae x) →
      (ValFitsW w enc u (ys.foldr (fun y acc => f.eval (.cons y (.cons acc ρ))) (z.eval ρ)) ∧
       AbsVal.Sat B w u U (ys.foldr (fun y acc => f.eval (.cons y (.cons acc ρ))) (z.eval ρ)) ∧
       foldrX (fun y acc => f.eval (.cons y (.cons acc ρ)))
         (fun y acc => exprWork opW f (.cons y (.cons acc ρ))) ys (z.eval ρ) ≤ ys.length * wf) := by
    intro ys hys
    induction ys with
    | nil => exact ⟨hvz, AbsVal.sat_mono B w u az U _ hzLe sz, Nat.zero_le _⟩
    | cons x xs ih =>
        obtain ⟨hvacc, hsacc, hwx⟩ := ih fun y hy => hys y (List.mem_cons_of_mem x hy)
        obtain ⟨hvx, hsx⟩ := hys x List.mem_cons_self
        let acc := xs.foldr (fun y a => f.eval (.cons y (.cons a ρ))) (z.eval ρ)
        obtain ⟨ff, sf, hwf⟩ := hf (.cons x (.cons acc ρ)) ⟨hvx, hvacc, hF⟩ ⟨hsx, hsacc, hρ⟩
        refine ⟨exprFitsW_val w enc f (.cons x (.cons acc ρ)) ⟨hvx, hvacc, hF⟩ ff, sf, ?_⟩
        dsimp only [acc] at hwf
        simp only [foldrX, List.length_cons, Nat.succ_mul]
        omega
  have hTakeAll : ∀ x ∈ (l.eval ρ).take K, ValFitsW w enc t x ∧ AbsVal.Sat B w t ae x :=
    fun x hx => ⟨hvl.2 x (List.mem_of_mem_take hx), sl.2 x (List.mem_of_mem_take hx)⟩
  have hFull := hStep ((l.eval ρ).take K) hTakeAll
  refine ⟨⟨hK, fl, fz, fun j x hx => ?_⟩, hFull.2.1, ?_⟩
  · have hmem : x ∈ (l.eval ρ).take K := List.mem_of_getElem? hx
    have hdrop : ∀ y ∈ ((l.eval ρ).take K).drop (j + 1),
        ValFitsW w enc t y ∧ AbsVal.Sat B w t ae y :=
      fun y hy => hTakeAll y (List.mem_of_mem_drop hy)
    obtain ⟨hvacc, hsacc, _⟩ := hStep (((l.eval ρ).take K).drop (j + 1)) hdrop
    obtain ⟨hvx, hsx⟩ := hTakeAll x hmem
    let acc := (((l.eval ρ).take K).drop (j + 1)).foldr (fun y a => f.eval (.cons y (.cons a ρ))) (z.eval ρ)
    exact (hf (.cons x (.cons acc ρ)) ⟨hvx, hvacc, hF⟩ ⟨hsx, hsacc, hρ⟩).1
  · dsimp only [exprWork]
    have hlen : ((l.eval ρ).take K).length ≤ min K L := by
      rw [List.length_take]; exact min_le_min (Nat.le_refl K) sl.1
    have hfx := hFull.2.2.trans (Nat.mul_le_mul_right wf hlen)
    omega

private def pullEnv {Δ : List (Ty S)} (ρ' : Env Δ) :
    ∀ {Γ₀ : List (Ty S)}, (∀ ⦃u⦄, Var Γ₀ u → Var Δ u) → Env Γ₀
  | [], _ => .nil
  | _ :: _, ξ₀ => .cons (ρ'.get (ξ₀ .zero)) (pullEnv ρ' fun _ v => ξ₀ (.succ v))

private theorem pullEnv_get {Δ : List (Ty S)} (ρ' : Env Δ) :
    ∀ {Γ₀ : List (Ty S)} (ξ₀ : ∀ ⦃u⦄, Var Γ₀ u → Var Δ u) ⦃u⦄ (v : Var Γ₀ u),
      (pullEnv ρ' ξ₀).get v = ρ'.get (ξ₀ v)
  | _ :: _, _, _, .zero => rfl
  | _ :: _, ξ₀, _, .succ v => pullEnv_get ρ' (fun _ v' => ξ₀ (.succ v')) v

private theorem valFitsW_env_get :
    ∀ {Δ : List (Ty S)} (ρ : Env Δ), EnvFitsW w enc ρ →
      ∀ ⦃u⦄ (v : Var Δ u), ValFitsW w enc u (ρ.get v)
  | _ :: _, .cons _ _, hF, _, .zero => hF.1
  | _ :: _, .cons _ ρ, hF, _, .succ v => valFitsW_env_get ρ hF.2 v

private theorem pullEnv_fitsW {Δ : List (Ty S)} (ρ' : Env Δ) (hF' : EnvFitsW w enc ρ') :
    ∀ {Γ₀ : List (Ty S)} (ξ₀ : ∀ ⦃u⦄, Var Γ₀ u → Var Δ u),
      EnvFitsW w enc (pullEnv ρ' ξ₀)
  | [], _ => trivial
  | _ :: _, ξ₀ => ⟨valFitsW_env_get ρ' hF' (ξ₀ .zero), pullEnv_fitsW ρ' hF' (fun _ v => ξ₀ (.succ v))⟩

private theorem pullEnv_sat {Δ : List (Ty S)} {ε' : AbsEnv B Δ} (ρ' : Env Δ)
    (hρ' : AbsEnv.Sat B w ε' ρ') :
    ∀ {Γ₀ : List (Ty S)} (ε₀ : AbsEnv B Γ₀) (ξ₀ : ∀ ⦃u⦄, Var Γ₀ u → Var Δ u),
      (∀ ⦃u⦄ (v : Var Γ₀ u), AbsVal.Le B u (AbsEnv.get B ε' (ξ₀ v)) (AbsEnv.get B ε₀ v)) →
      AbsEnv.Sat B w ε₀ (pullEnv ρ' ξ₀)
  | [], .nil, _, _ => trivial
  | _ :: _, .cons _ ε₀, ξ₀, hle =>
      ⟨AbsVal.sat_mono B w _ _ _ _ (hle .zero) (AbsEnv.sat_get B w ε' ρ' (ξ₀ .zero) hρ'),
       pullEnv_sat ρ' hρ' ε₀ (fun _ v => ξ₀ (.succ v)) (fun _ v => hle (.succ v))⟩

theorem autoExpr_renameM {Γ Δ : List (Ty S)} {t : Ty S}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {ε : AbsEnv B Γ} {ε' : AbsEnv B Δ}
    {e : Expr O Γ t} {U : AbsVal B t} {we : Nat}
    (hξ : ∀ ⦃u⦄ (v : Var Γ u), AbsVal.Le B u (AbsEnv.get B ε' (ξ v)) (AbsEnv.get B ε v))
    (he : AutoExprOK w enc B opW ε e U we) :
    AutoExprOK w enc B opW ε' (e.renameM ξ) U we := fun ρ' hF' hρ' => by
  obtain ⟨fe, se, hwe⟩ := he (pullEnv ρ' ξ) (pullEnv_fitsW ρ' hF' ξ) (pullEnv_sat ρ' hρ' ε ξ hξ)
  have hmatch : ∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = (pullEnv ρ' ξ).get v :=
    fun _ v => (pullEnv_get ρ' ξ v).symm
  refine ⟨(exprFitsW_renameM w enc e ξ (pullEnv ρ' ξ) ρ' hmatch).2 fe, ?_, ?_⟩
  · rw [Expr.renameM_eval e hmatch]; exact se
  · rw [exprWork_renameM opW e ξ (pullEnv ρ' ξ) ρ' hmatch]; exact hwe

/-- **General `AutoOKAcc.bind` WITHOUT `AbsVal.Caps`!** Uses `compFitsW_val` to obtain `ValFitsW`
on intermediate bind values automatically. -/
theorem autoOKAcc_bind_val {Γ : List (Ty S)} {a t : Ty S} {ε : AbsEnv B Γ}
    {c : Comp O I Γ a} {k : Comp O I (a :: Γ) t}
    {Ua : AbsVal B a} {U : AbsVal B t} {wc used used' cap : Nat}
    (hc : AutoOK w enc B A Q W ε c Ua wc)
    (hused : used + wc ≤ used')
    (hcap_le : used' ≤ cap)
    (hk : AutoOKAcc w enc B A Q W (.cons Ua ε) k U used' cap) :
    AutoOKAcc w enc B A Q W ε (.bind c k) U used cap := fun ρ hF hρ => by
  obtain ⟨fc, sc, qc, hwc⟩ := hc ρ hF hρ
  refine ⟨⟨fc, fun x hx =>
      have hvx := compFitsW_val w enc A c ρ hF fc x hx
      ⟨hvx, (hk (.cons x ρ) ⟨hvx, hF⟩ ⟨sc x hx, hρ⟩).1⟩⟩,
    fun y hy => by
      dsimp only [wireEval] at hy
      obtain ⟨x, hx, hyk⟩ := mem_gsupp_bind hy
      have hvx := compFitsW_val w enc A c ρ hF fc x hx
      exact (hk (.cons x ρ) ⟨hvx, hF⟩ ⟨sc x hx, hρ⟩).2.1 y hyk,
    ⟨qc, fun x hx =>
      have hvx := compFitsW_val w enc A c ρ hF fc x hx
      (hk (.cons x ρ) ⟨hvx, hF⟩ ⟨sc x hx, hρ⟩).2.2.1⟩,
    ?_⟩
  dsimp only [dynX]
  have hsup : sSup ((fun x => dynX A W k (.cons x ρ)) '' gsupp I A (wireEval c ρ)) ≤ cap - used' := by
    refine csSup_le' ?_
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    have hvx := compFitsW_val w enc A c ρ hF fc x hx
    have hwk := (hk (.cons x ρ) ⟨hvx, hF⟩ ⟨sc x hx, hρ⟩).2.2.2
    omega
  omega

theorem autoOKAcc_query_acc (G : IfAbsHooks I B) (hQ : G.QuerySound w A Q W.q) (g : I.Tag)
    {Γ : List (Ty S)} {ε : AbsEnv B Γ} {e : Expr O Γ (I.dom g)}
    {a : AbsVal B (I.dom g)} {U : AbsVal B (I.cod g)} {we used cap : Nat}
    (he : AutoExprOK w enc B W.f ε e a we)
    (out : AbsVal B (I.cod g)) (qw : Nat)
    (hdom : G.qDomCond g a)
    (hout : G.ansVal g a = out) (hwork : G.qWork g a = qw)
    (hcap : AbsVal.Caps B w (I.cod g) out)
    (hle : AbsVal.Le B (I.cod g) out U)
    (hw : used + (we + qw) ≤ cap) :
    AutoOKAcc w enc B A Q W ε (.query g e) U used cap :=
  autoOKAcc_of_autoOK (autoOK_query_hook G hQ g he out qw hdom hout hwork hcap) hle hw

theorem autoOKAcc_sample_acc (G : IfAbsHooks I B) (hS : G.SmpSound w W.s) (s : I.smp.Samp)
    {Γ : List (Ty S)} {ε : AbsEnv B Γ} {e : Expr O Γ (I.smp.sDom s)}
    {a : AbsVal B (I.smp.sDom s)} {U : AbsVal B (I.smp.sTy s)} {we used cap : Nat}
    (he : AutoExprOK w enc B W.f ε e a we)
    (out : AbsVal B (I.smp.sTy s)) (sw : Nat)
    (hcond : G.smpCond s a)
    (hout : G.smpVal s a = out) (hwork : G.smpWork s a = sw)
    (hcap : AbsVal.Caps B w (I.smp.sTy s) out)
    (hle : AbsVal.Le B (I.smp.sTy s) out U)
    (hw : used + (we + sw) ≤ cap) :
    AutoOKAcc w enc B A Q W ε (.sample s e) U used cap :=
  autoOKAcc_of_autoOK (autoOK_sample_hook G hS s he out sw hcond hout hwork hcap) hle hw

theorem autoOKAcc_bind_sample_acc (G : IfAbsHooks I B) (hS : G.SmpSound w W.s) (s : I.smp.Samp)
    {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ}
    {e : Expr O Γ (I.smp.sDom s)} {k : Comp O I (I.smp.sTy s :: Γ) t}
    {a : AbsVal B (I.smp.sDom s)} {U : AbsVal B t} {we used used' cap : Nat}
    (he : AutoExprOK w enc B W.f ε e a we)
    (out : AbsVal B (I.smp.sTy s)) (sw : Nat)
    (hcond : G.smpCond s a)
    (hout : G.smpVal s a = out) (hwork : G.smpWork s a = sw)
    (hcap : AbsVal.Caps B w (I.smp.sTy s) out)
    (hused : used + (we + sw) ≤ used')
    (hcap_le : used' ≤ cap)
    (hk : AutoOKAcc w enc B A Q W (.cons out ε) k U used' cap) :
    AutoOKAcc w enc B A Q W ε (.bind (.sample s e) k) U used cap :=
  autoOKAcc_bind_val (autoOK_sample_hook G hS s he out sw hcond hout hwork hcap) hused hcap_le hk

private theorem exprCompile_loopX_le_min_mul {α : Type} (K M : Nat) (xs : List α) {f : α → Nat}
    (hf : ∀ x ∈ xs.take K, f x ≤ M) :
    Computational.Proofs.WordRAM.Compile.ExprCompile.loopX K xs f ≤ min K xs.length * M :=
  loopX_le_min_mul K M xs hf

theorem autoOKAcc_iter_const_acc {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ}
    {n : Nat} {e : Expr O Γ t} {body : Comp O I (t :: Γ) t}
    {ae Inv U : AbsVal B t} {we wb used cap : Nat}
    (hn : Fits w n)
    (he : AutoExprOK w enc B W.f ε e ae we)
    (hinit : AbsVal.Le B t ae Inv)
    (hbody : AutoOK w enc B A Q W (.cons Inv ε) body Inv wb)
    (hout : AbsVal.Le B t Inv U)
    (hw : used + (we + n * wb) ≤ cap) :
    AutoOKAcc w enc B A Q W ε (.iter n e body) U used cap := fun ρ hF hρ => by
  obtain ⟨fe, se, hwe⟩ := he ρ hF hρ
  have hve := exprFitsW_val w enc e ρ hF fe
  have hReach : ∀ (k : Nat) (s : t.denote), ValFitsW w enc t s → AbsVal.Sat B w t Inv s →
      ∀ a ∈ gsupp I A (iterM (fun u => wireEval body (.cons u ρ)) k s),
        ValFitsW w enc t a ∧ AbsVal.Sat B w t Inv a := by
    intro k
    induction k with
    | zero =>
        intro s hvs hss a ha
        cases mem_gsupp_pure ha
        exact ⟨hvs, hss⟩
    | succ k ih =>
        intro s hvs hss a ha
        dsimp only [iterM] at ha
        obtain ⟨a₀, ha₀, ha₁⟩ := mem_gsupp_bind ha
        obtain ⟨fb, sb, _, _⟩ := hbody (.cons s ρ) ⟨hvs, hF⟩ ⟨hss, hρ⟩
        exact ih a₀ (compFitsW_val w enc A body (.cons s ρ) ⟨hvs, hF⟩ fb a₀ ha₀) (sb a₀ ha₀) a ha₁
  have hInv0 : AbsVal.Sat B w t Inv (e.eval ρ) := AbsVal.sat_mono B w t ae Inv _ hinit se
  refine ⟨⟨hn, fe, fun k _ a ha =>
      let ⟨hva, hsa⟩ := hReach k (e.eval ρ) hve hInv0 a ha
      ⟨hva, (hbody (.cons a ρ) ⟨hva, hF⟩ ⟨hsa, hρ⟩).1⟩⟩,
    fun y hy => AbsVal.sat_mono B w t Inv U y hout (hReach n (e.eval ρ) hve hInv0 y hy).2,
    fun k _ a ha =>
      let ⟨hva, hsa⟩ := hReach k (e.eval ρ) hve hInv0 a ha
      (hbody (.cons a ρ) ⟨hva, hF⟩ ⟨hsa, hρ⟩).2.2.1,
    ?_⟩
  dsimp only [dynX]
  have hsup : sSup {v | ∃ k < n, ∃ a ∈ gsupp I A
      (iterM (fun u => wireEval body (.cons u ρ)) k (e.eval ρ)),
      v = dynX A W body (.cons a ρ)} ≤ wb := by
    refine csSup_le' ?_
    rintro _ ⟨k, _, a, ha, rfl⟩
    let ⟨hva, hsa⟩ := hReach k (e.eval ρ) hve hInv0 a ha
    exact (hbody (.cons a ρ) ⟨hva, hF⟩ ⟨hsa, hρ⟩).2.2.2
  have hmul := Nat.mul_le_mul_left n hsup
  omega

theorem autoOKAcc_findM_acc {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ}
    {K : Nat} {l : Expr O Γ (.list t)} {p : Comp O I (t :: Γ) .bool}
    {L wl wp used cap : Nat} {ae : AbsVal B t} {bp : BoolAbs} {U : AbsVal B (.opt t)}
    (hK : Fits w K)
    (hl : AutoExprOK w enc B W.f ε l (L, ae) wl)
    (hp : AutoOK w enc B A Q W (.cons ae ε) p bp wp)
    (hout : AbsVal.Le B (.opt t) (.any, ae) U)
    (hw : used + (wl + min K L * wp) ≤ cap) :
    AutoOKAcc w enc B A Q W ε (.findM K l p) U used cap := fun ρ hF hρ => by
  obtain ⟨fl, sl, hwl⟩ := hl ρ hF hρ
  have hvl := exprFitsW_val w enc l ρ hF fl
  refine ⟨⟨hK, fl, fun x hx => (hp (.cons x ρ) ⟨hvl.2 x (List.mem_of_mem_take hx), hF⟩
      ⟨sl.2 x (List.mem_of_mem_take hx), hρ⟩).1⟩,
    fun y hy => AbsVal.sat_mono B w (.opt t) (.any, ae) U y hout (by
      cases y with
      | none => trivial
      | some x =>
          exact sl.2 x (List.mem_of_mem_take (gsupp_findML_mem A _ ((l.eval ρ).take K) x hy))),
    fun x hx => (hp (.cons x ρ) ⟨hvl.2 x (List.mem_of_mem_take hx), hF⟩
      ⟨sl.2 x (List.mem_of_mem_take hx), hρ⟩).2.2.1,
    ?_⟩
  dsimp only [dynX]
  have hloop := exprCompile_loopX_le_min_mul K wp (l.eval ρ) fun x hx =>
    (hp (.cons x ρ) ⟨hvl.2 x (List.mem_of_mem_take hx), hF⟩
      ⟨sl.2 x (List.mem_of_mem_take hx), hρ⟩).2.2.2
  have hmin : min K (l.eval ρ).length ≤ min K L := min_le_min (Nat.le_refl K) sl.1
  have hmul := hloop.trans (Nat.mul_le_mul_right wp hmin)
  omega

theorem autoOKAcc_anyM_acc {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ}
    {K : Nat} {l : Expr O Γ (.list t)} {p : Comp O I (t :: Γ) .bool}
    {L wl wp used cap : Nat} {ae : AbsVal B t} {bp : BoolAbs} {U : AbsVal B .bool}
    (hK : Fits w K)
    (hl : AutoExprOK w enc B W.f ε l (L, ae) wl)
    (hp : AutoOK w enc B A Q W (.cons ae ε) p bp wp)
    (hout : AbsVal.Le B .bool .top U)
    (hw : used + (wl + min K L * wp) ≤ cap) :
    AutoOKAcc w enc B A Q W ε (.anyM K l p) U used cap := fun ρ hF hρ => by
  obtain ⟨fl, sl, hwl⟩ := hl ρ hF hρ
  have hvl := exprFitsW_val w enc l ρ hF fl
  refine ⟨⟨hK, fl, fun x hx => (hp (.cons x ρ) ⟨hvl.2 x (List.mem_of_mem_take hx), hF⟩
      ⟨sl.2 x (List.mem_of_mem_take hx), hρ⟩).1⟩,
    fun y _ => AbsVal.sat_mono B w .bool .top U y hout trivial,
    fun x hx => (hp (.cons x ρ) ⟨hvl.2 x (List.mem_of_mem_take hx), hF⟩
      ⟨sl.2 x (List.mem_of_mem_take hx), hρ⟩).2.2.1,
    ?_⟩
  dsimp only [dynX]
  have hloop := exprCompile_loopX_le_min_mul K wp (l.eval ρ) fun x hx =>
    (hp (.cons x ρ) ⟨hvl.2 x (List.mem_of_mem_take hx), hF⟩
      ⟨sl.2 x (List.mem_of_mem_take hx), hρ⟩).2.2.2
  have hmin : min K (l.eval ρ).length ≤ min K L := min_le_min (Nat.le_refl K) sl.1
  have hmul := hloop.trans (Nat.mul_le_mul_right wp hmin)
  omega

theorem autoOKAcc_mapM_acc {Γ : List (Ty S)} {t u : Ty S} {ε : AbsEnv B Γ}
    {K : Nat} {l : Expr O Γ (.list t)} {f : Comp O I (t :: Γ) u}
    {L wl wf used cap : Nat} {ae : AbsVal B t} {au : AbsVal B u} {U : AbsVal B (.list u)}
    (hK : Fits w K)
    (hl : AutoExprOK w enc B W.f ε l (L, ae) wl)
    (hf : AutoOK w enc B A Q W (.cons ae ε) f au wf)
    (hout : AbsVal.Le B (.list u) (min K L, au) U)
    (hw : used + (wl + min K L * wf) ≤ cap) :
    AutoOKAcc w enc B A Q W ε (.mapM K l f) U used cap := fun ρ hF hρ => by
  obtain ⟨fl, sl, hwl⟩ := hl ρ hF hρ
  have hvl := exprFitsW_val w enc l ρ hF fl
  refine ⟨⟨hK, fl, fun x hx => (hf (.cons x ρ) ⟨hvl.2 x (List.mem_of_mem_take hx), hF⟩
      ⟨sl.2 x (List.mem_of_mem_take hx), hρ⟩).1⟩,
    fun y hy => AbsVal.sat_mono B w (.list u) (min K L, au) U y hout (by
      obtain ⟨hlen, hmem⟩ := gsupp_mapML_mem A _ ((l.eval ρ).take K) y hy
      refine ⟨by rw [hlen, List.length_take]; exact min_le_min (Nat.le_refl K) sl.1, fun z hz => ?_⟩
      obtain ⟨x, hx, hzx⟩ := hmem z hz
      exact (hf (.cons x ρ) ⟨hvl.2 x (List.mem_of_mem_take hx), hF⟩
        ⟨sl.2 x (List.mem_of_mem_take hx), hρ⟩).2.1 z hzx),
    fun x hx => (hf (.cons x ρ) ⟨hvl.2 x (List.mem_of_mem_take hx), hF⟩
      ⟨sl.2 x (List.mem_of_mem_take hx), hρ⟩).2.2.1,
    ?_⟩
  dsimp only [dynX]
  have hloop := exprCompile_loopX_le_min_mul K wf (l.eval ρ) fun x hx =>
    (hf (.cons x ρ) ⟨hvl.2 x (List.mem_of_mem_take hx), hF⟩
      ⟨sl.2 x (List.mem_of_mem_take hx), hρ⟩).2.2.2
  have hmin : min K (l.eval ρ).length ≤ min K L := min_le_min (Nat.le_refl K) sl.1
  have hmul := hloop.trans (Nat.mul_le_mul_right wf hmin)
  omega

theorem autoOKAcc_consumeFirstM_acc {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ}
    {K : Nat} {l : Expr O Γ (.list t)} {p : Comp O I (t :: Γ) .bool} {mk : Expr O (t :: Γ) t}
    {L wl wp wmk used cap : Nat} {ae amk : AbsVal B t} {bp : BoolAbs}
    {U : AbsVal B (.prod .bool (.list t))}
    (hK : Fits w K)
    (hl : AutoExprOK w enc B W.f ε l (L, ae) wl)
    (hp : AutoOK w enc B A Q W (.cons ae ε) p bp wp)
    (hmk : AutoExprOK w enc B W.f (.cons ae ε) mk amk wmk)
    (hleMk : AbsVal.Le B t amk ae)
    (hout : AbsVal.Le B (.prod .bool (.list t)) (.top, (L, ae)) U)
    (hw : used + (wl + min K L * (wp + wmk)) ≤ cap) :
    AutoOKAcc w enc B A Q W ε (.consumeFirstM K l p mk) U used cap := fun ρ hF hρ => by
  obtain ⟨fl, sl, hwl⟩ := hl ρ hF hρ
  have hvl := exprFitsW_val w enc l ρ hF fl
  refine ⟨⟨hK, fl, fun x hx =>
      ⟨(hp (.cons x ρ) ⟨hvl.2 x (List.mem_of_mem_take hx), hF⟩
          ⟨sl.2 x (List.mem_of_mem_take hx), hρ⟩).1,
       (hmk (.cons x ρ) ⟨hvl.2 x (List.mem_of_mem_take hx), hF⟩
          ⟨sl.2 x (List.mem_of_mem_take hx), hρ⟩).1⟩⟩,
    fun y hy => AbsVal.sat_mono B w (.prod .bool (.list t)) (.top, (L, ae)) U y hout (by
      obtain ⟨hlen, hsub⟩ := gsupp_consumeFirstML_mem A _ _ ((l.eval ρ).take K) y hy
      refine ⟨trivial, by rw [hlen, List.length_take]; exact Nat.le_trans (Nat.min_le_right K _) sl.1,
        fun z hz => ?_⟩
      obtain ⟨x, hx, hzx⟩ := hsub z hz
      rcases hzx with rfl | rfl
      · exact sl.2 z (List.mem_of_mem_take hx)
      · exact AbsVal.sat_mono B w t amk ae _ hleMk
          (hmk (.cons x ρ) ⟨hvl.2 x (List.mem_of_mem_take hx), hF⟩
            ⟨sl.2 x (List.mem_of_mem_take hx), hρ⟩).2.1),
    fun x hx => (hp (.cons x ρ) ⟨hvl.2 x (List.mem_of_mem_take hx), hF⟩
      ⟨sl.2 x (List.mem_of_mem_take hx), hρ⟩).2.2.1,
    ?_⟩
  dsimp only [dynX]
  have hloop := exprCompile_loopX_le_min_mul K (wp + wmk) (l.eval ρ) fun x hx =>
    Nat.add_le_add
      (hp (.cons x ρ) ⟨hvl.2 x (List.mem_of_mem_take hx), hF⟩
        ⟨sl.2 x (List.mem_of_mem_take hx), hρ⟩).2.2.2
      (hmk (.cons x ρ) ⟨hvl.2 x (List.mem_of_mem_take hx), hF⟩
        ⟨sl.2 x (List.mem_of_mem_take hx), hρ⟩).2.2
  have hmin : min K (l.eval ρ).length ≤ min K L := min_le_min (Nat.le_refl K) sl.1
  have hmul := hloop.trans (Nat.mul_le_mul_right (wp + wmk) hmin)
  omega

theorem autoOKAcc_foldM_const_acc {Γ : List (Ty S)} {t u : Ty S} {ε : AbsEnv B Γ}
    {K : Nat} {l : Expr O Γ (.list t)} {z : Expr O Γ u} {f : Comp O I (t :: u :: Γ) u}
    {L wl wz wf used cap : Nat} {ae : AbsVal B t} {az Inv U : AbsVal B u}
    (hK : Fits w K)
    (hl : AutoExprOK w enc B W.f ε l (L, ae) wl)
    (hz : AutoExprOK w enc B W.f ε z az wz)
    (hzLe : AbsVal.Le B u az Inv)
    (hf : AutoOK w enc B A Q W (.cons ae (.cons Inv ε)) f Inv wf)
    (hout : AbsVal.Le B u Inv U)
    (hw : used + (wl + wz + K * wf) ≤ cap) :
    AutoOKAcc w enc B A Q W ε (.foldM K l z f) U used cap := fun ρ hF hρ => by
  obtain ⟨fl, sl, hwl⟩ := hl ρ hF hρ
  obtain ⟨fz, sz, hwz⟩ := hz ρ hF hρ
  have hvl := exprFitsW_val w enc l ρ hF fl
  have hvz := exprFitsW_val w enc z ρ hF fz
  have hInv0 : AbsVal.Sat B w u Inv (z.eval ρ) := AbsVal.sat_mono B w u az Inv _ hzLe sz
  have hFold : ∀ (xs : List t.denote) (acc : u.denote),
      (∀ x ∈ xs, ValFitsW w enc t x ∧ AbsVal.Sat B w t ae x) →
      ValFitsW w enc u acc → AbsVal.Sat B w u Inv acc →
      ∀ y ∈ gsupp I A (foldML (fun x s => wireEval f (.cons x (.cons s ρ))) acc xs),
        ValFitsW w enc u y ∧ AbsVal.Sat B w u Inv y := by
    intro xs
    induction xs with
    | nil =>
        intro acc _ hvacc hsacc y hy
        cases mem_gsupp_pure hy
        exact ⟨hvacc, hsacc⟩
    | cons x xs ih =>
        intro acc hxs hvacc hsacc y hy
        dsimp only [foldML] at hy
        obtain ⟨acc₁, hacc₁, hy'⟩ := mem_gsupp_bind hy
        obtain ⟨hvx, hsx⟩ := hxs x List.mem_cons_self
        obtain ⟨ff, sf, _, _⟩ := hf (.cons x (.cons acc ρ)) ⟨hvx, hvacc, hF⟩ ⟨hsx, hsacc, hρ⟩
        exact ih acc₁ (fun z hz' => hxs z (List.mem_cons_of_mem x hz'))
          (compFitsW_val w enc A f (.cons x (.cons acc ρ)) ⟨hvx, hvacc, hF⟩ ff acc₁ hacc₁)
          (sf acc₁ hacc₁) y hy'
  have hTake : ∀ k, ∀ y ∈ gsupp I A (foldML (fun x s => wireEval f (.cons x (.cons s ρ)))
      (z.eval ρ) ((l.eval ρ).take k)), ValFitsW w enc u y ∧ AbsVal.Sat B w u Inv y := fun k =>
    hFold ((l.eval ρ).take k) (z.eval ρ)
      (fun x hx => ⟨hvl.2 x (List.mem_of_mem_take hx), sl.2 x (List.mem_of_mem_take hx)⟩) hvz hInv0
  refine ⟨⟨hK, fl, fz, fun k _ x hx acc hacc =>
      let ⟨hvacc, hsacc⟩ := hTake k acc hacc
      have hxm := List.mem_of_getElem? hx
      ⟨hvacc, (hf (.cons x (.cons acc ρ)) ⟨hvl.2 x hxm, hvacc, hF⟩ ⟨sl.2 x hxm, hsacc, hρ⟩).1⟩⟩,
    fun y hy => AbsVal.sat_mono B w u Inv U y hout (hTake K y hy).2,
    fun k _ x hx acc hacc =>
      let ⟨hvacc, hsacc⟩ := hTake k acc hacc
      have hxm := List.mem_of_getElem? hx
      (hf (.cons x (.cons acc ρ)) ⟨hvl.2 x hxm, hvacc, hF⟩ ⟨sl.2 x hxm, hsacc, hρ⟩).2.2.1,
    ?_⟩
  dsimp only [dynX]
  have hsup : sSup {v | ∃ k < K, ∃ x ∈ (l.eval ρ).take K,
      ∃ acc ∈ gsupp I A (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ)))
        (z.eval ρ) ((l.eval ρ).take k)),
      v = dynX A W f (.cons x (.cons acc ρ))} ≤ wf := by
    refine csSup_le' ?_
    rintro _ ⟨k, _, x, hx, acc, hacc, rfl⟩
    let ⟨hvacc, hsacc⟩ := hTake k acc hacc
    have hxm := List.mem_of_mem_take hx
    exact (hf (.cons x (.cons acc ρ)) ⟨hvl.2 x hxm, hvacc, hF⟩ ⟨sl.2 x hxm, hsacc, hρ⟩).2.2.2
  have hmul := Nat.mul_le_mul_left K hsup
  omega

theorem autoOKAcc_renameM {Γ Δ : List (Ty S)} {t : Ty S}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {ε : AbsEnv B Γ} {ε' : AbsEnv B Δ}
    {c : Comp O I Γ t} {U : AbsVal B t} {used cap : Nat}
    (hξ : ∀ ⦃u⦄ (v : Var Γ u), AbsVal.Le B u (AbsEnv.get B ε' (ξ v)) (AbsEnv.get B ε v))
    (hc : AutoOKAcc w enc B A Q W ε c U used cap) :
    AutoOKAcc w enc B A Q W ε' (c.renameM ξ) U used cap := fun ρ' hF' hρ' => by
  obtain ⟨fc, sc, qc, hwc⟩ := hc (pullEnv ρ' ξ) (pullEnv_fitsW ρ' hF' ξ) (pullEnv_sat ρ' hρ' ε ξ hξ)
  have hmatch : ∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = (pullEnv ρ' ξ).get v :=
    fun _ v => (pullEnv_get ρ' ξ v).symm
  refine ⟨(compFitsW_renameM w enc A c ξ (pullEnv ρ' ξ) ρ' hmatch).2 fc, ?_, ?_, ?_⟩
  · rw [wireEval_renameM c ξ (pullEnv ρ' ξ) ρ' hmatch]; exact sc
  · exact (compQFit_renameM A Q c ξ (pullEnv ρ' ξ) ρ' hmatch).2 qc
  · rw [dynX_renameM A W c ξ (pullEnv ρ' ξ) ρ' hmatch]; exact hwc

end FullAutoRules

/-! ## §4. Fast-Path `noOpB` / `noGrowB` & Full `ExprShapeOK` / `ShapeOKAcc` Suite -/

section FastExprAndShape

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- Syntactic check that `e` contains ZERO `.op` nodes (`rfl`-decidable, guarantees `exprWork = 0`
and `qFree tbl e = true` for any `tbl`). -/
@[expose] def noOpB : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _
  | _, _, .none | _, _, .nil => true
  | _, _, .op _ _ => false
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => noOpB a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => noOpB a && noOpB b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b
  | _, _, .foldrB _ c a b => noOpB c && noOpB a && noOpB b

/-- Syntactic check that `e` has no `.op`, `.add`, `.mulK`, `.cons`, and every `.nat` / bound
constant is `≤ K` (`rfl`-decidable, guarantees `exprFitsW` from `Fits w K`, `exprWork = 0`, and
`qFree tbl e = true`!). -/
@[expose] def noGrowNatB (K : Nat) : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => true
  | _, _, .nat n => decide (n ≤ K)
  | _, _, .op _ _ | _, _, .add _ _ | _, _, .mulK _ _ | _, _, .cons _ _ => false
  | _, _, .divK k a | _, _, .modK k a => decide (k ≤ K) && noGrowNatB K a
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a => noGrowNatB K a
  | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b =>
      noGrowNatB K a && noGrowNatB K b
  | _, _, .appendL M a b | _, _, .findB M a b | _, _, .anyB M a b | _, _, .mapB M a b =>
      decide (M ≤ K) && noGrowNatB K a && noGrowNatB K b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b =>
      noGrowNatB K c && noGrowNatB K a && noGrowNatB K b
  | _, _, .foldrB M c a b =>
      decide (M ≤ K) && noGrowNatB K c && noGrowNatB K a && noGrowNatB K b

theorem noOpB_of_noGrowNatB (K : Nat) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), noGrowNatB K e = true → noOpB e = true
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => rfl
  | _, _, .op _ _, h | _, _, .add _ _, h | _, _, .mulK _ _, h | _, _, .cons _ _, h => nomatch h
  | _, _, .divK _ a, h | _, _, .modK _ a, h => by
      simp only [noGrowNatB, Bool.and_eq_true] at h
      exact noOpB_of_noGrowNatB K a h.2
  | _, _, .not a, h | _, _, .fst a, h | _, _, .snd a, h | _, _, .inl a, h
  | _, _, .inr a, h | _, _, .some a, h | _, _, .len a, h | _, _, .tconst a, h =>
      noOpB_of_noGrowNatB K a h
  | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h | _, _, .and a b, h
  | _, _, .pair a b, h | _, _, .take a b, h | _, _, .tget a b, h | _, _, .letE a b, h => by
      simp only [noGrowNatB, noOpB, Bool.and_eq_true] at h ⊢
      exact ⟨noOpB_of_noGrowNatB K a h.1, noOpB_of_noGrowNatB K b h.2⟩
  | _, _, .appendL _ a b, h | _, _, .findB _ a b, h | _, _, .anyB _ a b, h
  | _, _, .mapB _ a b, h => by
      simp only [noGrowNatB, noOpB, Bool.and_eq_true] at h ⊢
      exact ⟨noOpB_of_noGrowNatB K a h.1.2, noOpB_of_noGrowNatB K b h.2⟩
  | _, _, .ite c a b, h | _, _, .caseOpt c a b, h | _, _, .caseSum c a b, h
  | _, _, .tset c a b, h => by
      simp only [noGrowNatB, noOpB, Bool.and_eq_true] at h ⊢
      exact ⟨⟨noOpB_of_noGrowNatB K c h.1.1, noOpB_of_noGrowNatB K a h.1.2⟩,
        noOpB_of_noGrowNatB K b h.2⟩
  | _, _, .foldrB _ c a b, h => by
      simp only [noGrowNatB, noOpB, Bool.and_eq_true] at h ⊢
      exact ⟨⟨noOpB_of_noGrowNatB K c h.1.1.2, noOpB_of_noGrowNatB K a h.1.2⟩,
        noOpB_of_noGrowNatB K b h.2⟩

theorem qFree_of_noOpB {ι' : Type} {T' : OracleSpec ι'} (tbl : OpQTbl O T') :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), noOpB e = true → qFree tbl e = true
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => rfl
  | _, _, .op _ _, h => nomatch h
  | _, _, .mulK _ a, h | _, _, .divK _ a, h | _, _, .modK _ a, h | _, _, .not a, h
  | _, _, .fst a, h | _, _, .snd a, h | _, _, .inl a, h | _, _, .inr a, h
  | _, _, .some a, h | _, _, .len a, h | _, _, .tconst a, h => qFree_of_noOpB tbl a h
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h
  | _, _, .and a b, h | _, _, .pair a b, h | _, _, .cons a b, h | _, _, .take a b, h
  | _, _, .appendL _ a b, h | _, _, .findB _ a b, h | _, _, .anyB _ a b, h
  | _, _, .mapB _ a b, h | _, _, .tget a b, h | _, _, .letE a b, h => by
      simp only [noOpB, qFree, Bool.and_eq_true] at h ⊢
      exact ⟨qFree_of_noOpB tbl a h.1, qFree_of_noOpB tbl b h.2⟩
  | _, _, .ite c a b, h | _, _, .caseOpt c a b, h | _, _, .caseSum c a b, h
  | _, _, .tset c a b, h | _, _, .foldrB _ c a b, h => by
      simp only [noOpB, qFree, Bool.and_eq_true] at h ⊢
      exact ⟨⟨qFree_of_noOpB tbl c h.1.1, qFree_of_noOpB tbl a h.1.2⟩, qFree_of_noOpB tbl b h.2⟩

private theorem loopX_zero {α : Type} (K : Nat) (xs : List α) {f : α → Nat}
    (hf : ∀ x, f x = 0) : loopX K xs f = 0 := by
  have h := loopX_le_min_mul K 0 xs (fun x _ => Nat.le_of_eq (hf x))
  simp only [Nat.mul_zero] at h
  exact Nat.eq_zero_of_le_zero h

private theorem foldrX_zero {α β : Type} (f : α → β → β) (g : α → β → Nat)
    (hg : ∀ x acc, g x acc = 0) : ∀ (xs : List α) (z : β), foldrX f g xs z = 0
  | [], _ => rfl
  | x :: xs, z => by simp [foldrX, hg, foldrX_zero f g hg xs z]

theorem exprWork_of_noOpB (wf : (o : O.Op) → (O.dom o).denote → Nat) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), noOpB e = true → ∀ ρ : Env Γ, exprWork wf e ρ = 0
  | _, _, .var _, _, _ | _, _, .unit, _, _ | _, _, .bool _, _, _ | _, _, .nat _, _, _
  | _, _, .none, _, _ | _, _, .nil, _, _ => rfl
  | _, _, .op _ _, h, _ => nomatch h
  | _, _, .mulK _ a, h, ρ | _, _, .divK _ a, h, ρ | _, _, .modK _ a, h, ρ | _, _, .not a, h, ρ
  | _, _, .fst a, h, ρ | _, _, .snd a, h, ρ | _, _, .inl a, h, ρ | _, _, .inr a, h, ρ
  | _, _, .some a, h, ρ | _, _, .len a, h, ρ | _, _, .tconst a, h, ρ =>
      exprWork_of_noOpB wf a h ρ
  | _, _, .add a b, h, ρ | _, _, .sub a b, h, ρ | _, _, .lt a b, h, ρ | _, _, .eqN a b, h, ρ
  | _, _, .and a b, h, ρ | _, _, .pair a b, h, ρ | _, _, .cons a b, h, ρ | _, _, .take a b, h, ρ
  | _, _, .appendL _ a b, h, ρ | _, _, .tget a b, h, ρ => by
      simp only [noOpB, Bool.and_eq_true] at h
      simp only [exprWork, exprWork_of_noOpB wf a h.1 ρ, exprWork_of_noOpB wf b h.2 ρ]
  | _, _, .letE a b, h, ρ => by
      simp only [noOpB, Bool.and_eq_true] at h
      simp only [exprWork, exprWork_of_noOpB wf a h.1 ρ,
        exprWork_of_noOpB wf b h.2 (.cons (a.eval ρ) ρ)]
  | _, _, .ite c a b, h, ρ => by
      simp only [noOpB, Bool.and_eq_true] at h
      simp only [exprWork, exprWork_of_noOpB wf c h.1.1 ρ, exprWork_of_noOpB wf a h.1.2 ρ,
        exprWork_of_noOpB wf b h.2 ρ, Nat.max_self]
  | _, _, .tset c a b, h, ρ => by
      simp only [noOpB, Bool.and_eq_true] at h
      simp only [exprWork, exprWork_of_noOpB wf c h.1.1 ρ, exprWork_of_noOpB wf a h.1.2 ρ,
        exprWork_of_noOpB wf b h.2 ρ]
  | _, _, .caseOpt e n s, h, ρ => by
      simp only [noOpB, Bool.and_eq_true] at h
      dsimp only [exprWork]
      rw [exprWork_of_noOpB wf e h.1.1 ρ, Nat.zero_add]
      cases e.eval ρ with
      | none => exact exprWork_of_noOpB wf n h.1.2 ρ
      | some x => exact exprWork_of_noOpB wf s h.2 (.cons x ρ)
  | _, _, .caseSum e l r, h, ρ => by
      simp only [noOpB, Bool.and_eq_true] at h
      dsimp only [exprWork]
      rw [exprWork_of_noOpB wf e h.1.1 ρ, Nat.zero_add]
      cases e.eval ρ with
      | inl x => exact exprWork_of_noOpB wf l h.1.2 (.cons x ρ)
      | inr y => exact exprWork_of_noOpB wf r h.2 (.cons y ρ)
  | _, _, .findB K l p, h, ρ | _, _, .anyB K l p, h, ρ | _, _, .mapB K l p, h, ρ => by
      simp only [noOpB, Bool.and_eq_true] at h
      simp only [exprWork, exprWork_of_noOpB wf l h.1 ρ,
        loopX_zero K (l.eval ρ) (fun x => exprWork_of_noOpB wf p h.2 (.cons x ρ))]
  | _, _, .foldrB K l z f, h, ρ => by
      simp only [noOpB, Bool.and_eq_true] at h
      simp only [exprWork, exprWork_of_noOpB wf l h.1.1 ρ, exprWork_of_noOpB wf z h.1.2 ρ,
        foldrX_zero _ _ (fun x acc => exprWork_of_noOpB wf f h.2 (.cons x (.cons acc ρ)))]

theorem exprFitsW_of_noGrowNatB (w K : Nat) (enc : (b : S.Base) → S.den b → List Bool)
    (hK : Fits w K) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      noGrowNatB K e = true → ∀ ρ : Env Γ, exprFitsW w enc e ρ
  | _, _, .var _, _, _ | _, _, .unit, _, _ | _, _, .bool _, _, _
  | _, _, .none, _, _ | _, _, .nil, _, _ => trivial
  | _, _, .nat n, h, _ => Nat.lt_of_le_of_lt (of_decide_eq_true h) hK
  | _, _, .op _ _, h, _ | _, _, .add _ _, h, _
  | _, _, .mulK _ _, h, _ | _, _, .cons _ _, h, _ => nomatch h
  | _, _, .divK k a, h, ρ | _, _, .modK k a, h, ρ => by
      simp only [noGrowNatB, Bool.and_eq_true] at h
      exact ⟨Nat.lt_of_le_of_lt (of_decide_eq_true h.1) hK,
        exprFitsW_of_noGrowNatB w K enc hK a h.2 ρ⟩
  | _, _, .not a, h, ρ | _, _, .fst a, h, ρ | _, _, .snd a, h, ρ | _, _, .inl a, h, ρ
  | _, _, .inr a, h, ρ | _, _, .some a, h, ρ | _, _, .len a, h, ρ | _, _, .tconst a, h, ρ =>
      exprFitsW_of_noGrowNatB w K enc hK a h ρ
  | _, _, .sub a b, h, ρ | _, _, .lt a b, h, ρ | _, _, .eqN a b, h, ρ | _, _, .and a b, h, ρ
  | _, _, .pair a b, h, ρ | _, _, .take a b, h, ρ | _, _, .tget a b, h, ρ => by
      simp only [noGrowNatB, Bool.and_eq_true] at h
      exact ⟨exprFitsW_of_noGrowNatB w K enc hK a h.1 ρ, exprFitsW_of_noGrowNatB w K enc hK b h.2 ρ⟩
  | _, _, .letE a b, h, ρ => by
      simp only [noGrowNatB, Bool.and_eq_true] at h
      exact ⟨exprFitsW_of_noGrowNatB w K enc hK a h.1 ρ,
        exprFitsW_of_noGrowNatB w K enc hK b h.2 (.cons (a.eval ρ) ρ)⟩
  | _, _, .appendL M a b, h, ρ => by
      simp only [noGrowNatB, Bool.and_eq_true] at h
      exact ⟨Nat.lt_of_le_of_lt (of_decide_eq_true h.1.1) hK,
        exprFitsW_of_noGrowNatB w K enc hK a h.1.2 ρ, exprFitsW_of_noGrowNatB w K enc hK b h.2 ρ⟩
  | _, _, .findB M a b, h, ρ | _, _, .anyB M a b, h, ρ | _, _, .mapB M a b, h, ρ => by
      simp only [noGrowNatB, Bool.and_eq_true] at h
      exact ⟨Nat.lt_of_le_of_lt (of_decide_eq_true h.1.1) hK,
        exprFitsW_of_noGrowNatB w K enc hK a h.1.2 ρ,
        fun x _ => exprFitsW_of_noGrowNatB w K enc hK b h.2 (.cons x ρ)⟩
  | _, _, .ite c a b, h, ρ => by
      simp only [noGrowNatB, Bool.and_eq_true] at h
      refine ⟨exprFitsW_of_noGrowNatB w K enc hK c h.1.1 ρ, ?_⟩
      cases c.eval ρ
      · exact exprFitsW_of_noGrowNatB w K enc hK b h.2 ρ
      · exact exprFitsW_of_noGrowNatB w K enc hK a h.1.2 ρ
  | _, _, .caseOpt c a b, h, ρ => by
      simp only [noGrowNatB, Bool.and_eq_true] at h
      refine ⟨exprFitsW_of_noGrowNatB w K enc hK c h.1.1 ρ, ?_⟩
      cases c.eval ρ with
      | none => exact exprFitsW_of_noGrowNatB w K enc hK a h.1.2 ρ
      | some x => exact exprFitsW_of_noGrowNatB w K enc hK b h.2 (.cons x ρ)
  | _, _, .caseSum c a b, h, ρ => by
      simp only [noGrowNatB, Bool.and_eq_true] at h
      refine ⟨exprFitsW_of_noGrowNatB w K enc hK c h.1.1 ρ, ?_⟩
      cases c.eval ρ with
      | inl x => exact exprFitsW_of_noGrowNatB w K enc hK a h.1.2 (.cons x ρ)
      | inr y => exact exprFitsW_of_noGrowNatB w K enc hK b h.2 (.cons y ρ)
  | _, _, .tset c a b, h, ρ => by
      simp only [noGrowNatB, Bool.and_eq_true] at h
      exact ⟨exprFitsW_of_noGrowNatB w K enc hK c h.1.1 ρ,
        exprFitsW_of_noGrowNatB w K enc hK a h.1.2 ρ, exprFitsW_of_noGrowNatB w K enc hK b h.2 ρ⟩
  | _, _, .foldrB M c a b, h, ρ => by
      simp only [noGrowNatB, Bool.and_eq_true] at h
      exact ⟨Nat.lt_of_le_of_lt (of_decide_eq_true h.1.1.1) hK,
        exprFitsW_of_noGrowNatB w K enc hK c h.1.1.2 ρ,
        exprFitsW_of_noGrowNatB w K enc hK a h.1.2 ρ,
        fun _ x _ => exprFitsW_of_noGrowNatB w K enc hK b h.2 (.cons x (.cons _ ρ))⟩

/-! ### Zero-`ValFitsW`-Obligation `ShapeOK` / `ShapeOKAcc` Rules -/

variable {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {W : SiteD O I}

theorem shapeOK_valFitsW {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop}
    {c : Comp O I Γ t} {Q : Env Γ → t.denote → Prop} {B : Nat}
    (h : ShapeOK w enc A W P c Q B) {ρ : Env Γ} (hp : P ρ) (hF : EnvFitsW w enc ρ)
    {y : t.denote} (hy : y ∈ gsupp I A (wireEval c ρ)) :
    ValFitsW w enc t y :=
  compFitsW_val w enc A c ρ hF (h.fits ρ hp hF) y hy

/-- `ShapeOK.bind` WITHOUT `hFit : ValFitsW` obligation (automatically supplied by `compFitsW_val`). -/
theorem shapeOK_bind_val {Γ : List (Ty S)} {a t : Ty S} {P : Env Γ → Prop}
    {c : Comp O I Γ a} {k : Comp O I (a :: Γ) t}
    {Q₁ : Env Γ → a.denote → Prop} {Q₂ : Env Γ → t.denote → Prop} {B₁ B₂ B : Nat}
    (hc : ShapeOK w enc A W P c Q₁ B₁)
    (hk : ShapeOK w enc A W (fun ρ' => P (envTl ρ') ∧ Q₁ (envTl ρ') (envHd ρ')) k
      (fun ρ' y => Q₂ (envTl ρ') y) B₂)
    (hB : B₁ + B₂ ≤ B) :
    ShapeOK w enc A W P (.bind c k) Q₂ B where
  fits ρ hP hF :=
    ⟨hc.fits ρ hP hF, fun x hx =>
      have hVx := shapeOK_valFitsW hc hP hF hx
      ⟨hVx, hk.fits (.cons x ρ) ⟨hP, hc.post ρ hP hF x hx⟩ ⟨hVx, hF⟩⟩⟩
  post ρ hP hF y hy := by
    dsimp only [wireEval] at hy
    obtain ⟨x, hx, hyk⟩ := mem_gsupp_bind hy
    exact hk.post (.cons x ρ) ⟨hP, hc.post ρ hP hF x hx⟩ ⟨shapeOK_valFitsW hc hP hF hx, hF⟩ y hyk
  dyn ρ hP hF := by
    dsimp only [dynX]
    have h1 := hc.dyn ρ hP hF
    have h2 : sSup ((fun x => dynX A W k (.cons x ρ)) '' gsupp I A (wireEval c ρ)) ≤ B₂ := by
      refine csSup_le' ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hk.dyn (.cons x ρ) ⟨hP, hc.post ρ hP hF x hx⟩ ⟨shapeOK_valFitsW hc hP hF hx, hF⟩
    omega

/-- `ShapeOKAcc.bind` WITHOUT `hFit : ValFitsW` obligation, with clean `used + B₁ ≤ used'` accumulator. -/
theorem shapeOKAcc_bind_val {Γ : List (Ty S)} {a t : Ty S} {P : Env Γ → Prop}
    {c : Comp O I Γ a} {k : Comp O I (a :: Γ) t}
    {Q₁ : Env Γ → a.denote → Prop} {Q₂ : Env Γ → t.denote → Prop} {B₁ used used' cap : Nat}
    (hc : ShapeOK w enc A W P c Q₁ B₁)
    (hused : used + B₁ ≤ used')
    (hcap_le : used' ≤ cap)
    (hk : ShapeOKAcc w enc A W (fun ρ' => P (envTl ρ') ∧ Q₁ (envTl ρ') (envHd ρ')) k
      (fun ρ' y => Q₂ (envTl ρ') y) used' cap) :
    ShapeOKAcc w enc A W P (.bind c k) Q₂ used cap where
  fits ρ hP hF :=
    ⟨hc.fits ρ hP hF, fun x hx =>
      have hVx := shapeOK_valFitsW hc hP hF hx
      ⟨hVx, hk.fits (.cons x ρ) ⟨hP, hc.post ρ hP hF x hx⟩ ⟨hVx, hF⟩⟩⟩
  post ρ hP hF y hy := by
    dsimp only [wireEval] at hy
    obtain ⟨x, hx, hyk⟩ := mem_gsupp_bind hy
    exact hk.post (.cons x ρ) ⟨hP, hc.post ρ hP hF x hx⟩ ⟨shapeOK_valFitsW hc hP hF hx, hF⟩ y hyk
  dyn ρ hP hF := by
    dsimp only [dynX]
    have h1 := hc.dyn ρ hP hF
    have hsup : sSup ((fun x => dynX A W k (.cons x ρ)) '' gsupp I A (wireEval c ρ)) ≤ cap - used' := by
      refine csSup_le' ?_
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      have h2 := hk.dyn (.cons x ρ) ⟨hP, hc.post ρ hP hF x hx⟩ ⟨shapeOK_valFitsW hc hP hF hx, hF⟩
      omega
    omega

theorem shapeOK_renameM {Γ Δ : List (Ty S)} {t : Ty S}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {P : Env Γ → Prop} {P' : Env Δ → Prop}
    {c : Comp O I Γ t} {Q : Env Γ → t.denote → Prop} {Q' : Env Δ → t.denote → Prop} {B : Nat}
    (h : ShapeOK w enc A W P c Q B)
    (hMap : ∀ ρ', P' ρ' → EnvFitsW w enc ρ' →
      ∃ ρ : Env Γ, P ρ ∧ EnvFitsW w enc ρ ∧
        (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) ∧
        (∀ y, Q ρ y → Q' ρ' y)) :
    ShapeOK w enc A W P' (c.renameM ξ) Q' B where
  fits ρ' hP' hF' := by
    obtain ⟨ρ, hP, hF, hξ, _⟩ := hMap ρ' hP' hF'
    exact (compFitsW_renameM w enc A c ξ ρ ρ' hξ).2 (h.fits ρ hP hF)
  post ρ' hP' hF' y hy := by
    obtain ⟨ρ, hP, hF, hξ, hQ⟩ := hMap ρ' hP' hF'
    rw [wireEval_renameM c ξ ρ ρ' hξ] at hy
    exact hQ y (h.post ρ hP hF y hy)
  dyn ρ' hP' hF' := by
    obtain ⟨ρ, hP, hF, hξ, _⟩ := hMap ρ' hP' hF'
    rw [dynX_renameM A W c ξ ρ ρ' hξ]
    exact h.dyn ρ hP hF

theorem shapeOK_ret_noGrowNatB {Γ : List (Ty S)} {t : Ty S} {K : Nat} {P : Env Γ → Prop}
    {e : Expr O Γ t} {Q : Env Γ → t.denote → Prop} {B : Nat}
    (hK : Fits w K) (hNG : noGrowNatB K e = true)
    (hPost : ∀ ρ, P ρ → EnvFitsW w enc ρ → Q ρ (e.eval ρ)) :
    ShapeOK w enc A W P (.ret e) Q B where
  fits ρ _ _ := exprFitsW_of_noGrowNatB w K enc hK e hNG ρ
  post ρ hP hF y hy := by cases mem_gsupp_pure hy; exact hPost ρ hP hF
  dyn ρ _ _ := by
    dsimp only [dynX]
    rw [exprWork_of_noOpB W.f e (noOpB_of_noGrowNatB K e hNG) ρ]
    exact Nat.zero_le B

theorem shapeOK_ret_noOpB {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop}
    {e : Expr O Γ t} {Q : Env Γ → t.denote → Prop} {B : Nat}
    (hNo : noOpB e = true)
    (hFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc e ρ)
    (hPost : ∀ ρ, P ρ → EnvFitsW w enc ρ → Q ρ (e.eval ρ)) :
    ShapeOK w enc A W P (.ret e) Q B where
  fits := hFit
  post ρ hP hF y hy := by cases mem_gsupp_pure hy; exact hPost ρ hP hF
  dyn ρ _ _ := by
    dsimp only [dynX]
    rw [exprWork_of_noOpB W.f e hNo ρ]
    exact Nat.zero_le B

theorem exprShapeOK_of_noGrowNatB {opW : (o : O.Op) → (O.dom o).denote → Nat}
    {Γ : List (Ty S)} {t : Ty S} {K : Nat} {P : Env Γ → Prop}
    {e : Expr O Γ t} {Q : Env Γ → t.denote → Prop} {B : Nat}
    (hK : Fits w K) (hNG : noGrowNatB K e = true)
    (hPost : ∀ ρ, P ρ → EnvFitsW w enc ρ → Q ρ (e.eval ρ)) :
    ExprShapeOK w enc opW P e Q B where
  fits ρ _ _ := exprFitsW_of_noGrowNatB w K enc hK e hNG ρ
  post := hPost
  work ρ _ _ := by
    rw [exprWork_of_noOpB opW e (noOpB_of_noGrowNatB K e hNG) ρ]
    exact Nat.zero_le B

theorem exprShapeOK_of_noOpB {opW : (o : O.Op) → (O.dom o).denote → Nat}
    {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop}
    {e : Expr O Γ t} {Q : Env Γ → t.denote → Prop} {B : Nat}
    (hNo : noOpB e = true)
    (hFit : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc e ρ)
    (hPost : ∀ ρ, P ρ → EnvFitsW w enc ρ → Q ρ (e.eval ρ)) :
    ExprShapeOK w enc opW P e Q B where
  fits := hFit
  post := hPost
  work ρ _ _ := by
    rw [exprWork_of_noOpB opW e hNo ρ]
    exact Nat.zero_le B

/-- `ShapeOK.iter` without a `ValFitsW` side-obligation (tracked internally from `compFitsW_val`). -/
theorem shapeOK_iter_val {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop}
    {n : Nat} {e : Expr O Γ t} {body : Comp O I (t :: Γ) t}
    (Inv : Env Γ → Nat → t.denote → Prop) {Be Bb B : Nat}
    (hn : Fits w n)
    (he : ExprShapeOK w enc W.f P e (fun ρ s => Inv ρ 0 s) Be)
    (hStep : ∀ j, j < n →
      ShapeOK w enc A W (fun ρ' => P (envTl ρ') ∧ Inv (envTl ρ') j (envHd ρ')) body
        (fun ρ' s' => Inv (envTl ρ') (j + 1) s') Bb)
    (hB : Be + n * Bb ≤ B) :
    ShapeOK w enc A W P (.iter n e body) (fun ρ s => Inv ρ n s) B := by
  have hReach : ∀ (ρ : Env Γ), P ρ → EnvFitsW w enc ρ →
      ∀ (k j : Nat) (s : t.denote), j + k ≤ n → ValFitsW w enc t s → Inv ρ j s →
        ∀ a ∈ gsupp I A (iterM (fun u => wireEval body (.cons u ρ)) k s),
          ValFitsW w enc t a ∧ Inv ρ (j + k) a := by
    intro ρ hP hF k
    induction k with
    | zero =>
        intro j s _ hvs hs a ha
        cases mem_gsupp_pure ha
        exact ⟨hvs, by simpa using hs⟩
    | succ k ih =>
        intro j s hjk hvs hs a ha
        dsimp only [iterM] at ha
        obtain ⟨a₀, ha₀, ha₁⟩ := mem_gsupp_bind ha
        have hjlt : j < n := by omega
        have hVa0 := shapeOK_valFitsW (hStep j hjlt) (ρ := .cons s ρ) ⟨hP, hs⟩ ⟨hvs, hF⟩ ha₀
        have hInv0 := (hStep j hjlt).post (.cons s ρ) ⟨hP, hs⟩ ⟨hvs, hF⟩ a₀ ha₀
        have hres := ih (j + 1) a₀ (by omega) hVa0 hInv0 a ha₁
        exact ⟨hres.1, by have h2 := hres.2; rwa [show j + 1 + k = j + (k + 1) by omega] at h2⟩
  refine ⟨fun ρ hP hF => ?_, fun ρ hP hF y hy => ?_, fun ρ hP hF => ?_⟩
  · have fe := he.fits ρ hP hF
    have hve := exprFitsW_val w enc e ρ hF fe
    refine ⟨hn, fe, fun k hk a ha => ?_⟩
    obtain ⟨hva, hInv⟩ := hReach ρ hP hF k 0 (e.eval ρ) (by omega) hve (he.post ρ hP hF) a ha
    rw [Nat.zero_add] at hInv
    exact ⟨hva, (hStep k hk).fits (.cons a ρ) ⟨hP, hInv⟩ ⟨hva, hF⟩⟩
  · have hve := exprFitsW_val w enc e ρ hF (he.fits ρ hP hF)
    have hInv := (hReach ρ hP hF n 0 (e.eval ρ) (by omega) hve (he.post ρ hP hF) y hy).2
    rwa [Nat.zero_add] at hInv
  · dsimp only [dynX]
    have hwe := he.work ρ hP hF
    have hve := exprFitsW_val w enc e ρ hF (he.fits ρ hP hF)
    have hsup : sSup {v | ∃ k < n, ∃ a ∈ gsupp I A
        (iterM (fun u => wireEval body (.cons u ρ)) k (e.eval ρ)),
        v = dynX A W body (.cons a ρ)} ≤ Bb := by
      refine csSup_le' ?_
      rintro _ ⟨k, hk, a, ha, rfl⟩
      obtain ⟨hva, hInv⟩ := hReach ρ hP hF k 0 (e.eval ρ) (by omega) hve (he.post ρ hP hF) a ha
      rw [Nat.zero_add] at hInv
      exact (hStep k hk).dyn (.cons a ρ) ⟨hP, hInv⟩ ⟨hva, hF⟩
    have hmul := Nat.mul_le_mul_left n hsup
    omega

/-- `ShapeOK.foldM` without a `ValFitsW` side-obligation (tracked internally from `compFitsW_val`). -/
theorem shapeOK_foldM_val {Γ : List (Ty S)} {a u : Ty S} {P : Env Γ → Prop}
    {K : Nat} {l : Expr O Γ (.list a)} {z : Expr O Γ u} {f : Comp O I (a :: u :: Γ) u}
    {Qe : Env Γ → a.denote → Prop} (Inv : Env Γ → Nat → u.denote → Prop)
    {Bl Bz Bf B : Nat}
    (hK : Fits w K)
    (hl : ExprShapeOK w enc W.f P l (fun ρ xs => ∀ x ∈ xs.take K, Qe ρ x) Bl)
    (hz : ExprShapeOK w enc W.f P z (fun ρ acc => Inv ρ 0 acc) Bz)
    (hStep : ∀ j, j < K →
      ShapeOK w enc A W
        (fun ρ'' => P (envTl (envTl ρ'')) ∧ Qe (envTl (envTl ρ'')) (envHd ρ'') ∧
          Inv (envTl (envTl ρ'')) j (envHd (envTl ρ'')))
        f (fun ρ'' acc' => Inv (envTl (envTl ρ'')) (j + 1) acc') Bf)
    (hB : Bl + Bz + K * Bf ≤ B) :
    ShapeOK w enc A W P (.foldM K l z f) (fun ρ acc => Inv ρ ((l.eval ρ).take K).length acc) B := by
  have hFold : ∀ (ρ : Env Γ), P ρ → EnvFitsW w enc ρ →
      ∀ (xs : List a.denote) (j : Nat) (acc : u.denote),
        (∀ x ∈ xs, ValFitsW w enc a x ∧ Qe ρ x) →
        j + xs.length ≤ K →
        ValFitsW w enc u acc → Inv ρ j acc →
        ∀ y ∈ gsupp I A (foldML (fun x s => wireEval f (.cons x (.cons s ρ))) acc xs),
          ValFitsW w enc u y ∧ Inv ρ (j + xs.length) y := by
    intro ρ hP hF xs
    induction xs with
    | nil =>
        intro j acc _ _ hvacc hInv y hy
        cases mem_gsupp_pure hy
        exact ⟨hvacc, by simpa using hInv⟩
    | cons x xs ih =>
        intro j acc hxs hlen hvacc hInv y hy
        have hjlt : j < K := by simp only [List.length_cons] at hlen; omega
        obtain ⟨hVx, hQx⟩ := hxs x List.mem_cons_self
        dsimp only [foldML] at hy
        obtain ⟨acc₁, hacc₁, hy'⟩ := mem_gsupp_bind hy
        have hVa1 := shapeOK_valFitsW (hStep j hjlt) (ρ := .cons x (.cons acc ρ))
          ⟨hP, hQx, hInv⟩ ⟨hVx, hvacc, hF⟩ hacc₁
        have hInv1 := (hStep j hjlt).post (.cons x (.cons acc ρ)) ⟨hP, hQx, hInv⟩
          ⟨hVx, hvacc, hF⟩ acc₁ hacc₁
        have hres := ih (j + 1) acc₁ (fun z hz' => hxs z (List.mem_cons_of_mem x hz'))
          (by simp only [List.length_cons] at hlen; omega) hVa1 hInv1 y hy'
        exact ⟨hres.1, by simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres.2⟩
  have hTakeSub : ∀ {m : Nat} {xs : List a.denote} {z : a.denote},
      m ≤ K → z ∈ xs.take m → z ∈ xs.take K := by
    intro m xs z hm hz'
    have heq : (xs.take K).take m = xs.take m := by
      rw [List.take_take, Nat.min_eq_left hm]
    rw [← heq] at hz'
    exact List.mem_of_mem_take hz'
  refine ⟨fun ρ hP hF => ?_, fun ρ hP hF y hy => ?_, fun ρ hP hF => ?_⟩
  · have fl := hl.fits ρ hP hF
    have fz := hz.fits ρ hP hF
    have hvl := exprFitsW_val w enc l ρ hF fl
    have hvz := exprFitsW_val w enc z ρ hF fz
    have hql := hl.post ρ hP hF
    refine ⟨hK, fl, fz, fun m hmK x hx acc hacc => ?_⟩
    have hxm : x ∈ (l.eval ρ).take K := by
      have hget := List.getElem?_take_of_lt hmK (l := l.eval ρ) (i := m)
      exact List.mem_of_getElem? (hget.trans hx)
    have htk : ((l.eval ρ).take m).length ≤ m := List.length_take_le m (l.eval ρ)
    obtain ⟨hVacc, hInv⟩ := hFold ρ hP hF ((l.eval ρ).take m) 0 (z.eval ρ)
      (fun z hz' => ⟨hvl.2 z (List.mem_of_mem_take hz'), hql z (hTakeSub (Nat.le_of_lt hmK) hz')⟩)
      (by omega) hvz (hz.post ρ hP hF) acc hacc
    rw [Nat.zero_add] at hInv
    have hmLt : ((l.eval ρ).take m).length < K := by omega
    exact ⟨hVacc, (hStep _ hmLt).fits (.cons x (.cons acc ρ))
      ⟨hP, hql x hxm, hInv⟩ ⟨hvl.2 x (List.mem_of_mem_take hxm), hVacc, hF⟩⟩
  · have fl := hl.fits ρ hP hF
    have hvl := exprFitsW_val w enc l ρ hF fl
    have hvz := exprFitsW_val w enc z ρ hF (hz.fits ρ hP hF)
    have hql := hl.post ρ hP hF
    have htk : ((l.eval ρ).take K).length ≤ K := List.length_take_le K (l.eval ρ)
    have hInv := (hFold ρ hP hF ((l.eval ρ).take K) 0 (z.eval ρ)
      (fun z hz' => ⟨hvl.2 z (List.mem_of_mem_take hz'), hql z hz'⟩)
      (by omega) hvz (hz.post ρ hP hF) y hy).2
    rwa [Nat.zero_add] at hInv
  · have fl := hl.fits ρ hP hF
    have hvl := exprFitsW_val w enc l ρ hF fl
    have hvz := exprFitsW_val w enc z ρ hF (hz.fits ρ hP hF)
    have hql := hl.post ρ hP hF
    have hwl := hl.work ρ hP hF
    have hwz := hz.work ρ hP hF
    dsimp only [dynX]
    have hsup : sSup {v | ∃ k < K, ∃ x ∈ (l.eval ρ).take K,
        ∃ acc ∈ gsupp I A (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ)))
          (z.eval ρ) ((l.eval ρ).take k)),
        v = dynX A W f (.cons x (.cons acc ρ))} ≤ Bf := by
      refine csSup_le' ?_
      rintro _ ⟨k, hk, x, hx, acc, hacc, rfl⟩
      have htk : ((l.eval ρ).take k).length ≤ k := List.length_take_le k (l.eval ρ)
      obtain ⟨hVacc, hInv⟩ := hFold ρ hP hF ((l.eval ρ).take k) 0 (z.eval ρ)
        (fun z hz' => ⟨hvl.2 z (List.mem_of_mem_take hz'), hql z (hTakeSub (Nat.le_of_lt hk) hz')⟩)
        (by omega) hvz (hz.post ρ hP hF) acc hacc
      rw [Nat.zero_add] at hInv
      have hjlt : ((l.eval ρ).take k).length < K := by omega
      exact (hStep _ hjlt).dyn (.cons x (.cons acc ρ))
        ⟨hP, hql x hx, hInv⟩ ⟨hvl.2 x (List.mem_of_mem_take hx), hVacc, hF⟩
    have hmul := Nat.mul_le_mul_left K hsup
    omega

end FastExprAndShape

/-! ## §5. Generic `CompQFit` & `GPost` Compositional Rules -/

section CompQFitRules

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}

/-- Hoare-style query-domain certificate `CompQFitOK A Q P c`: under `P ρ`, every wire query
emitted by `c` satisfies `Q`. -/
@[expose] def CompQFitOK (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {Γ : List (Ty S)} {t : Ty S} (P : Env Γ → Prop) (c : Comp O I Γ t) : Prop :=
  ∀ ρ, P ρ → compQFit A Q c ρ

theorem compQFitOK_ret {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop} {e : Expr O Γ t} :
    CompQFitOK A Q P (.ret e) := fun _ _ => trivial

theorem compQFitOK_sample {Γ : List (Ty S)} {P : Env Γ → Prop}
    (s : I.smp.Samp) (e : Expr O Γ (I.smp.sDom s)) :
    CompQFitOK A Q P (.sample s e) := fun _ _ => trivial

theorem compQFitOK_query {Γ : List (Ty S)} {P : Env Γ → Prop}
    (g : I.Tag) (e : Expr O Γ (I.dom g)) (h : ∀ ρ, P ρ → Q g (e.eval ρ)) :
    CompQFitOK A Q P (.query g e) := h

theorem compQFitOK_bind {Γ : List (Ty S)} {a t : Ty S} {P : Env Γ → Prop}
    {c : Comp O I Γ a} {k : Comp O I (a :: Γ) t} {Qa : Env Γ → a.denote → Prop}
    (hc : CompQFitOK A Q P c)
    (hpost : ∀ ρ, P ρ → ∀ x ∈ gsupp I A (wireEval c ρ), Qa ρ x)
    (hk : CompQFitOK A Q (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) k) :
    CompQFitOK A Q P (.bind c k) := fun ρ hP =>
  ⟨hc ρ hP, fun x hx => hk (.cons x ρ) ⟨hP, hpost ρ hP x hx⟩⟩

theorem compQFitOK_ite {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop}
    {b : Expr O Γ .bool} {c d : Comp O I Γ t}
    (hc : CompQFitOK A Q (fun ρ => P ρ ∧ b.eval ρ = true) c)
    (hd : CompQFitOK A Q (fun ρ => P ρ ∧ b.eval ρ = false) d) :
    CompQFitOK A Q P (.ite b c d) := fun ρ hP => by
  dsimp only [compQFit]
  cases hb : b.eval ρ
  · exact hd ρ ⟨hP, hb⟩
  · exact hc ρ ⟨hP, hb⟩

theorem compQFitOK_caseOpt {Γ : List (Ty S)} {a t : Ty S} {P : Env Γ → Prop}
    {e : Expr O Γ (.opt a)} {n : Comp O I Γ t} {s : Comp O I (a :: Γ) t}
    (hn : CompQFitOK A Q (fun ρ => P ρ ∧ e.eval ρ = none) n)
    (hs : CompQFitOK A Q (fun ρ' => P (envTl ρ') ∧ e.eval (envTl ρ') = some (envHd ρ')) s) :
    CompQFitOK A Q P (.caseOpt e n s) := fun ρ hP => by
  dsimp only [compQFit]
  cases he : e.eval ρ with
  | none => exact hn ρ ⟨hP, he⟩
  | some x => exact hs (.cons x ρ) ⟨hP, he⟩

theorem compQFitOK_caseSum {Γ : List (Ty S)} {a b t : Ty S} {P : Env Γ → Prop}
    {e : Expr O Γ (.sum a b)} {l : Comp O I (a :: Γ) t} {r : Comp O I (b :: Γ) t}
    (hl : CompQFitOK A Q (fun ρ' => P (envTl ρ') ∧ e.eval (envTl ρ') = .inl (envHd ρ')) l)
    (hr : CompQFitOK A Q (fun ρ' => P (envTl ρ') ∧ e.eval (envTl ρ') = .inr (envHd ρ')) r) :
    CompQFitOK A Q P (.caseSum e l r) := fun ρ hP => by
  dsimp only [compQFit]
  cases he : e.eval ρ with
  | inl x => exact hl (.cons x ρ) ⟨hP, he⟩
  | inr y => exact hr (.cons y ρ) ⟨hP, he⟩

theorem compQFitOK_renameM {Γ Δ : List (Ty S)} {t : Ty S}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {P : Env Γ → Prop} {P' : Env Δ → Prop} {c : Comp O I Γ t}
    (hc : CompQFitOK A Q P c)
    (hMap : ∀ ρ', P' ρ' → ∃ ρ : Env Γ, P ρ ∧ ∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) :
    CompQFitOK A Q P' (c.renameM ξ) := fun ρ' hP' => by
  obtain ⟨ρ, hP, hξ⟩ := hMap ρ' hP'
  exact (compQFit_renameM A Q c ξ ρ ρ' hξ).2 (hc ρ hP)

/-- Hoare-style guarded-support postcondition certificate `GPostOK A P c Q`: mirrors Session's
`GPost` / `GPostRe` so `SessionWalker` walks postcondition-only proofs identically to `ShapeOK`! -/
@[expose] def GPostOK (A : AnsPred I) {Γ : List (Ty S)} {t : Ty S}
    (P : Env Γ → Prop) (c : Comp O I Γ t) (Q : Env Γ → t.denote → Prop) : Prop :=
  ∀ ρ, P ρ → ∀ y ∈ gsupp I A (wireEval c ρ), Q ρ y

theorem gPostOK_conseq {Γ : List (Ty S)} {t : Ty S} {P P' : Env Γ → Prop}
    {c : Comp O I Γ t} {Q Q' : Env Γ → t.denote → Prop}
    (h : GPostOK A P c Q)
    (hP : ∀ ρ, P' ρ → P ρ) (hQ : ∀ ρ y, P' ρ → Q ρ y → Q' ρ y) :
    GPostOK A P' c Q' := fun ρ hP' y hy => hQ ρ y hP' (h ρ (hP ρ hP') y hy)

theorem gPostOK_ret {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop}
    {e : Expr O Γ t} {Q : Env Γ → t.denote → Prop}
    (h : ∀ ρ, P ρ → Q ρ (e.eval ρ)) :
    GPostOK A P (.ret e) Q := fun ρ hP y hy => by
  cases mem_gsupp_pure hy
  exact h ρ hP

theorem gPostOK_bind {Γ : List (Ty S)} {a t : Ty S} {P : Env Γ → Prop}
    {c : Comp O I Γ a} {k : Comp O I (a :: Γ) t}
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → t.denote → Prop}
    (hc : GPostOK A P c Qa)
    (hk : GPostOK A (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) k
      (fun ρ' y => Qb (envTl ρ') y)) :
    GPostOK A P (.bind c k) Qb := fun ρ hP y hy => by
  obtain ⟨x, hx, hyk⟩ := mem_gsupp_bind hy
  exact hk (.cons x ρ) ⟨hP, hc ρ hP x hx⟩ y hyk

theorem gPostOK_ite {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop}
    {b : Expr O Γ .bool} {c d : Comp O I Γ t} {Q : Env Γ → t.denote → Prop}
    (hc : GPostOK A (fun ρ => P ρ ∧ b.eval ρ = true) c Q)
    (hd : GPostOK A (fun ρ => P ρ ∧ b.eval ρ = false) d Q) :
    GPostOK A P (.ite b c d) Q := fun ρ hP y hy => by
  dsimp only [wireEval] at hy
  cases hb : b.eval ρ
  · rw [hb] at hy; exact hd ρ ⟨hP, hb⟩ y hy
  · rw [hb] at hy; exact hc ρ ⟨hP, hb⟩ y hy

theorem gPostOK_caseOpt {Γ : List (Ty S)} {a t : Ty S} {P : Env Γ → Prop}
    {e : Expr O Γ (.opt a)} {n : Comp O I Γ t} {s : Comp O I (a :: Γ) t}
    {Q : Env Γ → t.denote → Prop}
    (hn : GPostOK A (fun ρ => P ρ ∧ e.eval ρ = none) n Q)
    (hs : GPostOK A (fun ρ' => P (envTl ρ') ∧ e.eval (envTl ρ') = some (envHd ρ')) s
      (fun ρ' y => Q (envTl ρ') y)) :
    GPostOK A P (.caseOpt e n s) Q := fun ρ hP y hy => by
  dsimp only [wireEval] at hy
  cases he : e.eval ρ with
  | none => rw [he] at hy; exact hn ρ ⟨hP, he⟩ y hy
  | some x => rw [he] at hy; exact hs (.cons x ρ) ⟨hP, he⟩ y hy

theorem gPostOK_caseSum {Γ : List (Ty S)} {a b t : Ty S} {P : Env Γ → Prop}
    {e : Expr O Γ (.sum a b)} {l : Comp O I (a :: Γ) t} {r : Comp O I (b :: Γ) t}
    {Q : Env Γ → t.denote → Prop}
    (hl : GPostOK A (fun ρ' => P (envTl ρ') ∧ e.eval (envTl ρ') = .inl (envHd ρ')) l
      (fun ρ' y => Q (envTl ρ') y))
    (hr : GPostOK A (fun ρ' => P (envTl ρ') ∧ e.eval (envTl ρ') = .inr (envHd ρ')) r
      (fun ρ' y => Q (envTl ρ') y)) :
    GPostOK A P (.caseSum e l r) Q := fun ρ hP y hy => by
  dsimp only [wireEval] at hy
  cases he : e.eval ρ with
  | inl x => rw [he] at hy; exact hl (.cons x ρ) ⟨hP, he⟩ y hy
  | inr y' => rw [he] at hy; exact hr (.cons y' ρ) ⟨hP, he⟩ y hy

theorem gPostOK_query {Γ : List (Ty S)} {P : Env Γ → Prop}
    (g : I.Tag) (e : Expr O Γ (I.dom g)) {Q : Env Γ → (I.cod g).denote → Prop}
    (h : ∀ ρ, P ρ → ∀ y, A g (e.eval ρ) y → Q ρ y) :
    GPostOK A P (.query g e) Q := fun ρ hP y hy =>
  h ρ hP y (gsupp_query_inr_subset A g _ hy)

theorem gPostOK_sample {Γ : List (Ty S)} {P : Env Γ → Prop}
    (s : I.smp.Samp) (e : Expr O Γ (I.smp.sDom s)) {Q : Env Γ → (I.smp.sTy s).denote → Prop}
    (h : ∀ ρ, P ρ → ∀ y ∈ support (I.smp.samp s (e.eval ρ)), Q ρ y) :
    GPostOK A P (.sample s e) Q := fun ρ hP y hy =>
  h ρ hP y (gsupp_coins_subset A _ hy)

theorem gPostOK_renameM {Γ Δ : List (Ty S)} {t : Ty S}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {P : Env Γ → Prop} {P' : Env Δ → Prop}
    {c : Comp O I Γ t} {Q : Env Γ → t.denote → Prop} {Q' : Env Δ → t.denote → Prop}
    (hc : GPostOK A P c Q)
    (hMap : ∀ ρ', P' ρ' → ∃ ρ : Env Γ, P ρ ∧
      (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) ∧ (∀ y, Q ρ y → Q' ρ' y)) :
    GPostOK A P' (c.renameM ξ) Q' := fun ρ' hP' y hy => by
  obtain ⟨ρ, hP, hξ, hQ⟩ := hMap ρ' hP'
  rw [wireEval_renameM c ξ ρ ρ' hξ] at hy
  exact hQ y (hc ρ hP y hy)

end CompQFitRules

end Computational.Proofs.WordRAM.Compile.AutoAbsInt.SessionEngine
