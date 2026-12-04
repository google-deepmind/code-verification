/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Auto.AbsDomain -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Auto.Analyzer -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.DynSites -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFits

/-!
# Path-Sensitive Upgraded Abstract Interpreter & Checking Combinators (`Compile/AutoAbsInt/RefinedAnalyzer`)

Untrusted, proof-only, `std3`-axiom-clean extension on top of `Compile/Auto/AbsDomain` and
`Compile/Auto/Analyzer`. Fixes the concrete blockers that previously prevented `Auto.Analyzer`
from being used on large real-world reductions (`CliHop1`, PQXDH, Session):

1. **Path-sensitive `.lt` branch refinement (`PathProj`, `AbsVal.refineNatLt`, `AbsEnv.refineNatLt`,
   `autoOKAcc_ite_lt_nat_path`)**: when branching on `Comp.ite (.lt (p.toExpr (.var v)) (.nat k))`,
   automatically tightens the targeted `NatAbs` field in `ε` to `min oldCap (k - 1)` in the `then`
   branch.
2. **Complete dead-branch pruning** for `AutoOKAcc` and `AutoExprOK` on `BoolAbs`, `OptTag`, and
   `SumTag` (`_bot`, `_tt`, `_ff`, `_none`, `_some`, `_inl`, `_inr`).
3. **Top-down checking-mode rules for `AutoExprOK`** (`autoExpr_ite_check`,
   `autoExpr_caseOpt_check`, `autoExpr_caseSum_check`) avoiding exponential `AbsVal.join` /
   `Nat.max` trees on deep nested `caseSum` expressions (e.g. `stepBaseMirrorHop1Expr`'s 26
   nested `caseSum`s).
4. **Work-normalized `AutoOKAcc` & `AutoExprOK` rules** (`_acc` / `_work` variants) so `0 + bigLit`
   terms are never emitted into the kernel (avoiding Lean 4's unary `Nat.add` zero-alignment
   `isDefEq` blowup on `≥ 10^9` work constants).
5. **Upgraded executable path-refining analyzer (`checkCompRefined`)** with soundness theorems
   `checkCompRefined_sound` and `autoOK_of_checkCompRefined`.
6. **Width-free / state-unconstrained computable dynamic-work analyzer (`analyzeDynExpr`,
   `checkDynRefined`)** over `OptAbsVal` (`Option (AbsVal B t)`, where `none` = unconstrained `⊤`)
   with tag-based dead-branch pruning for fast-path step budgets without reachability invariants
   (e.g. `hop1_step_budget_kind1`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.AutoAbsInt.RefinedAnalyzer

open OracleComp OracleSpec
open _root_.MainSecurity (Fits)
open _root_.ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (AbsEnv AbsVal BaseAbs BoolAbs NatAbs
  OptTag SumTag)
open Computational.Proofs.WordRAM.Compile.Auto.Analyzer (AutoExprOK AutoOK AutoOKAcc IfAbsHooks
  OpAbsHooks analyzeComp analyzeComp_sound analyzeExpr analyzeExpr_sound autoOKAcc_bind
  autoOKAcc_caseOpt autoOKAcc_caseSum autoOKAcc_ite autoOKAcc_ite_ff autoOKAcc_ite_tt
  autoOKAcc_of_autoOK autoOKAcc_ret autoOK_of_acc autoOK_query_hook autoOK_sample_hook)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred exprFitsW gsupp wireEval)

/-! ## §1. Path Projections & Path-Sensitive `.lt` Refinement -/

section PathRefinement

variable {S : Sig} {O : Ops S} {enc : (b : S.Base) → S.den b → List Bool} {B : BaseAbs S enc}

/-- Product-field projection path from `t` to a target type `u` (used for `.lt` branch
refinement such as `.fst .v0 < qStart`). -/
inductive PathProj : Ty S → Ty S → Type where
  | here {t : Ty S} : PathProj t t
  | fst {a b u : Ty S} : PathProj a u → PathProj (.prod a b) u
  | snd {a b u : Ty S} : PathProj b u → PathProj (.prod a b) u

/-- Concrete evaluation of a field projection path. -/
@[expose] def PathProj.eval : {t u : Ty S} → PathProj t u → t.denote → u.denote
  | _, _, .here, x => x
  | _, _, .fst p, x => p.eval x.1
  | _, _, .snd p, x => p.eval x.2

/-- Build the corresponding `Expr` projection applied to `e`. -/
@[expose] def PathProj.toExpr {Γ : List (Ty S)} :
    {t u : Ty S} → PathProj t u → Expr O Γ t → Expr O Γ u
  | _, _, .here, e => e
  | _, _, .fst p, e => p.toExpr (.fst e)
  | _, _, .snd p, e => p.toExpr (.snd e)

/-- Append `.fst` at the leaf of a projection path. -/
@[expose] def PathProj.compFst : {t a b : Ty S} → PathProj t (.prod a b) → PathProj t a
  | _, _, _, .here => .fst .here
  | _, _, _, .fst p => .fst (PathProj.compFst p)
  | _, _, _, .snd p => .snd (PathProj.compFst p)

/-- Append `.snd` at the leaf of a projection path. -/
@[expose] def PathProj.compSnd : {t a b : Ty S} → PathProj t (.prod a b) → PathProj t b
  | _, _, _, .here => .snd .here
  | _, _, _, .fst p => .fst (PathProj.compSnd p)
  | _, _, _, .snd p => .snd (PathProj.compSnd p)

theorem PathProj.toExpr_eval {Γ : List (Ty S)} :
    ∀ {t u : Ty S} (p : PathProj t u) (e : Expr O Γ t) (ρ : Env Γ),
      (p.toExpr e).eval ρ = p.eval (e.eval ρ)
  | _, _, .here, _, _ => rfl
  | _, _, .fst p, e, ρ => PathProj.toExpr_eval p (.fst e) ρ
  | _, _, .snd p, e, ρ => PathProj.toExpr_eval p (.snd e) ρ

theorem PathProj.toExpr_exprFitsW {w : Nat} {Γ : List (Ty S)} :
    ∀ {t u : Ty S} (p : PathProj t u) (e : Expr O Γ t) (ρ : Env Γ),
      exprFitsW w enc e ρ → exprFitsW w enc (p.toExpr e) ρ
  | _, _, .here, _, _, h => h
  | _, _, .fst p, e, ρ, h => PathProj.toExpr_exprFitsW p (.fst e) ρ h
  | _, _, .snd p, e, ρ, h => PathProj.toExpr_exprFitsW p (.snd e) ρ h

theorem PathProj.toExpr_exprWork {opW : (o : O.Op) → (O.dom o).denote → Nat} {Γ : List (Ty S)} :
    ∀ {t u : Ty S} (p : PathProj t u) (e : Expr O Γ t) (ρ : Env Γ),
      exprWork opW (p.toExpr e) ρ = exprWork opW e ρ
  | _, _, .here, _, _ => rfl
  | _, _, .fst p, e, ρ => PathProj.toExpr_exprWork p (.fst e) ρ
  | _, _, .snd p, e, ρ => PathProj.toExpr_exprWork p (.snd e) ρ

/-- Refine the `NatAbs` leaf targeted by `p` to satisfy `x < k` (i.e. `x ≤ k - 1`). -/
@[expose] def AbsVal.refineNatLt (B : BaseAbs S enc) :
    {t : Ty S} → PathProj t .nat → AbsVal B t → Nat → AbsVal B t
  | .nat, .here, a, k => ⟨min a.cap (k - 1), a.short⟩
  | .prod _ _, .fst p, (a, b), k => (AbsVal.refineNatLt B p a k, b)
  | .prod _ _, .snd p, (a, b), k => (a, AbsVal.refineNatLt B p b k)

theorem AbsVal.sat_refineNatLt (B : BaseAbs S enc) (w : Nat) :
    ∀ {t : Ty S} (p : PathProj t .nat) (a : AbsVal B t) (k : Nat) (x : t.denote),
      AbsVal.Sat B w t a x → p.eval x < k →
      AbsVal.Sat B w t (AbsVal.refineNatLt B p a k) x
  | .nat, .here, a, k, x, hsat, hlt => by
      dsimp only [AbsVal.refineNatLt, AbsVal.Sat, PathProj.eval] at hsat hlt ⊢
      exact Nat.le_min.2 ⟨hsat, Nat.le_sub_one_of_lt hlt⟩
  | .prod _ _, .fst p, (a, b), k, (x, y), hsat, hlt =>
      ⟨AbsVal.sat_refineNatLt B w p a k x hsat.1 hlt, hsat.2⟩
  | .prod _ _, .snd p, (a, b), k, (x, y), hsat, hlt =>
      ⟨hsat.1, AbsVal.sat_refineNatLt B w p b k y hsat.2 hlt⟩

theorem AbsVal.le_refineNatLt (B : BaseAbs S enc) :
    ∀ {t : Ty S} (p : PathProj t .nat) (a : AbsVal B t) (k : Nat),
      AbsVal.Le B t (AbsVal.refineNatLt B p a k) a
  | .nat, .here, _, _ => ⟨Nat.min_le_left _ _, id⟩
  | .prod _ _, .fst p, (a, b), k => ⟨AbsVal.le_refineNatLt B p a k, AbsVal.le_refl B _ b⟩
  | .prod _ _, .snd p, (a, b), k => ⟨AbsVal.le_refl B _ a, AbsVal.le_refineNatLt B p b k⟩

/-- Refine variable `v` in `ε` along projection path `p` with `< k`. -/
@[expose] def AbsEnv.refineNatLt (B : BaseAbs S enc) :
    {Γ : List (Ty S)} → {t : Ty S} → AbsEnv B Γ → Var Γ t → PathProj t .nat → Nat → AbsEnv B Γ
  | _ :: _, _, .cons a ε, .zero, p, k => .cons (AbsVal.refineNatLt B p a k) ε
  | _ :: _, _, .cons a ε, .succ v, p, k => .cons a (AbsEnv.refineNatLt B ε v p k)

theorem AbsEnv.sat_refineNatLt (B : BaseAbs S enc) (w : Nat) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (ε : AbsEnv B Γ) (v : Var Γ t) (p : PathProj t .nat)
      (k : Nat) (ρ : Env Γ),
      AbsEnv.Sat B w ε ρ → p.eval (ρ.get v) < k →
      AbsEnv.Sat B w (AbsEnv.refineNatLt B ε v p k) ρ
  | _ :: _, _, .cons a _, .zero, p, k, .cons x _, hsat, hlt =>
      ⟨AbsVal.sat_refineNatLt B w p a k x hsat.1 hlt, hsat.2⟩
  | _ :: _, _, .cons _ ε, .succ v, p, k, .cons _ ρ, hsat, hlt =>
      ⟨hsat.1, AbsEnv.sat_refineNatLt B w ε v p k ρ hsat.2 hlt⟩

/-- Extract `(v, p)` from a pure variable-projection expression `p.toExpr (.var v)`. -/
@[expose] def extractPathVar {Γ : List (Ty S)} :
    {t : Ty S} → Expr O Γ t → Option (Σ a : Ty S, Var Γ a × PathProj a t)
  | _, .var v => some ⟨_, v, .here⟩
  | _, .fst e =>
      match extractPathVar e with
      | some ⟨_, v, p⟩ => some ⟨_, v, PathProj.compFst p⟩
      | none => none
  | _, .snd e =>
      match extractPathVar e with
      | some ⟨_, v, p⟩ => some ⟨_, v, PathProj.compSnd p⟩
      | none => none
  | _, _ => none

private theorem compFst_eval :
    ∀ {t a b : Ty S} (p : PathProj t (.prod a b)) (x : t.denote),
      (PathProj.compFst p).eval x = (p.eval x).1
  | _, _, _, .here, _ => rfl
  | _, _, _, .fst p, x => compFst_eval p x.1
  | _, _, _, .snd p, x => compFst_eval p x.2

private theorem compSnd_eval :
    ∀ {t a b : Ty S} (p : PathProj t (.prod a b)) (x : t.denote),
      (PathProj.compSnd p).eval x = (p.eval x).2
  | _, _, _, .here, _ => rfl
  | _, _, _, .fst p, x => compSnd_eval p x.1
  | _, _, _, .snd p, x => compSnd_eval p x.2

theorem extractPathVar_eval {Γ : List (Ty S)} :
    ∀ {t : Ty S} (e : Expr O Γ t) {a : Ty S} {v : Var Γ a} {p : PathProj a t},
      extractPathVar e = some ⟨a, v, p⟩ →
      ∀ ρ : Env Γ, e.eval ρ = p.eval (ρ.get v)
  | _, .var _, _, _, _, h, _ => by
      cases h; rfl
  | _, .fst e, a, v, p, h, ρ => by
      unfold extractPathVar at h
      cases hsub : extractPathVar e with
      | none => rw [hsub] at h; cases h
      | some s =>
          rcases s with ⟨a', v', p'⟩
          rw [hsub] at h
          cases h
          dsimp only [Expr.eval]
          rw [extractPathVar_eval e hsub ρ, compFst_eval]
  | _, .snd e, a, v, p, h, ρ => by
      unfold extractPathVar at h
      cases hsub : extractPathVar e with
      | none => rw [hsub] at h; cases h
      | some s =>
          rcases s with ⟨a', v', p'⟩
          rw [hsub] at h
          cases h
          dsimp only [Expr.eval]
          rw [extractPathVar_eval e hsub ρ, compSnd_eval]
  | _, .unit, _, _, _, h, _ | _, .bool _, _, _, _, h, _ | _, .nat _, _, _, _, h, _
  | _, .add _ _, _, _, _, h, _ | _, .sub _ _, _, _, _, h, _ | _, .mulK _ _, _, _, _, h, _
  | _, .divK _ _, _, _, _, h, _ | _, .modK _ _, _, _, _, h, _ | _, .lt _ _, _, _, _, h, _
  | _, .eqN _ _, _, _, _, h, _ | _, .not _, _, _, _, h, _ | _, .and _ _, _, _, _, h, _
  | _, .ite _ _ _, _, _, _, h, _ | _, .pair _ _, _, _, _, h, _ | _, .inl _, _, _, _, h, _
  | _, .inr _, _, _, _, h, _ | _, .none, _, _, _, h, _ | _, .some _, _, _, _, h, _
  | _, .caseOpt _ _ _, _, _, _, h, _ | _, .caseSum _ _ _, _, _, _, h, _
  | _, .letE _ _, _, _, _, h, _ | _, .op _ _, _, _, _, h, _ | _, .nil, _, _, _, h, _
  | _, .cons _ _, _, _, _, h, _ | _, .len _, _, _, _, h, _ | _, .take _ _, _, _, _, h, _
  | _, .appendL _ _ _, _, _, _, h, _ | _, .findB _ _ _, _, _, _, h, _
  | _, .anyB _ _ _, _, _, _, h, _ | _, .mapB _ _ _, _, _, _, h, _
  | _, .foldrB _ _ _ _, _, _, _, h, _ | _, .tconst _, _, _, _, h, _
  | _, .tget _ _, _, _, _, h, _ | _, .tset _ _ _, _, _, _, h, _ => by
      cases h

end PathRefinement

/-! ## §2. Work-Normalized, Pruning, & Checking Rules for `AutoExprOK` and `AutoOKAcc` -/

section CheckingRules

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {B : BaseAbs S enc}
  {opW : (o : O.Op) → (O.dom o).denote → Nat}
  {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {W : SiteD O I}

/-- Adjust the work bound on `AutoExprOK` cleanly (used to eliminate `0 + w` / `w + 0` redexes). -/
theorem autoExpr_work_le {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {e : Expr O Γ t}
    {U : AbsVal B t} {w₁ w₂ : Nat}
    (h : AutoExprOK w enc B opW ε e U w₁) (hw : w₁ ≤ w₂) :
    AutoExprOK w enc B opW ε e U w₂ := fun ρ hF hρ => by
  obtain ⟨fe, se, we⟩ := h ρ hF hρ
  exact ⟨fe, se, Nat.le_trans we hw⟩

/-- Top-down checking rule for `Expr.ite` (no `AbsVal.join` or `Nat.max` built). -/
theorem autoExpr_ite_check {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ}
    {c : Expr O Γ .bool} {a b : Expr O Γ t}
    {bc : BoolAbs} {U : AbsVal B t} {wc wa wb wOut : Nat}
    (hc : AutoExprOK w enc B opW ε c bc wc)
    (ha : AutoExprOK w enc B opW ε a U wa)
    (hb : AutoExprOK w enc B opW ε b U wb)
    (hwa : wc + wa ≤ wOut) (hwb : wc + wb ≤ wOut) :
    AutoExprOK w enc B opW ε (.ite c a b) U wOut := fun ρ hF hρ => by
  obtain ⟨fc, _, hwc⟩ := hc ρ hF hρ
  obtain ⟨fa, sa, hwa'⟩ := ha ρ hF hρ
  obtain ⟨fb, sb, hwb'⟩ := hb ρ hF hρ
  refine ⟨⟨fc, by split <;> assumption⟩, ?_, ?_⟩
  · dsimp only [Expr.eval]; split <;> assumption
  · dsimp only [exprWork]
    have hm : max (exprWork opW a ρ) (exprWork opW b ρ) ≤ max wa wb := Nat.max_le.2
      ⟨Nat.le_trans hwa' (Nat.le_max_left _ _), Nat.le_trans hwb' (Nat.le_max_right _ _)⟩
    have hle : wc + max wa wb ≤ wOut := by omega
    exact Nat.le_trans (Nat.add_le_add hwc hm) hle

/-- Path-sensitive `Expr.caseOpt` pruning when scrutinee is `.bot` (unreachable). -/
theorem autoExpr_caseOpt_bot {Γ : List (Ty S)} {t u : Ty S} {ε : AbsEnv B Γ}
    {e : Expr O Γ (.opt t)} {n : Expr O Γ u} {s : Expr O (t :: Γ) u}
    {ae : AbsVal B t} {U : AbsVal B u} {we : Nat}
    (he : AutoExprOK w enc B opW ε e (.bot, ae) we) :
    AutoExprOK w enc B opW ε (.caseOpt e n s) U we := fun ρ hF hρ => by
  obtain ⟨_, se, _⟩ := he ρ hF hρ
  cases hv : e.eval ρ <;> rw [hv] at se <;> simp [AbsVal.Sat] at se

/-- Path-sensitive `Expr.caseOpt` pruning when scrutinee is `.none`. -/
theorem autoExpr_caseOpt_none {Γ : List (Ty S)} {t u : Ty S} {ε : AbsEnv B Γ}
    {e : Expr O Γ (.opt t)} {n : Expr O Γ u} {s : Expr O (t :: Γ) u}
    {ae : AbsVal B t} {U : AbsVal B u} {we wn wOut : Nat}
    (he : AutoExprOK w enc B opW ε e (.none, ae) we)
    (hn : AutoExprOK w enc B opW ε n U wn)
    (hw : we + wn ≤ wOut) :
    AutoExprOK w enc B opW ε (.caseOpt e n s) U wOut := fun ρ hF hρ => by
  obtain ⟨fe, se, hwe⟩ := he ρ hF hρ
  cases hv : e.eval ρ with
  | some _ => rw [hv] at se; simp [AbsVal.Sat] at se
  | none =>
      obtain ⟨fn, sn, hwn⟩ := hn ρ hF hρ
      refine ⟨⟨fe, by rw [hv]; exact fn⟩, ?_, ?_⟩
      · dsimp only [Expr.eval]; rw [hv]; exact sn
      · dsimp only [exprWork]; rw [hv]; dsimp only [Option.elim]
        exact Nat.le_trans (Nat.add_le_add hwe hwn) hw

/-- Path-sensitive `Expr.caseOpt` pruning when scrutinee is `.some`. -/
theorem autoExpr_caseOpt_some {Γ : List (Ty S)} {t u : Ty S} {ε : AbsEnv B Γ}
    {e : Expr O Γ (.opt t)} {n : Expr O Γ u} {s : Expr O (t :: Γ) u}
    {ae : AbsVal B t} {U : AbsVal B u} {we ws wOut : Nat}
    (he : AutoExprOK w enc B opW ε e (.some, ae) we)
    (hs : AutoExprOK w enc B opW (.cons ae ε) s U ws)
    (hw : we + ws ≤ wOut) :
    AutoExprOK w enc B opW ε (.caseOpt e n s) U wOut := fun ρ hF hρ => by
  obtain ⟨fe, se, hwe⟩ := he ρ hF hρ
  have hve := exprFitsW_val w enc e ρ hF fe
  cases hv : e.eval ρ with
  | none => rw [hv] at se; simp [AbsVal.Sat] at se
  | some v =>
      rw [hv] at se hve
      obtain ⟨fs, ss, hws⟩ := hs (.cons v ρ) ⟨hve, hF⟩ ⟨se, hρ⟩
      refine ⟨⟨fe, by rw [hv]; exact fs⟩, ?_, ?_⟩
      · dsimp only [Expr.eval]; rw [hv]; exact ss
      · dsimp only [exprWork]; rw [hv]; dsimp only [Option.elim]
        exact Nat.le_trans (Nat.add_le_add hwe hws) hw

/-- Top-down checking rule for `Expr.caseOpt` (no `AbsVal.join` or `Nat.max` built). -/
theorem autoExpr_caseOpt_check {Γ : List (Ty S)} {t u : Ty S} {ε : AbsEnv B Γ}
    {e : Expr O Γ (.opt t)} {n : Expr O Γ u} {s : Expr O (t :: Γ) u}
    {tg : OptTag} {ae : AbsVal B t} {U : AbsVal B u} {we wn ws wOut : Nat}
    (he : AutoExprOK w enc B opW ε e (tg, ae) we)
    (hn : AutoExprOK w enc B opW ε n U wn)
    (hs : AutoExprOK w enc B opW (.cons ae ε) s U ws)
    (hwn : we + wn ≤ wOut) (hws : we + ws ≤ wOut) :
    AutoExprOK w enc B opW ε (.caseOpt e n s) U wOut := fun ρ hF hρ => by
  obtain ⟨fe, se, hwe⟩ := he ρ hF hρ
  have hve := exprFitsW_val w enc e ρ hF fe
  cases hv : e.eval ρ with
  | none =>
      obtain ⟨fn, sn, hwn'⟩ := hn ρ hF hρ
      refine ⟨⟨fe, by rw [hv]; exact fn⟩, ?_, ?_⟩
      · dsimp only [Expr.eval]; rw [hv]; exact sn
      · dsimp only [exprWork]; rw [hv]; dsimp only [Option.elim]
        exact Nat.le_trans (Nat.add_le_add hwe hwn') hwn
  | some v =>
      rw [hv] at se hve
      have hsae : AbsVal.Sat B w t ae v := by
        cases tg <;> simp [AbsVal.Sat] at se <;> exact se
      obtain ⟨fs, ss, hws'⟩ := hs (.cons v ρ) ⟨hve, hF⟩ ⟨hsae, hρ⟩
      refine ⟨⟨fe, by rw [hv]; exact fs⟩, ?_, ?_⟩
      · dsimp only [Expr.eval]; rw [hv]; exact ss
      · dsimp only [exprWork]; rw [hv]; dsimp only [Option.elim]
        exact Nat.le_trans (Nat.add_le_add hwe hws') hws

/-- Path-sensitive `Expr.caseSum` pruning when scrutinee is `.bot`. -/
theorem autoExpr_caseSum_bot {Γ : List (Ty S)} {t u v : Ty S} {ε : AbsEnv B Γ}
    {e : Expr O Γ (.sum t u)} {l : Expr O (t :: Γ) v} {r : Expr O (u :: Γ) v}
    {al : AbsVal B t} {ar : AbsVal B u} {U : AbsVal B v} {we : Nat}
    (he : AutoExprOK w enc B opW ε e (.bot, al, ar) we) :
    AutoExprOK w enc B opW ε (.caseSum e l r) U we := fun ρ hF hρ => by
  obtain ⟨_, se, _⟩ := he ρ hF hρ
  cases hv : e.eval ρ <;> rw [hv] at se <;> simp [AbsVal.Sat] at se

/-- Path-sensitive `Expr.caseSum` pruning when scrutinee is `.inl`. -/
theorem autoExpr_caseSum_inl {Γ : List (Ty S)} {t u v : Ty S} {ε : AbsEnv B Γ}
    {e : Expr O Γ (.sum t u)} {l : Expr O (t :: Γ) v} {r : Expr O (u :: Γ) v}
    {al : AbsVal B t} {ar : AbsVal B u} {U : AbsVal B v} {we wl wOut : Nat}
    (he : AutoExprOK w enc B opW ε e (.inl, al, ar) we)
    (hl : AutoExprOK w enc B opW (.cons al ε) l U wl)
    (hw : we + wl ≤ wOut) :
    AutoExprOK w enc B opW ε (.caseSum e l r) U wOut := fun ρ hF hρ => by
  obtain ⟨fe, se, hwe⟩ := he ρ hF hρ
  have hve := exprFitsW_val w enc e ρ hF fe
  cases hv : e.eval ρ with
  | inr _ => rw [hv] at se; simp [AbsVal.Sat] at se
  | inl x =>
      rw [hv] at se hve
      obtain ⟨fl, sl, hwl⟩ := hl (.cons x ρ) ⟨hve, hF⟩ ⟨se, hρ⟩
      refine ⟨⟨fe, by rw [hv]; exact fl⟩, ?_, ?_⟩
      · dsimp only [Expr.eval]; rw [hv]; exact sl
      · dsimp only [exprWork]; rw [hv]; dsimp only [Sum.elim]
        exact Nat.le_trans (Nat.add_le_add hwe hwl) hw

/-- Path-sensitive `Expr.caseSum` pruning when scrutinee is `.inr`. -/
theorem autoExpr_caseSum_inr {Γ : List (Ty S)} {t u v : Ty S} {ε : AbsEnv B Γ}
    {e : Expr O Γ (.sum t u)} {l : Expr O (t :: Γ) v} {r : Expr O (u :: Γ) v}
    {al : AbsVal B t} {ar : AbsVal B u} {U : AbsVal B v} {we wr wOut : Nat}
    (he : AutoExprOK w enc B opW ε e (.inr, al, ar) we)
    (hr : AutoExprOK w enc B opW (.cons ar ε) r U wr)
    (hw : we + wr ≤ wOut) :
    AutoExprOK w enc B opW ε (.caseSum e l r) U wOut := fun ρ hF hρ => by
  obtain ⟨fe, se, hwe⟩ := he ρ hF hρ
  have hve := exprFitsW_val w enc e ρ hF fe
  cases hv : e.eval ρ with
  | inl _ => rw [hv] at se; simp [AbsVal.Sat] at se
  | inr y =>
      rw [hv] at se hve
      obtain ⟨fr, sr, hwr⟩ := hr (.cons y ρ) ⟨hve, hF⟩ ⟨se, hρ⟩
      refine ⟨⟨fe, by rw [hv]; exact fr⟩, ?_, ?_⟩
      · dsimp only [Expr.eval]; rw [hv]; exact sr
      · dsimp only [exprWork]; rw [hv]; dsimp only [Sum.elim]
        exact Nat.le_trans (Nat.add_le_add hwe hwr) hw

/-- Top-down checking rule for `Expr.caseSum` (no `AbsVal.join` or `Nat.max` built). -/
theorem autoExpr_caseSum_check {Γ : List (Ty S)} {t u v : Ty S} {ε : AbsEnv B Γ}
    {e : Expr O Γ (.sum t u)} {l : Expr O (t :: Γ) v} {r : Expr O (u :: Γ) v}
    {tg : SumTag} {al : AbsVal B t} {ar : AbsVal B u} {U : AbsVal B v} {we wl wr wOut : Nat}
    (he : AutoExprOK w enc B opW ε e (tg, al, ar) we)
    (hl : AutoExprOK w enc B opW (.cons al ε) l U wl)
    (hr : AutoExprOK w enc B opW (.cons ar ε) r U wr)
    (hwl : we + wl ≤ wOut) (hwr : we + wr ≤ wOut) :
    AutoExprOK w enc B opW ε (.caseSum e l r) U wOut := fun ρ hF hρ => by
  obtain ⟨fe, se, hwe⟩ := he ρ hF hρ
  have hve := exprFitsW_val w enc e ρ hF fe
  cases hv : e.eval ρ with
  | inl x =>
      rw [hv] at se hve
      have hsal : AbsVal.Sat B w t al x := by
        cases tg <;> simp [AbsVal.Sat] at se <;> exact se
      obtain ⟨fl, sl, hwl'⟩ := hl (.cons x ρ) ⟨hve, hF⟩ ⟨hsal, hρ⟩
      refine ⟨⟨fe, by rw [hv]; exact fl⟩, ?_, ?_⟩
      · dsimp only [Expr.eval]; rw [hv]; exact sl
      · dsimp only [exprWork]; rw [hv]; dsimp only [Sum.elim]
        exact Nat.le_trans (Nat.add_le_add hwe hwl') hwl
  | inr y =>
      rw [hv] at se hve
      have hsar : AbsVal.Sat B w u ar y := by
        cases tg <;> simp [AbsVal.Sat] at se <;> exact se
      obtain ⟨fr, sr, hwr'⟩ := hr (.cons y ρ) ⟨hve, hF⟩ ⟨hsar, hρ⟩
      refine ⟨⟨fe, by rw [hv]; exact fr⟩, ?_, ?_⟩
      · dsimp only [Expr.eval]; rw [hv]; exact sr
      · dsimp only [exprWork]; rw [hv]; dsimp only [Sum.elim]
        exact Nat.le_trans (Nat.add_le_add hwe hwr') hwr

/-- Work-clean `Expr.letE` rule avoiding `0 + w` accumulation. -/
theorem autoExpr_letE_work {Γ : List (Ty S)} {t u : Ty S} {ε : AbsEnv B Γ}
    {x : Expr O Γ t} {body : Expr O (t :: Γ) u}
    {ax : AbsVal B t} {ab : AbsVal B u} {wx wb wOut : Nat}
    (hx : AutoExprOK w enc B opW ε x ax wx)
    (hb : AutoExprOK w enc B opW (.cons ax ε) body ab wb)
    (hw : wx + wb ≤ wOut) :
    AutoExprOK w enc B opW ε (.letE x body) ab wOut := fun ρ hF hρ => by
  obtain ⟨fx, sx, hwx⟩ := hx ρ hF hρ
  have hvx := exprFitsW_val w enc x ρ hF fx
  obtain ⟨fb, sb, hwb⟩ := hb (.cons (x.eval ρ) ρ) ⟨hvx, hF⟩ ⟨sx, hρ⟩
  exact ⟨⟨fx, fb⟩, sb, Nat.le_trans (Nat.add_le_add hwx hwb) hw⟩

/-- `AutoOKAcc` helper: weaken the accumulated `used` counter cleanly (`used + delta ≤ used'`),
preventing `0 + bigLit` chains in kernel terms. -/
theorem autoOKAcc_used_le {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {c : Comp O I Γ t}
    {U : AbsVal B t} {used₁ used₂ cap : Nat}
    (h : AutoOKAcc w enc B A Q W ε c U used₂ cap) (hle : used₁ ≤ used₂) :
    AutoOKAcc w enc B A Q W ε c U used₁ cap := fun ρ hF hρ => by
  obtain ⟨fc, sc, qc, hwc⟩ := h ρ hF hρ
  exact ⟨fc, sc, qc, Nat.le_trans (Nat.add_le_add_right hle _) hwc⟩

/-- Work-clean `.bind (.ret e) k` rule: does NOT require `AbsVal.Caps` on `e`'s abstract value
because `exprFitsW_val` supplies `ValFitsW` directly! -/
theorem autoOKAcc_bind_ret_acc {Γ : List (Ty S)} {a t : Ty S} {ε : AbsEnv B Γ}
    {e : Expr O Γ a} {k : Comp O I (a :: Γ) t}
    {Ue : AbsVal B a} {U : AbsVal B t} {we used used' cap : Nat}
    (he : AutoExprOK w enc B W.f ε e Ue we)
    (hused : used + we ≤ used')
    (hk : AutoOKAcc w enc B A Q W (.cons Ue ε) k U used' cap) :
    AutoOKAcc w enc B A Q W ε (.bind (.ret e) k) U used cap := fun ρ hF hρ => by
  obtain ⟨fe, se, hwe⟩ := he ρ hF hρ
  have hve := exprFitsW_val w enc e ρ hF fe
  obtain ⟨fk, sk, qk, hwk⟩ := hk (.cons (e.eval ρ) ρ) ⟨hve, hF⟩ ⟨se, hρ⟩
  refine ⟨⟨fe, fun x hx => by
      dsimp only [wireEval] at hx; cases mem_gsupp_pure hx; exact ⟨hve, fk⟩⟩,
    fun y hy => by
      dsimp only [wireEval] at hy
      obtain ⟨x, hx, hyk⟩ := mem_gsupp_bind hy
      cases mem_gsupp_pure hx
      exact sk y hyk,
    ⟨trivial, fun x hx => by
      dsimp only [wireEval] at hx; cases mem_gsupp_pure hx; exact qk⟩,
    ?_⟩
  dsimp only [dynX]
  have hsup : sSup ((fun x => dynX A W k (.cons x ρ)) '' gsupp I A (pure (e.eval ρ))) ≤
      dynX A W k (.cons (e.eval ρ) ρ) := by
    refine csSup_le' ?_
    rintro _ ⟨x, hx, rfl⟩
    cases mem_gsupp_pure hx
    exact Nat.le_refl _
  exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add hwe hsup) used)
    (by
      rw [← Nat.add_assoc]
      exact Nat.le_trans (Nat.add_le_add_right hused _) hwk)

/-- Work-clean `.bind (.query g e) k` rule fusing `autoOK_query_hook` and `autoOKAcc_bind`. -/
theorem autoOKAcc_bind_query_acc (G : IfAbsHooks I B) (hQ : G.QuerySound w A Q W.q) (g : I.Tag)
    {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ}
    {e : Expr O Γ (I.dom g)} {k : Comp O I (I.cod g :: Γ) t}
    {a : AbsVal B (I.dom g)} {U : AbsVal B t} {we used used' cap : Nat}
    (he : AutoExprOK w enc B W.f ε e a we)
    (out : AbsVal B (I.cod g)) (qw : Nat)
    (hdom : G.qDomCond g a)
    (hout : G.ansVal g a = out) (hwork : G.qWork g a = qw)
    (hcap : AbsVal.Caps B w (I.cod g) out)
    (hused : used + (we + qw) ≤ used')
    (hcap_le : used' ≤ cap)
    (hk : AutoOKAcc w enc B A Q W (.cons out ε) k U used' cap) :
    AutoOKAcc w enc B A Q W ε (.bind (.query g e) k) U used cap :=
  autoOKAcc_bind (autoOK_query_hook G hQ g he out qw hdom hout hwork hcap) hcap
    (autoOKAcc_used_le hk hused) (Nat.le_trans hused hcap_le)

/-- Path-sensitive `Comp.ite` pruning when condition is `BoolAbs.bot`. -/
theorem autoOKAcc_ite_bot {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ}
    {b : Expr O Γ .bool} {c d : Comp O I Γ t} {U : AbsVal B t} {wb used cap : Nat}
    (hb : AutoExprOK w enc B W.f ε b BoolAbs.bot wb) :
    AutoOKAcc w enc B A Q W ε (.ite b c d) U used cap := fun ρ hF hρ => by
  obtain ⟨_, sb, _⟩ := hb ρ hF hρ
  exact False.elim sb

/-- Work-clean `Comp.ite` pruning when condition is `BoolAbs.tt`. -/
theorem autoOKAcc_ite_tt_acc {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ}
    {b : Expr O Γ .bool} {c d : Comp O I Γ t} {U : AbsVal B t} {wb used used' cap : Nat}
    (hb : AutoExprOK w enc B W.f ε b BoolAbs.tt wb)
    (hused : used + wb ≤ used')
    (hc : AutoOKAcc w enc B A Q W ε c U used' cap) :
    AutoOKAcc w enc B A Q W ε (.ite b c d) U used cap :=
  autoOKAcc_ite_tt hb (autoOKAcc_used_le hc hused)

/-- Work-clean `Comp.ite` pruning when condition is `BoolAbs.ff`. -/
theorem autoOKAcc_ite_ff_acc {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ}
    {b : Expr O Γ .bool} {c d : Comp O I Γ t} {U : AbsVal B t} {wb used used' cap : Nat}
    (hb : AutoExprOK w enc B W.f ε b BoolAbs.ff wb)
    (hused : used + wb ≤ used')
    (hd : AutoOKAcc w enc B A Q W ε d U used' cap) :
    AutoOKAcc w enc B A Q W ε (.ite b c d) U used cap :=
  autoOKAcc_ite_ff hb (autoOKAcc_used_le hd hused)

/-- Work-clean `Comp.ite` general rule. -/
theorem autoOKAcc_ite_acc {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ}
    {b : Expr O Γ .bool} {c d : Comp O I Γ t} {bt : BoolAbs} {U : AbsVal B t}
    {wb used used' cap : Nat}
    (hb : AutoExprOK w enc B W.f ε b bt wb)
    (hused : used + wb ≤ used')
    (hc : AutoOKAcc w enc B A Q W ε c U used' cap)
    (hd : AutoOKAcc w enc B A Q W ε d U used' cap) :
    AutoOKAcc w enc B A Q W ε (.ite b c d) U used cap :=
  autoOKAcc_ite hb (autoOKAcc_used_le hc hused) (autoOKAcc_used_le hd hused)

/-- **Path-sensitive `.lt` branch refinement rule for `AutoOKAcc`**: on
`.ite (.lt lhs (.nat k)) c d` where `lhs` projects variable `v` along `p`, refines `ε` to
`ε.refineNatLt v p k` inside the `then` branch! -/
theorem autoOKAcc_ite_lt_nat_path {Γ : List (Ty S)} {a t : Ty S} {ε : AbsEnv B Γ}
    {v : Var Γ a} {p : PathProj a .nat} {k : Nat}
    {c d : Comp O I Γ t} {U : AbsVal B t} {used cap : Nat}
    (hk : Fits w k)
    (hc : AutoOKAcc w enc B A Q W (AbsEnv.refineNatLt B ε v p k) c U used cap)
    (hd : AutoOKAcc w enc B A Q W ε d U used cap) :
    AutoOKAcc w enc B A Q W ε (.ite (.lt (p.toExpr (.var v)) (.nat k)) c d) U used cap :=
  fun ρ hF hρ => by
  let lhs : Expr O Γ .nat := p.toExpr (.var v)
  have hvar : exprFitsW w enc (Expr.var (O := O) v) ρ := trivial
  have hfl : exprFitsW w enc lhs ρ := PathProj.toExpr_exprFitsW p (.var v) ρ hvar
  have hwl : exprWork W.f lhs ρ = 0 := PathProj.toExpr_exprWork p (.var v) ρ
  have hev : lhs.eval ρ = p.eval (ρ.get v) := by
    dsimp only [lhs]; rw [PathProj.toExpr_eval]; rfl
  have hfb : exprFitsW w enc (.lt lhs (.nat k)) ρ := ⟨hfl, hk⟩
  have hwb : exprWork W.f (.lt lhs (.nat k)) ρ = 0 := by
    dsimp only [exprWork]; rw [hwl]
  cases hbv : decide (p.eval (ρ.get v) < k) with
  | true =>
      have hlt : p.eval (ρ.get v) < k := of_decide_eq_true hbv
      have hρ' := AbsEnv.sat_refineNatLt B w ε v p k ρ hρ hlt
      obtain ⟨fc, sc, qc, hwc⟩ := hc ρ hF hρ'
      have hbe : (Expr.lt lhs (.nat k)).eval ρ = true := by
        dsimp only [Expr.eval]; rw [hev]; exact hbv
      refine ⟨⟨hfb, by rw [hbe]; exact fc⟩,
        fun y hy => by dsimp only [wireEval] at hy; rw [hbe] at hy; exact sc y hy,
        by dsimp only [compQFit]; rw [hbe]; exact qc,
        by dsimp only [dynX]; rw [hbe, hwb]; simp only [Nat.zero_add, ↓reduceIte]; exact hwc⟩
  | false =>
      obtain ⟨fd, sd, qd, hwd⟩ := hd ρ hF hρ
      have hbe : (Expr.lt lhs (.nat k)).eval ρ = false := by
        dsimp only [Expr.eval]; rw [hev]; exact hbv
      refine ⟨⟨hfb, by rw [hbe]; exact fd⟩,
        fun y hy => by dsimp only [wireEval] at hy; rw [hbe] at hy; exact sd y hy,
        by dsimp only [compQFit]; rw [hbe]; exact qd,
        by dsimp only [dynX]; rw [hbe, hwb]; simp only [Nat.zero_add, Bool.false_eq_true, ↓reduceIte]; exact hwd⟩

/-- General `.ite (.lt lhs (.nat k))` refinement via `extractPathVar` (works on ANY `lhs` for
which `extractPathVar lhs = some ⟨a, v, p⟩` without syntactically rewriting `lhs` to `p.toExpr`). -/
theorem autoOKAcc_ite_lt_nat_extract {Γ : List (Ty S)} {a t : Ty S} {ε : AbsEnv B Γ}
    {lhs : Expr O Γ .nat} {v : Var Γ a} {p : PathProj a .nat} {k : Nat}
    {al : NatAbs} {wl : Nat}
    {c d : Comp O I Γ t} {U : AbsVal B t} {used used' cap : Nat}
    (hex : extractPathVar lhs = some ⟨a, v, p⟩)
    (hlhs : AutoExprOK w enc B W.f ε lhs al wl)
    (hk : Fits w k)
    (hused : used + wl ≤ used')
    (hc : AutoOKAcc w enc B A Q W (AbsEnv.refineNatLt B ε v p k) c U used' cap)
    (hd : AutoOKAcc w enc B A Q W ε d U used' cap) :
    AutoOKAcc w enc B A Q W ε (.ite (.lt lhs (.nat k)) c d) U used cap :=
  fun ρ hF hρ => by
  obtain ⟨fl, _, hwl⟩ := hlhs ρ hF hρ
  have hev : lhs.eval ρ = p.eval (ρ.get v) := extractPathVar_eval lhs hex ρ
  have hfb : exprFitsW w enc (.lt lhs (.nat k)) ρ := And.intro fl hk
  have hwb : exprWork W.f (.lt lhs (.nat k)) ρ ≤ wl := by
    dsimp only [exprWork]; rw [Nat.add_zero]; exact hwl
  cases hbv : decide (p.eval (ρ.get v) < k) with
  | true =>
      have hlt : p.eval (ρ.get v) < k := of_decide_eq_true hbv
      have hρ' := AbsEnv.sat_refineNatLt B w ε v p k ρ hρ hlt
      obtain ⟨fc, sc, qc, hwc⟩ := hc ρ hF hρ'
      have hbe : (Expr.lt lhs (.nat k)).eval ρ = true := by
        dsimp only [Expr.eval]; rw [hev]; exact hbv
      refine ⟨⟨hfb, by rw [hbe]; exact fc⟩,
        fun y hy => by dsimp only [wireEval] at hy; rw [hbe] at hy; exact sc y hy,
        by dsimp only [compQFit]; rw [hbe]; exact qc,
        ?_⟩
      dsimp only [dynX]; rw [hbe]; simp only [↓reduceIte]
      exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hwb _) used)
        (by rw [← Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_right hused _) hwc)
  | false =>
      obtain ⟨fd, sd, qd, hwd⟩ := hd ρ hF hρ
      have hbe : (Expr.lt lhs (.nat k)).eval ρ = false := by
        dsimp only [Expr.eval]; rw [hev]; exact hbv
      refine ⟨⟨hfb, by rw [hbe]; exact fd⟩,
        fun y hy => by dsimp only [wireEval] at hy; rw [hbe] at hy; exact sd y hy,
        by dsimp only [compQFit]; rw [hbe]; exact qd,
        ?_⟩
      dsimp only [dynX]; rw [hbe]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hwb _) used)
        (by rw [← Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_right hused _) hwd)

/-- Path-sensitive `Comp.caseOpt` pruning when scrutinee is `.bot`. -/
theorem autoOKAcc_caseOpt_bot {Γ : List (Ty S)} {a t : Ty S} {ε : AbsEnv B Γ}
    {e : Expr O Γ (.opt a)} {n : Comp O I Γ t} {s : Comp O I (a :: Γ) t}
    {ae : AbsVal B a} {U : AbsVal B t} {we used cap : Nat}
    (he : AutoExprOK w enc B W.f ε e (.bot, ae) we) :
    AutoOKAcc w enc B A Q W ε (.caseOpt e n s) U used cap := fun ρ hF hρ => by
  obtain ⟨_, se, _⟩ := he ρ hF hρ
  cases hx : e.eval ρ <;> rw [hx] at se <;> simp [AbsVal.Sat] at se

/-- Path-sensitive `Comp.caseOpt` pruning when scrutinee is `.none`. -/
theorem autoOKAcc_caseOpt_none_acc {Γ : List (Ty S)} {a t : Ty S} {ε : AbsEnv B Γ}
    {e : Expr O Γ (.opt a)} {n : Comp O I Γ t} {s : Comp O I (a :: Γ) t}
    {ae : AbsVal B a} {U : AbsVal B t} {we used used' cap : Nat}
    (he : AutoExprOK w enc B W.f ε e (.none, ae) we)
    (hused : used + we ≤ used')
    (hn : AutoOKAcc w enc B A Q W ε n U used' cap) :
    AutoOKAcc w enc B A Q W ε (.caseOpt e n s) U used cap := fun ρ hF hρ => by
  obtain ⟨fe, se, hwe⟩ := he ρ hF hρ
  cases hx : e.eval ρ with
  | some _ => rw [hx] at se; simp [AbsVal.Sat] at se
  | none =>
      obtain ⟨fn, sn, qn, hwn⟩ := hn ρ hF hρ
      refine ⟨⟨fe, by rw [hx]; exact fn⟩,
        fun y hy => by dsimp only [wireEval] at hy; rw [hx] at hy; exact sn y hy,
        by dsimp only [compQFit]; rw [hx]; exact qn,
        ?_⟩
      dsimp only [dynX]; rw [hx]; dsimp only [Option.elim]
      exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hwe _) used)
        (by rw [← Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_right hused _) hwn)

/-- Path-sensitive `Comp.caseOpt` pruning when scrutinee is `.some`. -/
theorem autoOKAcc_caseOpt_some_acc {Γ : List (Ty S)} {a t : Ty S} {ε : AbsEnv B Γ}
    {e : Expr O Γ (.opt a)} {n : Comp O I Γ t} {s : Comp O I (a :: Γ) t}
    {ae : AbsVal B a} {U : AbsVal B t} {we used used' cap : Nat}
    (he : AutoExprOK w enc B W.f ε e (.some, ae) we)
    (hused : used + we ≤ used')
    (hs : AutoOKAcc w enc B A Q W (.cons ae ε) s U used' cap) :
    AutoOKAcc w enc B A Q W ε (.caseOpt e n s) U used cap := fun ρ hF hρ => by
  obtain ⟨fe, se, hwe⟩ := he ρ hF hρ
  have hve := exprFitsW_val w enc e ρ hF fe
  cases hx : e.eval ρ with
  | none => rw [hx] at se; simp [AbsVal.Sat] at se
  | some v =>
      rw [hx] at se hve
      obtain ⟨fs, ss, qs, hws⟩ := hs (.cons v ρ) ⟨hve, hF⟩ ⟨se, hρ⟩
      refine ⟨⟨fe, by rw [hx]; exact fs⟩,
        fun y hy => by dsimp only [wireEval] at hy; rw [hx] at hy; exact ss y hy,
        by dsimp only [compQFit]; rw [hx]; exact qs,
        ?_⟩
      dsimp only [dynX]; rw [hx]; dsimp only [Option.elim]
      exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hwe _) used)
        (by rw [← Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_right hused _) hws)

/-- Work-clean `Comp.caseOpt` general rule. -/
theorem autoOKAcc_caseOpt_acc {Γ : List (Ty S)} {a t : Ty S} {ε : AbsEnv B Γ}
    {e : Expr O Γ (.opt a)} {n : Comp O I Γ t} {s : Comp O I (a :: Γ) t}
    {tg : OptTag} {ae : AbsVal B a} {U : AbsVal B t} {we used used' cap : Nat}
    (he : AutoExprOK w enc B W.f ε e (tg, ae) we)
    (hused : used + we ≤ used')
    (hn : AutoOKAcc w enc B A Q W ε n U used' cap)
    (hs : AutoOKAcc w enc B A Q W (.cons ae ε) s U used' cap) :
    AutoOKAcc w enc B A Q W ε (.caseOpt e n s) U used cap :=
  autoOKAcc_caseOpt he (autoOKAcc_used_le hn hused) (autoOKAcc_used_le hs hused)

/-- Path-sensitive `Comp.caseSum` pruning when scrutinee is `.bot`. -/
theorem autoOKAcc_caseSum_bot {Γ : List (Ty S)} {a b t : Ty S} {ε : AbsEnv B Γ}
    {e : Expr O Γ (.sum a b)} {l : Comp O I (a :: Γ) t} {r : Comp O I (b :: Γ) t}
    {al : AbsVal B a} {ar : AbsVal B b} {U : AbsVal B t} {we used cap : Nat}
    (he : AutoExprOK w enc B W.f ε e (.bot, al, ar) we) :
    AutoOKAcc w enc B A Q W ε (.caseSum e l r) U used cap := fun ρ hF hρ => by
  obtain ⟨_, se, _⟩ := he ρ hF hρ
  cases hx : e.eval ρ <;> rw [hx] at se <;> simp [AbsVal.Sat] at se

/-- Path-sensitive `Comp.caseSum` pruning when scrutinee is `.inl`. -/
theorem autoOKAcc_caseSum_inl_acc {Γ : List (Ty S)} {a b t : Ty S} {ε : AbsEnv B Γ}
    {e : Expr O Γ (.sum a b)} {l : Comp O I (a :: Γ) t} {r : Comp O I (b :: Γ) t}
    {al : AbsVal B a} {ar : AbsVal B b} {U : AbsVal B t} {we used used' cap : Nat}
    (he : AutoExprOK w enc B W.f ε e (.inl, al, ar) we)
    (hused : used + we ≤ used')
    (hl : AutoOKAcc w enc B A Q W (.cons al ε) l U used' cap) :
    AutoOKAcc w enc B A Q W ε (.caseSum e l r) U used cap := fun ρ hF hρ => by
  obtain ⟨fe, se, hwe⟩ := he ρ hF hρ
  have hve := exprFitsW_val w enc e ρ hF fe
  cases hx : e.eval ρ with
  | inr _ => rw [hx] at se; simp [AbsVal.Sat] at se
  | inl x =>
      rw [hx] at se hve
      obtain ⟨fl, sl, ql, hwl⟩ := hl (.cons x ρ) ⟨hve, hF⟩ ⟨se, hρ⟩
      refine ⟨⟨fe, by rw [hx]; exact fl⟩,
        fun y hy => by dsimp only [wireEval] at hy; rw [hx] at hy; exact sl y hy,
        by dsimp only [compQFit]; rw [hx]; exact ql,
        ?_⟩
      dsimp only [dynX]; rw [hx]; dsimp only [Sum.elim]
      exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hwe _) used)
        (by rw [← Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_right hused _) hwl)

/-- Path-sensitive `Comp.caseSum` pruning when scrutinee is `.inr`. -/
theorem autoOKAcc_caseSum_inr_acc {Γ : List (Ty S)} {a b t : Ty S} {ε : AbsEnv B Γ}
    {e : Expr O Γ (.sum a b)} {l : Comp O I (a :: Γ) t} {r : Comp O I (b :: Γ) t}
    {al : AbsVal B a} {ar : AbsVal B b} {U : AbsVal B t} {we used used' cap : Nat}
    (he : AutoExprOK w enc B W.f ε e (.inr, al, ar) we)
    (hused : used + we ≤ used')
    (hr : AutoOKAcc w enc B A Q W (.cons ar ε) r U used' cap) :
    AutoOKAcc w enc B A Q W ε (.caseSum e l r) U used cap := fun ρ hF hρ => by
  obtain ⟨fe, se, hwe⟩ := he ρ hF hρ
  have hve := exprFitsW_val w enc e ρ hF fe
  cases hx : e.eval ρ with
  | inl _ => rw [hx] at se; simp [AbsVal.Sat] at se
  | inr y =>
      rw [hx] at se hve
      obtain ⟨fr, sr, qr, hwr⟩ := hr (.cons y ρ) ⟨hve, hF⟩ ⟨se, hρ⟩
      refine ⟨⟨fe, by rw [hx]; exact fr⟩,
        fun y hy => by dsimp only [wireEval] at hy; rw [hx] at hy; exact sr y hy,
        by dsimp only [compQFit]; rw [hx]; exact qr,
        ?_⟩
      dsimp only [dynX]; rw [hx]; dsimp only [Sum.elim]
      exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hwe _) used)
        (by rw [← Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_right hused _) hwr)

/-- Work-clean `Comp.caseSum` general rule. -/
theorem autoOKAcc_caseSum_acc {Γ : List (Ty S)} {a b t : Ty S} {ε : AbsEnv B Γ}
    {e : Expr O Γ (.sum a b)} {l : Comp O I (a :: Γ) t} {r : Comp O I (b :: Γ) t}
    {tg : SumTag} {al : AbsVal B a} {ar : AbsVal B b} {U : AbsVal B t} {we used used' cap : Nat}
    (he : AutoExprOK w enc B W.f ε e (tg, al, ar) we)
    (hused : used + we ≤ used')
    (hl : AutoOKAcc w enc B A Q W (.cons al ε) l U used' cap)
    (hr : AutoOKAcc w enc B A Q W (.cons ar ε) r U used' cap) :
    AutoOKAcc w enc B A Q W ε (.caseSum e l r) U used cap :=
  autoOKAcc_caseSum he (autoOKAcc_used_le hl hused) (autoOKAcc_used_le hr hused)

end CheckingRules

/-! ## §3. Upgraded Executable Path-Refining Analyzer (`checkCompRefined`) -/

section ComputableAnalyzer

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  {enc : (b : S.Base) → S.den b → List Bool} {B : BaseAbs S enc}

/-- Recognizer for `.lt lhs (.nat k)` with `extractPathVar lhs = some ⟨a, v, p⟩` without dependent
elimination on `Expr`. -/
@[expose] def extractLtNatPath {Γ : List (Ty S)} :
    Expr O Γ .bool → Option (Σ a : Ty S, Expr O Γ .nat × Var Γ a × PathProj a .nat × Nat)
  | .lt lhs (.nat k) =>
      match extractPathVar lhs with
      | some ⟨a, v, p⟩ => some ⟨a, lhs, v, p, k⟩
      | none => none
  | _ => none

private theorem extractLtNatPath_eq {Γ : List (Ty S)}
    (b : Expr O Γ .bool) {a : Ty S} {lhs : Expr O Γ .nat} {v : Var Γ a}
    {p : PathProj a .nat} {k : Nat}
    (h : extractLtNatPath b = some ⟨a, lhs, v, p, k⟩) :
    b = .lt lhs (.nat k) ∧ extractPathVar lhs = some ⟨a, v, p⟩ := by
  unfold extractLtNatPath at h
  split at h
  · split at h
    · cases h; exact ⟨rfl, by assumption⟩
    · cases h
  · cases h

/-- **Upgraded computable path-refining abstract checker** extending `Auto.Analyzer.checkComp`
with `.lt (proj var) (.nat k)` path refinement and full dead-branch pruning on `BoolAbs`,
`OptTag`, and `SumTag`, without building `AbsVal.join` or `Nat.max` across branches. -/
@[expose] def checkCompRefined (w : Nat) (H : OpAbsHooks O B) (G : IfAbsHooks I B) :
    {Γ : List (Ty S)} → {t : Ty S} → AbsEnv B Γ → Comp O I Γ t →
    AbsVal B t → Nat → Nat → Prop
  | _, t, ε, .ret e, U, used, cap =>
      let re := analyzeExpr w H ε e
      re.2.2 ∧ AbsVal.Le B t re.1 U ∧ used + re.2.1 ≤ cap
  | _, _, ε, .query g e, U, used, cap =>
      let re := analyzeExpr w H ε e
      let out := G.ansVal g re.1
      let qw := G.qWork g re.1
      re.2.2 ∧ G.qDomCond g re.1 ∧ AbsVal.Caps B w (I.cod g) out ∧
        AbsVal.Le B (I.cod g) out U ∧ used + (re.2.1 + qw) ≤ cap
  | _, _, ε, .sample s e, U, used, cap =>
      let re := analyzeExpr w H ε e
      let out := G.smpVal s re.1
      let sw := G.smpWork s re.1
      re.2.2 ∧ G.smpCond s re.1 ∧ AbsVal.Caps B w (I.smp.sTy s) out ∧
        AbsVal.Le B (I.smp.sTy s) out U ∧ used + (re.2.1 + sw) ≤ cap
  | _, _, ε, .bind c k, U, used, cap =>
      match c with
      | .ret e =>
          let re := analyzeExpr w H ε e
          re.2.2 ∧ checkCompRefined w H G (.cons re.1 ε) k U (used + re.2.1) cap
      | .query g e =>
          let re := analyzeExpr w H ε e
          let out := G.ansVal g re.1
          let qw := G.qWork g re.1
          let used' := used + (re.2.1 + qw)
          re.2.2 ∧ G.qDomCond g re.1 ∧ AbsVal.Caps B w (I.cod g) out ∧ used' ≤ cap ∧
            checkCompRefined w H G (.cons out ε) k U used' cap
      | c =>
          let rc := analyzeComp w H G ε c
          rc.2.2 ∧ AbsVal.Caps B w _ rc.1 ∧ used + rc.2.1 ≤ cap ∧
            checkCompRefined w H G (.cons rc.1 ε) k U (used + rc.2.1) cap
  | _, _, ε, .ite b c d, U, used, cap =>
      match extractLtNatPath b with
      | some ⟨_, lhs, v, p, k⟩ =>
          let rl := analyzeExpr w H ε lhs
          rl.2.2 ∧ Fits w k ∧
            checkCompRefined w H G (AbsEnv.refineNatLt B ε v p k) c U (used + rl.2.1) cap ∧
            checkCompRefined w H G ε d U (used + rl.2.1) cap
      | none =>
          let rb := analyzeExpr w H ε b
          match rb.1 with
          | BoolAbs.bot => rb.2.2
          | BoolAbs.tt => rb.2.2 ∧ checkCompRefined w H G ε c U (used + rb.2.1) cap
          | BoolAbs.ff => rb.2.2 ∧ checkCompRefined w H G ε d U (used + rb.2.1) cap
          | BoolAbs.top =>
              rb.2.2 ∧
                checkCompRefined w H G ε c U (used + rb.2.1) cap ∧
                checkCompRefined w H G ε d U (used + rb.2.1) cap
  | _, _, ε, .caseOpt e n s, U, used, cap =>
      let re := analyzeExpr w H ε e
      match re.1.1 with
      | OptTag.bot => re.2.2
      | OptTag.none => re.2.2 ∧ checkCompRefined w H G ε n U (used + re.2.1) cap
      | OptTag.some => re.2.2 ∧ checkCompRefined w H G (.cons re.1.2 ε) s U (used + re.2.1) cap
      | OptTag.any =>
          re.2.2 ∧
            checkCompRefined w H G ε n U (used + re.2.1) cap ∧
            checkCompRefined w H G (.cons re.1.2 ε) s U (used + re.2.1) cap
  | _, _, ε, .caseSum e l r, U, used, cap =>
      let re := analyzeExpr w H ε e
      match re.1.1 with
      | SumTag.bot => re.2.2
      | SumTag.inl => re.2.2 ∧ checkCompRefined w H G (.cons re.1.2.1 ε) l U (used + re.2.1) cap
      | SumTag.inr => re.2.2 ∧ checkCompRefined w H G (.cons re.1.2.2 ε) r U (used + re.2.1) cap
      | SumTag.any =>
          re.2.2 ∧
            checkCompRefined w H G (.cons re.1.2.1 ε) l U (used + re.2.1) cap ∧
            checkCompRefined w H G (.cons re.1.2.2 ε) r U (used + re.2.1) cap
  | _, t, ε, c, U, used, cap =>
      let rc := analyzeComp w H G ε c
      rc.2.2 ∧ AbsVal.Le B t rc.1 U ∧ used + rc.2.1 ≤ cap

private theorem checkCompRefined_ite_bool {w : Nat} {H : OpAbsHooks O B} {G : IfAbsHooks I B}
    {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {W : SiteD O I}
    (hH : H.Sound w W.f)
    {Γ : List (Ty S)} {t : Ty S} (ε : AbsEnv B Γ)
    (b : Expr O Γ .bool) (c d : Comp O I Γ t) (U : AbsVal B t) (used cap : Nat)
    (ihc : ∀ ε' u', checkCompRefined w H G ε' c U u' cap → AutoOKAcc w enc B A Q W ε' c U u' cap)
    (ihd : ∀ ε' u', checkCompRefined w H G ε' d U u' cap → AutoOKAcc w enc B A Q W ε' d U u' cap)
    (h : match (analyzeExpr w H ε b).1 with
         | BoolAbs.bot => (analyzeExpr w H ε b).2.2
         | BoolAbs.tt => (analyzeExpr w H ε b).2.2 ∧
             checkCompRefined w H G ε c U (used + (analyzeExpr w H ε b).2.1) cap
         | BoolAbs.ff => (analyzeExpr w H ε b).2.2 ∧
             checkCompRefined w H G ε d U (used + (analyzeExpr w H ε b).2.1) cap
         | BoolAbs.top => (analyzeExpr w H ε b).2.2 ∧
             checkCompRefined w H G ε c U (used + (analyzeExpr w H ε b).2.1) cap ∧
             checkCompRefined w H G ε d U (used + (analyzeExpr w H ε b).2.1) cap) :
    AutoOKAcc w enc B A Q W ε (.ite b c d) U used cap := by
  generalize hrb : analyzeExpr w H ε b = rb at h
  have hsound : rb.2.2 → AutoExprOK w enc B W.f ε b rb.1 rb.2.1 := fun hs => by
    rw [← hrb]; exact analyzeExpr_sound w W.f H hH b ε (by rw [hrb]; exact hs)
  cases htag : rb.1 with
  | bot =>
      rw [htag] at h
      exact autoOKAcc_ite_bot (by rw [← htag]; exact hsound h)
  | tt =>
      rw [htag] at h
      exact autoOKAcc_ite_tt (by rw [← htag]; exact hsound h.1) (ihc ε _ h.2)
  | ff =>
      rw [htag] at h
      exact autoOKAcc_ite_ff (by rw [← htag]; exact hsound h.1) (ihd ε _ h.2)
  | top =>
      rw [htag] at h
      exact autoOKAcc_ite (hsound h.1) (ihc ε _ h.2.1) (ihd ε _ h.2.2)

/-- **Soundness of `checkCompRefined`**: a passing check discharges the full 4-in-1 `AutoOKAcc`
certificate (`compFitsW`, `gsupp Sat`, `compQFit`/`WireQDom`, and `used + dynX ≤ cap`). -/
theorem checkCompRefined_sound {w : Nat} {H : OpAbsHooks O B} {G : IfAbsHooks I B}
    {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {W : SiteD O I}
    (hH : H.Sound w W.f) (hQ : G.QuerySound w A Q W.q) (hS : G.SmpSound w W.s) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (ε : AbsEnv B Γ) (c : Comp O I Γ t)
      (U : AbsVal B t) (used cap : Nat),
      checkCompRefined w H G ε c U used cap →
      AutoOKAcc w enc B A Q W ε c U used cap
  | _, _, ε, .ret e, U, used, cap, h => by
      obtain ⟨hse, hle, hw⟩ := h
      exact autoOKAcc_ret (analyzeExpr_sound w W.f H hH e ε hse) hle hw
  | _, _, ε, .query g e, U, used, cap, h => by
      obtain ⟨hse, hdom, hcap, hle, hw⟩ := h
      exact autoOKAcc_of_autoOK
        (autoOK_query_hook G hQ g (analyzeExpr_sound w W.f H hH e ε hse) _ _ hdom rfl rfl hcap) hle hw
  | _, _, ε, .sample s e, U, used, cap, h => by
      obtain ⟨hse, hcond, hcap, hle, hw⟩ := h
      exact autoOKAcc_of_autoOK
        (autoOK_sample_hook G hS s (analyzeExpr_sound w W.f H hH e ε hse) _ _ hcond rfl rfl hcap) hle hw
  | _, _, ε, .bind c k, U, used, cap, h => by
      have ihk := fun ε' u' hk => checkCompRefined_sound hH hQ hS ε' k U u' cap hk
      cases c with
      | ret e =>
          dsimp only [checkCompRefined] at h
          obtain ⟨hse, hk⟩ := h
          exact autoOKAcc_bind_ret_acc (analyzeExpr_sound w W.f H hH e ε hse) (Nat.le_refl _) (ihk _ _ hk)
      | query g e =>
          dsimp only [checkCompRefined] at h
          obtain ⟨hse, hdom, hcap, hle, hk⟩ := h
          exact autoOKAcc_bind_query_acc G hQ g (analyzeExpr_sound w W.f H hH e ε hse) _ _ hdom rfl rfl
            hcap (Nat.le_refl _) hle (ihk _ _ hk)
      | _ =>
          dsimp only [checkCompRefined] at h
          obtain ⟨hsc, hcap, hle, hk⟩ := h
          exact autoOKAcc_bind
            (analyzeComp_sound w A Q W H G hH hS hQ _ ε hsc)
            hcap (ihk _ _ hk) hle
  | _, _, ε, .ite b c d, U, used, cap, h => by
      have ihc := fun ε' u' hc => checkCompRefined_sound hH hQ hS ε' c U u' cap hc
      have ihd := fun ε' u' hd => checkCompRefined_sound hH hQ hS ε' d U u' cap hd
      dsimp only [checkCompRefined] at h
      cases hx : extractLtNatPath b with
      | some s =>
          rcases s with ⟨a, lhs, v, p, k⟩
          rw [hx] at h
          obtain ⟨rfl, hex⟩ := extractLtNatPath_eq b hx
          obtain ⟨hsl, hfk, hc, hd⟩ := h
          exact autoOKAcc_ite_lt_nat_extract hex (analyzeExpr_sound w W.f H hH lhs ε hsl) hfk
            (Nat.le_refl _) (ihc _ _ hc) (ihd _ _ hd)
      | none =>
          rw [hx] at h
          exact checkCompRefined_ite_bool hH ε b c d U used cap ihc ihd h
  | _, _, ε, .caseOpt e n s, U, used, cap, h => by
      dsimp only [checkCompRefined] at h
      generalize hre : analyzeExpr w H ε e = re at h
      have hsound : re.2.2 → AutoExprOK w enc B W.f ε e re.1 re.2.1 := fun hs => by
        rw [← hre]; exact analyzeExpr_sound w W.f H hH e ε (by rw [hre]; exact hs)
      rcases re with ⟨⟨tg, ae⟩, we, se⟩
      cases tg with
      | bot => exact autoOKAcc_caseOpt_bot (hsound h)
      | none =>
          exact autoOKAcc_caseOpt_none_acc (hsound h.1) (Nat.le_refl _)
            (checkCompRefined_sound hH hQ hS ε n U _ cap h.2)
      | some =>
          exact autoOKAcc_caseOpt_some_acc (hsound h.1) (Nat.le_refl _)
            (checkCompRefined_sound hH hQ hS (.cons ae ε) s U _ cap h.2)
      | any =>
          exact autoOKAcc_caseOpt (hsound h.1)
            (checkCompRefined_sound hH hQ hS ε n U _ cap h.2.1)
            (checkCompRefined_sound hH hQ hS (.cons ae ε) s U _ cap h.2.2)
  | _, _, ε, .caseSum e l r, U, used, cap, h => by
      dsimp only [checkCompRefined] at h
      generalize hre : analyzeExpr w H ε e = re at h
      have hsound : re.2.2 → AutoExprOK w enc B W.f ε e re.1 re.2.1 := fun hs => by
        rw [← hre]; exact analyzeExpr_sound w W.f H hH e ε (by rw [hre]; exact hs)
      rcases re with ⟨⟨tg, al, ar⟩, we, se⟩
      cases tg with
      | bot => exact autoOKAcc_caseSum_bot (hsound h)
      | inl =>
          exact autoOKAcc_caseSum_inl_acc (hsound h.1) (Nat.le_refl _)
            (checkCompRefined_sound hH hQ hS (.cons al ε) l U _ cap h.2)
      | inr =>
          exact autoOKAcc_caseSum_inr_acc (hsound h.1) (Nat.le_refl _)
            (checkCompRefined_sound hH hQ hS (.cons ar ε) r U _ cap h.2)
      | any =>
          exact autoOKAcc_caseSum (hsound h.1)
            (checkCompRefined_sound hH hQ hS (.cons al ε) l U _ cap h.2.1)
            (checkCompRefined_sound hH hQ hS (.cons ar ε) r U _ cap h.2.2)
  | _, _, ε, .iter n e body, U, used, cap, h => by
      obtain ⟨hsc, hle, hw⟩ := h
      exact autoOKAcc_of_autoOK
        (analyzeComp_sound w A Q W H G hH hS hQ (.iter n e body) ε hsc) hle hw
  | _, _, ε, .findM K l p, U, used, cap, h => by
      obtain ⟨hsc, hle, hw⟩ := h
      exact autoOKAcc_of_autoOK
        (analyzeComp_sound w A Q W H G hH hS hQ (.findM K l p) ε hsc) hle hw
  | _, _, ε, .anyM K l p, U, used, cap, h => by
      obtain ⟨hsc, hle, hw⟩ := h
      exact autoOKAcc_of_autoOK
        (analyzeComp_sound w A Q W H G hH hS hQ (.anyM K l p) ε hsc) hle hw
  | _, _, ε, .mapM K l f, U, used, cap, h => by
      obtain ⟨hsc, hle, hw⟩ := h
      exact autoOKAcc_of_autoOK
        (analyzeComp_sound w A Q W H G hH hS hQ (.mapM K l f) ε hsc) hle hw
  | _, _, ε, .consumeFirstM K l p mk, U, used, cap, h => by
      obtain ⟨hsc, hle, hw⟩ := h
      exact autoOKAcc_of_autoOK
        (analyzeComp_sound w A Q W H G hH hS hQ (.consumeFirstM K l p mk) ε hsc) hle hw
  | _, _, ε, .foldM K l z f, U, used, cap, h => by
      obtain ⟨hsc, hle, hw⟩ := h
      exact autoOKAcc_of_autoOK
        (analyzeComp_sound w A Q W H G hH hS hQ (.foldM K l z f) ε hsc) hle hw

/-- Top-level `AutoOK` soundness corollary of `checkCompRefined`. -/
theorem autoOK_of_checkCompRefined {w : Nat} {H : OpAbsHooks O B} {G : IfAbsHooks I B}
    {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {W : SiteD O I}
    (hH : H.Sound w W.f) (hQ : G.QuerySound w A Q W.q) (hS : G.SmpSound w W.s)
    {Γ : List (Ty S)} {t : Ty S} (ε : AbsEnv B Γ) (c : Comp O I Γ t)
    (U : AbsVal B t) (cap : Nat)
    (h : checkCompRefined w H G ε c U 0 cap) :
    AutoOK w enc B A Q W ε c U cap :=
  autoOK_of_acc (checkCompRefined_sound hH hQ hS ε c U 0 cap h)

end ComputableAnalyzer


/-! ## §4. Width-Free / State-Unconstrained Computable Dynamic-Work Analyzer (`checkDynRefined`) -/

section DynWorkAnalyzer

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  {enc : (b : S.Base) → S.den b → List Bool} {B : BaseAbs S enc}

/-- Optional abstract value: `none` represents an unconstrained value (`⊤`, satisfied by every
concrete value without `Fits` or reachability assumptions). -/
abbrev OptAbsVal (B : BaseAbs S enc) (t : Ty S) : Type := Option (AbsVal B t)

@[expose] def OptAbsVal.Sat (B : BaseAbs S enc) (w : Nat) (t : Ty S) :
    OptAbsVal B t → t.denote → Prop
  | none, _ => True
  | some a, x => AbsVal.Sat B w t a x

/-- Environment of optional abstract values. -/
inductive OptAbsEnv (B : BaseAbs S enc) : List (Ty S) → Type where
  | nil : OptAbsEnv B []
  | cons {t : Ty S} {Γ : List (Ty S)} : OptAbsVal B t → OptAbsEnv B Γ → OptAbsEnv B (t :: Γ)

@[expose] def OptAbsEnv.get (B : BaseAbs S enc) :
    {Γ : List (Ty S)} → {t : Ty S} → OptAbsEnv B Γ → Var Γ t → OptAbsVal B t
  | _ :: _, _, .cons a _, .zero => a
  | _ :: _, _, .cons _ ε, .succ v => OptAbsEnv.get B ε v

@[expose] def OptAbsEnv.Sat (B : BaseAbs S enc) (w : Nat) :
    {Γ : List (Ty S)} → OptAbsEnv B Γ → Env Γ → Prop
  | [], .nil, .nil => True
  | _ :: _, .cons a ε, .cons x ρ => OptAbsVal.Sat B w _ a x ∧ OptAbsEnv.Sat B w ε ρ

theorem OptAbsEnv.sat_get (B : BaseAbs S enc) (w : Nat) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (ε : OptAbsEnv B Γ) (ρ : Env Γ) (v : Var Γ t),
      OptAbsEnv.Sat B w ε ρ → OptAbsVal.Sat B w t (OptAbsEnv.get B ε v) (ρ.get v)
  | _ :: _, _, .cons _ _, .cons _ _, .zero, h => h.1
  | _ :: _, _, .cons _ ε, .cons _ ρ, .succ v, h => OptAbsEnv.sat_get B w ε ρ v h.2

/-- Width-free computable expression analyzer for op-free expressions with tag-based dead-branch
pruning (`BoolAbs`, `OptTag`, `SumTag`). Evaluates e.g. `isRoQueryExpr .v0` to `some BoolAbs.tt`
with work `0` even when state variables are unconstrained (`none`). -/
@[expose] def analyzeDynExpr :
    {Γ : List (Ty S)} → {t : Ty S} → OptAbsEnv B Γ → Expr O Γ t → OptAbsVal B t × Nat × Prop
  | _, _, ε, .var v => (OptAbsEnv.get B ε v, 0, True)
  | _, _, _, .unit => (some (), 0, True)
  | _, _, _, .bool b => (some (BoolAbs.ofBool b), 0, True)
  | _, _, _, .nat n => (some ⟨n, false⟩, 0, True)
  | _, _, _, .none => (some (.none, AbsVal.bot B _), 0, True)
  | _, _, _, .nil => (some (0, AbsVal.bot B _), 0, True)
  | _, _, ε, .some e =>
      let r := analyzeDynExpr ε e
      (r.1.map (fun a => (.some, a)), r.2.1, r.2.2)
  | _, _, ε, .pair a b =>
      let ra := analyzeDynExpr ε a
      let rb := analyzeDynExpr ε b
      let v := match ra.1, rb.1 with | some x, some y => some (x, y) | _, _ => none
      (v, ra.2.1 + rb.2.1, ra.2.2 ∧ rb.2.2)
  | _, _, ε, .fst e =>
      let r := analyzeDynExpr ε e
      (r.1.map Prod.fst, r.2.1, r.2.2)
  | _, _, ε, .snd e =>
      let r := analyzeDynExpr ε e
      (r.1.map Prod.snd, r.2.1, r.2.2)
  | _, _, ε, .inl e =>
      let r := analyzeDynExpr ε e
      (r.1.map (fun a => (.inl, a, AbsVal.bot B _)), r.2.1, r.2.2)
  | _, _, ε, .inr e =>
      let r := analyzeDynExpr ε e
      (r.1.map (fun b => (.inr, AbsVal.bot B _, b)), r.2.1, r.2.2)
  | _, _, ε, .not e =>
      let r := analyzeDynExpr ε e
      (r.1.map BoolAbs.not, r.2.1, r.2.2)
  | _, _, ε, .and a b =>
      let ra := analyzeDynExpr ε a
      let rb := analyzeDynExpr ε b
      let v := match ra.1, rb.1 with | some x, some y => some (BoolAbs.and x y) | _, _ => none
      (v, ra.2.1 + rb.2.1, ra.2.2 ∧ rb.2.2)
  | _, _, ε, .letE x b =>
      let rx := analyzeDynExpr ε x
      let rb := analyzeDynExpr (.cons rx.1 ε) b
      (rb.1, rx.2.1 + rb.2.1, rx.2.2 ∧ rb.2.2)
  | _, _, ε, .ite c a b =>
      let rc := analyzeDynExpr ε c
      let ra := analyzeDynExpr ε a
      let rb := analyzeDynExpr ε b
      let v := match rc.1 with
        | some .tt => ra.1
        | some .ff => rb.1
        | _ => none
      (v, rc.2.1 + max ra.2.1 rb.2.1, rc.2.2 ∧ ra.2.2 ∧ rb.2.2)
  | _, _, ε, .caseOpt e n s =>
      let re := analyzeDynExpr ε e
      match re.1 with
      | some (.bot, _) => (none, re.2.1, re.2.2)
      | some (.none, _) =>
          let rn := analyzeDynExpr ε n
          (rn.1, re.2.1 + rn.2.1, re.2.2 ∧ rn.2.2)
      | some (.some, ae) =>
          let rs := analyzeDynExpr (.cons (some ae) ε) s
          (rs.1, re.2.1 + rs.2.1, re.2.2 ∧ rs.2.2)
      | some (.any, ae) =>
          let rn := analyzeDynExpr ε n
          let rs := analyzeDynExpr (.cons (some ae) ε) s
          (none, re.2.1 + max rn.2.1 rs.2.1, re.2.2 ∧ rn.2.2 ∧ rs.2.2)
      | none =>
          let rn := analyzeDynExpr ε n
          let rs := analyzeDynExpr (.cons none ε) s
          (none, re.2.1 + max rn.2.1 rs.2.1, re.2.2 ∧ rn.2.2 ∧ rs.2.2)
  | _, _, ε, .caseSum e l r =>
      let re := analyzeDynExpr ε e
      match re.1 with
      | some (.bot, _, _) => (none, re.2.1, re.2.2)
      | some (.inl, al, _) =>
          let rl := analyzeDynExpr (.cons (some al) ε) l
          (rl.1, re.2.1 + rl.2.1, re.2.2 ∧ rl.2.2)
      | some (.inr, _, ar) =>
          let rr := analyzeDynExpr (.cons (some ar) ε) r
          (rr.1, re.2.1 + rr.2.1, re.2.2 ∧ rr.2.2)
      | some (.any, al, ar) =>
          let rl := analyzeDynExpr (.cons (some al) ε) l
          let rr := analyzeDynExpr (.cons (some ar) ε) r
          (none, re.2.1 + max rl.2.1 rr.2.1, re.2.2 ∧ rl.2.2 ∧ rr.2.2)
      | none =>
          let rl := analyzeDynExpr (.cons none ε) l
          let rr := analyzeDynExpr (.cons none ε) r
          (none, re.2.1 + max rl.2.1 rr.2.1, re.2.2 ∧ rl.2.2 ∧ rr.2.2)
  | _, _, _, _ => (none, 0, False)

theorem analyzeDynExpr_sound (w : Nat) (opW : (o : O.Op) → (O.dom o).denote → Nat) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ε : OptAbsEnv B Γ),
      (analyzeDynExpr (B := B) ε e).2.2 →
      ∀ ρ : Env Γ, OptAbsEnv.Sat B w ε ρ →
        OptAbsVal.Sat B w t (analyzeDynExpr (B := B) ε e).1 (e.eval ρ) ∧
        exprWork opW e ρ ≤ (analyzeDynExpr (B := B) ε e).2.1
  | _, _, .var v, ε, _, ρ, hρ => ⟨OptAbsEnv.sat_get B w ε ρ v hρ, Nat.le_refl 0⟩
  | _, _, .unit, _, _, _, _ => ⟨trivial, Nat.le_refl 0⟩
  | _, _, .bool b, _, _, _, _ => ⟨BoolAbs.sat_ofBool b, Nat.le_refl 0⟩
  | _, _, .nat n, _, _, _, _ => ⟨Nat.le_refl n, Nat.le_refl 0⟩
  | _, _, .none, _, _, _, _ => ⟨trivial, Nat.le_refl 0⟩
  | _, _, .nil, _, _, _, _ => ⟨⟨Nat.le_refl 0, fun _ h => nomatch h⟩, Nat.le_refl 0⟩
  | _, _, .some e, ε, hok, ρ, hρ => by
      obtain ⟨se, we⟩ := analyzeDynExpr_sound w opW e ε hok ρ hρ
      dsimp only [analyzeDynExpr]; cases h : (analyzeDynExpr (B := B) ε e).1 with
      | none => exact ⟨trivial, we⟩
      | some a => rw [h] at se; exact ⟨se, we⟩
  | _, _, .pair a b, ε, hok, ρ, hρ => by
      obtain ⟨sa, wa⟩ := analyzeDynExpr_sound w opW a ε hok.1 ρ hρ
      obtain ⟨sb, wb⟩ := analyzeDynExpr_sound w opW b ε hok.2 ρ hρ
      dsimp only [analyzeDynExpr]
      cases ha : (analyzeDynExpr (B := B) ε a).1 <;> cases hb : (analyzeDynExpr (B := B) ε b).1
      · exact ⟨trivial, Nat.add_le_add wa wb⟩
      · exact ⟨trivial, Nat.add_le_add wa wb⟩
      · exact ⟨trivial, Nat.add_le_add wa wb⟩
      · rw [ha] at sa; rw [hb] at sb; exact ⟨⟨sa, sb⟩, Nat.add_le_add wa wb⟩
  | _, _, .fst e, ε, hok, ρ, hρ => by
      obtain ⟨se, we⟩ := analyzeDynExpr_sound w opW e ε hok ρ hρ
      dsimp only [analyzeDynExpr]; cases h : (analyzeDynExpr (B := B) ε e).1 with
      | none => exact ⟨trivial, we⟩
      | some a => rw [h] at se; exact ⟨se.1, we⟩
  | _, _, .snd e, ε, hok, ρ, hρ => by
      obtain ⟨se, we⟩ := analyzeDynExpr_sound w opW e ε hok ρ hρ
      dsimp only [analyzeDynExpr]; cases h : (analyzeDynExpr (B := B) ε e).1 with
      | none => exact ⟨trivial, we⟩
      | some a => rw [h] at se; exact ⟨se.2, we⟩
  | _, _, .inl e, ε, hok, ρ, hρ => by
      obtain ⟨se, we⟩ := analyzeDynExpr_sound w opW e ε hok ρ hρ
      dsimp only [analyzeDynExpr]; cases h : (analyzeDynExpr (B := B) ε e).1 with
      | none => exact ⟨trivial, we⟩
      | some a => rw [h] at se; exact ⟨se, we⟩
  | _, _, .inr e, ε, hok, ρ, hρ => by
      obtain ⟨se, we⟩ := analyzeDynExpr_sound w opW e ε hok ρ hρ
      dsimp only [analyzeDynExpr]; cases h : (analyzeDynExpr (B := B) ε e).1 with
      | none => exact ⟨trivial, we⟩
      | some b => rw [h] at se; exact ⟨se, we⟩
  | _, _, .not e, ε, hok, ρ, hρ => by
      obtain ⟨se, we⟩ := analyzeDynExpr_sound w opW e ε hok ρ hρ
      dsimp only [analyzeDynExpr]; cases h : (analyzeDynExpr (B := B) ε e).1 with
      | none => exact ⟨trivial, we⟩
      | some a => rw [h] at se; exact ⟨BoolAbs.sat_not se, we⟩
  | _, _, .and a b, ε, hok, ρ, hρ => by
      obtain ⟨sa, wa⟩ := analyzeDynExpr_sound w opW a ε hok.1 ρ hρ
      obtain ⟨sb, wb⟩ := analyzeDynExpr_sound w opW b ε hok.2 ρ hρ
      dsimp only [analyzeDynExpr]
      cases ha : (analyzeDynExpr (B := B) ε a).1 <;> cases hb : (analyzeDynExpr (B := B) ε b).1
      · exact ⟨trivial, Nat.add_le_add wa wb⟩
      · exact ⟨trivial, Nat.add_le_add wa wb⟩
      · exact ⟨trivial, Nat.add_le_add wa wb⟩
      · rw [ha] at sa; rw [hb] at sb; exact ⟨BoolAbs.sat_and sa sb, Nat.add_le_add wa wb⟩
  | _, _, .letE x b, ε, hok, ρ, hρ => by
      obtain ⟨sx, wx⟩ := analyzeDynExpr_sound w opW x ε hok.1 ρ hρ
      obtain ⟨sb, wb⟩ := analyzeDynExpr_sound w opW b (.cons _ ε) hok.2 (.cons (x.eval ρ) ρ) ⟨sx, hρ⟩
      exact ⟨sb, Nat.add_le_add wx wb⟩
  | _, _, .ite c a b, ε, hok, ρ, hρ => by
      obtain ⟨sc, wc⟩ := analyzeDynExpr_sound w opW c ε hok.1 ρ hρ
      obtain ⟨sa, wa⟩ := analyzeDynExpr_sound w opW a ε hok.2.1 ρ hρ
      obtain ⟨sb, wb⟩ := analyzeDynExpr_sound w opW b ε hok.2.2 ρ hρ
      refine ⟨?_, Nat.add_le_add wc (max_le_max wa wb)⟩
      dsimp only [analyzeDynExpr]
      cases hc : (analyzeDynExpr (B := B) ε c).1 with
      | none => trivial
      | some bc =>
          rw [hc] at sc
          cases bc with
          | tt => have hct : c.eval ρ = true := sc; dsimp only [Expr.eval]; rw [hct]; simp only [↓reduceIte]; exact sa
          | ff => have hcf : c.eval ρ = false := sc; dsimp only [Expr.eval]; rw [hcf]; simp only [Bool.false_eq_true, ↓reduceIte]; exact sb
          | _ => trivial
  | _, _, .caseOpt e n s, ε, hok, ρ, hρ => by
      dsimp only [analyzeDynExpr] at hok ⊢
      generalize hre : analyzeDynExpr (B := B) ε e = re at hok ⊢
      have hse : re.2.2 → OptAbsVal.Sat B w _ re.1 (e.eval ρ) ∧ exprWork opW e ρ ≤ re.2.1 := fun hs => by
        rw [← hre]; exact analyzeDynExpr_sound w opW e ε (by rw [hre]; exact hs) ρ hρ
      rcases re with ⟨v?, we, seP⟩
      cases v? with
      | none =>
          obtain ⟨_, hwe⟩ := hse hok.1
          obtain ⟨_, hwn⟩ := analyzeDynExpr_sound w opW n ε hok.2.1 ρ hρ
          refine ⟨trivial, ?_⟩
          dsimp only [exprWork]
          cases hx : e.eval ρ with
          | none => exact Nat.add_le_add hwe (Nat.le_trans hwn (Nat.le_max_left _ _))
          | some x =>
              obtain ⟨_, hws⟩ := analyzeDynExpr_sound w opW s (.cons none ε) hok.2.2 (.cons x ρ) ⟨trivial, hρ⟩
              exact Nat.add_le_add hwe (Nat.le_trans hws (Nat.le_max_right _ _))
      | some av =>
          rcases av with ⟨tg, ae⟩
          cases tg with
          | bot =>
              obtain ⟨se, _⟩ := hse hok
              cases hx : e.eval ρ <;> rw [hx] at se <;> simp [OptAbsVal.Sat, AbsVal.Sat] at se
          | none =>
              obtain ⟨se, hwe⟩ := hse hok.1
              obtain ⟨sn, hwn⟩ := analyzeDynExpr_sound w opW n ε hok.2 ρ hρ
              cases hx : e.eval ρ with
              | some _ => rw [hx] at se; simp [OptAbsVal.Sat, AbsVal.Sat] at se
              | none =>
                  refine ⟨by dsimp only [Expr.eval]; rw [hx]; exact sn,
                    by dsimp only [exprWork]; rw [hx]; exact Nat.add_le_add hwe hwn⟩
          | some =>
              obtain ⟨se, hwe⟩ := hse hok.1
              cases hx : e.eval ρ with
              | none => rw [hx] at se; simp [OptAbsVal.Sat, AbsVal.Sat] at se
              | some x =>
                  rw [hx] at se
                  obtain ⟨ss, hws⟩ := analyzeDynExpr_sound w opW s (.cons (some ae) ε) hok.2 (.cons x ρ) ⟨se, hρ⟩
                  refine ⟨by dsimp only [Expr.eval]; rw [hx]; exact ss,
                    by dsimp only [exprWork]; rw [hx]; exact Nat.add_le_add hwe hws⟩
          | any =>
              obtain ⟨se, hwe⟩ := hse hok.1
              obtain ⟨_, hwn⟩ := analyzeDynExpr_sound w opW n ε hok.2.1 ρ hρ
              refine ⟨trivial, ?_⟩
              dsimp only [exprWork]
              cases hx : e.eval ρ with
              | none => exact Nat.add_le_add hwe (Nat.le_trans hwn (Nat.le_max_left _ _))
              | some x =>
                  rw [hx] at se
                  obtain ⟨_, hws⟩ := analyzeDynExpr_sound w opW s (.cons (some ae) ε) hok.2.2 (.cons x ρ) ⟨se, hρ⟩
                  exact Nat.add_le_add hwe (Nat.le_trans hws (Nat.le_max_right _ _))
  | _, _, .caseSum e l r, ε, hok, ρ, hρ => by
      dsimp only [analyzeDynExpr] at hok ⊢
      generalize hre : analyzeDynExpr (B := B) ε e = re at hok ⊢
      have hse : re.2.2 → OptAbsVal.Sat B w _ re.1 (e.eval ρ) ∧ exprWork opW e ρ ≤ re.2.1 := fun hs => by
        rw [← hre]; exact analyzeDynExpr_sound w opW e ε (by rw [hre]; exact hs) ρ hρ
      rcases re with ⟨v?, we, seP⟩
      cases v? with
      | none =>
          obtain ⟨_, hwe⟩ := hse hok.1
          refine ⟨trivial, ?_⟩
          dsimp only [exprWork]
          cases hx : e.eval ρ with
          | inl x =>
              obtain ⟨_, hwl⟩ := analyzeDynExpr_sound w opW l (.cons none ε) hok.2.1 (.cons x ρ) ⟨trivial, hρ⟩
              exact Nat.add_le_add hwe (Nat.le_trans hwl (Nat.le_max_left _ _))
          | inr y =>
              obtain ⟨_, hwr⟩ := analyzeDynExpr_sound w opW r (.cons none ε) hok.2.2 (.cons y ρ) ⟨trivial, hρ⟩
              exact Nat.add_le_add hwe (Nat.le_trans hwr (Nat.le_max_right _ _))
      | some av =>
          rcases av with ⟨tg, al, ar⟩
          cases tg with
          | bot =>
              obtain ⟨se, _⟩ := hse hok
              cases hx : e.eval ρ <;> rw [hx] at se <;> simp [OptAbsVal.Sat, AbsVal.Sat] at se
          | inl =>
              obtain ⟨se, hwe⟩ := hse hok.1
              cases hx : e.eval ρ with
              | inr _ => rw [hx] at se; simp [OptAbsVal.Sat, AbsVal.Sat] at se
              | inl x =>
                  rw [hx] at se
                  obtain ⟨sl, hwl⟩ := analyzeDynExpr_sound w opW l (.cons (some al) ε) hok.2 (.cons x ρ) ⟨se, hρ⟩
                  refine ⟨by dsimp only [Expr.eval]; rw [hx]; exact sl,
                    by dsimp only [exprWork]; rw [hx]; exact Nat.add_le_add hwe hwl⟩
          | inr =>
              obtain ⟨se, hwe⟩ := hse hok.1
              cases hx : e.eval ρ with
              | inl _ => rw [hx] at se; simp [OptAbsVal.Sat, AbsVal.Sat] at se
              | inr y =>
                  rw [hx] at se
                  obtain ⟨sr, hwr⟩ := analyzeDynExpr_sound w opW r (.cons (some ar) ε) hok.2 (.cons y ρ) ⟨se, hρ⟩
                  refine ⟨by dsimp only [Expr.eval]; rw [hx]; exact sr,
                    by dsimp only [exprWork]; rw [hx]; exact Nat.add_le_add hwe hwr⟩
          | any =>
              obtain ⟨se, hwe⟩ := hse hok.1
              refine ⟨trivial, ?_⟩
              dsimp only [exprWork]
              cases hx : e.eval ρ with
              | inl x =>
                  rw [hx] at se
                  obtain ⟨_, hwl⟩ := analyzeDynExpr_sound w opW l (.cons (some al) ε) hok.2.1 (.cons x ρ) ⟨se, hρ⟩
                  exact Nat.add_le_add hwe (Nat.le_trans hwl (Nat.le_max_left _ _))
              | inr y =>
                  rw [hx] at se
                  obtain ⟨_, hwr⟩ := analyzeDynExpr_sound w opW r (.cons (some ar) ε) hok.2.2 (.cons y ρ) ⟨se, hρ⟩
                  exact Nat.add_le_add hwe (Nat.le_trans hwr (Nat.le_max_right _ _))
  | _, _, .add _ _, _, hok, _, _ | _, _, .sub _ _, _, hok, _, _ | _, _, .mulK _ _, _, hok, _, _
  | _, _, .divK _ _, _, hok, _, _ | _, _, .modK _ _, _, hok, _, _ | _, _, .lt _ _, _, hok, _, _
  | _, _, .eqN _ _, _, hok, _, _ | _, _, .op _ _, _, hok, _, _ | _, _, .cons _ _, _, hok, _, _
  | _, _, .len _, _, hok, _, _ | _, _, .take _ _, _, hok, _, _ | _, _, .appendL _ _ _, _, hok, _, _
  | _, _, .findB _ _ _, _, hok, _, _ | _, _, .anyB _ _ _, _, hok, _, _
  | _, _, .mapB _ _ _, _, hok, _, _ | _, _, .foldrB _ _ _ _, _, hok, _, _
  | _, _, .tconst _, _, hok, _, _ | _, _, .tget _ _, _, hok, _, _ | _, _, .tset _ _ _, _, hok, _, _ =>
      False.elim hok

/-- **Width-free / state-unconstrained executable dynamic-work checker** with full tag-based
dead-branch pruning (`BoolAbs`, `OptTag`, `SumTag`). Proves `used + dynX A W c ρ ≤ cap` without
requiring `EnvFitsW` or reachability invariants on unused state variables. -/
@[expose] def checkDynRefined (G : IfAbsHooks I B) :
    {Γ : List (Ty S)} → {t : Ty S} → OptAbsEnv B Γ → Comp O I Γ t → Nat → Nat → Prop
  | _, _, ε, .ret e, used, cap =>
      let re := analyzeDynExpr (B := B) ε e
      re.2.2 ∧ used + re.2.1 ≤ cap
  | _, _, ε, .query g e, used, cap =>
      let re := analyzeDynExpr (B := B) ε e
      match re.1 with
      | some a => re.2.2 ∧ G.qDomCond g a ∧ used + (re.2.1 + G.qWork g a) ≤ cap
      | none => False
  | _, _, ε, .bind c k, used, cap =>
      match c with
      | .ret e =>
          let re := analyzeDynExpr (B := B) ε e
          re.2.2 ∧ checkDynRefined G (.cons re.1 ε) k (used + re.2.1) cap
      | .query g e =>
          let re := analyzeDynExpr (B := B) ε e
          match re.1 with
          | some a =>
              let used' := used + (re.2.1 + G.qWork g a)
              re.2.2 ∧ G.qDomCond g a ∧ used' ≤ cap ∧ checkDynRefined G (.cons none ε) k used' cap
          | none => False
      | _ => False
  | _, _, ε, .ite b c d, used, cap =>
      let rb := analyzeDynExpr (B := B) ε b
      match rb.1 with
      | some BoolAbs.bot => rb.2.2
      | some BoolAbs.tt => rb.2.2 ∧ checkDynRefined G ε c (used + rb.2.1) cap
      | some BoolAbs.ff => rb.2.2 ∧ checkDynRefined G ε d (used + rb.2.1) cap
      | _ =>
          rb.2.2 ∧
            checkDynRefined G ε c (used + rb.2.1) cap ∧
            checkDynRefined G ε d (used + rb.2.1) cap
  | _, _, ε, .caseOpt e n s, used, cap =>
      let re := analyzeDynExpr (B := B) ε e
      match re.1 with
      | some (.bot, _) => re.2.2
      | some (.none, _) => re.2.2 ∧ checkDynRefined G ε n (used + re.2.1) cap
      | some (.some, ae) => re.2.2 ∧ checkDynRefined G (.cons (some ae) ε) s (used + re.2.1) cap
      | some (.any, ae) =>
          re.2.2 ∧
            checkDynRefined G ε n (used + re.2.1) cap ∧
            checkDynRefined G (.cons (some ae) ε) s (used + re.2.1) cap
      | none =>
          re.2.2 ∧
            checkDynRefined G ε n (used + re.2.1) cap ∧
            checkDynRefined G (.cons none ε) s (used + re.2.1) cap
  | _, _, ε, .caseSum e l r, used, cap =>
      let re := analyzeDynExpr (B := B) ε e
      match re.1 with
      | some (.bot, _, _) => re.2.2
      | some (.inl, al, _) => re.2.2 ∧ checkDynRefined G (.cons (some al) ε) l (used + re.2.1) cap
      | some (.inr, _, ar) => re.2.2 ∧ checkDynRefined G (.cons (some ar) ε) r (used + re.2.1) cap
      | some (.any, al, ar) =>
          re.2.2 ∧
            checkDynRefined G (.cons (some al) ε) l (used + re.2.1) cap ∧
            checkDynRefined G (.cons (some ar) ε) r (used + re.2.1) cap
      | none =>
          re.2.2 ∧
            checkDynRefined G (.cons none ε) l (used + re.2.1) cap ∧
            checkDynRefined G (.cons none ε) r (used + re.2.1) cap
  | _, _, _, _, _, _ => False

/-- Soundness of `checkDynRefined`: requires ONLY query-work soundness on live queries (no `Fits`,
no `H.Sound`, no `AnsPred` soundness). -/
theorem checkDynRefined_sound (w : Nat) {G : IfAbsHooks I B}
    {A : AnsPred I} {W : SiteD O I}
    (hQ : ∀ g a x, AbsVal.Sat B w (I.dom g) a x → G.qDomCond g a → W.q g x ≤ G.qWork g a) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (ε : OptAbsEnv B Γ) (c : Comp O I Γ t)
      (used cap : Nat),
      checkDynRefined (B := B) G ε c used cap →
      ∀ ρ : Env Γ, OptAbsEnv.Sat B w ε ρ → used + dynX A W c ρ ≤ cap
  | _, _, ε, .ret e, used, cap, h, ρ, hρ => by
      obtain ⟨_, we⟩ := analyzeDynExpr_sound w W.f e ε h.1 ρ hρ
      exact Nat.le_trans (Nat.add_le_add_left we used) h.2
  | _, _, ε, .query g e, used, cap, h, ρ, hρ => by
      dsimp only [checkDynRefined] at h
      generalize hre : analyzeDynExpr (B := B) ε e = re at h
      have hse : re.2.2 → OptAbsVal.Sat B w _ re.1 (e.eval ρ) ∧ exprWork W.f e ρ ≤ re.2.1 := fun hs => by
        rw [← hre]; exact analyzeDynExpr_sound w W.f e ε (by rw [hre]; exact hs) ρ hρ
      rcases re with ⟨v?, we, seP⟩
      cases v? with
      | none => exact False.elim h
      | some a =>
          obtain ⟨sa, hwe⟩ := hse h.1
          have hwq := hQ g a (e.eval ρ) sa h.2.1
          exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add hwe hwq) used) h.2.2
  | _, _, ε, .bind c k, used, cap, h, ρ, hρ => by
      have ihk := fun ε' u' hk ρ' hρ' =>
        checkDynRefined_sound w (A := A) (W := W) hQ ε' k u' cap hk ρ' hρ'
      cases c with
      | ret e =>
          dsimp only [checkDynRefined] at h
          obtain ⟨se, hwe⟩ := analyzeDynExpr_sound w W.f e ε h.1 ρ hρ
          have hk := ihk _ _ h.2 (.cons (e.eval ρ) ρ) ⟨se, hρ⟩
          dsimp only [dynX]
          have hsup : sSup ((fun x => dynX A W k (.cons x ρ)) '' gsupp I A (pure (e.eval ρ))) ≤
              dynX A W k (.cons (e.eval ρ) ρ) :=
            csSup_le' (by rintro _ ⟨x, hx, rfl⟩; cases mem_gsupp_pure hx; exact Nat.le_refl _)
          exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add hwe hsup) used)
            (by rw [← Nat.add_assoc]; exact hk)
      | query g e =>
          dsimp only [checkDynRefined] at h
          generalize hre : analyzeDynExpr (B := B) ε e = re at h
          have hse : re.2.2 → OptAbsVal.Sat B w _ re.1 (e.eval ρ) ∧ exprWork W.f e ρ ≤ re.2.1 := fun hs => by
            rw [← hre]; exact analyzeDynExpr_sound w W.f e ε (by rw [hre]; exact hs) ρ hρ
          rcases re with ⟨v?, we, seP⟩
          cases v? with
          | none => exact False.elim h
          | some a =>
              obtain ⟨sa, hwe⟩ := hse h.1
              have hwq := hQ g a (e.eval ρ) sa h.2.1
              have hused' : used + (we + G.qWork g a) ≤ cap := h.2.2.1
              have hsup : sSup ((fun x => dynX A W k (.cons x ρ)) '' gsupp I A (wireEval (.query g e) ρ)) ≤
                  cap - (used + (we + G.qWork g a)) :=
                csSup_le' (by
                  rintro _ ⟨x, _, rfl⟩
                  have hk := ihk (.cons none ε) _ h.2.2.2 (.cons x ρ) ⟨trivial, hρ⟩
                  exact Nat.le_sub_of_add_le' hk)
              dsimp only [dynX]
              dsimp only at hwe
              have : used + (we + G.qWork g a) + (cap - (used + (we + G.qWork g a))) = cap :=
                Nat.add_sub_of_le hused'
              omega
      | _ => exact False.elim h
  | _, _, ε, .ite b c d, used, cap, h, ρ, hρ => by
      dsimp only [checkDynRefined] at h
      generalize hrb : analyzeDynExpr (B := B) ε b = rb at h
      have hsb : rb.2.2 → OptAbsVal.Sat B w _ rb.1 (b.eval ρ) ∧ exprWork W.f b ρ ≤ rb.2.1 := fun hs => by
        rw [← hrb]; exact analyzeDynExpr_sound w W.f b ε (by rw [hrb]; exact hs) ρ hρ
      rcases rb with ⟨v?, wb, sbP⟩
      cases v? with
      | none =>
          obtain ⟨_, hwb⟩ := hsb h.1
          dsimp only [dynX]
          cases hbv : b.eval ρ with
          | true =>
              simp only [↓reduceIte]
              have hc := checkDynRefined_sound w (A := A) (W := W) hQ ε c _ cap h.2.1 ρ hρ
              exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hwb _) used) (by rw [← Nat.add_assoc]; exact hc)
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hd := checkDynRefined_sound w (A := A) (W := W) hQ ε d _ cap h.2.2 ρ hρ
              exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hwb _) used) (by rw [← Nat.add_assoc]; exact hd)
      | some bt =>
          cases bt with
          | bot => exact False.elim (hsb h).1
          | tt =>
              obtain ⟨sb, hwb⟩ := hsb h.1
              have hbt : b.eval ρ = true := sb
              have hc := checkDynRefined_sound w (A := A) (W := W) hQ ε c _ cap h.2 ρ hρ
              dsimp only [dynX]; rw [hbt]; simp only [↓reduceIte]
              exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hwb _) used) (by rw [← Nat.add_assoc]; exact hc)
          | ff =>
              obtain ⟨sb, hwb⟩ := hsb h.1
              have hbf : b.eval ρ = false := sb
              have hd := checkDynRefined_sound w (A := A) (W := W) hQ ε d _ cap h.2 ρ hρ
              dsimp only [dynX]; rw [hbf]; simp only [Bool.false_eq_true, ↓reduceIte]
              exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hwb _) used) (by rw [← Nat.add_assoc]; exact hd)
          | top =>
              obtain ⟨_, hwb⟩ := hsb h.1
              dsimp only [dynX]
              cases hbv : b.eval ρ with
              | true =>
                  simp only [↓reduceIte]
                  have hc := checkDynRefined_sound w (A := A) (W := W) hQ ε c _ cap h.2.1 ρ hρ
                  exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hwb _) used) (by rw [← Nat.add_assoc]; exact hc)
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  have hd := checkDynRefined_sound w (A := A) (W := W) hQ ε d _ cap h.2.2 ρ hρ
                  exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hwb _) used) (by rw [← Nat.add_assoc]; exact hd)
  | _, _, ε, .caseOpt e n s, used, cap, h, ρ, hρ => by
      dsimp only [checkDynRefined] at h
      generalize hre : analyzeDynExpr (B := B) ε e = re at h
      have hse : re.2.2 → OptAbsVal.Sat B w _ re.1 (e.eval ρ) ∧ exprWork W.f e ρ ≤ re.2.1 := fun hs => by
        rw [← hre]; exact analyzeDynExpr_sound w W.f e ε (by rw [hre]; exact hs) ρ hρ
      rcases re with ⟨v?, we, seP⟩
      cases v? with
      | none =>
          obtain ⟨_, hwe⟩ := hse h.1
          dsimp only [dynX]
          cases hx : e.eval ρ with
          | none =>
              have hn := checkDynRefined_sound w (A := A) (W := W) hQ ε n _ cap h.2.1 ρ hρ
              exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hwe _) used) (by rw [← Nat.add_assoc]; exact hn)
          | some x =>
              have hs := checkDynRefined_sound w (A := A) (W := W) hQ (.cons none ε) s _ cap h.2.2 (.cons x ρ) ⟨trivial, hρ⟩
              exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hwe _) used) (by rw [← Nat.add_assoc]; exact hs)
      | some av =>
          rcases av with ⟨tg, ae⟩
          cases tg with
          | bot =>
              obtain ⟨se, _⟩ := hse h
              cases hx : e.eval ρ <;> rw [hx] at se <;> simp [OptAbsVal.Sat, AbsVal.Sat] at se
          | none =>
              obtain ⟨se, hwe⟩ := hse h.1
              cases hx : e.eval ρ with
              | some _ => rw [hx] at se; simp [OptAbsVal.Sat, AbsVal.Sat] at se
              | none =>
                  have hn := checkDynRefined_sound w (A := A) (W := W) hQ ε n _ cap h.2 ρ hρ
                  dsimp only [dynX]; rw [hx]; dsimp only [Option.elim]
                  exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hwe _) used) (by rw [← Nat.add_assoc]; exact hn)
          | some =>
              obtain ⟨se, hwe⟩ := hse h.1
              cases hx : e.eval ρ with
              | none => rw [hx] at se; simp [OptAbsVal.Sat, AbsVal.Sat] at se
              | some x =>
                  rw [hx] at se
                  have hs := checkDynRefined_sound w (A := A) (W := W) hQ (.cons (some ae) ε) s _ cap h.2 (.cons x ρ) ⟨se, hρ⟩
                  dsimp only [dynX]; rw [hx]; dsimp only [Option.elim]
                  exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hwe _) used) (by rw [← Nat.add_assoc]; exact hs)
          | any =>
              obtain ⟨se, hwe⟩ := hse h.1
              dsimp only [dynX]
              cases hx : e.eval ρ with
              | none =>
                  have hn := checkDynRefined_sound w (A := A) (W := W) hQ ε n _ cap h.2.1 ρ hρ
                  exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hwe _) used) (by rw [← Nat.add_assoc]; exact hn)
              | some x =>
                  rw [hx] at se
                  have hs := checkDynRefined_sound w (A := A) (W := W) hQ (.cons (some ae) ε) s _ cap h.2.2 (.cons x ρ) ⟨se, hρ⟩
                  exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hwe _) used) (by rw [← Nat.add_assoc]; exact hs)
  | _, _, ε, .caseSum e l r, used, cap, h, ρ, hρ => by
      dsimp only [checkDynRefined] at h
      generalize hre : analyzeDynExpr (B := B) ε e = re at h
      have hse : re.2.2 → OptAbsVal.Sat B w _ re.1 (e.eval ρ) ∧ exprWork W.f e ρ ≤ re.2.1 := fun hs => by
        rw [← hre]; exact analyzeDynExpr_sound w W.f e ε (by rw [hre]; exact hs) ρ hρ
      rcases re with ⟨v?, we, seP⟩
      cases v? with
      | none =>
          obtain ⟨_, hwe⟩ := hse h.1
          dsimp only [dynX]
          cases hx : e.eval ρ with
          | inl x =>
              have hl := checkDynRefined_sound w (A := A) (W := W) hQ (.cons none ε) l _ cap h.2.1 (.cons x ρ) ⟨trivial, hρ⟩
              exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hwe _) used) (by rw [← Nat.add_assoc]; exact hl)
          | inr y =>
              have hr := checkDynRefined_sound w (A := A) (W := W) hQ (.cons none ε) r _ cap h.2.2 (.cons y ρ) ⟨trivial, hρ⟩
              exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hwe _) used) (by rw [← Nat.add_assoc]; exact hr)
      | some av =>
          rcases av with ⟨tg, al, ar⟩
          cases tg with
          | bot =>
              obtain ⟨se, _⟩ := hse h
              cases hx : e.eval ρ <;> rw [hx] at se <;> simp [OptAbsVal.Sat, AbsVal.Sat] at se
          | inl =>
              obtain ⟨se, hwe⟩ := hse h.1
              cases hx : e.eval ρ with
              | inr _ => rw [hx] at se; simp [OptAbsVal.Sat, AbsVal.Sat] at se
              | inl x =>
                  rw [hx] at se
                  have hl := checkDynRefined_sound w (A := A) (W := W) hQ (.cons (some al) ε) l _ cap h.2 (.cons x ρ) ⟨se, hρ⟩
                  dsimp only [dynX]; rw [hx]; dsimp only [Sum.elim]
                  exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hwe _) used) (by rw [← Nat.add_assoc]; exact hl)
          | inr =>
              obtain ⟨se, hwe⟩ := hse h.1
              cases hx : e.eval ρ with
              | inl _ => rw [hx] at se; simp [OptAbsVal.Sat, AbsVal.Sat] at se
              | inr y =>
                  rw [hx] at se
                  have hr := checkDynRefined_sound w (A := A) (W := W) hQ (.cons (some ar) ε) r _ cap h.2 (.cons y ρ) ⟨se, hρ⟩
                  dsimp only [dynX]; rw [hx]; dsimp only [Sum.elim]
                  exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hwe _) used) (by rw [← Nat.add_assoc]; exact hr)
          | any =>
              obtain ⟨se, hwe⟩ := hse h.1
              dsimp only [dynX]
              cases hx : e.eval ρ with
              | inl x =>
                  rw [hx] at se
                  have hl := checkDynRefined_sound w (A := A) (W := W) hQ (.cons (some al) ε) l _ cap h.2.1 (.cons x ρ) ⟨se, hρ⟩
                  exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hwe _) used) (by rw [← Nat.add_assoc]; exact hl)
              | inr y =>
                  rw [hx] at se
                  have hr := checkDynRefined_sound w (A := A) (W := W) hQ (.cons (some ar) ε) r _ cap h.2.2 (.cons y ρ) ⟨se, hρ⟩
                  exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hwe _) used) (by rw [← Nat.add_assoc]; exact hr)
  | _, _, _, .sample _ _, _, _, h, _, _ | _, _, _, .iter _ _ _, _, _, h, _, _
  | _, _, _, .findM _ _ _, _, _, h, _, _ | _, _, _, .anyM _ _ _, _, _, h, _, _
  | _, _, _, .mapM _ _ _, _, _, h, _, _ | _, _, _, .consumeFirstM _ _ _ _, _, _, h, _, _
  | _, _, _, .foldM _ _ _ _, _, _, h, _, _ => False.elim h

/-- Top-level `dynX ≤ cap` corollary of `checkDynRefined`. -/
theorem autoDyn_of_checkDynRefined (w : Nat) {G : IfAbsHooks I B}
    {A : AnsPred I} {W : SiteD O I}
    (hQ : ∀ g a x, AbsVal.Sat B w (I.dom g) a x → G.qDomCond g a → W.q g x ≤ G.qWork g a)
    {Γ : List (Ty S)} {t : Ty S} (ε : OptAbsEnv B Γ) (c : Comp O I Γ t) (cap : Nat)
    (h : checkDynRefined (B := B) G ε c 0 cap)
    (ρ : Env Γ) (hρ : OptAbsEnv.Sat B w ε ρ) :
    dynX A W c ρ ≤ cap := by
  have := checkDynRefined_sound w (A := A) (W := W) hQ ε c 0 cap h ρ hρ
  rwa [Nat.zero_add] at this

end DynWorkAnalyzer

end Computational.Proofs.WordRAM.Compile.AutoAbsInt.RefinedAnalyzer
