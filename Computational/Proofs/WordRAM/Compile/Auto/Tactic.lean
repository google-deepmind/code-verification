/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
-- proof-setup: allow-public-import (tactics emit `AutoOK`/`autoOK_*`/`analyzeComp` at use sites)
public import Computational.Proofs.WordRAM.Compile.Auto.Analyzer
-- proof-setup: allow-public-import (tactics emit `ShapeOK`/`shapeOKAcc_*` at use sites)
public import Computational.Proofs.WordRAM.Compile.Auto.AbsShape
-- proof-setup: allow-public-import (tactics emit `astExprM`/`astCompM`/`compOps_renameM` at use sites)
public import Computational.Proofs.WordRAM.Compile.Auto.AstMetric
-- proof-setup: allow-public-import (tactics emit `SimpleComp`/`NoSamples` at use sites)
public import Computational.Proofs.WordRAM.Compile.Auto.StaticCaps

/-!
# Head-Dispatched Proof-Producing Tactics for `Compile/Auto` (`Compile/Auto/Tactic`)

Untrusted proof automation (`std3` axioms only — zero `native_decide`, zero `bv_decide`, zero
`unsafe`, zero trial-and-error backtracking).

Provides:
* `auto_expr H hH using leaf`: discharges an `AutoExprOK` goal via `autoExpr_of_analyze H hH`,
  reduces `analyzeExpr` with a targeted allowlist, and runs `leaf` on the resulting side conditions.
* `auto_comp H G hH hS hQ using leaf`: head-dispatches on the `Comp` constructor of an `AutoOK`
  goal (splitting `.bind`, `.ite`, `.caseOpt`, `.caseSum` with `analyzeExpr`/`autoOK_*` cuts so
  large ASTs never blow up kernel reduction, and discharging `.ret`, `.sample`, `.query`, `.iter`,
  `.findM`, `.anyM`, `.mapM`, `.consumeFirstM`, `.foldM` via `autoOK_of_analyze` + `leaf`).
* `auto_simple_comp` / `auto_no_samples`: head-dispatched structural solvers for `SimpleComp` and
  `NoSamples` goals.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Auto.Tactic

open Lean Meta Elab Tactic

/-! ## §1. Helper Cut Lemmas for Tactic Emission -/

section Helpers

open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (AbsEnv AbsVal BaseAbs BoolAbs OptTag
  SumTag)
open Computational.Proofs.WordRAM.Compile.Auto.Analyzer (AutoExprOK AutoOK IfAbsHooks OpAbsHooks
  analyzeComp analyzeExpr analyzeExpr_sound autoOK_bind autoOK_caseOpt autoOK_caseSum autoOK_ite
  autoOK_of_analyze)

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {B : BaseAbs S enc}
  {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {W : SiteD O I}

theorem autoOK_ite_expr (H : OpAbsHooks O B) (hH : H.Sound w W.f)
    {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ}
    {b : Expr O Γ .bool} {c d : Comp O I Γ t} {U : AbsVal B t} {workCap wc wd : Nat}
    (hb : (analyzeExpr w H ε b).2.2)
    (hc : AutoOK w enc B A Q W ε c U wc)
    (hd : AutoOK w enc B A Q W ε d U wd)
    (hw : (analyzeExpr w H ε b).2.1 + max wc wd ≤ workCap) :
    AutoOK w enc B A Q W ε (.ite b c d) U workCap :=
  autoOK_ite (analyzeExpr w H ε b).2.1 wc wd
    ((analyzeExpr_sound w W.f H hH b ε hb).weaken (AbsEnv.le_refl B ε)
      (by cases (analyzeExpr w H ε b).1 <;> trivial) (Nat.le_refl _))
    hc hd hw

theorem autoOK_caseOpt_expr (H : OpAbsHooks O B) (hH : H.Sound w W.f)
    {Γ : List (Ty S)} {a t : Ty S} {ε : AbsEnv B Γ}
    {e : Expr O Γ (.opt a)} {n : Comp O I Γ t} {s : Comp O I (a :: Γ) t}
    {U : AbsVal B t} {workCap wn ws : Nat}
    (he : (analyzeExpr w H ε e).2.2)
    (hn : AutoOK w enc B A Q W ε n U wn)
    (hs : AutoOK w enc B A Q W (.cons (show AbsVal B a from (analyzeExpr w H ε e).1.2) ε) s U ws)
    (hw : (analyzeExpr w H ε e).2.1 + max wn ws ≤ workCap) :
    AutoOK w enc B A Q W ε (.caseOpt e n s) U workCap :=
  autoOK_caseOpt (analyzeExpr w H ε e).1.2 (analyzeExpr w H ε e).2.1 wn ws
    ((analyzeExpr_sound w W.f H hH e ε he).weaken (AbsEnv.le_refl B ε)
      ⟨by cases (analyzeExpr w H ε e).1.1 <;> trivial, AbsVal.le_refl B a _⟩ (Nat.le_refl _))
    hn hs hw

theorem autoOK_caseSum_expr (H : OpAbsHooks O B) (hH : H.Sound w W.f)
    {Γ : List (Ty S)} {a b t : Ty S} {ε : AbsEnv B Γ}
    {e : Expr O Γ (.sum a b)} {l : Comp O I (a :: Γ) t} {r : Comp O I (b :: Γ) t}
    {U : AbsVal B t} {workCap wl wr : Nat}
    (he : (analyzeExpr w H ε e).2.2)
    (hl : AutoOK w enc B A Q W (.cons (analyzeExpr w H ε e).1.2.1 ε) l U wl)
    (hr : AutoOK w enc B A Q W (.cons (analyzeExpr w H ε e).1.2.2 ε) r U wr)
    (hw : (analyzeExpr w H ε e).2.1 + max wl wr ≤ workCap) :
    AutoOK w enc B A Q W ε (.caseSum e l r) U workCap :=
  autoOK_caseSum (analyzeExpr w H ε e).1.2.1 (analyzeExpr w H ε e).1.2.2
    (analyzeExpr w H ε e).2.1 wl wr
    ((analyzeExpr_sound w W.f H hH e ε he).weaken (AbsEnv.le_refl B ε)
      ⟨by cases (analyzeExpr w H ε e).1.1 <;> trivial,
       AbsVal.le_refl B a _, AbsVal.le_refl B b _⟩ (Nat.le_refl _))
    hl hr hw

theorem autoOK_bind_analyze (H : OpAbsHooks O B) (G : IfAbsHooks I B)
    (hH : H.Sound w W.f) (hS : G.SmpSound w W.s) (hQ : G.QuerySound w A Q W.q)
    {Γ : List (Ty S)} {a t : Ty S} {ε : AbsEnv B Γ}
    {c : Comp O I Γ a} {k : Comp O I (a :: Γ) t} {U : AbsVal B t} {workCap w₂ : Nat}
    (hc : (analyzeComp w H G ε c).2.2)
    (hcap : AbsVal.Caps B w a (analyzeComp w H G ε c).1)
    (hk : AutoOK w enc B A Q W (.cons (analyzeComp w H G ε c).1 ε) k U w₂)
    (hw : (analyzeComp w H G ε c).2.1 + w₂ ≤ workCap) :
    AutoOK w enc B A Q W ε (.bind c k) U workCap :=
  autoOK_bind (analyzeComp w H G ε c).1 (analyzeComp w H G ε c).2.1 w₂
    (autoOK_of_analyze H G hH hS hQ hc (AbsVal.le_refl B a _) (Nat.le_refl _))
    hcap hk hw

theorem autoExpr_ite_join {opW : (o : O.Op) → (O.dom o).denote → Nat}
    {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ}
    {b : Expr O Γ .bool} {e₁ e₂ : Expr O Γ t}
    {bt : BoolAbs} {a₁ a₂ : AbsVal B t} {wb w₁ w₂ : Nat}
    (hb : AutoExprOK w enc B opW ε b bt wb)
    (h₁ : AutoExprOK w enc B opW ε e₁ a₁ w₁)
    (h₂ : AutoExprOK w enc B opW ε e₂ a₂ w₂)
    (out : AbsVal B t) (hout : AbsVal.join B t a₁ a₂ = out) :
    AutoExprOK w enc B opW ε (.ite b e₁ e₂) out (wb + max w₁ w₂) := by
  subst hout
  exact Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoExpr_ite_synth hb h₁ h₂

theorem autoExpr_caseOpt_join {opW : (o : O.Op) → (O.dom o).denote → Nat}
    {Γ : List (Ty S)} {t u : Ty S} {ε : AbsEnv B Γ}
    {e : Expr O Γ (.opt t)} {n : Expr O Γ u} {s : Expr O (t :: Γ) u}
    {tg : OptTag} {ae : AbsVal B t} {an as_ : AbsVal B u} {we wn ws : Nat}
    (he : AutoExprOK w enc B opW ε e (tg, ae) we)
    (hn : AutoExprOK w enc B opW ε n an wn)
    (hs : AutoExprOK w enc B opW (.cons ae ε) s as_ ws)
    (out : AbsVal B u) (hout : AbsVal.join B u an as_ = out) :
    AutoExprOK w enc B opW ε (.caseOpt e n s) out (we + max wn ws) := by
  subst hout
  exact Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoExpr_caseOpt_synth he hn hs

theorem autoExpr_caseSum_join {opW : (o : O.Op) → (O.dom o).denote → Nat}
    {Γ : List (Ty S)} {t u v : Ty S} {ε : AbsEnv B Γ}
    {e : Expr O Γ (.sum t u)} {l : Expr O (t :: Γ) v} {r : Expr O (u :: Γ) v}
    {tg : SumTag} {al : AbsVal B t} {ar : AbsVal B u} {av₁ av₂ : AbsVal B v} {we wl wr : Nat}
    (he : AutoExprOK w enc B opW ε e (tg, al, ar) we)
    (hl : AutoExprOK w enc B opW (.cons al ε) l av₁ wl)
    (hr : AutoExprOK w enc B opW (.cons ar ε) r av₂ wr)
    (out : AbsVal B v) (hout : AbsVal.join B v av₁ av₂ = out) :
    AutoExprOK w enc B opW ε (.caseSum e l r) out (we + max wl wr) := by
  subst hout
  exact Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoExpr_caseSum_synth he hl hr

theorem autoExpr_tset_join {opW : (o : O.Op) → (O.dom o).denote → Nat}
    {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ}
    {m : Expr O Γ (.tbl t)} {i : Expr O Γ .nat} {v : Expr O Γ t}
    {am av : AbsVal B t} {ai : Computational.Proofs.WordRAM.Compile.Auto.AbsDomain.NatAbs}
    {wm wi wv : Nat}
    (hm : AutoExprOK w enc B opW ε m am wm)
    (hi : AutoExprOK w enc B opW ε i ai wi)
    (hv : AutoExprOK w enc B opW ε v av wv)
    (out : AbsVal B t) (hout : AbsVal.join B t am av = out) :
    AutoExprOK w enc B opW ε (.tset m i v) out (wm + wi + wv) := by
  subst hout
  exact Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoExpr_tset hm hi hv

theorem autoExpr_cons_join {opW : (o : O.Op) → (O.dom o).denote → Nat}
    {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ}
    {x : Expr O Γ t} {xs : Expr O Γ (.list t)}
    {ax ae : AbsVal B t} {L wx wxs : Nat}
    (hx : AutoExprOK w enc B opW ε x ax wx)
    (hxs : AutoExprOK w enc B opW ε xs (L, ae) wxs)
    (hL : MainSecurity.Fits w (L + 1))
    (out : AbsVal B t) (hout : AbsVal.join B t ax ae = out) :
    AutoExprOK w enc B opW ε (.cons x xs) (L + 1, out) (wx + wxs) := by
  subst hout
  exact Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoExpr_cons hx hxs hL

theorem autoExpr_appendL_join {opW : (o : O.Op) → (O.dom o).denote → Nat}
    {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ}
    {K : Nat} {a b : Expr O Γ (.list t)} {La Lb wa wb : Nat} {aa ab : AbsVal B t}
    (hK : MainSecurity.Fits w K)
    (ha : AutoExprOK w enc B opW ε a (La, aa) wa)
    (hb : AutoExprOK w enc B opW ε b (Lb, ab) wb)
    (out : AbsVal B t) (hout : AbsVal.join B t aa ab = out) :
    AutoExprOK w enc B opW ε (.appendL K a b) (min K (La + Lb), out) (wa + wb) := by
  subst hout
  exact Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoExpr_appendL hK ha hb

theorem autoOK_ite_join {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ}
    {b : Expr O Γ .bool} {c d : Comp O I Γ t}
    {bt : BoolAbs} {Uc Ud : AbsVal B t} {wb wc wd : Nat}
    (hb : AutoExprOK w enc B W.f ε b bt wb)
    (hc : AutoOK w enc B A Q W ε c Uc wc)
    (hd : AutoOK w enc B A Q W ε d Ud wd)
    (out : AbsVal B t) (hout : AbsVal.join B t Uc Ud = out) :
    AutoOK w enc B A Q W ε (.ite b c d) out (wb + max wc wd) := by
  subst hout
  exact Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoOK_ite_synth hb hc hd

theorem autoOK_caseOpt_join {Γ : List (Ty S)} {a t : Ty S} {ε : AbsEnv B Γ}
    {e : Expr O Γ (.opt a)} {n : Comp O I Γ t} {s : Comp O I (a :: Γ) t}
    {tg : OptTag} {ae : AbsVal B a} {Un Us : AbsVal B t} {we wn ws : Nat}
    (he : AutoExprOK w enc B W.f ε e (tg, ae) we)
    (hn : AutoOK w enc B A Q W ε n Un wn)
    (hs : AutoOK w enc B A Q W (.cons ae ε) s Us ws)
    (out : AbsVal B t) (hout : AbsVal.join B t Un Us = out) :
    AutoOK w enc B A Q W ε (.caseOpt e n s) out (we + max wn ws) := by
  subst hout
  exact Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoOK_caseOpt_synth he hn hs

theorem autoOK_caseSum_join {Γ : List (Ty S)} {a b t : Ty S} {ε : AbsEnv B Γ}
    {e : Expr O Γ (.sum a b)} {l : Comp O I (a :: Γ) t} {r : Comp O I (b :: Γ) t}
    {tg : SumTag} {al : AbsVal B a} {ar : AbsVal B b} {Ul Ur : AbsVal B t} {we wl wr : Nat}
    (he : AutoExprOK w enc B W.f ε e (tg, al, ar) we)
    (hl : AutoOK w enc B A Q W (.cons al ε) l Ul wl)
    (hr : AutoOK w enc B A Q W (.cons ar ε) r Ur wr)
    (out : AbsVal B t) (hout : AbsVal.join B t Ul Ur = out) :
    AutoOK w enc B A Q W ε (.caseSum e l r) out (we + max wl wr) := by
  subst hout
  exact Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoOK_caseSum_synth he hl hr

theorem autoOK_consumeFirstM_join {Γ : List (Ty S)} {a : Ty S} {ε : AbsEnv B Γ}
    {K : Nat} {l : Expr O Γ (.list a)} {p : Comp O I (a :: Γ) .bool} {mk : Expr O (a :: Γ) a}
    {L wl wp wmk : Nat} {ae amk : AbsVal B a} {bp : BoolAbs}
    (hK : MainSecurity.Fits w K)
    (hl : AutoExprOK w enc B W.f ε l (L, ae) wl)
    (hp : AutoOK w enc B A Q W (.cons ae ε) p bp wp)
    (hmk : AutoExprOK w enc B W.f (.cons ae ε) mk amk wmk)
    (out : AbsVal B a) (hout : AbsVal.join B a ae amk = out) :
    AutoOK w enc B A Q W ε (.consumeFirstM K l p mk) (.top, (min K L, out))
      (wl + min K L * (wp + wmk)) := by
  subst hout
  exact Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoOK_consumeFirstM_synth hK hl hp hmk

theorem autoExpr_weaken_le {opW : (o : O.Op) → (O.dom o).denote → Nat}
    {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {e : Expr O Γ t}
    {Ue U : AbsVal B t} {we cap : Nat}
    (he : AutoExprOK w enc B opW ε e Ue we)
    (hle : AbsVal.Le B t Ue U) (hw : we ≤ cap) :
    AutoExprOK w enc B opW ε e U cap :=
  he.weaken (AbsEnv.le_refl B ε) hle hw

end Helpers

/-! ## §2. `MetaM` Head-Dispatched Tactics (`auto_expr`, `auto_comp`, `auto_simple_comp`) -/

/-- Extract the `Comp` argument of an `AutoOK ... ε c U workCap` goal. -/
meta def autoOKComp? (ty : Expr) : Option Expr :=
  let ty := ty.cleanupAnnotations
  if ty.isAppOf ``Computational.Proofs.WordRAM.Compile.Auto.Analyzer.AutoOK then
    let args := ty.getAppArgs
    if args.size ≥ 3 then some args[args.size - 3]! else none
  else none

/-- Run a tactic on a single goal and verify it closes the goal completely. -/
meta def runLeafOn (g : MVarId) (tac : Syntax) : TacticM Unit := do
  if ← g.isAssigned then return
  setGoals [g]
  tryCatchRuntimeEx (Term.withoutErrToSorry (withoutRecover (evalTactic tac))) fun ex => do
    throwError "auto_comp: leaf tactic `{tac}` failed on goal:{indentD (MessageData.ofGoal g)}\n{ex.toMessageData}"
  let gs ← getUnsolvedGoals
  unless gs.isEmpty do
    throwError "auto_comp: leaf tactic left {gs.length} unsolved goal(s):{indentD (MessageData.ofGoal gs.head!)}"

/-- Head-dispatched recursive walk for `AutoOK` goals. Splits `.bind`, `.ite`, `.caseOpt`,
`.caseSum` structurally and discharges leaf goals via `autoOK_of_analyze` + `leaf`. -/
meta partial def walkAutoOK (H G hH hS hQ : Term) (leaf : Syntax)
    (fuel : Nat) (g : MVarId) : TacticM Unit := do
  if ← g.isAssigned then return
  let ty ← g.withContext do instantiateMVars (← g.getType)
  let some cRaw := autoOKComp? ty |
    throwError "auto_comp: expected an `AutoOK` goal, got{indentD (MessageData.ofGoal g)}"
  let c ← g.withContext do whnfR cRaw
  let refineOn (stx : Term) : TacticM (List MVarId) := do
    setGoals [g]
    evalTactic (← `(tactic| refine $stx))
    getGoals
  let closeLeaf : TacticM Unit := do
    let gs ← refineOn (← `(Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoOK_of_analyze
      $H $G $hH $hS $hQ ?_ ?_ ?_))
    for g' in gs do
      runLeafOn g' leaf
  if fuel == 0 then
    closeLeaf
    return
  match c.getAppFn.constName? with
  | some ``ReductionDsl.Comp.ite =>
      let gs ← refineOn (← `(Computational.Proofs.WordRAM.Compile.Auto.Tactic.autoOK_ite_expr
        $H $hH ?_ ?_ ?_ ?_))
      match gs with
      | [gb, gc, gd, gw] =>
          runLeafOn gb leaf
          walkAutoOK H G hH hS hQ leaf (fuel - 1) gc
          walkAutoOK H G hH hS hQ leaf (fuel - 1) gd
          runLeafOn gw leaf
      | _ => closeLeaf
  | some ``ReductionDsl.Comp.caseOpt =>
      let gs ← refineOn (← `(Computational.Proofs.WordRAM.Compile.Auto.Tactic.autoOK_caseOpt_expr
        $H $hH ?_ ?_ ?_ ?_))
      match gs with
      | [ge, gn, gs', gw] =>
          runLeafOn ge leaf
          walkAutoOK H G hH hS hQ leaf (fuel - 1) gn
          walkAutoOK H G hH hS hQ leaf (fuel - 1) gs'
          runLeafOn gw leaf
      | _ => closeLeaf
  | some ``ReductionDsl.Comp.caseSum =>
      let gs ← refineOn (← `(Computational.Proofs.WordRAM.Compile.Auto.Tactic.autoOK_caseSum_expr
        $H $hH ?_ ?_ ?_ ?_))
      match gs with
      | [ge, gl, gr, gw] =>
          runLeafOn ge leaf
          walkAutoOK H G hH hS hQ leaf (fuel - 1) gl
          walkAutoOK H G hH hS hQ leaf (fuel - 1) gr
          runLeafOn gw leaf
      | _ => closeLeaf
  | some ``ReductionDsl.Comp.bind =>
      let gs ← refineOn (← `(Computational.Proofs.WordRAM.Compile.Auto.Tactic.autoOK_bind_analyze
        $H $G $hH $hS $hQ ?_ ?_ ?_ ?_))
      match gs with
      | [gc, gcap, gk, gw] =>
          runLeafOn gc leaf
          runLeafOn gcap leaf
          walkAutoOK H G hH hS hQ leaf (fuel - 1) gk
          runLeafOn gw leaf
      | _ => closeLeaf
  | _ => closeLeaf

/-- Discharges an `AutoExprOK` goal via `autoExpr_of_analyze` and `leaf`. -/
syntax (name := autoExprTac) "auto_expr " term:max term:max " using " tacticSeq : tactic

elab_rules : tactic
  | `(tactic| auto_expr $H $hH using $leaf) => do
      let g ← getMainGoal
      setGoals [g]
      evalTactic (← `(tactic|
        refine Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoExpr_of_analyze $H $hH ?_ ?_ ?_))
      let gs ← getGoals
      for g' in gs do
        runLeafOn g' leaf.raw
      setGoals []

/-- Discharges an `AutoOK` goal via head-dispatched structural walking (`ite`/`caseOpt`/`caseSum`/
`bind` cuts) + `autoOK_of_analyze` on leaf computations. -/
syntax (name := autoCompTac)
  "auto_comp " term:max term:max term:max term:max term:max " using " tacticSeq : tactic

elab_rules : tactic
  | `(tactic| auto_comp $H $G $hH $hS $hQ using $leaf) => do
      let g ← getMainGoal
      walkAutoOK H G hH hS hQ leaf.raw 256 g
      setGoals []

/-- Head-dispatched solver for `SimpleComp` goals. -/
meta partial def solveSimpleComp (g : MVarId) : TacticM Unit := do
  if ← g.isAssigned then return
  let ty ← g.withContext do instantiateMVars (← g.getType)
  let ty := ty.cleanupAnnotations
  unless ty.isAppOf ``Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.SimpleComp do
    throwError "auto_simple_comp: expected `SimpleComp` goal"
  let c ← g.withContext do whnfR ty.getAppArgs.back!
  setGoals [g]
  match c.getAppFn.constName? with
  | some ``ReductionDsl.Comp.ret | some ``ReductionDsl.Comp.query =>
      evalTactic (← `(tactic| exact trivial))
  | some ``ReductionDsl.Comp.bind | some ``ReductionDsl.Comp.ite
  | some ``ReductionDsl.Comp.caseOpt | some ``ReductionDsl.Comp.caseSum =>
      evalTactic (← `(tactic| constructor))
      let gs ← getGoals
      for g' in gs do solveSimpleComp g'
  | _ => throwError "auto_simple_comp: unsupported head `{c.getAppFn}`"

syntax (name := autoSimpleCompTac) "auto_simple_comp" : tactic

elab_rules : tactic
  | `(tactic| auto_simple_comp) => do
      solveSimpleComp (← getMainGoal)
      setGoals []

/-- Head-dispatched solver for `NoSamples` goals. -/
meta partial def solveNoSamples (g : MVarId) : TacticM Unit := do
  if ← g.isAssigned then return
  let ty ← g.withContext do instantiateMVars (← g.getType)
  let ty := ty.cleanupAnnotations
  unless ty.isAppOf ``Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.NoSamples do
    throwError "auto_no_samples: expected `NoSamples` goal"
  let c ← g.withContext do whnfR ty.getAppArgs.back!
  setGoals [g]
  match c.getAppFn.constName? with
  | some ``ReductionDsl.Comp.ret | some ``ReductionDsl.Comp.query =>
      evalTactic (← `(tactic| exact trivial))
  | some ``ReductionDsl.Comp.bind | some ``ReductionDsl.Comp.ite
  | some ``ReductionDsl.Comp.caseOpt | some ``ReductionDsl.Comp.caseSum =>
      evalTactic (← `(tactic| constructor))
      let gs ← getGoals
      for g' in gs do solveNoSamples g'
  | some ``ReductionDsl.Comp.iter | some ``ReductionDsl.Comp.findM
  | some ``ReductionDsl.Comp.anyM | some ``ReductionDsl.Comp.mapM
  | some ``ReductionDsl.Comp.consumeFirstM | some ``ReductionDsl.Comp.foldM =>
      evalTactic (← `(tactic| dsimp only [Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.NoSamples]))
      for g' in (← getGoals) do solveNoSamples g'
  | _ => throwError "auto_no_samples: unsupported head `{c.getAppFn}`"

syntax (name := autoNoSamplesTac) "auto_no_samples" : tactic

elab_rules : tactic
  | `(tactic| auto_no_samples) => do
      solveNoSamples (← getMainGoal)
      setGoals []

/-- Structurally reduce every `AbsEnv.get B (.cons a ε) (.zero / .succ v)` subterm (and nested
`Prod.fst`/`Prod.snd` projections on concrete pairs) regardless of semireducible type aliases in
implicit indices (`Γ`, `t`, `O.dom`, `I.cod`). Kernel checks definitional equality directly. -/
meta partial def stripEnvGet (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun sub => do
    let sub' := sub.cleanupAnnotations
    if sub'.isAppOf ``Computational.Proofs.WordRAM.Compile.Auto.AbsDomain.AbsEnv.get then
      let args := sub'.getAppArgs
      if args.size ≥ 2 then
        let mut env := args[args.size - 2]!.cleanupAnnotations
        let mut var := args[args.size - 1]!.cleanupAnnotations
        let mut reduced := false
        let mut result? : Option Expr := none
        while true do
          if env.isAppOf ``Computational.Proofs.WordRAM.Compile.Auto.AbsDomain.AbsEnv.cons then
            let eargs := env.getAppArgs
            if eargs.size ≥ 2 then
              let headVal := eargs[eargs.size - 2]!
              let tailEnv := eargs[eargs.size - 1]!.cleanupAnnotations
              if var.isAppOf ``ReductionDsl.Var.zero then
                result? := some headVal
                reduced := true
                break
              else if var.isAppOf ``ReductionDsl.Var.succ then
                let vargs := var.getAppArgs
                if vargs.size ≥ 1 then
                  env := tailEnv
                  var := vargs[vargs.size - 1]!.cleanupAnnotations
                  reduced := true
                else break
              else break
            else break
          else break
        if let some res := result? then
          return .done res
        else if reduced then
          -- Partially reduced (abstract tail env): rebuild `AbsEnv.get`? Leave unchanged to preserve implicits.
          return .done sub
    else if sub'.isAppOf ``Prod.fst then
      let args := sub'.getAppArgs
      if args.size == 3 then
        let p := args[2]!.cleanupAnnotations
        if p.isAppOf ``Prod.mk && p.getAppArgs.size == 4 then
          return .done p.getAppArgs[2]!
    else if sub'.isAppOf ``Prod.snd then
      let args := sub'.getAppArgs
      if args.size == 3 then
        let p := args[2]!.cleanupAnnotations
        if p.isAppOf ``Prod.mk && p.getAppArgs.size == 4 then
          return .done p.getAppArgs[3]!
    else if let .proj ``Prod idx p := sub' then
      let p' := p.cleanupAnnotations
      if p'.isAppOf ``Prod.mk && p'.getAppArgs.size == 4 then
        if idx == 0 then return .done p'.getAppArgs[2]!
        else if idx == 1 then return .done p'.getAppArgs[3]!
    return .done sub)

/-- Fast head-dispatched conjunction splitter + leaf dispatcher for `checkComp`/`checkExpr` goals:
reduces stuck `AbsEnv.get`/pair projections across semireducible type aliases, splits `And`
directly in `MetaM`, closes `True` directly with `True.intro`, and dispatches remaining leaves
strictly by head symbol (`AbsVal.Le`, `Fits`, `Or`, or arithmetic) without backtracking across
unrelated goal kinds. -/
meta partial def walkDispatch (tacLe tacFits tacOr tacArith : Syntax) (g : MVarId) :
    TacticM Unit := do
  if ← g.isAssigned then return
  let ty ← g.withContext do instantiateMVars (← g.getType)
  let ty := ty.cleanupAnnotations
  if ty.isAppOf ``And then
    let gs ← g.applyConst ``And.intro
    for g' in gs do walkDispatch tacLe tacFits tacOr tacArith g'
  else if ty.isAppOf ``True then
    g.assign (mkConst ``True.intro)
  else if ty.isAppOf ``Computational.Proofs.WordRAM.Compile.Auto.AbsDomain.AbsVal.Caps then
    let args := ty.getAppArgs
    if args.size == 6 then
      let t' ← g.withContext do whnf args[4]!
      let tyWithT := mkAppN ty.getAppFn (args.set! 4 t')
      let g1 ← g.replaceTargetDefEq tyWithT
      setGoals [g1]
      try
        evalTactic (← `(tactic| dsimp only [Computational.Proofs.WordRAM.Compile.Auto.AbsDomain.AbsVal.Caps]))
      catch _ => pure ()
      let gs ← getGoals
      if gs.isEmpty then return
      let g2 := gs.head!
      let ty2 ← g2.withContext do instantiateMVars (← g2.getType)
      if ty2 != ty then
        walkDispatch tacLe tacFits tacOr tacArith g2
      else
        runLeafOn g2 tacFits
    else
      runLeafOn g tacFits
  else if ty.isAppOf ``Computational.Proofs.WordRAM.Compile.Auto.AbsDomain.AbsVal.Le then
    runLeafOn g tacLe
  else if ty.isAppOf ``MainSecurity.Fits then
    runLeafOn g tacFits
  else if ty.isAppOf ``Or then
    runLeafOn g tacOr
  else
    runLeafOn g tacArith

syntax (name := autoNormEnvTac) "auto_norm_env" : tactic

elab_rules : tactic
  | `(tactic| auto_norm_env) => do
      let g ← getMainGoal
      let ty ← g.withContext do instantiateMVars (← g.getType)
      let ty' ← g.withContext do stripEnvGet ty
      let g' ← g.replaceTargetDefEq ty'
      setGoals [g']

syntax (name := autoDispatchTac)
  "auto_dispatch " "le:=" tacticSeq " fits:=" tacticSeq " disj:=" tacticSeq " arith:=" tacticSeq :
  tactic

elab_rules : tactic
  | `(tactic| auto_dispatch le:=$tacLe fits:=$tacFits disj:=$tacOr arith:=$tacArith) => do
      let g ← getMainGoal
      let ty ← g.withContext do instantiateMVars (← g.getType)
      let ty' ← g.withContext do stripEnvGet ty
      let g' ← g.replaceTargetDefEq ty'
      walkDispatch tacLe.raw tacFits.raw tacOr.raw tacArith.raw g'
      setGoals []

/-- Split `And`, discharge `True` directly in `MetaM`, and leave all non-trivial leaf goals open. -/
meta partial def splitAndsTrivial (g : MVarId) (acc : Array MVarId) : TacticM (Array MVarId) := do
  if ← g.isAssigned then return acc
  let ty ← g.withContext do instantiateMVars (← g.getType)
  let ty := ty.cleanupAnnotations
  if ty.isAppOf ``And then
    let gs ← g.applyConst ``And.intro
    let mut out := acc
    for g' in gs do out ← splitAndsTrivial g' out
    return out
  else if ty.isAppOf ``True then
    g.assign (mkConst ``True.intro)
    return acc
  else
    return acc.push g

syntax (name := splitAndsTrivialTac) "auto_split_trivial" : tactic

elab_rules : tactic
  | `(tactic| auto_split_trivial) => do
      let gs ← splitAndsTrivial (← getMainGoal) #[]
      setGoals gs.toList

/-! ## §3. Zero-Kernel-Reduction Structural Proof-Producing Engine (`auto_comp_struct`, `auto_expr_struct`) -/

/-- Unfold definitions at head until the head is an inductive constructor (e.g., `Expr.*`,
`Comp.*`, `Var.*`, `Prod.mk`). When a structural wrapper (such as `mapComp`, `mapExpr`,
`compRename`, `mapQueryComp`, `reSampC`) is blocked on an unreduced last argument, unfolds
that last argument at head once and reduces the wrapper. -/
meta partial def unfoldHeadToCtor (e : Expr) (fuel : Nat := 32) : MetaM Expr := do
  let mut cur ← whnfCore (e.cleanupAnnotations)
  for _ in [:fuel] do
    cur := cur.cleanupAnnotations
    if let some n := cur.getAppFn.constName? then
      if let some (.ctorInfo _) := (← getEnv).find? n then
        return cur
    match ← unfoldDefinition? cur with
    | some next => cur ← whnfCore (next.cleanupAnnotations)
    | none =>
        if cur.isApp && fuel > 1 then
          let args := cur.getAppArgs
          let last := args.back!
          let last' ← unfoldHeadToCtor last (fuel / 2)
          if last' != last then
            let cur' := mkAppN cur.getAppFn (args.set! (args.size - 1) last')
            let next ← whnfCore (cur'.cleanupAnnotations)
            if next != cur then
              cur := next
              continue
        return cur
  return cur

/-- Run `dsimp only [dsimpArgs]` on a single expression `e` inside `MetaM` (used ONLY on tiny
single-op/single-query hook projections so hooks never leak into downstream ASTs). -/
meta def dsimpExprWith (dsimpTac? : Option Syntax) (e : Expr) : TacticM Expr := do
  match dsimpTac? with
  | none => return e
  | some tac =>
      -- Build a temporary goal `e = ?rhs`, run `dsimp` on the LHS, and close by `rfl`!
      let ty ← inferType e
      let rhs ← mkFreshExprMVar (some ty)
      let eqTy ← mkEq e rhs
      let mEq ← mkFreshExprMVar (some eqTy)
      let saved ← getGoals
      setGoals [mEq.mvarId!]
      try
        evalTactic tac
      catch _ => pure ()
      let g' ← getMainGoal
      let ty' ← g'.withContext do instantiateMVars (← g'.getType)
      let res := match ty'.eq? with
        | some (_, lhs', _) => lhs'
        | none => e
      setGoals saved
      return res

/-- Reduce an equality goal `lhs = ?out` by running `dsimpTac?` on `lhs`, assigning `?out := lhs'`,
and closing the equality goal with `rfl`. -/
meta def solveEqByDsimp (dsimpTac? : Option Syntax) (gEq : MVarId) : TacticM Unit := do
  if ← gEq.isAssigned then return
  setGoals [gEq]
  if let some tac := dsimpTac? then
    try
      evalTactic tac
    catch _ => pure ()
  let gs ← getGoals
  if gs.isEmpty then return
  let g1 := gs.head!
  if ← g1.isAssigned then return
  let ty ← g1.withContext do instantiateMVars (← g1.getType)
  let some (_, lhs, rhs) := ty.eq? |
    throwError "auto_comp_struct: expected equality goal for hook reduction, got{indentD (MessageData.ofGoal g1)}"
  let lhs' ← g1.withContext do stripEnvGet lhs
  if rhs.isMVar then
    rhs.mvarId!.assign lhs'
  g1.refl

/-- Apply `dsimpTac?` to a leaf goal `g` (if provided) and return the updated `MVarId?`. -/
meta def dsimpGoalWith (dsimpTac? : Option Syntax) (g : MVarId) : TacticM (Option MVarId) := do
  if ← g.isAssigned then return none
  if let some tac := dsimpTac? then
    setGoals [g]
    try
      evalTactic tac
    catch _ => pure ()
    let gs ← getGoals
    if gs.isEmpty then return none
    return some gs.head!
  return some g

/-- Goal-directed O(1) structural synthesizer for `AutoExprOK w enc B opW ε e ?U ?work`.
Emits one O(1) `autoExpr_*` lemma per AST node (zero `analyzeExpr`, zero `AbsEnv.get` in kernel),
evaluates hook projections at `.op` nodes immediately, and pushes leaf side conditions to `leaves`. -/
meta partial def stepExprStruct (H hH : Term) (dsimpHooks? dsimpJoin? : Option Syntax)
    (leaves : IO.Ref (Array MVarId)) (g : MVarId) : TacticM Unit := do
  if ← g.isAssigned then return
  if ← g.assumptionCore then return
  let ty ← g.withContext do instantiateMVars (← g.getType)
  let ty := ty.cleanupAnnotations
  unless ty.isAppOf ``Computational.Proofs.WordRAM.Compile.Auto.Analyzer.AutoExprOK do
    throwError "auto_expr_struct: expected `AutoExprOK` goal, got{indentD (MessageData.ofGoal g)}"
  let args := ty.getAppArgs
  let eRaw := args[args.size - 3]!
  let e ← g.withContext do unfoldHeadToCtor eRaw
  let applyAndGet (nm : Name) : TacticM (List MVarId) := do
    g.applyConst nm { newGoals := .nonDependentOnly }
  match e.getAppFn.constName? with
  | some ``ReductionDsl.Expr.var =>
      let vRaw := e.getAppArgs.back!
      let v ← g.withContext do unfoldHeadToCtor vRaw
      match v.getAppFn.constName? with
      | some ``ReductionDsl.Var.zero =>
          let _ ← applyAndGet ``Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoExpr_var_zero
      | some ``ReductionDsl.Var.succ =>
          let [g'] ← applyAndGet ``Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoExpr_var_succ |
            throwError "auto_expr_struct: unexpected subgoals for var.succ"
          stepExprStruct H hH dsimpHooks? dsimpJoin? leaves g'
      | _ => throwError "auto_expr_struct: cannot reduce Var `{v}`"
  | some ``ReductionDsl.Expr.unit =>
      let _ ← applyAndGet ``Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoExpr_unit
  | some ``ReductionDsl.Expr.bool =>
      let _ ← applyAndGet ``Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoExpr_bool
  | some ``ReductionDsl.Expr.nat =>
      let [gf] ← applyAndGet ``Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoExpr_nat |
        throwError "auto_expr_struct: unexpected subgoals for nat"
      leaves.modify (·.push gf)
  | some ``ReductionDsl.Expr.not =>
      let [ge] ← applyAndGet ``Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoExpr_not |
        throwError "auto_expr_struct: unexpected subgoals for not"
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves ge
  | some ``ReductionDsl.Expr.and =>
      let [ga, gb] ← applyAndGet ``Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoExpr_and |
        throwError "auto_expr_struct: unexpected subgoals for and"
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves ga
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves gb
  | some ``ReductionDsl.Expr.add =>
      let [ga, gb, gf] ← applyAndGet ``Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoExpr_add |
        throwError "auto_expr_struct: unexpected subgoals for add"
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves ga
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves gb
      leaves.modify (·.push gf)
  | some ``ReductionDsl.Expr.sub =>
      let [ga, gb] ← applyAndGet ``Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoExpr_sub |
        throwError "auto_expr_struct: unexpected subgoals for sub"
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves ga
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves gb
  | some ``ReductionDsl.Expr.eqN =>
      let [ga, gb] ← applyAndGet ``Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoExpr_eqN |
        throwError "auto_expr_struct: unexpected subgoals for eqN"
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves ga
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves gb
  | some ``ReductionDsl.Expr.lt =>
      let [ga, gb] ← applyAndGet ``Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoExpr_lt |
        throwError "auto_expr_struct: unexpected subgoals for lt"
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves ga
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves gb
  | some ``ReductionDsl.Expr.len =>
      let [gl] ← applyAndGet ``Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoExpr_len |
        throwError "auto_expr_struct: unexpected subgoals for len"
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves gl
  | some ``ReductionDsl.Expr.take =>
      let [gn, gl] ← applyAndGet ``Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoExpr_take |
        throwError "auto_expr_struct: unexpected subgoals for take"
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves gn
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves gl
  | some ``ReductionDsl.Expr.pair =>
      let [ga, gb] ← applyAndGet ``Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoExpr_pair |
        throwError "auto_expr_struct: unexpected subgoals for pair"
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves ga
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves gb
  | some ``ReductionDsl.Expr.fst =>
      let [gp] ← applyAndGet ``Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoExpr_fst |
        throwError "auto_expr_struct: unexpected subgoals for fst"
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves gp
  | some ``ReductionDsl.Expr.snd =>
      let [gp] ← applyAndGet ``Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoExpr_snd |
        throwError "auto_expr_struct: unexpected subgoals for snd"
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves gp
  | some ``ReductionDsl.Expr.none =>
      let _ ← applyAndGet ``Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoExpr_none
  | some ``ReductionDsl.Expr.some =>
      let [ge] ← applyAndGet ``Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoExpr_some |
        throwError "auto_expr_struct: unexpected subgoals for some"
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves ge
  | some ``ReductionDsl.Expr.inl =>
      let [ge] ← applyAndGet ``Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoExpr_inl |
        throwError "auto_expr_struct: unexpected subgoals for inl"
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves ge
  | some ``ReductionDsl.Expr.inr =>
      let [ge] ← applyAndGet ``Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoExpr_inr |
        throwError "auto_expr_struct: unexpected subgoals for inr"
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves ge
  | some ``ReductionDsl.Expr.nil =>
      let _ ← applyAndGet ``Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoExpr_nil
  | some ``ReductionDsl.Expr.cons =>
      let [gx, gxs, gL, gEq] ←
        applyAndGet ``Computational.Proofs.WordRAM.Compile.Auto.Tactic.autoExpr_cons_join |
        throwError "auto_expr_struct: unexpected subgoals for cons"
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves gx
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves gxs
      leaves.modify (·.push gL)
      solveEqByDsimp dsimpJoin? gEq
  | some ``ReductionDsl.Expr.tconst =>
      let [ge] ← applyAndGet ``Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoExpr_tconst |
        throwError "auto_expr_struct: unexpected subgoals for tconst"
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves ge
  | some ``ReductionDsl.Expr.tget =>
      let [gm, gi] ← applyAndGet ``Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoExpr_tget |
        throwError "auto_expr_struct: unexpected subgoals for tget"
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves gm
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves gi
  | some ``ReductionDsl.Expr.tset =>
      let [gm, gi, gv, gEq] ←
        applyAndGet ``Computational.Proofs.WordRAM.Compile.Auto.Tactic.autoExpr_tset_join |
        throwError "auto_expr_struct: unexpected subgoals for tset"
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves gm
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves gi
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves gv
      solveEqByDsimp dsimpJoin? gEq
  | some ``ReductionDsl.Expr.letE =>
      let [ga, gb] ← applyAndGet ``Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoExpr_letE |
        throwError "auto_expr_struct: unexpected subgoals for letE"
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves ga
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves gb
  | some ``ReductionDsl.Expr.ite =>
      let [gb, g1, g2, gEq] ←
        applyAndGet ``Computational.Proofs.WordRAM.Compile.Auto.Tactic.autoExpr_ite_join |
        throwError "auto_expr_struct: unexpected subgoals for ite"
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves gb
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves g1
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves g2
      solveEqByDsimp dsimpJoin? gEq
  | some ``ReductionDsl.Expr.caseOpt =>
      let [ge, gn, gs', gEq] ←
        applyAndGet ``Computational.Proofs.WordRAM.Compile.Auto.Tactic.autoExpr_caseOpt_join |
        throwError "auto_expr_struct: unexpected subgoals for caseOpt"
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves ge
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves gn
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves gs'
      solveEqByDsimp dsimpJoin? gEq
  | some ``ReductionDsl.Expr.caseSum =>
      let [ge, gl, gr, gEq] ←
        applyAndGet ``Computational.Proofs.WordRAM.Compile.Auto.Tactic.autoExpr_caseSum_join |
        throwError "auto_expr_struct: unexpected subgoals for caseSum"
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves ge
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves gl
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves gr
      solveEqByDsimp dsimpJoin? gEq
  | some ``ReductionDsl.Expr.mulK =>
      let [ga, gk, gf] ← applyAndGet ``Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoExpr_mulK |
        throwError "auto_expr_struct: unexpected subgoals for mulK"
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves ga
      leaves.modify (·.push gk)
      leaves.modify (·.push gf)
  | some ``ReductionDsl.Expr.divK =>
      let [ga, gk] ← applyAndGet ``Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoExpr_divK |
        throwError "auto_expr_struct: unexpected subgoals for divK"
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves ga
      leaves.modify (·.push gk)
  | some ``ReductionDsl.Expr.modK =>
      let [ga, gk] ← applyAndGet ``Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoExpr_modK |
        throwError "auto_expr_struct: unexpected subgoals for modK"
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves ga
      leaves.modify (·.push gk)
  | some ``ReductionDsl.Expr.appendL =>
      let [gK, ga, gb, gEq] ←
        applyAndGet ``Computational.Proofs.WordRAM.Compile.Auto.Tactic.autoExpr_appendL_join |
        throwError "auto_expr_struct: unexpected subgoals for appendL"
      leaves.modify (·.push gK)
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves ga
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves gb
      solveEqByDsimp dsimpJoin? gEq
  | some ``ReductionDsl.Expr.anyB =>
      let [gK, gl, gp] ← applyAndGet ``Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoExpr_anyB |
        throwError "auto_expr_struct: unexpected subgoals for anyB"
      leaves.modify (·.push gK)
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves gl
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves gp
  | some ``ReductionDsl.Expr.findB =>
      let [gK, gl, gp] ← applyAndGet ``Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoExpr_findB |
        throwError "auto_expr_struct: unexpected subgoals for findB"
      leaves.modify (·.push gK)
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves gl
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves gp
  | some ``ReductionDsl.Expr.mapB =>
      let [gK, gl, gf] ← applyAndGet ``Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoExpr_mapB |
        throwError "auto_expr_struct: unexpected subgoals for mapB"
      leaves.modify (·.push gK)
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves gl
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves gf
  | some ``ReductionDsl.Expr.foldrB =>
      let [gK, gl, gz, gCap, gf, gLe] ←
        applyAndGet ``Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoExpr_foldrB_const |
        throwError "auto_expr_struct: unexpected subgoals for foldrB"
      leaves.modify (·.push gK)
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves gl
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves gz
      leaves.modify (·.push gCap)
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves gf
      leaves.modify (·.push gLe)
  | some ``ReductionDsl.Expr.op =>
      setGoals [g]
      let fn ← g.withContext do
        elabTerm (← `(Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoExpr_op_hook $H $hH)) none
      let [ge, gCond, gOut, gIo, gWork, gCap, gFit] ←
        g.apply fn { newGoals := .nonDependentOnly } |
        throwError "auto_expr_struct: unexpected subgoals for op"
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves ge
      solveEqByDsimp dsimpHooks? gOut
      solveEqByDsimp dsimpHooks? gIo
      solveEqByDsimp dsimpHooks? gWork
      if let some gCond' ← dsimpGoalWith dsimpHooks? gCond then
        leaves.modify (·.push gCond')
      leaves.modify (·.push gCap)
      leaves.modify (·.push gFit)
  | _ =>
      throwError "auto_expr_struct: unsupported Expr head `{e.getAppFn}` in{indentD (MessageData.ofGoal g)}"

/-- Goal-directed O(1) structural synthesizer for `AutoOK ... ε c ?U ?work` (used for arbitrary
LHS of `.bind` as well as direct synthesis across `.query`, `.sample`, `.ret`, `.bind`, `.ite`,
`.caseOpt`, `.caseSum`, `.findM`, `.anyM`, `.mapM`, `.consumeFirstM`). -/
meta partial def synthCompStruct (H G hH hS hQ : Term) (dsimpHooks? dsimpJoin? : Option Syntax)
    (leaves : IO.Ref (Array MVarId)) (g : MVarId) : TacticM Unit := do
  if ← g.isAssigned then return
  if ← g.assumptionCore then return
  let ty ← g.withContext do instantiateMVars (← g.getType)
  let ty := ty.cleanupAnnotations
  let args := ty.getAppArgs
  let cRaw := args[args.size - 3]!
  let c ← g.withContext do unfoldHeadToCtor cRaw
  let applyRule (nm : Name) : MetaM (List MVarId) :=
    g.applyConst nm { newGoals := .nonDependentOnly }
  match c.getAppFn.constName? with
  | some ``ReductionDsl.Comp.query =>
      setGoals [g]
      let fn ← g.withContext do
        elabTerm (← `(Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoOK_query_hook $G $hQ)) none
      let [ge, gDom, gOut, gWork, gCap] ←
        g.apply fn { newGoals := .nonDependentOnly } |
        throwError "auto_comp_struct: unexpected subgoals for query"
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves ge
      solveEqByDsimp dsimpHooks? gOut
      solveEqByDsimp dsimpHooks? gWork
      if let some gDom' ← dsimpGoalWith dsimpHooks? gDom then
        leaves.modify (·.push gDom')
      leaves.modify (·.push gCap)
  | some ``ReductionDsl.Comp.sample =>
      setGoals [g]
      let fn ← g.withContext do
        elabTerm (← `(Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoOK_sample_hook $G $hS)) none
      let [ge, gCond, gOut, gWork, gCap] ←
        g.apply fn { newGoals := .nonDependentOnly } |
        throwError "auto_comp_struct: unexpected subgoals for sample"
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves ge
      solveEqByDsimp dsimpHooks? gOut
      solveEqByDsimp dsimpHooks? gWork
      if let some gCond' ← dsimpGoalWith dsimpHooks? gCond then
        leaves.modify (·.push gCond')
      leaves.modify (·.push gCap)
  | some ``ReductionDsl.Comp.ret =>
      let [ge] ← applyRule ``Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoOK_ret_synth |
        throwError "auto_comp_struct: unexpected subgoals for ret"
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves ge
  | some ``ReductionDsl.Comp.bind =>
      let [gc, gCap, gk] ←
        applyRule ``Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoOK_bind_synth |
        throwError "auto_comp_struct: unexpected subgoals for bind synth"
      synthCompStruct H G hH hS hQ dsimpHooks? dsimpJoin? leaves gc
      leaves.modify (·.push gCap)
      synthCompStruct H G hH hS hQ dsimpHooks? dsimpJoin? leaves gk
  | some ``ReductionDsl.Comp.ite =>
      let [gb, gc, gd, gEq] ←
        applyRule ``Computational.Proofs.WordRAM.Compile.Auto.Tactic.autoOK_ite_join |
        throwError "auto_comp_struct: unexpected subgoals for ite synth"
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves gb
      synthCompStruct H G hH hS hQ dsimpHooks? dsimpJoin? leaves gc
      synthCompStruct H G hH hS hQ dsimpHooks? dsimpJoin? leaves gd
      solveEqByDsimp dsimpJoin? gEq
  | some ``ReductionDsl.Comp.caseOpt =>
      let [ge, gn, gs', gEq] ←
        applyRule ``Computational.Proofs.WordRAM.Compile.Auto.Tactic.autoOK_caseOpt_join |
        throwError "auto_comp_struct: unexpected subgoals for caseOpt synth"
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves ge
      synthCompStruct H G hH hS hQ dsimpHooks? dsimpJoin? leaves gn
      synthCompStruct H G hH hS hQ dsimpHooks? dsimpJoin? leaves gs'
      solveEqByDsimp dsimpJoin? gEq
  | some ``ReductionDsl.Comp.caseSum =>
      let [ge, gl, gr, gEq] ←
        applyRule ``Computational.Proofs.WordRAM.Compile.Auto.Tactic.autoOK_caseSum_join |
        throwError "auto_comp_struct: unexpected subgoals for caseSum synth"
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves ge
      synthCompStruct H G hH hS hQ dsimpHooks? dsimpJoin? leaves gl
      synthCompStruct H G hH hS hQ dsimpHooks? dsimpJoin? leaves gr
      solveEqByDsimp dsimpJoin? gEq
  | some ``ReductionDsl.Comp.findM =>
      let [gK, gl, gp] ←
        applyRule ``Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoOK_findM_synth |
        throwError "auto_comp_struct: unexpected subgoals for findM synth"
      leaves.modify (·.push gK)
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves gl
      synthCompStruct H G hH hS hQ dsimpHooks? dsimpJoin? leaves gp
  | some ``ReductionDsl.Comp.anyM =>
      let [gK, gl, gp] ←
        applyRule ``Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoOK_anyM_synth |
        throwError "auto_comp_struct: unexpected subgoals for anyM synth"
      leaves.modify (·.push gK)
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves gl
      synthCompStruct H G hH hS hQ dsimpHooks? dsimpJoin? leaves gp
  | some ``ReductionDsl.Comp.mapM =>
      let [gK, gl, gf] ←
        applyRule ``Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoOK_mapM_synth |
        throwError "auto_comp_struct: unexpected subgoals for mapM synth"
      leaves.modify (·.push gK)
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves gl
      synthCompStruct H G hH hS hQ dsimpHooks? dsimpJoin? leaves gf
  | some ``ReductionDsl.Comp.consumeFirstM =>
      let [gK, gl, gp, gmk, gEq] ←
        applyRule ``Computational.Proofs.WordRAM.Compile.Auto.Tactic.autoOK_consumeFirstM_join |
        throwError "auto_comp_struct: unexpected subgoals for consumeFirstM synth"
      leaves.modify (·.push gK)
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves gl
      synthCompStruct H G hH hS hQ dsimpHooks? dsimpJoin? leaves gp
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves gmk
      solveEqByDsimp dsimpJoin? gEq
  | some ``ReductionDsl.Comp.iter =>
      let [gN, ge, gCap, gb, gLe] ←
        applyRule ``Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoOK_iter_const |
        throwError "auto_comp_struct: unexpected subgoals for iter synth"
      leaves.modify (·.push gN)
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves ge
      leaves.modify (·.push gCap)
      synthCompStruct H G hH hS hQ dsimpHooks? dsimpJoin? leaves gb
      leaves.modify (·.push gLe)
  | some ``ReductionDsl.Comp.foldM =>
      let [gK, gl, gz, gCap, gf, gLe] ←
        applyRule ``Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoOK_foldM_const |
        throwError "auto_comp_struct: unexpected subgoals for foldM synth"
      leaves.modify (·.push gK)
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves gl
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves gz
      leaves.modify (·.push gCap)
      synthCompStruct H G hH hS hQ dsimpHooks? dsimpJoin? leaves gf
      leaves.modify (·.push gLe)
  | _ =>
      throwError "auto_comp_struct: unsupported Comp head `{c.getAppFn}`"

/-- Goal-directed O(1) structural checker for `AutoOKAcc w enc B A Q W ε c U used cap`.
Zero `checkComp`, zero `analyzeComp`, zero `analyzeExpr`, zero `Nat.max` across branches! -/
meta partial def stepCompAccStruct (H G hH hS hQ : Term) (dsimpHooks? dsimpJoin? : Option Syntax)
    (leaves : IO.Ref (Array MVarId)) (g : MVarId) : TacticM Unit := do
  if ← g.isAssigned then return
  if ← g.assumptionCore then return
  let ty ← g.withContext do instantiateMVars (← g.getType)
  let ty := ty.cleanupAnnotations
  let args := ty.getAppArgs
  let cRaw := args[args.size - 4]!
  let uRaw := args[args.size - 3]!
  let c ← g.withContext do unfoldHeadToCtor cRaw
  let applyRule (nm : Name) : MetaM (List MVarId) :=
    g.applyConst nm { newGoals := .nonDependentOnly }
  match c.getAppFn.constName? with
  | some ``ReductionDsl.Comp.ret =>
      let eRaw := c.getAppArgs.back!
      let e ← g.withContext do unfoldHeadToCtor eRaw
      let uClean := uRaw.cleanupAnnotations
      if e.getAppFn.constName? == some ``ReductionDsl.Expr.pair &&
          uClean.isAppOf ``Prod.mk then
        let [g1, g2, gLe1, gLe2, gW] ←
          applyRule ``Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoOKAcc_ret_pair |
          throwError "auto_comp_struct: unexpected subgoals for ret pair"
        stepExprStruct H hH dsimpHooks? dsimpJoin? leaves g1
        stepExprStruct H hH dsimpHooks? dsimpJoin? leaves g2
        leaves.modify (·.push gLe1)
        leaves.modify (·.push gLe2)
        leaves.modify (·.push gW)
      else
        let [ge, gLe, gW] ←
          applyRule ``Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoOKAcc_ret |
          throwError "auto_comp_struct: unexpected subgoals for ret"
        stepExprStruct H hH dsimpHooks? dsimpJoin? leaves ge
        leaves.modify (·.push gLe)
        leaves.modify (·.push gW)
  | some ``ReductionDsl.Comp.bind =>
      let [gc, gCap, gk, gUsed] ←
        applyRule ``Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoOKAcc_bind |
        throwError "auto_comp_struct: unexpected subgoals for bind"
      synthCompStruct H G hH hS hQ dsimpHooks? dsimpJoin? leaves gc
      leaves.modify (·.push gCap)
      leaves.modify (·.push gUsed)
      stepCompAccStruct H G hH hS hQ dsimpHooks? dsimpJoin? leaves gk
  | some ``ReductionDsl.Comp.ite =>
      let [gb, gc, gd] ←
        applyRule ``Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoOKAcc_ite |
        throwError "auto_comp_struct: unexpected subgoals for ite"
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves gb
      stepCompAccStruct H G hH hS hQ dsimpHooks? dsimpJoin? leaves gc
      stepCompAccStruct H G hH hS hQ dsimpHooks? dsimpJoin? leaves gd
  | some ``ReductionDsl.Comp.caseOpt =>
      let [ge, gn, gs'] ←
        applyRule ``Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoOKAcc_caseOpt |
        throwError "auto_comp_struct: unexpected subgoals for caseOpt"
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves ge
      stepCompAccStruct H G hH hS hQ dsimpHooks? dsimpJoin? leaves gn
      stepCompAccStruct H G hH hS hQ dsimpHooks? dsimpJoin? leaves gs'
  | some ``ReductionDsl.Comp.caseSum =>
      let [ge, gl, gr] ←
        applyRule ``Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoOKAcc_caseSum |
        throwError "auto_comp_struct: unexpected subgoals for caseSum"
      stepExprStruct H hH dsimpHooks? dsimpJoin? leaves ge
      stepCompAccStruct H G hH hS hQ dsimpHooks? dsimpJoin? leaves gl
      stepCompAccStruct H G hH hS hQ dsimpHooks? dsimpJoin? leaves gr
  | some ``ReductionDsl.Comp.query | some ``ReductionDsl.Comp.sample
  | some ``ReductionDsl.Comp.findM | some ``ReductionDsl.Comp.anyM
  | some ``ReductionDsl.Comp.mapM | some ``ReductionDsl.Comp.consumeFirstM
  | some ``ReductionDsl.Comp.iter | some ``ReductionDsl.Comp.foldM =>
      let [gc, gLe, gW] ←
        applyRule ``Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoOKAcc_of_autoOK |
        throwError "auto_comp_struct: unexpected subgoals for leaf Comp"
      synthCompStruct H G hH hS hQ dsimpHooks? dsimpJoin? leaves gc
      leaves.modify (·.push gLe)
      leaves.modify (·.push gW)
  | _ =>
      throwError "auto_comp_struct: unsupported Comp head `{c.getAppFn}` in{indentD (MessageData.ofGoal g)}"

/-- **Zero-kernel-reduction structural `AutoOK` solver**: builds an O(|AST|) proof term directly
from `autoOKAcc_*` and `autoExpr_*` cut lemmas (never asking the kernel to reduce `checkComp` or
`analyzeComp` or `analyzeExpr`), then dispatches all leaf side conditions via `walkDispatch`. -/
declare_syntax_cat autoHooksArg
syntax "hooks:=" tacticSeq : autoHooksArg
declare_syntax_cat autoJoinArg
syntax "join:=" tacticSeq : autoJoinArg
declare_syntax_cat autoDisjArg
syntax "disj:=" tacticSeq : autoDisjArg

elab (name := autoCompStructTac)
    "auto_comp_struct " H:term:max G:term:max hH:term:max hS:term:max hQ:term:max
    hArg:optional(autoHooksArg) jArg:optional(autoJoinArg)
    "le:=" tacLe:tacticSeq "fits:=" tacFits:tacticSeq dArg:optional(autoDisjArg)
    "arith:=" tacArith:tacticSeq : tactic => do
  let g0 ← getMainGoal
  let [gAcc] ← g0.applyConst ``Computational.Proofs.WordRAM.Compile.Auto.Analyzer.autoOK_of_acc
      { newGoals := .nonDependentOnly } |
    throwError "auto_comp_struct: expected `AutoOK` goal"
  let hooksRaw? := hArg.map (fun s => s.raw.getArg 1)
  let joinRaw? := jArg.map (fun s => s.raw.getArg 1)
  let orRaw ← match dArg with
    | some s => pure (s.raw.getArg 1)
    | none => pure (← `(tacticSeq| exact trivial)).raw
  let leaves ← IO.mkRef (#[] : Array MVarId)
  stepCompAccStruct H G hH hS hQ hooksRaw? joinRaw? leaves gAcc
  for leaf in (← leaves.get) do
    walkDispatch tacLe.raw tacFits.raw orRaw tacArith.raw leaf
  let leftover ← getMVars (mkMVar g0)
  if !leftover.isEmpty then
    throwError "auto_comp_struct: {leftover.size} unassigned metavariable(s); first:{indentD (MessageData.ofGoal leftover[0]!)}"
  setGoals []

/-- **Zero-kernel-reduction structural `AutoExprOK` solver**: builds an O(|AST|) proof term directly
from `autoExpr_*` cut lemmas and dispatches all leaf side conditions via `walkDispatch`. -/
elab (name := autoExprStructTac)
    "auto_expr_struct " H:term:max hH:term:max
    hArg:optional(autoHooksArg) jArg:optional(autoJoinArg)
    "le:=" tacLe:tacticSeq "fits:=" tacFits:tacticSeq dArg:optional(autoDisjArg)
    "arith:=" tacArith:tacticSeq : tactic => do
  let g0 ← getMainGoal
  let [gE, gLe, gW] ←
    g0.applyConst ``Computational.Proofs.WordRAM.Compile.Auto.Tactic.autoExpr_weaken_le
      { newGoals := .nonDependentOnly } |
    throwError "auto_expr_struct: expected `AutoExprOK` goal"
  let hooksRaw? := hArg.map (fun s => s.raw.getArg 1)
  let joinRaw? := jArg.map (fun s => s.raw.getArg 1)
  let orRaw ← match dArg with
    | some s => pure (s.raw.getArg 1)
    | none => pure (← `(tacticSeq| exact trivial)).raw
  let leaves ← IO.mkRef (#[] : Array MVarId)
  stepExprStruct H hH hooksRaw? joinRaw? leaves gE
  leaves.modify (·.push gLe)
  leaves.modify (·.push gW)
  for leaf in (← leaves.get) do
    walkDispatch tacLe.raw tacFits.raw orRaw tacArith.raw leaf
  let leftover ← getMVars (mkMVar g0)
  if !leftover.isEmpty then
    throwError "auto_expr_struct: {leftover.size} unassigned metavariable(s); first:{indentD (MessageData.ofGoal leftover[0]!)}"
  setGoals []

/-- Clean-context `omega`: strips non-arithmetic hypotheses (large `AutoOK`/`AbsVal.Le`/`Sound`/
quantified proofs and non-`Nat` local `let` bindings) so `omega` only sees scalar `Nat`
inequalities/equalities and runs in milliseconds without hitting `maxRecDepth`. -/
meta def clearNonArithHyps (g : MVarId) : MetaM MVarId := do
  let mut cur := g
  let lctx ← cur.withContext getLCtx
  -- Iterate in reverse dependency order so dependents are cleared before dependencies.
  let decls := lctx.decls.toList.reverse
  for decl? in decls do
    let some decl := decl? | continue
    if decl.isImplementationDetail then continue
    let keep ← cur.withContext do
      let ty ← instantiateMVars decl.type
      let ty := ty.cleanupAnnotations
      if !(← isProp ty) then
        return true
      let fn := ty.getAppFn.constName?
      return fn == some ``LE.le || fn == some ``LT.lt || fn == some ``Eq ||
        fn == some ``GE.ge || fn == some ``GT.gt || fn == some ``Ne
    if !keep then
      try
        cur ← cur.clear decl.fvarId
      catch _ => pure ()
  -- Also strip `let` values on non-`Nat` bindings (keeping `nIO : ℕ := ...` or clearing value if unused)
  let lctx2 ← cur.withContext getLCtx
  for decl? in lctx2.decls.toList.reverse do
    let some decl := decl? | continue
    if decl.isImplementationDetail || !decl.isLet then continue
    let isNat ← cur.withContext do
      let ty ← instantiateMVars decl.type
      return ty.cleanupAnnotations.isConstOf ``Nat
    if !isNat then
      try
        cur ← cur.clear decl.fvarId
      catch _ => pure ()
  return cur

/-- Keep only arithmetic hypotheses whose free variables are all contained in the goal target's
free variables. Avoids Lean 4's `omega` `maxRecDepth` regression when irrelevant large-constant
hypotheses (e.g. `2 ^ 28 ≤ sessionIOBound ...`) are in context alongside large work bounds. -/
meta def clearDisjointArithHyps (g : MVarId) : MetaM MVarId := do
  let mut cur := g
  let goalFVars ← cur.withContext do
    let ty ← instantiateMVars (← cur.getType)
    return (Lean.collectFVars {} ty).fvarSet
  let lctx ← cur.withContext getLCtx
  for decl? in lctx.decls.toList.reverse do
    let some decl := decl? | continue
    if decl.isImplementationDetail then continue
    let drop ← cur.withContext do
      let ty ← instantiateMVars decl.type
      if !(← isProp ty) then return false
      let hypFVars := (Lean.collectFVars {} ty).fvarSet
      return hypFVars.any (fun fv => !goalFVars.contains fv)
    if drop then
      try
        cur ← cur.clear decl.fvarId
      catch _ => pure ()
  return cur

syntax (name := autoOmegaTac) "auto_omega" : tactic

elab_rules : tactic
  | `(tactic| auto_omega) => do
      let g ← getMainGoal
      let gClean ← clearNonArithHyps g
      let saved ← saveState
      let ok ← try
        let gLocal ← clearDisjointArithHyps gClean
        setGoals [gLocal]
        evalTactic (← `(tactic| omega))
        pure true
      catch _ =>
        restoreState saved
        pure false
      if !ok then
        setGoals [gClean]
        evalTactic (← `(tactic| omega))

/-! ## §4. O(|AST|) Structural Solvers for `ExprOps`, `CompOps`, & `astExprM`/`astCompM` -/

/-- Head-dispatched O(|AST|) proof-producing solver for `ExprOps P e`. Checks local assumptions,
rewrites `Expr.renameM`, unfolds helper definitions at head, splits all 27 `Expr` constructors,
and dispatches `P o` leaves with `leaf`. -/
meta partial def solveExprOps (leaf : Syntax) (g : MVarId) : TacticM Unit := do
  if ← g.isAssigned then return
  if ← g.assumptionCore then return
  let ty ← g.withContext do instantiateMVars (← g.getType)
  let ty := ty.cleanupAnnotations
  unless ty.isAppOf ``Computational.Proofs.WordRAM.Compile.CodeSizeDepth.ExprOps do
    runLeafOn g leaf
    return
  let eRaw := ty.getAppArgs.back!
  let e ← g.withContext do unfoldHeadToCtor eRaw
  match e.getAppFn.constName? with
  | some ``ReductionDsl.Expr.var | some ``ReductionDsl.Expr.unit
  | some ``ReductionDsl.Expr.bool | some ``ReductionDsl.Expr.nat
  | some ``ReductionDsl.Expr.none | some ``ReductionDsl.Expr.nil =>
      g.assign (mkConst ``True.intro)
  | some ``ReductionDsl.Expr.op =>
      let [gOp, gA] ← g.applyConst ``And.intro |
        throwError "auto_expr_ops: expected conjunction for op"
      runLeafOn gOp leaf
      solveExprOps leaf gA
  | some ``ReductionDsl.Expr.mulK | some ``ReductionDsl.Expr.divK | some ``ReductionDsl.Expr.modK
  | some ``ReductionDsl.Expr.not | some ``ReductionDsl.Expr.fst | some ``ReductionDsl.Expr.snd
  | some ``ReductionDsl.Expr.inl | some ``ReductionDsl.Expr.inr | some ``ReductionDsl.Expr.some
  | some ``ReductionDsl.Expr.len | some ``ReductionDsl.Expr.tconst =>
      setGoals [g]
      evalTactic (← `(tactic| dsimp only [Computational.Proofs.WordRAM.Compile.CodeSizeDepth.ExprOps]))
      for g' in (← getGoals) do solveExprOps leaf g'
  | some ``ReductionDsl.Expr.add | some ``ReductionDsl.Expr.sub | some ``ReductionDsl.Expr.lt
  | some ``ReductionDsl.Expr.eqN | some ``ReductionDsl.Expr.and | some ``ReductionDsl.Expr.pair
  | some ``ReductionDsl.Expr.cons | some ``ReductionDsl.Expr.take | some ``ReductionDsl.Expr.appendL
  | some ``ReductionDsl.Expr.findB | some ``ReductionDsl.Expr.anyB | some ``ReductionDsl.Expr.mapB
  | some ``ReductionDsl.Expr.tget | some ``ReductionDsl.Expr.letE =>
      let [g1, g2] ← g.applyConst ``And.intro |
        throwError "auto_expr_ops: expected 2-conjunction"
      solveExprOps leaf g1
      solveExprOps leaf g2
  | some ``ReductionDsl.Expr.ite | some ``ReductionDsl.Expr.caseOpt
  | some ``ReductionDsl.Expr.caseSum | some ``ReductionDsl.Expr.foldrB
  | some ``ReductionDsl.Expr.tset =>
      let [g1, g23] ← g.applyConst ``And.intro |
        throwError "auto_expr_ops: expected 3-conjunction"
      let [g2, g3] ← g23.applyConst ``And.intro |
        throwError "auto_expr_ops: expected 3-conjunction tail"
      solveExprOps leaf g1
      solveExprOps leaf g2
      solveExprOps leaf g3
  | _ =>
      if eRaw.cleanupAnnotations.isAppOf ``ReductionDsl.Expr.renameM then
        setGoals [g]
        evalTactic (← `(tactic| rw [Computational.Proofs.WordRAM.Compile.Auto.AstMetric.exprOps_renameM]))
        for g' in (← getGoals) do solveExprOps leaf g'
      else
        runLeafOn g leaf

/-- Head-dispatched O(|AST|) proof-producing solver for `CompOps P c`. -/
meta partial def solveCompOps (leaf : Syntax) (g : MVarId) : TacticM Unit := do
  if ← g.isAssigned then return
  if ← g.assumptionCore then return
  let ty ← g.withContext do instantiateMVars (← g.getType)
  let ty := ty.cleanupAnnotations
  unless ty.isAppOf ``Computational.Proofs.WordRAM.Compile.CodeSizeDepth.CompOps do
    runLeafOn g leaf
    return
  let cRaw := ty.getAppArgs.back!
  if cRaw.cleanupAnnotations.isAppOf ``ReductionDsl.Comp.renameM then
    setGoals [g]
    evalTactic (← `(tactic| rw [Computational.Proofs.WordRAM.Compile.Auto.AstMetric.compOps_renameM]))
    for g' in (← getGoals) do solveCompOps leaf g'
    return
  if cRaw.cleanupAnnotations.isAppOf ``Computational.Proofs.WordRAM.Compile.ReSamp.reSampC then
    setGoals [g]
    evalTactic (← `(tactic| rw [Computational.Proofs.WordRAM.Compile.ReSamp.compOps_reSampC]))
    for g' in (← getGoals) do solveCompOps leaf g'
    return
  let c ← g.withContext do unfoldHeadToCtor cRaw
  match c.getAppFn.constName? with
  | some ``ReductionDsl.Comp.ret | some ``ReductionDsl.Comp.sample | some ``ReductionDsl.Comp.query =>
      setGoals [g]
      evalTactic (← `(tactic| dsimp only [Computational.Proofs.WordRAM.Compile.CodeSizeDepth.CompOps]))
      for g' in (← getGoals) do solveExprOps leaf g'
  | some ``ReductionDsl.Comp.bind =>
      let [g1, g2] ← g.applyConst ``And.intro |
        throwError "auto_comp_ops: expected conjunction for bind"
      solveCompOps leaf g1
      solveCompOps leaf g2
  | some ``ReductionDsl.Comp.ite | some ``ReductionDsl.Comp.caseOpt
  | some ``ReductionDsl.Comp.caseSum =>
      let [ge, g23] ← g.applyConst ``And.intro |
        throwError "auto_comp_ops: expected 3-conjunction"
      let [g1, g2] ← g23.applyConst ``And.intro |
        throwError "auto_comp_ops: expected 3-conjunction tail"
      solveExprOps leaf ge
      solveCompOps leaf g1
      solveCompOps leaf g2
  | some ``ReductionDsl.Comp.iter | some ``ReductionDsl.Comp.findM
  | some ``ReductionDsl.Comp.anyM | some ``ReductionDsl.Comp.mapM =>
      let [ge, gb] ← g.applyConst ``And.intro |
        throwError "auto_comp_ops: expected 2-conjunction for loop"
      solveExprOps leaf ge
      solveCompOps leaf gb
  | some ``ReductionDsl.Comp.consumeFirstM =>
      let [gl, g23] ← g.applyConst ``And.intro |
        throwError "auto_comp_ops: expected 3-conjunction for consumeFirstM"
      let [gp, gmk] ← g23.applyConst ``And.intro |
        throwError "auto_comp_ops: expected 3-conjunction tail"
      solveExprOps leaf gl
      solveCompOps leaf gp
      solveExprOps leaf gmk
  | some ``ReductionDsl.Comp.foldM =>
      let [gl, g23] ← g.applyConst ``And.intro |
        throwError "auto_comp_ops: expected 3-conjunction for foldM"
      let [gz, gf] ← g23.applyConst ``And.intro |
        throwError "auto_comp_ops: expected 3-conjunction tail"
      solveExprOps leaf gl
      solveExprOps leaf gz
      solveCompOps leaf gf
  | _ => runLeafOn g leaf

syntax (name := autoExprOpsTac) "auto_expr_ops " "using " tacticSeq : tactic
syntax (name := autoCompOpsTac) "auto_comp_ops " "using " tacticSeq : tactic

elab_rules : tactic
  | `(tactic| auto_expr_ops using $leaf) => do
      solveExprOps leaf.raw (← getMainGoal)
      setGoals []
  | `(tactic| auto_comp_ops using $leaf) => do
      solveCompOps leaf.raw (← getMainGoal)
      setGoals []

end Computational.Proofs.WordRAM.Compile.Auto.Tactic
