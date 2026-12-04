/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean -- shake: keep
public import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesIte -- proof-setup: allow-public-import

/-!
# Composable `DetB` & `SmallP` Proof-Producing Tactics (`Templates/AutoTemplatesTac`)

Untrusted proof automation (`std3` axioms only — zero `native_decide`, zero `bv_decide`, zero
`unsafe`). Every tactic produces ordinary kernel-checked proof terms:

* `fits_close`: shape-dispatched closer for `Fits w e` obligations.
* `det_simp [extra,*]`: straight-line evaluation simp set.
* `det_frame`: extensible `macro_rules` registry for per-invariant frame lemmas.
* `det_blk hb [defs,*] (unfolding [invs,*])?`: one-shot closer for straight-line `DetB` and
  `∃ g, DetB` goals, using `execs_noStore` / `execs_avoidReg` / `det_frame` before unfolding and
  leaving any unclosed conjuncts in order as subgoals.
* `smallP_auto` / `smallP_auto [extra,*]`: recursive proof-producing closer for `SmallP N code`,
  discharging closed sub-blocks via `smallP_of_maxFields_trans` (`decide`) and compound
  `++` / `iteCode` / loop / `::` blocks structurally with `omega`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesTac

open Lean Elab Tactic Meta

/-- Extensible registry of invariant frame closers. Add rules via:
`macro_rules | `(tactic| det_frame) => `(tactic| exact my_inv_regOnly (by assumption) (by decide))`. -/
syntax (name := detFrame) "det_frame" : tactic

/-- Straight-line evaluation simp set plus extra simp arguments. -/
syntax (name := detSimp) "det_simp" " [" Lean.Parser.Tactic.simpArg,* "]" : tactic

/-- A `simp` argument (`simpStar`, `simpErase`, or `simpLemma`) for `[$xs,*]` splices. -/
abbrev SimpArgStx :=
  TSyntax [`Lean.Parser.Tactic.simpStar, `Lean.Parser.Tactic.simpErase, `Lean.Parser.Tactic.simpLemma]

/-- Base straight-line simp lemmas used by `det_simp`. -/
meta def baseSimpArgs : MacroM (Array SimpArgStx) := do
  let ids : Array Ident := #[
    mkIdent ``Computational.Proofs.WordRAM.Compile.Prims.SafeAll,
    mkIdent ``Computational.Proofs.WordRAM.Compile.Prims.Safe,
    mkIdent ``Computational.Proofs.WordRAM.Compile.Prims.execs_cons,
    mkIdent ``Computational.Proofs.WordRAM.Compile.Prims.execs_nil,
    mkIdent ``Computational.Proofs.WordRAM.Compile.Prims.execs_queries,
    mkIdent ``Computational.Proofs.WordRAM.Compile.Prims.exec_queries,
    mkIdent ``Computational.Proofs.WordRAM.Compile.Prims.exec,
    mkIdent ``MainSecurity.RAMBinOp.eval,
    mkIdent ``Computational.Proofs.WordRAM.Compile.MacroWord.Nav.set_regs,
    mkIdent ``Computational.Proofs.WordRAM.Compile.MacroWord.Nav.set_mem,
    mkIdent ``Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore.ramData_mk_regs,
    mkIdent ``Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore.ramData_mk_mem,
    mkIdent ``List.cons_append,
    mkIdent ``List.nil_append,
    mkIdent ``Function.update_self,
    mkIdent ``Function.update_apply,
    mkIdent ``ite_true,
    mkIdent ``ite_false,
    mkIdent ``true_and,
    mkIdent ``and_true]
  ids.mapM fun i => do
    let l ← `(Lean.Parser.Tactic.simpLemma| $i:ident)
    pure ⟨l.raw⟩

macro_rules
  | `(tactic| det_simp [$args,*]) => do
    let all : Array SimpArgStx := (← baseSimpArgs) ++ args.getElems.map (⟨·.raw⟩)
    `(tactic| simp +decide only [$all,*])

/-- Add `Ne.symm h` for every hypothesis `h : a ≠ b`. -/
meta def addNeSymm (g : MVarId) : MetaM MVarId := g.withContext do
  let mut g := g
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if t.isAppOfArity ``Ne 3 then
      let pf ← mkAppM ``Ne.symm #[d.toExpr]
      let (_, g') ← (← g.assert (d.userName.appendAfter "_symm") (← inferType pf) pf).intro1P
      g := g'
  return g

/-- Split every hypothesis that is (reducibly) a conjunction. -/
meta partial def splitHypAnds (g : MVarId) : MetaM MVarId := g.withContext do
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let t ← whnfR (← instantiateMVars d.type)
    if t.isAppOfArity ``And 2 then
      let gs ← g.cases d.fvarId
      if h : gs.size = 1 then return ← splitHypAnds gs[0].mvarId
      else return g
  return g

/-- Split a (reducibly) conjunctive goal into its conjuncts, left to right. -/
meta partial def splitGoalAnds (g : MVarId) : MetaM (List MVarId) := g.withContext do
  let t ← whnfR (← instantiateMVars (← g.getType))
  if t.isAppOfArity ``And 2 then
    let a := t.getArg! 0
    let b := t.getArg! 1
    let ga ← mkFreshExprSyntheticOpaqueMVar a
    let gb ← mkFreshExprSyntheticOpaqueMVar b
    g.assign (mkApp4 (mkConst ``And.intro) a b ga gb)
    return (← splitGoalAnds ga.mvarId!) ++ (← splitGoalAnds gb.mvarId!)
  else if t.isConstOf ``True then
    g.assign (mkConst ``True.intro); return []
  else return [g]

/-- Run `tac` on `g`; `true` iff it closed `g` without logging errors or introducing `sorry`. -/
meta def tryClose (g : MVarId) (tac : TSyntax `tactic) : TacticM Bool := do
  let s ← saveState
  let nErr := (← Core.getMessageLog).toList.filter (·.severity == .error) |>.length
  try
    let gs ← withoutRecover <| Term.withoutErrToSorry <| Tactic.run g (evalTactic tac)
    let pf ← instantiateMVars (mkMVar g)
    let nErr' := (← Core.getMessageLog).toList.filter (·.severity == .error) |>.length
    if gs.isEmpty && !pf.hasSorry && nErr' == nErr then return true
    s.restore; return false
  catch _ => s.restore; return false

/-- `fits_close`: close `Fits w e` from `64 ≤ w` / `k ≤ w` (`fits64` / `fitsPow` + `decide`/`omega`)
or from any hypothesis `Fits w b` (`fits_mono` + `omega` / `div_le_self` / `shiftRight_le` / `sub_le`). -/
syntax (name := fitsClose) "fits_close" : tactic

@[tactic fitsClose] meta def evalFitsClose : Tactic := fun _ => do
  let g ← getMainGoal
  g.withContext do
    if ← tryClose g (← `(tactic| assumption)) then replaceMainGoal []; return
    let tacs : List (TSyntax `tactic) := [
      ← `(tactic| exact Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore.fits64
            (by assumption) (by decide)),
      ← `(tactic| exact Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore.fits64
            (by assumption) (by omega)),
      ← `(tactic| exact Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore.fitsPow
            (by assumption) (by decide)),
      ← `(tactic| exact Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore.fitsPow
            (by assumption) (by omega)),
      ← `(tactic| exact Computational.Proofs.WordRAM.Compile.MacroWord.Nav.fits_mono
            Nat.lt_two_pow_self (by omega)),
      ← `(tactic| exact Computational.Proofs.WordRAM.Compile.MacroWord.Nav.fits_mono
            Nat.lt_two_pow_self (Nat.sub_le _ _)),
      ← `(tactic| exact Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos)]
    for t in tacs do
      if ← tryClose g t then replaceMainGoal []; return
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      let ty ← whnfR (← instantiateMVars d.type)
      if ty.isAppOfArity ``MainSecurity.Fits 2 then
        let h ← Term.exprToSyntax d.toExpr
        let hTacs : List (TSyntax `tactic) := [
          ← `(tactic| exact Computational.Proofs.WordRAM.Compile.MacroWord.Nav.fits_mono $h (by omega)),
          ← `(tactic| exact Computational.Proofs.WordRAM.Compile.MacroWord.Nav.fits_mono $h (Nat.div_le_self _ _)),
          ← `(tactic| exact Computational.Proofs.WordRAM.Compile.MacroWord.Nav.fits_mono $h (Nat.shiftRight_le _ _)),
          ← `(tactic| exact Computational.Proofs.WordRAM.Compile.MacroWord.Nav.fits_mono $h (Nat.sub_le _ _))]
        for t in hTacs do
          if ← tryClose g t then replaceMainGoal []; return
    throwError "fits_close: could not close{indentExpr (← g.getType)}"

/-- Try closing `(execs is c).data.mem = c.data.mem` via `execs_noStore` (`decide`),
or `(execs is c).data.regs r = v` via `execs_avoidReg` (`decide`). -/
meta def tryFastFrame (g : MVarId) : TacticM Bool := g.withContext do
  let t ← whnfR (← instantiateMVars (← g.getType))
  unless t.isAppOfArity ``Eq 3 do return false
  let lhs := t.getArg! 1
  let rhs := t.getArg! 2
  -- Memory untouched: `(execs is c).data.mem = c.data.mem` or `= m` (via `h : c.data.mem = m`)
  if lhs.isAppOf ``MainSecurity.RAMData.mem then
    if ← tryClose g (← `(tactic|
        exact Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore.execs_noStore _ _ (by first | rfl | decide))) then
      return true
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      let dt ← instantiateMVars d.type
      if dt.isAppOfArity ``Eq 3 && (dt.getArg! 1).isAppOf ``MainSecurity.RAMData.mem then
        let h ← Term.exprToSyntax d.toExpr
        if ← tryClose g (← `(tactic|
            exact (Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore.execs_noStore _ _ (by first | rfl | decide)).trans $h)) then
          return true
  -- Register untouched: `(execs is c).data.regs r = c.data.regs r` or `= v` (via `h : c.data.regs r = v`)
  if lhs.isApp && (lhs.getAppFn).isConstOf ``MainSecurity.RAMData.regs then
    if ← tryClose g (← `(tactic|
        exact Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore.execs_avoidReg _ _ _ (by first | rfl | decide))) then
      return true
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      let dt ← instantiateMVars d.type
      if dt.isAppOfArity ``Eq 3 && (dt.getArg! 2) == rhs then
        let h ← Term.exprToSyntax d.toExpr
        if ← tryClose g (← `(tactic|
            exact (Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore.execs_avoidReg _ _ _ (by first | rfl | decide)).trans $h)) then
          return true
  return false

/-- Shape-dispatched conjunct closer for straight-line `DetB` obligations.
Runs `det_simp` at most ONCE per conjunct and discharges `if`/`Function.update` guards linearly
via `if_neg`/`if_pos` (never exponential `split_ifs`). -/
meta def closeConjuncts (gs : List MVarId) (simpArgs : Array SimpArgStx) : TacticM (List MVarId) := do
  let fitsC ← `(tactic| fits_close)
  let asmC ← `(tactic| assumption)
  let bareOmegaC ← `(tactic| omega)
  let qC ← `(tactic| (simp only [Computational.Proofs.WordRAM.Compile.Prims.execs_queries,
    Computational.Proofs.WordRAM.Compile.Prims.exec_queries]; first | assumption | rfl))
  let unifiedC ← `(tactic|
    ((try det_simp [$simpArgs,*]);
     (try simp (discharger := first | assumption | omega) only [ite_eq_right]);
     (try simp (discharger := first | assumption | omega) only [ite_eq_left]);
     (try simp (discharger := first | assumption | omega) only [Function.update_of_ne]);
     (try simp only [Function.update_self]);
     first | done | assumption | with_reducible rfl | omega |
       (simp (discharger := first | assumption | omega) only [*]; done)))
  let forallC ← `(tactic|
    (intros;
     (try det_simp [$simpArgs,*]);
     (try simp (discharger := first | assumption | omega) only [ite_eq_right]);
     (try simp (discharger := first | assumption | omega) only [ite_eq_left]);
     (try simp (discharger := first | assumption | omega) only [Function.update_of_ne]);
     (try simp only [Function.update_self]);
     first | done | assumption | with_reducible rfl | omega |
       (simp (discharger := first | assumption | omega) only [*]; done)))
  let mut rest := []
  for g in gs do
    let t ← g.withContext do whnfR (← instantiateMVars (← g.getType))
    if t.isAppOfArity ``MainSecurity.Fits 2 then
      if ← tryClose g fitsC then continue
      rest := rest ++ [g]
    else if t.isForall then
      if ← tryClose g asmC then continue
      if ← tryClose g forallC then continue
      rest := rest ++ [g]
    else
      if ← tryClose g asmC then continue
      if ← tryClose g qC then continue
      if ← tryClose g bareOmegaC then continue
      if ← tryFastFrame g then continue
      if ← tryClose g unifiedC then continue
      rest := rest ++ [g]
  return rest

/-- `det_blk hb [d₁, …]`: closes straight-line `DetB` or `∃ g, DetB` goals, leaving unclosed
conjuncts as subgoals in order (safety, post, time). -/
syntax (name := detBlk) "det_blk " term:max " [" term,* "]" : tactic

/-- `det_blk hb [d₁, …] unfolding [I₁, …]`: tries `det_frame` on folded `Iⱼ` conjuncts first, then
unfolds `Iⱼ` and runs `det_blk`. -/
syntax (name := detBlkU) "det_blk " term:max " [" term,* "]" " unfolding" " [" ident,* "]" : tactic

/-- Core implementation of `det_blk`. -/
meta def runDetBlk (hb : Term) (terms : Array Term) (unf : Array Ident) : TacticM Unit := do
  -- Handle `∃ g, DetB ...` transparently in a single `refine`.
  let g0 ← getMainGoal
  let t0 ← g0.withContext do whnfR (← instantiateMVars (← g0.getType))
  let isEx := t0.isAppOfArity ``Exists 2
  let mut simpArgs : Array SimpArgStx := #[]
  let mut defOnlyArgs : Array SimpArgStx := #[]
  for t in terms do
    let l ← `(Lean.Parser.Tactic.simpLemma| $t:term)
    simpArgs := simpArgs.push ⟨l.raw⟩
    defOnlyArgs := defOnlyArgs.push ⟨l.raw⟩
  for nm in #[``List.length_append, ``List.length_cons, ``List.length_nil] do
    let id := mkIdent nm
    let l ← `(Lean.Parser.Tactic.simpLemma| $id:ident)
    defOnlyArgs := defOnlyArgs.push ⟨l.raw⟩
  simpArgs := simpArgs.push ⟨(← `(Lean.Parser.Tactic.simpStar| *)).raw⟩
  if isEx then
    evalTactic (← `(tactic|
      refine ⟨_, (Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore.detStraightLen
        _ _ _ $hb (by first | rfl | (simp only [$defOnlyArgs,*]; try omega) | (simp [$defOnlyArgs,*]; try omega))).mono'
        (fun c hc => ?_) (fun c _ hc _ => ?_) ?_⟩))
  else
    evalTactic (← `(tactic|
      refine (Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore.detStraightLen
        _ _ _ $hb (by first | rfl | (simp only [$defOnlyArgs,*]; try omega) | (simp [$defOnlyArgs,*]; try omega))).mono'
        (fun c hc => ?_) (fun c _ hc _ => ?_) ?_))
  let [gS, gP, gT] ← getGoals | throwError "det_blk: unexpected goal shape"
  let unfoldAll (g : MVarId) : TacticM MVarId := do
    if unf.isEmpty then return g
    let unfArgs : Array SimpArgStx ← unf.mapM fun i => do
      pure ⟨(← `(Lean.Parser.Tactic.simpLemma| $i:ident)).raw⟩
    let s ← saveState
    try
      match ← withoutRecover <| Term.withoutErrToSorry <|
          Tactic.run g (evalTactic (← `(tactic| simp only [$unfArgs,*] at *))) with
      | [g'] => return g'
      | _ => s.restore; return g
    catch _ => s.restore; return g
  let gS ← unfoldAll (← splitHypAnds gS)
  let gP ← splitHypAnds gP
  let frameC ← `(tactic| det_frame)
  let unfNames ← unf.mapM fun i => resolveGlobalConstNoOverload i
  let mut gPs : List MVarId := []
  for g in ← splitGoalAnds gP do
    let hd := (← instantiateMVars (← g.getType)).getAppFn
    let tryFrame := hd.isConst && unfNames.contains hd.constName!
    unless ← (if tryFrame then tryClose g frameC else pure false) do
      let g ← unfoldAll g
      let g ← addNeSymm (← splitHypAnds g)
      gPs := gPs ++ (← splitGoalAnds g)
  let gS ← addNeSymm (← splitHypAnds gS)
  let restS ← do
    let s ← saveState
    try
      let gs ← withoutRecover <| Term.withoutErrToSorry <|
        Tactic.run gS (evalTactic (← `(tactic| det_simp [$simpArgs,*])))
      let mut acc : List MVarId := []
      for g in gs do acc := acc ++ (← splitGoalAnds g)
      closeConjuncts acc simpArgs
    catch _ => s.restore; pure [gS]
  let restP ← closeConjuncts gPs simpArgs
  let restT ← do
    if ← tryClose gT (← `(tactic| first | exact le_rfl | omega)) then pure []
    else pure [gT]
  setGoals (restS ++ restP ++ restT)

elab_rules : tactic
  | `(tactic| det_blk $hb [$ts,*]) => runDetBlk hb ts.getElems #[]
  | `(tactic| det_blk $hb [$ts,*] unfolding [$us,*]) => runDetBlk hb ts.getElems us.getElems

/-! ## `smallP_auto`: Proof-Producing Recursive `SmallP N` Closer -/

/-- Try closing a `SmallP N e` goal where `e` has no free variables using `maxFields` + `decide`. -/
meta def tryCloseClosedSmallP (g : MVarId) (nExpr : Expr) : TacticM Bool := g.withContext do
  -- First try direct `decide` if `N` is also closed.
  if !nExpr.hasFVar then
    if ← tryClose g (← `(tactic|
        exact Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore.smallP_of_maxFields_le
          (by decide))) then
      return true
  -- Try `h : K ≤ N` in context where `K` is closed (e.g. `hN : 912 ≤ N`, `hN : 64 ≤ N`).
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let dt ← instantiateMVars d.type
    if dt.isAppOfArity ``LE.le 4 then
      let lhs := dt.getArg! 2
      let rhs := dt.getArg! 3
      if rhs == nExpr && !lhs.hasFVar then
        let h ← Term.exprToSyntax d.toExpr
        if ← tryClose g (← `(tactic|
            exact Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore.smallP_of_maxFields_trans
              (by decide) $h)) then
          return true
  return false

/-- Reduce any `Nat`-typed template constants (like `sTmp0`, `sRes`) inside an expression without
unfolding list-valued code builders or reducing `Nat` numerals / `List.length`. -/
meta def unfoldTemplateNatConsts (e : Expr) : MetaM Expr := do
  Meta.transform e fun sub => do
    if let .const c _ := sub then
      if c.toString.startsWith "Computational.Proofs.WordRAM.Compile.Templates." then
        if (← inferType sub).isConstOf ``Nat then
          if let some v ← unfoldDefinition? sub then
            if !v.hasFVar then
              return .continue v
    return .continue sub

/-- Collect `<c>_length` lemma names for list-valued code definitions appearing in a list spine
(`++`, `::` tail, `iteCode` arms) without descending into individual `RAMInstr` elements. -/
meta partial def collectLengthLemmas (env : Environment) (e : Expr)
    (acc : Array Name := #[]) : Array Name :=
  if e.isAppOfArity ``List.nil 1 then acc
  else if e.isAppOfArity ``List.cons 3 then
    collectLengthLemmas env (e.getArg! 2) acc
  else if e.isAppOfArity ``HAppend.hAppend 6 then
    let acc := collectLengthLemmas env (e.getArg! 4) acc
    collectLengthLemmas env (e.getArg! 5) acc
  else if e.isAppOfArity ``Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble.iteCode 4 then
    let acc :=
      let nm := ``Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble.iteCode_length
      if acc.contains nm then acc else acc.push nm
    let acc := collectLengthLemmas env (e.getArg! 1) acc
    collectLengthLemmas env (e.getArg! 2) acc
  else if let .const c _ := e.getAppFn then
    let lenNm := c.appendAfter "_length"
    if env.contains lenNm && !acc.contains lenNm then acc.push lenNm else acc
  else acc

/-- Collect `<c>_length` lemmas for any `List.length xs` subexpression inside a `Nat` expression. -/
meta partial def collectNatLengthLemmas (env : Environment) (e : Expr)
    (acc : Array Name := #[]) : Array Name :=
  if e.isAppOfArity ``List.length 2 then
    collectLengthLemmas env (e.getArg! 1) acc
  else match e with
    | .app f a => collectNatLengthLemmas env a (collectNatLengthLemmas env f acc)
    | .letE _ _ v b _ => collectNatLengthLemmas env b (collectNatLengthLemmas env v acc)
    | _ => acc

/-- Build `simp only` argument list for length rewriting. -/
meta def mkLenSimpArgs (names : Array Name) (extra : Array SimpArgStx) :
    MacroM (Array SimpArgStx) := do
  let mut out : Array SimpArgStx := #[]
  for nm in #[``List.length_append, ``List.length_cons, ``List.length_nil] ++ names do
    let id := mkIdent nm
    let l ← `(Lean.Parser.Tactic.simpLemma| $id:ident)
    out := out.push ⟨l.raw⟩
  return out ++ extra

/-- Direct MetaM closer for a single `SmallF N i` goal (instant for `True` instructions without
reducing `Nat`; unfolds template `Nat` slot constants and runs `omega` without global `simp`). -/
meta def closeSmallF (g : MVarId) (nExpr hd : Expr) (lenSimpArgs : Array SimpArgStx) : TacticM Bool :=
  g.withContext do
    let fn := hd.getAppFn
    if let .const c _ := fn then
      if c == ``MainSecurity.RAMInstr.copy || c == ``MainSecurity.RAMInstr.bin ||
         c == ``MainSecurity.RAMInstr.load || c == ``MainSecurity.RAMInstr.store ||
         c == ``MainSecurity.RAMInstr.rand || c == ``MainSecurity.RAMInstr.query ||
         c == ``MainSecurity.RAMInstr.halt then
        g.assign (mkConst ``True.intro)
        return true
      let valOpt? : Option Expr :=
        if c == ``MainSecurity.RAMInstr.const && hd.getAppNumArgs == 3 then some (hd.getArg! 2)
        else if c == ``MainSecurity.RAMInstr.jump && hd.getAppNumArgs == 2 then some (hd.getArg! 1)
        else if c == ``MainSecurity.RAMInstr.branch && hd.getAppNumArgs == 3 then some (hd.getArg! 2)
        else if c == ``MainSecurity.RAMInstr.macro && hd.getAppNumArgs == 6 then some (hd.getArg! 1)
        else none
      if let some v := valOpt? then
        let v' ← unfoldTemplateNatConsts v
        let leTy ← mkAppM ``LE.le #[v', nExpr]
        let g' ← g.replaceTargetDefEq leTy
        if ← tryClose g' (← `(tactic| assumption)) then return true
        if ← tryClose g' (← `(tactic| omega)) then return true
        let autoLen := collectNatLengthLemmas (← getEnv) v'
        let allLen ← liftMacroM <| mkLenSimpArgs autoLen lenSimpArgs
        if ← tryClose g' (← `(tactic| (simp only [$allLen,*]; omega))) then return true
        if ← tryClose g' (← `(tactic| (simp [$lenSimpArgs,*]; omega))) then return true
        return false
    if ← tryClose g (← `(tactic| assumption)) then return true
    if ← tryClose g (← `(tactic| (simp only [Computational.Proofs.WordRAM.Compile.CodeSizeCompile.SmallF]; omega))) then
      return true
    if ← tryClose g (← `(tactic| (simp [Computational.Proofs.WordRAM.Compile.CodeSizeCompile.SmallF, $lenSimpArgs,*]; omega))) then
      return true
    return false

/-- Unfold the head constant of `e` (if it is a definition in `Compile.Templates.*` or in `extra`)
or zeta-reduce if `e` is a `let`-expression or `let`-bound local variable. -/
meta def unfoldHeadOnce (e : Expr) (extraNames : Array Name) : MetaM (Option Expr) := do
  if e.isLet then
    return some (e.letBody!.instantiate1 e.letValue!)
  let fn := e.getAppFn
  if fn.isFVar then
    let ldecl ← fn.fvarId!.getDecl
    if let some val := ldecl.value? then
      return some (val.beta e.getAppArgs)
    return none
  if let .const c _ := fn then
    if c == ``Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble.iteCode then
      return none
    let isTemplateDef :=
      extraNames.contains c ||
      (c.toString.startsWith "Computational.Proofs.WordRAM.Compile.Templates.")
    if isTemplateDef then
      if let some e' ← unfoldDefinition? e then
        return some e'
  return none

/-- Strip outer `∀` binders without allocating metavariables. -/
meta def stripForallBody : Expr → Expr
  | .forallE _ _ b _ => stripForallBody b
  | e => e

/-- Try applying a named or local `SmallP` lemma whose conclusion matches head `hd`. -/
meta def tryApplySmallPLemma (g : MVarId) (hd : Expr) (lemTy : Expr) (lemStx : Term)
    (lenSimpArgs : Array SimpArgStx) : TacticM Bool := g.withContext do
  let body := stripForallBody lemTy
  unless body.isAppOfArity ``Computational.Proofs.WordRAM.Compile.CodeSizeCompile.SmallP 2 &&
         (body.getArg! 1).getAppFn == hd do
    return false
  tryClose g (← `(tactic|
    (apply $lemStx <;> first | assumption | decide | omega |
      (simp only [List.length_append, List.length_cons, List.length_nil, $lenSimpArgs,*]; omega) |
      (simp [$lenSimpArgs,*]; omega))))

/-- Flat worklist `SmallP N e` solver (O(1) Meta stack depth, direct `And.intro` / `True.intro`
proof construction for speed). -/
meta def solveSmallP (fuel : Nat) (g0 : MVarId) (extraNames : Array Name)
    (lenSimpArgs : Array SimpArgStx) : TacticM (List MVarId) := do
  let env ← getEnv
  let mut work : List MVarId := [g0]
  let mut rem : List MVarId := []
  let mut steps := 0
  while !work.isEmpty && steps < fuel do
    steps := steps + 1
    let g := work.head!
    work := work.tail!
    let done ← g.withContext do
      let t ← whnfR (← instantiateMVars (← g.getType))
      unless t.isAppOfArity ``Computational.Proofs.WordRAM.Compile.CodeSizeCompile.SmallP 2 do
        return (false, ([] : List MVarId))
      let nExpr := t.getArg! 0
      let e := t.getArg! 1
      -- 1. Empty list
      if e.isAppOfArity ``List.nil 1 then
        g.assign (mkConst ``True.intro)
        return (true, [])
      -- 2. Append `a ++ b` (direct proof term, no tactic overhead)
      if e.isAppOfArity ``HAppend.hAppend 6 then
        let a := e.getArg! 4
        let b := e.getArg! 5
        let ta := mkApp2 (mkConst ``Computational.Proofs.WordRAM.Compile.CodeSizeCompile.SmallP) nExpr a
        let tb := mkApp2 (mkConst ``Computational.Proofs.WordRAM.Compile.CodeSizeCompile.SmallP) nExpr b
        let ga ← mkFreshExprSyntheticOpaqueMVar ta
        let gb ← mkFreshExprSyntheticOpaqueMVar tb
        let pf := mkApp3 (mkConst ``Iff.mpr)
          (mkApp2 (mkConst ``Computational.Proofs.WordRAM.Compile.CodeSizeCompile.SmallP) nExpr e)
          (mkApp2 (mkConst ``And) ta tb)
          (mkApp3 (mkConst ``Computational.Proofs.WordRAM.Compile.CodeSizeCompile.smallP_append) nExpr a b)
        g.assign (mkApp pf (mkApp4 (mkConst ``And.intro) ta tb ga gb))
        return (true, [ga.mvarId!, gb.mvarId!])
      -- 3. `iteCode cnd eb tb o` (auto-collect `<c>_length` lemmas to avoid global `simp`)
      if e.isAppOfArity ``Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble.iteCode 4 then
        let autoLen := collectLengthLemmas env (e.getArg! 2) (collectLengthLemmas env (e.getArg! 1))
        let allLen ← liftMacroM <| mkLenSimpArgs autoLen lenSimpArgs
        let s ← saveState
        try
          let gs ← withoutRecover <| Term.withoutErrToSorry <| Tactic.run g (evalTactic (← `(tactic|
            refine Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesIte.smallP_iteCode
              _ _ _ _ ?_ ?_ (by first | omega | (simp only [$allLen,*]; omega) | (simp [$lenSimpArgs,*]; try omega)))))
          return (true, gs)
        catch _ => s.restore
      -- 4. `i :: is` (direct `And.intro` + instant `closeSmallF`)
      if e.isAppOfArity ``List.cons 3 then
        let hd := e.getArg! 1
        let tl := e.getArg! 2
        let th := mkApp2 (mkConst ``Computational.Proofs.WordRAM.Compile.CodeSizeCompile.SmallF) nExpr hd
        let tt := mkApp2 (mkConst ``Computational.Proofs.WordRAM.Compile.CodeSizeCompile.SmallP) nExpr tl
        let gh ← mkFreshExprSyntheticOpaqueMVar th
        let gt ← mkFreshExprSyntheticOpaqueMVar tt
        g.assign (mkApp4 (mkConst ``And.intro) th tt gh gt)
        let okH ← closeSmallF gh.mvarId! nExpr hd lenSimpArgs
        if okH then
          return (true, [gt.mvarId!])
        else
          return (true, [gh.mvarId!, gt.mvarId!])
      -- 4b. Local or explicit `SmallP` hypothesis/lemma syntactically matching head `hd`
      -- (never run bare `assumption`, which would unfold `SmallP` against `LE.le` hyps!)
      let hd := e.getAppFn
      for d in (← getLCtx) do
        if d.isImplementationDetail then continue
        if ← tryApplySmallPLemma g hd d.type (← Term.exprToSyntax d.toExpr) lenSimpArgs then
          return (true, [])
      for nm in extraNames do
        if let some info := env.find? nm then
          if ← tryApplySmallPLemma g hd info.type (mkIdent nm) lenSimpArgs then
            return (true, [])
      -- 5. Unfold template `def` or `let`-binding one step (using `maxFields` fast path for closed
      -- leaf definitions that unfold directly to a `List.cons` instruction literal).
      -- Assign directly without `Meta.isDefEq` so `MetaM` does not reduce `@[reducible]` `++`
      -- spines before unfolding the higher-height template `def` (kernel delta unfolds `e` first).
      if let some e' ← unfoldHeadOnce e extraNames then
        if !e.hasFVar && e'.isAppOfArity ``List.cons 3 then
          if ← tryCloseClosedSmallP g nExpr then return (true, [])
        let newTy := mkApp2 (mkConst ``Computational.Proofs.WordRAM.Compile.CodeSizeCompile.SmallP) nExpr e'
        let g' ← mkFreshExprSyntheticOpaqueMVar newTy
        g.assign g'
        return (true, [g'.mvarId!])
      -- 6. Closed fallback via `maxFields` + `decide`
      if !e.hasFVar then
        if ← tryCloseClosedSmallP g nExpr then return (true, [])
      -- 7. Simp fallback
      if ← tryClose g (← `(tactic|
          (simp only [Computational.Proofs.WordRAM.Compile.CodeSizeCompile.SmallP,
            Computational.Proofs.WordRAM.Compile.CodeSizeCompile.SmallF,
            List.cons_append, List.nil_append, true_and, and_true]; try omega))) then
        return (true, [])
      return (false, [])
    if done.1 then
      work := done.2 ++ work
    else
      rem := rem ++ [g]
  return rem ++ work

/-- `smallP_auto` / `smallP_auto [extra,*]`: recursively closes `SmallP N code` goals. -/
syntax (name := smallPAuto) "smallP_auto" : tactic
syntax (name := smallPAutoArgs) "smallP_auto" " [" ident,* "]" : tactic

meta def runSmallPAuto (ids : Array Ident) : TacticM Unit := do
  let mut names : Array Name := #[]
  let mut simpArgs : Array SimpArgStx := #[]
  for i in ids do
    let l ← `(Lean.Parser.Tactic.simpLemma| $i:ident)
    simpArgs := simpArgs.push ⟨l.raw⟩
    try
      let n ← resolveGlobalConstNoOverload i
      names := names.push n
    catch _ => pure ()
  let g ← getMainGoal
  let rem ← solveSmallP 20000 g names simpArgs
  setGoals rem

elab_rules : tactic
  | `(tactic| smallP_auto) => runSmallPAuto #[]
  | `(tactic| smallP_auto [$ids,*]) => runSmallPAuto ids.getElems

end Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesTac
