/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean -- shake: keep
public import Computational.Proofs.WordRAM.Compile.AutoCodec.Micro -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.AutoCodec.Ite -- proof-setup: allow-public-import

/-!
# Proof-Producing `MetaM` Tactics for `AutoCodec` (`AutoCodec/Tactic`)

Untrusted proof automation (`std3` axioms only — zero `native_decide`, zero `bv_decide`, zero
`unsafe`, zero `maxHeartbeats 0`). Every tactic constructs ordinary kernel-checked proof terms:

* `fits_close`: shape-dispatched closer for `Fits w e` obligations.
* `mem_upd_simp` / `mem_upd_simp [extra,*]`: linear `Function.update`/`ite`/`omega` closer.
* `det_simp [extra,*]`: straight-line evaluation simp set.
* `det_frame`: extensible `macro_rules` registry for per-invariant frame lemmas.
* `det_blk hb [defs,*] (unfolding [invs,*])?`: one-shot closer for straight-line `DetB`,
  `∃ g, DetB`, and `DetAt` goals.
* `det_intro` / `det_step` / `det_step_end` / `det_straight_step` / `det_straight_end` /
  `det_split` / `det_ite_*` / `det_done`: continuation-style WP `DetAt` sequencer eliminating
  intermediate `Mid` predicates and `detLiftEx`/`detSeqEx` chains.
* `smallP_auto` / `smallP_auto [extra,*]`: flat-worklist recursive `SmallP N` closer.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.AutoCodec.Tactic

open Lean Elab Tactic Meta

/-- Extensible registry of invariant frame closers. Register rules with:
`macro_rules | `(tactic| det_frame) => `(tactic| exact my_inv_regOnly (by assumption) (by decide))`. -/
syntax (name := detFrame) "det_frame" : tactic

/-- Straight-line evaluation simp set plus extra simp arguments. -/
syntax (name := detSimp) "det_simp" " [" Lean.Parser.Tactic.simpArg,* "]" : tactic

/-- Linear `Function.update` / `ite` / `omega` closer. -/
syntax (name := memUpdSimp) "mem_upd_simp" : tactic
syntax (name := memUpdSimpArgs) "mem_upd_simp" " [" Lean.Parser.Tactic.simpArg,* "]" : tactic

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
    mkIdent ``Computational.Proofs.WordRAM.RamLib.Instr.goto,
    mkIdent ``MainSecurity.RAMBinOp.eval,
    mkIdent ``Computational.Proofs.WordRAM.Compile.MacroWord.Nav.set_regs,
    mkIdent ``Computational.Proofs.WordRAM.Compile.MacroWord.Nav.set_mem,
    mkIdent ``Computational.Proofs.WordRAM.Compile.AutoCodec.Micro.ramData_mk_regs,
    mkIdent ``Computational.Proofs.WordRAM.Compile.AutoCodec.Micro.ramData_mk_mem,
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
  | `(tactic| mem_upd_simp) =>
    `(tactic| (
      simp (discharger := first | assumption | omega) only
        [Function.update_of_ne, Function.update_self, ite_eq_right, ite_eq_left]
      try assumption))
  | `(tactic| mem_upd_simp [$args,*]) => do
    let base : Array Ident := #[
      mkIdent ``Function.update_of_ne, mkIdent ``Function.update_self,
      mkIdent ``ite_eq_right, mkIdent ``ite_eq_left]
    let baseStx ← base.mapM fun i => do
      let l ← `(Lean.Parser.Tactic.simpLemma| $i:ident)
      pure (⟨l.raw⟩ : SimpArgStx)
    let all : Array SimpArgStx := baseStx ++ args.getElems.map (⟨·.raw⟩)
    `(tactic| (
      simp (discharger := first | assumption | omega) only [$all,*]
      try assumption))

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

/-- `fits_close`: shape-dispatched closer for `Fits w e` obligations. -/
syntax (name := fitsClose) "fits_close" : tactic

@[tactic fitsClose] meta def evalFitsClose : Tactic := fun _ => do
  let g ← getMainGoal
  g.withContext do
    if ← tryClose g (← `(tactic| assumption)) then replaceMainGoal []; return
    let tacs : List (TSyntax `tactic) := [
      ← `(tactic| exact Computational.Proofs.WordRAM.Compile.AutoCodec.Micro.fits64
            (by assumption) (by decide)),
      ← `(tactic| exact Computational.Proofs.WordRAM.Compile.AutoCodec.Micro.fits64
            (by assumption) (by omega)),
      ← `(tactic| exact Computational.Proofs.WordRAM.Compile.AutoCodec.Micro.fitsPow
            (by assumption) (by decide)),
      ← `(tactic| exact Computational.Proofs.WordRAM.Compile.AutoCodec.Micro.fitsPow
            (by assumption) (by omega)),
      ← `(tactic| exact Computational.Proofs.WordRAM.Compile.MacroWord.Nav.fits_mono
            Nat.lt_two_pow_self (by omega)),
      ← `(tactic| exact Computational.Proofs.WordRAM.Compile.MacroWord.Nav.fits_mono
            Nat.lt_two_pow_self (Nat.sub_le _ _)),
      ← `(tactic| exact Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos),
      ← `(tactic| exact Computational.Proofs.WordRAM.Compile.AutoCodec.Micro.fits64
            (by assumption) (Nat.mod_lt _ (by decide))),
      ← `(tactic| exact Computational.Proofs.WordRAM.Compile.AutoCodec.Micro.fits64
            (by assumption) (lt_of_le_of_lt Nat.and_le_right (by decide)))]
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
          ← `(tactic| exact Computational.Proofs.WordRAM.Compile.MacroWord.Nav.fits_mono $h (Nat.sub_le _ _)),
          ← `(tactic| exact Computational.Proofs.WordRAM.Compile.MacroWord.Nav.fits_mono $h (le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)))]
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
  if lhs.isAppOf ``MainSecurity.RAMData.mem then
    if ← tryClose g (← `(tactic|
        exact Computational.Proofs.WordRAM.Compile.AutoCodec.Micro.execs_noStore _ _ (by first | rfl | decide))) then
      return true
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      let dt ← instantiateMVars d.type
      if dt.isAppOfArity ``Eq 3 && (dt.getArg! 1).isAppOf ``MainSecurity.RAMData.mem then
        let h ← Term.exprToSyntax d.toExpr
        if ← tryClose g (← `(tactic|
            exact (Computational.Proofs.WordRAM.Compile.AutoCodec.Micro.execs_noStore _ _ (by first | rfl | decide)).trans $h)) then
          return true
  if lhs.isApp && (lhs.getAppFn).isConstOf ``MainSecurity.RAMData.regs then
    if ← tryClose g (← `(tactic|
        exact Computational.Proofs.WordRAM.Compile.AutoCodec.Micro.execs_avoidReg _ _ _ (by first | rfl | decide))) then
      return true
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      let dt ← instantiateMVars d.type
      if dt.isAppOfArity ``Eq 3 && (dt.getArg! 2) == rhs then
        let h ← Term.exprToSyntax d.toExpr
        if ← tryClose g (← `(tactic|
            exact (Computational.Proofs.WordRAM.Compile.AutoCodec.Micro.execs_avoidReg _ _ _ (by first | rfl | decide)).trans $h)) then
          return true
  return false

/-- Shape-dispatched conjunct closer for straight-line `DetB`/`DetAt` obligations. -/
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
syntax (name := detBlkU) "det_blk " term:max " [" term,* "]" " unfolding" " [" ident,* "]" : tactic

meta def runDetBlk (hb : Term) (terms : Array Term) (unf : Array Ident) : TacticM Unit := do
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
      refine ⟨_, (Computational.Proofs.WordRAM.Compile.AutoCodec.Micro.detStraightLen
        _ _ _ $hb (by first | rfl | (simp only [$defOnlyArgs,*]; try omega) | (simp [$defOnlyArgs,*]; try omega))).mono'
        (fun c hc => ?_) (fun c _ hc _ => ?_) ?_⟩))
  else
    evalTactic (← `(tactic|
      refine (Computational.Proofs.WordRAM.Compile.AutoCodec.Micro.detStraightLen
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

/-! ## WP Continuation Sequencer Tactics (`det_intro`, `det_step`, `det_straight_step`, `det_done`) -/

/-- Enter `DetAt` WP mode on `∃ g, DetB ...`, optionally naming the initial config and precondition. -/
syntax (name := detIntro) "det_intro" : tactic
syntax (name := detIntroNamed) "det_intro " ident rcasesPat : tactic

elab_rules : tactic
  | `(tactic| det_intro) => do
    evalTactic (← `(tactic|
      refine Computational.Proofs.WordRAM.Compile.AutoCodec.Micro.detAt_intro (fun c hc => ?_)))
    let g ← getMainGoal
    let g' ← splitHypAnds g
    replaceMainGoal [g']
  | `(tactic| det_intro $c $pat) => do
    evalTactic (← `(tactic|
      (refine Computational.Proofs.WordRAM.Compile.AutoCodec.Micro.detAt_intro (fun $c _hPre => ?_);
       rcases _hPre with $pat)))

/-- Advance a `DetB` or `∃ g, DetB` sub-lemma on a `DetAt` goal (prefix or terminal),
optionally naming the post-state (`as c1`) and/or destructuring the postcondition (`=> pat`). -/
syntax (name := detStep) "det_step " term : tactic
syntax (name := detStepPat) "det_step " term " => " rcasesPat : tactic
syntax (name := detStepAsPat) "det_step " term " as " ident " => " rcasesPat : tactic
syntax (name := detStepEnd) "det_step_end " term : tactic
syntax (name := detStepEndPat) "det_step_end " term " => " rcasesPat : tactic
syntax (name := detStepEndAsPat) "det_step_end " term " as " ident " => " rcasesPat : tactic

meta def runDetStep (hTerm : Term) (isEnd : Bool) (cId? : Option Ident)
    (pat? : Option (TSyntax `rcasesPat)) : TacticM Unit := do
  let g0 ← getMainGoal
  let hExpr ← g0.withContext do Term.elabTerm hTerm none
  let hTy ← g0.withContext do whnfR (← instantiateMVars (← inferType hExpr))
  let isEx := hTy.isAppOfArity ``Exists 2
  let cIdent : Ident := cId?.getD (mkIdent `_cStep)
  if isEnd then
    if isEx then
      evalTactic (← `(tactic|
        refine Computational.Proofs.WordRAM.Compile.AutoCodec.Micro.detAt_step_end
          $hTerm ?_ (fun $cIdent _hStep => ?_)
          (by first | omega | (simp +zetaDelta only [List.length_append, List.length_cons, List.length_nil, Nat.add_assoc]; omega) | (simp +zetaDelta; try omega))
          (by first | omega | (simp +zetaDelta only [List.length_append, List.length_cons, List.length_nil, Nat.add_assoc]; omega) | (simp +zetaDelta; try omega))
          (by first | omega | (simp +zetaDelta only [List.length_append, List.length_cons, List.length_nil, Nat.add_assoc]; omega) | (simp +zetaDelta; try omega))))
    else
      evalTactic (← `(tactic|
        refine Computational.Proofs.WordRAM.Compile.AutoCodec.Micro.detAt_step_det_end
          $hTerm ?_ (fun $cIdent _hStep => ?_)
          (by first | omega | (simp +zetaDelta only [List.length_append, List.length_cons, List.length_nil, Nat.add_assoc]; omega) | (simp +zetaDelta; try omega))
          (by first | omega | (simp +zetaDelta only [List.length_append, List.length_cons, List.length_nil, Nat.add_assoc]; omega) | (simp +zetaDelta; try omega))
          (by first | omega | (simp +zetaDelta only [List.length_append, List.length_cons, List.length_nil, Nat.add_assoc]; omega) | (simp +zetaDelta; try omega))))
  else
    if isEx then
      evalTactic (← `(tactic|
        refine Computational.Proofs.WordRAM.Compile.AutoCodec.Micro.detAt_step
          $hTerm ?_ (fun $cIdent _hStep => ?_)
          (by first | omega | (simp +zetaDelta only [List.length_append, List.length_cons, List.length_nil, Nat.add_assoc]; omega) | (simp +zetaDelta; try omega))
          (by first | omega | (simp +zetaDelta only [List.length_append, List.length_cons, List.length_nil, Nat.add_assoc]; omega) | (simp +zetaDelta; try omega))
          (by first | omega | (simp +zetaDelta only [List.length_append, List.length_cons, List.length_nil, Nat.add_assoc]; omega) | (simp +zetaDelta; try omega))))
    else
      evalTactic (← `(tactic|
        refine Computational.Proofs.WordRAM.Compile.AutoCodec.Micro.detAt_step_det
          $hTerm ?_ (fun $cIdent _hStep => ?_)
          (by first | omega | (simp +zetaDelta only [List.length_append, List.length_cons, List.length_nil, Nat.add_assoc]; omega) | (simp +zetaDelta; try omega))
          (by first | omega | (simp +zetaDelta only [List.length_append, List.length_cons, List.length_nil, Nat.add_assoc]; omega) | (simp +zetaDelta; try omega))
          (by first | omega | (simp +zetaDelta only [List.length_append, List.length_cons, List.length_nil, Nat.add_assoc]; omega) | (simp +zetaDelta; try omega))))
  let gs ← getGoals
  match gs with
  | [gPre, gCont] =>
    let gPreCs ← splitGoalAnds gPre
    let mut preArgs : Array SimpArgStx := #[]
    for nm in #[``List.nil_append, ``List.append_nil, ``List.append_assoc, ``Nat.add_assoc] do
      let id := mkIdent nm
      let l ← `(Lean.Parser.Tactic.simpLemma| $id:ident)
      preArgs := preArgs.push ⟨l.raw⟩
    preArgs := preArgs.push ⟨(← `(Lean.Parser.Tactic.simpStar| *)).raw⟩
    let remPre ← closeConjuncts gPreCs preArgs
    let contGoals ← match pat? with
      | some pat =>
        Tactic.run gCont (evalTactic (← `(tactic| rcases _hStep with $pat)))
      | none =>
        pure [← splitHypAnds gCont]
    setGoals (remPre ++ contGoals)
  | _ => setGoals gs

elab_rules : tactic
  | `(tactic| det_step $h) => runDetStep h false none none
  | `(tactic| det_step $h => $pat) => runDetStep h false none (some pat)
  | `(tactic| det_step $h as $c => $pat) => runDetStep h false (some c) (some pat)
  | `(tactic| det_step_end $h) => runDetStep h true none none
  | `(tactic| det_step_end $h => $pat) => runDetStep h true none (some pat)
  | `(tactic| det_step_end $h as $c => $pat) => runDetStep h true (some c) (some pat)

/-- Recursively collect `*_length` lemmas needed to compute the length of a code expression
without ever unfolding global code definitions (expands local `let` variables only). -/
meta partial def collectCodeLenLemmas (e : Expr) (acc : Array Name := #[]) : MetaM (Array Name) := do
  if e.isAppOfArity ``List.nil 1 then return acc
  else if e.isAppOfArity ``List.cons 3 then
    collectCodeLenLemmas (e.getArg! 2) acc
  else if e.isAppOfArity ``HAppend.hAppend 6 then
    let acc ← collectCodeLenLemmas (e.getArg! 4) acc
    collectCodeLenLemmas (e.getArg! 5) acc
  else if e.isAppOfArity ``Computational.Proofs.WordRAM.Compile.AutoCodec.Micro.iteCode 4 then
    let acc ← collectCodeLenLemmas (e.getArg! 1) acc
    collectCodeLenLemmas (e.getArg! 2) acc
  else if e.isFVar then
    let ldecl ← e.fvarId!.getDecl
    if let some val := ldecl.value? then
      collectCodeLenLemmas val acc
    else return acc
  else if let .const c _ := e.getAppFn then
    let env ← getEnv
    let lenNm := c.appendAfter "_length"
    if env.contains lenNm then
      return if acc.contains lenNm then acc else acc.push lenNm
    else return acc
  else return acc

/-- Simplify `code.length` using ONLY length lemmas + `Nat.add` reduction (never full `@[simp]`). -/
meta def simpCodeLen (codeExpr : Expr) (extraConsts : Array Name := #[]) :
    MetaM (Expr × Array Name) := do
  let lenNames ← collectCodeLenLemmas codeExpr
  let lenExpr ← mkAppM ``List.length #[codeExpr]
  let mut thms : Meta.SimpTheorems := {}
  for nm in #[``List.length_append, ``List.length_cons, ``List.length_nil, ``List.length_singleton,
              ``Computational.Proofs.WordRAM.Compile.AutoCodec.Micro.iteCode_length,
              ``Nat.add_assoc, ``Nat.add_zero, ``Nat.zero_add] ++ lenNames ++ extraConsts do
    try thms ← thms.addConst nm catch _ => pure ()
  let simprocs ← Simp.getSimprocs
  let ctx ← Simp.mkContext (config := { zeta := true, zetaDelta := true })
    (simpTheorems := #[thms]) (congrTheorems := ← Meta.getSimpCongrTheorems)
  let (res, _) ← Meta.simp lenExpr ctx #[simprocs]
  return (res.expr, lenNames)

/-- Fold `oExpr + lenSimp` into `base + (k1 + k2)` when both are `Nat` literals, keeping `base` untouched! -/
meta def foldOffsetAdd (oExpr lenSimp : Expr) : MetaM Expr := do
  match lenSimp.nat? with
  | some 0 => return oExpr
  | some k2 =>
    if oExpr.isAppOfArity ``HAdd.hAdd 6 then
      if let some k1 := (oExpr.getArg! 5).nat? then
        return ← mkAppM ``HAdd.hAdd #[oExpr.getArg! 4, mkNatLit (k1 + k2)]
    if let some k1 := oExpr.nat? then
      return mkNatLit (k1 + k2)
    mkAppM ``HAdd.hAdd #[oExpr, mkNatLit k2]
  | none => mkAppM ``HAdd.hAdd #[oExpr, lenSimp]

/-- Split `hb : BlockAt p o (a₁ ++ a₂ ++ ... ++ aₖ)` into named `BlockAt` hypotheses `[h₁, ..., hₖ]`,
unfolding `[defs,*]` and right-associating `++` (or preserving existing right-nested grouping with
`det_split!`), with exact simplified offsets `o + k` on every piece. -/
syntax (name := detSplit) "det_split " ident " [" term,* "]" " => " "[" ident,* "]" : tactic
syntax (name := detSplitBare) "det_split " ident " => " "[" ident,* "]" : tactic
syntax (name := detSplitGrouped) "det_split! " ident " => " "[" ident,* "]" : tactic
syntax (name := detSplitGroupedDefs) "det_split! " ident " [" term,* "]" " => " "[" ident,* "]" : tactic

meta def runDetSplit (hbId : Ident) (defs : Array Term) (outIds : Array Ident)
    (doAssoc : Bool := true) : TacticM Unit := do
  if outIds.size < 2 then
    throwError "det_split: need at least 2 output identifiers"
  let mut simpArgs : Array SimpArgStx := #[]
  let mut extraNames : Array Name := #[]
  for d in defs do
    let l ← `(Lean.Parser.Tactic.simpLemma| $d:term)
    simpArgs := simpArgs.push ⟨l.raw⟩
    if d.raw.isIdent then
      try extraNames := extraNames.push (← resolveGlobalConstNoOverload d.raw) catch _ => pure ()
  if doAssoc then
    let assocId := mkIdent ``List.append_assoc
    simpArgs := simpArgs.push ⟨(← `(Lean.Parser.Tactic.simpLemma| $assocId:ident)).raw⟩
  if !simpArgs.isEmpty then
    evalTactic (← `(tactic| try simp only [$simpArgs,*] at $hbId:ident))
  let mut curHb := hbId
  let n := outIds.size
  for idx in [:n - 1] do
    let hHead := outIds[idx]!
    let isLast := idx + 2 == n
    let hTail := if isLast then outIds[idx + 1]! else mkIdent (Name.mkSimple s!"_hbRest_{idx}")
    let g ← getMainGoal
    let splitInfo? : Option (Term × Array SimpArgStx) ← g.withContext do
      let hbExpr ← Term.elabTerm curHb none
      let ty ← instantiateMVars (← inferType hbExpr)
      if ty.isAppOfArity ``Computational.Proofs.WordRAM.RamLib.Spec.BlockAt 4 then
        let oExpr := ty.getArg! 2
        let codeExpr := ty.getArg! 3
        if codeExpr.isAppOfArity ``HAppend.hAppend 6 then
          let aExpr := codeExpr.getArg! 4
          let (lenSimp, lenNames) ← simpCodeLen aExpr extraNames
          let offSimp ← foldOffsetAdd oExpr lenSimp
          let mut lArgs := simpArgs
          for nm in lenNames do
            let id := mkIdent nm
            let l ← `(Lean.Parser.Tactic.simpLemma| $id:ident)
            lArgs := lArgs.push ⟨l.raw⟩
          return some (← Term.exprToSyntax offSimp, lArgs)
      return none
    match splitInfo? with
    | some (oBStx, lArgs) =>
      evalTactic (← `(tactic|
        obtain ⟨$hHead:ident, $hTail:ident⟩ :=
          Computational.Proofs.WordRAM.Compile.AutoCodec.Micro.blkSplit (oB := $oBStx) $curHb
            (ho := by
              first
              | omega
              | (simp +zetaDelta only [List.length_append, List.length_cons,
                  List.length_nil, List.length_singleton,
                  Computational.Proofs.WordRAM.Compile.AutoCodec.Micro.iteCode_length,
                  Nat.add_assoc, $lArgs,*]; omega)
              | (simp +zetaDelta [$lArgs,*]; try omega))))
    | none =>
      evalTactic (← `(tactic|
        obtain ⟨$hHead:ident, $hTail:ident⟩ :=
          Computational.Proofs.WordRAM.Compile.AutoCodec.Micro.blkSplit $curHb
            (ho := by
              first
              | omega
              | (simp +zetaDelta only [List.length_append, List.length_cons,
                  List.length_nil, List.length_singleton, Nat.add_assoc]; omega)
              | (simp +zetaDelta; try omega))))
    curHb := hTail

elab_rules : tactic
  | `(tactic| det_split $hb [$ds,*] => [$os,*]) => runDetSplit hb ds.getElems os.getElems true
  | `(tactic| det_split $hb => [$os,*]) => runDetSplit hb #[] os.getElems true
  | `(tactic| det_split! $hb => [$os,*]) => runDetSplit hb #[] os.getElems false
  | `(tactic| det_split! $hb [$ds,*] => [$os,*]) => runDetSplit hb ds.getElems os.getElems false

/-- `iteCode` true/false/cases/nil step tactics on `DetAt` goals. -/
syntax (name := detIteT) "det_ite_t " term : tactic
syntax (name := detIteF) "det_ite_f " term : tactic
syntax (name := detIteTNil) "det_ite_t_nil " term : tactic
syntax (name := detIteFNil) "det_ite_f_nil " term : tactic
syntax (name := detIteCases) "det_ite_cases " term " using " term : tactic

elab_rules : tactic
  | `(tactic| det_ite_t $hb) => do
    evalTactic (← `(tactic|
      refine Computational.Proofs.WordRAM.Compile.AutoCodec.Ite.detAt_ite_true $hb
        (by simp [Computational.Proofs.WordRAM.RamLib.Instr.condHolds, *])
        (fun hbT => ?_) (by omega) (by first | omega | (simp; try omega)) (by omega)))
  | `(tactic| det_ite_f $hb) => do
    evalTactic (← `(tactic|
      refine Computational.Proofs.WordRAM.Compile.AutoCodec.Ite.detAt_ite_false $hb
        (by simp [Computational.Proofs.WordRAM.RamLib.Instr.condHolds, *])
        (fun hbE => ?_) (by omega) (by first | omega | (simp; try omega)) (by omega)))
  | `(tactic| det_ite_t_nil $hb) => do
    evalTactic (← `(tactic|
      refine Computational.Proofs.WordRAM.Compile.AutoCodec.Ite.detAt_ite_true_nil_seq $hb
        (by simp [Computational.Proofs.WordRAM.RamLib.Instr.condHolds, *])
        ?_ (by omega) (by first | (simp; rfl) | omega) (by first | omega | (simp; try omega)) (by omega)))
  | `(tactic| det_ite_f_nil $hb) => do
    evalTactic (← `(tactic|
      refine Computational.Proofs.WordRAM.Compile.AutoCodec.Ite.detAt_ite_false_nil_seq $hb
        (by simp [Computational.Proofs.WordRAM.RamLib.Instr.condHolds, *])
        ?_ (by omega) (by first | (simp; rfl) | omega) (by first | omega | (simp; try omega)) (by omega)))
  | `(tactic| det_ite_cases $P using $hb) => do
    evalTactic (← `(tactic|
      refine Computational.Proofs.WordRAM.Compile.AutoCodec.Ite.detAt_ite_cases $P $hb
        (by simp [Computational.Proofs.WordRAM.RamLib.Instr.condHolds, *])
        (fun hP hbT => ?_) (fun hP hbE => ?_) (by omega) (by first | omega | (simp; try omega)) (by omega)))

/-- Advance a straight-line block `hb` on a `DetAt` goal, closing `SafeAll` via `det_simp` + `fits_close`. -/
syntax (name := detStraightStep) "det_straight_step " term:max " [" term,* "]" : tactic
syntax (name := detStraightEnd) "det_straight_end " term:max " [" term,* "]" : tactic

meta def runDetStraightStep (hb : Term) (terms : Array Term) (isEnd : Bool) : TacticM Unit := do
  let mut simpArgs : Array SimpArgStx := #[]
  let mut defOnlyArgs : Array SimpArgStx := #[]
  let mut extraNames : Array Name := #[]
  for t in terms do
    let l ← `(Lean.Parser.Tactic.simpLemma| $t:term)
    simpArgs := simpArgs.push ⟨l.raw⟩
    defOnlyArgs := defOnlyArgs.push ⟨l.raw⟩
    if t.raw.isIdent then
      try extraNames := extraNames.push (← resolveGlobalConstNoOverload t.raw) catch _ => pure ()
  for nm in #[``List.length_append, ``List.length_cons, ``List.length_nil, ``List.length_singleton] do
    let id := mkIdent nm
    let l ← `(Lean.Parser.Tactic.simpLemma| $id:ident)
    defOnlyArgs := defOnlyArgs.push ⟨l.raw⟩
  simpArgs := simpArgs.push ⟨(← `(Lean.Parser.Tactic.simpStar| *)).raw⟩
  let g0 ← getMainGoal
  let lenInfo? : Option (Term × Array SimpArgStx) ← g0.withContext do
    let hbExpr ← Term.elabTerm hb none
    let ty ← instantiateMVars (← inferType hbExpr)
    if ty.isAppOfArity ``Computational.Proofs.WordRAM.RamLib.Spec.BlockAt 4 then
      let (lenSimp, lenNames) ← simpCodeLen (ty.getArg! 3) extraNames
      let mut lArgs := defOnlyArgs
      for nm in lenNames do
        let id := mkIdent nm
        let l ← `(Lean.Parser.Tactic.simpLemma| $id:ident)
        lArgs := lArgs.push ⟨l.raw⟩
      return some (← Term.exprToSyntax lenSimp, lArgs)
    return none
  let allDefArgs := match lenInfo? with | some (_, lArgs) => lArgs | none => defOnlyArgs
  if isEnd then
    evalTactic (← `(tactic|
      refine Computational.Proofs.WordRAM.Compile.AutoCodec.Micro.detAt_straight_end
        $hb ?_ ?_
        (by
          first
          | omega
          | (simp +zetaDelta only [$allDefArgs,*]; omega)
          | (simp +zetaDelta [$allDefArgs,*]; try omega))
        (by omega)
        (by omega)))
  else
    match lenInfo? with
    | some (laStx, lArgs) =>
      evalTactic (← `(tactic|
        refine Computational.Proofs.WordRAM.Compile.AutoCodec.Micro.detAt_straight
          (la := $laStx) $hb ?_ ?_
          (by
            first
            | omega
            | (simp +zetaDelta only [$lArgs,*]; omega)
            | (simp +zetaDelta [$lArgs,*]; try omega))
          (by omega)
          (by omega)
          (by omega)))
    | none =>
      evalTactic (← `(tactic|
        refine Computational.Proofs.WordRAM.Compile.AutoCodec.Micro.detAt_straight
          $hb ?_ ?_
          (by
            first
            | omega
            | (simp +zetaDelta only [$defOnlyArgs,*]; omega)
            | (simp +zetaDelta [$defOnlyArgs,*]; try omega))
          (by omega)
          (by omega)
          (by omega)))
  let [gS, gNext] ← getGoals | throwError "det_straight_step: unexpected goal shape"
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
  if isEnd then
    let gNext ← addNeSymm (← splitHypAnds gNext)
    let frameC ← `(tactic| det_frame)
    let mut gPs : List MVarId := []
    for g in ← splitGoalAnds gNext do
      unless ← tryClose g frameC do
        gPs := gPs ++ [g]
    let restP ← closeConjuncts gPs simpArgs
    setGoals (restS ++ restP)
  else
    setGoals (restS ++ [gNext])

elab_rules : tactic
  | `(tactic| det_straight_step $hb [$ts,*]) => runDetStraightStep hb ts.getElems false
  | `(tactic| det_straight_end $hb [$ts,*]) => runDetStraightStep hb ts.getElems true

/-- Close an empty (`L = 0`) `DetAt` goal by splitting `Post c` and dispatching conjunct closers. -/
syntax (name := detDone) "det_done" : tactic
syntax (name := detDoneArgs) "det_done " "[" term,* "]" : tactic

meta def runDetDone (terms : Array Term) : TacticM Unit := do
  let mut simpArgs : Array SimpArgStx := #[]
  for t in terms do
    let l ← `(Lean.Parser.Tactic.simpLemma| $t:term)
    simpArgs := simpArgs.push ⟨l.raw⟩
  simpArgs := simpArgs.push ⟨(← `(Lean.Parser.Tactic.simpStar| *)).raw⟩
  evalTactic (← `(tactic| refine Computational.Proofs.WordRAM.Compile.AutoCodec.Micro.detAt_done ?_))
  let g ← getMainGoal
  let g ← addNeSymm (← splitHypAnds g)
  let frameC ← `(tactic| det_frame)
  let mut rem0 : List MVarId := []
  for gc in ← splitGoalAnds g do
    unless ← tryClose gc frameC do
      rem0 := rem0 ++ [gc]
  let rem ← closeConjuncts rem0 simpArgs
  setGoals rem

elab_rules : tactic
  | `(tactic| det_done) => runDetDone #[]
  | `(tactic| det_done [$ts,*]) => runDetDone ts.getElems

/-! ## `smallP_auto`: Proof-Producing Recursive `SmallP N` Closer -/

meta def tryCloseClosedSmallP (g : MVarId) (nExpr : Expr) : TacticM Bool := g.withContext do
  if !nExpr.hasFVar then
    if ← tryClose g (← `(tactic|
        exact Computational.Proofs.WordRAM.Compile.AutoCodec.Micro.smallP_of_maxFields_le
          (by decide))) then
      return true
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let dt ← instantiateMVars d.type
    if dt.isAppOfArity ``LE.le 4 then
      let lhs := dt.getArg! 2
      let rhs := dt.getArg! 3
      if rhs == nExpr && !lhs.hasFVar then
        let h ← Term.exprToSyntax d.toExpr
        if ← tryClose g (← `(tactic|
            exact Computational.Proofs.WordRAM.Compile.AutoCodec.Micro.smallP_of_maxFields_trans
              (by decide) $h)) then
          return true
  return false

meta def isAutoUnfoldPrefix (c : Name) : Bool :=
  let s := c.toString
  s.startsWith "Computational.Proofs.WordRAM.Compile.Templates." ||
  s.startsWith "Computational.Proofs.WordRAM.Compile.AutoCodec."

meta def unfoldTemplateNatConsts (e : Expr) : MetaM Expr := do
  Meta.transform e fun sub => do
    if let .const c _ := sub then
      if isAutoUnfoldPrefix c then
        if (← inferType sub).isConstOf ``Nat then
          if let some v ← unfoldDefinition? sub then
            if !v.hasFVar then
              return .continue v
    return .continue sub

meta partial def collectLengthLemmas (env : Environment) (e : Expr)
    (acc : Array Name := #[]) : Array Name :=
  if e.isAppOfArity ``List.nil 1 then acc
  else if e.isAppOfArity ``List.cons 3 then
    collectLengthLemmas env (e.getArg! 2) acc
  else if e.isAppOfArity ``HAppend.hAppend 6 then
    let acc := collectLengthLemmas env (e.getArg! 4) acc
    collectLengthLemmas env (e.getArg! 5) acc
  else if e.isAppOfArity ``Computational.Proofs.WordRAM.Compile.AutoCodec.Micro.iteCode 4 then
    let acc :=
      let nm := ``Computational.Proofs.WordRAM.Compile.AutoCodec.Micro.iteCode_length
      if acc.contains nm then acc else acc.push nm
    let acc := collectLengthLemmas env (e.getArg! 1) acc
    collectLengthLemmas env (e.getArg! 2) acc
  else if let .const c _ := e.getAppFn then
    let lenNm := c.appendAfter "_length"
    if env.contains lenNm && !acc.contains lenNm then acc.push lenNm else acc
  else acc

meta partial def collectNatLengthLemmas (env : Environment) (e : Expr)
    (acc : Array Name := #[]) : Array Name :=
  if e.isAppOfArity ``List.length 2 then
    collectLengthLemmas env (e.getArg! 1) acc
  else match e with
    | .app f a => collectNatLengthLemmas env a (collectNatLengthLemmas env f acc)
    | .letE _ _ v b _ => collectNatLengthLemmas env b (collectNatLengthLemmas env v acc)
    | _ => acc

meta def mkLenSimpArgs (names : Array Name) (extra : Array SimpArgStx) :
    MacroM (Array SimpArgStx) := do
  let mut out : Array SimpArgStx := #[]
  for nm in #[``List.length_append, ``List.length_cons, ``List.length_nil] ++ names do
    let id := mkIdent nm
    let l ← `(Lean.Parser.Tactic.simpLemma| $id:ident)
    out := out.push ⟨l.raw⟩
  return out ++ extra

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
    if c == ``Computational.Proofs.WordRAM.Compile.AutoCodec.Micro.iteCode then
      return none
    if extraNames.contains c || isAutoUnfoldPrefix c then
      if let some e' ← unfoldDefinition? e then
        return some e'
  return none

meta def stripForallBody : Expr → Expr
  | .forallE _ _ b _ => stripForallBody b
  | e => e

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
      if e.isAppOfArity ``List.nil 1 then
        g.assign (mkConst ``True.intro)
        return (true, [])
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
      if e.isAppOfArity ``Computational.Proofs.WordRAM.Compile.AutoCodec.Micro.iteCode 4 then
        let autoLen := collectLengthLemmas env (e.getArg! 2) (collectLengthLemmas env (e.getArg! 1))
        let allLen ← liftMacroM <| mkLenSimpArgs autoLen lenSimpArgs
        let s ← saveState
        try
          let gs ← withoutRecover <| Term.withoutErrToSorry <| Tactic.run g (evalTactic (← `(tactic|
            refine Computational.Proofs.WordRAM.Compile.AutoCodec.Ite.smallP_iteCode
              _ _ _ _ ?_ ?_ (by first | omega | (simp only [$allLen,*]; omega) | (simp [$lenSimpArgs,*]; try omega)))))
          return (true, gs)
        catch _ => s.restore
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
      let hd := e.getAppFn
      for d in (← getLCtx) do
        if d.isImplementationDetail then continue
        if ← tryApplySmallPLemma g hd d.type (← Term.exprToSyntax d.toExpr) lenSimpArgs then
          return (true, [])
      for nm in extraNames do
        if let some info := env.find? nm then
          if ← tryApplySmallPLemma g hd info.type (mkIdent nm) lenSimpArgs then
            return (true, [])
      if let some e' ← unfoldHeadOnce e extraNames then
        if !e.hasFVar && e'.isAppOfArity ``List.cons 3 then
          if ← tryCloseClosedSmallP g nExpr then return (true, [])
        let newTy := mkApp2 (mkConst ``Computational.Proofs.WordRAM.Compile.CodeSizeCompile.SmallP) nExpr e'
        let g' ← mkFreshExprSyntheticOpaqueMVar newTy
        g.assign g'
        return (true, [g'.mvarId!])
      if !e.hasFVar then
        if ← tryCloseClosedSmallP g nExpr then return (true, [])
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

end Computational.Proofs.WordRAM.Compile.AutoCodec.Tactic
