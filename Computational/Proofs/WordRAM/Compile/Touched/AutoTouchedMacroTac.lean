/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean -- shake: keep
public import Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.BitCopy  -- proof-setup: allow-public-import

/-!
# Proof-Producing Tactics for `WR-TOUCHED-MACRO` (`AutoTouchedMacroTac`)

Untrusted proof automation (`std3` axioms only — zero `native_decide`, zero `bv_decide`, zero
`unsafe`, zero sorry leaks via `withoutRecover <| Term.withoutErrToSorry`).

Provides:
1. **`det_simp [extra,*]`** and **`fits_close`**: fixed straight-line evaluation simp set and
   `Fits w e` closer (`fits_64`, `fits_two_pow_le`, `fits_mono`).
2. **`det_bt_block hb [defs,*] [unfolding [invs,*]]`**: head-dispatched straight-line closer for
   `DetB`, `DetBT`, and `BlockPostTouched` / `PostTouched` goals (proving `SafeAll`, postconditions,
   and `InstrsTouchedBelow` in one pass, leaving any non-trivial goals cleanly open).
3. **`bpt_seq_all [h1, h2, ...]`**: chains a list of invariant-preserving `BlockPostTouched` /
   `PostTouched` steps with automatic length matching.
4. **`auto_inv_pt hb goto hgoto [unfolding [u,*]] [lens [l,*]] [leaves [tac,*]]`**: AST-directed
   compositional `BlockPostTouched` / `PostTouched` walker over `++`, `iteCode`, `while` loops,
   `[]`, and user-supplied leaf closers (such as `scrStraight_pt` or sub-block lemmas), with
   automatic offset/length reconciliation for free `o : Nat`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroTac

open Lean Elab Tactic Meta

/-! ## §1. Core simp set, safe `tryClose`, and `fits_close` -/

/-- A `simp` argument (`simpStar`, `simpErase`, or `simpLemma`). -/
abbrev SimpArgStx :=
  TSyntax [`Lean.Parser.Tactic.simpStar, `Lean.Parser.Tactic.simpErase, `Lean.Parser.Tactic.simpLemma]

/-- Straight-line evaluation simp set plus extra simp arguments. -/
syntax (name := detSimp) "det_simp" " [" Lean.Parser.Tactic.simpArg,* "]" : tactic

meta def baseSimpArgs : MacroM (Array SimpArgStx) := do
  let ids : Array Ident := #[
    mkIdent ``Computational.Proofs.WordRAM.Compile.Prims.SafeAll,
    mkIdent ``Computational.Proofs.WordRAM.Compile.Prims.Safe,
    mkIdent ``Computational.Proofs.WordRAM.Compile.Prims.execs_cons,
    mkIdent ``Computational.Proofs.WordRAM.Compile.Prims.execs_nil,
    mkIdent ``Computational.Proofs.WordRAM.Compile.Prims.execs_queries,
    mkIdent ``Computational.Proofs.WordRAM.Compile.Prims.exec,
    mkIdent ``MainSecurity.RAMBinOp.eval,
    mkIdent ``Computational.Proofs.WordRAM.Compile.MacroWord.Nav.set_regs,
    mkIdent ``Computational.Proofs.WordRAM.Compile.MacroWord.Nav.set_mem,
    mkIdent ``Computational.Proofs.WordRAM.Compile.Touched.Basic.InstrsTouchedBelow,
    mkIdent ``Computational.Proofs.WordRAM.Compile.Touched.Basic.InstrTouchedBelow,
    mkIdent ``List.cons_append, mkIdent ``List.nil_append,
    mkIdent ``Function.update_self, mkIdent ``Function.update_apply,
    mkIdent ``ite_true, mkIdent ``ite_false, mkIdent ``true_and, mkIdent ``and_true]
  ids.mapM fun i => do
    let l ← `(Lean.Parser.Tactic.simpLemma| $i:ident)
    pure ⟨l.raw⟩

macro_rules
  | `(tactic| det_simp [$args,*]) => do
    let all : Array SimpArgStx := (← baseSimpArgs) ++ args.getElems.map (⟨·.raw⟩)
    `(tactic| simp +decide only [$all,*])

/-- Run `tac` on `g`; returns `true` iff `g` is completely closed with zero sorries and zero new errors. -/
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

/-- Add `Ne.symm h` for every `h : a ≠ b` in context. -/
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

/-- Split a (reducibly) conjunctive goal into its conjuncts left-to-right. -/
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

/-- Close `Fits w e` from `64 ≤ w`, `16 ≤ w`, or any `Fits w b` hypothesis. -/
syntax (name := fitsClose) "fits_close" : tactic

@[tactic fitsClose] meta def evalFitsClose : Tactic := fun _ => do
  let g ← getMainGoal
  g.withContext do
    let tacs : List (TSyntax `tactic) := [
      ← `(tactic| exact Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble.fits_64
            (by assumption) (by decide)),
      ← `(tactic| exact Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble.fits_64
            (by assumption) (by omega)),
      ← `(tactic| exact Computational.Proofs.WordRAM.Compile.Templates.BitCopy.fits_two_pow_le
            (by assumption) (by decide)),
      ← `(tactic| exact Computational.Proofs.WordRAM.Compile.Templates.BitCopy.fits_two_pow_le
            (by assumption) (by omega))]
    for t in tacs do
      if ← tryClose g t then replaceMainGoal []; return
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      let ty ← whnfR (← instantiateMVars d.type)
      if ty.isAppOfArity ``MainSecurity.Fits 2 then
        let h ← Term.exprToSyntax d.toExpr
        if ← tryClose g (← `(tactic|
            exact Computational.Proofs.WordRAM.Compile.MacroWord.Nav.fits_mono $h (by omega))) then
          replaceMainGoal []; return
    throwError "fits_close: could not close{indentExpr (← g.getType)}"

/-- Close conjuncts by goal head shape. -/
meta def closeConjuncts (gs : List MVarId) (simpArgs : Array SimpArgStx) :
    TacticM (List MVarId) := do
  let fitsC ← `(tactic| fits_close)
  let simpC ← `(tactic| (det_simp [$simpArgs,*]; done))
  let introC ← `(tactic| (intros; det_simp [$simpArgs,*]; done))
  let omegaC ← `(tactic| (det_simp [$simpArgs,*]; omega))
  let rflC ← `(tactic| with_reducible rfl)
  let introC2 ← `(tactic| (intros; det_simp [$simpArgs,*]; split_ifs <;> (subst_vars; simp_all +decide)))
  let asmC ← `(tactic| assumption)
  let mut rest := []
  for g in gs do
    let t ← g.withContext do whnfR (← instantiateMVars (← g.getType))
    let closers :=
      if t.isAppOfArity ``MainSecurity.Fits 2 then [fitsC]
      else if t.isForall then [introC, introC2]
      else [asmC, simpC, omegaC, rflC]
    let mut ok := false
    for c in closers do
      if ← tryClose g c then ok := true; break
    unless ok do rest := rest ++ [g]
  return rest

/-! ## §2. `det_bt_block`: unified straight-line closer for `DetB`, `DetBT`, `BlockPostTouched` -/

syntax (name := detBtBlock) "det_bt_block " term:max " [" term,* "]" : tactic
syntax (name := detBtBlockU) "det_bt_block " term:max " [" term,* "]" " with_unfold" " [" ident,* "]" : tactic

meta def unfoldInGoal (unf : Array Ident) (g : MVarId) : TacticM MVarId := do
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

meta def closeBlockSubgoal (g : MVarId) (simpArgs : Array SimpArgStx) (unf : Array Ident) :
    TacticM (List MVarId) := do
  let g ← unfoldInGoal unf (← splitHypAnds g)
  let g ← addNeSymm (← splitHypAnds g)
  let s ← saveState
  try
    let gs ← withoutRecover <| Term.withoutErrToSorry <|
      Tactic.run g (evalTactic (← `(tactic| det_simp [$simpArgs,*])))
    let mut acc : List MVarId := []
    for g' in gs do acc := acc ++ (← splitGoalAnds g')
    closeConjuncts acc simpArgs
  catch _ =>
    s.restore
    let gs ← splitGoalAnds g
    closeConjuncts gs simpArgs

meta def runDetBtBlock (hb : Term) (terms : Array Term) (unf : Array Ident) : TacticM Unit := do
  let mut simpArgs : Array SimpArgStx := #[]
  for t in terms do
    let l ← `(Lean.Parser.Tactic.simpLemma| $t:term)
    simpArgs := simpArgs.push ⟨l.raw⟩
  simpArgs := simpArgs.push ⟨(← `(Lean.Parser.Tactic.simpStar| *)).raw⟩
  let g0 ← getMainGoal
  let ty ← g0.withContext do whnfR (← instantiateMVars (← g0.getType))
  let headName := ty.getAppFn.constName?
  if headName == some ``Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore.BlockPostTouched then
    evalTactic (← `(tactic|
      refine Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore.simple_blockPostTouched
        _ $hb (by decide) fun c hpc hc hsafe => ?_))
    let [gMain] ← getGoals | throwError "det_bt_block: unexpected BlockPostTouched goal"
    let rest ← closeBlockSubgoal gMain simpArgs unf
    setGoals rest
  else
    -- Works for both `DetB` and `DetBT` (since `DetBT` is an `abbrev` for `DetB` with `Q ∧ TouchedBelow`)
    evalTactic (← `(tactic|
      refine (Computational.Proofs.WordRAM.Compile.MacroExtDet.det_straight _ _ $hb).mono'
        (fun c hc => ?_) (fun c hpc hc hsafe => ?_) ?_))
    let [gS, gP, gT] ← getGoals | throwError "det_bt_block: unexpected DetB/DetBT goal"
    let restS ← closeBlockSubgoal gS simpArgs unf
    -- Check if post is `Q ∧ TouchedBelow`: handle `execs_touchedBelow` on `TouchedBelow` conjuncts
    let gP ← unfoldInGoal unf (← splitHypAnds gP)
    let gP ← addNeSymm (← splitHypAnds gP)
    let mut gPs : List MVarId := []
    for gc in ← splitGoalAnds gP do
      let gty ← gc.withContext do whnfR (← instantiateMVars (← gc.getType))
      if gty.getAppFn.constName? == some ``Computational.Proofs.WordRAM.Compile.Touched.Basic.TouchedBelow then
        let gsT ← Tactic.run gc (evalTactic (← `(tactic|
          refine Computational.Proofs.WordRAM.Compile.Touched.Basic.execs_touchedBelow ?_)))
        for gt in gsT do
          gPs := gPs ++ (← closeBlockSubgoal gt simpArgs #[])
      else
        gPs := gPs ++ (← closeConjuncts [gc] simpArgs)
    let restT ← do
      if ← tryClose gT (← `(tactic| first | exact le_rfl | omega)) then pure []
      else pure [gT]
    setGoals (restS ++ gPs ++ restT)

elab_rules : tactic
  | `(tactic| det_bt_block $hb [$ts,*]) => runDetBtBlock hb ts.getElems #[]
  | `(tactic| det_bt_block $hb [$ts,*] with_unfold [$us,*]) => runDetBtBlock hb ts.getElems us.getElems

/-! ## §3. `bpt_seq_all`: n-ary `BlockPostTouched.seqInv` chain -/

syntax (name := bptSeqAll) "bpt_seq_all " "[" term,* "]" : tactic

elab_rules : tactic
  | `(tactic| bpt_seq_all [$hs,*]) => do
    let elems := hs.getElems
    if elems.isEmpty then
      evalTactic (← `(tactic| exact Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore.BlockPostTouched.nil_inv))
    else if elems.size == 1 then
      let h0 := elems[0]!
      evalTactic (← `(tactic| exact ($h0).len_eq (by omega)))
    else
      let mut acc : Term := elems[0]!
      for i in [1:elems.size] do
        let hi := elems[i]!
        acc ← `(term| Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore.BlockPostTouched.seqInv $acc $hi rfl)
      evalTactic (← `(tactic| exact ($acc).len_eq (by omega)))

/-! ## §4. `auto_inv_pt`: AST-directed compositional `BlockPostTouched` walker -/

syntax (name := autoInvPtFull) "auto_inv_pt " ident " inv_goto " term:max
  " with_unfold " "[" ident,* "]" " with_lens " "[" term,* "]" " with_leaves " "[" tactic,* "]" : tactic

syntax (name := autoInvPtBasic) "auto_inv_pt " ident " inv_goto " term:max
  " with_leaves " "[" tactic,* "]" : tactic

/-- Build a tactic closing arithmetic / length equalities using `@[simp]` + user `lenArgs` + `unfolds` + `omega`. -/
meta def mkLenEqTac (lenArgs : Array SimpArgStx) (unfolds : Array Name) : MetaM (TSyntax `tactic) := do
  let unfArgs : Array SimpArgStx ← unfolds.mapM fun n => do
    let id := mkIdent n
    pure ⟨(← `(Lean.Parser.Tactic.simpLemma| $id:ident)).raw⟩
  let allArgs := lenArgs ++ unfArgs
  `(tactic| first
    | rfl
    | (simp only [List.length_append, List.length_cons, List.length_nil,
        Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble.iteCode_length,
        Nat.add_assoc, $lenArgs,*] <;> omega)
    | (simp <;> omega)
    | (simp [$allArgs,*] <;> omega))

/-- Syntactic O(1) guard for `auto_inv_pt` leaf tactics: succeeds only when `hb_cur`'s code block
has syntactic head constant `fn` (preventing Lean's unifier from unfolding large templates). -/
syntax (name := matchCodeTac) "match_code " ident " => " tactic : tactic

elab_rules : tactic
  | `(tactic| match_code $fnId => $tac) => do
    let fn ← resolveGlobalConstNoOverload fnId
    let g ← getMainGoal
    let ok ← g.withContext do
      let some d := (← getLCtx).findFromUserName? `hb_cur | return false
      let hbTy ← whnfR (← instantiateMVars d.type)
      let args := hbTy.getAppArgs
      if args.size < 4 then return false
      let code ← instantiateMVars args[args.size - 1]!
      return code.getAppFn.constName? == some fn
    if !ok then
      throwError "match_code: hb_cur head does not match {fn}"
    evalTactic tac

/-- Check whether `code`'s trailing argument corresponds to an offset parameter (`o`, `o0`, `off`, `oF`)
of its head constant (or `SpqrAssemble.iteCode`), preventing offset alignment from firing on
arbitrary non-offset trailing `Nat` parameters (such as counts, lengths, or slot indices). -/
meta def trailingArgIsOffsetParam (code : Lean.Expr) : MetaM Bool := do
  if code.isAppOf ``List.nil || code.isAppOf ``List.cons ||
     code.isAppOf ``List.append || code.isAppOf ``HAppend.hAppend then
    return false
  let fn := code.getAppFn
  let cArgs := code.getAppArgs
  if cArgs.isEmpty then return false
  if fn.isConstOf ``Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble.iteCode then
    return true
  let some _ := fn.constName? | return false
  let mut ty ← inferType fn
  for h : idx in [:cArgs.size] do
    ty ← whnfD ty
    match ty with
    | .forallE name dom body _ =>
      if idx + 1 == cArgs.size then
        let dom ← whnfR dom
        let isOffName := name == `o || name == `o0 || name == `off || name == `oF
        return dom.isConstOf ``Nat && isOffName
      else
        ty := body.instantiate1 cArgs[idx]
    | _ => return false
  return false

/-- Recursively discharge `BlockPostTouched w M p o code.length Inv (fun _ c' => Inv c') (fun _ => B0)`
guided by the syntactic structure of `code` inside `hbFVar : BlockAt p o code`.
At every node, the current `BlockAt` hypothesis is bound to the innermost local `hb_cur`. -/
meta partial def walkInvPt (g : MVarId) (hbFVar : FVarId) (hgoto : Term)
    (unfolds : Array Name) (lenArgs : Array SimpArgStx)
    (leafTacs : Array (TSyntax `tactic)) (fuel : Nat) : TacticM (List MVarId) := do
  if fuel == 0 then return [g]
  let hbCurId := mkIdent `hb_cur
  let hbAId := mkIdent `hbA
  let hbBId := mkIdent `hbB
  let hbTId := mkIdent `hbT_ite
  let hbEId := mkIdent `hbE_ite
  let hbWId := mkIdent `hbBody_w
  let hbHdId := mkIdent `hbHd
  let hbTlId := mkIdent `hbTl
  -- Ensure innermost unhygienic `hb_cur` refers to `hbFVar`
  let (g, hbFVar) ← do
    let decl ← g.withContext do hbFVar.getDecl
    if decl.userName == `hb_cur then
      pure (g, hbFVar)
    else
      let hbStx ← g.withContext do Term.exprToSyntax (mkFVar hbFVar)
      let [g'] ← Tactic.run g (evalTactic (← `(tactic| have $hbCurId:ident := $hbStx))) | return [g]
      let f' ← g'.withContext do
        let some d := (← getLCtx).findFromUserName? `hb_cur | return hbFVar
        return d.fvarId
      pure (g', f')
  -- If `code`'s trailing argument is an offset parameter (`o`/`o0`/`off`/`oF` or `iteCode`) that
  -- differs syntactically from `curO` but equals it by length+omega, hygienically align `curO`
  -- in both `hb_cur` and the goal without leaking any temporary equality hypothesis.
  let (g, hbFVar) ← do
    let info ← g.withContext do
      let hbTy ← whnfR (← instantiateMVars (← hbFVar.getDecl).type)
      let args := hbTy.getAppArgs
      if args.size < 4 then return none
      let curO ← instantiateMVars args[args.size - 2]!
      let code ← instantiateMVars args[args.size - 1]!
      let cArgs := code.getAppArgs
      if cArgs.isEmpty then return none
      let lastArg ← instantiateMVars cArgs[cArgs.size - 1]!
      if lastArg != curO && (← trailingArgIsOffsetParam code) then
        return some (← Term.exprToSyntax curO, ← Term.exprToSyntax lastArg)
      else return none
    match info with
    | none => pure (g, hbFVar)
    | some (curOStx, lastStx) =>
      let s ← saveState
      let lenTac ← g.withContext do mkLenEqTac lenArgs unfolds
      let hOffId ← g.withContext do return mkIdent (← mkFreshUserName `h_off_eq)
      try
        let gs ← withoutRecover <| Term.withoutErrToSorry <| Tactic.run g do
          evalTactic (← `(tactic| have $hOffId:ident : $curOStx = $lastStx := by $lenTac:tactic))
          evalTactic (← `(tactic|
            have $hbCurId:ident := Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore.blockAt_of_eq
              $lastStx $hbCurId:ident $hOffId:ident))
          evalTactic (← `(tactic|
            refine Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore.BlockPostTouched.off_eq
              ?_ ($hOffId:ident).symm))
          evalTactic (← `(tactic| clear $hOffId:ident))
        if let [g'] := gs then
          let f' ← g'.withContext do
            let some d := (← getLCtx).findFromUserName? `hb_cur | return hbFVar
            return d.fvarId
          pure (g', f')
        else s.restore; pure (g, hbFVar)
      catch _ => s.restore; pure (g, hbFVar)
  g.withContext do
    let hbDecl ← hbFVar.getDecl
    let hbTy ← whnfR (← instantiateMVars hbDecl.type)
    let args := hbTy.getAppArgs
    if args.size < 4 then return [g]
    let curO := args[args.size - 2]!
    let code ← instantiateMVars args[args.size - 1]!
    -- 0. Try user leaf closers FIRST (skip if head constant is marked for unfolding, unless it matches directly)
    let lenTac ← mkLenEqTac lenArgs unfolds
    let isCompound := code.isAppOf ``List.nil ||
      code.isAppOfArity ``HAppend.hAppend 6 || code.isAppOfArity ``List.append 3 ||
      code.isAppOfArity ``Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble.iteCode 4 ||
      (code.isAppOfArity ``List.cons 3 && (code.getArg! 1).isAppOfArity ``MainSecurity.RAMInstr.branch 3)
    let isUnfoldHead := match code.getAppFn.constName? with
      | some fn => unfolds.contains fn
      | none => false
    if !isUnfoldHead && !isCompound then
      for tac in leafTacs do
        let wrapped ← `(tactic| refine Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore.BlockPostTouched.len_eq (by $tac:tactic) (by $lenTac:tactic))
        if ← tryClose g wrapped then return []
        if ← tryClose g tac then return []
    -- 1. Empty list `[]`
    if code.isAppOf ``List.nil then
      if ← tryClose g (← `(tactic|
          exact Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore.BlockPostTouched.nil_inv)) then
        return []
    -- 2. Append `a ++ b`
    if code.isAppOfArity ``HAppend.hAppend 6 || code.isAppOfArity ``List.append 3 then
      let gs ← Tactic.run g do
        evalTactic (← `(tactic| have $hbAId:ident := ($hbCurId:ident).left))
        evalTactic (← `(tactic| have $hbBId:ident := ($hbCurId:ident).right))
        evalTactic (← `(tactic|
          refine Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore.BlockPostTouched.seqInv
            ?_ ?_ (List.length_append).symm))
      match gs with
      | [gA, gB] =>
        let fvarA ← gA.withContext do
          let some d := (← getLCtx).findFromUserName? `hbA | return hbFVar
          return d.fvarId
        let fvarB ← gB.withContext do
          let some d := (← getLCtx).findFromUserName? `hbB | return hbFVar
          return d.fvarId
        let rA ← walkInvPt gA fvarA hgoto unfolds lenArgs leafTacs (fuel - 1)
        let rB ← walkInvPt gB fvarB hgoto unfolds lenArgs leafTacs (fuel - 1)
        return rA ++ rB
      | _ => return gs
    -- 3. `iteCode cnd e t o'`
    if code.isAppOfArity ``Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble.iteCode 4 then
      let cArgs := code.getAppArgs
      let oArg := cArgs[3]!
      let curOStx ← Term.exprToSyntax curO
      let oArgStx ← Term.exprToSyntax oArg
      let gs ← Tactic.run g do
        evalTactic (← `(tactic| have h_ite_eq : $oArgStx = $curOStx := by $lenTac:tactic))
        evalTactic (← `(tactic| have hb_ite := h_ite_eq ▸ $hbCurId:ident))
        evalTactic (← `(tactic|
          have $hbTId:ident := (Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore.blockAt_iteCode_parts hb_ite).2.2.2))
        evalTactic (← `(tactic|
          have $hbEId:ident := (Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore.blockAt_iteCode_parts hb_ite).2.1))
        evalTactic (← `(tactic| rw [h_ite_eq]))
        evalTactic (← `(tactic|
          refine Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore.BlockPostTouched.iteCode_inv
            hb_ite $hgoto ?_ ?_))
      match gs with
      | [gT, gE] =>
        let fvarT ← gT.withContext do
          let some d := (← getLCtx).findFromUserName? `hbT_ite | return hbFVar
          return d.fvarId
        let fvarE ← gE.withContext do
          let some d := (← getLCtx).findFromUserName? `hbE_ite | return hbFVar
          return d.fvarId
        let rT ← walkInvPt gT fvarT hgoto unfolds lenArgs leafTacs (fuel - 1)
        let rE ← walkInvPt gE fvarE hgoto unfolds lenArgs leafTacs (fuel - 1)
        return rT ++ rE
      | _ => return gs
    -- 4. `while` loop: `.branch cnd tgt :: (body ++ [.jump o'])`, or general cons `i :: rest`
    if code.isAppOfArity ``List.cons 3 then
      let hd := code.getArg! 1
      let tl := code.getArg! 2
      if hd.isAppOfArity ``MainSecurity.RAMInstr.branch 3 &&
         (tl.isAppOfArity ``HAppend.hAppend 6 || tl.isAppOfArity ``List.append 3) then
        let tgt := hd.getArg! 2
        let body := tl.getArg! (tl.getAppNumArgs - 2)
        let jList := tl.getArg! (tl.getAppNumArgs - 1)
        if jList.isAppOfArity ``List.cons 3 &&
           (jList.getArg! 1).isAppOfArity ``MainSecurity.RAMInstr.jump 2 then
          let pArg := args[args.size - 3]!
          let cndArg := hd.getArg! 1
          let oJmp := (jList.getArg! 1).getArg! 1
          let pStx ← Term.exprToSyntax pArg
          let cndStx ← Term.exprToSyntax cndArg
          let curOStx ← Term.exprToSyntax curO
          let tgtStx ← Term.exprToSyntax tgt
          let bodyStx ← Term.exprToSyntax body
          let oJmpStx ← Term.exprToSyntax oJmp
          let s ← saveState
          try
            let gs ← withoutRecover <| Term.withoutErrToSorry <| Tactic.run g do
              evalTactic (← `(tactic|
                have h_wtgt : $tgtStx = $curOStx + ($bodyStx).length + 2 := by $lenTac:tactic))
              evalTactic (← `(tactic|
                have h_wjmp : $oJmpStx = $curOStx := by $lenTac:tactic))
              evalTactic (← `(tactic|
                have hb_w1 : Computational.Proofs.WordRAM.RamLib.Spec.BlockAt $pStx $curOStx
                    (_root_.MainSecurity.RAMInstr.branch $cndStx ($curOStx + ($bodyStx).length + 2) ::
                      ($bodyStx ++ [_root_.MainSecurity.RAMInstr.jump $oJmpStx])) :=
                  (congrArg (fun t => Computational.Proofs.WordRAM.RamLib.Spec.BlockAt $pStx $curOStx
                    (_root_.MainSecurity.RAMInstr.branch $cndStx t ::
                      ($bodyStx ++ [_root_.MainSecurity.RAMInstr.jump $oJmpStx]))) h_wtgt).mp $hbCurId:ident))
              evalTactic (← `(tactic|
                have hb_w : Computational.Proofs.WordRAM.RamLib.Spec.BlockAt $pStx $curOStx
                    (_root_.MainSecurity.RAMInstr.branch $cndStx ($curOStx + ($bodyStx).length + 2) ::
                      ($bodyStx ++ [_root_.MainSecurity.RAMInstr.jump $curOStx])) :=
                  (congrArg (fun j => Computational.Proofs.WordRAM.RamLib.Spec.BlockAt $pStx $curOStx
                    (_root_.MainSecurity.RAMInstr.branch $cndStx ($curOStx + ($bodyStx).length + 2) ::
                      ($bodyStx ++ [_root_.MainSecurity.RAMInstr.jump j]))) h_wjmp).mp hb_w1))
              evalTactic (← `(tactic|
                have $hbWId:ident := (Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore.blockAt_while_parts hb_w).2.1))
              evalTactic (← `(tactic|
                refine (Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore.BlockPostTouched.while_inv
                  hb_w $hgoto ?_).len_eq (by simp only [List.length_cons, List.length_append, List.length_nil] <;> omega)))
            match gs with
            | [gB] =>
              let fvarB ← gB.withContext do
                let some d := (← getLCtx).findFromUserName? `hbBody_w | return hbFVar
                return d.fvarId
              return ← walkInvPt gB fvarB hgoto unfolds lenArgs leafTacs (fuel - 1)
            | _ => return gs
          catch _ => s.restore
      -- Non-while `i :: rest` (only when `rest` is non-empty, never loop on singleton `[i]`!)
      if !tl.isAppOf ``List.nil then
        let s ← saveState
        try
          let gs ← withoutRecover <| Term.withoutErrToSorry <| Tactic.run g do
            evalTactic (← `(tactic|
              have $hbHdId:ident := (Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore.blockAt_cons_wp $hbCurId:ident).1))
            evalTactic (← `(tactic|
              have $hbTlId:ident := (Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore.blockAt_cons_wp $hbCurId:ident).2))
            evalTactic (← `(tactic|
              refine Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore.BlockPostTouched.seqInv
                (la := 1) ?_ ?_ (by simp only [List.length_cons] <;> omega)))
          match gs with
          | [gH, gT] =>
            let fvarH ← gH.withContext do
              let some d := (← getLCtx).findFromUserName? `hbHd | return hbFVar
              return d.fvarId
            let fvarT ← gT.withContext do
              let some d := (← getLCtx).findFromUserName? `hbTl | return hbFVar
              return d.fvarId
            let rH ← walkInvPt gH fvarH hgoto unfolds lenArgs leafTacs (fuel - 1)
            let rT ← walkInvPt gT fvarT hgoto unfolds lenArgs leafTacs (fuel - 1)
            return rH ++ rT
          | _ => s.restore
        catch _ => s.restore
    -- 5. Unfold allowed head constant of `code` and recurse (refreshing `hb_cur` FVarId!)
    if let some fn := code.getAppFn.constName? then
      if unfolds.contains fn then
        let fnId := mkIdent fn
        let s ← saveState
        try
          let gs ← withoutRecover <| Term.withoutErrToSorry <| Tactic.run g do
            evalTactic (← `(tactic| dsimp only [$fnId:ident] at $hbCurId:ident ⊢))
          if let [g'] := gs then
            let f' ← g'.withContext do
              let some d := (← getLCtx).findFromUserName? `hb_cur | return hbFVar
              return d.fvarId
            return ← walkInvPt g' f' hgoto unfolds lenArgs leafTacs (fuel - 1)
          else s.restore
        catch _ => s.restore
    -- 6. Final fallback: try leaf closers even on compound expressions (e.g. straight-line `a ++ b` via `scrStraight_pt`)
    if isCompound || isUnfoldHead then
      for tac in leafTacs do
        let wrapped ← `(tactic| refine Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore.BlockPostTouched.len_eq (by $tac:tactic) (by $lenTac:tactic))
        if ← tryClose g wrapped then return []
        if ← tryClose g tac then return []
    -- 7. Leave leaf cleanly open
    return [g]

meta def runAutoInvPt (hbId : Ident) (hgoto : Term) (us : Array Ident)
    (ls : Array Term) (ts : Array (TSyntax `tactic)) : TacticM Unit := do
  let unfolds ← us.mapM resolveGlobalConstNoOverload
  let lenArgs : Array SimpArgStx ← ls.mapM fun t => do
    let l ← `(Lean.Parser.Tactic.simpLemma| $t:term)
    pure ⟨l.raw⟩
  let g0 ← getMainGoal
  let hbFVar ← g0.withContext do
    let some d := (← getLCtx).findFromUserName? hbId.getId
      | throwError "auto_inv_pt: hypothesis {hbId} not found"
    return d.fvarId
  let gWork ← g0.withContext do
    let hbTy ← whnfR (← instantiateMVars (← hbFVar.getDecl).type)
    let args := hbTy.getAppArgs
    if args.size < 4 then return g0
    let codeStx ← Term.exprToSyntax (← instantiateMVars args[args.size - 1]!)
    let lenTac ← mkLenEqTac lenArgs unfolds
    let s ← saveState
    try
      let gs ← withoutRecover <| Term.withoutErrToSorry <| Tactic.run g0 do
        evalTactic (← `(tactic|
          refine Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore.BlockPostTouched.len_eq
            (len := ($codeStx).length) ?_ (by $lenTac:tactic)))
      if let [gMain] := gs then return gMain
      else s.restore; return g0
    catch _ => s.restore; return g0
  let rest ← walkInvPt gWork hbFVar hgoto unfolds lenArgs ts 256
  setGoals rest

elab_rules : tactic
  | `(tactic| auto_inv_pt $hbId inv_goto $hgoto with_unfold [$us,*] with_lens [$ls,*] with_leaves [$ts,*]) =>
      runAutoInvPt hbId hgoto us.getElems ls.getElems ts.getElems
  | `(tactic| auto_inv_pt $hbId inv_goto $hgoto with_leaves [$ts,*]) =>
      runAutoInvPt hbId hgoto #[] #[] ts.getElems

end Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroTac
