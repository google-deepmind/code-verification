/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
-- proof-setup: allow-public-import (`sok_split_sel` runs `sok_split`'s part commands at the use site)
public import Computational.Proofs.WordRAM.Compile.NatRangeCutSplit
-- proof-setup: allow-public-import (the part store must be initialized wherever `sok_split_sel` runs)
public meta import Computational.Proofs.WordRAM.Compile.NatRangeCutSplitStore

/-!
# `sok_split_sel`: `sok_split` with its part theorems spread over several modules

Untrusted. Same statement phase as `sok_split` (`NatRangeCutSplit`), so the part names and part
statements are the same in every module that runs it on the same statement. The theorem phase:

* with `sok_emit p₁ … pₙ`, emits only the parts in the subtrees of `root.p₁ … root.pₙ`;
* skips every part already declared (by an imported module that emitted it).

`elabSokSplitSel` extends `elabSokSplit` from
`Computational/Proofs/WordRAM/Compile/NatRangeCutSplit.lean` with `sok_emit` selection and the
skip-if-declared check, kept arm-local to avoid editing the shared module.

So one module emits a large subtree, and a module importing it runs the same command without
`sok_emit` to emit the remaining parts and the root, whose proofs apply the imported part
theorems. Each module's elaboration memory then covers only its own parts.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.AuthHmArmSplitSel

open Lean Meta Elab Tactic Command
open Computational.Proofs.WordRAM.Compile.NatRangeCutSplit (condOr)
open Computational.Proofs.WordRAM.Compile.NatRangeCutSplitStore (SplitCfg PartData partStore cfgStore
  counterStore)

/-! ## Deferred leaf goals (`sok_defer`)

The heartbeat budget is reset by each `liftTermElabM` (`runCore`), i.e. it is per emitted
declaration. For a part `p` listed in `sok_defer`, the leaf tactic's `sok_defer_goal t` subgoals
are proved as separate theorems `p.d0, p.d1, …`, each with its own budget:

1. record: the proof of `p` is run once (`liftTermElabM`, environment and messages discarded);
   each `sok_defer_goal t` reverts its whole local context, records the closed goal `Tᵢ` with `t`
   and its goal, and admits it. Only records whose goal is still assigned in the final state are
   kept (a `first` alternative that backtracked leaves an unassigned one).
2. each recorded `Tᵢ` is proved by introducing its binders (keeping the recorded names) and then
   running `t` under the introduced local context, in its own `liftTermElabM`, and added as `theorem p.dᵢ : Tᵢ` only if that proof has no error, no `sorry` and no
   metavariable; otherwise nothing is added (and the replay runs `t` inline).
3. replay: `p` is elaborated as an ordinary `theorem`; each `sok_defer_goal t` whose reverted goal
   is syntactically (`==`) some emitted `Tᵢ` is closed by `p.dᵢ`, any other one runs `t` inline.
   An emitted `p.dᵢ` that the replay does not use is reported by a warning.

Outside `sok_defer` (mode 0), and in any declaration other than `p` (the other parts' proofs
may run asynchronously meanwhile), `sok_defer_goal t` is just `t`. -/

/-- `sok_defer` mode: 0 off, 1 record, 2 replay. -/
meta initialize deferMode : IO.Ref Nat ← IO.mkRef 0

/-- The part being recorded / replayed. `sok_defer_goal` acts only inside that declaration: the
other parts' proofs may be elaborated asynchronously while the mode is set. -/
meta initialize deferPart : IO.Ref Name ← IO.mkRef .anonymous

/-- Recorded deferred goals (closed types) with their closing tactics. -/
meta initialize deferRecs : IO.Ref (Array (Expr × Syntax × MVarId)) ← IO.mkRef #[]

/-- Replay: the emitted deferred-goal theorems with their statements. -/
meta initialize deferLemmas : IO.Ref (Array (Name × Expr)) ← IO.mkRef #[]

/-- Replay: the deferred-goal theorems actually used. -/
meta initialize deferUsed : IO.Ref NameSet ← IO.mkRef {}

/-- `sok_defer_goal t`: `t`, or under `sok_defer` record / close the goal by its emitted theorem. -/
elab "sok_defer_goal " t:tactic : tactic => do
  let mode ← deferMode.get
  let part ← deferPart.get
  if mode == 0 || !(← Term.getDeclName?).any part.isPrefixOf then evalTactic t; return
  let s ← saveState
  let g ← getMainGoal
  let r? ← g.withContext do
    let fvs := (← getLCtx).foldl (init := #[]) fun a d =>
      if d.isImplementationDetail then a else a.push d.fvarId
    let (_, g') ← g.revert fvs (preserveOrder := true)
    let T ← instantiateMVars (← g'.getType)
    if T.hasMVar || T.hasFVar then return none
    return some (g', T)
  let some (g', T) := r? | s.restore; evalTactic t; return
  if mode == 1 then
    deferRecs.modify (·.push (T, t.raw, g))
    -- Record-run placeholder only: the record run's environment and messages are discarded, and
    -- only fully proven `dᵢ` (checked: no error, no `sorry`) are emitted. Allowlisted in
    -- `scripts/check_no_sorry.py`.
    g'.admit
    replaceMainGoal []
  else
    match (← deferLemmas.get).find? (fun (_, T') => T' == T) with
    | some (n, _) => g'.assign (mkConst n); deferUsed.modify (·.insert n); replaceMainGoal []
    | none => s.restore; evalTactic t

/-- `sok_in_defer`: succeeds iff the current declaration is the part being recorded / replayed
under `sok_defer` (where each `sok_defer_goal` subgoal gets its own heartbeat budget). Lets a leaf
tactic prefer splitting a large goal into deferred pieces over one whole-goal attempt. -/
elab "sok_in_defer" : tactic => do
  let mode ← deferMode.get
  let part ← deferPart.get
  unless mode != 0 && (← Term.getDeclName?).any part.isPrefixOf do
    throwError "sok_in_defer: not in a deferred part"

/-- `sok_split_sel`: `sok_split` with an optional `sok_emit p₁ … pₙ` selection (module docstring). -/
syntax (name := sokSplitSelCmd) (docComment)? "sok_split_sel " ident (ppSpace bracketedBinder)*
  " : " term " sok_pre " tactic " sok_with " term:max term:max term:max term:max term:max
  term:max " using " tactic " ; " (tactic)? " ; " tactic " sok_depth " num (" let_split")?
  (" sok_emit" (ppSpace ident)+)? (" sok_defer" (ppSpace ident)+)? : command

/-- Elaborator for `sok_split_sel` (arguments read positionally, as in `sok_split`). -/
@[command_elab sokSplitSelCmd] meta def elabSokSplitSel : CommandElab := fun stx => do
  let doc? := stx[0].getOptional?
  let id := stx[2]
  let bs := stx[3].getArgs
  let ty : Term := ⟨stx[5]⟩
  let some d := stx[22].isNatLit? | throwError "sok_split_sel: depth must be a numeral"
  let cfg : SplitCfg :=
    { pre := ⟨stx[7]⟩, H := ⟨stx[9]⟩, hH := ⟨stx[10]⟩, cap := ⟨stx[11]⟩,
      leaf := ⟨stx[16]⟩, cond := ← condOr stx[18], caps := ⟨stx[20]⟩, maxDepth := d,
      letSplit := !stx[23].isNone }
  -- `stx[24]` is the optional `sok_emit` group: a null node `[atom, idents]` when present.
  let emit : Array Name :=
    if stx[24].getNumArgs ≥ 2 then stx[24][1].getArgs.map (·.getId) else #[]
  unless stx[24].getNumArgs ≥ 2 || stx[24].getNumArgs == 0 do
    throwError "sok_split_sel: malformed sok_emit"
  -- An unknown `sok_emit` name is an error (below), so a typo cannot silently emit nothing.
  let B : Term := ⟨stx[12]⟩
  let N : Term := ⟨stx[13]⟩
  let e : Term := ⟨stx[14]⟩
  let root := (← getCurrNamespace) ++ id.getId
  -- `stx[25]`: the optional `sok_defer` group (exact part names, not subtrees).
  let defer : NameSet := if stx[25].getNumArgs ≥ 2 then
      stx[25][1].getArgs.foldl (fun s i => s.insert (root ++ i.getId)) {} else {}
  cfgStore.modify (·.insert root cfg)
  counterStore.modify (·.insert root 0)
  let (T, n) ← liftTermElabM <| withEnableInfoTree false do
    Term.elabBinders bs fun xs => do
      let t ← Term.elabType ty
      Term.synthesizeSyntheticMVarsNoPostponing
      let T ← instantiateMVars (← mkForallFVars xs t)
      if T.hasMVar || T.hasLevelParam then
        throwError "sok_split_sel: statement has metavariables or universe parameters"
      return (T, xs.size)
  let rd : PartData :=
    { type := T, nIntro := n, B := B, N := N, e := e, depth := 0, root := root,
      children := #[] }
  partStore.modify (·.insert root rd)
  -- Statement phase (as in `sok_split`).
  let mut order : Array Name := #[]
  let mut todo : List Name := [root]
  while !todo.isEmpty do
    let nm := todo.head!
    todo := todo.tail!
    order := order.push nm
    elabCommand (← `(command| sok_dry_part $(mkIdent nm)))
    let some pd := (← partStore.get).find? nm | throwError "sok_split_sel: lost part {nm}"
    todo := pd.children.toList ++ todo
  -- `sok_defer` names are keyed to the part numbering of the statement phase (which depends on
  -- e.g. `sok_walk.wideCut`): an unknown name is an error, so a renumbering cannot go unnoticed.
  if stx[25].getNumArgs ≥ 2 then
    for i in stx[25][1].getArgs do
      unless order.contains (root ++ i.getId) do
        throwErrorAt i "sok_split_sel: unknown sok_defer part {i.getId}"
  -- Selection: the subtrees of the `sok_emit` parts (every part if none).
  let mut sel : NameSet := {}
  if emit.isEmpty then
    sel := order.foldl (·.insert ·) {}
  else
    let mut pend : List Name := (emit.map (root ++ ·)).toList
    while !pend.isEmpty do
      let nm := pend.head!
      pend := pend.tail!
      let some pd := (← partStore.get).find? nm | throwError "sok_split_sel: unknown part {nm}"
      sel := sel.insert nm
      pend := pd.children.toList ++ pend
  -- Theorem phase: children first, the root last; parts already declared are skipped.
  for nm in order.reverse do
    unless sel.contains nm do continue
    if (← getEnv).contains nm then continue
    let nmId := mkIdent (`_root_ ++ nm)
    let key := mkIdent nm
    if nm == root then
      match doc? with
      | some doc =>
        elabCommand (← `(command| $(⟨doc⟩):docComment theorem $nmId : sok_stmt% $key := by
          sok_part $key))
      | none => elabCommand (← `(command| theorem $nmId : sok_stmt% $key := by sok_part $key))
    else if defer.contains nm then
      -- 1. record (environment and messages discarded)
      deferRecs.set #[]
      deferPart.set nm
      deferMode.set 1
      let recs ← try
          liftTermElabM <| withoutModifyingEnv <| Term.withDeclName nm <| Term.withoutErrToSorry do
            let T ← Term.elabType (← `(sok_stmt% $key))
            let mv ← mkFreshExprSyntheticOpaqueMVar T
            -- runtime exceptions (heartbeats, recursion) too: a failed record run only loses records
            tryCatchRuntimeEx (discard <| Tactic.run mv.mvarId! (evalTactic (← `(tactic| sok_part $key))))
              fun _ => pure ()
            let rs ← (← deferRecs.get).filterM fun (_, _, g) => g.isAssigned
            Core.resetMessageLog
            -- the same goal can occur several times; keep its first record only
            return rs.foldl (init := #[]) fun a (T, t, _) =>
              if a.any (·.1 == T) then a else a.push (T, t)
        finally
          deferMode.set 0
          deferRecs.set #[]
          deferPart.set .anonymous
      if recs.isEmpty then
        logWarning m!"sok_defer: no deferred goals recorded for {nm}"
      -- 2. one theorem per recorded goal, added only if fully proved
      let mut lemmas : Array (Name × Expr) := #[]
      for i in [0:recs.size] do
        let (T, t) := recs[i]!
        let ln := nm ++ Name.mkSimple s!"d{i}"
        let ok ← liftTermElabM <| Term.withoutErrToSorry do
            unless T.getUsedConstants.all (← getEnv).contains do return false
            let s ← saveState
            -- `tryCatchRuntimeEx`: a heartbeat timeout in `t` only means this piece is not emitted
            -- (the replay then runs `t` inline); it must not abort the whole command
            let pf? ← tryCatchRuntimeEx (do
                let mv ← mkFreshExprSyntheticOpaqueMVar T
                -- intro first and run `t` under the intro'd context: some closers elaborate their
                -- term arguments in the ambient local context rather than the main goal's
                let (_, g) ← mv.mvarId!.introNP (getIntrosSize T)
                let rest ← g.withContext <| Tactic.run g (evalTactic t)
                Term.synthesizeSyntheticMVarsNoPostponing
                let pf ← instantiateMVars mv
                if !rest.isEmpty || (← Core.getMessageLog).hasErrors || pf.hasSorry || pf.hasMVar ||
                    pf.hasFVar then
                  pure none
                else pure (some pf))
              fun _ => pure none
            match pf? with
            | some pf =>
              tryCatchRuntimeEx (do
                  addDecl (.thmDecl { name := ln, levelParams := [], type := T, value := pf })
                  pure true)
                fun _ => do s.restore; Core.resetMessageLog; pure false
            | none => s.restore; Core.resetMessageLog; pure false
        if ok then lemmas := lemmas.push (ln, T)
      -- 3. replay
      deferLemmas.set lemmas
      deferUsed.set {}
      deferPart.set nm
      deferMode.set 2
      try
        elabCommand (← `(command| set_option Elab.async false in
          theorem $nmId : sok_stmt% $key := by sok_part $key))
      finally
        deferMode.set 0
        deferPart.set .anonymous
        deferLemmas.set #[]
      let used ← deferUsed.get
      for (ln, _) in lemmas do
        unless used.contains ln do logWarning m!"sok_defer: {ln} unused in the replay of {nm}"
    else
      elabCommand (← `(command| theorem $nmId : sok_stmt% $key := by sok_part $key))

end Computational.Proofs.WordRAM.Compile.AuthHmArmSplitSel
