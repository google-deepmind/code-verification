/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2.Unwind
public import ProofLib.Arm64.V4.Arm64Abi
public import ProofLib.Arm64.V4.Arm64AtomTypes
public import ProofLib.Arm64.V4.Arm64Rules
public import ProofLib.Arm64.V4.Arm64RulesMemExt
public import ProofLib.Arm64.V4.Arm64StackProbe
public import ProofLib.Arm64.Core.Lo12Reloc
public import ProofLib.Arm64.Core.ObjUnit
public import ProofLib.Arm64.V4.Arm64AtomBridge.Checkers

import ProofLib.Arm64.BV.Decode
import ProofLib.Core.V4.L1.Prologue
import ProofLib.Core.V4.WP.Algebra
import ProofLib.Arm64.Effects.Hoare
import ProofLib.Core.IPM.Dsl
import ProofLib.Arm64.Logic.World
import ProofLib.Arm64.Sep.Tactics
meta import Lean

/-!
# `Arm64AtomBridge.SavedRetCore`

Internal `solve_saved_ret` tactic and `SavedMap`/`RetState` preservation lemmas.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.V4

open _root_.Arm64
open ProofLib.V4
open ProofLib.V4.L1
open AtomSep
open AtomSep.ObjLink
open AtomSep.ABI.V2
open AtomSep.Effects
open AtomSep.IPM

public section

abbrev SavedRetEq (st st' : Arm64StepState) : Prop :=
  st'.savedMap = st.savedMap ∧ st'.retState = st.retState


end -- public section

private theorem option_map_eq_some_mp {α β : Type} {f : α → β} {o : Option α} {b : β}
    (h : o.map f = some b) : ∃ x, o = some x ∧ f x = b :=
  Option.map_eq_some_iff.mp h

open Lean Meta Elab Tactic in
private meta partial def solveSavedRetWorklist (hName : Name) (extraLemmas : Array Name)
    (fuel : Nat) (mvarId : MVarId) : MetaM (List MVarId) := do
  if fuel == 0 then return [mvarId]
  mvarId.withContext do
    -- Quick check: is the goal already `⟨rfl, rfl⟩`?
    let targetRaw ← instantiateMVars (← mvarId.getType)
    let target ← withTransparency .reducible (whnf targetRaw)
    if let some (p, q) := target.and? then
      if let (some (_, a, b), some (_, c, d)) := (p.eq?, q.eq?) then
        if (← isDefEq a b) && (← isDefEq c d) then
          let p1 ← mkEqRefl a
          let p2 ← mkEqRefl c
          mvarId.assign (← mkAppM ``And.intro #[p1, p2])
          return []
    let lctx ← getLCtx
    let some ldecl := lctx.findFromUserName? hName | return [mvarId]
    let ty ← instantiateMVars ldecl.type
    let some (eqType, lhsRaw, rhs) := ty.eq? | return [mvarId]
    let lhs := lhsRaw.consumeMData.headBeta.consumeMData
    -- 1. Strip outer `let`/`have` without inlining `v` (except `Arm64StepState` / `Option Arm64StepState`)
    if let .letE n t v b _ := lhs then
      if t.isConstOf ``Arm64StepState ||
          (t.isAppOfArity ``Option 1 && t.appArg!.isConstOf ``Arm64StepState) then
        let lvl ← getLevel eqType
        let newTy := mkApp3 (mkConst ``Eq [lvl]) eqType (b.instantiate1 v) rhs
        let m1 ← mvarId.replaceLocalDeclDefEq ldecl.fvarId newTy
        return ← solveSavedRetWorklist hName extraLemmas (fuel - 1) m1
      let eqType' := eqType.liftLooseBVars 0 1
      let rhs' := rhs.liftLooseBVars 0 1
      let target' := targetRaw.liftLooseBVars 0 1
      let lvl ← getLevel eqType
      let eqExpr := mkApp3 (mkConst ``Eq [lvl]) eqType' b rhs'
      let newTarget := mkForall n .default t (mkForall hName .default eqExpr target')
      let newMVar ← mkFreshExprSyntheticOpaqueMVar newTarget (← mvarId.getTag)
      mvarId.assign (mkApp2 newMVar v (mkFVar ldecl.fvarId))
      let (_, m1) ← newMVar.mvarId!.intro1P
      let (_, m2) ← m1.intro1P
      let m3 ← m2.tryClear ldecl.fvarId
      return ← solveSavedRetWorklist hName extraLemmas (fuel - 1) m3
    -- 2. `none = some _` -> closed in O(1)
    if lhs.isAppOf ``Option.none then
      match ← injection mvarId ldecl.fvarId with
      | .solved => return []
      | .subgoal m' _ _ => return [m']
    -- 3. `some x = some y` or `(x1, x2) = (y1, y2)` -> inject & close
    if lhs.isAppOf ``Option.some || lhs.isAppOf ``Prod.mk then
      let tryClose (m : MVarId) : MetaM (List MVarId) := do
        let rec unpack (m0 : MVarId) (fv : FVarId) (d : Nat) : MetaM (List MVarId) := do
          if d == 0 then return [m0]
          m0.withContext do
            let fty ← instantiateMVars (← fv.getType)
            if let some (_, a, b) := fty.eq? then
              let a' := a.consumeMData.headBeta.consumeMData
              if a'.isAppOf ``Option.some || a'.isAppOf ``Prod.mk then
                match ← injection m0 fv with
                | .solved => return []
                | .subgoal m1 eqs _ =>
                    let mut goals := [m1]
                    for eqFv in eqs do
                      let mut nextGoals := []
                      for g in goals do
                        nextGoals := nextGoals ++ (← unpack g eqFv (d - 1))
                      goals := nextGoals
                    return goals
              else if b.isFVar then
                try
                  let m1 ← subst m0 fv
                  return [m1]
                catch _ => return [m0]
              else if a.isFVar then
                try
                  let m1 ← subst m0 fv
                  return [m1]
                catch _ => return [m0]
            return [m0]
        let rem ← unpack m ldecl.fvarId 8
        let mut final := []
        for g in rem do
          let solved ← g.withContext do
            let gtRaw ← instantiateMVars (← g.getType)
            let gt ← withTransparency .reducible (whnf gtRaw)
            if let some (p, q) := gt.and? then
              if let (some (_, a, b), some (_, c, d)) := (p.eq?, q.eq?) then
                if (← isDefEq a b) && (← isDefEq c d) then
                  g.assign (← mkAppM ``And.intro #[← mkEqRefl a, ← mkEqRefl c])
                  return true
            for lem in extraLemmas do
              for d in ← getLCtx do
                if !d.isImplementationDetail then
                  let s ← saveState
                  try
                    let proof ← mkAppM lem #[mkFVar d.fvarId]
                    if ← isDefEq (← inferType proof) gtRaw then
                      g.assign proof
                      return true
                  catch _ => pure ()
                  restoreState s
            return false
          if !solved then final := final ++ [g]
        return final
      return ← tryClose mvarId
    -- 4. `Option.map f x = some y` -> apply `option_map_eq_some_mp`
    if lhs.isAppOf ``Option.map then
      let hMap ← mkAppM ``option_map_eq_some_mp #[mkFVar ldecl.fvarId]
      let m1 ← mvarId.assert (Name.mkSimple "hMapEx") (← inferType hMap) hMap
      let (fvEx, m2) ← m1.intro1P
      let subgoals ← m2.cases fvEx
      let mut out := []
      for sg in subgoals do
        let (fvAnd, m3) := (sg.fields[1]!.fvarId!, sg.mvarId)
        let subgoals2 ← m3.cases fvAnd
        for sg2 in subgoals2 do
          let fvEq := sg2.fields[1]!.fvarId!
          let m4 ← sg2.mvarId.withContext do
            let m4a ← sg2.mvarId.tryClear ldecl.fvarId
            let m4b ← m4a.assert hName (← fvEq.getType) (mkFVar fvEq)
            let (_, m4c) ← m4b.intro1P
            pure m4c
          out := out ++ (← solveSavedRetWorklist hName extraLemmas (fuel - 1) m4)
      return out
    -- 5. Try extra helper lemmas directly on `h`
    for lem in extraLemmas do
      let s ← saveState
      try
        let proof ← mkAppM lem #[mkFVar ldecl.fvarId]
        if ← isDefEq (← inferType proof) targetRaw then
          mvarId.assign proof
          return []
      catch _ => pure ()
      restoreState s
    -- 6. Split outer `match`/`if` in `h`
    if let some subgoals ← Lean.Meta.splitLocalDecl? mvarId ldecl.fvarId then
      let mut out := []
      for g in subgoals do
        out := out ++ (← solveSavedRetWorklist hName extraLemmas (fuel - 1) g)
      return out
    return [mvarId]

local syntax (name := solveSavedRetTac) "solve_saved_ret" ident ident* : tactic

@[local tactic solveSavedRetTac]
private meta def evalSolveSavedRet : Lean.Elab.Tactic.Tactic := fun stx =>
  match stx with
  | `(tactic| solve_saved_ret $h:ident $lems:ident*) => do
      let lemNames ← lems.mapM fun id => Lean.resolveGlobalConstNoOverload id
      let mvarId ← Lean.Elab.Tactic.getMainGoal
      let rem ← solveSavedRetWorklist h.getId lemNames 40 mvarId
      Lean.Elab.Tactic.replaceMainGoal rem
  | _ => Lean.Elab.throwUnsupportedSyntax

private theorem finishFlagRule_saved_ret {cc : CallConv Arm64Loc} {st st' : Arm64StepState}
    {ops preOps : List Op} {baseLm : LocMap Arm64Loc} {e : FlagEmit}
    {updates : List (Arm64Loc × FlagHandle)}
    (h : finishFlagRule cc st ops preOps baseLm e updates = some st') : SavedRetEq st st' := by
  unfold finishFlagRule at h; solve_saved_ret h

private theorem checkArm64FlagsInsn_saved_ret {lm : LeakModel} {cc : CallConv Arm64Loc}
    {insn : _root_.Arm64.Instr} {st st' : Arm64StepState} {ops : List Op}
    (h : checkArm64FlagsInsn lm cc insn st ops = some st') : SavedRetEq st st' := by
  unfold checkArm64FlagsInsn at h
  solve_saved_ret h finishFlagRule_saved_ret

private theorem arm64AluGprCheck_saved_ret {cc : CallConv Arm64Loc} {rd : Reg}
    {st st' : Arm64StepState} {ops : List Op} {exp? : Option (List Op)}
    (h : arm64AluGprCheck cc rd st ops exp? = some st') : SavedRetEq st st' := by
  unfold arm64AluGprCheck at h; solve_saved_ret h

private theorem checkArm64SimdInsDupPure_saved_ret {cc : CallConv Arm64Loc}
    {q op : Bool} {imm5 : BitVec 5} {imm4 : BitVec 4}
    {rn rd : VReg} {st st' : Arm64StepState} {ops : List Op}
    (h : checkArm64SimdInsDupPure cc q op imm5 imm4 rn rd st ops = some st') : SavedRetEq st st' := by
  unfold checkArm64SimdInsDupPure at h; solve_saved_ret h

private theorem checkArm64AluInsn_saved_ret {lm : LeakModel} {cc : CallConv Arm64Loc}
    {insn : _root_.Arm64.Instr} {st st' : Arm64StepState} {ops : List Op}
    (h : checkArm64AluInsn lm cc insn st ops = some st') : SavedRetEq st st' := by
  unfold checkArm64AluInsn at h
  solve_saved_ret h arm64AluGprCheck_saved_ret checkArm64SimdInsDupPure_saved_ret

private theorem checkLdrInsn_saved_ret {cc : CallConv Arm64Loc} {w : RegWidth} {sz : MemWidth}
    {signed : Bool} {rt : Reg} {addr : AddrMode} {st st' : Arm64StepState} {ops : List Op}
    (h : checkLdrInsn cc w sz signed rt addr st ops = some st') : SavedRetEq st st' := by
  unfold checkLdrInsn at h; solve_saved_ret h

private theorem checkStrInsn_saved_ret {cc : CallConv Arm64Loc} {sz : MemWidth}
    {rt : Reg} {addr : AddrMode} {st st' : Arm64StepState} {ops : List Op}
    (h : checkStrInsn cc sz rt addr st ops = some st') : SavedRetEq st st' := by
  unfold checkStrInsn at h; solve_saved_ret h

private theorem checkLdp32Insn_saved_ret {cc : CallConv Arm64Loc} {w : RegWidth} {signed : Bool}
    {rt1 rt2 : Reg} {addr : AddrMode} {st st' : Arm64StepState} {ops : List Op}
    (h : checkLdp32Insn cc w signed rt1 rt2 addr st ops = some st') : SavedRetEq st st' := by
  unfold checkLdp32Insn at h; solve_saved_ret h

private theorem checkStp32Insn_saved_ret {cc : CallConv Arm64Loc}
    {rt1 rt2 : Reg} {addr : AddrMode} {st st' : Arm64StepState} {ops : List Op}
    (h : checkStp32Insn cc rt1 rt2 addr st ops = some st') : SavedRetEq st st' := by
  unfold checkStp32Insn at h; solve_saved_ret h

private theorem checkSpAdjustInsn_saved_ret {op : AddSubOp} {imm12 : BitVec 12} {shift12 : Bool}
    {st st' : Arm64StepState} {ops : List Op}
    (h : checkSpAdjustInsn op imm12 shift12 st ops = some st') : SavedRetEq st st' := by
  unfold checkSpAdjustInsn at h; solve_saved_ret h

private theorem checkLdxrInsn_saved_ret {cc : CallConv Arm64Loc} {sz : MemWidth} {acq : Bool}
    {rn rt : Reg} {st st' : Arm64StepState} {ops : List Op}
    (h : checkLdxrInsn cc sz acq rn rt st ops = some st') : SavedRetEq st st' := by
  unfold checkLdxrInsn at h; solve_saved_ret h

private theorem checkLdarInsn_saved_ret {cc : CallConv Arm64Loc} {sz : MemWidth}
    {rn rt : Reg} {st st' : Arm64StepState} {ops : List Op}
    (h : checkLdarInsn cc sz rn rt st ops = some st') : SavedRetEq st st' := by
  unfold checkLdarInsn at h; solve_saved_ret h

private theorem checkStlrInsn_saved_ret {sz : MemWidth}
    {rn rt : Reg} {st st' : Arm64StepState} {ops : List Op}
    (h : checkStlrInsn sz rn rt st ops = some st') : SavedRetEq st st' := by
  unfold checkStlrInsn at h; solve_saved_ret h

public section

theorem checkArm64StxrInsn_saved_ret {lm : LeakModel} {cc : CallConv Arm64Loc}
    {insn : _root_.Arm64.Instr} {st st' : Arm64StepState} {ops : List Op}
    (h : checkArm64StxrInsn lm cc insn st ops = some st') : SavedRetEq st st' := by
  unfold checkArm64StxrInsn at h; solve_saved_ret h

end -- public section

private theorem checkCasInsn_saved_ret {lm : LeakModel} {cc : CallConv Arm64Loc} {sz : MemWidth}
    {acq rel : Bool} {rs rn rt : Reg} {st st' : Arm64StepState} {ops : List Op}
    (h : checkCasInsn lm cc sz acq rel rs rn rt st ops = some st') : SavedRetEq st st' := by
  unfold checkCasInsn at h; solve_saved_ret h

private theorem checkAtomicRmwInsn_saved_ret {lm : LeakModel} {cc : CallConv Arm64Loc}
    {op : AtomicOp} {sz : MemWidth} {acq rel : Bool} {rs rn rt : Reg}
    {st st' : Arm64StepState} {ops : List Op}
    (h : checkAtomicRmwInsn lm cc op sz acq rel rs rn rt st ops = some st') : SavedRetEq st st' := by
  unfold checkAtomicRmwInsn at h; solve_saved_ret h

private theorem checkAdrInsn_saved_ret {cc : CallConv Arm64Loc} {pc : BitVec 64} {page : Bool}
    {rd : Reg} {offset : BitVec 64} {st st' : Arm64StepState} {ops : List Op}
    (h : checkAdrInsn cc pc page rd offset st ops = some st') : SavedRetEq st st' := by
  unfold checkAdrInsn at h; solve_saved_ret h

private theorem checkArm64MemInsn_saved_ret {lm : LeakModel} {cc : CallConv Arm64Loc}
    {pc : BitVec 64} {insn : _root_.Arm64.Instr} {st st' : Arm64StepState} {ops : List Op}
    (h : checkArm64MemInsn lm cc pc insn st ops = some st') : SavedRetEq st st' := by
  unfold checkArm64MemInsn at h
  split at h
  · exact checkLdrInsn_saved_ret h
  · exact checkStrInsn_saved_ret h
  · exact checkLdp32Insn_saved_ret h
  · exact checkStp32Insn_saved_ret h
  · exact checkSpAdjustInsn_saved_ret h
  · exact checkLdxrInsn_saved_ret h
  · exact checkLdarInsn_saved_ret h
  · exact checkStlrInsn_saved_ret h
  · exact checkArm64StxrInsn_saved_ret h
  · exact checkCasInsn_saved_ret h
  · exact checkAtomicRmwInsn_saved_ret h
  · exact checkAdrInsn_saved_ret h
  · cases h

private theorem checkLdrSimdInsn_saved_ret {cc : CallConv Arm64Loc} {sz : SimdMemSize}
    {vt : VReg} {addr : AddrMode} {st st' : Arm64StepState} {ops : List Op}
    (h : checkLdrSimdInsn cc sz vt addr st ops = some st') : SavedRetEq st st' := by
  unfold checkLdrSimdInsn at h; solve_saved_ret h

private theorem checkStrSimdInsn_saved_ret {cc : CallConv Arm64Loc} {sz : SimdMemSize}
    {vt : VReg} {addr : AddrMode} {st st' : Arm64StepState} {ops : List Op}
    (h : checkStrSimdInsn cc sz vt addr st ops = some st') : SavedRetEq st st' := by
  unfold checkStrSimdInsn at h; solve_saved_ret h

private theorem checkLdpSimdInsn_saved_ret {cc : CallConv Arm64Loc} {sz : SimdMemSize}
    {vt1 vt2 : VReg} {addr : AddrMode} {st st' : Arm64StepState} {ops : List Op}
    (h : checkLdpSimdInsn cc sz vt1 vt2 addr st ops = some st') : SavedRetEq st st' := by
  unfold checkLdpSimdInsn at h; solve_saved_ret h

private theorem checkStpSimdInsn_saved_ret {cc : CallConv Arm64Loc} {sz : SimdMemSize}
    {vt1 vt2 : VReg} {addr : AddrMode} {st st' : Arm64StepState} {ops : List Op}
    (h : checkStpSimdInsn cc sz vt1 vt2 addr st ops = some st') : SavedRetEq st st' := by
  unfold checkStpSimdInsn at h; solve_saved_ret h

private theorem checkSimdLd4Insn_saved_ret {cc : CallConv Arm64Loc} {isLoad q : Bool}
    {size : BitVec 2} {selem : Nat} {rn : Reg} {postIdx : Bool} {vt : VReg}
    {st st' : Arm64StepState} {ops : List Op}
    (h : checkSimdLd4Insn cc isLoad q size selem rn postIdx vt st ops = some st') : SavedRetEq st st' := by
  unfold checkSimdLd4Insn at h; solve_saved_ret h

private theorem checkSimdStructPostIdx_saved_ret {cc : CallConv Arm64Loc} {st st' : Arm64StepState}
    {rnLoc : Arm64Loc} {eaVar : VarId} {postIdx : Bool} {rm : BitVec 5}
    {totalBytes pushed : Nat} {lm : LocMap Arm64Loc} {restOps : List Op}
    (h : checkSimdStructPostIdx cc st rnLoc eaVar postIdx rm totalBytes pushed lm restOps = some st') :
    SavedRetEq st st' := by
  unfold checkSimdStructPostIdx at h; solve_saved_ret h

private theorem checkSimdLdStMultiGenInsn_saved_ret {cc : CallConv Arm64Loc} {isLoad q : Bool}
    {size : BitVec 2} {selem : Nat} {rn : Reg} {postIdx : Bool} {rm : BitVec 5} {vt : VReg}
    {st st' : Arm64StepState} {ops : List Op}
    (h : checkSimdLdStMultiGenInsn cc isLoad q size selem rn postIdx rm vt st ops = some st') :
    SavedRetEq st st' := by
  unfold checkSimdLdStMultiGenInsn at h; solve_saved_ret h checkSimdStructPostIdx_saved_ret

private theorem checkSimdLd1rInsn_saved_ret {cc : CallConv Arm64Loc} {q : Bool} {size : BitVec 2}
    {rn : Reg} {postIdx : Bool} {rm : BitVec 5} {vt : VReg}
    {st st' : Arm64StepState} {ops : List Op}
    (h : checkSimdLd1rInsn cc q size rn postIdx rm vt st ops = some st') : SavedRetEq st st' := by
  unfold checkSimdLd1rInsn at h; solve_saved_ret h checkSimdStructPostIdx_saved_ret

private theorem checkSimdLdSt1SingleInsn_saved_ret {cc : CallConv Arm64Loc} {isLoad q postIdx : Bool}
    {rm : BitVec 5} {opcode : BitVec 3} {sBit : Bool} {size : BitVec 2} {rn : Reg} {vt : VReg}
    {st st' : Arm64StepState} {ops : List Op}
    (h : checkSimdLdSt1SingleInsn cc isLoad q postIdx rm opcode sBit size rn vt st ops = some st') :
    SavedRetEq st st' := by
  unfold checkSimdLdSt1SingleInsn at h; solve_saved_ret h checkSimdStructPostIdx_saved_ret

private theorem checkSt1SinglePostInsn_saved_ret {cc : CallConv Arm64Loc} {q : Bool}
    {rm : BitVec 5} {opcode : BitVec 3} {sBit : Bool} {size : BitVec 2} {rn : Reg} {vt : VReg}
    {st st' : Arm64StepState} {ops : List Op}
    (h : checkSt1SinglePostInsn cc q rm opcode sBit size rn vt st ops = some st') :
    SavedRetEq st st' :=
  checkSimdLdSt1SingleInsn_saved_ret h

private theorem checkSimdLdSt1MultiInsn_saved_ret {cc : CallConv Arm64Loc} {isLoad q : Bool}
    {nregs : Nat} {rn : Reg} {postIdx : Bool} {rm : BitVec 5} {vt : VReg}
    {st st' : Arm64StepState} {ops : List Op}
    (h : checkSimdLdSt1MultiInsn cc isLoad q nregs rn postIdx rm vt st ops = some st') :
    SavedRetEq st st' := by
  unfold checkSimdLdSt1MultiInsn at h; solve_saved_ret h checkSimdStructPostIdx_saved_ret

private theorem checkArm64SimdMemInsn_saved_ret {lm : LeakModel} {cc : CallConv Arm64Loc}
    {insn : _root_.Arm64.Instr} {st st' : Arm64StepState} {ops : List Op}
    (h : checkArm64SimdMemInsn lm cc insn st ops = some st') : SavedRetEq st st' := by
  unfold checkArm64SimdMemInsn at h
  split at h
  · exact checkLdrSimdInsn_saved_ret h
  · exact checkStrSimdInsn_saved_ret h
  · exact checkLdpSimdInsn_saved_ret h
  · exact checkStpSimdInsn_saved_ret h
  · split at h
    · rename_i hLd4; simp only [Option.some.injEq] at h; subst h; exact checkSimdLd4Insn_saved_ret hLd4
    · exact checkSimdLdStMultiGenInsn_saved_ret h
  · exact checkSimdLd1rInsn_saved_ret h
  · exact checkSimdLdSt1SingleInsn_saved_ret h
  · exact checkSt1SinglePostInsn_saved_ret h
  · exact checkSimdLdSt1MultiInsn_saved_ret h
  · cases h

public section

theorem checkArm64Insn_saved_ret {lm : LeakModel} {cc : CallConv Arm64Loc}
    {pc : BitVec 64} {insn : _root_.Arm64.Instr} {st st' : Arm64StepState} {ops : List Op}
    (h : checkArm64Insn lm cc pc insn st ops = some st') : SavedRetEq st st' := by
  unfold checkArm64Insn at h
  split at h
  · rename_i h1; simp only [Option.some.injEq] at h; subst h; exact checkArm64AluInsn_saved_ret h1
  · split at h
    · rename_i h2; simp only [Option.some.injEq] at h; subst h; exact checkArm64FlagsInsn_saved_ret h2
    · split at h
      · rename_i h3; simp only [Option.some.injEq] at h; subst h; exact checkArm64MemInsn_saved_ret h3
      · exact checkArm64SimdMemInsn_saved_ret h

end -- public section

private theorem checkSpAllocaAddrInsn_saved_ret {cc : CallConv Arm64Loc} {localBaseOff : Int}
    {insn : _root_.Arm64.Instr} {st st' : Arm64StepState} {ops : List Op}
    (h : checkSpAllocaAddrInsn cc localBaseOff insn st ops = some st') : SavedRetEq st st' := by
  unfold checkSpAllocaAddrInsn at h; solve_saved_ret h

private theorem checkSpAllocaMemInsn_saved_ret {cc : CallConv Arm64Loc} {localBaseOff : Int}
    {insn : _root_.Arm64.Instr} {st st' : Arm64StepState} {ops : List Op}
    (h : checkSpAllocaMemInsn cc localBaseOff insn st ops = some st') : SavedRetEq st st' := by
  unfold checkSpAllocaMemInsn at h; solve_saved_ret h;
  all_goals (rename_i hCompact; solve_saved_ret hCompact)

private theorem checkLdp64Insn_saved_ret {cc : CallConv Arm64Loc} {rt1 rt2 : Reg} {addr : AddrMode}
    {st st' : Arm64StepState} {ops : List Op}
    (h : checkLdp64Insn cc rt1 rt2 addr st ops = some st') : SavedRetEq st st' := by
  unfold checkLdp64Insn at h; solve_saved_ret h

private theorem checkStp64Insn_saved_ret {cc : CallConv Arm64Loc} {rt1 rt2 : Reg} {addr : AddrMode}
    {st st' : Arm64StepState} {ops : List Op}
    (h : checkStp64Insn cc rt1 rt2 addr st ops = some st') : SavedRetEq st st' := by
  unfold checkStp64Insn at h; solve_saved_ret h

private theorem checkLdp32PairInsn_saved_ret {cc : CallConv Arm64Loc} {signed : Bool}
    {rt1 rt2 : Reg} {addr : AddrMode} {st st' : Arm64StepState} {ops : List Op}
    (h : checkLdp32PairInsn cc signed rt1 rt2 addr st ops = some st') : SavedRetEq st st' := by
  unfold checkLdp32PairInsn at h; solve_saved_ret h

private theorem checkStp32PairInsn_saved_ret {cc : CallConv Arm64Loc}
    {rt1 rt2 : Reg} {addr : AddrMode} {st st' : Arm64StepState} {ops : List Op}
    (h : checkStp32PairInsn cc rt1 rt2 addr st ops = some st') : SavedRetEq st st' := by
  unfold checkStp32PairInsn at h; solve_saved_ret h

public section

theorem checkArm64FramePtrSetup_saved_ret {cc : CallConv Arm64Loc}
    {insn : _root_.Arm64.Instr} {st st' : Arm64StepState} {ops : List Op}
    (h : checkArm64FramePtrSetup cc insn st ops = some st') : SavedRetEq st st' := by
  unfold checkArm64FramePtrSetup at h; solve_saved_ret h

theorem checkArm64MemExtInsn_saved_ret {cc : CallConv Arm64Loc} {localBaseOff? : Option Int}
    {insn : _root_.Arm64.Instr} {st st' : Arm64StepState} {ops : List Op}
    (h : checkArm64MemExtInsn cc localBaseOff? insn st ops = some st') : SavedRetEq st st' := by
  unfold checkArm64MemExtInsn at h
  cases localBaseOff? with
  | some lb =>
      dsimp only at h
      split at h
      · rename_i h1; simp only [Option.some.injEq] at h; subst h; exact checkSpAllocaAddrInsn_saved_ret h1
      · split at h
        · rename_i h2; simp only [Option.some.injEq] at h; subst h; exact checkSpAllocaMemInsn_saved_ret h2
        · split at h
          · exact checkLdp64Insn_saved_ret h
          · exact checkLdp32PairInsn_saved_ret h
          · exact checkStp64Insn_saved_ret h
          · exact checkStp32PairInsn_saved_ret h
          · cases h
  | none =>
      dsimp only at h
      split at h
      · exact checkLdp64Insn_saved_ret h
      · exact checkLdp32PairInsn_saved_ret h
      · exact checkStp64Insn_saved_ret h
      · exact checkStp32PairInsn_saved_ret h
      · exact checkArm64FramePtrSetup_saved_ret h
      · cases h

theorem checkArm64AtomSingleAdrp_saved_ret {atom : CodeAtom} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {off : Nat} {st st' : Arm64StepState} {remOps opsRest : List Op}
    (h : checkArm64AtomSingleAdrp atom cc hints off st remOps = some (st', opsRest)) :
    SavedRetEq st st' := by
  unfold checkArm64AtomSingleAdrp at h; solve_saved_ret h

end -- public section

private theorem checkArm64AdrpAddPairReloc_saved_ret {cc : CallConv Arm64Loc}
    {i1 i2 : _root_.Arm64.Instr} {st st' : Arm64StepState} {ops : List Op} {sym : SymId} {add : Int}
    (h : checkArm64AdrpAddPairReloc cc i1 i2 st ops = some (sym, add, st')) : SavedRetEq st st' := by
  unfold checkArm64AdrpAddPairReloc at h; solve_saved_ret h

public section

theorem checkArm64AtomAdrpAdd_saved_ret {atom : CodeAtom} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {off : Nat} {r1 : RelocSite} {st st' : Arm64StepState} {op : Op}
    (h : checkArm64AtomAdrpAdd atom cc hints off r1 st op = some st') : SavedRetEq st st' := by
  unfold checkArm64AtomAdrpAdd at h; solve_saved_ret h checkArm64AdrpAddPairReloc_saved_ret

theorem checkArm64AtomSingleAddLo12_saved_ret {atom : CodeAtom} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {off : Nat} {st st' : Arm64StepState} {remOps opsRest : List Op}
    (h : checkArm64AtomSingleAddLo12 atom cc hints off st remOps = some (st', opsRest)) :
    SavedRetEq st st' := by
  unfold checkArm64AtomSingleAddLo12 at h; solve_saved_ret h

theorem checkArm64AtomLdstLo12_saved_ret {atom : CodeAtom} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {off : Nat} {st st' : Arm64StepState} {remOps opsRest : List Op}
    (h : checkArm64AtomLdstLo12 atom cc hints off st remOps = some (st', opsRest)) :
    SavedRetEq st st' := by
  unfold checkArm64AtomLdstLo12 at h; solve_saved_ret h

end -- public section

private theorem ldstLo12TailCheck_saved_ret {cc : CallConv Arm64Loc} {st st' : Arm64StepState}
    {tmpl : _root_.Arm64.Instr} {tailOps : List Op}
    (h : ldstLo12TailCheck cc st tmpl = some (tailOps, st')) : SavedRetEq st st' := by
  unfold ldstLo12TailCheck at h; solve_saved_ret h

public section

theorem checkArm64AtomLdstLo12Ext_saved_ret {atom : CodeAtom} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {off : Nat} {st st' : Arm64StepState} {remOps opsRest : List Op}
    (h : checkArm64AtomLdstLo12Ext atom cc hints off st remOps = some (st', opsRest)) :
    SavedRetEq st st' := by
  unfold checkArm64AtomLdstLo12Ext at h; solve_saved_ret h ldstLo12TailCheck_saved_ret

end -- public section

private theorem standaloneRelocOps?_saved_ret {atom : CodeAtom} {cc : CallConv Arm64Loc}
    {off : Nat} {r : RelocSite} {sym : SymId} {symAddend : Int}
    {st st' : Arm64StepState} {ops : List Op}
    (h : standaloneRelocOps? atom cc off r sym symAddend st = some (ops, st')) :
    SavedRetEq st st' := by
  unfold standaloneRelocOps? at h; solve_saved_ret h

public section

theorem checkArm64AtomStandaloneReloc_saved_ret {atom : CodeAtom} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {off : Nat} {r : RelocSite} {st st' : Arm64StepState}
    {remOps opsRest : List Op}
    (h : checkArm64AtomStandaloneReloc atom cc hints off r st remOps = some (st', opsRest)) :
    SavedRetEq st st' := by
  unfold checkArm64AtomStandaloneReloc at h; solve_saved_ret h standaloneRelocOps?_saved_ret

theorem checkArm64AtomAdrpGot_saved_ret {atom : CodeAtom} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {off : Nat} {st st' : Arm64StepState} {remOps opsRest : List Op}
    (h : checkArm64AtomAdrpGot atom cc hints off st remOps = some (st', opsRest)) :
    SavedRetEq st st' := by
  unfold checkArm64AtomAdrpGot at h; solve_saved_ret h

theorem checkArm64AtomGotPair_saved_ret {atom : CodeAtom} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {off : Nat} {st st' : Arm64StepState} {remOps opsRest : List Op}
    (h : checkArm64AtomGotPair atom cc hints off st remOps = some (st', opsRest)) :
    SavedRetEq st st' := by
  unfold checkArm64AtomGotPair at h; solve_saved_ret h

theorem checkArm64AtomGotLdr_saved_ret {atom : CodeAtom} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {off : Nat} {st st' : Arm64StepState} {remOps opsRest : List Op}
    (h : checkArm64AtomGotLdr atom cc hints off st remOps = some (st', opsRest)) :
    SavedRetEq st st' := by
  unfold checkArm64AtomGotLdr at h; solve_saved_ret h

theorem checkArm64AtomTlsDesc_saved_ret {atom : CodeAtom} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {off : Nat} {st st' : Arm64StepState} {op : Op}
    (h : checkArm64AtomTlsDesc atom cc hints off st op = some st') : SavedRetEq st st' := by
  unfold checkArm64AtomTlsDesc at h; solve_saved_ret h

theorem checkArm64AtomCall26D64_saved_ret {atom : CodeAtom} {ccTable : CallConvTable Arm64Loc}
    {cc : CallConv Arm64Loc} {hints : Arm64AtomHints} {off : Nat}
    {st st' : Arm64StepState} {op : Op}
    (h : checkArm64AtomCall26D64 atom ccTable cc hints off st op = some st') : SavedRetEq st st' := by
  unfold checkArm64AtomCall26D64 at h; solve_saved_ret h

theorem checkArm64AtomSelfCall_saved_ret {atom : CodeAtom} {ccTable : CallConvTable Arm64Loc}
    {cc : CallConv Arm64Loc} {hints : Arm64AtomHints} {off : Nat} {disp : BitVec 64}
    {st st' : Arm64StepState} {op : Op}
    (h : checkArm64AtomSelfCall atom ccTable cc hints off disp st op = some st') :
    SavedRetEq st st' := by
  unfold checkArm64AtomSelfCall at h; solve_saved_ret h

theorem checkArm64AtomBlr_saved_ret {ccTable : CallConvTable Arm64Loc}
    {cc : CallConv Arm64Loc} {hints : Arm64AtomHints} {off : Nat} {insn : _root_.Arm64.Instr}
    {st st' : Arm64StepState} {op : Op}
    (h : checkArm64AtomBlr ccTable cc hints off insn st op = some st') : SavedRetEq st st' := by
  unfold checkArm64AtomBlr at h; solve_saved_ret h

theorem checkArm64AtomSelfAdr_saved_ret {atom : CodeAtom} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {off : Nat} {insn : _root_.Arm64.Instr}
    {st st' : Arm64StepState} {op : Op}
    (h : checkArm64AtomSelfAdr atom cc hints off insn st op = some st') : SavedRetEq st st' := by
  unfold checkArm64AtomSelfAdr at h; solve_saved_ret h

theorem checkArm64StackProbeLoopWords_saved_ret {cc : CallConv Arm64Loc} {localBaseOff : Int}
    {insn0 : _root_.Arm64.Instr} {w1 w2 w3 w4 : BitVec 32}
    {st st' : Arm64StepState} {remOps opsRest : List Op}
    (h : checkArm64StackProbeLoopWords cc localBaseOff insn0 w1 w2 w3 w4 st remOps = some (st', opsRest)) :
    SavedRetEq st st' := by
  unfold checkArm64StackProbeLoopWords at h; solve_saved_ret h

theorem checkArm64AtomSvc_saved_ret {cc : CallConv Arm64Loc} {insn : _root_.Arm64.Instr}
    {st st' : Arm64StepState} {remOps opsRest : List Op}
    (h : checkArm64AtomSvc cc insn st remOps = some (st', opsRest)) : SavedRetEq st st' := by
  unfold checkArm64AtomSvc at h; solve_saved_ret h

theorem checkArm64AtomUndefLocs_saved_ret {cc : CallConv Arm64Loc} :
    ∀ {ls : List Arm64Loc} {st st' : Arm64StepState} {remOps opsRest : List Op},
      checkArm64AtomUndefLocs cc ls st remOps = some (st', opsRest) → SavedRetEq st st'
  | [], _, _, _, _, h => by simp only [checkArm64AtomUndefLocs, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; exact ⟨rfl, rfl⟩
  | _ :: ls, st, st', [], _, h => by simp [checkArm64AtomUndefLocs] at h
  | l :: ls, st, st', o :: rest, opsRest, h => by
      cases o <;> try (simp [checkArm64AtomUndefLocs] at h)
      have hEq := checkArm64AtomUndefLocs_saved_ret h.2
      exact ⟨hEq.1, hEq.2⟩

end -- public section

private theorem findArm64FlagsSplitAux_saved_ret {lm : LeakModel} {cc : CallConv Arm64Loc}
    {insn : _root_.Arm64.Instr} {st st' : Arm64StepState} :
    ∀ {revPref rem ops1 ops2 : List Op},
      findArm64FlagsSplitAux lm cc insn st revPref rem = some (st', ops1, ops2) → SavedRetEq st st'
  | revPref, [], ops1, ops2, h => by
      unfold findArm64FlagsSplitAux at h
      dsimp only at h
      split at h
      · rename_i hF; simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _, _⟩
        exact checkArm64FlagsInsn_saved_ret hF
      · cases h
  | revPref, op :: more, ops1, ops2, h => by
      unfold findArm64FlagsSplitAux at h
      dsimp only at h
      split at h
      · rename_i hF; simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _, _⟩
        exact checkArm64FlagsInsn_saved_ret hF
      · exact findArm64FlagsSplitAux_saved_ret h

public section

theorem checkArm64AtomSpFlagsStep_saved_ret {cc : CallConv Arm64Loc} {localBaseOff : Int}
    {insn : _root_.Arm64.Instr} {st st' : Arm64StepState} {remOps opsRest : List Op}
    (h : checkArm64AtomSpFlagsStep cc localBaseOff insn st remOps = some (st', opsRest)) :
    SavedRetEq st st' := by
  unfold checkArm64AtomSpFlagsStep findArm64FlagsSplit at h
  split at h <;> try (dsimp only at h; cases h)
  all_goals
    dsimp only at h
    split at h
    · cases h
    · cases remOps with
      | nil => cases h
      | cons op0 rest =>
          dsimp only at h
          split at h
          · split at h
            · rename_i st1 ops1 ops2 hF
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, _⟩
              have hEq := findArm64FlagsSplitAux_saved_ret hF
              exact ⟨hEq.1, hEq.2⟩
            · cases h
          · cases h

theorem checkArm64AtomGoFramePtrSetup_saved_ret {cc : CallConv Arm64Loc}
    {insn : _root_.Arm64.Instr} {st st' : Arm64StepState}
    (h : checkArm64AtomGoFramePtrSetup cc insn st = some st') : SavedRetEq st st' := by
  unfold checkArm64AtomGoFramePtrSetup at h; solve_saved_ret h

end -- public section

private theorem checkArm64AtomGoLargeEpilogueTail_saved_ret {cc : CallConv Arm64Loc}
    {deltaBv : BitVec 64} {insn : _root_.Arm64.Instr} {st st' : Arm64StepState}
    (h : checkArm64AtomGoLargeEpilogueTail cc deltaBv insn st = some st') : SavedRetEq st st' := by
  unfold checkArm64AtomGoLargeEpilogueTail at h; solve_saved_ret h

public section

theorem checkArm64AtomGoLargeEpilogue_saved_ret {cc : CallConv Arm64Loc}
    {i0 i1 : _root_.Arm64.Instr} {st st' : Arm64StepState}
    (h : checkArm64AtomGoLargeEpilogue cc i0 i1 st = some st') : SavedRetEq st st' := by
  unfold checkArm64AtomGoLargeEpilogue at h
  split at h
  · exact checkArm64AtomGoLargeEpilogueTail_saved_ret h
  · cases h

theorem checkArm64AtomGoLargeEpilogueMovk_saved_ret {cc : CallConv Arm64Loc}
    {i0 i1 i2 : _root_.Arm64.Instr} {st st' : Arm64StepState}
    (h : checkArm64AtomGoLargeEpilogueMovk cc i0 i1 i2 st = some st') : SavedRetEq st st' := by
  unfold checkArm64AtomGoLargeEpilogueMovk at h
  split at h
  · exact checkArm64AtomGoLargeEpilogueTail_saved_ret h
  · cases h


end -- public section

end ProofLib.Arm64.V4
