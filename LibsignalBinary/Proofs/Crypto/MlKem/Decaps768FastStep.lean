/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
public meta import Lean
public meta import ProofLib
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import

/-!
# Fast Register-Scrubbing Chunk Stepper for `Decaps768` (`Decaps768FastStep`)

Wraps `ntt768ChunkStepsCore` in 8-instruction unlatched micro-chunks and scrubs
`MachineRegs.readReg64 (... : MachineRegs) (Arm64.Reg.fromZRBits k)` plus closed
`BitVec.truncate` / `BitVec.zeroExtend` constants in `O(1)` via `AtomSep.Reaches.congr_pc_regs_ctx`,
preventing exponential `MachineRegs` record embedding across `mov wN, #imm; dup vM.8h, wN` chains
(`LibsignalBinary`).
-/

set_option autoImplicit false

public meta section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768FastStep

open Lean Meta Elab Tactic
open AtomSep.SymExecImpl (parseAtomPc? evalClosedBitVecNat? evalClosedNat? mkBv64OfNat bv64Type
  withStepperRecDepth withDeepSliceMode fmtHexOff)
open AtomSep.BlockChunkImpl (isGoalAtAtomStopOff)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step (ntt768ChunkStepsCore)

private def gprNames : Array Name := #[
  ``Arm64.Reg.x0, ``Arm64.Reg.x1, ``Arm64.Reg.x2, ``Arm64.Reg.x3, ``Arm64.Reg.x4,
  ``Arm64.Reg.x5, ``Arm64.Reg.x6, ``Arm64.Reg.x7, ``Arm64.Reg.x8, ``Arm64.Reg.x9,
  ``Arm64.Reg.x10, ``Arm64.Reg.x11, ``Arm64.Reg.x12, ``Arm64.Reg.x13, ``Arm64.Reg.x14,
  ``Arm64.Reg.x15, ``Arm64.Reg.x16, ``Arm64.Reg.x17, ``Arm64.Reg.x18, ``Arm64.Reg.x19,
  ``Arm64.Reg.x20, ``Arm64.Reg.x21, ``Arm64.Reg.x22, ``Arm64.Reg.x23, ``Arm64.Reg.x24,
  ``Arm64.Reg.x25, ``Arm64.Reg.x26, ``Arm64.Reg.x27, ``Arm64.Reg.x28, ``Arm64.Reg.x29,
  ``Arm64.Reg.x30, ``Arm64.Reg.sp]

private def resolveGprIdx? (r : Expr) : MetaM (Option Nat) := do
  let rc := r.cleanupAnnotations
  if rc.isConstOf ``Arm64.Reg.xzr then return some 31
  if let some nm := rc.constName? then
    if let some i := gprNames.idxOf? nm then
      if i < 31 then return some i
  if rc.isAppOfArity ``Arm64.Reg.fromZRBits 1 then
    if let some bv ← evalClosedBitVecNat? 5 (rc.getArg! 0) then
      return some bv.toNat
  return none

private abbrev ScrubM := MonadCacheT ExprStructEq Expr MetaM

private partial def scrubExprM (e : Expr) : ScrubM Expr :=
  checkCache { val := e : ExprStructEq } fun _ => do
    let c := e.cleanupAnnotations
    if c.isAppOfArity ``AtomSep.MachineRegs.readReg64 2 then
      let rb ← scrubExprM (c.getArg! 0)
      let reg := c.getArg! 1
      let rbc := rb.cleanupAnnotations
      if rbc.isAppOfArity ``AtomSep.MachineRegs.mk 35 then
        if let some idx ← (resolveGprIdx? reg : MetaM _) then
          if idx == 31 then return mkBv64OfNat 0
          if idx < 31 then return rbc.getArg! idx
      return mkApp2 c.getAppFn rb reg
    if c.isAppOfArity ``AtomSep.MachineRegs.readReg32 2 then
      let rb ← scrubExprM (c.getArg! 0)
      let reg := c.getArg! 1
      let rbc := rb.cleanupAnnotations
      if rbc.isAppOfArity ``AtomSep.MachineRegs.mk 35 then
        if let some idx ← (resolveGprIdx? reg : MetaM _) then
          if idx == 31 then return mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit 0)
          if idx < 31 then
            let v64 := rbc.getArg! idx
            if let some bv ← (evalClosedBitVecNat? 64 v64 : MetaM _) then
              return mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit (bv.toNat % (2 ^ 32)))
            return mkApp3 (mkConst ``BitVec.truncate) (mkNatLit 64) (mkNatLit 32) v64
      return mkApp2 c.getAppFn rb reg
    if c.isAppOfArity ``BitVec.truncate 3 || c.isAppOfArity ``BitVec.zeroExtend 3 ||
       c.isAppOfArity ``BitVec.setWidth 3 then
      let wIn := c.getArg! 0
      let wOut := c.getArg! 1
      let inner ← scrubExprM (c.getArg! 2)
      if let (some nIn, some nOut) := (← (evalClosedNat? wIn : MetaM _), ← (evalClosedNat? wOut : MetaM _)) then
        if let some bv ← (evalClosedBitVecNat? nIn inner : MetaM _) then
          let vOut := bv.toNat % (2 ^ nOut)
          if nOut == 64 then return mkBv64OfNat vOut
          return mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit nOut) (mkNatLit vOut)
      return mkApp3 c.getAppFn wIn wOut inner
    match e with
    | .app fn arg =>
      let fn' ← scrubExprM fn
      let arg' ← scrubExprM arg
      if fn' == fn && arg' == arg then return e else return mkApp fn' arg'
    | _ => return e

private def scrubExpr (e : Expr) : MetaM Expr :=
  (scrubExprM e).run

private def scrubGoalRegsInPlace (mvarId : MVarId) : MetaM MVarId :=
  mvarId.withContext do
    let goalTy := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    unless goalTy.isAppOfArity ``AtomSep.Reaches 4 do return mvarId
    let onExit := goalTy.getArg! 0
    let pcRaw := goalTy.getArg! 1
    let preRaw := (goalTy.getArg! 2).cleanupAnnotations
    let post := goalTy.getArg! 3
    unless preRaw.isAppOfArity ``AtomSep.sepConj 2 do return mvarId
    let ctx := preRaw.getArg! 0
    let rest1 := (preRaw.getArg! 1).cleanupAnnotations
    unless rest1.isAppOfArity ``AtomSep.sepConj 2 &&
      (rest1.getArg! 0).cleanupAnnotations.isAppOfArity ``AtomSep.regsOwn 1 do return mvarId
    let rbRaw := (rest1.getArg! 0).cleanupAnnotations.getArg! 0
    let rTail := rest1.getArg! 1
    let rbClean ← scrubExpr rbRaw
    if rbClean == rbRaw then return mvarId
    let hPc := mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Type pcRaw
    let hRb ← mkExpectedTypeHint
      (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``AtomSep.MachineRegs) rbClean)
      (← mkEq rbRaw rbClean)
    let newPre := mkApp2 (mkConst ``AtomSep.sepConj) ctx
      (mkApp2 (mkConst ``AtomSep.sepConj) (mkApp (mkConst ``AtomSep.regsOwn) rbClean) rTail)
    let mNext ← mkFreshExprSyntheticOpaqueMVar
      (mkApp4 (mkConst ``AtomSep.Reaches) onExit pcRaw newPre post)
    mvarId.assign (mkAppN (mkConst ``AtomSep.Reaches.congr_pc_regs_ctx)
      #[onExit, pcRaw, pcRaw, ctx, rTail, rbRaw, rbClean, post, hPc, hRb, mNext])
    return mNext.mvarId!

/-- Step straight-line/chunked instructions up to `stopOff` in unlatched 8-instruction micro-batches,
    scrubbing `fromZRBits` register reads after each micro-batch so expression size stays `O(1)`. -/
elab "decaps_fast_steps" "to" off:num : tactic => withMainContext do
  let stopOff := off.getNat
  let mut g ← getMainGoal
  let initBaseExpr ← g.withContext do
    let goalTy := (← instantiateMVars (← g.getType)).cleanupAnnotations
    let some (initPl, initAtomId, _, _) ← parseAtomPc? (goalTy.getArg! 1)
      | throwError "decaps_fast_steps: PC is not at `pl.atomAddr <id> [+ <off>]`"
    Pure.pure (mkApp2 (mkConst ``AtomSep.ObjLink.LinkPlacement.atomAddr) initPl initAtomId)
  let mut iters := 0
  while iters < 256 do
    if (← isGoalAtAtomStopOff g initBaseExpr stopOff) then break
    let curOff? ← g.withContext do
      let gTy := (← instantiateMVars (← g.getType)).cleanupAnnotations
      if let some (_, _, curOff, _) ← parseAtomPc? (gTy.getArg! 1) then
        Pure.pure (some curOff)
      else Pure.pure none
    let some curOff := curOff? | break
    if curOff ≥ stopOff then break
    let subStop := Nat.min stopOff (curOff + 48)
    let steps := (subStop - curOff) / 4
    if steps == 0 then break
    let gNext ← ntt768ChunkStepsCore g steps 1 (some subStop) .never
    if gNext == g then break
    g ← scrubGoalRegsInPlace gNext
    iters := iters + 1
  unless (← isGoalAtAtomStopOff g initBaseExpr stopOff) do
    g.withContext do
      let gTy := (← instantiateMVars (← g.getType)).cleanupAnnotations
      let atMsg ←
        if let some (_, _, curOff, _) ← parseAtomPc? (gTy.getArg! 1) then
          Pure.pure m!"offset {fmtHexOff curOff}"
        else Pure.pure m!"PC `{gTy.getArg! 1}`"
      throwError "decaps_fast_steps: stopped early at {atMsg} before {fmtHexOff stopOff}"
  replaceMainGoal [g]

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768FastStep
