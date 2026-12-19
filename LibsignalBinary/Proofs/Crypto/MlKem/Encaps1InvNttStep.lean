/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNttBase -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
public meta import Lean
public meta import ProofLib
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNttBase
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import

/-!
# `encapsulate1_serialized` Phase 4b `InvNTT` Meta Stepper (`Encaps1InvNttStep`)

Provides `invntt_step` and `invntt_chunk_steps` for two-slot `ldp q`/`stp q` and pure GPR moves
in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNttStep

open Lean Meta Elab Tactic
open AtomSep (flattenSepConj)
open AtomSep.SymExecImpl (
  parseAtomPc? resolveCodeAtomAndCtx evalClosedBitVecNat? mkCheckedDecideProof?
  proveCheckMemSPAligned proveSpMod16Zero? preReduceConcreteRegs findRegsOwnInAtoms
  mkBv64OfNat rearrangeReachesGoal applyStepLemma finishStepCont normGoalRegsInPlace
  bv64Type withStepperRecDepth withDeepSliceMode fmtHexOff)
open AtomSep.BlockChunkImpl (LatchMode isGoalAtAtomStopOff latchGoalRegsIfNeeded parseSymChunkKVs)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNttBase (
  bv64_add_add evalPure_movz32_shift0 evalPure_movReg64
  step_atom_ldpQ128_two16 step_atom_stpQ128_two16)

private meta def bv128Type : Expr := mkApp (mkConst ``BitVec) (mkNatLit 128)

private meta def mkCanonAddrAndProof (baseVal offBv : Expr) : MetaM (Expr × Expr) := do
  let baseC := baseVal.cleanupAnnotations
  if baseC.isAppOfArity ``HAdd.hAdd 6 then
    let (b, c1) := (baseC.getArg! 4, baseC.getArg! 5)
    if let (some v1, some v2) := (← evalClosedBitVecNat? 64 c1, ← evalClosedBitVecNat? 64 offBv) then
      let cSum := mkBv64OfNat (v1 + v2).toNat
      let hSum ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Type cSum)
        (← mkEq (← mkAppM ``HAdd.hAdd #[c1, offBv]) cSum)
      return (← mkAppM ``HAdd.hAdd #[b, cSum], mkAppN (mkConst ``bv64_add_add) #[b, c1, offBv, cSum, hSum])
  let raw ← mkAppM ``HAdd.hAdd #[baseVal, offBv]
  return (raw, mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Type raw)

private meta def fastProveSpAligned (instExpr baseReg rbExpr : Expr) : MetaM Expr := do
  if !baseReg.cleanupAnnotations.isConstOf ``Arm64.Reg.sp then
    return ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
      (mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool)
        (mkApp2 (mkConst ``AtomSep.checkMemSPAligned) instExpr rbExpr) (mkConst ``Bool.true))
  let rbC := rbExpr.cleanupAnnotations
  if rbC.isAppOfArity ``AtomSep.MachineRegs.mk 35 then
    if let some hMod16 ← proveSpMod16Zero? (rbC.getArg! 31) then
      return ← mkExpectedTypeHint (mkApp2 (mkConst ``AtomSep.spAligned_of_mod16) rbExpr hMod16)
        (← mkEq (mkApp2 (mkConst ``AtomSep.checkMemSPAligned) instExpr rbExpr) (mkConst ``Bool.true))
  proveCheckMemSPAligned instExpr rbExpr

private meta def extractVtVal (rbExpr vt : Expr) : MetaM (Option Expr) := do
  let some vtBv ← evalClosedBitVecNat? 5 vt | return none
  let (vtIdx, rbC) := (vtBv.toNat, rbExpr.cleanupAnnotations)
  if rbC.isAppOfArity ``AtomSep.MachineRegs.mk 35 &&
     (rbC.getArg! 34).cleanupAnnotations.isAppOfArity ``AtomSep.SimdRegs.mk 32 && vtIdx < 32 then
    return some ((rbC.getArg! 34).cleanupAnnotations.getArg! vtIdx)
  return some (← withReducible (whnf (mkApp2 (mkConst ``AtomSep.MachineRegs.readVReg128) rbExpr vt)))

/-- Fast `O(K)` stepper for two-slot `ldp q`/`stp q`, `movz w`, and `mov x`, delegating to `Ntt768Step`. -/
meta def tryStepInvNttExtra? (mvarId : MVarId)
    (cached? : Option Ntt768Step.CachedAtomFacts := none) : MetaM (Option MVarId) := do
  mvarId.withContext do
    let goalTy := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    unless goalTy.isAppOfArity ``AtomSep.Reaches 4 do return none
    let (onExit, pcOrig, P, post) := (goalTy.getArg! 0, goalTy.getArg! 1, goalTy.getArg! 2, goalTy.getArg! 3)
    let some (plExpr, atomIdExpr, curOff, hPcEq?) ← parseAtomPc? pcOrig | return none
    if curOff % 4 != 0 then return none
    let flat ← flattenSepConj P
    let some (atomExpr, ctx0, hCode0, _, ctxIdxs0) ←
      (try some <$> resolveCodeAtomAndCtx flat.atoms plExpr atomIdExpr none
       catch _ => Pure.pure none) | return none
    let relocW ← whnf (mkApp2 (mkConst ``AtomSep.ObjLink.relocSiteAt)
      (mkApp (mkConst ``AtomSep.ObjLink.CodeAtom.relocs) atomExpr) (mkNatLit curOff))
    unless relocW.isAppOfArity ``Option.none 1 do return none
    let kWord := curOff / 4
    let w0 := mkApp2 (mkConst ``Arm64.word32OfBytesLE)
      (mkApp (mkConst ``AtomSep.ObjLink.CodeAtom.bytes) atomExpr) (mkNatLit curOff)
    let (wU32, wLit) ← match cached?.bind fun c => c.wordTree?.bind fun (_, _, ws) =>
        if c.atomExpr == atomExpr && kWord < ws.size then some ws[kWord]! else none with
      | some w =>
        let some wBv ← evalClosedBitVecNat? 32 w | return none
        Pure.pure (wBv.toNat.toUInt32, w)
      | none =>
        let some wBv ← evalClosedBitVecNat? 32 w0 | return none
        Pure.pure (wBv.toNat.toUInt32, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit wBv.toNat))
    let decW ← whnf (mkApp (mkConst ``Arm64.decode) wLit)
    unless decW.isAppOfArity ``Option.some 2 do return none
    let instExpr ← preReduceConcreteRegs (decW.getArg! 1)
    let instC := instExpr.cleanupAnnotations
    let (regsIdx, rbExpr) ← findRegsOwnInAtoms flat.atoms ctxIdxs0
    let baseExpr := mkApp2 (mkConst ``AtomSep.ObjLink.LinkPlacement.atomAddr) plExpr
      (mkApp (mkConst ``AtomSep.ObjLink.CodeAtom.id) atomExpr)
    let targetPc ← mkAppM ``HAdd.hAdd #[baseExpr, mkBv64OfNat curOff]
    let mkSideArgs? : MetaM (Option (Array (Name × Expr))) := do
      if let some c := cached? then
        if c.atomExpr == atomExpr && curOff + 4 ≤ c.atomLen then
          if let some hLeLit ← mkCheckedDecideProof? (← mkAppM ``LE.le #[mkNatLit (curOff + 4), mkNatLit c.atomLen]) then
            let hBnd ← mkAppM ``Eq.mp #[← mkCongrArg (← mkAppM ``LE.le #[mkNatLit (curOff + 4)]) c.hAtomLenSymm, hLeLit]
            let hOffAlign ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit 0))
              (← mkEq (← mkAppM ``HMod.hMod #[mkNatLit curOff, mkNatLit 4]) (mkNatLit 0))
            if let some (treeE, hChk, wLits) := c.wordTree? then
              if kWord < wLits.size then
                let some hDecLit ← Ntt768Step.mkFastDecodeProof wU32 wLit instExpr | return none
                let hMul4 ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit curOff))
                  (← mkEq (← mkAppM ``HMul.hMul #[mkNatLit 4, mkNatLit kWord]) (mkNatLit curOff))
                let hLookup ← mkExpectedTypeHint
                  (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkApp (mkConst ``BitVec) (mkNatLit 32)) wLit)
                  (← mkEq (mkApp2 (mkConst ``Ntt768SimdMoves.WordTree.lookup) treeE (mkNatLit kWord)) wLit)
                let hDec := mkAppN (mkConst ``Ntt768SimdMoves.decode_of_checkWordTree)
                  #[c.bytesExpr, treeE, mkNatLit kWord, mkNatLit curOff, wLit, instExpr, hChk, hMul4, hBnd, hLookup, hDecLit]
                return some #[(`hctx, hCode0), (`hoff_align, hOffAlign),
                  (`hoff_bound, hBnd), (`halign_atom, c.hAlignAtom), (`hdec, hDec)]
      return none
    if instC.isAppOfArity ``Arm64.Instr.moveWide 5 then
      let (w, op, rd, imm16, hw) := ((instC.getArg! 0).cleanupAnnotations, (instC.getArg! 1).cleanupAnnotations,
        (instC.getArg! 2).cleanupAnnotations, instC.getArg! 3, instC.getArg! 4)
      if w.isConstOf ``Arm64.RegWidth.W32 && op.isConstOf ``Arm64.MoveWideOp.MOVZ &&
         hw == mkNatLit 0 && !rd.isConstOf ``Arm64.Reg.sp then
        let some baseArgs ← mkSideArgs? | return none
        let some hrd ← mkCheckedDecideProof? (← mkAppM ``Ne #[rd, mkConst ``Arm64.Reg.sp]) | return none
        let hEval := mkAppN (mkConst ``evalPure_movz32_shift0) #[targetPc, rd, imm16, rbExpr, hrd]
        let (arrGoal, _) ← rearrangeReachesGoal mvarId onExit pcOrig targetPc hPcEq? P post
          #[ctx0, mkApp (mkConst ``AtomSep.regsOwn) rbExpr] flat.atoms (ctxIdxs0 ++ #[regsIdx])
        let contGoal ← applyStepLemma arrGoal ``AtomSep.ObjLink.step_atom_pure_noReloc (baseArgs.push (`heval, hEval))
        return some (← finishStepCont contGoal baseExpr curOff (normPcAndRegs := true))
    if instC.isAppOfArity ``Arm64.Instr.logicalShift 7 then
      let (w, op, rd, rn, rm, sh, amt) := ((instC.getArg! 0).cleanupAnnotations, (instC.getArg! 1).cleanupAnnotations,
        (instC.getArg! 2).cleanupAnnotations, (instC.getArg! 3).cleanupAnnotations,
        (instC.getArg! 4).cleanupAnnotations, (instC.getArg! 5).cleanupAnnotations, instC.getArg! 6)
      if w.isConstOf ``Arm64.RegWidth.W64 && op.isConstOf ``Arm64.LogicalOp.ORR &&
         rn.isConstOf ``Arm64.Reg.xzr && sh.isConstOf ``Arm64.ShiftType.LSL && amt == mkNatLit 0 &&
         !rd.isConstOf ``Arm64.Reg.sp && !rm.isConstOf ``Arm64.Reg.sp then
        let some baseArgs ← mkSideArgs? | return none
        let spC := mkConst ``Arm64.Reg.sp
        let (some hrd, some hrm) := (← mkCheckedDecideProof? (← mkAppM ``Ne #[rd, spC]),
          ← mkCheckedDecideProof? (← mkAppM ``Ne #[rm, spC])) | return none
        let hEval := mkAppN (mkConst ``evalPure_movReg64) #[targetPc, rd, rm, rbExpr, hrd, hrm]
        let (arrGoal, _) ← rearrangeReachesGoal mvarId onExit pcOrig targetPc hPcEq? P post
          #[ctx0, mkApp (mkConst ``AtomSep.regsOwn) rbExpr] flat.atoms (ctxIdxs0 ++ #[regsIdx])
        let contGoal ← applyStepLemma arrGoal ``AtomSep.ObjLink.step_atom_pure_noReloc (baseArgs.push (`heval, hEval))
        return some (← finishStepCont contGoal baseExpr curOff (normPcAndRegs := true))
    let isLdpQ := instC.isAppOfArity ``Arm64.Instr.ldpSimd 4 &&
      (instC.getArg! 0).cleanupAnnotations.isConstOf ``Arm64.SimdMemSize.Q128 &&
      (instC.getArg! 3).cleanupAnnotations.isAppOfArity ``Arm64.AddrMode.Offset 2
    let isStpQ := instC.isAppOfArity ``Arm64.Instr.stpSimd 4 &&
      (instC.getArg! 0).cleanupAnnotations.isConstOf ``Arm64.SimdMemSize.Q128 &&
      (instC.getArg! 3).cleanupAnnotations.isAppOfArity ``Arm64.AddrMode.Offset 2
    if isLdpQ || isStpQ then
      let (vt1, vt2, am) := (instC.getArg! 1, instC.getArg! 2, (instC.getArg! 3).cleanupAnnotations)
      let (baseReg, imm) := (am.getArg! 0, am.getArg! 1)
      let baseVal ← withReducible (whnf (mkApp2 (mkConst ``AtomSep.MachineRegs.readReg64) rbExpr baseReg))
      let (ea1, hEa1) ← mkCanonAddrAndProof baseVal imm
      let (ea2, hEa2) ← mkCanonAddrAndProof ea1 (mkBv64OfNat 16)
      let mut hit1? : Option (Nat × Expr × Expr) := none
      let mut hit2? : Option (Nat × Expr × Expr) := none
      for i in [0 : flat.atoms.size] do
        if i != regsIdx && !ctxIdxs0.contains i then
          let a := flat.atoms[i]!.cleanupAnnotations
          if a.isAppOfArity ``AtomSep.ptsTo 3 then
            let (pAddr, pDq, pBs) := (a.getArg! 0, a.getArg! 1, (a.getArg! 2).cleanupAnnotations)
            if pBs.isAppOfArity ``Arm64.leBytes128 1 && (!isStpQ || pDq.cleanupAnnotations.isConstOf ``AtomSep.Dfrac.full) then
              if hit1?.isNone && (pAddr == ea1 || (← withReducible (isDefEq pAddr ea1))) then
                hit1? := some (i, pAddr, pDq)
              else if hit2?.isNone && (pAddr == ea2 || (← withReducible (isDefEq pAddr ea2))) then
                hit2? := some (i, pAddr, pDq)
      let (some (idx1, pAddr1, dq1), some (idx2, pAddr2, dq2)) := (hit1?, hit2?) | return none
      if idx1 == idx2 || (!isStpQ && dq1 != dq2) then return none
      let some extraArgs ← mkSideArgs? | return none
      let hSp ← fastProveSpAligned instExpr baseReg rbExpr
      let hA1 ← mkExpectedTypeHint hEa1
        (← mkEq (← mkAppM ``HAdd.hAdd #[mkApp2 (mkConst ``AtomSep.MachineRegs.readReg64) rbExpr baseReg, imm]) pAddr1)
      let hA2 ← mkExpectedTypeHint hEa2 (← mkEq (← mkAppM ``HAdd.hAdd #[pAddr1, mkBv64OfNat 16]) pAddr2)
      let (arrGoal, _) ← rearrangeReachesGoal mvarId onExit pcOrig targetPc hPcEq? P post
        #[ctx0, mkApp (mkConst ``AtomSep.regsOwn) rbExpr, flat.atoms[idx1]!, flat.atoms[idx2]!]
        flat.atoms (ctxIdxs0 ++ #[regsIdx, idx1, idx2])
      if isLdpQ then
        let contGoal ← applyStepLemma arrGoal ``step_atom_ldpQ128_two16
          (extraArgs ++ #[(`hsp, hSp), (`ha1, hA1), (`ha2, hA2)])
        return some (← finishStepCont contGoal baseExpr curOff (normPcAndRegs := true))
      else
        let (some vtVal1, some vtVal2) := (← extractVtVal rbExpr vt1, ← extractVtVal rbExpr vt2) | return none
        let hV1 ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv128Type vtVal1)
          (← mkEq (mkApp2 (mkConst ``AtomSep.MachineRegs.readVReg128) rbExpr vt1) vtVal1)
        let hV2 ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv128Type vtVal2)
          (← mkEq (mkApp2 (mkConst ``AtomSep.MachineRegs.readVReg128) rbExpr vt2) vtVal2)
        let contGoal ← applyStepLemma arrGoal ``step_atom_stpQ128_two16
          (extraArgs ++ #[(`hsp, hSp), (`ha1, hA1), (`ha2, hA2), (`hv1, hV1), (`hv2, hV2)])
        return some (← finishStepCont contGoal baseExpr curOff (normPcAndRegs := true))
    return none

meta def stepSingleInvNttInstr (mvarId : MVarId)
    (cached? : Option Ntt768Step.CachedAtomFacts := none) : MetaM MVarId := do
  let saved ← saveState
  try
    if let some g' ← tryStepInvNttExtra? mvarId cached? then return g'
  catch _ => restoreState saved
  Ntt768Step.stepSingleNtt768Instr mvarId cached?

meta def runInvNttChunkCut (mvarId0 : MVarId) (initBaseExpr : Expr)
    (stopOff? : Option Nat) (maxSteps : Nat) (latchMode : LatchMode)
    (cached? : Option Ntt768Step.CachedAtomFacts := none) :
    MetaM (MVarId × Nat × Bool × Option Exception) := do
  let curGoal ← normGoalRegsInPlace mvarId0 (etaBareFVar := false)
  if let some stopOff := stopOff? then
    if (← isGoalAtAtomStopOff curGoal initBaseExpr stopOff) then return (curGoal, 0, true, none)
  curGoal.withContext do
    let goalTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
    unless goalTy.isAppOfArity ``AtomSep.Reaches 4 do throwError "invntt_chunk_steps: expected `Reaches` goal"
    let (onExit, pc0, P0, post) := (goalTy.getArg! 0, goalTy.getArg! 1, goalTy.getArg! 2, goalTy.getArg! 3)
    let mPcNext ← mkFreshExprMVar bv64Type
    let mPNext ← mkFreshExprMVar (mkConst ``AtomSep.SepProp)
    let midPost := Expr.lam `pc' bv64Type (mkApp2 (mkConst ``AtomSep.sepConj)
      (mkApp (mkConst ``AtomSep.pure) (mkApp3 (mkConst ``Eq [Level.one]) bv64Type (.bvar 0) mPcNext)) mPNext) .default
    let rawChunkTy := mkApp4 (mkConst ``AtomSep.Reaches) onExit pc0 P0 midPost
    let savedBeforeChunk ← saveState
    let mChunk ← mkFreshExprSyntheticOpaqueMVar rawChunkTy
    let mut subGoal := mChunk.mvarId!
    let mut stepsDone := 0
    let mut reachedStop := false
    let mut lastErr? : Option Exception := none
    while stepsDone < maxSteps do
      if let some stopOff := stopOff? then
        if (← isGoalAtAtomStopOff subGoal initBaseExpr stopOff) then reachedStop := true; break
      let savedStep ← saveState
      try
        subGoal ← stepSingleInvNttInstr subGoal cached?
        stepsDone := stepsDone + 1
      catch err =>
        restoreState savedStep; lastErr? := some err; break
    if stepsDone == 0 then
      restoreState savedBeforeChunk; return (curGoal, 0, false, lastErr?)
    subGoal ← finishStepCont subGoal (mkBv64OfNat 0) 0 (normPcAndRegs := false) (reassocPre := true)
    subGoal ← normGoalRegsInPlace subGoal (etaBareFVar := false)
    if let some stopOff := stopOff? then
      if (← isGoalAtAtomStopOff subGoal initBaseExpr stopOff) then reachedStop := true
    let (pcEnd, PEnd) ← subGoal.withContext do
      let endTy := (← instantiateMVars (← subGoal.getType)).cleanupAnnotations
      let (pcE, pE) := (endTy.getArg! 1, endTy.getArg! 2)
      unless (← isDefEq mPcNext pcE) && (← isDefEq mPNext pE) do
        throwError "invntt_chunk_steps: internal error unifying chunk boundary state"
      subGoal.assign (mkApp3 (mkConst ``AtomSep.Reaches.refl) onExit pcE pE)
      Pure.pure (← instantiateMVars pcE, ← instantiateMVars pE)
    let (chunkPrf, chunkTy) := (← instantiateMVars mChunk, ← instantiateMVars rawChunkTy)
    let mNext ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``AtomSep.Reaches) onExit pcEnd PEnd post)
    let cutBody := mkAppN (mkConst ``AtomSep.Reaches.cut_at) #[onExit, pc0, pcEnd, P0, PEnd, post, .bvar 0, mNext]
    curGoal.assign (mkApp (Expr.lam `_hChunk chunkTy cutBody .default) chunkPrf)
    return (← latchGoalRegsIfNeeded mNext.mvarId! latchMode, stepsDone, reachedStop, lastErr?)

meta def invnttChunkStepsCore (mvarId0 : MVarId) (chunkSize : Nat := 64) (maxChunks : Nat := 256)
    (stopOff? : Option Nat := none) (latchMode : LatchMode := .auto) : MetaM MVarId :=
  withStepperRecDepth <| withDeepSliceMode do
    let mut curGoal ← normGoalRegsInPlace mvarId0 (etaBareFVar := false)
    let cached? ← Ntt768Step.buildCachedAtomFacts? curGoal
    let initBaseExpr ← curGoal.withContext do
      let goalTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
      let some (initPl, initAtomId, _, _) ← parseAtomPc? (goalTy.getArg! 1)
        | throwError "invntt_chunk_steps: PC is not at `pl.atomAddr <id> [+ <off>]`"
      Pure.pure (mkApp2 (mkConst ``AtomSep.ObjLink.LinkPlacement.atomAddr) initPl initAtomId)
    let mut chunksDone := 0
    let mut totalSteps := 0
    let mut lastErr? : Option Exception := none
    while chunksDone < maxChunks do
      if let some stopOff := stopOff? then
        if (← isGoalAtAtomStopOff curGoal initBaseExpr stopOff) then break
      let stillOnAtom ← curGoal.withContext do
        let gTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
        if gTy.isAppOfArity ``AtomSep.Reaches 4 then Pure.pure (← parseAtomPc? (gTy.getArg! 1)).isSome
        else Pure.pure false
      if !stillOnAtom && totalSteps > 0 then break
      let (nextGoal, stepsInChunk, reachedStop, err?) ←
        runInvNttChunkCut curGoal initBaseExpr stopOff? chunkSize latchMode cached?
      curGoal := nextGoal
      if err?.isSome then lastErr? := err?
      if stepsInChunk == 0 then
        if stopOff?.isNone && totalSteps == 0 then
          if let some err := lastErr? then throw err
        break
      totalSteps := totalSteps + stepsInChunk
      chunksDone := chunksDone + 1
      if reachedStop || stepsInChunk < chunkSize then break
    if let some stopOff := stopOff? then
      unless (← isGoalAtAtomStopOff curGoal initBaseExpr stopOff) do
        curGoal.withContext do
          let endPc := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations.getArg! 1
          let atMsg ← match ← parseAtomPc? endPc with
            | some (_, _, curOff, _) => Pure.pure m!"offset {fmtHexOff curOff}"
            | none => Pure.pure m!"PC `{endPc}`"
          match lastErr? with
          | some err => throwError "invntt_chunk_steps: stopped early at {atMsg} before {fmtHexOff stopOff}: {err.toMessageData}"
          | none => throwError "invntt_chunk_steps: reached chunk limit at {atMsg} before {fmtHexOff stopOff}"
    return curGoal

elab "invntt_step" : tactic => withMainContext do
  replaceMainGoal [← withStepperRecDepth (withDeepSliceMode (stepSingleInvNttInstr (← getMainGoal)))]

syntax (name := invnttChunkStepsTac)
  "invntt_chunk_steps" (" (" symChunkKV,* ")")? (ppSpace colGt &"to" ppSpace colGt num)? : tactic

@[tactic invnttChunkStepsTac]
meta def evalInvNttChunkSteps : Tactic := fun stx => withRef stx <| withMainContext do
  let kvs : Array (TSyntax `symChunkKV) :=
    if stx[1].isNone then #[]
    else
      let grp := if stx[1].getNumArgs == 1 then stx[1][0] else stx[1]
      grp[1].getSepArgs.map TSyntax.mk
  let stopOff? : Option Nat :=
    if stx[2].isNone then none
    else
      let grp := if stx[2].getNumArgs == 1 then stx[2][0] else stx[2]
      some (TSyntax.mk grp[1] : TSyntax `num).getNat
  let (chunkSize, maxChunks, latchMode) ← parseSymChunkKVs kvs
  replaceMainGoal [← invnttChunkStepsCore (← getMainGoal) chunkSize maxChunks stopOff? latchMode]

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNttStep
