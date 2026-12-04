/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttRules -- proof-setup: allow-public-import
public meta import Lean
public meta import ProofLib
public meta import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttRules -- proof-setup: allow-public-import

/-!
# `MetaM` Fast Steppers & `O(N)` Spatial Matchers (`FromSeedSampleNttStep`)

Provides `kp_chunk_steps`, `prep_kp_entry`, `kp_memset_fast`, and `kp_memcpy_fast` for
`SampleNTT` (`+0x0044 .. +0x349c`) on `generateKeypairAtom`
(`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public meta section

namespace LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttStep

open Lean Meta Elab Tactic
open Carbon (flattenSepConj pullAtomsToFront)
open Carbon.SymExecImpl (
  parseAtomPc? resolveCodeAtomAndCtx evalClosedBitVecNat? evalClosedNat?
  mkCheckedDecideProof? proveCheckMemSPAligned proveSpMod16Zero?
  preReduceConcreteRegs findRegsOwnInAtoms mkBv64OfNat rearrangeReachesGoal applyStepLemma
  finishStepCont normGoalRegsInPlace bv64Type withStepperRecDepth withDeepSliceMode
)
open Carbon.BlockChunkImpl (LatchMode isGoalAtAtomStopOff latchGoalRegsIfNeeded)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (FromSeedLoadedCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase (
  scratchSlot ptsTo_to_scratchSlot regsOwn_entails_of_eq ptsTo_leBytes128_eq drop_discarded_ptsTo
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves (
  WordTree decode_of_checkWordTree
  evalMemReadAddr_ldrQ128_addr evalMemReadFinish_ldrQ128_leBytes128
  evalMemWrite_strQ128_addr leBytes128_len_eq
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step (
  CachedAtomFacts buildCachedAtomFacts? stepSingleNtt768Instr
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttRules (
  add_zero_64 add_assoc_64
  step_kp_memset step_kp_memcpy
  step_ldpQ128_twoSlots step_stpQ128_twoSlots step_stpQ128_twoUninit
  step_strQ128_uninit step_sturQ128_uninit step_strD64_uninit step_strX64_uninit
)

private def bv128Ty : Expr := mkApp (mkConst ``BitVec) (mkNatLit 128)
private def getExprAt (xs : Array Expr) (i : Nat) : Expr := xs[i]?.getD (mkConst ``Carbon.emp)
private def gprNames32 : Array Name := #[
  ``Arm64.Reg.x0, ``Arm64.Reg.x1, ``Arm64.Reg.x2, ``Arm64.Reg.x3, ``Arm64.Reg.x4, ``Arm64.Reg.x5, ``Arm64.Reg.x6, ``Arm64.Reg.x7,
  ``Arm64.Reg.x8, ``Arm64.Reg.x9, ``Arm64.Reg.x10, ``Arm64.Reg.x11, ``Arm64.Reg.x12, ``Arm64.Reg.x13, ``Arm64.Reg.x14, ``Arm64.Reg.x15,
  ``Arm64.Reg.x16, ``Arm64.Reg.x17, ``Arm64.Reg.x18, ``Arm64.Reg.x19, ``Arm64.Reg.x20, ``Arm64.Reg.x21, ``Arm64.Reg.x22, ``Arm64.Reg.x23,
  ``Arm64.Reg.x24, ``Arm64.Reg.x25, ``Arm64.Reg.x26, ``Arm64.Reg.x27, ``Arm64.Reg.x28, ``Arm64.Reg.x29, ``Arm64.Reg.x30, ``Arm64.Reg.sp]
private def readReg64Fast (rbExpr regExpr : Expr) : MetaM Expr := do
  let r := regExpr.cleanupAnnotations
  if r.isConstOf ``Arm64.Reg.xzr then return mkBv64OfNat 0
  let rbC := rbExpr.cleanupAnnotations
  if rbC.isAppOfArity ``Carbon.MachineRegs.mk 35 then
    if let some idx := r.constName?.bind gprNames32.idxOf? then return rbC.getArg! idx
  let raw := mkApp2 (mkConst ``Carbon.MachineRegs.readReg64) rbExpr regExpr
  return (← withReducible (some <$> whnf raw)).getD raw

private def fastProveSpAlign (instExpr baseReg rbExpr : Expr) : MetaM Expr := do
  if !baseReg.cleanupAnnotations.isConstOf ``Arm64.Reg.sp then
    return ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
      (mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool) (mkApp2 (mkConst ``Carbon.checkMemSPAligned) instExpr rbExpr) (mkConst ``Bool.true))
  let rbC := rbExpr.cleanupAnnotations
  if rbC.isAppOfArity ``Carbon.MachineRegs.mk 35 then
    if let some hMod16 ← proveSpMod16Zero? (rbC.getArg! 31) then
      return ← mkExpectedTypeHint (mkApp2 (mkConst ``Carbon.spAligned_of_mod16) rbExpr hMod16)
        (← mkEq (mkApp2 (mkConst ``Carbon.checkMemSPAligned) instExpr rbExpr) (mkConst ``Bool.true))
  proveCheckMemSPAligned instExpr rbExpr

private def readVRegFast (rbExpr vt : Expr) : MetaM (Expr × Expr) := do
  let rawVtVal := mkApp2 (mkConst ``Carbon.MachineRegs.readVReg128) rbExpr vt
  let rbC := rbExpr.cleanupAnnotations
  let vtVal ← if let some vtBv ← evalClosedBitVecNat? 5 vt then
      if rbC.isAppOfArity ``Carbon.MachineRegs.mk 35 &&
         (rbC.getArg! 34).cleanupAnnotations.isAppOfArity ``Carbon.SimdRegs.mk 32 && vtBv.toNat < 32 then
        Pure.pure ((rbC.getArg! 34).cleanupAnnotations.getArg! vtBv.toNat)
      else Pure.pure ((← withReducible (some <$> whnf rawVtVal)).getD rawVtVal)
    else Pure.pure ((← withReducible (some <$> whnf rawVtVal)).getD rawVtVal)
  return (vtVal, ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv128Ty vtVal) (← mkEq rawVtVal vtVal))

private def evalBv64Lit? (e : Expr) : MetaM (Option (BitVec 64)) := do
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``BitVec.ofNat 2 then
    if let some n ← evalClosedNat? (ec.getArg! 1) then return some (BitVec.ofNat 64 n)
  evalClosedBitVecNat? 64 e

private def sameAddr64 (a1 a2 : Expr) : MetaM Bool := do
  if a1 == a2 then return true
  if (← withReducible (isDefEq a1 a2)) then return true
  let c1 := a1.cleanupAnnotations
  let c2 := a2.cleanupAnnotations
  if c1.isAppOfArity ``HAdd.hAdd 6 && c2.isAppOfArity ``HAdd.hAdd 6 then
    if c1.getArg! 4 == c2.getArg! 4 || (← withReducible (isDefEq (c1.getArg! 4) (c2.getArg! 4))) then
      if let (some v1, some v2) := (← evalBv64Lit? (c1.getArg! 5), ← evalBv64Lit? (c2.getArg! 5)) then
        return v1 == v2
  return false

private def findUninitSlot? (atoms : Array Expr) (regsIdx : Nat) (ctxIdxs : Array Nat)
    (ea : Expr) (needLen : Nat) : MetaM (Option (Nat × Expr)) := do
  for i in [0 : atoms.size] do
    if i != regsIdx && !ctxIdxs.contains i then
      let a := (getExprAt atoms i).cleanupAnnotations
      if a.isAppOfArity ``Carbon.ptsToUninit 2 && (← evalClosedNat? (a.getArg! 1)) == some needLen then
        let pAddr := a.getArg! 0
        if (← sameAddr64 pAddr ea) then
          return some (i, pAddr)
  return none

/-- Canonicalize `raw` (`≡ baseVal + imm`) to `b` or `b + c3`, returning `(canonEa, mkProofToTarget)`. -/
private def canonAddr64 (raw baseVal imm : Expr) : MetaM (Expr × (Expr → MetaM Expr)) := do
  if let some immBv ← evalBv64Lit? imm then
    if immBv == 0#64 then
      return (baseVal, fun tgt => do
        let h0 ← mkExpectedTypeHint (mkApp (mkConst ``add_zero_64) baseVal) (← mkEq raw baseVal)
        let h1 ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Type tgt) (← mkEq baseVal tgt)
        mkAppM ``Eq.trans #[h0, h1])
    let bc := baseVal.cleanupAnnotations
    if bc.isAppOfArity ``HAdd.hAdd 6 then
      let b := bc.getArg! 4
      let c1 := bc.getArg! 5
      if let some c1Bv ← evalBv64Lit? c1 then
        let c3 := mkBv64OfNat ((c1Bv + immBv).toNat)
        let canon ← mkAppM ``HAdd.hAdd #[b, c3]
        return (canon, fun tgt => do
          let hLit ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Type c3)
            (← mkEq (← mkAppM ``HAdd.hAdd #[c1, imm]) c3)
          let hAss ← mkExpectedTypeHint (mkAppN (mkConst ``add_assoc_64) #[b, c1, imm, c3, hLit])
            (← mkEq raw canon)
          let hTgt ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Type tgt) (← mkEq canon tgt)
          mkAppM ``Eq.trans #[hAss, hTgt])
  let canon ← mkAppM ``HAdd.hAdd #[baseVal, imm]
  return (canon, fun tgt => do
    mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Type tgt) (← mkEq raw tgt))

/-- Fast path for `ldp q`/`stp q` on 2 `16`-B cells and `str q`/`str d`/`str x` on `ptsToUninit`. -/
def tryStepKpExtra? (mvarId : MVarId)
    (cached? : Option CachedAtomFacts := none) : MetaM (Option MVarId) := do
  mvarId.withContext do
    let goalTy := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    unless goalTy.isAppOfArity ``Carbon.Reaches 4 do return none
    let (onExit, pcOrig, P, post) := (goalTy.getArg! 0, goalTy.getArg! 1, goalTy.getArg! 2, goalTy.getArg! 3)
    let some (plExpr, atomIdExpr, curOff, hPcEq?) ← parseAtomPc? pcOrig | return none
    if curOff % 4 != 0 then return none
    let flat ← flattenSepConj P
    let some (atomExpr, ctx0, hCode0, _, ctxIdxs0) ←
      (try some <$> resolveCodeAtomAndCtx flat.atoms plExpr atomIdExpr none
       catch _ => Pure.pure none) | return none
    let relocsExpr := mkApp (mkConst ``Carbon.ObjLink.CodeAtom.relocs) atomExpr
    let relocW ← whnf (mkApp2 (mkConst ``Carbon.ObjLink.relocSiteAt) relocsExpr (mkNatLit curOff))
    unless relocW.isAppOfArity ``Option.none 1 do return none
    let kWord := curOff / 4
    let w0 := mkApp2 (mkConst ``Arm64.word32OfBytesLE)
      (mkApp (mkConst ``Carbon.ObjLink.CodeAtom.bytes) atomExpr) (mkNatLit curOff)
    let wLit ← match cached?.bind fun c => c.wordTree?.bind fun (_, _, ws) =>
        if c.atomExpr == atomExpr && kWord < ws.size then ws[kWord]? else none with
      | some w => Pure.pure w
      | none =>
        let some wBv ← evalClosedBitVecNat? 32 w0 | return none
        Pure.pure (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit wBv.toNat))
    let decW ← whnf (mkApp (mkConst ``Arm64.decode) wLit)
    unless decW.isAppOfArity ``Option.some 2 do return none
    let instExpr ← preReduceConcreteRegs (decW.getArg! 1)
    let instC := instExpr.cleanupAnnotations
    let (regsIdx, rbExpr) ← findRegsOwnInAtoms flat.atoms ctxIdxs0
    let atomIdCanon := mkApp (mkConst ``Carbon.ObjLink.CodeAtom.id) atomExpr
    let baseExpr := mkApp2 (mkConst ``Carbon.ObjLink.LinkPlacement.atomAddr) plExpr atomIdCanon
    let targetPc ← mkAppM ``HAdd.hAdd #[baseExpr, mkBv64OfNat curOff]

    let mkAtomSideArgs? : MetaM (Option (Array (Name × Expr))) := do
      let noneProp ← mkEq (mkApp2 (mkConst ``Carbon.ObjLink.relocSiteAt) relocsExpr (mkNatLit curOff))
        (mkApp (mkConst ``Option.none [Level.zero]) (mkConst ``Carbon.ObjLink.RelocSite))
      let some hNone ← mkCheckedDecideProof? noneProp | return none
      let hOffAlign ← mkExpectedTypeHint
        (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit 0))
        (← mkEq (← mkAppM ``HMod.hMod #[mkNatLit curOff, mkNatLit 4]) (mkNatLit 0))
      if let some c := cached? then
        if c.atomExpr == atomExpr && curOff + 4 ≤ c.atomLen then
          let some hLeLit ← mkCheckedDecideProof? (← mkAppM ``LE.le #[mkNatLit (curOff + 4), mkNatLit c.atomLen])
            | return none
          let hBnd ← mkAppM ``Eq.mp #[← mkCongrArg (← mkAppM ``LE.le #[mkNatLit (curOff + 4)]) c.hAtomLenSymm, hLeLit]
          if let some (treeE, hChk, wLits) := c.wordTree? then
            if kWord < wLits.size then
              let some hDecLit ← mkCheckedDecideProof? (← mkEq (mkApp (mkConst ``Arm64.decode) wLit)
                (mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Arm64.Instr) instExpr)) | return none
              let hMul4 ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit curOff))
                (← mkEq (← mkAppM ``HMul.hMul #[mkNatLit 4, mkNatLit kWord]) (mkNatLit curOff))
              let hLookup ← mkExpectedTypeHint
                (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkApp (mkConst ``BitVec) (mkNatLit 32)) wLit)
                (← mkEq (mkApp2 (mkConst ``WordTree.lookup) treeE (mkNatLit kWord)) wLit)
              let hDec := mkAppN (mkConst ``decode_of_checkWordTree)
                #[c.bytesExpr, treeE, mkNatLit kWord, mkNatLit curOff, wLit, instExpr,
                  hChk, hMul4, hBnd, hLookup, hDecLit]
              return some #[(`hctx, hCode0), (`hoff_align, hOffAlign),
                (`hoff_bound, hBnd), (`hnone, hNone), (`halign_atom, c.hAlignAtom), (`hdec, hDec)]
      let some hBnd ← mkCheckedDecideProof? (← mkAppM ``LE.le #[mkNatLit (curOff + 4),
        mkApp2 (mkConst ``List.length [Level.zero]) (mkApp (mkConst ``BitVec) (mkNatLit 8))
          (mkApp (mkConst ``Carbon.ObjLink.CodeAtom.bytes) atomExpr)]) | return none
      let some hAl ← mkCheckedDecideProof? (← mkEq (← mkAppM ``HMod.hMod
        #[← mkAppM ``Max.max #[mkApp (mkConst ``Carbon.ObjLink.CodeAtom.align) atomExpr, mkNatLit 4], mkNatLit 4])
        (mkNatLit 0)) | return none
      let some hDec ← mkCheckedDecideProof? (← mkEq (mkApp (mkConst ``Arm64.decode) w0)
        (mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Arm64.Instr) instExpr)) | return none
      return some #[(`hctx, hCode0), (`hoff_align, hOffAlign),
        (`hoff_bound, hBnd), (`hnone, hNone), (`halign_atom, hAl), (`hdec, hDec)]

    let finishFast (contGoal : MVarId) : MetaM MVarId :=
      finishStepCont contGoal baseExpr (curOff + 4) (normPcAndRegs := true) (reassocPre := true)

    -- 1. `ldp q1, q2, [base, #imm]` / `stp q1, q2, [base, #imm]`
    let isLdpQ := instC.isAppOfArity ``Arm64.Instr.ldpSimd 4 &&
      (instC.getArg! 0).cleanupAnnotations.isConstOf ``Arm64.SimdMemSize.Q128 &&
      (instC.getArg! 3).cleanupAnnotations.isAppOfArity ``Arm64.AddrMode.Offset 2
    let isStpQ := instC.isAppOfArity ``Arm64.Instr.stpSimd 4 &&
      (instC.getArg! 0).cleanupAnnotations.isConstOf ``Arm64.SimdMemSize.Q128 &&
      (instC.getArg! 3).cleanupAnnotations.isAppOfArity ``Arm64.AddrMode.Offset 2
    if isLdpQ || isStpQ then
      let (vt1, vt2, am) := (instC.getArg! 1, instC.getArg! 2, (instC.getArg! 3).cleanupAnnotations)
      let (baseReg, imm) := (am.getArg! 0, am.getArg! 1)
      let rawEa1 ← mkAppM ``HAdd.hAdd #[mkApp2 (mkConst ``Carbon.MachineRegs.readReg64) rbExpr baseReg, imm]
      let baseVal ← readReg64Fast rbExpr baseReg
      let (ea1, mkHa1) ← canonAddr64 rawEa1 baseVal imm
      let rawEa2Probe ← mkAppM ``HAdd.hAdd #[ea1, mkBv64OfNat 16]
      let (ea2, _) ← canonAddr64 rawEa2Probe ea1 (mkBv64OfNat 16)
      let mut hit1? : Option (Nat × Expr × Expr) := none
      let mut hit2? : Option (Nat × Expr × Expr) := none
      for i in [0 : flat.atoms.size] do
        if i != regsIdx && !ctxIdxs0.contains i then
          let a := (getExprAt flat.atoms i).cleanupAnnotations
          if a.isAppOfArity ``Carbon.ptsTo 3 && (a.getArg! 2).cleanupAnnotations.isAppOfArity ``Arm64.leBytes128 1 then
            let (pAddr, pDq) := (a.getArg! 0, a.getArg! 1)
            if hit1?.isNone && (!isStpQ || pDq.cleanupAnnotations.isConstOf ``Carbon.Dfrac.full) &&
               (← sameAddr64 pAddr ea1) then
              hit1? := some (i, pAddr, pDq)
            else if hit2?.isNone && (!isStpQ || pDq.cleanupAnnotations.isConstOf ``Carbon.Dfrac.full) &&
               (← sameAddr64 pAddr ea2) then
              hit2? := some (i, pAddr, pDq)
      if let (some (idx1, a1, dq1), some (idx2, a2, dq2)) := (hit1?, hit2?) then
        if idx1 != idx2 && (← withReducible (isDefEq dq1 dq2)) then
          let some extraArgs ← mkAtomSideArgs? | return none
          let hSp ← fastProveSpAlign instExpr baseReg rbExpr
          let ha1 ← mkHa1 a1
          let rawEa2 ← mkAppM ``HAdd.hAdd #[a1, mkBv64OfNat 16]
          let (_, mkHa2) ← canonAddr64 rawEa2 a1 (mkBv64OfNat 16)
          let ha2 ← mkHa2 a2
          let (arrGoal, _) ← rearrangeReachesGoal mvarId onExit pcOrig targetPc hPcEq? P post
            #[ctx0, mkApp (mkConst ``Carbon.regsOwn) rbExpr, getExprAt flat.atoms idx1, getExprAt flat.atoms idx2]
            flat.atoms (ctxIdxs0 ++ #[regsIdx, idx1, idx2])
          if isLdpQ then
            return some (← finishFast (← applyStepLemma arrGoal ``step_ldpQ128_twoSlots
              (extraArgs ++ #[(`hsp, hSp), (`ha1, ha1), (`ha2, ha2)])))
          else
            let (_, hw1) ← readVRegFast rbExpr vt1
            let (_, hw2) ← readVRegFast rbExpr vt2
            return some (← finishFast (← applyStepLemma arrGoal ``step_stpQ128_twoSlots
              (extraArgs ++ #[(`hsp, hSp), (`ha1, ha1), (`ha2, ha2), (`hw1, hw1), (`hw2, hw2)])))
      if isStpQ then
        if let (some (idx1, a1), some (idx2, a2)) :=
            (← findUninitSlot? flat.atoms regsIdx ctxIdxs0 ea1 16,
             ← findUninitSlot? flat.atoms regsIdx ctxIdxs0 ea2 16) then
          if idx1 != idx2 then
            let some extraArgs ← mkAtomSideArgs? | return none
            let hSp ← fastProveSpAlign instExpr baseReg rbExpr
            let ha1 ← mkHa1 a1
            let rawEa2 ← mkAppM ``HAdd.hAdd #[a1, mkBv64OfNat 16]
            let (_, mkHa2) ← canonAddr64 rawEa2 a1 (mkBv64OfNat 16)
            let ha2 ← mkHa2 a2
            let (_, hw1) ← readVRegFast rbExpr vt1
            let (_, hw2) ← readVRegFast rbExpr vt2
            let (arrGoal, _) ← rearrangeReachesGoal mvarId onExit pcOrig targetPc hPcEq? P post
              #[ctx0, mkApp (mkConst ``Carbon.regsOwn) rbExpr, getExprAt flat.atoms idx1, getExprAt flat.atoms idx2]
              flat.atoms (ctxIdxs0 ++ #[regsIdx, idx1, idx2])
            return some (← finishFast (← applyStepLemma arrGoal ``step_stpQ128_twoUninit
              (extraArgs ++ #[(`hsp, hSp), (`ha1, ha1), (`ha2, ha2), (`hw1, hw1), (`hw2, hw2)])))

    -- 2. `ldr q` / `str q` on `ptsTo addr dq (leBytes128 oldVal)` (with `canonAddr64` for `[xN, #off]` / `[sp]`)
    let isLdrQ := instC.isAppOfArity ``Arm64.Instr.ldrSimd 3 &&
      (instC.getArg! 0).cleanupAnnotations.isConstOf ``Arm64.SimdMemSize.Q128 &&
      (instC.getArg! 2).cleanupAnnotations.isAppOfArity ``Arm64.AddrMode.Offset 2
    let isStrQFull := instC.isAppOfArity ``Arm64.Instr.strSimd 3 &&
      (instC.getArg! 0).cleanupAnnotations.isConstOf ``Arm64.SimdMemSize.Q128 &&
      (instC.getArg! 2).cleanupAnnotations.isAppOfArity ``Arm64.AddrMode.Offset 2
    if isLdrQ || isStrQFull then
      let (vt, am) := (instC.getArg! 1, (instC.getArg! 2).cleanupAnnotations)
      let (baseReg, imm) := (am.getArg! 0, am.getArg! 1)
      let rawEa ← mkAppM ``HAdd.hAdd #[mkApp2 (mkConst ``Carbon.MachineRegs.readReg64) rbExpr baseReg, imm]
      let baseVal ← readReg64Fast rbExpr baseReg
      let (ea, mkHAddr) ← canonAddr64 rawEa baseVal imm
      let mut ptsHit? : Option (Nat × Expr × Expr) := none
      for i in [0 : flat.atoms.size] do
        if i != regsIdx && !ctxIdxs0.contains i then
          let a := (getExprAt flat.atoms i).cleanupAnnotations
          if a.isAppOfArity ``Carbon.ptsTo 3 && (a.getArg! 2).cleanupAnnotations.isAppOfArity ``Arm64.leBytes128 1 then
            let (pAddr, pDq, oldVal) := (a.getArg! 0, a.getArg! 1, (a.getArg! 2).cleanupAnnotations.getArg! 0)
            if (!isStrQFull || pDq.cleanupAnnotations.isConstOf ``Carbon.Dfrac.full) &&
               (← sameAddr64 pAddr ea) then
              ptsHit? := some (i, pAddr, oldVal); break
      if let some (ptsIdx, pAddr, oldVal) := ptsHit? then
        let some extraArgs ← mkAtomSideArgs? | return none
        let hSp ← fastProveSpAlign instExpr baseReg rbExpr
        let hAddr ← mkHAddr pAddr
        let (arrGoal, _) ← rearrangeReachesGoal mvarId onExit pcOrig targetPc hPcEq? P post
          #[ctx0, mkApp (mkConst ``Carbon.regsOwn) rbExpr, getExprAt flat.atoms ptsIdx]
          flat.atoms (ctxIdxs0 ++ #[regsIdx, ptsIdx])
        if isLdrQ then
          let hAd := mkAppN (mkConst ``evalMemReadAddr_ldrQ128_addr) #[targetPc, vt, baseReg, imm, pAddr, rbExpr, hAddr]
          let hLen := mkApp (mkConst ``Carbon.length_leBytes128) oldVal
          let hFin := mkAppN (mkConst ``evalMemReadFinish_ldrQ128_leBytes128) #[targetPc, vt, baseReg, imm, rbExpr, oldVal]
          return some (← finishFast (← applyStepLemma arrGoal ``Carbon.step_atom_memRead_noReloc
            (extraArgs ++ #[(`hsp, hSp), (`had, hAd), (`hlen, hLen), (`hfin, hFin)])))
        else
          let (vtVal, hVal) ← readVRegFast rbExpr vt
          let hEval := mkAppN (mkConst ``evalMemWrite_strQ128_addr) #[targetPc, vt, baseReg, imm, pAddr, rbExpr, vtVal, hAddr, hVal]
          let hLen := mkApp2 (mkConst ``leBytes128_len_eq) oldVal vtVal
          return some (← finishFast (← applyStepLemma arrGoal ``Carbon.step_atom_memWrite_ptsTo_noReloc
            (extraArgs ++ #[(`hsp, hSp), (`heval, hEval), (`hlen, hLen)])))

    -- 3. `str q`/`stur q`/`str d` on `ptsToUninit` (`16` or `8` B) and `str x` on `ptsToUninit _ 8`
    if instC.isAppOfArity ``Arm64.Instr.strSimd 3 then
      let am := (instC.getArg! 2).cleanupAnnotations
      let isOff := am.isAppOfArity ``Arm64.AddrMode.Offset 2
      let isUnsc := am.isAppOfArity ``Arm64.AddrMode.UnscaledOffset 2
      let sz := (instC.getArg! 0).cleanupAnnotations
      let isQ := sz.isConstOf ``Arm64.SimdMemSize.Q128
      let isD := sz.isConstOf ``Arm64.SimdMemSize.D64 && isOff
      if (isOff || isUnsc) && (isQ || isD) then
        let (vt, baseReg, imm) := (instC.getArg! 1, am.getArg! 0, am.getArg! 1)
        let rawEa ← mkAppM ``HAdd.hAdd #[mkApp2 (mkConst ``Carbon.MachineRegs.readReg64) rbExpr baseReg, imm]
        let baseVal ← readReg64Fast rbExpr baseReg
        let (ea, mkHAddr) ← canonAddr64 rawEa baseVal imm
        if let some (uIdx, pAddr) ← findUninitSlot? flat.atoms regsIdx ctxIdxs0 ea (if isQ then 16 else 8) then
          let some extraArgs ← mkAtomSideArgs? | return none
          let hSp ← fastProveSpAlign instExpr baseReg rbExpr
          let hAddr ← mkHAddr pAddr
          let (_, hVal) ← readVRegFast rbExpr vt
          let (arrGoal, _) ← rearrangeReachesGoal mvarId onExit pcOrig targetPc hPcEq? P post
            #[ctx0, mkApp (mkConst ``Carbon.regsOwn) rbExpr, getExprAt flat.atoms uIdx]
            flat.atoms (ctxIdxs0 ++ #[regsIdx, uIdx])
          let lem := if isUnsc then ``step_sturQ128_uninit
            else if isQ then ``step_strQ128_uninit else ``step_strD64_uninit
          return some (← finishFast (← applyStepLemma arrGoal lem
            (extraArgs ++ #[(`hsp, hSp), (`haddr, hAddr), (`hval, hVal)])))

    if instC.isAppOfArity ``Arm64.Instr.str 3 &&
       (instC.getArg! 0).cleanupAnnotations.isConstOf ``Arm64.MemWidth.X64 &&
       (instC.getArg! 2).cleanupAnnotations.isAppOfArity ``Arm64.AddrMode.Offset 2 then
      let (rt, am) := (instC.getArg! 1, (instC.getArg! 2).cleanupAnnotations)
      let (baseReg, imm) := (am.getArg! 0, am.getArg! 1)
      let rawEa ← mkAppM ``HAdd.hAdd #[mkApp2 (mkConst ``Carbon.MachineRegs.readReg64) rbExpr baseReg, imm]
      let baseVal ← readReg64Fast rbExpr baseReg
      let (ea, mkHAddr) ← canonAddr64 rawEa baseVal imm
      if let some (uIdx, pAddr) ← findUninitSlot? flat.atoms regsIdx ctxIdxs0 ea 8 then
        let some extraArgs ← mkAtomSideArgs? | return none
        let hSp ← fastProveSpAlign instExpr baseReg rbExpr
        let hAddr ← mkHAddr pAddr
        let rawRt := mkApp2 (mkConst ``Carbon.MachineRegs.readReg64) rbExpr rt
        let rtVal ← readReg64Fast rbExpr rt
        let hVal ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Type rtVal) (← mkEq rawRt rtVal)
        let (arrGoal, _) ← rearrangeReachesGoal mvarId onExit pcOrig targetPc hPcEq? P post
          #[ctx0, mkApp (mkConst ``Carbon.regsOwn) rbExpr, getExprAt flat.atoms uIdx]
          flat.atoms (ctxIdxs0 ++ #[regsIdx, uIdx])
        return some (← finishFast (← applyStepLemma arrGoal ``step_strX64_uninit
          (extraArgs ++ #[(`hsp, hSp), (`haddr, hAddr), (`hval, hVal)])))

    return none

def stepSingleKpInstr (mvarId : MVarId)
    (cached? : Option CachedAtomFacts := none) : MetaM MVarId := do
  let mvarId ← normGoalRegsInPlace mvarId (etaBareFVar := false)
  let saved ← saveState
  try
    if let some g' ← tryStepKpExtra? mvarId cached? then return g'
  catch _ => restoreState saved
  stepSingleNtt768Instr mvarId cached?

def runKpChunkCut (mvarId0 : MVarId) (initBaseExpr : Expr)
    (stopOff? : Option Nat) (maxSteps : Nat) (latchMode : LatchMode)
    (cached? : Option CachedAtomFacts := none) :
    MetaM (MVarId × Nat × Bool × Option Exception) := do
  let curGoal ← normGoalRegsInPlace mvarId0 (etaBareFVar := false)
  if let some stopOff := stopOff? then
    if (← isGoalAtAtomStopOff curGoal initBaseExpr stopOff) then
      return (curGoal, 0, true, none)
  curGoal.withContext do
    let goalTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
    unless goalTy.isAppOfArity ``Carbon.Reaches 4 do
      throwError "kp_chunk_steps: expected `Reaches` goal"
    let (onExit, pc0, P0, post) := (goalTy.getArg! 0, goalTy.getArg! 1, goalTy.getArg! 2, goalTy.getArg! 3)
    let mPcNext ← mkFreshExprMVar bv64Type
    let mPNext ← mkFreshExprMVar (mkConst ``Carbon.SepProp)
    let midPost := Expr.lam `pc' bv64Type
      (mkApp2 (mkConst ``Carbon.sepConj)
        (mkApp (mkConst ``Carbon.pure) (mkApp3 (mkConst ``Eq [Level.one]) bv64Type (.bvar 0) mPcNext))
        mPNext) .default
    let rawChunkTy := mkApp4 (mkConst ``Carbon.Reaches) onExit pc0 P0 midPost
    let savedBeforeChunk ← saveState
    let mChunk ← mkFreshExprSyntheticOpaqueMVar rawChunkTy
    let mut subGoal := mChunk.mvarId!
    let mut stepsDone := 0
    let mut reachedStop := false
    let mut lastErr? : Option Exception := none
    while stepsDone < maxSteps do
      if let some stopOff := stopOff? then
        if (← isGoalAtAtomStopOff subGoal initBaseExpr stopOff) then
          reachedStop := true; break
      let savedStep ← saveState
      try
        subGoal ← stepSingleKpInstr subGoal cached?
        stepsDone := stepsDone + 1
      catch err =>
        restoreState savedStep; lastErr? := some err; break
    if stepsDone == 0 then
      restoreState savedBeforeChunk
      return (curGoal, 0, false, lastErr?)
    subGoal ← finishStepCont subGoal (mkBv64OfNat 0) 0 (normPcAndRegs := false) (reassocPre := true)
    subGoal ← normGoalRegsInPlace subGoal (etaBareFVar := false)
    if let some stopOff := stopOff? then
      if (← isGoalAtAtomStopOff subGoal initBaseExpr stopOff) then reachedStop := true
    let some (pcEnd, PEnd) ← subGoal.withContext do
      let endTy := (← instantiateMVars (← subGoal.getType)).cleanupAnnotations
      let (pcE, pE) := (endTy.getArg! 1, endTy.getArg! 2)
      unless (← isDefEq mPcNext pcE) && (← isDefEq mPNext pE) do
        throwError "kp_chunk_steps: internal error unifying chunk boundary state"
      subGoal.assign (mkApp3 (mkConst ``Carbon.Reaches.refl) onExit pcE pE)
      Pure.pure (some (← instantiateMVars pcE, ← instantiateMVars pE))
      | throwError "kp_chunk_steps: unreachable"
    let chunkPrf ← instantiateMVars mChunk
    let chunkTy ← instantiateMVars rawChunkTy
    let mNext ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Carbon.Reaches) onExit pcEnd PEnd post)
    let cutBody := mkAppN (mkConst ``Carbon.Reaches.cut_at)
      #[onExit, pc0, pcEnd, P0, PEnd, post, .bvar 0, mNext]
    curGoal.assign (mkApp (Expr.lam `_hChunk chunkTy cutBody .default) chunkPrf)
    return (← latchGoalRegsIfNeeded mNext.mvarId! latchMode, stepsDone, reachedStop, lastErr?)

syntax (name := kpChunkStepsTac)
  "kp_chunk_steps" (ppSpace colGt &"to" ppSpace colGt num)? : tactic

@[tactic kpChunkStepsTac]
def evalKpChunkSteps : Tactic := fun stx => withRef stx <| withMainContext do
  let stopOff? ← match stx with
    | `(tactic| kp_chunk_steps to $off:num) => Pure.pure (some off.getNat)
    | `(tactic| kp_chunk_steps) => Pure.pure none
    | _ => throwUnsupportedSyntax
  let mvarId0 ← getMainGoal
  let g' ← withStepperRecDepth <| withDeepSliceMode do
    let mut curGoal ← normGoalRegsInPlace mvarId0 (etaBareFVar := false)
    let cached? ← buildCachedAtomFacts? curGoal
    let some initBaseExpr ← curGoal.withContext do
      let goalTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
      let some (initPl, initAtomId, _, _) ← parseAtomPc? (goalTy.getArg! 1) | throwError "kp_chunk_steps: bad PC"
      Pure.pure (some (mkApp2 (mkConst ``Carbon.ObjLink.LinkPlacement.atomAddr) initPl initAtomId))
      | throwError "kp_chunk_steps: unreachable"
    let mut chunksDone := 0; let mut totalSteps := 0; let mut lastErr? : Option Exception := none
    while chunksDone < 256 do
      if let some stopOff := stopOff? then
        if (← isGoalAtAtomStopOff curGoal initBaseExpr stopOff) then break
      let stillOnAtom ← curGoal.withContext do
        let gTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
        if gTy.isAppOfArity ``Carbon.Reaches 4 then Pure.pure (← parseAtomPc? (gTy.getArg! 1)).isSome else Pure.pure false
      if !stillOnAtom && totalSteps > 0 then break
      let (nextGoal, stepsInChunk, reachedStop, err?) ← runKpChunkCut curGoal initBaseExpr stopOff? 64 .auto cached?
      curGoal := nextGoal
      if err?.isSome then lastErr? := err?
      if stepsInChunk == 0 then
        if stopOff?.isNone && totalSteps == 0 then if let some err := lastErr? then throw err
        break
      totalSteps := totalSteps + stepsInChunk; chunksDone := chunksDone + 1
      if reachedStop || stepsInChunk < 64 then break
    if let some stopOff := stopOff? then
      unless (← isGoalAtAtomStopOff curGoal initBaseExpr stopOff) do
        if let some err := lastErr? then throwError "kp_chunk_steps: stopped early before {stopOff}: {err.toMessageData}"
        throwError "kp_chunk_steps: stopped after {totalSteps} steps before {stopOff}"
    return curGoal
  replaceMainGoal [g']

/-! ## Auto-Frame `O(N)` Spatial Matchers (`prep_kp_entry`, `kp_memset_fast`, `kp_memcpy_fast`) -/

private def collectSepAtomsList : Nat → Expr → Array Expr
  | 0, e => #[e]
  | fuel + 1, e =>
    let ec := e.cleanupAnnotations
    if ec.isAppOfArity ``Carbon.sepConj 2 then
      collectSepAtomsList fuel (ec.getArg! 0) ++ collectSepAtomsList fuel (ec.getArg! 1)
    else if ec.isConstOf ``Carbon.emp then #[] else #[e]

private def mkSepChainExpr (atoms : Array Expr) : Expr :=
  if atoms.size == 0 then mkConst ``Carbon.emp
  else (List.range (atoms.size - 1)).foldr
    (fun i acc => mkApp2 (mkConst ``Carbon.sepConj) (getExprAt atoms i) acc) (getExprAt atoms (atoms.size - 1))

private def appendSepRight : Nat → Expr → Expr → Expr
  | 0, t, rf => mkApp2 (mkConst ``Carbon.sepConj) t rf
  | fuel + 1, t, rf =>
    let tc := t.cleanupAnnotations
    if tc.isAppOfArity ``Carbon.sepConj 2 then
      mkApp2 (mkConst ``Carbon.sepConj) (tc.getArg! 0) (appendSepRight fuel (tc.getArg! 1) rf)
    else mkApp2 (mkConst ``Carbon.sepConj) t rf

private def parsePtsTo128? (e : Expr) : Option (Expr × Expr) :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``Carbon.ptsTo 3 && (ec.getArg! 1).cleanupAnnotations.isConstOf ``Carbon.Dfrac.full &&
     (ec.getArg! 2).cleanupAnnotations.isAppOfArity ``Arm64.leBytes128 1 then
    some (ec.getArg! 0, (ec.getArg! 2).cleanupAnnotations.getArg! 0)
  else none

private def findRegsRb? : Nat → Expr → Option Expr
  | 0, _ => none
  | fuel + 1, e =>
    let ec := e.cleanupAnnotations
    if ec.isAppOfArity ``Carbon.sepConj 2 then
      (findRegsRb? fuel (ec.getArg! 0)).orElse fun _ => findRegsRb? fuel (ec.getArg! 1)
    else if ec.isAppOfArity ``Carbon.regsOwn 1 then some (ec.getArg! 0) else none

private def rewriteTreeKp : Nat → Expr → Expr → Array Expr → Array (Expr × Expr) →
    MetaM (Expr × Expr × Array MVarId)
  | 0, e, _, _, _ => return (e, mkApp (mkConst ``Carbon.Entails.refl) e, #[])
  | fuel + 1, e, rbTarget, scratchAddrs, laneTargets => do
    let ec := e.cleanupAnnotations
    if ec.isAppOfArity ``Carbon.sepConj 2 then
      let (p, q) := (ec.getArg! 0, ec.getArg! 1)
      let (p', hp, gs1) ← rewriteTreeKp fuel p rbTarget scratchAddrs laneTargets
      let (q', hq, gs2) ← rewriteTreeKp fuel q rbTarget scratchAddrs laneTargets
      return (mkApp2 (mkConst ``Carbon.sepConj) p' q',
        mkAppN (mkConst ``Carbon.sepConj_mono) #[p, p', q, q', hp, hq], gs1 ++ gs2)
    else if ec.isAppOfArity ``Carbon.regsOwn 1 then
      let rbAct := ec.getArg! 0
      let mEq ← mkFreshExprSyntheticOpaqueMVar (← mkEq rbAct rbTarget)
      return (mkApp (mkConst ``Carbon.regsOwn) rbTarget,
        mkAppN (mkConst ``regsOwn_entails_of_eq) #[rbAct, rbTarget, mEq], #[mEq.mvarId!])
    else if let some (addr, actVal) := parsePtsTo128? ec then
      for sAddr in scratchAddrs do
        if (← sameAddr64 addr sAddr) then
          let out := mkApp (mkConst ``scratchSlot) sAddr
          return (out, ← mkExpectedTypeHint (mkApp2 (mkConst ``ptsTo_to_scratchSlot) addr actVal)
            (mkApp2 (mkConst ``Carbon.Entails) e out), #[])
      for (lAddr, tgtVal) in laneTargets do
        if (← sameAddr64 addr lAddr) then
          let mEq ← mkFreshExprSyntheticOpaqueMVar (← mkEq actVal tgtVal)
          let out := mkApp3 (mkConst ``Carbon.ptsTo) lAddr (mkConst ``Carbon.Dfrac.full) (mkApp (mkConst ``Arm64.leBytes128) tgtVal)
          return (out, ← mkExpectedTypeHint (mkAppN (mkConst ``ptsTo_leBytes128_eq) #[addr, actVal, tgtVal, mEq])
            (mkApp2 (mkConst ``Carbon.Entails) e out), #[mEq.mvarId!])
      return (e, mkApp (mkConst ``Carbon.Entails.refl) e, #[])
    else if ec.isAppOfArity ``scratchSlot 1 then
      let addr := ec.getArg! 0
      for sAddr in scratchAddrs do
        if (← sameAddr64 addr sAddr) then
          let out := mkApp (mkConst ``scratchSlot) sAddr
          return (out, ← mkExpectedTypeHint (mkApp (mkConst ``Carbon.Entails.refl) out) (mkApp2 (mkConst ``Carbon.Entails) e out), #[])
      return (e, mkApp (mkConst ``Carbon.Entails.refl) e, #[])
    else if ec.isAppOfArity ``Carbon.ptsTo 3 && (ec.getArg! 1).cleanupAnnotations.isConstOf ``Carbon.Dfrac.discarded then
      return (mkConst ``Carbon.emp, mkApp2 (mkConst ``drop_discarded_ptsTo) (ec.getArg! 0) (ec.getArg! 2), #[])
    else return (e, mkApp (mkConst ``Carbon.Entails.refl) e, #[])

private def collectDistinctLeaves : Nat → Expr → Array Expr → Array Expr
  | 0, e, acc => if acc.any (fun x => x == e.cleanupAnnotations) then acc else acc.push e.cleanupAnnotations
  | fuel + 1, e, acc =>
    let ec := e.cleanupAnnotations
    if ec.isAppOfArity ``Carbon.sepConj 2 then collectDistinctLeaves fuel (ec.getArg! 1) (collectDistinctLeaves fuel (ec.getArg! 0) acc)
    else if ec.isConstOf ``Carbon.emp || acc.any (fun x => x == ec) then acc else acc.push ec

private def substLeaves : Nat → Expr → Array Expr → Array Expr → Expr
  | 0, e, leaves, fvars => match leaves.idxOf? e.cleanupAnnotations with | some idx => getExprAt fvars idx | none => e
  | fuel + 1, e, leaves, fvars =>
    let ec := e.cleanupAnnotations
    if ec.isAppOfArity ``Carbon.sepConj 2 then
      mkApp2 (mkConst ``Carbon.sepConj) (substLeaves fuel (ec.getArg! 0) leaves fvars) (substLeaves fuel (ec.getArg! 1) leaves fvars)
    else if ec.isConstOf ``Carbon.emp then ec
    else match leaves.idxOf? ec with | some idx => getExprAt fvars idx | none => e

private def withSepDecls : Nat → Array Expr → (Array Expr → MetaM (Option Expr)) → MetaM (Option Expr)
  | 0, acc, fn => fn acc
  | n + 1, acc, fn =>
    withLocalDeclD (Name.mkSimple s!"_sp{acc.size}") (mkConst ``Carbon.SepProp) fun fv =>
      withSepDecls n (acc.push fv) fn

private def proveSepPerm (pre tgt : Expr) : MetaM Expr := do
  let leaves := collectDistinctLeaves 4096 tgt (collectDistinctLeaves 4096 pre #[])
  let res? ← withSepDecls leaves.size #[] fun fvars => do
    let mPerm ← mkFreshExprSyntheticOpaqueMVar
      (mkApp2 (mkConst ``Carbon.Entails) (substLeaves 4096 pre leaves fvars) (substLeaves 4096 tgt leaves fvars))
    Carbon.sepPermCore mPerm.mvarId!
    return some (mkAppN (← mkLambdaFVars fvars (← instantiateMVars mPerm)) leaves)
  return res?.getD (mkConst ``Carbon.emp)

private def expandStackDef : Nat → Name → Expr → MetaM Expr
  | 0, _, s => return s
  | fuel + 1, stackDefName, s => do
    let sc := s.cleanupAnnotations
    if sc.isAppOfArity ``Carbon.sepConj 2 then
      return mkApp2 (mkConst ``Carbon.sepConj) (← expandStackDef fuel stackDefName (sc.getArg! 0)) (← expandStackDef fuel stackDefName (sc.getArg! 1))
    else if sc.getAppFn.isConstOf stackDefName then return (← unfoldDefinition? sc).getD s
    else return s

syntax (name := prepKpEntryTac) "prep_kp_entry" ppSpace ident ppSpace term : tactic

/-- Given `prefixFn : MachineRegs → SepProp` (without trailing `R`), collects unmatched leaves
    into `R_frame`, appends `∗ R_frame`, and proves spatial entailment in `O(N)`. -/
@[tactic prepKpEntryTac]
def evalPrepKpEntry : Tactic := fun stx => withRef stx <| withMainContext do
  let `(tactic| prep_kp_entry $stackDefId:ident $prefixFnStx:term) := stx | throwUnsupportedSyntax
  let g ← getMainGoal
  g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
    unless tgt.isAppOfArity ``Carbon.Reaches 4 do throwError "prep_kp_entry: expected `Reaches`"
    let (onExit, pc, preActual, post) := (tgt.getArg! 0, tgt.getArg! 1, tgt.getArg! 2, tgt.getArg! 3)
    let some rbActual := findRegsRb? 4096 preActual | throwError "prep_kp_entry: no `regsOwn`"
    let prefixFn ← elabTermEnsuringType prefixFnStx
      (some (← mkArrow (mkConst ``Carbon.MachineRegs) (mkConst ``Carbon.SepProp)))
    let prefixPre := (mkApp prefixFn rbActual).headBeta
    let prefixUnfolded ← expandStackDef 4096 (← resolveGlobalConstNoOverload stackDefId) prefixPre
    let some rbTarget := findRegsRb? 4096 prefixUnfolded | throwError "prep_kp_entry: no target `regsOwn`"
    let mut scratchAddrs : Array Expr := #[]
    let mut laneTargets : Array (Expr × Expr) := #[]
    let mut nonMemPfx : Array Expr := #[]
    for a in collectSepAtomsList 4096 prefixUnfolded do
      let ac := a.cleanupAnnotations
      if ac.isAppOfArity ``scratchSlot 1 then scratchAddrs := scratchAddrs.push (ac.getArg! 0)
      else if let some (lAddr, tgtVal) := parsePtsTo128? ac then laneTargets := laneTargets.push (lAddr, tgtVal)
      else if !ac.isAppOfArity ``Carbon.regsOwn 1 then nonMemPfx := nonMemPfx.push a
    let (preNorm, hNorm, eqGoals) ← rewriteTreeKp 4096 preActual rbTarget scratchAddrs laneTargets
    let mut usedPfx : Array Bool := Array.replicate nonMemPfx.size false
    let mut frameAtoms : Array Expr := #[]
    for a in collectSepAtomsList 4096 preNorm do
      let ac := a.cleanupAnnotations
      if ac.isAppOfArity ``Carbon.regsOwn 1 then pure ()
      else if ac.isAppOfArity ``scratchSlot 1 &&
              (← scratchAddrs.anyM fun s => sameAddr64 s (ac.getArg! 0)) then
        pure ()
      else if let some (addr, _) := parsePtsTo128? ac then
        if !(← laneTargets.anyM fun (la, _) => sameAddr64 la addr) then
          frameAtoms := frameAtoms.push a
      else
        let mut matched := false
        for j in [0 : nonMemPfx.size] do
          let pfxJ := getExprAt nonMemPfx j
          if !(usedPfx[j]?.getD true) && (ac == pfxJ.cleanupAnnotations || (← withReducible (isDefEq a pfxJ))) then
            usedPfx := usedPfx.set! j true; matched := true; break
        if !matched then frameAtoms := frameAtoms.push a
    let rFrame := mkSepChainExpr frameAtoms
    let targetPre := appendSepRight 4096 prefixPre rFrame
    let hPerm ← proveSepPerm preNorm (appendSepRight 4096 prefixUnfolded rFrame)
    let hFull := mkAppN (mkConst ``Carbon.Entails.trans) #[preActual, preNorm, targetPre, hNorm, hPerm]
    let mCont ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Carbon.Reaches) onExit pc targetPre post)
    g.assign (mkAppN (mkConst ``Carbon.Reaches.mono_pre) #[onExit, pc, preActual, targetPre, post, hFull, mCont])
    replaceMainGoal (eqGoals.toList ++ [mCont.mvarId!])

private def extractCallHeader (g : MVarId) (tag : String) :
    MetaM (Expr × Expr × Expr × Expr × Nat × Array Expr × Nat × Nat × Expr) := do
  let some res ← g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
    unless tgt.isAppOfArity ``Carbon.Reaches 4 do throwError "{tag}: expected `Reaches`"
    let (onExit, pc, pre, post) := (tgt.getArg! 0, tgt.getArg! 1, tgt.getArg! 2, tgt.getArg! 3)
    let some (_, _, curOff, _) ← parseAtomPc? pc | throwError "{tag}: bad PC"
    let allAtoms := collectSepAtomsList 4096 pre
    let mut ctxIdx? : Option Nat := none
    let mut regsIdx? : Option (Nat × Expr) := none
    for i in [0 : allAtoms.size] do
      let ac := (getExprAt allAtoms i).cleanupAnnotations
      if ctxIdx?.isNone && ac.isAppOfArity ``FromSeedLoadedCtx 1 then ctxIdx? := some i
      else if regsIdx?.isNone && ac.isAppOfArity ``Carbon.regsOwn 1 then regsIdx? := some (i, ac.getArg! 0)
    let (some cIdx, some (rIdx, rbExpr)) := (ctxIdx?, regsIdx?)
      | throwError "{tag}: missing FromSeedLoadedCtx or regsOwn"
    return some (onExit, pc, pre, post, curOff, allAtoms, cIdx, rIdx, rbExpr)
    | throwError "{tag}: unreachable"
  return res

syntax (name := kpMemsetFastTac) "kp_memset_fast"
  (ppSpace colGt term:max) (ppSpace colGt term:max) (ppSpace colGt term:max) (ppSpace colGt term:max) : tactic

/-- Partition `P` into `StackBelow ∗ ptsToUninit ∗ Frame` and apply `step_kp_memset` in `O(N)`. -/
@[tactic kpMemsetFastTac]
def evalKpMemsetFast : Tactic := fun stx => withRef stx <| withMainContext do
  let `(tactic| kp_memset_fast $hplStx:term $hvenStx:term $hspStx:term $hbndStx:term) := stx
    | throwUnsupportedSyntax
  let g ← getMainGoal
  let (onExit, pc, pre, post, curOff, allAtoms, cIdx, rIdx, rbExpr) ← extractCallHeader g "kp_memset_fast"
  g.withContext do
    let x0Val ← readReg64Fast rbExpr (mkConst ``Arm64.Reg.x0)
    let x2Val ← readReg64Fast rbExpr (mkConst ``Arm64.Reg.x2)
    let some x2Bv ← evalBv64Lit? x2Val | throwError "kp_memset_fast: non-constant x2: {x2Val}"
    let lenNat := x2Bv.toNat
    let mut sbIdx? : Option Nat := none
    let mut dstIdx? : Option Nat := none
    let mut frameAtoms : Array Expr := #[]
    for i in [0 : allAtoms.size] do
      if i != cIdx && i != rIdx then
        let ai := getExprAt allAtoms i
        let ac := ai.cleanupAnnotations
        if sbIdx?.isNone && ac.isAppOfArity ``Carbon.StackBelow 2 then sbIdx? := some i
        else if dstIdx?.isNone && ac.isAppOfArity ``Carbon.ptsToUninit 2 &&
                (← evalClosedNat? (ac.getArg! 1)) == some lenNat &&
                (← sameAddr64 (ac.getArg! 0) x0Val) then
          dstIdx? := some i
        else frameAtoms := frameAtoms.push ai
    let (some sbIdx, some dstIdx) := (sbIdx?, dstIdx?)
      | throwError "kp_memset_fast: missing StackBelow or ptsToUninit dst {lenNat}"
    let pReord := mkApp2 (mkConst ``Carbon.sepConj) (getExprAt allAtoms cIdx)
      (mkApp2 (mkConst ``Carbon.sepConj) (getExprAt allAtoms rIdx)
        (mkApp2 (mkConst ``Carbon.sepConj) (getExprAt allAtoms sbIdx)
          (mkApp2 (mkConst ``Carbon.sepConj) (getExprAt allAtoms dstIdx) (mkSepChainExpr frameAtoms))))
    let hPerm ← proveSepPerm pre pReord
    let mMid ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Carbon.Reaches) onExit pc pReord post)
    g.assign (mkAppN (mkConst ``Carbon.Reaches.mono_pre) #[onExit, pc, pre, pReord, post, hPerm, mMid])
    replaceMainGoal [mMid.mvarId!]
    evalTactic (← `(tactic| refine step_kp_memset $hplStx (off := $(Syntax.mkNumLit (toString curOff))) rfl $hvenStx
      (by decide) (by decide) (by decide) (by decide) $hspStx rfl rfl rfl $hbndStx Carbon.Entails.rfl (fun rbPost => ?_)))
    evalTactic (← `(tactic| rcases rbPost with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩⟩))
    evalTactic (← `(tactic| dsimp only [FromSeedSampleNttRules.csRegs]))

syntax (name := kpMemcpyFastTac) "kp_memcpy_fast"
  (ppSpace colGt term:max) (ppSpace colGt term:max) (ppSpace colGt term:max)
  (ppSpace colGt term:max) (ppSpace colGt term:max) (ppSpace colGt term:max) : tactic

/-- Partition `P` into `StackBelow ∗ (ptsToUninit dst len ∗ ptsTo src dq srcBs) ∗ Frame` and apply `step_kp_memcpy`. -/
@[tactic kpMemcpyFastTac]
def evalKpMemcpyFast : Tactic := fun stx => withRef stx <| withMainContext do
  let `(tactic| kp_memcpy_fast $hplStx:term $hvenStx:term $hspStx:term $hlenStx:term $hdstStx:term $hsrcStx:term) := stx
    | throwUnsupportedSyntax
  let g ← getMainGoal
  let (onExit, pc, pre, post, curOff, allAtoms, cIdx, rIdx, rbExpr) ← extractCallHeader g "kp_memcpy_fast"
  g.withContext do
    let x0Val ← readReg64Fast rbExpr (mkConst ``Arm64.Reg.x0)
    let x1Val ← readReg64Fast rbExpr (mkConst ``Arm64.Reg.x1)
    let x2Val ← readReg64Fast rbExpr (mkConst ``Arm64.Reg.x2)
    let some x2Bv ← evalBv64Lit? x2Val | throwError "kp_memcpy_fast: non-constant x2: {x2Val}"
    let lenNat := x2Bv.toNat
    let mut sbIdx? : Option Nat := none
    let mut dstIdx? : Option Nat := none
    let mut srcIdx? : Option Nat := none
    let mut frameAtoms : Array Expr := #[]
    for i in [0 : allAtoms.size] do
      if i != cIdx && i != rIdx then
        let ai := getExprAt allAtoms i
        let ac := ai.cleanupAnnotations
        if sbIdx?.isNone && ac.isAppOfArity ``Carbon.StackBelow 2 then sbIdx? := some i
        else if dstIdx?.isNone && ac.isAppOfArity ``Carbon.ptsToUninit 2 &&
                (← evalClosedNat? (ac.getArg! 1)) == some lenNat && (← sameAddr64 (ac.getArg! 0) x0Val) then
          dstIdx? := some i
        else if srcIdx?.isNone && ac.isAppOfArity ``Carbon.ptsTo 3 && (← sameAddr64 (ac.getArg! 0) x1Val) then
          srcIdx? := some i
        else frameAtoms := frameAtoms.push ai
    let (some sbIdx, some dstIdx, some srcIdx) := (sbIdx?, dstIdx?, srcIdx?)
      | throwError "kp_memcpy_fast: missing StackBelow, ptsToUninit dst, or ptsTo src"
    let pReord := mkApp2 (mkConst ``Carbon.sepConj) (getExprAt allAtoms cIdx)
      (mkApp2 (mkConst ``Carbon.sepConj) (getExprAt allAtoms rIdx)
        (mkApp2 (mkConst ``Carbon.sepConj) (getExprAt allAtoms sbIdx)
          (mkApp2 (mkConst ``Carbon.sepConj) (mkApp2 (mkConst ``Carbon.sepConj) (getExprAt allAtoms dstIdx) (getExprAt allAtoms srcIdx)) (mkSepChainExpr frameAtoms))))
    let hPerm ← proveSepPerm pre pReord
    let mMid ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Carbon.Reaches) onExit pc pReord post)
    g.assign (mkAppN (mkConst ``Carbon.Reaches.mono_pre) #[onExit, pc, pre, pReord, post, hPerm, mMid])
    replaceMainGoal [mMid.mvarId!]
    evalTactic (← `(tactic| refine step_kp_memcpy $hplStx (off := $(Syntax.mkNumLit (toString curOff))) rfl $hvenStx
      (by decide) (by decide) (by decide) (by decide) $hspStx rfl rfl rfl $hlenStx $hdstStx $hsrcStx Carbon.Entails.rfl (fun rbPost => ?_)))
    evalTactic (← `(tactic| rcases rbPost with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩⟩))
    evalTactic (← `(tactic| dsimp only [FromSeedSampleNttRules.csRegs]))

syntax (name := kpPullTac) "kp_pull" ppSpace term : tactic
/-- Pull `target` to the front of the `Reaches` precondition as `target ∗ frame`. -/
@[tactic kpPullTac]
def evalKpPull : Tactic := fun stx => withRef stx <| withMainContext do
  let `(tactic| kp_pull $targetStx:term) := stx | throwUnsupportedSyntax
  let g ← getMainGoal
  g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
    unless tgt.isAppOfArity ``Carbon.Reaches 4 do throwError "kp_pull: expected `Reaches`"
    let (onExit, pc, pre, post) := (tgt.getArg! 0, tgt.getArg! 1, tgt.getArg! 2, tgt.getArg! 3)
    let res ← pullAtomsToFront pre (← elabTermEnsuringType targetStx (some (mkConst ``Carbon.SepProp))) (dupPersistent := true)
    let newPre := mkApp2 (mkConst ``Carbon.sepConj) res.target res.frameExpr
    let mNext ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Carbon.Reaches) onExit pc newPre post)
    g.assign (← mkEqMPR (← mkCongrArg (Expr.lam `_p (mkConst ``Carbon.SepProp) (mkApp4 (mkConst ``Carbon.Reaches) onExit pc (.bvar 0) post) .default) res.eqProof) mNext)
    replaceMainGoal [mNext.mvarId!]

end LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttStep
