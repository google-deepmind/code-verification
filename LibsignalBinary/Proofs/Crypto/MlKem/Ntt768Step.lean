/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdShifts -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdPerm -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves -- proof-setup: allow-public-import
public meta import Lean
public meta import ProofLib
public meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdShifts -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdPerm -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves -- proof-setup: allow-public-import

/-!
# Fast O(1) ML-KEM-768 AdvSIMD & Scalar/Memory Stepper (`LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step`)

Provides `ntt768_step` and `ntt768_chunk_steps` dispatching all 171 AdvSIMD/FP pure instruction
shapes across ML-KEM-768 Incremental (`from_seed`, `encapsulate1`, `decapsulate_compressed_key`) in
`O(1)` via direct `mkAppN` bridges to `HookDischarge.CryptoMlKem.Poly.*` vector operations, while
delegating scalar instructions, relocations, and stack/`.rodata` vector loads/stores to
`AtomSep.SymExecImpl.symStepCore` (`LibsignalBinary`).
-/

set_option autoImplicit false

public meta section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step

open Lean Meta Elab Tactic
open AtomSep (flattenSepConj)
open AtomSep.SymExecImpl (parseAtomPc? resolveCodeAtomAndCtx evalClosedBitVecNat? evalClosedNat?
  mkCheckedDecideProof? proveCheckMemSPAligned proveSpMod16Zero? tryCanonSignedAtomPc?
  preReduceConcreteRegs findRegsOwnInAtoms mkBv64OfNat rearrangeReachesGoal applyStepLemma
  finishStepCont symStepCore normGoalRegsInPlace bv64Type withStepperRecDepth withDeepSliceMode
  fmtHexOff)
open AtomSep.BlockChunkImpl (LatchMode isGoalAtAtomStopOff latchGoalRegsIfNeeded parseSymChunkKVs)

private def evalBoolArg? (e : Expr) : MetaM (Option Bool) := do
  let w ← whnf e
  if w.isConstOf ``Bool.true then return some true
  else if w.isConstOf ``Bool.false then return some false
  else return none

private def mkBoolReflTrue (lhs : Expr) : MetaM Expr :=
  mkExpectedTypeHint
    (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
    (mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool) lhs (mkConst ``Bool.true))

private def mkNatRefl (lhs : Expr) (n : Nat) : MetaM Expr :=
  mkExpectedTypeHint
    (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit n))
    (mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Nat) lhs (mkNatLit n))

private def bv128Type : Expr := mkApp (mkConst ``BitVec) (mkNatLit 128)

/-- Direct `O(1)` proof term builder for `AtomSep.evalPureInstr? targetPc instExpr rbExpr = some ...`
    covering all 171 pure AdvSIMD/FP instruction shapes in ML-KEM-768 Incremental. -/
def evalFastNtt768Simd? (targetPc instExpr rbExpr : Expr) : MetaM (Option Expr) := do
  let instC := instExpr.cleanupAnnotations
  -- 1. `.simdThreeSame q u size rm opcode rn rd`
  if instC.isAppOfArity ``Arm64.Instr.simdThreeSame 7 then
    let some q ← evalBoolArg? (instC.getArg! 0) | return none
    let some u ← evalBoolArg? (instC.getArg! 1) | return none
    let some sz ← evalClosedBitVecNat? 2 (instC.getArg! 2) | return none
    let rm := instC.getArg! 3
    let some opc ← evalClosedBitVecNat? 5 (instC.getArg! 4) | return none
    let rn := instC.getArg! 5
    let rd := instC.getArg! 6
    match q, u, sz.toNat, opc.toNat with
    | true,  false, 1, 16 => return some (mkAppN (mkConst ``Ntt768SimdBase.evalPure_simdAdd8h) #[targetPc, rm, rn, rd, rbExpr])
    | true,  false, 2, 16 => return some (mkAppN (mkConst ``Ntt768SimdBase.evalPure_simdAdd4s) #[targetPc, rm, rn, rd, rbExpr])
    | true,  false, 3, 16 => return some (mkAppN (mkConst ``Ntt768SimdBase.evalPure_simdAdd2d) #[targetPc, rm, rn, rd, rbExpr])
    | true,  true,  1, 16 => return some (mkAppN (mkConst ``Ntt768SimdBase.evalPure_simdSub8h) #[targetPc, rm, rn, rd, rbExpr])
    | true,  false, 1, 19 => return some (mkAppN (mkConst ``Ntt768SimdBase.evalPure_simdMul8h) #[targetPc, rm, rn, rd, rbExpr])
    | true,  false, 1, 18 => return some (mkAppN (mkConst ``Ntt768SimdBase.evalPure_simdMla8h) #[targetPc, rm, rn, rd, rbExpr])
    | true,  true,  1, 18 => return some (mkAppN (mkConst ``SimdEval.evalSimdThreeSamePure?_mls_8h) #[targetPc, rm, rn, rd, rbExpr])
    | true,  false, 1, 22 => return some (mkAppN (mkConst ``Ntt768SimdBase.evalPure_simdSqdmulh8h) #[targetPc, rm, rn, rd, rbExpr])
    | true,  true,  1, 22 => return some (mkAppN (mkConst ``AtomSep.evalSimdThreeSamePure?_sqrdmulh_8h) #[targetPc, rm, rn, rd, rbExpr])
    | true,  false, 2, 22 => return some (mkAppN (mkConst ``Ntt768SimdBase.evalPure_simdSqdmulh4s) #[targetPc, rm, rn, rd, rbExpr])
    | true,  false, 0, 3  => return some (mkAppN (mkConst ``Ntt768SimdBase.evalPure_simdAnd16b) #[targetPc, rm, rn, rd, rbExpr])
    | false, false, 0, 3  => return some (mkAppN (mkConst ``Ntt768SimdBase.evalPure_simdAnd8b) #[targetPc, rm, rn, rd, rbExpr])
    | true,  false, 1, 3  => return some (mkAppN (mkConst ``Ntt768SimdBase.evalPure_simdBic16b) #[targetPc, rm, rn, rd, rbExpr])
    | true,  false, 2, 3  =>
      let some rmBv ← evalClosedBitVecNat? 5 rm | return none
      let some rnBv ← evalClosedBitVecNat? 5 rn | return none
      if rmBv == rnBv then
        return some (mkAppN (mkConst ``Ntt768SimdBase.evalPure_simdMov16b) #[targetPc, rn, rd, rbExpr])
      else
        return some (mkAppN (mkConst ``Ntt768SimdBase.evalPure_simdOrr16b) #[targetPc, rm, rn, rd, rbExpr])
    | true,  true,  0, 3  => return some (mkAppN (mkConst ``Ntt768SimdBase.evalPure_simdEor16b) #[targetPc, rm, rn, rd, rbExpr])
    | true,  true,  1, 3  => return some (mkAppN (mkConst ``Ntt768SimdBase.evalPure_simdBsl16b) #[targetPc, rm, rn, rd, rbExpr])
    | true,  true,  2, 3  => return some (mkAppN (mkConst ``SimdEval.evalSimdThreeSamePure?_bit_16b) #[targetPc, rm, rn, rd, rbExpr])
    | true,  true,  1, 8  => return some (mkAppN (mkConst ``Ntt768SimdShifts.evalPure_simdUshl8h) #[targetPc, rm, rn, rd, rbExpr])
    | false, true,  1, 8  => return some (mkAppN (mkConst ``Ntt768SimdShifts.evalPure_simdUshl4h) #[targetPc, rm, rn, rd, rbExpr])
    | true,  false, 1, 8  => return some (mkAppN (mkConst ``Ntt768SimdShifts.evalPure_simdSshl8h) #[targetPc, rm, rn, rd, rbExpr])
    | true,  true,  1, 7  => return some (mkAppN (mkConst ``Ntt768SimdShifts.evalPure_simdCmhs8h) #[targetPc, rm, rn, rd, rbExpr])
    | _, _, _, _ => return none

  -- 2. `.simdImmShift q u immh immb opcode rn rd`
  if instC.isAppOfArity ``Arm64.Instr.simdImmShift 7 then
    let (qExpr, uExpr, immh, immb, opcExpr, rn, rd) :=
      (instC.getArg! 0, instC.getArg! 1, instC.getArg! 2, instC.getArg! 3, instC.getArg! 4, instC.getArg! 5, instC.getArg! 6)
    let (some q, some u) := (← evalBoolArg? qExpr, ← evalBoolArg? uExpr) | return none
    let (some immhBv, some immbBv, some opcBv) :=
      (← evalClosedBitVecNat? 4 immh, ← evalClosedBitVecNat? 3 immb, ← evalClosedBitVecNat? 5 opcExpr) | return none
    let immhb := immhBv.toNat * 8 + immbBv.toNat
    if immhBv == 0#4 then
      if !q then return none
      let chkConst := mkApp2 (mkConst ``Ntt768SimdPerm.isModImmConstOpc) uExpr opcExpr
      if (← evalBoolArg? chkConst) == some true then
        let cRaw := mkApp4 (mkConst ``Ntt768SimdPerm.modImmConst128) uExpr immb opcExpr rn
        let some cVal ← evalClosedBitVecNat? 128 cRaw | return none
        let cLit := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 128) (mkNatLit cVal.toNat)
        let hC ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv128Type cLit) (← mkEq cRaw cLit)
        return some (mkAppN (mkConst ``Ntt768SimdPerm.evalPure_simdModImm_const)
          #[targetPc, uExpr, immb, opcExpr, rn, rd, rbExpr, cLit, ← mkBoolReflTrue chkConst, hC])
      if u then
        let chkBic := mkApp (mkConst ``Ntt768SimdPerm.isModImmBicOpc) opcExpr
        if (← evalBoolArg? chkBic) == some true then
          let mRaw := mkApp3 (mkConst ``Ntt768SimdPerm.modImmBicMask128) immb opcExpr rn
          let some mVal ← evalClosedBitVecNat? 128 mRaw | return none
          let mLit := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 128) (mkNatLit mVal.toNat)
          let hM ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv128Type mLit) (← mkEq mRaw mLit)
          return some (mkAppN (mkConst ``Ntt768SimdPerm.evalPure_simdModImm_bic128)
            #[targetPc, immb, opcExpr, rn, rd, rbExpr, mLit, ← mkBoolReflTrue chkBic, hM])
      return none
    let catToNat := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 7) (← mkAppM ``HAppend.hAppend #[immh, immb])
    let mkRangeBnd := fun (lo hi : Nat) => do
      let p ← mkAppM ``And #[← mkAppM ``LE.le #[mkNatLit lo, catToNat], ← mkAppM ``LT.lt #[catToNat, mkNatLit hi]]
      mkBoolReflTrue (← mkAppOptM ``decide #[some p, none])
    let mkGe64 := fun (_ : Unit) => do
      let p ← mkAppM ``LE.le #[mkNatLit 64, catToNat]
      mkBoolReflTrue (← mkAppOptM ``decide #[some p, none])
    if q && !u && 16 ≤ immhb && immhb < 32 && opcBv == 0#5 then
      return some (mkAppN (mkConst ``Ntt768SimdShifts.evalPure_simdSshr8h) #[targetPc, immh, immb, rn, rd, rbExpr, mkNatLit (32 - immhb), ← mkRangeBnd 16 32, ← mkNatRefl (← mkAppM ``HSub.hSub #[mkNatLit 32, catToNat]) (32 - immhb)])
    if q && u && 16 ≤ immhb && immhb < 32 && opcBv == 0#5 then
      return some (mkAppN (mkConst ``Ntt768SimdShifts.evalPure_simdUshr8h) #[targetPc, immh, immb, rn, rd, rbExpr, mkNatLit (32 - immhb), ← mkRangeBnd 16 32, ← mkNatRefl (← mkAppM ``HSub.hSub #[mkNatLit 32, catToNat]) (32 - immhb)])
    if q && u && 32 ≤ immhb && immhb < 64 && opcBv == 0#5 then
      return some (mkAppN (mkConst ``Ntt768SimdShifts.evalPure_simdUshr4s) #[targetPc, immh, immb, rn, rd, rbExpr, mkNatLit (64 - immhb), ← mkRangeBnd 32 64, ← mkNatRefl (← mkAppM ``HSub.hSub #[mkNatLit 64, catToNat]) (64 - immhb)])
    if q && !u && 32 ≤ immhb && immhb < 64 && opcBv == 10#5 then
      return some (mkAppN (mkConst ``Ntt768SimdShifts.evalPure_simdShl4s) #[targetPc, immh, immb, rn, rd, rbExpr, mkNatLit (immhb - 32), ← mkRangeBnd 32 64, ← mkNatRefl (← mkAppM ``HSub.hSub #[catToNat, mkNatLit 32]) (immhb - 32)])
    if q && !u && 64 ≤ immhb && opcBv == 10#5 then
      return some (mkAppN (mkConst ``Ntt768SimdShifts.evalPure_simdShl2d) #[targetPc, immh, immb, rn, rd, rbExpr, mkNatLit (immhb - 64), ← mkGe64 (), ← mkNatRefl (← mkAppM ``HSub.hSub #[catToNat, mkNatLit 64]) (immhb - 64)])
    if q && u && 64 ≤ immhb && opcBv == 2#5 then
      let hhi ← mkBoolReflTrue (mkApp3 (mkConst ``BitVec.getLsbD) (mkNatLit 4) immh (mkNatLit 3))
      return some (mkAppN (mkConst ``Ntt768SimdShifts.evalPure_simdUsra2d) #[targetPc, immh, immb, rn, rd, rbExpr, mkNatLit (128 - immhb), hhi, ← mkNatRefl (← mkAppM ``HSub.hSub #[mkNatLit 128, catToNat]) (128 - immhb)])
    if q && u && 32 ≤ immhb && immhb < 64 && opcBv == 10#5 then
      return some (mkAppN (mkConst ``Ntt768SimdShifts.evalPure_simdSli4s) #[targetPc, immh, immb, rn, rd, rbExpr, mkNatLit (immhb - 32), ← mkRangeBnd 32 64, ← mkNatRefl (← mkAppM ``HSub.hSub #[catToNat, mkNatLit 32]) (immhb - 32)])
    if q && u && 64 ≤ immhb && opcBv == 10#5 then
      return some (mkAppN (mkConst ``Ntt768SimdShifts.evalPure_simdSli2d) #[targetPc, immh, immb, rn, rd, rbExpr, mkNatLit (immhb - 64), ← mkGe64 (), ← mkNatRefl (← mkAppM ``HSub.hSub #[catToNat, mkNatLit 64]) (immhb - 64)])
    if !q && !u && immhBv == 2#4 && immbBv == 0#3 && opcBv == 16#5 then
      return some (mkAppN (mkConst ``Ntt768SimdShifts.evalPure_simdShrn4h16) #[targetPc, rn, rd, rbExpr])
    if !q && u && immhBv == 1#4 && immbBv == 0#3 && opcBv == 20#5 then
      return some (mkAppN (mkConst ``Ntt768SimdShifts.evalPure_simdUshll8h0) #[targetPc, rn, rd, rbExpr])
    return none

  -- 3. `.simdTwoRegMisc q u size opcode rn rd`
  if instC.isAppOfArity ``Arm64.Instr.simdTwoRegMisc 6 then
    let (some q, some u) := (← evalBoolArg? (instC.getArg! 0), ← evalBoolArg? (instC.getArg! 1)) | return none
    let (some sz, some opc) := (← evalClosedBitVecNat? 2 (instC.getArg! 2), ← evalClosedBitVecNat? 5 (instC.getArg! 3)) | return none
    let (rn, rd) := (instC.getArg! 4, instC.getArg! 5)
    match q, u, sz.toNat, opc.toNat with
    | true,  false, 1, 9  => return some (mkAppN (mkConst ``Ntt768SimdShifts.evalPure_simdCmeqZero8h) #[targetPc, rn, rd, rbExpr])
    | true,  false, 1, 10 => return some (mkAppN (mkConst ``Ntt768SimdShifts.evalPure_simdCmltZero8h) #[targetPc, rn, rd, rbExpr])
    | true,  false, 2, 0  => return some (mkAppN (mkConst ``Ntt768SimdShifts.evalPure_simdRev64_4s) #[targetPc, rn, rd, rbExpr])
    | true,  true,  3, 15 => return some (mkAppN (mkConst ``Ntt768SimdShifts.evalPure_simdFneg2d) #[targetPc, rn, rd, rbExpr])
    | false, false, 1, 18 => return some (mkAppN (mkConst ``Ntt768SimdShifts.evalPure_simdXtn4h) #[targetPc, rn, rd, rbExpr])
    | _, _, _, _ => return none

  -- 4. `.simdAcrossLanes q u size opcode rn rd`
  if instC.isAppOfArity ``Arm64.Instr.simdAcrossLanes 6 then
    let (some q, some u) := (← evalBoolArg? (instC.getArg! 0), ← evalBoolArg? (instC.getArg! 1)) | return none
    let (some sz, some opc) := (← evalClosedBitVecNat? 2 (instC.getArg! 2), ← evalClosedBitVecNat? 5 (instC.getArg! 3)) | return none
    let (rn, rd) := (instC.getArg! 4, instC.getArg! 5)
    match q, u, sz.toNat, opc.toNat with
    | false, false, 1, 27 => return some (mkAppN (mkConst ``Ntt768SimdPerm.evalPure_simdAddv4h) #[targetPc, rn, rd, rbExpr])
    | true,  false, 1, 27 => return some (mkAppN (mkConst ``Ntt768SimdPerm.evalPure_simdAddv8h) #[targetPc, rn, rd, rbExpr])
    | _, _, _, _ => return none

  -- 5. `.simdExt q rm imm4 rn rd`
  if instC.isAppOfArity ``Arm64.Instr.simdExt 5 then
    let some q ← evalBoolArg? (instC.getArg! 0) | return none
    let some imm4 ← evalClosedBitVecNat? 4 (instC.getArg! 2) | return none
    if q && imm4 == 8#4 then
      return some (mkAppN (mkConst ``Ntt768SimdPerm.evalPure_simdExt16b_8) #[targetPc, instC.getArg! 1, instC.getArg! 3, instC.getArg! 4, rbExpr])
    return none

  -- 6. `.simdTbl q rm len isTbx rn rd`
  if instC.isAppOfArity ``Arm64.Instr.simdTbl 6 then
    let (some q, some isTbx) := (← evalBoolArg? (instC.getArg! 0), ← evalBoolArg? (instC.getArg! 3)) | return none
    let some len ← evalClosedBitVecNat? 2 (instC.getArg! 2) | return none
    if q && !isTbx && len == 0#2 then
      return some (mkAppN (mkConst ``Ntt768SimdPerm.evalPure_simdTbl16b) #[targetPc, instC.getArg! 1, instC.getArg! 4, instC.getArg! 5, rbExpr])
    if q && !isTbx && len == 1#2 then
      return some (mkAppN (mkConst ``Ntt768SimdPerm.evalPure_simdTbl2_16b) #[targetPc, instC.getArg! 1, instC.getArg! 4, instC.getArg! 5, rbExpr])
    return none

  -- 7. `.simdPermute q size rm opcode rn rd`
  if instC.isAppOfArity ``Arm64.Instr.simdPermute 6 then
    let some q ← evalBoolArg? (instC.getArg! 0) | return none
    let (some sz, some opc) := (← evalClosedBitVecNat? 2 (instC.getArg! 1), ← evalClosedBitVecNat? 3 (instC.getArg! 3)) | return none
    let (rm, rn, rd) := (instC.getArg! 2, instC.getArg! 4, instC.getArg! 5)
    if !q then return none
    match sz.toNat, opc.toNat with
    | 1, 2 => return some (mkAppN (mkConst ``Ntt768SimdPerm.evalPure_simdTrn1_8h) #[targetPc, rm, rn, rd, rbExpr])
    | 1, 6 => return some (mkAppN (mkConst ``Ntt768SimdPerm.evalPure_simdTrn2_8h) #[targetPc, rm, rn, rd, rbExpr])
    | 2, 2 => return some (mkAppN (mkConst ``Ntt768SimdPerm.evalPure_simdTrn1_4s) #[targetPc, rm, rn, rd, rbExpr])
    | 2, 6 => return some (mkAppN (mkConst ``Ntt768SimdPerm.evalPure_simdTrn2_4s) #[targetPc, rm, rn, rd, rbExpr])
    | 1, 1 => return some (mkAppN (mkConst ``Ntt768SimdPerm.evalPure_simdUzp1_8h) #[targetPc, rm, rn, rd, rbExpr])
    | 1, 5 => return some (mkAppN (mkConst ``Ntt768SimdPerm.evalPure_simdUzp2_8h) #[targetPc, rm, rn, rd, rbExpr])
    | 2, 1 => return some (mkAppN (mkConst ``Ntt768SimdPerm.evalPure_simdUzp1_4s) #[targetPc, rm, rn, rd, rbExpr])
    | 1, 3 => return some (mkAppN (mkConst ``Ntt768SimdPerm.evalPure_simdZip1_8h) #[targetPc, rm, rn, rd, rbExpr])
    | 1, 7 => return some (mkAppN (mkConst ``Ntt768SimdPerm.evalPure_simdZip2_8h) #[targetPc, rm, rn, rd, rbExpr])
    | 3, 3 => return some (mkAppN (mkConst ``Ntt768SimdPerm.evalPure_simdZip1_2d) #[targetPc, rm, rn, rd, rbExpr])
    | 3, 7 => return some (mkAppN (mkConst ``Ntt768SimdPerm.evalPure_simdZip2_2d) #[targetPc, rm, rn, rd, rbExpr])
    | _, _ => return none

  -- 8. `.simdThreeDiff q u size rm opcode rn rd`
  if instC.isAppOfArity ``Arm64.Instr.simdThreeDiff 7 then
    let qExpr := instC.getArg! 0
    let (some q, some u) := (← evalBoolArg? qExpr, ← evalBoolArg? (instC.getArg! 1)) | return none
    let (some sz, some opc) := (← evalClosedBitVecNat? 2 (instC.getArg! 2), ← evalClosedBitVecNat? 4 (instC.getArg! 4)) | return none
    let (rm, rn, rd) := (instC.getArg! 3, instC.getArg! 5, instC.getArg! 6)
    if sz == 1#2 && !u && opc == 12#4 then return some (mkAppN (mkConst ``Ntt768SimdPerm.evalPure_simdSmull4s) #[targetPc, qExpr, rm, rn, rd, rbExpr])
    if sz == 1#2 && !u && opc == 8#4  then return some (mkAppN (mkConst ``Ntt768SimdPerm.evalPure_simdSmlal4s) #[targetPc, qExpr, rm, rn, rd, rbExpr])
    if !q && u && sz == 1#2 && opc == 8#4 then return some (mkAppN (mkConst ``Ntt768SimdPerm.evalPure_simdUmlal4s) #[targetPc, rm, rn, rd, rbExpr])
    if !q && !u && sz == 1#2 && opc == 4#4 then return some (mkAppN (mkConst ``Ntt768SimdPerm.evalPure_simdAddhn4h) #[targetPc, rm, rn, rd, rbExpr])
    if q && !u && sz == 1#2 && opc == 4#4 then return some (mkAppN (mkConst ``Ntt768SimdPerm.evalPure_simdAddhn2_8h) #[targetPc, rm, rn, rd, rbExpr])
    return none

  -- 9. `.simdInsDup q op imm5 imm4 rn rd`
  if instC.isAppOfArity ``Arm64.Instr.simdInsDup 6 then
    let (some q, some op) := (← evalBoolArg? (instC.getArg! 0), ← evalBoolArg? (instC.getArg! 1)) | return none
    let (some imm5, some imm4) := (← evalClosedBitVecNat? 5 (instC.getArg! 2), ← evalClosedBitVecNat? 4 (instC.getArg! 3)) | return none
    let (rn, rd) := (instC.getArg! 4, instC.getArg! 5)
    match q, op, imm5.toNat, imm4.toNat with
    | true,  false, 2,  1  => return some (mkAppN (mkConst ``Ntt768SimdMoves.evalPure_dup8h) #[targetPc, rn, rd, rbExpr])
    | false, false, 2,  1  => return some (mkAppN (mkConst ``Ntt768SimdMoves.evalPure_dup4h) #[targetPc, rn, rd, rbExpr])
    | true,  false, 4,  1  => return some (mkAppN (mkConst ``Ntt768SimdMoves.evalPure_dup4s) #[targetPc, rn, rd, rbExpr])
    | true,  false, 8,  0  => return some (mkAppN (mkConst ``Ntt768SimdMoves.evalPure_dup2d_0) #[targetPc, rn, rd, rbExpr])
    | true,  false, 24, 0  => return some (mkAppN (mkConst ``Ntt768SimdMoves.evalPure_dup2d_1) #[targetPc, rn, rd, rbExpr])
    | true,  false, 1,  3  => return some (mkAppN (mkConst ``Ntt768SimdMoves.evalPure_ins_b0) #[targetPc, rn, rd, rbExpr])
    | true,  false, 6,  3  => return some (mkAppN (mkConst ``Ntt768SimdMoves.evalPure_ins_h1) #[targetPc, rn, rd, rbExpr])
    | true,  false, 10, 3  => return some (mkAppN (mkConst ``Ntt768SimdMoves.evalPure_ins_h2) #[targetPc, rn, rd, rbExpr])
    | true,  false, 14, 3  => return some (mkAppN (mkConst ``Ntt768SimdMoves.evalPure_ins_h3) #[targetPc, rn, rd, rbExpr])
    | true,  true,  14, 6  => return some (mkAppN (mkConst ``Ntt768SimdMoves.evalPure_ins_v_h3_h3) #[targetPc, rn, rd, rbExpr])
    | true,  true,  12, 4  => return some (mkAppN (mkConst ``Ntt768SimdMoves.evalPure_ins_v_s1_s1) #[targetPc, rn, rd, rbExpr])
    | true,  true,  28, 12 => return some (mkAppN (mkConst ``Ntt768SimdMoves.evalPure_ins_v_s3_s3) #[targetPc, rn, rd, rbExpr])
    | true,  true,  24, 0  => return some (mkAppN (mkConst ``Ntt768SimdMoves.evalPure_ins_d1_d0) #[targetPc, rn, rd, rbExpr])
    | true,  true,  24, 8  => return some (mkAppN (mkConst ``Ntt768SimdMoves.evalPure_ins_d1_d1) #[targetPc, rn, rd, rbExpr])
    | true,  false, 24, 7  => return some (mkAppN (mkConst ``Ntt768SimdMoves.evalPure_umov_x_d1) #[targetPc, rn, rd, rbExpr])
    | _, _, _, _ => return none

  -- 10. `.simdDupScalar imm5 rn rd`
  if instC.isAppOfArity ``Arm64.Instr.simdDupScalar 3 then
    let some imm5 ← evalClosedBitVecNat? 5 (instC.getArg! 0) | return none
    let (rn, rd) := (instC.getArg! 1, instC.getArg! 2)
    match imm5.toNat with
    | 9  => return some (mkAppN (mkConst ``Ntt768SimdMoves.evalPure_dupScalar_b4) #[targetPc, rn, rd, rbExpr])
    | 25 => return some (mkAppN (mkConst ``Ntt768SimdMoves.evalPure_dupScalar_b12) #[targetPc, rn, rd, rbExpr])
    | 10 => return some (mkAppN (mkConst ``Ntt768SimdMoves.evalPure_dupScalar_h2) #[targetPc, rn, rd, rbExpr])
    | 24 => return some (mkAppN (mkConst ``Ntt768SimdMoves.evalPure_dupScalar_d1) #[targetPc, rn, rd, rbExpr])
    | _  => return none

  -- 11. `.fmovGprVec sf ftype rmode opcode rn rd`
  if instC.isAppOfArity ``Arm64.Instr.fmovGprVec 6 then
    let some sf ← evalBoolArg? (instC.getArg! 0) | return none
    let (some ftype, some rmode) := (← evalClosedBitVecNat? 2 (instC.getArg! 1), ← evalClosedBitVecNat? 2 (instC.getArg! 2)) | return none
    let some opc ← evalClosedBitVecNat? 3 (instC.getArg! 3) | return none
    let (rn, rd) := (instC.getArg! 4, instC.getArg! 5)
    match sf, ftype.toNat, rmode.toNat, opc.toNat with
    | false, 0, 0, 7 => return some (mkAppN (mkConst ``Ntt768SimdMoves.evalPure_fmov_s_w) #[targetPc, rn, rd, rbExpr])
    | false, 0, 0, 6 => return some (mkAppN (mkConst ``Ntt768SimdMoves.evalPure_fmov_w_s) #[targetPc, rn, rd, rbExpr])
    | true,  1, 0, 6 => return some (mkAppN (mkConst ``Ntt768SimdMoves.evalPure_fmov_x_d) #[targetPc, rn, rd, rbExpr])
    | _, _, _, _ => return none

  -- 12. `.addSubShift .W64 .ADD rd rn rm .LSL 0` (`add xd, xn, xm`)
  if instC.isAppOfArity ``Arm64.Instr.addSubShift 7 then
    let (w, op, rd, rn, rm, sh, amt) := ((instC.getArg! 0).cleanupAnnotations, (instC.getArg! 1).cleanupAnnotations,
      (instC.getArg! 2).cleanupAnnotations, (instC.getArg! 3).cleanupAnnotations,
      (instC.getArg! 4).cleanupAnnotations, (instC.getArg! 5).cleanupAnnotations, instC.getArg! 6)
    let spC := mkConst ``Arm64.Reg.sp
    if w.isConstOf ``Arm64.RegWidth.W64 && op.isConstOf ``Arm64.AddSubOp.ADD &&
       sh.isConstOf ``Arm64.ShiftType.LSL && (← evalClosedNat? amt) == some 0 &&
       !rd.isConstOf ``Arm64.Reg.sp && !rn.isConstOf ``Arm64.Reg.sp && !rm.isConstOf ``Arm64.Reg.sp then
      let (some hrd, some hrn, some hrm) := (← mkCheckedDecideProof? (← mkAppM ``Ne #[rd, spC]),
        ← mkCheckedDecideProof? (← mkAppM ``Ne #[rn, spC]), ← mkCheckedDecideProof? (← mkAppM ``Ne #[rm, spC])) | return none
      return some (mkAppN (mkConst ``Ntt768SimdMoves.evalPure_addReg64_lsl0) #[targetPc, rd, rn, rm, rbExpr, hrd, hrn, hrm])

  -- 13. `.addSubImm .W64 (.ADD | .SUBS) rd rn imm12 false` (`add xd, xn, #imm` / `cmp xn, #imm`)
  if instC.isAppOfArity ``Arm64.Instr.addSubImm 6 then
    let (w, op, rd, rn, imm12, sh12) := ((instC.getArg! 0).cleanupAnnotations, (instC.getArg! 1).cleanupAnnotations,
      (instC.getArg! 2).cleanupAnnotations, (instC.getArg! 3).cleanupAnnotations, instC.getArg! 4, instC.getArg! 5)
    if w.isConstOf ``Arm64.RegWidth.W64 && (← evalBoolArg? sh12) == some false then
      let some immBv ← evalClosedBitVecNat? 12 imm12 | return none
      let imm64 := mkBv64OfNat immBv.toNat
      let himm ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Type imm64)
        (← mkEq (mkApp3 (mkConst ``BitVec.zeroExtend) (mkNatLit 12) (mkNatLit 64) imm12) imm64)
      if op.isConstOf ``Arm64.AddSubOp.ADD && !rd.isConstOf ``Arm64.Reg.sp then
        let some hrd ← mkCheckedDecideProof? (← mkAppM ``Ne #[rd, mkConst ``Arm64.Reg.sp]) | return none
        return some (mkAppN (mkConst ``Ntt768SimdMoves.evalPure_addImm64_noshift) #[targetPc, rd, rn, imm12, imm64, rbExpr, hrd, himm])
      if op.isConstOf ``Arm64.AddSubOp.SUBS && rd.isConstOf ``Arm64.Reg.xzr then
        return some (mkAppN (mkConst ``Ntt768SimdMoves.evalPure_cmpImm64_noshift) #[targetPc, rn, imm12, imm64, rbExpr, himm])

  return none

private partial def buildWordTreeExpr (words : Array Expr) : Expr :=
  if _ : words.size ≤ 1 then
    let w := if h0 : 0 < words.size then words[0] else
      mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit 0)
    mkApp (mkConst ``Ntt768SimdMoves.WordTree.leaf) w
  else Id.run do
    let mut evens : Array Expr := #[]
    let mut odds : Array Expr := #[]
    for i in [0 : words.size] do
      if i % 2 == 0 then evens := evens.push words[i]!
      else odds := odds.push words[i]!
    return mkApp2 (mkConst ``Ntt768SimdMoves.WordTree.node)
      (buildWordTreeExpr evens) (buildWordTreeExpr odds)

/-- Cached per-atom length, alignment, and `O(log N)` `WordTree` table. -/
structure CachedAtomFacts where
  atomExpr : Expr
  bytesExpr : Expr
  atomLen : Nat
  hAtomLenSymm : Expr
  hAlignAtom : Expr
  wordTree? : Option (Expr × Expr × Array Expr)

def buildCachedAtomFacts? (mvarId : MVarId) : MetaM (Option CachedAtomFacts) :=
  mvarId.withContext do
    let goalTy := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    unless goalTy.isAppOfArity ``AtomSep.Reaches 4 do return none
    let pcOrig := goalTy.getArg! 1
    let P := goalTy.getArg! 2
    let some (plExpr, atomIdExpr, _, _) ← parseAtomPc? pcOrig | return none
    let flat ← flattenSepConj P
    let some (atomExpr, _, _, _, _) ←
      (try some <$> resolveCodeAtomAndCtx flat.atoms plExpr atomIdExpr none
       catch _ => Pure.pure none) | return none
    let bytesExpr := mkApp (mkConst ``AtomSep.ObjLink.CodeAtom.bytes) atomExpr
    let lenExpr := mkApp2 (mkConst ``List.length [Level.zero])
      (mkApp (mkConst ``BitVec) (mkNatLit 8)) bytesExpr
    let some n ← evalClosedNat? lenExpr | return none
    let hLen ← mkExpectedTypeHint
      (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit n))
      (← mkEq lenExpr (mkNatLit n))
    let hLenSymm ← mkEqSymm hLen
    let alignProp ← mkEq
      (← mkAppM ``HMod.hMod #[
        ← mkAppM ``Nat.max #[mkApp (mkConst ``AtomSep.ObjLink.CodeAtom.align) atomExpr, mkNatLit 4],
        mkNatLit 4])
      (mkNatLit 0)
    let some hAlign ← mkCheckedDecideProof? alignProp | return none
    let mut wordTree? : Option (Expr × Expr × Array Expr) := none
    if 4 ≤ n && n ≤ 8192 && n % 4 == 0 then
      let mut cur ← whnf bytesExpr
      let mut byteVals : Array Nat := Array.mkEmpty n
      let mut ok := true
      for _ in [0 : n] do
        unless cur.isAppOfArity ``List.cons 3 do
          cur ← whnf cur
        if cur.isAppOfArity ``List.cons 3 then
          if let some b ← evalClosedBitVecNat? 8 (cur.getArg! 1) then
            byteVals := byteVals.push b.toNat
            cur := cur.getArg! 2
          else ok := false; break
        else ok := false; break
      if ok && byteVals.size == n then
        let nWords := n / 4
        let mut wordLits : Array Expr := Array.mkEmpty nWords
        for k in [0 : nWords] do
          let wNat := byteVals[4 * k]! ||| (byteVals[4 * k + 1]! <<< 8) |||
            (byteVals[4 * k + 2]! <<< 16) ||| (byteVals[4 * k + 3]! <<< 24)
          wordLits := wordLits.push (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit wNat))
        let treeE := buildWordTreeExpr wordLits
        let chkProp ← mkEq
          (mkApp3 (mkConst ``Ntt768SimdMoves.checkWordTree) bytesExpr (mkNatLit 0) treeE)
          (mkConst ``Bool.true)
        if let some hChk ← mkCheckedDecideProof? chkProp then
          wordTree? := some (treeE, hChk, wordLits)
    return some (CachedAtomFacts.mk atomExpr bytesExpr n hLenSymm hAlign wordTree?)

private def gprRegNames : Array Name := #[
  ``Arm64.Reg.x0, ``Arm64.Reg.x1, ``Arm64.Reg.x2, ``Arm64.Reg.x3, ``Arm64.Reg.x4,
  ``Arm64.Reg.x5, ``Arm64.Reg.x6, ``Arm64.Reg.x7, ``Arm64.Reg.x8, ``Arm64.Reg.x9,
  ``Arm64.Reg.x10, ``Arm64.Reg.x11, ``Arm64.Reg.x12, ``Arm64.Reg.x13, ``Arm64.Reg.x14,
  ``Arm64.Reg.x15, ``Arm64.Reg.x16, ``Arm64.Reg.x17, ``Arm64.Reg.x18, ``Arm64.Reg.x19,
  ``Arm64.Reg.x20, ``Arm64.Reg.x21, ``Arm64.Reg.x22, ``Arm64.Reg.x23, ``Arm64.Reg.x24,
  ``Arm64.Reg.x25, ``Arm64.Reg.x26, ``Arm64.Reg.x27, ``Arm64.Reg.x28, ``Arm64.Reg.x29,
  ``Arm64.Reg.x30, ``Arm64.Reg.sp]

private def gprIndex? (r : Expr) : Option Nat :=
  r.cleanupAnnotations.constName?.bind gprRegNames.idxOf?

private partial def cleanReadsFromRb (f34 sv32 : Array Expr) (rbPrevC : Expr)
    (depth : Nat) (e : Expr) : MetaM Expr := do
  if depth == 0 then return e
  let c := e.cleanupAnnotations
  if c.isAppOfArity ``AtomSep.MachineRegs.readVReg128 2 && (c.getArg! 0).cleanupAnnotations == rbPrevC then
    if let some bv ← evalClosedBitVecNat? 5 (c.getArg! 1) then
      if bv.toNat < 32 then return sv32[bv.toNat]!
  if c.isAppOfArity ``AtomSep.MachineRegs.readReg64 2 && (c.getArg! 0).cleanupAnnotations == rbPrevC then
    let r := (c.getArg! 1).cleanupAnnotations
    if r.isConstOf ``Arm64.Reg.xzr then return mkBv64OfNat 0
    if let some idx := gprIndex? r then return f34[idx]!
  if c.isAppOfArity ``AtomSep.MachineRegs.readReg32 2 && (c.getArg! 0).cleanupAnnotations == rbPrevC then
    let r := (c.getArg! 1).cleanupAnnotations
    if r.isConstOf ``Arm64.Reg.xzr then return mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit 0)
    if let some idx := gprIndex? r then
      if idx < 31 then return mkApp3 (mkConst ``BitVec.truncate) (mkNatLit 64) (mkNatLit 32) f34[idx]!
  match e with
  | .app fn arg =>
    let fn' ← cleanReadsFromRb f34 sv32 rbPrevC (depth - 1) fn
    let arg' ← cleanReadsFromRb f34 sv32 rbPrevC (depth - 1) arg
    if fn' == fn && arg' == arg then return e else return mkApp fn' arg'
  | _ => return e

private def fastNormRb? (rbPrev rbRaw : Expr) : MetaM (Option (Expr × Expr)) := do
  let rbPrevC := rbPrev.cleanupAnnotations
  unless rbPrevC.isAppOfArity ``AtomSep.MachineRegs.mk 35 do return none
  let srPrevC := (rbPrevC.getArg! 34).cleanupAnnotations
  unless srPrevC.isAppOfArity ``AtomSep.SimdRegs.mk 32 do return none
  let f34 := rbPrevC.getAppArgs.extract 0 34
  let sv32 := srPrevC.getAppArgs
  let rbRawC := rbRaw.cleanupAnnotations
  let mkRb := fun (f : Array Expr) (s : Array Expr) =>
    mkAppN (mkConst ``AtomSep.MachineRegs.mk) (f.push (mkAppN (mkConst ``AtomSep.SimdRegs.mk) s))
  let mkRefl := fun (rbNorm : Expr) => do
    let h ← mkExpectedTypeHint
      (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``AtomSep.MachineRegs) rbNorm)
      (← mkEq rbRaw rbNorm)
    return some (rbNorm, h)
  if rbRawC == rbPrevC then
    return some (rbPrev, mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``AtomSep.MachineRegs) rbPrev)
  if rbRawC.isAppOfArity ``AtomSep.MachineRegs.writeVReg128 3 && (rbRawC.getArg! 0).cleanupAnnotations == rbPrevC then
    if let some vtBv ← evalClosedBitVecNat? 5 (rbRawC.getArg! 1) then
      if vtBv.toNat < 32 then
        let valClean ← cleanReadsFromRb f34 sv32 rbPrevC 12 (rbRawC.getArg! 2)
        return (← mkRefl (mkRb f34 (sv32.set! vtBv.toNat valClean)))
  if rbRawC.isAppOfArity ``AtomSep.MachineRegs.writeReg64 3 && (rbRawC.getArg! 0).cleanupAnnotations == rbPrevC then
    if let some idx := gprIndex? (rbRawC.getArg! 1) then
      if idx < 31 then
        let valClean ← cleanReadsFromRb f34 sv32 rbPrevC 12 (rbRawC.getArg! 2)
        return (← mkRefl (mkRb (f34.set! idx valClean) sv32))
  if rbRawC.isAppOfArity ``AtomSep.MachineRegs.writeReg32 3 && (rbRawC.getArg! 0).cleanupAnnotations == rbPrevC then
    if let some idx := gprIndex? (rbRawC.getArg! 1) then
      if idx < 31 then
        let valClean ← cleanReadsFromRb f34 sv32 rbPrevC 12 (rbRawC.getArg! 2)
        let zext := mkApp3 (mkConst ``BitVec.zeroExtend) (mkNatLit 32) (mkNatLit 64) valClean
        return (← mkRefl (mkRb (f34.set! idx zext) sv32))
  if rbRawC.isAppOfArity ``AtomSep.MachineRegs.mk 35 then
    let psClean ← cleanReadsFromRb f34 sv32 rbPrevC 12 (rbRawC.getArg! 32)
    return (← mkRefl (mkRb (f34.set! 32 psClean) sv32))
  return none

private def fastFinishStepCont (contGoal : MVarId) (baseExpr : Expr) (curOff : Nat)
    (rbPrev : Expr) : MetaM MVarId :=
  contGoal.withContext do
    let goalTy := (← instantiateMVars (← contGoal.getType)).cleanupAnnotations
    if goalTy.isAppOfArity ``AtomSep.Reaches 4 then
      let onExit := goalTy.getArg! 0
      let pcRaw := goalTy.getArg! 1
      let preRaw := (goalTy.getArg! 2).cleanupAnnotations
      let post := goalTy.getArg! 3
      if preRaw.isAppOfArity ``AtomSep.sepConj 2 then
        let ctx := preRaw.getArg! 0
        let rest1 := (preRaw.getArg! 1).cleanupAnnotations
        if rest1.isAppOfArity ``AtomSep.sepConj 2 &&
           (rest1.getArg! 0).cleanupAnnotations.isAppOfArity ``AtomSep.regsOwn 1 then
          let rbRaw := (rest1.getArg! 0).cleanupAnnotations.getArg! 0
          let rTail := rest1.getArg! 1
          if let some (pcNorm, hPc) ← tryCanonSignedAtomPc? baseExpr curOff pcRaw then
            if let some (rbNorm, hRb) ← fastNormRb? rbPrev rbRaw then
              let newPre := mkApp2 (mkConst ``AtomSep.sepConj) ctx
                (mkApp2 (mkConst ``AtomSep.sepConj) (mkApp (mkConst ``AtomSep.regsOwn) rbNorm) rTail)
              let mNext ← mkFreshExprSyntheticOpaqueMVar
                (mkApp4 (mkConst ``AtomSep.Reaches) onExit pcNorm newPre post)
              contGoal.assign (mkAppN (mkConst ``AtomSep.Reaches.congr_pc_regs_ctx)
                #[onExit, pcRaw, pcNorm, ctx, rTail, rbRaw, rbNorm, post, hPc, hRb, mNext])
              return mNext.mvarId!
    finishStepCont contGoal baseExpr curOff (normPcAndRegs := true)

private def fastProveCheckMemSPAligned (instExpr baseReg rbExpr : Expr) : MetaM Expr := do
  if !baseReg.cleanupAnnotations.isConstOf ``Arm64.Reg.sp then
    return ← mkBoolReflTrue (mkApp2 (mkConst ``AtomSep.checkMemSPAligned) instExpr rbExpr)
  let rbC := rbExpr.cleanupAnnotations
  if rbC.isAppOfArity ``AtomSep.MachineRegs.mk 35 then
    if let some hMod16 ← proveSpMod16Zero? (rbC.getArg! 31) then
      return ← mkExpectedTypeHint
        (mkApp2 (mkConst ``AtomSep.spAligned_of_mod16) rbExpr hMod16)
        (← mkEq (mkApp2 (mkConst ``AtomSep.checkMemSPAligned) instExpr rbExpr) (mkConst ``Bool.true))
  proveCheckMemSPAligned instExpr rbExpr

/-- Fast-path pure SIMD/FP/GPR/stack-Q/ld1r stepper running BEFORE `symStepCore` in `O(log N)`. -/
def tryStepNtt768Simd? (mvarId : MVarId)
    (cached? : Option CachedAtomFacts := none) : MetaM (Option MVarId) := do
  mvarId.withContext do
    let goalTy := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    unless goalTy.isAppOfArity ``AtomSep.Reaches 4 do return none
    let onExit := goalTy.getArg! 0
    let pcOrig := goalTy.getArg! 1
    let P := goalTy.getArg! 2
    let post := goalTy.getArg! 3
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
    let wLit ← match cached?.bind fun c => c.wordTree?.bind fun (_, _, ws) =>
        if c.atomExpr == atomExpr && kWord < ws.size then some ws[kWord]! else none with
      | some w => Pure.pure w
      | none =>
        let some wBv ← evalClosedBitVecNat? 32 w0 | return none
        Pure.pure (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit wBv.toNat))
    let decW ← whnf (mkApp (mkConst ``Arm64.decode) wLit)
    unless decW.isAppOfArity ``Option.some 2 do return none
    let instExpr ← preReduceConcreteRegs (decW.getArg! 1)
    let (regsIdx, rbExpr) ← findRegsOwnInAtoms flat.atoms ctxIdxs0
    let atomIdCanon := mkApp (mkConst ``AtomSep.ObjLink.CodeAtom.id) atomExpr
    let baseExpr := mkApp2 (mkConst ``AtomSep.ObjLink.LinkPlacement.atomAddr) plExpr atomIdCanon
    let targetPc ← mkAppM ``HAdd.hAdd #[baseExpr, mkBv64OfNat curOff]
    let mkAtomSideArgs? : MetaM (Option (Array (Name × Expr))) := do
      if let some c := cached? then
        if c.atomExpr == atomExpr && curOff + 4 ≤ c.atomLen then
          let leLitProp ← mkAppM ``LE.le #[mkNatLit (curOff + 4), mkNatLit c.atomLen]
          if let some hLeLit ← mkCheckedDecideProof? leLitProp then
            let eqProp ← mkCongrArg (← mkAppM ``LE.le #[mkNatLit (curOff + 4)]) c.hAtomLenSymm
            let hBnd ← mkAppM ``Eq.mp #[eqProp, hLeLit]
            let hOffAlign ← mkExpectedTypeHint
              (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit 0))
              (← mkEq (← mkAppM ``HMod.hMod #[mkNatLit curOff, mkNatLit 4]) (mkNatLit 0))
            if let some (treeE, hChk, wLits) := c.wordTree? then
              if kWord < wLits.size then
                let decLitProp ← mkEq (mkApp (mkConst ``Arm64.decode) wLit)
                  (mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Arm64.Instr) instExpr)
                let some hDecLit ← mkCheckedDecideProof? decLitProp | return none
                let hMul4 ← mkExpectedTypeHint
                  (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit curOff))
                  (← mkEq (← mkAppM ``HMul.hMul #[mkNatLit 4, mkNatLit kWord]) (mkNatLit curOff))
                let bv32Ty := mkApp (mkConst ``BitVec) (mkNatLit 32)
                let hLookup ← mkExpectedTypeHint
                  (mkApp2 (mkConst ``Eq.refl [Level.one]) bv32Ty wLit)
                  (← mkEq (mkApp2 (mkConst ``Ntt768SimdMoves.WordTree.lookup) treeE (mkNatLit kWord)) wLit)
                let hDec := mkAppN (mkConst ``Ntt768SimdMoves.decode_of_checkWordTree)
                  #[c.bytesExpr, treeE, mkNatLit kWord, mkNatLit curOff, wLit, instExpr,
                    hChk, hMul4, hBnd, hLookup, hDecLit]
                return some #[(`hctx, hCode0), (`hoff_align, hOffAlign),
                  (`hoff_bound, hBnd), (`halign_atom, c.hAlignAtom), (`hdec, hDec)]
            let decProp ← mkEq (mkApp (mkConst ``Arm64.decode) w0)
              (mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Arm64.Instr) instExpr)
            let some hDec ← mkCheckedDecideProof? decProp | return none
            return some #[(`hctx, hCode0), (`hoff_align, hOffAlign),
              (`hoff_bound, hBnd), (`halign_atom, c.hAlignAtom), (`hdec, hDec)]
      let decProp ← mkEq (mkApp (mkConst ``Arm64.decode) w0)
        (mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Arm64.Instr) instExpr)
      let some hDec ← mkCheckedDecideProof? decProp | return none
      return some #[(`hctx, hCode0), (`hdec, hDec)]
    -- Fast path A: pure AdvSIMD / FP / GPR instruction
    if let some hEval ← evalFastNtt768Simd? targetPc instExpr rbExpr then
      let some baseArgs ← mkAtomSideArgs? | return none
      let (arrGoal, _) ← rearrangeReachesGoal mvarId onExit pcOrig targetPc hPcEq? P post
        #[ctx0, mkApp (mkConst ``AtomSep.regsOwn) rbExpr] flat.atoms (ctxIdxs0 ++ #[regsIdx])
      let contGoal ← applyStepLemma arrGoal ``AtomSep.ObjLink.step_atom_pure_noReloc
        (baseArgs.push (`heval, hEval))
      return some (← fastFinishStepCont contGoal baseExpr curOff rbExpr)
    -- Fast path B: `ldr q_t, [base, #imm]` / `str q_t, [base, #imm]` on `ptsTo addr dq (leBytes128 val)`
    let instC := instExpr.cleanupAnnotations
    let isLdrQ := instC.isAppOfArity ``Arm64.Instr.ldrSimd 3 &&
      (instC.getArg! 0).cleanupAnnotations.isConstOf ``Arm64.SimdMemSize.Q128 &&
      (instC.getArg! 2).cleanupAnnotations.isAppOfArity ``Arm64.AddrMode.Offset 2
    let isStrQ := instC.isAppOfArity ``Arm64.Instr.strSimd 3 &&
      (instC.getArg! 0).cleanupAnnotations.isConstOf ``Arm64.SimdMemSize.Q128 &&
      (instC.getArg! 2).cleanupAnnotations.isAppOfArity ``Arm64.AddrMode.Offset 2
    if isLdrQ || isStrQ then
      let vt := instC.getArg! 1
      let am := (instC.getArg! 2).cleanupAnnotations
      let baseReg := am.getArg! 0
      let imm := am.getArg! 1
      let rbC := rbExpr.cleanupAnnotations
      let baseVal ←
        if rbC.isAppOfArity ``AtomSep.MachineRegs.mk 35 &&
           baseReg.cleanupAnnotations.isConstOf ``Arm64.Reg.sp then
          Pure.pure (rbC.getArg! 31)
        else
          withReducible (whnf (mkApp2 (mkConst ``AtomSep.MachineRegs.readReg64) rbExpr baseReg))
      let eaProbe ← mkAppM ``HAdd.hAdd #[baseVal, imm]
      let mut ptsHit? : Option (Nat × Expr × Expr × Expr) := none
      for i in [0 : flat.atoms.size] do
        if i != regsIdx && !ctxIdxs0.contains i then
          let a := flat.atoms[i]!.cleanupAnnotations
          if a.isAppOfArity ``AtomSep.ptsTo 3 then
            let pAddr := a.getArg! 0
            let pDq := a.getArg! 1
            let pBs := (a.getArg! 2).cleanupAnnotations
            if pBs.isAppOfArity ``Arm64.leBytes128 1 then
              if (!isStrQ || pDq.cleanupAnnotations.isConstOf ``AtomSep.Dfrac.full) &&
                 (pAddr == eaProbe || (← withReducible (isDefEq pAddr eaProbe))) then
                ptsHit? := some (i, pAddr, pDq, pBs.getArg! 0)
                break
      let some (ptsIdx, pAddr, _, oldVal) := ptsHit? | return none
      let some extraArgs ← mkAtomSideArgs? | return none
      let hSp ← fastProveCheckMemSPAligned instExpr baseReg rbExpr
      let rawEa ← mkAppM ``HAdd.hAdd
        #[mkApp2 (mkConst ``AtomSep.MachineRegs.readReg64) rbExpr baseReg, imm]
      let hAddr ← mkExpectedTypeHint
        (mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Type pAddr) (← mkEq rawEa pAddr)
      let (arrGoal, _) ← rearrangeReachesGoal mvarId onExit pcOrig targetPc hPcEq? P post
        #[ctx0, mkApp (mkConst ``AtomSep.regsOwn) rbExpr, flat.atoms[ptsIdx]!]
        flat.atoms (ctxIdxs0 ++ #[regsIdx, ptsIdx])
      if isLdrQ then
        let hAd := mkAppN (mkConst ``Ntt768SimdMoves.evalMemReadAddr_ldrQ128_addr)
          #[targetPc, vt, baseReg, imm, pAddr, rbExpr, hAddr]
        let hLen := mkApp (mkConst ``AtomSep.length_leBytes128) oldVal
        let hFin := mkAppN (mkConst ``Ntt768SimdMoves.evalMemReadFinish_ldrQ128_leBytes128)
          #[targetPc, vt, baseReg, imm, rbExpr, oldVal]
        let contGoal ← applyStepLemma arrGoal ``AtomSep.step_atom_memRead_noReloc
          (extraArgs ++ #[(`hsp, hSp), (`had, hAd), (`hlen, hLen), (`hfin, hFin)])
        return some (← fastFinishStepCont contGoal baseExpr curOff rbExpr)
      else
        let some vtBv ← evalClosedBitVecNat? 5 vt | return none
        let vtIdx := vtBv.toNat
        let rawVtVal := mkApp2 (mkConst ``AtomSep.MachineRegs.readVReg128) rbExpr vt
        let vtVal ←
          if rbC.isAppOfArity ``AtomSep.MachineRegs.mk 35 &&
             (rbC.getArg! 34).cleanupAnnotations.isAppOfArity ``AtomSep.SimdRegs.mk 32 &&
             vtIdx < 32 then
            Pure.pure ((rbC.getArg! 34).cleanupAnnotations.getArg! vtIdx)
          else withReducible (whnf rawVtVal)
        let hVal ← mkExpectedTypeHint
          (mkApp2 (mkConst ``Eq.refl [Level.one]) bv128Type vtVal) (← mkEq rawVtVal vtVal)
        let hEval := mkAppN (mkConst ``Ntt768SimdMoves.evalMemWrite_strQ128_addr)
          #[targetPc, vt, baseReg, imm, pAddr, rbExpr, vtVal, hAddr, hVal]
        let hLen := mkApp2 (mkConst ``Ntt768SimdMoves.leBytes128_len_eq) oldVal vtVal
        let contGoal ← applyStepLemma arrGoal ``AtomSep.step_atom_memWrite_ptsTo_noReloc
          (extraArgs ++ #[(`hsp, hSp), (`heval, hEval), (`hlen, hLen)])
        return some (← fastFinishStepCont contGoal baseExpr curOff rbExpr)
    -- Fast path C: `ld1r { vt.2d }, [rn]` on `ptsTo addr dq (leBytes64 rc)`
    if instC.isAppOfArity ``Arm64.Instr.simdLd1r 6 then
      let q := instC.getArg! 0
      let sz := instC.getArg! 1
      let rn := instC.getArg! 2
      let postIdx := instC.getArg! 3
      let rm := instC.getArg! 4
      let vt := instC.getArg! 5
      if (← evalBoolArg? q) == some true &&
         (← evalClosedBitVecNat? 2 sz) == some 3#2 &&
         (← evalBoolArg? postIdx) == some false &&
         (← evalClosedBitVecNat? 5 rm) == some 31#5 then
        let rnVal ← withReducible (whnf (mkApp2 (mkConst ``AtomSep.MachineRegs.readReg64) rbExpr rn))
        let mut ptsHit64? : Option (Nat × Expr × Expr) := none
        for i in [0 : flat.atoms.size] do
          if i != regsIdx && !ctxIdxs0.contains i then
            let a := flat.atoms[i]!.cleanupAnnotations
            if a.isAppOfArity ``AtomSep.ptsTo 3 then
              let pAddr := a.getArg! 0
              let pBs := (a.getArg! 2).cleanupAnnotations
              if pBs.isAppOfArity ``Arm64.leBytes64 1 then
                if pAddr == rnVal || (← withReducible (isDefEq pAddr rnVal)) then
                  ptsHit64? := some (i, pAddr, pBs.getArg! 0)
                  break
        let some (ptsIdx, pAddr, rcVal) := ptsHit64? | return none
        let some extraArgs ← mkAtomSideArgs? | return none
        let hSp ← fastProveCheckMemSPAligned instExpr rn rbExpr
        let rawEa := mkApp2 (mkConst ``AtomSep.MachineRegs.readReg64) rbExpr rn
        let hAddr ← mkExpectedTypeHint
          (mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Type pAddr) (← mkEq rawEa pAddr)
        let (arrGoal, _) ← rearrangeReachesGoal mvarId onExit pcOrig targetPc hPcEq? P post
          #[ctx0, mkApp (mkConst ``AtomSep.regsOwn) rbExpr, flat.atoms[ptsIdx]!]
          flat.atoms (ctxIdxs0 ++ #[regsIdx, ptsIdx])
        let hAd := mkAppN (mkConst ``Ntt768SimdMoves.evalMemReadAddr_ld1r2d_addr)
          #[targetPc, rn, vt, pAddr, rbExpr, hAddr]
        let hLen := mkApp (mkConst ``AtomSep.length_leBytes64) rcVal
        let hFin := mkAppN (mkConst ``Ntt768SimdMoves.evalMemReadFinish_ld1r2d_leBytes64)
          #[targetPc, rn, vt, rbExpr, rcVal]
        let contGoal ← applyStepLemma arrGoal ``AtomSep.step_atom_memRead_noReloc
          (extraArgs ++ #[(`hsp, hSp), (`had, hAd), (`hlen, hLen), (`hfin, hFin)])
        return some (← fastFinishStepCont contGoal baseExpr curOff rbExpr)
    return none

def stepSingleNtt768Instr (mvarId : MVarId)
    (cached? : Option CachedAtomFacts := none) : MetaM MVarId := do
  let saved ← saveState
  try
    if let some g' ← tryStepNtt768Simd? mvarId cached? then
      return g'
  catch _ =>
    restoreState saved
  symStepCore mvarId (isAutoLoop := true)

def runNtt768ChunkCut (mvarId0 : MVarId) (initBaseExpr : Expr)
    (stopOff? : Option Nat) (maxSteps : Nat) (latchMode : LatchMode)
    (cached? : Option CachedAtomFacts := none) :
    MetaM (MVarId × Nat × Bool × Option Exception) := do
  let curGoal ← normGoalRegsInPlace mvarId0 (etaBareFVar := false)
  if let some stopOff := stopOff? then
    if (← isGoalAtAtomStopOff curGoal initBaseExpr stopOff) then
      return (curGoal, 0, true, none)
  curGoal.withContext do
    let goalTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
    unless goalTy.isAppOfArity ``AtomSep.Reaches 4 do
      throwError "ntt768_chunk_steps: expected `Reaches` goal"
    let onExit := goalTy.getArg! 0
    let pc0 := goalTy.getArg! 1
    let P0 := goalTy.getArg! 2
    let post := goalTy.getArg! 3
    let mPcNext ← mkFreshExprMVar bv64Type
    let mPNext ← mkFreshExprMVar (mkConst ``AtomSep.SepProp)
    let midPost := Expr.lam `pc' bv64Type
      (mkApp2 (mkConst ``AtomSep.sepConj)
        (mkApp (mkConst ``AtomSep.pure)
          (mkApp3 (mkConst ``Eq [Level.one]) bv64Type (.bvar 0) mPcNext))
        mPNext)
      .default
    let rawChunkTy := mkApp4 (mkConst ``AtomSep.Reaches) onExit pc0 P0 midPost
    let savedBeforeChunk ← saveState
    let mChunk ← mkFreshExprSyntheticOpaqueMVar rawChunkTy
    let mut subGoal := mChunk.mvarId!
    let mut stepsDone := 0
    let mut reachedStop := false
    let mut lastErr? : Option Exception := none
    while stepsDone < maxSteps do
      if let some stopOff := stopOff? then
        if (← isGoalAtAtomStopOff subGoal initBaseExpr stopOff) then
          reachedStop := true
          break
      let savedStep ← saveState
      try
        subGoal ← stepSingleNtt768Instr subGoal cached?
        stepsDone := stepsDone + 1
      catch err =>
        restoreState savedStep
        lastErr? := some err
        break
    if stepsDone == 0 then
      restoreState savedBeforeChunk
      return (curGoal, 0, false, lastErr?)
    subGoal ← finishStepCont subGoal (mkBv64OfNat 0) 0
      (normPcAndRegs := false) (reassocPre := true)
    subGoal ← normGoalRegsInPlace subGoal (etaBareFVar := false)
    if let some stopOff := stopOff? then
      if (← isGoalAtAtomStopOff subGoal initBaseExpr stopOff) then
        reachedStop := true
    let (pcEnd, PEnd) ← subGoal.withContext do
      let endTy := (← instantiateMVars (← subGoal.getType)).cleanupAnnotations
      let pcE := endTy.getArg! 1
      let pE := endTy.getArg! 2
      unless (← isDefEq mPcNext pcE) && (← isDefEq mPNext pE) do
        throwError "ntt768_chunk_steps: internal error unifying chunk boundary state"
      subGoal.assign (mkApp3 (mkConst ``AtomSep.Reaches.refl) onExit pcE pE)
      Pure.pure (← instantiateMVars pcE, ← instantiateMVars pE)
    let chunkPrf ← instantiateMVars mChunk
    let chunkTy ← instantiateMVars rawChunkTy
    let nextGoalTy := mkApp4 (mkConst ``AtomSep.Reaches) onExit pcEnd PEnd post
    let mNext ← mkFreshExprSyntheticOpaqueMVar nextGoalTy
    let cutBody := mkAppN (mkConst ``AtomSep.Reaches.cut_at)
      #[onExit, pc0, pcEnd, P0, PEnd, post, .bvar 0, mNext]
    let cutLam := Expr.lam `_hChunk chunkTy cutBody .default
    curGoal.assign (mkApp cutLam chunkPrf)
    let latchedNext ← latchGoalRegsIfNeeded mNext.mvarId! latchMode
    return (latchedNext, stepsDone, reachedStop, lastErr?)

def ntt768ChunkStepsCore (mvarId0 : MVarId) (chunkSize : Nat := 64) (maxChunks : Nat := 256)
    (stopOff? : Option Nat := none) (latchMode : LatchMode := .auto) : MetaM MVarId :=
  withStepperRecDepth <| withDeepSliceMode do
    let mut curGoal ← normGoalRegsInPlace mvarId0 (etaBareFVar := false)
    let cached? ← buildCachedAtomFacts? curGoal
    let initBaseExpr ← curGoal.withContext do
      let goalTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
      let some (initPl, initAtomId, _, _) ← parseAtomPc? (goalTy.getArg! 1)
        | throwError "ntt768_chunk_steps: PC is not at `pl.atomAddr <id> [+ <off>]`"
      Pure.pure (mkApp2 (mkConst ``AtomSep.ObjLink.LinkPlacement.atomAddr) initPl initAtomId)
    let mut chunksDone := 0
    let mut totalSteps := 0
    let mut lastErr? : Option Exception := none
    while chunksDone < maxChunks do
      if let some stopOff := stopOff? then
        if (← isGoalAtAtomStopOff curGoal initBaseExpr stopOff) then
          break
      let stillOnAtom ← curGoal.withContext do
        let gTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
        if gTy.isAppOfArity ``AtomSep.Reaches 4 then
          Pure.pure (← parseAtomPc? (gTy.getArg! 1)).isSome
        else Pure.pure false
      if !stillOnAtom && totalSteps > 0 then break
      let (nextGoal, stepsInChunk, reachedStop, err?) ←
        runNtt768ChunkCut curGoal initBaseExpr stopOff? chunkSize latchMode cached?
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
          let gTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
          let endPc := gTy.getArg! 1
          let atMsg ←
            if let some (_, _, curOff, _) ← parseAtomPc? endPc then
              Pure.pure m!"offset {fmtHexOff curOff}"
            else Pure.pure m!"PC `{endPc}`"
          match lastErr? with
          | some err =>
            throwError "ntt768_chunk_steps: stopped early at {atMsg} before {fmtHexOff stopOff}: {err.toMessageData}"
          | none =>
            throwError "ntt768_chunk_steps: reached chunk limit at {atMsg} before {fmtHexOff stopOff}"
    return curGoal

elab "ntt768_step" : tactic => withMainContext do
  let g ← getMainGoal
  let g' ← withStepperRecDepth (withDeepSliceMode (stepSingleNtt768Instr g))
  replaceMainGoal [g']

syntax (name := ntt768ChunkStepsTac)
  "ntt768_chunk_steps" (" (" symChunkKV,* ")")? (ppSpace colGt &"to" ppSpace colGt num)? : tactic

@[tactic ntt768ChunkStepsTac]
def evalNtt768ChunkSteps : Tactic := fun stx => withRef stx <| withMainContext do
  let (kvs, stopOff?) ← match stx with
    | `(tactic| ntt768_chunk_steps ( $[$ks:symChunkKV],* ) to $off:num) => Pure.pure (ks, some off.getNat)
    | `(tactic| ntt768_chunk_steps ( $[$ks:symChunkKV],* )) => Pure.pure (ks, none)
    | `(tactic| ntt768_chunk_steps to $off:num) => Pure.pure (#[], some off.getNat)
    | `(tactic| ntt768_chunk_steps) => Pure.pure (#[], none)
    | _ => throwUnsupportedSyntax
  let (chunkSize, maxChunks, latchMode) ← parseSymChunkKVs kvs
  replaceMainGoal [← ntt768ChunkStepsCore (← getMainGoal) chunkSize maxChunks stopOff? latchMode]

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
