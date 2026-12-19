/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Simd -- proof-setup: allow-public-import
public meta import Lean
public meta import ProofLib
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Simd -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep -- proof-setup: allow-public-import

/-!
# Chunked Fast Sub-Atom Stepper (`LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Step`)

`MetaM` tactic `sym_encaps2_seg` stepping pure AdvSIMD instructions directly into `Poly.SimdOps`
via `step_seg_pure` in `O(1)` per instruction while delegating loads/stores/GP ops to
`AtomSep.SymExecImpl.symStepCore`, with chunk-level `let`-latching of GPRs, SIMD registers, and
`fpsr` (`LibsignalBinary`).
-/

set_option autoImplicit false

public meta section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Step

open Lean Meta Elab Tactic
open Arm64
open AtomSep (SepProp sepConj Reaches regsOwn MachineRegs SimdRegs)
open AtomSep.ObjLink (CodeAtomLoaded)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdMul8h simdMla8h simdSqdmulh8h simdSqdmulh4s
  simdSshr8h simdSshl8h simdUshl8h
  simdCmeqZero8h simdCmltZero8h simdTbl16b simdExt16b
  simdTrn1_8h simdTrn2_8h simdTrn1_4s simdTrn2_4s simdSmull4s simdSmlal4s
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common (simdAddv4h)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  step_seg_pure
  simdAdd4s simdShl4s simdUshr4s simdRev64_4s simdUzp1_4s simdZip1_2d simdZip2_2d dup4x32 simdIns16
  sqdmulhSatFlags
  evalPure_simdAdd8h evalPure_simdSub8h evalPure_simdAdd4s
  evalPure_simdMul8h evalPure_simdMla8h evalPure_simdSqdmulh8h evalPure_simdSqdmulh4s
  evalPure_simdAnd16b evalPure_simdBic16b evalPure_simdMov16b evalPure_simdOrr16b
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Simd (
  evalPure_simdUshl8h evalPure_simdSshl8h
  evalPure_simdSshr8h_1 evalPure_simdSshr8h_11
  evalPure_simdShl4s_4 evalPure_simdUshr4s_4 evalPure_simdUshr4s_12
  evalPure_movi2d_zero evalPure_movi8h_16 evalPure_movi8h_20 evalPure_mvni4s_msl16_3
  evalPure_bic8h_0xf0_lsl8 evalPure_bic4s_0xf
  evalPure_simdCmeqZero8h evalPure_simdCmltZero8h evalPure_simdRev64_4s
  evalPure_simdAddv4h evalPure_simdExt16b_8 evalPure_simdTbl16b
  evalPure_simdTrn1_8h evalPure_simdTrn2_8h evalPure_simdTrn1_4s evalPure_simdTrn2_4s
  evalPure_simdUzp1_4s evalPure_simdZip1_2d evalPure_simdZip2_2d
  evalPure_simdSmull4s evalPure_simdSmlal4s
  evalPure_dup8h evalPure_dup4s
  evalPure_ins_h1 evalPure_ins_h2 evalPure_ins_h3 evalPure_ins_d1_d0
  evalPure_fmov_s_w evalPure_fmov_w_s
)

def exprNat? (e : Expr) : Option Nat :=
  let c := e.cleanupAnnotations
  match c.rawNatLit? with
  | some n => some n
  | none =>
    if c.isAppOfArity ``OfNat.ofNat 3 then
      (c.getArg! 1).cleanupAnnotations.rawNatLit?
    else none

def evalGroundBv? (e : Expr) : Option (Nat × Nat) :=
  let c := e.cleanupAnnotations
  if c.isAppOfArity ``BitVec.ofFin 2 then
    let finE := (c.getArg! 1).cleanupAnnotations
    if finE.isAppOfArity ``Fin.mk 3 then
      match exprNat? (c.getArg! 0), exprNat? (finE.getArg! 1) with
      | some w, some v => some (w, v % (2 ^ w))
      | _, _ => none
    else none
  else if c.isAppOfArity ``BitVec.ofNat 2 then
    match exprNat? (c.getArg! 0), exprNat? (c.getArg! 1) with
    | some w, some v => some (w, v % (2 ^ w))
    | _, _ => none
  else if c.isAppOfArity ``OfNat.ofNat 3 then
    let ty := (c.getArg! 0).cleanupAnnotations
    if ty.isAppOfArity ``BitVec 1 then
      match exprNat? (ty.getArg! 0), exprNat? (c.getArg! 1) with
      | some w, some v => some (w, v % (2 ^ w))
      | _, _ => none
    else if ty.isConstOf ``Arm64.VReg || ty.isConstOf ``Arm64.Reg then
      match exprNat? (c.getArg! 1) with
      | some v => some (5, v % 32)
      | none => none
    else none
  else none

def extractVRegIdx? (e : Expr) : Option Nat := do
  let (_, idx) ← evalGroundBv? e
  guard (idx < 32)
  return idx

def extractBoolLit? (e : Expr) : Option Bool :=
  let c := e.cleanupAnnotations
  if c.isConstOf ``Bool.true then some true
  else if c.isConstOf ``Bool.false then some false
  else none

private def mkRbSimd (f34 sv32 : Array Expr) (rdIdx : Nat) (val128 : Expr) : Expr :=
  AtomSep.SymExecImpl.mkMachineRegsMk f34
    (AtomSep.SymExecImpl.mkSimdRegsMk (sv32.set! rdIdx val128))

private def readZr64Expr (f34 : Array Expr) (rnIdx : Nat) : Expr :=
  if rnIdx < 31 then f34[rnIdx]! else AtomSep.SymExecImpl.mkBv64OfNat 0

private def evalThreeSame? (pcCanon ic rbExpr : Expr) (f34 sv32 : Array Expr) :
    MetaM (Option (Expr × Expr)) := do
  let some true := extractBoolLit? (ic.getArg! 0) | return none
  let some u := extractBoolLit? (ic.getArg! 1) | return none
  let some (2, sz) := evalGroundBv? (ic.getArg! 2) | return none
  let rm := ic.getArg! 3
  let some rmIdx := extractVRegIdx? rm | return none
  let some (5, opc) := evalGroundBv? (ic.getArg! 4) | return none
  let rn := ic.getArg! 5
  let some rnIdx := extractVRegIdx? rn | return none
  let rd := ic.getArg! 6
  let some rdIdx := extractVRegIdx? rd | return none
  let vn := sv32[rnIdx]!
  let vm := sv32[rmIdx]!
  let vd := sv32[rdIdx]!
  if !u && sz == 1 && opc == 16 then
    Pure.pure (some (mkRbSimd f34 sv32 rdIdx (mkApp2 (mkConst ``simdAdd8h) vn vm),
      mkAppN (mkConst ``evalPure_simdAdd8h) #[pcCanon, rm, rn, rd, rbExpr]))
  else if u && sz == 1 && opc == 16 then
    Pure.pure (some (mkRbSimd f34 sv32 rdIdx (mkApp2 (mkConst ``simdSub8h) vn vm),
      mkAppN (mkConst ``evalPure_simdSub8h) #[pcCanon, rm, rn, rd, rbExpr]))
  else if !u && sz == 2 && opc == 16 then
    Pure.pure (some (mkRbSimd f34 sv32 rdIdx (mkApp2 (mkConst ``simdAdd4s) vn vm),
      mkAppN (mkConst ``evalPure_simdAdd4s) #[pcCanon, rm, rn, rd, rbExpr]))
  else if !u && sz == 1 && opc == 19 then
    Pure.pure (some (mkRbSimd f34 sv32 rdIdx (mkApp2 (mkConst ``simdMul8h) vn vm),
      mkAppN (mkConst ``evalPure_simdMul8h) #[pcCanon, rm, rn, rd, rbExpr]))
  else if !u && sz == 1 && opc == 18 then
    Pure.pure (some (mkRbSimd f34 sv32 rdIdx (mkApp3 (mkConst ``simdMla8h) vd vn vm),
      mkAppN (mkConst ``evalPure_simdMla8h) #[pcCanon, rm, rn, rd, rbExpr]))
  else if !u && sz == 1 && opc == 22 then
    let res := mkApp2 (mkConst ``simdSqdmulh8h) vn vm
    let flg := mkApp3 (mkConst ``sqdmulhSatFlags) (toExpr (1#2)) vn vm
    let newFpsr ← mkAppM ``HOr.hOr #[f34[33]!, flg]
    let rb' := AtomSep.SymExecImpl.mkMachineRegsMk (f34.set! 33 newFpsr)
      (AtomSep.SymExecImpl.mkSimdRegsMk (sv32.set! rdIdx res))
    Pure.pure (some (rb', mkAppN (mkConst ``evalPure_simdSqdmulh8h) #[pcCanon, rm, rn, rd, rbExpr]))
  else if !u && sz == 2 && opc == 22 then
    let res := mkApp2 (mkConst ``simdSqdmulh4s) vn vm
    let flg := mkApp3 (mkConst ``sqdmulhSatFlags) (toExpr (2#2)) vn vm
    let newFpsr ← mkAppM ``HOr.hOr #[f34[33]!, flg]
    let rb' := AtomSep.SymExecImpl.mkMachineRegsMk (f34.set! 33 newFpsr)
      (AtomSep.SymExecImpl.mkSimdRegsMk (sv32.set! rdIdx res))
    Pure.pure (some (rb', mkAppN (mkConst ``evalPure_simdSqdmulh4s) #[pcCanon, rm, rn, rd, rbExpr]))
  else if !u && sz == 0 && opc == 3 then
    let res ← mkAppM ``HAnd.hAnd #[vn, vm]
    Pure.pure (some (mkRbSimd f34 sv32 rdIdx res,
      mkAppN (mkConst ``evalPure_simdAnd16b) #[pcCanon, rm, rn, rd, rbExpr]))
  else if !u && sz == 1 && opc == 3 then
    let notVm ← mkAppM ``Complement.complement #[vm]
    let res ← mkAppM ``HAnd.hAnd #[vn, notVm]
    Pure.pure (some (mkRbSimd f34 sv32 rdIdx res,
      mkAppN (mkConst ``evalPure_simdBic16b) #[pcCanon, rm, rn, rd, rbExpr]))
  else if !u && sz == 2 && opc == 3 then
    if rnIdx == rmIdx then
      Pure.pure (some (mkRbSimd f34 sv32 rdIdx vn,
        mkAppN (mkConst ``evalPure_simdMov16b) #[pcCanon, rn, rd, rbExpr]))
    else
      let res ← mkAppM ``HOr.hOr #[vn, vm]
      Pure.pure (some (mkRbSimd f34 sv32 rdIdx res,
        mkAppN (mkConst ``evalPure_simdOrr16b) #[pcCanon, rm, rn, rd, rbExpr]))
  else if u && sz == 1 && opc == 8 then
    Pure.pure (some (mkRbSimd f34 sv32 rdIdx (mkApp2 (mkConst ``simdUshl8h) vn vm),
      mkAppN (mkConst ``evalPure_simdUshl8h) #[pcCanon, rm, rn, rd, rbExpr]))
  else if !u && sz == 1 && opc == 8 then
    Pure.pure (some (mkRbSimd f34 sv32 rdIdx (mkApp2 (mkConst ``simdSshl8h) vn vm),
      mkAppN (mkConst ``evalPure_simdSshl8h) #[pcCanon, rm, rn, rd, rbExpr]))
  else
    Pure.pure none

private def evalImmShift? (pcCanon ic rbExpr : Expr) (f34 sv32 : Array Expr) :
    MetaM (Option (Expr × Expr)) := do
  let some true := extractBoolLit? (ic.getArg! 0) | return none
  let opE := ic.getArg! 1
  let some op := extractBoolLit? opE | return none
  let immhE := ic.getArg! 2
  let some (4, immh) := evalGroundBv? immhE | return none
  let immbE := ic.getArg! 3
  let some (3, immb) := evalGroundBv? immbE | return none
  let opcE := ic.getArg! 4
  let some (5, opc) := evalGroundBv? opcE | return none
  let rn := ic.getArg! 5
  let some rnIdx := extractVRegIdx? rn | return none
  let rd := ic.getArg! 6
  let some rdIdx := extractVRegIdx? rd | return none
  let vn := sv32[rnIdx]!
  let vd := sv32[rdIdx]!
  if !op && immh == 3 && immb == 7 && opc == 0 then
    Pure.pure (some (mkRbSimd f34 sv32 rdIdx (mkApp2 (mkConst ``simdSshr8h) vn (mkNatLit 1)),
      mkAppN (mkConst ``evalPure_simdSshr8h_1) #[pcCanon, rn, rd, rbExpr]))
  else if !op && immh == 2 && immb == 5 && opc == 0 then
    Pure.pure (some (mkRbSimd f34 sv32 rdIdx (mkApp2 (mkConst ``simdSshr8h) vn (mkNatLit 11)),
      mkAppN (mkConst ``evalPure_simdSshr8h_11) #[pcCanon, rn, rd, rbExpr]))
  else if !op && immh == 4 && immb == 4 && opc == 10 then
    Pure.pure (some (mkRbSimd f34 sv32 rdIdx (mkApp2 (mkConst ``simdShl4s) vn (mkNatLit 4)),
      mkAppN (mkConst ``evalPure_simdShl4s_4) #[pcCanon, rn, rd, rbExpr]))
  else if op && immh == 7 && immb == 4 && opc == 0 then
    Pure.pure (some (mkRbSimd f34 sv32 rdIdx (mkApp2 (mkConst ``simdUshr4s) vn (mkNatLit 4)),
      mkAppN (mkConst ``evalPure_simdUshr4s_4) #[pcCanon, rn, rd, rbExpr]))
  else if op && immh == 6 && immb == 4 && opc == 0 then
    Pure.pure (some (mkRbSimd f34 sv32 rdIdx (mkApp2 (mkConst ``simdUshr4s) vn (mkNatLit 12)),
      mkAppN (mkConst ``evalPure_simdUshr4s_12) #[pcCanon, rn, rd, rbExpr]))
  else if immh == 0 && op && immb == 0 && opc == 28 && rnIdx == 0 then
    Pure.pure (some (mkRbSimd f34 sv32 rdIdx (toExpr (0#128)),
      mkAppN (mkConst ``evalPure_movi2d_zero) #[pcCanon, rd, rbExpr]))
  else if immh == 0 && op && immb == 0 && opc == 26 && rnIdx == 3 then
    Pure.pure (some (mkRbSimd f34 sv32 rdIdx (mkApp (mkConst ``dup4x32) (toExpr (0xfffc0000#32))),
      mkAppN (mkConst ``evalPure_mvni4s_msl16_3) #[pcCanon, rd, rbExpr]))
  else if immh == 0 && op && immb == 7 && opc == 22 && rnIdx == 16 then
    let res ← mkAppM ``HAnd.hAnd #[vd, mkApp (mkConst ``dup8x16) (toExpr (0x0fff#16))]
    Pure.pure (some (mkRbSimd f34 sv32 rdIdx res,
      mkAppN (mkConst ``evalPure_bic8h_0xf0_lsl8) #[pcCanon, rd, rbExpr]))
  else if immh == 0 && op && immb == 0 && opc == 2 && rnIdx == 15 then
    let res ← mkAppM ``HAnd.hAnd #[vd, mkApp (mkConst ``dup4x32) (toExpr (0xfffffff0#32))]
    Pure.pure (some (mkRbSimd f34 sv32 rdIdx res,
      mkAppN (mkConst ``evalPure_bic4s_0xf) #[pcCanon, rd, rbExpr]))
  else if immh == 0 && (opc == 16 || opc == 20) then
    let imm8 := (immb <<< 5) ||| rnIdx
    let sh := if opc == 20 then 8 else 0
    let raw16 := (imm8 <<< sh) &&& 0xffff
    let c16Val := if op then raw16 ^^^ 0xffff else raw16
    let c16Expr := toExpr (BitVec.ofNat 16 c16Val)
    let dupExpr := mkApp (mkConst ``dup8x16) c16Expr
    let imm8E ← mkAppM ``BitVec.append #[immbE, rn]
    let z16E := mkApp3 (mkConst ``BitVec.zeroExtend) (mkNatLit 8) (mkNatLit 16) imm8E
    let shE ← if opc == 20 then mkAppM ``HShiftLeft.hShiftLeft #[z16E, mkNatLit 8] else Pure.pure z16E
    let notE ← mkAppM ``Complement.complement #[shE]
    let lhsC ← mkAppM ``ite #[← mkEq opE (toExpr true), notE, shE]
    let hcPrf ← mkExpectedTypeHint (← mkEqRefl c16Expr) (← mkEq lhsC c16Expr)
    let thm := if opc == 20 then ``evalPure_movi8h_20 else ``evalPure_movi8h_16
    Pure.pure (some (mkRbSimd f34 sv32 rdIdx dupExpr,
      mkAppN (mkConst thm) #[pcCanon, opE, immbE, rn, rd, rbExpr, c16Expr, hcPrf]))
  else
    Pure.pure none

private def evalTwoRegMisc? (pcCanon ic rbExpr : Expr) (f34 sv32 : Array Expr) :
    Option (Expr × Expr) := do
  let q ← extractBoolLit? (ic.getArg! 0)
  let u ← extractBoolLit? (ic.getArg! 1)
  let (wSz, sz) ← evalGroundBv? (ic.getArg! 2)
  let (wOpc, opc) ← evalGroundBv? (ic.getArg! 3)
  guard (q && !u && wSz == 2 && wOpc == 5)
  let rn := ic.getArg! 4
  let rnIdx ← extractVRegIdx? rn
  let rd := ic.getArg! 5
  let rdIdx ← extractVRegIdx? rd
  let vn := sv32[rnIdx]!
  if sz == 1 && opc == 9 then
    some (mkRbSimd f34 sv32 rdIdx (mkApp (mkConst ``simdCmeqZero8h) vn),
      mkAppN (mkConst ``evalPure_simdCmeqZero8h) #[pcCanon, rn, rd, rbExpr])
  else if sz == 1 && opc == 10 then
    some (mkRbSimd f34 sv32 rdIdx (mkApp (mkConst ``simdCmltZero8h) vn),
      mkAppN (mkConst ``evalPure_simdCmltZero8h) #[pcCanon, rn, rd, rbExpr])
  else if sz == 2 && opc == 0 then
    some (mkRbSimd f34 sv32 rdIdx (mkApp (mkConst ``simdRev64_4s) vn),
      mkAppN (mkConst ``evalPure_simdRev64_4s) #[pcCanon, rn, rd, rbExpr])
  else none

private def evalAcrossExtTblPerm? (pcCanon ic rbExpr : Expr) (f34 sv32 : Array Expr) :
    Option (Expr × Expr) :=
  if ic.isAppOfArity ``Arm64.Instr.simdAcrossLanes 6 then do
    let q ← extractBoolLit? (ic.getArg! 0)
    let u ← extractBoolLit? (ic.getArg! 1)
    let (wSz, sz) ← evalGroundBv? (ic.getArg! 2)
    let (wOpc, opc) ← evalGroundBv? (ic.getArg! 3)
    guard (!q && !u && wSz == 2 && sz == 1 && wOpc == 5 && opc == 27)
    let rn := ic.getArg! 4
    let rnIdx ← extractVRegIdx? rn
    let rd := ic.getArg! 5
    let rdIdx ← extractVRegIdx? rd
    let res := mkApp3 (mkConst ``BitVec.zeroExtend) (mkNatLit 16) (mkNatLit 128)
      (mkApp (mkConst ``simdAddv4h) sv32[rnIdx]!)
    some (mkRbSimd f34 sv32 rdIdx res,
      mkAppN (mkConst ``evalPure_simdAddv4h) #[pcCanon, rn, rd, rbExpr])
  else if ic.isAppOfArity ``Arm64.Instr.simdExt 5 then do
    let q ← extractBoolLit? (ic.getArg! 0)
    let rm := ic.getArg! 1
    let rmIdx ← extractVRegIdx? rm
    let (wImm, imm4) ← evalGroundBv? (ic.getArg! 2)
    guard (q && wImm == 4 && imm4 == 8)
    let rn := ic.getArg! 3
    let rnIdx ← extractVRegIdx? rn
    let rd := ic.getArg! 4
    let rdIdx ← extractVRegIdx? rd
    some (mkRbSimd f34 sv32 rdIdx (mkApp3 (mkConst ``simdExt16b) sv32[rnIdx]! sv32[rmIdx]! (mkNatLit 8)),
      mkAppN (mkConst ``evalPure_simdExt16b_8) #[pcCanon, rm, rn, rd, rbExpr])
  else if ic.isAppOfArity ``Arm64.Instr.simdTbl 6 then do
    let q ← extractBoolLit? (ic.getArg! 0)
    let rm := ic.getArg! 1
    let rmIdx ← extractVRegIdx? rm
    let (wLen, lenV) ← evalGroundBv? (ic.getArg! 2)
    let op ← extractBoolLit? (ic.getArg! 3)
    guard (q && wLen == 2 && lenV == 0 && !op)
    let rn := ic.getArg! 4
    let rnIdx ← extractVRegIdx? rn
    let rd := ic.getArg! 5
    let rdIdx ← extractVRegIdx? rd
    some (mkRbSimd f34 sv32 rdIdx (mkApp2 (mkConst ``simdTbl16b) sv32[rnIdx]! sv32[rmIdx]!),
      mkAppN (mkConst ``evalPure_simdTbl16b) #[pcCanon, rm, rn, rd, rbExpr])
  else if ic.isAppOfArity ``Arm64.Instr.simdPermute 6 then do
    let q ← extractBoolLit? (ic.getArg! 0)
    let (wSz, sz) ← evalGroundBv? (ic.getArg! 1)
    let rm := ic.getArg! 2
    let rmIdx ← extractVRegIdx? rm
    let (wOpc, opc) ← evalGroundBv? (ic.getArg! 3)
    guard (q && wSz == 2 && wOpc == 3)
    let rn := ic.getArg! 4
    let rnIdx ← extractVRegIdx? rn
    let rd := ic.getArg! 5
    let rdIdx ← extractVRegIdx? rd
    let (opNm, thmNm) ←
      if sz == 1 && opc == 2 then some (``simdTrn1_8h, ``evalPure_simdTrn1_8h)
      else if sz == 1 && opc == 6 then some (``simdTrn2_8h, ``evalPure_simdTrn2_8h)
      else if sz == 2 && opc == 2 then some (``simdTrn1_4s, ``evalPure_simdTrn1_4s)
      else if sz == 2 && opc == 6 then some (``simdTrn2_4s, ``evalPure_simdTrn2_4s)
      else if sz == 2 && opc == 1 then some (``simdUzp1_4s, ``evalPure_simdUzp1_4s)
      else if sz == 3 && opc == 3 then some (``simdZip1_2d, ``evalPure_simdZip1_2d)
      else if sz == 3 && opc == 7 then some (``simdZip2_2d, ``evalPure_simdZip2_2d)
      else none
    some (mkRbSimd f34 sv32 rdIdx (mkApp2 (mkConst opNm) sv32[rnIdx]! sv32[rmIdx]!),
      mkAppN (mkConst thmNm) #[pcCanon, rm, rn, rd, rbExpr])
  else none

private def evalDiffInsFmov? (pcCanon ic rbExpr : Expr) (f34 sv32 : Array Expr) :
    Option (Expr × Expr) :=
  if ic.isAppOfArity ``Arm64.Instr.simdThreeDiff 7 then do
    let qE := ic.getArg! 0
    let _ ← extractBoolLit? qE
    let u ← extractBoolLit? (ic.getArg! 1)
    let (wSz, sz) ← evalGroundBv? (ic.getArg! 2)
    let rm := ic.getArg! 3
    let rmIdx ← extractVRegIdx? rm
    let (wOpc, opc) ← evalGroundBv? (ic.getArg! 4)
    guard (!u && wSz == 2 && sz == 1 && wOpc == 4)
    let rn := ic.getArg! 5
    let rnIdx ← extractVRegIdx? rn
    let rd := ic.getArg! 6
    let rdIdx ← extractVRegIdx? rd
    let vn := sv32[rnIdx]!
    let vm := sv32[rmIdx]!
    let vd := sv32[rdIdx]!
    if opc == 12 then
      some (mkRbSimd f34 sv32 rdIdx (mkApp3 (mkConst ``simdSmull4s) qE vn vm),
        mkAppN (mkConst ``evalPure_simdSmull4s) #[pcCanon, qE, rm, rn, rd, rbExpr])
    else if opc == 8 then
      some (mkRbSimd f34 sv32 rdIdx (mkApp4 (mkConst ``simdSmlal4s) qE vd vn vm),
        mkAppN (mkConst ``evalPure_simdSmlal4s) #[pcCanon, qE, rm, rn, rd, rbExpr])
    else none
  else if ic.isAppOfArity ``Arm64.Instr.simdInsDup 6 then do
    let q ← extractBoolLit? (ic.getArg! 0)
    let op ← extractBoolLit? (ic.getArg! 1)
    let (w5, imm5) ← evalGroundBv? (ic.getArg! 2)
    let (w4, imm4) ← evalGroundBv? (ic.getArg! 3)
    guard (q && w5 == 5 && w4 == 4)
    let rn := ic.getArg! 4
    let rnIdx ← extractVRegIdx? rn
    let rd := ic.getArg! 5
    let rdIdx ← extractVRegIdx? rd
    if !op && imm5 == 2 && imm4 == 1 then
      let tr16 := mkApp3 (mkConst ``BitVec.truncate) (mkNatLit 64) (mkNatLit 16) (readZr64Expr f34 rnIdx)
      some (mkRbSimd f34 sv32 rdIdx (mkApp (mkConst ``dup8x16) tr16),
        mkAppN (mkConst ``evalPure_dup8h) #[pcCanon, rn, rd, rbExpr])
    else if !op && imm5 == 4 && imm4 == 1 then
      let tr32 := mkApp3 (mkConst ``BitVec.truncate) (mkNatLit 64) (mkNatLit 32) (readZr64Expr f34 rnIdx)
      some (mkRbSimd f34 sv32 rdIdx (mkApp (mkConst ``dup4x32) tr32),
        mkAppN (mkConst ``evalPure_dup4s) #[pcCanon, rn, rd, rbExpr])
    else if !op && imm4 == 3 && (imm5 == 6 || imm5 == 10 || imm5 == 14) then
      let dstIdx := imm5 >>> 2
      let tr16 := mkApp3 (mkConst ``BitVec.truncate) (mkNatLit 64) (mkNatLit 16) (readZr64Expr f34 rnIdx)
      let res := mkApp3 (mkConst ``simdIns16) sv32[rdIdx]! (mkNatLit dstIdx) tr16
      let thm := if dstIdx == 1 then ``evalPure_ins_h1
                 else if dstIdx == 2 then ``evalPure_ins_h2 else ``evalPure_ins_h3
      some (mkRbSimd f34 sv32 rdIdx res, mkAppN (mkConst thm) #[pcCanon, rn, rd, rbExpr])
    else if op && imm5 == 24 && imm4 == 0 then
      let res := mkApp2 (mkConst ``simdZip1_2d) sv32[rdIdx]! sv32[rnIdx]!
      some (mkRbSimd f34 sv32 rdIdx res,
        mkAppN (mkConst ``evalPure_ins_d1_d0) #[pcCanon, rn, rd, rbExpr])
    else none
  else if ic.isAppOfArity ``Arm64.Instr.fmovGprVec 6 then do
    let sf ← extractBoolLit? (ic.getArg! 0)
    let (wType, ftype) ← evalGroundBv? (ic.getArg! 1)
    let (wRm, rmode) ← evalGroundBv? (ic.getArg! 2)
    let (wOpc, opc) ← evalGroundBv? (ic.getArg! 3)
    guard (!sf && wType == 2 && ftype == 0 && wRm == 2 && rmode == 0 && wOpc == 3)
    let rn := ic.getArg! 4
    let rnIdx ← extractVRegIdx? rn
    let rd := ic.getArg! 5
    let rdIdx ← extractVRegIdx? rd
    if opc == 7 then
      let tr32 := mkApp3 (mkConst ``BitVec.truncate) (mkNatLit 64) (mkNatLit 32) (readZr64Expr f34 rnIdx)
      let z128 := mkApp3 (mkConst ``BitVec.zeroExtend) (mkNatLit 32) (mkNatLit 128) tr32
      some (mkRbSimd f34 sv32 rdIdx z128,
        mkAppN (mkConst ``evalPure_fmov_s_w) #[pcCanon, rn, rd, rbExpr])
    else if opc == 6 then
      let tr32 := mkApp3 (mkConst ``BitVec.truncate) (mkNatLit 128) (mkNatLit 32) sv32[rnIdx]!
      let z64 := mkApp3 (mkConst ``BitVec.zeroExtend) (mkNatLit 32) (mkNatLit 64) tr32
      let rb' := if rdIdx < 31 then
        AtomSep.SymExecImpl.mkMachineRegsMk (f34.set! rdIdx z64) (AtomSep.SymExecImpl.mkSimdRegsMk sv32)
      else rbExpr
      some (rb', mkAppN (mkConst ``evalPure_fmov_w_s) #[pcCanon, rn, rd, rbExpr])
    else none
  else none

def evalFastEncaps2Pure? (pcCanon : Expr) (instExpr : Expr) (rbExpr : Expr)
    (f34 sv32 : Array Expr) : MetaM (Option (Expr × Expr)) :=
  let ic := instExpr.cleanupAnnotations
  if ic.isAppOfArity ``Arm64.Instr.simdThreeSame 7 then
    evalThreeSame? pcCanon ic rbExpr f34 sv32
  else if ic.isAppOfArity ``Arm64.Instr.simdImmShift 7 then
    evalImmShift? pcCanon ic rbExpr f34 sv32
  else if ic.isAppOfArity ``Arm64.Instr.simdTwoRegMisc 6 then
    Pure.pure (evalTwoRegMisc? pcCanon ic rbExpr f34 sv32)
  else if let some r := evalAcrossExtTblPerm? pcCanon ic rbExpr f34 sv32 then
    Pure.pure (some r)
  else
    Pure.pure (evalDiffInsFmov? pcCanon ic rbExpr f34 sv32)

def latchSegRegsAndFpsr (mvarId0 : MVarId) (threshold : Nat := 128) : MetaM MVarId := do
  let mut curGoal ← AtomSep.BlockChunkImpl.latchGoalRegsIfNeeded mvarId0 .auto
  let fpsrCand? ← curGoal.withContext do
    let gTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
    unless gTy.isAppOfArity ``Reaches 4 do return none
    let P := gTy.getArg! 2
    let some (_, rbExpr) := AtomSep.InvFrameImpl.replaceFirstRegsOwnInSep? P P | return none
    let (f34, _) := AtomSep.SymExecImpl.extractMachineRegsFields rbExpr
    let fp := f34[33]!
    if fp.hasFVar && !fp.hasMVar && !fp.cleanupAnnotations.isFVar &&
       AtomSep.BlockChunkImpl.exprNodesGt fp threshold then
      return some fp
    return none
  let some fpVal := fpsrCand? | return curGoal
  let (gIntro, fid) ← curGoal.withContext do
    let freshNm ← AtomSep.InvFrameImpl.freshUserName `fpsr_chunk
    let gDef ← curGoal.define freshNm (mkApp (mkConst ``BitVec) (mkNatLit 32)) fpVal
    let (fid, gIntro) ← gDef.intro1P
    Pure.pure (gIntro, fid)
  curGoal := gIntro
  curGoal.withContext do
    let gTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
    let P := gTy.getArg! 2
    let some (_, oldRb) := AtomSep.InvFrameImpl.replaceFirstRegsOwnInSep? P P | return curGoal
    let (f34Init, sv32Init) := AtomSep.SymExecImpl.extractMachineRegsFields oldRb
    let rbNew := AtomSep.SymExecImpl.mkMachineRegsMk (f34Init.set! 33 (mkFVar fid))
      (AtomSep.SymExecImpl.mkSimdRegsMk sv32Init)
    let (PNew, _) := (AtomSep.InvFrameImpl.replaceFirstRegsOwnInSep? P rbNew).getD (P, oldRb)
    curGoal.replaceTargetDefEq (mkApp4 (mkConst ``Reaches) (gTy.getArg! 0) (gTy.getArg! 1) PNew (gTy.getArg! 3))

def extractConstAtomBytes (atomNm : Name) : MetaM (Expr × Array UInt8) := do
  let atomConst := mkConst atomNm
  let mut cur ← whnf (mkApp (mkConst ``AtomSep.ObjLink.CodeAtom.bytes) atomConst)
  let mut arr : Array UInt8 := #[]
  while true do
    unless cur.isAppOfArity ``List.cons 3 do
      cur ← whnf cur
    unless cur.isAppOfArity ``List.cons 3 do
      break
    let hd := cur.getArg! 1
    let hdVal ← if let some (_, bVal) := evalGroundBv? hd then Pure.pure bVal else
      let hdW ← whnf hd
      match evalGroundBv? hdW with
      | some (_, bVal) => Pure.pure bVal
      | none => throwError "extractConstAtomBytes: non-literal byte in `{atomNm}`"
    arr := arr.push hdVal.toUInt8
    cur := cur.getArg! 2
  return (atomConst, arr)

elab "slice_sub_atom%" ppSpace atomId:ident ppSpace startStx:num ppSpace lenStx:num : term => do
  let start := startStx.getNat
  let len := lenStx.getNat
  let nm ← resolveGlobalConstNoOverload atomId
  let mut cur ← whnf (mkApp (mkConst ``AtomSep.ObjLink.CodeAtom.bytes) (mkConst nm))
  for _ in [0 : start] do
    unless cur.isAppOfArity ``List.cons 3 do
      cur ← whnf cur
    unless cur.isAppOfArity ``List.cons 3 do
      throwError "slice_sub_atom%: list shorter than start {start}"
    cur := cur.getArg! 2
  let mut elems : Array Expr := Array.mkEmpty len
  for _ in [0 : len] do
    unless cur.isAppOfArity ``List.cons 3 do
      cur ← whnf cur
    unless cur.isAppOfArity ``List.cons 3 do
      throwError "slice_sub_atom%: list shorter than start+len {start + len}"
    elems := elems.push (cur.getArg! 1)
    cur := cur.getArg! 2
  let bv8Ty := mkApp (mkConst ``BitVec) (mkNatLit 8)
  let nilE := mkApp (mkConst ``List.nil [0]) bv8Ty
  let consFn := mkApp (mkConst ``List.cons [0]) bv8Ty
  let mut res := nilE
  for idx in [0 : elems.size] do
    let e := elems[elems.size - 1 - idx]!
    res := mkApp2 consFn e res
  return res

private def isFastSimdCandidate (instExpr : Expr) : Bool :=
  let ic := instExpr.cleanupAnnotations
  ic.isAppOfArity ``Arm64.Instr.simdThreeSame 7 ||
  ic.isAppOfArity ``Arm64.Instr.simdImmShift 7 ||
  ic.isAppOfArity ``Arm64.Instr.simdTwoRegMisc 6 ||
  ic.isAppOfArity ``Arm64.Instr.simdAcrossLanes 6 ||
  ic.isAppOfArity ``Arm64.Instr.simdExt 5 ||
  ic.isAppOfArity ``Arm64.Instr.simdTbl 6 ||
  ic.isAppOfArity ``Arm64.Instr.simdPermute 6 ||
  ic.isAppOfArity ``Arm64.Instr.simdThreeDiff 7 ||
  ic.isAppOfArity ``Arm64.Instr.simdInsDup 6 ||
  ic.isAppOfArity ``Arm64.Instr.fmovGprVec 6

private def hasFastGoalShape (pcC pC atomConst : Expr) : Bool :=
  if !(pcC.isAppOfArity ``HAdd.hAdd 6 && pC.isAppOfArity ``sepConj 2) then false else
  let ctxExpr := (pC.getArg! 0).cleanupAnnotations
  let rest1 := (pC.getArg! 1).cleanupAnnotations
  if !(ctxExpr.isAppOfArity ``CodeAtomLoaded 2 && ctxExpr.getArg! 0 == atomConst &&
       rest1.isAppOfArity ``sepConj 2 &&
       (rest1.getArg! 0).cleanupAnnotations.isAppOfArity ``regsOwn 1) then false else
  let rbC := ((rest1.getArg! 0).cleanupAnnotations.getArg! 0).cleanupAnnotations
  rbC.isAppOfArity ``MachineRegs.mk 35 &&
    (rbC.getArg! 34).cleanupAnnotations.isAppOfArity ``SimdRegs.mk 32

private def prepareFastGoal? (subGoal : MVarId) (onExit midPost atomConst : Expr) :
    MetaM (Option MVarId) := do
  let g1 ← AtomSep.SymExecImpl.normGoalRegsInPlace subGoal (etaBareFVar := true)
  g1.withContext do
    let ty1 := (← instantiateMVars (← g1.getType)).cleanupAnnotations
    let pc1 := ty1.getArg! 1
    let P1 := ty1.getArg! 2
    let some (plE, _, curOff1, hPcEq?) ← AtomSep.SymExecImpl.parseAtomPc? pc1 | return none
    let flat ← AtomSep.flattenSepConj P1
    let some ctxIdx := flat.atoms.findIdx? (fun a =>
      let ac := a.cleanupAnnotations
      ac.isAppOfArity ``CodeAtomLoaded 2 && ac.getArg! 0 == atomConst) | return none
    let some regsIdx := flat.atoms.findIdx? (fun a =>
      a.cleanupAnnotations.isAppOfArity ``regsOwn 1) | return none
    let baseE := mkApp2 (mkConst ``AtomSep.ObjLink.LinkPlacement.atomAddr) plE
      (mkApp (mkConst ``AtomSep.ObjLink.CodeAtom.id) atomConst)
    let targetPc ← mkAppM ``HAdd.hAdd #[baseE, AtomSep.SymExecImpl.mkBv64OfNat curOff1]
    let (g2, _) ← AtomSep.SymExecImpl.rearrangeReachesGoal g1 onExit pc1 targetPc hPcEq? P1 midPost
      #[flat.atoms[ctxIdx]!, flat.atoms[regsIdx]!] flat.atoms #[ctxIdx, regsIdx]
    return some g2

private def tryFastEncaps2Step? (subGoal : MVarId) (onExit midPost pc P : Expr)
    (atomConst atomBytesExpr segLenExpr : Expr) (rawBytes : Array UInt8)
    (hlenPrf hnorelPrf halPrf : Expr)
    (decCacheRef : IO.Ref (Std.HashMap UInt32 (Option (Expr × Expr)))) :
    MetaM (Option MVarId) :=
  subGoal.withContext do
    let segLen := rawBytes.size
    let pcC0 := pc.cleanupAnnotations
    let pC0 := P.cleanupAnnotations
    let curOff? ←
      if pcC0.isAppOfArity ``HAdd.hAdd 6 then
        match evalGroundBv? (pcC0.getArg! 5) with
        | some (64, off) => Pure.pure (some off)
        | _ => (·.map (·.2.2.1)) <$> AtomSep.SymExecImpl.parseAtomPc? pc
      else
        (·.map (·.2.2.1)) <$> AtomSep.SymExecImpl.parseAtomPc? pc
    let some curOff := curOff? | return none
    unless curOff % 4 == 0 && curOff + 4 ≤ segLen do return none
    let wU32 : UInt32 :=
      rawBytes[curOff]!.toUInt32 |||
      (rawBytes[curOff + 1]!.toUInt32 <<< 8) |||
      (rawBytes[curOff + 2]!.toUInt32 <<< 16) |||
      (rawBytes[curOff + 3]!.toUInt32 <<< 24)
    let decCache ← decCacheRef.get
    let decOpt ← match decCache[wU32]? with
      | some cached => Pure.pure cached
      | none =>
        let wLit := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit wU32.toNat)
        let decCall := mkApp (mkConst ``Arm64.decode) wLit
        let decW ← whnf decCall
        let res ← if decW.isAppOfArity ``Option.some 2 then
          let ie ← AtomSep.SymExecImpl.preReduceConcreteRegs (decW.getArg! 1)
          let hd ← LibsignalBinary.Proofs.Crypto.MlKem.SimdStep.mkFastDecodeProofOrRefl wU32 wLit ie
          Pure.pure (some (ie, hd))
        else Pure.pure none
        decCacheRef.modify (·.insert wU32 res)
        Pure.pure res
    let some (instExpr, hDecLit) := decOpt | return none
    unless isFastSimdCandidate instExpr do return none
    let saved ← saveState
    let some actGoal ← (if hasFastGoalShape pcC0 pC0 atomConst then Pure.pure (some subGoal)
                        else prepareFastGoal? subGoal onExit midPost atomConst)
      | restoreState saved; return none
    actGoal.withContext do
      let actTy := (← instantiateMVars (← actGoal.getType)).cleanupAnnotations
      let pcC := (actTy.getArg! 1).cleanupAnnotations
      let pC := (actTy.getArg! 2).cleanupAnnotations
      unless hasFastGoalShape pcC pC atomConst do
        restoreState saved; return none
      let baseExpr := pcC.getArg! 4
      let ctxExpr := (pC.getArg! 0).cleanupAnnotations
      let rest1 := (pC.getArg! 1).cleanupAnnotations
      let plExpr := ctxExpr.getArg! 1
      let rbC := ((rest1.getArg! 0).cleanupAnnotations.getArg! 0).cleanupAnnotations
      let rTail := rest1.getArg! 1
      let (f34, sv32) := AtomSep.SymExecImpl.extractMachineRegsFields rbC
      let pcCanon := mkApp2 pcC.appFn!.appFn! baseExpr (AtomSep.SymExecImpl.mkBv64OfNat curOff)
      let some (rbNext, hEval) ← evalFastEncaps2Pure? pcCanon instExpr rbC f34 sv32
        | restoreState saved; return none
      let offLit := mkNatLit curOff
      let off4Lit := mkNatLit (curOff + 4)
      let wLit := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit wU32.toNat)
      let hw ← LibsignalBinary.Proofs.Crypto.MlKem.SimdStep.mkFastWord32EqProof atomConst atomBytesExpr curOff wLit
      let hoffAl ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit 0))
        (← mkEq (← mkAppM ``HMod.hMod #[offLit, mkNatLit 4]) (mkNatLit 0))
      let hoffBnd ← mkDecideProof (← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[offLit, mkNatLit 4], segLenExpr])
      let hoff4 ← mkEqRefl off4Lit
      let nextPc := mkApp2 pcC.appFn!.appFn! baseExpr (AtomSep.SymExecImpl.mkBv64OfNat (curOff + 4))
      let nextPre := mkApp2 (mkConst ``sepConj) ctxExpr
        (mkApp2 (mkConst ``sepConj) (mkApp (mkConst ``regsOwn) rbNext) rTail)
      let nextMVar ← mkFreshExprSyntheticOpaqueMVar
        (mkApp4 (mkConst ``Reaches) onExit nextPc nextPre midPost)
        (← actGoal.getTag)
      let stepPrf := mkAppN (mkConst ``step_seg_pure)
        #[onExit, rTail, atomConst, plExpr, segLenExpr, offLit, off4Lit, wLit,
          instExpr, rbC, rbNext, midPost,
          hlenPrf, hnorelPrf, halPrf, hoffAl, hoffBnd, hoff4,
          hw, hDecLit, hEval, nextMVar]
      actGoal.assign stepPrf
      return some nextMVar.mvarId!

def runEncaps2SegChunk (mvarId0 : MVarId) (atomConst atomBytesExpr segLenExpr : Expr)
    (rawBytes : Array UInt8) (hlenPrf hnorelPrf halPrf : Expr)
    (decCacheRef : IO.Ref (Std.HashMap UInt32 (Option (Expr × Expr))))
    (stopOff maxSteps : Nat) : MetaM (MVarId × Nat × Bool) := do
  let curGoal ← AtomSep.SymExecImpl.normGoalRegsInPlace mvarId0 (etaBareFVar := false)
  curGoal.withContext do
    let goalTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
    unless goalTy.isAppOfArity ``Reaches 4 do
      throwError "sym_encaps2_seg: expected `Reaches` goal"
    let onExit := goalTy.getArg! 0
    let pc0 := goalTy.getArg! 1
    let P0 := goalTy.getArg! 2
    let post := goalTy.getArg! 3
    if let some (_, _, off0, _) ← AtomSep.SymExecImpl.parseAtomPc? pc0 then
      if off0 == stopOff then return (curGoal, 0, true)
    let mPcNext ← mkFreshExprMVar AtomSep.SymExecImpl.bv64Type
    let mPNext ← mkFreshExprMVar (mkConst ``SepProp)
    let midPost := Expr.lam `pc' AtomSep.SymExecImpl.bv64Type
      (mkApp2 (mkConst ``sepConj)
        (mkApp (mkConst ``AtomSep.pure)
          (mkApp3 (mkConst ``Eq [Level.one]) AtomSep.SymExecImpl.bv64Type (.bvar 0) mPcNext))
        mPNext)
      .default
    let rawChunkTy := mkApp4 (mkConst ``Reaches) onExit pc0 P0 midPost
    let mChunk ← mkFreshExprSyntheticOpaqueMVar rawChunkTy
    let mut subGoal := mChunk.mvarId!
    let mut stepsDone := 0
    let mut reachedStop := false
    while stepsDone < maxSteps do
      let ty := (← instantiateMVars (← subGoal.getType)).cleanupAnnotations
      let pc := ty.getArg! 1
      let P := ty.getArg! 2
      if let some (_, _, curOffCheck, _) ← subGoal.withContext (AtomSep.SymExecImpl.parseAtomPc? pc) then
        if curOffCheck == stopOff then
          reachedStop := true
          break
      match ← tryFastEncaps2Step? subGoal onExit midPost pc P atomConst atomBytesExpr segLenExpr
                rawBytes hlenPrf hnorelPrf halPrf decCacheRef with
      | some nextG => subGoal := nextG
      | none => subGoal ← AtomSep.SymExecImpl.symStepCore subGoal (isAutoLoop := true)
      stepsDone := stepsDone + 1
    subGoal ← AtomSep.SymExecImpl.finishStepCont subGoal (AtomSep.SymExecImpl.mkBv64OfNat 0) 0
      (normPcAndRegs := false) (reassocPre := true)
    subGoal ← AtomSep.SymExecImpl.normGoalRegsInPlace subGoal (etaBareFVar := false)
    let (pcEnd, PEnd, endAtStop) ← subGoal.withContext do
      let endTy := (← instantiateMVars (← subGoal.getType)).cleanupAnnotations
      let pcE := endTy.getArg! 1
      let pE := endTy.getArg! 2
      let atStop ← match ← AtomSep.SymExecImpl.parseAtomPc? pcE with
        | some (_, _, curOffCheck, _) => Pure.pure (curOffCheck == stopOff)
        | none => Pure.pure false
      unless (← isDefEq mPcNext pcE) && (← isDefEq mPNext pE) do
        throwError "sym_encaps2_seg: failed unifying chunk boundary state"
      subGoal.assign (mkApp3 (mkConst ``Reaches.refl) onExit pcE pE)
      Pure.pure (← instantiateMVars pcE, ← instantiateMVars pE, atStop)
    if endAtStop then reachedStop := true
    let chunkPrf ← instantiateMVars mChunk
    let chunkTy ← instantiateMVars rawChunkTy
    let nextGoalTy := mkApp4 (mkConst ``Reaches) onExit pcEnd PEnd post
    let mNext ← mkFreshExprSyntheticOpaqueMVar nextGoalTy
    let cutBody := mkAppN (mkConst ``AtomSep.Reaches.cut_at)
      #[onExit, pc0, pcEnd, P0, PEnd, post, .bvar 0, mNext]
    let cutLam := Expr.lam `_hChunk chunkTy cutBody .default
    curGoal.assign (mkApp cutLam chunkPrf)
    let latchedNext ← latchSegRegsAndFpsr mNext.mvarId!
    return (latchedNext, stepsDone, reachedStop)

def symEncaps2SegCore (mvarId0 : MVarId) (atomNm : Name)
    (hlenPrf hnorelPrf halPrf : Expr) (stopOff : Nat) (chunkSize : Nat := 64) : MetaM MVarId :=
  AtomSep.SymExecImpl.withStepperRecDepth <| AtomSep.SymExecImpl.withDeepSliceMode do
    let (atomConst, rawBytes) ← extractConstAtomBytes atomNm
    let segLenExpr := mkNatLit rawBytes.size
    let atomBytesExpr := mkApp (mkConst ``AtomSep.ObjLink.CodeAtom.bytes) atomConst
    let decCacheRef ← IO.mkRef ({} : Std.HashMap UInt32 (Option (Expr × Expr)))
    let mut curGoal ← AtomSep.SymExecImpl.normGoalRegsInPlace mvarId0 (etaBareFVar := false)
    for _ in [0 : 64] do
      let (nextGoal, stepsInChunk, reachedStop) ←
        runEncaps2SegChunk curGoal atomConst atomBytesExpr segLenExpr rawBytes
          hlenPrf hnorelPrf halPrf decCacheRef stopOff chunkSize
      curGoal := nextGoal
      if reachedStop || stepsInChunk == 0 then
        break
    return curGoal

elab "sym_encaps2_seg" ppSpace atomId:ident ppSpace hlenId:ident ppSpace hnorelId:ident
    ppSpace halId:ident ppSpace "to" ppSpace stopStx:num : tactic =>
  withMainContext do
    let g ← getMainGoal
    let atomNm ← resolveGlobalConstNoOverload atomId
    let hlen := mkConst (← resolveGlobalConstNoOverload hlenId)
    let hnorel := mkConst (← resolveGlobalConstNoOverload hnorelId)
    let hal := mkConst (← resolveGlobalConstNoOverload halId)
    let g' ← symEncaps2SegCore g atomNm hlen hnorel hal stopStx.getNat
    replaceMainGoal [g']

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Step
