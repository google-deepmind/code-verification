/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdMem -- proof-setup: allow-public-import
public meta import Lean
public meta import ProofLib
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdMem -- proof-setup: allow-public-import

/-!
# MetaM In-Place Fast Memory, Symbolic-GPR & Branch Stepper (`Ntt1024FwdMemStep`)

Constructs `O(1)` in-place kernel proof terms for 16B/8B/4B/2B `ptsTo` loads/stores (`ldr q/d/s`,
`str q`, `ldp q, q`, `stp q, q`, `ldurh`/`ldrh`), symbolic-base GPR `mov`/`add`, and concrete-flag
in-segment `b.<cond>` branches using the lemmas in `Ntt1024FwdMem`, preserving exact `SepProp` slot
order across reads and writes (`LibsignalBinary`).
-/

set_option autoImplicit false

public meta section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdMemStep

open Lean Meta
open Arm64 (Instr Reg VReg AddrMode SimdMemSize MemWidth RegWidth ConditionHolds
  leBytes16 leBytes32 leBytes64 leBytes128)
open AtomSep (Dfrac SepProp sepConj emp Reaches regsOwn MachineRegs SimdRegs ptsTo
  checkMemSPAligned evalAddrModePure applyAddrWritebackPure)
open AtomSep.ObjLink (CodeAtomLoaded)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step (
  extractBoolLit? mkRbVHelper mkRbGHelper
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdMem (
  add_zero_bv64 add_assoc_bv64 sub_lit_bv64 addr_eq_of_canon
  pull_sep_here_last pull_sep_left pull_sep_step pull_sep2_combine
  pull_pair_here_last pull_pair_left pull_pair_step
  reaches_realign_read reaches_realign_write reaches_realign_read2 reaches_realign_write2
  evalPure_mov_x evalPure_add_imm64 evalPure_add_reg64 step_seg_bcond
  step_seg_ldr128 step_seg_str128 step_seg_ldp128 step_seg_stp128
  step_seg_ldr32_simd step_seg_ldr64_simd step_seg_ldrh16 writeReg64_congr
  polySlot8 zetaSlot16 spillSlot13 zetaSlot4_32 zetaSlot4_64 slots16
)

partial def evalNatOpt? (e : Expr) : Option Nat :=
  let c := e.cleanupAnnotations
  match c.rawNatLit? with
  | some n => some n
  | none =>
    match c.nat? with
    | some n => some n
    | none =>
      if c.isAppOfArity ``HMod.hMod 6 then
        match evalNatOpt? (c.getArg! 4), evalNatOpt? (c.getArg! 5) with
        | some a, some b => if b == 0 then some 0 else some (a % b)
        | _, _ => none
      else if c.isAppOfArity ``HPow.hPow 6 then
        match evalNatOpt? (c.getArg! 4), evalNatOpt? (c.getArg! 5) with
        | some a, some b => if b ≤ 128 then some (a ^ b) else none
        | _, _ => none
      else if c.isAppOfArity ``HShiftLeft.hShiftLeft 6 then
        match evalNatOpt? (c.getArg! 4), evalNatOpt? (c.getArg! 5) with
        | some a, some b => if b ≤ 128 then some (a <<< b) else none
        | _, _ => none
      else none

partial def evalGroundBv? (e : Expr) : Option (Nat × Nat) :=
  let c := e.cleanupAnnotations
  if c.isAppOfArity ``BitVec.ofNat 2 then
    match evalNatOpt? (c.getArg! 0), evalNatOpt? (c.getArg! 1) with
    | some w, some v => some (w, v % (2 ^ w))
    | _, _ => none
  else if c.isAppOfArity ``OfNat.ofNat 3 then
    let ty := (c.getArg! 0).cleanupAnnotations
    if ty.isAppOfArity ``BitVec 1 then
      match evalNatOpt? (ty.getArg! 0), evalNatOpt? (c.getArg! 1) with
      | some w, some v => some (w, v % (2 ^ w))
      | _, _ => none
    else none
  else if c.isAppOfArity ``BitVec.ofFin 2 then
    let finE := (c.getArg! 1).cleanupAnnotations
    if finE.isAppOfArity ``Fin.mk 3 then
      match evalNatOpt? (c.getArg! 0), evalNatOpt? (finE.getArg! 1) with
      | some w, some v => some (w, v % (2 ^ w))
      | _, _ => none
    else none
  else if c.isAppOfArity ``Neg.neg 3 then
    match evalGroundBv? (c.getArg! 2) with
    | some (w, v) => some (w, (2 ^ w - (v % (2 ^ w))) % (2 ^ w))
    | none => none
  else if c.isAppOfArity ``HAdd.hAdd 6 then
    match evalGroundBv? (c.getArg! 4), evalGroundBv? (c.getArg! 5) with
    | some (w, a), some (_, b) => some (w, (a + b) % (2 ^ w))
    | _, _ => none
  else if c.isAppOfArity ``HSub.hSub 6 then
    match evalGroundBv? (c.getArg! 4), evalGroundBv? (c.getArg! 5) with
    | some (w, a), some (_, b) => some (w, (2 ^ w + a - (b % (2 ^ w))) % (2 ^ w))
    | _, _ => none
  else none

def extractVRegIdx? (e : Expr) : Option Nat := do
  let (_, idx) ← evalGroundBv? e
  guard (idx < 32)
  return idx

def extractGprIdx? (e : Expr) : Option (Option Nat) :=
  let c := e.cleanupAnnotations
  if c.isConstOf ``Arm64.Reg.xzr then some none
  else if c.isConstOf ``Arm64.Reg.sp then some (some 31)
  else if c.isAppOfArity ``Arm64.Reg.gpr 1 then
    match evalGroundBv? (c.getArg! 0) with
    | some (_, idx) => if idx < 31 then some (some idx) else none
    | none => none
  else none

partial def peelLetExpr (e : Expr) : MetaM Expr := do
  let ec := e.cleanupAnnotations
  if ec.isFVar then
    if let some val ← ec.fvarId!.getValue? then return (← peelLetExpr val)
  return ec

def evalGroundBvM? (e : Expr) : MetaM (Option (Nat × Nat)) := do
  return evalGroundBv? (← peelLetExpr e)

partial def canonBv64Addr (e : Expr) : MetaM (Expr × UInt64 × Expr) := do
  let ec ← peelLetExpr e
  if ec.isAppOfArity ``HAdd.hAdd 6 then
    if let some (64, d) ← evalGroundBvM? (ec.getArg! 5) then
      let lhs := ec.getArg! 4; let dE := ec.getArg! 5
      let (root, c1, h1) ← canonBv64Addr lhs
      let c2 : UInt64 := c1 + d.toUInt64
      let c1E := AtomSep.SymExecImpl.mkBv64OfNat c1.toNat
      let c2E := AtomSep.SymExecImpl.mkBv64OfNat c2.toNat
      let hc ← mkExpectedTypeHint (← mkEqRefl c2E) (← mkEq (← mkAppM ``HAdd.hAdd #[c1E, dE]) c2E)
      let hRaw := mkAppN (mkConst ``add_assoc_bv64) #[lhs, root, c1E, dE, c2E, h1, hc]
      return (root, c2, ← mkExpectedTypeHint hRaw (← mkEq e (← mkAppM ``HAdd.hAdd #[root, c2E])))
  if ec.isAppOfArity ``HSub.hSub 6 then
    if let some (64, d) ← evalGroundBvM? (ec.getArg! 5) then
      let lhs := ec.getArg! 4; let dE := ec.getArg! 5
      let (root, c1, h1) ← canonBv64Addr lhs
      let c2 : UInt64 := c1 - d.toUInt64
      let c1E := AtomSep.SymExecImpl.mkBv64OfNat c1.toNat
      let c2E := AtomSep.SymExecImpl.mkBv64OfNat c2.toNat
      let hc ← mkExpectedTypeHint (← mkEqRefl c2E) (← mkEq (← mkAppM ``HSub.hSub #[c1E, dE]) c2E)
      let hRaw := mkAppN (mkConst ``sub_lit_bv64) #[lhs, root, c1E, dE, c2E, h1, hc]
      return (root, c2, ← mkExpectedTypeHint hRaw (← mkEq e (← mkAppM ``HAdd.hAdd #[root, c2E])))
  let rhs0 ← mkAppM ``HAdd.hAdd #[ec, AtomSep.SymExecImpl.mkBv64OfNat 0]
  return (ec, 0, ← mkExpectedTypeHint (mkApp (mkConst ``add_zero_bv64) ec) (← mkEq e rhs0))

def mkCleanAddrExpr (e : Expr) : MetaM (Expr × Expr) := do
  if let some (64, v) ← evalGroundBvM? e then
    let clean := AtomSep.SymExecImpl.mkBv64OfNat v
    return (clean, ← mkExpectedTypeHint (← mkEqRefl clean) (← mkEq e clean))
  let (root, off, h) ← canonBv64Addr e
  if off == 0 then
    let h0 := mkApp (mkConst ``BitVec.add_zero) (mkNatLit 64) |>.app root
    return (root, ← mkEqTrans h h0)
  let clean ← mkAppM ``HAdd.hAdd #[root, AtomSep.SymExecImpl.mkBv64OfNat off.toNat]
  return (clean, h)

def evalFastSymGpr? (pcCanon instExpr ic rbExpr : Expr) (f34 sv32 : Array Expr) :
    MetaM (Option (Expr × Expr)) := do
  let mkRbG := mkRbGHelper rbExpr f34 sv32
  let readReg64Opt (rE : Expr) : Option Expr :=
    match extractGprIdx? rE with
    | some none => some (AtomSep.SymExecImpl.mkBv64OfNat 0)
    | some (some i) => some f34[i]!
    | none => none
  if ic.isAppOfArity ``Arm64.Instr.logicalShift 7 then
    let wC := (ic.getArg! 0).cleanupAnnotations
    let opC := (ic.getArg! 1).cleanupAnnotations
    let rd := ic.getArg! 2; let rn := ic.getArg! 3; let rm := ic.getArg! 4
    let shC := (ic.getArg! 5).cleanupAnnotations
    let some 0 := evalNatOpt? (ic.getArg! 6) | return none
    if wC.isConstOf ``Arm64.RegWidth.W64 && opC.isConstOf ``Arm64.LogicalOp.ORR &&
       rn.cleanupAnnotations.isConstOf ``Arm64.Reg.xzr &&
       shC.isConstOf ``Arm64.ShiftType.LSL then
      let some (some dIdx) := extractGprIdx? rd | return none
      let some mVal := readReg64Opt rm | return none
      return some (mkRbG dIdx mVal,
        mkAppN (mkConst ``evalPure_mov_x) #[pcCanon, rd, rm, rbExpr])
    return none
  else if ic.isAppOfArity ``Arm64.Instr.moveWide 5 then
    let wC := (ic.getArg! 0).cleanupAnnotations
    let opC := (ic.getArg! 1).cleanupAnnotations
    let rd := ic.getArg! 2
    let some (some dIdx) := extractGprIdx? rd | return none
    let some (16, imm16) := evalGroundBv? (ic.getArg! 3) | return none
    let some hw := evalNatOpt? (ic.getArg! 4) | return none
    if opC.isConstOf ``Arm64.MoveWideOp.MOVZ then
      let mask := if wC.isConstOf ``Arm64.RegWidth.W32 then 0xffffffff else (2 ^ 64 - 1)
      let rbNext := mkRbG dIdx (AtomSep.SymExecImpl.mkBv64OfNat ((imm16 <<< hw) &&& mask))
      let nextPc ← mkAppM ``HAdd.hAdd #[pcCanon, AtomSep.SymExecImpl.mkBv64OfNat 4]
      let pairTy := mkApp2 (mkConst ``Prod [0, 0]) AtomSep.SymExecImpl.bv64Type (mkConst ``MachineRegs)
      let rhs := mkApp2 (mkConst ``Option.some [0]) pairTy
        (mkApp4 (mkConst ``Prod.mk [0, 0]) AtomSep.SymExecImpl.bv64Type (mkConst ``MachineRegs)
          nextPc rbNext)
      let lhs := mkApp3 (mkConst ``AtomSep.evalPureInstr?) pcCanon instExpr rbExpr
      let hEval ← mkExpectedTypeHint (← mkEqRefl rhs) (← mkEq lhs rhs)
      return some (rbNext, hEval)
    return none
  else if ic.isAppOfArity ``Arm64.Instr.addSubImm 6 then
    let wC := (ic.getArg! 0).cleanupAnnotations
    let opC := (ic.getArg! 1).cleanupAnnotations
    let rd := ic.getArg! 2; let rn := ic.getArg! 3
    let imm12E := ic.getArg! 4; let shE := ic.getArg! 5
    if wC.isConstOf ``Arm64.RegWidth.W64 && opC.isConstOf ``Arm64.AddSubOp.ADD then
      let some (some dIdx) := extractGprIdx? rd | return none
      let some nVal := readReg64Opt rn | return none
      let some (12, imm12) := evalGroundBv? imm12E | return none
      let some sh := extractBoolLit? shE | return none
      let immVal := if sh then imm12 <<< 12 else imm12
      let rawSum ← mkAppM ``HAdd.hAdd #[nVal, AtomSep.SymExecImpl.mkBv64OfNat immVal]
      let (cleanSum, hClean) ← mkCleanAddrExpr rawSum
      let zextImm := mkApp3 (mkConst ``BitVec.zeroExtend) (mkNatLit 12) (mkNatLit 64) imm12E
      let shZext ← mkAppM ``HShiftLeft.hShiftLeft #[zextImm, mkNatLit 12]
      let iteImm ← mkAppOptM ``ite #[AtomSep.SymExecImpl.bv64Type,
        ← mkEq shE (toExpr true), none, shZext, zextImm]
      let lhsSum ← mkAppM ``HAdd.hAdd #[mkApp2 (mkConst ``MachineRegs.readReg64) rbExpr rn, iteImm]
      let hRes ← mkExpectedTypeHint hClean (← mkEq lhsSum cleanSum)
      return some (mkRbG dIdx cleanSum,
        mkAppN (mkConst ``evalPure_add_imm64)
          #[pcCanon, rd, rn, imm12E, shE, rbExpr, cleanSum, hRes])
    return none
  else if ic.isAppOfArity ``Arm64.Instr.addSubShift 7 then
    let wC := (ic.getArg! 0).cleanupAnnotations
    let opC := (ic.getArg! 1).cleanupAnnotations
    let rd := ic.getArg! 2; let rn := ic.getArg! 3; let rm := ic.getArg! 4
    let shC := (ic.getArg! 5).cleanupAnnotations; let amtE := ic.getArg! 6
    if wC.isConstOf ``Arm64.RegWidth.W64 && opC.isConstOf ``Arm64.AddSubOp.ADD &&
       shC.isConstOf ``Arm64.ShiftType.LSL then
      let some (some dIdx) := extractGprIdx? rd | return none
      let some nVal := readReg64Opt rn | return none
      let some mVal := readReg64Opt rm | return none
      let some amt := evalNatOpt? amtE | return none
      let some (64, mv) ← evalGroundBvM? mVal | return none
      let shLit := AtomSep.SymExecImpl.mkBv64OfNat ((mv <<< (amt % 64)) % (2 ^ 64))
      let rawSum ← mkAppM ``HAdd.hAdd #[nVal, shLit]
      let (cleanSum, hClean) ← mkCleanAddrExpr rawSum
      let rmSh := mkApp3 (mkConst ``Arm64.shift64)
        (mkApp2 (mkConst ``MachineRegs.readReg64) rbExpr rm) (mkConst ``Arm64.ShiftType.LSL) amtE
      let lhsSum ← mkAppM ``HAdd.hAdd #[mkApp2 (mkConst ``MachineRegs.readReg64) rbExpr rn, rmSh]
      let hRes ← mkExpectedTypeHint hClean (← mkEq lhsSum cleanSum)
      return some (mkRbG dIdx cleanSum,
        mkAppN (mkConst ``evalPure_add_reg64) #[pcCanon, rd, rn, rm, amtE, rbExpr, cleanSum, hRes])
    return none
  else if ic.isAppOfArity ``Arm64.Instr.logicalImm 5 then
    let wC := (ic.getArg! 0).cleanupAnnotations; let opC := (ic.getArg! 1).cleanupAnnotations
    let rd := ic.getArg! 2; let rn := ic.getArg! 3; let maskE := ic.getArg! 4
    if opC.isConstOf ``Arm64.LogicalOp.ORR then
      let some (some dIdx) := extractGprIdx? rd | return none
      let some nVal := readReg64Opt rn | return none
      let some (64, nv) ← evalGroundBvM? nVal | return none
      let some (64, mv) ← evalGroundBvM? maskE | return none
      let resNat :=
        if wC.isConstOf ``Arm64.RegWidth.W32 then (nv ||| mv) &&& 0xffffffff else (nv ||| mv) % (2 ^ 64)
      let rbNext := mkRbG dIdx (AtomSep.SymExecImpl.mkBv64OfNat resNat)
      let nextPc ← mkAppM ``HAdd.hAdd #[pcCanon, AtomSep.SymExecImpl.mkBv64OfNat 4]
      let pairTy := mkApp2 (mkConst ``Prod [0, 0]) AtomSep.SymExecImpl.bv64Type (mkConst ``MachineRegs)
      let rhs := mkApp2 (mkConst ``Option.some [0]) pairTy
        (mkApp4 (mkConst ``Prod.mk [0, 0]) AtomSep.SymExecImpl.bv64Type (mkConst ``MachineRegs) nextPc rbNext)
      let lhs := mkApp3 (mkConst ``AtomSep.evalPureInstr?) pcCanon instExpr rbExpr
      return some (rbNext, ← mkExpectedTypeHint (← mkEqRefl rhs) (← mkEq lhs rhs))
    return none
  else return none

def unfoldSlotDef? (cur : Expr) : MetaM Expr := do
  let c0 := cur.cleanupAnnotations
  if c0.isAppOf ``polySlot8 || c0.isAppOf ``zetaSlot16 || c0.isAppOf ``spillSlot13 ||
     c0.isAppOf ``zetaSlot4_32 || c0.isAppOf ``zetaSlot4_64 || c0.isAppOf ``slots16 then
    if let some u ← unfoldDefinition? c0 then return u
  return cur

def extractSlot8Vals? (e : Expr) : Option (Array Expr) := Id.run do
  let mut cur := e.cleanupAnnotations; let mut vals : Array Expr := #[]
  for _ in [0 : 7] do
    unless cur.isAppOfArity ``sepConj 2 do return none
    let hd := (cur.getArg! 0).cleanupAnnotations
    unless hd.isAppOfArity ``ptsTo 3 && (hd.getArg! 2).cleanupAnnotations.isAppOfArity ``leBytes128 1 do
      return none
    vals := vals.push ((hd.getArg! 2).cleanupAnnotations.getArg! 0)
    cur := (cur.getArg! 1).cleanupAnnotations
  unless cur.isAppOfArity ``ptsTo 3 && (cur.getArg! 2).cleanupAnnotations.isAppOfArity ``leBytes128 1 do
    return none
  return some (vals.push ((cur.getArg! 2).cleanupAnnotations.getArg! 0))

def refoldSlotOut (origCur rOut : Expr) : Expr := Id.run do
  let oc := origCur.cleanupAnnotations
  if oc.isAppOfArity ``polySlot8 10 then
    if let some vals := extractSlot8Vals? rOut then
      return mkAppN (mkConst ``polySlot8) (#[oc.getArg! 0, oc.getArg! 1] ++ vals)
  else if oc.isAppOfArity ``spillSlot13 15 then
    let rc := rOut.cleanupAnnotations
    if rc.isAppOfArity ``sepConj 2 && (rc.getArg! 0).cleanupAnnotations.isAppOfArity ``polySlot8 10 then
      let head8 := (rc.getArg! 0).cleanupAnnotations
      let mut vals : Array Expr := #[]
      for k in [2 : 10] do vals := vals.push (head8.getArg! k)
      let mut tail5 := (rc.getArg! 1).cleanupAnnotations; let mut ok := true
      for _ in [0 : 4] do
        if tail5.isAppOfArity ``sepConj 2 then
          let hd := (tail5.getArg! 0).cleanupAnnotations
          if hd.isAppOfArity ``ptsTo 3 && (hd.getArg! 2).cleanupAnnotations.isAppOfArity ``leBytes128 1 then
            vals := vals.push ((hd.getArg! 2).cleanupAnnotations.getArg! 0)
            tail5 := (tail5.getArg! 1).cleanupAnnotations
          else ok := false
        else ok := false
      if ok && tail5.isAppOfArity ``ptsTo 3 && (tail5.getArg! 2).cleanupAnnotations.isAppOfArity ``leBytes128 1 then
        vals := vals.push ((tail5.getArg! 2).cleanupAnnotations.getArg! 0)
        if vals.size == 13 then return mkAppN (mkConst ``spillSlot13) (#[oc.getArg! 0, oc.getArg! 1] ++ vals)
  return rOut

structure RwSlot1 where
  (oldAtom newAtom ptsAddr dq val hPts residual rOut hIn hOut : Expr)

partial def rwPtsTo1InTail? (cur targetRoot : Expr) (targetOff : UInt64)
    (expectFn : Name) (newVal? : Option Expr) : MetaM (Option RwSlot1) := do
  let work ← unfoldSlotDef? cur; let wc := work.cleanupAnnotations
  if wc.isAppOfArity ``sepConj 2 then
    let lhs := wc.getArg! 0; let rhs := wc.getArg! 1
    if let some pL ← rwPtsTo1InTail? lhs targetRoot targetOff expectFn newVal? then
      let rOutRaw := mkApp2 (mkConst ``sepConj) pL.rOut rhs
      let rOut := if newVal?.isSome then refoldSlotOut cur rOutRaw else cur
      let newRes := mkApp2 (mkConst ``sepConj) pL.residual rhs
      let hInRaw := mkAppN (mkConst ``pull_sep_left) #[lhs, rhs, pL.oldAtom, pL.residual, pL.hIn]
      let hIn ← mkExpectedTypeHint hInRaw (← mkEq cur (mkApp2 (mkConst ``sepConj) pL.oldAtom newRes))
      let hOut ← if newVal?.isSome then
        mkExpectedTypeHint (mkAppN (mkConst ``pull_sep_left) #[pL.rOut, rhs, pL.newAtom, pL.residual, pL.hOut])
          (← mkEq rOut (mkApp2 (mkConst ``sepConj) pL.newAtom newRes))
      else Pure.pure hIn
      return some { pL with residual := newRes, rOut, hIn, hOut }
    if let some pR ← rwPtsTo1InTail? rhs targetRoot targetOff expectFn newVal? then
      let rOutRaw := mkApp2 (mkConst ``sepConj) lhs pR.rOut
      let rOut := if newVal?.isSome then refoldSlotOut cur rOutRaw else cur
      let newRes := mkApp2 (mkConst ``sepConj) lhs pR.residual
      let hInRaw := mkAppN (mkConst ``pull_sep_step) #[lhs, rhs, pR.oldAtom, pR.residual, pR.hIn]
      let hIn ← mkExpectedTypeHint hInRaw (← mkEq cur (mkApp2 (mkConst ``sepConj) pR.oldAtom newRes))
      let hOut ← if newVal?.isSome then
        mkExpectedTypeHint (mkAppN (mkConst ``pull_sep_step) #[lhs, pR.rOut, pR.newAtom, pR.residual, pR.hOut])
          (← mkEq rOut (mkApp2 (mkConst ``sepConj) pR.newAtom newRes))
      else Pure.pure hIn
      return some { pR with residual := newRes, rOut, hIn, hOut }
    return none
  else if wc.isAppOfArity ``ptsTo 3 then
    let ptsAddr := wc.getArg! 0; let dq := wc.getArg! 1; let payload := (wc.getArg! 2).cleanupAnnotations
    unless payload.isAppOfArity expectFn 1 do return none
    let val := payload.getArg! 0; let (pRoot, pOff, hPts) ← canonBv64Addr ptsAddr
    unless pOff == targetOff && pRoot.cleanupAnnotations == targetRoot.cleanupAnnotations do return none
    let empE := mkConst ``AtomSep.emp
    let hIn ← mkExpectedTypeHint (mkApp (mkConst ``pull_sep_here_last) work)
      (← mkEq cur (mkApp2 (mkConst ``sepConj) work empE))
    match newVal? with
    | none =>
      return some {
        oldAtom := work, newAtom := work, ptsAddr, dq, val, hPts,
        residual := empE, rOut := cur, hIn, hOut := hIn }
    | some vNew =>
      let newAtom := mkApp3 (mkConst ``ptsTo) ptsAddr dq (mkApp (mkConst expectFn) vNew)
      return some {
        oldAtom := work, newAtom, ptsAddr, dq, val, hPts,
        residual := empE, rOut := newAtom, hIn, hOut := mkApp (mkConst ``pull_sep_here_last) newAtom }
  else return none

structure RwSlot2 where
  (old1 old2 new1 new2 ptsAddr1 ptsAddr2 dq val1 val2 hPts1 hPts2 residual rOut hIn hOut : Expr)

def matchPtsTo128? (e : Expr) (targetRoot : Expr) (targetOff : UInt64) :
    MetaM (Option (Expr × Expr × Expr × Expr)) := do
  let ec := e.cleanupAnnotations
  unless ec.isAppOfArity ``ptsTo 3 do return none
  let ptsAddr := ec.getArg! 0; let dq := ec.getArg! 1
  let payload := (ec.getArg! 2).cleanupAnnotations
  unless payload.isAppOfArity ``leBytes128 1 do return none
  let val := payload.getArg! 0
  let (pRoot, pOff, hPts) ← canonBv64Addr ptsAddr
  unless pOff == targetOff && pRoot.cleanupAnnotations == targetRoot.cleanupAnnotations do
    return none
  return some (ptsAddr, dq, val, hPts)

partial def rwAdjPair128InTail? (cur : Expr) (targetRoot : Expr) (off1 off2 : UInt64)
    (v1New v2New : Expr) : MetaM (Option RwSlot2) := do
  let work ← unfoldSlotDef? cur
  let wc := work.cleanupAnnotations
  unless wc.isAppOfArity ``sepConj 2 do return none
  let lhs := wc.getArg! 0; let rhs := wc.getArg! 1
  -- Case A: `work = old1 ∗ rhs` where `rhs = old2 ∗ rest` or `rhs = old2`
  if let some (pa1, dq1, val1, hp1) ← matchPtsTo128? lhs targetRoot off1 then
    let rhsW ← unfoldSlotDef? rhs
    let rwc := rhsW.cleanupAnnotations
    if let some (pa2, dq2, val2, hp2) ← matchPtsTo128? rhsW targetRoot off2 then
      if dq1.cleanupAnnotations == dq2.cleanupAnnotations then
        let new1 := mkApp3 (mkConst ``ptsTo) pa1 dq1 (mkApp (mkConst ``leBytes128) v1New)
        let new2 := mkApp3 (mkConst ``ptsTo) pa2 dq1 (mkApp (mkConst ``leBytes128) v2New)
        let empE := mkConst ``AtomSep.emp
        let rOut := mkApp2 (mkConst ``sepConj) new1 new2
        let hIn ← mkExpectedTypeHint (mkApp2 (mkConst ``pull_pair_here_last) lhs rhsW)
          (← mkEq cur (mkApp2 (mkConst ``sepConj) lhs (mkApp2 (mkConst ``sepConj) rhsW empE)))
        let hOut := mkApp2 (mkConst ``pull_pair_here_last) new1 new2
        return some {
          old1 := lhs, old2 := rhsW, new1, new2, ptsAddr1 := pa1, ptsAddr2 := pa2, dq := dq1,
          val1, val2, hPts1 := hp1, hPts2 := hp2, residual := empE, rOut, hIn, hOut
        }
    if rwc.isAppOfArity ``sepConj 2 then
      let rl := rwc.getArg! 0; let rr := rwc.getArg! 1
      if let some (pa2, dq2, val2, hp2) ← matchPtsTo128? rl targetRoot off2 then
        if dq1.cleanupAnnotations == dq2.cleanupAnnotations then
          let new1 := mkApp3 (mkConst ``ptsTo) pa1 dq1 (mkApp (mkConst ``leBytes128) v1New)
          let new2 := mkApp3 (mkConst ``ptsTo) pa2 dq1 (mkApp (mkConst ``leBytes128) v2New)
          let rOutRaw := mkApp2 (mkConst ``sepConj) new1 (mkApp2 (mkConst ``sepConj) new2 rr)
          let rOut := refoldSlotOut cur rOutRaw
          let targetIn := mkApp2 (mkConst ``sepConj) lhs (mkApp2 (mkConst ``sepConj) rl rr)
          let hIn ← mkExpectedTypeHint (← mkEqRefl targetIn) (← mkEq cur targetIn)
          let hOut ← mkExpectedTypeHint (← mkEqRefl rOutRaw) (← mkEq rOut rOutRaw)
          return some {
            old1 := lhs, old2 := rl, new1, new2, ptsAddr1 := pa1, ptsAddr2 := pa2, dq := dq1,
            val1, val2, hPts1 := hp1, hPts2 := hp2, residual := rr, rOut, hIn, hOut
          }
  -- Case B: recurse into `lhs` or `rhs`
  if let some pL ← rwAdjPair128InTail? lhs targetRoot off1 off2 v1New v2New then
    let rOutRaw := mkApp2 (mkConst ``sepConj) pL.rOut rhs
    let rOut := refoldSlotOut cur rOutRaw
    let newRes := mkApp2 (mkConst ``sepConj) pL.residual rhs
    let hInRaw := mkAppN (mkConst ``pull_pair_left)
      #[lhs, rhs, pL.old1, pL.old2, pL.residual, pL.hIn]
    let hIn ← mkExpectedTypeHint hInRaw
      (← mkEq cur (mkApp2 (mkConst ``sepConj) pL.old1 (mkApp2 (mkConst ``sepConj) pL.old2 newRes)))
    let hOutRaw := mkAppN (mkConst ``pull_pair_left)
      #[pL.rOut, rhs, pL.new1, pL.new2, pL.residual, pL.hOut]
    let hOut ← mkExpectedTypeHint hOutRaw
      (← mkEq rOut (mkApp2 (mkConst ``sepConj) pL.new1 (mkApp2 (mkConst ``sepConj) pL.new2 newRes)))
    return some { pL with residual := newRes, rOut, hIn, hOut }
  if let some pR ← rwAdjPair128InTail? rhs targetRoot off1 off2 v1New v2New then
    let rOutRaw := mkApp2 (mkConst ``sepConj) lhs pR.rOut
    let rOut := refoldSlotOut cur rOutRaw
    let newRes := mkApp2 (mkConst ``sepConj) lhs pR.residual
    let hInRaw := mkAppN (mkConst ``pull_pair_step)
      #[lhs, rhs, pR.old1, pR.old2, pR.residual, pR.hIn]
    let hIn ← mkExpectedTypeHint hInRaw
      (← mkEq cur (mkApp2 (mkConst ``sepConj) pR.old1 (mkApp2 (mkConst ``sepConj) pR.old2 newRes)))
    let hOutRaw := mkAppN (mkConst ``pull_pair_step)
      #[lhs, pR.rOut, pR.new1, pR.new2, pR.residual, pR.hOut]
    let hOut ← mkExpectedTypeHint hOutRaw
      (← mkEq rOut (mkApp2 (mkConst ``sepConj) pR.new1 (mkApp2 (mkConst ``sepConj) pR.new2 newRes)))
    return some { pR with residual := newRes, rOut, hIn, hOut }
  return none

def proveSpAlignedFast? (instExpr rbC baseReg : Expr) : MetaM (Option Expr) := do
  let goalEq ← mkEq (mkApp2 (mkConst ``checkMemSPAligned) instExpr rbC) (toExpr true)
  if !baseReg.cleanupAnnotations.isConstOf ``Arm64.Reg.sp then
    return some (← mkExpectedTypeHint (← mkEqRefl (toExpr true)) goalEq)
  let lctx ← getLCtx
  for decl in lctx do
    if !decl.isImplementationDetail && decl.userName == `hsp_al then
      if ← isDefEq decl.type goalEq then
        return some (← mkExpectedTypeHint decl.toExpr goalEq)
  for decl in lctx do
    if !decl.isImplementationDetail then
      let dt := decl.type.cleanupAnnotations
      if dt.isAppOfArity ``Eq 3 && (dt.getArg! 2).cleanupAnnotations.isConstOf ``Bool.true then
        if ← isDefEq decl.type goalEq then
          return some (← mkExpectedTypeHint decl.toExpr goalEq)
  return none

def evalAddrModeFast? (addrMode rbC : Expr) (f34 sv32 : Array Expr) :
    MetaM (Option (Expr × Expr × Expr × Expr × Expr)) := do
  let ac := (← whnf addrMode).cleanupAnnotations
  let readReg64Opt (rE : Expr) : Option Expr :=
    match extractGprIdx? rE with
    | some none => some (AtomSep.SymExecImpl.mkBv64OfNat 0)
    | some (some i) => some f34[i]!
    | none => none
  let amProj := mkApp2 (mkConst ``evalAddrModePure) rbC addrMode
  let wbLhs := mkApp2 (mkConst ``applyAddrWritebackPure) rbC (mkProj ``Prod 1 amProj)
  if ac.isAppOfArity ``AddrMode.Offset 2 || ac.isAppOfArity ``AddrMode.UnscaledOffset 2 then
    let baseReg := ac.getArg! 0; let offBv := ac.getArg! 1
    let some baseVal := readReg64Opt baseReg | return none
    let ea ← mkAppM ``HAdd.hAdd #[baseVal, offBv]
    let hea ← mkExpectedTypeHint (← mkEqRefl ea) (← mkEq (mkProj ``Prod 0 amProj) ea)
    let hwb ← mkExpectedTypeHint (← mkEqRefl rbC) (← mkEq wbLhs rbC)
    return some (baseReg, ea, hea, rbC, hwb)
  else if ac.isAppOfArity ``AddrMode.PostIndex 2 then
    let baseReg := ac.getArg! 0; let offBv := ac.getArg! 1
    let some (some baseIdx) := extractGprIdx? baseReg | return none
    let ea := f34[baseIdx]!
    let hea ← mkExpectedTypeHint (← mkEqRefl ea) (← mkEq (mkProj ``Prod 0 amProj) ea)
    let rawSum ← mkAppM ``HAdd.hAdd #[ea, offBv]
    let (cleanBase, hBaseEq) ← mkCleanAddrExpr rawSum
    let rbWb := mkRbGHelper rbC f34 sv32 baseIdx cleanBase
    let hCongr := mkAppN (mkConst ``writeReg64_congr) #[rbC, baseReg, rawSum, cleanBase, hBaseEq]
    return some (baseReg, ea, hea, rbWb, ← mkExpectedTypeHint hCongr (← mkEq wbLhs rbWb))
  else if ac.isAppOfArity ``AddrMode.PreIndex 2 then
    let baseReg := ac.getArg! 0; let offBv := ac.getArg! 1
    let some (some baseIdx) := extractGprIdx? baseReg | return none
    let rawEa ← mkAppM ``HAdd.hAdd #[f34[baseIdx]!, offBv]
    let (cleanEa, hEaEq) ← mkCleanAddrExpr rawEa
    let hea ← mkExpectedTypeHint hEaEq (← mkEq (mkProj ``Prod 0 amProj) cleanEa)
    let rbWb := mkRbGHelper rbC f34 sv32 baseIdx cleanEa
    let hCongr := mkAppN (mkConst ``writeReg64_congr) #[rbC, baseReg, rawEa, cleanEa, hEaEq]
    return some (baseReg, cleanEa, hea, rbWb, ← mkExpectedTypeHint hCongr (← mkEq wbLhs rbWb))
  else if ac.isAppOfArity ``AddrMode.RegOffset 4 then
    let baseReg := ac.getArg! 0; let idxReg := ac.getArg! 1
    let extE := (← whnf (ac.getArg! 2)).cleanupAnnotations
    let amtE := (← whnf (ac.getArg! 3)).cleanupAnnotations
    let some baseVal := readReg64Opt baseReg | return none
    let some idxVal := readReg64Opt idxReg | return none
    let some (64, idxNat) ← evalGroundBvM? idxVal | return none
    let some amt := evalNatOpt? amtE | return none
    let extOpt : Option Arm64.ExtendType :=
      if extE.isConstOf ``Arm64.ExtendType.UXTX then some .UXTX
      else if extE.isConstOf ``Arm64.ExtendType.SXTX then some .SXTX
      else if extE.isConstOf ``Arm64.ExtendType.UXTW then some .UXTW
      else if extE.isConstOf ``Arm64.ExtendType.SXTW then some .SXTW
      else none
    let some ext := extOpt | return none
    let offV := (Arm64.extendVal .W64 (BitVec.ofNat 64 idxNat) ext amt).toNat
    let ea ← mkAppM ``HAdd.hAdd #[baseVal, AtomSep.SymExecImpl.mkBv64OfNat offV]
    let hea ← mkExpectedTypeHint (← mkEqRefl ea) (← mkEq (mkProj ``Prod 0 amProj) ea)
    let hwb ← mkExpectedTypeHint (← mkEqRefl rbC) (← mkEq wbLhs rbC)
    return some (baseReg, ea, hea, rbC, hwb)
  else return none

def tryFastMemOrBranchStep? (subGoal : MVarId) (onExit midPost : Expr)
    (atomConst atomBytesExpr segLenExpr : Expr) (rawBytes : Array UInt8)
    (hlenPrf hnorelPrf halPrf : Expr)
    (plExpr ctxExpr rbC rTail : Expr) (f34 sv32 : Array Expr)
    (curOff : Nat) (wU32 : UInt32) (instExpr hDecLit : Expr)
    (mkNextPc : Nat → Expr) : MetaM (Option MVarId) :=
  subGoal.withContext do
    let segLen := rawBytes.size
    let ic := instExpr.cleanupAnnotations
    let offLit := mkNatLit curOff; let off4Lit := mkNatLit (curOff + 4)
    let wLit := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit wU32.toNat)
    let w0Expr := mkApp2 (mkConst ``Arm64.word32OfBytesLE) atomBytesExpr offLit
    let pcCur := mkNextPc curOff; let pcNext := mkNextPc (curOff + 4)
    let regOld := mkApp (mkConst ``regsOwn) rbC
    -- 1. Concrete-flag `b.ne` / `b.eq`
    if ic.isAppOfArity ``Instr.bCond 2 then
      let condE := ic.getArg! 0; let deltaE := ic.getArg! 1
      let pst ← peelLetExpr f34[32]!
      if pst.isAppOfArity ``Arm64.PState.mk 4 then
        let some zBit := extractBoolLit? (pst.getArg! 1) | return none
        let holds? : Option Bool :=
          if condE.cleanupAnnotations.isConstOf ``Arm64.CondCode.NE then some (!zBit)
          else if condE.cleanupAnnotations.isConstOf ``Arm64.CondCode.EQ then some zBit
          else none
        let hw ← mkExpectedTypeHint (← mkEqRefl wLit) (← mkEq w0Expr wLit)
        let hoffAl ← mkDecideProof (← mkEq (← mkAppM ``HMod.hMod #[offLit, mkNatLit 4]) (mkNatLit 0))
        let hoffBnd ← mkDecideProof (← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[offLit, mkNatLit 4], segLenExpr])
        if holds? == some true then
          let some (64, dVal) := evalGroundBv? deltaE | return none
          let tgtOff := (curOff + dVal) % (2 ^ 64)
          unless tgtOff < segLen && tgtOff % 4 == 0 do return none
          let tgtLit := mkNatLit tgtOff
          let hcond ← mkExpectedTypeHint (← mkEqRefl (toExpr true))
            (← mkEq (mkApp2 (mkConst ``ConditionHolds) condE (mkProj ``MachineRegs 32 rbC)) (toExpr true))
          let tgtBv := AtomSep.SymExecImpl.mkBv64OfNat tgtOff
          let htgt ← mkExpectedTypeHint (← mkEqRefl tgtBv)
            (← mkEq (← mkAppM ``HAdd.hAdd #[AtomSep.SymExecImpl.mkBv64OfNat curOff, deltaE]) tgtBv)
          let nextPre := mkApp2 (mkConst ``sepConj) ctxExpr (mkApp2 (mkConst ``sepConj) regOld rTail)
          let nextMVar ← mkFreshExprSyntheticOpaqueMVar
            (mkApp4 (mkConst ``Reaches) onExit (mkNextPc tgtOff) nextPre midPost) (← subGoal.getTag)
          subGoal.assign (mkAppN (mkConst ``step_seg_bcond)
            #[onExit, rTail, atomConst, plExpr, segLenExpr, offLit, tgtLit, wLit,
              condE, deltaE, rbC, midPost, hlenPrf, hnorelPrf, halPrf, hoffAl, hoffBnd,
              hw, hDecLit, hcond, htgt, nextMVar])
          return some nextMVar.mvarId!
        else if holds? == some false then
          let nextPcAdd ← mkAppM ``HAdd.hAdd #[pcCur, AtomSep.SymExecImpl.mkBv64OfNat 4]
          let pairTy := mkApp2 (mkConst ``Prod [0, 0]) AtomSep.SymExecImpl.bv64Type (mkConst ``MachineRegs)
          let rhs := mkApp2 (mkConst ``Option.some [0]) pairTy
            (mkApp4 (mkConst ``Prod.mk [0, 0]) AtomSep.SymExecImpl.bv64Type (mkConst ``MachineRegs) nextPcAdd rbC)
          let lhs := mkApp3 (mkConst ``AtomSep.evalPureInstr?) pcCur instExpr rbC
          let hEval ← mkExpectedTypeHint (← mkEqRefl rhs) (← mkEq lhs rhs)
          let hoff4 ← mkEqRefl off4Lit
          let nextPre := mkApp2 (mkConst ``sepConj) ctxExpr (mkApp2 (mkConst ``sepConj) regOld rTail)
          let nextMVar ← mkFreshExprSyntheticOpaqueMVar
            (mkApp4 (mkConst ``Reaches) onExit pcNext nextPre midPost) (← subGoal.getTag)
          subGoal.assign (mkAppN (mkConst ``Ntt1024Base.step_seg_pure)
            #[onExit, rTail, atomConst, plExpr, segLenExpr, offLit, off4Lit, wLit,
              instExpr, rbC, rbC, midPost, hlenPrf, hnorelPrf, halPrf, hoffAl, hoffBnd, hoff4,
              hw, hDecLit, hEval, nextMVar])
          return some nextMVar.mvarId!
      return none
    -- 2. Single-slot loads & stores (`ldrSimd`, `strSimd`, `ldr .W32 .H16 false`)
    if ic.isAppOfArity ``Instr.ldrSimd 3 || ic.isAppOfArity ``Instr.strSimd 3 ||
       ic.isAppOfArity ``Instr.ldr 5 then
      let addrMode := if ic.isAppOfArity ``Instr.ldr 5 then ic.getArg! 4 else ic.getArg! 2
      let some (baseReg, ea, hea, rbWb, hwb) ← evalAddrModeFast? addrMode rbC f34 sv32 | return none
      let some hsp ← proveSpAlignedFast? instExpr rbC baseReg | return none
      let (eaRoot, eaOff, hEa) ← canonBv64Addr ea
      let (fWb, svWb) := AtomSep.SymExecImpl.extractMachineRegsFields rbWb
      let hw ← mkExpectedTypeHint (← mkEqRefl wLit) (← mkEq w0Expr wLit)
      let hoffAl ← mkDecideProof (← mkEq (← mkAppM ``HMod.hMod #[offLit, mkNatLit 4]) (mkNatLit 0))
      let hoffBnd ← mkDecideProof (← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[offLit, mkNatLit 4], segLenExpr])
      let hoff4 ← mkEqRefl off4Lit
      if ic.isAppOfArity ``Instr.ldrSimd 3 then
        let szC := (← whnf (ic.getArg! 0)).cleanupAnnotations; let vt := ic.getArg! 1
        let some vtIdx := extractVRegIdx? vt | return none
        if szC.isConstOf ``SimdMemSize.Q128 then
          let some p ← rwPtsTo1InTail? rTail eaRoot eaOff ``leBytes128 none | return none
          let hAddr := mkAppN (mkConst ``addr_eq_of_canon)
            #[ea, p.ptsAddr, eaRoot, AtomSep.SymExecImpl.mkBv64OfNat eaOff.toNat, hEa, p.hPts]
          let rbNext := mkRbVHelper fWb svWb vtIdx p.val
          let regNew := mkApp (mkConst ``regsOwn) rbNext
          let hrb' ← mkExpectedTypeHint (← mkEqRefl rbNext)
            (← mkEq (mkApp3 (mkConst ``MachineRegs.writeVReg128) rbWb vt p.val) rbNext)
          let nextPre := mkApp2 (mkConst ``sepConj) ctxExpr (mkApp2 (mkConst ``sepConj) regNew rTail)
          let nextMVar ← mkFreshExprSyntheticOpaqueMVar
            (mkApp4 (mkConst ``Reaches) onExit pcNext nextPre midPost) (← subGoal.getTag)
          let stepFn := mkAppN (mkConst ``step_seg_ldr128)
            #[onExit, p.residual, atomConst, plExpr, segLenExpr, offLit, off4Lit, wLit,
              vt, addrMode, rbC, rbWb, rbNext, ea, p.ptsAddr, p.dq, p.val, midPost,
              hlenPrf, hnorelPrf, halPrf, hoffAl, hoffBnd, hoff4, hw, hDecLit, hsp,
              hea, hAddr, hwb, hrb']
          subGoal.assign (mkAppN (mkConst ``reaches_realign_read)
            #[onExit, pcCur, pcNext, ctxExpr, regOld, regNew, rTail, p.oldAtom, p.residual,
              midPost, p.hIn, stepFn, nextMVar])
          return some nextMVar.mvarId!
        else if szC.isConstOf ``SimdMemSize.S32 || szC.isConstOf ``SimdMemSize.D64 then
          let is32 := szC.isConstOf ``SimdMemSize.S32
          let (expFn, wBits, thmNm) :=
            if is32 then (``leBytes32, 32, ``step_seg_ldr32_simd)
            else (``leBytes64, 64, ``step_seg_ldr64_simd)
          let some p ← rwPtsTo1InTail? rTail eaRoot eaOff expFn none | return none
          let hAddr := mkAppN (mkConst ``addr_eq_of_canon)
            #[ea, p.ptsAddr, eaRoot, AtomSep.SymExecImpl.mkBv64OfNat eaOff.toNat, hEa, p.hPts]
          let zextRaw := mkApp3 (mkConst ``BitVec.zeroExtend) (mkNatLit wBits) (mkNatLit 128) p.val
          let (vNew, hVal) ← match ← evalGroundBvM? p.val with
            | some (_, litV) =>
              let lit128 := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 128) (mkNatLit litV)
              Pure.pure (lit128, ← mkExpectedTypeHint (← mkEqRefl lit128) (← mkEq zextRaw lit128))
            | none => Pure.pure (zextRaw, ← mkEqRefl zextRaw)
          let rbNext := mkRbVHelper fWb svWb vtIdx vNew
          let regNew := mkApp (mkConst ``regsOwn) rbNext
          let hrb' ← mkExpectedTypeHint (← mkEqRefl rbNext)
            (← mkEq (mkApp3 (mkConst ``MachineRegs.writeVReg128) rbWb vt vNew) rbNext)
          let nextPre := mkApp2 (mkConst ``sepConj) ctxExpr (mkApp2 (mkConst ``sepConj) regNew rTail)
          let nextMVar ← mkFreshExprSyntheticOpaqueMVar
            (mkApp4 (mkConst ``Reaches) onExit pcNext nextPre midPost) (← subGoal.getTag)
          let stepFn := mkAppN (mkConst thmNm)
            #[onExit, p.residual, atomConst, plExpr, segLenExpr, offLit, off4Lit, wLit,
              vt, addrMode, rbC, rbWb, rbNext, ea, p.ptsAddr, p.dq, p.val, vNew, midPost,
              hlenPrf, hnorelPrf, halPrf, hoffAl, hoffBnd, hoff4, hw, hDecLit, hsp,
              hea, hAddr, hVal, hwb, hrb']
          subGoal.assign (mkAppN (mkConst ``reaches_realign_read)
            #[onExit, pcCur, pcNext, ctxExpr, regOld, regNew, rTail, p.oldAtom, p.residual,
              midPost, p.hIn, stepFn, nextMVar])
          return some nextMVar.mvarId!
        else return none
      else if ic.isAppOfArity ``Instr.strSimd 3 then
        unless (← whnf (ic.getArg! 0)).cleanupAnnotations.isConstOf ``SimdMemSize.Q128 do return none
        let vt := ic.getArg! 1
        let some vtIdx := extractVRegIdx? vt | return none
        let vNew := sv32[vtIdx]!
        let some p ← rwPtsTo1InTail? rTail eaRoot eaOff ``leBytes128 (some vNew) | return none
        unless p.dq.cleanupAnnotations.isConstOf ``Dfrac.full do return none
        let hAddr := mkAppN (mkConst ``addr_eq_of_canon)
          #[ea, p.ptsAddr, eaRoot, AtomSep.SymExecImpl.mkBv64OfNat eaOff.toNat, hEa, p.hPts]
        let hv ← mkExpectedTypeHint (← mkEqRefl vNew)
          (← mkEq (mkApp2 (mkConst ``MachineRegs.readVReg128) rbC vt) vNew)
        let regNew := mkApp (mkConst ``regsOwn) rbWb
        let nextPre := mkApp2 (mkConst ``sepConj) ctxExpr (mkApp2 (mkConst ``sepConj) regNew p.rOut)
        let nextMVar ← mkFreshExprSyntheticOpaqueMVar
          (mkApp4 (mkConst ``Reaches) onExit pcNext nextPre midPost) (← subGoal.getTag)
        let stepFn := mkAppN (mkConst ``step_seg_str128)
          #[onExit, p.residual, atomConst, plExpr, segLenExpr, offLit, off4Lit, wLit,
            vt, addrMode, rbC, rbWb, ea, p.ptsAddr, p.val, vNew, midPost,
            hlenPrf, hnorelPrf, halPrf, hoffAl, hoffBnd, hoff4, hw, hDecLit, hsp, hea, hAddr, hv, hwb]
        subGoal.assign (mkAppN (mkConst ``reaches_realign_write)
          #[onExit, pcCur, pcNext, ctxExpr, regOld, regNew, rTail, p.rOut,
            p.oldAtom, p.newAtom, p.residual, midPost, p.hIn, p.hOut, stepFn, nextMVar])
        return some nextMVar.mvarId!
      else
        unless (← whnf (ic.getArg! 0)).cleanupAnnotations.isConstOf ``RegWidth.W32 &&
               (← whnf (ic.getArg! 1)).cleanupAnnotations.isConstOf ``MemWidth.H16 &&
               extractBoolLit? (← whnf (ic.getArg! 2)) == some false do return none
        let rt := ic.getArg! 3
        let some (some rtIdx) := extractGprIdx? rt | return none
        let some p ← rwPtsTo1InTail? rTail eaRoot eaOff ``leBytes16 none | return none
        let hAddr := mkAppN (mkConst ``addr_eq_of_canon)
          #[ea, p.ptsAddr, eaRoot, AtomSep.SymExecImpl.mkBv64OfNat eaOff.toNat, hEa, p.hPts]
        let zextRaw := mkApp3 (mkConst ``BitVec.zeroExtend) (mkNatLit 16) (mkNatLit 64) p.val
        let (vNew, hVal) ← match ← evalGroundBvM? p.val with
          | some (_, litV) =>
            let lit64 := AtomSep.SymExecImpl.mkBv64OfNat litV
            Pure.pure (lit64, ← mkExpectedTypeHint (← mkEqRefl lit64) (← mkEq zextRaw lit64))
          | none => Pure.pure (zextRaw, ← mkEqRefl zextRaw)
        let rbNext := mkRbGHelper rbWb fWb svWb rtIdx vNew
        let regNew := mkApp (mkConst ``regsOwn) rbNext
        let hrb' ← mkExpectedTypeHint (← mkEqRefl rbNext)
          (← mkEq (mkApp3 (mkConst ``MachineRegs.writeReg64) rbWb rt vNew) rbNext)
        let nextPre := mkApp2 (mkConst ``sepConj) ctxExpr (mkApp2 (mkConst ``sepConj) regNew rTail)
        let nextMVar ← mkFreshExprSyntheticOpaqueMVar
          (mkApp4 (mkConst ``Reaches) onExit pcNext nextPre midPost) (← subGoal.getTag)
        let stepFn := mkAppN (mkConst ``step_seg_ldrh16)
          #[onExit, p.residual, atomConst, plExpr, segLenExpr, offLit, off4Lit, wLit,
            rt, addrMode, rbC, rbWb, rbNext, ea, p.ptsAddr, p.dq, p.val, vNew, midPost,
            hlenPrf, hnorelPrf, halPrf, hoffAl, hoffBnd, hoff4, hw, hDecLit, hsp, hea, hAddr, hVal, hwb, hrb']
        subGoal.assign (mkAppN (mkConst ``reaches_realign_read)
          #[onExit, pcCur, pcNext, ctxExpr, regOld, regNew, rTail, p.oldAtom, p.residual, midPost, p.hIn, stepFn, nextMVar])
        return some nextMVar.mvarId!
    -- 3. In-place two-slot pair loads & stores (`ldpSimd .Q128`, `stpSimd .Q128`)
    if ic.isAppOfArity ``Instr.ldpSimd 4 || ic.isAppOfArity ``Instr.stpSimd 4 then
      let isLoad := ic.isAppOfArity ``Instr.ldpSimd 4
      unless (← whnf (ic.getArg! 0)).cleanupAnnotations.isConstOf ``SimdMemSize.Q128 do return none
      let vt1 := ic.getArg! 1; let vt2 := ic.getArg! 2; let addrMode := ic.getArg! 3
      let some vt1Idx := extractVRegIdx? vt1 | return none
      let some vt2Idx := extractVRegIdx? vt2 | return none
      let some (baseReg, ea, hea, rbWb, hwb) ← evalAddrModeFast? addrMode rbC f34 sv32 | return none
      let some hsp ← proveSpAlignedFast? instExpr rbC baseReg | return none
      let (eaRoot, eaOff, hEa1) ← canonBv64Addr ea
      let ea16 ← mkAppM ``HAdd.hAdd #[ea, AtomSep.SymExecImpl.mkBv64OfNat 16]
      let (_, eaOff2, hEa2) ← canonBv64Addr ea16
      let hw ← mkExpectedTypeHint (← mkEqRefl wLit) (← mkEq w0Expr wLit)
      let hoffAl ← mkDecideProof (← mkEq (← mkAppM ``HMod.hMod #[offLit, mkNatLit 4]) (mkNatLit 0))
      let hoffBnd ← mkDecideProof (← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[offLit, mkNatLit 4], segLenExpr])
      let hoff4 ← mkEqRefl off4Lit
      if isLoad then
        let some p1 ← rwPtsTo1InTail? rTail eaRoot eaOff ``leBytes128 none | return none
        let some p2 ← rwPtsTo1InTail? p1.residual eaRoot eaOff2 ``leBytes128 none | return none
        unless p1.dq.cleanupAnnotations == p2.dq.cleanupAnnotations do return none
        let hPull2 := mkAppN (mkConst ``pull_sep2_combine)
          #[rTail, p1.oldAtom, p1.residual, p2.oldAtom, p2.residual, p1.hIn, p2.hIn]
        let hAddr1 := mkAppN (mkConst ``addr_eq_of_canon)
          #[ea, p1.ptsAddr, eaRoot, AtomSep.SymExecImpl.mkBv64OfNat eaOff.toNat, hEa1, p1.hPts]
        let hAddr2 := mkAppN (mkConst ``addr_eq_of_canon)
          #[ea16, p2.ptsAddr, eaRoot, AtomSep.SymExecImpl.mkBv64OfNat eaOff2.toNat, hEa2, p2.hPts]
        let (fWb, svWb) := AtomSep.SymExecImpl.extractMachineRegsFields rbWb
        let svMid := svWb.set! vt1Idx p1.val
        let rbNext := mkRbVHelper fWb svMid vt2Idx p2.val
        let regNew := mkApp (mkConst ``regsOwn) rbNext
        let lhsWrite := mkApp3 (mkConst ``MachineRegs.writeVReg128)
          (mkApp3 (mkConst ``MachineRegs.writeVReg128) rbWb vt1 p1.val) vt2 p2.val
        let hrb' ← mkExpectedTypeHint (← mkEqRefl rbNext) (← mkEq lhsWrite rbNext)
        let nextPre := mkApp2 (mkConst ``sepConj) ctxExpr (mkApp2 (mkConst ``sepConj) regNew rTail)
        let nextMVar ← mkFreshExprSyntheticOpaqueMVar
          (mkApp4 (mkConst ``Reaches) onExit pcNext nextPre midPost) (← subGoal.getTag)
        let stepFn := mkAppN (mkConst ``step_seg_ldp128)
          #[onExit, p2.residual, atomConst, plExpr, segLenExpr, offLit, off4Lit, wLit,
            vt1, vt2, addrMode, rbC, rbWb, rbNext, ea, p1.ptsAddr, p2.ptsAddr, p1.dq,
            p1.val, p2.val, midPost, hlenPrf, hnorelPrf, halPrf, hoffAl, hoffBnd, hoff4,
            hw, hDecLit, hsp, hea, hAddr1, hAddr2, hwb, hrb']
        subGoal.assign (mkAppN (mkConst ``reaches_realign_read2)
          #[onExit, pcCur, pcNext, ctxExpr, regOld, regNew, rTail,
            p1.oldAtom, p2.oldAtom, p2.residual, midPost, hPull2, stepFn, nextMVar])
        return some nextMVar.mvarId!
      else
        let v1New := sv32[vt1Idx]!; let v2New := sv32[vt2Idx]!
        let some pair ← rwAdjPair128InTail? rTail eaRoot eaOff eaOff2 v1New v2New | return none
        unless pair.dq.cleanupAnnotations.isConstOf ``Dfrac.full do return none
        let hAddr1 := mkAppN (mkConst ``addr_eq_of_canon)
          #[ea, pair.ptsAddr1, eaRoot, AtomSep.SymExecImpl.mkBv64OfNat eaOff.toNat,
            hEa1, pair.hPts1]
        let hAddr2 := mkAppN (mkConst ``addr_eq_of_canon)
          #[ea16, pair.ptsAddr2, eaRoot, AtomSep.SymExecImpl.mkBv64OfNat eaOff2.toNat,
            hEa2, pair.hPts2]
        let hv1 ← mkExpectedTypeHint (← mkEqRefl v1New)
          (← mkEq (mkApp2 (mkConst ``MachineRegs.readVReg128) rbC vt1) v1New)
        let hv2 ← mkExpectedTypeHint (← mkEqRefl v2New)
          (← mkEq (mkApp2 (mkConst ``MachineRegs.readVReg128) rbC vt2) v2New)
        let regNew := mkApp (mkConst ``regsOwn) rbWb
        let nextPre := mkApp2 (mkConst ``sepConj) ctxExpr (mkApp2 (mkConst ``sepConj) regNew pair.rOut)
        let nextMVar ← mkFreshExprSyntheticOpaqueMVar
          (mkApp4 (mkConst ``Reaches) onExit pcNext nextPre midPost) (← subGoal.getTag)
        let stepFn := mkAppN (mkConst ``step_seg_stp128)
          #[onExit, pair.residual, atomConst, plExpr, segLenExpr, offLit, off4Lit, wLit,
            vt1, vt2, addrMode, rbC, rbWb, ea, pair.ptsAddr1, pair.ptsAddr2,
            pair.val1, pair.val2, v1New, v2New, midPost,
            hlenPrf, hnorelPrf, halPrf, hoffAl, hoffBnd, hoff4, hw, hDecLit, hsp,
            hea, hAddr1, hAddr2, hv1, hv2, hwb]
        subGoal.assign (mkAppN (mkConst ``reaches_realign_write2)
          #[onExit, pcCur, pcNext, ctxExpr, regOld, regNew, rTail, pair.rOut,
            pair.old1, pair.old2, pair.new1, pair.new2, pair.residual,
            midPost, pair.hIn, pair.hOut, stepFn, nextMVar])
        return some nextMVar.mvarId!
    return none

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdMemStep
