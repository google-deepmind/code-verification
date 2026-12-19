/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep0 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
public meta import Lean
public meta import ProofLib
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0 -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep0 -- proof-setup: allow-public-import

/-!
# Fast `O(1)` Relocation-Free Segment Stepper for `SampleNTT` (`KyberSampleStep`)

Provides `sym_sample_seg`, extending `KyberSampleKeccak0`'s relocation-free pure/stack stepper with
GPR arithmetic, `ldp q`, `stp q`, `ldr x`, `str x`, `str d`, and `str q`/`stur q` onto `8`-byte
squeeze-lane stack slots (`LibsignalBinary`).
-/

set_option autoImplicit false

public meta section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep

open Lean Meta Elab Tactic
open AtomSep (SepProp Dfrac MachineRegs Reaches regsOwn)
open AtomSep.ObjLink (CodeAtomLoaded)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (lane64)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (step_seg_pure)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdStep (stepSingleMlkemInstr)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step (
  mkRbGHelper latchSegRegsAndFpsr
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0 (
  evalGroundNatLit? evalGroundBvAny? rightAssocSep
  extractAtomBytesClean toRawNatLits tryFastPureMVar?
  canonKeccakGoal tryFastLdrStrSpMVar?
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep0 (
  bupd_uninit16_at_tail bupd_uninit8_at_tail
  step_seg_ldp128_sp step_seg_stp128_uninit_sp step_seg_ldrx_sp
  step_seg_strx_uninit8_sp step_seg_strd_uninit8_sp
  step_seg_strq_uninit8_addr step_seg_stpq_uninit8_addr
)

def matchSpAtomSized? (szBytes : Nat) (allowUninit : Bool) (spExpr targetAddr : Expr)
    (immNat : Nat) (atom : Expr) : MetaM (Option (Bool × Expr × Expr × Expr × Expr)) := do
  let leConst := if szBytes == 16 then ``Arm64.leBytes128 else ``Arm64.leBytes64
  let hc := atom.cleanupAnnotations
  if hc.isAppOfArity ``AtomSep.ptsTo 3 then
    let sa := (hc.getArg! 0).cleanupAnnotations
    let dq := hc.getArg! 1
    let bs := (hc.getArg! 2).cleanupAnnotations
    if sa.isAppOfArity ``HAdd.hAdd 6 &&
       (sa.getArg! 4).cleanupAnnotations == spExpr.cleanupAnnotations &&
       evalGroundBvAny? (sa.getArg! 5) == some (64, immNat) &&
       bs.isAppOfArity leConst 1 then
      let val := bs.getArg! 0
      let targetAtom := mkApp3 (mkConst ``AtomSep.ptsTo) targetAddr dq (mkApp (mkConst leConst) val)
      let hHead ← mkExpectedTypeHint (← mkEqRefl targetAtom) (← mkEq atom targetAtom)
      return some (false, dq, val, targetAtom, hHead)
  else if allowUninit && hc.isAppOfArity ``AtomSep.ptsToUninit 2 then
    let sa := (hc.getArg! 0).cleanupAnnotations
    if sa.isAppOfArity ``HAdd.hAdd 6 &&
       (sa.getArg! 4).cleanupAnnotations == spExpr.cleanupAnnotations &&
       evalGroundBvAny? (sa.getArg! 5) == some (64, immNat) &&
       evalGroundNatLit? (hc.getArg! 1) == some szBytes then
      let natSz ← mkAppOptM ``OfNat.ofNat #[mkConst ``Nat, mkNatLit szBytes, none]
      let targetAtom := mkApp2 (mkConst ``AtomSep.ptsToUninit) targetAddr natSz
      let hHead ← mkExpectedTypeHint (← mkEqRefl targetAtom) (← mkEq atom targetAtom)
      return some (true, targetAtom, targetAtom, targetAtom, hHead)
  return none

partial def pullSpSized? (szBytes : Nat) (allowUninit : Bool) (spExpr targetAddr : Expr)
    (immNat : Nat) (e : Expr) : MetaM (Option (Bool × Expr × Expr × Expr × Expr × Expr)) := do
  let ec := e.cleanupAnnotations
  if !ec.isAppOfArity ``AtomSep.sepConj 2 then
    let some (isU, dq, val, targetAtom, hHead) ←
        matchSpAtomSized? szBytes allowUninit spExpr targetAddr immNat e
      | return none
    let hEmp ← mkEqSymm (mkApp (mkConst ``AtomSep.sepConj_emp) targetAtom)
    return some (isU, dq, val, targetAtom, mkConst ``AtomSep.emp, ← mkEqTrans hHead hEmp)
  let head := ec.getArg! 0
  let rest := ec.getArg! 1
  if let some (isU, dq, val, targetAtom, hHead) ←
      matchSpAtomSized? szBytes allowUninit spExpr targetAddr immNat head then
    let fnLam := Expr.lam `x (mkConst ``SepProp) (mkApp2 (mkConst ``AtomSep.sepConj) (.bvar 0) rest) .default
    return some (isU, dq, val, targetAtom, rest, ← mkCongrArg fnLam hHead)
  let some (isU, dq, val, targetAtom, rAfter, hSub) ←
      pullSpSized? szBytes allowUninit spExpr targetAddr immNat rest
    | return none
  let hCongr ← mkCongrArg (mkApp (mkConst ``AtomSep.sepConj) head) hSub
  let hSwap := mkApp3 (mkConst ``AtomSep.sepConj_left_comm) head targetAtom rAfter
  return some (isU, dq, val, targetAtom, mkApp2 (mkConst ``AtomSep.sepConj) head rAfter, ← mkEqTrans hCongr hSwap)

def ensureUninitAtHead (subGoal : MVarId) (szBytes : Nat) (onExit pc ctxExpr regsAtom : Expr)
    (rTail spTargetAddr rAfter : Expr) (isU : Bool) (valOld hPull midPost : Expr) :
    MetaM (MVarId × Expr × Expr) := do
  if isU then
    return (subGoal, rTail, hPull)
  let natSz ← mkAppOptM ``OfNat.ofNat #[mkConst ``Nat, mkNatLit szBytes, none]
  let uSlot := mkApp2 (mkConst ``AtomSep.ptsToUninit) spTargetAddr natSz
  let newTail := mkApp2 (mkConst ``AtomSep.sepConj) uSlot rAfter
  let newPre := mkApp2 (mkConst ``AtomSep.sepConj) ctxExpr
    (mkApp2 (mkConst ``AtomSep.sepConj) regsAtom newTail)
  let nextMVar ← mkFreshExprSyntheticOpaqueMVar
    (mkApp4 (mkConst ``Reaches) onExit pc newPre midPost) (← subGoal.getTag)
  let bupdThm := if szBytes == 16 then ``bupd_uninit16_at_tail else ``bupd_uninit8_at_tail
  let prf := mkAppN (mkConst bupdThm)
    #[onExit, pc, ctxExpr, regsAtom, rTail, rAfter, spTargetAddr, valOld, midPost, hPull, nextMVar]
  subGoal.assign prf
  return (nextMVar.mvarId!, newTail, ← mkEqRefl newTail)

def resolveAddrSpOff? (spExpr : Expr) (f34 : Array Expr) (addrExpr : Expr) : Option Nat := do
  let ac := addrExpr.cleanupAnnotations
  let (baseE, immE) ←
    if ac.isAppOfArity ``Arm64.AddrMode.Offset 2 then some (ac.getArg! 0, ac.getArg! 1)
    else if ac.isAppOfArity ``Arm64.AddrMode.UnscaledOffset 2 then some (ac.getArg! 0, ac.getArg! 1)
    else none
  let (_, immVal) ← evalGroundBvAny? immE
  let bc := baseE.cleanupAnnotations
  if bc.isConstOf ``Arm64.Reg.sp then
    some immVal
  else if bc.isAppOfArity ``Arm64.Reg.gpr 1 then
    let (_, rIdx) ← evalGroundBvAny? (bc.getArg! 0)
    guard (rIdx < 31)
    let regVal := f34[rIdx]!.cleanupAnnotations
    if regVal.isAppOfArity ``HAdd.hAdd 6 &&
       (regVal.getArg! 4).cleanupAnnotations == spExpr.cleanupAnnotations then
      let (_, baseOff) ← evalGroundBvAny? (regVal.getArg! 5)
      some ((baseOff + immVal) % (2 ^ 64))
    else if regVal == spExpr.cleanupAnnotations then
      some immVal
    else none
  else none

def decodeCachedInstr? (wU32 : UInt32)
    (decCacheRef : IO.Ref (Std.HashMap UInt32 (Option (Expr × Expr)))) :
    MetaM (Option (Expr × Expr)) := do
  let cache ← decCacheRef.get
  if let some res := cache[wU32]? then return res
  let wLit := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit wU32.toNat)
  let decCall := mkApp (mkConst ``Arm64.decode) wLit
  let decW ← whnf decCall
  let res ← if decW.isAppOfArity ``Option.some 2 then
    let ie0 ← AtomSep.SymExecImpl.preReduceConcreteRegs (decW.getArg! 1)
    let ie := toRawNatLits ie0
    let hd ← LibsignalBinary.Proofs.Crypto.MlKem.SimdStep.mkFastDecodeProofOrRefl wU32 wLit ie
    Pure.pure (some (ie, hd))
  else Pure.pure none
  decCacheRef.modify (·.insert wU32 res)
  return res

def canonSpAddField (spExpr : Expr) (e : Expr) : MetaM (Expr × Option Expr) := do
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``HAdd.hAdd 6 then
    let lhs := (ec.getArg! 4).cleanupAnnotations
    if lhs.isAppOfArity ``HAdd.hAdd 6 &&
       (lhs.getArg! 4).cleanupAnnotations == spExpr.cleanupAnnotations then
      if let (some (64, a), some (64, b)) := (evalGroundBvAny? (lhs.getArg! 5), evalGroundBvAny? (ec.getArg! 5)) then
        let sum := (a + b) % (2 ^ 64)
        let canon ← mkAppM ``HAdd.hAdd #[spExpr, AtomSep.SymExecImpl.mkBv64OfNat sum]
        if a + b < 2 ^ 64 then
          let h1 := mkApp3 (mkConst ``AtomSep.atomAddr_add_off_add) spExpr (mkNatLit a) (mkNatLit b)
          let hEq ← mkExpectedTypeHint h1 (← mkEq e canon)
          return (canon, some hEq)
  return (e, none)

def tryFastGprPureMVar? (subGoal : MVarId) (onExit midPost : Expr)
    (atomConst atomBytesExpr segLenExpr : Expr) (rawBytes : Array UInt8)
    (hlenPrf hnorelPrf halPrf : Expr)
    (decCacheRef : IO.Ref (Std.HashMap UInt32 (Option (Expr × Expr))))
    (pc P : Expr) : MetaM (Option MVarId) := do
  let segLen := rawBytes.size
  let pcC := pc.cleanupAnnotations
  let pC := P.cleanupAnnotations
  unless pcC.isAppOfArity ``HAdd.hAdd 6 && pC.isAppOfArity ``AtomSep.sepConj 2 do return none
  let baseExpr := pcC.getArg! 4
  let some (64, curOff) := evalGroundBvAny? (pcC.getArg! 5) | return none
  let ctxExpr := pC.getArg! 0
  let rest1 := (pC.getArg! 1).cleanupAnnotations
  unless curOff + 4 ≤ segLen &&
         ctxExpr.cleanupAnnotations.isAppOfArity ``CodeAtomLoaded 2 &&
         ctxExpr.cleanupAnnotations.getArg! 0 == atomConst &&
         rest1.isAppOfArity ``AtomSep.sepConj 2 &&
         (rest1.getArg! 0).cleanupAnnotations.isAppOfArity ``regsOwn 1 do return none
  let plExpr := ctxExpr.cleanupAnnotations.getArg! 1
  let rbC := (rest1.getArg! 0).cleanupAnnotations.getArg! 0 |>.cleanupAnnotations
  let rTail := rest1.getArg! 1
  unless rbC.isAppOfArity ``MachineRegs.mk 35 &&
         (rbC.getArg! 34).cleanupAnnotations.isAppOfArity ``AtomSep.SimdRegs.mk 32 do return none
  let wU32 : UInt32 :=
    rawBytes[curOff]!.toUInt32 ||| (rawBytes[curOff + 1]!.toUInt32 <<< 8) |||
    (rawBytes[curOff + 2]!.toUInt32 <<< 16) ||| (rawBytes[curOff + 3]!.toUInt32 <<< 24)
  let some (instExpr, hDecLit) ← decodeCachedInstr? wU32 decCacheRef | return none
  subGoal.withContext do
    let pcCanon := mkApp2 pcC.appFn!.appFn! baseExpr (AtomSep.SymExecImpl.mkBv64OfNat curOff)
    let evCall := mkApp3 (mkConst ``AtomSep.evalPureInstr?) pcCanon instExpr rbC
    let evW ← whnf evCall
    unless evW.isAppOfArity ``Option.some 2 do return none
    let pairW ← whnf (evW.getArg! 1)
    unless pairW.isAppOfArity ``Prod.mk 4 do return none
    let evNextPc := pairW.getArg! 2
    let expectedNextPc ← mkAppM ``HAdd.hAdd #[pcCanon, AtomSep.SymExecImpl.mkBv64OfNat 4]
    unless ← isDefEq evNextPc expectedNextPc do return none
    let rawRb1 := pairW.getArg! 3
    let (rbNorm0, hRbNorm0) ← AtomSep.SymExecImpl.normMachineRegsCore rawRb1 (simpFields := false)
    let (f34, sv32) := AtomSep.SymExecImpl.extractMachineRegsFields rbNorm0
    let spExpr := f34[31]!
    let mut f34' := f34
    let mut changed := false
    for idx in [0 : 31] do
      let (fld', hOpt) ← canonSpAddField spExpr f34[idx]!
      if hOpt.isSome then
        f34' := f34'.set! idx fld'
        changed := true
    let rbNext := if changed then
      AtomSep.SymExecImpl.mkMachineRegsMk f34' (AtomSep.SymExecImpl.mkSimdRegsMk sv32)
    else rbNorm0
    let someProd := mkApp4 (mkConst ``Prod.mk [0, 0])
      AtomSep.SymExecImpl.bv64Type (mkConst ``MachineRegs) expectedNextPc rbNext
    let someEv := mkApp2 (mkConst ``Option.some [0])
      (mkApp2 (mkConst ``Prod [0, 0]) AtomSep.SymExecImpl.bv64Type (mkConst ``MachineRegs)) someProd
    let hEval ←
      if !changed then
        let hPair ← mkCongrArg (mkApp3 (mkConst ``Prod.mk [0, 0])
          AtomSep.SymExecImpl.bv64Type (mkConst ``MachineRegs) expectedNextPc) hRbNorm0
        let hSome ← mkCongrArg (mkApp (mkConst ``Option.some [0])
          (mkApp2 (mkConst ``Prod [0, 0]) AtomSep.SymExecImpl.bv64Type (mkConst ``MachineRegs))) hPair
        mkExpectedTypeHint hSome (← mkEq evCall someEv)
      else
        let mut hCur := hRbNorm0
        for idx in [0 : 31] do
          let (_, hOpt) ← canonSpAddField spExpr f34[idx]!
          if let some hFld := hOpt then
            let curArr := f34'
            let beforeArr := (List.range 34).toArray.map fun j =>
              if j < idx then curArr[j]! else f34[j]!
            let lam := Expr.lam `x AtomSep.SymExecImpl.bv64Type
              (AtomSep.SymExecImpl.mkMachineRegsMk (beforeArr.set! idx (.bvar 0))
                (AtomSep.SymExecImpl.mkSimdRegsMk sv32)) .default
            hCur ← mkEqTrans hCur (← mkCongrArg lam hFld)
        let hPair ← mkCongrArg (mkApp3 (mkConst ``Prod.mk [0, 0])
          AtomSep.SymExecImpl.bv64Type (mkConst ``MachineRegs) expectedNextPc) hCur
        let hSome ← mkCongrArg (mkApp (mkConst ``Option.some [0])
          (mkApp2 (mkConst ``Prod [0, 0]) AtomSep.SymExecImpl.bv64Type (mkConst ``MachineRegs))) hPair
        mkExpectedTypeHint hSome (← mkEq evCall someEv)
    let offLit := mkNatLit curOff
    let off4Lit := mkNatLit (curOff + 4)
    let wLit := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit wU32.toNat)
    let hw ← LibsignalBinary.Proofs.Crypto.MlKem.SimdStep.mkFastWord32EqProof atomConst atomBytesExpr curOff wLit
    let hoffAl ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit 0))
      (← mkEq (← mkAppM ``HMod.hMod #[offLit, mkNatLit 4]) (mkNatLit 0))
    let hoffBnd ← mkDecideProof (← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[offLit, mkNatLit 4], segLenExpr])
    let hoff4 ← mkEqRefl off4Lit
    let nextPc := mkApp2 pcC.appFn!.appFn! baseExpr (AtomSep.SymExecImpl.mkBv64OfNat (curOff + 4))
    let nextPre := mkApp2 (mkConst ``AtomSep.sepConj) ctxExpr
      (mkApp2 (mkConst ``AtomSep.sepConj) (mkApp (mkConst ``regsOwn) rbNext) rTail)
    let nextMVar ← mkFreshExprSyntheticOpaqueMVar
      (mkApp4 (mkConst ``Reaches) onExit nextPc nextPre midPost) (← subGoal.getTag)
    let stepPrf := mkAppN (mkConst ``step_seg_pure)
      #[onExit, rTail, atomConst, plExpr, segLenExpr, offLit, off4Lit, wLit,
        instExpr, rbC, rbNext, midPost, hlenPrf, hnorelPrf, halPrf, hoffAl, hoffBnd, hoff4,
        hw, hDecLit, hEval, nextMVar]
    subGoal.assign stepPrf
    return some nextMVar.mvarId!

def tryFastSampleMemMVar? (subGoal0 : MVarId) (onExit midPost : Expr)
    (atomConst atomBytesExpr segLenExpr : Expr) (rawBytes : Array UInt8)
    (hlenPrf hnorelPrf halPrf hsp16Prf : Expr)
    (decCacheRef : IO.Ref (Std.HashMap UInt32 (Option (Expr × Expr))))
    (pc P : Expr) : MetaM (Option MVarId) := do
  let segLen := rawBytes.size
  let pcC := pc.cleanupAnnotations
  let pC := P.cleanupAnnotations
  unless pcC.isAppOfArity ``HAdd.hAdd 6 && pC.isAppOfArity ``AtomSep.sepConj 2 do return none
  let baseExpr := pcC.getArg! 4
  let some (64, curOff) := evalGroundBvAny? (pcC.getArg! 5) | return none
  let ctxExpr := pC.getArg! 0
  let rest1 := (pC.getArg! 1).cleanupAnnotations
  unless curOff + 4 ≤ segLen &&
         ctxExpr.cleanupAnnotations.isAppOfArity ``CodeAtomLoaded 2 &&
         ctxExpr.cleanupAnnotations.getArg! 0 == atomConst &&
         rest1.isAppOfArity ``AtomSep.sepConj 2 &&
         (rest1.getArg! 0).cleanupAnnotations.isAppOfArity ``regsOwn 1 do return none
  let plExpr := ctxExpr.cleanupAnnotations.getArg! 1
  let regsAtom := rest1.getArg! 0
  let rbC := regsAtom.cleanupAnnotations.getArg! 0 |>.cleanupAnnotations
  let rTail0 := rest1.getArg! 1
  unless rbC.isAppOfArity ``MachineRegs.mk 35 &&
         (rbC.getArg! 34).cleanupAnnotations.isAppOfArity ``AtomSep.SimdRegs.mk 32 do return none
  let (f34, sv32) := AtomSep.SymExecImpl.extractMachineRegsFields rbC
  let spExpr := f34[31]!
  let wU32 : UInt32 :=
    rawBytes[curOff]!.toUInt32 ||| (rawBytes[curOff + 1]!.toUInt32 <<< 8) |||
    (rawBytes[curOff + 2]!.toUInt32 <<< 16) ||| (rawBytes[curOff + 3]!.toUInt32 <<< 24)
  let some (instExpr, hDecLit) ← decodeCachedInstr? wU32 decCacheRef | return none
  let ic := instExpr.cleanupAnnotations
  subGoal0.withContext do
    let rbSpProj := mkApp (mkConst ``MachineRegs.sp) rbC
    let offLit := mkNatLit curOff
    let off4Lit := mkNatLit (curOff + 4)
    let wLit := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit wU32.toNat)
    let hw ← LibsignalBinary.Proofs.Crypto.MlKem.SimdStep.mkFastWord32EqProof atomConst atomBytesExpr curOff wLit
    let hoffAl ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit 0))
      (← mkEq (← mkAppM ``HMod.hMod #[offLit, mkNatLit 4]) (mkNatLit 0))
    let hoffBnd ← mkDecideProof (← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[offLit, mkNatLit 4], segLenExpr])
    let hoff4 ← mkEqRefl off4Lit
    let nextPc := mkApp2 pcC.appFn!.appFn! baseExpr (AtomSep.SymExecImpl.mkBv64OfNat (curOff + 4))
    let mkBvOff := AtomSep.SymExecImpl.mkBv64OfNat
    let fin0 ← mkAppOptM ``OfNat.ofNat #[mkApp (mkConst ``Fin) (mkNatLit 2), mkNatLit 0, none]
    let fin1 ← mkAppOptM ``OfNat.ofNat #[mkApp (mkConst ``Fin) (mkNatLit 2), mkNatLit 1, none]

    -- 1. ldp q1, q2, [sp, #imm] (16B slots)
    if ic.isAppOfArity ``Arm64.Instr.ldpSimd 4 &&
       (ic.getArg! 0).cleanupAnnotations.isConstOf ``Arm64.SimdMemSize.Q128 then
      let vt1 := ic.getArg! 1; let vt2 := ic.getArg! 2; let addr := ic.getArg! 3
      let some (_, vt1Idx) := evalGroundBvAny? vt1 | return none
      let some (_, vt2Idx) := evalGroundBvAny? vt2 | return none
      let ac := addr.cleanupAnnotations
      if ac.isAppOfArity ``Arm64.AddrMode.Offset 2 &&
         (ac.getArg! 0).cleanupAnnotations.isConstOf ``Arm64.Reg.sp then
        let immE := ac.getArg! 1
        let some (64, immNat) := evalGroundBvAny? immE | return none
        let imm16E := mkBvOff (immNat + 16)
        let tgt0 ← mkAppM ``HAdd.hAdd #[rbSpProj, immE]
        let tgt16 ← mkAppM ``HAdd.hAdd #[rbSpProj, imm16E]
        let (eR, hAssoc) ← rightAssocSep rTail0
        if let some (false, dq1, v1, slot1, r1, hP1) ← pullSpSized? 16 false spExpr tgt0 immNat eR then
          if let some (false, _, v2, _, r2, hP2) ← pullSpSized? 16 false spExpr tgt16 (immNat + 16) r1 then
            let himm16 ← mkExpectedTypeHint (← mkEqRefl imm16E)
              (← mkEq (← mkAppM ``HAdd.hAdd #[immE, mkBvOff 16]) imm16E)
            let hPull ← mkEqTrans hAssoc (← mkEqTrans hP1
              (← mkCongrArg (mkApp (mkConst ``AtomSep.sepConj) slot1) hP2))
            let sv' := (sv32.set! vt1Idx v1).set! vt2Idx v2
            let rbNext := AtomSep.SymExecImpl.mkMachineRegsMk f34 (AtomSep.SymExecImpl.mkSimdRegsMk sv')
            let lhsW := mkApp3 (mkConst ``MachineRegs.writeVReg128)
              (mkApp3 (mkConst ``MachineRegs.writeVReg128) rbC vt1 v1) vt2 v2
            let hrb' ← mkExpectedTypeHint (← mkEqRefl rbNext) (← mkEq lhsW rbNext)
            let sp0 ← mkAppM ``HAdd.hAdd #[spExpr, mkBvOff immNat]
            let sp16 ← mkAppM ``HAdd.hAdd #[spExpr, imm16E]
            let s1 := mkApp3 (mkConst ``AtomSep.ptsTo) sp0 dq1 (mkApp (mkConst ``Arm64.leBytes128) v1)
            let s2 := mkApp3 (mkConst ``AtomSep.ptsTo) sp16 dq1 (mkApp (mkConst ``Arm64.leBytes128) v2)
            let nextTail := mkApp2 (mkConst ``AtomSep.sepConj) s1 (mkApp2 (mkConst ``AtomSep.sepConj) s2 r2)
            let nextPre := mkApp2 (mkConst ``AtomSep.sepConj) ctxExpr
              (mkApp2 (mkConst ``AtomSep.sepConj) (mkApp (mkConst ``regsOwn) rbNext) nextTail)
            let nextMVar ← mkFreshExprSyntheticOpaqueMVar
              (mkApp4 (mkConst ``Reaches) onExit nextPc nextPre midPost) (← subGoal0.getTag)
            subGoal0.assign (mkAppN (mkConst ``step_seg_ldp128_sp)
              #[onExit, rTail0, r2, atomConst, plExpr, segLenExpr, offLit, off4Lit, wLit,
                vt1, vt2, immE, imm16E, dq1, v1, v2, rbC, rbNext, midPost,
                hlenPrf, hnorelPrf, halPrf, hoffAl, hoffBnd, hoff4, hw, hDecLit, hsp16Prf,
                himm16, hrb', hPull, nextMVar])
            return some nextMVar.mvarId!

    -- 2. stp q1, q2, [sp, #imm] (16B slots if present, else fall through to 4x8B)
    if ic.isAppOfArity ``Arm64.Instr.stpSimd 4 &&
       (ic.getArg! 0).cleanupAnnotations.isConstOf ``Arm64.SimdMemSize.Q128 then
      let vt1 := ic.getArg! 1; let vt2 := ic.getArg! 2; let addr := ic.getArg! 3
      let some (_, vt1Idx) := evalGroundBvAny? vt1 | return none
      let some (_, vt2Idx) := evalGroundBvAny? vt2 | return none
      let ac := addr.cleanupAnnotations
      if ac.isAppOfArity ``Arm64.AddrMode.Offset 2 &&
         (ac.getArg! 0).cleanupAnnotations.isConstOf ``Arm64.Reg.sp then
        let immE := ac.getArg! 1
        if let some (64, immNat) := evalGroundBvAny? immE then
          let imm16E := mkBvOff (immNat + 16)
          let tgt0 ← mkAppM ``HAdd.hAdd #[rbSpProj, immE]
          let tgt16 ← mkAppM ``HAdd.hAdd #[rbSpProj, imm16E]
          let (eR0, hA0) ← rightAssocSep rTail0
          if let some (isU1, _, old1, _, r1_0, hP1_0) ← pullSpSized? 16 true spExpr tgt0 immNat eR0 then
            let hPull1 ← mkEqTrans hA0 hP1_0
            let (sg1, rTail1, _) ← ensureUninitAtHead subGoal0 16 onExit pc ctxExpr regsAtom
              rTail0 tgt0 r1_0 isU1 old1 hPull1 midPost
            let (eR1, hA1) ← rightAssocSep rTail1
            if let some (isU2, _, old2, _, r2_0, hP2_0) ← pullSpSized? 16 true spExpr tgt16 (immNat + 16) eR1 then
              let hPull2 ← mkEqTrans hA1 hP2_0
              let (sg2, rTail2, _) ← ensureUninitAtHead sg1 16 onExit pc ctxExpr regsAtom
                rTail1 tgt16 r2_0 isU2 old2 hPull2 midPost
              let (eR2, hA2) ← rightAssocSep rTail2
              let some (true, _, _, uSlot0, rAfter0, hQ1) ← pullSpSized? 16 true spExpr tgt0 immNat eR2 | return none
              let some (true, _, _, _, rAfter, hQ2) ← pullSpSized? 16 true spExpr tgt16 (immNat + 16) rAfter0 | return none
              let himm16 ← mkExpectedTypeHint (← mkEqRefl imm16E)
                (← mkEq (← mkAppM ``HAdd.hAdd #[immE, mkBvOff 16]) imm16E)
              let hPull ← mkEqTrans hA2 (← mkEqTrans hQ1
                (← mkCongrArg (mkApp (mkConst ``AtomSep.sepConj) uSlot0) hQ2))
              let v1 := sv32[vt1Idx]!; let v2 := sv32[vt2Idx]!
              let hv1 ← mkExpectedTypeHint (← mkEqRefl v1) (← mkEq (mkApp2 (mkConst ``MachineRegs.readVReg128) rbC vt1) v1)
              let hv2 ← mkExpectedTypeHint (← mkEqRefl v2) (← mkEq (mkApp2 (mkConst ``MachineRegs.readVReg128) rbC vt2) v2)
              let sp0 ← mkAppM ``HAdd.hAdd #[spExpr, mkBvOff immNat]
              let sp16 ← mkAppM ``HAdd.hAdd #[spExpr, imm16E]
              let s1 := mkApp3 (mkConst ``AtomSep.ptsTo) sp0 (mkConst ``Dfrac.full) (mkApp (mkConst ``Arm64.leBytes128) v1)
              let s2 := mkApp3 (mkConst ``AtomSep.ptsTo) sp16 (mkConst ``Dfrac.full) (mkApp (mkConst ``Arm64.leBytes128) v2)
              let nextTail := mkApp2 (mkConst ``AtomSep.sepConj) s1 (mkApp2 (mkConst ``AtomSep.sepConj) s2 rAfter)
              let nextPre := mkApp2 (mkConst ``AtomSep.sepConj) ctxExpr
                (mkApp2 (mkConst ``AtomSep.sepConj) regsAtom nextTail)
              let nextMVar ← mkFreshExprSyntheticOpaqueMVar
                (mkApp4 (mkConst ``Reaches) onExit nextPc nextPre midPost) (← sg2.getTag)
              sg2.assign (mkAppN (mkConst ``step_seg_stp128_uninit_sp)
                #[onExit, rTail2, rAfter, atomConst, plExpr, segLenExpr, offLit, off4Lit, wLit,
                  vt1, vt2, immE, imm16E, v1, v2, rbC, midPost,
                  hlenPrf, hnorelPrf, halPrf, hoffAl, hoffBnd, hoff4, hw, hDecLit, hsp16Prf,
                  himm16, hv1, hv2, hPull, nextMVar])
              return some nextMVar.mvarId!

      -- 2b. stp q1, q2, [sp/xBase, #imm] onto 4 x 8B uninit slots
      if let some off0Nat := resolveAddrSpOff? spExpr f34 addr then
        let off0E := mkBvOff off0Nat
        let off8E := mkBvOff (off0Nat + 8)
        let off16E := mkBvOff (off0Nat + 16)
        let off24E := mkBvOff (off0Nat + 24)
        let t0 ← mkAppM ``HAdd.hAdd #[rbSpProj, off0E]
        let t8 ← mkAppM ``HAdd.hAdd #[rbSpProj, off8E]
        let t16 ← mkAppM ``HAdd.hAdd #[rbSpProj, off16E]
        let t24 ← mkAppM ``HAdd.hAdd #[rbSpProj, off24E]
        let (eR, hAssoc) ← rightAssocSep rTail0
        if let some (true, _, _, u0, rA0, hQ0) ← pullSpSized? 8 true spExpr t0 off0Nat eR then
          if let some (true, _, _, u8, rA8, hQ8) ← pullSpSized? 8 true spExpr t8 (off0Nat + 8) rA0 then
            if let some (true, _, _, u16, rA16, hQ16) ← pullSpSized? 8 true spExpr t16 (off0Nat + 16) rA8 then
              if let some (true, _, _, _, rAfter, hQ24) ← pullSpSized? 8 true spExpr t24 (off0Nat + 24) rA16 then
                let eaRhs ← mkAppOptM ``Prod.mk #[none, none, t0,
                  ← mkAppOptM ``Option.none #[mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Arm64.Reg) AtomSep.SymExecImpl.bv64Type]]
                let hea ← mkExpectedTypeHint (← mkEqRefl eaRhs)
                  (← mkEq (mkApp2 (mkConst ``AtomSep.evalAddrModePure) rbC addr) eaRhs)
                let hoff8 ← mkExpectedTypeHint (← mkEqRefl off8E) (← mkEq (← mkAppM ``HAdd.hAdd #[off0E, mkBvOff 8]) off8E)
                let hoff16 ← mkExpectedTypeHint (← mkEqRefl off16E) (← mkEq (← mkAppM ``HAdd.hAdd #[off0E, mkBvOff 16]) off16E)
                let hoff24 ← mkExpectedTypeHint (← mkEqRefl off24E) (← mkEq (← mkAppM ``HAdd.hAdd #[off0E, mkBvOff 24]) off24E)
                let c2 ← mkCongrArg (mkApp (mkConst ``AtomSep.sepConj) u16) hQ24
                let c1 ← mkCongrArg (mkApp (mkConst ``AtomSep.sepConj) u8) (← mkEqTrans hQ16 c2)
                let c0 ← mkCongrArg (mkApp (mkConst ``AtomSep.sepConj) u0) (← mkEqTrans hQ8 c1)
                let hPull ← mkEqTrans hAssoc (← mkEqTrans hQ0 c0)
                let v1 := sv32[vt1Idx]!; let v2 := sv32[vt2Idx]!
                let hv1 ← mkExpectedTypeHint (← mkEqRefl v1) (← mkEq (mkApp2 (mkConst ``MachineRegs.readVReg128) rbC vt1) v1)
                let hv2 ← mkExpectedTypeHint (← mkEqRefl v2) (← mkEq (mkApp2 (mkConst ``MachineRegs.readVReg128) rbC vt2) v2)
                let mkSlot8 (offN : Nat) (vE finE : Expr) : MetaM Expr := do
                  let aE ← mkAppM ``HAdd.hAdd #[spExpr, mkBvOff offN]
                  return mkApp3 (mkConst ``AtomSep.ptsTo) aE (mkConst ``Dfrac.full)
                    (mkApp (mkConst ``Arm64.leBytes64) (mkApp2 (mkConst ``lane64) vE finE))
                let s0 ← mkSlot8 off0Nat v1 fin0
                let s8 ← mkSlot8 (off0Nat + 8) v1 fin1
                let s16 ← mkSlot8 (off0Nat + 16) v2 fin0
                let s24 ← mkSlot8 (off0Nat + 24) v2 fin1
                let nextTail := mkApp2 (mkConst ``AtomSep.sepConj) s0
                  (mkApp2 (mkConst ``AtomSep.sepConj) s8
                    (mkApp2 (mkConst ``AtomSep.sepConj) s16 (mkApp2 (mkConst ``AtomSep.sepConj) s24 rAfter)))
                let nextPre := mkApp2 (mkConst ``AtomSep.sepConj) ctxExpr
                  (mkApp2 (mkConst ``AtomSep.sepConj) regsAtom nextTail)
                let nextMVar ← mkFreshExprSyntheticOpaqueMVar
                  (mkApp4 (mkConst ``Reaches) onExit nextPc nextPre midPost) (← subGoal0.getTag)
                subGoal0.assign (mkAppN (mkConst ``step_seg_stpq_uninit8_addr)
                  #[onExit, rTail0, rAfter, atomConst, plExpr, segLenExpr, offLit, off4Lit, wLit,
                    vt1, vt2, addr, off0E, off8E, off16E, off24E, v1, v2, rbC, midPost,
                    hlenPrf, hnorelPrf, halPrf, hoffAl, hoffBnd, hoff4, hw, hDecLit, hsp16Prf,
                    hea, hoff8, hoff16, hoff24, hv1, hv2, hPull, nextMVar])
                return some nextMVar.mvarId!

    -- 3. str q / stur q onto 2 x 8B uninit slots
    if ic.isAppOfArity ``Arm64.Instr.strSimd 3 &&
       (ic.getArg! 0).cleanupAnnotations.isConstOf ``Arm64.SimdMemSize.Q128 then
      let vt := ic.getArg! 1; let addr := ic.getArg! 2
      let some (_, vtIdx) := evalGroundBvAny? vt | return none
      if let some off0Nat := resolveAddrSpOff? spExpr f34 addr then
        let off0E := mkBvOff off0Nat; let off8E := mkBvOff (off0Nat + 8)
        let t0 ← mkAppM ``HAdd.hAdd #[rbSpProj, off0E]
        let t8 ← mkAppM ``HAdd.hAdd #[rbSpProj, off8E]
        let (eR, hAssoc) ← rightAssocSep rTail0
        if let some (true, _, _, u0, rA0, hQ0) ← pullSpSized? 8 true spExpr t0 off0Nat eR then
          if let some (true, _, _, _, rAfter, hQ8) ← pullSpSized? 8 true spExpr t8 (off0Nat + 8) rA0 then
            let eaRhs ← mkAppOptM ``Prod.mk #[none, none, t0,
              ← mkAppOptM ``Option.none #[mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Arm64.Reg) AtomSep.SymExecImpl.bv64Type]]
            let hea ← mkExpectedTypeHint (← mkEqRefl eaRhs)
              (← mkEq (mkApp2 (mkConst ``AtomSep.evalAddrModePure) rbC addr) eaRhs)
            let hoff8 ← mkExpectedTypeHint (← mkEqRefl off8E) (← mkEq (← mkAppM ``HAdd.hAdd #[off0E, mkBvOff 8]) off8E)
            let hPull ← mkEqTrans hAssoc (← mkEqTrans hQ0 (← mkCongrArg (mkApp (mkConst ``AtomSep.sepConj) u0) hQ8))
            let val := sv32[vtIdx]!
            let hval ← mkExpectedTypeHint (← mkEqRefl val) (← mkEq (mkApp2 (mkConst ``MachineRegs.readVReg128) rbC vt) val)
            let sp0 ← mkAppM ``HAdd.hAdd #[spExpr, off0E]
            let sp8 ← mkAppM ``HAdd.hAdd #[spExpr, off8E]
            let s0 := mkApp3 (mkConst ``AtomSep.ptsTo) sp0 (mkConst ``Dfrac.full)
              (mkApp (mkConst ``Arm64.leBytes64) (mkApp2 (mkConst ``lane64) val fin0))
            let s8 := mkApp3 (mkConst ``AtomSep.ptsTo) sp8 (mkConst ``Dfrac.full)
              (mkApp (mkConst ``Arm64.leBytes64) (mkApp2 (mkConst ``lane64) val fin1))
            let nextTail := mkApp2 (mkConst ``AtomSep.sepConj) s0 (mkApp2 (mkConst ``AtomSep.sepConj) s8 rAfter)
            let nextPre := mkApp2 (mkConst ``AtomSep.sepConj) ctxExpr
              (mkApp2 (mkConst ``AtomSep.sepConj) regsAtom nextTail)
            let nextMVar ← mkFreshExprSyntheticOpaqueMVar
              (mkApp4 (mkConst ``Reaches) onExit nextPc nextPre midPost) (← subGoal0.getTag)
            subGoal0.assign (mkAppN (mkConst ``step_seg_strq_uninit8_addr)
              #[onExit, rTail0, rAfter, atomConst, plExpr, segLenExpr, offLit, off4Lit, wLit,
                vt, addr, off0E, off8E, val, rbC, midPost,
                hlenPrf, hnorelPrf, halPrf, hoffAl, hoffBnd, hoff4, hw, hDecLit, hsp16Prf,
                hea, hoff8, hval, hPull, nextMVar])
            return some nextMVar.mvarId!

    -- 4. str d, [sp, #imm] (8B slot)
    if ic.isAppOfArity ``Arm64.Instr.strSimd 3 &&
       (ic.getArg! 0).cleanupAnnotations.isConstOf ``Arm64.SimdMemSize.D64 then
      let vt := ic.getArg! 1; let addr := ic.getArg! 2
      let some (_, vtIdx) := evalGroundBvAny? vt | return none
      let ac := addr.cleanupAnnotations
      if ac.isAppOfArity ``Arm64.AddrMode.Offset 2 &&
         (ac.getArg! 0).cleanupAnnotations.isConstOf ``Arm64.Reg.sp then
        let immE := ac.getArg! 1
        let some (64, immNat) := evalGroundBvAny? immE | return none
        let tgt ← mkAppM ``HAdd.hAdd #[rbSpProj, immE]
        let (eR0, hA0) ← rightAssocSep rTail0
        if let some (isU, _, oldV, _, rAfter0, hP0) ← pullSpSized? 8 true spExpr tgt immNat eR0 then
          let hPull0 ← mkEqTrans hA0 hP0
          let (sg1, rTail1, hPull) ← ensureUninitAtHead subGoal0 8 onExit pc ctxExpr regsAtom
            rTail0 tgt rAfter0 isU oldV hPull0 midPost
          let val := sv32[vtIdx]!
          let hval ← mkExpectedTypeHint (← mkEqRefl val) (← mkEq (mkApp2 (mkConst ``MachineRegs.readVReg128) rbC vt) val)
          let spA ← mkAppM ``HAdd.hAdd #[spExpr, mkBvOff immNat]
          let newSlot := mkApp3 (mkConst ``AtomSep.ptsTo) spA (mkConst ``Dfrac.full)
            (mkApp (mkConst ``Arm64.leBytes64) (mkApp2 (mkConst ``lane64) val fin0))
          let nextTail := mkApp2 (mkConst ``AtomSep.sepConj) newSlot rAfter0
          let nextPre := mkApp2 (mkConst ``AtomSep.sepConj) ctxExpr
            (mkApp2 (mkConst ``AtomSep.sepConj) regsAtom nextTail)
          let nextMVar ← mkFreshExprSyntheticOpaqueMVar
            (mkApp4 (mkConst ``Reaches) onExit nextPc nextPre midPost) (← sg1.getTag)
          sg1.assign (mkAppN (mkConst ``step_seg_strd_uninit8_sp)
            #[onExit, rTail1, rAfter0, atomConst, plExpr, segLenExpr, offLit, off4Lit, wLit,
              vt, immE, val, rbC, midPost,
              hlenPrf, hnorelPrf, halPrf, hoffAl, hoffBnd, hoff4, hw, hDecLit, hsp16Prf,
              hval, hPull, nextMVar])
          return some nextMVar.mvarId!

    -- 5. ldr x, [sp, #imm] (8B slot)
    if ic.isAppOfArity ``Arm64.Instr.ldr 5 &&
       (ic.getArg! 0).cleanupAnnotations.isConstOf ``Arm64.RegWidth.W64 &&
       (ic.getArg! 1).cleanupAnnotations.isConstOf ``Arm64.MemWidth.X64 &&
       (ic.getArg! 2).cleanupAnnotations.isConstOf ``Bool.false then
      let rt := ic.getArg! 3; let addr := ic.getArg! 4
      let rc := rt.cleanupAnnotations
      let ac := addr.cleanupAnnotations
      if rc.isAppOfArity ``Arm64.Reg.gpr 1 &&
         ac.isAppOfArity ``Arm64.AddrMode.Offset 2 &&
         (ac.getArg! 0).cleanupAnnotations.isConstOf ``Arm64.Reg.sp then
        let some (_, rtIdx) := evalGroundBvAny? (rc.getArg! 0) | return none
        let immE := ac.getArg! 1
        let some (64, immNat) := evalGroundBvAny? immE | return none
        let tgt ← mkAppM ``HAdd.hAdd #[rbSpProj, immE]
        let (eR, hAssoc) ← rightAssocSep rTail0
        if let some (false, dq, val, _, rAfter, hP) ← pullSpSized? 8 false spExpr tgt immNat eR then
          let hPull ← mkEqTrans hAssoc hP
          let rbNext := mkRbGHelper rbC f34 sv32 rtIdx val
          let hrb' ← mkExpectedTypeHint (← mkEqRefl rbNext)
            (← mkEq (mkApp4 (mkConst ``MachineRegs.writeReg) rbC (mkConst ``Arm64.RegWidth.W64) rt val) rbNext)
          let spA ← mkAppM ``HAdd.hAdd #[spExpr, mkBvOff immNat]
          let newSlot := mkApp3 (mkConst ``AtomSep.ptsTo) spA dq (mkApp (mkConst ``Arm64.leBytes64) val)
          let nextTail := mkApp2 (mkConst ``AtomSep.sepConj) newSlot rAfter
          let nextPre := mkApp2 (mkConst ``AtomSep.sepConj) ctxExpr
            (mkApp2 (mkConst ``AtomSep.sepConj) (mkApp (mkConst ``regsOwn) rbNext) nextTail)
          let nextMVar ← mkFreshExprSyntheticOpaqueMVar
            (mkApp4 (mkConst ``Reaches) onExit nextPc nextPre midPost) (← subGoal0.getTag)
          subGoal0.assign (mkAppN (mkConst ``step_seg_ldrx_sp)
            #[onExit, rTail0, rAfter, atomConst, plExpr, segLenExpr, offLit, off4Lit, wLit,
              rt, immE, dq, val, rbC, rbNext, midPost,
              hlenPrf, hnorelPrf, halPrf, hoffAl, hoffBnd, hoff4, hw, hDecLit, hsp16Prf,
              hrb', hPull, nextMVar])
          return some nextMVar.mvarId!

    -- 6. str x / xzr, [sp, #imm] (8B slot)
    if ic.isAppOfArity ``Arm64.Instr.str 3 &&
       (ic.getArg! 0).cleanupAnnotations.isConstOf ``Arm64.MemWidth.X64 then
      let rt := ic.getArg! 1; let addr := ic.getArg! 2
      let rc := rt.cleanupAnnotations; let ac := addr.cleanupAnnotations
      if ac.isAppOfArity ``Arm64.AddrMode.Offset 2 &&
         (ac.getArg! 0).cleanupAnnotations.isConstOf ``Arm64.Reg.sp then
        let immE := ac.getArg! 1
        let some (64, immNat) := evalGroundBvAny? immE | return none
        let valOpt : Option Expr :=
          if rc.isConstOf ``Arm64.Reg.xzr then some (mkBvOff 0)
          else if rc.isAppOfArity ``Arm64.Reg.gpr 1 then
            match evalGroundBvAny? (rc.getArg! 0) with
            | some (_, rIdx) => if rIdx < 31 then some f34[rIdx]! else none
            | none => none
          else none
        if let some val := valOpt then
          let tgt ← mkAppM ``HAdd.hAdd #[rbSpProj, immE]
          let (eR0, hA0) ← rightAssocSep rTail0
          if let some (isU, _, oldV, _, rAfter0, hP0) ← pullSpSized? 8 true spExpr tgt immNat eR0 then
            let hPull0 ← mkEqTrans hA0 hP0
            let (sg1, rTail1, hPull) ← ensureUninitAtHead subGoal0 8 onExit pc ctxExpr regsAtom
              rTail0 tgt rAfter0 isU oldV hPull0 midPost
            let hval ← mkExpectedTypeHint (← mkEqRefl val) (← mkEq (mkApp2 (mkConst ``MachineRegs.readReg64) rbC rt) val)
            let spA ← mkAppM ``HAdd.hAdd #[spExpr, mkBvOff immNat]
            let newSlot := mkApp3 (mkConst ``AtomSep.ptsTo) spA (mkConst ``Dfrac.full)
              (mkApp (mkConst ``Arm64.leBytes64) val)
            let nextTail := mkApp2 (mkConst ``AtomSep.sepConj) newSlot rAfter0
            let nextPre := mkApp2 (mkConst ``AtomSep.sepConj) ctxExpr
              (mkApp2 (mkConst ``AtomSep.sepConj) regsAtom nextTail)
            let nextMVar ← mkFreshExprSyntheticOpaqueMVar
              (mkApp4 (mkConst ``Reaches) onExit nextPc nextPre midPost) (← sg1.getTag)
            sg1.assign (mkAppN (mkConst ``step_seg_strx_uninit8_sp)
              #[onExit, rTail1, rAfter0, atomConst, plExpr, segLenExpr, offLit, off4Lit, wLit,
                rt, immE, val, rbC, midPost,
                hlenPrf, hnorelPrf, halPrf, hoffAl, hoffBnd, hoff4, hw, hDecLit, hsp16Prf,
                hval, hPull, nextMVar])
            return some nextMVar.mvarId!

    return none

def runSampleSegChunk (mvarId0 : MVarId) (atomConst atomBytesExpr segLenExpr : Expr)
    (rawBytes : Array UInt8) (hlenPrf hnorelPrf halPrf hsp16Prf : Expr)
    (decCacheRef : IO.Ref (Std.HashMap UInt32 (Option (Expr × Expr))))
    (spDecCacheRef : IO.Ref (Std.HashMap UInt32 (Option (Bool × Expr × Nat × Nat × Expr × Expr))))
    (stopOff maxSteps : Nat) : MetaM (MVarId × Nat × Bool) := do
  let curGoal ← canonKeccakGoal mvarId0 atomConst
  curGoal.withContext do
    let goalTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
    unless goalTy.isAppOfArity ``Reaches 4 do
      throwError "sym_sample_seg: expected `Reaches` goal"
    let onExit := goalTy.getArg! 0
    let pc0 := goalTy.getArg! 1
    let P0 := goalTy.getArg! 2
    let post := goalTy.getArg! 3
    if let some (_, _, off0, _) ← AtomSep.SymExecImpl.parseAtomPc? pc0 then
      if off0 == stopOff then return (curGoal, 0, true)
    let mPcNext ← mkFreshExprMVar AtomSep.SymExecImpl.bv64Type
    let mPNext ← mkFreshExprMVar (mkConst ``SepProp)
    let midPost := Expr.lam `pc' AtomSep.SymExecImpl.bv64Type
      (mkApp2 (mkConst ``AtomSep.sepConj)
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
      if let some nextSub ← tryFastPureMVar? subGoal onExit midPost atomConst atomBytesExpr segLenExpr
            rawBytes hlenPrf hnorelPrf halPrf decCacheRef pc P then
        subGoal := nextSub
      else if let some nextSub ← tryFastGprPureMVar? subGoal onExit midPost atomConst atomBytesExpr segLenExpr
            rawBytes hlenPrf hnorelPrf halPrf decCacheRef pc P then
        subGoal := nextSub
      else if let some nextSub ← tryFastLdrStrSpMVar? subGoal onExit midPost atomConst atomBytesExpr segLenExpr
            rawBytes hlenPrf hnorelPrf halPrf hsp16Prf spDecCacheRef pc P then
        subGoal := nextSub
      else if let some nextSub ← tryFastSampleMemMVar? subGoal onExit midPost atomConst atomBytesExpr segLenExpr
            rawBytes hlenPrf hnorelPrf halPrf hsp16Prf decCacheRef pc P then
        subGoal := nextSub
      else
        subGoal ← stepSingleMlkemInstr subGoal
        subGoal ← canonKeccakGoal subGoal atomConst
      stepsDone := stepsDone + 1
    subGoal ← AtomSep.SymExecImpl.finishStepCont subGoal (AtomSep.SymExecImpl.mkBv64OfNat 0) 0
      (normPcAndRegs := false) (reassocPre := true)
    subGoal ← canonKeccakGoal subGoal atomConst
    let (pcEnd, PEnd, endHit) ← subGoal.withContext do
      let endTy := (← instantiateMVars (← subGoal.getType)).cleanupAnnotations
      let pcE := endTy.getArg! 1
      let pE := endTy.getArg! 2
      let hit ← match ← AtomSep.SymExecImpl.parseAtomPc? pcE with
        | some (_, _, curOffCheck, _) => Pure.pure (curOffCheck == stopOff)
        | none => Pure.pure false
      unless (← isDefEq mPcNext pcE) && (← isDefEq mPNext pE) do
        throwError "sym_sample_seg: failed unifying chunk boundary state"
      subGoal.assign (mkApp3 (mkConst ``Reaches.refl) onExit pcE pE)
      Pure.pure (← instantiateMVars pcE, ← instantiateMVars pE, hit)
    if endHit then reachedStop := true
    let chunkPrf ← instantiateMVars mChunk
    let chunkTy ← instantiateMVars rawChunkTy
    let mNext ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Reaches) onExit pcEnd PEnd post)
    let cutBody := mkAppN (mkConst ``AtomSep.Reaches.cut_at) #[onExit, pc0, pcEnd, P0, PEnd, post, .bvar 0, mNext]
    curGoal.assign (mkApp (Expr.lam `_hChunk chunkTy cutBody .default) chunkPrf)
    return (← latchSegRegsAndFpsr mNext.mvarId!, stepsDone, reachedStop)

private def decodeSpQ128OpcodeFast? (wU32 : UInt32) :
    MetaM (Option (Bool × Expr × Nat × Nat × Expr × Expr)) := do
  let masked := wU32 &&& 0xffc003e0
  let isLdr := masked == 0x3dc003e0
  let isStr := masked == 0x3d8003e0
  unless isLdr || isStr do return none
  let vtIdx := (wU32 &&& 0x1f).toNat
  let immNat := (((wU32 >>> 10) &&& 0xfff).toNat) * 16
  let wLit := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit wU32.toNat)
  let vtCanon := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 5) (mkNatLit vtIdx)
  let immCanon := AtomSep.SymExecImpl.mkBv64OfNat immNat
  let addrCanon := mkApp2 (mkConst ``Arm64.AddrMode.Offset) (mkConst ``Arm64.Reg.sp) immCanon
  let ieCanon := mkApp3
    (mkConst (if isLdr then ``Arm64.Instr.ldrSimd else ``Arm64.Instr.strSimd))
    (mkConst ``Arm64.SimdMemSize.Q128) vtCanon addrCanon
  let hDecLit ← LibsignalBinary.Proofs.Crypto.MlKem.SimdStep.mkFastDecodeProofOrRefl wU32 wLit ieCanon
  return some (isLdr, vtCanon, vtIdx, immNat, immCanon, hDecLit)

private def preseedSampleWordCaches (rawBytes : Array UInt8)
    (decCacheRef : IO.Ref (Std.HashMap UInt32 (Option (Expr × Expr))))
    (spDecCacheRef : IO.Ref (Std.HashMap UInt32 (Option (Bool × Expr × Nat × Nat × Expr × Expr)))) :
    MetaM Unit := do
  let nWords := rawBytes.size / 4
  for k in [0 : nWords] do
    let off := 4 * k
    let wU32 : UInt32 :=
      rawBytes[off]!.toUInt32 ||| (rawBytes[off + 1]!.toUInt32 <<< 8) |||
      (rawBytes[off + 2]!.toUInt32 <<< 16) ||| (rawBytes[off + 3]!.toUInt32 <<< 24)
    if (← spDecCacheRef.get)[wU32]?.isNone then
      if let some spEntry ← decodeSpQ128OpcodeFast? wU32 then
        spDecCacheRef.modify (·.insert wU32 (some spEntry))
    let _ ← decodeCachedInstr? wU32 decCacheRef

def symSampleSegCore (mvarId0 : MVarId) (atomNm : Name)
    (hlenPrf hnorelPrf halPrf hsp16Prf : Expr) (stopOff : Nat)
    (chunkSize : Nat := 64) : MetaM MVarId :=
  AtomSep.SymExecImpl.withStepperRecDepth <| AtomSep.SymExecImpl.withDeepSliceMode do
    let (atomConst, rawBytes) ← extractAtomBytesClean atomNm
    let segLenExpr := mkNatLit rawBytes.size
    let atomBytesExpr := mkApp (mkConst ``AtomSep.ObjLink.CodeAtom.bytes) atomConst
    let decCacheRef ← IO.mkRef ({} : Std.HashMap UInt32 (Option (Expr × Expr)))
    let spDecCacheRef ← IO.mkRef ({} : Std.HashMap UInt32 (Option (Bool × Expr × Nat × Nat × Expr × Expr)))
    preseedSampleWordCaches rawBytes decCacheRef spDecCacheRef
    let mut curGoal ← AtomSep.SymExecImpl.normGoalRegsInPlace mvarId0 (etaBareFVar := false)
    for _ in [0 : 128] do
      let (nextGoal, stepsInChunk, reachedStop) ←
        runSampleSegChunk curGoal atomConst atomBytesExpr segLenExpr rawBytes
          hlenPrf hnorelPrf halPrf hsp16Prf decCacheRef spDecCacheRef stopOff chunkSize
      curGoal := nextGoal
      if reachedStop || stepsInChunk == 0 then break
    return curGoal

elab "sym_sample_seg" ppSpace atomId:ident ppSpace hlenId:ident ppSpace hnorelId:ident
    ppSpace halId:ident ppSpace hsp16Id:ident ppSpace "to" ppSpace stopStx:num : tactic =>
  withMainContext do
    let hlen := mkConst (← resolveGlobalConstNoOverload hlenId)
    let hnorel := mkConst (← resolveGlobalConstNoOverload hnorelId)
    let hal := mkConst (← resolveGlobalConstNoOverload halId)
    let hsp16 ← elabTerm hsp16Id none
    replaceMainGoal [← symSampleSegCore (← getMainGoal) (← resolveGlobalConstNoOverload atomId)
      hlen hnorel hal hsp16 stopStx.getNat]

end LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep
