/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step -- proof-setup: allow-public-import
public meta import Lean
public meta import ProofLib
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNttBase -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdShifts
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdPerm
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNttBase
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta

/-!
# `encapsulate1_serialized` Phase 4c: Unrolled Stages 3–7 NEON `InvNTT` (`Encaps1InvNtt37`)

Steps the `1,392`-instruction unrolled 5-stage NEON `InvNTT` block (`+0x60e8 .. +0x76a8`) across
8 relocation-free sub-atoms (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 262144

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37

open Lean Meta Elab Tactic
open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open Carbon (MachineRegs SepProp Reaches regsOwn ptsTo ptsToUninit)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open Carbon.SymExecImpl (
  parseAtomPc? evalClosedBitVecNat? mkCheckedDecideProof? proveCheckMemSPAligned
  proveSpMod16Zero? mkBv64OfNat applyStepLemma normGoalRegsInPlace bv64Type
  withStepperRecDepth withDeepSliceMode fmtHexOff
)
open CryptoGames.MLKEM (Poly16 neonInvNttStage16 neonInvNttMontgomery16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16 PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdMul8h simdMla8h simdSqdmulh8h simdSshr8h
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs sqdmulhSatFlags
  evalPure_simdAdd8h evalPure_simdSub8h evalPure_simdMla8h evalPure_simdMul8h
  evalPure_simdSqdmulh8h evalPure_simdMov16b evalPure_simdOrr16b
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdPerm (
  isModImmConstOpc modImmConst128 evalPure_simdModImm_const
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs (
  encapsulate1SerializedAtom Encaps1LoadedCtx ctx_ser polySlots128 vecSlotsFrom
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttPure (
  st0 stOut polyVec128_eq_st0 stOut_eq_inv_polyVec128
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNttBase (
  step_atom_ldpQ128_two16 step_atom_stpQ128_two16
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step (
  with_sub_front drop_sub_front pull_uninit4 parseClosedNat37? foldGoalInvNtt
  FastNttAtomFacts buildFastNttAtomFacts? mkHa2Proof? pc_step4
  evalPure_simdSshr8h_1 evalPure_simdSshr8h_11 evalPure_movz32_0 evalPure_mov64_xzr
)

export LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step (bind_regs2)

/-! ## 1. Zero-`SepTacImpl` Direct Stepper (`invntt37_chunk_steps`) -/

private meta def bv128Type37 : Expr := mkApp (mkConst ``BitVec) (mkNatLit 128)

private meta def parseSlotBaseOff? (e : Expr) : Option (Expr × Nat) :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``HAdd.hAdd 6 then
    let (b, rhs) := ((ec.getArg! 4).cleanupAnnotations, (ec.getArg! 5).cleanupAnnotations)
    let off? :=
      if rhs.isAppOfArity ``BitVec.ofNat 2 && parseClosedNat37? (rhs.getArg! 0) == some 64 then
        parseClosedNat37? (rhs.getArg! 1)
      else if rhs.isAppOfArity ``OfNat.ofNat 3 then parseClosedNat37? (rhs.getArg! 1) else none
    off?.map ((b, ·))
  else none

private meta def fastSpAligned37 (instExpr baseReg rbExpr : Expr) : MetaM Expr := do
  if !baseReg.cleanupAnnotations.isConstOf ``Arm64.Reg.sp then
    return ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
      (mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool)
        (mkApp2 (mkConst ``Carbon.checkMemSPAligned) instExpr rbExpr) (mkConst ``Bool.true))
  let rbC := rbExpr.cleanupAnnotations
  if rbC.isAppOfArity ``Carbon.MachineRegs.mk 35 then
    if let some hMod16 ← proveSpMod16Zero? (rbC.getArg! 31) then
      return ← mkExpectedTypeHint (mkApp2 (mkConst ``Carbon.spAligned_of_mod16) rbExpr hMod16)
        (← mkEq (mkApp2 (mkConst ``Carbon.checkMemSPAligned) instExpr rbExpr) (mkConst ``Bool.true))
  proveCheckMemSPAligned instExpr rbExpr

private meta def regToExpr37 : Arm64.Reg → Expr
  | .gpr r => mkApp (mkConst ``Arm64.Reg.gpr) (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 5) (mkNatLit r.toNat))
  | .sp => mkConst ``Arm64.Reg.sp
  | .xzr => mkConst ``Arm64.Reg.xzr

private meta def gprIdx37? : Arm64.Reg → Option Nat
  | .gpr r => if r.toNat < 31 then some r.toNat else none
  | .sp => some 31
  | .xzr => none

private meta def mkClosedDecide37 (dCache : IO.Ref (ExprMap Expr)) (prop : Expr) : MetaM Expr := do
  if let some h := (← dCache.get)[prop]? then return h
  let some h ← mkCheckedDecideProof? prop | throwError "invntt37: decide failed on {prop}"
  dCache.modify (·.insert prop h); return h

private meta partial def pullOneRight37 (xs : Array Expr) (origChain : Expr) (idx : Nat) :
    Expr × Expr × Array Expr :=
  if idx == 0 || xs.size <= 1 then
    (origChain, mkApp (mkConst ``Carbon.Entails.refl) origChain, xs)
  else if idx == 1 && xs.size == 2 then
    let (a, b) := (xs[0]!, xs[1]!)
    (mkApp2 (mkConst ``Carbon.sepConj) b a,
     mkApp2 (mkConst ``Encaps1SampleBase.sep_swap_pair) a b, #[b, a])
  else if idx == 1 then
    let (a, b, rXs) := (xs[0]!, xs[1]!, xs.extract 2 xs.size)
    let r := Encaps1SampleMeta.mkSepChainI rXs
    (mkApp2 (mkConst ``Carbon.sepConj) b (mkApp2 (mkConst ``Carbon.sepConj) a r),
     mkApp3 (mkConst ``Encaps1SampleBase.sep_swap_head) a b r, #[b, a] ++ rXs)
  else
    let head := xs[0]!; let tail := xs.extract 1 xs.size
    let tailChain := origChain.cleanupAnnotations.getArg! 1
    let (pulledTail, hTail, newTail) := pullOneRight37 tail tailChain (idx - 1)
    let b := pulledTail.getArg! 0; let remTail := pulledTail.getArg! 1
    let mid := mkApp2 (mkConst ``Carbon.sepConj) head pulledTail
    let out := mkApp2 (mkConst ``Carbon.sepConj) b (mkApp2 (mkConst ``Carbon.sepConj) head remTail)
    let h1 := mkAppN (mkConst ``Carbon.sepConj_mono_right) #[head, tailChain, pulledTail, hTail]
    let h2 := mkApp3 (mkConst ``Encaps1SampleBase.sep_swap_head) head b remTail
    (out, mkAppN (mkConst ``Carbon.Entails.trans) #[origChain, mid, out, h1, h2],
     #[b, head] ++ newTail.extract 1 newTail.size)

private meta def fastFinishRb37 (contGoal : MVarId) (baseExpr : Expr) (curOff : Nat)
    (rbNorm : Expr) : MetaM MVarId :=
  contGoal.withContext do
    let gTy := (← instantiateMVars (← contGoal.getType)).cleanupAnnotations
    let (onExit, pcRaw, preR, post) := (gTy.getArg! 0, gTy.getArg! 1, (gTy.getArg! 2).cleanupAnnotations, gTy.getArg! 3)
    let (ctx, rest1) := (preR.getArg! 0, (preR.getArg! 1).cleanupAnnotations)
    let (rbRaw, rTail) := ((rest1.getArg! 0).cleanupAnnotations.getArg! 0, rest1.getArg! 1)
    let (curE, nextE) := (mkBv64OfNat curOff, mkBv64OfNat (curOff + 4))
    let pcNorm ← mkAppM ``HAdd.hAdd #[baseExpr, nextE]
    let hPc ← mkExpectedTypeHint (mkAppN (mkConst ``pc_step4)
      #[baseExpr, curE, nextE, mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Type nextE]) (← mkEq pcRaw pcNorm)
    let hRb ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Carbon.MachineRegs) rbNorm)
      (← mkEq rbRaw rbNorm)
    let newPre := mkApp2 (mkConst ``Carbon.sepConj) ctx
      (mkApp2 (mkConst ``Carbon.sepConj) (mkApp (mkConst ``Carbon.regsOwn) rbNorm) rTail)
    let mNext ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Carbon.Reaches) onExit pcNorm newPre post)
    contGoal.assign (mkAppN (mkConst ``Carbon.Reaches.congr_pc_regs_ctx)
      #[onExit, pcRaw, pcNorm, ctx, rTail, rbRaw, rbNorm, post, hPc, hRb, mNext])
    return mNext.mvarId!

private meta def stepDirectInvNtt37 (dCache : IO.Ref (ExprMap Expr)) (mvarId : MVarId)
    (c : FastNttAtomFacts) : MetaM MVarId :=
  mvarId.withContext do
    let goalTy := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    unless goalTy.isAppOfArity ``Carbon.Reaches 4 do throwError "invntt37: expected Reaches"
    let (onExit, pcOrig, P, post) := (goalTy.getArg! 0, goalTy.getArg! 1, goalTy.getArg! 2, goalTy.getArg! 3)
    let pC := P.cleanupAnnotations
    unless pC.isAppOfArity ``Carbon.sepConj 2 do throwError "invntt37: expected sepConj head"
    let ctx0 := pC.getArg! 0; let p1 := (pC.getArg! 1).cleanupAnnotations
    unless p1.isAppOfArity ``Carbon.sepConj 2 do throwError "invntt37: expected regsOwn second"
    let regsAtom := p1.getArg! 0; let restChain := p1.getArg! 1
    let (ctxC, regsC) := (ctx0.cleanupAnnotations, regsAtom.cleanupAnnotations)
    unless ctxC.isAppOfArity ``CodeAtomLoaded 2 && regsC.isAppOfArity ``Carbon.regsOwn 1 do
      throwError "invntt37: expected `CodeAtomLoaded ∗ regsOwn ∗ R`"
    let (atomExpr, plExpr, rbExpr) := (ctxC.getArg! 0, ctxC.getArg! 1, regsC.getArg! 0)
    let rbC := rbExpr.cleanupAnnotations
    unless rbC.isAppOfArity ``Carbon.MachineRegs.mk 35 do throwError "invntt37: non-mk MachineRegs"
    let f34 := rbC.getAppArgs.extract 0 34
    let srC := (rbC.getArg! 34).cleanupAnnotations
    unless srC.isAppOfArity ``Carbon.SimdRegs.mk 32 do throwError "invntt37: non-mk SimdRegs"
    let svArgs := srC.getAppArgs
    let some (_, _, curOff, hPcEq?) ← parseAtomPc? pcOrig | throwError "invntt37: bad PC"
    let kWord := curOff / 4
    unless c.base.atomExpr == atomExpr && curOff + 4 ≤ c.base.atomLen && kWord < c.decoded.size do
      throwError "invntt37: offset out of WordTree bounds"
    let some (inst, instExpr, hDecLit) := c.decoded[kWord]!
      | throwError "invntt37: undecoded instruction at {fmtHexOff curOff}"
    let wLit := c.wordLits[kWord]!
    let baseExpr := mkApp2 (mkConst ``Carbon.ObjLink.LinkPlacement.atomAddr) plExpr
      (mkApp (mkConst ``Carbon.ObjLink.CodeAtom.id) atomExpr)
    let targetPc ← mkAppM ``HAdd.hAdd #[baseExpr, mkBv64OfNat curOff]
    let hCode0 := mkApp (mkConst ``Carbon.Entails.refl) ctx0
    let hLeLit ← mkClosedDecide37 dCache (← mkAppM ``LE.le #[mkNatLit (curOff + 4), mkNatLit c.base.atomLen])
    let hBnd ← mkAppM ``Eq.mp #[← mkCongrArg (← mkAppM ``LE.le #[mkNatLit (curOff + 4)]) c.base.hAtomLenSymm, hLeLit]
    let hOffAlign ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit 0))
      (← mkEq (← mkAppM ``HMod.hMod #[mkNatLit curOff, mkNatLit 4]) (mkNatLit 0))
    let hMul4 ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit curOff))
      (← mkEq (← mkAppM ``HMul.hMul #[mkNatLit 4, mkNatLit kWord]) (mkNatLit curOff))
    let hLookup ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkApp (mkConst ``BitVec) (mkNatLit 32)) wLit)
      (← mkEq (mkApp2 (mkConst ``Ntt768SimdMoves.WordTree.lookup) c.treeE (mkNatLit kWord)) wLit)
    let hDec := mkAppN (mkConst ``Ntt768SimdMoves.decode_of_checkWordTree)
      #[c.base.bytesExpr, c.treeE, mkNatLit kWord, mkNatLit curOff, wLit, instExpr, c.hChk, hMul4, hBnd, hLookup, hDecLit]
    let baseArgs : Array (Name × Expr) := #[(`hctx, hCode0), (`hoff_align, hOffAlign),
      (`hoff_bound, hBnd), (`halign_atom, c.base.hAlignAtom), (`hdec, hDec)]
    let mkBv := fun (w n : Nat) => mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) (mkNatLit n)
    let mkRb := fun (f : Array Expr) (s : Array Expr) =>
      mkAppN (mkConst ``Carbon.MachineRegs.mk) (f.push (mkAppN (mkConst ``Carbon.SimdRegs.mk) s))
    let prepPcOnly : MetaM MVarId := do
      if let some hPc := hPcEq? then
        let mPc ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Carbon.Reaches) onExit targetPc P post)
        mvarId.assign (mkAppN (mkConst ``Carbon.Reaches.congr_pc) #[onExit, pcOrig, targetPc, P, post, hPc, mPc])
        return mPc.mvarId!
      return mvarId
    let mut pureHit? : Option (Expr × Expr) := none
    match inst with
    | .simdThreeSame true false 1#2 rm 16#5 rn rd =>
      pureHit? := some (mkAppN (mkConst ``evalPure_simdAdd8h) #[targetPc, mkBv 5 rm.toNat, mkBv 5 rn.toNat, mkBv 5 rd.toNat, rbExpr],
        mkRb f34 (svArgs.set! rd.toNat (mkApp2 (mkConst ``simdAdd8h) svArgs[rn.toNat]! svArgs[rm.toNat]!)))
    | .simdThreeSame true true 1#2 rm 16#5 rn rd =>
      pureHit? := some (mkAppN (mkConst ``evalPure_simdSub8h) #[targetPc, mkBv 5 rm.toNat, mkBv 5 rn.toNat, mkBv 5 rd.toNat, rbExpr],
        mkRb f34 (svArgs.set! rd.toNat (mkApp2 (mkConst ``simdSub8h) svArgs[rn.toNat]! svArgs[rm.toNat]!)))
    | .simdThreeSame true false 1#2 rm 18#5 rn rd =>
      pureHit? := some (mkAppN (mkConst ``evalPure_simdMla8h) #[targetPc, mkBv 5 rm.toNat, mkBv 5 rn.toNat, mkBv 5 rd.toNat, rbExpr],
        mkRb f34 (svArgs.set! rd.toNat (mkApp3 (mkConst ``simdMla8h) svArgs[rd.toNat]! svArgs[rn.toNat]! svArgs[rm.toNat]!)))
    | .simdThreeSame true false 1#2 rm 19#5 rn rd =>
      pureHit? := some (mkAppN (mkConst ``evalPure_simdMul8h) #[targetPc, mkBv 5 rm.toNat, mkBv 5 rn.toNat, mkBv 5 rd.toNat, rbExpr],
        mkRb f34 (svArgs.set! rd.toNat (mkApp2 (mkConst ``simdMul8h) svArgs[rn.toNat]! svArgs[rm.toNat]!)))
    | .simdThreeSame true false 1#2 rm 22#5 rn rd =>
      let newFpsr ← mkAppM ``HOr.hOr #[f34[33]!, mkApp3 (mkConst ``sqdmulhSatFlags) (mkBv 2 1) svArgs[rn.toNat]! svArgs[rm.toNat]!]
      pureHit? := some (mkAppN (mkConst ``evalPure_simdSqdmulh8h) #[targetPc, mkBv 5 rm.toNat, mkBv 5 rn.toNat, mkBv 5 rd.toNat, rbExpr],
        mkRb (f34.set! 33 newFpsr) (svArgs.set! rd.toNat (mkApp2 (mkConst ``simdSqdmulh8h) svArgs[rn.toNat]! svArgs[rm.toNat]!)))
    | .simdThreeSame true false 2#2 rm 3#5 rn rd =>
      if rm == rn then
        pureHit? := some (mkAppN (mkConst ``evalPure_simdMov16b) #[targetPc, mkBv 5 rn.toNat, mkBv 5 rd.toNat, rbExpr],
          mkRb f34 (svArgs.set! rd.toNat svArgs[rn.toNat]!))
      else
        pureHit? := some (mkAppN (mkConst ``evalPure_simdOrr16b) #[targetPc, mkBv 5 rm.toNat, mkBv 5 rn.toNat, mkBv 5 rd.toNat, rbExpr],
          mkRb f34 (svArgs.set! rd.toNat (← mkAppM ``HOr.hOr #[svArgs[rn.toNat]!, svArgs[rm.toNat]!])))
    | .simdImmShift true false 3#4 7#3 0#5 rn rd =>
      pureHit? := some (mkAppN (mkConst ``evalPure_simdSshr8h_1) #[targetPc, mkBv 5 rn.toNat, mkBv 5 rd.toNat, rbExpr],
        mkRb f34 (svArgs.set! rd.toNat (mkApp2 (mkConst ``simdSshr8h) svArgs[rn.toNat]! (mkNatLit 1))))
    | .simdImmShift true false 2#4 5#3 0#5 rn rd =>
      pureHit? := some (mkAppN (mkConst ``evalPure_simdSshr8h_11) #[targetPc, mkBv 5 rn.toNat, mkBv 5 rd.toNat, rbExpr],
        mkRb f34 (svArgs.set! rd.toNat (mkApp2 (mkConst ``simdSshr8h) svArgs[rn.toNat]! (mkNatLit 11))))
    | .simdImmShift true op 0#4 immb opc rn rd =>
      if isModImmConstOpc op opc then
        let cLit := mkApp (mkConst ``dup8x16) (mkBv 16 ((modImmConst128 op immb opc rn).toNat % 65536))
        let opE := if op then mkConst ``Bool.true else mkConst ``Bool.false
        let hOpc ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
          (← mkEq (mkApp2 (mkConst ``isModImmConstOpc) opE (mkBv 5 opc.toNat)) (mkConst ``Bool.true))
        let hC ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv128Type37 cLit)
          (← mkEq (mkApp4 (mkConst ``modImmConst128) opE (mkBv 3 immb.toNat) (mkBv 5 opc.toNat) (mkBv 5 rn.toNat)) cLit)
        pureHit? := some (mkAppN (mkConst ``evalPure_simdModImm_const)
          #[targetPc, opE, mkBv 3 immb.toNat, mkBv 5 opc.toNat, mkBv 5 rn.toNat, mkBv 5 rd.toNat, rbExpr, cLit, hOpc, hC],
          mkRb f34 (svArgs.set! rd.toNat cLit))
    | .simdInsDup true false 2#5 1#4 rn rd =>
      if rn.toNat < 31 then
        let laneE ← match ← evalClosedBitVecNat? 64 f34[rn.toNat]! with
          | some xBv => Pure.pure (mkBv 16 (xBv.toNat % 65536))
          | none => Pure.pure (mkApp3 (mkConst ``BitVec.truncate) (mkNatLit 64) (mkNatLit 16) f34[rn.toNat]!)
        pureHit? := some (mkAppN (mkConst ``Ntt768SimdMoves.evalPure_dup8h) #[targetPc, mkBv 5 rn.toNat, mkBv 5 rd.toNat, rbExpr],
          mkRb f34 (svArgs.set! rd.toNat (mkApp (mkConst ``dup8x16) laneE)))
    | .moveWide .W32 .MOVZ rd imm16 0 =>
      if let some dstIdx := gprIdx37? rd then if rd != .sp then
        pureHit? := some (mkAppN (mkConst ``evalPure_movz32_0) #[targetPc, regToExpr37 rd, mkBv 16 imm16.toNat, rbExpr],
          mkRb (f34.set! dstIdx (mkBv64OfNat imm16.toNat)) svArgs)
    | .logicalShift .W64 .ORR rd .xzr rm .LSL 0 =>
      if let some dstIdx := gprIdx37? rd then if rd != .sp then
        if let some srcVal := (if rm == .xzr then some (mkBv64OfNat 0) else (gprIdx37? rm).map (f34[·]!)) then
          pureHit? := some (mkAppN (mkConst ``evalPure_mov64_xzr) #[targetPc, regToExpr37 rd, regToExpr37 rm, rbExpr],
            mkRb (f34.set! dstIdx srcVal) svArgs)
    | _ => Pure.pure ()
    if let some (hEval, rbN) := pureHit? then
      let arrGoal ← prepPcOnly
      let contGoal ← applyStepLemma arrGoal ``Carbon.ObjLink.step_atom_pure_noReloc (baseArgs.push (`heval, hEval))
      return (← fastFinishRb37 contGoal baseExpr curOff rbN)
    let restAtoms := Encaps1SampleMeta.collectAtomsI restChain
    let restCanon := Encaps1SampleMeta.mkSepChainI restAtoms
    let isRightAssoc := restChain.cleanupAnnotations == restCanon
    let wrapCtxRegs := fun (rIn rOut hR : Expr) =>
      let pMid := mkApp2 (mkConst ``Carbon.sepConj) regsAtom rOut
      let hRegs := mkAppN (mkConst ``Carbon.sepConj_mono_right) #[regsAtom, rIn, rOut, hR]
      mkAppN (mkConst ``Carbon.sepConj_mono_right) #[ctx0, mkApp2 (mkConst ``Carbon.sepConj) regsAtom rIn, pMid, hRegs]
    let prepPerm1 (idx : Nat) : MetaM MVarId := do
      let (targetRest, hPerm) ← if isRightAssoc then
          let (outR, hR, _) := pullOneRight37 restAtoms restChain idx
          Pure.pure (outR, wrapCtxRegs restChain outR hR)
        else
          let mut rem : Array Expr := #[]
          for i in [:restAtoms.size] do if i != idx then rem := rem.push restAtoms[i]!
          let outR := Encaps1SampleMeta.mkSepChainI (#[restAtoms[idx]!] ++ rem)
          let tgtP := mkApp2 (mkConst ``Carbon.sepConj) ctx0 (mkApp2 (mkConst ``Carbon.sepConj) regsAtom outR)
          Pure.pure (outR, ← Encaps1SampleMeta.proveDirectPermI P tgtP)
      let targetPre := mkApp2 (mkConst ``Carbon.sepConj) ctx0 (mkApp2 (mkConst ``Carbon.sepConj) regsAtom targetRest)
      let curG ← prepPcOnly
      let mPre ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Carbon.Reaches) onExit targetPc targetPre post)
      curG.assign (mkAppN (mkConst ``Carbon.Reaches.mono_pre) #[onExit, targetPc, P, targetPre, post, hPerm, mPre])
      return mPre.mvarId!
    let prepPerm2 (idx1 idx2 : Nat) : MetaM MVarId := do
      let (targetRest, hPerm) ← if isRightAssoc && restAtoms.size > 2 then
          let (chain1, h1, xs1) := pullOneRight37 restAtoms restChain idx1
          let a1 := chain1.getArg! 0; let rem1 := chain1.getArg! 1
          let idx2' := if idx2 > idx1 then idx2 - 1 else idx2
          let (chain2, h2, _) := pullOneRight37 (xs1.extract 1 xs1.size) rem1 idx2'
          let outR := mkApp2 (mkConst ``Carbon.sepConj) a1 chain2
          let hStep2 := mkAppN (mkConst ``Carbon.sepConj_mono_right) #[a1, rem1, chain2, h2]
          let hR := mkAppN (mkConst ``Carbon.Entails.trans) #[restChain, chain1, outR, h1, hStep2]
          Pure.pure (outR, wrapCtxRegs restChain outR hR)
        else
          let mut rem : Array Expr := #[]
          for i in [:restAtoms.size] do if i != idx1 && i != idx2 then rem := rem.push restAtoms[i]!
          let outR := Encaps1SampleMeta.mkSepChainI (#[restAtoms[idx1]!, restAtoms[idx2]!] ++ rem)
          let tgtP := mkApp2 (mkConst ``Carbon.sepConj) ctx0 (mkApp2 (mkConst ``Carbon.sepConj) regsAtom outR)
          Pure.pure (outR, ← Encaps1SampleMeta.proveDirectPermI P tgtP)
      let targetPre := mkApp2 (mkConst ``Carbon.sepConj) ctx0 (mkApp2 (mkConst ``Carbon.sepConj) regsAtom targetRest)
      let curG ← prepPcOnly
      let mPre ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Carbon.Reaches) onExit targetPc targetPre post)
      curG.assign (mkAppN (mkConst ``Carbon.Reaches.mono_pre) #[onExit, targetPc, P, targetPre, post, hPerm, mPre])
      return mPre.mvarId!
    match inst with
    | .ldpSimd .Q128 vt1 vt2 (.Offset base imm) | .stpSimd .Q128 vt1 vt2 (.Offset base imm) =>
      let isStp := match inst with | .stpSimd .. => true | _ => false
      let some bIdx := gprIdx37? base | throwError "invntt37: bad base reg"
      let (baseReg, immE, immNat) := (regToExpr37 base, mkBv64OfNat imm.toNat, imm.toNat)
      let baseVal := f34[bIdx]!.cleanupAnnotations
      let hSp ← fastSpAligned37 instExpr baseReg rbExpr
      let mut hit1? : Option (Nat × Expr × Expr × Expr) := none
      let mut hit2? : Option (Nat × Expr × Expr × Expr) := none
      for i in [:restAtoms.size] do
        let a := restAtoms[i]!.cleanupAnnotations
        if a.isAppOfArity ``Carbon.ptsTo 3 then
          let (pAddr, pDq, pBs) := (a.getArg! 0, a.getArg! 1, (a.getArg! 2).cleanupAnnotations)
          if pBs.isAppOfArity ``Arm64.leBytes128 1 && (!isStp || pDq.cleanupAnnotations.isConstOf ``Carbon.Dfrac.full) then
            match parseSlotBaseOff? pAddr with
            | some (pb, po) =>
              if hit1?.isNone && pb == baseVal && po == immNat then hit1? := some (i, pAddr, pDq, pBs.getArg! 0)
              else if hit2?.isNone && pb == baseVal && po == immNat + 16 then hit2? := some (i, pAddr, pDq, pBs.getArg! 0)
            | none => Pure.pure ()
      let (some (idx1, pAddr1, dq1, old1), some (idx2, pAddr2, dq2, old2)) := (hit1?, hit2?)
        | throwError "invntt37: missing two16 slots at {baseVal} + {immNat}"
      if idx1 == idx2 || (!isStp && dq1 != dq2) then throwError "invntt37: invalid two16 slot pair"
      let hA1 ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Type pAddr1)
        (← mkEq (← mkAppM ``HAdd.hAdd #[mkApp2 (mkConst ``Carbon.MachineRegs.readReg64) rbExpr baseReg, immE]) pAddr1)
      let some hA2 ← mkHa2Proof? pAddr1 pAddr2
        | throwError "invntt37: bad pair addr {pAddr1} vs {pAddr2}"
      let arrGoal ← prepPerm2 idx1 idx2
      if !isStp then
        let contGoal ← applyStepLemma arrGoal ``step_atom_ldpQ128_two16
          (baseArgs ++ #[(`hsp, hSp), (`ha1, hA1), (`ha2, hA2)])
        return (← fastFinishRb37 contGoal baseExpr curOff (mkRb f34 ((svArgs.set! vt1.toNat old1).set! vt2.toNat old2)))
      else
        let (vtVal1, vtVal2) := (svArgs[vt1.toNat]!, svArgs[vt2.toNat]!)
        let hV1 ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv128Type37 vtVal1)
          (← mkEq (mkApp2 (mkConst ``Carbon.MachineRegs.readVReg128) rbExpr (mkBv 5 vt1.toNat)) vtVal1)
        let hV2 ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv128Type37 vtVal2)
          (← mkEq (mkApp2 (mkConst ``Carbon.MachineRegs.readVReg128) rbExpr (mkBv 5 vt2.toNat)) vtVal2)
        let contGoal ← applyStepLemma arrGoal ``step_atom_stpQ128_two16
          (baseArgs ++ #[(`hsp, hSp), (`ha1, hA1), (`ha2, hA2), (`hv1, hV1), (`hv2, hV2)])
        return (← fastFinishRb37 contGoal baseExpr curOff rbExpr)
    | .ldrSimd .Q128 vt (.Offset base imm) | .strSimd .Q128 vt (.Offset base imm) =>
      let isStr := match inst with | .strSimd .. => true | _ => false
      let some bIdx := gprIdx37? base | throwError "invntt37: bad base reg"
      let (baseReg, immE, immNat) := (regToExpr37 base, mkBv64OfNat imm.toNat, imm.toNat)
      let baseVal := f34[bIdx]!.cleanupAnnotations
      let hSp ← fastSpAligned37 instExpr baseReg rbExpr
      let mut ptsHit? : Option (Nat × Expr × Expr) := none
      for i in [:restAtoms.size] do
        let a := restAtoms[i]!.cleanupAnnotations
        if a.isAppOfArity ``Carbon.ptsTo 3 then
          let (pAddr, pDq, pBs) := (a.getArg! 0, a.getArg! 1, (a.getArg! 2).cleanupAnnotations)
          if pBs.isAppOfArity ``Arm64.leBytes128 1 && (!isStr || pDq.cleanupAnnotations.isConstOf ``Carbon.Dfrac.full) &&
             parseSlotBaseOff? pAddr == some (baseVal, immNat) then
            ptsHit? := some (i, pAddr, pBs.getArg! 0); break
      let some (ptsIdx, pAddr, oldVal) := ptsHit?
        | throwError "invntt37: missing q128 slot at {baseVal} + {immNat}"
      let hAddr ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Type pAddr)
        (← mkEq (← mkAppM ``HAdd.hAdd #[mkApp2 (mkConst ``Carbon.MachineRegs.readReg64) rbExpr baseReg, immE]) pAddr)
      let arrGoal ← prepPerm1 ptsIdx
      if !isStr then
        let hAd := mkAppN (mkConst ``Ntt768SimdMoves.evalMemReadAddr_ldrQ128_addr) #[targetPc, mkBv 5 vt.toNat, baseReg, immE, pAddr, rbExpr, hAddr]
        let hFin := mkAppN (mkConst ``Ntt768SimdMoves.evalMemReadFinish_ldrQ128_leBytes128) #[targetPc, mkBv 5 vt.toNat, baseReg, immE, rbExpr, oldVal]
        let contGoal ← applyStepLemma arrGoal ``Carbon.step_atom_memRead_noReloc
          (baseArgs ++ #[(`hsp, hSp), (`had, hAd), (`hlen, mkApp (mkConst ``Carbon.length_leBytes128) oldVal), (`hfin, hFin)])
        return (← fastFinishRb37 contGoal baseExpr curOff (mkRb f34 (svArgs.set! vt.toNat oldVal)))
      else
        let vtVal := svArgs[vt.toNat]!
        let hVal ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv128Type37 vtVal)
          (← mkEq (mkApp2 (mkConst ``Carbon.MachineRegs.readVReg128) rbExpr (mkBv 5 vt.toNat)) vtVal)
        let hEval := mkAppN (mkConst ``Ntt768SimdMoves.evalMemWrite_strQ128_addr) #[targetPc, mkBv 5 vt.toNat, baseReg, immE, pAddr, rbExpr, vtVal, hAddr, hVal]
        let contGoal ← applyStepLemma arrGoal ``Carbon.step_atom_memWrite_ptsTo_noReloc
          (baseArgs ++ #[(`hsp, hSp), (`heval, hEval), (`hlen, mkApp2 (mkConst ``Ntt768SimdMoves.leBytes128_len_eq) oldVal vtVal)])
        return (← fastFinishRb37 contGoal baseExpr curOff rbExpr)
    | _ => throwError "invntt37: unsupported instruction {instExpr} at {fmtHexOff curOff}"

private meta def latchFpsr37 (mvarId0 : MVarId) : MetaM MVarId := do
  let fpsrCand? ← mvarId0.withContext do
    let gTy := (← instantiateMVars (← mvarId0.getType)).cleanupAnnotations
    unless gTy.isAppOfArity ``Carbon.Reaches 4 do return none
    let P := gTy.getArg! 2
    let some (_, rbExpr) := Carbon.InvFrameImpl.replaceFirstRegsOwnInSep? P P | return none
    let (f34, _) := Carbon.SymExecImpl.extractMachineRegsFields rbExpr
    let fp := f34[33]!
    if !fp.hasMVar && !fp.cleanupAnnotations.isFVar then return some fp
    return none
  let some fpVal := fpsrCand? | return mvarId0
  let (gIntro, fid) ← mvarId0.withContext do
    let freshNm ← Carbon.InvFrameImpl.freshUserName `fpsr_c
    let gDef ← mvarId0.define freshNm (mkApp (mkConst ``BitVec) (mkNatLit 32)) fpVal
    let (fid, gIntro) ← gDef.intro1P
    Pure.pure (gIntro, fid)
  gIntro.withContext do
    let gTy := (← instantiateMVars (← gIntro.getType)).cleanupAnnotations
    let P := gTy.getArg! 2
    let some (_, oldRb) := Carbon.InvFrameImpl.replaceFirstRegsOwnInSep? P P | return gIntro
    let (f34Init, sv32Init) := Carbon.SymExecImpl.extractMachineRegsFields oldRb
    let rbNew := Carbon.SymExecImpl.mkMachineRegsMk (f34Init.set! 33 (mkFVar fid))
      (Carbon.SymExecImpl.mkSimdRegsMk sv32Init)
    let (PNew, _) := (Carbon.InvFrameImpl.replaceFirstRegsOwnInSep? P rbNew).getD (P, oldRb)
    gIntro.replaceTargetDefEq (mkApp4 (mkConst ``Carbon.Reaches) (gTy.getArg! 0) (gTy.getArg! 1) PNew (gTy.getArg! 3))

private meta def atStopOff37 (goal : MVarId) (stopOff : Nat) : MetaM Bool :=
  goal.withContext do
    let gTy := (← instantiateMVars (← goal.getType)).cleanupAnnotations
    if gTy.isAppOfArity ``Carbon.Reaches 4 then
      if let some (_, _, curOff, _) ← parseAtomPc? (gTy.getArg! 1) then
        return curOff == stopOff
    return false

private meta def runInvNtt37ChunkCut (dCache : IO.Ref (ExprMap Expr)) (mvarId0 : MVarId)
    (stopOff? : Option Nat) (maxSteps : Nat)
    (c : FastNttAtomFacts) :
    MetaM (MVarId × Nat × Bool × Option Exception) := do
  if let some stopOff := stopOff? then
    if (← atStopOff37 mvarId0 stopOff) then return (mvarId0, 0, true, none)
  mvarId0.withContext do
    let goalTy := (← instantiateMVars (← mvarId0.getType)).cleanupAnnotations
    let (onExit, pc0, P0, post) := (goalTy.getArg! 0, goalTy.getArg! 1, goalTy.getArg! 2, goalTy.getArg! 3)
    let (mPcNext, mPNext) := (← mkFreshExprMVar bv64Type, ← mkFreshExprMVar (mkConst ``Carbon.SepProp))
    let midPost := Expr.lam `pc' bv64Type (mkApp2 (mkConst ``Carbon.sepConj)
      (mkApp (mkConst ``Carbon.pure) (mkApp3 (mkConst ``Eq [Level.one]) bv64Type (.bvar 0) mPcNext)) mPNext) .default
    let rawChunkTy := mkApp4 (mkConst ``Carbon.Reaches) onExit pc0 P0 midPost
    let savedBefore ← saveState; let mChunk ← mkFreshExprSyntheticOpaqueMVar rawChunkTy
    let mut subGoal := mChunk.mvarId!; let mut stepsDone := 0; let mut reachedStop := false; let mut lastErr? : Option Exception := none
    while stepsDone < maxSteps do
      if let some stopOff := stopOff? then
        if (← atStopOff37 subGoal stopOff) then reachedStop := true; break
      let savedStep ← saveState
      try
        subGoal ← stepDirectInvNtt37 dCache subGoal c
        stepsDone := stepsDone + 1
        if stepsDone % 8 == 0 then
          subGoal ← foldGoalInvNtt subGoal
      catch err => restoreState savedStep; lastErr? := some err; break
    if stepsDone == 0 then restoreState savedBefore; return (mvarId0, 0, false, lastErr?)
    subGoal ← foldGoalInvNtt subGoal
    if let some stopOff := stopOff? then
      if (← atStopOff37 subGoal stopOff) then reachedStop := true
    let (pcEnd, PEnd) ← subGoal.withContext do
      let endTy := (← instantiateMVars (← subGoal.getType)).cleanupAnnotations
      let (pcE, pE) := (endTy.getArg! 1, endTy.getArg! 2)
      unless (← isDefEq mPcNext pcE) && (← isDefEq mPNext pE) do throwError "invntt37: chunk unify failed"
      subGoal.assign (mkApp3 (mkConst ``Carbon.Reaches.refl) onExit pcE pE)
      Pure.pure (← instantiateMVars pcE, ← instantiateMVars pE)
    let (chunkPrf, chunkTy) := (← instantiateMVars mChunk, ← instantiateMVars rawChunkTy)
    let mNext ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Carbon.Reaches) onExit pcEnd PEnd post)
    let cutBody := mkAppN (mkConst ``Carbon.Reaches.cut_at) #[onExit, pc0, pcEnd, P0, PEnd, post, .bvar 0, mNext]
    mvarId0.assign (mkApp (Expr.lam `_hChunk chunkTy cutBody .default) chunkPrf)
    return (← latchFpsr37 mNext.mvarId!, stepsDone, reachedStop, lastErr?)

meta def invntt37ChunkStepsCore (mvarId0 : MVarId) (chunkSize : Nat := 64) (maxChunks : Nat := 64)
    (stopOff? : Option Nat := none) : MetaM MVarId :=
  withStepperRecDepth <| withDeepSliceMode do
    let mut curGoal ← normGoalRegsInPlace mvarId0 (etaBareFVar := false)
    let dCache ← IO.mkRef ({} : ExprMap Expr)
    let some c ← buildFastNttAtomFacts? dCache curGoal
      | throwError "invntt37_chunk_steps: failed to build FastNttAtomFacts"
    let mut chunksDone := 0; let mut totalSteps := 0; let mut lastErr? : Option Exception := none
    while chunksDone < maxChunks do
      if let some stopOff := stopOff? then
        if (← atStopOff37 curGoal stopOff) then break
      let (nextGoal, stepsInChunk, reachedStop, err?) ←
        runInvNtt37ChunkCut dCache curGoal stopOff? chunkSize c
      curGoal ← foldGoalInvNtt nextGoal
      if err?.isSome then lastErr? := err?
      if stepsInChunk == 0 then
        if stopOff?.isNone && totalSteps == 0 then
          if let some err := lastErr? then throw err
        break
      totalSteps := totalSteps + stepsInChunk; chunksDone := chunksDone + 1
      if reachedStop || stepsInChunk < chunkSize then break
    if let some stopOff := stopOff? then
      unless (← atStopOff37 curGoal stopOff) do
        curGoal.withContext do
          let endPc := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations.getArg! 1
          let atMsg ← match ← parseAtomPc? endPc with
            | some (_, _, curOff, _) => Pure.pure m!"offset {fmtHexOff curOff}"
            | none => Pure.pure m!"PC `{endPc}`"
          match lastErr? with
          | some err => throwError "invntt37_chunk_steps: stopped early at {atMsg} before {fmtHexOff stopOff}: {err.toMessageData}"
          | none => throwError "invntt37_chunk_steps: reached chunk limit at {atMsg} before {fmtHexOff stopOff}"
    curGoal ← curGoal.withContext do
      let gTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
      let (onExit, pcE, pE, post) := (gTy.getArg! 0, gTy.getArg! 1, gTy.getArg! 2, gTy.getArg! 3)
      let pC := pE.cleanupAnnotations
      if pC.isAppOfArity ``Carbon.sepConj 2 && (pC.getArg! 1).cleanupAnnotations.isAppOfArity ``Carbon.sepConj 2 then
        let (subE, regsE, restE) := (pC.getArg! 0, (pC.getArg! 1).cleanupAnnotations.getArg! 0, (pC.getArg! 1).cleanupAnnotations.getArg! 1)
        let rAtoms := Encaps1SampleMeta.collectAtomsI restE
        if let some ctxIdx := rAtoms.findIdx? (fun a => a.cleanupAnnotations.isAppOfArity ``Encaps1LoadedCtx 1) then
          if ctxIdx > 0 && restE.cleanupAnnotations == Encaps1SampleMeta.mkSepChainI rAtoms then
            let (outR, hR, _) := pullOneRight37 rAtoms restE ctxIdx
            let pMid := mkApp2 (mkConst ``Carbon.sepConj) regsE outR
            let hRegs := mkAppN (mkConst ``Carbon.sepConj_mono_right) #[regsE, restE, outR, hR]
            let hPerm := mkAppN (mkConst ``Carbon.sepConj_mono_right) #[subE, mkApp2 (mkConst ``Carbon.sepConj) regsE restE, pMid, hRegs]
            let tgtP := mkApp2 (mkConst ``Carbon.sepConj) subE pMid
            let mNext ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Carbon.Reaches) onExit pcE tgtP post)
            curGoal.assign (mkAppN (mkConst ``Carbon.Reaches.mono_pre) #[onExit, pcE, pE, tgtP, post, hPerm, mNext])
            return mNext.mvarId!
      return curGoal
    return curGoal

elab "invntt37_chunk_steps" "to" off:num : tactic => withMainContext do
  replaceMainGoal [← invntt37ChunkStepsCore (← getMainGoal) 48 64 (some off.getNat)]

/-! ## 2. Unrolled NEON `InvNTT` Stages 3–7 (`+0x60e8 .. +0x76a8`) -/

private def natVecSlotsFrom (base : BitVec 64) (f : Nat → BitVec 128) (startOff k : Nat) : Nat → SepProp
  | 0 => Carbon.emp
  | n + 1 =>
    ptsTo (base + BitVec.ofNat 64 startOff) .full (leBytes128 (f k)) ∗
    natVecSlotsFrom base f (startOff + 16) (k + 1) n

attribute [local irreducible] PolyVec128 neonInvNttMontgomery16 neonInvNttStage16

private theorem polySlots128_eq_st0_slots (base : BitVec 64) (p : Poly16) :
    polySlots128 base .full (PolyVec128 p) = natVecSlotsFrom base (st0 p) 0 0 32 := by
  have haux : ∀ off k n, k + n ≤ 32 →
      vecSlotsFrom base .full (PolyVec128 p) off k n = natVecSlotsFrom base (st0 p) off k n := by
    intro off k n hkn
    induction n generalizing off k with
    | zero => rfl
    | succ m ih =>
      dsimp only [vecSlotsFrom, natVecSlotsFrom]
      rw [ih (off + 16) (k + 1) (by omega)]
      have hk : k < 32 := by omega
      have hfin : (⟨k % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨k, hk⟩ := by
        ext; exact Nat.mod_eq_of_lt hk
      rw [hfin, polyVec128_eq_st0 p k hk]
  exact haux 0 0 32 (by decide)

private theorem stOut_slots_eq_polySlots128 (base : BitVec 64) {dot p2 : Poly16}
    (hdot : dot.size = 256)
    (hp2 : p2 = (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true dot).1).1) :
    natVecSlotsFrom base (stOut p2) 0 0 32 =
      polySlots128 base .full (PolyVec128 (neonInvNttMontgomery16 dot)) := by
  subst hp2
  have haux : ∀ off k n, k + n ≤ 32 →
      natVecSlotsFrom base (stOut (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true dot).1).1) off k n =
        vecSlotsFrom base .full (PolyVec128 (neonInvNttMontgomery16 dot)) off k n := by
    intro off k n hkn
    induction n generalizing off k with
    | zero => rfl
    | succ m ih =>
      dsimp only [natVecSlotsFrom, vecSlotsFrom]
      rw [ih (off + 16) (k + 1) (by omega)]
      have hk : k < 32 := by omega
      have hfin : (⟨k % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨k, hk⟩ := by
        ext; exact Nat.mod_eq_of_lt hk
      rw [hfin, stOut_eq_inv_polyVec128 hdot k hk]
  exact haux 0 0 32 (by decide)

/-- Preserved GPRs across `p4Inv37Bytes` (`+0x60e8 .. +0x76a8`). -/
@[expose] def Inv37Preserved (rb rb' : MachineRegs) : Prop :=
  rb'.sp = rb.sp ∧ rb'.x4 = rb.x4 ∧ rb'.x5 = rb.x5 ∧ rb'.x8 = rb.x8 ∧ rb'.x9 = rb.x9 ∧
  rb'.x11 = rb.x11 ∧ rb'.x12 = rb.x12 ∧ rb'.x13 = rb.x13 ∧ rb'.x14 = rb.x14 ∧
  rb'.x16 = rb.x16 ∧ rb'.x17 = rb.x17 ∧ rb'.x18 = rb.x18 ∧ rb'.x19 = rb.x19 ∧
  rb'.x21 = rb.x21 ∧ rb'.x24 = rb.x24 ∧ rb'.x26 = rb.x26 ∧ rb'.x29 = rb.x29 ∧
  rb'.x0 = rb.x0 ∧ rb'.x1 = rb.x1 ∧ rb'.x2 = rb.x2 ∧ rb'.simd.v0 = rb.simd.v0

private theorem parent_len_ser : encapsulate1SerializedAtom.bytes.length = 31732 := rfl

private def inv37s0 : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x60e8 0x2b8
private def inv37s1 : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x63a0 0x2b8
private def inv37s2 : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x6658 0x2b8
private def inv37s3 : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x6910 0x2b8
private def inv37s4 : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x6bc8 0x2b8
private def inv37s5 : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x6e80 0x2b8
private def inv37s6 : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x7138 0x2b8
private def inv37s7 : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x73f0 0x2b8

private theorem cal_inv37s0 (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 270 inv37s0) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x60e8#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 270) (start := 0x60e8) (len := 0x2b8) rfl (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) (by decide))
private theorem cal_inv37s1 (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 271 inv37s1) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x63a0#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 271) (start := 0x63a0) (len := 0x2b8) rfl (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) (by decide))
private theorem cal_inv37s2 (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 272 inv37s2) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x6658#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 272) (start := 0x6658) (len := 0x2b8) rfl (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) (by decide))
private theorem cal_inv37s3 (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 273 inv37s3) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x6910#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 273) (start := 0x6910) (len := 0x2b8) rfl (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) (by decide))
private theorem cal_inv37s4 (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 274 inv37s4) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x6bc8#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 274) (start := 0x6bc8) (len := 0x2b8) rfl (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) (by decide))
private theorem cal_inv37s5 (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 275 inv37s5) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x6e80#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 275) (start := 0x6e80) (len := 0x2b8) rfl (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) (by decide))
private theorem cal_inv37s6 (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 276 inv37s6) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x7138#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 276) (start := 0x7138) (len := 0x2b8) rfl (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) (by decide))
private theorem cal_inv37s7 (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 277 inv37s7) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x73f0#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 277) (start := 0x73f0) (len := 0x2b8) rfl (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) (by decide))

private theorem sub_pc_advance (pl : LinkPlacement) (idx : Nat) (bs : List (BitVec 8))
    (s e : BitVec 64) (h : s + 0x2b8#64 = e) :
    (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + s)).atomAddr (subAtom idx bs).id + 0x2b8#64 =
      pl.atomAddr encapsulate1SerializedAtom.id + e := by
  change (pl.atomAddr encapsulate1SerializedAtom.id + s) + 0x2b8#64 = _
  rw [BitVec.add_assoc, h]

private theorem swap_raw_front {raw ctx regs rest : SepProp} :
    (raw ∗ ctx ∗ regs ∗ rest) = (ctx ∗ regs ∗ raw ∗ rest) := by
  rw [← Carbon.sepConj_assoc raw ctx (regs ∗ rest), Carbon.sepConj_comm raw ctx,
      Carbon.sepConj_assoc ctx raw (regs ∗ rest),
      ← Carbon.sepConj_assoc raw regs rest, Carbon.sepConj_comm raw regs,
      Carbon.sepConj_assoc regs raw rest]

attribute [local irreducible] LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith.zetaTableAt

/-- Steps the unrolled 5-stage NEON `InvNTT` block `p4Inv37Bytes` (`+0x60e8 .. +0x76a8`, `1,392` insns). -/
theorem step_p4_invntt_37 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {sp uAddr : BitVec 64} {rb : MachineRegs} {dot p2 : Poly16}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hsp_al : sp.toNat % 16 = 0) (hx7 : rb.x7 = uAddr)
    (hv11 : rb.simd.v11 = dup8x16 1024#16) (hv16 : rb.simd.v16 = dup8x16 0xd01#16)
    (hv17 : rb.simd.v17 = dup8x16 20159#16) (hdot : dot.size = 256)
    (hp2 : p2 = (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true dot).1).1)
    (hcont : ∀ rb' : MachineRegs, Inv37Preserved rb rb' →
      rb'.x7 = 16#64 → rb'.x10 = rb.x11 → rb'.x15 = rb.x12 →
      rb'.simd.v11 = dup8x16 1024#16 → rb'.simd.v16 = dup8x16 0xd01#16 →
      rb'.simd.v17 = dup8x16 20159#16 → rb'.simd.v23 = dup8x16 0xf2ff#16 →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x76a8#64)
        (Encaps1LoadedCtx pl ∗ regsOwn rb' ∗
          polySlots128 uAddr .full (PolyVec128 (neonInvNttMontgomery16 dot)) ∗
          ptsToUninit (sp + 0x720#64) 0x190 ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x60e8#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗ polySlots128 uAddr .full (PolyVec128 p2) ∗
        ptsToUninit (sp + 0x720#64) 0x190 ∗ R) post := by
  rw [pull_uninit4,
      show sp + 0x720#64 = sp + BitVec.ofNat 64 (16 * 114) from rfl,
      show (0x190 : Nat) = 16 * 25 from rfl]
  refine Encaps1SampleBase.materialize_rawSlots16 sp 114 25 (by decide) fun fScratch => ?_
  rw [swap_raw_front, polySlots128_eq_st0_slots uAddr p2]
  dsimp only [Encaps1SampleBase.rawSlots16, natVecSlotsFrom, Nat.reduceMul, Nat.reduceAdd, Nat.add_zero]
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, spR, pst, fpsr,
    ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
     v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩⟩
  dsimp only at hsp hx7 hv11 hv16 hv17
  subst spR x7 hv11 hv16 hv17
  apply with_sub_front (cal_inv37s0 pl)
  conv => arg 2; rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x60e8#64 = (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x60e8#64)).atomAddr (subAtom 270 inv37s0).id from rfl]
  invntt37_chunk_steps to 0x2b8
  apply drop_sub_front; conv => arg 2; rw [sub_pc_advance pl 270 inv37s0 0x60e8#64 0x63a0#64 rfl]
  apply with_sub_front (cal_inv37s1 pl)
  conv => arg 2; rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x63a0#64 = (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x63a0#64)).atomAddr (subAtom 271 inv37s1).id from rfl]
  invntt37_chunk_steps to 0x2b8
  apply drop_sub_front; conv => arg 2; rw [sub_pc_advance pl 271 inv37s1 0x63a0#64 0x6658#64 rfl]
  apply with_sub_front (cal_inv37s2 pl)
  conv => arg 2; rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x6658#64 = (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x6658#64)).atomAddr (subAtom 272 inv37s2).id from rfl]
  invntt37_chunk_steps to 0x2b8
  apply drop_sub_front; conv => arg 2; rw [sub_pc_advance pl 272 inv37s2 0x6658#64 0x6910#64 rfl]
  apply with_sub_front (cal_inv37s3 pl)
  conv => arg 2; rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x6910#64 = (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x6910#64)).atomAddr (subAtom 273 inv37s3).id from rfl]
  invntt37_chunk_steps to 0x2b8
  apply drop_sub_front; conv => arg 2; rw [sub_pc_advance pl 273 inv37s3 0x6910#64 0x6bc8#64 rfl]
  apply with_sub_front (cal_inv37s4 pl)
  conv => arg 2; rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x6bc8#64 = (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x6bc8#64)).atomAddr (subAtom 274 inv37s4).id from rfl]
  invntt37_chunk_steps to 0x2b8
  apply drop_sub_front; conv => arg 2; rw [sub_pc_advance pl 274 inv37s4 0x6bc8#64 0x6e80#64 rfl]
  apply with_sub_front (cal_inv37s5 pl)
  conv => arg 2; rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x6e80#64 = (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x6e80#64)).atomAddr (subAtom 275 inv37s5).id from rfl]
  invntt37_chunk_steps to 0x2b8
  apply drop_sub_front; conv => arg 2; rw [sub_pc_advance pl 275 inv37s5 0x6e80#64 0x7138#64 rfl]
  apply with_sub_front (cal_inv37s6 pl)
  conv => arg 2; rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x7138#64 = (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x7138#64)).atomAddr (subAtom 276 inv37s6).id from rfl]
  invntt37_chunk_steps to 0x2b8
  apply drop_sub_front; conv => arg 2; rw [sub_pc_advance pl 276 inv37s6 0x7138#64 0x73f0#64 rfl]
  apply with_sub_front (cal_inv37s7 pl)
  conv => arg 2; rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x73f0#64 = (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x73f0#64)).atomAddr (subAtom 277 inv37s7).id from rfl]
  invntt37_chunk_steps to 0x2b8
  apply drop_sub_front; conv => arg 2; rw [sub_pc_advance pl 277 inv37s7 0x73f0#64 0x76a8#64 rfl]
  sponge_free_range sp 0x720 0x8b0
  have hfold_u : natVecSlotsFrom uAddr (stOut p2) 0 0 32 =
      polySlots128 uAddr .full (PolyVec128 (neonInvNttMontgomery16 dot)) :=
    stOut_slots_eq_polySlots128 uAddr hdot hp2
  dsimp only [natVecSlotsFrom, Nat.reduceAdd, Nat.add_zero] at hfold_u
  simp only [Carbon.sepConj_emp] at hfold_u
  have hswap_free : ∀ {f c r rest : SepProp}, (f ∗ c ∗ r ∗ rest) = (c ∗ r ∗ f ∗ rest) := fun {_ _ _ _} => swap_raw_front
  rw [hswap_free]
  apply bind_regs2; intro rb' hrb'
  refine Reaches.mono_pre ?_
    (hcont rb'
      (by subst hrb'; dsimp only [Inv37Preserved]; ((repeat refine ⟨rfl, ?_⟩); rfl))
      (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl)
      (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl))
  simp only [Carbon.emp_sepConj]
  rw [← hfold_u]
  invntt_frame

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37
