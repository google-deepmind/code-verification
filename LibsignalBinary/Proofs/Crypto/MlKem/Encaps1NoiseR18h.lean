/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR0Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase -- proof-setup: allow-public-import
public meta import Lean
public meta import ProofLib
public meta import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdPerm -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNttBase -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR18hStep -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdPerm
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR1Base
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNttBase
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR18hStep
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta
meta import GeneratedLean.CryptoAtoms

/-!
# `encapsulate1_serialized` Phase 2 Binomial NEON `NTT` Layers `128..8` (`Encaps1NoiseR18h`)

Steps the `795`-instruction unrolled Layer 7 + Stages `8h` (`vCnt ∈ {8, 4, 2, 1}`) block
(`+0x3c2c .. +0x4898`) across 4 relocation-free sub-atoms (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 262144

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR18h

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
open LibsignalBinary.Generated.Crypto (libcrux_ml_kem_cst16_off190Atom)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16)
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
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase (
  vecBinomLayer7 vecStage8h vecBinomAfter8
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs (
  encapsulate1SerializedAtom Encaps1LoadedCtx ctx_ser polySlots128 vecSlotsFrom
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR0Base (p2OuterRegs)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR1Base (cst190_bytes_eq)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNttBase (
  step_atom_ldpQ128_two16 step_atom_stpQ128_two16
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step (
  with_sub_front drop_sub_front bind_regs2 parseClosedNat37?
  FastNttAtomFacts buildFastNttAtomFacts? mkHa2Proof? pc_step4
  evalPure_simdSshr8h_1 evalPure_simdSshr8h_11 evalPure_movz32_0 evalPure_mov64_xzr
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR18hStep (
  bnAt foldGoalBinomNtt evalPure_addImm64_sh0 evalPure_addImm64_sh12 evalPure_addShift64_lsl9
)

/-! ## 1. Direct Pre-Decoded Sub-Atom Stepper (`r18h_chunk_steps`) -/

private meta def bv128TypeR1 : Expr := mkApp (mkConst ``BitVec) (mkNatLit 128)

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

private meta def fastSpAlignedR1 (instExpr baseReg rbExpr : Expr) : MetaM Expr := do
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

private meta def regToExprR1 : Arm64.Reg → Expr
  | .gpr r => mkApp (mkConst ``Arm64.Reg.gpr) (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 5) (mkNatLit r.toNat))
  | .sp => mkConst ``Arm64.Reg.sp
  | .xzr => mkConst ``Arm64.Reg.xzr

private meta def gprIdxR1? : Arm64.Reg → Option Nat
  | .gpr r => if r.toNat < 31 then some r.toNat else none
  | .sp => some 31
  | .xzr => none

private meta partial def pullOneRightR1 (xs : Array Expr) (origChain : Expr) (idx : Nat) :
    Expr × Expr × Array Expr :=
  if idx == 0 || xs.size <= 1 then
    (origChain, mkApp (mkConst ``Carbon.Entails.refl) origChain, xs)
  else if idx == 1 && xs.size == 2 then
    let (a, b) := (xs[0]!, xs[1]!)
    (mkApp2 (mkConst ``Carbon.sepConj) b a, mkApp2 (mkConst ``Encaps1SampleBase.sep_swap_pair) a b, #[b, a])
  else if idx == 1 then
    let (a, b, rXs) := (xs[0]!, xs[1]!, xs.extract 2 xs.size)
    let r := Encaps1SampleMeta.mkSepChainI rXs
    (mkApp2 (mkConst ``Carbon.sepConj) b (mkApp2 (mkConst ``Carbon.sepConj) a r),
     mkApp3 (mkConst ``Encaps1SampleBase.sep_swap_head) a b r, #[b, a] ++ rXs)
  else
    let head := xs[0]!; let tail := xs.extract 1 xs.size
    let tailChain := origChain.cleanupAnnotations.getArg! 1
    let (pulledTail, hTail, newTail) := pullOneRightR1 tail tailChain (idx - 1)
    let b := pulledTail.getArg! 0; let remTail := pulledTail.getArg! 1
    let mid := mkApp2 (mkConst ``Carbon.sepConj) head pulledTail
    let out := mkApp2 (mkConst ``Carbon.sepConj) b (mkApp2 (mkConst ``Carbon.sepConj) head remTail)
    let h1 := mkAppN (mkConst ``Carbon.sepConj_mono_right) #[head, tailChain, pulledTail, hTail]
    let h2 := mkApp3 (mkConst ``Encaps1SampleBase.sep_swap_head) head b remTail
    (out, mkAppN (mkConst ``Carbon.Entails.trans) #[origChain, mid, out, h1, h2],
     #[b, head] ++ newTail.extract 1 newTail.size)

private meta def fastFinishRbR1 (contGoal : MVarId) (baseExpr : Expr) (curOff : Nat)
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

private meta def stepDirectR18h (dCache : IO.Ref (ExprMap Expr)) (mvarId : MVarId)
    (c : FastNttAtomFacts) : MetaM MVarId :=
  mvarId.withContext do
    let mkDec (prop : Expr) : MetaM Expr := do
      if let some h := (← dCache.get)[prop]? then return h
      let some h ← mkCheckedDecideProof? prop | throwError "r18h: decide failed on {prop}"
      dCache.modify (·.insert prop h); return h
    let goalTy := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    unless goalTy.isAppOfArity ``Carbon.Reaches 4 do throwError "r18h: expected Reaches"
    let (onExit, pcOrig, P, post) := (goalTy.getArg! 0, goalTy.getArg! 1, goalTy.getArg! 2, goalTy.getArg! 3)
    let pC := P.cleanupAnnotations
    let ctx0 := pC.getArg! 0; let p1 := (pC.getArg! 1).cleanupAnnotations
    let regsAtom := p1.getArg! 0; let restChain := p1.getArg! 1
    let (ctxC, regsC) := (ctx0.cleanupAnnotations, regsAtom.cleanupAnnotations)
    unless ctxC.isAppOfArity ``CodeAtomLoaded 2 && regsC.isAppOfArity ``Carbon.regsOwn 1 do
      throwError "r18h: expected `CodeAtomLoaded ∗ regsOwn ∗ R`"
    let (atomExpr, plExpr, rbExpr) := (ctxC.getArg! 0, ctxC.getArg! 1, regsC.getArg! 0)
    let rbC := rbExpr.cleanupAnnotations
    let f34 := rbC.getAppArgs.extract 0 34
    let svArgs := (rbC.getArg! 34).cleanupAnnotations.getAppArgs
    let some (_, _, curOff, hPcEq?) ← parseAtomPc? pcOrig | throwError "r18h: bad PC"
    let kWord := curOff / 4
    let some (inst, instExpr, hDecLit) := c.decoded[kWord]!
      | throwError "r18h: undecoded instruction at {fmtHexOff curOff}"
    let wLit := c.wordLits[kWord]!
    let baseExpr := mkApp2 (mkConst ``Carbon.ObjLink.LinkPlacement.atomAddr) plExpr
      (mkApp (mkConst ``Carbon.ObjLink.CodeAtom.id) atomExpr)
    let targetPc ← mkAppM ``HAdd.hAdd #[baseExpr, mkBv64OfNat curOff]
    let hCode0 := mkApp (mkConst ``Carbon.Entails.refl) ctx0
    let hLeLit ← mkDec (← mkAppM ``LE.le #[mkNatLit (curOff + 4), mkNatLit c.base.atomLen])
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
        let hC ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv128TypeR1 cLit)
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
      if let some dstIdx := gprIdxR1? rd then if rd != .sp then
        pureHit? := some (mkAppN (mkConst ``evalPure_movz32_0) #[targetPc, regToExprR1 rd, mkBv 16 imm16.toNat, rbExpr],
          mkRb (f34.set! dstIdx (mkBv64OfNat imm16.toNat)) svArgs)
    | .logicalShift .W64 .ORR rd .xzr rm .LSL 0 =>
      if let some dstIdx := gprIdxR1? rd then if rd != .sp then
        if let some srcVal := (if rm == .xzr then some (mkBv64OfNat 0) else (gprIdxR1? rm).map (f34[·]!)) then
          pureHit? := some (mkAppN (mkConst ``evalPure_mov64_xzr) #[targetPc, regToExprR1 rd, regToExprR1 rm, rbExpr],
            mkRb (f34.set! dstIdx srcVal) svArgs)
    | .addSubImm .W64 .ADD rd rn imm12 sh =>
      if let (some dstIdx, some srcIdx) := (gprIdxR1? rd, gprIdxR1? rn) then if rd != .sp then
        let immVal := if sh then imm12.toNat <<< 12 else imm12.toNat
        let imm64E := mkBv64OfNat immVal
        let rdE := regToExprR1 rd; let rnE := regToExprR1 rn
        let hrd ← mkDec (← mkAppM ``Ne #[rdE, mkConst ``Arm64.Reg.sp])
        let zextE := mkApp3 (mkConst ``BitVec.zeroExtend) (mkNatLit 12) (mkNatLit 64) (mkBv 12 imm12.toNat)
        let lhsE ← if sh then mkAppM ``HShiftLeft.hShiftLeft #[zextE, mkNatLit 12] else Pure.pure zextE
        let himmEq ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Type imm64E) (← mkEq lhsE imm64E)
        let lem := if sh then ``evalPure_addImm64_sh12 else ``evalPure_addImm64_sh0
        let sumE ← mkAppM ``HAdd.hAdd #[f34[srcIdx]!, imm64E]
        pureHit? := some (mkAppN (mkConst lem) #[targetPc, rdE, rnE, mkBv 12 imm12.toNat, imm64E, rbExpr, hrd, himmEq],
          mkRb (f34.set! dstIdx sumE) svArgs)
    | .addSubShift .W64 .ADD rd rn rm .LSL 9 =>
      if let (some dstIdx, some nIdx, some mIdx) := (gprIdxR1? rd, gprIdxR1? rn, gprIdxR1? rm) then
        if rd != .sp && rn != .sp && rm != .sp then
          let (rdE, rnE, rmE) := (regToExprR1 rd, regToExprR1 rn, regToExprR1 rm)
          let hrd ← mkDec (← mkAppM ``Ne #[rdE, mkConst ``Arm64.Reg.sp])
          let hrn ← mkDec (← mkAppM ``Ne #[rnE, mkConst ``Arm64.Reg.sp])
          let hrm ← mkDec (← mkAppM ``Ne #[rmE, mkConst ``Arm64.Reg.sp])
          let shM ← mkAppM ``HShiftLeft.hShiftLeft #[f34[mIdx]!, mkNatLit 9]
          let sumE ← mkAppM ``HAdd.hAdd #[f34[nIdx]!, shM]
          pureHit? := some (mkAppN (mkConst ``evalPure_addShift64_lsl9) #[targetPc, rdE, rnE, rmE, rbExpr, hrd, hrn, hrm],
            mkRb (f34.set! dstIdx sumE) svArgs)
    | _ => Pure.pure ()
    if let some (hEval, rbN) := pureHit? then
      let arrGoal ← prepPcOnly
      let contGoal ← applyStepLemma arrGoal ``Carbon.ObjLink.step_atom_pure_noReloc (baseArgs.push (`heval, hEval))
      return (← fastFinishRbR1 contGoal baseExpr curOff rbN)
    let restAtoms := Encaps1SampleMeta.collectAtomsI restChain
    let isRightAssoc := restChain.cleanupAnnotations == Encaps1SampleMeta.mkSepChainI restAtoms
    let wrapCtxRegs := fun (rIn rOut hR : Expr) =>
      let pMid := mkApp2 (mkConst ``Carbon.sepConj) regsAtom rOut
      let hRegs := mkAppN (mkConst ``Carbon.sepConj_mono_right) #[regsAtom, rIn, rOut, hR]
      mkAppN (mkConst ``Carbon.sepConj_mono_right) #[ctx0, mkApp2 (mkConst ``Carbon.sepConj) regsAtom rIn, pMid, hRegs]
    let prepPerm1 (idx : Nat) : MetaM MVarId := do
      let (outR, hPerm) ← if isRightAssoc then
          let (oR, hR, _) := pullOneRightR1 restAtoms restChain idx
          Pure.pure (oR, wrapCtxRegs restChain oR hR)
        else
          let mut rem : Array Expr := #[]
          for i in [:restAtoms.size] do if i != idx then rem := rem.push restAtoms[i]!
          let oR := Encaps1SampleMeta.mkSepChainI (#[restAtoms[idx]!] ++ rem)
          let tgtP := mkApp2 (mkConst ``Carbon.sepConj) ctx0 (mkApp2 (mkConst ``Carbon.sepConj) regsAtom oR)
          Pure.pure (oR, ← Encaps1SampleMeta.proveDirectPermI P tgtP)
      let targetPre := mkApp2 (mkConst ``Carbon.sepConj) ctx0 (mkApp2 (mkConst ``Carbon.sepConj) regsAtom outR)
      let curG ← prepPcOnly
      let mPre ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Carbon.Reaches) onExit targetPc targetPre post)
      curG.assign (mkAppN (mkConst ``Carbon.Reaches.mono_pre) #[onExit, targetPc, P, targetPre, post, hPerm, mPre])
      return mPre.mvarId!
    let prepPerm2 (idx1 idx2 : Nat) : MetaM MVarId := do
      let (outR, hPerm) ← if isRightAssoc && restAtoms.size > 2 then
          let (chain1, h1, xs1) := pullOneRightR1 restAtoms restChain idx1
          let a1 := chain1.getArg! 0; let rem1 := chain1.getArg! 1
          let idx2' := if idx2 > idx1 then idx2 - 1 else idx2
          let (chain2, h2, _) := pullOneRightR1 (xs1.extract 1 xs1.size) rem1 idx2'
          let oR := mkApp2 (mkConst ``Carbon.sepConj) a1 chain2
          let hStep2 := mkAppN (mkConst ``Carbon.sepConj_mono_right) #[a1, rem1, chain2, h2]
          let hR := mkAppN (mkConst ``Carbon.Entails.trans) #[restChain, chain1, oR, h1, hStep2]
          Pure.pure (oR, wrapCtxRegs restChain oR hR)
        else
          let mut rem : Array Expr := #[]
          for i in [:restAtoms.size] do if i != idx1 && i != idx2 then rem := rem.push restAtoms[i]!
          let oR := Encaps1SampleMeta.mkSepChainI (#[restAtoms[idx1]!, restAtoms[idx2]!] ++ rem)
          let tgtP := mkApp2 (mkConst ``Carbon.sepConj) ctx0 (mkApp2 (mkConst ``Carbon.sepConj) regsAtom oR)
          Pure.pure (oR, ← Encaps1SampleMeta.proveDirectPermI P tgtP)
      let targetPre := mkApp2 (mkConst ``Carbon.sepConj) ctx0 (mkApp2 (mkConst ``Carbon.sepConj) regsAtom outR)
      let curG ← prepPcOnly
      let mPre ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Carbon.Reaches) onExit targetPc targetPre post)
      curG.assign (mkAppN (mkConst ``Carbon.Reaches.mono_pre) #[onExit, targetPc, P, targetPre, post, hPerm, mPre])
      return mPre.mvarId!
    match inst with
    | .ldpSimd .Q128 vt1 vt2 (.Offset base imm) | .stpSimd .Q128 vt1 vt2 (.Offset base imm) =>
      let isStp := match inst with | .stpSimd .. => true | _ => false
      let some bIdx := gprIdxR1? base | throwError "r18h: bad base reg"
      let (baseReg, immE, immNat) := (regToExprR1 base, mkBv64OfNat imm.toNat, imm.toNat)
      let baseVal := f34[bIdx]!.cleanupAnnotations
      let hSp ← fastSpAlignedR1 instExpr baseReg rbExpr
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
        | throwError "r18h: missing two16 slots at {baseVal} + {immNat}"
      if idx1 == idx2 || (!isStp && dq1 != dq2) then throwError "r18h: invalid two16 slot pair"
      let hA1 ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Type pAddr1)
        (← mkEq (← mkAppM ``HAdd.hAdd #[mkApp2 (mkConst ``Carbon.MachineRegs.readReg64) rbExpr baseReg, immE]) pAddr1)
      let some hA2 ← mkHa2Proof? pAddr1 pAddr2 | throwError "r18h: bad pair addr"
      let arrGoal ← prepPerm2 idx1 idx2
      if !isStp then
        let contGoal ← applyStepLemma arrGoal ``step_atom_ldpQ128_two16
          (baseArgs ++ #[(`hsp, hSp), (`ha1, hA1), (`ha2, hA2)])
        return (← fastFinishRbR1 contGoal baseExpr curOff (mkRb f34 ((svArgs.set! vt1.toNat old1).set! vt2.toNat old2)))
      else
        let (vtVal1, vtVal2) := (svArgs[vt1.toNat]!, svArgs[vt2.toNat]!)
        let hV1 ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv128TypeR1 vtVal1)
          (← mkEq (mkApp2 (mkConst ``Carbon.MachineRegs.readVReg128) rbExpr (mkBv 5 vt1.toNat)) vtVal1)
        let hV2 ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv128TypeR1 vtVal2)
          (← mkEq (mkApp2 (mkConst ``Carbon.MachineRegs.readVReg128) rbExpr (mkBv 5 vt2.toNat)) vtVal2)
        let contGoal ← applyStepLemma arrGoal ``step_atom_stpQ128_two16
          (baseArgs ++ #[(`hsp, hSp), (`ha1, hA1), (`ha2, hA2), (`hv1, hV1), (`hv2, hV2)])
        return (← fastFinishRbR1 contGoal baseExpr curOff rbExpr)
    | .ldrSimd .Q128 vt (.Offset base imm) | .strSimd .Q128 vt (.Offset base imm) =>
      let isStr := match inst with | .strSimd .. => true | _ => false
      let some bIdx := gprIdxR1? base | throwError "r18h: bad base reg"
      let (baseReg, immE, immNat) := (regToExprR1 base, mkBv64OfNat imm.toNat, imm.toNat)
      let baseVal := f34[bIdx]!.cleanupAnnotations
      let hSp ← fastSpAlignedR1 instExpr baseReg rbExpr
      let mut ptsHit? : Option (Nat × Expr × Expr) := none
      for i in [:restAtoms.size] do
        let a := restAtoms[i]!.cleanupAnnotations
        if a.isAppOfArity ``Carbon.ptsTo 3 then
          let (pAddr, pDq, pBs) := (a.getArg! 0, a.getArg! 1, (a.getArg! 2).cleanupAnnotations)
          if pBs.isAppOfArity ``Arm64.leBytes128 1 && (!isStr || pDq.cleanupAnnotations.isConstOf ``Carbon.Dfrac.full) &&
             parseSlotBaseOff? pAddr == some (baseVal, immNat) then
            ptsHit? := some (i, pAddr, pBs.getArg! 0); break
      let some (ptsIdx, pAddr, oldVal) := ptsHit?
        | throwError "r18h: missing q128 slot at {baseVal} + {immNat}"
      let hAddr ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Type pAddr)
        (← mkEq (← mkAppM ``HAdd.hAdd #[mkApp2 (mkConst ``Carbon.MachineRegs.readReg64) rbExpr baseReg, immE]) pAddr)
      let arrGoal ← prepPerm1 ptsIdx
      if !isStr then
        let hAd := mkAppN (mkConst ``Ntt768SimdMoves.evalMemReadAddr_ldrQ128_addr) #[targetPc, mkBv 5 vt.toNat, baseReg, immE, pAddr, rbExpr, hAddr]
        let hFin := mkAppN (mkConst ``Ntt768SimdMoves.evalMemReadFinish_ldrQ128_leBytes128) #[targetPc, mkBv 5 vt.toNat, baseReg, immE, rbExpr, oldVal]
        let contGoal ← applyStepLemma arrGoal ``Carbon.step_atom_memRead_noReloc
          (baseArgs ++ #[(`hsp, hSp), (`had, hAd), (`hlen, mkApp (mkConst ``Carbon.length_leBytes128) oldVal), (`hfin, hFin)])
        return (← fastFinishRbR1 contGoal baseExpr curOff (mkRb f34 (svArgs.set! vt.toNat oldVal)))
      else
        let vtVal := svArgs[vt.toNat]!
        let hVal ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv128TypeR1 vtVal)
          (← mkEq (mkApp2 (mkConst ``Carbon.MachineRegs.readVReg128) rbExpr (mkBv 5 vt.toNat)) vtVal)
        let hEval := mkAppN (mkConst ``Ntt768SimdMoves.evalMemWrite_strQ128_addr) #[targetPc, mkBv 5 vt.toNat, baseReg, immE, pAddr, rbExpr, vtVal, hAddr, hVal]
        let contGoal ← applyStepLemma arrGoal ``Carbon.step_atom_memWrite_ptsTo_noReloc
          (baseArgs ++ #[(`hsp, hSp), (`heval, hEval), (`hlen, mkApp2 (mkConst ``Ntt768SimdMoves.leBytes128_len_eq) oldVal vtVal)])
        return (← fastFinishRbR1 contGoal baseExpr curOff rbExpr)
    | _ => throwError "r18h: unsupported instruction {instExpr} at {fmtHexOff curOff}"

private meta def latchFpsrR1 (mvarId0 : MVarId) : MetaM MVarId := do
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

private meta def atStopOffR1 (goal : MVarId) (stopOff : Nat) : MetaM Bool :=
  goal.withContext do
    let gTy := (← instantiateMVars (← goal.getType)).cleanupAnnotations
    if gTy.isAppOfArity ``Carbon.Reaches 4 then
      if let some (_, _, curOff, _) ← parseAtomPc? (gTy.getArg! 1) then
        return curOff == stopOff
    return false

private meta def runR18hChunkCut (dCache : IO.Ref (ExprMap Expr)) (mvarId0 : MVarId)
    (stopOff? : Option Nat) (maxSteps : Nat) (c : FastNttAtomFacts) :
    MetaM (MVarId × Nat × Bool × Option Exception) := do
  if let some stopOff := stopOff? then
    if (← atStopOffR1 mvarId0 stopOff) then return (mvarId0, 0, true, none)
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
        if (← atStopOffR1 subGoal stopOff) then reachedStop := true; break
      let savedStep ← saveState
      try
        subGoal ← stepDirectR18h dCache subGoal c
        stepsDone := stepsDone + 1
        if stepsDone % 8 == 0 then subGoal ← foldGoalBinomNtt dCache subGoal
      catch err => restoreState savedStep; lastErr? := some err; break
    if stepsDone == 0 then restoreState savedBefore; return (mvarId0, 0, false, lastErr?)
    subGoal ← foldGoalBinomNtt dCache subGoal
    if let some stopOff := stopOff? then
      if (← atStopOffR1 subGoal stopOff) then reachedStop := true
    let (pcEnd, PEnd) ← subGoal.withContext do
      let endTy := (← instantiateMVars (← subGoal.getType)).cleanupAnnotations
      let (pcE, pE) := (endTy.getArg! 1, endTy.getArg! 2)
      unless (← isDefEq mPcNext pcE) && (← isDefEq mPNext pE) do throwError "r18h: chunk unify failed"
      subGoal.assign (mkApp3 (mkConst ``Carbon.Reaches.refl) onExit pcE pE)
      Pure.pure (← instantiateMVars pcE, ← instantiateMVars pE)
    let (chunkPrf, chunkTy) := (← instantiateMVars mChunk, ← instantiateMVars rawChunkTy)
    let mNext ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Carbon.Reaches) onExit pcEnd PEnd post)
    let cutBody := mkAppN (mkConst ``Carbon.Reaches.cut_at) #[onExit, pc0, pcEnd, P0, PEnd, post, .bvar 0, mNext]
    mvarId0.assign (mkApp (Expr.lam `_hChunk chunkTy cutBody .default) chunkPrf)
    return (← latchFpsrR1 mNext.mvarId!, stepsDone, reachedStop, lastErr?)

meta def r18hChunkStepsCore (mvarId0 : MVarId) (chunkSize : Nat := 48) (maxChunks : Nat := 32)
    (stopOff? : Option Nat := none) : MetaM MVarId :=
  withStepperRecDepth <| withDeepSliceMode do
    let mut curGoal ← normGoalRegsInPlace mvarId0 (etaBareFVar := false)
    let dCache ← IO.mkRef ({} : ExprMap Expr)
    let some c ← buildFastNttAtomFacts? dCache curGoal
      | throwError "r18h_chunk_steps: failed to build FastNttAtomFacts"
    let mut chunksDone := 0; let mut totalSteps := 0; let mut lastErr? : Option Exception := none
    while chunksDone < maxChunks do
      if let some stopOff := stopOff? then
        if (← atStopOffR1 curGoal stopOff) then break
      let (nextGoal, stepsInChunk, reachedStop, err?) ←
        runR18hChunkCut dCache curGoal stopOff? chunkSize c
      curGoal ← foldGoalBinomNtt dCache nextGoal
      if err?.isSome then lastErr? := err?
      if stepsInChunk == 0 then
        if stopOff?.isNone && totalSteps == 0 then
          if let some err := lastErr? then throw err
        break
      totalSteps := totalSteps + stepsInChunk; chunksDone := chunksDone + 1
      if reachedStop || stepsInChunk < chunkSize then break
    if let some stopOff := stopOff? then
      unless (← atStopOffR1 curGoal stopOff) do
        curGoal.withContext do
          let endPc := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations.getArg! 1
          let atMsg ← match ← parseAtomPc? endPc with
            | some (_, _, curOff, _) => Pure.pure m!"offset {fmtHexOff curOff}"
            | none => Pure.pure m!"PC `{endPc}`"
          match lastErr? with
          | some err => throwError "r18h_chunk_steps: stopped early at {atMsg} before {fmtHexOff stopOff}: {err.toMessageData}"
          | none => throwError "r18h_chunk_steps: reached chunk limit at {atMsg} before {fmtHexOff stopOff}"
    curGoal ← curGoal.withContext do
      let gTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
      let (onExit, pcE, pE, post) := (gTy.getArg! 0, gTy.getArg! 1, gTy.getArg! 2, gTy.getArg! 3)
      let pC := pE.cleanupAnnotations
      if pC.isAppOfArity ``Carbon.sepConj 2 && (pC.getArg! 1).cleanupAnnotations.isAppOfArity ``Carbon.sepConj 2 then
        let (subE, regsE, restE) := (pC.getArg! 0, (pC.getArg! 1).cleanupAnnotations.getArg! 0, (pC.getArg! 1).cleanupAnnotations.getArg! 1)
        let rAtoms := Encaps1SampleMeta.collectAtomsI restE
        if let some ctxIdx := rAtoms.findIdx? (fun a => a.cleanupAnnotations.isAppOfArity ``Encaps1LoadedCtx 1) then
          if ctxIdx > 0 && restE.cleanupAnnotations == Encaps1SampleMeta.mkSepChainI rAtoms then
            let (outR, hR, _) := pullOneRightR1 rAtoms restE ctxIdx
            let pMid := mkApp2 (mkConst ``Carbon.sepConj) regsE outR
            let hRegs := mkAppN (mkConst ``Carbon.sepConj_mono_right) #[regsE, restE, outR, hR]
            let hPerm := mkAppN (mkConst ``Carbon.sepConj_mono_right) #[subE, mkApp2 (mkConst ``Carbon.sepConj) regsE restE, pMid, hRegs]
            let tgtP := mkApp2 (mkConst ``Carbon.sepConj) subE pMid
            let mNext ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Carbon.Reaches) onExit pcE tgtP post)
            curGoal.assign (mkAppN (mkConst ``Carbon.Reaches.mono_pre) #[onExit, pcE, pE, tgtP, post, hPerm, mNext])
            return mNext.mvarId!
      return curGoal
    return curGoal

elab "r18h_chunk_steps" "to" off:num : tactic => withMainContext do
  replaceMainGoal [← r18hChunkStepsCore (← getMainGoal) 48 32 (some off.getNat)]

/-! ## 2. Unrolled Layer 7 + Stages `8h` (`+0x3c2c .. +0x4898`, `795` insns) -/

private def bnSlotsFrom (base : BitVec 64) (u : Fin 32 → BitVec 128) (startOff k : Nat) : Nat → SepProp
  | 0 => Carbon.emp
  | n + 1 =>
    ptsTo (base + BitVec.ofNat 64 startOff) .full (leBytes128 (bnAt u k)) ∗
    bnSlotsFrom base u (startOff + 16) (k + 1) n

private theorem polySlots128_in_eq_bnSlots (sp : BitVec 64) (v : Fin 32 → BitVec 128) :
    polySlots128 (sp + 0x10d0#64) .full v = bnSlotsFrom sp v 0x10d0 0 32 := by
  have haux : ∀ off k n, vecSlotsFrom (sp + 0x10d0#64) .full v off k n =
      bnSlotsFrom sp v (0x10d0 + off) k n := by
    intro off k n; induction n generalizing off k with
    | zero => rfl
    | succ m ih =>
      dsimp only [vecSlotsFrom, bnSlotsFrom]
      rw [ih (off + 16) (k + 1), BitVec.add_assoc, ← BitVec.ofNat_add,
          show 0x10d0 + off + 16 = 0x10d0 + (off + 16) by omega]
      rfl
  exact haux 0 0 32

private theorem bnSlots_out_eq_polySlots128 (outBase : BitVec 64) (u : Fin 32 → BitVec 128) :
    bnSlotsFrom outBase u 0 0 32 = polySlots128 outBase .full u := by
  have haux : ∀ off k n, bnSlotsFrom outBase u off k n = vecSlotsFrom outBase .full u off k n := by
    intro off k n; induction n generalizing off k with
    | zero => rfl
    | succ m ih => dsimp only [bnSlotsFrom, vecSlotsFrom]; rw [ih (off + 16) (k + 1)]; rfl
  exact haux 0 0 32

attribute [local irreducible] bnAt vecBinomLayer7 vecStage8h

private theorem parent_len_ser : encapsulate1SerializedAtom.bytes.length = 31732 := rfl

private def r18hs0 : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x3c2c 0x2ac
private def r18hs1 : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x3ed8 0x2b4
private def r18hs2 : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x418c 0x388
private def r18hs3 : List (BitVec 8) := slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x4514 0x384

private theorem cal_r18hs0 (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 280 r18hs0) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x3c2c#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 280) (start := 0x3c2c) (len := 0x2ac) rfl (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) (by decide))
private theorem cal_r18hs1 (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 281 r18hs1) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x3ed8#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 281) (start := 0x3ed8) (len := 0x2b4) rfl (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) (by decide))
private theorem cal_r18hs2 (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 282 r18hs2) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x418c#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 282) (start := 0x418c) (len := 0x388) rfl (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) (by decide))
private theorem cal_r18hs3 (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 283 r18hs3) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x4514#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 283) (start := 0x4514) (len := 0x384) rfl (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) (by decide))

private theorem sub_pc_adv (pl : LinkPlacement) (idx : Nat) (bs : List (BitVec 8))
    (s len e : BitVec 64) (h : s + len = e) :
    (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + s)).atomAddr (subAtom idx bs).id + len =
      pl.atomAddr encapsulate1SerializedAtom.id + e := by
  change (pl.atomAddr encapsulate1SerializedAtom.id + s) + len = _
  rw [BitVec.add_assoc, h]

/-- Preserved GPRs across `+0x3c2c .. +0x4898`. -/
@[expose] def R18hPreserved (rb rb' : MachineRegs) : Prop :=
  rb'.sp = rb.sp ∧ rb'.x1 = rb.x1 ∧ rb'.x2 = rb.x2 ∧ rb'.x3 = rb.x3 ∧ rb'.x4 = rb.x4 ∧
  rb'.x5 = rb.x5 ∧ rb'.x6 = rb.x6 ∧ rb'.x7 = rb.x7 ∧ rb'.x8 = rb.x8 ∧ rb'.x10 = rb.x10 ∧
  rb'.x11 = rb.x11 ∧ rb'.x12 = rb.x12 ∧ rb'.x13 = rb.x13 ∧ rb'.x14 = rb.x14 ∧ rb'.x15 = rb.x15 ∧
  rb'.x16 = rb.x16 ∧ rb'.x18 = rb.x18 ∧ rb'.x19 = rb.x19 ∧ rb'.x20 = rb.x20 ∧ rb'.x21 = rb.x21 ∧
  rb'.x22 = rb.x22 ∧ rb'.x23 = rb.x23 ∧ rb'.x24 = rb.x24 ∧ rb'.x25 = rb.x25 ∧ rb'.x26 = rb.x26 ∧
  rb'.x27 = rb.x27 ∧ rb'.x28 = rb.x28 ∧ rb'.x29 = rb.x29 ∧ rb'.x30 = rb.x30

/-- Steps the unrolled Layer 7 + Stages `8h` block (`+0x3c2c .. +0x4898`, `795` insns), computing
`polySlots128 outBase .full (vecBinomAfter8 v)` and freeing `sp + 0x5c0..0x750` and
`sp + 0x10d0..0x12d0` back to `ptsToUninit`. -/
theorem step_p2_ntt8h {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {sp outBase : BitVec 64} {i : Nat} {rb : MachineRegs}
    {v : Fin 32 → BitVec 128} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : sp.toNat % 16 = 0)
    (hrb : rb = { p2OuterRegs rb pl sp i with x18 := BitVec.ofNat 64 (i + 1) })
    (hout : ((sp + 12288#64) + 192#64) + (BitVec.ofNat 64 i <<< 9) = outBase)
    (hcont : ∀ rb' : MachineRegs, R18hPreserved rb rb' →
      rb'.x0 = 0#64 → rb'.x9 = rb.x8 → rb'.x17 = outBase →
      rb'.simd.v15 = 0x03020302030203020100010001000100#128 →
      rb'.simd.v19 = dup8x16 0x0d01#16 →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x4898#64)
        (Encaps1LoadedCtx pl ∗ regsOwn rb' ∗
          ptsTo (sp + 0x5b0#64) .full libcrux_ml_kem_cst16_off190Atom.bytes ∗
          ptsToUninit (sp + 0x5c0#64) 0x190 ∗
          ptsToUninit (sp + 0x10d0#64) 0x200 ∗
          polySlots128 outBase .full (vecBinomAfter8 v) ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x3c2c#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗
        ptsTo (sp + 0x5b0#64) .full libcrux_ml_kem_cst16_off190Atom.bytes ∗
        ptsToUninit (sp + 0x5c0#64) 0x190 ∗
        polySlots128 (sp + 0x10d0#64) .full v ∗
        ptsToUninit outBase 0x200 ∗ R) post := by
  have hp1 : ∀ {a b c d e f rest : SepProp},
      (a ∗ b ∗ c ∗ d ∗ e ∗ f ∗ rest) = (d ∗ f ∗ a ∗ b ∗ c ∗ e ∗ rest) := by
    intro a b c d e f rest; sep_perm
  rw [hp1,
      show sp + 0x5c0#64 = sp + BitVec.ofNat 64 (16 * 92) from rfl,
      show (0x190 : Nat) = 16 * 25 from rfl]
  refine Encaps1SampleBase.materialize_rawSlots16 sp 92 25 (by decide) fun fSc => ?_
  have hp2 : ∀ {sc out rest : SepProp}, (sc ∗ out ∗ rest) = (out ∗ sc ∗ rest) := by
    intro sc out rest; sep_perm
  rw [hp2,
      show ptsToUninit outBase 0x200 = ptsToUninit (outBase + BitVec.ofNat 64 (16 * 0)) (16 * 32) by
        rw [Nat.mul_zero, BitVec.add_zero]]
  refine Encaps1SampleBase.materialize_rawSlots16 outBase 0 32 (by decide) fun fOut => ?_
  have hp3 : ∀ {out sc a b rest : SepProp}, (out ∗ sc ∗ a ∗ b ∗ rest) = (a ∗ b ∗ sc ∗ out ∗ rest) := by
    intro out sc a b rest; sep_perm
  rw [hp3, cst190_bytes_eq, polySlots128_in_eq_bnSlots sp v]
  dsimp only [Encaps1SampleBase.rawSlots16, bnSlotsFrom, Nat.reduceMul, Nat.reduceAdd, Nat.add_zero]
  conv => arg 3; arg 2; arg 1; rw [hrb]
  dsimp only [p2OuterRegs]
  rcases hr_s : rb.simd with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
    v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
  apply with_sub_front (cal_r18hs0 pl)
  conv => arg 2; rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x3c2c#64 = (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x3c2c#64)).atomAddr (subAtom 280 r18hs0).id from rfl]
  r18h_chunk_steps to 0x2ac
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv pl 280 r18hs0 0x3c2c#64 0x2ac#64 0x3ed8#64 rfl]
  apply with_sub_front (cal_r18hs1 pl)
  conv => arg 2; rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x3ed8#64 = (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x3ed8#64)).atomAddr (subAtom 281 r18hs1).id from rfl]
  r18h_chunk_steps to 0x2b4
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv pl 281 r18hs1 0x3ed8#64 0x2b4#64 0x418c#64 rfl]
  rw [hout]
  apply with_sub_front (cal_r18hs2 pl)
  conv => arg 2; rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x418c#64 = (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x418c#64)).atomAddr (subAtom 282 r18hs2).id from rfl]
  r18h_chunk_steps to 0x388
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv pl 282 r18hs2 0x418c#64 0x388#64 0x4514#64 rfl]
  apply with_sub_front (cal_r18hs3 pl)
  conv => arg 2; rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x4514#64 = (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x4514#64)).atomAddr (subAtom 283 r18hs3).id from rfl]
  r18h_chunk_steps to 0x384
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv pl 283 r18hs3 0x4514#64 0x384#64 0x4898#64 rfl]
  sponge_free_range sp 0x5c0 0x750
  sponge_free_range sp 0x10d0 0x12d0
  have hfold_out : bnSlotsFrom outBase (vecBinomAfter8 v) 0 0 32 =
      polySlots128 outBase .full (vecBinomAfter8 v) :=
    bnSlots_out_eq_polySlots128 outBase (vecBinomAfter8 v)
  dsimp only [vecBinomAfter8, bnSlotsFrom, Nat.reduceAdd, Nat.add_zero] at hfold_out
  simp only [Carbon.sepConj_emp] at hfold_out
  have hp_free : ∀ {f1 f2 c r rest : SepProp}, (f1 ∗ f2 ∗ c ∗ r ∗ rest) = (c ∗ r ∗ f1 ∗ f2 ∗ rest) := by
    intro f1 f2 c r rest; sep_perm
  rw [hp_free, ← cst190_bytes_eq]
  apply bind_regs2; intro rb' hrb'
  have hpres : R18hPreserved rb rb' := by
    subst hrb'; conv => lhs; rw [hrb]
    dsimp only [R18hPreserved, p2OuterRegs]
    ((repeat refine ⟨rfl, ?_⟩); rfl)
  have hx9 : rb'.x9 = rb.x8 := by
    subst hrb'; conv => rhs; rw [hrb]
    rfl
  refine Reaches.mono_pre ?_
    (hcont rb' hpres (by subst hrb'; rfl) hx9 (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl))
  simp only [Carbon.emp_sepConj]
  dsimp only [vecBinomAfter8]
  rw [← hfold_out]
  invntt_frame

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR18h
