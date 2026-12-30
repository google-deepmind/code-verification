/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval -- proof-setup: allow-public-import
public meta import Lean
public meta import ProofLib.Arm64
public meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval -- proof-setup: allow-public-import

/-!
# Chunked AdvSIMD Stepper Tactics (`LibsignalBinary.Proofs.Crypto.MlKem.SimdStep`)

Provides `mlkem_step` and `mlkem_chunk_steps` extending `AtomSep.sym_chunk_steps` with the pure
AdvSIMD evaluator bridges in `SimdEval` (`LibsignalBinary`).
-/

set_option autoImplicit false

public meta section

namespace LibsignalBinary.Proofs.Crypto.MlKem.SimdStep

open Lean Meta Elab Tactic
open AtomSep (flattenSepConj)
open AtomSep.SymExecImpl (parseAtomPc? resolveCodeAtomAndCtx evalClosedBitVecNat?
  mkCheckedDecideProof? preReduceConcreteRegs findRegsOwnInAtoms mkBv64OfNat
  evalUnfoldDecls evalRewriteLemmas runSimpWith rearrangeReachesGoal applyStepLemma
  finishStepCont symStepCore normGoalRegsInPlace bv64Type withStepperRecDepth
  withDeepSliceMode fmtHexOff)
open AtomSep.BlockChunkImpl (LatchMode isGoalAtAtomStopOff latchGoalRegsIfNeeded parseSymChunkKVs)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdEval (
  evalSimdThreeSamePure?_sqdmulh_4s
  evalSimdThreeSamePure?_mul_8h
  evalSimdThreeSamePure?_mla_8h
  evalSimdThreeSamePure?_mls_8h
  evalSimdThreeSamePure?_bit_16b
  evalSimdImmShiftPure?_usra_2d
  evalSimdImmShiftPure?_sshr_8h
  evalSimdImmShiftPure?_shrn_4h_16
  evalSimdTwoRegMiscPure?_xtn_4h
)

/-- `O(1)` header-bypass proof of `Arm64.decode wLit = some instExpr` using `SimdEval.decode_*_eq`
    lemmas (visible in all `MlKem` consumers), returning `none` only if uncovered. -/
def mkFastDecodeProofCore? (wU32 : UInt32) (wLit instExpr : Expr) : MetaM (Option Expr) := do
  let optInstr := mkApp (mkConst ``Option [Level.zero]) (mkConst ``Arm64.Instr)
  let someInst := mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Arm64.Instr) instExpr
  if !(← getEnv).contains ``SimdEval.decode_simdThreeSame_eq then return none
  let bv32Ty := mkApp (mkConst ``BitVec) (mkNatLit 32)
  let hf := mkApp2 (mkConst ``Eq.refl [Level.one]) optInstr someInst
  let hF := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.false)
  let mk2 := fun (nm : Name) (val : UInt32) =>
    let vl := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit val.toNat)
    mkAppN (mkConst nm) #[wLit, instExpr, mkApp2 (mkConst ``Eq.refl [Level.one]) bv32Ty vl, hf]
  let mk3 := fun (nm : Name) (val : UInt32) =>
    let vl := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit val.toNat)
    mkAppN (mkConst nm) #[wLit, instExpr, mkApp2 (mkConst ``Eq.refl [Level.one]) bv32Ty vl, hF, hf]
  let mk5 := fun (nm : Name) (val : UInt32) =>
    let vl := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit val.toNat)
    mkAppN (mkConst nm) #[wLit, instExpr, mkApp2 (mkConst ``Eq.refl [Level.one]) bv32Ty vl, hF, hF, hF, hf]
  if (wU32 &&& 0x1f800000) == 0x11000000 then return some (mk2 ``SimdEval.decode_addSubImm_eq 0x11000000)
  if (wU32 &&& 0x1f800000) == 0x12000000 then return some (mk2 ``SimdEval.decode_logicalImm_eq 0x12000000)
  if (wU32 &&& 0x1f800000) == 0x12800000 then return some (mk2 ``SimdEval.decode_moveWide_eq 0x12800000)
  if (wU32 &&& 0x1f800000) == 0x13000000 then return some (mk2 ``SimdEval.decode_bitfield_eq 0x13000000)
  if (wU32 &&& 0x7f800000) == 0x13800000 then return some (mk2 ``SimdEval.decode_extr_eq 0x13800000)
  if (wU32 &&& 0x7c000000) == 0x14000000 then return some (mk2 ``SimdEval.decode_branchImm_eq 0x14000000)
  if (wU32 &&& 0x7e000000) == 0x34000000 then return some (mk2 ``SimdEval.decode_cbz_eq 0x34000000)
  if (wU32 &&& 0x7e000000) == 0x36000000 then return some (mk2 ``SimdEval.decode_tbz_eq 0x36000000)
  if (wU32 &&& 0xff000010) == 0x54000000 then return some (mk2 ``SimdEval.decode_bCond_eq 0x54000000)
  if (wU32 &&& 0x1f000000) == 0x0a000000 then return some (mk2 ``SimdEval.decode_logicalShift_eq 0x0a000000)
  if (wU32 &&& 0x1f200000) == 0x0b000000 then return some (mk2 ``SimdEval.decode_addSubShift_eq 0x0b000000)
  if (wU32 &&& 0x1fe00000) == 0x0b200000 then return some (mk2 ``SimdEval.decode_addSubExt_eq 0x0b200000)
  if (wU32 &&& 0x1fe0fc00) == 0x1a000000 then return some (mk2 ``SimdEval.decode_addSubCarry_eq 0x1a000000)
  if (wU32 &&& 0x3fe00800) == 0x1a800000 then return some (mk2 ``SimdEval.decode_condSelect_eq 0x1a800000)
  if (wU32 &&& 0x7fff0000) == 0x5ac00000 then return some (mk2 ``SimdEval.decode_dataProc1_eq 0x5ac00000)
  if (wU32 &&& 0x7fe00000) == 0x1ac00000 && (wU32 &&& 0x7fe0e000) != 0x1ac04000 then
    return some (mk3 ``SimdEval.decode_dataProc2_eq 0x1ac00000)
  if (wU32 &&& 0x7f000000) == 0x1b000000 then return some (mk2 ``SimdEval.decode_dataProc3_eq 0x1b000000)
  if (wU32 &&& 0x3e000000) == 0x28000000 && (wU32 &&& 0x7f800000) != 0x28000000 then
    return some (mk3 ``SimdEval.decode_ldpStpGpr_eq 0x28000000)
  if (wU32 &&& 0x3f000000) == 0x39000000 && (wU32 &&& 0xffc00000) != 0xf9800000 then
    return some (mk3 ``SimdEval.decode_ldstUnsignedGpr_eq 0x39000000)
  if (wU32 &&& 0x3f000000) == 0x38000000 &&
     (wU32 &&& 0xffe00c00) != 0xf8800000 &&
     (wU32 &&& 0xffe00c00) != 0xf8a00800 &&
     (wU32 &&& 0x3f200c00) != 0x38200000 then
    return some (mk5 ``SimdEval.decode_ldstUnscaledPrePostRegGpr_eq 0x38000000)
  if (wU32 &&& 0x3e000000) == 0x2c000000 && (wU32 &&& 0x3f800000) != 0x2c000000 then
    return some (mk3 ``SimdEval.decode_simdLdpStpPair_eq 0x2c000000)
  if (wU32 &&& 0x3f000000) == 0x3d000000 then return some (mk2 ``SimdEval.decode_simdLdstUnsigned_eq 0x3d000000)
  if (wU32 &&& 0x3f000000) == 0x3c000000 then return some (mk2 ``SimdEval.decode_simdLdstUnscaledPrePostReg_eq 0x3c000000)
  if (wU32 &&& 0xbfdfd000) == 0x0d40c000 then return some (mk2 ``SimdEval.decode_simdLd1r_noPost_eq 0x0d40c000)
  if (wU32 &&& 0x7f20fc00) == 0x1e200000 then return some (mk2 ``SimdEval.decode_fmovGprVec_eq 0x1e200000)
  if (wU32 &&& 0x9f800400) == 0x0f000400 then return some (mk2 ``SimdEval.decode_simdImmShift_eq 0x0f000400)
  if (wU32 &&& 0xbfe08c00) == 0x0e000000 then return some (mk2 ``SimdEval.decode_simdTbl_eq 0x0e000000)
  if (wU32 &&& 0xffe0fc00) == 0x5e000400 then return some (mk2 ``SimdEval.decode_simdDupScalar_eq 0x5e000400)
  if (wU32 &&& 0x9fe08400) == 0x0e000400 then return some (mk2 ``SimdEval.decode_simdInsDup_eq 0x0e000400)
  if (wU32 &&& 0x9f200400) == 0x0e200400 then return some (mk2 ``SimdEval.decode_simdThreeSame_eq 0x0e200400)
  if (wU32 &&& 0x9f3e0c00) == 0x0e200800 then return some (mk2 ``SimdEval.decode_simdTwoRegMisc_eq 0x0e200800)
  if (wU32 &&& 0x9f3e0c00) == 0x0e300800 then return some (mk2 ``SimdEval.decode_simdAcrossLanes_eq 0x0e300800)
  if (wU32 &&& 0xbf208c00) == 0x0e000800 then return some (mk2 ``SimdEval.decode_simdPermute_eq 0x0e000800)
  if (wU32 &&& 0xbfe08400) == 0x2e000000 then return some (mk2 ``SimdEval.decode_simdExt_eq 0x2e000000)
  if (wU32 &&& 0x9f200c00) == 0x0e200000 && (wU32 &&& 0xbf20fc00) != 0x0e20e000 then
    return some (mk3 ``SimdEval.decode_simdThreeDiff_eq 0x0e200000)
  if (wU32 &&& 0xffe0f000) == 0xce608000 then return some (mk2 ``SimdEval.decode_cryptoSha512Reg3_eq 0xce608000)
  if (wU32 &&& 0xffc08000) == 0xce000000 then return some (mk2 ``SimdEval.decode_cryptoSha3FourReg_eq 0xce000000)
  if (wU32 &&& 0xffe00000) == 0xce800000 then return some (mk2 ``SimdEval.decode_cryptoXar_eq 0xce800000)
  if (wU32 &&& 0x9f000400) == 0x0f000000 && (wU32 &&& 0xffc0f400) != 0x0f809000 then
    return some (mk3 ``SimdEval.decode_simdElem_vec_eq 0x0f000000)
  return none

/-- `O(1)` header-bypass proof of `Arm64.decode wLit = some instExpr` (falls back to `decide`
    only for uncovered instruction classes or environments without `SimdEval`). -/
def mkFastDecodeProof (wU32 : UInt32) (wLit instExpr : Expr) : MetaM (Option Expr) := do
  if let some prf ← mkFastDecodeProofCore? wU32 wLit instExpr then
    return some prf
  let someInst := mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Arm64.Instr) instExpr
  mkCheckedDecideProof? (← mkEq (mkApp (mkConst ``Arm64.decode) wLit) someInst)

/-- `O(1)` header-bypass proof of `Arm64.decode wLit = some instExpr`, falling back to `Eq.refl`. -/
def mkFastDecodeProofOrRefl (wU32 : UInt32) (wLit instExpr : Expr) : MetaM Expr := do
  if let some prf ← mkFastDecodeProofCore? wU32 wLit instExpr then
    return prf
  let someInst := mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Arm64.Instr) instExpr
  mkExpectedTypeHint (← mkEqRefl someInst) (← mkEq (mkApp (mkConst ``Arm64.decode) wLit) someInst)

/-- `O(log K)` proof of `Arm64.word32OfBytesLE atomConst.bytes curOff = wLit` via
    `AtomSep.ObjLink.CodeWordTree.word32OfBytesLE_of_lookupRaw` (sharing the per-atom `_wtree`
    declaration with `symStepCore`), falling back to `Eq.refl` for small or non-const atoms. -/
def mkFastWord32EqProof (atomConst atomBytesExpr : Expr) (curOff : Nat) (wLit : Expr) : MetaM Expr := do
  let offLit := mkNatLit curOff
  let w0Expr := mkApp2 (mkConst ``Arm64.word32OfBytesLE) atomBytesExpr offLit
  if curOff % 4 == 0 then
    if let some (atomNm, _, tExpr, nWords) ← AtomSep.SymExecImpl.getAtomWordTreeData? atomConst then
      if curOff / 4 < nWords then
        try
          let prf ← Lean.withExporting (isExporting := false) do
            let (defNm, okNm) ← AtomSep.SymExecImpl.ensureAtomWordTreeDecl atomNm atomConst tExpr nWords
            let treeConst := mkConst defNm
            let treeOkConst := mkConst okNm
            let bv32Ty := mkApp (mkConst ``BitVec) (mkNatLit 32)
            let optBv32 := mkApp (mkConst ``Option [Level.zero]) bv32Ty
            let someW := mkApp2 (mkConst ``Option.some [Level.zero]) bv32Ty wLit
            let hAlign ← mkExpectedTypeHint
              (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit 0))
              (← mkEq (← mkAppM ``HMod.hMod #[offLit, mkNatLit 4]) (mkNatLit 0))
            let divExpr ← mkAppM ``HDiv.hDiv #[offLit, mkNatLit 4]
            let hLookup ← mkExpectedTypeHint
              (mkApp2 (mkConst ``Eq.refl [Level.one]) optBv32 someW)
              (← mkEq (mkApp2 (mkConst ``AtomSep.ObjLink.CodeWordTree.lookupRaw) treeConst divExpr) someW)
            Pure.pure (mkAppN (mkConst ``AtomSep.ObjLink.CodeWordTree.word32OfBytesLE_of_lookupRaw)
              #[atomConst, treeConst, mkNatLit nWords, offLit, wLit, treeOkConst, hAlign, hLookup])
          return prf
        catch _ => Pure.pure ()
  mkExpectedTypeHint (← mkEqRefl wLit) (← mkEq w0Expr wLit)

/-- `O(1)` header-bypass proof of `Arm64.decode w0 = some instExpr` via `w0 = wLit` + `mkFastDecodeProof`. -/
def mkFastDecodeWord0Proof (wU32 : UInt32) (w0 wLit instExpr : Expr)
    (atomConst? : Option (Expr × Nat) := none) : MetaM (Option Expr) := do
  if (← getEnv).contains ``SimdEval.decode_eq_of_word_eq then
    if let some hDecLit ← mkFastDecodeProofCore? wU32 wLit instExpr then
      let hW ← match atomConst? with
        | some (atomConst, curOff) =>
          mkFastWord32EqProof atomConst (mkApp (mkConst ``AtomSep.ObjLink.CodeAtom.bytes) atomConst) curOff wLit
        | none =>
          let bv32Ty := mkApp (mkConst ``BitVec) (mkNatLit 32)
          Pure.pure (mkApp2 (mkConst ``Eq.refl [Level.one]) bv32Ty wLit)
      return some (mkAppN (mkConst ``SimdEval.decode_eq_of_word_eq) #[w0, wLit, instExpr, hW, hDecLit])
  let someInst := mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Arm64.Instr) instExpr
  mkCheckedDecideProof? (← mkEq (mkApp (mkConst ``Arm64.decode) w0) someInst)

/-- Fallback single-instruction pure stepper handling extended `.simdImmShift`, `.simdThreeSame`,
    and `.simdTwoRegMisc` instructions via our `@[simp]` bridges and modified-immediate evaluation. -/
def tryStepMlkemPure? (mvarId : MVarId) : MetaM (Option MVarId) := do
  mvarId.withContext do
    let goalTy := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    unless goalTy.isAppOfArity ``AtomSep.Reaches 4 do return none
    let onExit := goalTy.getArg! 0
    let pcOrig := goalTy.getArg! 1
    let P := goalTy.getArg! 2
    let post := goalTy.getArg! 3
    let some (plExpr, atomIdExpr, curOff, hPcEq?) ← parseAtomPc? pcOrig
      | return none
    if curOff % 4 != 0 then return none
    let flat ← flattenSepConj P
    let some (atomExpr, ctx0, hCode0, _, ctxIdxs0) ←
      (try some <$> resolveCodeAtomAndCtx flat.atoms plExpr atomIdExpr none
       catch _ => Pure.pure none)
      | return none
    let relocW ← whnf (mkApp2 (mkConst ``AtomSep.ObjLink.relocSiteAt)
      (mkApp (mkConst ``AtomSep.ObjLink.CodeAtom.relocs) atomExpr) (mkNatLit curOff))
    unless relocW.isAppOfArity ``Option.none 1 do return none
    let w0 := mkApp2 (mkConst ``Arm64.word32OfBytesLE)
      (mkApp (mkConst ``AtomSep.ObjLink.CodeAtom.bytes) atomExpr) (mkNatLit curOff)
    let some wBv ← evalClosedBitVecNat? 32 w0
      | return none
    let wLit := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit wBv.toNat)
    let decW ← whnf (mkApp (mkConst ``Arm64.decode) wLit)
    unless decW.isAppOfArity ``Option.some 2 do return none
    let instExpr ← preReduceConcreteRegs (decW.getArg! 1)
    let instC := Expr.cleanupAnnotations instExpr
    let isTarget :=
      Expr.isAppOfArity instC ``Arm64.Instr.simdThreeSame 7 ||
      Expr.isAppOfArity instC ``Arm64.Instr.simdImmShift 7 ||
      Expr.isAppOfArity instC ``Arm64.Instr.simdTwoRegMisc 6
    unless isTarget do return none
    let hDec ← match ← mkFastDecodeWord0Proof wBv.toNat.toUInt32 w0 wLit instExpr (some (atomExpr, curOff)) with
      | some h => Pure.pure h
      | none =>
        mkExpectedTypeHint
          (mkApp2 (mkConst ``Eq.refl [Level.one])
            (mkApp (mkConst ``Option [Level.zero]) (mkConst ``Arm64.Instr))
            (mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Arm64.Instr) instExpr))
          (← mkEq (mkApp (mkConst ``Arm64.decode) w0)
            (mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Arm64.Instr) instExpr))
    let (regsIdx, rbExpr) ← findRegsOwnInAtoms flat.atoms ctxIdxs0
    let atomIdCanon := mkApp (mkConst ``AtomSep.ObjLink.CodeAtom.id) atomExpr
    let baseExpr := mkApp2 (mkConst ``AtomSep.ObjLink.LinkPlacement.atomAddr) plExpr atomIdCanon
    let targetPc ← mkAppM ``HAdd.hAdd #[baseExpr, mkBv64OfNat curOff]
    let env ← getEnv
    let mut thms : SimpTheorems := {}
    let extraUnfolds : Array Name := #[
      ``Arm64.evalSimdModImmExt, ``Arm64.advSimdExpandImm
    ]
    for nm in evalUnfoldDecls ++ extraUnfolds do
      if nm != ``AtomSep.evalSimdThreeSamePure? && nm != ``AtomSep.evalSimdImmShiftPure? &&
         nm != ``AtomSep.evalSimdTwoRegMiscPure? &&
         env.contains nm then
        thms := thms.addDeclToUnfoldCore nm
    let isModImm :=
      if Expr.isAppOfArity instC ``Arm64.Instr.simdImmShift 7 then
        Expr.cleanupAnnotations (Expr.getArg! instC 2) ==
          mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 4) (mkNatLit 0)
      else false
    if isModImm && env.contains ``AtomSep.evalSimdImmShiftPure? then
      thms := thms.addDeclToUnfoldCore ``AtomSep.evalSimdImmShiftPure?
    let extraRewrites : Array Name := #[
      ``AtomSep.evalSimdThreeSamePure?_sqdmulh_8h,
      ``AtomSep.evalSimdThreeSamePure?_sqrdmulh_8h,
      ``evalSimdThreeSamePure?_sqdmulh_4s,
      ``evalSimdThreeSamePure?_mul_8h,
      ``evalSimdThreeSamePure?_mla_8h,
      ``evalSimdThreeSamePure?_mls_8h,
      ``evalSimdThreeSamePure?_bit_16b,
      ``evalSimdImmShiftPure?_usra_2d,
      ``evalSimdImmShiftPure?_sshr_8h,
      ``evalSimdImmShiftPure?_shrn_4h_16,
      ``evalSimdTwoRegMiscPure?_xtn_4h,
      ``decide_true, ``decide_false
    ]
    for nm in evalRewriteLemmas ++ extraRewrites do
      if env.contains nm then
        thms ← thms.addConst nm
    let sCtx ← Simp.mkContext
      { zetaDelta := false, proj := true, iota := true, beta := true, zeta := true, decide := true }
      #[thms] {}
    let lhs := mkApp3 (mkConst ``AtomSep.evalPureInstr?) targetPc instExpr rbExpr
    let (out, hEval) ← runSimpWith lhs sCtx
    let outC := Expr.cleanupAnnotations out
    unless Expr.isAppOfArity outC ``Option.some 2 do return none
    let (arrGoal, _) ← rearrangeReachesGoal mvarId onExit pcOrig targetPc hPcEq? P post
      #[ctx0, mkApp (mkConst ``AtomSep.regsOwn) rbExpr] flat.atoms (ctxIdxs0 ++ #[regsIdx])
    let contGoal ← applyStepLemma arrGoal ``AtomSep.ObjLink.step_atom_pure_noReloc
      #[(`hctx, hCode0), (`hdec, hDec), (`heval, hEval)]
    let contNorm ← finishStepCont contGoal baseExpr curOff (normPcAndRegs := true)
    return some contNorm

def stepSingleMlkemInstr (mvarId : MVarId) : MetaM MVarId := do
  let saved ← saveState
  try
    symStepCore mvarId (isAutoLoop := true)
  catch err =>
    restoreState saved
    if let some g' ← tryStepMlkemPure? mvarId then
      return g'
    throw err

def runMlkemChunkCut (mvarId0 : MVarId) (initBaseExpr : Expr)
    (stopOff? : Option Nat) (maxSteps : Nat) (latchMode : LatchMode) :
    MetaM (MVarId × Nat × Bool × Option Exception) := do
  let curGoal ← normGoalRegsInPlace mvarId0 (etaBareFVar := false)
  if let some stopOff := stopOff? then
    if (← isGoalAtAtomStopOff curGoal initBaseExpr stopOff) then
      return (curGoal, 0, true, none)
  curGoal.withContext do
    let goalTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
    unless goalTy.isAppOfArity ``AtomSep.Reaches 4 do
      throwError "mlkem_chunk_steps: expected `Reaches` goal"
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
        subGoal ← stepSingleMlkemInstr subGoal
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
        throwError "mlkem_chunk_steps: internal error unifying chunk boundary state"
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

def mlkemChunkStepsCore (mvarId0 : MVarId) (chunkSize : Nat := 64) (maxChunks : Nat := 256)
    (stopOff? : Option Nat := none) (latchMode : LatchMode := .auto) : MetaM MVarId :=
  withStepperRecDepth <| withDeepSliceMode do
    let mut curGoal ← normGoalRegsInPlace mvarId0 (etaBareFVar := false)
    let initBaseExpr ← curGoal.withContext do
      let goalTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
      let some (initPl, initAtomId, _, _) ← parseAtomPc? (goalTy.getArg! 1)
        | throwError "mlkem_chunk_steps: PC is not at `pl.atomAddr <id> [+ <off>]`"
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
        runMlkemChunkCut curGoal initBaseExpr stopOff? chunkSize latchMode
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
            throwError "mlkem_chunk_steps: stopped early at {atMsg} before {fmtHexOff stopOff}: {err.toMessageData}"
          | none =>
            throwError "mlkem_chunk_steps: reached chunk limit at {atMsg} before {fmtHexOff stopOff}"
    return curGoal

elab "mlkem_step" : tactic => withMainContext do
  let g ← getMainGoal
  let g' ← withStepperRecDepth (withDeepSliceMode (stepSingleMlkemInstr g))
  replaceMainGoal [g']

syntax (name := mlkemChunkStepsTac)
  "mlkem_chunk_steps" (" (" symChunkKV,* ")")? (ppSpace colGt &"to" ppSpace colGt num)? : tactic

@[tactic mlkemChunkStepsTac]
def evalMlkemChunkSteps : Tactic := fun stx => withRef stx <| withMainContext do
  let (kvs, stopOff?) ← match stx with
    | `(tactic| mlkem_chunk_steps ( $[$ks:symChunkKV],* ) to $off:num) =>
      Pure.pure (ks, some off.getNat)
    | `(tactic| mlkem_chunk_steps ( $[$ks:symChunkKV],* )) =>
      Pure.pure (ks, none)
    | `(tactic| mlkem_chunk_steps to $off:num) =>
      Pure.pure (#[], some off.getNat)
    | `(tactic| mlkem_chunk_steps) =>
      Pure.pure (#[], none)
    | _ => throwUnsupportedSyntax
  let (chunkSize, maxChunks, latchMode) ← parseSymChunkKVs kvs
  let g ← getMainGoal
  let g' ← mlkemChunkStepsCore g chunkSize maxChunks stopOff? latchMode
  replaceMainGoal [g']

end LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
