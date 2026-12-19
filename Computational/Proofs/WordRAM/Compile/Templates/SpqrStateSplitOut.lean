/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.SpqrSplitTypes -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.SignalMsgOut -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecord -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineGhostStateSplit -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineSpqrStateJoin -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesSpqrOutV1 -- proof-setup: allow-public-import
meta import Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble
meta import Lean
import Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline
import Computational.Proofs.WordRAM.Compile.AutoCodec.Micro

/-!
# Macro-free `spqrStateSplit` output materializer (`Templates/SpqrStateSplitOut`, lane L1c)

Untrusted. Standalone relocatable Word-RAM output materializer `spqrSplitOut rHpBase w dst oOut`
(`2571` instructions, `0` wide bits / `SmallP N` at `64 ≤ N, w ≤ N`) for
`AtomicPureOp.spqrStateSplit` (`B 32 → .opt spqrStatePartsT`), consuming `FlatSpqrSlots` at
`64 ≤ w`.
-/

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.SpqrStateSplitOut

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond Fits
  wordsFor unpackWords)
open _root_.ReductionDsl (Sig Ty AtomicSort atomicSig B U32 U64 BV256 spqrParamsT spqrVnT
  spqrPrevEntryT spqrDirT spqrEpochLinkT spqrChainT spqrStatePartsT spqrParamsToV spqrVnToV
  spqrDirToV spqrChainToV e2eReadU32BE splitSpqrPrev)
open _root_.CryptoGames.HKDF (bytesToKey32)
open _root_.CryptoVerification.E2E (Bytes)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (execs execs_queries AgreeOn Repr_mono Repr_stable)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallP smallP_append)
open Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4 (maxFields)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (InstrTouchedBelow InstrsTouchedBelow)
open Computational.Proofs.WordRAM.Compile.InlineWordOps2 (fits_of_le64 wordBlob_repr)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (and_two_pow_sub_one
  and_two_pow_sub_one_lt shift_one_lt shift_mask_full)
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (sb rdVal rdVal_lt rdVal_sb
  rdVal_testBit memW memW_other sb_memW_lt sb_memW_field memW_inv unpackWords_eq_iff_sb
  testBit_false_of_lt_pow)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF
  u1 u2 u3 u4 u5 wrCode wrCode_length copyLoop copyLoop_length CopyInv copyLoop_detBT4 Keep)
open Computational.Proofs.WordRAM.Compile.Templates.BlobCopy (fl fl_cons fl_length encode_eq_fl
  enc8_length wordsFor_eq)
open Computational.Proofs.WordRAM.Compile.Templates.BytesOps (enc_len enc_gD_last)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (div_lt_wordsFor)
open Computational.Proofs.WordRAM.Compile.Templates.DeconvLoop (dB deframe deframe_length)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (iteCode iteCode_length
  fits_64 DetTAt DetT DetTB noMemAll_touchedBelow detT_straight_mk detTAt_intro detTAt_done
  detTAt_mono detTAt_reidx detTAt_seq detTAt_straight detTAt_straight_end detTAt_noMem_end
  detTAt_step_detT detTAt_step_detT_end detTAt_step_detTB detTAt_step_detTB_end
  detTAt_step_detBT4Ex detTAt_ite_true1 detTAt_ite_false detTAt_ite_true_seq
  detTAt_ite_false_seq detTAt_for_fixed csym_reg_keep detTAt_csym detTAt_csym_end
  detTAt_csym_ns detTAt_csym_ns_end detT_csym_mk sepBases_one detTAt_csym_sep
  detTAt_csym_sep_end upd_add_ne upd_add_ne0 sTB sTBe sT sTe)
open Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecord (wrK_detT sp_wrCode
  sp_rdCode sp_lebLen)
open Computational.Proofs.WordRAM.Compile.InlineGhostStateSplit (Repr_mono_hb TailListInv
  tailListInv_tail_lt tailListInv_init tailListInv_transfer tailListInv_snoc tailListInv_finish
  encode_bytesToKey32_eq_deframe)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrSplitTypes (SliceRef FlatParams
  FlatVn FlatDir FlatLink FlatChain FlatPqState readDirAt readLinkAt slotsToFlat rSpqrOk
  FlatSpqrSlots)
open Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec (SymRegs SymMem SymExpr
  SafeAllObls TouchAllObls)
open Computational.Proofs.WordRAM.Compile.AutoCodec.Micro (blkSplit loopParts repr_congr_val
  repr_upd_outside upd_ne_eq upd_self_eq)
open Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesSpqrOutV1 (BitRegs BlobEnv OutCtx
  OI OutInv V1Slots V1Keep vk_refl vk_sub vk_trans vk_upd vk_slot vk_agree vk_of_lt vk_upd_single
  vk_ne bitRegs_goto bitRegs_of_eq bitRegs_sym_keep buildOptV1Code_length buildOptV1_detTB
  bytes_repr div_le_pred_div_succ ldScr_length ldSlotLo_detT ldSlotLo_length outInv_goto
  outInv_of_keep outInv_sym_ns outInv_sym_scr outInv_sym_scr_hp outInv_sym_upd repr_some_mk
  sCurPos sb_slice_eq scr_ne sliceRef_bytes_length sliceRef_bytes_take stScr_detT stScr_length
  v1HeapEnd v1HeapEnd_bounds)

local macro:65 a:term:65 " +++ " b:term:66 : term =>
  `(($a : List (RAMInstr numRegs)) ++ ($b : List (RAMInstr numRegs)))

private meta def isNatLikeType (ty : Lean.Expr) : Bool :=
  let h := ty.cleanupAnnotations.getAppFn
  h.isConstOf ``Nat || h.isConstOf ``Int || h.isConstOf ``Fin

private meta partial def isArithProp (ty : Lean.Expr) : Bool :=
  let ty := ty.cleanupAnnotations
  let h := ty.getAppFn
  if h.isConstOf ``Eq || h.isConstOf ``Ne || h.isConstOf ``LE.le ||
     h.isConstOf ``LT.lt || h.isConstOf ``GE.ge || h.isConstOf ``GT.gt then
    let args := ty.getAppArgs
    args.size >= 1 && isNatLikeType args[0]!
  else if h.isConstOf ``Not then
    let args := ty.getAppArgs
    args.size == 1 && isArithProp args[0]!
  else if h.isConstOf ``And || h.isConstOf ``Or then
    let args := ty.getAppArgs
    args.size == 2 && (isArithProp args[0]! || isArithProp args[1]!)
  else false

private meta def hasRamAccess (e : Lean.Expr) : Bool :=
  (e.find? fun t => match t with
    | .const n _ => let s := n.getString!; s == "mem" || s == "regs" || s == "update"
    | _ => false).isSome

private meta def fvarsOverlap (a b : Lean.FVarIdSet) : Bool :=
  a.any fun fv => b.contains fv

private meta def pmOmegaCore (g : Lean.MVarId) : Lean.MetaM Unit := do
  if (← Lean.Meta.withReducibleAndInstances do
      let saved ← Lean.saveState
      try g.assumption; return true
      catch _ => Lean.restoreState saved; return false) then
    return
  if (← Lean.Meta.withReducible do
      let saved ← Lean.saveState
      try g.refl; return true
      catch _ => Lean.restoreState saved; return false) then
    return
  let isFalseGoal := (← Lean.instantiateMVars (← g.getType)).cleanupAnnotations.isConstOf ``False
  let g ← if isFalseGoal then pure g else do
    let some g' ← g.falseOrByContra | return
    pure g'
  g.withContext do
    let type ← g.getType
    let lctx ← Lean.getLCtx
    let tryFacts (facts : List Lean.Expr) : Lean.MetaM Bool := do
      let saved ← Lean.saveState
      try
        let g' ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar type
        Lean.Elab.Tactic.Omega.omega facts g'.mvarId! {}
        let prf ← Lean.instantiateMVars g'
        g.assign prf
        return true
      catch _ =>
        Lean.restoreState saved
        return false
    let mut negFVar? : Option Lean.FVarId := none
    if !isFalseGoal then
      for decl in lctx do
        if decl.isImplementationDetail then continue
        negFVar? := some decl.fvarId
    let mut cands : Array (Lean.Expr × Lean.FVarIdSet × Bool × Bool) := #[]
    for decl in lctx do
      if decl.isImplementationDetail then continue
      if some decl.fvarId == negFVar? then continue
      let ty ← Lean.instantiateMVars decl.type
      if !(← Lean.Meta.isProp ty) then continue
      if !isArithProp ty then continue
      let fvs := (Lean.collectFVars {} ty).fvarSet
      let isAnd := ty.cleanupAnnotations.getAppFn.isConstOf ``And
      let isRam := hasRamAccess ty
      cands := cands.push (decl.toExpr, fvs, !isAnd, !isRam)
    if let some negFVar := negFVar? then
      let negExpr := Lean.mkFVar negFVar
      let negTy ← Lean.instantiateMVars (← Lean.Meta.inferType negExpr)
      if (← tryFacts [negExpr]) then return
      let goalRam := hasRamAccess negTy
      let seed0 := (Lean.collectFVars {} negTy).fvarSet
      let mut t1a : Array Lean.Expr := #[negExpr]
      let mut t1b : Array Lean.Expr := #[negExpr]
      let mut fvs1 := seed0
      for (e, fvs, nonAnd, nonRam) in cands do
        if (nonRam || goalRam) && fvarsOverlap fvs seed0 then
          t1b := t1b.push e
          if nonAnd then t1a := t1a.push e
          fvs1 := fvs.foldl (init := fvs1) fun acc fv => acc.insert fv
      if t1a.size > 1 && (← tryFacts t1a.toList) then return
      if t1b.size > t1a.size && (← tryFacts t1b.toList) then return
      let mut t2 : Array Lean.Expr := #[negExpr]
      for (e, fvs, _, nonRam) in cands do
        if (nonRam || goalRam) && fvarsOverlap fvs fvs1 then
          t2 := t2.push e
      if t2.size > t1b.size && (← tryFacts t2.toList) then return
      let mut t3 : Array Lean.Expr := #[negExpr]
      for (e, _, _, nonRam) in cands do
        if nonRam then t3 := t3.push e
      if t3.size > t2.size && (← tryFacts t3.toList) then return
      let mut t4 : Array Lean.Expr := #[negExpr]
      for (e, _, _, _) in cands do
        t4 := t4.push e
      if (← tryFacts t4.toList) then return
    else
      let mut t3 : Array Lean.Expr := #[]
      for (e, _, _, nonRam) in cands do
        if nonRam then t3 := t3.push e
      if t3.size > 0 && (← tryFacts t3.toList) then return
      let mut t4 : Array Lean.Expr := #[]
      for (e, _, _, _) in cands do
        t4 := t4.push e
      if t4.size > 0 && (← tryFacts t4.toList) then return
    let allHyps := (← Lean.getLocalHyps).toList
    let g' ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar type
    Lean.Elab.Tactic.Omega.omega allHyps g'.mvarId! {}
    let prf ← Lean.instantiateMVars g'
    g.assign prf

local syntax (name := pmOmegaTac) "pm_omega" : tactic

@[local tactic pmOmegaTac]
private meta def elabPmOmega : Lean.Elab.Tactic.Tactic
  | `(tactic| pm_omega) => Lean.Elab.Tactic.liftMetaFinishingTactic pmOmegaCore
  | _ => Lean.Elab.throwUnsupportedSyntax

public section

export Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesSpqrOutV1 (add5BytesLenBody add5BytesLenLoop addMod64Code buildOptV1Code bytesFldLenCode)
export Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesSpqrOutV1 (calcAuthAndUcLenCode calcChkBody calcChkLenCode calcChkLoop calcEncDecLenCode)
export Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesSpqrOutV1 (closeBytesBlobCode emitCByteReg emitCByteWriteArm emitCFramedBytes emitCFramedPrep)
export Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesSpqrOutV1 (emitCLit emitCRepBody emitCRepLoop emitCRepSlices emitCSliceUncond)
export Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesSpqrOutV1 (emitCSubHdr emitCU64RegTag emitCVar emitCVarBody emitCVarLoop)
export Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesSpqrOutV1 (emitCVarStep emitEncDecPhaseBody emitEncDecPhaseLoop emitPhaseRepBody emitPhaseRepLoop)
export Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesSpqrOutV1 (emitPhaseScBody emitPhaseScLoop emitUc5BytesBody emitUc5BytesLoop emitV1EncDecCode)
export Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesSpqrOutV1 (emitV1OuterHdr emitV1UcCode ldScr ldSlotHi ldSlotLo)
export Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesSpqrOutV1 (loadDecKeyByte mask64XACode openV1OutCode repActiveProbe rev3Body)
export Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesSpqrOutV1 (rev3Loop revAll3Code revAndSumLoop revNodeBody revSlowCode)
export Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesSpqrOutV1 (revSlowInner sAuthL sChkL sCur sDecFwd)
export Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesSpqrOutV1 (sDecL sDecSum sDirCtr sDirNxt sDirPtr)
export Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesSpqrOutV1 (sEncL sEntCnt sEntHdr sEntRem sEntTl)
export Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesSpqrOutV1 (sLnkHdr sLnkIdx sLnkTl sPolFwd sPolSum)
export Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesSpqrOutV1 (sPtsFwd sPtsSum sRem sRes sSide)
export Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesSpqrOutV1 (sSndOpt sTmp0 sTmp1 sTmp2 sTmp3)
export Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesSpqrOutV1 (sTmp4 sUcL stScr u64FldLenCode v1EmptyArm)
export Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesSpqrOutV1 (v1NonZeroArm v1NoneArm)

/-! ## 1. Step/heap bound & pure `toParts` / wire / bit-packing characterizations -/

@[expose] def spqrOutBound (st : FlatPqState) : Nat :=
  17 * (st.v1.encPts.length + st.v1.encPolys.length + st.v1.decPts.length) +
  (st.v1.encPts.map SliceRef.len).sum + (st.v1.encPolys.map SliceRef.len).sum +
  (st.v1.decPts.map SliceRef.len).sum + 14000000

/-! ## 2. Stage 2/3 & top-level relocatable code blocks, `@[simp]` lengths, and `sp_spqrSplitOut` -/

section Code

@[expose] def spqrOutNone (dst : Nat) : List (RAMInstr numRegs) :=
  [.const u1 0, .const u2 dst, .bin .add u2 regFp u2, .store u2 u1]

@[expose] def initSomeCode : List (RAMInstr numRegs) :=
  [.const u4 64, .bin .add xF xF u4, .bin .add xF xF u4] +++ stScr sRes regHp +++
  [.const u1 1, .bin .add u2 regHp u1, .store regHp u2, .const u1 2, .bin .add u2 regHp u1,
   .const u1 3, .bin .add u3 regHp u1, .store u2 u3, .const u1 5, .bin .add regHp regHp u1]

@[expose] def initBitRegsCode (w : Nat) : List (RAMInstr numRegs) :=
  [.const u4 1, .const xW w, .bin .sub xMask xW u4, .bin .shiftLeft u2 u4 xMask,
   .bin .sub xMask u2 u4, .bin .add xMask u2 xMask, .const xB 9, .bin .shiftLeft xB u4 xB,
   .bin .sub xB xB u4]

@[expose] def allocWordBlobCode (L : Nat) : List (RAMInstr numRegs) :=
  [.copy u2 regHp, .const u3 L, .store u2 u3, .const u4 1, .bin .add u3 u2 u4, .store u3 xA,
   .const u4 2, .bin .add regHp regHp u4]

@[expose] def allocClampedSliceCode (capVal o : Nat) : List (RAMInstr numRegs) :=
  ldSlotLo 0 xA +++
  [.const u1 capVal, .bin .sub u2 xE u1, .bin .sub u3 xE u2, .const u4 9, .bin .mul xS xS u4,
   .bin .mul u3 u3 u4, .bin .add xE xS u3, .const u4 1, .bin .add xD regHp u4, .const xP 0,
   .store xD xP] +++
  copyLoop (o + 16) +++ closeBytesBlobCode

@[expose] def buildOptParamsCode (slotPres o : Nat) : List (RAMInstr numRegs) :=
  ldSlotLo slotPres xA +++ [.const u1 0] +++
  iteCode (.eq xA u1)
    (ldSlotLo (slotPres + 1) xA +++ allocWordBlobCode 32 +++ stScr sTmp3 u2 +++
     ldSlotLo (slotPres + 2) xA +++ allocWordBlobCode 32 +++ ldScr sTmp3 u1 +++
     [.copy u3 regHp, .const u4 1, .bin .add u4 u3 u4, .store u3 u4, .store u4 u1,
      .const u5 1, .bin .add u4 u4 u5, .store u4 u2, .const u5 3, .bin .add regHp regHp u5,
      .copy u2 u3])
    [.const u2 0] (o + 6)

@[expose] def buildOptVnCode (w o : Nat) : List (RAMInstr numRegs) :=
  initBitRegsCode w +++ ldSlotLo 1 xA +++ [.const u1 0] +++
  iteCode (.eq xA u1)
    (ldSlotLo 2 xS +++ ldSlotLo 3 xE +++ allocClampedSliceCode 64 (o + 26) +++ stScr sTmp0 u2 +++
     ldSlotLo 4 xA +++ allocWordBlobCode 32 +++ stScr sTmp1 u2 +++
     ldSlotLo 5 xA +++ allocWordBlobCode 32 +++ stScr sTmp2 u2 +++
     buildOptParamsCode 6 (o + 122) +++
     [.copy u3 regHp, .const u4 1, .bin .add u1 u3 u4, .store u3 u1] +++
     ldScr sTmp0 u4 +++ [.store u1 u4, .const u4 2, .bin .add u1 u3 u4, .const u4 3,
      .bin .add u4 u3 u4, .store u1 u4] +++
     ldScr sTmp1 u1 +++ [.store u4 u1, .const u1 4, .bin .add u1 u3 u1, .const u4 5,
      .bin .add u4 u3 u4, .store u1 u4] +++
     ldScr sTmp2 u1 +++ [.store u4 u1, .const u1 6, .bin .add u1 u3 u1, .store u1 u2,
      .const u4 7, .bin .add regHp u3 u4] +++
     ldScr sRes u2 +++ [.const u4 3, .bin .add u2 u2 u4, .store u2 u3])
    (ldScr sRes u2 +++ [.const u4 3, .bin .add u2 u2 u4, .const u1 0, .store u2 u1]) (o + 15)

@[expose] def rd36FastCode : List (RAMInstr numRegs) :=
  [.bin .div u1 xS xW, .bin .mod u2 xS xW, .bin .add u1 xA u1, .load u3 u1,
   .bin .and u3 u3 xMask, .bin .shiftRight u3 u3 u2, .const u4 1, .bin .add u1 u1 u4,
   .load u1 u1, .bin .shiftLeft u5 u4 u2, .bin .sub u5 u5 u4, .bin .and u1 u1 u5,
   .bin .sub u5 xW u2, .bin .shiftLeft u1 u1 u5, .bin .or u3 u3 u1, .bin .and u3 u3 xE]

@[expose] def packBE32Code : List (RAMInstr numRegs) :=
  [.bin .shiftRight u1 u3 u4, .bin .and u1 u1 xB, .const u5 24, .bin .shiftLeft u1 u1 u5,
   .const u5 10, .bin .shiftRight u2 u3 u5, .bin .and u2 u2 xB, .const u5 16,
   .bin .shiftLeft u2 u2 u5, .bin .or u1 u1 u2, .const u5 19, .bin .shiftRight u2 u3 u5,
   .bin .and u2 u2 xB, .const u5 8, .bin .shiftLeft u2 u2 u5, .bin .or u1 u1 u2,
   .const u5 28, .bin .shiftRight u2 u3 u5, .bin .or u1 u1 u2]

@[expose] def packLE32Code : List (RAMInstr numRegs) :=
  [.bin .shiftRight u1 u3 u4, .bin .and u1 u1 xB, .const u5 10, .bin .shiftRight u2 u3 u5,
   .bin .and u2 u2 xB, .const u5 8, .bin .shiftLeft u2 u2 u5, .bin .or u1 u1 u2,
   .const u5 19, .bin .shiftRight u2 u3 u5, .bin .and u2 u2 xB, .const u5 16,
   .bin .shiftLeft u2 u2 u5, .bin .or u1 u1 u2, .const u5 28, .bin .shiftRight u2 u3 u5,
   .const u5 24, .bin .shiftLeft u2 u2 u5, .bin .or u3 u1 u2]

@[expose] def bv256Body : List (RAMInstr numRegs) :=
  rd36FastCode +++ packLE32Code +++ wrCode +++
  [.const u5 32, .bin .add xP xP u5, .const u5 36, .bin .add xS xS u5]

@[expose] def bv256Loop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq xP regHp) (oL + 55) :: (bv256Body +++ [.jump oL])

@[expose] def prevEntryBody (oB : Nat) : List (RAMInstr numRegs) :=
  rd36FastCode +++ packBE32Code +++
  [.const u5 36, .bin .add xS xS u5, .copy u2 regHp, .const u3 32, .store u2 u3,
   .const u4 1, .bin .add u3 u2 u4, .store u3 u1, .const u4 2, .bin .add regHp regHp u4] +++
  stScr sTmp3 u2 +++
  [.const u4 1, .bin .add xD regHp u4, .const xP 0, .store xD xP, .bin .add regHp xB u4] +++
  bv256Loop (oB + 53) +++
  [.const u4 1, .bin .sub u2 xD u4, .store u2 xP, .bin .div u3 xB xW,
   .bin .add regHp xD u3, .bin .add regHp regHp u4] +++
  ldScr sTmp3 u1 +++
  [.copy u3 regHp, .store u3 u1, .const u4 1, .bin .add u1 u3 u4, .store u1 u2,
   .const u4 2, .bin .add u2 u3 u4, .store u2 u3, .const u4 1, .bin .add u1 u2 u4,
   .const u5 0, .store u1 u5] +++
  ldScr sEntTl u4 +++ [.store u4 u2] +++ stScr sEntTl u1 +++
  [.const u4 4, .bin .add regHp u3 u4] +++
  ldScr sEntRem u3 +++ [.const u4 1, .bin .sub u3 u3 u4] +++ stScr sEntRem u3 +++ [.const u4 0]

@[expose] def prevEntryLoop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq u3 u4) (oL + 149) :: (prevEntryBody (oL + 1) +++ [.jump oL])

@[expose] def buildOptDirCode (o : Nat) : List (RAMInstr numRegs) :=
  ldScr sDirPtr u2 +++ [.load xA u2, .const u1 0] +++
  iteCode (.eq xA u1)
    (ldScr sDirPtr u2 +++ [.const u4 1, .bin .add u2 u2 u4, .load xA u2] +++
     allocWordBlobCode 32 +++ stScr sDirCtr u2 +++
     [.const u4 1, .const xB 9, .bin .shiftLeft xB u4 xB, .bin .sub xB xB u4] +++
     ldScr sDirPtr u2 +++ [.const u4 2, .bin .add u3 u2 u4, .load xS u3, .const u4 3,
      .bin .add u3 u2 u4, .load xE u3] +++
     allocClampedSliceCode 64 (o + 36) +++ stScr sDirNxt u2 +++ ldScr sDirPtr u2 +++
     [.const u4 4, .bin .add u3 u2 u4, .load xS u3, .const u4 5,
      .bin .add u3 u2 u4, .load xE u3] +++
     stScr sTmp0 xS +++ stScr sTmp1 xE +++
     [.const u4 36, .bin .div u1 xE u4, .const u2 36, .const u5 61, .bin .mul u2 u2 u5,
      .const u5 5, .bin .add u2 u2 u5, .bin .sub u3 u1 u2, .bin .sub u3 u1 u3] +++
     stScr sEntCnt u3 +++ stScr sEntRem u3 +++
     [.copy u1 regHp, .const u4 0, .store u1 u4, .const u5 1, .bin .add u2 u1 u5,
      .store u2 u4, .const u5 2, .bin .add regHp u1 u5] +++
     stScr sEntHdr u1 +++ stScr sEntTl u2 +++ ldSlotLo 0 xA +++
     [.const u4 9, .bin .mul xS xS u4, .const xB 15, .const u5 4, .bin .shiftLeft u2 xB u5,
      .bin .add xB u2 xB, .const u4 1, .const u5 36, .bin .shiftLeft xE u4 u5,
      .bin .sub xE xE u4] +++
     ldScr sEntRem u3 +++ [.const u4 0] +++ prevEntryLoop (o + 163) +++
     ldScr sEntHdr u1 +++ ldScr sEntCnt u2 +++ [.store u1 u2] +++
     [.const u4 1, .const xB 9, .bin .shiftLeft xB u4 xB, .bin .sub xB xB u4] +++
     ldScr sTmp0 u1 +++ ldScr sEntCnt u2 +++
     [.const u4 36, .bin .mul u2 u2 u4, .bin .add xS u1 u2] +++
     ldScr sTmp1 u1 +++ [.bin .sub xE u1 u2] +++ allocClampedSliceCode 35 (o + 336) +++
     [.copy u3 regHp, .const u4 1, .bin .add u1 u3 u4, .store u3 u1] +++
     ldScr sDirCtr u4 +++ [.store u1 u4, .const u4 2, .bin .add u1 u3 u4, .const u4 3,
      .bin .add u4 u3 u4, .store u1 u4] +++
     ldScr sDirNxt u1 +++ [.store u4 u1, .const u1 4, .bin .add u1 u3 u1, .const u4 5,
      .bin .add u4 u3 u4, .store u1 u4] +++
     ldScr sEntHdr u1 +++ [.store u4 u1, .const u1 6, .bin .add u1 u3 u1, .store u1 u2,
      .const u4 7, .bin .add regHp u3 u4, .copy u2 u3])
    [.const u2 0] (o + 5)

@[expose] def linkSideBody (oB : Nat) : List (RAMInstr numRegs) :=
  ldScr sLnkIdx u1 +++ ldScr sSide u2 +++
  [.const u4 12, .bin .mul u1 u1 u4, .const u4 6, .bin .mul u2 u2 u4, .bin .add u1 u1 u2,
   .const u4 20, .bin .add u1 u1 u4, .const u4 64, .bin .sub u3 xF u4, .bin .sub u3 u3 u4,
   .bin .add u3 u3 u1] +++
  stScr sDirPtr u3 +++ buildOptDirCode (oB + 20) +++ ldScr sSide xA +++ [.const u1 0] +++
  iteCode (.eq xA u1)
    (ldScr sSndOpt u1 +++
     [.copy u3 regHp, .store u3 u1, .const u4 1, .bin .add u1 u3 u4, .store u1 u2,
      .const u4 2, .bin .add u2 u3 u4, .store u2 u3, .const u4 1, .bin .add u1 u2 u4,
      .const u5 0, .store u1 u5] +++
     ldScr sLnkTl u4 +++ [.store u4 u2] +++ stScr sLnkTl u1 +++
     [.const u4 4, .bin .add regHp u3 u4])
    (stScr sSndOpt u2) (oB + 455) +++
  ldScr sSide u2 +++ [.const u4 1, .bin .add u2 u2 u4] +++ stScr sSide u2 +++ [.const u4 2]

@[expose] def linkSideLoop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq u2 u4) (oL + 495) :: (linkSideBody (oL + 1) +++ [.jump oL])

@[expose] def linksOuterBody (oB : Nat) : List (RAMInstr numRegs) :=
  [.const u2 0] +++ stScr sSide u2 +++ [.const u4 2] +++ linkSideLoop (oB + 5) +++
  ldScr sLnkIdx u2 +++ [.const u4 1, .bin .add u2 u2 u4] +++ stScr sLnkIdx u2 +++ ldSlotLo 19 u4

@[expose] def linksOuterLoop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq u2 u4) (oL + 515) :: (linksOuterBody (oL + 1) +++ [.jump oL])

@[expose] def buildOptChCode (w o : Nat) : List (RAMInstr numRegs) :=
  initBitRegsCode w +++ ldSlotLo 10 xA +++ [.const u1 0] +++
  iteCode (.eq xA u1)
    (ldSlotLo 11 xA +++ allocWordBlobCode 32 +++ stScr sTmp0 u2 +++
     ldSlotLo 12 xA +++ allocWordBlobCode 64 +++ stScr sTmp1 u2 +++
     ldSlotLo 13 xS +++ ldSlotLo 14 xE +++ allocClampedSliceCode 64 (o + 58) +++ stScr sTmp2 u2 +++
     ldSlotLo 15 xA +++ allocWordBlobCode 64 +++ stScr sTmp4 u2 +++
     buildOptParamsCode 16 (o + 138) +++
     [.copy u3 regHp, .const u4 1, .bin .add u1 u3 u4, .store u3 u1] +++
     ldScr sTmp0 u4 +++ [.store u1 u4, .const u4 2, .bin .add u1 u3 u4, .const u4 3,
      .bin .add u4 u3 u4, .store u1 u4] +++
     ldScr sTmp1 u1 +++ [.store u4 u1, .const u1 4, .bin .add u1 u3 u1, .const u4 5,
      .bin .add u4 u3 u4, .store u1 u4, .const u1 6, .bin .add u1 u3 u1, .const u4 7,
      .bin .add u4 u3 u4, .store u1 u4] +++
     ldScr sTmp2 u1 +++ [.store u4 u1, .const u1 8, .bin .add u1 u3 u1, .const u4 9,
      .bin .add u4 u3 u4, .store u1 u4] +++
     ldScr sTmp4 u1 +++ [.store u4 u1, .const u1 10, .bin .add u1 u3 u1, .store u1 u2,
      .const u4 11, .bin .add regHp u3 u4] +++
     ldScr sRes u2 +++ [.const u4 4, .bin .add u2 u2 u4, .store u2 u3] +++
     [.copy u1 regHp, .const u4 0, .store u1 u4, .const u5 1, .bin .add u2 u1 u5, .store u2 u4,
      .const u5 2, .bin .add regHp u1 u5, .const u5 5, .bin .add u3 u3 u5, .store u3 u1] +++
     stScr sLnkHdr u1 +++ stScr sLnkTl u2 +++ [.const u2 0] +++ stScr sLnkIdx u2 +++
     ldSlotLo 19 u4 +++ linksOuterLoop (o + 267) +++ ldScr sLnkHdr u1 +++ ldSlotLo 19 u2 +++
     [.store u1 u2])
    (ldScr sRes u2 +++ [.const u4 4, .bin .add u2 u2 u4, .const u1 0, .store u2 u1]) (o + 15)

@[expose] def finishOutCode (dst : Nat) : List (RAMInstr numRegs) :=
  ldScr sRes u1 +++ [.const u2 dst, .bin .add u2 regFp u2, .store u2 u1]

@[expose] def spqrOutSome (w dst oS : Nat) : List (RAMInstr numRegs) :=
  initSomeCode +++ buildOptV1Code w (oS + 16) +++ buildOptVnCode w (oS + 1539) +++
  buildOptChCode w (oS + 1758) +++ finishOutCode dst

@[expose] def spqrSplitOutLen : Nat := 2571

@[expose] def spqrSplitOut (rHpBase : Fin numRegs) (w dst oOut : Nat) : List (RAMInstr numRegs) :=
  [.copy xF rHpBase, .const u4 1] ++
  iteCode (.eq rSpqrOk u4) (spqrOutNone dst) (spqrOutSome w dst (oOut + 8)) (oOut + 2)

/-! ### `@[simp]` block lengths -/
@[simp] theorem spqrOutNone_length (dst : Nat) : (spqrOutNone dst).length = 4 := rfl
@[simp] theorem initSomeCode_length : initSomeCode.length = 16 := rfl
@[simp] theorem initBitRegsCode_length (w : Nat) : (initBitRegsCode w).length = 9 := rfl
@[simp] theorem allocWordBlobCode_length (L : Nat) : (allocWordBlobCode L).length = 8 := rfl
@[simp] theorem allocClampedSliceCode_length (c o : Nat) : (allocClampedSliceCode c o).length = 61 := by
  simp [allocClampedSliceCode, copyLoop_length, closeBytesBlobCode]
@[simp] theorem buildOptParamsCode_length (s o : Nat) : (buildOptParamsCode s o).length = 52 := by
  simp [buildOptParamsCode]
@[simp] theorem buildOptVnCode_length (w o : Nat) : (buildOptVnCode w o).length = 219 := by
  simp only [buildOptVnCode, List.length_append, List.length_cons, List.length_nil, iteCode_length,
    initBitRegsCode_length, ldSlotLo_length, allocClampedSliceCode_length, stScr_length,
    allocWordBlobCode_length, buildOptParamsCode_length, ldScr_length]
@[simp] theorem rd36FastCode_length : rd36FastCode.length = 16 := rfl
@[simp] theorem packBE32Code_length : packBE32Code.length = 19 := rfl
@[simp] theorem packLE32Code_length : packLE32Code.length = 19 := rfl
@[simp] theorem bv256Body_length : bv256Body.length = 53 := by simp [bv256Body, wrCode_length]
@[simp] theorem bv256Loop_length (oL : Nat) : (bv256Loop oL).length = 55 := by simp [bv256Loop]
@[simp] theorem prevEntryBody_length (oB : Nat) : (prevEntryBody oB).length = 147 := by
  simp only [prevEntryBody, List.length_append, List.length_cons, List.length_nil, ldScr_length,
    rd36FastCode_length, packBE32Code_length, stScr_length, bv256Loop_length]
@[simp] theorem prevEntryLoop_length (oL : Nat) : (prevEntryLoop oL).length = 149 := by
  simp [prevEntryLoop]
@[simp] theorem buildOptDirCode_length (o : Nat) : (buildOptDirCode o).length = 431 := by
  simp only [buildOptDirCode, List.length_append, List.length_cons, List.length_nil, iteCode_length,
    ldScr_length, allocWordBlobCode_length, stScr_length, allocClampedSliceCode_length,
    ldSlotLo_length, prevEntryLoop_length]
@[simp] theorem linkSideBody_length (oB : Nat) : (linkSideBody oB).length = 493 := by
  simp only [linkSideBody, List.length_append, List.length_cons, List.length_nil, iteCode_length,
    ldScr_length, stScr_length, buildOptDirCode_length]
@[simp] theorem linkSideLoop_length (oL : Nat) : (linkSideLoop oL).length = 495 := by
  simp [linkSideLoop]
@[simp] theorem linksOuterBody_length (oB : Nat) : (linksOuterBody oB).length = 513 := by
  simp [linksOuterBody]
@[simp] theorem linksOuterLoop_length (oL : Nat) : (linksOuterLoop oL).length = 515 := by
  simp [linksOuterLoop]
@[simp] theorem buildOptChCode_length (w o : Nat) : (buildOptChCode w o).length = 799 := by
  simp only [buildOptChCode, List.length_append, List.length_cons, List.length_nil, iteCode_length,
    initBitRegsCode_length, ldSlotLo_length, allocWordBlobCode_length, stScr_length,
    allocClampedSliceCode_length, buildOptParamsCode_length, ldScr_length, linksOuterLoop_length]
@[simp] theorem finishOutCode_length (dst : Nat) : (finishOutCode dst).length = 6 := rfl
@[simp] theorem spqrOutSome_length (w dst oS : Nat) : (spqrOutSome w dst oS).length = 2563 := by
  simp only [spqrOutSome, List.length_append, initSomeCode_length, buildOptV1Code_length,
    buildOptVnCode_length, buildOptChCode_length, finishOutCode_length]
@[simp] theorem spqrSplitOut_length (rHpBase : Fin numRegs) (w dst oOut : Nat) :
    (spqrSplitOut rHpBase w dst oOut).length = spqrSplitOutLen := by
  simp only [spqrSplitOut, spqrSplitOutLen, List.length_append, List.length_cons, List.length_nil,
    iteCode_length, spqrOutNone_length, spqrOutSome_length]
theorem spqrSplitOutLen_le : spqrSplitOutLen ≤ 2600 := by decide

/-! ### `SmallP N` proof (`0` wide bits for `64 ≤ N`, `w ≤ N`, `dst ≤ N`, `oOut + 2586 ≤ N`) -/

section SmallPProofs
theorem sp_spqrSplitOut {N : Nat} (rHpBase : Fin numRegs) {w dst oOut : Nat} (hN : 64 ≤ N)
    (hwN : w ≤ N) (hdst : dst ≤ N) (ho : oOut + spqrSplitOutLen ≤ N) :
    SmallP N (spqrSplitOut rHpBase w dst oOut) := by
  unfold spqrSplitOutLen at ho
  smallp_auto [sp_wrCode, sp_rdCode, sp_lebLen]
end SmallPProofs
end Code

end -- public section

/-! ## 3. Pure wire/bit-packing characterizations -/

section PureSplit

theorem splitSpqrPrev_eq (fuel : Nat) (pbs : Bytes) :
    let m := min fuel (pbs.length / 36)
    splitSpqrPrev fuel pbs =
      (List.ofFn (fun i : Fin m =>
        (e2eReadU32BE ((pbs.drop (36 * i.val)).take 4),
         bytesToKey32 ((pbs.drop (36 * i.val + 4)).take 32))),
       (pbs.drop (36 * m)).take 35) := by
  induction fuel generalizing pbs with
  | zero => simp [splitSpqrPrev]
  | succ fuel ih =>
    by_cases hlt : pbs.length < 36
    · simp only [splitSpqrPrev, hlt, ↓reduceIte, Nat.div_eq_of_lt hlt, Nat.min_zero, Nat.mul_zero,
        List.drop_zero, List.ofFn_zero, Prod.mk.injEq, true_and]
      exact (List.take_of_length_le (by pm_omega)).symm
    · have hdiv : pbs.length / 36 = 1 + (pbs.drop 36).length / 36 := by
        rw [List.length_drop]
        conv_lhs => rw [show pbs.length = (pbs.length - 36) + 36 by pm_omega]
        rw [Nat.add_div_right _ (by decide), Nat.add_comm]
      have hmin : min (fuel + 1) (pbs.length / 36) = 1 + min fuel ((pbs.drop 36).length / 36) := by
        rw [hdiv, Nat.add_comm fuel 1, Nat.add_min_add_left]
      have ih' := ih (pbs.drop 36); dsimp only at ih'
      simp only [splitSpqrPrev, hlt, ↓reduceIte]; rw [ih']; dsimp only; ext1
      · refine List.ext_getElem (by simp [hmin]; pm_omega) fun k hk1 hk2 => ?_
        rcases k with _ | k'
        · simp
        · simp only [List.getElem_cons_succ, List.getElem_ofFn, List.drop_drop]
          congr 2 <;> congr 2 <;> pm_omega
      · simp only [hmin, List.drop_drop]; congr 2; pm_omega

theorem slice_sub_eq {s : SliceRef} {bs : Bytes} {off k : Nat} (hk : off + k ≤ s.len) :
    ((s.bytes bs).drop off).take k = (bs.drop (s.pos + off)).take k := by
  unfold SliceRef.bytes; rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by pm_omega)]

theorem slice_tail35_eq {s : SliceRef} {bs : Bytes} {off : Nat} :
    ((s.bytes bs).drop off).take 35 = (bs.drop (s.pos + off)).take (min (s.len - off) 35) := by
  unfold SliceRef.bytes; rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_comm]

def packBE32 (g : Nat) : Nat :=
  let b0 := (g >>> 1) &&& 255; let b1 := (g >>> 10) &&& 255
  let b2 := (g >>> 19) &&& 255; let b3 := g >>> 28
  (((b0 <<< 24) ||| (b1 <<< 16)) ||| (b2 <<< 8)) ||| b3

def packLE32 (g : Nat) : Nat :=
  let b0 := (g >>> 1) &&& 255; let b1 := (g >>> 10) &&& 255
  let b2 := (g >>> 19) &&& 255; let b3 := g >>> 28
  ((b0 ||| (b1 <<< 8)) ||| (b2 <<< 16)) ||| (b3 <<< 24)

theorem sh_and255_lt {g k s : Nat} (hs : s ≤ 24) : ((g >>> k) &&& 255) <<< s < 2 ^ 32 := by
  rw [Nat.shiftLeft_eq]; have h1 : (g >>> k) &&& 255 ≤ 255 := Nat.and_le_right
  have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) hs
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ h1) (by pm_omega)

theorem packBE32_lt {g : Nat} (hg : g < 2 ^ 36) : packBE32 g < 2 ^ 32 :=
  Nat.or_lt_two_pow
    (Nat.or_lt_two_pow (Nat.or_lt_two_pow (sh_and255_lt (by decide)) (sh_and255_lt (by decide)))
      (sh_and255_lt (by decide)))
    (by rw [Nat.shiftRight_eq_div_pow]; pm_omega)

theorem packLE32_lt {g : Nat} (hg : g < 2 ^ 36) : packLE32 g < 2 ^ 32 :=
  Nat.or_lt_two_pow
    (Nat.or_lt_two_pow (Nat.or_lt_two_pow (lt_of_le_of_lt Nat.and_le_right (by decide))
      (sh_and255_lt (by decide))) (sh_and255_lt (by decide)))
    (by rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; pm_omega)

theorem fl_byte_bit : ∀ (l : List (BitVec 8)) (q r : Nat) (hq : q < l.length) (hr : r < 8),
    (fl l)[9 * q + 1 + r]'(by rw [fl_length]; pm_omega) = l[q].toNat.testBit r
  | [], _, _, hq, _ => absurd hq (Nat.not_lt_zero _)
  | _ :: _, 0, r, _, hr => by
      simp only [fl_cons, show 9 * 0 + 1 + r = r + 1 by pm_omega, List.getElem_cons_zero]
      interval_cases r <;> simp [BitCodec.encode, BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
  | _ :: bs, q + 1, r, hq, hr => by
      simp only [fl_cons, show 9 * (q + 1) + 1 + r = (9 * q + 1 + r + 8) + 1 by pm_omega,
        List.getElem_cons_succ]
      exact fl_byte_bit bs q r (Nat.lt_of_succ_lt_succ hq) hr

theorem extract4_bytes {g : Nat} {b0 b1 b2 b3 : BitVec 8} (hg : g < 2 ^ 36)
    (hbits : ∀ t (ht : t < 36),
      g.testBit t = (fl [b0, b1, b2, b3])[t]'(by rw [fl_length]; simp; pm_omega)) :
    (g >>> 1) &&& 255 = b0.toNat ∧ (g >>> 10) &&& 255 = b1.toNat ∧
      (g >>> 19) &&& 255 = b2.toNat ∧ g >>> 28 = b3.toNat := by
  have hex : ∀ q (hq : q < 4),
      (g >>> (9 * q + 1)) &&& 255 = ([b0, b1, b2, b3][q]'(by simp; pm_omega)).toNat := fun q hq => by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_shiftRight, show (255 : Nat) = 2 ^ 8 - 1 by decide,
      Nat.testBit_two_pow_sub_one]
    by_cases hi : i < 8
    · simp only [hi, decide_true, Bool.and_true]
      rw [hbits (9 * q + 1 + i) (by pm_omega), fl_byte_bit [b0, b1, b2, b3] q i (by simp; pm_omega) hi]
    · simp only [hi, decide_false, Bool.and_false]; symm
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le ([b0, b1, b2, b3][q]).isLt
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by pm_omega)))
  have h3m : (g >>> 28) &&& 255 = g >>> 28 := by
    rw [show (255 : Nat) = 2 ^ 8 - 1 by decide, and_two_pow_sub_one]
    exact Nat.mod_eq_of_lt (by rw [Nat.shiftRight_eq_div_pow]; pm_omega)
  exact ⟨hex 0 (by decide), hex 1 (by decide), hex 2 (by decide), h3m.symm.trans (hex 3 (by decide))⟩

theorem packBE32_eq_e2eReadU32BE {g : Nat} {b0 b1 b2 b3 : BitVec 8} (hg : g < 2 ^ 36)
    (hbits : ∀ t (ht : t < 36),
      g.testBit t = (fl [b0, b1, b2, b3])[t]'(by rw [fl_length]; simp; pm_omega)) :
    BitVec.ofNat 32 (packBE32 g) = e2eReadU32BE [b0, b1, b2, b3] := by
  obtain ⟨hb0, hb1, hb2, hb3⟩ := extract4_bytes hg hbits; have hlt := packBE32_lt hg
  apply BitVec.eq_of_toNat_eq; unfold packBE32 e2eReadU32BE; dsimp only
  rw [hb0, hb1, hb2, hb3, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by unfold packBE32 at hlt; rw [hb0, hb1, hb2, hb3] at hlt; exact hlt)]
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
  have m_eq : ∀ (b : BitVec 8) k, k ≤ 24 → (b.toNat * 2 ^ k) % 4294967296 = b.toNat * 2 ^ k :=
    fun b k hk => Nat.mod_eq_of_lt (lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right b.isLt (Nat.two_pow_pos k))
      (by have := Nat.pow_le_pow_right (by decide : 0 < 2) hk; pm_omega))
  rw [Nat.mod_eq_of_lt (lt_trans b0.isLt (by decide)), Nat.mod_eq_of_lt (lt_trans b1.isLt (by decide)),
    Nat.mod_eq_of_lt (lt_trans b2.isLt (by decide)), Nat.mod_eq_of_lt (lt_trans b3.isLt (by decide)),
    m_eq b0 24 (by decide), m_eq b1 16 (by decide), m_eq b2 8 (by decide)]

theorem packLE32_testBit {g : Nat} {b0 b1 b2 b3 : BitVec 8} (hg : g < 2 ^ 36)
    (hbits : ∀ t (ht : t < 36),
      g.testBit t = (fl [b0, b1, b2, b3])[t]'(by rw [fl_length]; simp; pm_omega))
    (t : Nat) (ht : t < 32) : (packLE32 g).testBit t = dB [b0, b1, b2, b3] t := by
  obtain ⟨hb0, hb1, hb2, hb3⟩ := extract4_bytes hg hbits
  unfold packLE32 dB; dsimp only; rw [hb0, hb1, hb2, hb3]
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, BitVec.getLsbD]
  have hz : ∀ (b : BitVec 8) k, 8 ≤ k → b.toNat.testBit k = false := fun b k hk =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) hk))
  rcases (show t < 8 ∨ (8 ≤ t ∧ t < 16) ∨ (16 ≤ t ∧ t < 24) ∨ (24 ≤ t ∧ t < 32) by pm_omega) with
    h0 | ⟨h1a, _⟩ | ⟨h2a, _⟩ | ⟨h3a, _⟩
  · simp [show t / 8 = 0 by pm_omega, show ¬(t ≥ 8) by pm_omega, show ¬(t ≥ 16) by pm_omega,
      show ¬(t ≥ 24) by pm_omega, Nat.mod_eq_of_lt h0]
  · simp [show t / 8 = 1 by pm_omega, show t - 8 = t % 8 by pm_omega, hz b0 t h1a, h1a,
      show ¬(t ≥ 16) by pm_omega, show ¬(t ≥ 24) by pm_omega]
  · simp [show t / 8 = 2 by pm_omega, show t - 16 = t % 8 by pm_omega, hz b0 t (by pm_omega),
      hz b1 (t - 8) (by pm_omega), show t ≥ 8 by pm_omega, h2a, show ¬(t ≥ 24) by pm_omega]
  · simp [show t / 8 = 3 by pm_omega, show t - 24 = t % 8 by pm_omega, hz b0 t (by pm_omega),
      hz b1 (t - 8) (by pm_omega), hz b2 (t - 16) (by pm_omega), show t ≥ 8 by pm_omega, show t ≥ 16 by pm_omega, h3a]

end PureSplit

/-! ## 4. Deterministic + touched execution (`spqrSplitOut_none_detTB`, `spqrSplitOut_some_detTB`) -/

section Det

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

local macro "dscr" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| try dsimp only [sTmp0, sTmp1, sTmp2, sTmp3, sTmp4, sDirPtr, sDirCtr, sDirNxt,
    sEntHdr, sEntTl, sEntCnt, sEntRem, sCurPos, sLnkHdr, sLnkTl, sLnkIdx, sSide, sSndOpt, sRes] $(loc)?)
local macro "somega" : tactic => `(tactic| first | pm_omega | (dscr; pm_omega))
local macro "sdec" : tactic => `(tactic| decide)
local macro "upd_o" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| (
    try dsimp only [sRes] at *
    dscr $(loc)?
    try simp (discharger := sdec) only [Function.update_self, upd_add_ne, upd_add_ne0] $(loc)?
    try simp (discharger := pm_omega) only [Function.update_self, Function.update_of_ne] $(loc)?))
local macro "fits_o" hw:term:max h:term:max : tactic =>
  `(tactic| (
    dscr
    try (repeat' with_reducible refine And.intro ?_ ?_)
    all_goals try (first | exact True.intro | with_reducible assumption | exact fits_64 $hw (by decide) | (apply fits_mono $h; pm_omega) | (apply fits_64 $hw; pm_omega))))
local macro "t_o" : tactic =>
  `(tactic| (
    dscr
    try (repeat' with_reducible refine And.intro ?_ ?_)
    all_goals first | exact True.intro | pm_omega))
local macro "rk" hr:term:max r:term:max h:term:max : term => `((csym_reg_keep $hr $r).trans $h)
local macro "vks" hk:term:max h:term:max : term => `((vk_slot $hk (by somega) (by decide)).trans $h)

def dirAPCode : List (RAMInstr numRegs) :=
  ldScr sEntHdr u1 +++ ldScr sEntCnt u2 +++
  [.store u1 u2, .const u4 1, .const xB 9, .bin .shiftLeft xB u4 xB, .bin .sub xB xB u4] +++
  ldScr sTmp0 u1 +++ ldScr sEntCnt u2 +++ [.const u4 36, .bin .mul u2 u2 u4, .bin .add xS u1 u2] +++
  ldScr sTmp1 u1 +++ [.bin .sub xE u1 u2]
def dirSpine1 : List (RAMInstr numRegs) :=
  [.copy u3 regHp, .const u4 1, .bin .add u1 u3 u4, .store u3 u1] +++ ldScr sDirCtr u4 +++
  [.store u1 u4, .const u4 2, .bin .add u1 u3 u4, .const u4 3, .bin .add u4 u3 u4, .store u1 u4] +++
  ldScr sDirNxt u1 +++ [.store u4 u1]
def dirSpine2 : List (RAMInstr numRegs) :=
  [.const u1 4, .bin .add u1 u3 u1, .const u4 5, .bin .add u4 u3 u4, .store u1 u4] +++
  ldScr sEntHdr u1 +++
  [.store u4 u1, .const u1 6, .bin .add u1 u3 u1, .store u1 u2, .const u4 7,
   .bin .add regHp u3 u4, .copy u2 u3]
def dirPrepA : List (RAMInstr numRegs) :=
  ldScr sDirPtr u2 +++ [.const u4 4, .bin .add u3 u2 u4, .load xS u3, .const u4 5,
   .bin .add u3 u2 u4, .load xE u3] +++ stScr sTmp0 xS +++ stScr sTmp1 xE +++
  [.const u4 36, .bin .div u1 xE u4, .const u2 36, .const u5 61, .bin .mul u2 u2 u5,
   .const u5 5, .bin .add u2 u2 u5, .bin .sub u3 u1 u2, .bin .sub u3 u1 u3] +++
  stScr sEntCnt u3 +++ stScr sEntRem u3
def dirPrepB : List (RAMInstr numRegs) :=
  [.copy u1 regHp, .const u4 0, .store u1 u4, .const u5 1, .bin .add u2 u1 u5, .store u2 u4,
   .const u5 2, .bin .add regHp u1 u5] +++ stScr sEntHdr u1 +++ stScr sEntTl u2 +++ ldSlotLo 0 xA +++
  [.const u4 9, .bin .mul xS xS u4, .const xB 15, .const u5 4, .bin .shiftLeft u2 xB u5,
   .bin .add xB u2 xB, .const u4 1, .const u5 36, .bin .shiftLeft xE u4 u5, .bin .sub xE xE u4] +++
  ldScr sEntRem u3 +++ [.const u4 0]
def chSpine1 : List (RAMInstr numRegs) :=
  [.copy u3 regHp, .const u4 1, .bin .add u1 u3 u4, .store u3 u1] +++ ldScr sTmp0 u4 +++
  [.store u1 u4, .const u4 2, .bin .add u1 u3 u4, .const u4 3, .bin .add u4 u3 u4, .store u1 u4] +++
  ldScr sTmp1 u1 +++ [.store u4 u1, .const u1 4, .bin .add u1 u3 u1, .const u4 5,
   .bin .add u4 u3 u4, .store u1 u4, .const u1 6, .bin .add u1 u3 u1, .const u4 7,
   .bin .add u4 u3 u4, .store u1 u4] +++ ldScr sTmp2 u1 +++
  [.store u4 u1, .const u1 8, .bin .add u1 u3 u1, .const u4 9, .bin .add u4 u3 u4, .store u1 u4] +++
  ldScr sTmp4 u1 +++
  [.store u4 u1, .const u1 10, .bin .add u1 u3 u1, .store u1 u2, .const u4 11, .bin .add regHp u3 u4]
def chSpine2 : List (RAMInstr numRegs) :=
  ldScr sRes u2 +++ [.const u4 4, .bin .add u2 u2 u4, .store u2 u3, .copy u1 regHp, .const u4 0,
   .store u1 u4, .const u5 1, .bin .add u2 u1 u5, .store u2 u4, .const u5 2, .bin .add regHp u1 u5,
   .const u5 5, .bin .add u3 u3 u5, .store u3 u1] +++
  stScr sLnkHdr u1 +++ stScr sLnkTl u2 +++ [.const u2 0] +++ stScr sLnkIdx u2 +++ ldSlotLo 19 u4
def vnTailCode : List (RAMInstr numRegs) :=
  [.copy u3 regHp, .const u4 1, .bin .add u1 u3 u4, .store u3 u1] +++ ldScr sTmp0 u4 +++
  [.store u1 u4, .const u4 2, .bin .add u1 u3 u4, .const u4 3, .bin .add u4 u3 u4, .store u1 u4] +++
  ldScr sTmp1 u1 +++
  [.store u4 u1, .const u1 4, .bin .add u1 u3 u1, .const u4 5, .bin .add u4 u3 u4, .store u1 u4] +++
  ldScr sTmp2 u1 +++
  [.store u4 u1, .const u1 6, .bin .add u1 u3 u1, .store u1 u2, .const u4 7,
   .bin .add regHp u3 u4] +++ ldScr sRes u2 +++ [.const u4 3, .bin .add u2 u2 u4, .store u2 u3]
def prevTailCode : List (RAMInstr numRegs) :=
  [.const u4 1, .bin .sub u2 xD u4, .store u2 xP, .bin .div u3 xB xW,
   .bin .add regHp xD u3, .bin .add regHp regHp u4] +++ ldScr sTmp3 u1 +++
  [.copy u3 regHp, .store u3 u1, .const u4 1, .bin .add u1 u3 u4, .store u1 u2, .const u4 2,
   .bin .add u2 u3 u4, .store u2 u3, .const u4 1, .bin .add u1 u2 u4, .const u5 0, .store u1 u5] +++
  ldScr sEntTl u4 +++ [.store u4 u2] +++ stScr sEntTl u1 +++ [.const u4 4, .bin .add regHp u3 u4] +++
  ldScr sEntRem u3 +++ [.const u4 1, .bin .sub u3 u3 u4] +++ stScr sEntRem u3 +++ [.const u4 0]

@[simp] theorem dirAPCode_length : dirAPCode.length = 24 := rfl
@[simp] theorem dirSpine1_length : dirSpine1.length = 17 := rfl
@[simp] theorem dirSpine2_length : dirSpine2.length = 15 := rfl
@[simp] theorem dirPrepA_length : dirPrepA.length = 30 := rfl
@[simp] theorem dirPrepB_length : dirPrepB.length = 33 := rfl
@[simp] theorem chSpine1_length : chSpine1.length = 45 := rfl
@[simp] theorem chSpine2_length : chSpine2.length = 32 := rfl

local macro "sp_len" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [List.length_append, List.length_cons, List.length_nil, iteCode_length,
    wrCode_length, copyLoop_length, ldScr_length, stScr_length, ldSlotLo_length,
    buildOptV1Code_length, spqrOutNone_length, initSomeCode_length, initBitRegsCode_length,
    allocWordBlobCode_length, allocClampedSliceCode_length, buildOptParamsCode_length,
    buildOptVnCode_length, rd36FastCode_length, packBE32Code_length, packLE32Code_length,
    bv256Body_length, bv256Loop_length, prevEntryBody_length, prevEntryLoop_length,
    buildOptDirCode_length, linkSideBody_length, linkSideLoop_length, linksOuterBody_length,
    linksOuterLoop_length, buildOptChCode_length, finishOutCode_length, spqrOutSome_length,
    dirAPCode_length, dirSpine1_length, dirSpine2_length, dirPrepA_length, dirPrepB_length,
    chSpine1_length, chSpine2_length] $(loc)?)

theorem blkL {o oB : Nat} {a b : List (RAMInstr numRegs)} (h : BlockAt p o (a ++ b))
    (ho : o + a.length = oB := by sp_len; try pm_omega) : BlockAt p o a ∧ BlockAt p oB b :=
  blkSplit (oB := oB) h ho

abbrev mk0   : Nat := 0
abbrev mk16  : Nat := 65536
abbrev mkT5  : Nat := 253952
abbrev mkDir : Nat := 33546240
abbrev mkCh  : Nat := 2147475456

structure SC (w : Nat) where
  C    : OutCtx
  hb0  : Nat
  dst  : Nat
  x    : Nat
  B0   : Nat
  m0   : Nat → Nat
  bs   : Bytes
  hw   : 64 ≤ w
  hEnv : BlobEnv w hb0 C.fp dst C.hp x m0 C.m_in bs

abbrev R (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w : Nat) :=
  Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _)

theorem keep_sym {regs : SymRegs numRegs} {c c1 : RAMCfg numRegs}
    (hr : c1.data.regs = SymRegs.eval regs c.data)
    (h : [regFp, regHp, xW, xMask, xD, xP, xA, xS, xE, xB, xF].all
      (fun r => !SymRegs.hasReg regs r) = true := by rfl) : Keep c c1 := by
  intro ⟨iv, hlt⟩ hi; rw [List.all_eq_true] at h; have : iv < 11 := hi
  interval_cases iv <;>
    exact csym_reg_keep hr _ (by simpa using h _ (by simp [regFp, regHp, xW, xMask, xD, xP, xA, xS, xE, xB, xF]))

theorem bitRegs_of_ld {d : Fin numRegs} {c c' : RAMCfg numRegs} (hB : BitRegs w c)
    (hr : ∀ r : Fin numRegs, r ≠ d → r ≠ u4 → r ≠ u5 → c'.data.regs r = c.data.regs r)
    (hW : xW ≠ d := by decide) (hM : xMask ≠ d := by decide) (hX : xB ≠ d := by decide) :
    BitRegs w c' :=
  bitRegs_of_eq hB (hr xW hW (by decide) (by decide)) (hr xMask hM (by decide) (by decide))
    (hr xB hX (by decide) (by decide))

theorem bitRegs_of_st {c c' : RAMCfg numRegs} (hB : BitRegs w c)
    (hr : ∀ r : Fin numRegs, r ≠ u5 → c'.data.regs r = c.data.regs r) : BitRegs w c' :=
  bitRegs_of_eq hB (hr xW (by decide)) (hr xMask (by decide)) (hr xB (by decide))

theorem vk_of_ne1 {hp hi mask s : Nat} {a b : Nat → Nat} (hs : s < 31 := by decide)
    (hb : mask.testBit s = true := by decide)
    (h : ∀ z, z < hi → z ≠ hp + 128 + s → b z = a z) : V1Keep hp hi mask a b :=
  vk_trans (m1 := mask) (m2 := mask) (hs1 := Nat.or_self mask) (hs2 := Nat.or_self mask)
    (vk_upd (v := b (hp + 128 + s)) vk_refl hs hb)
    (vk_of_lt fun z hz => by
      by_cases he : z = hp + 128 + s
      · subst he; rw [Function.update_self]
      · rw [Function.update_of_ne he]; exact h z hz he)

theorem vk_of_ne2 {hp hi mask s1 s2 : Nat} {a b : Nat → Nat}
    (hs1 : s1 < 31 := by decide) (hb1 : mask.testBit s1 = true := by decide)
    (hs2 : s2 < 31 := by decide) (hb2 : mask.testBit s2 = true := by decide)
    (h : ∀ z, z < hi → z ≠ hp + 128 + s1 → z ≠ hp + 128 + s2 → b z = a z) :
    V1Keep hp hi mask a b :=
  vk_trans (m1 := mask) (m2 := mask) (hs1 := Nat.or_self mask) (hs2 := Nat.or_self mask)
    (vk_upd (v := b (hp + 128 + s2)) (vk_upd (v := b (hp + 128 + s1)) vk_refl hs1 hb1) hs2 hb2)
    (vk_of_lt fun z hz => by
      by_cases h2 : z = hp + 128 + s2
      · subst h2; rw [Function.update_self]
      · rw [Function.update_of_ne h2]
        by_cases h1 : z = hp + 128 + s1
        · subst h1; rw [Function.update_self]
        · rw [Function.update_of_ne h1]; exact h z hz h1 h2)

theorem vk_of_ne3 {hp hi mask s1 s2 s3 : Nat} {a b : Nat → Nat}
    (hs1 : s1 < 31 := by decide) (hb1 : mask.testBit s1 = true := by decide)
    (hs2 : s2 < 31 := by decide) (hb2 : mask.testBit s2 = true := by decide)
    (hs3 : s3 < 31 := by decide) (hb3 : mask.testBit s3 = true := by decide)
    (h : ∀ z, z < hi → z ≠ hp + 128 + s1 → z ≠ hp + 128 + s2 → z ≠ hp + 128 + s3 → b z = a z) :
    V1Keep hp hi mask a b :=
  vk_trans (m1 := mask) (m2 := mask) (hs1 := Nat.or_self mask) (hs2 := Nat.or_self mask)
    (vk_upd (v := b (hp + 128 + s3))
      (vk_upd (v := b (hp + 128 + s2)) (vk_upd (v := b (hp + 128 + s1)) vk_refl hs1 hb1) hs2 hb2) hs3 hb3)
    (vk_of_lt fun z hz => by
      by_cases h3 : z = hp + 128 + s3
      · subst h3; rw [Function.update_self]
      · rw [Function.update_of_ne h3]
        by_cases h2 : z = hp + 128 + s2
        · subst h2; rw [Function.update_self]
        · rw [Function.update_of_ne h2]
          by_cases h1 : z = hp + 128 + s1
          · subst h1; rw [Function.update_self]
          · rw [Function.update_of_ne h1]; exact h z hz h1 h2 h3)

theorem u32_repr {ℓ : Nat} {Pt : Type} [BitCodec Pt] (hw : 64 ≤ w) (mem : Nat → Nat)
    (hbase hp_cur p_ptr : Nat) (v : BitVec 32) (hp0 : 0 < p_ptr) (hbp : hbase ≤ p_ptr)
    (hp2 : p_ptr + 2 ≤ hp_cur) (hm0 : mem p_ptr = 32) (hm1 : mem (p_ptr + 1) = v.toNat) :
    R ℓ Pt w hbase hp_cur mem U32 v p_ptr :=
  wordBlob_repr (by show BitCodec.encode v = BitCodec.encode (BitVec.ofNat 32 v.toNat); simp)
    (by decide) (by pm_omega) (fits_of_le64 hw (by decide)) hp0 hbp hp2 hm0 hm1

theorem u64_repr {ℓ : Nat} {Pt : Type} [BitCodec Pt] (hw : 64 ≤ w) (mem : Nat → Nat)
    (hbase hp_cur p_ptr : Nat) (v : BitVec 64) (hp0 : 0 < p_ptr) (hbp : hbase ≤ p_ptr)
    (hp2 : p_ptr + 2 ≤ hp_cur) (hm0 : mem p_ptr = 64) (hm1 : mem (p_ptr + 1) = v.toNat) :
    R ℓ Pt w hbase hp_cur mem U64 v p_ptr :=
  wordBlob_repr (by show BitCodec.encode v = BitCodec.encode (BitVec.ofNat 64 v.toNat); simp)
    (by decide) (by pm_omega) (fits_of_le64 hw (by decide)) hp0 hbp hp2 hm0 hm1

theorem bv256_repr {ℓ : Nat} {Pt : Type} [BitCodec Pt] {hbase hp_cur p_ptr : Nat}
    {mem : Nat → Nat} (hw : 64 ≤ w) (pbs32 : List (BitVec 8)) (hp0 : 0 < p_ptr)
    (hBlob : BlobAt w mem hbase hp_cur p_ptr (deframe 32 pbs32)) :
    R ℓ Pt w hbase hp_cur mem BV256 (bytesToKey32 pbs32) p_ptr := by
  unfold R Computational.Proofs.WordRAM.Compile.Interface.Repr; dsimp only [sEnc]
  rw [encode_bytesToKey32_eq_deframe pbs32, deframe_length 32 pbs32]
  exact ⟨hp0, fits_64 hw (by decide), hBlob⟩

theorem repr_prod_mk {S : Sig} {hb hp_cur p_ptr x1 x2 : Nat}
    {enc : (b : S.Base) → S.den b → List Bool} {mem : Nat → Nat} {t u : Ty S}
    {a : t.denote} {b : u.denote} (h1 : Repr w enc hb hp_cur mem t a x1)
    (h2 : Repr w enc hb hp_cur mem u b x2) (hm1 : mem p_ptr = x1) (hm2 : mem (p_ptr + 1) = x2)
    (hp0 : 0 < p_ptr) (hbp : hb ≤ p_ptr) (hp2 : p_ptr + 2 ≤ hp_cur) :
    Repr w enc hb hp_cur mem (.prod t u) (a, b) p_ptr := ⟨hp0, hbp, hp2, hm1 ▸ h1, hm2 ▸ h2⟩

theorem repr_opt_spine4 {S : Sig} {enc : (b : S.Base) → S.den b → List Bool}
    {hb hp_cur p_ptr x1 x2 x3 x4 : Nat} {mem : Nat → Nat} {t1 t2 t3 t4 : Ty S}
    {a1 : t1.denote} {a2 : t2.denote} {a3 : t3.denote} {a4 : t4.denote}
    (h1 : Repr w enc hb hp_cur mem t1 a1 x1) (h2 : Repr w enc hb hp_cur mem t2 a2 x2)
    (h3 : Repr w enc hb hp_cur mem t3 a3 x3) (h4 : Repr w enc hb hp_cur mem t4 a4 x4)
    (hp0 : 0 < p_ptr) (hbp : hb ≤ p_ptr) (hp7 : p_ptr + 7 ≤ hp_cur)
    (hm0 : mem p_ptr = p_ptr + 1) (hm1 : mem (p_ptr + 1) = x1) (hm2 : mem (p_ptr + 2) = p_ptr + 3)
    (hm3 : mem (p_ptr + 3) = x2) (hm4 : mem (p_ptr + 4) = p_ptr + 5) (hm5 : mem (p_ptr + 5) = x3)
    (hm6 : mem (p_ptr + 6) = x4) :
    Repr w enc hb hp_cur mem (.opt (.prod t1 (.prod t2 (.prod t3 t4))))
      (some (a1, (a2, (a3, a4)))) p_ptr :=
  repr_some_mk (repr_prod_mk h1 (repr_prod_mk h2 (repr_prod_mk h3 h4 hm5 (by simpa only [Nat.add_assoc] using hm6)
    (by pm_omega) (by pm_omega) (by pm_omega)) hm3 (by simpa only [Nat.add_assoc] using hm4) (by pm_omega) (by pm_omega) (by pm_omega))
    hm1 (by simpa only [Nat.add_assoc] using hm2) (by pm_omega) (by pm_omega) (by pm_omega)) hm0 hp0 hbp (by pm_omega)

theorem repr_transfer {S : Sig} {enc : (b : S.Base) → S.den b → List Bool}
    {hb hp1 hp2 : Nat} {m1 m2 : Nat → Nat} (hle : hp1 ≤ hp2) (hag : AgreeOn hb hp1 m1 m2)
    (t : Ty S) (val : t.denote) (ptr : Nat) (hR : Repr (S := S) w enc hb hp1 m1 t val ptr) :
    Repr (S := S) w enc hb hp2 m2 t val ptr :=
  Repr_mono w enc m2 hle t val ptr (Repr_stable w enc hag t val ptr hR)

theorem repr_lift {S : Sig} {enc : (b : S.Base) → S.den b → List Bool}
    {hb1 hb2 hp1 hp2 : Nat} {m1 m2 : Nat → Nat} (hhb : hb1 ≤ hb2) (hhp : hp1 ≤ hp2)
    (hag : AgreeOn hb2 hp1 m1 m2) (t : Ty S) (val : t.denote) (ptr : Nat)
    (hR : Repr (S := S) w enc hb2 hp1 m1 t val ptr) :
    Repr (S := S) w enc hb1 hp2 m2 t val ptr :=
  Repr_mono_hb hhb t val ptr (repr_transfer hhp hag t val ptr hR)

theorem tailListInv_init_at {S : Sig} (enc : (b : S.Base) → S.den b → List Bool)
    (t : Ty S) {hp_hdr : Nat} {m : Nat → Nat} (hpos : 0 < hp_hdr) (_h0 : m hp_hdr = 0)
    (_h1 : m (hp_hdr + 1) = 0) :
    TailListInv w enc t hp_hdr hp_hdr [] [] [] (hp_hdr + 1) (hp_hdr + 2) m :=
  tailListInv_init w enc t m hpos le_rfl

abbrev ldSlot (C : OutCtx) {o slot hp_cur B0 : Nat} (d : Fin numRegs)
    (hb : BlockAt p o (ldSlotLo slot d)) (hw : 64 ≤ w) (hs : slot ≤ 64)
    (hd : d ≠ regFp ∧ d ≠ regHp ∧ d ≠ xF ∧ d ≠ u4 ∧ d ≠ u5 := by decide)
    (hfh : Fits w hp_cur) (hB : hp_cur ≤ B0) :=
  ldSlotLo_detT (spec := spec) (M := M) o slot d hb C.fp C.hp C.hpDyn C.q0 hp_cur B0 C.m_in hw hs hd hfh hB

abbrev stScr' (C : OutCtx) {o sDst hp_cur B0 : Nat} (r : Fin numRegs)
    (hb : BlockAt p o (stScr sDst r)) (hw : 64 ≤ w) (hs : sDst < 31 := by decide)
    (hr : r ≠ u5 := by decide) (hfh : Fits w hp_cur) (hB : hp_cur ≤ B0) :=
  stScr_detT (spec := spec) (M := M) o sDst r hb C.fp C.hp C.hpDyn C.q0 hp_cur B0 C.m_in hw hs hr hfh hB

/-! ### 4a. `spqrSplitOut_none_detTB`, shared allocators, & Stage 2 (`buildOptVn_detTB`) -/

private theorem repr_opt_none {ℓ : Nat} {Pt : Type} [BitCodec Pt] {w hb hp ptr : Nat}
    {m : Nat → Nat} {t : Ty (atomicSig ℓ Pt)} (h : ptr = 0) :
    Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hb hp m (.opt t) none ptr := h

public theorem spqrSplitOut_none_detTB (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (rHpBase : Fin numRegs) (dst oOut hb0 fp hp q0 B0 : Nat) (m0 : Nat → Nat) (hw : 64 ≤ w)
    (hb : BlockAt p oOut (spqrSplitOut rHpBase w dst oOut)) (_hdst : fp + dst < hp)
    (hfDst : Fits w (fp + dst)) (hB : fp + dst < B0) :
    DetTB (spec := spec) w M p oOut spqrSplitOutLen
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.regs rSpqrOk = 0 ∧ ∀ a, a < hp → a ≠ fp + dst → c.data.mem a = m0 a)
      (fun _ c' => c'.queries = q0 ∧ c'.data.regs regFp = fp ∧ c'.data.regs regHp = hp ∧
        (∀ a, a < hp → a ≠ fp + dst → c'.data.mem a = m0 a) ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hb0 (c'.data.regs regHp)
          c'.data.mem (.opt spqrStatePartsT) none (c'.data.mem (fp + dst)))
      10 (fun _ => B0) := by
  unfold spqrSplitOutLen; obtain ⟨hbPre, hbIte⟩ := blkL (oB := oOut + 2) (hb : BlockAt p oOut _) rfl
  refine detTAt_intro fun c0 ⟨hq0, hfp0, hhp0, hok0, hlow0⟩ =>
    detTAt_csym_ns 2 hbPre (by csym_run) (by csym_eval []; exact fits_64 hw (by decide))
      (by csym_eval []) fun c1 hq1 hr1 hm1 => ?_
  have hfp1 := rk hr1 regFp hfp0
  refine detTAt_ite_false hbIte (by simp only [condHolds, rk hr1 rSpqrOk hok0,
      show c1.data.regs u4 = 1 by csym_reg hr1 []]; decide) (fun hbE => ?_) (hL := by sp_len)
  simp only [spqrOutNone_length, spqrOutSome_length]
  refine detTAt_csym_end hbE (by csym_run_d spqrOutNone) (by csym_eval [goto, hfp1]; fits_o hw hfDst)
    (by csym_eval [goto, hfp1]; exact hB) fun c2 hq2 hr2 hm2 => ?_
  csym_eval [goto, hfp1, hm1] at hm2
  exact ⟨hq2.trans (hq1.trans hq0), rk hr2 regFp hfp1, rk hr2 regHp (rk hr1 regHp hhp0),
    fun a ha hne => by dsimp only [goto]; rw [hm2, Function.update_of_ne hne]; exact hlow0 a ha hne,
    repr_opt_none (by dsimp only [goto]; rw [hm2, Function.update_self])⟩

theorem initSome_detT (C : OutCtx) {o B0 : Nat} (hb : BlockAt p o initSomeCode)
    (hw : 64 ≤ w) (hhd : C.hp + 256 ≤ C.hpDyn) (hfh : Fits w (C.hpDyn + 5)) (hB : C.hpDyn + 5 ≤ B0) :
    DetT (spec := spec) w M p o 16
      (fun c => c.queries = C.q0 ∧ c.data.regs regFp = C.fp ∧ c.data.regs regHp = C.hpDyn ∧
        c.data.regs xF = C.hp ∧ c.data.mem = C.m_in)
      (execs initSomeCode) (fun _ c' => OI C (C.hpDyn + 5) c') 16 (fun _ => B0) :=
  detT_csym_mk hb (by csym_run_d initSomeCode)
    (fun _ ⟨_, _, hhp, hxF, _⟩ => by csym_eval [hhp, hxF]; fits_o hw hfh)
    (fun _ ⟨_, _, hhp, hxF, _⟩ => by csym_eval [hhp, hxF]; somega)
    (fun _ ⟨hq, hfp, hhp, hxF, hm⟩ _ hq' hr' hm' => by
      csym_eval [hhp, hxF, hm] at hm'
      exact ⟨hq'.trans hq, rk hr' regFp hfp, by csym_reg hr' [hhp], by csym_reg hr' [hxF],
        hhd, le_rfl, by rw [hm']; upd_o, by rw [hm']; upd_o, by rw [hm', Function.update_self],
        fun z hz => by rw [hm']; upd_o, fun z hz1 hz2 => by rw [hm']; upd_o⟩)

theorem initBitRegs_detT (C : OutCtx) {o hp_cur B0 : Nat} (hb : BlockAt p o (initBitRegsCode w))
    (hw : 64 ≤ w) :
    DetT (spec := spec) w M p o 9 (OI C hp_cur) (execs (initBitRegsCode w))
      (fun c c' => OI C hp_cur c' ∧ BitRegs w c' ∧ c'.data.mem = c.data.mem) 9 (fun _ => B0) := by
  have hw1 : 1 ≤ w := by pm_omega
  refine detT_csym_mk hb (by csym_run_d initBitRegsCode)
    (fun _ _ => by
      csym_eval [shift_mask_full hw1]
      (try repeat' with_reducible refine And.intro ?_ ?_); all_goals first
        | exact fits_64 hw (by decide) | exact Nat.lt_two_pow_self (n := w)
        | exact fits_mono (Nat.lt_two_pow_self (n := w)) (Nat.sub_le _ _)
        | exact shift_one_lt (w := w) (by pm_omega)
        | exact fits_mono (shift_one_lt (w := w) (by pm_omega)) (Nat.sub_le _ _)
        | exact Nat.sub_lt (Nat.two_pow_pos w) (by decide))
    (fun _ _ => by csym_eval [])
    (fun _ hI _ hq' hr' hm' => by
      dsimp only [SymMem.eval] at hm'
      exact ⟨outInv_sym_ns hI hq' hr' hm',
        ⟨by csym_reg hr' [], by csym_reg hr' []; exact shift_mask_full hw1, by csym_reg hr' []; rfl⟩, hm'⟩)

theorem allocWordBlob_detT (C : OutCtx) {o L val hp_cur B0 : Nat} (hb : BlockAt p o (allocWordBlobCode L))
    (hw : 64 ≤ w) (hL : L ≤ 64) (hfh : Fits w (hp_cur + 2)) (hB : hp_cur + 2 ≤ B0) :
    DetT (spec := spec) w M p o 8 (fun c => OI C hp_cur c ∧ BitRegs w c ∧ c.data.regs xA = val)
      (execs (allocWordBlobCode L))
      (fun c c' => OI C (hp_cur + 2) c' ∧ BitRegs w c' ∧ c'.data.regs u2 = hp_cur ∧
        c'.data.mem hp_cur = L ∧ c'.data.mem (hp_cur + 1) = val ∧ V1Keep C.hp hp_cur mk0 c.data.mem c'.data.mem)
      8 (fun _ => B0) :=
  detT_csym_mk hb (by csym_run_d allocWordBlobCode)
    (fun _ ⟨hI, _, _⟩ => by csym_eval [hI.hhp]; fits_o hw hfh)
    (fun _ ⟨hI, _, _⟩ => by csym_eval [hI.hhp]; pm_omega)
    (fun c ⟨hI, hB', hxA⟩ c' hq' hr' hm' => by
      csym_eval [hI.hhp, hxA] at hm'
      have hk : ∀ z, z < hp_cur → c'.data.mem z = c.data.mem z := fun z hz => by rw [hm']; upd_o
      exact ⟨outInv_of_keep hI (hq'.trans hI.hq) (rk hr' regFp hI.hfp) (by csym_reg hr' [hI.hhp])
          (rk hr' xF hI.hxF) (by pm_omega) hk, bitRegs_sym_keep hB' hr', by csym_reg hr' [hI.hhp],
        by rw [hm']; upd_o, by rw [hm', Function.update_self], vk_of_lt hk⟩)

theorem allocSlotWordNoSt_detTB (C : OutCtx) {o slot L val hp_cur B0 : Nat}
    (hb : BlockAt p o (ldSlotLo slot xA +++ allocWordBlobCode L)) (hw : 64 ≤ w) (hslot : slot ≤ 64)
    (hL : L ≤ 64) (hms : C.m_in (C.hp + slot) = val) (hfh : Fits w (hp_cur + 2)) (hB : hp_cur + 2 ≤ B0) :
    DetTB (spec := spec) w M p o 13 (fun c => OI C hp_cur c ∧ BitRegs w c)
      (fun c c' => OI C (hp_cur + 2) c' ∧ BitRegs w c' ∧ c'.data.regs u2 = hp_cur ∧
        c'.data.mem hp_cur = L ∧ c'.data.mem (hp_cur + 1) = val ∧ V1Keep C.hp hp_cur mk0 c.data.mem c'.data.mem)
      13 (fun _ => B0) := by
  obtain ⟨hbL, hbA⟩ := blkL (oB := o + 5) hb rfl
  exact detTAt_intro fun _ ⟨hI0, hB0⟩ =>
    sT (ldSlot C xA hbL hw hslot (by decide) (fits_mono hfh (by pm_omega)) (by pm_omega)) hI0 fun _ ⟨hI1, hm1, hxA1, hr1⟩ =>
      sTe (allocWordBlob_detT (spec := spec) (M := M) C hbA hw hL hfh hB)
        ⟨hI1, bitRegs_of_ld hB0 hr1, hxA1.trans hms⟩ fun _ ⟨hI2, hB2, hu2, hmL, hmV, hk⟩ =>
          ⟨hI2, hB2, hu2, hmL, hmV, hm1 ▸ hk⟩

theorem allocSlotWord_detTB (C : OutCtx) {o slot L sDst val hp_cur B0 : Nat}
    (hb : BlockAt p o (ldSlotLo slot xA +++ allocWordBlobCode L +++ stScr sDst u2)) (hw : 64 ≤ w)
    (hslot : slot ≤ 64) (hL : L ≤ 64) (hsDst : sDst < 31) (hms : C.m_in (C.hp + slot) = val)
    (hfh : Fits w (hp_cur + 2)) (hB : hp_cur + 2 ≤ B0) :
    DetTB (spec := spec) w M p o 16 (fun c => OI C hp_cur c ∧ BitRegs w c)
      (fun c c' => OI C (hp_cur + 2) c' ∧ BitRegs w c' ∧ c'.data.mem (C.hp + 128 + sDst) = hp_cur ∧
        c'.data.mem hp_cur = L ∧ c'.data.mem (hp_cur + 1) = val ∧ V1Keep C.hp hp_cur (1 <<< sDst) c.data.mem c'.data.mem)
      16 (fun _ => B0) := by
  obtain ⟨hbAW, hbSt⟩ := blkL (oB := o + 13) hb rfl
  refine detTAt_intro fun _ ⟨hI0, hB0⟩ => ?_; have := hI0.hhd; have := hI0.hcur
  exact sTB (allocSlotWordNoSt_detTB (spec := spec) (M := M) C hbAW hw hslot hL hms hfh hB) ⟨hI0, hB0⟩
    fun _ ⟨hI1, hB1, hu2_1, hmL1, hmV1, hk1⟩ =>
      sTe (stScr' C u2 hbSt hw hsDst (by decide) hfh hB) hI1 fun _ ⟨hI2, hm2, hr2⟩ =>
        ⟨hI2, bitRegs_of_st hB1 hr2, upd_self_eq hm2 hu2_1,
         by rw [hm2, Function.update_of_ne (by pm_omega)]; exact hmL1,
         by rw [hm2, Function.update_of_ne (by pm_omega)]; exact hmV1, hm2.symm ▸ vk_upd_single hk1 hsDst⟩

theorem initPresCheck_detTB (C : OutCtx) {o slot pres hp_cur B0 : Nat}
    (hb : BlockAt p o (initBitRegsCode w +++ ldSlotLo slot xA +++ [.const u1 0])) (hw : 64 ≤ w)
    (hslot : slot ≤ 64) (hms : C.m_in (C.hp + slot) = pres) (hfh : Fits w hp_cur) (hB : hp_cur ≤ B0) :
    DetTB (spec := spec) w M p o 15 (OI C hp_cur)
      (fun c c1 => OI C hp_cur c1 ∧ BitRegs w c1 ∧ c1.data.mem = c.data.mem ∧
        c1.data.regs xA = pres ∧ c1.data.regs u1 = 0) 15 (fun _ => B0) := by
  obtain ⟨h0, hbC⟩ := blkL (oB := o + 14) hb rfl; obtain ⟨hbB, hbL⟩ := blkL (oB := o + 9) h0 rfl
  exact detTAt_intro fun _ hI0 =>
    sT (initBitRegs_detT (spec := spec) (M := M) C hbB hw) hI0 fun _ ⟨hI1, hB1, hm1⟩ =>
      sT (ldSlot C xA hbL hw hslot (by decide) hfh hB) hI1 fun _ ⟨hI2, hm2, hxA2, hr2⟩ =>
        detTAt_csym_ns_end hbC (by csym_run) (by csym_eval []; exact fits_64 hw (by decide)) (by csym_eval [])
          fun _ hq3 hr3 hm3 => ⟨outInv_sym_ns hI2 hq3 hr3 hm3, bitRegs_sym_keep (bitRegs_of_ld hB1 hr2) hr3,
            hm3.trans (hm2.trans hm1), rk hr3 xA (hxA2.trans hms), by csym_reg hr3 []⟩

theorem writeResNone_detT (C : OutCtx) {o off hp_cur B0 : Nat} (rP rZ : Fin numRegs)
    (hb : BlockAt p o (ldScr sRes rP +++ [.const u4 off, .bin .add rP rP u4, .const rZ 0, .store rP rZ]))
    (hw : 64 ≤ w) (hoff : off = 1 ∨ off = 3 ∨ off = 4)
    (hr : (rP = u1 ∧ rZ = u2) ∨ (rP = u2 ∧ rZ = u1)) (hfh : Fits w hp_cur) (hB : hp_cur ≤ B0) :
    DetT (spec := spec) w M p o 7 (OI C hp_cur)
      (execs (ldScr sRes rP +++ [.const u4 off, .bin .add rP rP u4, .const rZ 0, .store rP rZ]))
      (fun c c' => OI C hp_cur c' ∧ c'.data.mem (C.hpDyn + off) = 0 ∧
        ∀ z, z ≠ C.hpDyn + off → c'.data.mem z = c.data.mem z) 7 (fun _ => B0) := by
  rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact detT_csym_mk hb (by csym_run)
      (fun c hI => by have := hI.hhd; have := hI.hcur; have hsR' : c.data.mem (C.hp + 128 + 31) = C.hpDyn := hI.hsR; csym_eval [hI.hxF, hsR']; fits_o hw hfh)
      (fun c hI => by have := hI.hhd; have := hI.hcur; have hsR' : c.data.mem (C.hp + 128 + 31) = C.hpDyn := hI.hsR; csym_eval [hI.hxF, hsR']; somega)
      (fun c hI _ hq' hr' hm' => by
        have := hI.hhd; have := hI.hcur; have hsR' : c.data.mem (C.hp + 128 + 31) = C.hpDyn := hI.hsR
        csym_eval [hI.hxF, hsR'] at hm'
        exact ⟨outInv_sym_upd hI hq' hr' (fun z hz => by rw [hm', Function.update_of_ne (by dscr at *; rcases hoff with rfl | rfl | rfl <;> rcases hz with h | h | ⟨h1, h2⟩ | h | h <;> pm_omega)]),
          by rw [hm', Function.update_self], fun z hne => by rw [hm', Function.update_of_ne hne]⟩)

theorem buildOptParams_detTB (ℓ : Nat) (Pt : Type) [BitCodec Pt] (C : OutCtx)
    (slotPres o hp_cur B0 : Nat) (hb : BlockAt p o (buildOptParamsCode slotPres o))
    (cpPres : Nat) (cp : FlatParams) (hw : 64 ≤ w) (hs : slotPres + 2 ≤ 64)
    (hcp01 : cpPres ≤ 1) (hcpV : cp.Valid) (hms0 : C.m_in (C.hp + slotPres) = cpPres)
    (hms1 : C.m_in (C.hp + (slotPres + 1)) = cp.maxJump)
    (hms2 : C.m_in (C.hp + (slotPres + 2)) = cp.maxOoo) (hfh : Fits w (hp_cur + 7)) (hB : hp_cur + 7 ≤ B0) :
    let hp_next := hp_cur + if cpPres = 1 then 7 else 0
    let optV : Option (spqrParamsT (ℓ := ℓ) (Pt := Pt)).denote := (if cpPres = 1 then some cp.toPB else none).map spqrParamsToV
    DetTB (spec := spec) w M p o 52 (fun c => OI C hp_cur c ∧ BitRegs w c)
      (fun c c' => OI C hp_next c' ∧ BitRegs w c' ∧ V1Keep C.hp hp_cur mk16 c.data.mem c'.data.mem ∧
        R ℓ Pt w hp_cur hp_next c'.data.mem (.opt spqrParamsT) optV (c'.data.regs u2))
      55 (fun _ => B0) := by
  intro hp_next optV; obtain ⟨hJ_lt, hO_lt⟩ := hcpV
  obtain ⟨h0, hbIte⟩ := blkL (oB := o + 6) (hb : BlockAt p o _) rfl
  obtain ⟨hbL, hbC0⟩ := blkL (oB := o + 5) h0 rfl
  refine detTAt_intro fun _ ⟨hI0, hB0⟩ => ?_; have := hI0.hhd; have := hI0.hcur
  refine sT (ldSlot C xA hbL hw (by pm_omega) (by decide) (fits_mono hfh (by pm_omega)) (by pm_omega)) hI0
    fun _ ⟨hI1, hm1, hxA1, hr1⟩ => detTAt_csym_ns 1 hbC0 (by csym_run)
      (by csym_eval []; exact fits_64 hw (by decide)) (by csym_eval []) fun c1' hq1' hr1' hm1' => ?_
  have hI1' := outInv_sym_ns hI1 hq1' hr1' hm1'; have hB1' := bitRegs_sym_keep (bitRegs_of_ld hB0 hr1) hr1'
  have hxA1' : c1'.data.regs xA = cpPres := rk hr1' xA (hxA1.trans hms0)
  have hu1_1' : c1'.data.regs u1 = 0 := by csym_reg hr1' []
  rcases (show cpPres = 0 ∨ cpPres = 1 by pm_omega) with rfl | rfl
  · refine detTAt_ite_true1 hbIte (by simp only [condHolds, hxA1', hu1_1']; decide) (fun hbT => ?_) (hL := by sp_len)
    simp only [List.length_cons, List.length_nil]
    exact detTAt_csym_ns_end hbT (by csym_run) (by csym_eval []; exact fits_64 hw (by decide)) (by csym_eval [])
      fun c2 hq2 hr2 hm2 => ⟨by simpa [hp_next] using outInv_sym_ns (outInv_goto _ _ hI1') hq2 hr2 hm2,
        bitRegs_sym_keep (bitRegs_goto _ _ hB1') hr2, by rw [hm2, goto, hm1', hm1]; exact vk_refl,
        by simp only [hp_next, optV, show ¬(0 = 1) by decide, ↓reduceIte, Option.map_none]; show c2.data.regs u2 = 0; csym_reg hr2 []⟩
  · refine detTAt_ite_false hbIte (by simp only [condHolds, hxA1', hu1_1']; decide) (fun hbE => ?_) (hL := by sp_len)
    sp_len
    obtain ⟨h1, hbTl⟩ := blkL (oB := o + 36) (by simpa only [List.append_assoc] using hbE :
      BlockAt p (o + 7) (((ldSlotLo (slotPres + 1) xA +++ allocWordBlobCode 32 +++ stScr sTmp3 u2) +++
        (ldSlotLo (slotPres + 2) xA +++ allocWordBlobCode 32)) +++ (ldScr sTmp3 u1 +++
          [.copy u3 regHp, .const u4 1, .bin .add u4 u3 u4, .store u3 u4, .store u4 u1, .const u5 1,
           .bin .add u4 u4 u5, .store u4 u2, .const u5 3, .bin .add regHp regHp u5, .copy u2 u3]))) rfl
    obtain ⟨hb1, hb2⟩ := blkL (oB := o + 23) h1 rfl
    refine sTB (allocSlotWord_detTB (spec := spec) (M := M) C hb1 hw (by pm_omega) (by decide) (by decide)
        hms1 (fits_mono hfh (by pm_omega)) (by pm_omega)) ⟨outInv_goto _ _ hI1', bitRegs_goto _ _ hB1'⟩
      fun _ ⟨hI2, hB2, hs3_2, hm0_2, hm1_2, hk2⟩ => sTB
        (allocSlotWordNoSt_detTB (spec := spec) (M := M) C hb2 hw (by pm_omega) (by decide) hms2 (fits_mono hfh (by pm_omega)) (by pm_omega))
        ⟨hI2, hB2⟩ fun c3 ⟨hI3, hB3, hu2_3, hm2_3, hm3_3, hk3⟩ => ?_
    have hs3_3 : c3.data.mem (C.hp + 128 + 16) = hp_cur := vks hk3 hs3_2
    refine detTAt_csym_end hbTl (by csym_run) (by csym_eval [hI3.hhp, hI3.hxF]; fits_o hw hfh)
      (by csym_eval [hI3.hhp, hI3.hxF]; somega) fun c4 hq4 hr4 hm4 => ?_
    csym_eval [hI3.hhp, hI3.hxF, hs3_3, hu2_3] at hm4
    have hk4 : ∀ z, z < hp_cur + 4 → c4.data.mem z = c3.data.mem z := fun z hz => by rw [hm4]; upd_o
    rw [show hp_next = hp_cur + 7 by simp [hp_next],
      show optV = some (BitVec.ofNat 32 cp.maxJump, BitVec.ofNat 32 cp.maxOoo) by simp [optV, FlatParams.toPB, spqrParamsToV]]
    refine ⟨outInv_goto _ _ (outInv_of_keep hI3 (hq4.trans hI3.hq) (rk hr4 regFp hI3.hfp)
        (by csym_reg hr4 [hI3.hhp]) (rk hr4 xF hI3.hxF) (by pm_omega) hk4),
      bitRegs_goto _ _ (bitRegs_sym_keep hB3 hr4),
      vk_trans (m := mk16) (by simpa only [goto, hm1', hm1] using vk_sub (m2 := mk16) hk2)
        (vk_trans (m := mk16) (vk_sub (m2 := mk16) hk3 (by decide) (by pm_omega)) (vk_of_lt (mask := mk16) (fun z hz => hk4 z (by pm_omega)))), ?_⟩
    simp only [goto]; rw [show c4.data.regs u2 = hp_cur + 4 by csym_reg hr4 [hI3.hhp]]
    exact repr_some_mk (p_ptr := hp_cur + 4) (repr_prod_mk (p_ptr := hp_cur + 5)
      (u32_repr hw c4.data.mem hp_cur (hp_cur + 7) hp_cur _ (by pm_omega) le_rfl (by pm_omega)
        (by rw [hk4 _ (by pm_omega), vk_ne hk3 (by pm_omega) (by pm_omega)]; exact hm0_2)
        (by rw [hk4 _ (by pm_omega), vk_ne hk3 (by pm_omega) (by pm_omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hJ_lt]; exact hm1_2))
      (u32_repr hw c4.data.mem hp_cur (hp_cur + 7) (hp_cur + 2) _ (by pm_omega) (by pm_omega) (by pm_omega)
        (by rw [hk4 _ (by pm_omega)]; exact hm2_3)
        (by rw [hk4 _ (by pm_omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hO_lt]; exact hm3_3))
      (by rw [hm4]; upd_o) (by rw [hm4, Function.update_self]) (by pm_omega) (by pm_omega) (by pm_omega))
      (by rw [hm4]; upd_o) (by pm_omega) (by pm_omega) (by pm_omega)

theorem shl_rem_lt {w r x : Nat} (hr : r < w) : (x &&& ((1 <<< r) - 1)) <<< (w - r) < 2 ^ w := by
  rw [show 1 <<< r = 2 ^ r by rw [Nat.shiftLeft_eq, Nat.one_mul], and_two_pow_sub_one, Nat.shiftLeft_eq]
  calc (x % 2 ^ r) * 2 ^ (w - r) < 2 ^ r * 2 ^ (w - r) := Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (Nat.two_pow_pos r)) (Nat.two_pow_pos _)
    _ = 2 ^ w := by rw [← Nat.pow_add]; congr 1; pm_omega

theorem rd36Fast_eq_rdVal {w x0 x1 r : Nat} (hr : r < w) (hw36 : 36 ≤ w) :
    (((x0 &&& (2 ^ w - 1)) >>> r) ||| ((x1 &&& ((1 <<< r) - 1)) <<< (w - r))) &&& (2 ^ 36 - 1) =
      rdVal w x0 x1 r 36 := by
  rw [show 1 <<< r = 2 ^ r by rw [Nat.shiftLeft_eq, Nat.one_mul]]
  apply Nat.eq_of_testBit_eq; intro t; by_cases ht : t < 36
  · rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, rdVal_testBit hr hw36 ht]
    simp only [ht, decide_true, Bool.and_true, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftLeft]
    by_cases hrt : r + t < w <;>
      [simp [hrt, show ¬(t ≥ w - r) by pm_omega]; simp [hrt, show t ≥ w - r by pm_omega, show t - (w - r) = r + t - w by pm_omega, show r + t - w < r by pm_omega]]
  · rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]; simp only [ht, decide_false, Bool.and_false]
    exact (testBit_false_of_lt_pow (rdVal_lt x0 x1 r 36 hw36) (by pm_omega)).symm

theorem rd36Fast_detT (o B0 : Nat) (hb : BlockAt p o rd36FastCode) (a S : Nat)
    (hw : 64 ≤ w) (hfa : Fits w (a + S / w + 1)) (hfS : Fits w S) (hB : a + S / w + 1 < B0) :
    DetT (spec := spec) w M p o 16
      (fun c => c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧ c.data.regs xA = a ∧
        c.data.regs xS = S ∧ c.data.regs xE = 2 ^ 36 - 1) (execs rd36FastCode)
      (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧ Keep c c' ∧
        c'.data.regs u3 = rdVal w (c.data.mem (a + S / w)) (c.data.mem (a + S / w + 1)) (S % w) 36 ∧
        c'.data.regs u4 = 1) 16 (fun _ => B0) := by
  have hr : S % w < w := Nat.mod_lt _ (by pm_omega); have hwfit : Fits w w := Nat.lt_two_pow_self (n := w)
  refine detT_csym_mk hb (by csym_run_d rd36FastCode)
    (fun c ⟨hW, hM, hA, hS, hE⟩ => by
      csym_eval [hW, hM, hA, hS, hE]
      have h5 : (c.data.mem (a + S / w) &&& (2 ^ w - 1)) >>> (S % w) < 2 ^ w :=
        lt_of_le_of_lt (Nat.shiftRight_le _ _) (and_two_pow_sub_one_lt (w := w) le_rfl)
      have h10 := shift_one_lt hr; have h11 := fits_mono h10 (Nat.sub_le _ 1)
      have h14 := shl_rem_lt (x := c.data.mem (a + S / w + 1)) hr
      (try repeat' with_reducible refine And.intro ?_ ?_); all_goals first
        | exact fits_mono hfS (Nat.div_le_self _ _) | exact fits_mono hwfit (le_of_lt hr)
        | exact fits_mono hfa (by pm_omega) | exact and_two_pow_sub_one_lt le_rfl | exact h5
        | exact fits_64 hw (by decide) | exact hfa | exact h10 | exact h11
        | exact lt_of_le_of_lt Nat.and_le_right h11 | exact fits_mono hwfit (Nat.sub_le _ _) | exact h14
        | exact Nat.or_lt_two_pow h5 h14 | exact lt_of_le_of_lt Nat.and_le_right (fits_64 hw (by decide)))
    (fun _ ⟨hW, hM, hA, hS, hE⟩ => by csym_eval [hW, hM, hA, hS, hE]; generalize S / w = q at hB ⊢; pm_omega)
    (fun _ ⟨hW, hM, hA, hS, hE⟩ _ hq' hr' hm' => by
      dsimp only [SymMem.eval] at hm'
      exact ⟨hq', hm', keep_sym hr', by csym_reg hr' [hW, hM, hA, hS, hE]; exact rd36Fast_eq_rdVal hr (by pm_omega), by csym_reg hr' []⟩)

theorem fits_or_32 {a b : Nat} (hw : 64 ≤ w) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : Fits w (a ||| b) :=
  fits_64 hw (lt_trans (Nat.or_lt_two_pow ha hb) (by decide))

theorem packBE32_detT (o B0 : Nat) (hb : BlockAt p o packBE32Code) (g : Nat) (hw : 64 ≤ w) (hg : g < 2 ^ 36) :
    DetT (spec := spec) w M p o 19 (fun c => c.data.regs u3 = g ∧ c.data.regs u4 = 1 ∧ c.data.regs xB = 255)
      (execs packBE32Code)
      (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧ Keep c c' ∧ c'.data.regs u1 = packBE32 g)
      19 (fun _ => B0) := by
  have hb0 := sh_and255_lt (g := g) (k := 1) (s := 24) (by decide)
  have hb1 := sh_and255_lt (g := g) (k := 10) (s := 16) (by decide)
  have hb2 := sh_and255_lt (g := g) (k := 19) (s := 8) (by decide)
  have hb3 : g >>> 28 < 2 ^ 32 := by rw [Nat.shiftRight_eq_div_pow]; pm_omega
  have f0 := fits_64 hw (lt_trans hb0 (by decide)); have f1 := fits_64 hw (lt_trans hb1 (by decide))
  have f2 := fits_64 hw (lt_trans hb2 (by decide)); have f01 := fits_or_32 hw hb0 hb1
  have f012 := fits_or_32 hw (Nat.or_lt_two_pow hb0 hb1) hb2
  have f0123 := fits_or_32 hw (Nat.or_lt_two_pow (Nat.or_lt_two_pow hb0 hb1) hb2) hb3
  exact detT_csym_mk hb (by csym_run_d packBE32Code)
    (fun _ ⟨hu3, hu4, hxB⟩ => by
      csym_eval [hu3, hu4, hxB]; (try repeat' with_reducible refine And.intro ?_ ?_); all_goals first
        | with_reducible assumption | exact fits_64 hw (by decide)
        | exact fits_64 hw (lt_trans (lt_of_le_of_lt (Nat.shiftRight_le _ _) hg) (by decide))
        | exact fits_64 hw (lt_of_le_of_lt Nat.and_le_right (by decide)))
    (fun _ _ => by csym_eval [])
    (fun _ ⟨hu3, hu4, hxB⟩ _ hq' hr' hm' => by dsimp only [SymMem.eval] at hm'; exact ⟨hq', hm', keep_sym hr', by csym_reg hr' [packBE32, hu3, hu4, hxB]⟩)

theorem packLE32_detT (o B0 : Nat) (hb : BlockAt p o packLE32Code) (g : Nat) (hw : 64 ≤ w) (hg : g < 2 ^ 36) :
    DetT (spec := spec) w M p o 19 (fun c => c.data.regs u3 = g ∧ c.data.regs u4 = 1 ∧ c.data.regs xB = 255)
      (execs packLE32Code)
      (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧ Keep c c' ∧ c'.data.regs u3 = packLE32 g)
      19 (fun _ => B0) := by
  have hb0 : (g >>> 1) &&& 255 < 2 ^ 32 := lt_of_le_of_lt Nat.and_le_right (by decide)
  have hb1 := sh_and255_lt (g := g) (k := 10) (s := 8) (by decide)
  have hb2 := sh_and255_lt (g := g) (k := 19) (s := 16) (by decide)
  have hb3 : (g >>> 28) <<< 24 < 2 ^ 32 := by rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; pm_omega
  have f1 := fits_64 hw (lt_trans hb1 (by decide)); have f2 := fits_64 hw (lt_trans hb2 (by decide))
  have f3 := fits_64 hw (lt_trans hb3 (by decide)); have f01 := fits_or_32 hw hb0 hb1
  have f012 := fits_or_32 hw (Nat.or_lt_two_pow hb0 hb1) hb2
  have f0123 := fits_or_32 hw (Nat.or_lt_two_pow (Nat.or_lt_two_pow hb0 hb1) hb2) hb3
  exact detT_csym_mk hb (by csym_run_d packLE32Code)
    (fun _ ⟨hu3, hu4, hxB⟩ => by
      csym_eval [hu3, hu4, hxB]; (try repeat' with_reducible refine And.intro ?_ ?_); all_goals first
        | with_reducible assumption | exact fits_64 hw (by decide)
        | exact fits_64 hw (lt_trans (lt_of_le_of_lt (Nat.shiftRight_le _ _) hg) (by decide))
        | exact fits_64 hw (lt_of_le_of_lt Nat.and_le_right (by decide)))
    (fun _ _ => by csym_eval [])
    (fun _ ⟨hu3, hu4, hxB⟩ _ hq' hr' hm' => by dsimp only [SymMem.eval] at hm'; exact ⟨hq', hm', keep_sym hr', by csym_reg hr' [packLE32, hu3, hu4, hxB]⟩)

theorem dB_chunk4 {pbs32 : List (BitVec 8)} (hlen : pbs32.length = 32) (j t : Nat) (hj : j < 8) (ht : t < 32) :
    (deframe 32 pbs32)[32 * j + t]'(by rw [deframe_length]; pm_omega) =
      dB [pbs32[4 * j]'(by pm_omega), pbs32[4 * j + 1]'(by pm_omega), pbs32[4 * j + 2]'(by pm_omega), pbs32[4 * j + 3]'(by pm_omega)] t := by
  simp only [deframe, List.getElem_ofFn, dB]
  rw [show (32 * j + t) / 8 = 4 * j + t / 8 by pm_omega, show (32 * j + t) % 8 = t % 8 by pm_omega,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by pm_omega), Option.getD_some]
  rcases (show t / 8 = 0 ∨ t / 8 = 1 ∨ t / 8 = 2 ∨ t / 8 = 3 by pm_omega) with h | h | h | h <;> simp [h]

def prevEntryAt (bs : Bytes) (pos0 idx : Nat) : BitVec 32 × BitVec 256 :=
  (e2eReadU32BE ((bs.drop (pos0 + 36 * idx)).take 4), bytesToKey32 ((bs.drop (pos0 + 36 * idx + 4)).take 32))
def prevListPrefix (bs : Bytes) (pos0 j : Nat) : List (BitVec 32 × BitVec 256) :=
  List.ofFn (fun i : Fin j => prevEntryAt bs pos0 i.val)
theorem prevListPrefix_succ (bs : Bytes) (pos0 j : Nat) :
    prevListPrefix bs pos0 (j + 1) = prevListPrefix bs pos0 j ++ [prevEntryAt bs pos0 j] := by
  unfold prevListPrefix; refine List.ext_getElem (by simp) fun i hi1 _ => ?_
  simp only [List.getElem_ofFn]; by_cases hilt : i < j
  · rw [List.getElem_append_left (by simp; exact hilt)]; simp
  · obtain rfl : i = j := by simp at hi1; pm_omega
    rw [List.getElem_append_right (by simp)]; simp
theorem splitSpqrPrev_fst_eq_prefix {s : SliceRef} {bs : Bytes} (hs : s.Valid bs.length) :
    let m := min 2201 (s.len / 36); (splitSpqrPrev 2201 (s.bytes bs)).1 = prevListPrefix bs s.pos m := by
  intro m; have hlen := sliceRef_bytes_length hs; have hsp := splitSpqrPrev_eq 2201 (s.bytes bs)
  dsimp only at hsp; rw [hsp]; dsimp only; unfold prevListPrefix prevEntryAt
  refine List.ext_getElem (by simp [hlen, m]) fun i _ hi2 => ?_; simp only [List.getElem_ofFn]
  have hi_m : i < m := by simp at hi2; exact hi2
  have hm_le : 36 * m ≤ s.len := by have : m ≤ s.len / 36 := Nat.min_le_right _ _; have := Nat.mul_div_le s.len 36; pm_omega
  rw [slice_sub_eq (by pm_omega : 36 * i + 4 ≤ s.len), slice_sub_eq (by pm_omega : (36 * i + 4) + 32 ≤ s.len),
    show s.pos + (36 * i + 4) = s.pos + 36 * i + 4 by pm_omega]

def dirHeapInc (w : Nat) (d : FlatDir) : Nat :=
  if d.present = 1 then
    let m := min 2201 (d.prev.len / 36)
    2 + ((9 * min d.next.len 64) / w + 2) + 2 + m * (8 + 255 / w) + ((9 * min (d.prev.len - 36 * m) 35) / w + 2) + 7
  else 0
theorem dirHeapInc_le {d : FlatDir} (hw : 64 ≤ w) : dirHeapInc w d ≤ 24250 := by
  unfold dirHeapInc; split_ifs
  · dsimp only; set m := min 2201 (d.prev.len / 36); have hm_le : m ≤ 2201 := Nat.min_le_left _ _
    have := Nat.div_le_div (show 9 * min d.next.len 64 ≤ 576 by pm_omega) hw (by decide : 64 ≠ 0)
    have := Nat.div_le_div (show 255 ≤ 255 by pm_omega) hw (by decide : 64 ≠ 0)
    have := Nat.mul_le_mul hm_le (show 8 + 255 / w ≤ 11 by pm_omega)
    have := Nat.div_le_div (show 9 * min (d.prev.len - 36 * m) 35 ≤ 315 by pm_omega) hw (by decide : 64 ≠ 0); pm_omega
  · pm_omega

def linkV {ℓ : Nat} {Pt : Type} (bs : Bytes) (lk : FlatLink) : (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote :=
  ((lk.send.toOptPB bs).map spqrDirToV, (lk.recv.toOptPB bs).map spqrDirToV)
def linkHeapInc (w : Nat) (lk : FlatLink) : Nat := dirHeapInc w lk.send + dirHeapInc w lk.recv + 4
theorem linkHeapInc_le {lk : FlatLink} (hw : 64 ≤ w) : linkHeapInc w lk ≤ 48600 := by
  unfold linkHeapInc; have := dirHeapInc_le (d := lk.send) hw; have := dirHeapInc_le (d := lk.recv) hw; pm_omega
def linksHeapSum (w : Nat) : List FlatLink → Nat
  | [] => 0 | lk :: rest => linkHeapInc w lk + linksHeapSum w rest
theorem linksHeapSum_append (w : Nat) (l1 l2 : List FlatLink) :
    linksHeapSum w (l1 ++ l2) = linksHeapSum w l1 + linksHeapSum w l2 := by
  induction l1 with | nil => simp [linksHeapSum] | cons lk rest ih => simp only [List.cons_append, linksHeapSum, ih]; pm_omega
theorem linksHeapSum_le (l : List FlatLink) (hw : 64 ≤ w) : linksHeapSum w l ≤ 48600 * l.length := by
  induction l with | nil => simp [linksHeapSum] | cons lk rest ih => simp only [linksHeapSum, List.length_cons]; have := linkHeapInc_le (lk := lk) hw; pm_omega

def chSpineMem (m0 : Nat → Nat) (hpDyn hp_sp pDir pCur pNr pSnd pPrm : Nat) : Nat → Nat :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update m0 hp_sp (hp_sp + 1)) (hp_sp + 1) pDir)
      (hp_sp + 2) (hp_sp + 3)) (hp_sp + 3) pCur) (hp_sp + 4) (hp_sp + 5))
    (hp_sp + 6) (hp_sp + 7)) (hp_sp + 7) pNr) (hp_sp + 8) (hp_sp + 9))
  (hp_sp + 9) pSnd) (hp_sp + 10) pPrm) (hpDyn + 4) hp_sp) (hp_sp + 5) (hp_sp + 11)
theorem chSpineMem_below {m0 : Nat → Nat} {hpDyn hp_sp pDir pCur pNr pSnd pPrm z : Nat}
    (hz : z < hp_sp) (hne : z ≠ hpDyn + 4) :
    chSpineMem m0 hpDyn hp_sp pDir pCur pNr pSnd pPrm z = m0 z := by unfold chSpineMem; upd_o
theorem chSpineMem_at {m0 : Nat → Nat} {hpDyn hp_sp pDir pCur pNr pSnd pPrm k : Nat}
    (hlt : hpDyn + 4 < hp_sp) : k < 11 →
    chSpineMem m0 hpDyn hp_sp pDir pCur pNr pSnd pPrm (hp_sp + k) =
      match k with
      | 0 => hp_sp + 1 | 1 => pDir | 2 => hp_sp + 3 | 3 => pCur | 4 => hp_sp + 5
      | 5 => hp_sp + 11 | 6 => hp_sp + 7 | 7 => pNr | 8 => hp_sp + 9 | 9 => pSnd | _ => pPrm := by
  intro hk; unfold chSpineMem; interval_cases k <;> simp (discharger := pm_omega) only [Nat.add_zero, Function.update_of_ne, Function.update_self]

theorem repr_opt_spine6 {ℓ : Nat} {Pt : Type} [BitCodec Pt] {w hb hp_cur base : Nat}
    {m : Nat → Nat} {t1 t2 t3 t4 t5 t6 : Ty (atomicSig ℓ Pt)}
    {v1 : t1.denote} {v2 : t2.denote} {v3 : t3.denote} {v4 : t4.denote} {v5 : t5.denote} {v6 : t6.denote}
    {p1 p2 p3 p4 p5 p6 : Nat}
    (h1 : R ℓ Pt w hb hp_cur m t1 v1 p1) (h2 : R ℓ Pt w hb hp_cur m t2 v2 p2)
    (h3 : R ℓ Pt w hb hp_cur m t3 v3 p3) (h4 : R ℓ Pt w hb hp_cur m t4 v4 p4)
    (h5 : R ℓ Pt w hb hp_cur m t5 v5 p5) (h6 : R ℓ Pt w hb hp_cur m t6 v6 p6)
    (hpos : 0 < base) (hlo : hb ≤ base) (hhi : base + 11 ≤ hp_cur)
    (hm : ∀ k, k < 11 → m (base + k) =
      match k with
      | 0 => base + 1 | 1 => p1 | 2 => base + 3 | 3 => p2 | 4 => base + 5
      | 5 => p3 | 6 => base + 7 | 7 => p4 | 8 => base + 9 | 9 => p5 | _ => p6) :
    R ℓ Pt w hb hp_cur m (.opt (.prod t1 (.prod t2 (.prod t3 (.prod t4 (.prod t5 t6))))))
      (some (v1, (v2, (v3, (v4, (v5, v6)))))) base :=
  repr_some_mk (repr_prod_mk h1 (repr_prod_mk h2 (repr_prod_mk h3 (repr_prod_mk h4
    (repr_prod_mk h5 h6 (hm 9 (by decide)) (hm 10 (by decide)) (by pm_omega) (by pm_omega) (by pm_omega))
    (hm 7 (by decide)) (hm 8 (by decide)) (by pm_omega) (by pm_omega) (by pm_omega))
    (hm 5 (by decide)) (hm 6 (by decide)) (by pm_omega) (by pm_omega) (by pm_omega))
    (hm 3 (by decide)) (hm 4 (by decide)) (by pm_omega) (by pm_omega) (by pm_omega))
    (hm 1 (by decide)) (hm 2 (by decide)) (by pm_omega) (by pm_omega) (by pm_omega))
    (by simpa using hm 0 (by decide)) hpos hlo (by pm_omega)

section WithSC

variable {ℓ : Nat} {Pt : Type} [BitCodec Pt] {S : SC w}

local notation "DA" => DetTAt (spec := spec) w M p
local macro "DB" o:term:max L:term:max Pre:term:max Q:term:max T:term:max : term =>
  `(DetTB (spec := spec) w M p $o $L $Pre $Q $T (fun _ => S.B0))
local macro "sAt" s:term:max : term => `(S.C.hp + 128 + $s)

theorem finishOut_detT {o hp_end : Nat} (hb : BlockAt p o (finishOutCode S.dst))
    (v1Opt : Option Bytes) (vnOpt : Option (spqrVnT (ℓ := ℓ) (Pt := Pt)).denote)
    (chOpt : Option (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote)
    (hhb0 : S.hb0 ≤ S.C.hp) (hdst : S.C.fp + S.dst < S.C.hp) (hfh : Fits w S.C.hpDyn) (hB : S.C.hpDyn ≤ S.B0) :
    DetT (spec := spec) w M p o 6
      (fun c => OI S.C hp_end c ∧
        R ℓ Pt w (S.C.hpDyn + 5) hp_end c.data.mem (.opt (B 32)) v1Opt (c.data.mem (S.C.hpDyn + 1)) ∧
        R ℓ Pt w (S.C.hpDyn + 5) hp_end c.data.mem (.opt spqrVnT) vnOpt (c.data.mem (S.C.hpDyn + 3)) ∧
        R ℓ Pt w (S.C.hpDyn + 5) hp_end c.data.mem (.opt spqrChainT) chOpt (c.data.mem (S.C.hpDyn + 4)))
      (execs (finishOutCode S.dst))
      (fun _ c' => c'.queries = S.C.q0 ∧ c'.data.regs regFp = S.C.fp ∧ c'.data.regs regHp = hp_end ∧
        (∀ a, a < S.C.hp → a ≠ S.C.fp + S.dst → c'.data.mem a = S.m0 a) ∧
        R ℓ Pt w S.hb0 (c'.data.regs regHp) c'.data.mem (.opt spqrStatePartsT)
          (some (v1Opt, (vnOpt, chOpt))) (c'.data.mem (S.C.fp + S.dst))) 6 (fun _ => S.B0) := by
  refine detT_csym_mk hb (by csym_run_d finishOutCode)
    (fun _ ⟨hI, _⟩ => by have := hI.hhd; csym_eval [hI.hxF, hI.hfp]; fits_o S.hw hfh)
    (fun _ ⟨hI, _⟩ => by have := hI.hhd; csym_eval [hI.hxF, hI.hfp]; somega)
    (fun c ⟨hI, hV1, hVn, hCh⟩ c' hq' hr' hm' => ?_)
  have := hI.hhd; have := hI.hcur; have hsR' : c.data.mem (sAt 31) = S.C.hpDyn := hI.hsR
  csym_eval [hI.hxF, hI.hfp, sRes, hsR'] at hm'
  have hupd : ∀ z, z ≠ S.C.fp + S.dst → c'.data.mem z = c.data.mem z := fun z hne => by rw [hm', Function.update_of_ne hne]
  have hhp' : c'.data.regs regHp = hp_end := rk hr' regHp hI.hhp
  refine ⟨hq'.trans hI.hq, rk hr' regFp hI.hfp, hhp',
    fun a ha hne => (hupd a hne).trans ((hI.hlo a (by pm_omega)).trans (S.hEnv.hlow0 a ha hne)), ?_⟩
  rw [hhp', show c'.data.mem (S.C.fp + S.dst) = S.C.hpDyn by rw [hm', Function.update_self]]
  have liftR : ∀ {t : Ty (atomicSig ℓ Pt)} {val : t.denote} {off : Nat}, off < 5 →
      R ℓ Pt w (S.C.hpDyn + 5) hp_end c.data.mem t val (c.data.mem (S.C.hpDyn + off)) →
      R ℓ Pt w S.C.hpDyn hp_end c'.data.mem t val (c'.data.mem (S.C.hpDyn + off)) := fun {t val off} hoff hR => by
    rw [hupd (S.C.hpDyn + off) (by pm_omega)]
    exact repr_lift (by pm_omega) le_rfl (fun z hz1 _ => hupd z (by pm_omega)) t val _ hR
  exact Repr_mono_hb (by pm_omega) (.opt spqrStatePartsT) _ S.C.hpDyn
    (repr_some_mk (repr_prod_mk (liftR (off := 1) (by decide) hV1)
      (repr_prod_mk (liftR (off := 3) (by decide) hVn) (liftR (off := 4) (by decide) hCh) rfl rfl (by pm_omega) (by pm_omega) (by pm_omega))
      rfl (by rw [hupd _ (by pm_omega), hI.hm2]) (by pm_omega) (by pm_omega) (by pm_omega))
      (by rw [hupd _ (by pm_omega), hI.hm0]) (by pm_omega) le_rfl (by pm_omega))

theorem allocClampedSlice_detTB (capVal o hp_cur : Nat) (hb : BlockAt p o (allocClampedSliceCode capVal o))
    (s : SliceRef) (hcap : capVal ≤ 64) (hval : s.Valid S.bs.length)
    (hfh : Fits w (hp_cur + (9 * min s.len capVal) / w + 2))
    (hB : hp_cur + (9 * min s.len capVal) / w + 2 < S.B0) :
    let k := min s.len capVal; let hp_next := hp_cur + (9 * k) / w + 2
    DB o 61 (fun c => OI S.C hp_cur c ∧ BitRegs w c ∧ c.data.regs xS = s.pos ∧ c.data.regs xE = s.len)
      (fun c c' => OI S.C hp_next c' ∧ BitRegs w c' ∧ c'.data.regs u2 = hp_cur ∧
        V1Keep S.C.hp hp_cur mk0 c.data.mem c'.data.mem ∧
        R ℓ Pt w hp_cur hp_next c'.data.mem (B 32) ((s.bytes S.bs).take capVal) hp_cur) (capVal * 38 + 25) := by
  intro k hp_next; have hw := S.hw; have hw0 : 0 < w := by pm_omega
  unfold SliceRef.Valid at hval; have hk_le_len := Nat.min_le_left s.len capVal; have hk_le_cap := Nat.min_le_right s.len capVal
  have hBp : hp_cur + 2 < S.B0 := by have := Nat.zero_le ((9 * min s.len capVal) / w); pm_omega
  have hfh0 : Fits w hp_cur := fits_mono hfh (by generalize (9 * k) / w = q; pm_omega)
  let slice := (S.bs.drop s.pos).take k
  have hsl_len : slice.length = k := by dsimp only [slice]; rw [List.length_take, List.length_drop]; pm_omega
  have hsrc_lt_hp : ∀ i, i < 9 * s.pos + 9 * k → S.x + 1 + i / w < S.C.hp := fun i hi => by
    have hdiv := div_lt_wordsFor (i := i) (L := (BitCodec.encode S.bs).length) hw0 (by rw [enc_len S.bs]; pm_omega)
    have := S.hEnv.hBlob.2.2.1; generalize i / w = q at hdiv ⊢; pm_omega
  obtain ⟨h0, hbCl⟩ := blkL (oB := o + 54) (hb : BlockAt p o _)
  obtain ⟨h1, hbCp⟩ := blkL (oB := o + 16) h0 rfl; obtain ⟨hbLd, hbPr⟩ := blkL (oB := o + 5) h1 rfl
  refine detTAt_intro fun c0 ⟨hI0, hB0, hxS0, hxE0⟩ => ?_; have := hI0.hhd; have := hI0.hcur
  refine sT (ldSlot S.C xA hbLd hw (by decide) (by decide) hfh0 (by pm_omega)) hI0 fun _ ⟨hI1, hm1, hxA1, hr1⟩ => ?_
  have hxA1' : _ = S.x + 1 := hxA1.trans (by simpa using S.hEnv.hs0)
  have hxS1 : _ = s.pos := (hr1 xS (by decide) (by decide) (by decide)).trans hxS0
  have hxE1 : _ = s.len := (hr1 xE (by decide) (by decide) (by decide)).trans hxE0
  have hB1 := bitRegs_of_ld hB0 hr1; have hk_eq : s.len - (s.len - capVal) = k := by dsimp only [k]; pm_omega
  let m_mid := Function.update c0.data.mem (hp_cur + 1) 0
  refine detTAt_csym 11 hbPr (by csym_run)
    (by csym_eval [hI1.hhp, hxS1, hxE1, hk_eq]
        (try repeat' with_reducible refine And.intro ?_ ?_); all_goals first
          | exact fits_64 hw (by pm_omega) | exact fits_mono S.hEnv.hfBs (by pm_omega)
          | exact fits_mono hfh (by generalize (9 * k) / w = q; pm_omega))
    (by csym_eval [hI1.hhp]; pm_omega) fun c2 hq2 hr2 hm2 => ?_
  csym_eval [hI1.hhp, hm1] at hm2
  have hD2 : c2.data.regs xD = hp_cur + 1 := by csym_reg hr2 [hI1.hhp]
  have hE2 : c2.data.regs xE = 9 * s.pos + 9 * k := by csym_reg hr2 [hxS1, hxE1, hk_eq]; pm_omega
  have hfa : Fits w (S.x + 1 + (9 * s.pos + 9 * k) / w + 1) := by
    by_cases hz : 9 * s.pos + 9 * k = 0
    · rw [hz, Nat.zero_div]; have := S.hEnv.hBlob.2.2.1; exact fits_mono hfh0 (by pm_omega)
    · have hlt := hsrc_lt_hp (9 * s.pos + 9 * k - 1) (by pm_omega); have hle_q := div_le_pred_div_succ hw0 (by pm_omega : 0 < 9 * s.pos + 9 * k)
      exact fits_mono hfh0 (by generalize (9 * s.pos + 9 * k - 1) / w = q at hlt hle_q; generalize (9 * s.pos + 9 * k) / w = q2 at hle_q ⊢; pm_omega)
  have hcpBT4 := copyLoop_detBT4 (spec := spec) (M := M) (o + 16) (maxFields (copyLoop (o + 16)))
    S.B0 hbCp (S.x + 1) (hp_cur + 1) (9 * s.pos) 0 k m_mid c2.data.regs S.C.q0 (by pm_omega)
    (fits_mono S.hEnv.hfBs (by pm_omega)) hfa (fits_64 hw (by pm_omega))
    (fits_mono hfh (by simp only [Nat.zero_add]; generalize (9 * k) / w = q; pm_omega))
    (fun i hi => lt_of_lt_of_le (hsrc_lt_hp i hi) (by pm_omega))
    (fun t ht => by have hdv := Nat.div_le_div_right (c := w) (show 0 + t ≤ 9 * k by pm_omega)
                    generalize (0 + t) / w = q1 at hdv ⊢; generalize (9 * k) / w = q2 at hdv hB ⊢; pm_omega) le_rfl
  refine detTAt_step_detBT4Ex hcpBT4
    ⟨le_rfl, hq2.trans hI1.hq, rk hr2 xW hB1.hW, rk hr2 xMask hB1.hM, rk hr2 xA hxA1', hD2, hE2,
      rk hr2 xB hB1.hB, by csym_reg hr2 [hxS1]; pm_omega, by csym_reg hr2 []; simp, fun _ _ _ _ => rfl,
      fun z _ => congrFun hm2 z, fun _ hi => by pm_omega, fun _ ht => by simp at ht, by rw [hm2]; simp⟩
    le_rfl (fun c3 ⟨_, hq3, hW3, hM3, _, hD3, _, hB3, _, hP3, hrs3, hlow3, _, hcopy3, hinv3⟩ => ?_)
    rfl (by simp only [copyLoop_length]; pm_omega) (by have := Nat.mul_le_mul_right 38 hk_le_cap; pm_omega)
  simp only [Nat.sub_zero, Nat.zero_add] at hP3 hcopy3 hinv3
  refine detTAt_csym_end hbCl (by csym_run_d closeBytesBlobCode)
    (by csym_eval [hW3, hD3, hP3]; have := Nat.div_le_self (9 * k) w
        (try repeat' with_reducible refine And.intro ?_ ?_); all_goals first
          | exact fits_64 hw (by pm_omega) | exact fits_mono hfh (by generalize (9 * k) / w = q; pm_omega))
    (by csym_eval [hD3]; pm_omega) (fun c' hq' hr' hm' => ?_)
    (by simp only [copyLoop_length]) (by simp only [copyLoop_length])
    (by simp only [copyLoop_length]; have := Nat.mul_le_mul_right 38 hk_le_cap; pm_omega)
  csym_eval [hD3, hP3] at hm'; rw [show hp_cur + 1 - 1 = hp_cur by pm_omega] at hm'
  have hkeep_pre : ∀ z, z < hp_cur → c'.data.mem z = c0.data.mem z := fun z hz => by
    rw [hm', Function.update_of_ne (by pm_omega), hlow3 z (by pm_omega)]; dsimp only [m_mid]; upd_o
  refine ⟨outInv_of_keep hI0 (hq'.trans hq3) ((rk hr' regFp (hrs3 regFp (by decide) (by decide) (by decide))).trans (rk hr2 regFp hI1.hfp))
      (by csym_reg hr' [hp_next, hD3, hP3, hW3]; generalize (9 * k) / w = q; pm_omega)
      ((rk hr' xF (hrs3 xF (by decide) (by decide) (by decide))).trans (rk hr2 xF hI1.hxF))
      (by dsimp only [hp_next]; generalize (9 * k) / w = q; pm_omega) hkeep_pre,
    bitRegs_sym_keep ⟨hW3, hM3, hB3⟩ hr', by csym_reg hr' [hD3]; pm_omega, vk_of_lt hkeep_pre, ?_⟩
  rw [sliceRef_bytes_take S.bs capVal]; apply bytes_repr slice (by pm_omega) (by rw [hsl_len]; exact fits_64 hw (by pm_omega))
  have hLb : (BitCodec.encode slice).length = 9 * k + 1 := by rw [enc_len, hsl_len]
  have hwf : wordsFor w (BitCodec.encode slice).length = (9 * k) / w + 1 := by rw [hLb, wordsFor_eq hw0 (by pm_omega)]; simp
  refine ⟨by rw [hm', Function.update_self, hLb], le_rfl, by rw [hwf]; dsimp only [hp_next]; pm_omega, ?_⟩
  rw [unpackWords_eq_iff_sb hw0]; intro i hi; rw [hLb] at hi
  rw [show sb w c'.data.mem (hp_cur + 1) i = sb w c3.data.mem (hp_cur + 1) i by unfold sb; rw [hm', Function.update_of_ne (by generalize i / w = q; pm_omega)],
    show (BitCodec.encode slice)[i]'(by rw [hLb]; exact hi) = (BitCodec.encode slice).getD i false by simp [List.getD, List.getElem?_eq_getElem (by rw [hLb]; exact hi)]]
  by_cases hi9 : i < 9 * k
  · rw [hcopy3 i hi9]; have hlt_hp := hsrc_lt_hp (9 * s.pos + i) (by pm_omega)
    have hge_hb0 : S.hb0 ≤ S.x + 1 + (9 * s.pos + i) / w := by have := S.hEnv.hBlob.2.1; generalize (9 * s.pos + i) / w = q; pm_omega
    have hsbm : sb w m_mid (S.x + 1) (9 * s.pos + i) = sb w S.m0 (S.x + 1) (9 * s.pos + i) := by
      unfold sb; dsimp only [m_mid]; rw [Function.update_of_ne (by pm_omega), hI0.hlo _ (by pm_omega),
        S.hEnv.hlow0 _ hlt_hp (Nat.ne_of_gt (lt_of_lt_of_le S.hEnv.hdst hge_hb0))]
    rw [hsbm, sb_slice_eq hw0 S.hEnv.hBlob (by rw [hsl_len]; pm_omega) (by dsimp only [slice]; rw [hsl_len]) (by rw [hsl_len]; exact hi9)]
  · obtain rfl : i = 9 * k := by pm_omega
    rw [show 9 * k = 9 * slice.length by rw [hsl_len], enc_gD_last slice]; unfold sb; rw [hsl_len]; exact testBit_false_of_lt_pow hinv3 le_rfl

theorem allocSlotSlice_detTB (sPos sLen capVal sDst o hp_cur : Nat)
    (hb : BlockAt p o (ldSlotLo sPos xS +++ ldSlotLo sLen xE +++ allocClampedSliceCode capVal (o + 10) +++ stScr sDst u2))
    (s : SliceRef) (hsPos : sPos ≤ 64) (hsLen : sLen ≤ 64) (hcap : capVal ≤ 64) (hsDst : sDst < 31)
    (hmPos : S.C.m_in (S.C.hp + sPos) = s.pos) (hmLen : S.C.m_in (S.C.hp + sLen) = s.len)
    (hval : s.Valid S.bs.length) (hfh : Fits w (hp_cur + (9 * min s.len capVal) / w + 2))
    (hB : hp_cur + (9 * min s.len capVal) / w + 2 < S.B0) :
    let hp_next := hp_cur + (9 * min s.len capVal) / w + 2
    DB o 74 (fun c => OI S.C hp_cur c ∧ BitRegs w c)
      (fun c c' => OI S.C hp_next c' ∧ BitRegs w c' ∧ c'.data.mem (sAt sDst) = hp_cur ∧
        V1Keep S.C.hp hp_cur (1 <<< sDst) c.data.mem c'.data.mem ∧
        R ℓ Pt w hp_cur hp_next c'.data.mem (B 32) ((s.bytes S.bs).take capVal) hp_cur) (capVal * 38 + 38) := by
  intro hp_next; have hBp : hp_cur + 2 < S.B0 := by have := Nat.zero_le ((9 * min s.len capVal) / w); pm_omega
  have hfh0 : Fits w hp_cur := fits_mono hfh (by generalize (9 * min s.len capVal) / w = q; pm_omega)
  obtain ⟨h0, hbSt⟩ := blkL (oB := o + 71) hb; obtain ⟨h1, hbSl⟩ := blkL (oB := o + 10) h0 rfl
  obtain ⟨hbP, hbL⟩ := blkL (oB := o + 5) h1 rfl
  refine detTAt_intro fun _ ⟨hI0, hB0⟩ => ?_; have := hI0.hhd; have := hI0.hcur
  refine sT (ldSlot S.C xS hbP S.hw hsPos (by decide) hfh0 (by pm_omega)) hI0 fun _ ⟨hI1, hm1, hxS1, hr1⟩ =>
    sT (ldSlot S.C xE hbL S.hw hsLen (by decide) hfh0 (by pm_omega)) hI1 fun _ ⟨hI2, hm2, hxE2, hr2⟩ => ?_
  have dSl := allocClampedSlice_detTB (spec := spec) (M := M) (ℓ := ℓ) (Pt := Pt) (S := S) capVal (o + 10) hp_cur hbSl s hcap hval hfh hB; dsimp only at dSl
  exact sTB dSl ⟨hI2, bitRegs_of_ld (bitRegs_of_ld hB0 hr1) hr2,
      (hr2 xS (by decide) (by decide) (by decide)).trans (hxS1.trans hmPos), hxE2.trans hmLen⟩
    fun _ ⟨hI3, hB3, hu2_3, hk3, hR3⟩ => sTe (stScr' S.C u2 hbSt S.hw hsDst (by decide) hfh (by pm_omega)) hI3
      fun _ ⟨hI4, hm4, hr4⟩ => ⟨hI4, bitRegs_of_st hB3 hr4, upd_self_eq hm4 hu2_3,
        hm4.symm ▸ vk_upd_single (hm1 ▸ (hm2 ▸ hk3)) hsDst, repr_upd_outside hm4 (.inl (by pm_omega)) (B 32) _ hp_cur hR3⟩

theorem buildOptVn_detTB (o hp1 : Nat) (hb : BlockAt p o (buildOptVnCode w o)) (vn : FlatVn)
    (hvnV : vn.Valid S.bs.length) (hvnEq : vn = (slotsToFlat (fun k => S.C.m_in (S.C.hp + k)) [] [] []).vn)
    (hfh : Fits w (hp1 + 30)) (hB : hp1 + 30 ≤ S.B0) :
    let hp2 := hp1 + if vn.present = 1 then
      ((9 * min vn.auth.len 64) / w + 2) + 4 + (if vn.cpPresent = 1 then 7 else 0) + 7 else 0
    DB o 219 (OI S.C hp1)
      (fun c c' => OI S.C hp2 c' ∧ hp1 ≤ hp2 ∧ hp2 ≤ hp1 + 30 ∧
        AgreeOn (S.C.hpDyn + 5) hp1 c.data.mem c'.data.mem ∧
        c'.data.mem (S.C.hpDyn + 1) = c.data.mem (S.C.hpDyn + 1) ∧
        R ℓ Pt w (S.C.hpDyn + 5) hp2 c'.data.mem (.opt spqrVnT) ((vn.toOptPB S.bs).map spqrVnToV) (c'.data.mem (S.C.hpDyn + 3))) 2700 := by
  intro hp2; obtain ⟨hpres01, hauthV, hdir_lt, hmin_lt, hcp01, hcpV⟩ := hvnV; have hw := S.hw
  have hdiv64 : (9 * min vn.auth.len 64) / w ≤ 9 := by have := Nat.div_le_div (show 9 * min vn.auth.len 64 ≤ 576 by pm_omega) hw (by decide : 64 ≠ 0); pm_omega
  have hhp2_bound : hp2 ≤ hp1 + 30 := by dsimp only [hp2]; generalize (9 * min vn.auth.len 64) / w = q at hdiv64 ⊢; split_ifs <;> pm_omega
  obtain ⟨hbPre, hbIte⟩ := blkL (oB := o + 15) (hb : BlockAt p o _) rfl
  refine detTAt_intro fun c0 hI0 => ?_; have := hI0.hhd; have hcur := hI0.hcur
  refine sTB (initPresCheck_detTB (spec := spec) (M := M) (pres := vn.present) S.C hbPre hw (by decide) (by rw [hvnEq]; rfl)
      (fits_mono hfh (by pm_omega)) (by pm_omega)) hI0 fun _ ⟨hI1, hB1, hm1, hxA1, hu1_1⟩ => ?_
  rcases (show vn.present = 0 ∨ vn.present = 1 by pm_omega) with hvp0 | hvp1
  · refine detTAt_ite_true1 hbIte (by simp only [condHolds, hxA1, hu1_1, hvp0]; decide) (fun hbT => ?_) (hL := by sp_len)
    sp_len at hbT ⊢
    rw [show hp2 = hp1 by simp [hp2, hvp0], show (vn.toOptPB S.bs).map (@spqrVnToV ℓ Pt) = none by simp [FlatVn.toOptPB, hvp0]]
    exact sTe (writeResNone_detT (spec := spec) (M := M) S.C u2 u1 hbT hw (Or.inr (Or.inl rfl)) (Or.inr ⟨rfl, rfl⟩)
        (fits_mono hfh (by pm_omega)) (by pm_omega)) (outInv_goto _ _ hI1) fun _ ⟨hI2, h0, hupd⟩ =>
      ⟨hI2, le_rfl, by pm_omega, fun z hz1 _ => (hupd z (by pm_omega)).trans (by rw [goto, hm1]), (hupd _ (by pm_omega)).trans (by rw [goto, hm1]), h0⟩
  · let hp_a1 := hp1 + (9 * min vn.auth.len 64) / w + 2; let hp_a2 := hp_a1 + 2
    let hp_a3 := hp_a2 + 2; let hp_a4 := hp_a3 + if vn.cpPresent = 1 then 7 else 0
    have hle01 : hp1 + 2 ≤ hp_a1 := by dsimp only [hp_a1]; generalize (9 * min vn.auth.len 64) / w = q; pm_omega
    have hle34 : hp_a3 ≤ hp_a4 := by dsimp only [hp_a4]; split_ifs <;> pm_omega
    have hle4_bd : hp_a4 ≤ hp1 + 23 := by dsimp only [hp_a4, hp_a3, hp_a2, hp_a1]; split_ifs <;> pm_omega
    have hp2_eq : hp2 = hp_a4 + 7 := by simp only [hp2, hp_a4, hp_a3, hp_a2, hp_a1, hvp1, ↓reduceIte]; generalize (9 * min vn.auth.len 64) / w = q; pm_omega
    let cpOptV : Option (spqrParamsT (ℓ := ℓ) (Pt := Pt)).denote := (if vn.cpPresent = 1 then some vn.cp.toPB else none).map spqrParamsToV
    refine detTAt_ite_false hbIte (by simp only [condHolds, hxA1, hu1_1, hvp1]; decide) (fun hbE => ?_) (hL := by sp_len)
    sp_len
    obtain ⟨h0, hbTail⟩ := blkL (oB := o + 174) (by simpa only [vnTailCode, List.append_assoc] using hbE :
      BlockAt p (o + 16) (((((ldSlotLo 2 xS +++ ldSlotLo 3 xE +++ allocClampedSliceCode 64 (o + 26) +++ stScr sTmp0 u2) +++
        (ldSlotLo 4 xA +++ allocWordBlobCode 32 +++ stScr sTmp1 u2)) +++
        (ldSlotLo 5 xA +++ allocWordBlobCode 32 +++ stScr sTmp2 u2)) +++ buildOptParamsCode 6 (o + 122)) +++ vnTailCode))
    obtain ⟨h1, hbPrm⟩ := blkL (oB := o + 122) h0; obtain ⟨h2, hbM⟩ := blkL (oB := o + 106) h1
    obtain ⟨hbA, hbD⟩ := blkL (oB := o + 90) h2
    have dA := allocSlotSlice_detTB (spec := spec) (M := M) (ℓ := ℓ) (Pt := Pt) (S := S) 2 3 64 sTmp0 (o + 16) hp1 hbA vn.auth
      (by decide) (by decide) (by decide) (by decide) (by rw [hvnEq]; rfl) (by rw [hvnEq]; rfl) hauthV (fits_mono hfh (by pm_omega)) (by pm_omega); dsimp only at dA
    refine sTB dA ⟨outInv_goto _ _ hI1, bitRegs_goto _ _ hB1⟩ fun _ ⟨hIA, hBA, hs0A, hkA, hRA⟩ =>
      sTB (allocSlotWord_detTB (spec := spec) (M := M) (val := vn.dir) S.C hbD hw (by decide) (by decide) (by decide) (by rw [hvnEq]; rfl)
        (fits_mono hfh (by pm_omega)) (by pm_omega)) ⟨hIA, hBA⟩ fun cD ⟨hID, hBD, hs1D, hmLD, hmVD, hkD⟩ =>
      sTB (allocSlotWord_detTB (spec := spec) (M := M) (val := vn.minVer) S.C hbM hw (by decide) (by decide) (by decide) (by rw [hvnEq]; rfl)
        (fits_mono hfh (by pm_omega)) (by pm_omega)) ⟨hID, hBD⟩ fun cM ⟨hIM, hBM, hs2M, hmLM, hmVM, hkM⟩ => ?_
    have dP := buildOptParams_detTB (spec := spec) (M := M) ℓ Pt S.C 6 (o + 122) hp_a3 S.B0 hbPrm vn.cpPresent vn.cp hw
      (by decide) hcp01 hcpV (by rw [hvnEq]; rfl) (by rw [hvnEq]; rfl) (by rw [hvnEq]; rfl)
      (fits_mono hfh (by dsimp only [hp_a3, hp_a2, hp_a1]; pm_omega)) (by dsimp only [hp_a3, hp_a2, hp_a1]; pm_omega); dsimp only at dP
    refine sTB dP ⟨hIM, hBM⟩ fun cP ⟨hIP, _, hkP, hRP⟩ => ?_; change OI S.C hp_a4 cP at hIP
    have hkMP : V1Keep S.C.hp hp_a2 98304 cD.data.mem cP.data.mem := vk_trans hkM (vk_sub (m2 := 98304) hkP (by decide) (by pm_omega))
    have hkAP : V1Keep S.C.hp hp_a1 114688 _ cP.data.mem := vk_trans hkD (vk_sub (m2 := 114688) hkMP (by decide) (by pm_omega))
    have hk0P : V1Keep S.C.hp hp1 mkT5 c0.data.mem cP.data.mem := vk_trans (by simpa only [goto, hm1] using hkA) (vk_sub (m2 := mkT5) hkAP (by decide) (by pm_omega))
    have hs0P : cP.data.mem (sAt 13) = hp1 := vks hkAP hs0A
    have hs1P : cP.data.mem (sAt 14) = hp_a1 := vks hkMP hs1D
    have hs2P : cP.data.mem (sAt 15) = hp_a2 := vks hkP hs2M
    have hsRP : cP.data.mem (sAt 31) = S.C.hpDyn := hIP.hsR
    refine detTAt_csym_sep_end [(xF, regHp)] hbTail (by csym_run_d vnTailCode)
      (sepBases_one (by rw [hIP.hxF, hIP.hhp]; pm_omega))
      (by csym_eval [hIP.hhp, hIP.hxF, sRes, hsRP]; fits_o hw hfh)
      (by csym_eval [hIP.hhp, hIP.hxF, sRes, hsRP]; somega) fun c' hq' hr' hm' => ?_
    csym_eval [hIP.hhp, hIP.hxF, sTmp0, sTmp1, sTmp2, sRes, hs0P, hs1P, hs2P, hsRP] at hm'
    have hk' : ∀ z, z < hp_a4 → z ≠ S.C.hpDyn + 3 → c'.data.mem z = cP.data.mem z := fun z hz hne => by rw [hm']; upd_o
    have hag4 : AgreeOn hp1 hp_a4 cP.data.mem c'.data.mem := fun z _ hz2 => hk' z hz2 (by pm_omega)
    rw [hp2_eq, show (vn.toOptPB S.bs).map (@spqrVnToV ℓ Pt) = some ((vn.auth.bytes S.bs).take 64, (BitVec.ofNat 32 vn.dir, (BitVec.ofNat 32 vn.minVer, cpOptV))) by simp [FlatVn.toOptPB, hvp1, spqrVnToV, cpOptV]]
    refine ⟨outInv_goto _ _ (outInv_sym_scr_hp hIP hq' hr' (by csym_reg hr' [hIP.hhp]) (by pm_omega) (fun z hz _ => hk' z (by pm_omega) (by pm_omega))),
      by pm_omega, by pm_omega,
      fun z hz1 hz2 => (hk' z (by pm_omega) (by pm_omega)).trans (vk_agree hk0P (by pm_omega) le_rfl z hz1 hz2),
      (hk' (S.C.hpDyn + 1) (by pm_omega) (by pm_omega)).trans (vk_ne hk0P (by pm_omega) (by pm_omega)), ?_⟩
    simp only [goto]; rw [show c'.data.mem (S.C.hpDyn + 3) = hp_a4 by rw [hm', Function.update_self]]
    have upR := fun {t : Ty (atomicSig ℓ Pt)} {v : t.denote} {pt : Nat} (hR : R ℓ Pt w hp1 hp_a4 cP.data.mem t v pt) =>
      repr_lift hcur (by pm_omega : hp_a4 ≤ hp_a4 + 7) hag4 t v pt hR
    exact repr_opt_spine4
      (upR (repr_transfer (by pm_omega) (vk_agree hkAP (by pm_omega) le_rfl) (B 32) _ hp1 hRA))
      (upR (repr_transfer (by pm_omega) (vk_agree hkMP (by pm_omega) le_rfl) U32 _ hp_a1
        (u32_repr hw cD.data.mem hp1 hp_a2 hp_a1 _ (by pm_omega) (by pm_omega) le_rfl hmLD (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdir_lt]; exact hmVD))))
      (upR (repr_transfer hle34 (vk_agree hkP (by pm_omega) le_rfl) U32 _ hp_a2
        (u32_repr hw cM.data.mem hp1 hp_a3 hp_a2 _ (by pm_omega) (by pm_omega) le_rfl hmLM (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmin_lt]; exact hmVM))))
      (upR (Repr_mono_hb (by pm_omega) (.opt spqrParamsT) _ _ hRP)) (by pm_omega) (by pm_omega) le_rfl
      (by rw [hm']; upd_o) (by rw [hm']; upd_o) (by rw [hm']; upd_o) (by rw [hm']; upd_o)
      (by rw [hm']; upd_o) (by rw [hm']; upd_o) (by rw [hm']; upd_o)

/-! ### 4b. Stage 3 (`bv256Loop`, `prevEntryLoop`, `buildOptDir`, `linkSideLoop`, `linksOuterLoop`, `buildOptCh`) -/

theorem rd36_fl4_bits {m : Nat → Nat} {off : Nat} (hoff : off + 4 ≤ S.bs.length)
    (hlow : ∀ a, a < S.C.hp → a ≠ S.C.fp + S.dst → m a = S.m0 a) :
    let b0 := S.bs[off]'(by pm_omega); let b1 := S.bs[off + 1]'(by pm_omega)
    let b2 := S.bs[off + 2]'(by pm_omega); let b3 := S.bs[off + 3]'(by pm_omega)
    (S.bs.drop off).take 4 = [b0, b1, b2, b3] ∧
    ∀ u (hu : u < 36),
      (rdVal w (m (S.x + 1 + (9 * off) / w)) (m (S.x + 1 + (9 * off) / w + 1)) ((9 * off) % w) 36).testBit u =
        (fl [b0, b1, b2, b3])[u]'(by rw [fl_length]; simp; pm_omega) := by
  intro b0 b1 b2 b3; have hw0 : 0 < w := by have := S.hw; pm_omega
  have hsub4 : (S.bs.drop off).take 4 = [b0, b1, b2, b3] := by
    refine List.ext_getElem (by rw [List.length_take, List.length_drop]; simp; pm_omega) fun u _ hu2 => ?_
    rw [List.getElem_take, List.getElem_drop]; have hu4 : u < 4 := by simp only [List.length_cons, List.length_nil] at hu2; pm_omega
    interval_cases u <;> simp [b0, b1, b2, b3]
  refine ⟨hsub4, fun u hu => ?_⟩
  rw [rdVal_sb hw0 m (S.x + 1) (9 * off) 36 u (by have := S.hw; pm_omega) hu]
  have hlt_hp : S.x + 1 + (9 * off + u) / w < S.C.hp := by
    have hdiv := div_lt_wordsFor (i := 9 * off + u) (L := (BitCodec.encode S.bs).length) hw0 (by rw [enc_len S.bs]; pm_omega)
    have := S.hEnv.hBlob.2.2.1; generalize (9 * off + u) / w = q at hdiv ⊢; pm_omega
  have hge_hb : S.hb0 ≤ S.x + 1 + (9 * off + u) / w := by have := S.hEnv.hBlob.2.1; generalize (9 * off + u) / w = q; pm_omega
  have hsb0 : sb w m (S.x + 1) (9 * off + u) = sb w S.m0 (S.x + 1) (9 * off + u) :=
    congrArg (fun v => v.testBit ((9 * off + u) % w)) (hlow _ hlt_hp (Nat.ne_of_gt (lt_of_lt_of_le S.hEnv.hdst hge_hb)))
  rw [hsb0, sb_slice_eq hw0 S.hEnv.hBlob (slice := [b0, b1, b2, b3]) (by simp; pm_omega) hsub4 (by simp; pm_omega),
    encode_eq_fl [b0, b1, b2, b3], List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [List.length_append, fl_length]; simp; pm_omega),
    Option.getD_some, List.getElem_append_left (by rw [fl_length]; simp; pm_omega)]

structure Bv256Inv (S : SC w) (pos36 hp_e : Nat) (pbs32 : Bytes)
    (m_pre : Nat → Nat) (j : Nat) (c : RAMCfg numRegs) : Prop where
  hj : j ≤ 8
  hq : c.queries = S.C.q0
  hfp : c.data.regs regFp = S.C.fp
  hhp : c.data.regs regHp = 256
  hW : c.data.regs xW = w
  hM : c.data.regs xMask = 2 ^ w - 1
  hB : c.data.regs xB = 255
  hA : c.data.regs xA = S.x + 1
  hE : c.data.regs xE = 2 ^ 36 - 1
  hD : c.data.regs xD = hp_e + 3
  hP : c.data.regs xP = 32 * j
  hS : c.data.regs xS = 9 * (pos36 + 4) + 36 * j
  hF : c.data.regs xF = S.C.hp + 128
  hlow : ∀ z, z < hp_e + 3 → c.data.mem z = m_pre z
  hbits : ∀ i (hi : i < 32 * j), sb w c.data.mem (hp_e + 3) i = (deframe 32 pbs32)[i]'(by rw [deframe_length]; pm_omega)
  hinv : c.data.mem (hp_e + 3 + (32 * j) / w) < 2 ^ ((32 * j) % w)

theorem bv256Loop_detTB {oL pos36 hp_e : Nat} (hb : BlockAt p oL (bv256Loop oL))
    (m_pre : Nat → Nat) (hlow_pre : ∀ a, a < S.C.hp → a ≠ S.C.fp + S.dst → m_pre a = S.m0 a)
    (hpos : pos36 + 36 ≤ S.bs.length) (hhp_le : S.C.hp ≤ hp_e)
    (hfh : Fits w (hp_e + 3 + 256 / w + 1)) (hB : hp_e + 3 + 256 / w + 1 < S.B0) :
    let pbs32 := (S.bs.drop (pos36 + 4)).take 32
    DB oL 55 (Bv256Inv S pos36 hp_e pbs32 m_pre 0) (fun _ c' => Bv256Inv S pos36 hp_e pbs32 m_pre 8 c') 441 := by
  intro pbs32; have hw := S.hw; have hw0 : 0 < w := by pm_omega
  have hB_e : hp_e + 3 < S.B0 := by have := Nat.zero_le (256 / w); pm_omega
  have hpbs_len : pbs32.length = 32 := by dsimp only [pbs32]; rw [List.length_take, List.length_drop]; pm_omega
  obtain ⟨hbr, hbBody, hjmp⟩ := loopParts 53 (by simpa [bv256Loop, show oL + 55 = oL + 53 + 2 by pm_omega] using hb)
  obtain ⟨h0, hbStp⟩ := blkL (oB := oL + 50) (hbBody : BlockAt p (oL + 1) _)
  obtain ⟨h1, hbWr⟩ := blkL (oB := oL + 36) h0 rfl; obtain ⟨hbRd, hbPk⟩ := blkL (oB := oL + 17) h1 rfl
  refine detTAt_intro fun c0 hB0 =>
    detTAt_for_fixed (.eq xP regHp) 0 8 (Bv256Inv S pos36 hp_e pbs32 m_pre) (tB := 53) hbr hjmp
      (fun _ _ _ h => ⟨h.hj, h.hq, h.hfp, h.hhp, h.hW, h.hM, h.hB, h.hA, h.hE, h.hD, h.hP, h.hS, h.hF, h.hlow, h.hbits, h.hinv⟩)
      (by decide) hB0 (fun _ h => by simp [condHolds, h.hhp, h.hP])
      (fun j _ hj => ⟨fun _ h => by simp only [condHolds, h.hhp, h.hP, decide_eq_false_iff_not]; pm_omega, fun c h => ?_⟩)
      (fun _ hF => detTAt_done hF) (hT := by decide)
  set S0 := 9 * (pos36 + 4) + 36 * j; set P := 32 * j
  have hltS : S.x + 1 + S0 / w < S.C.hp := by
    have hdiv := div_lt_wordsFor (i := S0) (L := (BitCodec.encode S.bs).length) hw0 (by rw [enc_len S.bs]; dsimp only [S0]; pm_omega)
    have := S.hEnv.hBlob.2.2.1; generalize S0 / w = q at hdiv ⊢; pm_omega
  have hPdiv : P / w ≤ 256 / w := Nat.div_le_div_right (c := w) (show P ≤ 256 by dsimp only [P]; pm_omega)
  refine sT (rd36Fast_detT (spec := spec) (M := M) (oL + 1) S.B0 hbRd (S.x + 1) S0 hw
      (fits_mono hfh (by generalize S0 / w = q at hltS; generalize 256 / w = q2; pm_omega))
      (fits_mono S.hEnv.hfBs (by dsimp only [S0]; pm_omega)) (by generalize S0 / w = q at hltS; pm_omega))
    ⟨h.hW, h.hM, h.hA, h.hS, h.hE⟩ fun _ ⟨hq1, hm1, hK1, hu3_1, hu4_1⟩ => ?_
  set g := rdVal w (c.data.mem (S.x + 1 + S0 / w)) (c.data.mem (S.x + 1 + S0 / w + 1)) (S0 % w) 36
  have hg_lt : g < 2 ^ 36 := rdVal_lt _ _ _ 36 (by pm_omega); have hpl_lt := packLE32_lt hg_lt
  refine sT (packLE32_detT (spec := spec) (M := M) (oL + 17) S.B0 hbPk g hw hg_lt)
    ⟨hu3_1, hu4_1, (hK1 xB (by decide)).trans h.hB⟩ fun c2 ⟨hq2, hm2, hK2, hu3_2⟩ => ?_
  have hK02 : ∀ r : Fin numRegs, r.val < 11 → c2.data.regs r = c.data.regs r := fun r hr => (hK2 r hr).trans (hK1 r hr)
  refine sT (wrK_detT (spec := spec) (M := M) (oL + 36) S.B0 hbWr (hp_e + 3) P (packLE32 g) 32 hw le_rfl hpl_lt
      (fits_mono hfh (by generalize P / w = q1 at hPdiv ⊢; generalize 256 / w = q2 at hPdiv ⊢; pm_omega))
      (fits_64 hw (by dsimp only [P]; pm_omega))
      (by generalize P / w = q1 at hPdiv ⊢; generalize 256 / w = q2 at hPdiv hB ⊢; pm_omega))
    ⟨(hK02 xW (by decide)).trans h.hW, (hK02 xD (by decide)).trans h.hD, (hK02 xP (by decide)).trans h.hP,
     hu3_2, by rw [hm2, hm1]; exact h.hinv⟩ fun c3 ⟨hq3, hm3, hK3⟩ => ?_
  have hK03 : ∀ r : Fin numRegs, r.val < 11 → c3.data.regs r = c.data.regs r := fun r hr => (hK3 r hr).trans (hK02 r hr)
  have hxP3 := (hK03 xP (by decide)).trans h.hP; have hxS3 := (hK03 xS (by decide)).trans h.hS
  refine detTAt_csym_ns_end hbStp (by csym_run)
    (by csym_eval [hxP3, hxS3]; fits_o hw S.hEnv.hfBs) (by csym_eval []) fun c' hq' hr' hm' => ?_
  have hmem' : c'.data.mem = memW w c.data.mem (hp_e + 3) P (packLE32 g) := by rw [hm', hm3, hm2, hm1]
  refine ⟨by pm_omega, hq'.trans (hq3.trans (hq2.trans (hq1.trans h.hq))),
    rk hr' regFp ((hK03 regFp (by decide)).trans h.hfp), rk hr' regHp ((hK03 regHp (by decide)).trans h.hhp),
    rk hr' xW ((hK03 xW (by decide)).trans h.hW), rk hr' xMask ((hK03 xMask (by decide)).trans h.hM),
    rk hr' xB ((hK03 xB (by decide)).trans h.hB), rk hr' xA ((hK03 xA (by decide)).trans h.hA),
    rk hr' xE ((hK03 xE (by decide)).trans h.hE), rk hr' xD ((hK03 xD (by decide)).trans h.hD),
    by csym_reg hr' [hxP3, P]; pm_omega, by csym_reg hr' [hxS3, S0]; pm_omega, rk hr' xF ((hK03 xF (by decide)).trans h.hF),
    fun z hz => by rw [hmem', memW_other _ _ _ _ _ (by generalize P / w = q; pm_omega) (by generalize P / w = q; pm_omega)]; exact h.hlow z hz, ?_,
    by rw [hmem', show 32 * (j + 1) = P + 32 by dsimp only [P]; pm_omega]; exact memW_inv hw0 c.data.mem (hp_e + 3) P (packLE32 g) 32 (by pm_omega) hpl_lt h.hinv⟩
  intro i hi; rw [hmem']; by_cases hilt : i < P
  · rw [sb_memW_lt hw0 _ _ _ _ _ hilt]; exact h.hbits i hilt
  · obtain ⟨t, rfl⟩ : ∃ t, i = P + t := ⟨i - P, by dsimp only [P] at hilt ⊢; pm_omega⟩
    have ht : t < 32 := by dsimp only [P] at hi; pm_omega
    rw [sb_memW_field hw0 _ _ _ _ _ (by pm_omega) h.hinv]
    have hfl := (rd36_fl4_bits (S := S) (m := c.data.mem) (off := pos36 + 4 + 4 * j) (by pm_omega)
      (fun a ha hne => (h.hlow a (by pm_omega)).trans (hlow_pre a ha hne))).2
    have hS0_eq : S0 = 9 * (pos36 + 4 + 4 * j) := by dsimp only [S0]; pm_omega
    have hpb_eq : ∀ k (hk : k < 4), pbs32[4 * j + k]'(by pm_omega) = S.bs[pos36 + 4 + 4 * j + k]'(by pm_omega) := fun k _ => by
      simp only [pbs32, List.getElem_take, List.getElem_drop, Nat.add_assoc]
    rw [packLE32_testBit hg_lt (fun u hu => by
      rw [show g = rdVal w (c.data.mem (S.x + 1 + S0 / w)) (c.data.mem (S.x + 1 + S0 / w + 1)) (S0 % w) 36 from rfl, hS0_eq]
      simpa [hpb_eq 0 (by decide), hpb_eq 1 (by decide), hpb_eq 2 (by decide), hpb_eq 3 (by decide)] using hfl u hu) t ht,
      show S.bs[pos36 + 4 + 4 * j]'(by pm_omega) = pbs32[4 * j]'(by pm_omega) from (hpb_eq 0 (by decide)).symm,
      ← hpb_eq 1 (by decide), ← hpb_eq 2 (by decide), ← hpb_eq 3 (by decide)]
    exact (dB_chunk4 hpbs_len j t hj ht).symm

structure PrevLoopInv (ℓ : Nat) (Pt : Type) [BitCodec Pt] (S : SC w)
    (pos0 m hp_hdr : Nat) (m_pre_hdr : Nat → Nat) (j : Nat) (c : RAMCfg numRegs) : Prop where
  hj : j ≤ m
  hI : OI S.C (hp_hdr + 2 + j * (8 + 255 / w)) c
  hW : c.data.regs xW = w
  hM : c.data.regs xMask = 2 ^ w - 1
  hB : c.data.regs xB = 255
  hE : c.data.regs xE = 2 ^ 36 - 1
  hA : c.data.regs xA = S.x + 1
  hS : c.data.regs xS = 9 * (pos0 + 36 * j)
  hu3 : c.data.regs u3 = m - j
  hu4 : c.data.regs u4 = 0
  hsEH : c.data.mem (S.C.hp + 128 + sEntHdr) = hp_hdr
  hsEC : c.data.mem (S.C.hp + 128 + sEntCnt) = m
  hsER : c.data.mem (S.C.hp + 128 + sEntRem) = m - j
  hpre : V1Keep S.C.hp hp_hdr 21037056 m_pre_hdr c.data.mem
  hTL : ∃ tail_slot e_los cells, c.data.mem (S.C.hp + 128 + sEntTl) = tail_slot ∧
    TailListInv w (@sEnc (atomicSig ℓ Pt) _) (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)) hp_hdr hp_hdr
      (prevListPrefix S.bs pos0 j) e_los cells tail_slot (hp_hdr + 2 + j * (8 + 255 / w)) c.data.mem

theorem prevEntryTail_detTAt {oT pos0 m j hp_hdr tail_slot g : Nat} (hbTail : BlockAt p oT prevTailCode)
    (e_los cells : List Nat) (m_pre_hdr : Nat → Nat) (c c4 : RAMCfg numRegs)
    (hj : j < m) (hm_le : m ≤ 2201) (hpos_valid : pos0 + 36 * m ≤ S.bs.length)
    (hhd : S.C.hp + 256 ≤ S.C.hpDyn) (hhdr_ge : S.C.hpDyn + 5 ≤ hp_hdr)
    (hfh : Fits w (hp_hdr + 2 + m * (8 + 255 / w))) (hB : hp_hdr + 2 + m * (8 + 255 / w) ≤ S.B0)
    (h : PrevLoopInv ℓ Pt S pos0 m hp_hdr m_pre_hdr j c) (hsET : c.data.mem (sAt sEntTl) = tail_slot)
    (hTL : TailListInv w (@sEnc (atomicSig ℓ Pt) _) (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)) hp_hdr
      hp_hdr (prevListPrefix S.bs pos0 j) e_los cells tail_slot (hp_hdr + 2 + j * (8 + 255 / w)) c.data.mem)
    (hg_eq : g = rdVal w (c.data.mem (S.x + 1 + (9 * (pos0 + 36 * j)) / w))
      (c.data.mem (S.x + 1 + (9 * (pos0 + 36 * j)) / w + 1)) ((9 * (pos0 + 36 * j)) % w) 36)
    (hBv4 : Bv256Inv S (pos0 + 36 * j) (hp_hdr + 2 + j * (8 + 255 / w))
      ((S.bs.drop (pos0 + 36 * j + 4)).take 32)
      (Function.update (Function.update (Function.update (Function.update c.data.mem
        (hp_hdr + 2 + j * (8 + 255 / w)) 32) ((hp_hdr + 2 + j * (8 + 255 / w)) + 1) (packBE32 g))
        (sAt sTmp3) (hp_hdr + 2 + j * (8 + 255 / w))) ((hp_hdr + 2 + j * (8 + 255 / w)) + 3) 0) 8 c4) :
    DA oT 39 c4 (PrevLoopInv ℓ Pt S pos0 m hp_hdr m_pre_hdr (j + 1)) 39 S.B0 := by
  have hw := S.hw; have hw0 : 0 < w := by pm_omega
  have h255_div3 : 255 / w ≤ 3 := by have := Nat.div_le_div (show 255 ≤ 255 by pm_omega) hw (by decide : 64 ≠ 0); pm_omega
  set stride := 8 + 255 / w; set hp_e := hp_hdr + 2 + j * stride; set hp_bv := hp_e + 4 + 255 / w
  set pos36 := pos0 + 36 * j; set pbs32 := (S.bs.drop (pos36 + 4)).take 32
  have hbv_ge : hp_e + 4 ≤ hp_bv ∧ hp_bv ≤ hp_e + 7 := by dsimp only [hp_bv]; generalize 255 / w = qw at h255_div3 ⊢; pm_omega
  have hhp_bv_eq : hp_e + 3 + 255 / w + 1 = hp_bv := by dsimp only [hp_bv]; generalize 255 / w = qw; pm_omega
  have hhp_next_eq : hp_hdr + 2 + (j + 1) * stride = hp_bv + 4 := by rw [Nat.add_mul, Nat.one_mul]; dsimp only [hp_bv, hp_e, stride]; pm_omega
  have hle_next : hp_bv + 4 ≤ hp_hdr + 2 + m * stride := by
    have := Nat.mul_le_mul_right stride (show j + 1 ≤ m by pm_omega); rw [Nat.add_mul, Nat.one_mul] at this; dsimp only [hp_bv, hp_e, stride] at this ⊢; pm_omega
  have hfit_next := fits_mono hfh hle_next; have hB_next := le_trans hle_next hB
  have htl_bounds := tailListInv_tail_lt hTL; have hhe_ge : hp_hdr + 2 ≤ hp_e := by dsimp only [hp_e]; pm_omega
  have hg_lt : g < 2 ^ 36 := by rw [hg_eq]; exact rdVal_lt _ _ _ 36 (by pm_omega)
  have hsT3_4 : c4.data.mem (sAt 16) = hp_e := (hBv4.hlow _ (by pm_omega)).trans (by upd_o)
  have hsET_4 : c4.data.mem (sAt 22) = tail_slot := (hBv4.hlow _ (by pm_omega)).trans (by upd_o; exact hsET)
  have hsER_4 : c4.data.mem (sAt 24) = m - j := (hBv4.hlow _ (by pm_omega)).trans (by upd_o; exact h.hsER)
  have hsub1 : hp_e + 3 - 1 = hp_e + 2 := by pm_omega
  have hbv1 : hp_e + 3 + 255 / w + 2 = hp_bv + 1 := by pm_omega
  have hbv2 : hp_e + 3 + 255 / w + 3 = hp_bv + 2 := by pm_omega
  have hbv3 : hp_e + 3 + 255 / w + 4 = hp_bv + 3 := by pm_omega
  have hbv4 : hp_e + 3 + 255 / w + 5 = hp_bv + 4 := by pm_omega
  have hrd_16 : Function.update c4.data.mem (hp_e + 2) (32 * 8) (sAt 16) = hp_e := by upd_o; exact hsT3_4
  have hrd_22 : Function.update (Function.update (Function.update (Function.update (Function.update c4.data.mem (hp_e + 2) (32 * 8))
      hp_bv hp_e) (hp_bv + 1) (hp_e + 2)) (hp_bv + 2) hp_bv) (hp_bv + 3) 0 (sAt 22) = tail_slot := by upd_o; exact hsET_4
  have hrd_24 : Function.update (Function.update (Function.update (Function.update (Function.update (Function.update c4.data.mem (hp_e + 2) (32 * 8))
      hp_bv hp_e) (hp_bv + 1) (hp_e + 2)) (hp_bv + 2) hp_bv) (hp_bv + 3) 0) tail_slot (hp_bv + 2) (sAt 24) = m - j := by upd_o; exact hsER_4
  refine detTAt_csym_end hbTail (by csym_run_d prevTailCode)
    (by csym_eval [hBv4.hW, hBv4.hB, hBv4.hD, hBv4.hP, hBv4.hF, hsub1, hhp_bv_eq, hbv1, hbv2, hbv3, hbv4, hrd_16, hrd_22, hrd_24]
        clear * - hw hfit_next hhd hhdr_ge hhe_ge hbv_ge htl_bounds hm_le hj; fits_o hw hfit_next)
    (by csym_eval [hBv4.hW, hBv4.hB, hBv4.hD, hBv4.hP, hBv4.hF, hsub1, hhp_bv_eq, hbv1, hbv2, hbv3, hbv4, hrd_16, hrd_22, hrd_24]
        clear * - hhd hhdr_ge hhe_ge hbv_ge htl_bounds hB_next; pm_omega) fun c' hq' hr' hm' => ?_
  csym_eval [hBv4.hW, hBv4.hB, hBv4.hD, hBv4.hP, hBv4.hF, hsub1, hhp_bv_eq, hbv1, hbv2, hbv3, hbv4, hrd_16, hrd_22, hrd_24] at hm'
  have hkeep_e : ∀ z, z < hp_e → z ≠ sAt 16 → z ≠ sAt 22 → z ≠ sAt 24 → z ≠ tail_slot → c'.data.mem z = c.data.mem z :=
    fun z hz h1 h2 h3 h4 => by rw [hm']; upd_o; rw [hBv4.hlow z (by pm_omega)]; upd_o
  have hvk_e : V1Keep S.C.hp hp_hdr 21037056 c.data.mem c'.data.mem :=
    vk_of_ne3 (s1 := 16) (s2 := 22) (s3 := 24) (h := fun z hz h1 h2 h3 => hkeep_e z (by pm_omega) h1 h2 h3 (by pm_omega))
  have hOut' : OI S.C (hp_hdr + 2 + (j + 1) * stride) c' :=
    ⟨hq'.trans hBv4.hq, rk hr' regFp hBv4.hfp,
     by rw [hhp_next_eq]; csym_reg hr' [hBv4.hW, hBv4.hB, hBv4.hD, hhp_bv_eq, hbv4],
     rk hr' xF hBv4.hF, hhd, by rw [hhp_next_eq]; pm_omega,
     (vk_ne hvk_e (by somega) (by somega)).trans h.hI.hsR, (vk_ne hvk_e (by pm_omega) (by pm_omega)).trans h.hI.hm0,
     (vk_ne hvk_e (by pm_omega) (by pm_omega)).trans h.hI.hm2, fun z hz => (vk_ne hvk_e (by pm_omega) (by pm_omega)).trans (h.hI.hlo z hz),
     fun z hz1 hz2 => (vk_ne hvk_e (by pm_omega) (by pm_omega)).trans (h.hI.hch z hz1 hz2)⟩
  refine ⟨by pm_omega, hOut', rk hr' xW hBv4.hW, rk hr' xMask hBv4.hM, rk hr' xB hBv4.hB,
    rk hr' xE hBv4.hE, rk hr' xA hBv4.hA, by rw [csym_reg_keep hr' xS, hBv4.hS]; dsimp only [pos36]; pm_omega,
    by csym_reg hr' [hBv4.hW, hBv4.hB, hBv4.hD, hBv4.hP, hBv4.hF, hsub1, hhp_bv_eq, hbv1, hbv2, hbv3, hrd_16, hrd_22, hrd_24]; pm_omega,
    by csym_reg hr' [], vks hvk_e h.hsEH, vks hvk_e h.hsEC, by rw [hm', Function.update_self]; pm_omega, vk_trans h.hpre hvk_e, ?_⟩
  let m1 := Function.update c'.data.mem tail_slot (c.data.mem tail_slot)
  have hm1_ne : ∀ z, z ≠ tail_slot → m1 z = c'.data.mem z := fun z hne => Function.update_of_ne hne _ _
  have hTL_m1 := tailListInv_transfer hTL (fun z hz1 hz2 => by
    show m1 z = c.data.mem z; by_cases hzt : z = tail_slot
    · subst hzt; exact Function.update_self z (c.data.mem z) c'.data.mem
    · rw [hm1_ne z hzt]; exact hkeep_e z hz2 (by pm_omega) (by pm_omega) (by pm_omega) hzt) le_rfl
  obtain ⟨hsub4_0, hg_bits0⟩ := rd36_fl4_bits (S := S) (m := c.data.mem) (off := pos36) (by dsimp only [pos36]; pm_omega)
    (fun a ha hne => (h.hI.hlo a (by pm_omega)).trans (S.hEnv.hlow0 a ha hne))
  have hRU32 := u32_repr (ℓ := ℓ) (Pt := Pt) hw m1 hp_e (hp_bv + 2) hp_e (e2eReadU32BE ((S.bs.drop pos36).take 4))
    (by pm_omega) le_rfl (by pm_omega)
    (by rw [hm1_ne _ (by pm_omega), hm']; upd_o; rw [hBv4.hlow _ (by pm_omega)]; upd_o)
    (by rw [hsub4_0, ← packBE32_eq_e2eReadU32BE hg_lt (by simpa [← hg_eq] using hg_bits0), BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (packBE32_lt hg_lt), hm1_ne _ (by pm_omega), hm']; upd_o; rw [hBv4.hlow _ (by pm_omega)]; upd_o)
  have hBlobBv : BlobAt w m1 hp_e (hp_bv + 2) (hp_e + 2) (deframe 32 pbs32) := by
    refine ⟨by rw [deframe_length, hm1_ne _ (by pm_omega), hm']; upd_o, by pm_omega,
      by rw [deframe_length, wordsFor_eq hw0 (by decide), show 8 * 32 - 1 = 255 by decide]; dsimp only [hp_bv]; pm_omega, ?_⟩
    rw [unpackWords_eq_iff_sb hw0]; intro i hi; have hi256 : i < 256 := by rw [deframe_length] at hi; exact hi
    have hi_div : i / w ≤ 255 / w := Nat.div_le_div_right (by pm_omega)
    have hlt_bv : hp_e + 3 + i / w < hp_bv := by dsimp only [hp_bv]; generalize i / w = q at hi_div ⊢; generalize 255 / w = q2 at hi_div ⊢; pm_omega
    rw [show sb w m1 (hp_e + 2 + 1) i = sb w c4.data.mem (hp_e + 3) i by
      unfold sb; generalize i / w = q at hlt_bv ⊢; rw [show hp_e + 2 + 1 = hp_e + 3 by pm_omega, hm1_ne _ (by pm_omega), hm']; upd_o]
    exact hBv4.hbits i hi256
  have hREnt : R ℓ Pt w hp_e (hp_bv + 2) m1 (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)) (prevEntryAt S.bs pos0 j) hp_bv :=
    repr_prod_mk hRU32 (bv256_repr hw pbs32 (by pm_omega) hBlobBv)
      (by rw [hm1_ne _ (by pm_omega), hm']; upd_o) (by rw [hm1_ne _ (by pm_omega), hm']; upd_o) (by pm_omega) (by pm_omega) le_rfl
  have hsnoc := tailListInv_snoc hTL_m1 (by pm_omega) hREnt (by rw [hm']; upd_o) (by rw [hm']; upd_o) (fun z _ _ hne => (hm1_ne z hne).symm)
  rw [← prevListPrefix_succ, ← hhp_next_eq] at hsnoc
  exact ⟨hp_bv + 3, e_los ++ [hp_e], cells ++ [hp_bv + 2], by rw [hm']; upd_o, hsnoc⟩

theorem prevEntryLoop_detTB {oL pos0 m hp_hdr : Nat} (hb : BlockAt p oL (prevEntryLoop oL)) (m_pre_hdr : Nat → Nat)
    (hm_le : m ≤ 2201) (hpos_valid : pos0 + 36 * m ≤ S.bs.length)
    (hhd : S.C.hp + 256 ≤ S.C.hpDyn) (hhdr_ge : S.C.hpDyn + 5 ≤ hp_hdr)
    (hfh : Fits w (hp_hdr + 2 + m * (8 + 255 / w))) (hB : hp_hdr + 2 + m * (8 + 255 / w) ≤ S.B0) :
    DB oL 149 (PrevLoopInv ℓ Pt S pos0 m hp_hdr m_pre_hdr 0) (fun _ c' => PrevLoopInv ℓ Pt S pos0 m hp_hdr m_pre_hdr m c') (m * 535 + 1) := by
  have hw := S.hw; have hw0 : 0 < w := by pm_omega
  have h256_le_bv : 256 / w ≤ 255 / w + 1 := div_le_pred_div_succ hw0 (by decide)
  obtain ⟨hbr, hbBody, hjmp⟩ := loopParts 147 (by simpa [prevEntryLoop, show oL + 149 = oL + 147 + 2 by pm_omega] using hb)
  let pPrep : List (RAMInstr numRegs) :=
    [.const u5 36, .bin .add xS xS u5, .copy u2 regHp, .const u3 32, .store u2 u3,
     .const u4 1, .bin .add u3 u2 u4, .store u3 u1, .const u4 2, .bin .add regHp regHp u4] +++
    stScr sTmp3 u2 +++ [.const u4 1, .bin .add xD regHp u4, .const xP 0, .store xD xP, .bin .add regHp xB u4]
  obtain ⟨h0, hbTail⟩ := blkL (oB := oL + 109) (by simpa only [prevEntryBody, pPrep, prevTailCode, List.append_assoc, show oL + 1 + 53 = oL + 54 by pm_omega] using hbBody :
    BlockAt p (oL + 1) ((((rd36FastCode +++ packBE32Code) +++ pPrep) +++ bv256Loop (oL + 54)) +++ prevTailCode)) (by dsimp only [pPrep]; sp_len)
  obtain ⟨h1, hbBv⟩ := blkL (oB := oL + 54) h0 (by dsimp only [pPrep]; sp_len)
  obtain ⟨h2, hbPr⟩ := blkL (oB := oL + 36) h1 rfl; obtain ⟨hbRd, hbPk⟩ := blkL (oB := oL + 17) h2 rfl
  refine detTAt_intro fun c0 hP0 =>
    detTAt_for_fixed (.eq u3 u4) 0 m (PrevLoopInv ℓ Pt S pos0 m hp_hdr m_pre_hdr) (tB := 533) hbr hjmp
      (fun _ _ _ h => ⟨h.hj, outInv_goto _ _ h.hI, h.hW, h.hM, h.hB, h.hE, h.hA, h.hS, h.hu3, h.hu4, h.hsEH, h.hsEC, h.hsER, h.hpre, h.hTL⟩)
      (Nat.zero_le m) hP0 (fun _ h => by simp [condHolds, h.hu3, h.hu4])
      (fun j _ hj => ⟨fun _ h => by simp only [condHolds, h.hu3, h.hu4, decide_eq_false_iff_not]; pm_omega, fun c h => ?_⟩)
      (fun _ hF => detTAt_done hF)
  set stride := 8 + 255 / w; set hp_e := hp_hdr + 2 + j * stride; set hp_bv := hp_e + 4 + 255 / w
  have hhe_ge : hp_hdr + 2 ≤ hp_e := by dsimp only [hp_e]; pm_omega
  have hbv_ge : hp_e + 4 ≤ hp_bv := by dsimp only [hp_bv]; generalize 255 / w = qw; pm_omega
  have hle_next : hp_bv + 4 ≤ hp_hdr + 2 + m * stride := by
    have := Nat.mul_le_mul_right stride (show j + 1 ≤ m by pm_omega); rw [Nat.add_mul, Nat.one_mul] at this; dsimp only [hp_bv, hp_e, stride] at this ⊢; pm_omega
  have hfit_next := fits_mono hfh hle_next; have hB_next := le_trans hle_next hB
  set pos36 := pos0 + 36 * j; set S0 := 9 * pos36; set pbs32 := (S.bs.drop (pos36 + 4)).take 32
  have hltS0 : S.x + 1 + S0 / w < S.C.hp := by
    have hdiv := div_lt_wordsFor (i := S0) (L := (BitCodec.encode S.bs).length) hw0 (by rw [enc_len S.bs]; dsimp only [S0, pos36]; pm_omega)
    have := S.hEnv.hBlob.2.2.1; generalize S0 / w = q at hdiv ⊢; pm_omega
  obtain ⟨tail_slot, e_los, cells, hsET, hTL⟩ := h.hTL
  refine sT (rd36Fast_detT (spec := spec) (M := M) (oL + 1) S.B0 hbRd (S.x + 1) S0 hw
      (fits_mono hfit_next (by generalize S0 / w = q at hltS0; dsimp only [hp_bv, hp_e]; pm_omega))
      (fits_mono S.hEnv.hfBs (by dsimp only [S0, pos36]; pm_omega))
      (by generalize S0 / w = q at hltS0; dsimp only [hp_bv, hp_e] at hB_next ⊢; pm_omega))
    ⟨h.hW, h.hM, h.hA, h.hS, h.hE⟩ fun _ ⟨hq1, hm1, hK1, hu3_1, hu4_1⟩ => ?_
  set g := rdVal w (c.data.mem (S.x + 1 + S0 / w)) (c.data.mem (S.x + 1 + S0 / w + 1)) (S0 % w) 36
  refine sT (packBE32_detT (spec := spec) (M := M) (oL + 17) S.B0 hbPk g hw (rdVal_lt _ _ _ 36 (by pm_omega)))
    ⟨hu3_1, hu4_1, (hK1 xB (by decide)).trans h.hB⟩ fun c2 ⟨hq2, hm2, hK2, hu1_2⟩ => ?_
  have hK02 : ∀ r : Fin numRegs, r.val < 11 → c2.data.regs r = c.data.regs r := fun r hr => (hK2 r hr).trans (hK1 r hr)
  have hhp2 : c2.data.regs regHp = hp_e := (hK02 regHp (by decide)).trans h.hI.hhp
  have hxF2 := (hK02 xF (by decide)).trans h.hI.hxF; have hxB2 := (hK02 xB (by decide)).trans h.hB
  have hxS2 : c2.data.regs xS = S0 := (hK02 xS (by decide)).trans h.hS
  let m_prep := Function.update (Function.update (Function.update
    (Function.update c.data.mem hp_e 32) (hp_e + 1) (packBE32 g)) (sAt sTmp3) hp_e) (hp_e + 3) 0
  refine detTAt_csym 18 hbPr (by csym_run_d pPrep)
    (by csym_eval [hhp2, hxF2, hxB2, hxS2]; (try repeat' with_reducible refine And.intro ?_ ?_)
        all_goals first | exact fits_64 hw (by decide) | exact fits_mono S.hEnv.hfBs (by dsimp only [S0, pos36]; pm_omega) | exact fits_mono hfit_next (by somega))
    (by csym_eval [hhp2, hxF2, hxB2, hxS2]; somega) fun c3 hq3 hr3 hm3 => ?_
  csym_eval [hhp2, hxF2, hu1_2, hm2, hm1] at hm3
  have hm3' : c3.data.mem = m_prep := hm3
  have hBv3 : Bv256Inv S pos36 hp_e pbs32 m_prep 0 c3 :=
    ⟨by decide, hq3.trans (hq2.trans (hq1.trans h.hI.hq)), rk hr3 regFp ((hK02 regFp (by decide)).trans h.hI.hfp),
     by csym_reg hr3 [hxB2], rk hr3 xW ((hK02 xW (by decide)).trans h.hW), rk hr3 xMask ((hK02 xMask (by decide)).trans h.hM),
     rk hr3 xB hxB2, rk hr3 xA ((hK02 xA (by decide)).trans h.hA), rk hr3 xE ((hK02 xE (by decide)).trans h.hE),
     by csym_reg hr3 [hhp2], by csym_reg hr3 [], by csym_reg hr3 [hxS2]; dsimp only [S0]; pm_omega, rk hr3 xF hxF2,
     fun z _ => congrFun hm3' z, fun _ hi => by simp at hi,
     by rw [hm3']; simp only [Nat.mul_zero, Nat.zero_div, Nat.zero_mod, Nat.pow_zero, Nat.add_zero]; dsimp only [m_prep]; rw [Function.update_self]; decide⟩
  have hbv_fit : hp_e + 3 + 256 / w + 1 ≤ hp_bv + 4 := by
    dsimp only [hp_bv]; generalize 255 / w = q1 at h256_le_bv ⊢; generalize 256 / w = q2 at h256_le_bv ⊢; pm_omega
  have dBv := bv256Loop_detTB (spec := spec) (M := M) (S := S) (pos36 := pos36) hbBv m_prep
    (fun a ha hne => by dsimp only [m_prep]; upd_o; exact (h.hI.hlo a (by pm_omega)).trans (S.hEnv.hlow0 a ha hne))
    (by dsimp only [pos36]; pm_omega) (by pm_omega) (fits_mono hfit_next hbv_fit) (by pm_omega); dsimp only at dBv
  exact sTB dBv hBv3 fun c4 hBv4 =>
    detTAt_mono (prevEntryTail_detTAt (ℓ := ℓ) (Pt := Pt) (S := S) hbTail e_los cells m_pre_hdr c c4
      hj hm_le hpos_valid hhd hhdr_ge hfh hB h hsET hTL rfl hBv4) (fun _ hx => hx)

theorem dirAfterPrev_detTAt {oA pcEnd hp_cur hp_d1 hp_hdr hp_d3 hp_d4 : Nat}
    (hbAP : BlockAt p oA dirAPCode) (hbTl35 : BlockAt p (oA + 24) (allocClampedSliceCode 35 (oA + 24)))
    (hbSp1 : BlockAt p (oA + 85) dirSpine1) (hbSp2 : BlockAt p (oA + 102) dirSpine2)
    (d : FlatDir) (c0 c4 c9 : RAMCfg numRegs) (hdp1 : d.present = 1) (hdprvV : d.prev.Valid S.bs.length)
    (hhd : S.C.hp + 256 ≤ S.C.hpDyn) (hcur : S.C.hpDyn + 5 ≤ hp_cur)
    (hord : hp_cur + 2 = hp_d1 ∧ hp_d1 + 2 ≤ hp_hdr ∧ hp_hdr + 2 ≤ hp_d3 ∧ hp_d3 + 2 ≤ hp_d4 ∧ hp_d4 + 7 ≤ hp_cur + 24250)
    (hhp_d3 : hp_d3 = hp_hdr + 2 + min 2201 (d.prev.len / 36) * (8 + 255 / w))
    (hhp_d4 : hp_d4 = hp_d3 + (9 * min (d.prev.len - 36 * min 2201 (d.prev.len / 36)) 35) / w + 2)
    (hfh : Fits w (hp_cur + 24250)) (hB : hp_cur + 24250 ≤ S.B0)
    (hk_04 : V1Keep S.C.hp hp_cur mkDir c0.data.mem c4.data.mem)
    (hsDC4 : c4.data.mem (sAt 19) = hp_cur) (hsDN4 : c4.data.mem (sAt 20) = hp_d1)
    (hRC4 : R ℓ Pt w hp_cur hp_hdr c4.data.mem U32 (BitVec.ofNat 32 d.ctr) hp_cur)
    (hRN4 : R ℓ Pt w hp_cur hp_hdr c4.data.mem (B 32) ((d.next.bytes S.bs).take 64) hp_d1)
    (hP9 : PrevLoopInv ℓ Pt S d.prev.pos (min 2201 (d.prev.len / 36)) hp_hdr
      (Function.update (Function.update (Function.update (Function.update c4.data.mem
        (sAt sTmp0) d.prev.pos) (sAt sTmp1) d.prev.len) (sAt sEntCnt) (min 2201 (d.prev.len / 36)))
        (sAt sEntHdr) hp_hdr) (min 2201 (d.prev.len / 36)) c9) :
    DA oA 117 c9 (fun c' => OI S.C (hp_d4 + 7) (goto c' pcEnd) ∧ BitRegs w (goto c' pcEnd) ∧
        V1Keep S.C.hp hp_cur mkDir c0.data.mem (goto c' pcEnd).data.mem ∧
        R ℓ Pt w hp_cur (hp_d4 + 7) (goto c' pcEnd).data.mem (.opt spqrDirT) ((d.toOptPB S.bs).map spqrDirToV) ((goto c' pcEnd).data.regs u2)) 1450 S.B0 := by
  have hw := S.hw; set m := min 2201 (d.prev.len / 36); have hm_le2201 : m ≤ 2201 := Nat.min_le_left _ _
  have h36m_le : 36 * m ≤ d.prev.len := by have : m ≤ d.prev.len / 36 := Nat.min_le_right _ _; have := Nat.mul_div_le d.prev.len 36; pm_omega
  have hdprv_le : d.prev.pos + d.prev.len ≤ S.bs.length := hdprvV
  have hsT0_9 : c9.data.mem (sAt 13) = d.prev.pos := (vks hP9.hpre (by upd_o))
  have hsT1_9 : c9.data.mem (sAt 14) = d.prev.len := (vks hP9.hpre (by upd_o))
  have hsEH_9 : c9.data.mem (sAt 21) = hp_hdr := hP9.hsEH
  have hsEC_9 : c9.data.mem (sAt 23) = m := hP9.hsEC
  refine detTAt_csym 24 hbAP (by csym_run_d dirAPCode)
    (by csym_eval [hP9.hI.hxF, sTmp0, sTmp1, sEntHdr, sEntCnt, hsEH_9, hsEC_9]
        simp (discharger := pm_omega) only [Function.update_of_ne, hsT0_9, hsT1_9, hsEC_9]
        (try repeat' with_reducible refine And.intro ?_ ?_); all_goals first
          | exact fits_64 hw (by somega) | exact fits_mono S.hEnv.hfBs (by somega) | exact fits_mono hfh (by somega))
    (by csym_eval [hP9.hI.hxF, hsEH_9, hsEC_9]; somega) fun c10 hq10 hr10 hm10 => ?_
  csym_eval [hP9.hI.hxF, hsEH_9, hsEC_9] at hm10
  have hk10 : ∀ z, z ≠ hp_hdr → c10.data.mem z = c9.data.mem z := fun z hne => by rw [hm10, Function.update_of_ne hne]
  have hI10 : OI S.C hp_d3 c10 := hhp_d3.symm ▸ outInv_sym_upd hP9.hI hq10 hr10
    (fun z hz => hk10 z (by dscr at *; rcases hz with h | h | ⟨h1, h2⟩ | h | h <;> pm_omega))
  have hRL10 : R ℓ Pt w hp_cur hp_d3 c10.data.mem (.list spqrPrevEntryT) (splitSpqrPrev 2201 (d.prev.bytes S.bs)).1 hp_hdr := by
    obtain ⟨_, _, _, _, hTL9⟩ := hP9.hTL; rw [splitSpqrPrev_fst_eq_prefix hdprvV]
    have hlen_pfx : (prevListPrefix S.bs d.prev.pos m).length = m := by simp [prevListPrefix]
    exact hhp_d3.symm ▸ Repr_mono_hb (by pm_omega) (.list spqrPrevEntryT) _ hp_hdr
      (tailListInv_finish hTL9 (by rw [hlen_pfx]; exact fits_64 hw (by pm_omega)) (by rw [hm10, Function.update_self, hlen_pfx]) hk10)
  let tailSlice : SliceRef := ⟨d.prev.pos + 36 * m, d.prev.len - 36 * m⟩
  have hts_bytes : (tailSlice.bytes S.bs).take 35 = (splitSpqrPrev 2201 (d.prev.bytes S.bs)).2 := by
    have hsp := splitSpqrPrev_eq 2201 (d.prev.bytes S.bs); dsimp only at hsp; rw [hsp]; dsimp only; rw [sliceRef_bytes_length hdprvV]
    show ((S.bs.drop (d.prev.pos + 36 * m)).take (d.prev.len - 36 * m)).take 35 = ((d.prev.bytes S.bs).drop (36 * m)).take 35
    rw [List.take_take, Nat.min_comm, slice_tail35_eq]
  have dTl := allocClampedSlice_detTB (spec := spec) (M := M) (ℓ := ℓ) (Pt := Pt) (S := S) 35 (oA + 24) hp_d3 hbTl35 tailSlice
    (by decide) (by show (d.prev.pos + 36 * m) + (d.prev.len - 36 * m) ≤ S.bs.length; pm_omega)
    (fits_mono hfh (by rw [← hhp_d4]; pm_omega)) (by rw [← hhp_d4]; pm_omega); dsimp only at dTl; rw [← hhp_d4] at dTl
  refine sTB dTl ⟨hI10, ⟨rk hr10 xW hP9.hW, rk hr10 xMask hP9.hM, by csym_reg hr10 []; rfl⟩,
    by csym_reg hr10 [hP9.hI.hxF, sTmp0, sEntHdr, sEntCnt, hsEH_9, hsEC_9]; simp (discharger := pm_omega) only [Function.update_of_ne, hsT0_9, hsEC_9]; dsimp only [tailSlice]; pm_omega,
    by csym_reg hr10 [hP9.hI.hxF, sTmp1, sEntHdr, sEntCnt, hsEH_9, hsEC_9]; simp (discharger := pm_omega) only [Function.update_of_ne, hsT1_9, hsEC_9]; dsimp only [tailSlice]; pm_omega⟩
    fun c11 ⟨hI11, hB11, hu2_11, hk11, hRT11⟩ => ?_
  have hvk_4_11 : V1Keep S.C.hp hp_hdr mkDir c4.data.mem c11.data.mem :=
    vk_trans (m := mkDir) (vk_upd (vk_upd (vk_upd (vk_upd (vk_refl (mask := mkDir))))))
      (vk_trans (m := mkDir) (vk_sub (m2 := mkDir) hP9.hpre)
        (vk_trans (m := mkDir) (vk_of_lt (mask := mkDir) (fun z hz => hk10 z (by pm_omega))) (vk_sub (m2 := mkDir) hk11 (by decide) (by pm_omega))))
  have hsDC11 : c11.data.mem (sAt 19) = hp_cur := by rw [vk_slot hk11 (by pm_omega) (by decide), hk10 _ (by pm_omega), vk_slot hP9.hpre (by pm_omega) (by decide)]; upd_o; exact hsDC4
  have hsDN11 : c11.data.mem (sAt 20) = hp_d1 := by rw [vk_slot hk11 (by pm_omega) (by decide), hk10 _ (by pm_omega), vk_slot hP9.hpre (by pm_omega) (by decide)]; upd_o; exact hsDN4
  have hsEH11 : c11.data.mem (sAt 21) = hp_hdr := by rw [vk_slot hk11 (by pm_omega) (by decide), hk10 _ (by pm_omega)]; exact hsEH_9
  refine detTAt_csym_sep [(xF, regHp)] 17 hbSp1 (by csym_run_d dirSpine1) (sepBases_one (by rw [hI11.hxF, hI11.hhp]; pm_omega))
    (by csym_eval [hI11.hhp, hI11.hxF]; fits_o hw hfh) (by csym_eval [hI11.hhp, hI11.hxF]; somega) fun c12 hq12 hr12 hm12 => ?_
  csym_eval [hI11.hhp, hI11.hxF, sDirCtr, sDirNxt, hsDC11, hsDN11] at hm12
  have hxF12 := rk hr12 xF hI11.hxF; have hu3_12 : c12.data.regs u3 = hp_d4 := by csym_reg hr12 [hI11.hhp]
  have hu2_12 := rk hr12 u2 hu2_11; have hsEH12 : c12.data.mem (sAt 21) = hp_hdr := by rw [hm12]; upd_o; exact hsEH11
  refine detTAt_csym_sep_end [(xF, u3)] hbSp2 (by csym_run_d dirSpine2) (sepBases_one (by rw [hxF12, hu3_12]; pm_omega))
    (by csym_eval [hu3_12, hxF12]; fits_o hw hfh) (by csym_eval [hu3_12, hxF12]; somega) (fun c' hq' hr' hm' => ?_) (hL := rfl)
  csym_eval [hu3_12, hxF12, hu2_12, sEntHdr, hsEH12] at hm'
  have hk_d4 : ∀ z, z < hp_d4 → c'.data.mem z = c11.data.mem z := fun z hz => by rw [hm']; upd_o; rw [hm12]; upd_o
  have hvk_d4 := vk_of_lt (hp := S.C.hp) (mask := mkDir) hk_d4
  refine ⟨outInv_goto _ _ (outInv_of_keep hI11 (hq'.trans hq12 |>.trans hI11.hq)
      (rk hr' regFp (rk hr12 regFp hI11.hfp)) (by csym_reg hr' [hu3_12]) (rk hr' xF hxF12) (by pm_omega) hk_d4),
    bitRegs_goto _ _ (bitRegs_sym_keep (bitRegs_sym_keep hB11 hr12) hr'),
    vk_trans (m := mkDir) hk_04 (vk_trans (m := mkDir) (vk_sub (m2 := mkDir) hvk_4_11 (by decide) (by pm_omega)) (vk_sub (m2 := mkDir) hvk_d4 (by decide) (by pm_omega))), ?_⟩
  have hopt_eq : (d.toOptPB S.bs).map (@spqrDirToV ℓ Pt) = some (BitVec.ofNat 32 d.ctr, ((d.next.bytes S.bs).take 64,
      ((splitSpqrPrev 2201 (d.prev.bytes S.bs)).1, (splitSpqrPrev 2201 (d.prev.bytes S.bs)).2))) := by simp [FlatDir.toOptPB, hdp1, spqrDirToV]
  simp only [goto, hopt_eq]; rw [show c'.data.regs u2 = hp_d4 by csym_reg hr' [hu3_12]]
  exact repr_opt_spine4
    (repr_transfer (by pm_omega) (fun z _ hz2 => hk_d4 z hz2) U32 _ hp_cur (repr_transfer (by pm_omega) (vk_agree hvk_4_11 (by pm_omega) le_rfl) U32 _ hp_cur hRC4))
    (repr_transfer (by pm_omega) (fun z _ hz2 => hk_d4 z hz2) (B 32) _ hp_d1 (repr_transfer (by pm_omega) (vk_agree hvk_4_11 (by pm_omega) le_rfl) (B 32) _ hp_d1 hRN4))
    (repr_transfer (by pm_omega) (fun z _ hz2 => hk_d4 z hz2) (.list spqrPrevEntryT) _ hp_hdr (repr_transfer (by pm_omega) (vk_agree hk11 (by pm_omega) le_rfl) (.list spqrPrevEntryT) _ hp_hdr hRL10))
    (repr_transfer (by pm_omega) (fun z _ hz2 => hk_d4 z hz2) (B 32) _ hp_d3 (hts_bytes ▸ repr_lift (by pm_omega) le_rfl (fun _ _ _ => rfl) (B 32) _ hp_d3 hRT11))
    (by pm_omega) (by pm_omega) le_rfl
    (by rw [hm']; upd_o; rw [hm12]; upd_o) (by rw [hm']; upd_o; rw [hm12]; upd_o)
    (by rw [hm']; upd_o; rw [hm12]; upd_o) (by rw [hm']; upd_o; rw [hm12]; upd_o)
    (by rw [hm']; upd_o) (by rw [hm']; upd_o) (by rw [hm']; upd_o)

theorem dirPrep_detTB {o dBase hp_hdr : Nat} (hb : BlockAt p o (dirPrepA +++ dirPrepB)) (d : FlatDir) (m_c4 : Nat → Nat)
    (hdB : dBase + 6 ≤ 68) (hdprv_le : d.prev.pos + d.prev.len ≤ S.bs.length)
    (hd4 : S.C.m_in (S.C.hp + dBase + 4) = d.prev.pos) (hd5 : S.C.m_in (S.C.hp + dBase + 5) = d.prev.len)
    (hfh : Fits w (hp_hdr + 2)) (hB : hp_hdr + 2 ≤ S.B0) :
    let m := min 2201 (d.prev.len / 36)
    let mHdr := Function.update (Function.update (Function.update (Function.update m_c4
      (sAt sTmp0) d.prev.pos) (sAt sTmp1) d.prev.len) (sAt sEntCnt) m) (sAt sEntHdr) hp_hdr
    DB o 63 (fun c4 => OI S.C hp_hdr c4 ∧ BitRegs w c4 ∧ c4.data.mem = m_c4 ∧ c4.data.mem (sAt 18) = S.C.hp + dBase)
      (fun _ c8 => PrevLoopInv ℓ Pt S d.prev.pos m hp_hdr mHdr 0 c8) 63 := by
  intro m mHdr; have hw := S.hw; have hm_eq : d.prev.len / 36 - (d.prev.len / 36 - 2201) = m := by dsimp only [m]; pm_omega
  obtain ⟨hbA, hbB⟩ := blkL (oB := o + 30) hb rfl
  refine detTAt_intro fun c4 ⟨hI4, hB4, hm4, hsDP4⟩ => ?_; have := hI4.hhd; have := hI4.hcur
  have hm_pp4 := (hI4.hlo _ (by pm_omega)).trans hd4; have hm_pl4 := (hI4.hlo _ (by pm_omega)).trans hd5
  refine detTAt_csym 30 hbA (by csym_run_d dirPrepA)
    (by csym_eval [hI4.hxF, sDirPtr, hsDP4, hm_pp4, hm_pl4]; (try repeat' with_reducible refine And.intro ?_ ?_)
        all_goals first | exact fits_64 hw (by somega) | exact fits_mono S.hEnv.hfBs (by somega) | exact fits_mono hfh (by somega))
    (by csym_eval [hI4.hxF, hsDP4]; somega) fun c6 hq6 hr6 hm6 => ?_
  csym_eval [hI4.hxF, hsDP4, hm_pp4, hm_pl4] at hm6; simp only [show 36 * 61 + 5 = 2201 by decide, hm_eq] at hm6
  have hI6 := outInv_sym_scr hI4 hq6 hr6 (fun z hz => by rw [hm6]; upd_o)
  have hxS6 : c6.data.regs xS = d.prev.pos := by csym_reg hr6 [hI4.hxF, hsDP4, hm_pp4]
  have hs0_6 : c6.data.mem (S.C.hp + 128 - 128) = S.x + 1 := by rw [show S.C.hp + 128 - 128 = S.C.hp by pm_omega]; exact (hI6.hlo S.C.hp (by pm_omega)).trans S.hEnv.hs0
  have hsER6 : c6.data.mem (sAt 24) = m := by rw [hm6, Function.update_self]
  refine detTAt_csym_sep_end [(xF, regHp)] hbB (by csym_run_d dirPrepB) (sepBases_one (by rw [hI6.hxF, hI6.hhp]; pm_omega))
    (by csym_eval [hI6.hhp, hI6.hxF, hxS6]; (try repeat' with_reducible refine And.intro ?_ ?_)
        all_goals first | exact fits_64 hw (by somega) | exact fits_mono S.hEnv.hfBs (by somega) | exact fits_mono hfh (by somega))
    (by csym_eval [hI6.hhp, hI6.hxF, hxS6]; somega) fun c8 hq8 hr8 hm8 => ?_
  csym_eval [hI6.hhp, hI6.hxF] at hm8
  refine ⟨Nat.zero_le m, by simpa only [Nat.zero_mul, Nat.add_zero] using outInv_sym_scr_hp hI6 hq8 hr8 (by csym_reg hr8 [hI6.hhp]) (by pm_omega) (fun z hz hz' => by rw [hm8]; upd_o),
    rk hr8 xW (rk hr6 xW hB4.hW), rk hr8 xMask (rk hr6 xMask hB4.hM),
    by csym_reg hr8 []; rfl, by csym_reg hr8 []; rfl, by csym_reg hr8 [hI6.hhp, hI6.hxF]; exact hs0_6,
    by simp only [Nat.mul_zero, Nat.add_zero]; csym_reg hr8 [hxS6]; pm_omega,
    by simp only [Nat.sub_zero]; csym_reg hr8 [hI6.hhp, hI6.hxF, sEntRem]; exact hsER6,
    by csym_reg hr8 [], by rw [hm8]; upd_o, by rw [hm8, hm6]; upd_o, by simp only [Nat.sub_zero]; rw [hm8]; upd_o; exact hsER6,
    vk_of_ne2 (s1 := 22) (s2 := 24) (h := fun z hz h22 h24 => by
      rw [hm8, hm6, hm4]; dsimp only [mHdr]; by_cases hz21 : z = sAt 21 <;> [subst hz21; skip] <;> upd_o),
    hp_hdr + 1, [], [], by rw [hm8, Function.update_self],
    by simp only [Nat.zero_mul, Nat.add_zero, prevListPrefix, List.ofFn_zero]; exact tailListInv_init_at _ _ (by pm_omega) (by rw [hm8]; upd_o) (by rw [hm8]; upd_o)⟩

theorem buildOptDir_detTB {o dBase hp_cur : Nat} (hb : BlockAt p o (buildOptDirCode o)) (d : FlatDir)
    (hdB : dBase + 6 ≤ 68) (hdEq : readDirAt (fun k => S.C.m_in (S.C.hp + k)) dBase = d)
    (hdV : d.Valid S.bs.length) (hfh : Fits w (hp_cur + 24250)) (hB : hp_cur + 24250 ≤ S.B0) :
    let hp_next := hp_cur + dirHeapInc w d
    DB o 431 (fun c => OI S.C hp_cur c ∧ BitRegs w c ∧ c.data.mem (sAt sDirPtr) = S.C.hp + dBase)
      (fun c c' => OI S.C hp_next c' ∧ BitRegs w c' ∧ V1Keep S.C.hp hp_cur mkDir c.data.mem c'.data.mem ∧
        R ℓ Pt w hp_cur hp_next c'.data.mem (.opt spqrDirT) ((d.toOptPB S.bs).map spqrDirToV) (c'.data.regs u2)) 1182000 := by
  intro hp_next; have hw := S.hw; obtain ⟨hdpres, hdctr, hdnxtV, hdprvV⟩ := hdV
  obtain ⟨hbPre0, hbIte⟩ := blkL (oB := o + 5) (hb : BlockAt p o _) rfl
  refine detTAt_intro fun c0 ⟨hI0, hB0, hsDP0⟩ => ?_; have hhd := hI0.hhd; have hcur := hI0.hcur
  have hsDP0' : c0.data.mem (sAt 18) = S.C.hp + dBase := hsDP0
  have hm_p0 : c0.data.mem (S.C.hp + dBase) = d.present := (hI0.hlo _ (by pm_omega)).trans (by rw [← hdEq]; rfl)
  refine detTAt_csym_ns 5 hbPre0 (by csym_run) (by csym_eval [hI0.hxF, hsDP0']; fits_o hw hfh)
    (by csym_eval [hI0.hxF, hsDP0']; somega) fun c0' hq0' hr0' hm0' => ?_
  have hI0' := outInv_sym_ns hI0 hq0' hr0' hm0'; have hB0' := bitRegs_sym_keep hB0 hr0'
  have hxA0' : c0'.data.regs xA = d.present := by csym_reg hr0' [hI0.hxF, hsDP0', hm_p0]
  have hu1_0' : c0'.data.regs u1 = 0 := by csym_reg hr0' []
  rcases (show d.present = 0 ∨ d.present = 1 by pm_omega) with hdp0 | hdp1
  · refine detTAt_ite_true1 hbIte (by simp only [condHolds, hxA0', hu1_0', hdp0]; decide) (fun hbT => ?_) (hL := by sp_len)
    simp only [List.length_cons, List.length_nil]
    exact detTAt_csym_ns_end hbT (by csym_run) (by csym_eval []; exact fits_64 hw (by decide)) (by csym_eval [])
      fun c1 hq1 hr1 hm1 => ⟨by rw [show hp_next = hp_cur by simp [hp_next, dirHeapInc, hdp0]]; exact outInv_sym_ns (outInv_goto _ _ hI0') hq1 hr1 hm1,
        bitRegs_sym_keep (bitRegs_goto _ _ hB0') hr1, by rw [hm1, goto, hm0']; exact vk_refl,
        by simp only [hp_next, dirHeapInc, FlatDir.toOptPB, hdp0, show ¬(0 = 1) by decide, ↓reduceIte, Option.map_none]; show c1.data.regs u2 = 0; csym_reg hr1 []⟩
  · set m := min 2201 (d.prev.len / 36); have hm_le2201 : m ≤ 2201 := Nat.min_le_left _ _
    let hp_d1 := hp_cur + 2; let hp_hdr := hp_d1 + (9 * min d.next.len 64) / w + 2
    let hp_d3 := hp_hdr + 2 + m * (8 + 255 / w); let hp_d4 := hp_d3 + (9 * min (d.prev.len - 36 * m) 35) / w + 2
    have hdir_le := dirHeapInc_le (d := d) hw
    have hnext_eq : hp_next = hp_d4 + 7 := by
      simp only [hp_next, dirHeapInc, hdp1, ↓reduceIte, hp_d4, hp_d3, hp_hdr, hp_d1]; rw [show min 2201 (d.prev.len / 36) = m from rfl]
      generalize (9 * min d.next.len 64) / w = q1; generalize (9 * min (d.prev.len - 36 * m) 35) / w = q2; pm_omega
    have hord : hp_cur + 2 = hp_d1 ∧ hp_d1 + 2 ≤ hp_hdr ∧ hp_hdr + 2 ≤ hp_d3 ∧ hp_d3 + 2 ≤ hp_d4 ∧ hp_d4 + 7 ≤ hp_cur + 24250 := by
      dsimp only [hp_next] at hnext_eq; dsimp only [hp_d4, hp_d3, hp_hdr, hp_d1] at hnext_eq ⊢
      generalize (9 * min d.next.len 64) / w = q1 at hnext_eq ⊢; generalize (9 * min (d.prev.len - 36 * m) 35) / w = q2 at hnext_eq ⊢; pm_omega
    refine detTAt_ite_false hbIte (by simp only [condHolds, hxA0', hu1_0', hdp1]; decide) (fun hbE => ?_) (hL := by sp_len)
    sp_len
    let dcCode : List (RAMInstr numRegs) :=
      ldScr sDirPtr u2 +++ [.const u4 1, .bin .add u2 u2 u4, .load xA u2] +++ allocWordBlobCode 32 +++
      stScr sDirCtr u2 +++ [.const u4 1, .const xB 9, .bin .shiftLeft xB u4 xB, .bin .sub xB xB u4] +++
      ldScr sDirPtr u2 +++ [.const u4 2, .bin .add u3 u2 u4, .load xS u3, .const u4 3, .bin .add u3 u2 u4, .load xE u3]
    obtain ⟨h0, hbSp2⟩ := blkL (oB := o + 414) (by simpa only [dcCode, dirPrepA, dirPrepB, dirAPCode, dirSpine1, dirSpine2, List.append_assoc, List.cons_append, List.nil_append, (show o + 5 + 1 = o + 6 by pm_omega)] using hbE :
      BlockAt p (o + 6) ((((((((dcCode +++ allocClampedSliceCode 64 (o + 36)) +++ stScr sDirNxt u2) +++
        (dirPrepA +++ dirPrepB)) +++ prevEntryLoop (o + 163)) +++ dirAPCode) +++ allocClampedSliceCode 35 (o + 336)) +++ dirSpine1) +++ dirSpine2)) (by dsimp only [dcCode]; sp_len)
    obtain ⟨h1, hbSp1⟩ := blkL (oB := o + 397) h0 (by dsimp only [dcCode]; sp_len)
    obtain ⟨h2, hbTl35⟩ := blkL (oB := o + 336) h1 (by dsimp only [dcCode]; sp_len)
    obtain ⟨h3, hbAP⟩ := blkL (oB := o + 312) h2 (by dsimp only [dcCode]; sp_len)
    obtain ⟨h4, hbLP⟩ := blkL (oB := o + 163) h3 (by dsimp only [dcCode]; sp_len)
    obtain ⟨h5, hbPr⟩ := blkL (oB := o + 100) h4 (by dsimp only [dcCode]; sp_len)
    obtain ⟨h6, hbStN⟩ := blkL (oB := o + 97) h5 (by dsimp only [dcCode]; sp_len)
    obtain ⟨hbDC, hbNx⟩ := blkL (oB := o + 36) h6 (by dsimp only [dcCode]; sp_len)
    have hm_ctr : c0'.data.mem (S.C.hp + dBase + 1) = d.ctr := (hI0'.hlo _ (by pm_omega)).trans (by rw [← hdEq]; dsimp only [readDirAt]; rw [Nat.add_assoc])
    have hm_np : c0'.data.mem (S.C.hp + dBase + 2) = d.next.pos := (hI0'.hlo _ (by pm_omega)).trans (by rw [← hdEq]; dsimp only [readDirAt]; rw [Nat.add_assoc])
    have hm_nl : c0'.data.mem (S.C.hp + dBase + 3) = d.next.len := (hI0'.hlo _ (by pm_omega)).trans (by rw [← hdEq]; dsimp only [readDirAt]; rw [Nat.add_assoc])
    have hsDP0'' : c0'.data.mem (sAt 18) = S.C.hp + dBase := hm0'.symm ▸ hsDP0'
    refine detTAt_csym_sep [(xF, regHp)] 30 hbDC (by csym_run_d dcCode) (sepBases_one (by rw [goto, hI0'.hxF, hI0'.hhp]; pm_omega))
      (by csym_eval [goto, hI0'.hhp, hI0'.hxF, sDirPtr, hsDP0'', hm_ctr]; fits_o hw hfh)
      (by csym_eval [goto, hI0'.hhp, hI0'.hxF, sDirPtr, hsDP0'', hm_ctr]; somega) fun c2 hq2 hr2 hm2 => ?_
    csym_eval [goto, hI0'.hhp, hI0'.hxF, sDirPtr, hsDP0'', hm_ctr] at hm2
    have hI2 : OI S.C hp_d1 c2 := outInv_sym_scr_hp (outInv_goto _ _ hI0') hq2 hr2 (by csym_reg hr2 [goto, hI0'.hhp, hp_d1]) (by pm_omega) (fun z hz hz' => by rw [hm2]; upd_o; rfl)
    have dNx := allocClampedSlice_detTB (spec := spec) (M := M) (ℓ := ℓ) (Pt := Pt) (S := S) 64 (o + 36) hp_d1 hbNx d.next (by decide) hdnxtV
      (fits_mono hfh (by change hp_hdr ≤ _; pm_omega)) (by change hp_hdr < _; pm_omega); dsimp only at dNx
    refine sTB dNx ⟨hI2, ⟨rk hr2 xW hB0'.hW, rk hr2 xMask hB0'.hM, by csym_reg hr2 []; rfl⟩,
        by csym_reg hr2 [goto, hI0'.hhp, hI0'.hxF, sDirPtr, hsDP0'']; upd_o; exact hm_np,
        by csym_reg hr2 [goto, hI0'.hhp, hI0'.hxF, sDirPtr, hsDP0'']; upd_o; exact hm_nl⟩
      fun _ ⟨hI3, hB3, hu2_3, hk3, hRN3⟩ => sT (stScr' S.C u2 hbStN hw (by decide) (by decide) (fits_mono hfh (by pm_omega)) (by pm_omega)) hI3
      fun c4 ⟨hI4, hm4, hr4⟩ => ?_
    have hk_04 : V1Keep S.C.hp hp_cur mkDir c0.data.mem c4.data.mem :=
      vk_trans (m1 := mkDir) (m := mkDir) (vk_of_ne1 (s := 19) (h := fun z hz h19 => by rw [hm2]; upd_o; exact congrFun hm0' z))
        (hm4.symm ▸ vk_upd (vk_sub (m2 := mkDir) hk3 (by decide) (by pm_omega)))
    have dPr := dirPrep_detTB (spec := spec) (M := M) (ℓ := ℓ) (Pt := Pt) (S := S) (hp_hdr := hp_hdr) hbPr d c4.data.mem hdB hdprvV
      (by rw [← hdEq]; dsimp only [readDirAt]; rw [Nat.add_assoc]) (by rw [← hdEq]; dsimp only [readDirAt]; rw [Nat.add_assoc])
      (fits_mono hfh (by pm_omega)) (by pm_omega); dsimp only at dPr
    refine sTB dPr ⟨hI4, bitRegs_of_st hB3 hr4, rfl, by rw [hm4, Function.update_of_ne (scr_ne S.C.hp _ _), vk_slot hk3 (by pm_omega) (by decide), hm2]; upd_o; exact hsDP0''⟩
      (fun _ hPrev0 => sTB (prevEntryLoop_detTB (ℓ := ℓ) (Pt := Pt) (S := S) (pos0 := d.prev.pos) (m := m) (hp_hdr := hp_hdr) hbLP _ hm_le2201
          (by have : m ≤ d.prev.len / 36 := Nat.min_le_right _ _; have := Nat.mul_div_le d.prev.len 36; unfold SliceRef.Valid at hdprvV; pm_omega)
          hhd (by pm_omega) (fits_mono hfh (by change hp_d3 ≤ _; pm_omega)) (by change hp_d3 ≤ _; pm_omega))
        hPrev0 (fun c9 hP9 => by
          rw [hnext_eq]
          exact detTAt_mono (dirAfterPrev_detTAt (ℓ := ℓ) (Pt := Pt) (S := S) hbAP hbTl35 hbSp1 hbSp2 d c0 c4 c9
              hdp1 hdprvV hhd hcur hord rfl rfl hfh hB hk_04
              (by rw [hm4, Function.update_of_ne (scr_ne S.C.hp _ _), vk_slot hk3 (by pm_omega) (by decide), hm2, Function.update_self])
              (upd_self_eq hm4 hu2_3)
              (u32_repr hw c4.data.mem hp_cur hp_hdr hp_cur (BitVec.ofNat 32 d.ctr) (by pm_omega) le_rfl (by pm_omega)
                (by rw [hm4, Function.update_of_ne (by somega), vk_ne hk3 (by pm_omega) (by pm_omega), hm2]; upd_o)
                (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdctr, hm4, Function.update_of_ne (by somega), vk_ne hk3 (by pm_omega) (by pm_omega), hm2]; upd_o))
              (Repr_mono_hb (by pm_omega) (B 32) _ hp_d1 (repr_upd_outside hm4 (.inl (by somega)) (B 32) _ hp_d1 hRN3)) hP9)
            (fun _ hc' => hc') (by clear * -; pm_omega) (by clear * - hm_le2201; pm_omega) le_rfl)
        (hL := by clear * -; pm_omega) (hT := by clear * - hm_le2201; pm_omega))
      (hL := by clear * -; pm_omega) (hT := by clear * -; pm_omega)

def SideLoopInv (ℓ : Nat) (Pt : Type) [BitCodec Pt] (S : SC w) (idx hp_lhdr hp_lk : Nat)
    (lk : FlatLink) (l_done : List (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote)
    (m_pre_lhdr : Nat → Nat) (side : Nat) (c : RAMCfg numRegs) : Prop :=
  side ≤ 2 ∧ c.data.regs u2 = side ∧ c.data.regs u4 = 2 ∧ BitRegs w c ∧
  c.data.mem (S.C.hp + 128 + sLnkHdr) = hp_lhdr ∧ c.data.mem (S.C.hp + 128 + sLnkIdx) = idx ∧
  c.data.mem (S.C.hp + 128 + sSide) = side ∧ V1Keep S.C.hp hp_lhdr mkCh m_pre_lhdr c.data.mem ∧
  if side = 0 then OI S.C hp_lk c ∧
    ∃ tail_slot e_los cells, c.data.mem (S.C.hp + 128 + sLnkTl) = tail_slot ∧
      TailListInv w (@sEnc (atomicSig ℓ Pt) _) (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)) hp_lhdr hp_lhdr l_done e_los cells tail_slot hp_lk c.data.mem
  else if side = 1 then
    let hp_mid := hp_lk + dirHeapInc w lk.send
    OI S.C hp_mid c ∧
    (∃ tail_slot e_los cells, c.data.mem (S.C.hp + 128 + sLnkTl) = tail_slot ∧
      TailListInv w (@sEnc (atomicSig ℓ Pt) _) (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)) hp_lhdr hp_lhdr l_done e_los cells tail_slot hp_lk c.data.mem) ∧
    ∃ snd_ptr, c.data.mem (S.C.hp + 128 + sSndOpt) = snd_ptr ∧
      R ℓ Pt w hp_lk hp_mid c.data.mem (.opt spqrDirT) ((lk.send.toOptPB S.bs).map spqrDirToV) snd_ptr
  else
    let hp_end := hp_lk + linkHeapInc w lk
    OI S.C hp_end c ∧
    ∃ tail_slot e_los cells, c.data.mem (S.C.hp + 128 + sLnkTl) = tail_slot ∧
      TailListInv w (@sEnc (atomicSig ℓ Pt) _) (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)) hp_lhdr hp_lhdr (l_done ++ [linkV S.bs lk]) e_los cells tail_slot hp_end c.data.mem

theorem linkSideLoop_detTB {oL idx hp_lhdr hp_lk : Nat} (hb : BlockAt p oL (linkSideLoop oL)) (lk : FlatLink)
    (l_done : List (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote) (m_pre_lhdr : Nat → Nat)
    (hidx : idx < 4) (hlkEq : readLinkAt (fun k => S.C.m_in (S.C.hp + k)) (20 + 12 * idx) = lk)
    (hlkV : lk.Valid S.bs.length) (hhd : S.C.hp + 256 ≤ S.C.hpDyn)
    (hhdr_ge : S.C.hpDyn + 5 ≤ hp_lhdr) (hlk_ge : hp_lhdr + 2 ≤ hp_lk)
    (hfh : Fits w (hp_lk + 48600)) (hB : hp_lk + 48600 ≤ S.B0) :
    DB oL 495 (SideLoopInv ℓ Pt S idx hp_lhdr hp_lk lk l_done m_pre_lhdr 0)
      (fun _ c' => SideLoopInv ℓ Pt S idx hp_lhdr hp_lk lk l_done m_pre_lhdr 2 c') 2364200 := by
  have hw := S.hw; have hsnd_le : dirHeapInc w lk.send ≤ 24250 := dirHeapInc_le hw; have hrcv_le : dirHeapInc w lk.recv ≤ 24250 := dirHeapInc_le hw
  obtain ⟨hbr, hbBody, hjmp⟩ := loopParts 493 (by simpa [linkSideLoop, show oL + 495 = oL + 493 + 2 by pm_omega] using hb)
  let spCode : List (RAMInstr numRegs) :=
    ldScr sLnkIdx u1 +++ ldScr sSide u2 +++
    [.const u4 12, .bin .mul u1 u1 u4, .const u4 6, .bin .mul u2 u2 u4, .bin .add u1 u1 u2,
     .const u4 20, .bin .add u1 u1 u4, .const u4 64, .bin .sub u3 xF u4, .bin .sub u3 u3 u4, .bin .add u3 u3 u1] +++ stScr sDirPtr u3
  let recvArm : List (RAMInstr numRegs) :=
    ldScr sSndOpt u1 +++ [.copy u3 regHp, .store u3 u1, .const u4 1, .bin .add u1 u3 u4, .store u1 u2,
     .const u4 2, .bin .add u2 u3 u4, .store u2 u3, .const u4 1, .bin .add u1 u2 u4, .const u5 0, .store u1 u5] +++
    ldScr sLnkTl u4 +++ [.store u4 u2] +++ stScr sLnkTl u1 +++ [.const u4 4, .bin .add regHp u3 u4]
  let sInc : List (RAMInstr numRegs) := ldScr sSide u2 +++ [.const u4 1, .bin .add u2 u2 u4] +++ stScr sSide u2 +++ [.const u4 2]
  obtain ⟨h0, hbInc⟩ := blkL (oB := oL + 485) (by simpa only [linkSideBody, spCode, recvArm, sInc, List.append_assoc,
      (show oL + 1 + 20 = oL + 21 by pm_omega), (show oL + 1 + 455 = oL + 456 by pm_omega)] using hbBody :
    BlockAt p (oL + 1) ((((spCode +++ buildOptDirCode (oL + 21)) +++ (ldScr sSide xA +++ [.const u1 0])) +++
      iteCode (.eq xA u1) recvArm (stScr sSndOpt u2) (oL + 456)) +++ sInc)) (by dsimp only [spCode, recvArm]; sp_len)
  obtain ⟨h1, hbIte⟩ := blkL (oB := oL + 456) h0 (by dsimp only [spCode]; sp_len)
  obtain ⟨h2, hbLdS⟩ := blkL (oB := oL + 452) h1 (by dsimp only [spCode]; sp_len)
  obtain ⟨hbSP, hbDir⟩ := blkL (oB := oL + 21) h2 rfl
  set hp_mid := hp_lk + dirHeapInc w lk.send; set hp_s2 := hp_mid + dirHeapInc w lk.recv
  have hhp_end_eq : hp_s2 + 4 = hp_lk + linkHeapInc w lk := by dsimp only [hp_s2, hp_mid, linkHeapInc]; pm_omega
  refine detTAt_intro fun c0 hS0 => detTAt_for_fixed (.eq u2 u4) 0 2 (SideLoopInv ℓ Pt S idx hp_lhdr hp_lk lk l_done m_pre_lhdr)
    (tB := 1182060) hbr hjmp
    (fun _ _ _ ⟨h1, h2, h3, hB', h4, h5, h6, h7, hbrS⟩ => ⟨h1, h2, h3, bitRegs_goto _ _ hB', h4, h5, h6, h7, by
      split_ifs at hbrS ⊢ <;> exact ⟨outInv_goto _ _ hbrS.1, hbrS.2⟩⟩) (by decide) hS0
    (fun _ ⟨_, hu2, hu4, _⟩ => by simp [condHolds, hu2, hu4])
    (fun side _ hside => ⟨fun _ ⟨_, hu2, hu4, _⟩ => by simp only [condHolds, hu2, hu4, decide_eq_false_iff_not]; pm_omega, fun c hS => ?_⟩)
    (fun _ hF => detTAt_done hF) (hT := by decide)
  obtain ⟨_, _, _, hB', hsLH, hsLI, hsSd, hk0, hbrS⟩ := hS
  have hsLI' : c.data.mem (sAt 28) = idx := hsLI; have hsSd' : c.data.mem (sAt 29) = side := hsSd
  let hp_c := if side = 0 then hp_lk else hp_mid; let dir_s := if side = 0 then lk.send else lk.recv; let dBase := 20 + 12 * idx + 6 * side
  have hIc : OI S.C hp_c c := by dsimp only [hp_c]; rcases (show side = 0 ∨ side = 1 by pm_omega) with rfl | rfl <;> simpa using hbrS.1
  have hfit_c : Fits w (hp_c + 24250) := fits_mono hfh (by dsimp only [hp_c, hp_mid]; split_ifs <;> pm_omega)
  have hB_c : hp_c + 24250 ≤ S.B0 := by dsimp only [hp_c, hp_mid]; split_ifs <;> pm_omega
  have hdirEq : readDirAt (fun k => S.C.m_in (S.C.hp + k)) dBase = dir_s := by
    dsimp only [dBase, dir_s]; rcases (show side = 0 ∨ side = 1 by pm_omega) with rfl | rfl
    · simpa [readLinkAt] using congrArg FlatLink.send hlkEq
    · simpa [readLinkAt] using congrArg FlatLink.recv hlkEq
  have hdirV : dir_s.Valid S.bs.length := by dsimp only [dir_s]; rcases (show side = 0 ∨ side = 1 by pm_omega) with rfl | rfl; exact hlkV.1; exact hlkV.2
  refine detTAt_csym 20 hbSP (by csym_run_d spCode) (by csym_eval [hIc.hxF, hsLI', hsSd']; fits_o hw hfh)
    (by csym_eval [hIc.hxF, hsLI', hsSd']; somega) fun c1 hq1 hr1 hm1 => ?_
  csym_eval [hIc.hxF, hsLI', hsSd'] at hm1
  have hm1' : c1.data.mem = Function.update c.data.mem (sAt sDirPtr) (S.C.hp + dBase) := by
    rw [hm1]; exact congrArg (Function.update c.data.mem (sAt 18)) (by dsimp only [dBase]; pm_omega)
  have dDir := buildOptDir_detTB (spec := spec) (M := M) (ℓ := ℓ) (Pt := Pt) (S := S) hbDir dir_s (by dsimp only [dBase]; pm_omega) hdirEq hdirV hfit_c hB_c; dsimp only at dDir
  refine sTB dDir ⟨outInv_sym_scr hIc hq1 hr1 (fun z hz => by rw [hm1']; upd_o), bitRegs_sym_keep hB' hr1, by rw [hm1', Function.update_self]⟩
    fun c2 ⟨hI2, hB2, hk2, hRD2⟩ => ?_
  have hvk_02 : V1Keep S.C.hp hp_c mkDir c.data.mem c2.data.mem := vk_trans (hm1'.symm ▸ vk_upd (vk_refl (mask := mkDir))) hk2
  have hsSd2 : c2.data.mem (sAt 29) = side := (vk_slot hvk_02 (by dsimp only [hp_c, hp_mid]; split_ifs <;> pm_omega) (by decide)).trans hsSd
  refine detTAt_csym_ns 4 hbLdS (by csym_run) (by csym_eval [hI2.hxF]; fits_o hw hfh)
    (by csym_eval [hI2.hxF]; somega) fun c3 hq3 hr3 hm3 => ?_
  have hI3 := outInv_sym_ns hI2 hq3 hr3 hm3; have hB3 := bitRegs_sym_keep hB2 hr3
  have hu2_3 : c3.data.regs u2 = c2.data.regs u2 := csym_reg_keep hr3 u2
  have hxA3 : c3.data.regs xA = side := by csym_reg hr3 [hI2.hxF, hsSd2]
  have hu1_3 : c3.data.regs u1 = 0 := by csym_reg hr3 []
  rcases (show side = 0 ∨ side = 1 by pm_omega) with rfl | rfl
  · dsimp only [hp_c, dir_s] at hI3 hvk_02; simp only [↓reduceIte] at hbrS hI3 hvk_02
    change OI S.C hp_mid c3 at hI3; obtain ⟨_, tail_slot, e_los, cells, hsLT0, hTL0⟩ := hbrS
    refine detTAt_ite_true_seq (lIte := 29) (tT := 3) hbIte (by simp only [condHolds, hxA3, hu1_3]; decide) (fun hbT => ?_)
      (hlIte := by dsimp only [recvArm]; sp_len)
    dsimp only [recvArm] at hbT ⊢; sp_len at hbT ⊢
    refine sTe (stScr' S.C u2 hbT hw (by decide) (by decide) (fits_mono hfh (by dsimp only [hp_mid]; pm_omega))
        (by dsimp only [hp_mid]; pm_omega)) (outInv_goto _ _ hI3) fun c4 ⟨hI4, hm4, hr4⟩ => ?_
    have hsSd4 : c4.data.mem (sAt 29) = 0 := by rw [hm4, Function.update_of_ne (scr_ne S.C.hp _ _), goto, hm3]; exact hsSd2
    refine detTAt_csym_end hbInc (by csym_run_d sInc) (by csym_eval [hI4.hxF, hsSd4]; fits_o hw hfh)
      (by csym_eval [hI4.hxF, hsSd4]; somega) fun c5 hq5 hr5 hm5 => ?_
    csym_eval [hI4.hxF, hsSd4, hm4, goto, hm3, hu2_3] at hm5
    have hvk_25 : V1Keep S.C.hp hp_mid 1610612736 c2.data.mem c5.data.mem := hm5.symm ▸ vk_upd (vk_upd vk_refl)
    refine ⟨by decide, by csym_reg hr5 [hI4.hxF, hsSd4], by csym_reg hr5 [], bitRegs_sym_keep (bitRegs_of_st (bitRegs_goto _ _ hB3) hr4) hr5,
      (vk_slot hvk_25 (by dsimp only [hp_mid]; somega) (by decide)).trans (vks hvk_02 hsLH),
      (vk_slot hvk_25 (by dsimp only [hp_mid]; somega) (by decide)).trans (vks hvk_02 hsLI),
      by rw [hm5, Function.update_self],
      vk_trans hk0 (vk_trans (m := mkCh) (vk_sub (m2 := mkCh) hvk_02 (by decide) (by pm_omega)) (vk_sub (m2 := mkCh) hvk_25 (by decide) (by dsimp only [hp_mid]; pm_omega))), ?_⟩
    simp only [show ¬(1 = 0) by decide, ↓reduceIte]
    exact ⟨outInv_sym_scr hI4 hq5 hr5 (fun z hz => by rw [hm5]; upd_o; rw [hm4, Function.update_of_ne (by somega), goto, hm3]),
      ⟨tail_slot, e_los, cells, (vk_slot hvk_25 (by dsimp only [hp_mid]; somega) (by decide)).trans (vks hvk_02 hsLT0),
       tailListInv_transfer hTL0 (fun z hz1 hz2 => (vk_agree hvk_25 (by pm_omega) (by dsimp only [hp_mid]; pm_omega) z hz1 hz2).trans (vk_agree hvk_02 (by pm_omega) le_rfl z hz1 hz2)) le_rfl⟩,
      c2.data.regs u2, by rw [hm5]; upd_o,
      Repr_stable w (@sEnc (atomicSig ℓ Pt) _) (vk_agree hvk_25 (by pm_omega) le_rfl) (.opt spqrDirT) _ _ hRD2⟩
  · dsimp only [hp_c, dir_s] at hI3 hvk_02 hRD2; simp only [show ¬(1 = 0) by decide, ↓reduceIte] at hbrS hI3 hvk_02 hRD2
    change OI S.C hp_s2 c3 at hI3; obtain ⟨_, ⟨tail_slot, e_los, cells, hsLT0, hTL0⟩, ⟨snd_ptr, hsSO0, hRS0⟩⟩ := hbrS
    have htl := tailListInv_tail_lt hTL0
    have hhp_s2 : hp_lk ≤ hp_mid ∧ hp_mid ≤ hp_s2 ∧ hp_s2 + 4 ≤ hp_lk + 48600 := by dsimp only [hp_s2, hp_mid]; pm_omega
    have hsSO2 : c2.data.mem (sAt 30) = snd_ptr := vks hvk_02 hsSO0
    have hsLT2 : c2.data.mem (sAt 27) = tail_slot := vks hvk_02 hsLT0
    refine detTAt_ite_false_seq (lIte := 29) (tE := 24) hbIte (by simp only [condHolds, hxA3, hu1_3]; decide) (fun hbE => ?_)
      (hlIte := by dsimp only [recvArm]; sp_len)
    dsimp only [recvArm] at hbE ⊢; sp_len at hbE ⊢
    refine detTAt_csym_sep_end [(xF, regHp)] hbE (by csym_run) (sepBases_one (by rw [goto, hI3.hxF, hI3.hhp]; pm_omega))
      (by csym_eval [goto, hI3.hhp, hI3.hxF, hm3, sSndOpt, sLnkTl, hsSO2, hsLT2]; fits_o hw hfh)
      (by csym_eval [goto, hI3.hhp, hI3.hxF, hm3, sSndOpt, sLnkTl, hsSO2, hsLT2]; somega) fun c4 hq4 hr4 hm4 => ?_
    csym_eval [goto, hI3.hhp, hI3.hxF, hm3, hu2_3, sSndOpt, sLnkTl, hsSO2, hsLT2] at hm4
    have hmem4_ne : ∀ z, z ≠ sAt 27 → z ≠ tail_slot → ¬(hp_s2 ≤ z ∧ z ≤ hp_s2 + 3) → c4.data.mem z = c2.data.mem z :=
      fun z h1 h2 h3 => by rw [hm4]; upd_o
    have hI4 : OI S.C (hp_s2 + 4) c4 := outInv_sym_scr_hp (outInv_goto _ _ hI3) hq4 hr4 (by csym_reg hr4 [hI3.hhp]) (by pm_omega)
      (fun z hz hz' => by dsimp only [sRes] at hz'; rw [goto, hm3]; exact hmem4_ne z (by pm_omega) (by pm_omega) (by pm_omega))
    have hsSd4 : c4.data.mem (sAt 29) = 1 := (hmem4_ne _ (by pm_omega) (by pm_omega) (by pm_omega)).trans hsSd2
    refine detTAt_csym_end hbInc (by csym_run_d sInc) (by csym_eval [goto, hI4.hxF, hsSd4]; fits_o hw hfh)
      (by csym_eval [goto, hI4.hxF, hsSd4]; somega) fun c5 hq5 hr5 hm5 => ?_
    csym_eval [goto, hI4.hxF, hsSd4] at hm5
    have hk5 : ∀ z, z ≠ sAt 29 → z ≠ sAt 27 → z ≠ tail_slot → ¬(hp_s2 ≤ z ∧ z ≤ hp_s2 + 3) →
        c5.data.mem z = c2.data.mem z := fun z h0 h1 h2 h3 => by rw [hm5, Function.update_of_ne h0]; exact hmem4_ne z h1 h2 h3
    have hvk_25 : V1Keep S.C.hp hp_lhdr mkCh c2.data.mem c5.data.mem :=
      vk_of_ne2 (s1 := 29) (s2 := 27) (h := fun z hz h29 h27 => hk5 z h29 h27 (by pm_omega) (by pm_omega))
    refine ⟨le_rfl, by csym_reg hr5 [hI4.hxF, hsSd4], by csym_reg hr5 [], bitRegs_sym_keep (bitRegs_goto _ _ (bitRegs_sym_keep (bitRegs_goto _ _ hB3) hr4)) hr5,
      (hk5 _ (by somega) (by somega) (by somega) (by somega)).trans (vks hvk_02 hsLH),
      (hk5 _ (by somega) (by somega) (by somega) (by somega)).trans (vks hvk_02 hsLI),
      by rw [hm5, Function.update_self],
      vk_trans hk0 (vk_trans (m := mkCh) (vk_sub (m2 := mkCh) hvk_02 (by decide) (by pm_omega)) hvk_25), ?_⟩
    simp only [show ¬(2 = 0) by decide, show ¬(2 = 1) by decide, ↓reduceIte, ← hhp_end_eq]
    refine ⟨outInv_sym_scr (outInv_goto _ _ hI4) hq5 hr5 (fun z hz => by rw [hm5]; dsimp only [goto]; upd_o), ?_⟩
    let m1 := Function.update c5.data.mem tail_slot (c.data.mem tail_slot)
    have hm1_ne : ∀ z, z ≠ tail_slot → m1 z = c5.data.mem z := fun z hne => Function.update_of_ne hne _ _
    have hTL_m1 := tailListInv_transfer hTL0 (fun z hz1 hz2 => by
      show m1 z = c.data.mem z; by_cases hzt : z = tail_slot
      · subst hzt; exact Function.update_self z (c.data.mem z) c5.data.mem
      · rw [hm1_ne z hzt, hk5 z (by pm_omega) (by pm_omega) hzt (by pm_omega)]; exact vk_agree hvk_02 (by pm_omega) (by pm_omega) z hz1 hz2) le_rfl
    have hk_m1 : ∀ z, hp_lk ≤ z → z < hp_s2 → m1 z = c2.data.mem z := fun z hz1 hz2 => by
      rw [hm1_ne z (by pm_omega), hk5 z (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega)]
    have hRElem : R ℓ Pt w hp_lk (hp_s2 + 2) m1 (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)) (linkV S.bs lk) hp_s2 :=
      repr_prod_mk
        (repr_transfer (hp2 := hp_s2 + 2) (by dsimp only [hp_s2]; pm_omega)
          (fun z hz1 hz2 => (hk_m1 z hz1 (by pm_omega)).trans (vk_agree hvk_02 (by pm_omega) le_rfl z hz1 hz2)) (.opt spqrDirT) _ snd_ptr hRS0)
        (repr_lift (hb1 := hp_lk) (hp2 := hp_s2 + 2) (by pm_omega) (by pm_omega) (fun z hz1 hz2 => hk_m1 z (by pm_omega) hz2) (.opt spqrDirT) _ (c2.data.regs u2) hRD2)
        (by rw [hm1_ne hp_s2 (by pm_omega), hm5, Function.update_of_ne (by pm_omega), hm4]; upd_o)
        (by rw [hm1_ne (hp_s2 + 1) (by pm_omega), hm5, Function.update_of_ne (by pm_omega), hm4]; upd_o) (by pm_omega) (by pm_omega) le_rfl
    exact ⟨hp_s2 + 3, e_los ++ [hp_lk], cells ++ [hp_s2 + 2], by rw [hm5, Function.update_of_ne (by somega), hm4]; upd_o,
      tailListInv_snoc hTL_m1 (by pm_omega) hRElem (by rw [hm5, Function.update_of_ne (by somega), hm4]; upd_o)
        (by rw [hm5, Function.update_of_ne (by somega), hm4]; upd_o) (fun z _ _ hne => (hm1_ne z hne).symm)⟩

structure OuterLinksInv (ℓ : Nat) (Pt : Type) [BitCodec Pt] (S : SC w) (hp_lhdr : Nat)
    (ch : FlatChain) (m_pre_lhdr : Nat → Nat) (idx : Nat) (c : RAMCfg numRegs) : Prop where
  hidx : idx ≤ ch.linkCnt
  hI : OI S.C (hp_lhdr + 2 + linksHeapSum w (([ch.lk0, ch.lk1, ch.lk2, ch.lk3]).take idx)) c
  hB : BitRegs w c
  hu2 : c.data.regs u2 = idx
  hu4 : c.data.regs u4 = ch.linkCnt
  hsLH : c.data.mem (S.C.hp + 128 + sLnkHdr) = hp_lhdr
  hsLI : c.data.mem (S.C.hp + 128 + sLnkIdx) = idx
  hk : V1Keep S.C.hp hp_lhdr mkCh m_pre_lhdr c.data.mem
  hTL : ∃ tail_slot e_los cells, c.data.mem (S.C.hp + 128 + sLnkTl) = tail_slot ∧
    TailListInv w (@sEnc (atomicSig ℓ Pt) _) (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)) hp_lhdr hp_lhdr
      ((([ch.lk0, ch.lk1, ch.lk2, ch.lk3]).take idx).map (linkV S.bs)) e_los cells tail_slot
      (hp_lhdr + 2 + linksHeapSum w (([ch.lk0, ch.lk1, ch.lk2, ch.lk3]).take idx)) c.data.mem

theorem linksOuterLoop_detTB {oL hp_lhdr : Nat} (hb : BlockAt p oL (linksOuterLoop oL)) (ch : FlatChain)
    (m_pre_lhdr : Nat → Nat) (hchEq : ch = (slotsToFlat (fun k => S.C.m_in (S.C.hp + k)) [] [] []).ch)
    (hchV : ch.Valid S.bs.length) (hhd : S.C.hp + 256 ≤ S.C.hpDyn) (hhdr_ge : S.C.hpDyn + 5 ≤ hp_lhdr)
    (hfh : Fits w (hp_lhdr + 2 + 4 * 48600)) (hB : hp_lhdr + 2 + 4 * 48600 ≤ S.B0) :
    DB oL 515 (OuterLinksInv ℓ Pt S hp_lhdr ch m_pre_lhdr 0) (fun _ c' => OuterLinksInv ℓ Pt S hp_lhdr ch m_pre_lhdr ch.linkCnt c') 9457000 := by
  subst hchEq; set ch := (slotsToFlat (fun k => S.C.m_in (S.C.hp + k)) [] [] []).ch; have hw := S.hw
  obtain ⟨_, _, _, _, _, _, _, hcnt_le, hlk0V, hlk1V, hlk2V, hlk3V⟩ := hchV
  obtain ⟨hbr, hbBody, hjmp⟩ := loopParts 513 (by simpa [linksOuterLoop, show oL + 515 = oL + 513 + 2 by pm_omega] using hb)
  let oPre : List (RAMInstr numRegs) := [.const u2 0] +++ stScr sSide u2 +++ [.const u4 2]
  let oPost : List (RAMInstr numRegs) := ldScr sLnkIdx u2 +++ [.const u4 1, .bin .add u2 u2 u4] +++ stScr sLnkIdx u2 +++ ldSlotLo 19 u4
  obtain ⟨h0, hbPost⟩ := blkL (oB := oL + 501) (by simpa only [linksOuterBody, oPre, oPost, List.append_assoc, show oL + 1 + 5 = oL + 6 by pm_omega] using hbBody :
    BlockAt p (oL + 1) ((oPre +++ linkSideLoop (oL + 6)) +++ oPost)) (by dsimp only [oPre]; sp_len)
  obtain ⟨hbPre, hbSL⟩ := blkL (oB := oL + 6) h0 rfl; let lks4 := [ch.lk0, ch.lk1, ch.lk2, ch.lk3]
  refine detTAt_intro fun c0 hO0 => detTAt_for_fixed (.eq u2 u4) 0 ch.linkCnt (OuterLinksInv ℓ Pt S hp_lhdr ch m_pre_lhdr) (tB := 2364218) hbr hjmp
    (fun _ _ _ h => ⟨h.hidx, outInv_goto _ _ h.hI, bitRegs_goto _ _ h.hB, h.hu2, h.hu4, h.hsLH, h.hsLI, h.hk, h.hTL⟩)
    (Nat.zero_le _) hO0 (fun _ h => by simp [condHolds, h.hu2, h.hu4])
    (fun idx _ hidx => ⟨fun _ h => by simp only [condHolds, h.hu2, h.hu4, decide_eq_false_iff_not]; pm_omega, fun c h => ?_⟩)
    (fun _ hF => detTAt_done hF)
    (hT := by rcases (show ch.linkCnt = 0 ∨ ch.linkCnt = 1 ∨ ch.linkCnt = 2 ∨ ch.linkCnt = 3 ∨ ch.linkCnt = 4 by pm_omega) with h | h | h | h | h <;> (rw [h]; decide))
  let lk := lks4[idx]'(by simp [lks4]; pm_omega)
  have htake_succ : lks4.take (idx + 1) = lks4.take idx ++ [lk] := by
    dsimp only [lks4, lk]; rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 by pm_omega) with rfl | rfl | rfl | rfl <;> rfl
  have ⟨hlkEq, hlkV⟩ : readLinkAt (fun k => S.C.m_in (S.C.hp + k)) (20 + 12 * idx) = lk ∧ lk.Valid S.bs.length := by
    dsimp only [lks4, lk]; rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 by pm_omega) with rfl | rfl | rfl | rfl <;> exact ⟨rfl, by assumption⟩
  set hp_lk := hp_lhdr + 2 + linksHeapSum w (lks4.take idx)
  have hsum_le : linksHeapSum w (lks4.take idx) ≤ 3 * 48600 := by
    have hlen : (lks4.take idx).length ≤ 3 := by simp [lks4]; pm_omega
    have := linksHeapSum_le (lks4.take idx) hw; pm_omega
  have hfit_lk : Fits w (hp_lk + 48600) := fits_mono hfh (by dsimp only [hp_lk]; pm_omega)
  have hB_lk : hp_lk + 48600 ≤ S.B0 := by dsimp only [hp_lk]; pm_omega
  have hnext_hp : hp_lhdr + 2 + linksHeapSum w (lks4.take (idx + 1)) = hp_lk + linkHeapInc w lk := by
    rw [htake_succ, linksHeapSum_append]; simp only [linksHeapSum, Nat.add_zero]; dsimp only [hp_lk]; pm_omega
  refine detTAt_csym 5 hbPre (by csym_run_d oPre) (by csym_eval [h.hI.hxF]; fits_o hw hfit_lk)
    (by csym_eval [h.hI.hxF]; somega) fun c1 hq1 hr1 hm1 => ?_
  csym_eval [h.hI.hxF] at hm1
  have hSide0 : SideLoopInv ℓ Pt S idx hp_lhdr hp_lk lk ((lks4.take idx).map (linkV S.bs)) m_pre_lhdr 0 c1 := by
    obtain ⟨tail_slot, e_los, cells, hsLT, hTL⟩ := h.hTL
    refine ⟨by decide, by csym_reg hr1 [], by csym_reg hr1 [], bitRegs_sym_keep h.hB hr1,
      by rw [hm1]; upd_o; exact h.hsLH, by rw [hm1]; upd_o; exact h.hsLI, by rw [hm1, Function.update_self],
      hm1.symm ▸ vk_upd h.hk, by simp only [↓reduceIte]; exact ⟨outInv_sym_scr h.hI hq1 hr1 (fun z hz => by rw [hm1]; upd_o),
        tail_slot, e_los, cells, by rw [hm1]; upd_o; exact hsLT, tailListInv_transfer hTL (fun z _ _ => by rw [hm1]; upd_o) le_rfl⟩⟩
  refine sTB (linkSideLoop_detTB (ℓ := ℓ) (Pt := Pt) (S := S) hbSL lk ((lks4.take idx).map (linkV S.bs))
      m_pre_lhdr (by pm_omega) hlkEq hlkV hhd hhdr_ge (by dsimp only [hp_lk]; pm_omega) hfit_lk hB_lk)
    hSide0 fun c2 ⟨_, _, _, hB2, hsLH2, hsLI2, _, hk2, hbr2⟩ => ?_
  simp only [show ¬(2 = 0) by decide, show ¬(2 = 1) by decide, ↓reduceIte] at hbr2
  obtain ⟨hI2, tail_slot, e_los, cells, hsLT2, hTL2⟩ := hbr2
  have hsLI2' : c2.data.mem (sAt 28) = idx := hsLI2
  refine detTAt_csym_end hbPost (by csym_run_d oPost) (by csym_eval [hI2.hxF, hsLI2']; fits_o hw hfit_lk)
    (by csym_eval [hI2.hxF, hsLI2']; somega) fun c' hq' hr' hm' => ?_
  csym_eval [hI2.hxF, hsLI2'] at hm'
  have hsl19' : c2.data.mem (S.C.hp + 128 - 109) = ch.linkCnt := by rw [show S.C.hp + 128 - 109 = S.C.hp + 19 by pm_omega]; exact hI2.hlo (S.C.hp + 19) (by pm_omega)
  refine ⟨by pm_omega, by rw [hnext_hp]; exact outInv_sym_scr hI2 hq' hr' (fun z hz => by rw [hm']; upd_o),
    bitRegs_sym_keep hB2 hr', by csym_reg hr' [hI2.hxF, hsLI2'], by csym_reg hr' [hI2.hxF, sLnkIdx, hsLI2']; exact hsl19',
    by rw [hm']; upd_o; exact hsLH2, by rw [hm', Function.update_self], hm'.symm ▸ vk_upd hk2, tail_slot, e_los, cells,
    by rw [hm']; upd_o; exact hsLT2,
    by rw [hnext_hp, htake_succ, List.map_append, List.map_singleton]; exact tailListInv_transfer hTL2 (fun z _ _ => by rw [hm']; upd_o) le_rfl⟩

theorem chSpineInit_detTAt {oS hp2 hp_c1 hp_c2 hp_c3 hp_sp : Nat} (hbS : BlockAt p oS (chSpine1 +++ chSpine2))
    (ch : FlatChain) (cP : RAMCfg numRegs) (hsl19 : S.C.m_in (S.C.hp + 19) = ch.linkCnt)
    (hhd : S.C.hp + 256 ≤ S.C.hpDyn) (hcur : S.C.hpDyn + 5 ≤ hp2) (hle_2_sp : hp2 ≤ hp_sp)
    (hfit_sp : Fits w (hp_sp + 13)) (hB : hp_sp + 13 ≤ S.B0) (hIP : OI S.C hp_sp cP) (hBP : BitRegs w cP)
    (hs0P : cP.data.mem (sAt 13) = hp2) (hs1P : cP.data.mem (sAt 14) = hp_c1)
    (hs2P : cP.data.mem (sAt 15) = hp_c2) (hs4P : cP.data.mem (sAt 17) = hp_c3) :
    DA oS 77 cP (OuterLinksInv ℓ Pt S (hp_sp + 11) ch (chSpineMem cP.data.mem S.C.hpDyn hp_sp hp2 hp_c1 hp_c2 hp_c3 (cP.data.regs u2)) 0) 77 S.B0 := by
  have hw := S.hw; obtain ⟨hb1, hb2⟩ := blkL (oB := oS + 45) hbS rfl
  let mSp := chSpineMem cP.data.mem S.C.hpDyn hp_sp hp2 hp_c1 hp_c2 hp_c3 (cP.data.regs u2)
  refine detTAt_csym_sep [(xF, regHp)] 45 hb1 (by csym_run_d chSpine1) (sepBases_one (by rw [hIP.hxF, hIP.hhp]; pm_omega))
    (by csym_eval [hIP.hhp, hIP.hxF]; fits_o hw hfit_sp) (by csym_eval [hIP.hhp, hIP.hxF]; somega) fun c1 hq1 hr1 hm1 => ?_
  csym_eval [hIP.hhp, hIP.hxF, sTmp0, sTmp1, sTmp2, sTmp4, hs0P, hs1P, hs2P, hs4P] at hm1
  have hu3_1 : c1.data.regs u3 = hp_sp := by csym_reg hr1 [hIP.hhp]
  have hhp_1 : c1.data.regs regHp = hp_sp + 11 := by csym_reg hr1 [hIP.hhp]
  have hxF_1 := rk hr1 xF hIP.hxF
  have hsR_1 : c1.data.mem (sAt 31) = S.C.hpDyn := by rw [hm1]; upd_o; exact hIP.hsR
  have hsl19_1 : c1.data.mem (S.C.hp + 128 - 109) = ch.linkCnt := by
    rw [show S.C.hp + 128 - 109 = S.C.hp + 19 by pm_omega, hm1]; upd_o; exact (hIP.hlo _ (by pm_omega)).trans hsl19
  refine detTAt_csym_sep_end [(xF, regHp)] hb2 (by csym_run_d chSpine2) (sepBases_one (by rw [hxF_1, hhp_1]; pm_omega))
    (by csym_eval [hxF_1, hu3_1, hhp_1, hsR_1]; fits_o hw hfit_sp) (by csym_eval [hxF_1, hu3_1, hhp_1, hsR_1]; somega) fun c2 hq2 hr2 hm2 => ?_
  csym_eval [hxF_1, hu3_1, hhp_1, hsR_1] at hm2
  have hkeep : V1Keep S.C.hp (hp_sp + 11) mkCh mSp c2.data.mem :=
    vk_of_ne3 (s1 := 26) (s2 := 27) (s3 := 28) (h := fun z hz h26 h27 h28 => by
      rw [hm2, hm1]; dsimp only [mSp, chSpineMem]
      by_cases h5 : z = hp_sp + 5
      · subst h5; upd_o
      by_cases h4 : z = S.C.hpDyn + 4
      · subst h4; upd_o
      upd_o)
  have hlo2 : ∀ z, z < hp_sp → (z < S.C.hp + 128 ∨ S.C.hp + 128 + 31 ≤ z) → z ≠ S.C.hpDyn + 4 → c2.data.mem z = cP.data.mem z :=
    fun z hz hout hne => (vk_ne hkeep (by pm_omega) hout).trans (chSpineMem_below hz hne)
  refine ⟨Nat.zero_le _, ⟨hq2.trans (hq1.trans hIP.hq), rk hr2 regFp (rk hr1 regFp hIP.hfp),
      by simp only [List.take_zero, linksHeapSum, Nat.add_zero]; csym_reg hr2 [hhp_1], rk hr2 xF hxF_1,
      hhd, by simp only [List.take_zero, linksHeapSum, Nat.add_zero]; pm_omega,
      (hlo2 _ (by somega) (by somega) (by somega)).trans hIP.hsR, (hlo2 _ (by pm_omega) (by pm_omega) (by pm_omega)).trans hIP.hm0,
      (hlo2 _ (by pm_omega) (by pm_omega) (by pm_omega)).trans hIP.hm2, fun z hz => (hlo2 z (by pm_omega) (by pm_omega) (by pm_omega)).trans (hIP.hlo z hz),
      fun z hz1 hz2 => (hlo2 z (by pm_omega) (by pm_omega) (by pm_omega)).trans (hIP.hch z hz1 hz2)⟩,
    bitRegs_sym_keep (bitRegs_sym_keep hBP hr1) hr2, by csym_reg hr2 [],
    by csym_reg hr2 [hxF_1, hu3_1, hhp_1, hsR_1]; upd_o; exact hsl19_1,
    by rw [hm2]; upd_o, by rw [hm2, Function.update_self], hkeep, hp_sp + 12, [], [], by rw [hm2]; upd_o,
    by simp only [List.take_zero, List.map_nil, linksHeapSum, Nat.add_zero]
       exact tailListInv_init_at _ _ (by pm_omega) (by rw [hm2]; upd_o) (by rw [hm2]; upd_o)⟩

theorem buildOptCh_detTB (o hp2 : Nat) (hb : BlockAt p o (buildOptChCode w o)) (ch : FlatChain)
    (hchV : ch.Valid S.bs.length) (hchEq : ch = (slotsToFlat (fun k => S.C.m_in (S.C.hp + k)) [] [] []).ch)
    (hfh : Fits w (hp2 + 195000)) (hB : hp2 + 195000 ≤ S.B0) :
    let hp3 := hp2 + if ch.present = 1 then
      4 + ((9 * min ch.nextRoot.len 64) / w + 2) + 2 + (if ch.cpPresent = 1 then 7 else 0) + 13 + linksHeapSum w ch.links4 else 0
    DB o 799 (OI S.C hp2)
      (fun c c' => OI S.C hp3 c' ∧ hp2 ≤ hp3 ∧ hp3 ≤ hp2 + 195000 ∧
        AgreeOn (S.C.hpDyn + 5) hp2 c.data.mem c'.data.mem ∧
        c'.data.mem (S.C.hpDyn + 1) = c.data.mem (S.C.hpDyn + 1) ∧
        c'.data.mem (S.C.hpDyn + 3) = c.data.mem (S.C.hpDyn + 3) ∧
        R ℓ Pt w (S.C.hpDyn + 5) hp3 c'.data.mem (.opt spqrChainT) (ch.toOptChainV S.bs) (c'.data.mem (S.C.hpDyn + 4))) 9465000 := by
  intro hp3; have hw := S.hw; have ⟨hpres01, hdir_lt, hcur_lt, hnrV, hsnd_lt, hcp01, hcpV, hcnt_le, _, _, _, _⟩ := hchV
  have hdiv64 : (9 * min ch.nextRoot.len 64) / w ≤ 9 := by have := Nat.div_le_div (show 9 * min ch.nextRoot.len 64 ≤ 576 by pm_omega) hw (by decide : 64 ≠ 0); pm_omega
  have hlks_len : ch.links4.length ≤ 4 := by unfold FlatChain.links4; simp
  have hsum_le : linksHeapSum w ch.links4 ≤ 4 * 48600 := by have := linksHeapSum_le ch.links4 hw; pm_omega
  have hhp3_bound : hp3 ≤ hp2 + 195000 := by dsimp only [hp3]; generalize (9 * min ch.nextRoot.len 64) / w = q at hdiv64 ⊢; split_ifs <;> pm_omega
  obtain ⟨hbPre, hbIte⟩ := blkL (oB := o + 15) (hb : BlockAt p o _) rfl
  refine detTAt_intro fun c0 hI0 => ?_; have hhd := hI0.hhd; have hcur := hI0.hcur
  refine sTB (initPresCheck_detTB (spec := spec) (M := M) (pres := ch.present) S.C hbPre hw (by decide) (by rw [hchEq]; rfl)
      (fits_mono hfh (by pm_omega)) (by pm_omega)) hI0 fun _ ⟨hI1, hB1, hm1, hxA1, hu1_1⟩ => ?_
  rcases (show ch.present = 0 ∨ ch.present = 1 by pm_omega) with hcp0 | hcp1
  · refine detTAt_ite_true1 hbIte (by simp only [condHolds, hxA1, hu1_1, hcp0]; decide) (fun hbT => ?_) (hL := by sp_len)
    sp_len at hbT ⊢
    rw [show hp3 = hp2 by simp [hp3, hcp0], show ch.toOptChainV (ℓ := ℓ) (Pt := Pt) S.bs = none by simp [FlatChain.toOptChainV, hcp0]]
    exact sTe (writeResNone_detT (spec := spec) (M := M) S.C u2 u1 hbT hw (Or.inr (Or.inr rfl)) (Or.inr ⟨rfl, rfl⟩)
        (fits_mono hfh (by pm_omega)) (by pm_omega)) (outInv_goto _ _ hI1) fun _ ⟨hI2, h0, hupd⟩ =>
      ⟨hI2, le_rfl, by pm_omega, fun z hz1 _ => (hupd z (by pm_omega)).trans (by rw [goto, hm1]),
       (hupd _ (by pm_omega)).trans (by rw [goto, hm1]), (hupd _ (by pm_omega)).trans (by rw [goto, hm1]), h0⟩
  · let hp_c1 := hp2 + 2; let hp_c2 := hp_c1 + 2; let hp_c3 := hp_c2 + (9 * min ch.nextRoot.len 64) / w + 2
    let hp_c4 := hp_c3 + 2; let hp_sp := hp_c4 + if ch.cpPresent = 1 then 7 else 0; let hp_lhdr := hp_sp + 11
    have hord : hp2 + 2 = hp_c1 ∧ hp_c1 + 2 = hp_c2 ∧ hp_c2 + 2 ≤ hp_c3 ∧ hp_c3 + 2 = hp_c4 ∧
        hp_c4 ≤ hp_sp ∧ hp_sp + 11 = hp_lhdr ∧ hp_lhdr + 2 + 4 * 48600 ≤ hp2 + 195000 := by
      dsimp only [hp_lhdr, hp_sp, hp_c4, hp_c3, hp_c2, hp_c1]; generalize (9 * min ch.nextRoot.len 64) / w = q at hdiv64 ⊢; split_ifs <;> pm_omega
    have hp3_eq : hp3 = hp_lhdr + 2 + linksHeapSum w ch.links4 := by
      simp only [hp3, hcp1, ↓reduceIte, hp_lhdr, hp_sp, hp_c4, hp_c3, hp_c2, hp_c1]; generalize (9 * min ch.nextRoot.len 64) / w = q; pm_omega
    let cpOptV : Option (spqrParamsT (ℓ := ℓ) (Pt := Pt)).denote := (if ch.cpPresent = 1 then some ch.cp.toPB else none).map spqrParamsToV
    have hopt_eq : ch.toOptChainV (ℓ := ℓ) (Pt := Pt) S.bs = some (BitVec.ofNat 32 ch.dir, (BitVec.ofNat 64 ch.curEpoch,
        (ch.links4.map (linkV S.bs), ((ch.nextRoot.bytes S.bs).take 64, (BitVec.ofNat 64 ch.sendEpoch, cpOptV))))) := by
      simp only [FlatChain.toOptChainV, hcp1, ↓reduceIte, spqrChainToV, cpOptV]
      rw [List.take_of_length_le (by rw [List.length_map]; exact hlks_len), List.map_map]; rfl
    refine detTAt_ite_false hbIte (by simp only [condHolds, hxA1, hu1_1, hcp1]; decide) (fun hbE => ?_) (hL := by sp_len)
    sp_len
    let chFin : List (RAMInstr numRegs) := ldScr sLnkHdr u1 +++ ldSlotLo 19 u2 +++ [.store u1 u2]
    obtain ⟨h0, hbFin⟩ := blkL (oB := o + 782) (by simpa only [chSpine1, chSpine2, chFin, List.append_assoc, List.cons_append, List.nil_append, (show o + 15 + 1 = o + 16 by pm_omega)] using hbE :
      BlockAt p (o + 16) ((((((((ldSlotLo 11 xA +++ allocWordBlobCode 32 +++ stScr sTmp0 u2) +++
        (ldSlotLo 12 xA +++ allocWordBlobCode 64 +++ stScr sTmp1 u2)) +++
        (ldSlotLo 13 xS +++ ldSlotLo 14 xE +++ allocClampedSliceCode 64 (o + 58) +++ stScr sTmp2 u2)) +++
        (ldSlotLo 15 xA +++ allocWordBlobCode 64 +++ stScr sTmp4 u2)) +++
        buildOptParamsCode 16 (o + 138)) +++ (chSpine1 +++ chSpine2)) +++ linksOuterLoop (o + 267)) +++ chFin))
    obtain ⟨h1, hbOL⟩ := blkL (oB := o + 267) h0; obtain ⟨h2, hbSp⟩ := blkL (oB := o + 190) h1
    obtain ⟨h3, hbPrm⟩ := blkL (oB := o + 138) h2; obtain ⟨h4, hbS⟩ := blkL (oB := o + 122) h3
    obtain ⟨h5, hbN⟩ := blkL (oB := o + 48) h4; obtain ⟨hbD, hbC⟩ := blkL (oB := o + 32) h5 rfl
    refine sTB (allocSlotWord_detTB (spec := spec) (M := M) (val := ch.dir) S.C hbD hw (by decide) (by decide) (by decide) (by rw [hchEq]; rfl)
        (fits_mono hfh (by pm_omega)) (by pm_omega)) ⟨outInv_goto _ _ hI1, bitRegs_goto _ _ hB1⟩ fun cD ⟨hID, hBD, hs0D, hmLD, hmVD, hkD⟩ =>
      sTB (allocSlotWord_detTB (spec := spec) (M := M) (val := ch.curEpoch) S.C hbC hw (by decide) (by decide) (by decide) (by rw [hchEq]; rfl)
        (fits_mono hfh (by pm_omega)) (by pm_omega)) ⟨hID, hBD⟩ fun cC ⟨hIC, hBC, hs1C, hmLC, hmVC, hkC⟩ => ?_
    have dN := allocSlotSlice_detTB (spec := spec) (M := M) (ℓ := ℓ) (Pt := Pt) (S := S) 13 14 64 sTmp2 (o + 48) hp_c2 hbN ch.nextRoot
      (by decide) (by decide) (by decide) (by decide) (by rw [hchEq]; rfl) (by rw [hchEq]; rfl) hnrV
      (fits_mono hfh (by change hp_c3 ≤ _; pm_omega)) (by change hp_c3 < _; pm_omega); dsimp only at dN
    refine sTB dN ⟨hIC, hBC⟩ fun cN ⟨hIN, hBN, hs2N, hkN, hRN⟩ =>
      sTB (allocSlotWord_detTB (spec := spec) (M := M) (val := ch.sendEpoch) S.C hbS hw (by decide) (by decide) (by decide) (by rw [hchEq]; rfl)
        (fits_mono hfh (by pm_omega)) (by pm_omega)) ⟨hIN, hBN⟩ fun cS ⟨hIS, hBS, hs4S, hmLS, hmVS, hkS⟩ => ?_
    have dP := buildOptParams_detTB (spec := spec) (M := M) ℓ Pt S.C 16 (o + 138) hp_c4 S.B0 hbPrm ch.cpPresent ch.cp hw
      (by decide) hcp01 hcpV (by rw [hchEq]; rfl) (by rw [hchEq]; rfl) (by rw [hchEq]; rfl) (fits_mono hfh (by pm_omega)) (by pm_omega); dsimp only at dP
    refine sTB dP ⟨hIS, hBS⟩ fun cP ⟨hIP, hBP, hkP, hRP⟩ => ?_
    have hkNP : V1Keep S.C.hp hp_c3 196608 cN.data.mem cP.data.mem := vk_trans hkS (vk_sub (m2 := 196608) hkP (by decide) (by pm_omega))
    have hkCP : V1Keep S.C.hp hp_c2 229376 cC.data.mem cP.data.mem := vk_trans hkN (vk_sub (m2 := 229376) hkNP (by decide) (by pm_omega))
    have hkDP : V1Keep S.C.hp hp_c1 245760 cD.data.mem cP.data.mem := vk_trans hkC (vk_sub (m2 := 245760) hkCP (by decide) (by pm_omega))
    have hk0P : V1Keep S.C.hp hp2 mkT5 c0.data.mem cP.data.mem := vk_trans (by simpa only [goto, hm1] using hkD) (vk_sub (m2 := mkT5) hkDP (by decide) (by pm_omega))
    have hfit_ol : Fits w (hp_lhdr + 2 + 4 * 48600) := fits_mono hfh (by pm_omega)
    refine detTAt_seq (la := 77) (tA := 77) (detTAt_mono (chSpineInit_detTAt (ℓ := ℓ) (Pt := Pt) (S := S) hbSp ch cP (by rw [hchEq]; rfl) hhd hcur (by pm_omega)
        (fits_mono hfh (by pm_omega)) (by pm_omega) hIP hBP (vks hkDP hs0D) (vks hkCP hs1C) (vks hkNP hs2N) (vks hkP hs4S)) (fun _ hO0 => ?_) rfl le_rfl le_rfl)
    refine sTB (linksOuterLoop_detTB (ℓ := ℓ) (Pt := Pt) (S := S) hbOL ch _ hchEq hchV hhd (by pm_omega) hfit_ol (by pm_omega))
      hO0 fun cL hOL => ?_
    let mSp := chSpineMem cP.data.mem S.C.hpDyn hp_sp hp2 hp_c1 hp_c2 hp_c3 (cP.data.regs u2)
    have hIL := hOL.hI; have hTLL := hOL.hTL
    rw [show ([ch.lk0, ch.lk1, ch.lk2, ch.lk3]).take ch.linkCnt = ch.links4 from rfl, ← hp3_eq] at hIL hTLL
    have hsLH_L : cL.data.mem (sAt 26) = hp_lhdr := hOL.hsLH
    have hsl19_L : cL.data.mem (S.C.hp + 128 - 109) = ch.linkCnt := by rw [show S.C.hp + 128 - 109 = S.C.hp + 19 by pm_omega]; exact (hIL.hlo (S.C.hp + 19) (by pm_omega)).trans (by rw [hchEq]; rfl)
    refine detTAt_csym_end hbFin (by csym_run_d chFin) (by csym_eval [hIL.hxF, sLnkHdr, hsLH_L]; fits_o hw hfit_ol)
      (by csym_eval [hIL.hxF, sLnkHdr, hsLH_L]; somega) (fun c' hq' hr' hm' => ?_) (hL := rfl) (ho := by clear * -; pm_omega) (hT := by clear * -; pm_omega)
    csym_eval [hIL.hxF, hsLH_L, hsl19_L] at hm'
    have hk_fin : ∀ z, z ≠ hp_lhdr → c'.data.mem z = cL.data.mem z := fun z hne => by rw [hm', Function.update_of_ne hne]
    have hvk_sp : V1Keep S.C.hp hp_lhdr mkCh mSp c'.data.mem := vk_trans hOL.hk (vk_of_lt (mask := mkCh) (fun z hz => hk_fin z (by pm_omega)))
    have h0P : ∀ z, z < hp2 → (z < S.C.hp + 128 ∨ S.C.hp + 159 ≤ z) → z ≠ S.C.hpDyn + 4 → c'.data.mem z = c0.data.mem z :=
      fun z hz hout hne => (vk_ne hvk_sp (by pm_omega) hout).trans ((chSpineMem_below (by pm_omega) hne).trans (vk_ne hk0P hz hout))
    obtain ⟨_, _, _, _, hTL_end⟩ := hTLL
    refine ⟨outInv_goto _ _ (outInv_sym_upd hIL hq' hr' (fun z hz => hk_fin z (by dscr at *; rcases hz with h | h | ⟨h1, h2⟩ | h | h <;> pm_omega))),
      by pm_omega, hhp3_bound, fun z hz1 hz2 => h0P z hz2 (by pm_omega) (by pm_omega), h0P _ (by pm_omega) (by pm_omega) (by pm_omega), h0P _ (by pm_omega) (by pm_omega) (by pm_omega), ?_⟩
    simp only [goto]; rw [hopt_eq, show c'.data.mem (S.C.hpDyn + 4) = hp_sp from (vk_ne hvk_sp (by pm_omega) (by pm_omega)).trans (by dsimp only [mSp, chSpineMem]; upd_o)]
    have up := fun {t : Ty (atomicSig ℓ Pt)} {v : t.denote} {pt : Nat} (hR : R ℓ Pt w hp2 hp_sp cP.data.mem t v pt) =>
      repr_lift hcur (by pm_omega : hp_sp ≤ hp3) (fun z hz1 hz2 => (vk_ne hvk_sp (by pm_omega) (by pm_omega)).trans (chSpineMem_below hz2 (by pm_omega))) t v pt hR
    have hlen_lks : (ch.links4.map (@linkV ℓ Pt S.bs)).length = ch.linkCnt := by rw [List.length_map]; unfold FlatChain.links4; simp [Nat.min_eq_left hcnt_le]
    have hRL' := Repr_mono_hb (by pm_omega : S.C.hpDyn + 5 ≤ hp_lhdr) (.list spqrEpochLinkT) _ hp_lhdr
      (tailListInv_finish hTL_end (by rw [hlen_lks]; exact fits_64 hw (by pm_omega)) (by rw [hm', Function.update_self, hlen_lks]) hk_fin)
    exact repr_opt_spine6 (base := hp_sp)
      (up (repr_transfer (by pm_omega) (vk_agree hkDP (by pm_omega) le_rfl) U32 _ hp2 (u32_repr hw cD.data.mem hp2 hp_c1 hp2 _ (by pm_omega) le_rfl (by pm_omega) hmLD (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdir_lt]; exact hmVD))))
      (up (repr_transfer (by pm_omega) (vk_agree hkCP (by pm_omega) le_rfl) U64 _ hp_c1 (u64_repr hw cC.data.mem hp2 hp_c2 hp_c1 _ (by pm_omega) (by pm_omega) (by pm_omega) hmLC (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur_lt]; exact hmVC))))
      hRL' (up (repr_lift (by pm_omega) (by pm_omega) (vk_agree hkNP (by pm_omega) le_rfl) (B 32) _ hp_c2 hRN))
      (up (repr_transfer (by pm_omega) (vk_agree hkP (by pm_omega) le_rfl) U64 _ hp_c3 (u64_repr hw cS.data.mem hp2 hp_c4 hp_c3 _ (by pm_omega) (by pm_omega) (by pm_omega) hmLS (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsnd_lt]; exact hmVS))))
      (up (Repr_mono_hb (by pm_omega) (.opt spqrParamsT) _ _ hRP)) (by pm_omega) (by pm_omega) (by pm_omega)
      fun k hk => by dsimp only [hp_lhdr]; exact (vk_ne hvk_sp (by pm_omega) (by pm_omega)).trans (chSpineMem_at (hpDyn := S.C.hpDyn) (hp_sp := hp_sp) (by pm_omega) hk)

end WithSC

/-! ### 4c. Top-level `rSpqrOk = 1` specification (`spqrSplitOut_some_detTB`) -/

public theorem spqrSplitOut_some_detTB (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (rHpBase : Fin numRegs) (dst oOut hb0 fp hp hpDyn x q0 B0 : Nat) (m0 : Nat → Nat)
    (bs : Bytes) (st : FlatPqState) (hw : 64 ≤ w)
    (hb : BlockAt p oOut (spqrSplitOut rHpBase w dst oOut))
    (hhd : hp + 256 ≤ hpDyn) (hdst_hb0 : fp + dst < hb0) (hhb0 : hb0 ≤ hp)
    (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs)) (hstV : st.Valid bs.length)
    (hfBs : Fits w (9 * bs.length + 1)) (hfDst : Fits w (fp + dst))
    (hfHp : Fits w (hpDyn + spqrOutBound st)) (hB : hpDyn + spqrOutBound st ≤ B0) :
    DetTB (spec := spec) w M p oOut spqrSplitOutLen
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hpDyn ∧
        c.data.regs rSpqrOk = 1 ∧ c.data.regs rHpBase = hp ∧
        (∀ a, a < hp → a ≠ fp + dst → c.data.mem a = m0 a) ∧ FlatSpqrSlots c.data.mem hp hpDyn x st)
      (fun _ c' => c'.queries = q0 ∧ c'.data.regs regFp = fp ∧ hpDyn ≤ c'.data.regs regHp ∧
        c'.data.regs regHp ≤ hpDyn + spqrOutBound st ∧
        (∀ a, a < hp → a ≠ fp + dst → c'.data.mem a = m0 a) ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hb0 (c'.data.regs regHp)
          c'.data.mem (.opt spqrStatePartsT) (some (st.toParts bs)) (c'.data.mem (fp + dst)))
      (spqrOutBound st) (fun _ => B0) := by
  have _ := hfDst; obtain ⟨hvnV, hchV, hv1V⟩ := hstV
  obtain ⟨hbPre, hbIte⟩ := blkL (oB := oOut + 2) (hb : BlockAt p oOut _) rfl
  refine detTAt_intro fun c0 ⟨hq0, hfp0, hhp0, hok0, hbase0, hlow0, hs0, encPtsRev, encPolysRev, decPtsRev, hstEq, hSCPts, hSCPol, hSCDec⟩ => ?_
  have hvnEq : st.vn = (slotsToFlat (fun k => c0.data.mem (hp + k)) [] [] []).vn := by rw [← hstEq]; rfl
  have hchEq : st.ch = (slotsToFlat (fun k => c0.data.mem (hp + k)) [] [] []).ch := by rw [← hstEq]; rfl
  have hv1Eq : st.v1 = (slotsToFlat (fun k => c0.data.mem (hp + k)) encPtsRev encPolysRev decPtsRev).v1 := congrArg FlatPqState.v1 hstEq.symm
  let S : SC w := ⟨⟨fp, hp, hpDyn, q0, c0.data.mem⟩, hb0, dst, x, B0, m0, bs, hw, ⟨hdst_hb0, hlow0, hBlob, hs0, hfBs⟩⟩
  have hV1S : V1Slots c0.data.mem hp st.v1 := by
    rw [hv1Eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  let hp1 := v1HeapEnd w hpDyn bs st.v1; obtain ⟨hhp1_lo, hhp1_hi⟩ := v1HeapEnd_bounds hpDyn bs st.v1 hw
  have hOutEq : 17 * (st.v1.encPts.length + st.v1.encPolys.length + st.v1.decPts.length) +
      (st.v1.encPts.map SliceRef.len).sum + (st.v1.encPolys.map SliceRef.len).sum +
      (st.v1.decPts.map SliceRef.len).sum + 14000000 = spqrOutBound st := rfl
  unfold spqrSplitOutLen
  refine detTAt_csym_ns 2 hbPre (by csym_run) (by csym_eval []; exact fits_64 hw (by decide))
    (by csym_eval []) (fun c_pre hq_p0 hr_p hm_p => ?_) (hT := by clear * - hOutEq; pm_omega)
  have hok_p := rk hr_p rSpqrOk hok0; have hu4_p : c_pre.data.regs u4 = 1 := by csym_reg hr_p []
  refine detTAt_ite_true1 hbIte (by simp only [condHolds, hok_p, hu4_p]; decide) (fun hbSome => ?_)
    (hL := by sp_len) (hT1 := by clear * - hOutEq; pm_omega)
  sp_len at hbSome ⊢
  obtain ⟨h0, hbFin⟩ := blkL (oB := oOut + 2565) (by simpa only [spqrOutSome, (show oOut + 2 + 4 + 2 = oOut + 8 by pm_omega),
      (show oOut + 8 + 16 = oOut + 24 by pm_omega), (show oOut + 8 + 1539 = oOut + 1547 by pm_omega), (show oOut + 8 + 1758 = oOut + 1766 by pm_omega)] using hbSome :
    BlockAt p (oOut + 8) (((initSomeCode +++ buildOptV1Code w (oOut + 24)) +++ buildOptVnCode w (oOut + 1547)) +++
      buildOptChCode w (oOut + 1766) +++ finishOutCode dst))
  obtain ⟨h1, hbCh⟩ := blkL (oB := oOut + 1766) h0; obtain ⟨h2, hbVn⟩ := blkL (oB := oOut + 1547) h1
  obtain ⟨hbInit, hbV1⟩ := blkL (oB := oOut + 24) h2 rfl
  refine sT (initSome_detT (spec := spec) (M := M) S.C hbInit hw hhd
      (fits_mono hfHp (by dsimp only [S]; clear * - hOutEq; pm_omega)) (by dsimp only [S]; clear * - hOutEq hB; pm_omega))
    ⟨hq_p0.trans hq0, rk hr_p regFp hfp0, rk hr_p regHp hhp0, by csym_reg hr_p [hbase0]; rfl, hm_p⟩
    (fun _ hI1 => ?_) (hL := by clear * -; pm_omega) (hT := by clear * - hOutEq; pm_omega)
  have hV1Le : hpDyn + 3 * (st.v1.encPts.length + st.v1.encPolys.length + st.v1.decPts.length) + 9010 ≤ hpDyn + spqrOutBound st := by clear * - hOutEq; pm_omega
  have dV1 := buildOptV1_detTB (spec := spec) (M := M) ℓ Pt (oOut + 24) hbV1 bs st.v1
    encPtsRev encPolysRev decPtsRev hb0 fp dst hp hpDyn x q0 B0 m0 c0.data.mem hw hhd S.hEnv hv1V
    hV1S (by rw [hv1Eq]; rfl) (by rw [hv1Eq]; rfl) (by rw [hv1Eq]; rfl) hSCPts hSCPol hSCDec
    (fits_mono hfHp hV1Le) (le_trans hV1Le hB); dsimp only at dV1
  refine sTB dV1 hI1 (fun _ ⟨hI2, hRV1⟩ => ?_) (hL := by clear * -; pm_omega) (hT := by clear * - hOutEq; pm_omega)
  have hVnLe : hp1 + 30 ≤ hpDyn + spqrOutBound st := by clear * - hhp1_hi hOutEq; pm_omega
  have dVn := buildOptVn_detTB (spec := spec) (M := M) (ℓ := ℓ) (Pt := Pt) (S := S) (oOut + 1547) hp1 hbVn st.vn hvnV hvnEq
    (fits_mono hfHp hVnLe) (le_trans hVnLe hB); dsimp only at dVn
  refine sTB dVn hI2 (fun _ ⟨hI3, hle12, hhi12, hag12, hd1_2, hRVn⟩ => ?_) (hL := by clear * -; pm_omega) (hT := by clear * - hOutEq; pm_omega)
  let hp2 := hp1 + if st.vn.present = 1 then ((9 * min st.vn.auth.len 64) / w + 2) + 4 + (if st.vn.cpPresent = 1 then 7 else 0) + 7 else 0
  have hChLe : hp2 + 195000 ≤ hpDyn + spqrOutBound st := by clear * - hhp1_hi hhi12 hOutEq; exact le_trans (Nat.add_le_add_right hhi12 195000) (by pm_omega)
  have dCh := buildOptCh_detTB (spec := spec) (M := M) (ℓ := ℓ) (Pt := Pt) (S := S) (oOut + 1766) hp2 hbCh st.ch hchV hchEq
    (fits_mono hfHp hChLe) (le_trans hChLe hB); dsimp only at dCh
  refine sTB dCh hI3 (fun _ ⟨hI4, hle23, hhi23, hag23, hd1_3, hd3_3, hRCh⟩ => ?_) (hL := by clear * -; pm_omega) (hT := by clear * - hOutEq; pm_omega)
  exact sTe (finishOut_detT (ℓ := ℓ) (Pt := Pt) (S := S) hbFin
      (st.v1.toOptBytes bs) ((st.vn.toOptPB bs).map spqrVnToV) (st.ch.toOptChainV bs)
      hhb0 (lt_of_lt_of_le hdst_hb0 hhb0) (fits_mono hfHp (by dsimp only [S]; clear * - hOutEq; pm_omega))
      (by dsimp only [S]; clear * - hOutEq hB; pm_omega))
    ⟨hI4, hd1_3.symm ▸ repr_transfer hle23 hag23 (.opt (B 32)) _ _ (hd1_2.symm ▸ repr_transfer hle12 hag12 (.opt (B 32)) _ _ hRV1),
     hd3_3.symm ▸ repr_transfer hle23 hag23 (.opt spqrVnT) _ _ hRVn, hRCh⟩
    (fun _ ⟨hq5, hfp5, hhp5, hlow5, hR5⟩ => ⟨hq5, hfp5,
      by rw [hhp5]; exact le_trans (by change hpDyn + 5 ≤ hp1 at hhp1_lo; pm_omega) (le_trans hle12 hle23),
      by rw [hhp5]; exact le_trans (le_trans hhi23 (Nat.add_le_add_right hhi12 195000)) (by clear * - hhp1_hi hOutEq; pm_omega),
      hlow5, hR5⟩) (hL := by clear * -; pm_omega) (hT := by clear * - hOutEq; pm_omega)

end Det

end Computational.Proofs.WordRAM.Compile.Templates.SpqrStateSplitOut
