/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.SpqrSplitTypes -- proof-setup: allow-public-import
meta import Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble
meta import Lean
public import Computational.Proofs.WordRAM.Compile.Templates.SignalMsgOut -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecord -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineSpqrStateJoin -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec
import Computational.Proofs.WordRAM.Compile.AutoCodec.Micro

/-!
# Stage 1 (`buildOptV1_detTB`) & Shared V1 Code/Det Engine for `Templates/SpqrStateSplitOut`

Untrusted. Defines the Stage 1 (`buildOptV1Code`) Word-RAM blocks for
`Computational.Proofs.WordRAM.Compile.Templates.SpqrStateSplitOut` and proves `buildOptV1_detTB`
via the composable `DetTAt` / `DetTB` engine (`SpqrAssemble`).
-/

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesSpqrOutV1

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond Fits
  wordsFor unpackWords)
open _root_.ReductionDsl (Sig Ty atomicSig B)
open _root_.CryptoVerification.E2E (Bytes)
open _root_.CryptoVerification.LibsignalSpqrV1.Proto (WireType encodeVarint encodeKey
  encodeUint32Field encodeUint64Field encodeBoolField encodeBytesUncond encodeBytesField
  encodeRepeatedBytes encodeMessage)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_cons execs_nil
  execs_queries AgreeOn)
open Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4 (maxFields)
open Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec (SymState SymRegs SymMem
  SymExpr SafeAllObls TouchAllObls)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (InstrTouchedBelow InstrsTouchedBelow)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (and_two_pow_sub_one shift_one_lt
  shift_mask_full shift_mask_full_lt)
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (sb memW memW_other sb_memW_lt
  sb_memW_field memW_inv unpackWords_eq_iff_sb testBit_false_of_lt_pow)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF
  u1 u2 u3 u4 u5 wrCode copyLoop copyLoop_length copyLoop_detBT4)
open Computational.Proofs.WordRAM.Compile.Templates.BlobCopy (fl fl_nil fl_cons fl_append
  fl_length fl_take fl_drop encode_eq_fl enc8_length wordsFor_eq)
open Computational.Proofs.WordRAM.Compile.Templates.BytesOps (enc_len enc_gD_fl enc_gD_last
  sb_blob_fl gD_take gD_drop)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (div_lt_wordsFor)
open Computational.Proofs.WordRAM.Compile.Templates.Varint (vbyte vbyte_succ frame_lt
  frame_testBit_zero frame_testBit_succ)
open Computational.Proofs.WordRAM.Compile.Templates.WrapPreKey (VSpec)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (iteCode iteCode_length
  fits_64 DetTAt DetT DetTB detT_straight_mk detTAt_intro detTAt_done detTAt_step
  detTAt_step_detBT4Ex_end detTAt_br_skip_true detTAt_br_skip_false detTAt_ite_cases
  detTAt_while detTAt_for detTAt_for_fixed symExecC csym_reg_keep detTAt_csym
  detTAt_csym_end detTAt_csym_ns detTAt_csym_ns_end detT_csym_mk upd_add_ne upd_add_ne0 sTB
  sTBe sT sTe)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrStateJoin (leb leb_facts leb_len_u64
  leb_len_mod64 encU64Field encBytesUncond encBytesField encSubMsg)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateJoin (encodeVarint_eq_leb)
open Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecord (wrK_detT lebLen
  leb_lt128 leb_ge128 lebLen_pos lebLenCode lebLen_detT)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrSplitTypes (SliceRef v1EncTag
  v1DecTag FlatV1 SliceChain)
open Computational.Proofs.WordRAM.Compile.AutoCodec.Micro (blkSplit loopParts)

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

/-! ## 1. Public V1 code blocks, invariants, and shared helpers for `SpqrStateSplitOut` -/

public section

theorem sliceRef_bytes_length {s : SliceRef} {bs : Bytes} (hs : s.Valid bs.length) :
    (s.bytes bs).length = s.len := by
  unfold SliceRef.bytes SliceRef.Valid at *
  rw [List.length_take, List.length_drop]
  pm_omega

theorem sliceRef_bytes_take {s : SliceRef} (bs : Bytes) (K : Nat) :
    (s.bytes bs).take K = (bs.drop s.pos).take (min s.len K) := by
  unfold SliceRef.bytes
  rw [List.take_take, Nat.min_comm]

theorem div_le_pred_div_succ {w n : Nat} (hw0 : 0 < w) (hn : 0 < n) :
    n / w ≤ (n - 1) / w + 1 := by
  by_contra hgt
  have hmul := Nat.mul_le_mul_left w (show (n - 1) / w + 2 ≤ n / w by pm_omega)
  have := Nat.div_add_mod n w
  have := Nat.div_add_mod (n - 1) w
  have := Nat.mod_lt (n - 1) hw0
  rw [Nat.mul_add, Nat.mul_two] at hmul
  pm_omega

@[expose] def v1HeapEnd (w hpDyn : Nat) (bs : Bytes) (v1 : FlatV1) : Nat :=
  if v1.outerPresent = 0 then hpDyn + 5
  else if v1.varTag = 0 then hpDyn + 8
  else
    let hp_rev := hpDyn + 5 + 3 * (v1.encPts.length + v1.encPolys.length + v1.decPts.length)
    hp_rev + (9 * ((v1.encodeRawBytes bs).take 64000).length) / w + 3

theorem v1HeapEnd_bounds {w : Nat} (hpDyn : Nat) (bs : Bytes) (v1 : FlatV1) (hw : 64 ≤ w) :
    hpDyn + 5 ≤ v1HeapEnd w hpDyn bs v1 ∧
    v1HeapEnd w hpDyn bs v1 ≤
      hpDyn + 3 * (v1.encPts.length + v1.encPolys.length + v1.decPts.length) + 9008 := by
  unfold v1HeapEnd
  split_ifs <;> try pm_omega
  dsimp only
  have hk := List.length_take_le 64000 (v1.encodeRawBytes bs)
  have hdiv := Nat.div_le_div (show 9 * ((v1.encodeRawBytes bs).take 64000).length ≤ 576000 by pm_omega)
    hw (by decide : 64 ≠ 0)
  generalize (9 * ((v1.encodeRawBytes bs).take 64000).length) / w = q at hdiv ⊢
  pm_omega

section CodeV1
abbrev sRem    : Nat := 0
abbrev sCur    : Nat := 1
abbrev sPtsFwd : Nat := 2
abbrev sPolFwd : Nat := 3
abbrev sDecFwd : Nat := 4
abbrev sPtsSum : Nat := 5
abbrev sPolSum : Nat := 6
abbrev sDecSum : Nat := 7
abbrev sAuthL  : Nat := 8
abbrev sUcL    : Nat := 9
abbrev sEncL   : Nat := 10
abbrev sDecL   : Nat := 11
abbrev sChkL   : Nat := 12
abbrev sTmp0   : Nat := 13
abbrev sTmp1   : Nat := 14
abbrev sTmp2   : Nat := 15
abbrev sTmp3   : Nat := 16
abbrev sTmp4   : Nat := 17
abbrev sDirPtr : Nat := 18
abbrev sDirCtr : Nat := 19
abbrev sDirNxt : Nat := 20
abbrev sEntHdr : Nat := 21
abbrev sEntTl  : Nat := 22
abbrev sEntCnt : Nat := 23
abbrev sEntRem : Nat := 24
abbrev sCurPos : Nat := 25
abbrev sLnkHdr : Nat := 26
abbrev sLnkTl  : Nat := 27
abbrev sLnkIdx : Nat := 28
abbrev sSide   : Nat := 29
abbrev sSndOpt : Nat := 30
abbrev sRes    : Nat := 31

@[expose] def v1CapBytes : Nat := 64000
@[expose] def ldScr (s : Nat) (d : Fin numRegs) : List (RAMInstr numRegs) := [.const u5 s, .bin .add u5 xF u5, .load d u5]
@[expose] def stScr (s : Nat) (src : Fin numRegs) : List (RAMInstr numRegs) := [.const u5 s, .bin .add u5 xF u5, .store u5 src]
@[expose] def ldSlotHi (k : Nat) (d : Fin numRegs) : List (RAMInstr numRegs) := [.const u5 (128 - k), .bin .sub u5 xF u5, .load d u5]
@[expose] def ldSlotLo (k : Nat) (d : Fin numRegs) : List (RAMInstr numRegs) := [.const u5 64, .bin .sub u5 xF u5, .const u4 (64 - k), .bin .sub u5 u5 u4, .load d u5]
@[expose] def mask64XACode : List (RAMInstr numRegs) := [.const u4 1, .const u3 63, .bin .shiftLeft u5 u4 u3, .bin .sub u3 u5 u4, .bin .add u3 u5 u3, .bin .and xA xA u3]
@[expose] def addMod64Code (o : Nat) : List (RAMInstr numRegs) :=
  [.const u4 1, .const u3 63, .bin .shiftLeft u5 u4 u3, .bin .sub u3 u5 u4, .bin .add u3 u5 u3, .bin .sub u2 u3 xA] +++
    iteCode (.lt u2 xS) [.bin .add xA xA xS] [.bin .sub u5 xS u2, .const u4 1, .bin .sub xA u5 u4] (o + 6)

@[expose] def revSlowInner (oI : Nat) : List (RAMInstr numRegs) := [.branch (.eq xS u4) (oI + 4), .bin .add xP xP u5, .bin .shiftRight xS xS xE, .jump oI]
@[expose] def revSlowCode (oS : Nat) : List (RAMInstr numRegs) :=
  [.const u1 63, .bin .shiftLeft u3 u5 u1, .bin .sub u1 u3 u5, .bin .add u1 u3 u1, .bin .and xS u2 u1, .const xE 7, .bin .shiftRight xS xS xE] +++ revSlowInner (oS + 7)
@[expose] def revNodeBody (oB : Nat) : List (RAMInstr numRegs) :=
  [.load u1 xA, .bin .add u3 xA u5, .load u2 u3, .bin .add u3 xA xW, .load xA u3,
   .store regHp u1, .bin .add u3 regHp u5, .store u3 u2, .bin .add u3 regHp xW, .store u3 xD,
   .copy xD regHp, .bin .add regHp regHp xMask, .bin .add xP xP u2, .bin .add xP xP xW, .branch (.lt u2 xB) (oB + 26)] +++
  revSlowCode (oB + 15)
@[expose] def revAndSumLoop (oL : Nat) : List (RAMInstr numRegs) := .branch (.eq xA u4) (oL + 28) :: (revNodeBody (oL + 1) +++ [.jump oL])
@[expose] def rev3Body (oB : Nat) : List (RAMInstr numRegs) :=
  ldScr sCur u2 +++ [.const u5 sTmp0, .bin .add u5 u5 u2, .bin .add u5 xF u5, .load xA u5,
   .const u4 0, .const u5 1, .const xW 2, .const xMask 3, .const xB 64, .bin .add xB xB xB, .const xD 0, .const xP 0] +++
  revAndSumLoop (oB + 15) +++ ldScr sCur u2 +++
  [.const u5 sPtsFwd, .bin .add u5 u5 u2, .bin .add u5 xF u5, .store u5 xD,
   .const u5 sPtsSum, .bin .add u5 u5 u2, .bin .add u5 xF u5, .store u5 xP, .const u4 1, .bin .add u2 u2 u4] +++
  stScr sCur u2 +++ [.const u4 3]
@[expose] def rev3Loop (oL : Nat) : List (RAMInstr numRegs) := .branch (.eq u2 u4) (oL + 62) :: (rev3Body (oL + 1) +++ [.jump oL])
@[expose] def revAll3Code (o : Nat) : List (RAMInstr numRegs) :=
  ldSlotHi 97 u1 +++ stScr sTmp0 u1 +++ ldSlotHi 98 u1 +++ stScr sTmp1 u1 +++ ldSlotHi 102 u1 +++ stScr sTmp2 u1 +++
  [.const u2 0] +++ stScr sCur u2 +++ [.const u4 3] +++ rev3Loop (o + 23)

@[expose] def u64FldLenCode (o : Nat) : List (RAMInstr numRegs) :=
  [.const u1 0] +++ iteCode (.eq xA u1) (lebLenCode (o + 2) +++ [.const u4 1, .bin .add u3 u3 u4]) [.const u3 0] (o + 1)
@[expose] def bytesFldLenCode (o : Nat) : List (RAMInstr numRegs) :=
  [.const u1 0] +++ iteCode (.eq xA u1) ([.copy xS xA] +++ mask64XACode +++ lebLenCode (o + 9) +++ [.const u4 1, .bin .add u3 u3 u4, .bin .add u3 u3 xS]) [.const u3 0] (o + 1)
@[expose] def add5BytesLenBody (oB : Nat) : List (RAMInstr numRegs) :=
  ldScr sCur u2 +++ [.bin .add u3 u2 u2, .const u4 42, .bin .sub u3 u4 u3, .bin .sub u5 xF u3, .load xA u5] +++
  bytesFldLenCode (oB + 8) +++ ldScr sCur u2 +++ [.const u4 2] +++
  iteCode (.lt u2 u4) (ldScr sUcL u1 +++ [.bin .add u1 u1 u3] +++ stScr sUcL u1) (ldScr sAuthL u1 +++ [.bin .add u1 u1 u3] +++ stScr sAuthL u1) (oB + 36) +++
  ldScr sCur u2 +++ [.const u4 1, .bin .add u2 u2 u4] +++ stScr sCur u2 +++ [.const u4 5]
@[expose] def add5BytesLenLoop (oL : Nat) : List (RAMInstr numRegs) := .branch (.eq u2 u4) (oL + 63) :: (add5BytesLenBody (oL + 1) +++ [.jump oL])
@[expose] def calcAuthAndUcLenCode (o : Nat) : List (RAMInstr numRegs) :=
  [.const u1 0] +++ stScr sAuthL u1 +++ ldSlotHi 83 xA +++ u64FldLenCode (o + 7) +++ stScr sUcL u3 +++
  [.const u2 0] +++ stScr sCur u2 +++ [.const u4 5] +++ add5BytesLenLoop (o + 31) +++
  ldSlotHi 84 xA +++ [.const u1 0] +++
  iteCode (.eq xA u1)
    (ldScr sAuthL xA +++ [.copy xS xA] +++ mask64XACode +++ lebLenCode (o + 109) +++
      [.const u4 1, .bin .add u3 u3 u4, .bin .add u3 u3 xS] +++ ldScr sUcL u1 +++ [.bin .add u1 u1 u3] +++ stScr sUcL u1)
    [] (o + 98)
@[expose] def calcEncDecLenCode (o : Nat) : List (RAMInstr numRegs) :=
  ldSlotHi 96 xA +++ u64FldLenCode (o + 3) +++ ldScr sPtsSum u1 +++ [.bin .add u3 u3 u1] +++
  ldScr sPolSum u1 +++ [.bin .add u3 u3 u1] +++ stScr sEncL u3 +++
  ldSlotHi 100 xA +++ u64FldLenCode (o + 33) +++ stScr sDecL u3 +++ ldSlotHi 101 xA +++ u64FldLenCode (o + 55) +++
  ldScr sDecL u1 +++ [.bin .add u3 u1 u3] +++ ldScr sDecSum u1 +++ [.bin .add u3 u3 u1] +++
  ldSlotHi 103 u1 +++ [.bin .add u1 u1 u1, .bin .add u3 u3 u1] +++ stScr sDecL u3
@[expose] def calcChkBody (oB : Nat) : List (RAMInstr numRegs) :=
  ldScr sCur u2 +++ [.const u5 sTmp0, .bin .add u5 u5 u2, .bin .add u5 xF u5, .load xA u5, .const u1 0] +++
  iteCode (.eq xA u1)
    (ldScr sCur u2 +++ [.const u5 sUcL, .bin .add u5 u5 u2, .bin .add u5 xF u5, .load xA u5] +++
     mask64XACode +++ [.copy xE xA] +++ lebLenCode (oB + 23) +++
     [.const u4 1, .bin .add xA u3 u4, .copy xS xE] +++ addMod64Code (oB + 36) +++
     [.copy xS xA] +++ ldScr sChkL xA +++ addMod64Code (oB + 52) +++ stScr sChkL xA)
    [] (oB + 8) +++
  ldScr sCur u2 +++ [.const u4 1, .bin .add u2 u2 u4] +++ stScr sCur u2 +++ [.const u4 3]
@[expose] def calcChkLoop (oL : Nat) : List (RAMInstr numRegs) := .branch (.eq u2 u4) (oL + 79) :: (calcChkBody (oL + 1) +++ [.jump oL])
@[expose] def calcChkLenCode (o : Nat) : List (RAMInstr numRegs) :=
  [.const u1 0] +++ stScr sChkL u1 +++ ldSlotHi 82 u1 +++ stScr sTmp0 u1 +++ ldSlotHi 95 u1 +++ stScr sTmp1 u1 +++
  ldSlotHi 99 u1 +++ stScr sTmp2 u1 +++ [.const u2 0] +++ stScr sCur u2 +++ [.const u4 3] +++ calcChkLoop (o + 27)

@[expose] def openV1OutCode (w : Nat) : List (RAMInstr numRegs) :=
  ldScr sRes u2 +++
  [.const u4 1, .bin .add u2 u2 u4, .store u2 regHp, .bin .add u3 regHp u4, .store regHp u3,
   .bin .add xD u3 u4, .const xP 0, .store xD xP, .const xW w,
   .bin .sub xMask xW u4, .bin .shiftLeft u2 u4 xMask, .bin .sub xMask u2 u4, .bin .add xMask u2 xMask,
   .const xB 9, .bin .shiftLeft xB u4 xB, .bin .sub xB xB u4,
   .const u1 64, .const u5 25, .bin .mul u1 u1 u5, .const u5 40, .bin .mul u1 u1 u5, .store xF u1]
@[expose] def closeBytesBlobCode : List (RAMInstr numRegs) :=
  [.const u4 1, .bin .sub u2 xD u4, .bin .add u3 xP u4, .store u2 u3, .bin .div u3 xP xW, .bin .add regHp xD u3, .bin .add regHp regHp u4]
@[expose] def emitCByteWriteArm : List (RAMInstr numRegs) :=
  [.const u4 1, .bin .sub u1 u1 u4, .store xF u1, .bin .add u3 xE xE, .bin .add u3 u3 u4] +++ wrCode +++ [.const u5 9, .bin .add xP xP u5]
@[expose] def emitCByteReg (o : Nat) : List (RAMInstr numRegs) := [.load u1 xF, .const u4 0] +++ iteCode (.eq u1 u4) emitCByteWriteArm [] (o + 2)
@[expose] def emitCLit (tagVal : Nat) (o : Nat) : List (RAMInstr numRegs) := [.const xE tagVal] +++ emitCByteReg (o + 1)
@[expose] def emitCVarStep : List (RAMInstr numRegs) :=
  [.const u1 64, .bin .add u1 u1 u1, .bin .mod xE xA u1, .bin .div xA xA u1,
   .const u5 1, .bin .sub u2 u5 xA, .bin .sub u2 u5 u2, .bin .mul u2 u2 u1, .bin .add xE xE u2, .copy xS xA]
@[expose] def emitCVarBody (oB : Nat) : List (RAMInstr numRegs) := emitCVarStep +++ emitCByteReg (oB + 10) +++ [.const u4 0]
@[expose] def emitCVarLoop (oL : Nat) : List (RAMInstr numRegs) := .branch (.eq xS u4) (oL + 38) :: (emitCVarBody (oL + 1) +++ [.jump oL])
@[expose] def emitCVar (o : Nat) : List (RAMInstr numRegs) := [.const xS 1, .const u4 0] +++ emitCVarLoop (o + 2)
@[expose] def emitCU64RegTag (o : Nat) : List (RAMInstr numRegs) :=
  [.const u1 0] +++ iteCode (.eq xA u1) (emitCByteReg (o + 2) +++ emitCVar (o + 27)) [] (o + 1)
@[expose] def emitCSubHdr (tagVal sLen : Nat) (o : Nat) : List (RAMInstr numRegs) :=
  emitCLit tagVal o +++ ldScr sLen xA +++ mask64XACode +++ emitCVar (o + 35)
@[expose] def emitCFramedPrep : List (RAMInstr numRegs) :=
  [.load u1 xF, .bin .sub u2 u1 xE, .bin .sub u3 u1 u2, .bin .sub u1 u1 u3, .store xF u1, .const u4 9, .bin .mul u3 u3 u4, .bin .add xE xS u3]
@[expose] def emitCFramedBytes (o : Nat) : List (RAMInstr numRegs) := emitCFramedPrep +++ copyLoop (o + 8)
@[expose] def emitCSliceUncond (o : Nat) : List (RAMInstr numRegs) :=
  emitCByteReg o +++ ldScr sTmp1 xA +++ mask64XACode +++ emitCVar (o + 34) +++
  ldSlotLo 0 xA +++ ldScr sTmp0 xS +++ [.const u4 9, .bin .mul xS xS u4] +++ ldScr sTmp1 xE +++ emitCFramedBytes (o + 87)
@[expose] def emitUc5BytesBody (oB : Nat) : List (RAMInstr numRegs) :=
  ldScr sCur u2 +++ [.bin .add u3 u2 u2, .const u4 43, .bin .sub u4 u4 u3, .bin .sub u5 xF u4, .load u1 u5, .const u4 1, .bin .add u5 u5 u4, .load xA u5] +++
  stScr sTmp0 u1 +++ stScr sTmp1 xA +++ [.const u1 0] +++
  iteCode (.eq xA u1)
    (ldScr sCur u2 +++ [.const u4 1, .bin .add u2 u4 u2, .const u4 8, .bin .mul xE u2 u4, .const u4 2, .bin .add xE xE u4] +++ emitCSliceUncond (oB + 28))
    [] (oB + 18) +++
  ldScr sCur u2 +++ [.const u4 1, .bin .add u2 u2 u4] +++ stScr sCur u2 +++ [.const u4 5]
@[expose] def emitUc5BytesLoop (oL : Nat) : List (RAMInstr numRegs) := .branch (.eq u2 u4) (oL + 173) :: (emitUc5BytesBody (oL + 1) +++ [.jump oL])
@[expose] def emitV1OuterHdr (o : Nat) : List (RAMInstr numRegs) :=
  ldSlotHi 81 u2 +++ [.const u4 8, .bin .mul xE u2 u4, .const u4 2, .bin .add xE xE u4] +++ emitCByteReg (o + 7) +++ ldScr sChkL xA +++ emitCVar (o + 35)
@[expose] def emitV1UcCode (o : Nat) : List (RAMInstr numRegs) :=
  ldSlotHi 82 xA +++ [.const u1 0] +++
  iteCode (.eq xA u1)
    (emitCSubHdr 0x0a sUcL (o + 5) +++ ldSlotHi 83 xA +++ [.const xE 0x08] +++ emitCU64RegTag (o + 84) +++
     ldSlotHi 84 xA +++ [.const u1 0] +++
     iteCode (.eq xA u1) (emitCSubHdr 0x12 sAuthL (o + 157) +++ [.const u2 0] +++ stScr sCur u2) ([.const u2 2] +++ stScr sCur u2) (o + 156) +++
     [.const u4 5] +++ emitUc5BytesLoop (o + 242))
    [] (o + 4)
@[expose] def repActiveProbe : List (RAMInstr numRegs) :=
  [.load u1 xF] +++ ldScr sCur u2 +++ [.const u4 1, .bin .sub u1 u4 u1, .bin .sub u1 u4 u1, .bin .sub u2 u4 u2, .bin .sub u2 u4 u2, .bin .mul u3 u1 u2, .const u4 0]
@[expose] def emitCRepBody (oB : Nat) : List (RAMInstr numRegs) :=
  ldScr sCur u2 +++ [.load u1 u2, .const u4 1, .bin .add u3 u2 u4, .load xA u3, .bin .add u3 u3 u4, .load u3 u3] +++
  stScr sCur u3 +++ stScr sTmp0 u1 +++ stScr sTmp1 xA +++ ldScr sTmp2 xE +++ emitCSliceUncond (oB + 21) +++ repActiveProbe
@[expose] def emitCRepLoop (oL : Nat) : List (RAMInstr numRegs) := .branch (.eq u3 u4) (oL + 167) :: (emitCRepBody (oL + 1) +++ [.jump oL])
@[expose] def emitCRepSlices (o : Nat) : List (RAMInstr numRegs) := stScr sCur xA +++ stScr sTmp2 xE +++ repActiveProbe +++ emitCRepLoop (o + 17)
@[expose] def loadDecKeyByte : List (RAMInstr numRegs) :=
  ldSlotHi 81 u1 +++
  [.const u2 3, .bin .sub u3 u1 u2, .bin .sub u4 u2 u1, .bin .add u3 u3 u4,
   .const u2 5, .bin .sub u4 u1 u2, .bin .sub u5 u2 u1, .bin .add u4 u4 u5, .bin .mul u3 u3 u4,
   .const u2 8, .bin .sub u4 u1 u2, .bin .sub u5 u2 u1, .bin .add u4 u4 u5, .bin .mul u3 u3 u4,
   .const u4 1, .bin .sub u3 u4 u3, .const u2 8, .bin .mul u3 u3 u2, .const xE 18, .bin .add xE xE u3]
@[expose] def emitPhaseScBody (oB : Nat) : List (RAMInstr numRegs) :=
  ldScr sTmp3 u2 +++ ldScr sSndOpt u3 +++ [.bin .sub u3 u3 u2, .bin .sub u5 xF u3, .load xA u5, .const u4 8, .bin .mul xE u2 u4, .bin .add xE xE u4] +++
  emitCU64RegTag (oB + 12) +++ ldScr sTmp3 u2 +++ [.const u4 1, .bin .add u2 u2 u4] +++ stScr sTmp3 u2 +++ ldScr sSide u4
@[expose] def emitPhaseScLoop (oL : Nat) : List (RAMInstr numRegs) := .branch (.eq u2 u4) (oL + 93) :: (emitPhaseScBody (oL + 1) +++ [.jump oL])
@[expose] def emitPhaseRepBody (oB : Nat) : List (RAMInstr numRegs) :=
  ldScr sTmp3 u2 +++ [.const u5 sPtsFwd, .bin .add u5 u5 u2, .bin .add u5 xF u5, .load xA u5,
   .const u4 1, .bin .sub u3 u4 u2, .bin .sub u3 u4 u3, .const u4 8, .bin .mul u3 u3 u4, .const xE 18, .bin .add xE xE u3] +++
  emitCRepSlices (oB + 14) +++ ldScr sTmp3 u2 +++ [.const u4 1, .bin .add u2 u2 u4] +++ stScr sTmp3 u2 +++ ldScr sSide u4
@[expose] def emitPhaseRepLoop (oL : Nat) : List (RAMInstr numRegs) := .branch (.eq u2 u4) (oL + 211) :: (emitPhaseRepBody (oL + 1) +++ [.jump oL])
@[expose] def emitEncDecPhaseBody (oB : Nat) : List (RAMInstr numRegs) :=
  ldScr sTmp4 u1 +++ [.const u4 0] +++
  iteCode (.eq u1 u4)
    (ldSlotHi 99 xA +++ loadDecKeyByte +++ ldScr sDecL u3 +++ stScr sTmp0 u3 +++
     [.const u2 28] +++ stScr sSndOpt u2 +++ [.const u2 2] +++ stScr sSide u2 +++ stScr sLnkIdx u2 +++ [.const u2 3] +++ stScr sLnkTl u2)
    (ldSlotHi 95 xA +++ [.const xE 18] +++ ldScr sEncL u3 +++ stScr sTmp0 u3 +++
     [.const u2 32] +++ stScr sSndOpt u2 +++ [.const u2 1] +++ stScr sSide u2 +++ [.const u2 0] +++ stScr sLnkIdx u2 +++ [.const u2 2] +++ stScr sLnkTl u2)
    (oB + 4) +++
  [.const u1 0] +++
  iteCode (.eq xA u1)
    (emitCByteReg (oB + 81) +++ ldScr sTmp0 xA +++ mask64XACode +++ emitCVar (oB + 115) +++
     [.const u2 0] +++ stScr sTmp3 u2 +++ ldScr sSide u4 +++ emitPhaseScLoop (oB + 162) +++
     ldScr sLnkIdx u2 +++ stScr sTmp3 u2 +++ ldScr sLnkTl u4 +++ stScr sSide u4 +++ emitPhaseRepLoop (oB + 267) +++
     ldScr sTmp4 u1 +++ [.const u4 0] +++
     iteCode (.eq u1 u4) (ldSlotHi 103 xA +++ [.const u1 0] +++ iteCode (.eq xA u1) (emitCLit 0x20 (oB + 488) +++ emitCLit 0x01 (oB + 514)) [] (oB + 487)) [] (oB + 482))
    [] (oB + 80) +++
  ldScr sTmp4 u2 +++ [.const u4 1, .bin .add u2 u2 u4] +++ stScr sTmp4 u2 +++ [.const u4 2]
@[expose] def emitEncDecPhaseLoop (oL : Nat) : List (RAMInstr numRegs) := .branch (.eq u2 u4) (oL + 554) :: (emitEncDecPhaseBody (oL + 1) +++ [.jump oL])
@[expose] def emitV1EncDecCode (o : Nat) : List (RAMInstr numRegs) := [.const u2 0] +++ stScr sTmp4 u2 +++ [.const u4 2] +++ emitEncDecPhaseLoop (o + 5)
@[expose] def v1NonZeroArm (w o : Nat) : List (RAMInstr numRegs) :=
  revAll3Code o +++ calcAuthAndUcLenCode (o + 85) +++ calcEncDecLenCode (o + 215) +++ calcChkLenCode (o + 302) +++
  openV1OutCode w +++ emitV1OuterHdr (o + 433) +++ emitV1UcCode (o + 508) +++ emitV1EncDecCode (o + 924) +++ closeBytesBlobCode
@[expose] def v1EmptyArm : List (RAMInstr numRegs) :=
  ldScr sRes u2 +++ [.const u4 1, .bin .add u2 u2 u4, .store u2 regHp, .bin .add u3 regHp u4, .store regHp u3,
   .store u3 u4, .bin .add u2 u3 u4, .const u1 0, .store u2 u1, .const u4 3, .bin .add regHp regHp u4]
@[expose] def v1NoneArm : List (RAMInstr numRegs) := ldScr sRes u2 +++ [.const u4 1, .bin .add u2 u2 u4, .const u1 0, .store u2 u1]
@[expose] def buildOptV1Code (w o : Nat) : List (RAMInstr numRegs) :=
  ldSlotHi 80 xA +++ [.const u1 0] +++
  iteCode (.eq xA u1) (ldSlotHi 81 xA +++ [.const u1 0] +++ iteCode (.eq xA u1) (v1NonZeroArm w (o + 10)) v1EmptyArm (o + 9)) v1NoneArm (o + 4)

@[simp] theorem ldScr_length (s : Nat) (d : Fin numRegs) : (ldScr s d).length = 3 := rfl
@[simp] theorem stScr_length (s : Nat) (src : Fin numRegs) : (stScr s src).length = 3 := rfl
@[simp] theorem ldSlotHi_length (k : Nat) (d : Fin numRegs) : (ldSlotHi k d).length = 3 := rfl
@[simp] theorem ldSlotLo_length (k : Nat) (d : Fin numRegs) : (ldSlotLo k d).length = 5 := rfl
end CodeV1

section SharedDet

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

theorem scr_ne (hp a b : Nat) (h : a ≠ b := by decide) : hp + 128 + a ≠ hp + 128 + b := by pm_omega

def V1Keep (hp hi mask : Nat) (m0 m : Nat → Nat) : Prop :=
  ∀ z, z < hi → (∀ s, s < 31 → mask.testBit s = true → z ≠ hp + 128 + s) → m z = m0 z

theorem vk_refl {hp hi mask : Nat} {m : Nat → Nat} : V1Keep hp hi mask m m := fun _ _ _ => rfl

theorem vk_sub {hp hi hi' m1 m2 : Nat} {a b : Nat → Nat} (h : V1Keep hp hi m1 a b)
    (hs : m1 ||| m2 = m2 := by decide) (hhi : hi' ≤ hi := by omega) : V1Keep hp hi' m2 a b :=
  fun z hz hcl => h z (lt_of_lt_of_le hz hhi) fun s hs31 hb =>
    hcl s hs31 (by rw [← hs, Nat.testBit_or, hb]; rfl)

theorem vk_trans {hp hi m1 m2 m : Nat} {a b c : Nat → Nat}
    (h1 : V1Keep hp hi m1 a b) (h2 : V1Keep hp hi m2 b c)
    (hs1 : m1 ||| m = m := by decide) (hs2 : m2 ||| m = m := by decide) : V1Keep hp hi m a c :=
  fun z hz hcl => (vk_sub h2 hs2 le_rfl z hz hcl).trans (vk_sub h1 hs1 le_rfl z hz hcl)

theorem vk_upd {hp hi mask s v : Nat} {a b : Nat → Nat} (h : V1Keep hp hi mask a b)
    (hs : s < 31 := by decide) (hb : mask.testBit s = true := by decide) :
    V1Keep hp hi mask a (Function.update b (hp + 128 + s) v) :=
  fun z hz hcl => by rw [Function.update_of_ne (hcl s hs hb)]; exact h z hz hcl

theorem vk_slot {hp hi mask s : Nat} {a b : Nat → Nat} (hk : V1Keep hp hi mask a b)
    (hbd : hp + 128 + s < hi := by omega) (hcl : mask.testBit s = false := by decide) :
    b (hp + 128 + s) = a (hp + 128 + s) :=
  hk _ hbd fun s' _ hb heq => by
    obtain rfl : s' = s := by pm_omega
    rw [hcl] at hb
    cases hb

theorem vk_agree {hp hi lo hi' mask : Nat} {a b : Nat → Nat} (hk : V1Keep hp hi mask a b)
    (hlo : hp + 256 ≤ lo := by omega) (hhi : hi' ≤ hi := by omega) : AgreeOn lo hi' a b :=
  fun z hz1 hz2 => hk z (lt_of_lt_of_le hz2 hhi) fun _ _ _ => by pm_omega

theorem vk_ne {hp hi mask z : Nat} {a b : Nat → Nat} (hk : V1Keep hp hi mask a b)
    (hz : z < hi := by omega) (hout : z < hp + 128 ∨ hp + 159 ≤ z := by omega) : b z = a z :=
  hk z hz fun _ hs _ => by pm_omega

theorem vk_of_lt {hp hi mask : Nat} {a b : Nat → Nat} (h : ∀ z, z < hi → b z = a z) :
    V1Keep hp hi mask a b := fun z hz _ => h z hz

theorem vk_upd_single {hp hi s v : Nat} {a b : Nat → Nat} (h : V1Keep hp hi 0 a b)
    (hs : s < 31 := by decide) :
    V1Keep hp hi (1 <<< s) a (Function.update b (hp + 128 + s) v) :=
  vk_upd (vk_sub h (by simp) le_rfl) hs (by simp [Nat.testBit_shiftLeft])

theorem sb_slice_eq {m0 : Nat → Nat} {hb hp x pos : Nat} {bs slice : List (BitVec 8)}
    (hw0 : 0 < w) (hBlob : BlobAt w m0 hb hp x (BitCodec.encode bs))
    (hle : pos + slice.length ≤ bs.length) (hslice : (bs.drop pos).take slice.length = slice)
    {i : Nat} (hi : i < 9 * slice.length) :
    sb w m0 (x + 1) (9 * pos + i) = (BitCodec.encode slice).getD i false := by
  rw [sb_blob_fl hw0 hBlob (9 * pos + i) (by pm_omega), ← gD_drop, ← fl_drop,
    ← gD_take (n := 9 * slice.length) hi, ← fl_take, hslice, ← enc_gD_fl slice hi]

theorem bytes_repr {ℓ : Nat} {Pt : Type} [BitCodec Pt] {hbase hp_cur p_ptr : Nat}
    {mem : Nat → Nat} (slice : List (BitVec 8)) (hp0 : 0 < p_ptr)
    (hfL : Fits w (9 * slice.length + 1))
    (hBlob : BlobAt w mem hbase hp_cur p_ptr (BitCodec.encode slice)) :
    Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase hp_cur mem (B 32) slice p_ptr := by
  have henc : @sEnc (atomicSig ℓ Pt) _ (.bytes 32) slice = BitCodec.encode slice := rfl
  simp only [Computational.Proofs.WordRAM.Compile.Interface.Repr, henc, enc_len slice]
  exact ⟨hp0, hfL, hBlob⟩

theorem repr_some_mk {S : Sig} {hb hp_cur p_ptr x1 : Nat}
    {enc : (b : S.Base) → S.den b → List Bool} {mem : Nat → Nat} {t : Ty S} {a : t.denote}
    (h1 : Repr w enc hb hp_cur mem t a x1) (hm1 : mem p_ptr = x1) (hp0 : 0 < p_ptr)
    (hbp : hb ≤ p_ptr) (hp1 : p_ptr + 1 ≤ hp_cur) :
    Repr w enc hb hp_cur mem (.opt t) (some a) p_ptr := ⟨hp0, hbp, hp1, hm1 ▸ h1⟩

theorem sliceChain_mono {mem1 mem2 : Nat → Nat} {lo1 hi1 lo2 hi2 ptr : Nat} {l : List SliceRef}
    (h : SliceChain mem1 lo1 hi1 ptr l) (hlo : lo2 ≤ lo1) (hhi : hi1 ≤ hi2)
    (hag : AgreeOn lo1 hi1 mem1 mem2) : SliceChain mem2 lo2 hi2 ptr l := by
  induction l generalizing ptr with
  | nil => exact h
  | cons s rest ih =>
    obtain ⟨h1, h2, hm0, hm1, hrest⟩ := h
    exact ⟨by pm_omega, by pm_omega, (hag ptr h1 (by pm_omega)).trans hm0,
      (hag (ptr + 1) (by pm_omega) (by pm_omega)).trans hm1,
      (hag (ptr + 2) (by pm_omega) (by pm_omega)) ▸ ih hrest⟩

structure BlobEnv (w hb0 fp dst hp x : Nat) (m0 m_in : Nat → Nat) (bs : Bytes) : Prop where
  hdst  : fp + dst < hb0
  hlow0 : ∀ a, a < hp → a ≠ fp + dst → m_in a = m0 a
  hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs)
  hs0   : m_in hp = x + 1
  hfBs  : Fits w (9 * bs.length + 1)

structure V1Slots (m_in : Nat → Nat) (hp : Nat) (v1 : FlatV1) : Prop where
  s80 : m_in (hp + 80) = v1.outerPresent
  s81 : m_in (hp + 81) = v1.varTag
  s82 : m_in (hp + 82) = v1.ucPresent
  s83 : m_in (hp + 83) = v1.ucEpoch
  s84 : m_in (hp + 84) = v1.authPresent
  s85 : m_in (hp + 85) = v1.authRoot.pos
  s86 : m_in (hp + 86) = v1.authRoot.len
  s87 : m_in (hp + 87) = v1.authMac.pos
  s88 : m_in (hp + 88) = v1.authMac.len
  s89 : m_in (hp + 89) = v1.b3.pos
  s90 : m_in (hp + 90) = v1.b3.len
  s91 : m_in (hp + 91) = v1.b4.pos
  s92 : m_in (hp + 92) = v1.b4.len
  s93 : m_in (hp + 93) = v1.b5.pos
  s94 : m_in (hp + 94) = v1.b5.len
  s95 : m_in (hp + 95) = v1.encPresent
  s96 : m_in (hp + 96) = v1.encIdx
  s99 : m_in (hp + 99) = v1.decPresent
  s100 : m_in (hp + 100) = v1.decPtsNeeded
  s101 : m_in (hp + 101) = v1.decPolys
  s103 : m_in (hp + 103) = v1.decIsComplete

structure OutInv (fp hp hpDyn q0 : Nat) (m_in : Nat → Nat) (hp_cur : Nat)
    (c : RAMCfg numRegs) : Prop where
  hq   : c.queries = q0
  hfp  : c.data.regs regFp = fp
  hhp  : c.data.regs regHp = hp_cur
  hxF  : c.data.regs xF = hp + 128
  hhd  : hp + 256 ≤ hpDyn
  hcur : hpDyn + 5 ≤ hp_cur
  hsR  : c.data.mem (hp + 128 + sRes) = hpDyn
  hm0  : c.data.mem hpDyn = hpDyn + 1
  hm2  : c.data.mem (hpDyn + 2) = hpDyn + 3
  hlo  : ∀ z, z < hp + 128 → c.data.mem z = m_in z
  hch  : ∀ z, hp + 256 ≤ z → z < hpDyn → c.data.mem z = m_in z

structure OutCtx where
  fp : Nat
  hp : Nat
  hpDyn : Nat
  q0 : Nat
  m_in : Nat → Nat

abbrev OI (C : OutCtx) := OutInv C.fp C.hp C.hpDyn C.q0 C.m_in

theorem outInv_goto {fp hp hpDyn q0 hp_cur : Nat} {m_in : Nat → Nat} (c : RAMCfg numRegs)
    (pc' : Nat) (h : OutInv fp hp hpDyn q0 m_in hp_cur c) :
    OutInv fp hp hpDyn q0 m_in hp_cur (goto c pc') :=
  ⟨h.hq, h.hfp, h.hhp, h.hxF, h.hhd, h.hcur, h.hsR, h.hm0, h.hm2, h.hlo, h.hch⟩

theorem outInv_repc {fp hp hpDyn q0 hp_cur : Nat} {m_in : Nat → Nat} {c : RAMCfg numRegs}
    {pc' t' : Nat} (h : OutInv fp hp hpDyn q0 m_in hp_cur c) :
    OutInv fp hp hpDyn q0 m_in hp_cur { c with pc := pc', time := t' } :=
  ⟨h.hq, h.hfp, h.hhp, h.hxF, h.hhd, h.hcur, h.hsR, h.hm0, h.hm2, h.hlo, h.hch⟩

structure BitRegs (w : Nat) (c : RAMCfg numRegs) : Prop where
  hW : c.data.regs xW = w
  hM : c.data.regs xMask = 2 ^ w - 1
  hB : c.data.regs xB = 511

theorem bitRegs_goto (c : RAMCfg numRegs) (pc' : Nat) (h : BitRegs w c) :
    BitRegs w (goto c pc') := ⟨h.hW, h.hM, h.hB⟩

theorem bitRegs_of_eq {c c' : RAMCfg numRegs} (hB : BitRegs w c)
    (hW : c'.data.regs xW = c.data.regs xW) (hM : c'.data.regs xMask = c.data.regs xMask)
    (hxB : c'.data.regs xB = c.data.regs xB) : BitRegs w c' :=
  ⟨hW.trans hB.hW, hM.trans hB.hM, hxB.trans hB.hB⟩

theorem bitRegs_sym_keep {regs : SymRegs numRegs} {c c1 : RAMCfg numRegs}
    (hB : BitRegs w c) (hr : c1.data.regs = SymRegs.eval regs c.data)
    (hW : SymRegs.hasReg regs xW = false := by rfl)
    (hM : SymRegs.hasReg regs xMask = false := by rfl)
    (hX : SymRegs.hasReg regs xB = false := by rfl) : BitRegs w c1 :=
  bitRegs_of_eq hB (csym_reg_keep hr xW hW) (csym_reg_keep hr xMask hM) (csym_reg_keep hr xB hX)

theorem outInv_of_keep {fp hp hpDyn q0 hp_cur hp_next : Nat} {m_in : Nat → Nat}
    {c c' : RAMCfg numRegs} (hI : OutInv fp hp hpDyn q0 m_in hp_cur c) (hq : c'.queries = q0)
    (hfp : c'.data.regs regFp = fp) (hhp : c'.data.regs regHp = hp_next)
    (hxF : c'.data.regs xF = hp + 128) (hle : hp_cur ≤ hp_next)
    (hkeep : ∀ z, z < hp_cur → c'.data.mem z = c.data.mem z) :
    OutInv fp hp hpDyn q0 m_in hp_next c' := by
  have := hI.hhd; have := hI.hcur
  exact ⟨hq, hfp, hhp, hxF, hI.hhd, by pm_omega,
    (hkeep _ (by dsimp only [sRes]; pm_omega)).trans hI.hsR, (hkeep _ (by pm_omega)).trans hI.hm0,
    (hkeep _ (by pm_omega)).trans hI.hm2, fun z hz => (hkeep z (by pm_omega)).trans (hI.hlo z hz),
    fun z hz1 hz2 => (hkeep z (by pm_omega)).trans (hI.hch z hz1 hz2)⟩

theorem outInv_sym_ns {fp hp hpDyn q0 hp_cur : Nat} {m_in : Nat → Nat} {regs : SymRegs numRegs}
    {c c1 : RAMCfg numRegs} (hI : OutInv fp hp hpDyn q0 m_in hp_cur c) (hq : c1.queries = c.queries)
    (hr : c1.data.regs = SymRegs.eval regs c.data) (hm : c1.data.mem = c.data.mem)
    (hfp : SymRegs.hasReg regs regFp = false := by rfl)
    (hhp : SymRegs.hasReg regs regHp = false := by rfl)
    (hxF : SymRegs.hasReg regs xF = false := by rfl) : OutInv fp hp hpDyn q0 m_in hp_cur c1 :=
  ⟨hq.trans hI.hq, (csym_reg_keep hr regFp hfp).trans hI.hfp,
   (csym_reg_keep hr regHp hhp).trans hI.hhp, (csym_reg_keep hr xF hxF).trans hI.hxF,
   hI.hhd, hI.hcur, hm ▸ hI.hsR, hm ▸ hI.hm0, hm ▸ hI.hm2, hm ▸ hI.hlo, hm ▸ hI.hch⟩

theorem outInv_sym_scr_hp {C : OutCtx} {hp_cur hp' : Nat} {regs : SymRegs numRegs}
    {c c1 : RAMCfg numRegs} (hI : OI C hp_cur c) (hq : c1.queries = c.queries)
    (hr : c1.data.regs = SymRegs.eval regs c.data) (hhp : c1.data.regs regHp = hp') (hcur : hp_cur ≤ hp')
    (hk : ∀ z, z ≤ C.hpDyn + 2 → ¬(C.hp + 128 ≤ z ∧ z < C.hp + 128 + sRes) →
      c1.data.mem z = c.data.mem z)
    (hfp : SymRegs.hasReg regs regFp = false := by rfl)
    (hxF : SymRegs.hasReg regs xF = false := by rfl) : OI C hp' c1 := by
  have := hI.hhd; have := hI.hcur; dsimp only [sRes] at hk ⊢
  exact ⟨hq.trans hI.hq, (csym_reg_keep hr regFp hfp).trans hI.hfp, hhp,
    (csym_reg_keep hr xF hxF).trans hI.hxF, hI.hhd, by pm_omega,
    (hk _ (by dsimp only [sRes]; pm_omega) (by dsimp only [sRes]; pm_omega)).trans hI.hsR,
    (hk _ (by pm_omega) (by pm_omega)).trans hI.hm0, (hk _ (by pm_omega) (by pm_omega)).trans hI.hm2,
    fun z hz => (hk z (by pm_omega) (by pm_omega)).trans (hI.hlo z hz),
    fun z hz1 hz2 => (hk z (by pm_omega) (by pm_omega)).trans (hI.hch z hz1 hz2)⟩

theorem outInv_sym_scr {fp hp hpDyn q0 hp_cur : Nat} {m_in : Nat → Nat} {regs : SymRegs numRegs}
    {c c1 : RAMCfg numRegs} (hI : OutInv fp hp hpDyn q0 m_in hp_cur c) (hq : c1.queries = c.queries)
    (hr : c1.data.regs = SymRegs.eval regs c.data)
    (hk : ∀ z, ¬(hp + 128 ≤ z ∧ z < hp + 128 + sRes) → c1.data.mem z = c.data.mem z)
    (hfp : SymRegs.hasReg regs regFp = false := by rfl)
    (hhp : SymRegs.hasReg regs regHp = false := by rfl)
    (hxF : SymRegs.hasReg regs xF = false := by rfl) : OutInv fp hp hpDyn q0 m_in hp_cur c1 :=
  outInv_sym_scr_hp (C := ⟨fp, hp, hpDyn, q0, m_in⟩) hI hq hr
    ((csym_reg_keep hr regHp hhp).trans hI.hhp) le_rfl (fun z _ h => hk z h) hfp hxF

theorem outInv_sym_upd {C : OutCtx} {hp_cur : Nat} {regs : SymRegs numRegs} {c c1 : RAMCfg numRegs}
    (hI : OI C hp_cur c) (hq : c1.queries = c.queries) (hr : c1.data.regs = SymRegs.eval regs c.data)
    (hk : ∀ z, (z < C.hp + 128 ∨ z = C.hp + 128 + sRes ∨ (C.hp + 256 ≤ z ∧ z < C.hpDyn) ∨
      z = C.hpDyn ∨ z = C.hpDyn + 2) → c1.data.mem z = c.data.mem z)
    (hfp : SymRegs.hasReg regs regFp = false := by rfl)
    (hhp : SymRegs.hasReg regs regHp = false := by rfl)
    (hxF : SymRegs.hasReg regs xF = false := by rfl) : OI C hp_cur c1 :=
  ⟨hq.trans hI.hq, (csym_reg_keep hr regFp hfp).trans hI.hfp,
   (csym_reg_keep hr regHp hhp).trans hI.hhp, (csym_reg_keep hr xF hxF).trans hI.hxF,
   hI.hhd, hI.hcur, (hk _ (.inr (.inl rfl))).trans hI.hsR,
   (hk _ (.inr (.inr (.inr (.inl rfl))))).trans hI.hm0,
   (hk _ (.inr (.inr (.inr (.inr rfl))))).trans hI.hm2,
   fun z hz => (hk z (.inl hz)).trans (hI.hlo z hz),
   fun z hz1 hz2 => (hk z (.inr (.inr (.inl ⟨hz1, hz2⟩)))).trans (hI.hch z hz1 hz2)⟩

theorem stScr_detT (o s : Nat) (src : Fin numRegs) (hb : BlockAt p o (stScr s src))
    (fp hp hpDyn q0 hp_cur B0 : Nat) (m_in : Nat → Nat) (hw : 64 ≤ w) (hs : s < 31)
    (hsrc : src ≠ u5) (hfh : Fits w hp_cur) (hB : hp_cur ≤ B0) :
    DetT (spec := spec) w M p o 3 (OutInv fp hp hpDyn q0 m_in hp_cur) (execs (stScr s src))
      (fun c c' => OutInv fp hp hpDyn q0 m_in hp_cur c' ∧
        c'.data.mem = Function.update c.data.mem (hp + 128 + s) (c.data.regs src) ∧
        ∀ r : Fin numRegs, r ≠ u5 → c'.data.regs r = c.data.regs r) 3 (fun _ => B0) :=
  detT_straight_mk hb rfl
    (fun c hI => by
      have := hI.hhd; have := hI.hcur
      simp only [stScr, SafeAll, Safe, exec, RAMBinOp.eval, set_regs, Function.update_self,
        Function.update_of_ne (by decide : xF ≠ u5), hI.hxF]
      exact ⟨fits_64 hw (by pm_omega), fits_mono hfh (by pm_omega), True.intro, True.intro⟩)
    (fun c hI => by
      have := hI.hhd; have := hI.hcur
      simp only [stScr, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval, set_regs,
        Function.update_self, Function.update_of_ne (by decide : xF ≠ u5), hI.hxF]
      exact ⟨True.intro, True.intro, by pm_omega, True.intro⟩)
    (fun c hI => by
      have := hI.hhd; have := hI.hcur
      have hm : (execs (stScr s src) c).data.mem =
          Function.update c.data.mem (hp + 128 + s) (c.data.regs src) := by
        simp only [stScr, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem,
          Function.update_self, Function.update_of_ne hsrc,
          Function.update_of_ne (by decide : xF ≠ u5), hI.hxF]
      have hrg : ∀ r : Fin numRegs, r ≠ u5 → (execs (stScr s src) c).data.regs r = c.data.regs r :=
        fun r hr => by simp only [stScr, execs_cons, execs_nil, exec, set_regs, set_mem, Function.update_of_ne hr]
      have hk : ∀ z, z ≠ hp + 128 + s → (execs (stScr s src) c).data.mem z = c.data.mem z :=
        fun z h => by rw [hm, Function.update_of_ne h]
      exact ⟨⟨(execs_queries _ _).trans hI.hq, (hrg regFp (by decide)).trans hI.hfp,
        (hrg regHp (by decide)).trans hI.hhp, (hrg xF (by decide)).trans hI.hxF,
        hI.hhd, hI.hcur, (hk _ (by dsimp only [sRes]; pm_omega)).trans hI.hsR,
        (hk _ (by pm_omega)).trans hI.hm0, (hk _ (by pm_omega)).trans hI.hm2,
        fun z hz => (hk z (by pm_omega)).trans (hI.hlo z hz),
        fun z hz1 hz2 => (hk z (by pm_omega)).trans (hI.hch z hz1 hz2)⟩, hm, hrg⟩)

theorem ldSlotLo_detT (o k : Nat) (d : Fin numRegs) (hb : BlockAt p o (ldSlotLo k d))
    (fp hp hpDyn q0 hp_cur B0 : Nat) (m_in : Nat → Nat) (hw : 64 ≤ w) (hk : k ≤ 64)
    (hd_ne : d ≠ regFp ∧ d ≠ regHp ∧ d ≠ xF ∧ d ≠ u4 ∧ d ≠ u5) (hfh : Fits w hp_cur)
    (hB : hp_cur ≤ B0) :
    DetT (spec := spec) w M p o 5 (OutInv fp hp hpDyn q0 m_in hp_cur) (execs (ldSlotLo k d))
      (fun c c' => OutInv fp hp hpDyn q0 m_in hp_cur c' ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs d = m_in (hp + k) ∧
        ∀ r : Fin numRegs, r ≠ d → r ≠ u4 → r ≠ u5 → c'.data.regs r = c.data.regs r)
      5 (fun _ => B0) :=
  detT_straight_mk hb rfl
    (fun c hI => by
      have := hI.hhd; have := hI.hcur
      simp only [ldSlotLo, SafeAll, Safe, exec, RAMBinOp.eval, set_regs, Function.update_self,
        Function.update_of_ne (by decide : xF ≠ u5), Function.update_of_ne (by decide : u5 ≠ u4), hI.hxF]
      exact ⟨fits_64 hw (by decide), fits_mono hfh (by pm_omega), fits_64 hw (by pm_omega),
        fits_mono hfh (by pm_omega), True.intro, True.intro⟩)
    (fun c hI => by
      have := hI.hhd; have := hI.hcur
      simp only [ldSlotLo, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval, set_regs,
        Function.update_self, Function.update_of_ne (by decide : xF ≠ u5),
        Function.update_of_ne (by decide : u5 ≠ u4), hI.hxF]
      exact ⟨True.intro, True.intro, True.intro, True.intro, by pm_omega, True.intro⟩)
    (fun c hI => by
      have ha : hp + 128 - 64 - (64 - k) = hp + k := by pm_omega
      have hrg : ∀ r : Fin numRegs, r ≠ d → r ≠ u4 → r ≠ u5 →
          (execs (ldSlotLo k d) c).data.regs r = c.data.regs r := fun r h1 h2 h3 => by
        simp only [ldSlotLo, execs_cons, execs_nil, exec, set_regs,
          Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]
      refine ⟨⟨(execs_queries _ _).trans hI.hq,
        (hrg regFp hd_ne.1.symm (by decide) (by decide)).trans hI.hfp,
        (hrg regHp hd_ne.2.1.symm (by decide) (by decide)).trans hI.hhp,
        (hrg xF hd_ne.2.2.1.symm (by decide) (by decide)).trans hI.hxF,
        hI.hhd, hI.hcur, hI.hsR, hI.hm0, hI.hm2, hI.hlo, hI.hch⟩, rfl, ?_, hrg⟩
      simp only [ldSlotLo, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, Function.update_self,
        Function.update_of_ne (by decide : xF ≠ u5), Function.update_of_ne (by decide : u5 ≠ u4),
        hI.hxF, ha]
      exact hI.hlo _ (by pm_omega))

end SharedDet

end -- public section

/-! ## 2. Private pure V1 wire-length & encoding characterizations -/

section PureV1

theorem vspec_eq_esr : ∀ n l, VSpec n l →
    l = Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecord.leb n := fun n => by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro l hv
    by_cases hlt : n < 128
    · have hlen : l.length = 1 := by
        by_contra hne; have := hv.len_pos; have h0 := hv.cont_ge 0 (by pm_omega)
        simp only [Nat.pow_zero, Nat.div_one] at h0; pm_omega
      rcases l with _ | ⟨b, _ | _⟩ <;> simp at hlen
      rw [leb_lt128 hlt]; congr 1; apply BitVec.eq_of_toNat_eq
      have hb := hv.bytes 0 (by simp)
      simp only [List.getElem_cons_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by pm_omega : n < 256)] at hb ⊢
      rw [hb, vbyte]; simp [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
    · have hge2 : 2 ≤ l.length := by
        have := hv.len_pos; by_contra hlt2; have hlast := hv.last_lt
        rw [show l.length - 1 = 0 by pm_omega] at hlast; simp only [Nat.pow_zero, Nat.div_one] at hlast; pm_omega
      rcases l with _ | ⟨b, tl⟩
      · simp at hge2
      rw [leb_ge128 (by pm_omega)]; congr 1
      · apply BitVec.eq_of_toNat_eq; have hb := hv.bytes 0 (by simp)
        simp only [List.getElem_cons_zero, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by pm_omega : n % 128 + 128 < 256)] at hb ⊢
        rw [hb, vbyte]; simp only [Nat.pow_zero, Nat.div_one, Nat.zero_add, Nat.pow_one]; pm_omega
      · refine ih (n / 128) (Nat.div_lt_self (by pm_omega) (by decide)) tl
          ⟨by simp at hge2; pm_omega, fun j hj => ?_, ?_, fun i hi => ?_⟩
        · have hb := hv.bytes (j + 1) (by simp; pm_omega); rwa [List.getElem_cons_succ, ← vbyte_succ] at hb
        · have hlast := hv.last_lt; simp only [List.length_cons, Nat.add_sub_cancel] at hlast
          rwa [show tl.length = (tl.length - 1) + 1 by simp at hge2; pm_omega,
            Nat.pow_succ', ← Nat.div_div_eq_div_mul] at hlast
        · have hc := hv.cont_ge (i + 1) (by simp; pm_omega); rwa [Nat.pow_succ', ← Nat.div_div_eq_div_mul] at hc

theorem leb_eq_esr (n : Nat) : leb n = Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecord.leb n :=
  vspec_eq_esr n (leb n) (leb_facts n).1
theorem leb_of_lt128 {n : Nat} (hn : n < 128) : leb n = [BitVec.ofNat 8 n] := (leb_eq_esr n).trans (leb_lt128 hn)
theorem leb_length_eq_lebLen (n : Nat) : (leb n).length = lebLen n := by unfold lebLen; rw [leb_eq_esr]
theorem leb_pos (n : Nat) : 1 ≤ (leb n).length := (leb_facts n).1.len_pos

def lebLen64 (n : Nat) : Nat := (leb (n % 2 ^ 64)).length
def u64FldLen (u : Nat) : Nat := if u = 0 then 0 else 1 + (leb u).length
def bytesUncondLen (L : Nat) : Nat := 1 + lebLen64 L + L
def bytesFldLen (L : Nat) : Nat := if L = 0 then 0 else bytesUncondLen L
def repSlicesLen (l : List SliceRef) : Nat := (l.map fun s => bytesUncondLen s.len).sum
def encRepSlices (tb : BitVec 8) (bs : Bytes) (l : List SliceRef) : Bytes :=
  l.flatMap fun s => encBytesUncond tb (s.bytes bs)

theorem testBit_eq_div_mod (m k : Nat) : m.testBit k = decide ((m / 2 ^ k) % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1 _, Nat.and_one_is_mod]
  have := Nat.mod_lt (m / 2 ^ k) (by decide : 0 < 2)
  rcases h : (m / 2 ^ k) % 2 with _ | _ | _ <;> first | rfl | pm_omega

theorem mul8_or_lt8 {k m : Nat} (hm : m < 8) : (8 * k) ||| m = 8 * k + m := by
  apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_or]
  rcases i with _ | _ | _ | i
  · rw [testBit_eq_div_mod, testBit_eq_div_mod, testBit_eq_div_mod, ← Bool.decide_or]; exact decide_eq_decide.mpr (by pm_omega)
  · rw [testBit_eq_div_mod, testBit_eq_div_mod, testBit_eq_div_mod, ← Bool.decide_or]; exact decide_eq_decide.mpr (by pm_omega)
  · rw [testBit_eq_div_mod, testBit_eq_div_mod, testBit_eq_div_mod, ← Bool.decide_or]; exact decide_eq_decide.mpr (by pm_omega)
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide : 0 < 2) (by pm_omega : 3 ≤ i + 3))),
      Bool.or_false, testBit_eq_div_mod, testBit_eq_div_mod,
      show 2 ^ (i + 3) = 8 * 2 ^ i by rw [Nat.pow_add]; pm_omega,
      ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, show (8 * k + m) / 8 = (8 * k) / 8 by pm_omega]

theorem encodeKey_eq (k : Nat) (hk : k < 16) (wt : WireType) :
    encodeKey (BitVec.ofNat 32 k) wt = [BitVec.ofNat 8 (8 * k + wt.toU32.toNat)] := by
  have hwt : wt.toU32.toNat < 8 := by cases wt <;> decide
  unfold encodeKey; rw [encodeVarint_eq_leb]
  have hval : (((BitVec.ofNat 32 k <<< 3) ||| wt.toU32).setWidth 64).toNat = 8 * k + wt.toU32.toNat := by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by pm_omega : k < 2 ^ 32), Nat.mod_eq_of_lt (by pm_omega : k * 2 ^ 3 < 2 ^ 32),
      show k * 2 ^ 3 = 8 * k by pm_omega, mul8_or_lt8 hwt, Nat.mod_eq_of_lt (by pm_omega)]
  rw [hval, leb_of_lt128 (by pm_omega)]

theorem encodeUint32_eq_u64Fld (k u : Nat) (hk : k < 16) (hu : u < 2 ^ 32) :
    encodeUint32Field (BitVec.ofNat 32 k) (BitVec.ofNat 32 u) = encU64Field (BitVec.ofNat 8 (8 * k)) u := by
  unfold encodeUint32Field encU64Field; have hto : (BitVec.ofNat 32 u).toNat = u := Nat.mod_eq_of_lt hu
  by_cases hu0 : u = 0
  · subst hu0; rfl
  · have hbne : (BitVec.ofNat 32 u == 0#32) = false :=
      beq_eq_false_iff_ne.mpr fun h => hu0 (by simpa [hto] using congrArg BitVec.toNat h)
    have h64 : ((BitVec.ofNat 32 u).setWidth 64).toNat = u := by rw [BitVec.toNat_setWidth, hto, Nat.mod_eq_of_lt (by pm_omega)]
    simpa [WireType.toU32, hbne, hu0, encodeVarint_eq_leb, h64] using congrArg (· ++ leb u) (encodeKey_eq k hk .varint)

theorem encodeUint64_eq_u64Fld (k u : Nat) (hk : k < 16) (hu : u < 2 ^ 64) :
    encodeUint64Field (BitVec.ofNat 32 k) (BitVec.ofNat 64 u) = encU64Field (BitVec.ofNat 8 (8 * k)) u := by
  unfold encodeUint64Field encU64Field; have hto : (BitVec.ofNat 64 u).toNat = u := Nat.mod_eq_of_lt hu
  by_cases hu0 : u = 0
  · subst hu0; rfl
  · have hbne : (BitVec.ofNat 64 u == 0#64) = false :=
      beq_eq_false_iff_ne.mpr fun h => hu0 (by simpa [hto] using congrArg BitVec.toNat h)
    simpa [WireType.toU32, hbne, hu0, encodeVarint_eq_leb, hto] using congrArg (· ++ leb u) (encodeKey_eq k hk .varint)

theorem encodeBool4_eq (c : Nat) :
    encodeBoolField 4#32 (decide (c = 1)) = if c = 1 then [0x20#8, 0x01#8] else [] := by
  unfold encodeBoolField; have hk := encodeKey_eq 4 (by decide) .varint
  by_cases hc : c = 1 <;> simp [hc, hk, WireType.toU32]

theorem encodeBytesUncond_eq_v1 (k : Nat) (hk : k < 16) (s : Bytes) :
    encodeBytesUncond (BitVec.ofNat 32 k) s = encBytesUncond (BitVec.ofNat 8 (8 * k + 2)) s := by
  unfold encodeBytesUncond encBytesUncond; rw [encodeKey_eq k hk .lengthDelimited, encodeVarint_eq_leb]; rfl

theorem encodeBytesField_eq_v1 (k : Nat) (hk : k < 16) (s : Bytes) :
    encodeBytesField (BitVec.ofNat 32 k) s = encBytesField (BitVec.ofNat 8 (8 * k + 2)) s := by
  unfold encodeBytesField encBytesField; rw [encodeBytesUncond_eq_v1 k hk]

theorem encodeRepBytes_eq_v1 (k : Nat) (hk : k < 16) (bs : Bytes) (l : List SliceRef) :
    encodeRepeatedBytes (BitVec.ofNat 32 k) (l.map (·.bytes bs)) =
      encRepSlices (BitVec.ofNat 8 (8 * k + 2)) bs l := by
  unfold encodeRepeatedBytes encRepSlices
  induction l with
  | nil => rfl
  | cons s rest ih => simp only [List.map_cons, List.foldr_cons, List.flatMap_cons]; rw [encodeBytesUncond_eq_v1 k hk, ih]

theorem encodeMsg_id_eq_subMsg (k : Nat) (hk : k < 16) (raw : Bytes) :
    encodeMessage id (BitVec.ofNat 32 k) raw = encSubMsg (BitVec.ofNat 8 (8 * k + 2)) raw := by
  unfold encodeMessage encSubMsg id; dsimp only; rw [encodeKey_eq k hk .lengthDelimited, encodeVarint_eq_leb]; rfl

theorem encU64Field_length (tb : BitVec 8) (u : Nat) : (encU64Field tb u).length = u64FldLen u := by
  unfold encU64Field u64FldLen; split_ifs <;> simp only [List.length_nil, List.length_cons, Nat.add_comm]
theorem encBytesUncond_length (tb : BitVec 8) (s : Bytes) : (encBytesUncond tb s).length = bytesUncondLen s.length := by
  unfold encBytesUncond bytesUncondLen lebLen64; simp only [List.length_cons, List.length_nil, List.length_append]
theorem encBytesField_length (tb : BitVec 8) (s : Bytes) : (encBytesField tb s).length = bytesFldLen s.length := by
  unfold encBytesField bytesFldLen; cases s <;> simp [encBytesUncond_length]
theorem encSubMsg_length (tb : BitVec 8) (raw : Bytes) : (encSubMsg tb raw).length = bytesUncondLen raw.length := by
  unfold encSubMsg bytesUncondLen lebLen64; simp only [List.length_cons, List.length_nil, List.length_append]
theorem encRepSlices_length (tb : BitVec 8) (bs : Bytes) (l : List SliceRef) (hl : ∀ s ∈ l, s.Valid bs.length) :
    (encRepSlices tb bs l).length = repSlicesLen l := by
  unfold encRepSlices repSlicesLen
  induction l with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    rw [encBytesUncond_length, sliceRef_bytes_length (hl s (.head _)), ih fun x hx => hl x (.tail _ hx)]

theorem bytesUncondLen_of_lt128 {L : Nat} (hL : L < 128) : bytesUncondLen L = L + 2 := by
  unfold bytesUncondLen lebLen64
  rw [Nat.mod_eq_of_lt (lt_trans hL (by decide : 128 < 2 ^ 64)), leb_of_lt128 hL]
  simp only [List.length_singleton]; pm_omega

theorem repSlicesLen_le (l : List SliceRef) : repSlicesLen l ≤ 2 * l.length + 2 * (l.map SliceRef.len).sum := by
  unfold repSlicesLen
  induction l with
  | nil => decide
  | cons s rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have : bytesUncondLen s.len ≤ 2 + 2 * s.len := by
      by_cases hlt : s.len < 128
      · rw [bytesUncondLen_of_lt128 hlt]; pm_omega
      · unfold bytesUncondLen lebLen64; have := leb_len_mod64 s.len; pm_omega
    pm_omega

theorem repSlicesLen_reverse (l : List SliceRef) : repSlicesLen l.reverse = repSlicesLen l := by
  unfold repSlicesLen; rw [List.map_reverse, List.sum_reverse]
theorem bytesFldLen_le (L : Nat) : bytesFldLen L ≤ L + 11 := by
  unfold bytesFldLen bytesUncondLen lebLen64; split_ifs <;> [pm_omega; (have := leb_len_mod64 L; pm_omega)]
theorem u64FldLen_le11 {u : Nat} (hu : u < 2 ^ 64) : u64FldLen u ≤ 11 := by
  unfold u64FldLen; split_ifs <;> [pm_omega; (have := leb_len_u64 hu; pm_omega)]
theorem bytesUncondLen_mod64 (L : Nat) : (lebLen64 L + 1 + L % 2 ^ 64) % 2 ^ 64 = bytesUncondLen L % 2 ^ 64 := by
  have hlt : lebLen64 L + 1 < 2 ^ 64 := by have := leb_len_mod64 L; unfold lebLen64; pm_omega
  unfold bytesUncondLen; rw [show 1 + lebLen64 L + L = (lebLen64 L + 1) + L by pm_omega]
  conv_rhs => rw [Nat.add_mod, Nat.mod_eq_of_lt hlt]
theorem five_n_plus_88_fits {w n : Nat} (hw : 64 ≤ w) (hf : Fits w (9 * n + 1)) : Fits w (5 * n + 88) := by
  by_cases hn : n ≤ 22 <;> [exact fits_64 hw (by pm_omega); exact fits_mono hf (by pm_omega)]

theorem lebLen_div_pow_pos {n j : Nat} (hj : j < lebLen n - 1) : 1 ≤ (n / 128) / 128 ^ j := by
  have hcg := (leb_facts n).1.cont_ge j (by rw [leb_length_eq_lebLen]; pm_omega)
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ← Nat.div_div_eq_div_mul]; pm_omega

theorem lebLen_div_pow_end (n : Nat) : (n / 128) / 128 ^ (lebLen n - 1) = 0 := by
  have hlt := (leb_facts n).1.last_lt; rw [leb_length_eq_lebLen] at hlt
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ← Nat.div_div_eq_div_mul]; exact Nat.div_eq_of_lt hlt

def v1AuthRaw (v : FlatV1) (bs : Bytes) : Bytes :=
  encBytesField 0x0a#8 (v.authRoot.bytes bs) ++ encBytesField 0x12#8 (v.authMac.bytes bs)
def v1AuthLen (v : FlatV1) : Nat := bytesFldLen v.authRoot.len + bytesFldLen v.authMac.len
def v1UcRaw (v : FlatV1) (bs : Bytes) : Bytes :=
  encU64Field 0x08#8 v.ucEpoch ++
  (if v.authPresent = 1 then encSubMsg 0x12#8 (v1AuthRaw v bs) else []) ++
  encBytesField 0x1a#8 (v.b3.bytes bs) ++ encBytesField 0x22#8 (v.b4.bytes bs) ++
  encBytesField 0x2a#8 (v.b5.bytes bs)
def v1UcLen (v : FlatV1) : Nat :=
  u64FldLen v.ucEpoch + bytesFldLen v.b3.len + bytesFldLen v.b4.len + bytesFldLen v.b5.len +
  (if v.authPresent = 1 then bytesUncondLen (v1AuthLen v) else 0)
def v1EncRaw (v : FlatV1) (bs : Bytes) : Bytes :=
  encU64Field 0x08#8 v.encIdx ++ encRepSlices 0x12#8 bs v.encPts ++ encRepSlices 0x1a#8 bs v.encPolys
def v1EncLen (v : FlatV1) : Nat := u64FldLen v.encIdx + repSlicesLen v.encPts + repSlicesLen v.encPolys
def v1DecRaw (v : FlatV1) (bs : Bytes) : Bytes :=
  encU64Field 0x08#8 v.decPtsNeeded ++ encU64Field 0x10#8 v.decPolys ++
  encRepSlices 0x1a#8 bs v.decPts ++ (if v.decIsComplete = 1 then [0x20#8, 0x01#8] else [])
def v1DecLen (v : FlatV1) : Nat :=
  u64FldLen v.decPtsNeeded + u64FldLen v.decPolys + repSlicesLen v.decPts + 2 * v.decIsComplete
def v1ChunkedRaw (v : FlatV1) (bs : Bytes) : Bytes :=
  (if v.ucPresent = 1 then encSubMsg 0x0a#8 (v1UcRaw v bs) else []) ++
  (if v.encPresent = 1 then encSubMsg 0x12#8 (v1EncRaw v bs) else []) ++
  (if v.decPresent = 1 then encSubMsg (BitVec.ofNat 8 (8 * v1DecTag v.varTag + 2)) (v1DecRaw v bs) else [])

theorem v1_encodeRawBytes_eq {v : FlatV1} {bs : Bytes} (hv : v.Valid bs.length) (hvt : v.varTag ≠ 0) :
    v.encodeRawBytes bs = encSubMsg (BitVec.ofNat 8 (8 * v.varTag + 2)) (v1ChunkedRaw v bs) := by
  obtain ⟨_, hvt11, _, _, huc_lt, _, _, _, _, _, _, _, _, _, _, henc_imp, hencIdx_lt,
    _, _, _, _, hdecNeed_lt, hdecPol_lt, _, _, _, _⟩ := hv
  have hd16 : v1DecTag v.varTag < 16 := by unfold v1DecTag; split <;> decide
  unfold FlatV1.encodeRawBytes v1ChunkedRaw v1UcRaw v1AuthRaw v1EncRaw v1DecRaw
  simp only [hvt, ↓reduceIte, encodeBool4_eq, encodeMsg_id_eq_subMsg v.varTag (by pm_omega),
    encodeMsg_id_eq_subMsg (v1DecTag v.varTag) hd16, encodeBytesField_eq_v1 1 (by decide),
    encodeBytesField_eq_v1 2 (by decide), encodeBytesField_eq_v1 3 (by decide),
    encodeBytesField_eq_v1 4 (by decide), encodeBytesField_eq_v1 5 (by decide),
    encodeUint64_eq_u64Fld 1 v.ucEpoch (by decide) huc_lt, encodeUint32_eq_u64Fld 1 v.encIdx (by decide) hencIdx_lt,
    encodeUint32_eq_u64Fld 1 v.decPtsNeeded (by decide) hdecNeed_lt, encodeUint32_eq_u64Fld 2 v.decPolys (by decide) hdecPol_lt,
    encodeRepBytes_eq_v1 2 (by decide), encodeRepBytes_eq_v1 3 (by decide),
    encodeMsg_id_eq_subMsg 1 (by decide), encodeMsg_id_eq_subMsg 2 (by decide)]
  congr 1; congr 1; congr 1
  by_cases hp : v.encPresent = 1
  · have h2 : v1EncTag v.varTag = 2 := by
      have hne : v1EncTag v.varTag ≠ 0 := fun h0 => by have := henc_imp h0; pm_omega
      unfold v1EncTag at hne ⊢; split at hne <;> first | exact absurd rfl hne | rfl
    simp only [hp, ↓reduceIte, h2, encodeMsg_id_eq_subMsg 2 (by decide)]
  · simp only [hp, ↓reduceIte]

theorem v1_lengths_eq {v : FlatV1} {bs : Bytes} (hv : v.Valid bs.length) :
    (v1AuthRaw v bs).length = v1AuthLen v ∧ (v1UcRaw v bs).length = v1UcLen v ∧
    (v1EncRaw v bs).length = v1EncLen v ∧ (v1DecRaw v bs).length = v1DecLen v ∧
    v1AuthLen v ≤ 2 * bs.length + 22 ∧ v1UcLen v ≤ 5 * bs.length + 88 ∧
    v1EncLen v ≤ 5 * bs.length + 88 ∧ v1DecLen v ≤ 5 * bs.length + 88 := by
  obtain ⟨_, _, _, _, huc_lt, _, hrV, hmV, hb3V, hb4V, hb5V, _, _, _, _, _, hencIdx_lt,
    hvPts, hvPol, _, _, hdecNeed_lt, hdecPol_lt, hvDec, hdecC, hcnt_all, hsum_all⟩ := hv
  have hA : (v1AuthRaw v bs).length = v1AuthLen v := by
    simp only [v1AuthRaw, v1AuthLen, List.length_append, encBytesField_length,
      sliceRef_bytes_length hrV, sliceRef_bytes_length hmV]
  have hU : (v1UcRaw v bs).length = v1UcLen v := by
    unfold v1UcRaw v1UcLen
    simp only [List.length_append, encU64Field_length, encBytesField_length,
      sliceRef_bytes_length hb3V, sliceRef_bytes_length hb4V, sliceRef_bytes_length hb5V]
    by_cases hap : v.authPresent = 1 <;> simp only [hap, ↓reduceIte, encSubMsg_length, hA, List.length_nil] <;> pm_omega
  have hE : (v1EncRaw v bs).length = v1EncLen v := by
    simp only [v1EncRaw, v1EncLen, List.length_append, encU64Field_length,
      encRepSlices_length _ _ _ hvPts, encRepSlices_length _ _ _ hvPol]
  have hD : (v1DecRaw v bs).length = v1DecLen v := by
    unfold v1DecRaw v1DecLen
    simp only [List.length_append, encU64Field_length, encRepSlices_length _ _ _ hvDec]
    rcases (show v.decIsComplete = 0 ∨ v.decIsComplete = 1 by pm_omega) with hc | hc <;> simp [hc]
  unfold SliceRef.Valid at hrV hmV hb3V hb4V hb5V
  have hAbnd : v1AuthLen v ≤ 2 * bs.length + 22 := by
    unfold v1AuthLen; have := bytesFldLen_le v.authRoot.len; have := bytesFldLen_le v.authMac.len; pm_omega
  refine ⟨hA, hU, hE, hD, hAbnd, ?_, ?_, ?_⟩
  · unfold v1UcLen bytesUncondLen lebLen64
    have := u64FldLen_le11 huc_lt; have := bytesFldLen_le v.b3.len; have := bytesFldLen_le v.b4.len
    have := bytesFldLen_le v.b5.len; have := leb_len_mod64 (v1AuthLen v); split_ifs <;> pm_omega
  · unfold v1EncLen; have := u64FldLen_le11 (lt_trans hencIdx_lt (by decide))
    have := repSlicesLen_le v.encPts; have := repSlicesLen_le v.encPolys; pm_omega
  · unfold v1DecLen; have := u64FldLen_le11 (lt_trans hdecNeed_lt (by decide))
    have := u64FldLen_le11 (lt_trans hdecPol_lt (by decide)); have := repSlicesLen_le v.decPts; pm_omega

end PureV1

/-! ## 3. Block lengths, private stream invariants, & compact `SymExec` tactics -/

section Lengths

@[simp] theorem mask64XACode_length : mask64XACode.length = 6 := rfl
@[simp] theorem addMod64Code_length (o : Nat) : (addMod64Code o).length = 12 := by
  simp only [addMod64Code, List.length_append, List.length_cons, List.length_nil, iteCode_length]
@[simp] theorem revSlowInner_length (oI : Nat) : (revSlowInner oI).length = 4 := rfl
@[simp] theorem revSlowCode_length (oS : Nat) : (revSlowCode oS).length = 11 := rfl
@[simp] theorem revNodeBody_length (oB : Nat) : (revNodeBody oB).length = 26 := by
  simp only [revNodeBody, List.length_append, List.length_cons, List.length_nil, revSlowCode_length]
@[simp] theorem revAndSumLoop_length (oL : Nat) : (revAndSumLoop oL).length = 28 := by
  simp only [revAndSumLoop, List.length_cons, List.length_append, List.length_nil, revNodeBody_length]
@[simp] theorem rev3Body_length (oB : Nat) : (rev3Body oB).length = 60 := by
  simp only [rev3Body, List.length_append, List.length_cons, List.length_nil, ldScr_length, stScr_length, revAndSumLoop_length]
@[simp] theorem rev3Loop_length (oL : Nat) : (rev3Loop oL).length = 62 := by
  simp only [rev3Loop, List.length_cons, List.length_append, List.length_nil, rev3Body_length]
@[simp] theorem revAll3Code_length (o : Nat) : (revAll3Code o).length = 85 := by
  simp only [revAll3Code, List.length_append, List.length_cons, List.length_nil, ldSlotHi_length, stScr_length, rev3Loop_length]
@[simp] theorem lebLenCode_length (o : Nat) : (lebLenCode o).length = 10 := rfl
@[simp] theorem u64FldLenCode_length (o : Nat) : (u64FldLenCode o).length = 16 := by
  simp only [u64FldLenCode, List.length_append, List.length_cons, List.length_nil, iteCode_length, lebLenCode_length]
@[simp] theorem bytesFldLenCode_length (o : Nat) : (bytesFldLenCode o).length = 24 := by
  simp only [bytesFldLenCode, List.length_append, List.length_cons, List.length_nil, iteCode_length, mask64XACode_length, lebLenCode_length]
@[simp] theorem add5BytesLenBody_length (oB : Nat) : (add5BytesLenBody oB).length = 61 := by
  simp only [add5BytesLenBody, List.length_append, List.length_cons, List.length_nil, iteCode_length, ldScr_length, stScr_length, bytesFldLenCode_length]
@[simp] theorem add5BytesLenLoop_length (oL : Nat) : (add5BytesLenLoop oL).length = 63 := by
  simp only [add5BytesLenLoop, List.length_cons, List.length_append, List.length_nil, add5BytesLenBody_length]
@[simp] theorem calcAuthAndUcLenCode_length (o : Nat) : (calcAuthAndUcLenCode o).length = 130 := by
  simp only [calcAuthAndUcLenCode, List.length_append, List.length_cons, List.length_nil, iteCode_length,
    ldSlotHi_length, ldScr_length, stScr_length, u64FldLenCode_length, add5BytesLenLoop_length, mask64XACode_length, lebLenCode_length]
@[simp] theorem calcEncDecLenCode_length (o : Nat) : (calcEncDecLenCode o).length = 87 := by
  simp only [calcEncDecLenCode, List.length_append, List.length_cons, List.length_nil, ldSlotHi_length, ldScr_length, stScr_length, u64FldLenCode_length]
@[simp] theorem calcChkBody_length (oB : Nat) : (calcChkBody oB).length = 77 := by
  simp only [calcChkBody, List.length_append, List.length_cons, List.length_nil, iteCode_length,
    ldScr_length, stScr_length, mask64XACode_length, lebLenCode_length, addMod64Code_length]
@[simp] theorem calcChkLoop_length (oL : Nat) : (calcChkLoop oL).length = 79 := by
  simp only [calcChkLoop, List.length_cons, List.length_append, List.length_nil, calcChkBody_length]
@[simp] theorem calcChkLenCode_length (o : Nat) : (calcChkLenCode o).length = 106 := by
  simp only [calcChkLenCode, List.length_append, List.length_cons, List.length_nil, ldSlotHi_length, stScr_length, calcChkLoop_length]
@[simp] theorem openV1OutCode_length (w : Nat) : (openV1OutCode w).length = 25 := rfl
@[simp] theorem closeBytesBlobCode_length : closeBytesBlobCode.length = 7 := rfl
@[simp] theorem emitCByteWriteArm_length : emitCByteWriteArm.length = 21 := rfl
@[simp] theorem emitCByteReg_length (o : Nat) : (emitCByteReg o).length = 25 := by
  simp only [emitCByteReg, List.length_append, List.length_cons, List.length_nil, iteCode_length, emitCByteWriteArm_length]
@[simp] theorem emitCLit_length (t o : Nat) : (emitCLit t o).length = 26 := by
  simp only [emitCLit, List.length_append, List.length_cons, List.length_nil, emitCByteReg_length]
@[simp] theorem emitCVarStep_length : emitCVarStep.length = 10 := rfl
@[simp] theorem emitCVarBody_length (oB : Nat) : (emitCVarBody oB).length = 36 := by
  simp only [emitCVarBody, List.length_append, List.length_cons, List.length_nil, emitCVarStep_length, emitCByteReg_length]
@[simp] theorem emitCVarLoop_length (oL : Nat) : (emitCVarLoop oL).length = 38 := by
  simp only [emitCVarLoop, List.length_cons, List.length_append, List.length_nil, emitCVarBody_length]
@[simp] theorem emitCVar_length (o : Nat) : (emitCVar o).length = 40 := by
  simp only [emitCVar, List.length_append, List.length_cons, List.length_nil, emitCVarLoop_length]
@[simp] theorem emitCU64RegTag_length (o : Nat) : (emitCU64RegTag o).length = 68 := by
  simp only [emitCU64RegTag, List.length_append, List.length_cons, List.length_nil, iteCode_length, emitCByteReg_length, emitCVar_length]
@[simp] theorem emitCSubHdr_length (t s o : Nat) : (emitCSubHdr t s o).length = 75 := by
  simp only [emitCSubHdr, List.length_append, emitCLit_length, ldScr_length, mask64XACode_length, emitCVar_length]
@[simp] theorem emitCFramedPrep_length : emitCFramedPrep.length = 8 := rfl
@[simp] theorem emitCFramedBytes_length (o : Nat) : (emitCFramedBytes o).length = 46 := by
  simp only [emitCFramedBytes, List.length_append, emitCFramedPrep_length, copyLoop_length]
@[simp] theorem emitCSliceUncond_length (o : Nat) : (emitCSliceUncond o).length = 133 := by
  simp only [emitCSliceUncond, List.length_append, List.length_cons, List.length_nil,
    emitCByteReg_length, ldScr_length, mask64XACode_length, emitCVar_length, ldSlotLo_length, emitCFramedBytes_length]
@[simp] theorem emitUc5BytesBody_length (oB : Nat) : (emitUc5BytesBody oB).length = 171 := by
  simp only [emitUc5BytesBody, List.length_append, List.length_cons, List.length_nil,
    iteCode_length, ldScr_length, stScr_length, emitCSliceUncond_length]
@[simp] theorem emitUc5BytesLoop_length (oL : Nat) : (emitUc5BytesLoop oL).length = 173 := by
  simp only [emitUc5BytesLoop, List.length_cons, List.length_append, List.length_nil, emitUc5BytesBody_length]
@[simp] theorem emitV1OuterHdr_length (o : Nat) : (emitV1OuterHdr o).length = 75 := by
  simp only [emitV1OuterHdr, List.length_append, List.length_cons, List.length_nil, ldSlotHi_length, emitCByteReg_length, ldScr_length, emitCVar_length]
@[simp] theorem emitV1UcCode_length (o : Nat) : (emitV1UcCode o).length = 416 := by
  simp only [emitV1UcCode, List.length_append, List.length_cons, List.length_nil, iteCode_length,
    ldSlotHi_length, emitCSubHdr_length, emitCU64RegTag_length, stScr_length, emitUc5BytesLoop_length]
@[simp] theorem repActiveProbe_length : repActiveProbe.length = 11 := rfl
@[simp] theorem emitCRepBody_length (oB : Nat) : (emitCRepBody oB).length = 165 := by
  simp only [emitCRepBody, List.length_append, List.length_cons, List.length_nil,
    ldScr_length, stScr_length, emitCSliceUncond_length, repActiveProbe_length]
@[simp] theorem emitCRepLoop_length (oL : Nat) : (emitCRepLoop oL).length = 167 := by
  simp only [emitCRepLoop, List.length_cons, List.length_append, List.length_nil, emitCRepBody_length]
@[simp] theorem emitCRepSlices_length (o : Nat) : (emitCRepSlices o).length = 184 := by
  simp only [emitCRepSlices, List.length_append, stScr_length, repActiveProbe_length, emitCRepLoop_length]
@[simp] theorem loadDecKeyByte_length : loadDecKeyByte.length = 23 := rfl
@[simp] theorem emitPhaseScBody_length (oB : Nat) : (emitPhaseScBody oB).length = 91 := by
  simp only [emitPhaseScBody, List.length_append, List.length_cons, List.length_nil, ldScr_length, stScr_length, emitCU64RegTag_length]
@[simp] theorem emitPhaseScLoop_length (oL : Nat) : (emitPhaseScLoop oL).length = 93 := by
  simp only [emitPhaseScLoop, List.length_cons, List.length_append, List.length_nil, emitPhaseScBody_length]
@[simp] theorem emitPhaseRepBody_length (oB : Nat) : (emitPhaseRepBody oB).length = 209 := by
  simp only [emitPhaseRepBody, List.length_append, List.length_cons, List.length_nil,
    ldScr_length, stScr_length, emitCRepSlices_length]
@[simp] theorem emitPhaseRepLoop_length (oL : Nat) : (emitPhaseRepLoop oL).length = 211 := by
  simp only [emitPhaseRepLoop, List.length_cons, List.length_append, List.length_nil, emitPhaseRepBody_length]
@[simp] theorem emitEncDecPhaseBody_length (oB : Nat) : (emitEncDecPhaseBody oB).length = 552 := by
  simp only [emitEncDecPhaseBody, List.length_append, List.length_cons, List.length_nil,
    iteCode_length, ldScr_length, stScr_length, ldSlotHi_length, loadDecKeyByte_length,
    emitCByteReg_length, mask64XACode_length, emitCVar_length, emitPhaseScLoop_length,
    emitPhaseRepLoop_length, emitCLit_length]
@[simp] theorem emitEncDecPhaseLoop_length (oL : Nat) : (emitEncDecPhaseLoop oL).length = 554 := by
  simp only [emitEncDecPhaseLoop, List.length_cons, List.length_append, List.length_nil, emitEncDecPhaseBody_length]
@[simp] theorem emitV1EncDecCode_length (o : Nat) : (emitV1EncDecCode o).length = 559 := by
  simp only [emitV1EncDecCode, List.length_append, List.length_cons, List.length_nil, stScr_length, emitEncDecPhaseLoop_length]
@[simp] theorem v1NonZeroArm_length (w o : Nat) : (v1NonZeroArm w o).length = 1490 := by
  simp only [v1NonZeroArm, List.length_append, revAll3Code_length, calcAuthAndUcLenCode_length,
    calcEncDecLenCode_length, calcChkLenCode_length, openV1OutCode_length, emitV1OuterHdr_length,
    emitV1UcCode_length, emitV1EncDecCode_length, closeBytesBlobCode_length]
@[simp] theorem v1EmptyArm_length : v1EmptyArm.length = 14 := rfl
@[simp] theorem v1NoneArm_length : v1NoneArm.length = 7 := rfl
@[simp] public theorem buildOptV1Code_length (w o : Nat) : (buildOptV1Code w o).length = 1523 := by
  simp only [buildOptV1Code, List.length_append, List.length_cons, List.length_nil, iteCode_length,
    ldSlotHi_length, v1NonZeroArm_length, v1EmptyArm_length, v1NoneArm_length]

end Lengths

local macro "v1_len" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [List.length_append, List.length_cons, List.length_nil, BitCopy.wrCode_length,
    iteCode_length, ldScr_length, stScr_length, ldSlotHi_length, ldSlotLo_length,
    mask64XACode_length, addMod64Code_length, lebLenCode_length, u64FldLenCode_length,
    bytesFldLenCode_length, add5BytesLenLoop_length, calcAuthAndUcLenCode_length,
    calcEncDecLenCode_length, calcChkLoop_length, calcChkLenCode_length, revSlowCode_length,
    revAndSumLoop_length, rev3Loop_length, revAll3Code_length, copyLoop_length,
    openV1OutCode_length, closeBytesBlobCode_length, emitCByteWriteArm_length, emitCByteReg_length,
    emitCLit_length, emitCVarStep_length, emitCVar_length, emitCU64RegTag_length,
    emitCSubHdr_length, emitCFramedPrep_length, emitCFramedBytes_length, emitCSliceUncond_length,
    emitUc5BytesBody_length, emitUc5BytesLoop_length, emitV1OuterHdr_length, emitV1UcCode_length,
    repActiveProbe_length, emitCRepBody_length, emitCRepLoop_length, emitCRepSlices_length,
    loadDecKeyByte_length, emitPhaseScLoop_length, emitPhaseRepBody_length, emitPhaseRepLoop_length,
    emitEncDecPhaseBody_length, emitEncDecPhaseLoop_length, emitV1EncDecCode_length,
    v1NonZeroArm_length, v1EmptyArm_length, v1NoneArm_length] $(loc)?)

local macro "dscr" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| try dsimp only [sRem, sCur, sPtsFwd, sPolFwd, sDecFwd, sPtsSum, sPolSum, sDecSum,
    sAuthL, sUcL, sEncL, sDecL, sChkL, sTmp0, sTmp1, sTmp2, sTmp3, sTmp4, sLnkTl, sLnkIdx,
    sSide, sSndOpt, sRes] $(loc)?)
local macro "somega" : tactic => `(tactic| first | pm_omega | (dscr; pm_omega))
local macro "sdec" : tactic => `(tactic| decide)
local macro "upd_o" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| (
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
local macro "vk_upds" h:term : tactic =>
  `(tactic| ((try repeat' (refine vk_upd ?_ (by decide) (by decide))); exact $h))

section Helpers

theorem hm64_val : (1 <<< 63 + (1 <<< 63 - 1) : Nat) = 2 ^ 64 - 1 := by decide
abbrev mk0 : Nat := 1
abbrev mk14 : Nat := 24579
abbrev mk15 : Nat := 57347
abbrev mk16 : Nat := 122883
abbrev mk29 : Nat := 1610735619
abbrev mk30 : Nat := 2013519875
abbrev mkAU : Nat := 770
abbrev mkED : Nat := 3072
abbrev mkCh : Nat := 61442

theorem cnd_eq {c : RAMCfg numRegs} {r1 r2 : Fin numRegs} {a b : Nat}
    (h1 : c.data.regs r1 = a) (h2 : c.data.regs r2 = b) :
    condHolds c (.eq r1 r2) = true ↔ a = b := by simp only [condHolds, h1, h2, decide_eq_true_eq]

theorem cnd_lt {c : RAMCfg numRegs} {r1 r2 : Fin numRegs} {a b : Nat}
    (h1 : c.data.regs r1 = a) (h2 : c.data.regs r2 = b) :
    condHolds c (.lt r1 r2) = true ↔ a < b := by simp only [condHolds, h1, h2, decide_eq_true_eq]

theorem outInv_of_agree {fp hp hpDyn q0 hp_cur hp_next : Nat} {m_in : Nat → Nat}
    {c c' : RAMCfg numRegs} (hI : OutInv fp hp hpDyn q0 m_in hp_cur c) (hq : c'.queries = q0)
    (hfp : c'.data.regs regFp = fp) (hhp : c'.data.regs regHp = hp_next)
    (hxF : c'.data.regs xF = hp + 128) (hle : hpDyn + 5 ≤ hp_next)
    (hlo : ∀ z, z < hpDyn + 5 → z ≠ hp + 128 → z ≠ hpDyn + 1 → c'.data.mem z = c.data.mem z) :
    OutInv fp hp hpDyn q0 m_in hp_next c' := by
  have := hI.hhd
  exact ⟨hq, hfp, hhp, hxF, hI.hhd, hle,
    (hlo _ (by somega) (by somega) (by somega)).trans hI.hsR,
    (hlo _ (by pm_omega) (by pm_omega) (by pm_omega)).trans hI.hm0,
    (hlo _ (by pm_omega) (by pm_omega) (by pm_omega)).trans hI.hm2,
    fun z hz => (hlo z (by pm_omega) (by pm_omega) (by pm_omega)).trans (hI.hlo z hz),
    fun z hz1 hz2 => (hlo z (by pm_omega) (by pm_omega) (by pm_omega)).trans (hI.hch z hz1 hz2)⟩

theorem outInv_lo_sub {fp hp hpDyn q0 hp_cur k : Nat} {m_in : Nat → Nat} {c : RAMCfg numRegs}
    (hI : OutInv fp hp hpDyn q0 m_in hp_cur c) (hk : k < 128) :
    c.data.mem (hp + 128 - (128 - k)) = m_in (hp + k) := by
  rw [show hp + 128 - (128 - k) = hp + k by pm_omega]; exact hI.hlo _ (by pm_omega)

theorem fits_rev_of_emit {w hp_rev z : Nat} (hfh : Fits w (hp_rev + 2 + 576000 / w + 1))
    (hz : z ≤ hp_rev + 2) : Fits w z :=
  fits_mono hfh (Nat.le_trans hz (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))

def V1Chains (C : OutCtx) (hp_rev : Nat) (v1 : FlatV1) (m : Nat → Nat) : Prop :=
  SliceChain m (C.hpDyn + 5) hp_rev (m (C.hp + 128 + sPtsFwd)) v1.encPts ∧
  SliceChain m (C.hpDyn + 5) hp_rev (m (C.hp + 128 + sPolFwd)) v1.encPolys ∧
  SliceChain m (C.hpDyn + 5) hp_rev (m (C.hp + 128 + sDecFwd)) v1.decPts

theorem v1Chains_of_vk {C : OutCtx} {hp_rev hi mask : Nat} {v1 : FlatV1} {m1 m2 : Nat → Nat}
    (h : V1Chains C hp_rev v1 m1) (hk : V1Keep C.hp hi mask m1 m2) (hhd : C.hp + 256 ≤ C.hpDyn)
    (hhi : hp_rev ≤ hi) (hcur : C.hpDyn + 5 ≤ hp_rev)
    (h2 : mask.testBit sPtsFwd = false := by decide) (h3 : mask.testBit sPolFwd = false := by decide)
    (h4 : mask.testBit sDecFwd = false := by decide) : V1Chains C hp_rev v1 m2 :=
  have hag := vk_agree (lo := C.hpDyn + 5) (hi' := hp_rev) hk (by pm_omega) hhi
  ⟨(vk_slot hk (by somega) h2).symm ▸ sliceChain_mono h.1 le_rfl le_rfl hag,
   (vk_slot hk (by somega) h3).symm ▸ sliceChain_mono h.2.1 le_rfl le_rfl hag,
   (vk_slot hk (by somega) h4).symm ▸ sliceChain_mono h.2.2 le_rfl le_rfl hag⟩

theorem frame_byte_testBit (b : BitVec 8) (t : Nat) (ht : t < 9) :
    (2 * b.toNat + 1).testBit t =
      (fl [b])[t]'(by rw [fl_length]; simp only [List.length_singleton, Nat.mul_one]; exact ht) := by
  have heq : fl [b] = true :: BitCodec.encode b := by simp only [fl_cons, fl_nil, List.append_nil]
  simp only [heq]
  rcases t with _ | t'
  · rw [frame_testBit_zero]; rfl
  · rw [frame_testBit_succ, List.getElem_cons_succ]
    have hgd := Computational.Proofs.WordRAM.Compile.Templates.ConvFin.encode_bv_getD b t'
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [enc8_length]; pm_omega), Option.getD_some] at hgd
    rw [hgd, BitVec.getLsbD, Nat.testBit]

structure V1Stream (w : Nat) (C : OutCtx) (hp_rev : Nat) (xs : Bytes) (c : RAMCfg numRegs) : Prop where
  hI    : OI C hp_rev c
  hB    : BitRegs w c
  hd1   : c.data.mem (C.hpDyn + 1) = hp_rev
  hr0   : c.data.mem hp_rev = hp_rev + 1
  hxD   : c.data.regs xD = hp_rev + 2
  hxP   : c.data.regs xP = 9 * (xs.take 64000).length
  hsRem : c.data.mem (C.hp + 128) = 64000 - xs.length
  hbits : ∀ i (hi : i < 9 * (xs.take 64000).length),
    sb w c.data.mem (hp_rev + 2) i = (fl (xs.take 64000))[i]'(by rw [fl_length]; exact hi)
  hinv  : c.data.mem (hp_rev + 2 + (9 * (xs.take 64000).length) / w) < 2 ^ ((9 * (xs.take 64000).length) % w)

theorem v1Stream_goto {w hp_rev : Nat} {C : OutCtx} {xs : Bytes} (c : RAMCfg numRegs) (pc' : Nat)
    (h : V1Stream w C hp_rev xs c) : V1Stream w C hp_rev xs (goto c pc') :=
  ⟨outInv_goto c pc' h.hI, bitRegs_goto c pc' h.hB, h.hd1, h.hr0, h.hxD, h.hxP, h.hsRem, h.hbits, h.hinv⟩

theorem v1Stream_repc {w hp_rev pc' t' : Nat} {C : OutCtx} {xs : Bytes} {c : RAMCfg numRegs}
    (h : V1Stream w C hp_rev xs c) : V1Stream w C hp_rev xs { c with pc := pc', time := t' } :=
  ⟨outInv_repc h.hI, ⟨h.hB.hW, h.hB.hM, h.hB.hB⟩, h.hd1, h.hr0, h.hxD, h.hxP, h.hsRem, h.hbits, h.hinv⟩

theorem v1Stream_sym_ns {w hp_rev : Nat} {C : OutCtx} {xs : Bytes} {regs : SymRegs numRegs}
    {c c1 : RAMCfg numRegs} (hV : V1Stream w C hp_rev xs c) (hq : c1.queries = c.queries)
    (hr : c1.data.regs = SymRegs.eval regs c.data) (hm : c1.data.mem = c.data.mem)
    (hfp : SymRegs.hasReg regs regFp = false := by rfl) (hhp : SymRegs.hasReg regs regHp = false := by rfl)
    (hxF : SymRegs.hasReg regs xF = false := by rfl) (hW : SymRegs.hasReg regs xW = false := by rfl)
    (hM : SymRegs.hasReg regs xMask = false := by rfl) (hB : SymRegs.hasReg regs xB = false := by rfl)
    (hD : SymRegs.hasReg regs xD = false := by rfl) (hP : SymRegs.hasReg regs xP = false := by rfl) :
    V1Stream w C hp_rev xs c1 :=
  ⟨outInv_sym_ns hV.hI hq hr hm hfp hhp hxF, bitRegs_sym_keep hV.hB hr hW hM hB,
   hm ▸ hV.hd1, hm ▸ hV.hr0, (csym_reg_keep hr xD hD).trans hV.hxD,
   (csym_reg_keep hr xP hP).trans hV.hxP, hm ▸ hV.hsRem, by simpa only [hm] using hV.hbits, hm ▸ hV.hinv⟩

theorem v1Stream_sym_scr {w hp_rev : Nat} {C : OutCtx} {xs : Bytes} {regs : SymRegs numRegs}
    {c c1 : RAMCfg numRegs} (hV : V1Stream w C hp_rev xs c) (hq : c1.queries = c.queries)
    (hr : c1.data.regs = SymRegs.eval regs c.data)
    (hk : ∀ z, ¬(C.hp + 128 + 1 ≤ z ∧ z < C.hp + 128 + sRes) → c1.data.mem z = c.data.mem z)
    (hfp : SymRegs.hasReg regs regFp = false := by rfl) (hhp : SymRegs.hasReg regs regHp = false := by rfl)
    (hxF : SymRegs.hasReg regs xF = false := by rfl) (hW : SymRegs.hasReg regs xW = false := by rfl)
    (hM : SymRegs.hasReg regs xMask = false := by rfl) (hB : SymRegs.hasReg regs xB = false := by rfl)
    (hD : SymRegs.hasReg regs xD = false := by rfl) (hP : SymRegs.hasReg regs xP = false := by rfl) :
    V1Stream w C hp_rev xs c1 := by
  have hhd := hV.hI.hhd; have hcur := hV.hI.hcur; dsimp only [sRes] at *
  exact ⟨outInv_sym_scr hV.hI hq hr (fun z hz => hk z (by dsimp only [sRes] at hz; pm_omega)) hfp hhp hxF,
    bitRegs_sym_keep hV.hB hr hW hM hB, (hk _ (by pm_omega)).trans hV.hd1, (hk _ (by pm_omega)).trans hV.hr0,
    (csym_reg_keep hr xD hD).trans hV.hxD, (csym_reg_keep hr xP hP).trans hV.hxP, (hk _ (by pm_omega)).trans hV.hsRem,
    fun i hi => by unfold sb; rw [hk _ (by generalize i / w = q; pm_omega)]; exact hV.hbits i hi,
    by rw [hk _ (by generalize (9 * (xs.take 64000).length) / w = q; pm_omega)]; exact hV.hinv⟩

theorem v1Stream_append_of_clamped {w hp_rev : Nat} {C : OutCtx} {xs : Bytes} {c : RAMCfg numRegs}
    (ys : Bytes) (hge : 64000 ≤ xs.length) (hV : V1Stream w C hp_rev xs c) :
    V1Stream w C hp_rev (xs ++ ys) c := by
  have htk : (xs ++ ys).take 64000 = xs.take 64000 := by
    rw [List.take_append, show 64000 - xs.length = 0 by pm_omega, List.take_zero, List.append_nil]
  have hrem : 64000 - (xs ++ ys).length = 64000 - xs.length := by rw [List.length_append]; pm_omega
  exact ⟨hV.hI, hV.hB, hV.hd1, hV.hr0, hV.hxD, by simpa only [htk] using hV.hxP,
    by rw [hrem]; exact hV.hsRem, by simpa only [htk] using hV.hbits, by simpa only [htk] using hV.hinv⟩

structure EmitCtx (w : Nat) where
  C : OutCtx
  hb0 : Nat
  dst : Nat
  x : Nat
  hp_rev : Nat
  B0 : Nat
  m0 : Nat → Nat
  bs : Bytes
  v1 : FlatV1
  hw : 64 ≤ w
  hEnv : BlobEnv w hb0 C.fp dst C.hp x m0 C.m_in bs
  hv1V : v1.Valid bs.length
  hS : V1Slots C.m_in C.hp v1
  hfh : Fits w (hp_rev + 2 + 576000 / w + 1)
  hB : hp_rev + 2 + 576000 / w + 1 < B0

theorem EmitCtx.hw0 {w : Nat} (E : EmitCtx w) : 0 < w := by have := E.hw; pm_omega
theorem EmitCtx.hBr {w : Nat} (E : EmitCtx w) : E.hp_rev + 2 < E.B0 := by
  have := E.hB; generalize 576000 / w = q at this; pm_omega
theorem EmitCtx.hfr {w : Nat} (E : EmitCtx w) : Fits w E.hp_rev := fits_rev_of_emit E.hfh (by pm_omega)
abbrev VS {w : Nat} (E : EmitCtx w) (xs : Bytes) := V1Stream w E.C E.hp_rev xs
abbrev VKM {w : Nat} (E : EmitCtx w) (mask : Nat) := V1Keep E.C.hp (E.hp_rev + 2) mask

theorem list_drop_take_succ {α : Type} (l : List α) {s i : Nat} (h1 : s ≤ i) (h2 : i < l.length) :
    (l.drop s).take (i + 1 - s) = (l.drop s).take (i - s) ++ [l[i]'h2] := by
  rw [show i + 1 - s = (i - s) + 1 by pm_omega, List.take_add_one,
    List.getElem?_eq_getElem (by rw [List.length_drop]; pm_omega), List.getElem_drop, Option.toList_some]
  simp only [show s + (i - s) = i by pm_omega]

theorem flatMap_take_le {α β : Type} (f : α → List β) (l : List α) (n : Nat) :
    ((l.take n).flatMap f).length ≤ (l.flatMap f).length := by
  conv_rhs => rw [← List.take_append_drop n l, List.flatMap_append, List.length_append]
  exact Nat.le_add_right _ _

theorem blkL {p : RAMProgram numRegs} {o oB : Nat} {a b : List (RAMInstr numRegs)}
    (h : BlockAt p o (a ++ b)) (ho : o + a.length = oB := by v1_len; try pm_omega) :
    BlockAt p o a ∧ BlockAt p oB b := blkSplit (oB := oB) h ho
theorem blkT2 {p : RAMProgram numRegs} {o oB : Nat} {x a b : List (RAMInstr numRegs)}
    (h : BlockAt p o (x ++ a ++ b)) (ho : o + x.length = oB := by v1_len; try pm_omega) :
    BlockAt p o x ∧ BlockAt p oB (a ++ b) := blkSplit (oB := oB) (by simpa only [List.append_assoc] using h) ho
theorem blkT3 {p : RAMProgram numRegs} {o oB : Nat} {x a b c : List (RAMInstr numRegs)}
    (h : BlockAt p o (x ++ a ++ b ++ c)) (ho : o + x.length = oB := by v1_len; try pm_omega) :
    BlockAt p o x ∧ BlockAt p oB (a ++ b ++ c) := blkSplit (oB := oB) (by simpa only [List.append_assoc] using h) ho
theorem blkT4 {p : RAMProgram numRegs} {o oB : Nat} {x a b c d : List (RAMInstr numRegs)}
    (h : BlockAt p o (x ++ a ++ b ++ c ++ d)) (ho : o + x.length = oB := by v1_len; try pm_omega) :
    BlockAt p o x ∧ BlockAt p oB (a ++ b ++ c ++ d) := blkSplit (oB := oB) (by simpa only [List.append_assoc] using h) ho
theorem blkT6 {p : RAMProgram numRegs} {o oB : Nat} {x a b c d e f : List (RAMInstr numRegs)}
    (h : BlockAt p o (x ++ a ++ b ++ c ++ d ++ e ++ f)) (ho : o + x.length = oB := by v1_len; try pm_omega) :
    BlockAt p o x ∧ BlockAt p oB (a ++ b ++ c ++ d ++ e ++ f) := blkSplit (oB := oB) (by simpa only [List.append_assoc] using h) ho
theorem blkT7 {p : RAMProgram numRegs} {o oB : Nat} {x a b c d e f g : List (RAMInstr numRegs)}
    (h : BlockAt p o (x ++ a ++ b ++ c ++ d ++ e ++ f ++ g)) (ho : o + x.length = oB := by v1_len; try pm_omega) :
    BlockAt p o x ∧ BlockAt p oB (a ++ b ++ c ++ d ++ e ++ f ++ g) := blkSplit (oB := oB) (by simpa only [List.append_assoc] using h) ho
theorem blkT9 {p : RAMProgram numRegs} {o oB : Nat} {x a b c d e f g h1 i : List (RAMInstr numRegs)}
    (h : BlockAt p o (x ++ a ++ b ++ c ++ d ++ e ++ f ++ g ++ h1 ++ i)) (ho : o + x.length = oB := by v1_len; try pm_omega) :
    BlockAt p o x ∧ BlockAt p oB (a ++ b ++ c ++ d ++ e ++ f ++ g ++ h1 ++ i) := blkSplit (oB := oB) (by simpa only [List.append_assoc] using h) ho

end Helpers

local macro "oi_scr" hI:term:max hq:term:max hr:term:max hm:term:max : term =>
  `(outInv_sym_scr $hI $hq $hr (fun z hz => by dsimp only [sRes] at hz; have _hm := $hm; rw [_hm]; upd_o; try rfl))
local macro "vs_scr" hV:term:max hq:term:max hr:term:max hm:term:max : term =>
  `(v1Stream_sym_scr $hV $hq $hr (fun z hz => by dsimp only [sRes] at hz; have _hm := $hm; rw [_hm]; upd_o; try rfl))
local macro "rk" hr:term:max r:term:max h:term:max : term => `((csym_reg_keep $hr $r).trans $h)
local macro "vks" hk:term:max h:term:max : term => `((vk_slot $hk (by somega)).trans $h)

/-! ## 4. Unified Stage 1a/1b/1c deterministic proofs -/

section DetV1

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}
  {E : EmitCtx w}

local notation "sAt" s:max => E.C.hp + 128 + s
local notation "DA" o:max L:max c:max Post:max T:max => DetTAt (spec := spec) w M p o L c Post T E.B0
local notation "DB" o:max L:max Pre:max Post:max T:max => DetTB (spec := spec) w M p o L Pre Post T (fun _ => E.B0)

theorem ite_step (P : Prop) [Decidable P] (Mid : RAMCfg numRegs → Prop) (le lt tI : Nat)
    {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)} {o o1 L T : Nat} {c : RAMCfg numRegs}
    {Post : RAMCfg numRegs → Prop} (hb : BlockAt p o1 (iteCode cnd e t o1))
    (hc : condHolds c cnd = true ↔ P)
    (hT : P → BlockAt p (o1 + le + 2) t → DA (o1 + le + 2) lt (goto c (o1 + le + 2)) Mid (tI - 1))
    (hE : ¬ P → BlockAt p (o1 + 1) e →
      DA (o1 + 1) le (goto c (o1 + 1)) (fun c1 => Mid (goto c1 (o1 + (le + 2 + lt)))) (tI - 2))
    (hCont : ∀ c1, Mid c1 → DA (o1 + (le + 2 + lt)) (L - (le + 2 + lt)) c1 Post (T - tI))
    (hle : e.length = le := by v1_len) (hlt : t.length = lt := by v1_len)
    (ho : o1 = o := by omega) (hL : le + 2 + lt ≤ L := by omega) (hT2 : 2 ≤ tI := by omega)
    (htI : tI ≤ T := by omega) : DA o L c Post T :=
  detTAt_step (detTAt_ite_cases P hb hc (fun hP h => hle ▸ hlt ▸ hT hP (hle ▸ h))
    (fun hP h => hle ▸ hlt ▸ hE hP h) rfl (by rw [hle, hlt]) hT2) ho hCont hL htI

local macro "oi_go" n:term:max hb:term:max hI:term:max "[" rs:Lean.Parser.Tactic.simpLemma,* "]"
    " => " c1:ident hI1:ident hr1:ident hm1:ident : tactic =>
  `(tactic| (
    refine detTAt_csym_ns $n $hb (by csym_run)
      (by have := ($hI).hhd; have := ($hI).hcur; have := E.hw; have := E.hfr; csym_eval [$rs,*]; fits_o E.hw E.hfr)
      (by have := ($hI).hhd; have := ($hI).hcur; have := E.hBr; csym_eval [$rs,*]; t_o)
      (fun $c1 hq_ $hr1 $hm1 => ?_)
    have $hI1 := outInv_sym_ns $hI hq_ $hr1 $hm1))

local macro "oi_st" n:term:max hb:term:max hI:term:max "[" rs:Lean.Parser.Tactic.simpLemma,* "]"
    " => " c1:ident hI1:ident hr1:ident hm1:ident : tactic =>
  `(tactic| (
    refine detTAt_csym $n $hb (by csym_run)
      (by have := ($hI).hhd; have := ($hI).hcur; have := E.hw; have := E.hfr; csym_eval [$rs,*]; fits_o E.hw E.hfr)
      (by have := ($hI).hhd; have := ($hI).hcur; have := E.hBr; csym_eval [$rs,*]; t_o)
      (fun $c1 hq_ $hr1 $hm1 => ?_)
    csym_eval [$rs,*] at $hm1:ident
    have $hI1 := oi_scr $hI hq_ $hr1 $hm1))

local macro "vs_go" n:term:max hb:term:max hV:term:max "[" rs:Lean.Parser.Tactic.simpLemma,* "]"
    " => " c1:ident hV1:ident hr1:ident hm1:ident : tactic =>
  `(tactic| (
    refine detTAt_csym_ns $n $hb (by csym_run)
      (by have := ($hV).hI.hhd; have := ($hV).hI.hcur; have := E.hw; have := E.hfr; csym_eval [$rs,*]; fits_o E.hw E.hfr)
      (by have := ($hV).hI.hhd; have := ($hV).hI.hcur; have := E.hBr; csym_eval [$rs,*]; t_o)
      (fun $c1 hq_ $hr1 $hm1 => ?_)
    have $hV1 := v1Stream_sym_ns $hV hq_ $hr1 $hm1))

local macro "vs_st" n:term:max hb:term:max hV:term:max "[" rs:Lean.Parser.Tactic.simpLemma,* "]"
    " => " c1:ident hV1:ident hr1:ident hm1:ident : tactic =>
  `(tactic| (
    refine detTAt_csym $n $hb (by csym_run)
      (by have := ($hV).hI.hhd; have := ($hV).hI.hcur; have := E.hw; have := E.hfr; csym_eval [$rs,*]; fits_o E.hw E.hfr)
      (by have := ($hV).hI.hhd; have := ($hV).hI.hcur; have := E.hBr; csym_eval [$rs,*]; t_o)
      (fun $c1 hq_ $hr1 $hm1 => ?_)
    csym_eval [$rs,*] at $hm1:ident
    have $hV1 := vs_scr $hV hq_ $hr1 $hm1))

local macro "vs_st_end" hb:term:max hV:term:max "[" rs:Lean.Parser.Tactic.simpLemma,* "]"
    " => " c1:ident hV1:ident hr1:ident hm1:ident : tactic =>
  `(tactic| (
    refine detTAt_csym_end $hb (by csym_run)
      (by have := ($hV).hI.hhd; have := ($hV).hI.hcur; have := E.hw; have := E.hfr; csym_eval [$rs,*]; fits_o E.hw E.hfr)
      (by have := ($hV).hI.hhd; have := ($hV).hI.hcur; have := E.hBr; csym_eval [$rs,*]; t_o)
      (fun $c1 hq_ $hr1 $hm1 => ?_)
    csym_eval [$rs,*] at $hm1:ident
    have $hV1 := vs_scr $hV hq_ $hr1 $hm1))

theorem for_u2u4 {oL lb lo hi L T : Nat} {Inv : Nat → RAMCfg numRegs → Prop} {cost : Nat → Nat}
    {c0 : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (hbr : p[oL]? = some (.branch (.eq u2 u4) (oL + lb + 2)))
    (hjmp : p[oL + 1 + lb]? = some (.jump oL)) (hlo : lo ≤ hi)
    (hu20 : c0.data.regs u2 = lo) (hu40 : c0.data.regs u4 = hi) (hInv0 : Inv lo c0)
    (hc_end : 1 ≤ cost hi)
    (hStep : ∀ idx, lo ≤ idx → idx < hi → ∃ tB, tB + 2 + cost (idx + 1) ≤ cost idx ∧
      ∀ c, Inv idx c → DA (oL + 1) lb c
        (fun c1 => c1.data.regs u2 = idx + 1 ∧ c1.data.regs u4 = hi ∧ Inv (idx + 1) c1) tB)
    (hDone : ∀ c, Inv hi c → DA (oL + (lb + 2)) (L - (lb + 2)) c Post (T - cost lo))
    (hGoto : ∀ idx c pc', Inv idx c → Inv idx (goto c pc'))
    (hL : lb + 2 ≤ L := by omega) (hT : cost lo ≤ T := by omega) : DA oL L c0 Post T :=
  detTAt_for (.eq u2 u4) lo hi (fun idx c => c.data.regs u2 = idx ∧ c.data.regs u4 = hi ∧ Inv idx c)
    cost hbr hjmp (fun idx c pc' ⟨h2, h4, hv⟩ => ⟨h2, h4, hGoto idx c pc' hv⟩)
    hlo ⟨hu20, hu40, hInv0⟩ hc_end (fun _ ⟨h2, h4, _⟩ => by simp only [condHolds, h2, h4, decide_true])
    (fun idx h1 h2 => let ⟨tB, ht, hb⟩ := hStep idx h1 h2
      ⟨fun _ ⟨h2', h4', _⟩ => by simp only [condHolds, h2', h4', decide_eq_false_iff_not]; pm_omega,
        tB, ht, fun c ⟨_, _, hv⟩ => hb c hv⟩)
    (fun c ⟨_, _, hv⟩ => hDone c hv) rfl hL hT

theorem for_u2u4_fixed {oL lb lo hi L tB T : Nat} {Inv : Nat → RAMCfg numRegs → Prop}
    {c0 : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (hbr : p[oL]? = some (.branch (.eq u2 u4) (oL + lb + 2)))
    (hjmp : p[oL + 1 + lb]? = some (.jump oL)) (hlo : lo ≤ hi)
    (hu20 : c0.data.regs u2 = lo) (hu40 : c0.data.regs u4 = hi) (hInv0 : Inv lo c0)
    (hStep : ∀ idx, lo ≤ idx → idx < hi → ∀ c, Inv idx c →
      DA (oL + 1) lb c (fun c1 => c1.data.regs u2 = idx + 1 ∧ c1.data.regs u4 = hi ∧ Inv (idx + 1) c1) tB)
    (hDone : ∀ c, Inv hi c → DA (oL + (lb + 2)) (L - (lb + 2)) c Post (T - ((hi - lo) * (tB + 2) + 1)))
    (hGoto : ∀ idx c pc', Inv idx c → Inv idx (goto c pc'))
    (hL : lb + 2 ≤ L := by omega) (hT : (hi - lo) * (tB + 2) + 1 ≤ T := by omega) : DA oL L c0 Post T :=
  for_u2u4 (cost := fun i => (hi - i) * (tB + 2) + 1) hbr hjmp hlo hu20 hu40 hInv0 (by pm_omega)
    (fun idx h1 h2 => ⟨tB, by rw [show hi - idx = (hi - (idx + 1)) + 1 by pm_omega, Nat.add_mul, Nat.one_mul]; pm_omega,
      hStep idx h1 h2⟩) hDone hGoto hL hT

theorem vs_ldHi_c0 {o o1 L T k : Nat} {xs : Bytes} {c : RAMCfg numRegs}
    {Post : RAMCfg numRegs → Prop} (hb : BlockAt p o1 (ldSlotHi k xA +++ [.const u1 0]))
    (hV : VS E xs c) (hk : k < 128)
    (hCont : ∀ c1, VS E xs c1 → c1.data.regs xA = E.C.m_in (E.C.hp + k) → c1.data.regs u1 = 0 →
      c1.data.mem = c.data.mem → DA (o1 + 4) (L - 4) c1 Post (T - 4))
    (ho : o1 = o := by omega) (hL : 4 ≤ L := by omega) (hT : 4 ≤ T := by omega) : DA o L c Post T := by
  subst ho
  have hsl := outInv_lo_sub hV.hI hk
  vs_go 4 hb hV [hV.hI.hxF] => c1 hV1 hr1 hm1
  exact hCont c1 hV1 (by csym_reg hr1 [hV.hI.hxF, hsl]) (by csym_reg hr1 []) hm1

/-! ### Stage 1a (`revAll3_detTB`) & Stage 1b (`calc*Len_detTB`) -/

def RevConsts (c : RAMCfg numRegs) : Prop :=
  c.data.regs u4 = 0 ∧ c.data.regs u5 = 1 ∧ c.data.regs xW = 2 ∧
  c.data.regs xMask = 3 ∧ c.data.regs xB = 128

theorem revConsts_sym {regs : SymRegs numRegs} {c c1 : RAMCfg numRegs}
    (hR : RevConsts c) (hr : c1.data.regs = SymRegs.eval regs c.data)
    (h4 : SymRegs.hasReg regs u4 = false := by rfl) (h5 : SymRegs.hasReg regs u5 = false := by rfl)
    (hW : SymRegs.hasReg regs xW = false := by rfl) (hM : SymRegs.hasReg regs xMask = false := by rfl)
    (hB : SymRegs.hasReg regs xB = false := by rfl) : RevConsts c1 :=
  ⟨(csym_reg_keep hr u4 h4).trans hR.1, (csym_reg_keep hr u5 h5).trans hR.2.1,
   (csym_reg_keep hr xW hW).trans hR.2.2.1, (csym_reg_keep hr xMask hM).trans hR.2.2.2.1,
   (csym_reg_keep hr xB hB).trans hR.2.2.2.2⟩

theorem addMod64_detTB {o hp_cur a b : Nat} (hb : BlockAt p o (addMod64Code o))
    (ha : a < 2 ^ 64) (hb_lt : b < 2 ^ 64) :
    DB o 12 (fun c => OI E.C hp_cur c ∧ c.data.regs xA = a ∧ c.data.regs xS = b)
      (fun c c' => OI E.C hp_cur c' ∧ c'.data.mem = c.data.mem ∧ c'.data.regs xA = (a + b) % 2 ^ 64) 12 := by
  obtain ⟨hbPre, hbIte⟩ := blkL (oB := o + 6) (hb : BlockAt p o _) rfl
  refine detTAt_intro fun c ⟨hI, hxA, hxS⟩ =>
    detTAt_csym_ns 6 hbPre (by csym_run) (by csym_eval [hxA, hm64_val]; fits_o E.hw (fits_64 E.hw ha))
      (by exact True.intro) fun c1 hq1 hr1 hm1 => ?_
  have hI1 := outInv_sym_ns hI hq1 hr1 hm1
  have hu2_1 : c1.data.regs u2 = (2 ^ 64 - 1) - a := by csym_reg hr1 [hxA, hm64_val]
  have hxA1 := rk hr1 xA hxA; have hxS1 := rk hr1 xS hxS
  refine detTAt_ite_cases ((2 ^ 64 - 1) - a < b) hbIte (cnd_lt hu2_1 hxS1)
    (fun hlt hbT => by
      have hmod : b - ((2 ^ 64 - 1) - a) - 1 = (a + b) % 2 ^ 64 := by
        conv_rhs => rw [show a + b = (a + b - 2 ^ 64) + 2 ^ 64 by pm_omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by pm_omega)]
        pm_omega
      exact detTAt_csym_ns_end hbT (by csym_run) (by csym_eval [goto, hu2_1, hxS1]; fits_o E.hw (fits_64 E.hw hb_lt))
        (by exact True.intro) (fun _ hq2 hr2 hm2 =>
          ⟨outInv_sym_ns (outInv_goto _ _ hI1) hq2 hr2 hm2, hm2.trans hm1, by csym_reg hr2 [hu2_1, hxS1, hmod]⟩)
        (hT := by simp only [List.length_cons, List.length_nil]; pm_omega))
    (fun hge hbE => detTAt_csym_ns_end hbE (by csym_run)
      (by csym_eval [goto, hxA1, hxS1]; exact fits_64 E.hw (by pm_omega)) (by exact True.intro)
      (fun _ hq2 hr2 hm2 => ⟨outInv_goto _ _ (outInv_sym_ns (outInv_goto _ _ hI1) hq2 hr2 hm2),
        hm2.trans hm1, by csym_reg hr2 [hxA1, hxS1, Nat.mod_eq_of_lt (by pm_omega : a + b < 2 ^ 64)]⟩)
      (hT := by simp only [List.length_cons, List.length_nil]; pm_omega))

theorem revSlow_detTB {oS hp_cur acc0 L next_ptr fwd_ptr : Nat}
    (hb : BlockAt p oS (revSlowCode oS)) (hfP : Fits w (acc0 + bytesUncondLen L)) :
    DB oS 11
      (fun c => OI E.C hp_cur c ∧ RevConsts c ∧ c.data.regs u2 = L ∧ c.data.regs xA = next_ptr ∧
        c.data.regs xD = fwd_ptr ∧ c.data.regs xP = acc0 + L + 2)
      (fun c c' => OI E.C hp_cur c' ∧ c'.data.mem = c.data.mem ∧ RevConsts c' ∧
        c'.data.regs xA = next_ptr ∧ c'.data.regs xD = fwd_ptr ∧ c'.data.regs xP = acc0 + bytesUncondLen L) 44 := by
  set n := L % 2 ^ 64; set K := lebLen n - 1
  have hn_lt : n < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have hK_le : K ≤ 9 := by have := leb_len_u64 hn_lt; rw [leb_length_eq_lebLen] at this; pm_omega
  have hbu_eq : acc0 + L + 2 + K = acc0 + bytesUncondLen L := by
    unfold bytesUncondLen lebLen64; rw [leb_length_eq_lebLen]; have := lebLen_pos n; dsimp only [n, K] at *; pm_omega
  obtain ⟨hbPre, hbLoop⟩ := blkL (oB := oS + 7) (hb : BlockAt p oS _) rfl
  obtain ⟨hbr, hbBody, hjmp⟩ := loopParts 2 (show BlockAt p (oS + 7)
    (.branch (.eq xS u4) ((oS + 7) + 2 + 2) ::
      ([.bin .add xP xP u5, .bin .shiftRight xS xS xE] ++ [.jump (oS + 7)])) from hbLoop) rfl
  refine detTAt_intro fun c0 ⟨hI0, hR0, hu2, hA, hD, hxP⟩ => ?_
  have hsh0 : (L &&& (2 ^ 64 - 1)) >>> 7 < 2 ^ 64 :=
    lt_of_le_of_lt (Nat.shiftRight_le _ _) (by rw [and_two_pow_sub_one]; exact hn_lt)
  refine detTAt_csym_ns 7 hbPre (by csym_run)
    (by csym_eval [hu2, hR0.2.1, hm64_val]; fits_o E.hw (fits_64 E.hw hsh0)
        exact fits_64 E.hw (by rw [and_two_pow_sub_one]; exact hn_lt))
    (by exact True.intro) fun c1 hq1 hr1 hm1 => ?_
  let St : Nat → RAMCfg numRegs → Prop := fun j c =>
    OI E.C hp_cur c ∧ c.data.mem = c0.data.mem ∧ RevConsts c ∧ c.data.regs xE = 7 ∧
    c.data.regs xA = next_ptr ∧ c.data.regs xD = fwd_ptr ∧
    c.data.regs xS = (n / 128) / 128 ^ j ∧ c.data.regs xP = acc0 + L + 2 + j
  refine detTAt_for_fixed (.eq xS u4) 0 K St (tB := 2) hbr hjmp
    (fun _ _ _ ⟨hI, h⟩ => ⟨outInv_goto _ _ hI, h⟩) (Nat.zero_le K)
    ⟨outInv_sym_ns hI0 hq1 hr1 hm1, hm1, revConsts_sym hR0 hr1, by csym_reg hr1 [],
      rk hr1 xA hA, rk hr1 xD hD,
      by csym_reg hr1 [hu2, hR0.2.1, hm64_val, and_two_pow_sub_one, Nat.shiftRight_eq_div_pow, n]
         rw [show 2 ^ 7 = 128 by decide, Nat.pow_zero, Nat.div_one], rk hr1 xP hxP⟩
    (fun _ ⟨_, _, hR', _, _, _, hxS', _⟩ => by rw [lebLen_div_pow_end n] at hxS'; simp only [condHolds, hxS', hR'.1, decide_true])
    (fun j _ hj => ⟨fun _ ⟨_, _, hR', _, _, _, hxS', _⟩ => by
        have := lebLen_div_pow_pos (n := n) (j := j) (by pm_omega); simp only [condHolds, hxS', hR'.1, decide_eq_false_iff_not]; pm_omega,
      fun c' ⟨hI', hm', hR', hxE', hA', hD', hxS', hxP'⟩ => by
        have hsr : ((n / 128) / 128 ^ j) >>> 7 < 2 ^ 64 := lt_of_le_of_lt (Nat.shiftRight_le _ _)
          (lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_le_of_lt (Nat.div_le_self _ _) hn_lt))
        exact detTAt_csym_ns_end hbBody (by csym_run)
          (by csym_eval [hR'.2.1, hxE', hxS', hxP']; exact ⟨fits_64 E.hw hsr, fits_mono hfP (by rw [← hbu_eq]; pm_omega)⟩)
          (by exact True.intro) fun _ hq2 hr2 hm2 => ⟨outInv_sym_ns hI' hq2 hr2 hm2, hm2.trans hm',
            revConsts_sym hR' hr2, rk hr2 xE hxE', rk hr2 xA hA', rk hr2 xD hD',
            by csym_reg hr2 [hxE', hxS']
               rw [Nat.shiftRight_eq_div_pow, show 2 ^ 7 = 128 by decide, Nat.pow_succ, ← Nat.div_div_eq_div_mul],
            by csym_reg hr2 [hR'.2.1, hxP']; pm_omega⟩⟩)
    (fun _ ⟨hI', hm', hR', _, hA', hD', _, hxP'⟩ => detTAt_done ⟨hI', hm', hR', hA', hD', hxP'.trans hbu_eq⟩)

structure RevSt where
  ptr : Nat
  revLeft : List SliceRef
  fwdDone : List SliceRef
  fwdPtr : Nat
  sumAcc : Nat

theorem revAndSumLoop_detTB {oL hp_start ptr0 : Nat} (hb : BlockAt p oL (revAndSumLoop oL))
    (rev0 : List SliceRef) (hvalid : ∀ s ∈ rev0, s.Valid E.bs.length)
    (hsum_le : (rev0.map SliceRef.len).sum ≤ E.bs.length) (hlen_le : rev0.length ≤ E.bs.length)
    (hfh : Fits w (hp_start + 3 * rev0.length)) (hB : hp_start + 3 * rev0.length ≤ E.B0) :
    DB oL 28
      (fun c => OI E.C hp_start c ∧ SliceChain E.C.m_in (E.C.hp + 256) E.C.hpDyn ptr0 rev0 ∧
        RevConsts c ∧ c.data.regs xA = ptr0 ∧ c.data.regs xD = 0 ∧ c.data.regs xP = 0)
      (fun c c' => OI E.C (hp_start + 3 * rev0.length) c' ∧ (∀ z, z < hp_start → c'.data.mem z = c.data.mem z) ∧
        SliceChain c'.data.mem hp_start (hp_start + 3 * rev0.length) (c'.data.regs xD) rev0.reverse ∧
        c'.data.regs xP = repSlicesLen rev0.reverse)
      (17 * rev0.length + (rev0.map SliceRef.len).sum + 1) := by
  have hf5 := five_n_plus_88_fits E.hw E.hEnv.hfBs
  have hrep0_le : repSlicesLen rev0 ≤ 4 * E.bs.length := by have := repSlicesLen_le rev0; pm_omega
  obtain ⟨hbr, hbBody, hjmp⟩ := loopParts 26
    (by simpa only [revAndSumLoop, show oL + 28 = oL + 26 + 2 by pm_omega] using hb)
    (hlb := by simp only [revNodeBody, List.length_append, List.length_cons, List.length_nil, revSlowCode_length])
  obtain ⟨hbNBr, hbSlow⟩ := blkL (oB := oL + 16)
    (by simpa only [revNodeBody, show oL + 1 + 15 = oL + 16 by pm_omega, show oL + 1 + 26 = oL + 27 by pm_omega] using hbBody)
  have ⟨hbNPre, hbBrSlow⟩ : BlockAt p (oL + 1)
      [.load u1 xA, .bin .add u3 xA u5, .load u2 u3, .bin .add u3 xA xW, .load xA u3,
       .store regHp u1, .bin .add u3 regHp u5, .store u3 u2, .bin .add u3 regHp xW, .store u3 xD,
       .copy xD regHp, .bin .add regHp regHp xMask, .bin .add xP xP u2, .bin .add xP xP xW] ∧
      BlockAt p (oL + 15) [.branch (.lt u2 xB) (oL + 27)] := blkL (oB := oL + 15) hbNBr rfl
  have hbrFast : p[oL + 15]? = some (.branch (.lt u2 xB) ((oL + 15) + 11 + 1)) := by
    simpa only [show (oL + 15) + 11 + 1 = oL + 27 by pm_omega] using hbBrSlow.singleton
  refine detTAt_intro fun c0 ⟨hI0, hSC0, hR0, hxA0, hxD0, hxP0⟩ => ?_
  let St : RevSt → RAMCfg numRegs → Prop := fun a c =>
    let hp_a := hp_start + 3 * a.fwdDone.length
    a.revLeft.reverse ++ a.fwdDone = rev0.reverse ∧ a.fwdDone.length + a.revLeft.length = rev0.length ∧
    a.sumAcc + repSlicesLen a.revLeft = repSlicesLen rev0 ∧ (∀ s ∈ a.revLeft, s.Valid E.bs.length) ∧
    SliceChain E.C.m_in (E.C.hp + 256) E.C.hpDyn a.ptr a.revLeft ∧ OI E.C hp_a c ∧
    (∀ z, z < hp_start → c.data.mem z = c0.data.mem z) ∧ SliceChain c.data.mem hp_start hp_a a.fwdPtr a.fwdDone ∧
    RevConsts c ∧ c.data.regs xA = a.ptr ∧ c.data.regs xD = a.fwdPtr ∧ c.data.regs xP = a.sumAcc
  let cost : RevSt → Nat := fun a => 17 * a.revLeft.length + (a.revLeft.map SliceRef.len).sum + 1
  refine detTAt_while (.eq xA u4) St (fun a => a.revLeft.length) cost hbr hjmp
    (fun _ _ _ ⟨h1, h2, h3, h4, h5, hI, h6⟩ => ⟨h1, h2, h3, h4, h5, outInv_goto _ _ hI, h6⟩)
    ⟨ptr0, rev0, [], 0, 0⟩
    ⟨List.append_nil _, Nat.zero_add _, Nat.zero_add _, hvalid, hSC0, hI0, fun _ _ => rfl, rfl, hR0, hxA0, hxD0, hxP0⟩
    (fun a hm0 => ⟨by dsimp only [cost]; pm_omega, fun _ _ ⟨_, _, _, _, hSC, _, _, _, hR, hxA, _⟩ => by
      rw [List.eq_nil_of_length_eq_zero hm0] at hSC; have : a.ptr = 0 := hSC; simp only [condHolds, hxA, hR.1, this, decide_true]⟩)
    (fun a hpos => ?_)
    (fun _ _ hm0 ⟨hrev, hlen, hsum, _, _, hI, hlow, hSCF, _, _, hxD, hxP⟩ => by
      rw [List.eq_nil_of_length_eq_zero hm0] at hrev hlen hsum
      simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.add_zero, repSlicesLen, List.map_nil, List.sum_nil] at hrev hlen hsum
      rw [hlen] at hI; rw [hrev, List.length_reverse] at hSCF
      exact detTAt_done ⟨hI, hlow, hxD ▸ hSCF, hxP.trans (hsum.trans (repSlicesLen_reverse rev0).symm)⟩) (hT := le_rfl)
  cases hrl : a.revLeft with
  | nil => simp [hrl] at hpos
  | cons s rest =>
    refine ⟨fun _ _ ⟨_, _, _, _, hSC, _, _, _, hR, hxA, _⟩ => by
        rw [hrl] at hSC; have := hSC.1; simp only [condHolds, hxA, hR.1, decide_eq_false_iff_not]; pm_omega,
      ⟨E.C.m_in (a.ptr + 2), rest, s :: a.fwdDone, hp_start + 3 * a.fwdDone.length, a.sumAcc + bytesUncondLen s.len⟩,
      15 + s.len, by simp only [List.length_cons, Nat.lt_succ_self],
      by simp only [cost, hrl, List.length_cons, List.map_cons, List.sum_cons]; pm_omega,
      fun c ⟨hrev_a, hlen_a, hsum_a, hval_a, hSC_a, hI, hlow_p, hSCF, hR, hxA, hxD, hxP⟩ => ?_⟩
    rw [hrl] at hSC_a hrev_a hlen_a hsum_a
    obtain ⟨hptr_lo, hptr_hi, hm_pos, hm_len, hSC_rest⟩ := hSC_a
    have hsum_step : a.sumAcc + bytesUncondLen s.len + repSlicesLen rest = repSlicesLen rev0 := by
      simpa only [repSlicesLen, List.map_cons, List.sum_cons, Nat.add_assoc] using hsum_a
    let hp_cur := hp_start + 3 * a.fwdDone.length
    have hcur_le : hp_cur + 3 ≤ E.B0 := by dsimp only [hp_cur]; simp only [List.length_cons] at hlen_a; pm_omega
    have hfit_cur3 : Fits w (hp_cur + 3) := fits_mono hfh (by dsimp only [hp_cur]; simp only [List.length_cons] at hlen_a; pm_omega)
    have hfP_next : Fits w (a.sumAcc + bytesUncondLen s.len) := fits_mono hf5 (by pm_omega)
    have hbu_ge : s.len + 2 ≤ bytesUncondLen s.len := by unfold bytesUncondLen lebLen64; have := leb_pos (s.len % 2 ^ 64); pm_omega
    have hm0_p : c.data.mem a.ptr = s.pos := (hI.hch a.ptr hptr_lo (by pm_omega)).trans hm_pos
    have hm1_p : c.data.mem (a.ptr + 1) = s.len := (hI.hch (a.ptr + 1) (by pm_omega) (by pm_omega)).trans hm_len
    have hm2_p : c.data.mem (a.ptr + 2) = E.C.m_in (a.ptr + 2) := hI.hch (a.ptr + 2) (by pm_omega) (by pm_omega)
    have hrev_next : rest.reverse ++ (s :: a.fwdDone) = rev0.reverse := by
      rw [← hrev_a, List.reverse_cons, List.append_assoc, List.singleton_append]
    have hlen_next : (s :: a.fwdDone).length + rest.length = rev0.length := by simp only [List.length_cons] at hlen_a ⊢; pm_omega
    have hval_next : ∀ s' ∈ rest, s'.Valid E.bs.length := fun s' hs' => hval_a s' (hrl ▸ .tail _ hs')
    have hhd := hI.hhd; have hcur := hI.hcur
    refine detTAt_csym 14 hbNPre (by csym_run)
      (by csym_eval [hI.hhp, hxA, hR.2.1, hR.2.2.1, hR.2.2.2.1, hxP, hm1_p]; dsimp only [hp_cur] at *
          fits_o E.hw hfit_cur3; all_goals exact fits_mono E.hEnv.hfBs (by pm_omega))
      (by csym_eval [hI.hhp, hxA, hR.2.1, hR.2.2.1]; dsimp only [hp_cur] at *; t_o) fun c1 hq1 hr1 hm1 => ?_
    csym_eval [hI.hhp, hxA, hR.2.1, hR.2.2.1, hxD, hm0_p, hm1_p] at hm1
    have hkeep1 : ∀ z, z < hp_cur → c1.data.mem z = c.data.mem z := fun z hz => by rw [hm1]; upd_o
    have hI1 : OI E.C (hp_cur + 3) c1 := outInv_of_keep hI (hq1.trans hI.hq) (rk hr1 regFp hI.hfp)
      (by csym_reg hr1 [hI.hhp, hR.2.2.2.1, hp_cur]) (rk hr1 xF hI.hxF) (by pm_omega) hkeep1
    have hlow1 : ∀ z, z < hp_start → c1.data.mem z = c0.data.mem z :=
      fun z hz => (hkeep1 z (by dsimp only [hp_cur]; pm_omega)).trans (hlow_p z hz)
    have hSCF1 : SliceChain c1.data.mem hp_start (hp_cur + 3) hp_cur (s :: a.fwdDone) :=
      ⟨by dsimp only [hp_cur]; pm_omega, le_rfl, by rw [hm1]; dsimp only [hp_cur]; upd_o,
        by rw [hm1]; dsimp only [hp_cur]; upd_o,
        by rw [show c1.data.mem (hp_cur + 2) = a.fwdPtr by rw [hm1]; exact Function.update_self ..]
           exact sliceChain_mono hSCF le_rfl (by pm_omega) (fun z _ hz2 => hkeep1 z hz2)⟩
    have hu2_1 : c1.data.regs u2 = s.len := by csym_reg hr1 [hxA, hR.2.1, hm1_p]
    have hxA_1 : c1.data.regs xA = E.C.m_in (a.ptr + 2) := by csym_reg hr1 [hxA, hR.2.2.1, hm2_p]
    have hxD_1 : c1.data.regs xD = hp_cur := by csym_reg hr1 [hI.hhp, hp_cur]
    have hxP_1 : c1.data.regs xP = a.sumAcc + s.len + 2 := by csym_reg hr1 [hxA, hR.2.1, hR.2.2.1, hxP, hm1_p]
    have hR_1 := revConsts_sym hR hr1
    by_cases hlt128 : s.len < 128
    · exact detTAt_br_skip_true (cnd := .lt u2 xB) (oB := oL + 15) (lb := 11) hbrFast
        (by simp only [condHolds, hu2_1, hR_1.2.2.2.2, decide_eq_true_eq]; exact hlt128)
        ⟨hrev_next, hlen_next, hsum_step, hval_next, hSC_rest, outInv_goto c1 _ hI1, hlow1, hSCF1,
          hR_1, hxA_1, hxD_1, hxP_1.trans (by dsimp only; rw [bytesUncondLen_of_lt128 hlt128]; pm_omega)⟩
    · exact detTAt_br_skip_false (cnd := .lt u2 xB) (oB := oL + 15) (lb := 11) hbrFast
        (by simp only [condHolds, hu2_1, hR_1.2.2.2.2, decide_eq_false_iff_not]; pm_omega)
        (sTBe (revSlow_detTB hbSlow hfP_next) ⟨outInv_goto c1 _ hI1, hR_1, hu2_1, hxA_1, hxD_1, hxP_1⟩
          fun _ ⟨hI2, hm2, hR_2, hxA_2, hxD_2, hxP_2⟩ =>
            ⟨hrev_next, hlen_next, hsum_step, hval_next, hSC_rest, hI2,
              fun z hz => (congrFun hm2 z).trans (hlow1 z hz),
              sliceChain_mono hSCF1 le_rfl le_rfl (fun z _ _ => congrFun hm2 z), hR_2, hxA_2, hxD_2, hxP_2⟩)

theorem revAll3_detTB {o : Nat} (hb : BlockAt p o (revAll3Code o))
    (encPtsRev encPolysRev decPtsRev : List SliceRef)
    (hrev_eq : E.hp_rev = E.C.hpDyn + 5 + 3 * (E.v1.encPts.length + E.v1.encPolys.length + E.v1.decPts.length))
    (heqPts : encPtsRev.reverse = E.v1.encPts) (heqPol : encPolysRev.reverse = E.v1.encPolys)
    (heqDec : decPtsRev.reverse = E.v1.decPts)
    (hSCPts : SliceChain E.C.m_in (E.C.hp + 256) E.C.hpDyn (E.C.m_in (E.C.hp + 97)) encPtsRev)
    (hSCPol : SliceChain E.C.m_in (E.C.hp + 256) E.C.hpDyn (E.C.m_in (E.C.hp + 98)) encPolysRev)
    (hSCDec : SliceChain E.C.m_in (E.C.hp + 256) E.C.hpDyn (E.C.m_in (E.C.hp + 102)) decPtsRev) :
    DB o 85 (OI E.C (E.C.hpDyn + 5))
      (fun _ c' => OI E.C E.hp_rev c' ∧ V1Chains E.C E.hp_rev E.v1 c'.data.mem ∧
        c'.data.mem (sAt sPtsSum) = repSlicesLen E.v1.encPts ∧
        c'.data.mem (sAt sPolSum) = repSlicesLen E.v1.encPolys ∧
        c'.data.mem (sAt sDecSum) = repSlicesLen E.v1.decPts)
      (17 * (E.v1.encPts.length + E.v1.encPolys.length + E.v1.decPts.length) +
        (E.v1.encPts.map SliceRef.len).sum + (E.v1.encPolys.map SliceRef.len).sum +
        (E.v1.decPts.map SliceRef.len).sum + 130) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hvPts, hvPol, _, _, _, _, hvDec, _, hcnt_all, hsum_all⟩ := E.hv1V
  have hlen0 : encPtsRev.length = E.v1.encPts.length := by rw [← heqPts, List.length_reverse]
  have hlen1 : encPolysRev.length = E.v1.encPolys.length := by rw [← heqPol, List.length_reverse]
  have hlen2 : decPtsRev.length = E.v1.decPts.length := by rw [← heqDec, List.length_reverse]
  have hsum0 : (encPtsRev.map SliceRef.len).sum = (E.v1.encPts.map SliceRef.len).sum := by rw [← heqPts, List.map_reverse, List.sum_reverse]
  have hsum1 : (encPolysRev.map SliceRef.len).sum = (E.v1.encPolys.map SliceRef.len).sum := by rw [← heqPol, List.map_reverse, List.sum_reverse]
  have hsum2 : (decPtsRev.map SliceRef.len).sum = (E.v1.decPts.map SliceRef.len).sum := by rw [← heqDec, List.map_reverse, List.sum_reverse]
  obtain ⟨hbPre, hbLoop⟩ := blkL (oB := o + 23) (hb : BlockAt p o _) rfl
  obtain ⟨hbr3, hbB3, hjmp3⟩ := loopParts 60 (by simpa only [rev3Loop, show o + 23 + 62 = o + 23 + 60 + 2 by pm_omega] using hbLoop)
  dsimp only [rev3Body] at hbB3; simp only [show o + 24 + 15 = o + 39 by pm_omega] at hbB3
  obtain ⟨hb3PL, hb3Po⟩ := blkT4 (oB := o + 67) hbB3
  obtain ⟨hb3Pr, hb3Lp⟩ := blkL (oB := o + 39) hb3PL rfl
  let hp_r0 := E.C.hpDyn + 5; let hp_r1 := hp_r0 + 3 * E.v1.encPts.length; let hp_r2 := hp_r1 + 3 * E.v1.encPolys.length
  let hpAt : Nat → Nat | 0 => hp_r0 | 1 => hp_r1 | 2 => hp_r2 | _ => E.hp_rev
  let revAt : Nat → List SliceRef | 0 => encPtsRev | 1 => encPolysRev | _ => decPtsRev
  let fwdAt : Nat → List SliceRef | 0 => E.v1.encPts | 1 => E.v1.encPolys | _ => E.v1.decPts
  let ptrAt : Nat → Nat | 0 => E.C.m_in (E.C.hp + 97) | 1 => E.C.m_in (E.C.hp + 98) | _ => E.C.m_in (E.C.hp + 102)
  let tAt : Nat → Nat := fun idx => 17 * (fwdAt idx).length + ((fwdAt idx).map SliceRef.len).sum + 33
  let cost3 : Nat → Nat | 0 => tAt 0 + tAt 1 + tAt 2 + 7 | 1 => tAt 1 + tAt 2 + 5 | 2 => tAt 2 + 3 | _ => 1
  let Inv3 : Nat → RAMCfg numRegs → Prop := fun idx c =>
    OI E.C (hpAt idx) c ∧ c.data.mem (sAt sCur) = idx ∧ (∀ i, i < 3 → c.data.mem (sAt (sTmp0 + i)) = ptrAt i) ∧
    ∀ i, i < idx → SliceChain c.data.mem hp_r0 (hpAt idx) (c.data.mem (sAt (sPtsFwd + i))) (fwdAt i) ∧
      c.data.mem (sAt (sPtsSum + i)) = repSlicesLen (fwdAt i)
  refine detTAt_intro fun c0 hI0 => ?_
  have h97 := outInv_lo_sub hI0 (k := 97) (by decide)
  have h98 := outInv_lo_sub hI0 (k := 98) (by decide)
  have h102 := outInv_lo_sub hI0 (k := 102) (by decide)
  oi_st 23 hbPre hI0 [hI0.hxF, h97, h98, h102] => cB hIB hrB hmB
  refine for_u2u4 (lo := 0) (hi := 3) (Inv := Inv3) (cost := cost3) hbr3 hjmp3 (by decide)
    (by csym_reg hrB []) (by csym_reg hrB [])
    ⟨hIB, by rw [hmB, Function.update_self], fun i hi => by interval_cases i <;> (rw [hmB]; upd_o; rfl), fun _ hi => by pm_omega⟩
    (by simp only [cost3, le_refl]) (fun idx _ hidx => ?_)
    (fun _ ⟨hI, _, _, hPrev⟩ => detTAt_done ⟨hI, ⟨(hPrev 0 (by decide)).1, (hPrev 1 (by decide)).1, (hPrev 2 (by decide)).1⟩,
      (hPrev 0 (by decide)).2, (hPrev 1 (by decide)).2, (hPrev 2 (by decide)).2⟩)
    (fun _ _ _ ⟨hI, h⟩ => ⟨outInv_goto _ _ hI, h⟩) (hT := by simp only [cost3, tAt, fwdAt]; pm_omega)
  refine ⟨tAt idx, by interval_cases idx <;> simp only [cost3] <;> pm_omega, fun c ⟨hI, hsC, hsT, hPrev⟩ => ?_⟩
  have ⟨hhp_le, hhp_step, hhp_le_rev, hlen_i, hsum_i, heq_i, hv_i, hSC_i, hcnt_i, hsum_le_i⟩ :
      hp_r0 ≤ hpAt idx ∧ hpAt idx + 3 * (revAt idx).length = hpAt (idx + 1) ∧ hpAt (idx + 1) ≤ E.hp_rev ∧
      (revAt idx).length = (fwdAt idx).length ∧ ((revAt idx).map SliceRef.len).sum = ((fwdAt idx).map SliceRef.len).sum ∧
      (revAt idx).reverse = fwdAt idx ∧ (∀ s ∈ revAt idx, s.Valid E.bs.length) ∧
      SliceChain E.C.m_in (E.C.hp + 256) E.C.hpDyn (ptrAt idx) (revAt idx) ∧
      (revAt idx).length ≤ E.bs.length ∧ ((revAt idx).map SliceRef.len).sum ≤ E.bs.length := by
    interval_cases idx <;> exact ⟨by simp only [hpAt, hp_r2, hp_r1, hp_r0]; pm_omega,
      by simp only [hpAt, revAt, hp_r2, hp_r1, hp_r0, hrev_eq, hlen0, hlen1, hlen2]; try pm_omega,
      by simp only [hpAt, hp_r2, hp_r1, hp_r0, hrev_eq]; pm_omega,
      by first | exact hlen0 | exact hlen1 | exact hlen2, by first | exact hsum0 | exact hsum1 | exact hsum2,
      by first | exact heqPts | exact heqPol | exact heqDec,
      fun s hs => by first | exact hvPts s (heqPts ▸ List.mem_reverse.mpr hs) | exact hvPol s (heqPol ▸ List.mem_reverse.mpr hs) | exact hvDec s (heqDec ▸ List.mem_reverse.mpr hs),
      by first | exact hSCPts | exact hSCPol | exact hSCDec,
      by simp only [revAt, hlen0, hlen1, hlen2]; pm_omega, by simp only [revAt, hsum0, hsum1, hsum2]; pm_omega⟩
  have htAt : 33 ≤ tAt idx := by dsimp only [tAt]; pm_omega
  oi_go 15 hb3Pr hI [hI.hxF, hsC] => c1 hI1 hr1 hm1
  have dLp := revAndSumLoop_detTB (spec := spec) (M := M) (E := E) (ptr0 := ptrAt idx) hb3Lp
    (revAt idx) hv_i hsum_le_i hcnt_i (hhp_step ▸ fits_mono E.hfr hhp_le_rev) (by have := E.hBr; pm_omega)
  rw [hhp_step, hlen_i, hsum_i, heq_i] at dLp
  refine sTB dLp ⟨hI1, hSC_i, ⟨by csym_reg hr1 [], by csym_reg hr1 [], by csym_reg hr1 [], by csym_reg hr1 [], by csym_reg hr1 []⟩,
      by csym_reg hr1 [hI.hxF, hsC]; exact hsT idx hidx, by csym_reg hr1 [], by csym_reg hr1 []⟩
    (fun c2 ⟨hI2, hlow2, hSCn, hxP2⟩ => ?_) (hT := by dsimp only [tAt]; pm_omega)
  have hhd := hI2.hhd; have hcur := hI2.hcur; have hBr := E.hBr
  have hsC2 : c2.data.mem (sAt sCur) = idx := (hlow2 _ (by dsimp only [hp_r0] at hhp_le; somega)).trans (hm1.symm ▸ hsC)
  refine detTAt_csym_end hb3Po (by csym_run)
    (by csym_eval [hI2.hxF, hsC2]; fits_o E.hw E.hfr) (by csym_eval [hI2.hxF, hsC2]; t_o)
    (fun c3 hq3 hr3 hm3 => ?_) (hT := by dsimp only [tAt]; pm_omega)
  csym_eval [hI2.hxF, hsC2, hxP2] at hm3
  have hag_old : AgreeOn hp_r0 (hpAt idx) c.data.mem c3.data.mem := fun z hz1 hz2 => by
    rw [hm3]; dsimp only [hp_r0] at hz1; upd_o; exact (hlow2 z hz2).trans (congrFun hm1 z)
  have hkeep_slot : ∀ s, s ≠ sCur → s ≠ sPtsFwd + idx → s ≠ sPtsSum + idx → s < 128 →
      c3.data.mem (sAt s) = c.data.mem (sAt s) := fun s h1 h2 h3 hs => by
    dscr at h1 h2 h3; rw [hm3]; upd_o; exact (hlow2 _ (by dsimp only [hp_r0] at hhp_le; pm_omega)).trans (congrFun hm1 _)
  refine ⟨by csym_reg hr3 [hI2.hxF, hsC2], by csym_reg hr3 [], oi_scr hI2 hq3 hr3 hm3,
    by rw [hm3, Function.update_self],
    fun i hi => (hkeep_slot (sTmp0 + i) (by somega) (by somega) (by somega) (by somega)).trans (hsT i hi), fun i hi => ?_⟩
  by_cases heq : i = idx
  · subst heq
    exact ⟨by rw [show c3.data.mem (sAt (sPtsFwd + i)) = c2.data.regs xD by rw [hm3, Nat.add_comm sPtsFwd i]; upd_o]
              exact sliceChain_mono hSCn hhp_le le_rfl (fun z hz1 _ => by rw [hm3]; dsimp only [hp_r0] at hhp_le; upd_o),
      by rw [hm3, Nat.add_comm sPtsSum i]; upd_o⟩
  · exact ⟨(hkeep_slot (sPtsFwd + i) (by somega) (by somega) (by somega) (by somega)).symm ▸
        sliceChain_mono (hPrev i (by pm_omega)).1 le_rfl (by pm_omega) hag_old,
      (hkeep_slot (sPtsSum + i) (by somega) (by somega) (by somega) (by somega)).trans (hPrev i (by pm_omega)).2⟩

theorem lebLen_outInv_detTB {o hp_cur n : Nat} (hb : BlockAt p o (lebLenCode o)) (hn : n < 2 ^ 64) :
    DB o 10 (fun c => OI E.C hp_cur c ∧ c.data.regs xA = n)
      (fun c c' => OI E.C hp_cur c' ∧ c'.data.mem = c.data.mem ∧ c'.data.regs u3 = (leb n).length ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c'.data.regs i = c.data.regs i) 65 :=
  detTAt_intro fun c ⟨hI, hxA⟩ =>
    sTBe (lebLen_detT (spec := spec) (M := M) o E.B0 hb n c.data.mem c.data.regs E.C.q0 E.hw hn)
      ⟨hI.hq, rfl, hxA, fun _ _ _ => rfl⟩ fun _ ⟨hq', hm', hu3, hkeep⟩ =>
        ⟨⟨hq', (hkeep regFp (by decide) (by decide)).trans hI.hfp, (hkeep regHp (by decide) (by decide)).trans hI.hhp,
          (hkeep xF (by decide) (by decide)).trans hI.hxF, hI.hhd, hI.hcur, hm' ▸ hI.hsR, hm' ▸ hI.hm0,
          hm' ▸ hI.hm2, hm' ▸ hI.hlo, hm' ▸ hI.hch⟩, hm', hu3.trans (leb_length_eq_lebLen n).symm, hkeep⟩

theorem oi_ite_u3_zero {o le tNz L T hp_cur u outV : Nat} {e : List (RAMInstr numRegs)}
    (hb : BlockAt p o ([.const u1 0] +++ iteCode (.eq xA u1) e [.const u3 0] (o + 1)))
    (hz : u = 0 → outV = 0)
    (hNz : u ≠ 0 → BlockAt p (o + 2) e → DB (o + 2) le (fun c => OI E.C hp_cur c ∧ c.data.regs xA = u)
      (fun c c' => OI E.C hp_cur c' ∧ c'.data.mem = c.data.mem ∧ c'.data.regs u3 = outV) tNz)
    (hle : e.length = le := by v1_len) (hL : 1 + (le + 3) = L := by omega) (hT : tNz + 3 ≤ T := by omega) :
    DB o L (fun c => OI E.C hp_cur c ∧ c.data.regs xA = u)
      (fun c c' => OI E.C hp_cur c' ∧ c'.data.mem = c.data.mem ∧ c'.data.regs u3 = outV) T := by
  obtain ⟨hbC0, hbIte⟩ := blkL (oB := o + 1) hb rfl
  refine detTAt_intro fun c ⟨hI, hxA⟩ =>
    detTAt_csym_ns 1 hbC0 (by csym_run) (by csym_eval []; exact fits_64 E.hw (by decide)) (by exact True.intro)
      fun c1 hq1 hr1 hm1 => ?_
  have hI1 := outInv_sym_ns hI hq1 hr1 hm1; have hxA1 := rk hr1 xA hxA
  refine detTAt_ite_cases (u = 0) hbIte (cnd_eq hxA1 (by csym_reg hr1 []))
    (fun hu0 hbT => detTAt_csym_ns_end hbT (by csym_run) (by csym_eval []; exact fits_64 E.hw (by decide))
      (by exact True.intro) (fun _ hq2 hr2 hm2 =>
        ⟨outInv_sym_ns (outInv_goto _ _ hI1) hq2 hr2 hm2, hm2.trans hm1, by csym_reg hr2 [hz hu0]⟩)
      (hT := by simp only [List.length_singleton]; pm_omega))
    (fun hne hbE => sTBe (hNz hne hbE) ⟨outInv_goto _ _ hI1, hxA1⟩
      (fun _ ⟨hI2, hm2, hu3⟩ => ⟨outInv_repc hI2, hm2.trans hm1, hu3⟩) rfl hle.symm (by pm_omega))
    (hL := by simp only [List.length_singleton, hle]; pm_omega)

theorem u64FldLen_detTB {o hp_cur u : Nat} (hb : BlockAt p o (u64FldLenCode o)) (hu : u < 2 ^ 64) :
    DB o 16 (fun c => OI E.C hp_cur c ∧ c.data.regs xA = u)
      (fun c c' => OI E.C hp_cur c' ∧ c'.data.mem = c.data.mem ∧ c'.data.regs u3 = u64FldLen u) 70 :=
  oi_ite_u3_zero (le := 12) (tNz := 67) hb (fun h0 => by simp only [u64FldLen, h0, ↓reduceIte])
    fun hne hbE => by
      obtain ⟨hbLeb, hbAdd⟩ := blkL (oB := o + 12) hbE rfl; have hlen10 := leb_len_u64 hu
      exact detTAt_intro fun c ⟨hI, hxA⟩ =>
        sTB (lebLen_outInv_detTB hbLeb hu) ⟨hI, hxA⟩ fun _ ⟨hI2, hm2, hu3_2, _⟩ =>
          detTAt_csym_ns_end hbAdd (by csym_run)
            (by csym_eval [hu3_2]; exact ⟨fits_64 E.hw (by pm_omega), fits_64 E.hw (by decide)⟩)
            (by exact True.intro) fun _ hq3 hr3 hm3 =>
              ⟨outInv_sym_ns hI2 hq3 hr3 hm3, hm3.trans hm2, by csym_reg hr3 [hu3_2]; simp only [u64FldLen, hne, ↓reduceIte]; pm_omega⟩

theorem maskLebAdd_detTB {o hp_cur L : Nat}
    (hb : BlockAt p o ([.copy xS xA] +++ mask64XACode +++ lebLenCode (o + 7) +++
      [.const u4 1, .bin .add u3 u3 u4, .bin .add u3 u3 xS])) (hfL : Fits w (bytesUncondLen L)) :
    DB o 20 (fun c => OI E.C hp_cur c ∧ c.data.regs xA = L)
      (fun c c' => OI E.C hp_cur c' ∧ c'.data.mem = c.data.mem ∧ c'.data.regs u3 = bytesUncondLen L) 75 := by
  obtain ⟨hbPL, hbAdd⟩ := blkL (oB := o + 17) hb rfl
  obtain ⟨hbPre, hbLeb⟩ := blkL (oB := o + 7) hbPL rfl
  refine detTAt_intro fun c ⟨hI, hxA⟩ =>
    detTAt_csym_ns 7 hbPre (by dsimp only [mask64XACode]; csym_run)
      (by csym_eval [hxA, hm64_val]; fits_o E.hw (fits_64 E.hw (by decide))
          exact lt_of_le_of_lt Nat.and_le_right (fits_64 E.hw (by decide)))
      (by exact True.intro) fun c2 hq2 hr2 hm2 => ?_
  have hxS2 : c2.data.regs xS = L := by csym_reg hr2 [hxA]
  refine sTB (lebLen_outInv_detTB (n := L % 2 ^ 64) hbLeb (Nat.mod_lt _ (by decide)))
    ⟨outInv_sym_ns hI hq2 hr2 hm2, by csym_reg hr2 [hxA, hm64_val, and_two_pow_sub_one]⟩
    fun c3 ⟨hI3, hm3, hu3_3, hr3⟩ => ?_
  have hxS3 := (hr3 xS (by decide) (by decide)).trans hxS2
  have hll : (leb (L % 2 ^ 64)).length = lebLen64 L := rfl
  exact detTAt_csym_ns_end hbAdd (by csym_run)
    (by csym_eval [hu3_3, hxS3, hll]
        exact ⟨fits_mono hfL (by unfold bytesUncondLen; pm_omega), fits_mono hfL (by unfold bytesUncondLen; pm_omega), fits_64 E.hw (by decide)⟩)
    (by exact True.intro) fun _ hq4 hr4 hm4 =>
      ⟨outInv_sym_ns hI3 hq4 hr4 hm4, hm4.trans (hm3.trans hm2), by csym_reg hr4 [hu3_3, hxS3, hll]; unfold bytesUncondLen; pm_omega⟩

theorem bytesFldLen_detTB {o hp_cur L : Nat} (hb : BlockAt p o (bytesFldLenCode o)) (hfL : Fits w (bytesFldLen L)) :
    DB o 24 (fun c => OI E.C hp_cur c ∧ c.data.regs xA = L)
      (fun c c' => OI E.C hp_cur c' ∧ c'.data.mem = c.data.mem ∧ c'.data.regs u3 = bytesFldLen L) 80 :=
  oi_ite_u3_zero (le := 20) (tNz := 75) hb (fun h0 => by simp only [bytesFldLen, h0, ↓reduceIte])
    fun hne hbE => by
      have hbfl : bytesFldLen L = bytesUncondLen L := by simp only [bytesFldLen, hne, ↓reduceIte]
      exact hbfl.symm ▸ maskLebAdd_detTB (by simpa only [show o + 2 + 7 = o + 9 by pm_omega] using hbE) (hbfl ▸ hfL)

theorem addScr_detT {o slot oldVal delta : Nat}
    (hb : BlockAt p o (ldScr slot u1 +++ [.bin .add u1 u1 u3] +++ stScr slot u1))
    (hs : slot < sRes) (hSum : Fits w (oldVal + delta)) :
    DetT (spec := spec) w M p o 7
      (fun c => OI E.C E.hp_rev c ∧ c.data.mem (sAt slot) = oldVal ∧ c.data.regs u3 = delta)
      (execs (ldScr slot u1 +++ [.bin .add u1 u1 u3] +++ stScr slot u1))
      (fun c c' => OI E.C E.hp_rev c' ∧ c'.data.mem = Function.update c.data.mem (sAt slot) (oldVal + delta))
      7 (fun _ => E.B0) := by
  dsimp only [sRes] at hs
  exact detT_csym_mk hb (by csym_run)
    (fun c ⟨hI, hSl, hu3⟩ => by have := hI.hhd; have := hI.hcur; csym_eval [hI.hxF, hSl, hu3]; fits_o E.hw E.hfr)
    (fun c ⟨hI, _, _⟩ => by have := hI.hhd; have := hI.hcur; have := E.hBr; csym_eval [hI.hxF]; t_o)
    (fun c ⟨hI, hSl, hu3⟩ c1 hq1 hr1 hm1 => by csym_eval [hI.hxF, hSl, hu3] at hm1; exact ⟨oi_scr hI hq1 hr1 hm1, hm1⟩)

theorem incCur_out_detT {o lim idx : Nat}
    (hb : BlockAt p o (ldScr sCur u2 +++ [.const u4 1, .bin .add u2 u2 u4] +++ stScr sCur u2 +++ [.const u4 lim]))
    (hidx : idx < 64) (hlim : lim < 64) :
    DetT (spec := spec) w M p o 9 (fun c => OI E.C E.hp_rev c ∧ c.data.mem (sAt sCur) = idx)
      (execs (ldScr sCur u2 +++ [.const u4 1, .bin .add u2 u2 u4] +++ stScr sCur u2 +++ [.const u4 lim]))
      (fun c c' => OI E.C E.hp_rev c' ∧ c'.data.regs u2 = idx + 1 ∧ c'.data.regs u4 = lim ∧
        c'.data.mem = Function.update c.data.mem (sAt sCur) (idx + 1)) 9 (fun _ => E.B0) :=
  detT_csym_mk hb (by csym_run)
    (fun c ⟨hI, hsC⟩ => by have := hI.hhd; have := hI.hcur; csym_eval [hI.hxF, hsC]; fits_o E.hw E.hfr)
    (fun c ⟨hI, _⟩ => by have := hI.hhd; have := hI.hcur; have := E.hBr; csym_eval [hI.hxF]; t_o)
    (fun c ⟨hI, hsC⟩ c1 hq1 hr1 hm1 => by
      csym_eval [hI.hxF, hsC] at hm1
      exact ⟨oi_scr hI hq1 hr1 hm1, by csym_reg hr1 [hI.hxF, hsC], by csym_reg hr1 [], hm1⟩)

theorem calcAuthAndUcLen_detTB {o : Nat} (hb : BlockAt p o (calcAuthAndUcLenCode o)) :
    DB o 130 (OI E.C E.hp_rev)
      (fun c c' => OI E.C E.hp_rev c' ∧ c'.data.mem (sAt sAuthL) = v1AuthLen E.v1 ∧
        c'.data.mem (sAt sUcL) = v1UcLen E.v1 ∧ V1Keep E.C.hp E.hp_rev mkAU c.data.mem c'.data.mem) 750 := by
  have hf5 := five_n_plus_88_fits E.hw E.hEnv.hfBs
  obtain ⟨_, _, _, _, hAbnd, hUbnd, _, _⟩ := v1_lengths_eq E.hv1V
  obtain ⟨_, _, _, _, huc_lt, hap01, hrV, hmV, hb3V, hb4V, hb5V, _⟩ := E.hv1V
  obtain ⟨h0, hbPostIte⟩ := blkL (oB := o + 98) (hb : BlockAt p o _)
  obtain ⟨h0, hbP84⟩ := blkT2 (oB := o + 94) h0
  obtain ⟨h0, hbLoop⟩ := blkL (oB := o + 31) h0
  obtain ⟨h0, hbPre2⟩ := blkT4 (oB := o + 23) h0
  obtain ⟨hbPre1, hbU64⟩ := blkL (oB := o + 7) h0 rfl
  obtain ⟨hbr5, hbB5, hjmp5⟩ := loopParts 61 (by simpa only [add5BytesLenLoop, show o + 31 + 63 = o + 31 + 61 + 2 by pm_omega] using hbLoop)
  dsimp only [add5BytesLenBody] at hbB5
  simp only [show o + 32 + 8 = o + 40 by pm_omega, show o + 32 + 36 = o + 68 by pm_omega] at hbB5
  obtain ⟨h5, hb5Inc⟩ := blkT4 (oB := o + 84) hbB5
  obtain ⟨h5, hb5Ite⟩ := blkL (oB := o + 68) h5
  obtain ⟨h5, hb5MPr⟩ := blkT2 (oB := o + 64) h5
  obtain ⟨hb5Pr, hb5Bfl⟩ := blkL (oB := o + 40) h5 rfl
  let sl5 : List Nat := [E.v1.authRoot.len, E.v1.authMac.len, E.v1.b3.len, E.v1.b4.len, E.v1.b5.len]
  let authAcc : Nat → Nat := fun idx => ((sl5.take (min idx 2)).map bytesFldLen).sum
  let ucAcc : Nat → Nat := fun idx => u64FldLen E.v1.ucEpoch + (((sl5.drop 2).take (idx - 2)).map bytesFldLen).sum
  refine detTAt_intro fun c0 hI0 => ?_
  have hs83 := (outInv_lo_sub hI0 (k := 83) (by decide)).trans E.hS.s83
  oi_st 7 hbPre1 hI0 [hI0.hxF] => c1 hI1 hr1 hm1
  refine sTB (u64FldLen_detTB hbU64 huc_lt) ⟨hI1, by csym_reg hr1 [hI0.hxF]; exact hs83⟩ fun c3 ⟨hI3, hm3, hu3_3⟩ => ?_
  oi_st 8 hbPre2 hI3 [hI3.hxF, hu3_3] => c5 hI5 hr5 hm5
  let Inv5 : Nat → RAMCfg numRegs → Prop := fun idx c =>
    OI E.C E.hp_rev c ∧ c.data.mem (sAt sCur) = idx ∧ c.data.mem (sAt sAuthL) = authAcc idx ∧
    c.data.mem (sAt sUcL) = ucAcc idx ∧ V1Keep E.C.hp E.hp_rev mkAU c0.data.mem c.data.mem
  refine for_u2u4_fixed (lo := 0) (hi := 5) (Inv := Inv5) (tB := 110) hbr5 hjmp5 (by decide)
    (by csym_reg hr5 []) (by csym_reg hr5 [])
    ⟨hI5, by rw [hm5]; upd_o, by rw [hm5]; upd_o; rw [hm3, hm1, Function.update_self]; rfl,
      by rw [hm5]; upd_o; simp [ucAcc], hm5.symm ▸ by vk_upds (hm3.symm ▸ hm1.symm ▸ vk_upd vk_refl)⟩
    (fun idx _ hidx c ⟨hI, hsC, hsA, hsU, hk⟩ => ?_) (fun cL ⟨hIL, _, hsA5, hsU5, hk5⟩ => ?_)
    (fun _ _ _ ⟨hI, h⟩ => ⟨outInv_goto _ _ hI, h⟩)
  · let Li := sl5[idx]'(by simp only [sl5, List.length_cons, List.length_nil]; pm_omega)
    have ⟨hLi_slot, hLi_le⟩ : E.C.m_in (E.C.hp + (86 + 2 * idx)) = Li ∧ Li ≤ E.bs.length := by
      dsimp only [sl5, Li]; unfold SliceRef.Valid at hrV hmV hb3V hb4V hb5V
      interval_cases idx <;> exact ⟨by first | exact E.hS.s86 | exact E.hS.s88 | exact E.hS.s90 | exact E.hS.s92 | exact E.hS.s94,
        by simp only [List.getElem_cons_zero, List.getElem_cons_succ]; pm_omega⟩
    have ha : E.C.hp + 128 - (42 - (idx + idx)) = E.C.hp + (86 + 2 * idx) := by pm_omega
    oi_go 8 hb5Pr hI [hI.hxF, hsC] => c1 hI1 hr1 hm1
    refine sTB (bytesFldLen_detTB (L := Li) hb5Bfl (fits_mono hf5 (by have := bytesFldLen_le Li; pm_omega)))
      ⟨hI1, by csym_reg hr1 [hI.hxF, hsC, ha]; exact (hI.hlo _ (by pm_omega)).trans hLi_slot⟩ fun c2 ⟨hI2, hm2, hu3_2⟩ => ?_
    have hm2c := hm2.trans hm1; have hsC2 := hm2c ▸ hsC
    oi_go 4 hb5MPr hI2 [hI2.hxF, hsC2] => c3 hI3 hr3 hm3
    have hm3c := hm3.trans hm2c
    have hu2_3 : c3.data.regs u2 = idx := by csym_reg hr3 [hI2.hxF, hsC2]
    have hu4_3 : c3.data.regs u4 = 2 := by csym_reg hr3 []
    have hu3_3 := rk hr3 u3 hu3_2
    refine ite_step (idx < 2) (fun c4 => OI E.C E.hp_rev c4 ∧ c4.data.mem (sAt sCur) = idx ∧
        c4.data.mem (sAt sAuthL) = authAcc (idx + 1) ∧ c4.data.mem (sAt sUcL) = ucAcc (idx + 1) ∧
        V1Keep E.C.hp E.hp_rev mkAU c0.data.mem c4.data.mem) 7 7 9 hb5Ite (cnd_lt hu2_3 hu4_3)
      (fun hlt2 hbT => by
        have hacc : authAcc idx + bytesFldLen Li = authAcc (idx + 1) ∧ ucAcc idx = ucAcc (idx + 1) ∧ authAcc (idx + 1) ≤ v1AuthLen E.v1 := by
          dsimp only [authAcc, ucAcc, v1AuthLen, sl5, Li]; rcases (show idx = 0 ∨ idx = 1 by pm_omega) with rfl | rfl <;> simp
        exact sTe (addScr_detT hbT (by decide) (fits_mono hf5 (by pm_omega))) ⟨outInv_goto _ _ hI3, hm3c ▸ hsA, hu3_3⟩
          fun _ ⟨hI4, hm4⟩ => ⟨hI4, by rw [hm4]; upd_o; rw [goto, hm3c]; exact hsC,
            by rw [hm4, Function.update_self, hacc.1], by rw [hm4]; upd_o; rw [goto, hm3c, hsU, hacc.2.1],
            hm4.symm ▸ vk_upd (hm3c.symm ▸ hk)⟩)
      (fun hge2 hbE => by
        have hacc : ucAcc idx + bytesFldLen Li = ucAcc (idx + 1) ∧ authAcc idx = authAcc (idx + 1) ∧ ucAcc (idx + 1) ≤ v1UcLen E.v1 := by
          dsimp only [ucAcc, authAcc, v1UcLen, sl5, Li]; rcases (show idx = 2 ∨ idx = 3 ∨ idx = 4 by pm_omega) with rfl | rfl | rfl <;> simp [Nat.add_assoc]
        exact sTe (addScr_detT hbE (by decide) (fits_mono hf5 (by pm_omega))) ⟨outInv_goto _ _ hI3, hm3c ▸ hsU, hu3_3⟩
          fun _ ⟨hI4, hm4⟩ => ⟨outInv_goto _ _ hI4, by rw [goto, hm4]; upd_o; rw [goto, hm3c]; exact hsC,
            by rw [goto, hm4]; upd_o; rw [goto, hm3c, hsA, hacc.2.1], by rw [goto, hm4, Function.update_self, hacc.1],
            hm4.symm ▸ vk_upd (hm3c.symm ▸ hk)⟩)
      (fun c4 ⟨hI4, hC4, hA4, hU4, hk4⟩ => sTe (incCur_out_detT hb5Inc (by pm_omega) (by decide)) ⟨hI4, hC4⟩
        fun _ ⟨hI5, hu2_5, hu4_5, hm5⟩ => ⟨hu2_5, hu4_5, hI5, by rw [hm5, Function.update_self],
          by rw [hm5]; upd_o; exact hA4, by rw [hm5]; upd_o; exact hU4, hm5.symm ▸ vk_upd hk4⟩)
  · have hAuth5 : authAcc 5 = v1AuthLen E.v1 := by dsimp only [authAcc, v1AuthLen, sl5]; simp
    have hUc5 : ucAcc 5 = u64FldLen E.v1.ucEpoch + bytesFldLen E.v1.b3.len + bytesFldLen E.v1.b4.len + bytesFldLen E.v1.b5.len := by
      dsimp only [ucAcc, sl5]; simp [Nat.add_assoc]
    have hs84 := (outInv_lo_sub hIL (k := 84) (by decide)).trans E.hS.s84
    oi_go 4 hbP84 hIL [hIL.hxF] => c7 hI7 hr7 hm7
    refine detTAt_ite_cases (E.v1.authPresent = 0) hbPostIte (cnd_eq (by csym_reg hr7 [hIL.hxF, hs84]) (by csym_reg hr7 []))
      (fun hap0 _ => detTAt_done ⟨outInv_goto _ _ hI7, by rw [goto, hm7, hsA5, hAuth5],
        by rw [goto, hm7, hsU5]; simp only [v1UcLen, show ¬(E.v1.authPresent = 1) by pm_omega, ↓reduceIte, Nat.add_zero, hUc5], hm7.symm ▸ hk5⟩)
      (fun hne hbE => ?_) (hL := by v1_len)
    v1_len; have hap1 : E.v1.authPresent = 1 := by pm_omega
    have huc_eq : ucAcc 5 + bytesUncondLen (v1AuthLen E.v1) = v1UcLen E.v1 := by simp only [v1UcLen, hap1, ↓reduceIte, hUc5]
    obtain ⟨hbLM, hbAddU⟩ := blkT3 (oB := o + 122) hbE
    obtain ⟨hbLA, hbMLA⟩ := blkT4 (oB := o + 102) hbLM rfl
    have hI7g := outInv_goto c7 (o + 98 + 1) hI7
    oi_go 3 hbLA hI7g [goto, hI7.hxF] => c8 hI8 hr8 hm8
    refine sTB (maskLebAdd_detTB (L := v1AuthLen E.v1) (by simpa only [show o + 102 + 7 = o + 109 by pm_omega] using hbMLA)
        (fits_mono hf5 (by unfold v1UcLen at hUbnd; simp only [hap1, ↓reduceIte] at hUbnd; pm_omega)))
      ⟨hI8, by csym_reg hr8 [hI7.hxF, hm7, hsA5, hAuth5]⟩ fun _ ⟨hI9, hm9, hu3_9⟩ =>
      sTe (addScr_detT (oldVal := ucAcc 5) hbAddU (by decide) (fits_mono hf5 (by pm_omega)))
        ⟨hI9, by rw [hm9, hm8, goto, hm7]; exact hsU5, hu3_9⟩ fun _ ⟨hI10, hm10⟩ =>
        ⟨outInv_repc hI10, by rw [goto, hm10]; upd_o; rw [hm9, hm8, goto, hm7, hsA5, hAuth5],
         by rw [goto, hm10, Function.update_self, huc_eq], by rw [goto, hm10]; exact vk_upd (by rw [hm9, hm8, goto, hm7]; exact hk5)⟩

theorem calcEncDecLen_detTB {o : Nat} (hb : BlockAt p o (calcEncDecLenCode o)) :
    DB o 87
      (fun c => OI E.C E.hp_rev c ∧ c.data.mem (sAt sPtsSum) = repSlicesLen E.v1.encPts ∧
        c.data.mem (sAt sPolSum) = repSlicesLen E.v1.encPolys ∧ c.data.mem (sAt sDecSum) = repSlicesLen E.v1.decPts)
      (fun c c' => OI E.C E.hp_rev c' ∧ c'.data.mem (sAt sEncL) = v1EncLen E.v1 ∧
        c'.data.mem (sAt sDecL) = v1DecLen E.v1 ∧ V1Keep E.C.hp E.hp_rev mkED c.data.mem c'.data.mem) 260 := by
  have hf5 := five_n_plus_88_fits E.hw E.hEnv.hfBs
  obtain ⟨_, _, _, _, _, _, hEbnd, hDbnd⟩ := v1_lengths_eq E.hv1V
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hencIdx_lt, _, _, _, _, hdecNeed_lt, hdecPol_lt, _, hdecC, _, _⟩ := E.hv1V
  obtain ⟨h0, hbTl⟩ := blkT7 (oB := o + 71) (hb : BlockAt p o _)
  obtain ⟨h0, hbU3⟩ := blkL (oB := o + 55) h0
  obtain ⟨h0, hbM2⟩ := blkT2 (oB := o + 49) h0
  obtain ⟨h0, hbU2⟩ := blkL (oB := o + 33) h0
  obtain ⟨h0, hbM1⟩ := blkT6 (oB := o + 19) h0
  obtain ⟨hbL96, hbU1⟩ := blkL (oB := o + 3) h0 rfl
  refine detTAt_intro fun c0 ⟨hI0, hsPS, hsPoS, hsDS⟩ => ?_
  have hs96 := (outInv_lo_sub hI0 (k := 96) (by decide)).trans E.hS.s96
  oi_go 3 hbL96 hI0 [hI0.hxF] => c1 hI1 hr1 hm1
  refine sTB (u64FldLen_detTB hbU1 (lt_trans hencIdx_lt (by decide))) ⟨hI1, by csym_reg hr1 [hI0.hxF, hs96]⟩ fun c2 ⟨hI2, hm2, hu3_2⟩ => ?_
  have hm20 := hm2.trans hm1; have hsPS2 := hm20 ▸ hsPS; have hsPoS2 := hm20 ▸ hsPoS
  have hs100 := (outInv_lo_sub hI2 (k := 100) (by decide)).trans E.hS.s100
  have hfE : Fits w (u64FldLen E.v1.encIdx + repSlicesLen E.v1.encPts + repSlicesLen E.v1.encPolys) :=
    fits_mono hf5 (by unfold v1EncLen at hEbnd; pm_omega)
  have hfE1 : Fits w (u64FldLen E.v1.encIdx + repSlicesLen E.v1.encPts) := fits_mono hfE (by pm_omega)
  oi_st 14 hbM1 hI2 [hI2.hxF, hu3_2, hsPS2, hsPoS2] => c3 hI3 hr3 hm3
  rw [show u64FldLen E.v1.encIdx + repSlicesLen E.v1.encPts + repSlicesLen E.v1.encPolys = v1EncLen E.v1 by rfl] at hm3
  refine sTB (u64FldLen_detTB hbU2 (lt_trans hdecNeed_lt (by decide))) ⟨hI3, by csym_reg hr3 [hI2.hxF]; exact hs100⟩ fun c4 ⟨hI4, hm4, hu3_4⟩ => ?_
  have hs101 := (outInv_lo_sub hI4 (k := 101) (by decide)).trans E.hS.s101
  oi_st 6 hbM2 hI4 [hI4.hxF, hu3_4] => c5 hI5 hr5 hm5
  refine sTB (u64FldLen_detTB hbU3 (lt_trans hdecPol_lt (by decide))) ⟨hI5, by csym_reg hr5 [hI4.hxF]; exact hs101⟩ fun c6 ⟨hI6, hm6, hu3_6⟩ => ?_
  have hk06 : V1Keep E.C.hp E.hp_rev mkED c0.data.mem c6.data.mem :=
    hm6.symm ▸ hm5.symm ▸ vk_upd (hm4.symm ▸ hm3.symm ▸ vk_upd (hm20.symm ▸ vk_refl))
  have hsDL6 : c6.data.mem (sAt sDecL) = u64FldLen E.v1.decPtsNeeded := by rw [hm6, hm5, Function.update_self]
  have hhd6 := hI6.hhd; have hcur6 := hI6.hcur
  have hsDS6 : c6.data.mem (sAt sDecSum) = repSlicesLen E.v1.decPts := vks hk06 hsDS
  have hs103 := (outInv_lo_sub hI6 (k := 103) (by decide)).trans E.hS.s103
  have hfD : Fits w (v1DecLen E.v1) := fits_mono hf5 (by pm_omega)
  have hfD1 : Fits w (u64FldLen E.v1.decPtsNeeded + u64FldLen E.v1.decPolys) := fits_mono hfD (by unfold v1DecLen; pm_omega)
  have hfD2 : Fits w (u64FldLen E.v1.decPtsNeeded + u64FldLen E.v1.decPolys + repSlicesLen E.v1.decPts) := fits_mono hfD (by unfold v1DecLen; pm_omega)
  have hfD3 : Fits w (E.v1.decIsComplete + E.v1.decIsComplete) := fits_64 E.hw (by pm_omega)
  have hfD4 : Fits w (u64FldLen E.v1.decPtsNeeded + u64FldLen E.v1.decPolys + repSlicesLen E.v1.decPts + (E.v1.decIsComplete + E.v1.decIsComplete)) :=
    fits_mono hfD (by unfold v1DecLen; pm_omega)
  refine detTAt_csym_end hbTl (by csym_run)
    (by have := hI6.hhd; have := hI6.hcur; csym_eval [hI6.hxF, hu3_6, hsDL6, hsDS6, hs103]; fits_o E.hw E.hfr)
    (by have := hI6.hhd; have := hI6.hcur; have := E.hBr; csym_eval [hI6.hxF]; t_o) fun c7 hq7 hr7 hm7 => ?_
  csym_eval [hI6.hxF, hu3_6, hsDL6, hsDS6, hs103] at hm7
  rw [show u64FldLen E.v1.decPtsNeeded + u64FldLen E.v1.decPolys + repSlicesLen E.v1.decPts +
    (E.v1.decIsComplete + E.v1.decIsComplete) = v1DecLen E.v1 by unfold v1DecLen; pm_omega] at hm7
  exact ⟨oi_scr hI6 hq7 hr7 hm7, by rw [hm7]; upd_o; rw [hm6, hm5]; upd_o; rw [hm4, hm3, Function.update_self],
    by rw [hm7, Function.update_self], hm7.symm ▸ vk_upd hk06⟩

def chkRawSum (v1 : FlatV1) (idx : Nat) : Nat :=
  (if 1 ≤ idx ∧ v1.ucPresent = 1 then bytesUncondLen (v1UcLen v1) else 0) +
  (if 2 ≤ idx ∧ v1.encPresent = 1 then bytesUncondLen (v1EncLen v1) else 0) +
  (if 3 ≤ idx ∧ v1.decPresent = 1 then bytesUncondLen (v1DecLen v1) else 0)

theorem calcChkLen_detTB {o : Nat} (hb : BlockAt p o (calcChkLenCode o)) :
    DB o 106
      (fun c => OI E.C E.hp_rev c ∧ c.data.mem (sAt sUcL) = v1UcLen E.v1 ∧
        c.data.mem (sAt sEncL) = v1EncLen E.v1 ∧ c.data.mem (sAt sDecL) = v1DecLen E.v1)
      (fun c c' => OI E.C E.hp_rev c' ∧ c'.data.mem (sAt sChkL) = (v1ChunkedRaw E.v1 E.bs).length % 2 ^ 64 ∧
        V1Keep E.C.hp E.hp_rev mkCh c.data.mem c'.data.mem) 440 := by
  have ⟨_, _, _, hucP, _, _, _, _, _, _, _, _, _, _, hencP, _, _, _, _, hdecP, _⟩ := E.hv1V
  obtain ⟨_, hU_eq, hE_eq, hD_eq, _, _, _, _⟩ := v1_lengths_eq E.hv1V
  have hchk3_eq : chkRawSum E.v1 3 = (v1ChunkedRaw E.v1 E.bs).length := by
    unfold v1ChunkedRaw chkRawSum; simp only [List.length_append]
    by_cases h1 : E.v1.ucPresent = 1 <;> by_cases h2 : E.v1.encPresent = 1 <;> by_cases h3 : E.v1.decPresent = 1 <;>
      simp [h1, h2, h3, encSubMsg_length, hU_eq, hE_eq, hD_eq]
  obtain ⟨hbPre, hbLoop⟩ := blkL (oB := o + 27) (hb : BlockAt p o _) rfl
  obtain ⟨hbrC, hbBC, hjmpC⟩ := loopParts 77 (by simpa only [calcChkLoop, show o + 27 + 79 = o + 27 + 77 + 2 by pm_omega] using hbLoop)
  dsimp only [calcChkBody] at hbBC; simp only [show o + 28 + 8 = o + 36 by pm_omega] at hbBC
  obtain ⟨hbC0, hbCInc⟩ := blkT4 (oB := o + 96) hbBC
  obtain ⟨hbCPr, hbCIte⟩ := blkL (oB := o + 36) hbC0 rfl
  let pres3 : List Nat := [E.v1.ucPresent, E.v1.encPresent, E.v1.decPresent]
  let len3 : List Nat := [v1UcLen E.v1, v1EncLen E.v1, v1DecLen E.v1]
  refine detTAt_intro fun c0 ⟨hI0, hsUL0, hsEL0, hsDL0⟩ => ?_
  have h82 := (outInv_lo_sub hI0 (k := 82) (by decide)).trans E.hS.s82
  have h95 := (outInv_lo_sub hI0 (k := 95) (by decide)).trans E.hS.s95
  have h99 := (outInv_lo_sub hI0 (k := 99) (by decide)).trans E.hS.s99
  oi_st 27 hbPre hI0 [hI0.hxF, h82, h95, h99] => cB hIB hrB hmB
  let InvC : Nat → RAMCfg numRegs → Prop := fun idx c =>
    OI E.C E.hp_rev c ∧ c.data.mem (sAt sCur) = idx ∧ c.data.mem (sAt sChkL) = chkRawSum E.v1 idx % 2 ^ 64 ∧
    c.data.mem (sAt sTmp0) = E.v1.ucPresent ∧ c.data.mem (sAt sTmp1) = E.v1.encPresent ∧
    c.data.mem (sAt sTmp2) = E.v1.decPresent ∧ V1Keep E.C.hp E.hp_rev mkCh c0.data.mem c.data.mem
  refine for_u2u4_fixed (lo := 0) (hi := 3) (Inv := InvC) (tB := 133) hbrC hjmpC (by decide)
    (by csym_reg hrB []) (by csym_reg hrB [])
    ⟨hIB, by rw [hmB, Function.update_self], by rw [hmB]; upd_o; rfl, by rw [hmB]; upd_o,
      by rw [hmB]; upd_o, by rw [hmB]; upd_o, hmB.symm ▸ by vk_upds vk_refl⟩
    (fun idx _ hidx c ⟨hI, hsC, hsChk, hsT0, hsT1, hsT2, hk⟩ => ?_)
    (fun _ ⟨hIF, _, hsCF, _, _, _, hkF⟩ => detTAt_done ⟨hIF, hsCF.trans (congrArg (· % 2 ^ 64) hchk3_eq), hkF⟩)
    (fun _ _ _ ⟨hI, h⟩ => ⟨outInv_goto _ _ hI, h⟩)
  let pi := pres3[idx]'(by simp only [pres3, List.length_cons, List.length_nil]; pm_omega)
  let Li := len3[idx]'(by simp only [len3, List.length_cons, List.length_nil]; pm_omega)
  have ⟨hpi01, hpi_mem, hLi_mem⟩ : pi ≤ 1 ∧ c.data.mem (sAt (sTmp0 + idx)) = pi ∧ c.data.mem (sAt (sUcL + idx)) = Li := by
    have hk9 : c.data.mem (sAt (sUcL + idx)) = c0.data.mem (sAt (sUcL + idx)) :=
      vk_slot hk (by have := hI.hhd; have := hI.hcur; somega) (by interval_cases idx <;> decide)
    dsimp only [pres3, len3, pi, Li]
    interval_cases idx <;> exact ⟨by first | exact hucP | exact hencP | exact hdecP,
      by first | exact hsT0 | exact hsT1 | exact hsT2, hk9.trans (by first | exact hsUL0 | exact hsEL0 | exact hsDL0)⟩
  oi_go 8 hbCPr hI [hI.hxF, hsC] => c1 hI1 hr1 hm1
  refine ite_step (pi = 0) (fun c2 => OI E.C E.hp_rev c2 ∧ c2.data.mem (sAt sCur) = idx ∧
      c2.data.mem (sAt sChkL) = chkRawSum E.v1 (idx + 1) % 2 ^ 64 ∧
      c2.data.mem (sAt sTmp0) = E.v1.ucPresent ∧ c2.data.mem (sAt sTmp1) = E.v1.encPresent ∧
      c2.data.mem (sAt sTmp2) = E.v1.decPresent ∧ V1Keep E.C.hp E.hp_rev mkCh c0.data.mem c2.data.mem)
    58 0 116 hbCIte (cnd_eq (by csym_reg hr1 [hI.hxF, hsC]; exact hpi_mem) (by csym_reg hr1 []))
    (fun hpi0 _ => by
      have hsum_same : chkRawSum E.v1 (idx + 1) = chkRawSum E.v1 idx := by
        unfold chkRawSum; rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 by pm_omega) with rfl | rfl | rfl <;>
          (simp only [pres3, pi, List.getElem_cons_zero, List.getElem_cons_succ] at hpi0; simp [hpi0])
      exact detTAt_done ⟨outInv_goto _ _ hI1, hm1.symm ▸ hsC, by rw [goto, hm1, hsChk, hsum_same],
        hm1.symm ▸ hsT0, hm1.symm ▸ hsT1, hm1.symm ▸ hsT2, hm1.symm ▸ hk⟩)
    (fun hne hbE => by
      have hpi1 : pi = 1 := by pm_omega
      have hsum_step : (chkRawSum E.v1 idx % 2 ^ 64 + bytesUncondLen Li % 2 ^ 64) % 2 ^ 64 = chkRawSum E.v1 (idx + 1) % 2 ^ 64 := by
        rw [← Nat.add_mod]; congr 1; unfold chkRawSum
        rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 by pm_omega) with rfl | rfl | rfl <;>
          (simp only [pres3, pi, List.getElem_cons_zero, List.getElem_cons_succ] at hpi1
           simp only [len3, Li, List.getElem_cons_zero, List.getElem_cons_succ]; simp [hpi1])
      obtain ⟨h0, hbE9⟩ := blkL (oB := o + 92) (by simpa only [show o + 36 + 1 = o + 37 by pm_omega, show o + 28 + 23 = o + 51 by pm_omega, show o + 28 + 36 = o + 64 by pm_omega, show o + 28 + 52 = o + 80 by pm_omega] using hbE)
      obtain ⟨h0, hbE8⟩ := blkL (oB := o + 80) h0
      obtain ⟨h0, hbE7⟩ := blkT2 (oB := o + 76) h0
      obtain ⟨h0, hbE6⟩ := blkL (oB := o + 64) h0
      obtain ⟨h0, hbE5⟩ := blkL (oB := o + 61) h0
      obtain ⟨hbE1, hbE4⟩ := blkL (oB := o + 51) h0
      have hll_lt : lebLen64 Li + 1 < 2 ^ 64 := by have := leb_len_mod64 Li; unfold lebLen64; pm_omega
      have hll : (leb (Li % 2 ^ 64)).length = lebLen64 Li := rfl
      have hhd := hI1.hhd; have hcur := hI1.hcur; have hBr := E.hBr
      refine detTAt_csym_ns 14 hbE1 (by dsimp only [mask64XACode]; csym_run)
        (by csym_eval [goto, hI1.hxF, hm1, hsC, hLi_mem, hm64_val]; fits_o E.hw E.hfr
            exact fits_64 E.hw (lt_of_le_of_lt Nat.and_le_right (by decide)))
        (by csym_eval [goto, hI1.hxF, hm1, hsC]; t_o) fun c3 hq3 hr3 hm3 => ?_
      have hI3 := outInv_sym_ns (outInv_goto _ _ hI1) hq3 hr3 hm3
      have hxE3 : c3.data.regs xE = Li % 2 ^ 64 := by csym_reg hr3 [goto, hI1.hxF, hm1, hsC, hm64_val, and_two_pow_sub_one]; rw [hLi_mem]
      refine sTB (lebLen_outInv_detTB (n := Li % 2 ^ 64) hbE4 (Nat.mod_lt _ (by decide)))
        ⟨hI3, by csym_reg hr3 [goto, hI1.hxF, hm1, hsC, hm64_val, and_two_pow_sub_one]; rw [hLi_mem]⟩ fun c4 ⟨hI4, hm4, hu3_4, hr4⟩ => ?_
      have hxE4 := (hr4 xE (by decide) (by decide)).trans hxE3
      refine detTAt_csym_ns 3 hbE5 (by csym_run)
        (by csym_eval [hu3_4, hll]; exact ⟨fits_64 E.hw hll_lt, fits_64 E.hw (by decide)⟩) (by exact True.intro)
        fun c5 hq5 hr5 hm5 => sTB (addMod64_detTB (a := lebLen64 Li + 1) (b := Li % 2 ^ 64) hbE6 hll_lt (Nat.mod_lt _ (by decide)))
          ⟨outInv_sym_ns hI4 hq5 hr5 hm5, by csym_reg hr5 [hu3_4, hll], by csym_reg hr5 [hxE4]⟩ fun c6 ⟨hI6, hm6, hxA6⟩ => ?_
      have hm_eq6 : c6.data.mem = c.data.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans hm1)))
      oi_go 4 hbE7 hI6 [hI6.hxF] => c7 hI7 hr7 hm7
      refine sTB (addMod64_detTB (a := chkRawSum E.v1 idx % 2 ^ 64) (b := bytesUncondLen Li % 2 ^ 64) hbE8
          (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)))
        ⟨hI7, by csym_reg hr7 [hI6.hxF, hm_eq6, hsChk], by csym_reg hr7 [hxA6, bytesUncondLen_mod64]⟩ fun c8 ⟨hI8, hm8, hxA8⟩ =>
        detTAt_csym_end hbE9 (by csym_run)
          (by csym_eval [hI8.hxF]; fits_o E.hw E.hfr) (by csym_eval [hI8.hxF]; t_o) fun c9 hq9 hr9 hm9 => by
            csym_eval [hI8.hxF, hxA8] at hm9
            have hmA : c9.data.mem = Function.update c.data.mem (sAt sChkL) ((chkRawSum E.v1 idx % 2 ^ 64 + bytesUncondLen Li % 2 ^ 64) % 2 ^ 64) := by
              rw [hm9, hm8, hm7, hm_eq6]
            exact ⟨outInv_goto _ _ (oi_scr hI8 hq9 hr9 hm9), by rw [goto, hmA]; upd_o; exact hsC,
              by rw [goto, hmA, Function.update_self, hsum_step], by rw [goto, hmA]; upd_o; exact hsT0,
              by rw [goto, hmA]; upd_o; exact hsT1, by rw [goto, hmA]; upd_o; exact hsT2, by rw [goto, hmA]; exact vk_upd hk⟩)
    (fun c2 ⟨hI2, hC2, hCh2, hT0, hT1, hT2, hk2⟩ => sTe (incCur_out_detT hbCInc (by pm_omega) (by decide)) ⟨hI2, hC2⟩
      fun _ ⟨hI3, hu2_3, hu4_3, hm3⟩ => ⟨hu2_3, hu4_3, hI3, by rw [hm3, Function.update_self],
        by rw [hm3]; upd_o; exact hCh2, by rw [hm3]; upd_o; exact hT0, by rw [hm3]; upd_o; exact hT1,
        by rw [hm3]; upd_o; exact hT2, hm3.symm ▸ vk_upd hk2⟩)

/-! ### Stage 1c: Clamped emitters, `emitV1Uc`, `emitV1EncDec`, `buildOptV1_detTB` -/

theorem v1_incScr_detT {s lim o idx : Nat} {xs : Bytes}
    (hb : BlockAt p o (ldScr s u2 +++ [.const u4 1, .bin .add u2 u2 u4] +++ stScr s u2 +++ [.const u4 lim]))
    (hs1 : 1 ≤ s) (hs2 : s < sRes) (hidx : idx < 2 ^ 64 - 1) (hlim : lim < 2 ^ 64) :
    DetT (spec := spec) w M p o 9 (fun c => VS E xs c ∧ c.data.mem (sAt s) = idx)
      (execs (ldScr s u2 +++ [.const u4 1, .bin .add u2 u2 u4] +++ stScr s u2 +++ [.const u4 lim]))
      (fun c c' => VS E xs c' ∧ c'.data.regs u2 = idx + 1 ∧ c'.data.regs u4 = lim ∧
        c'.data.mem = Function.update c.data.mem (sAt s) (idx + 1)) 9 (fun _ => E.B0) := by
  dsimp only [sRes] at hs2
  exact detT_csym_mk hb (by csym_run)
    (fun c ⟨hV, hsM⟩ => by have := hV.hI.hhd; have := hV.hI.hcur; csym_eval [hV.hI.hxF, hsM]; fits_o E.hw E.hfr)
    (fun c ⟨hV, _⟩ => by have := hV.hI.hhd; have := hV.hI.hcur; have := E.hBr; csym_eval [hV.hI.hxF]; t_o)
    (fun c ⟨hV, hsM⟩ c1 hq1 hr1 hm1 => by
      csym_eval [hV.hI.hxF, hsM] at hm1
      exact ⟨vs_scr hV hq1 hr1 hm1, by csym_reg hr1 [hV.hI.hxF, hsM], by csym_reg hr1 [], hm1⟩)

theorem v1_incScrLd_detT {o idx lim : Nat} {xs : Bytes}
    (hb : BlockAt p o (ldScr sTmp3 u2 +++ [.const u4 1, .bin .add u2 u2 u4] +++ stScr sTmp3 u2 +++ ldScr sSide u4))
    (hidx : idx < 2 ^ 64 - 1) :
    DetT (spec := spec) w M p o 11 (fun c => VS E xs c ∧ c.data.mem (sAt sTmp3) = idx ∧ c.data.mem (sAt sSide) = lim)
      (execs (ldScr sTmp3 u2 +++ [.const u4 1, .bin .add u2 u2 u4] +++ stScr sTmp3 u2 +++ ldScr sSide u4))
      (fun c c' => VS E xs c' ∧ c'.data.regs u2 = idx + 1 ∧ c'.data.regs u4 = lim ∧
        c'.data.mem = Function.update c.data.mem (sAt sTmp3) (idx + 1)) 11 (fun _ => E.B0) :=
  detT_csym_mk hb (by csym_run)
    (fun c ⟨hV, hsT, _⟩ => by have := hV.hI.hhd; have := hV.hI.hcur; csym_eval [hV.hI.hxF, hsT]; fits_o E.hw E.hfr)
    (fun c ⟨hV, _, _⟩ => by have := hV.hI.hhd; have := hV.hI.hcur; have := E.hBr; csym_eval [hV.hI.hxF]; t_o)
    (fun c ⟨hV, hsT, hsS⟩ c1 hq1 hr1 hm1 => by
      csym_eval [hV.hI.hxF, hsT] at hm1
      exact ⟨vs_scr hV hq1 hr1 hm1, by csym_reg hr1 [hV.hI.hxF, hsT], by csym_reg hr1 [hV.hI.hxF, hsT, hsS], hm1⟩)

theorem openV1Out_detT {o : Nat} (hb : BlockAt p o (openV1OutCode w)) :
    DetT (spec := spec) w M p o 25 (OI E.C E.hp_rev) (execs (openV1OutCode w))
      (fun c c' => VS E [] c' ∧ V1Keep E.C.hp (E.C.hp + 256) mk0 c.data.mem c'.data.mem ∧
        AgreeOn (E.C.hpDyn + 5) E.hp_rev c.data.mem c'.data.mem) 25 (fun _ => E.B0) := by
  have hw1 : 1 ≤ w := by have := E.hw; pm_omega
  have hfr2 : Fits w (E.hp_rev + 2) := fits_rev_of_emit E.hfh le_rfl
  refine detT_csym_mk hb (by csym_run_d openV1OutCode)
    (fun c hI => by
      have hhd := hI.hhd; have hcur := hI.hcur; csym_eval [hI.hhp, hI.hxF, hI.hsR]
      (try repeat' with_reducible refine And.intro ?_ ?_); all_goals first
        | exact Nat.lt_two_pow_self (n := w) | exact fits_64 E.hw (by decide)
        | exact fits_mono (Nat.lt_two_pow_self (n := w)) (Nat.sub_le _ _) | exact shift_one_lt (w := w) (by pm_omega)
        | exact fits_mono (shift_one_lt (w := w) (by pm_omega)) (Nat.sub_le _ _) | exact shift_mask_full_lt hw1
        | exact fits_mono hfr2 (by pm_omega))
    (fun c hI => by have := hI.hhd; have := hI.hcur; have := E.hBr; csym_eval [hI.hhp, hI.hxF, hI.hsR]; t_o)
    (fun c hI c1 hq1 hr1 hm1 => by
      have hhd := hI.hhd; have hcur := hI.hcur; csym_eval [hI.hhp, hI.hxF, hI.hsR] at hm1
      have hk' : ∀ z, z < E.hp_rev → z ≠ E.C.hp + 128 → z ≠ E.C.hpDyn + 1 → c1.data.mem z = c.data.mem z :=
        fun z hz h1 h2 => by rw [hm1]; upd_o
      exact ⟨⟨outInv_of_agree hI (hq1.trans hI.hq) (rk hr1 regFp hI.hfp) (rk hr1 regHp hI.hhp)
          (rk hr1 xF hI.hxF) hcur (fun z hz => hk' z (by pm_omega)),
        ⟨by csym_reg hr1 [], by csym_reg hr1 []; exact shift_mask_full hw1, by csym_reg hr1 []; rfl⟩,
        by rw [hm1]; upd_o, by rw [hm1]; upd_o, by csym_reg hr1 [hI.hhp], by csym_reg hr1 []; rfl,
        by simp only [List.length_nil, Nat.sub_zero]; rw [hm1, Function.update_self], fun _ hi => by simp at hi,
        by simp only [List.take_nil, List.length_nil, Nat.mul_zero, Nat.zero_div, Nat.zero_mod, Nat.add_zero, Nat.pow_zero]
           rw [hm1]; upd_o; decide⟩,
        fun z hz hcl => hk' z (by pm_omega) (hcl 0 (by decide) (by decide)) (by pm_omega),
        fun z hz1 hz2 => hk' z hz2 (by pm_omega) (by pm_omega)⟩)

theorem emitCByteReg_detTB {o : Nat} {xs : Bytes} (hb : BlockAt p o (emitCByteReg o)) (b : BitVec 8) :
    DB o 25 (fun c => VS E xs c ∧ c.data.regs xE = b.toNat)
      (fun c c' => VS E (xs ++ [b]) c' ∧ c'.data.regs xA = c.data.regs xA ∧
        c'.data.regs xS = c.data.regs xS ∧ VKM E mk0 c.data.mem c'.data.mem) 25 := by
  have hw0 := E.hw0
  obtain ⟨hbPre, hbIte⟩ := blkL (oB := o + 2) (hb : BlockAt p o _) rfl
  refine detTAt_intro fun c0 ⟨hV0, hxE0⟩ => ?_
  have hhd := hV0.hI.hhd; have hcur := hV0.hI.hcur; have hBr := E.hBr
  vs_go 2 hbPre hV0 [hV0.hI.hxF] => c1 hV1 hr1 hm1
  have hu1_1 : c1.data.regs u1 = 64000 - xs.length := by csym_reg hr1 [hV0.hI.hxF, hV0.hsRem]
  have hxA1 := csym_reg_keep hr1 xA; have hxS1 := csym_reg_keep hr1 xS; have hxE1 := rk hr1 xE hxE0
  refine detTAt_ite_cases (64000 - xs.length = 0) hbIte (cnd_eq hu1_1 (by csym_reg hr1 []))
    (fun hrem0 _ => detTAt_done ⟨v1Stream_append_of_clamped [b] (by pm_omega) (v1Stream_goto _ _ hV1), hxA1, hxS1, hm1.symm ▸ vk_refl⟩)
    (fun hrem0 hbE => ?_)
  have htk0 : xs.take 64000 = xs := List.take_of_length_le (by pm_omega)
  have htk1 : (xs ++ [b]).take 64000 = xs ++ [b] := List.take_of_length_le (by simp only [List.length_append, List.length_singleton]; pm_omega)
  let P0 := 9 * xs.length; have hP0_eq : 9 * (xs.take 64000).length = P0 := by rw [htk0]
  let g_val := 2 * b.toNat + 1; have hg_lt := frame_lt b.toNat b.isLt; have hb_lt := b.isLt
  obtain ⟨hbWW, hbWPo⟩ := blkL (oB := o + 22) (by simpa only [emitCByteWriteArm] using hbE)
  obtain ⟨hbWPr, hbWr⟩ := blkL (oB := o + 8) hbWW rfl
  simp only [emitCByteWriteArm_length]
  refine detTAt_csym 5 hbWPr (by csym_run)
    (by csym_eval [goto, hV1.hI.hxF, hu1_1, hxE1]; fits_o E.hw E.hfr)
    (by csym_eval [goto, hV1.hI.hxF]; t_o) fun c2 hq2 hr2 hm2 => ?_
  let m1 := Function.update c0.data.mem (E.C.hp + 128) (64000 - xs.length - 1)
  csym_eval [goto, hV1.hI.hxF, hu1_1] at hm2
  have hI2 : OI E.C E.hp_rev c2 := oi_scr (outInv_goto _ _ hV1.hI) hq2 hr2 hm2
  have hm2' : c2.data.mem = m1 := by rw [hm2, hm1]
  have hinv_m1 : m1 (E.hp_rev + 2 + P0 / w) < 2 ^ (P0 % w) := by
    dsimp only [m1]; rw [Function.update_of_ne (by generalize P0 / w = q; pm_omega), ← hP0_eq]; exact hV0.hinv
  have hB2 := bitRegs_sym_keep hV1.hB hr2; have hD2 := rk hr2 xD hV1.hxD; have hP2 := rk hr2 xP (hV1.hxP.trans hP0_eq)
  have hu3_2 : c2.data.regs u3 = g_val := by csym_reg hr2 [hxE1, g_val]; pm_omega
  have hA2 := rk hr2 xA hxA1; have hS2 := rk hr2 xS hxS1
  have hdivP : P0 / w ≤ 576000 / w := Nat.div_le_div_right (show P0 ≤ 576000 by dsimp only [P0]; pm_omega)
  refine sT (wrK_detT (spec := spec) (M := M) (o + 8) E.B0 hbWr (E.hp_rev + 2) P0 g_val 9 E.hw (by pm_omega) hg_lt
      (fits_mono E.hfh (by pm_omega)) (fits_64 E.hw (by dsimp only [P0]; pm_omega)) (by have := E.hB; pm_omega))
    ⟨hB2.hW, hD2, hP2, hu3_2, hm2'.symm ▸ hinv_m1⟩ fun c3 ⟨hq3, hm3, hK3⟩ => ?_
  have hm3' : c3.data.mem = memW w m1 (E.hp_rev + 2) P0 g_val := hm2' ▸ hm3
  have hI3 := outInv_of_keep hI2 (hq3.trans hI2.hq) ((hK3 regFp (by decide)).trans hI2.hfp)
    ((hK3 regHp (by decide)).trans hI2.hhp) ((hK3 xF (by decide)).trans hI2.hxF) le_rfl
    fun z hz => by rw [hm3', hm2', memW_other _ _ _ _ _ (by generalize P0 / w = q; pm_omega) (by generalize P0 / w = q; pm_omega)]
  have hxP3 := (hK3 xP (by decide)).trans hP2
  refine detTAt_csym_ns_end hbWPo (by csym_run)
    (by csym_eval [hxP3]; exact ⟨fits_64 E.hw (by dsimp only [P0]; pm_omega), fits_64 E.hw (by decide)⟩)
    (by exact True.intro) fun c4 hq4 hr4 hm4 => ?_
  have hm4' : c4.data.mem = memW w m1 (E.hp_rev + 2) P0 g_val := hm4.trans hm3'
  have hk4 : VKM E mk0 c0.data.mem c4.data.mem := fun z hz hcl => by
    rw [hm4', memW_other _ _ _ _ _ (by generalize P0 / w = q; pm_omega) (by generalize P0 / w = q; pm_omega)]
    exact Function.update_of_ne (hcl 0 (by decide) (by decide)) _ _
  have hlen_app : ((xs ++ [b]).take 64000).length = xs.length + 1 := by rw [htk1, List.length_append, List.length_singleton]
  refine ⟨v1Stream_repc ⟨outInv_sym_ns hI3 hq4 hr4 hm4,
      bitRegs_sym_keep (bitRegs_of_eq hB2 (hK3 xW (by decide)) (hK3 xMask (by decide)) (hK3 xB (by decide))) hr4,
      (vk_ne hk4 (by pm_omega) (Or.inr (by pm_omega))).trans hV0.hd1, (vk_ne hk4 (by pm_omega) (Or.inr (by pm_omega))).trans hV0.hr0,
      rk hr4 xD ((hK3 xD (by decide)).trans hD2), by rw [hlen_app]; csym_reg hr4 [hxP3, P0]; pm_omega,
      by rw [hm4', memW_other _ _ _ _ _ (by generalize P0 / w = q; pm_omega) (by generalize P0 / w = q; pm_omega)]
         dsimp only [m1]; rw [Function.update_self, List.length_append, List.length_singleton]; pm_omega, fun i hi => ?_,
      by rw [hlen_app, hm4', show 9 * (xs.length + 1) = P0 + 9 by dsimp only [P0]; pm_omega]
         exact memW_inv hw0 m1 (E.hp_rev + 2) P0 g_val 9 (by have := E.hw; pm_omega) hg_lt hinv_m1⟩,
    rk hr4 xA ((hK3 xA (by decide)).trans hA2), rk hr4 xS ((hK3 xS (by decide)).trans hS2), hk4⟩
  rw [htk1, List.length_append, List.length_singleton] at hi; simp only [htk1, fl_append]; rw [hm4']
  by_cases hilt : i < P0
  · rw [sb_memW_lt hw0 _ _ _ _ _ hilt, List.getElem_append_left (by rw [fl_length]; exact hilt),
      show sb w m1 (E.hp_rev + 2) i = sb w c0.data.mem (E.hp_rev + 2) i by unfold sb; dsimp only [m1]; rw [Function.update_of_ne (by generalize i / w = q; pm_omega)],
      hV0.hbits i (by rw [hP0_eq]; exact hilt)]; simp only [htk0]
  · obtain ⟨t, rfl⟩ : ∃ t, i = P0 + t := ⟨i - P0, by dsimp only [P0] at hilt ⊢; pm_omega⟩
    rw [sb_memW_field hw0 _ _ _ _ _ (by have := E.hw; pm_omega) hinv_m1,
      List.getElem_append_right (by rw [fl_length]; dsimp only [P0]; pm_omega)]
    simp only [fl_length, show P0 + t - 9 * xs.length = t by dsimp only [P0]; pm_omega]
    exact frame_byte_testBit b t (by dsimp only [P0] at hi; pm_omega)

theorem emitCLit_detTB {o : Nat} {xs : Bytes} (b : BitVec 8) (hb : BlockAt p o (emitCLit b.toNat o)) :
    DB o 26 (VS E xs) (fun c c' => VS E (xs ++ [b]) c' ∧ VKM E mk0 c.data.mem c'.data.mem) 26 := by
  obtain ⟨hbC, hbB⟩ := blkL (oB := o + 1) (hb : BlockAt p o _) rfl; have hb_lt := b.isLt
  exact detTAt_intro fun c0 hV0 => detTAt_csym_ns 1 hbC (by csym_run) (by csym_eval []; exact fits_64 E.hw (by pm_omega))
    (by exact True.intro) fun _ hq1 hr1 hm1 => sTBe (emitCByteReg_detTB hbB b)
      ⟨v1Stream_sym_ns hV0 hq1 hr1 hm1, by csym_reg hr1 []⟩ fun _ ⟨hV2, _, _, hk2⟩ => ⟨hV2, hm1 ▸ hk2⟩

structure CVarSt where
  xs_cur : Bytes
  rem_leb : Bytes
  cur_m : Nat
  cur_flag : Nat

theorem emitCVar_detTB {o : Nat} {xs0 : Bytes} (hb : BlockAt p o (emitCVar o)) (n : Nat) (hn : n < 2 ^ 64) :
    DB o 40 (fun c => VS E xs0 c ∧ c.data.regs xA = n)
      (fun c c' => VS E (xs0 ++ leb n) c' ∧ VKM E mk0 c.data.mem c'.data.mem) (39 * (leb n).length + 3) := by
  obtain ⟨hbPre, hbLoop⟩ := blkL (oB := o + 2) (hb : BlockAt p o _) rfl
  obtain ⟨hbr, hbBody, hjmp⟩ := loopParts 36
    (by simpa only [emitCVarLoop, show o + 2 + 38 = o + 2 + 36 + 2 by pm_omega] using hbLoop)
    (hlb := by simp only [emitCVarBody, List.length_append, List.length_cons, List.length_nil, emitCVarStep_length, emitCByteReg_length])
  obtain ⟨hbSE, hbZ⟩ := blkL (oB := o + 38) (by simpa only [emitCVarBody, show o + 3 + 10 = o + 13 by pm_omega] using hbBody)
  obtain ⟨hbStp, hbEB⟩ := blkL (oB := o + 13) hbSE rfl
  refine detTAt_intro fun c0 ⟨hV0, hxA0⟩ => detTAt_csym_ns 2 hbPre (by csym_run)
    (by csym_eval []; exact ⟨fits_64 E.hw (by decide), fits_64 E.hw (by decide)⟩) (by exact True.intro) fun c1 hq1 hr1 hm1 => ?_
  let St : CVarSt → RAMCfg numRegs → Prop := fun a c =>
    a.xs_cur ++ a.rem_leb = xs0 ++ leb n ∧ (a.rem_leb = [] → a.cur_flag = 0) ∧
    (a.rem_leb ≠ [] → a.cur_flag ≠ 0 ∧ a.rem_leb = leb a.cur_m ∧ a.cur_m ≤ n) ∧
    VS E a.xs_cur c ∧ c.data.regs xA = a.cur_m ∧ c.data.regs xS = a.cur_flag ∧
    c.data.regs u4 = 0 ∧ VKM E mk0 c0.data.mem c.data.mem
  refine detTAt_while (.eq xS u4) St (fun a => a.rem_leb.length) (fun a => 39 * a.rem_leb.length + 1)
    hbr hjmp (fun _ _ _ ⟨h1, h2, h3, hV, h4⟩ => ⟨h1, h2, h3, v1Stream_goto _ _ hV, h4⟩) ⟨xs0, leb n, n, 1⟩
    ⟨rfl, fun h => absurd h (List.ne_nil_of_length_pos (leb_pos n)), fun _ => ⟨Nat.one_ne_zero, rfl, le_rfl⟩,
      v1Stream_sym_ns hV0 hq1 hr1 hm1, rk hr1 xA hxA0, by csym_reg hr1 [], by csym_reg hr1 [], hm1.symm ▸ vk_refl⟩
    (fun a hm0 => ⟨by pm_omega, fun _ _ ⟨_, hz, _, _, _, hxS, hu4, _⟩ => by simp only [condHolds, hxS, hu4, hz (List.eq_nil_of_length_eq_zero hm0), decide_true]⟩)
    (fun a hpos => ?_)
    (fun _ _ hend0 ⟨happ, _, _, hV, _, _, _, hk⟩ => by rw [List.eq_nil_of_length_eq_zero hend0, List.append_nil] at happ; exact detTAt_done ⟨happ ▸ hV, hk⟩)
    (hT := by dsimp only; pm_omega)
  have hne : a.rem_leb ≠ [] := List.ne_nil_of_length_pos hpos
  let b_cur : BitVec 8 := if a.cur_m < 128 then BitVec.ofNat 8 a.cur_m else BitVec.ofNat 8 (a.cur_m % 128 + 128)
  let rem_next : Bytes := if a.cur_m < 128 then [] else leb (a.cur_m / 128)
  let a' : CVarSt := ⟨a.xs_cur ++ [b_cur], rem_next, a.cur_m / 128, a.cur_m / 128⟩
  by_cases hA_ok : a.xs_cur ++ a.rem_leb = xs0 ++ leb n ∧ a.cur_flag ≠ 0 ∧ a.rem_leb = leb a.cur_m ∧ a.cur_m ≤ n
  swap
  · exact ⟨fun _ _ ⟨_, _, hnz, _, _, hxS, hu4, _⟩ => by simp only [condHolds, hxS, hu4, decide_eq_false_iff_not]; exact (hnz hne).1,
      ⟨a.xs_cur, [], 0, 0⟩, 0, by simpa only [List.length_nil] using hpos, by simp only [List.length_nil]; pm_omega,
      fun _ ⟨h1, _, hnz, _⟩ => absurd ⟨h1, (hnz hne).1, (hnz hne).2.1, (hnz hne).2.2⟩ hA_ok⟩
  obtain ⟨happ_a, _, hrem_eq, hm_le⟩ := hA_ok
  have hm_lt : a.cur_m < 2 ^ 64 := lt_of_le_of_lt hm_le hn
  have hleb_split : a.rem_leb = b_cur :: rem_next := by
    rw [hrem_eq]; by_cases h128 : a.cur_m < 128
    · simp only [b_cur, rem_next, h128, ↓reduceIte]; exact leb_of_lt128 h128
    · simp only [b_cur, rem_next, h128, ↓reduceIte]; rw [leb_eq_esr a.cur_m, leb_ge128 (by pm_omega), ← leb_eq_esr (a.cur_m / 128)]
  have hb_toNat : a.cur_m % 128 + (1 - (1 - a.cur_m / 128)) * 128 = b_cur.toNat := by
    dsimp only [b_cur]; by_cases h128 : a.cur_m < 128
    · simp only [h128, ↓reduceIte, Nat.div_eq_of_lt h128, BitVec.toNat_ofNat]; pm_omega
    · have := Nat.div_pos (a := a.cur_m) (b := 128) (by pm_omega) (by decide); simp only [h128, ↓reduceIte, BitVec.toNat_ofNat]; pm_omega
  refine ⟨fun _ _ ⟨_, _, hnz, _, _, hxS, hu4, _⟩ => by simp only [condHolds, hxS, hu4, decide_eq_false_iff_not]; exact (hnz hne).1,
    a', 36, by dsimp only [a']; rw [hleb_split]; simp only [List.length_cons, Nat.lt_succ_self],
    by dsimp only [a']; rw [hleb_split]; simp only [List.length_cons]; pm_omega, fun c ⟨_, _, _, hV, hxA, _, _, hk⟩ => ?_⟩
  have hdiv_le : a.cur_m / 128 ≤ a.cur_m := Nat.div_le_self _ _
  refine detTAt_csym_ns 10 hbStp (by csym_run_d emitCVarStep)
    (by csym_eval [hxA]; fits_o E.hw (fits_64 E.hw hm_lt)) (by exact True.intro) fun c1 hq1 hr1 hm1 => ?_
  have hxA1 : c1.data.regs xA = a.cur_m / 128 := by csym_reg hr1 [hxA]
  have hxS1 : c1.data.regs xS = a.cur_m / 128 := by csym_reg hr1 [hxA]
  exact sTB (emitCByteReg_detTB hbEB b_cur)
    ⟨v1Stream_sym_ns hV hq1 hr1 hm1, by csym_reg hr1 [hxA, show 64 + 64 = 128 by decide, hb_toNat]⟩
    fun _ ⟨hV2, hxA2, hxS2, hk2⟩ => detTAt_csym_ns_end hbZ (by csym_run)
      (by csym_eval []; exact fits_64 E.hw (by decide)) (by exact True.intro) fun _ hq3 hr3 hm3 =>
        ⟨by dsimp only [a']; rw [List.append_assoc, List.singleton_append, ← hleb_split, happ_a],
         by dsimp only [a', rem_next]; split_ifs with h128
            · exact fun _ => Nat.div_eq_of_lt h128
            · exact fun hnil => absurd hnil (List.ne_nil_of_length_pos (leb_pos _)),
         by dsimp only [a', rem_next]; split_ifs with h128
            · exact fun hne' => absurd rfl hne'
            · exact fun _ => ⟨by have := Nat.div_pos (a := a.cur_m) (b := 128) (by pm_omega) (by decide); pm_omega, rfl, le_trans hdiv_le hm_le⟩,
         v1Stream_sym_ns hV2 hq3 hr3 hm3, rk hr3 xA (hxA2.trans hxA1), rk hr3 xS (hxS2.trans hxS1),
         by csym_reg hr3 [], hm3 ▸ vk_trans hk (hm1 ▸ hk2)⟩

theorem emitCU64RegTag_detTB {o : Nat} {xs : Bytes} (hb : BlockAt p o (emitCU64RegTag o))
    (u : Nat) (tb : BitVec 8) (hu : u < 2 ^ 64) :
    DB o 68 (fun c => VS E xs c ∧ c.data.regs xA = u ∧ c.data.regs xE = tb.toNat)
      (fun c c' => VS E (xs ++ encU64Field tb u) c' ∧ VKM E mk0 c.data.mem c'.data.mem) 425 := by
  obtain ⟨hbC0, hbIte⟩ := blkL (oB := o + 1) (hb : BlockAt p o _) rfl
  refine detTAt_intro fun c0 ⟨hV0, hxA0, hxE0⟩ => detTAt_csym_ns 1 hbC0 (by csym_run)
    (by csym_eval []; exact fits_64 E.hw (by decide)) (by exact True.intro) fun c1 hq1 hr1 hm1 => ?_
  have hV1 := v1Stream_sym_ns hV0 hq1 hr1 hm1; have hxA1 := rk hr1 xA hxA0; have hxE1 := rk hr1 xE hxE0
  refine detTAt_ite_cases (u = 0) hbIte (cnd_eq hxA1 (by csym_reg hr1 []))
    (fun hu0 _ => by subst hu0; exact detTAt_done ⟨(by simp only [encU64Field, ↓reduceIte, List.append_nil] :
      xs ++ encU64Field tb 0 = xs).symm ▸ v1Stream_goto _ _ hV1, hm1.symm ▸ vk_refl⟩)
    (fun hne hbE => by
      v1_len; have hnz : xs ++ encU64Field tb u = (xs ++ [tb]) ++ leb u := by
        simp only [encU64Field, hne, ↓reduceIte, List.append_assoc, List.singleton_append]
      have hlen10 := leb_len_u64 hu; obtain ⟨hbB, hbV⟩ := blkL (oB := o + 27) hbE rfl
      exact sTB (emitCByteReg_detTB hbB tb) ⟨v1Stream_goto _ _ hV1, hxE1⟩ fun _ ⟨hV2, hxA2, _, hk2⟩ =>
        sTBe (emitCVar_detTB hbV u hu) ⟨hV2, hxA2.trans hxA1⟩ fun _ ⟨hV3, hk3⟩ => ⟨hnz ▸ v1Stream_repc hV3, vk_trans (hm1 ▸ hk2) hk3⟩)

theorem emitTagLen_detTB {o sLen : Nat} {xs : Bytes} (tb : BitVec 8)
    (hb : BlockAt p o (emitCByteReg o +++ ldScr sLen xA +++ mask64XACode +++ emitCVar (o + 34)))
    (val : Nat) (hsL_le : sLen < 31) (hsL_ne0 : sLen ≠ 0) :
    DB o 74 (fun c => VS E xs c ∧ c.data.regs xE = tb.toNat ∧ c.data.mem (sAt sLen) = val)
      (fun c c' => VS E (xs ++ [tb] ++ leb (val % 2 ^ 64)) c' ∧ VKM E mk0 c.data.mem c'.data.mem)
      (37 + 39 * (leb (val % 2 ^ 64)).length) := by
  obtain ⟨h0, hbVar⟩ := blkL (oB := o + 34) hb
  obtain ⟨hbB, hbLdMsk⟩ := blkT2 (oB := o + 25) h0 rfl
  refine detTAt_intro fun c0 ⟨hV0, hxE0, hsL0⟩ => ?_
  have hhd := hV0.hI.hhd; have hcur := hV0.hI.hcur; have hBr := E.hBr
  refine sTB (emitCByteReg_detTB hbB tb) ⟨hV0, hxE0⟩ fun c1 ⟨hV1, _, _, hk1⟩ => ?_
  have hsL1 : c1.data.mem (sAt sLen) = val := (vk_slot hk1 (by pm_omega) (by
    cases sLen with | zero => exact absurd rfl hsL_ne0 | succ n => exact Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (Nat.succ_ne_zero n)))).trans hsL0
  exact detTAt_csym_ns 9 hbLdMsk (by dsimp only [mask64XACode]; csym_run)
    (by csym_eval [hV1.hI.hxF, hsL1, hm64_val]; fits_o E.hw E.hfr; exact fits_64 E.hw (lt_of_le_of_lt Nat.and_le_right (by decide)))
    (by csym_eval [hV1.hI.hxF]; t_o) fun _ hq3 hr3 hm3 =>
      sTBe (emitCVar_detTB hbVar (val % 2 ^ 64) (Nat.mod_lt _ (by decide)))
        ⟨v1Stream_sym_ns hV1 hq3 hr3 hm3, by csym_reg hr3 [hV1.hI.hxF, hsL1, hm64_val, and_two_pow_sub_one]⟩
        fun _ ⟨hV4, hk4⟩ => ⟨hV4, vk_trans hk1 (hm3 ▸ hk4)⟩

theorem emitCSubHdr_detTB {o sLen : Nat} {xs : Bytes} (tb : BitVec 8)
    (hb : BlockAt p o (emitCSubHdr tb.toNat sLen o)) (subRaw : Bytes) (hsL_le : sLen < 31) (hsL_ne0 : sLen ≠ 0) :
    DB o 75 (fun c => VS E xs c ∧ c.data.mem (sAt sLen) = subRaw.length)
      (fun c c' => VS E (xs ++ [tb] ++ leb (subRaw.length % 2 ^ 64)) c' ∧ VKM E mk0 c.data.mem c'.data.mem) 435 := by
  dsimp only [emitCSubHdr, emitCLit] at hb; simp only [show o + 35 = o + 1 + 34 by pm_omega] at hb
  obtain ⟨hbC, hbTL⟩ := blkT4 (oB := o + 1) hb rfl
  have hb_lt := tb.isLt; have hll := leb_len_mod64 subRaw.length
  exact detTAt_intro fun c0 ⟨hV0, hsL0⟩ => detTAt_csym_ns 1 hbC (by csym_run) (by csym_eval []; exact fits_64 E.hw (by pm_omega))
    (by exact True.intro) fun _ hq1 hr1 hm1 => sTBe (emitTagLen_detTB tb hbTL subRaw.length hsL_le hsL_ne0)
      ⟨v1Stream_sym_ns hV0 hq1 hr1 hm1, by csym_reg hr1 [], hm1 ▸ hsL0⟩ fun _ ⟨hV2, hk2⟩ => ⟨hV2, hm1 ▸ hk2⟩

theorem emitCFramedBytes_detTB {o : Nat} {xs : Bytes} (hb : BlockAt p o (emitCFramedBytes o))
    (s : SliceRef) (hsV : s.Valid E.bs.length) :
    DB o 46 (fun c => VS E xs c ∧ c.data.regs xA = E.x + 1 ∧ c.data.regs xS = 9 * s.pos ∧ c.data.regs xE = s.len)
      (fun c c' => VS E (xs ++ s.bytes E.bs) c' ∧ VKM E mk0 c.data.mem c'.data.mem)
      (38 * min (64000 - xs.length) s.len + 9) := by
  have hw0 := E.hw0; unfold SliceRef.Valid at hsV
  obtain ⟨hbPr, hbCp⟩ := blkL (oB := o + 8) (hb : BlockAt p o _) rfl
  let rem0 := 64000 - xs.length; let k := min rem0 s.len; let k0 := (xs.take 64000).length
  have hk0_add_le : k0 + k ≤ 64000 := by dsimp only [k0, k, rem0]; rw [List.length_take]; pm_omega
  have htk_app_eq : (xs ++ s.bytes E.bs).take 64000 = xs.take 64000 ++ (E.bs.drop s.pos).take k := by
    rw [List.take_append, sliceRef_bytes_take E.bs rem0, show min s.len rem0 = k from Nat.min_comm _ _]
  have htk_app_len : ((xs ++ s.bytes E.bs).take 64000).length = k0 + k := by
    rw [htk_app_eq, List.length_append, show (xs.take 64000).length = k0 from rfl, List.length_take, List.length_drop]; pm_omega
  have hrem_after : rem0 - k = 64000 - (xs ++ s.bytes E.bs).length := by
    rw [List.length_append, sliceRef_bytes_length hsV]; dsimp only [rem0, k]; pm_omega
  have hsrc_lt_hp : ∀ i, i < 9 * s.pos + 9 * k → E.x + 1 + i / w < E.C.hp := fun i hi => by
    have := Nat.min_le_right rem0 s.len
    have hdiv := div_lt_wordsFor (i := i) (L := (BitCodec.encode E.bs).length) hw0 (by rw [enc_len E.bs]; pm_omega)
    have := E.hEnv.hBlob.2.2.1; generalize i / w = q at hdiv ⊢; pm_omega
  have hfd : Fits w (E.hp_rev + 2 + (9 * k0 + 9 * k) / w + 1) := fits_mono E.hfh (by
    have hdiv_le := Nat.div_le_div_right (c := w) (show 9 * k0 + 9 * k ≤ 576000 by pm_omega)
    generalize (9 * k0 + 9 * k) / w = q1 at hdiv_le ⊢; generalize 576000 / w = q2 at hdiv_le ⊢; pm_omega)
  refine detTAt_intro fun c0 ⟨hV0, hxA0, hxS0, hxE0⟩ => ?_
  have hhd := hV0.hI.hhd; have hcur := hV0.hI.hcur; have hBr := E.hBr
  have hfa : Fits w (E.x + 1 + (9 * s.pos + 9 * k) / w + 1) := by
    by_cases hzero : 9 * s.pos + 9 * k = 0
    · rw [hzero, Nat.zero_div]; have := E.hEnv.hBlob.2.2.1
      exact fits_mono E.hfr (by generalize wordsFor w (BitCodec.encode E.bs).length = wf at this; pm_omega)
    · have hlt := hsrc_lt_hp (9 * s.pos + 9 * k - 1) (by pm_omega)
      have hle_q := div_le_pred_div_succ hw0 (by pm_omega : 0 < 9 * s.pos + 9 * k)
      exact fits_mono E.hfr (by generalize (9 * s.pos + 9 * k - 1) / w = q at hlt hle_q; generalize (9 * s.pos + 9 * k) / w = q2 at hle_q ⊢; pm_omega)
  have hk_eq : rem0 - (rem0 - s.len) = k := by dsimp only [k]; pm_omega
  let m1 := Function.update c0.data.mem (E.C.hp + 128) (rem0 - k)
  refine detTAt_csym 8 hbPr (by csym_run_d emitCFramedPrep)
    (by csym_eval [hV0.hI.hxF, hV0.hsRem, hxS0, hxE0, hk_eq]; fits_o E.hw E.hfr; exact fits_mono E.hEnv.hfBs (by pm_omega))
    (by csym_eval [hV0.hI.hxF]; t_o) fun c1 hq1 hr1 hm1 => ?_
  csym_eval [hV0.hI.hxF, hV0.hsRem, hxE0, hk_eq] at hm1
  have hm1' : c1.data.mem = m1 := by rw [hm1]; dsimp only [m1, rem0, k]; congr 1; pm_omega
  have hE' : c1.data.regs xE = 9 * s.pos + 9 * k := by csym_reg hr1 [hxS0, hxE0, hV0.hI.hxF, hV0.hsRem, hk_eq]; pm_omega
  have hcpBT4 := copyLoop_detBT4 (spec := spec) (M := M) (o + 8) (maxFields (copyLoop (o + 8)))
    E.B0 hbCp (E.x + 1) (E.hp_rev + 2) (9 * s.pos) (9 * k0) k m1 c1.data.regs E.C.q0
    (by have := E.hw; pm_omega) (fits_mono E.hEnv.hfBs (by pm_omega)) hfa (fits_64 E.hw (by pm_omega)) hfd
    (fun i hi => lt_of_lt_of_le (hsrc_lt_hp i hi) (by pm_omega))
    (fun t ht => by
      have hdiv_le := Nat.div_le_div_right (c := w) (show 9 * k0 + t ≤ 576000 by pm_omega); have hB := E.hB
      generalize (9 * k0 + t) / w = q1 at hdiv_le ⊢; generalize 576000 / w = q2 at hdiv_le hB ⊢; pm_omega) le_rfl
  refine detTAt_step_detBT4Ex_end hcpBT4 ?_ le_rfl
    (fun c' ⟨_, hq, hW, hM, _, hxD, _, hB', _, hxP, hrs, hm_low, hm_pfx, hm_cpy, hm_inv⟩ => ?_)
    rfl (copyLoop_length (o + 8)).symm (by pm_omega)
  · exact ⟨le_rfl, hq1.trans hV0.hI.hq, rk hr1 xW hV0.hB.hW, rk hr1 xMask hV0.hB.hM, rk hr1 xA hxA0, rk hr1 xD hV0.hxD,
      hE', rk hr1 xB hV0.hB.hB, by simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero]; exact rk hr1 xS hxS0,
      by simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero]; exact rk hr1 xP hV0.hxP,
      fun _ _ _ _ => rfl, fun _ _ => by rw [hm1'], fun _ _ => by rw [hm1'], fun _ ht => by pm_omega,
      by simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero]; rw [hm1']; dsimp only [m1]
         rw [Function.update_of_ne (by generalize (9 * k0) / w = q; pm_omega)]; exact hV0.hinv⟩
  · simp only [Nat.sub_zero] at hxP hm_cpy hm_inv
    have hk_out : VKM E mk0 c0.data.mem c'.data.mem := fun z hz hcl =>
      (hm_low z (by generalize (9 * k0) / w = q; pm_omega)).trans (Function.update_of_ne (hcl 0 (by decide) (by decide)) _ _)
    refine ⟨⟨outInv_of_agree hV0.hI hq
          ((hrs regFp (by decide) (by decide) (by decide)).trans (rk hr1 regFp hV0.hI.hfp))
          ((hrs regHp (by decide) (by decide) (by decide)).trans (rk hr1 regHp hV0.hI.hhp))
          ((hrs xF (by decide) (by decide) (by decide)).trans (rk hr1 xF hV0.hI.hxF)) hcur
          (fun z hz h1 _ => hk_out z (by pm_omega) fun s hs hb => by
            cases s with | zero => exact h1 | succ n => exact absurd hb (by rw [Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (Nat.succ_ne_zero n))]; decide)),
      ⟨hW, hM, hB'⟩, (vk_ne hk_out (by pm_omega) (Or.inr (by pm_omega))).trans hV0.hd1,
      (vk_ne hk_out (by pm_omega) (Or.inr (by pm_omega))).trans hV0.hr0, hxD, by rw [htk_app_len]; simpa only [Nat.mul_add] using hxP,
      by rw [← hrem_after, hm_low (E.C.hp + 128) (by generalize (9 * k0) / w = q; pm_omega)]; exact Function.update_self ..,
      fun i hi => ?_, by rw [htk_app_len, Nat.mul_add]; exact hm_inv⟩, hk_out⟩
    rw [htk_app_len] at hi; simp only [htk_app_eq, fl_append]
    by_cases hilt : i < 9 * k0
    · rw [List.getElem_append_left (by rw [fl_length]; exact hilt), hm_pfx i hilt,
        show sb w m1 (E.hp_rev + 2) i = sb w c0.data.mem (E.hp_rev + 2) i by unfold sb; dsimp only [m1]; rw [Function.update_of_ne (by generalize i / w = q; pm_omega)]]
      exact hV0.hbits i hilt
    · obtain ⟨t, rfl⟩ : ∃ t, i = 9 * k0 + t := ⟨i - 9 * k0, by pm_omega⟩
      have ht : t < 9 * k := by pm_omega
      rw [List.getElem_append_right (by rw [fl_length]; exact Nat.le_add_right _ _)]
      dsimp only [k0]; simp only [fl_length, Nat.add_sub_cancel_left]; rw [hm_cpy t ht]
      have hlt_src := hsrc_lt_hp (9 * s.pos + t) (by pm_omega)
      have hge_hb : E.hb0 ≤ E.x + 1 + (9 * s.pos + t) / w := by have := E.hEnv.hBlob.2.1; generalize (9 * s.pos + t) / w = q; pm_omega
      have hsb0 : sb w m1 (E.x + 1) (9 * s.pos + t) = sb w E.m0 (E.x + 1) (9 * s.pos + t) := by
        unfold sb; dsimp only [m1]
        rw [Function.update_of_ne (Nat.ne_of_lt (by pm_omega)), hV0.hI.hlo _ (by pm_omega),
          E.hEnv.hlow0 _ hlt_src (Nat.ne_of_gt (lt_of_lt_of_le E.hEnv.hdst hge_hb))]
      let sl := (E.bs.drop s.pos).take k
      have hsl_len : sl.length = k := by dsimp only [sl]; rw [List.length_take, List.length_drop]; pm_omega
      rw [hsb0, sb_slice_eq hw0 E.hEnv.hBlob (slice := sl) (by rw [hsl_len]; pm_omega)
          (by dsimp only [sl]; rw [hsl_len]) (by rw [hsl_len]; exact ht),
        encode_eq_fl sl, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [List.length_append, fl_length, hsl_len]; simp only [List.length_singleton]; pm_omega),
        Option.getD_some, List.getElem_append_left (by rw [fl_length, hsl_len]; exact ht)]

theorem emitCSliceUncond_detTB {o : Nat} {xs : Bytes} (hb : BlockAt p o (emitCSliceUncond o))
    (s : SliceRef) (tb : BitVec 8) (hsV : s.Valid E.bs.length) :
    DB o 133 (fun c => VS E xs c ∧ c.data.regs xE = tb.toNat ∧
        c.data.mem (sAt sTmp0) = s.pos ∧ c.data.mem (sAt sTmp1) = s.len)
      (fun c c' => VS E (xs ++ encBytesUncond tb (s.bytes E.bs)) c' ∧ VKM E mk0 c.data.mem c'.data.mem)
      (61 + 39 * lebLen64 s.len + 38 * min (64000 - (xs.length + 1 + lebLen64 s.len)) s.len) := by
  dsimp only [lebLen64]
  have henc_eq : xs ++ encBytesUncond tb (s.bytes E.bs) = ((xs ++ [tb]) ++ leb (s.len % 2 ^ 64)) ++ s.bytes E.bs := by
    unfold encBytesUncond; rw [sliceRef_bytes_length hsV, List.singleton_append]; simp only [List.append_assoc, List.cons_append, List.nil_append]
  obtain ⟨h0, hbFr⟩ := blkL (oB := o + 87) (hb : BlockAt p o _)
  obtain ⟨hbTL, hbPrep⟩ := blkT4 (oB := o + 74) h0
  refine detTAt_intro fun c0 ⟨hV0, hxE0, hsT0, hsT1⟩ => ?_
  have hhd := hV0.hI.hhd; have hcur := hV0.hI.hcur; have hBr := E.hBr
  refine sTB (emitTagLen_detTB tb hbTL s.len (by decide) (by decide)) ⟨hV0, hxE0, hsT1⟩ fun c4 ⟨hV4, hk04⟩ => ?_
  have hs0_4 : c4.data.mem (E.C.hp + 128 - (64 + (64 - 0))) = E.x + 1 := by
    rw [show E.C.hp + 128 - (64 + (64 - 0)) = E.C.hp by pm_omega]; exact (hV4.hI.hlo E.C.hp (by pm_omega)).trans E.hEnv.hs0
  have hsT0_4 : c4.data.mem (sAt sTmp0) = s.pos := vks hk04 hsT0
  have hsT1_4 : c4.data.mem (sAt sTmp1) = s.len := vks hk04 hsT1
  refine detTAt_csym_ns 13 hbPrep (by csym_run)
    (by csym_eval [hV4.hI.hxF, hsT0_4]; fits_o E.hw E.hfr; exact fits_mono E.hEnv.hfBs (by unfold SliceRef.Valid at hsV; pm_omega))
    (by csym_eval [hV4.hI.hxF]; t_o) fun _ hq5 hr5 hm5 => ?_
  have dFr := emitCFramedBytes_detTB (spec := spec) (M := M) (E := E) (xs := (xs ++ [tb]) ++ leb (s.len % 2 ^ 64)) hbFr s hsV
  rw [show ((xs ++ [tb]) ++ leb (s.len % 2 ^ 64)).length = xs.length + 1 + (leb (s.len % 2 ^ 64)).length by
    simp only [List.length_append, List.length_singleton]] at dFr
  exact sTBe dFr ⟨v1Stream_sym_ns hV4 hq5 hr5 hm5, by csym_reg hr5 [hV4.hI.hxF, hs0_4],
    by csym_reg hr5 [hV4.hI.hxF, hsT0_4]; pm_omega, by csym_reg hr5 [hV4.hI.hxF, hsT1_4]⟩
    fun _ ⟨hV8, hk8⟩ => ⟨henc_eq.symm ▸ hV8, vk_trans hk04 (hm5 ▸ hk8)⟩

theorem emitV1OuterHdr_detTB {o : Nat} (hb : BlockAt p o (emitV1OuterHdr o)) :
    DB o 75 (fun c => VS E [] c ∧ c.data.mem (sAt sChkL) = (v1ChunkedRaw E.v1 E.bs).length % 2 ^ 64)
      (fun c c' => VS E ([BitVec.ofNat 8 (8 * E.v1.varTag + 2)] ++ leb ((v1ChunkedRaw E.v1 E.bs).length % 2 ^ 64)) c' ∧
        VKM E mk0 c.data.mem c'.data.mem) 435 := by
  let tb := BitVec.ofNat 8 (8 * E.v1.varTag + 2); have hvt11 := E.hv1V.2.1
  have htb_nat : E.v1.varTag * 8 + 2 = tb.toNat := by dsimp only [tb]; rw [BitVec.toNat_ofNat]; pm_omega
  obtain ⟨h0, hbVar⟩ := blkL (oB := o + 35) (hb : BlockAt p o _)
  obtain ⟨h0, hbLd⟩ := blkL (oB := o + 32) h0
  obtain ⟨hbPr, hbB⟩ := blkL (oB := o + 7) h0 rfl
  refine detTAt_intro fun c0 ⟨hV0, hsChk0⟩ => ?_
  have hs81 := (outInv_lo_sub hV0.hI (k := 81) (by decide)).trans E.hS.s81
  vs_go 7 hbPr hV0 [hV0.hI.hxF, hs81] => c1 hV1 hr1 hm1
  refine sTB (emitCByteReg_detTB hbB tb) ⟨hV1, by csym_reg hr1 [hV0.hI.hxF, hs81, htb_nat]⟩ fun c2 ⟨hV2, _, _, hk2⟩ => ?_
  vs_go 3 hbLd hV2 [hV2.hI.hxF] => c3 hV3 hr3 hm3
  have hll10 := leb_len_mod64 (v1ChunkedRaw E.v1 E.bs).length
  exact sTBe (emitCVar_detTB hbVar ((v1ChunkedRaw E.v1 E.bs).length % 2 ^ 64) (Nat.mod_lt _ (by decide)))
    ⟨hV3, by csym_reg hr3 [hV2.hI.hxF]; have := hV2.hI.hhd; have := hV2.hI.hcur; exact vks hk2 (hm1.symm ▸ hsChk0)⟩
    fun _ ⟨hV4, hk4⟩ => ⟨hV4, vk_trans (hm1 ▸ hk2) (hm3 ▸ hk4)⟩

theorem emitUc5BytesLoop_detTB {oL startIdx : Nat} {xs0 : Bytes}
    (hb : BlockAt p oL (emitUc5BytesLoop oL)) (hstart : startIdx ≤ 5) :
    let sls5 : List (BitVec 8 × SliceRef) :=
      [(0x0a#8, E.v1.authRoot), (0x12#8, E.v1.authMac), (0x1a#8, E.v1.b3), (0x22#8, E.v1.b4), (0x2a#8, E.v1.b5)]
    let xs_final := xs0 ++ ((sls5.drop startIdx).flatMap fun ⟨tb, s⟩ => encBytesField tb (s.bytes E.bs))
    DB oL 173 (fun c => VS E xs0 c ∧ c.data.regs u2 = startIdx ∧ c.data.regs u4 = 5 ∧ c.data.mem (sAt sCur) = startIdx)
      (fun c c' => VS E xs_final c' ∧ VKM E mk14 c.data.mem c'.data.mem)
      (38 * ((64000 - xs0.length) - (64000 - xs_final.length)) + 2600) := by
  intro sls5 xs_final
  obtain ⟨_, _, _, _, _, _, hrV, hmV, hb3V, hb4V, hb5V, _⟩ := E.hv1V
  obtain ⟨hbr, hbBody, hjmp⟩ := loopParts 171 (by simpa only [emitUc5BytesLoop, show oL + 173 = oL + 171 + 2 by pm_omega] using hb)
  dsimp only [emitUc5BytesBody] at hbBody; simp only [show oL + 1 + 18 = oL + 19 by pm_omega, show oL + 1 + 28 = oL + 29 by pm_omega] at hbBody
  obtain ⟨h0, hbInc⟩ := blkT4 (oB := oL + 163) hbBody
  obtain ⟨hbPr, hbIte⟩ := blkL (oB := oL + 19) h0 rfl
  let f : BitVec 8 × SliceRef → Bytes := fun ⟨tb, s⟩ => encBytesField tb (s.bytes E.bs)
  let xsAt : Nat → Bytes := fun idx => xs0 ++ ((sls5.drop startIdx).take (idx - startIdx)).flatMap f
  have hxs_s : xsAt startIdx = xs0 := by simp only [xsAt, Nat.sub_self, List.take_zero, List.flatMap_nil, List.append_nil]
  have hxs_5 : xsAt 5 = xs_final := by
    dsimp only [xsAt, xs_final, f]; rw [List.take_of_length_le (by simp only [sls5, List.length_drop, List.length_cons, List.length_nil]; pm_omega)]
  have hxs_le : ∀ idx, (xsAt idx).length ≤ xs_final.length := fun idx => by
    dsimp only [xsAt, xs_final, f]; simp only [List.length_append]; exact Nat.add_le_add_left (flatMap_take_le f (sls5.drop startIdx) (idx - startIdx)) _
  let rem_final := 64000 - xs_final.length
  let cost : Nat → Nat := fun idx => 38 * ((64000 - (xsAt idx).length) - rem_final) + 510 * (5 - idx) + 1
  refine detTAt_intro fun c0 ⟨hV0, hu20, hu40, hsC0⟩ => ?_
  let Inv : Nat → RAMCfg numRegs → Prop := fun idx c => VS E (xsAt idx) c ∧ c.data.mem (sAt sCur) = idx ∧ VKM E mk14 c0.data.mem c.data.mem
  refine for_u2u4 (lo := startIdx) (hi := 5) (Inv := Inv) (cost := cost) hbr hjmp hstart hu20 hu40
    ⟨hxs_s.symm ▸ hV0, hsC0, vk_refl⟩ (by dsimp only [cost]; pm_omega) (fun idx hge hlt => ?_)
    (fun _ ⟨hVF, _, hkF⟩ => detTAt_done ⟨hxs_5 ▸ hVF, hkF⟩) (fun _ _ _ ⟨hV, h⟩ => ⟨v1Stream_goto _ _ hV, h⟩)
    (hT := by dsimp only [cost, rem_final]; rw [hxs_s]; pm_omega)
  let pair_i := sls5[idx]'(by simp only [sls5, List.length_cons, List.length_nil]; pm_omega)
  let tb_i := pair_i.1; let s_i := pair_i.2
  have hxs_succ : xsAt (idx + 1) = xsAt idx ++ encBytesField tb_i (s_i.bytes E.bs) := by
    dsimp only [xsAt]; rw [list_drop_take_succ sls5 hge (by simp only [sls5, List.length_cons, List.length_nil]; pm_omega),
      List.flatMap_append, List.flatMap_singleton, ← List.append_assoc]
  have ⟨hs_iV, hslot_pos, hslot_len, htb_i_eq⟩ : s_i.Valid E.bs.length ∧
      E.C.m_in (E.C.hp + (85 + 2 * idx)) = s_i.pos ∧ E.C.m_in (E.C.hp + (86 + 2 * idx)) = s_i.len ∧
      (1 + idx) * 8 + 2 = tb_i.toNat := by
    dsimp only [sls5, pair_i, tb_i, s_i]
    rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 by pm_omega) with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by first | exact hrV | exact hmV | exact hb3V | exact hb4V | exact hb5V,
        by first | exact E.hS.s85 | exact E.hS.s87 | exact E.hS.s89 | exact E.hS.s91 | exact E.hS.s93,
        by first | exact E.hS.s86 | exact E.hS.s88 | exact E.hS.s90 | exact E.hS.s92 | exact E.hS.s94, rfl⟩
  let tStep := 38 * ((64000 - (xsAt idx).length) - (64000 - (xsAt (idx + 1)).length)) + 505
  have htStep : 505 ≤ tStep := by dsimp only [tStep]; pm_omega
  have hmono : (xsAt idx).length ≤ (xsAt (idx + 1)).length := by rw [hxs_succ]; simp only [List.length_append]; exact Nat.le_add_right _ _
  have hle_fin := hxs_le (idx + 1)
  refine ⟨tStep, by dsimp only [tStep, cost, rem_final]; pm_omega, fun c ⟨hV, hsC, hk⟩ => ?_⟩
  have hslp : c.data.mem (E.C.hp + 128 - (43 - (idx + idx))) = s_i.pos := by
    rw [show E.C.hp + 128 - (43 - (idx + idx)) = E.C.hp + (85 + 2 * idx) by pm_omega]; exact (hV.hI.hlo _ (by pm_omega)).trans hslot_pos
  have hsll : c.data.mem (E.C.hp + 128 - (43 - (idx + idx)) + 1) = s_i.len := by
    rw [show E.C.hp + 128 - (43 - (idx + idx)) + 1 = E.C.hp + (86 + 2 * idx) by pm_omega]; exact (hV.hI.hlo _ (by pm_omega)).trans hslot_len
  vs_st 18 hbPr hV [hV.hI.hxF, hsC, hslp, hsll] => c1 hV1 hr1 hm1
  have hsC1 : c1.data.mem (sAt sCur) = idx := by rw [hm1]; upd_o; exact hsC
  have hk01 : VKM E mk14 c0.data.mem c1.data.mem := hm1.symm ▸ vk_upd (vk_upd hk)
  refine ite_step (s_i.len = 0) (fun c2 => VS E (xsAt (idx + 1)) c2 ∧ VKM E mk0 c1.data.mem c2.data.mem)
      142 0 (tStep - 27) hbIte (cnd_eq (by csym_reg hr1 [hV.hI.hxF, hsC, hslp, hsll]) (by csym_reg hr1 []))
    (fun hL0 _ => by
      have hxs_eq : xsAt (idx + 1) = xsAt idx := by
        rw [hxs_succ, List.eq_nil_of_length_eq_zero ((sliceRef_bytes_length hs_iV).trans hL0)]
        simp only [encBytesField, List.isEmpty_nil, ↓reduceIte, List.append_nil]
      exact detTAt_done ⟨hxs_eq.symm ▸ v1Stream_goto _ _ hV1, vk_refl⟩)
    (fun hL0 hbE => by
      have hbytes_ne : (s_i.bytes E.bs).isEmpty = false := by
        cases hb_eq : s_i.bytes E.bs with | nil => exact absurd (by rw [← sliceRef_bytes_length hs_iV, hb_eq]; rfl) hL0 | cons _ _ => rfl
      have hxs_eq : xsAt (idx + 1) = xsAt idx ++ encBytesUncond tb_i (s_i.bytes E.bs) := by rw [hxs_succ, encBytesField, hbytes_ne]; rfl
      have hclamp_bnd : min (64000 - ((xsAt idx).length + 1 + lebLen64 s_i.len)) s_i.len ≤
          (64000 - (xsAt idx).length) - (64000 - (xsAt (idx + 1)).length) := by
        have hlen_next : (xsAt (idx + 1)).length = (xsAt idx).length + (1 + lebLen64 s_i.len + s_i.len) := by
          rw [hxs_eq, List.length_append, encBytesUncond_length, sliceRef_bytes_length hs_iV]; unfold bytesUncondLen; pm_omega
        rw [hlen_next, ← Nat.sub_sub]; pm_omega
      have hll10 := leb_len_mod64 s_i.len; obtain ⟨hbTg, hbSl⟩ := blkL (oB := oL + 29) hbE
      have hV1g := v1Stream_goto c1 (oL + 19 + 1) hV1
      vs_go 9 hbTg hV1g [goto, hV1.hI.hxF, hsC1] => cTg hVTg hrTg hmTg
      exact sTBe (emitCSliceUncond_detTB hbSl s_i tb_i hs_iV)
        ⟨hVTg, by csym_reg hrTg [hV1.hI.hxF, hsC1]; exact htb_i_eq,
          by rw [hmTg, goto, hm1]; upd_o, by rw [hmTg, goto, hm1, Function.update_self]⟩
        (fun c2 ⟨hV2, hk2⟩ => ⟨hxs_eq.symm ▸ v1Stream_goto _ _ hV2, hmTg ▸ hk2⟩)
        (hT := by dsimp only [tStep]; unfold lebLen64 at hclamp_bnd ⊢; pm_omega))
    (fun c2 ⟨hV2, hk2⟩ => sTe (v1_incScr_detT hbInc (by decide) (by decide) (by pm_omega) (by decide))
      ⟨hV2, by have := hV2.hI.hhd; have := hV2.hI.hcur; exact vks hk2 hsC1⟩
      fun _ ⟨hV3, hu2_3, hu4_3, hm3⟩ => ⟨hu2_3, hu4_3, hV3, by rw [hm3, Function.update_self], hm3.symm ▸ vk_upd (vk_trans hk01 hk2)⟩)

theorem emitV1Uc_detTB {o : Nat} {xs0 : Bytes} (hb : BlockAt p o (emitV1UcCode o)) :
    let xs_out := xs0 ++ (if E.v1.ucPresent = 1 then encSubMsg 0x0a#8 (v1UcRaw E.v1 E.bs) else [])
    DB o 416 (fun c => VS E xs0 c ∧ c.data.mem (sAt sAuthL) = v1AuthLen E.v1 ∧ c.data.mem (sAt sUcL) = v1UcLen E.v1)
      (fun c c' => VS E xs_out c' ∧ VKM E mk14 c.data.mem c'.data.mem)
      (70 * ((64000 - xs0.length) - (64000 - xs_out.length)) + 4000) := by
  intro xs_out
  have ⟨_, _, _, hucP, huc_lt, hap01, _⟩ := E.hv1V
  obtain ⟨hA_eq, hU_eq, _, _, _, _, _, _⟩ := v1_lengths_eq E.hv1V
  obtain ⟨hbP82, hbIte⟩ := blkL (oB := o + 4) (hb : BlockAt p o _) rfl
  refine detTAt_intro fun c0 ⟨hV0, hsAL0, hsUL0⟩ => vs_ldHi_c0 hbP82 hV0 (by decide) fun c1 hV1 hxA1 hu1_1 hm1 => ?_
  rw [E.hS.s82] at hxA1
  refine detTAt_ite_cases (E.v1.ucPresent = 0) hbIte (cnd_eq hxA1 hu1_1)
    (fun huc0 _ => detTAt_done ⟨(by simp only [xs_out, show ¬(E.v1.ucPresent = 1) by pm_omega, ↓reduceIte, List.append_nil] :
      xs_out = xs0).symm ▸ v1Stream_goto _ _ hV1, hm1.symm ▸ vk_refl⟩)
    (fun hne hbE => ?_) (hL := by clear * -; v1_len)
  v1_len; have huc1 : E.v1.ucPresent = 1 := by pm_omega
  obtain ⟨h0, hbLp⟩ := blkL (oB := o + 242) hbE
  obtain ⟨h0, hbC5⟩ := blkL (oB := o + 241) h0
  obtain ⟨h0, hbAIte⟩ := blkL (oB := o + 156) h0
  obtain ⟨h0, hbP84⟩ := blkT2 (oB := o + 152) h0
  obtain ⟨h0, hbU64⟩ := blkL (oB := o + 84) h0
  obtain ⟨hbSH, hbP83⟩ := blkT2 (oB := o + 80) h0
  let xs1 := xs0 ++ [0x0a#8] ++ leb ((v1UcRaw E.v1 E.bs).length % 2 ^ 64)
  let xs2 := xs1 ++ encU64Field 0x08#8 E.v1.ucEpoch
  let startIdx := if E.v1.authPresent = 1 then 0 else 2
  let xs3 := if E.v1.authPresent = 1 then xs2 ++ [0x12#8] ++ leb ((v1AuthRaw E.v1 E.bs).length % 2 ^ 64) else xs2
  have hxs_out_eq : xs3 ++ (([(0x0a#8, E.v1.authRoot), (0x12#8, E.v1.authMac), (0x1a#8, E.v1.b3),
      (0x22#8, E.v1.b4), (0x2a#8, E.v1.b5)].drop startIdx).flatMap fun ⟨tb, s⟩ => encBytesField tb (s.bytes E.bs)) = xs_out := by
    dsimp only [xs3, xs2, xs1, xs_out, startIdx]; simp only [huc1, ↓reduceIte]; unfold v1UcRaw encSubMsg v1AuthRaw
    rcases (show E.v1.authPresent = 0 ∨ E.v1.authPresent = 1 by pm_omega) with hap | hap <;> simp [hap, List.append_assoc]
  have hxs0_le_3 : xs0.length ≤ xs3.length := by dsimp only [xs3, xs2, xs1]; split_ifs <;> simp only [List.length_append] <;> pm_omega
  have hxs3_le_out : xs3.length ≤ xs_out.length := by rw [← hxs_out_eq, List.length_append]; pm_omega
  refine sTB (emitCSubHdr_detTB 0x0a#8 hbSH (v1UcRaw E.v1 E.bs) (by decide) (by decide))
    ⟨v1Stream_goto _ _ hV1, by rw [goto, hm1]; exact hsUL0.trans hU_eq.symm⟩ fun c2 ⟨hV2, hk2⟩ => ?_
  have hs83 := (outInv_lo_sub hV2.hI (k := 83) (by decide)).trans E.hS.s83
  vs_go 4 hbP83 hV2 [hV2.hI.hxF] => c3 hV3 hr3 hm3
  refine sTB (emitCU64RegTag_detTB hbU64 E.v1.ucEpoch 0x08#8 huc_lt)
    ⟨hV3, by csym_reg hr3 [hV2.hI.hxF, hs83], by csym_reg hr3 []⟩ fun _ ⟨hV4, hk4⟩ =>
    vs_ldHi_c0 hbP84 hV4 (by decide) fun c5 hV5 hxA5 hu1_5 hm5 => ?_
  rw [E.hS.s84] at hxA5
  have hk05 : VKM E mk0 c0.data.mem c5.data.mem := vk_trans (hm1 ▸ hk2) (hm5 ▸ (hm3 ▸ hk4))
  refine ite_step (E.v1.authPresent = 0) (fun c6 => VS E xs3 c6 ∧ c6.data.regs u2 = startIdx ∧
      c6.data.mem (sAt sCur) = startIdx ∧ VKM E mk14 c0.data.mem c6.data.mem)
    79 4 441 hbAIte (cnd_eq hxA5 hu1_5)
    (fun hap0 hbT => by
      have hxs3_eq : xs3 = xs2 := by simp only [xs3, show ¬(E.v1.authPresent = 1) by pm_omega, ↓reduceIte]
      have hst_eq : startIdx = 2 := by simp only [startIdx, show ¬(E.v1.authPresent = 1) by pm_omega, ↓reduceIte]
      have hV5g := v1Stream_goto c5 (o + 156 + 79 + 2) hV5
      vs_st_end hbT hV5g [goto, hV5.hI.hxF] => c6 hV6 hr6 hm6
      exact ⟨hxs3_eq.symm ▸ hV6, by rw [hst_eq]; csym_reg hr6 [], by rw [hm6, hst_eq, Function.update_self], hm6.symm ▸ vk_upd (vk_sub hk05)⟩)
    (fun hne2 hbE2 => by
      have hap1 : E.v1.authPresent = 1 := by pm_omega
      have hxs3_eq : xs3 = xs2 ++ [0x12#8] ++ leb ((v1AuthRaw E.v1 E.bs).length % 2 ^ 64) := by simp only [xs3, hap1, ↓reduceIte]
      have hst_eq : startIdx = 0 := by simp only [startIdx, hap1, ↓reduceIte]
      obtain ⟨hbASH, hbSt0⟩ := blkT2 (oB := o + 232) hbE2 rfl
      refine sTB (emitCSubHdr_detTB 0x12#8 hbASH (v1AuthRaw E.v1 E.bs) (by decide) (by decide))
        ⟨v1Stream_goto _ _ hV5, by have := hV5.hI.hhd; have := hV5.hI.hcur; exact vks hk05 (hsAL0.trans hA_eq.symm)⟩
        fun _ ⟨hVA, hkA⟩ => ?_
      vs_st_end hbSt0 hVA [hVA.hI.hxF] => c6 hV6 hr6 hm6
      exact ⟨v1Stream_goto _ _ (hxs3_eq ▸ hV6), by rw [hst_eq]; csym_reg hr6 [],
        by rw [goto, hm6, hst_eq, Function.update_self], by rw [goto, hm6]; exact vk_upd (vk_trans hk05 hkA)⟩)
    (fun c6 ⟨hV6, hu2_6, hsC6, hk6⟩ => detTAt_csym_ns 1 hbC5 (by csym_run)
      (by csym_eval []; exact fits_64 E.hw (by decide)) (by exact True.intro) fun _ hq6' hr6' hm6' => by
        have dLp := emitUc5BytesLoop_detTB (spec := spec) (M := M) (E := E) (startIdx := startIdx) (xs0 := xs3)
          hbLp (by dsimp only [startIdx]; split_ifs <;> decide)
        dsimp only at dLp; rw [hxs_out_eq] at dLp
        exact sTBe dLp ⟨v1Stream_sym_ns hV6 hq6' hr6' hm6', rk hr6' u2 hu2_6, by csym_reg hr6' [], hm6' ▸ hsC6⟩
          fun _ ⟨hV7, hk7⟩ => ⟨v1Stream_repc hV7, vk_trans (hm6' ▸ hk6) hk7⟩)

structure RepEmitSt where
  xs : Bytes
  l : List SliceRef
  ptr : Nat

theorem repActiveProbe_detT {o ptr : Nat} {xs : Bytes} (hb : BlockAt p o repActiveProbe) :
    DetT (spec := spec) w M p o 11 (fun c => VS E xs c ∧ c.data.mem (sAt sCur) = ptr) (execs repActiveProbe)
      (fun c c' => VS E xs c' ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs u3 = (if 0 < 64000 - xs.length ∧ 0 < ptr then 1 else 0) ∧ c'.data.regs u4 = 0)
      11 (fun _ => E.B0) := by
  have hact_eq : (1 - (1 - (64000 - xs.length))) * (1 - (1 - ptr)) = if 0 < 64000 - xs.length ∧ 0 < ptr then 1 else 0 := by
    by_cases h1 : 0 < 64000 - xs.length <;> by_cases h2 : 0 < ptr <;>
      simp only [h1, h2, and_self, and_false, false_and, ↓reduceIte] <;>
      first | rw [show 1 - (1 - (64000 - xs.length)) = 1 by pm_omega, show 1 - (1 - ptr) = 1 by pm_omega]
            | rw [show 1 - (1 - ptr) = 0 by pm_omega, Nat.mul_zero] | rw [show 1 - (1 - (64000 - xs.length)) = 0 by pm_omega, Nat.zero_mul]
  exact detT_csym_mk hb (by csym_run_d repActiveProbe)
    (fun c ⟨hV, hsC⟩ => by have := hV.hI.hhd; have := hV.hI.hcur; csym_eval [hV.hI.hxF, hV.hsRem, hsC]; fits_o E.hw E.hfr
                           exact fits_64 E.hw (by rw [hact_eq]; split_ifs <;> decide))
    (fun c ⟨hV, _⟩ => by have := hV.hI.hhd; have := hV.hI.hcur; have := E.hBr; csym_eval [hV.hI.hxF]; t_o)
    (fun c ⟨hV, hsC⟩ c1 hq1 hr1 hm1 => by
      dsimp only [SymMem.eval] at hm1
      exact ⟨v1Stream_sym_ns hV hq1 hr1 hm1, hm1, by csym_reg hr1 [hV.hI.hxF, hV.hsRem, hsC, hact_eq], by csym_reg hr1 []⟩)

theorem emitCRepSlices_detTB {o ptr0 : Nat} {xs0 : Bytes} (hb : BlockAt p o (emitCRepSlices o))
    (l0 : List SliceRef) (tb : BitVec 8) (hlV : ∀ s ∈ l0, s.Valid E.bs.length) :
    let xs_final := xs0 ++ encRepSlices tb E.bs l0
    DB o 184 (fun c => VS E xs0 c ∧ SliceChain c.data.mem (E.C.hpDyn + 5) E.hp_rev ptr0 l0 ∧
        c.data.regs xA = ptr0 ∧ c.data.regs xE = tb.toNat)
      (fun c c' => VS E xs_final c' ∧ VKM E mk15 c.data.mem c'.data.mem)
      (70 * ((64000 - xs0.length) - (64000 - xs_final.length)) + 520) := by
  intro xs_final
  obtain ⟨hb0, hbLp⟩ := blkL (oB := o + 17) (hb : BlockAt p o _) rfl
  obtain ⟨hbSt, hbPr0⟩ := blkL (oB := o + 6) hb0 rfl
  obtain ⟨hbr, hbBody, hjmp⟩ := loopParts 165 (by simpa only [emitCRepLoop, show o + 17 + 167 = o + 17 + 165 + 2 by pm_omega] using hbLp)
  obtain ⟨hb1, hbPrB⟩ := blkL (oB := o + 172) (by simpa only [emitCRepBody, show o + 18 + 21 = o + 39 by pm_omega] using hbBody)
  obtain ⟨hbNPr, hbSl⟩ := blkL (oB := o + 39) hb1 rfl
  let rem_final := 64000 - xs_final.length
  let meas : RepEmitSt → Nat := fun a => if 0 < 64000 - a.xs.length then a.l.length else 0
  let cost : RepEmitSt → Nat := fun a =>
    70 * ((64000 - a.xs.length) - rem_final) + if 0 < 64000 - a.xs.length ∧ a.l ≠ [] then 500 else 1
  refine detTAt_intro fun c0 ⟨hV0, hSC0, hxA0, hxE0⟩ => ?_
  have hhd := hV0.hI.hhd; have hcur := hV0.hI.hcur
  vs_st 6 hbSt hV0 [hV0.hI.hxF, hxA0, hxE0] => c2 hV2 hr2 hm2
  have hsC2 : c2.data.mem (sAt sCur) = ptr0 := by rw [hm2]; upd_o
  refine sT (repActiveProbe_detT hbPr0) ⟨hV2, hsC2⟩ fun c3 ⟨hV3, hm3, hu3_3, hu4_3⟩ => ?_
  let St : RepEmitSt → RAMCfg numRegs → Prop := fun a c =>
    a.xs ++ encRepSlices tb E.bs a.l = xs_final ∧ (∀ s ∈ a.l, s.Valid E.bs.length) ∧
    SliceChain c0.data.mem (E.C.hpDyn + 5) E.hp_rev a.ptr a.l ∧ VS E a.xs c ∧
    c.data.mem (sAt sCur) = a.ptr ∧ c.data.mem (sAt sTmp2) = tb.toNat ∧
    c.data.regs u3 = (if 0 < 64000 - a.xs.length ∧ 0 < a.ptr then 1 else 0) ∧
    c.data.regs u4 = 0 ∧ VKM E mk15 c0.data.mem c.data.mem
  refine detTAt_while (.eq u3 u4) St meas cost hbr hjmp
    (fun _ _ _ ⟨h1, h2, h3, hV, h4⟩ => ⟨h1, h2, h3, v1Stream_goto _ _ hV, h4⟩) ⟨xs0, l0, ptr0⟩
    ⟨rfl, hlV, hSC0, hV3, hm3 ▸ hsC2, by rw [hm3, hm2, Function.update_self], hu3_3, hu4_3, hm3.symm ▸ hm2.symm ▸ by vk_upds vk_refl⟩
    (fun a hm0 => ⟨by dsimp only [cost]; split_ifs <;> pm_omega, fun _ _ ⟨_, _, hSC, _, _, _, hu3, hu4, _⟩ => by
      dsimp only [meas] at hm0; by_cases hrem : 0 < 64000 - a.xs.length
      · simp only [hrem, ↓reduceIte] at hm0; rw [List.eq_nil_of_length_eq_zero hm0] at hSC
        have : a.ptr = 0 := hSC; simp only [condHolds, hu3, hu4, this, Nat.lt_irrefl, and_false, ↓reduceIte, decide_true]
      · simp only [condHolds, hu3, hu4, hrem, false_and, ↓reduceIte, decide_true]⟩)
    (fun a hpos => ?_)
    (fun a_end _ hend0 ⟨happ, _, _, hV, _, _, _, _, hk⟩ => by
      dsimp only [meas] at hend0; by_cases hrem : 0 < 64000 - a_end.xs.length
      · simp only [hrem, ↓reduceIte] at hend0; rw [List.eq_nil_of_length_eq_zero hend0] at happ
        simp only [encRepSlices, List.flatMap_nil, List.append_nil] at happ; exact detTAt_done ⟨happ ▸ hV, hk⟩
      · exact detTAt_done ⟨happ ▸ v1Stream_append_of_clamped (encRepSlices tb E.bs a_end.l) (by pm_omega) hV, hk⟩)
    (hT := by dsimp only [cost]; split_ifs <;> pm_omega)
  dsimp only [meas] at hpos; by_cases hrem_pos : 0 < 64000 - a.xs.length; swap; · simp [hrem_pos] at hpos
  simp only [hrem_pos, ↓reduceIte] at hpos
  cases hl_eq : a.l with
  | nil => simp [hl_eq] at hpos
  | cons s rest =>
    by_cases hA_ok : a.xs ++ encRepSlices tb E.bs (s :: rest) = xs_final ∧ (∀ s' ∈ s :: rest, s'.Valid E.bs.length) ∧
        SliceChain c0.data.mem (E.C.hpDyn + 5) E.hp_rev a.ptr (s :: rest)
    swap
    · have hca0 : (if 0 < 64000 - a.xs.length ∧ a.l ≠ [] then 500 else 1) = 500 := by simp [hrem_pos, hl_eq]
      exact ⟨fun _ _ ⟨_, _, hSC, _, _, _, hu3, hu4, _⟩ => by
          rw [hl_eq] at hSC; have hp0 : 0 < a.ptr := by have := hSC.1; pm_omega
          simp only [condHolds, hu3, hu4, hrem_pos, hp0, and_self, ↓reduceIte, decide_eq_false_iff_not]; decide,
        ⟨a.xs, [], 0⟩, 0, by dsimp only [meas]; simp [hrem_pos, hl_eq], by dsimp only [cost]; rw [hca0]; simp; pm_omega,
        fun _ ⟨h1, h2, h3, _⟩ => by rw [hl_eq] at h1 h2 h3; exact absurd ⟨h1, h2, h3⟩ hA_ok⟩
    obtain ⟨happ_a, hval_a, hptr_lo, hptr_hi, hm_pos, hm_len, hSC_rest⟩ := hA_ok
    have hsV := hval_a s (.head _)
    let next_ptr := c0.data.mem (a.ptr + 2); let xs' := a.xs ++ encBytesUncond tb (s.bytes E.bs)
    let a' : RepEmitSt := ⟨xs', rest, next_ptr⟩
    have happ' : xs' ++ encRepSlices tb E.bs rest = xs_final := by dsimp only [xs']; simpa only [encRepSlices, List.flatMap_cons, List.append_assoc] using happ_a
    have hlen_final_ge : xs'.length ≤ xs_final.length := by have hh := congrArg List.length happ'; rw [List.length_append] at hh; pm_omega
    have hlen_xs' : xs'.length = a.xs.length + (1 + lebLen64 s.len + s.len) := by
      dsimp only [xs']; rw [List.length_append, encBytesUncond_length, sliceRef_bytes_length hsV]; unfold bytesUncondLen; pm_omega
    let rem_mid := 64000 - (a.xs.length + 1 + lebLen64 s.len)
    let tB := 93 + 39 * lebLen64 s.len + 38 * min rem_mid s.len
    have htB_ge : 93 ≤ tB := by dsimp only [tB]; pm_omega
    have hcost_le : tB + 2 + cost a' ≤ cost a := by
      have hll10 := leb_len_mod64 s.len; have hll1 := leb_pos (s.len % 2 ^ 64)
      have hca : (if 0 < 64000 - a.xs.length ∧ a.l ≠ [] then 500 else 1) = 500 := by simp [hrem_pos, hl_eq]
      dsimp only [cost, a', tB, rem_mid, rem_final]; rw [hca]; unfold lebLen64 at hlen_xs' ⊢; clear_value xs' a'
      by_cases hrem1 : 0 < 64000 - xs'.length
      · rw [Nat.min_eq_right (by pm_omega : s.len ≤ _)]
        by_cases hrest : rest = [] <;> simp only [hrem1, hrest, ne_eq, not_true_eq_false, not_false_eq_true, and_true, and_false, ↓reduceIte] <;>
          (clear * - hrem_pos hrem1 hlen_final_ge hlen_xs' hll10 hll1; pm_omega)
      · have hrf0 : 64000 - xs_final.length = 0 := by pm_omega
        have hmin_le : min (64000 - (a.xs.length + 1 + (leb (s.len % 2 ^ 64)).length)) s.len ≤ 64000 - a.xs.length :=
          le_trans (Nat.min_le_left _ _) (by pm_omega)
        simp only [hrem1, false_and, ↓reduceIte, hrf0]; pm_omega
    refine ⟨fun _ _ ⟨_, _, hSC, _, _, _, hu3, hu4, _⟩ => by
        rw [hl_eq] at hSC; have hp0 : 0 < a.ptr := by have := hSC.1; pm_omega
        simp only [condHolds, hu3, hu4, hrem_pos, hp0, and_self, ↓reduceIte, decide_eq_false_iff_not]; decide,
      a', tB, by dsimp only [meas, a']; rw [hl_eq]; split_ifs <;> simp, hcost_le, fun c ⟨_, _, _, hV, hsC, hsT2, _, _, hk⟩ => ?_⟩
    have hag := vk_agree (lo := E.C.hpDyn + 5) (hi' := E.hp_rev) hk (by pm_omega) (by pm_omega)
    have hm_p0 : c.data.mem a.ptr = s.pos := (hag a.ptr hptr_lo (by pm_omega)).trans hm_pos
    have hm_p1 : c.data.mem (a.ptr + 1) = s.len := (hag (a.ptr + 1) (by pm_omega) (by pm_omega)).trans hm_len
    have hm_p2 : c.data.mem (a.ptr + 2) = next_ptr := hag (a.ptr + 2) (by pm_omega) (by pm_omega)
    vs_st 21 hbNPr hV [hV.hI.hxF, hsC, hm_p0, hm_p1, show a.ptr + 1 + 1 = a.ptr + 2 by pm_omega, hm_p2] => cA hVA hrA hmA
    have hk0A : VKM E mk15 c0.data.mem cA.data.mem := hmA.symm ▸ by vk_upds hk
    refine sTB (emitCSliceUncond_detTB hbSl s tb hsV)
      ⟨hVA, by csym_reg hrA [hV.hI.hxF, hsC, hsT2], by rw [hmA]; upd_o, by rw [hmA, Function.update_self]⟩
      (fun cB ⟨hVB, hkB⟩ => ?_) (hT := by dsimp only [tB, rem_mid]; pm_omega)
    have hsCB : cB.data.mem (sAt sCur) = next_ptr := by rw [vk_slot hkB (by somega), hmA]; upd_o
    have hsT2B : cB.data.mem (sAt sTmp2) = tb.toNat := by rw [vk_slot hkB (by somega), hmA]; upd_o; exact hsT2
    exact sTe (repActiveProbe_detT hbPrB) ⟨hVB, hsCB⟩ fun _ ⟨hVC, hmC, hu3C, hu4C⟩ =>
      ⟨happ', fun s' hs' => hval_a s' (.tail _ hs'), hSC_rest, hVC, hmC ▸ hsCB, hmC ▸ hsT2B, hu3C, hu4C, hmC.symm ▸ vk_trans hk0A hkB⟩

theorem loadDecKeyByte_detT {o : Nat} {xs : Bytes} (hb : BlockAt p o loadDecKeyByte) :
    DetT (spec := spec) w M p o 23 (VS E xs) (execs loadDecKeyByte)
      (fun c c' => VS E xs c' ∧ c'.data.mem = c.data.mem ∧ c'.data.regs xA = c.data.regs xA ∧
        (v1DecTag E.v1.varTag ≠ 0 → c'.data.regs xE = (BitVec.ofNat 8 (8 * v1DecTag E.v1.varTag + 2)).toNat))
      23 (fun _ => E.B0) :=
  detT_csym_mk hb (by csym_run_d loadDecKeyByte)
    (fun c hV => by
      have hhd := hV.hI.hhd; have hcur := hV.hI.hcur; have hvt11 := E.hv1V.2.1
      have hs81 := (outInv_lo_sub hV.hI (k := 81) (by decide)).trans E.hS.s81
      have hm1 : (E.v1.varTag - 3 + (3 - E.v1.varTag)) * (E.v1.varTag - 5 + (5 - E.v1.varTag)) ≤ 11 * 11 :=
        Nat.mul_le_mul (by pm_omega) (by pm_omega)
      have hm2 : (E.v1.varTag - 3 + (3 - E.v1.varTag)) * (E.v1.varTag - 5 + (5 - E.v1.varTag)) *
          (E.v1.varTag - 8 + (8 - E.v1.varTag)) ≤ 121 * 11 := Nat.mul_le_mul hm1 (by pm_omega)
      csym_eval [hV.hI.hxF, hs81]; fits_o E.hw E.hfr)
    (fun c hV => by have := hV.hI.hhd; have := hV.hI.hcur; have := E.hBr; csym_eval [hV.hI.hxF]; t_o)
    (fun c hV c1 hq1 hr1 hm1 => by
      dsimp only [SymMem.eval] at hm1; have hvt11 := E.hv1V.2.1
      have hs81 := (outInv_lo_sub hV.hI (k := 81) (by decide)).trans E.hS.s81
      refine ⟨v1Stream_sym_ns hV hq1 hr1 hm1, hm1, csym_reg_keep hr1 xA, fun hne => ?_⟩
      csym_reg hr1 [hV.hI.hxF, hs81]; interval_cases E.v1.varTag <;> simp [v1DecTag] at hne ⊢)

theorem emitPhaseScLoop_detTB {oL : Nat} {xs0 : Bytes} (hb : BlockAt p oL (emitPhaseScLoop oL))
    (phase : Nat) (hph : phase < 2) :
    let scBytes := if phase = 0 then encU64Field 0x08#8 E.v1.encIdx
      else encU64Field 0x08#8 E.v1.decPtsNeeded ++ encU64Field 0x10#8 E.v1.decPolys
    DB oL 93
      (fun c => VS E xs0 c ∧ c.data.regs u2 = 0 ∧ c.data.regs u4 = (if phase = 0 then 1 else 2) ∧
        c.data.mem (sAt sTmp3) = 0 ∧ c.data.mem (sAt sSndOpt) = (if phase = 0 then 32 else 28) ∧
        c.data.mem (sAt sSide) = (if phase = 0 then 1 else 2))
      (fun c c' => VS E (xs0 ++ scBytes) c' ∧ VKM E mk16 c.data.mem c'.data.mem) 920 := by
  intro scBytes
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hencIdx_lt, _, _, _, _, hdecNeed_lt, hdecPol_lt, _⟩ := E.hv1V
  let cnt := if phase = 0 then 1 else 2; let baseOff := if phase = 0 then 32 else 28
  let flds : List (BitVec 8 × Nat) := if phase = 0 then [(0x08#8, E.v1.encIdx)] else [(0x08#8, E.v1.decPtsNeeded), (0x10#8, E.v1.decPolys)]
  have hflds_len : flds.length = cnt := by dsimp only [flds, cnt]; split_ifs <;> rfl
  obtain ⟨hbr, hbBody, hjmp⟩ := loopParts 91 (by simpa only [emitPhaseScLoop, show oL + 93 = oL + 91 + 2 by pm_omega] using hb)
  dsimp only [emitPhaseScBody] at hbBody; simp only [show oL + 1 + 12 = oL + 13 by pm_omega] at hbBody
  obtain ⟨h0, hbInc⟩ := blkT4 (oB := oL + 81) hbBody
  obtain ⟨hbPr, hbU⟩ := blkL (oB := oL + 13) h0 rfl
  let xsAt : Nat → Bytes := fun idx => xs0 ++ ((flds.take idx).flatMap fun ⟨tb, u⟩ => encU64Field tb u)
  have hxs0 : xsAt 0 = xs0 := by simp only [xsAt, List.take_zero, List.flatMap_nil, List.append_nil]
  have hxs_cnt : xsAt cnt = xs0 ++ scBytes := by dsimp only [xsAt, flds, cnt, scBytes]; interval_cases phase <;> simp
  refine detTAt_intro fun c0 ⟨hV0, hu20, hu40, hsT30, hsSO0, hsSd0⟩ => ?_
  let Inv : Nat → RAMCfg numRegs → Prop := fun idx c => VS E (xsAt idx) c ∧ c.data.mem (sAt sTmp3) = idx ∧ VKM E mk16 c0.data.mem c.data.mem
  refine for_u2u4_fixed (lo := 0) (hi := cnt) (Inv := Inv) (tB := 450) hbr hjmp (Nat.zero_le _) hu20 hu40
    ⟨hxs0.symm ▸ hV0, hsT30, vk_refl⟩ (fun idx _ hlt c ⟨hV, hsT, hk⟩ => ?_)
    (fun _ ⟨hVF, _, hkF⟩ => detTAt_done ⟨hxs_cnt ▸ hVF, hkF⟩) (fun _ _ _ ⟨hV, h⟩ => ⟨v1Stream_goto _ _ hV, h⟩)
    (hT := by dsimp only [cnt]; split_ifs <;> pm_omega)
  let p_i := flds[idx]'(by rw [hflds_len]; exact hlt); let tb_i := p_i.1; let u_i := p_i.2
  have ⟨hxs_succ, hu_lt, hslot_u, htb_nat, hbo⟩ : xsAt (idx + 1) = xsAt idx ++ encU64Field tb_i u_i ∧ u_i < 2 ^ 64 ∧
      E.C.m_in (E.C.hp + (128 - (baseOff - idx))) = u_i ∧ idx * 8 + 8 = tb_i.toNat ∧ (idx < baseOff ∧ baseOff ≤ 32) := by
    dsimp only [xsAt, flds, p_i, tb_i, u_i, baseOff, cnt] at hlt ⊢
    rcases (show phase = 0 ∨ phase = 1 by pm_omega) with rfl | rfl
    · obtain rfl : idx = 0 := by simp only [↓reduceIte] at hlt; pm_omega
      exact ⟨by simp, lt_trans hencIdx_lt (by decide), E.hS.s96, rfl, by decide⟩
    · simp only [show ¬(1 = 0) by decide, ↓reduceIte] at hlt ⊢
      rcases (show idx = 0 ∨ idx = 1 by pm_omega) with rfl | rfl
      · exact ⟨by simp, lt_trans hdecNeed_lt (by decide), E.hS.s100, rfl, by decide⟩
      · exact ⟨by simp [List.append_assoc], lt_trans hdecPol_lt (by decide), E.hS.s101, rfl, by decide⟩
  have hhd := hV.hI.hhd; have hcur := hV.hI.hcur
  have hsSO' : c.data.mem (sAt sSndOpt) = baseOff := vks hk hsSO0
  have hsl_c : c.data.mem (E.C.hp + 128 - (baseOff - idx)) = u_i := by
    rw [show E.C.hp + 128 - (baseOff - idx) = E.C.hp + (128 - (baseOff - idx)) by pm_omega]; exact (hV.hI.hlo _ (by pm_omega)).trans hslot_u
  vs_go 12 hbPr hV [hV.hI.hxF, hsT, hsSO'] => c1 hV1 hr1 hm1
  have dU := emitCU64RegTag_detTB (spec := spec) (M := M) (E := E) (xs := xsAt idx) hbU u_i tb_i hu_lt
  rw [← hxs_succ] at dU
  exact sTB dU ⟨hV1, by csym_reg hr1 [hV.hI.hxF, hsT, hsSO', hsl_c], by csym_reg hr1 [hV.hI.hxF, hsT, htb_nat]⟩
    fun _ ⟨hV2, hk2⟩ => sTe (v1_incScrLd_detT hbInc (by dsimp only [cnt] at hlt; split_ifs at hlt <;> pm_omega))
      ⟨hV2, vks hk2 (hm1.symm ▸ hsT), vks hk2 (hm1.symm ▸ vks hk hsSd0)⟩
      fun _ ⟨hV3, hu2_3, hu4_3, hm3⟩ => ⟨hu2_3, hu4_3, hV3, by rw [hm3, Function.update_self], hm3.symm ▸ vk_upd (vk_trans hk (hm1 ▸ hk2))⟩

theorem emitPhaseRepLoop_detTB {oL : Nat} {xs0 : Bytes} (hb : BlockAt p oL (emitPhaseRepLoop oL))
    (phase : Nat) (hph : phase < 2) :
    let repBytes := if phase = 0 then encRepSlices 0x12#8 E.bs E.v1.encPts ++ encRepSlices 0x1a#8 E.bs E.v1.encPolys
      else encRepSlices 0x1a#8 E.bs E.v1.decPts
    let xs_out := xs0 ++ repBytes
    DB oL 211 (fun c => VS E xs0 c ∧ V1Chains E.C E.hp_rev E.v1 c.data.mem ∧
        c.data.regs u2 = (if phase = 0 then 0 else 2) ∧ c.data.regs u4 = (if phase = 0 then 2 else 3) ∧
        c.data.mem (sAt sTmp3) = (if phase = 0 then 0 else 2) ∧ c.data.mem (sAt sSide) = (if phase = 0 then 2 else 3))
      (fun c c' => VS E xs_out c' ∧ VKM E mk16 c.data.mem c'.data.mem)
      (70 * ((64000 - xs0.length) - (64000 - xs_out.length)) + 1120) := by
  intro repBytes xs_out
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hvPts, hvPol, _, _, _, _, hvDec, _⟩ := E.hv1V
  let loIdx := if phase = 0 then 0 else 2; let hiIdx := if phase = 0 then 2 else 3
  let r3 : List (BitVec 8 × List SliceRef) := [(0x12#8, E.v1.encPts), (0x1a#8, E.v1.encPolys), (0x1a#8, E.v1.decPts)]
  obtain ⟨hbr, hbBody, hjmp⟩ := loopParts 209 (by simpa only [emitPhaseRepLoop, show oL + 211 = oL + 209 + 2 by pm_omega] using hb)
  dsimp only [emitPhaseRepBody] at hbBody; simp only [show oL + 1 + 14 = oL + 15 by pm_omega] at hbBody
  obtain ⟨h0, hbInc⟩ := blkT4 (oB := oL + 199) hbBody
  obtain ⟨hbPr, hbRS⟩ := blkL (oB := oL + 15) h0 rfl
  let f : BitVec 8 × List SliceRef → Bytes := fun ⟨tb, l⟩ => encRepSlices tb E.bs l
  let xsAt : Nat → Bytes := fun idx => xs0 ++ ((r3.drop loIdx).take (idx - loIdx)).flatMap f
  have hxs_lo : xsAt loIdx = xs0 := by simp only [xsAt, Nat.sub_self, List.take_zero, List.flatMap_nil, List.append_nil]
  have hxs_hi : xsAt hiIdx = xs_out := by dsimp only [xsAt, xs_out, repBytes, r3, loIdx, hiIdx, f]; interval_cases phase <;> simp
  have hxs_le : ∀ idx, idx ≤ hiIdx → (xsAt idx).length ≤ xs_out.length := fun idx h2 => by
    rw [← hxs_hi]; dsimp only [xsAt]; simp only [List.length_append]
    rw [show (r3.drop loIdx).take (idx - loIdx) = ((r3.drop loIdx).take (hiIdx - loIdx)).take (idx - loIdx) by rw [List.take_take, Nat.min_eq_left (by pm_omega)]]
    exact Nat.add_le_add_left (flatMap_take_le f _ _) _
  let rem_final := 64000 - xs_out.length
  let cost : Nat → Nat := fun idx => 70 * ((64000 - (xsAt idx).length) - rem_final) + 550 * (hiIdx - idx) + 1
  refine detTAt_intro fun c0 ⟨hV0, ⟨hSC0, hSC1, hSC2⟩, hu20, hu40, hsT30, hsSd0⟩ => ?_
  let Inv : Nat → RAMCfg numRegs → Prop := fun idx c => VS E (xsAt idx) c ∧ c.data.mem (sAt sTmp3) = idx ∧ VKM E mk16 c0.data.mem c.data.mem
  refine for_u2u4 (lo := loIdx) (hi := hiIdx) (Inv := Inv) (cost := cost) hbr hjmp
    (by dsimp only [loIdx, hiIdx]; split_ifs <;> pm_omega) hu20 hu40 ⟨hxs_lo.symm ▸ hV0, hsT30, vk_refl⟩
    (by dsimp only [cost]; pm_omega) (fun idx hge hlt => ?_)
    (fun _ ⟨hVF, _, hkF⟩ => detTAt_done ⟨hxs_hi ▸ hVF, hkF⟩) (fun _ _ _ ⟨hV, h⟩ => ⟨v1Stream_goto _ _ hV, h⟩)
    (hT := by dsimp only [cost, rem_final, loIdx, hiIdx]; rw [hxs_lo]; split_ifs <;> pm_omega)
  have hhi_le3 : hiIdx ≤ 3 := by dsimp only [hiIdx]; split_ifs <;> decide
  let p_i := r3[idx]'(by simp only [r3, List.length_cons, List.length_nil]; pm_omega); let tb_i := p_i.1; let l_i := p_i.2
  have hxs_succ : xsAt (idx + 1) = xsAt idx ++ encRepSlices tb_i E.bs l_i := by
    dsimp only [xsAt]; rw [list_drop_take_succ r3 hge (by simp only [r3, List.length_cons, List.length_nil]; pm_omega),
      List.flatMap_append, List.flatMap_singleton, ← List.append_assoc]
  have ⟨hlV_i, htb_nat⟩ : (∀ s ∈ l_i, s.Valid E.bs.length) ∧ 18 + (1 - (1 - idx)) * 8 = tb_i.toNat := by
    dsimp only [r3, p_i, tb_i, l_i]
    rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 by pm_omega) with rfl | rfl | rfl <;> exact ⟨by first | exact hvPts | exact hvPol | exact hvDec, rfl⟩
  let tStep := 70 * ((64000 - (xsAt idx).length) - (64000 - (xsAt (idx + 1)).length)) + 545
  have htStep : 545 ≤ tStep := by dsimp only [tStep]; pm_omega
  have hmono : (xsAt idx).length ≤ (xsAt (idx + 1)).length := by rw [hxs_succ]; simp only [List.length_append]; exact Nat.le_add_right _ _
  have hle_fin := hxs_le (idx + 1) (by pm_omega)
  refine ⟨tStep, by dsimp only [tStep, cost, rem_final]; pm_omega, fun c ⟨hV, hsT, hk⟩ => ?_⟩
  have hhd := hV.hI.hhd; have hcur := hV.hI.hcur
  let ptr_i := c0.data.mem (sAt (sPtsFwd + idx))
  have hm_ptr_i : c.data.mem (sAt (sPtsFwd + idx)) = ptr_i :=
    vk_slot hk (by somega) (by rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 by pm_omega) with rfl | rfl | rfl <;> decide)
  have hSC_i : SliceChain c.data.mem (E.C.hpDyn + 5) E.hp_rev ptr_i l_i := by
    have hag := vk_agree (lo := E.C.hpDyn + 5) (hi' := E.hp_rev) hk (by pm_omega) (by pm_omega)
    dsimp only [ptr_i, r3, p_i, l_i]
    rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 by pm_omega) with rfl | rfl | rfl <;>
      exact sliceChain_mono (by first | exact hSC0 | exact hSC1 | exact hSC2) le_rfl le_rfl hag
  vs_go 14 hbPr hV [hV.hI.hxF, hsT] => c1 hV1 hr1 hm1
  have dRS := emitCRepSlices_detTB (spec := spec) (M := M) (E := E) (ptr0 := ptr_i) (xs0 := xsAt idx) hbRS l_i tb_i hlV_i
  dsimp only at dRS; rw [← hxs_succ] at dRS
  exact sTB dRS ⟨hV1, hm1.symm ▸ hSC_i, by csym_reg hr1 [hV.hI.hxF, hsT]; exact hm_ptr_i, by csym_reg hr1 [hV.hI.hxF, hsT]; exact htb_nat⟩
    (fun _ ⟨hV2, hk2⟩ => sTe (v1_incScrLd_detT hbInc (by pm_omega))
      ⟨hV2, vks hk2 (hm1.symm ▸ hsT), vks hk2 (hm1.symm ▸ vks hk hsSd0)⟩
      fun _ ⟨hV3, hu2_3, hu4_3, hm3⟩ => ⟨hu2_3, hu4_3, hV3, by rw [hm3, Function.update_self], hm3.symm ▸ vk_upd (vk_trans hk (hm1 ▸ hk2))⟩)
    (hT := by dsimp only [tStep]; pm_omega)

def emitPhaseDecBool (oD : Nat) : List (RAMInstr numRegs) :=
  ldScr sTmp4 u1 +++ [.const u4 0] +++ iteCode (.eq u1 u4)
    (ldSlotHi 103 xA +++ [.const u1 0] +++ iteCode (.eq xA u1) (emitCLit 0x20 (oD + 10) +++ emitCLit 0x01 (oD + 36)) [] (oD + 9)) [] (oD + 4)

theorem emitPhaseDecBool_detTB {oD : Nat} {xs0 : Bytes} (hb : BlockAt p oD (emitPhaseDecBool oD))
    (phase : Nat) (hph : phase < 2) :
    let boolBytes : Bytes := if phase = 1 ∧ E.v1.decIsComplete = 1 then [0x20#8, 0x01#8] else []
    DB oD 64 (fun c => VS E xs0 c ∧ c.data.mem (sAt sTmp4) = phase)
      (fun c c' => VS E (xs0 ++ boolBytes) c' ∧ VKM E mk0 c.data.mem c'.data.mem) 65 := by
  intro boolBytes
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hdecC, _⟩ := E.hv1V
  obtain ⟨hbP1, hbIte⟩ := blkL (oB := oD + 4) (hb : BlockAt p oD _) rfl
  refine detTAt_intro fun c0 ⟨hV0, hsT4⟩ => ?_
  vs_go 4 hbP1 hV0 [hV0.hI.hxF] => c1 hV1 hr1 hm1
  refine detTAt_ite_cases (phase = 0) hbIte (cnd_eq (by csym_reg hr1 [hV0.hI.hxF, hsT4]) (by csym_reg hr1 []))
    (fun h0 _ => detTAt_done ⟨(by simp [boolBytes, h0] : xs0 ++ boolBytes = xs0).symm ▸ v1Stream_goto _ _ hV1, hm1.symm ▸ vk_refl⟩)
    (fun hne hbE => ?_) (hL := by v1_len)
  v1_len; have hph1 : phase = 1 := by pm_omega
  obtain ⟨hbP2, hbIte2⟩ := blkL (oB := oD + 9) hbE
  refine vs_ldHi_c0 hbP2 (v1Stream_goto _ _ hV1) (by decide) fun c2 hV2 hxA2 hu1_2 hm2 => ?_
  rw [E.hS.s103] at hxA2
  refine detTAt_ite_cases (E.v1.decIsComplete = 0) hbIte2 (cnd_eq hxA2 hu1_2)
    (fun hdc0 _ => detTAt_done ⟨(by simp [boolBytes, hdc0] : xs0 ++ boolBytes = xs0).symm ▸ v1Stream_repc (v1Stream_goto _ _ hV2),
      by rw [goto, goto, hm2, goto, hm1]; exact vk_refl⟩)
    (fun hne2 hbE2 => by
      v1_len; have hdc1 : E.v1.decIsComplete = 1 := by pm_omega
      have hb2 : xs0 ++ boolBytes = (xs0 ++ [0x20#8]) ++ [0x01#8] := by
        simp only [boolBytes, hph1, hdc1, and_self, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
      obtain ⟨hb20, hb01⟩ := blkL (oB := oD + 36) hbE2 rfl
      exact sTB (emitCLit_detTB 0x20#8 hb20) (v1Stream_goto _ _ hV2) fun _ ⟨hV3, hk3⟩ =>
        sTBe (emitCLit_detTB 0x01#8 hb01) hV3 fun _ ⟨hV4, hk4⟩ =>
          ⟨hb2.symm ▸ v1Stream_repc (v1Stream_goto _ _ hV4), vk_trans (hm1 ▸ (hm2 ▸ hk3)) hk4⟩)
    (hL := by v1_len)

def PhasePrep (E : EmitCtx w) (ph : Nat) (c : RAMCfg numRegs) : Prop :=
  c.data.mem (E.C.hp + 128 + sTmp4) = ph ∧
  c.data.mem (E.C.hp + 128 + sTmp0) = (if ph = 0 then v1EncLen E.v1 else v1DecLen E.v1) ∧
  c.data.mem (E.C.hp + 128 + sSndOpt) = (if ph = 0 then 32 else 28) ∧
  c.data.mem (E.C.hp + 128 + sSide) = (if ph = 0 then 1 else 2) ∧
  c.data.mem (E.C.hp + 128 + sLnkIdx) = (if ph = 0 then 0 else 2) ∧
  c.data.mem (E.C.hp + 128 + sLnkTl) = (if ph = 0 then 2 else 3)

theorem emitEncDecActive_detTB {oA : Nat} {xs0 : Bytes}
    (hb : BlockAt p oA (emitCByteReg oA +++ ldScr sTmp0 xA +++ mask64XACode +++ emitCVar (oA + 34) +++
      [.const u2 0] +++ stScr sTmp3 u2 +++ ldScr sSide u4 +++ emitPhaseScLoop (oA + 81) +++
      ldScr sLnkIdx u2 +++ stScr sTmp3 u2 +++ ldScr sLnkTl u4 +++ stScr sSide u4 +++
      emitPhaseRepLoop (oA + 186) +++ ldScr sTmp4 u1 +++ [.const u4 0] +++
      iteCode (.eq u1 u4) (ldSlotHi 103 xA +++ [.const u1 0] +++
        iteCode (.eq xA u1) (emitCLit 0x20 (oA + 407) +++ emitCLit 0x01 (oA + 433)) [] (oA + 406))
        [] (oA + 401))) (phase : Nat) (tb_p : BitVec 8) (hph : phase < 2) :
    let subRaw := if phase = 0 then v1EncRaw E.v1 E.bs else v1DecRaw E.v1 E.bs
    let xs_out := xs0 ++ encSubMsg tb_p subRaw
    DB oA 461 (fun c => VS E xs0 c ∧ c.data.regs xE = tb_p.toNat ∧ V1Chains E.C E.hp_rev E.v1 c.data.mem ∧ PhasePrep E phase c)
      (fun c c' => VS E xs_out c' ∧ VKM E mk29 c.data.mem c'.data.mem)
      (70 * ((64000 - xs0.length) - (64000 - xs_out.length)) + 2600) := by
  intro subRaw xs_out
  obtain ⟨_, _, hE_eq, hD_eq, _, _, _, _⟩ := v1_lengths_eq E.hv1V
  have hsub_len : (if phase = 0 then v1EncLen E.v1 else v1DecLen E.v1) = subRaw.length := by
    dsimp only [subRaw]; rcases (show phase = 0 ∨ phase = 1 by pm_omega) with rfl | rfl <;> [exact hE_eq.symm; exact hD_eq.symm]
  obtain ⟨h0, hbDB⟩ := blkT3 (oB := oA + 397) hb
  have hbDB' : BlockAt p (oA + 397) (emitPhaseDecBool (oA + 397)) := by
    simpa only [emitPhaseDecBool, show oA + 397 + 4 = oA + 401 by pm_omega, show oA + 397 + 9 = oA + 406 by pm_omega,
      show oA + 397 + 10 = oA + 407 by pm_omega, show oA + 397 + 36 = oA + 433 by pm_omega] using hbDB
  obtain ⟨h0, hbRpL⟩ := blkL (oB := oA + 186) h0
  obtain ⟨h0, hbRpP⟩ := blkT4 (oB := oA + 174) h0
  obtain ⟨h0, hbScL⟩ := blkL (oB := oA + 81) h0
  obtain ⟨hbTL, hbScP⟩ := blkT3 (oB := oA + 74) h0
  let xs1 := xs0 ++ [tb_p] ++ leb (subRaw.length % 2 ^ 64)
  let scBytes := if phase = 0 then encU64Field 0x08#8 E.v1.encIdx else encU64Field 0x08#8 E.v1.decPtsNeeded ++ encU64Field 0x10#8 E.v1.decPolys
  let xs2 := xs1 ++ scBytes
  let repBytes := if phase = 0 then encRepSlices 0x12#8 E.bs E.v1.encPts ++ encRepSlices 0x1a#8 E.bs E.v1.encPolys else encRepSlices 0x1a#8 E.bs E.v1.decPts
  let xs3 := xs2 ++ repBytes
  let boolBytes : Bytes := if phase = 1 ∧ E.v1.decIsComplete = 1 then [0x20#8, 0x01#8] else []
  have hxs_out_eq : xs3 ++ boolBytes = xs_out := by
    dsimp only [xs3, xs2, xs1, scBytes, repBytes, boolBytes, xs_out, subRaw]; unfold encSubMsg v1EncRaw v1DecRaw
    rcases (show phase = 0 ∨ phase = 1 by pm_omega) with rfl | rfl <;> simp [List.append_assoc]
  have hle02 : xs0.length ≤ xs2.length := by dsimp only [xs2, xs1]; simp only [List.length_append]; pm_omega
  have hle23 : xs2.length ≤ xs3.length := by dsimp only [xs3]; simp only [List.length_append]; pm_omega
  have hle3o : xs3.length ≤ xs_out.length := by rw [← hxs_out_eq]; simp only [List.length_append]; exact Nat.le_add_right _ _
  have hll10 := leb_len_mod64 subRaw.length
  refine detTAt_intro fun c0 ⟨hV0, hxE0, hCh0, hsT4, hsT0, hsSO, hsSd, hsLI, hsLT⟩ => ?_
  have hhd := hV0.hI.hhd; have hcur := hV0.hI.hcur
  refine sTB (emitTagLen_detTB tb_p hbTL subRaw.length (by decide) (by decide))
    ⟨hV0, hxE0, hsT0.trans hsub_len⟩ (fun c4 ⟨hV4, hk04⟩ => ?_) (hT := by pm_omega)
  have hsSd4 : c4.data.mem (sAt sSide) = if phase = 0 then 1 else 2 := vks hk04 hsSd
  vs_st 7 hbScP hV4 [hV4.hI.hxF] => c5 hV5 hr5 hm5
  have dScL := emitPhaseScLoop_detTB (spec := spec) (M := M) (E := E) (xs0 := xs1) hbScL phase hph; dsimp only at dScL
  refine sTB dScL ⟨hV5, by csym_reg hr5 [], by csym_reg hr5 [hV4.hI.hxF, hsSd4], by rw [hm5, Function.update_self],
    by rw [hm5]; upd_o; exact vks hk04 hsSO, by rw [hm5]; upd_o; exact hsSd4⟩ (fun c6 ⟨hV6, hk6⟩ => ?_) (hT := by pm_omega)
  have hk06 : VKM E mk16 c0.data.mem c6.data.mem := vk_trans (hm5.symm ▸ vk_upd (vk_sub (m2 := mk16) hk04)) hk6
  have hsLI6 : c6.data.mem (sAt sLnkIdx) = if phase = 0 then 0 else 2 := vks hk06 hsLI
  have hsLT6 : c6.data.mem (sAt sLnkTl) = if phase = 0 then 2 else 3 := vks hk06 hsLT
  vs_st 12 hbRpP hV6 [hV6.hI.hxF, hsLI6, hsLT6] => c7 hV7 hr7 hm7
  have hk07 : VKM E mk29 c0.data.mem c7.data.mem := hm7.symm ▸ by vk_upds (vk_sub hk06)
  have dRpL := emitPhaseRepLoop_detTB (spec := spec) (M := M) (E := E) (xs0 := xs2) hbRpL phase hph; dsimp only at dRpL
  refine sTB dRpL ⟨hV7, v1Chains_of_vk hCh0 hk07 hhd (by pm_omega) hcur, by csym_reg hr7 [hV6.hI.hxF, hsLI6],
    by csym_reg hr7 [hV6.hI.hxF, hsLI6, hsLT6], by rw [hm7]; upd_o, by rw [hm7, Function.update_self]⟩
    (fun c8 ⟨hV8, hk8⟩ => ?_)
    (hT := by clear * - hle02 hle23 hle3o hll10; generalize xs0.length = n0, xs2.length = n2, xs3.length = n3, xs_out.length = no at *; pm_omega)
  have hk08 : VKM E mk29 c0.data.mem c8.data.mem := vk_trans hk07 hk8
  have dDB := emitPhaseDecBool_detTB (spec := spec) (M := M) (E := E) (xs0 := xs3) hbDB' phase hph
  dsimp only at dDB; rw [hxs_out_eq] at dDB
  exact sTBe dDB ⟨hV8, vks hk08 hsT4⟩ (fun _ ⟨hV9, hk9⟩ => ⟨hV9, vk_trans hk08 hk9⟩)
    (hT := by clear * - hle02 hle23 hle3o hll10; generalize xs0.length = n0, xs2.length = n2, xs3.length = n3, xs_out.length = no at *; pm_omega)

theorem emitV1EncDec_detTB {o : Nat} {xs0 : Bytes} (hb : BlockAt p o (emitV1EncDecCode o)) :
    let xs_out := xs0 ++ (if E.v1.encPresent = 1 then encSubMsg 0x12#8 (v1EncRaw E.v1 E.bs) else []) ++
      (if E.v1.decPresent = 1 then encSubMsg (BitVec.ofNat 8 (8 * v1DecTag E.v1.varTag + 2)) (v1DecRaw E.v1 E.bs) else [])
    DB o 559 (fun c => VS E xs0 c ∧ V1Chains E.C E.hp_rev E.v1 c.data.mem ∧
        c.data.mem (sAt sEncL) = v1EncLen E.v1 ∧ c.data.mem (sAt sDecL) = v1DecLen E.v1)
      (fun _ c' => VS E xs_out c') (70 * ((64000 - xs0.length) - (64000 - xs_out.length)) + 5520) := by
  intro xs_out
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, henc01, _, _, _, _, hdec01, hdec_imp, _⟩ := E.hv1V
  obtain ⟨hbInit, hbLoop⟩ := blkL (oB := o + 5) (hb : BlockAt p o _) rfl
  let oB := o + 6
  obtain ⟨hbr, hbBody, hjmp⟩ := loopParts 552 (by simpa only [emitEncDecPhaseLoop, show o + 5 + 554 = o + 5 + 552 + 2 by pm_omega] using hbLoop)
  dsimp only [emitEncDecPhaseBody] at hbBody; change BlockAt p oB _ at hbBody
  obtain ⟨h0, hbInc⟩ := blkT4 (oB := oB + 543) hbBody
  obtain ⟨h0, hbActIte⟩ := blkL (oB := oB + 80) h0
  obtain ⟨h0, hbC0⟩ := blkL (oB := oB + 79) h0
  obtain ⟨hbP0, hbPrepIte⟩ := blkL (oB := oB + 4) h0 rfl
  let encChunk := if E.v1.encPresent = 1 then encSubMsg 0x12#8 (v1EncRaw E.v1 E.bs) else []
  let decChunk := if E.v1.decPresent = 1 then encSubMsg (BitVec.ofNat 8 (8 * v1DecTag E.v1.varTag + 2)) (v1DecRaw E.v1 E.bs) else []
  let xsPh : Nat → Bytes := fun ph => if ph = 0 then xs0 else if ph = 1 then xs0 ++ encChunk else xs_out
  let rem_final := 64000 - xs_out.length
  let cost : Nat → Nat := fun ph => 70 * ((64000 - (xsPh ph).length) - rem_final) + 2750 * (2 - ph) + 1
  refine detTAt_intro fun c0 ⟨hV0, hCh0, hsEL0, hsDL0⟩ => ?_
  have hhd := hV0.hI.hhd; have hcur := hV0.hI.hcur
  vs_st 5 hbInit hV0 [hV0.hI.hxF] => cI hVI hrI hmI
  let Inv : Nat → RAMCfg numRegs → Prop := fun ph c => VS E (xsPh ph) c ∧ c.data.mem (sAt sTmp4) = ph ∧ VKM E mk30 c0.data.mem c.data.mem
  refine for_u2u4 (lo := 0) (hi := 2) (Inv := Inv) (cost := cost) hbr hjmp (by decide)
    (by csym_reg hrI []) (by csym_reg hrI []) ⟨hVI, by rw [hmI, Function.update_self], hmI.symm ▸ vk_upd vk_refl⟩
    (by dsimp only [cost]; pm_omega) (fun ph _ hlt => ?_)
    (fun _ ⟨hVF, _, _⟩ => detTAt_done (by simpa only [xsPh, show ¬(2 = 0) by decide, show ¬(2 = 1) by decide, ↓reduceIte] using hVF))
    (fun _ _ _ ⟨hV, h⟩ => ⟨v1Stream_goto _ _ hV, h⟩) (hT := by dsimp only [cost, xsPh, rem_final]; simp only [↓reduceIte]; pm_omega)
  let tStep := 70 * ((64000 - (xsPh ph).length) - (64000 - (xsPh (ph + 1)).length)) + 2700
  have htStep : 2700 ≤ tStep := by dsimp only [tStep]; pm_omega
  have hph_mono : (xsPh ph).length ≤ (xsPh (ph + 1)).length ∧ (xsPh (ph + 1)).length ≤ xs_out.length := by
    dsimp only [xsPh, xs_out, encChunk, decChunk]
    interval_cases ph <;> simp only [show ¬(1 = 0) by decide, show ¬(2 = 0) by decide, show ¬(2 = 1) by decide, ↓reduceIte, List.length_append] <;> pm_omega
  refine ⟨tStep, by dsimp only [tStep, cost, rem_final]; pm_omega, fun c ⟨hV, hsT4, hk⟩ => ?_⟩
  let pres_p := if ph = 0 then E.v1.encPresent else E.v1.decPresent
  let tb_p : BitVec 8 := if ph = 0 then 0x12#8 else BitVec.ofNat 8 (8 * v1DecTag E.v1.varTag + 2)
  have hpres01 : pres_p ≤ 1 := by dsimp only [pres_p]; split_ifs <;> pm_omega
  vs_go 4 hbP0 hV [hV.hI.hxF] => cp0 hVp0 hrp0 hmp0
  refine ite_step (ph = 0) (fun c1 => VS E (xsPh ph) c1 ∧ c1.data.regs xA = pres_p ∧
      (pres_p = 1 → c1.data.regs xE = tb_p.toNat) ∧ PhasePrep E ph c1 ∧ VKM E mk30 c0.data.mem c1.data.mem)
    47 26 49 hbPrepIte (cnd_eq (by csym_reg hrp0 [hV.hI.hxF, hsT4]) (by csym_reg hrp0 []))
    (fun hph0 hbT => by
      subst hph0
      have hs95 := (outInv_lo_sub hVp0.hI (k := 95) (by decide)).trans E.hS.s95
      have hsEL : cp0.data.mem (sAt sEncL) = v1EncLen E.v1 := hmp0.symm ▸ vks hk hsEL0
      have hVp0g := v1Stream_goto cp0 (oB + 4 + 47 + 2) hVp0
      vs_st_end hbT hVp0g [goto, hVp0.hI.hxF, hsEL] => ca hVa hra hma
      exact ⟨hVa, by csym_reg hra [hVp0.hI.hxF, hs95]; rfl, fun _ => by csym_reg hra []; dsimp only [tb_p]; rfl,
        ⟨by rw [hma]; upd_o; rw [hmp0]; exact hsT4, by rw [hma]; upd_o; rfl, by rw [hma]; upd_o; rfl,
          by rw [hma]; upd_o; rfl, by rw [hma]; upd_o; rfl, by rw [hma, Function.update_self]; rfl⟩,
        hma.symm ▸ by vk_upds (hmp0 ▸ hk)⟩)
    (fun hphne hbE => by
      obtain rfl : ph = 1 := by pm_omega
      obtain ⟨hb99L, hbDT⟩ := blkT9 (oB := oB + 31) hbE
      obtain ⟨hbL99, hbLDK⟩ := blkL (oB := oB + 8) hb99L rfl
      have hs99 := (outInv_lo_sub hVp0.hI (k := 99) (by decide)).trans E.hS.s99
      have hVp0g := v1Stream_goto cp0 (oB + 4 + 1) hVp0
      vs_go 3 hbL99 hVp0g [goto, hVp0.hI.hxF] => cd1 hVd1 hrd1 hmd1
      have hxAd1 : cd1.data.regs xA = E.v1.decPresent := by csym_reg hrd1 [hVp0.hI.hxF, hs99]
      refine sT (loadDecKeyByte_detT hbLDK) hVd1 fun cd2 ⟨hVd2, hmd2, hxAd2, hxEd2⟩ => ?_
      have hm2c := hmd2.trans (hmd1.trans hmp0); have hsDL : cd2.data.mem (sAt sDecL) = v1DecLen E.v1 := hm2c.symm ▸ vks hk hsDL0
      vs_st_end hbDT hVd2 [hVd2.hI.hxF, hsDL] => cd hVd hrd hmd
      exact ⟨v1Stream_goto _ _ hVd, rk hrd xA (hxAd2.trans hxAd1), fun hpr1 => rk hrd xE (by
          dsimp only [pres_p] at hpr1; simp only [show ¬(1 = 0) by decide, ↓reduceIte] at hpr1
          exact hxEd2 (fun h0 => by have := hdec_imp h0; pm_omega)),
        ⟨by rw [goto, hmd]; upd_o; rw [hm2c]; exact hsT4, by rw [goto, hmd]; upd_o; rfl, by rw [goto, hmd]; upd_o; rfl,
          by rw [goto, hmd]; upd_o; rfl, by rw [goto, hmd]; upd_o; rfl, by rw [goto, hmd, Function.update_self]; rfl⟩,
        by rw [goto, hmd]; vk_upds (hm2c ▸ hk)⟩)
    (fun c1 ⟨hV1, hxA1, hxE1, hPp1, hk1⟩ => detTAt_csym_ns 1 hbC0 (by csym_run)
      (by csym_eval []; exact fits_64 E.hw (by decide)) (by exact True.intro) fun c1' hq1' hr1' hm1' => by
        have hV1' := v1Stream_sym_ns hV1 hq1' hr1' hm1'; have hxA1' := rk hr1' xA hxA1
        exact ite_step (pres_p = 0) (fun c2 => VS E (xsPh (ph + 1)) c2 ∧ c2.data.mem (sAt sTmp4) = ph ∧ VKM E mk30 c0.data.mem c2.data.mem)
          461 0 (tStep - 68) hbActIte (cnd_eq hxA1' (by csym_reg hr1' []))
          (fun hpr0 _ => by
            have hxs_same : xsPh (ph + 1) = xsPh ph := by
              dsimp only [xsPh, xs_out, encChunk, decChunk, pres_p] at hpr0 ⊢
              rcases (show ph = 0 ∨ ph = 1 by pm_omega) with rfl | rfl <;> (simp only [show ¬(1 = 0) by decide, ↓reduceIte] at hpr0; simp [hpr0])
            exact detTAt_done ⟨hxs_same.symm ▸ v1Stream_goto _ _ hV1', hm1'.symm ▸ hPp1.1, hm1' ▸ hk1⟩)
          (fun hne hbEA => by
            have hpr1 : pres_p = 1 := by pm_omega
            have hxs_step : xsPh ph ++ encSubMsg tb_p (if ph = 0 then v1EncRaw E.v1 E.bs else v1DecRaw E.v1 E.bs) = xsPh (ph + 1) := by
              dsimp only [xsPh, xs_out, encChunk, decChunk, pres_p, tb_p] at hpr1 ⊢
              rcases (show ph = 0 ∨ ph = 1 by pm_omega) with rfl | rfl <;> (simp only [show ¬(1 = 0) by decide, ↓reduceIte] at hpr1; simp [hpr1, List.append_assoc])
            have dEA := emitEncDecActive_detTB (spec := spec) (M := M) (E := E) (oA := oB + 81) (xs0 := xsPh ph)
              (by simpa only [show oB + 80 + 1 = oB + 81 by pm_omega, show oB + 115 = oB + 81 + 34 by pm_omega,
                show oB + 162 = oB + 81 + 81 by pm_omega, show oB + 267 = oB + 81 + 186 by pm_omega,
                show oB + 482 = oB + 81 + 401 by pm_omega, show oB + 487 = oB + 81 + 406 by pm_omega,
                show oB + 488 = oB + 81 + 407 by pm_omega, show oB + 514 = oB + 81 + 433 by pm_omega] using hbEA) ph tb_p hlt
            dsimp only at dEA; rw [hxs_step] at dEA
            exact sTBe dEA ⟨v1Stream_goto _ _ hV1', rk hr1' xE (hxE1 hpr1),
                hm1'.symm ▸ v1Chains_of_vk hCh0 hk1 hhd (by pm_omega) hcur, (by unfold PhasePrep at hPp1 ⊢; rwa [goto, hm1'])⟩
              (fun c2 ⟨hV2, hk2⟩ => ⟨v1Stream_goto _ _ hV2, vks hk2 (hm1'.symm ▸ hPp1.1), vk_trans (hm1' ▸ hk1) hk2⟩)
              (hT := by dsimp only [tStep]; pm_omega))
          (fun c2 ⟨hV2, hsT4_2, hk2⟩ => sTe (v1_incScr_detT (s := sTmp4) (lim := 2) (idx := ph) hbInc (by decide) (by decide) (by pm_omega) (by decide))
            ⟨hV2, hsT4_2⟩ fun _ ⟨hV3, hu2_3, hu4_3, hm3⟩ => ⟨hu2_3, hu4_3, hV3, by rw [hm3, Function.update_self], hm3.symm ▸ vk_upd hk2⟩))

theorem closeV1Blob_detT (ℓ : Nat) (Pt : Type) [BitCodec Pt] {o : Nat}
    (hb : BlockAt p o closeBytesBlobCode) (raw : Bytes)
    (hfh : Fits w (E.hp_rev + (9 * (raw.take 64000).length) / w + 3)) :
    let k := (raw.take 64000).length; let hp1 := E.hp_rev + (9 * k) / w + 3
    DetT (spec := spec) w M p o 7 (VS E raw) (execs closeBytesBlobCode)
      (fun _ c' => OI E.C hp1 c' ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) (E.C.hpDyn + 5) hp1 c'.data.mem
          (.opt (B 32)) (some (raw.take 64000)) (c'.data.mem (E.C.hpDyn + 1))) 7 (fun _ => E.B0) := by
  intro k hp1
  have hw0 := E.hw0; have hk_le : k ≤ 64000 := List.length_take_le _ _
  have hdiv_le : (9 * k) / w ≤ 9000 := by have := Nat.div_le_div (show 9 * k ≤ 576000 by pm_omega) E.hw (by decide : 64 ≠ 0); pm_omega
  change Fits w (E.hp_rev + (9 * k) / w + 3) at hfh
  refine detT_csym_mk hb (by csym_run_d closeBytesBlobCode)
    (fun c hV => by have hhd := hV.hI.hhd; have hcur := hV.hI.hcur; have hP : c.data.regs xP = 9 * k := hV.hxP
                    csym_eval [hV.hB.hW, hV.hxD, hP]; generalize (9 * k) / w = q at hfh hdiv_le ⊢; fits_o E.hw hfh)
    (fun c hV => by have := E.hBr; csym_eval [hV.hxD]; t_o) fun c hV c' hq' hr' hm' => ?_
  have hhd := hV.hI.hhd; have hcur := hV.hI.hcur; have hP : c.data.regs xP = 9 * k := hV.hxP
  csym_eval [hV.hxD, hP] at hm'; rw [show E.hp_rev + 2 - 1 = E.hp_rev + 1 by pm_omega] at hm'
  have hk_ne : ∀ z, z ≠ E.hp_rev + 1 → c'.data.mem z = c.data.mem z := fun z hne => by rw [hm', Function.update_of_ne hne]
  refine ⟨outInv_of_keep hV.hI (hq'.trans hV.hI.hq) (rk hr' regFp hV.hI.hfp)
    (by csym_reg hr' [hp1, hV.hxD, hP, hV.hB.hW]; generalize (9 * k) / w = q; pm_omega)
    (rk hr' xF hV.hI.hxF) (by dsimp only [hp1]; generalize (9 * k) / w = q; pm_omega) (fun z hz => hk_ne z (by pm_omega)), ?_⟩
  rw [(hk_ne _ (by pm_omega)).trans hV.hd1]
  let slice := raw.take 64000; have hLb : (BitCodec.encode slice).length = 9 * k + 1 := enc_len slice
  have hwf : wordsFor w (BitCodec.encode slice).length = (9 * k) / w + 1 := by
    rw [hLb, wordsFor_eq hw0 (by pm_omega)]; simp only [Nat.add_sub_cancel]
  have hBlobOut : BlobAt w c'.data.mem (E.C.hpDyn + 5) hp1 (E.hp_rev + 1) (BitCodec.encode slice) := by
    refine ⟨by rw [hm', Function.update_self, hLb], by pm_omega, by rw [hwf]; dsimp only [hp1]; pm_omega, ?_⟩
    rw [unpackWords_eq_iff_sb hw0]; intro i hi; rw [hLb] at hi
    rw [show sb w c'.data.mem (E.hp_rev + 1 + 1) i = sb w c.data.mem (E.hp_rev + 2) i by
          unfold sb; rw [show E.hp_rev + 1 + 1 = E.hp_rev + 2 by pm_omega, hk_ne _ (by generalize i / w = q; pm_omega)],
      show (BitCodec.encode slice)[i]'(by rw [hLb]; exact hi) = (BitCodec.encode slice).getD i false by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hLb]; exact hi), Option.getD_some]]
    by_cases hi9 : i < 9 * k
    · rw [hV.hbits i hi9, encode_eq_fl slice, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [List.length_append, fl_length]; simp only [List.length_singleton]; pm_omega),
        Option.getD_some, List.getElem_append_left (by rw [fl_length]; exact hi9)]
    · obtain rfl : i = 9 * k := by pm_omega
      rw [show 9 * k = 9 * slice.length by rfl, enc_gD_last slice]; exact testBit_false_of_lt_pow hV.hinv le_rfl
  exact repr_some_mk (bytes_repr slice (by pm_omega) (fits_64 E.hw (by dsimp only [slice]; pm_omega)) hBlobOut)
    ((hk_ne _ (by pm_omega)).trans hV.hr0) (by pm_omega) hcur (by dsimp only [hp1]; pm_omega)

theorem v1NonZeroArm_detTB (ℓ : Nat) (Pt : Type) [BitCodec Pt] (o : Nat)
    (hb : BlockAt p o (v1NonZeroArm w o)) (encPtsRev encPolysRev decPtsRev : List SliceRef)
    (hhd : E.C.hp + 256 ≤ E.C.hpDyn) (hvt_ne : E.v1.varTag ≠ 0)
    (hrev_eq : E.hp_rev = E.C.hpDyn + 5 + 3 * (E.v1.encPts.length + E.v1.encPolys.length + E.v1.decPts.length))
    (heqPts : encPtsRev.reverse = E.v1.encPts) (heqPol : encPolysRev.reverse = E.v1.encPolys)
    (heqDec : decPtsRev.reverse = E.v1.decPts)
    (hSCPts : SliceChain E.C.m_in (E.C.hp + 256) E.C.hpDyn (E.C.m_in (E.C.hp + 97)) encPtsRev)
    (hSCPol : SliceChain E.C.m_in (E.C.hp + 256) E.C.hpDyn (E.C.m_in (E.C.hp + 98)) encPolysRev)
    (hSCDec : SliceChain E.C.m_in (E.C.hp + 256) E.C.hpDyn (E.C.m_in (E.C.hp + 102)) decPtsRev)
    (hfit_hp1 : Fits w (E.hp_rev + (9 * ((E.v1.encodeRawBytes E.bs).take 64000).length) / w + 3)) :
    let hp1 := E.hp_rev + (9 * ((E.v1.encodeRawBytes E.bs).take 64000).length) / w + 3
    DB o 1490 (OI E.C (E.C.hpDyn + 5))
      (fun _ c' => OI E.C hp1 c' ∧ Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) (E.C.hpDyn + 5) hp1
        c'.data.mem (.opt (B 32)) (some ((E.v1.encodeRawBytes E.bs).take 64000)) (c'.data.mem (E.C.hpDyn + 1)))
      (17 * (E.v1.encPts.length + E.v1.encPolys.length + E.v1.decPts.length) +
        (E.v1.encPts.map SliceRef.len).sum + (E.v1.encPolys.map SliceRef.len).sum +
        (E.v1.decPts.map SliceRef.len).sum + 4492000) := by
  intro hp1
  obtain ⟨h, hb9⟩ := blkL (oB := o + 1483) (hb : BlockAt p o _); obtain ⟨h, hb8⟩ := blkL (oB := o + 924) h
  obtain ⟨h, hb7⟩ := blkL (oB := o + 508) h; obtain ⟨h, hb6⟩ := blkL (oB := o + 433) h
  obtain ⟨h, hb5⟩ := blkL (oB := o + 408) h; obtain ⟨h, hb4⟩ := blkL (oB := o + 302) h
  obtain ⟨h, hb3⟩ := blkL (oB := o + 215) h; obtain ⟨hb1, hb2⟩ := blkL (oB := o + 85) h
  let hdr : Bytes := [BitVec.ofNat 8 (8 * E.v1.varTag + 2)] ++ leb ((v1ChunkedRaw E.v1 E.bs).length % 2 ^ 64)
  let xs_uc : Bytes := hdr ++ (if E.v1.ucPresent = 1 then encSubMsg 0x0a#8 (v1UcRaw E.v1 E.bs) else [])
  let xs_all : Bytes := xs_uc ++ (if E.v1.encPresent = 1 then encSubMsg 0x12#8 (v1EncRaw E.v1 E.bs) else []) ++
    (if E.v1.decPresent = 1 then encSubMsg (BitVec.ofNat 8 (8 * v1DecTag E.v1.varTag + 2)) (v1DecRaw E.v1 E.bs) else [])
  have hraw_eq : xs_all = E.v1.encodeRawBytes E.bs := by
    rw [v1_encodeRawBytes_eq E.hv1V hvt_ne]; dsimp only [xs_all, xs_uc, hdr, encSubMsg, v1ChunkedRaw]; simp only [List.append_assoc]
  have hlen_hu : hdr.length ≤ xs_uc.length := by dsimp only [xs_uc]; simp only [List.length_append]; pm_omega
  have hlen_ur : xs_uc.length ≤ (E.v1.encodeRawBytes E.bs).length := hraw_eq ▸ (by dsimp only [xs_all]; simp only [List.length_append]; pm_omega)
  have hcur_rev : E.C.hpDyn + 5 ≤ E.hp_rev := by pm_omega
  refine detTAt_intro fun c0 hI0 =>
    sTB (revAll3_detTB hb1 encPtsRev encPolysRev decPtsRev hrev_eq heqPts heqPol heqDec hSCPts hSCPol hSCDec) hI0
      fun c1 ⟨hI1, hCh1, hSum0_1, hSum1_1, hSum2_1⟩ =>
    sTB (calcAuthAndUcLen_detTB hb2) hI1 fun c2 ⟨hI2, hAL2, hUL2, hk2⟩ =>
    sTB (calcEncDecLen_detTB hb3) ⟨hI2, vks hk2 hSum0_1, vks hk2 hSum1_1, vks hk2 hSum2_1⟩ fun c3 ⟨hI3, hEL3, hDL3, hk3⟩ =>
    sTB (calcChkLen_detTB hb4) ⟨hI3, vks hk3 hUL2, hEL3, hDL3⟩ fun c4 ⟨hI4, hChk4, hk4⟩ =>
    sT (openV1Out_detT hb5) hI4 fun c5 ⟨hV5, hk5, hag5⟩ =>
    sTB (emitV1OuterHdr_detTB hb6) ⟨hV5, vks hk5 hChk4⟩ fun c6 ⟨hV6, hk6⟩ => ?_
  have hk36 : V1Keep E.C.hp (E.C.hp + 256) 61443 c3.data.mem c6.data.mem :=
    vk_trans (vk_trans (m := 61443) (vk_sub hk4 (m2 := 61443) (by decide) (by pm_omega)) (vk_sub hk5 (m2 := 61443)))
      (vk_sub hk6 (m2 := 61443) (by decide) (by pm_omega))
  have d7 := emitV1Uc_detTB (spec := spec) (M := M) (E := E) (xs0 := hdr) hb7; dsimp only at d7
  refine sTB d7 ⟨hV6, vks hk36 (vks hk3 hAL2), vks hk36 (vks hk3 hUL2)⟩ (fun c7 ⟨hV7, hk7⟩ => ?_)
    (hT := by clear * - hlen_hu hlen_ur; pm_omega)
  have hk17 : V1Keep E.C.hp (E.C.hp + 256) 65283 c1.data.mem c7.data.mem :=
    vk_trans (vk_trans (m := 65283) (vk_sub hk2 (m2 := 65283) (by decide) (by pm_omega)) (vk_sub hk3 (m2 := 65283) (by decide) (by pm_omega)))
      (vk_trans (m := 65283) (vk_sub hk36 (m2 := 65283)) (vk_sub hk7 (m2 := 65283) (by decide) (by pm_omega)))
  have hag17 : AgreeOn (E.C.hpDyn + 5) E.hp_rev c1.data.mem c7.data.mem := fun z h1 h2 =>
    (vk_agree hk7 (by pm_omega) (by pm_omega) z h1 h2).trans ((vk_agree hk6 (by pm_omega) (by pm_omega) z h1 h2).trans
      ((hag5 z h1 h2).trans ((vk_agree hk4 (by pm_omega) le_rfl z h1 h2).trans
        ((vk_agree hk3 (by pm_omega) le_rfl z h1 h2).trans (vk_agree hk2 (by pm_omega) le_rfl z h1 h2)))))
  have d8 := emitV1EncDec_detTB (spec := spec) (M := M) (E := E) (xs0 := xs_uc) hb8
  dsimp only at d8; dsimp only [xs_all] at hraw_eq; rw [hraw_eq] at d8
  refine sTB d8 ⟨hV7,
    ⟨(vk_slot hk17 (s := sPtsFwd) (by somega)).symm ▸ sliceChain_mono hCh1.1 le_rfl le_rfl hag17,
     (vk_slot hk17 (s := sPolFwd) (by somega)).symm ▸ sliceChain_mono hCh1.2.1 le_rfl le_rfl hag17,
     (vk_slot hk17 (s := sDecFwd) (by somega)).symm ▸ sliceChain_mono hCh1.2.2 le_rfl le_rfl hag17⟩,
    vks hk7 (vks hk36 hEL3), vks hk7 (vks hk36 hDL3)⟩
    (fun c8 hV8 => sTe (closeV1Blob_detT ℓ Pt hb9 (E.v1.encodeRawBytes E.bs) hfit_hp1) hV8 (fun _ hOut => hOut)
      (hT := by dsimp only [xs_uc] at hlen_hu hlen_ur ⊢; clear * - hlen_hu hlen_ur; pm_omega))
    (hT := by dsimp only [xs_uc] at hlen_hu hlen_ur ⊢; clear * - hlen_hu hlen_ur; pm_omega)

end DetV1

section PublicDetV1

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

public theorem buildOptV1_detTB (ℓ : Nat) (Pt : Type) [BitCodec Pt] (o : Nat)
    (hb : BlockAt p o (buildOptV1Code w o)) (bs : Bytes) (v1 : FlatV1)
    (encPtsRev encPolysRev decPtsRev : List SliceRef) (hb0 fp dst hp hpDyn x q0 B0 : Nat)
    (m0 m_in : Nat → Nat) (hw : 64 ≤ w) (hhd : hp + 256 ≤ hpDyn)
    (hEnv : BlobEnv w hb0 fp dst hp x m0 m_in bs) (hv1V : v1.Valid bs.length) (hS : V1Slots m_in hp v1)
    (heqPts : encPtsRev.reverse = v1.encPts) (heqPol : encPolysRev.reverse = v1.encPolys)
    (heqDec : decPtsRev.reverse = v1.decPts)
    (hSCPts : SliceChain m_in (hp + 256) hpDyn (m_in (hp + 97)) encPtsRev)
    (hSCPol : SliceChain m_in (hp + 256) hpDyn (m_in (hp + 98)) encPolysRev)
    (hSCDec : SliceChain m_in (hp + 256) hpDyn (m_in (hp + 102)) decPtsRev)
    (hfh : Fits w (hpDyn + 3 * (v1.encPts.length + v1.encPolys.length + v1.decPts.length) + 9010))
    (hB : hpDyn + 3 * (v1.encPts.length + v1.encPolys.length + v1.decPts.length) + 9010 ≤ B0) :
    let hp1 := v1HeapEnd w hpDyn bs v1
    DetTB (spec := spec) w M p o 1523 (OutInv fp hp hpDyn q0 m_in (hpDyn + 5))
      (fun _ c' => OutInv fp hp hpDyn q0 m_in hp1 c' ∧ Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _)
        (hpDyn + 5) hp1 c'.data.mem (.opt (B 32)) (v1.toOptBytes bs) (c'.data.mem (hpDyn + 1)))
      (17 * (v1.encPts.length + v1.encPolys.length + v1.decPts.length) +
        (v1.encPts.map SliceRef.len).sum + (v1.encPolys.map SliceRef.len).sum +
        (v1.decPts.map SliceRef.len).sum + 4492020) (fun _ => B0) := by
  intro hp1
  have hw0 : 0 < w := by pm_omega
  have hop01 : v1.outerPresent ≤ 1 := hv1V.1
  have hfr5 : Fits w (hpDyn + 5) := fits_mono hfh (by pm_omega)
  obtain ⟨hbP80, hbOutIte⟩ := blkL (oB := o + 4) (hb : BlockAt p o _) rfl
  refine detTAt_intro fun c0 hI0 => ?_
  have hs80 := (outInv_lo_sub hI0 (k := 80) (by decide)).trans hS.s80
  refine detTAt_csym_ns 4 hbP80 (by csym_run) (by csym_eval [hI0.hxF]; fits_o hw hfr5)
    (by csym_eval [hI0.hxF]; t_o) fun c1 hq1 hr1 hm1 => ?_
  have hI1 := outInv_sym_ns hI0 hq1 hr1 hm1
  refine detTAt_ite_cases (v1.outerPresent = 0) hbOutIte (cnd_eq (by csym_reg hr1 [hI0.hxF, hs80]) (by csym_reg hr1 []))
    (fun hop0 hbT => by
      have hhp1_eq : hp1 = hpDyn + 5 := by simp only [hp1, v1HeapEnd, hop0, ↓reduceIte]
      have hopt_none : v1.toOptBytes bs = none := by unfold FlatV1.toOptBytes; simp [hop0]
      simp only [v1NoneArm_length]
      refine detTAt_csym_end hbT (by csym_run_d v1NoneArm)
        (by csym_eval [goto, hI1.hxF, hI1.hsR]; fits_o hw hfh) (by csym_eval [goto, hI1.hxF, hI1.hsR]; t_o) fun c2 hq2 hr2 hm2 => ?_
      csym_eval [goto, hI1.hxF, hI1.hsR] at hm2
      exact ⟨hhp1_eq.symm ▸ outInv_of_agree hI1 (hq2.trans hI1.hq) (rk hr2 regFp hI1.hfp) (rk hr2 regHp hI1.hhp)
          (rk hr2 xF hI1.hxF) le_rfl (fun z _ _ hne => by rw [hm2]; upd_o), by rw [hopt_none, hm2, Function.update_self]; rfl⟩)
    (fun hne hbE => ?_) (hL := by clear * -; v1_len)
  v1_len; have hop1 : v1.outerPresent = 1 := by pm_omega
  have hopt_some : v1.toOptBytes bs = some ((v1.encodeRawBytes bs).take 64000) := by unfold FlatV1.toOptBytes; simp [hop1]
  obtain ⟨hbP81, hbInIte⟩ := blkL (oB := o + 9) hbE
  have hs81 := (outInv_lo_sub hI1 (k := 81) (by decide)).trans hS.s81
  refine detTAt_csym_ns 4 hbP81 (by csym_run) (by csym_eval [goto, hI1.hxF]; fits_o hw hfr5)
    (by csym_eval [goto, hI1.hxF]; t_o) fun c2 hq2 hr2 hm2 => ?_
  have hI2 := outInv_sym_ns (outInv_goto _ _ hI1) hq2 hr2 hm2
  refine detTAt_ite_cases (v1.varTag = 0) hbInIte (cnd_eq (by csym_reg hr2 [hI1.hxF, hs81]) (by csym_reg hr2 []))
    (fun hvt0 hbEmp => by
      have hhp1_eq : hp1 = hpDyn + 8 := by dsimp only [hp1, v1HeapEnd]; simp [hop1, hvt0]
      have hraw_nil : (v1.encodeRawBytes bs).take 64000 = [] := by simp only [FlatV1.encodeRawBytes, hvt0, ↓reduceIte, List.take_nil]
      simp only [v1EmptyArm_length]
      refine detTAt_csym_end hbEmp (by csym_run_d v1EmptyArm)
        (by csym_eval [goto, hI2.hhp, hI2.hxF, hI2.hsR]; fits_o hw hfh)
        (by csym_eval [goto, hI2.hhp, hI2.hxF, hI2.hsR]; t_o) fun c3 hq3 hr3 hm3 => ?_
      csym_eval [goto, hI2.hhp, hI2.hxF, hI2.hsR] at hm3
      refine ⟨outInv_repc (outInv_of_agree hI2 (hq3.trans hI2.hq) (rk hr3 regFp hI2.hfp)
          (by rw [hhp1_eq]; csym_reg hr3 [hI2.hhp]) (rk hr3 xF hI2.hxF) (by rw [hhp1_eq]; pm_omega)
          (fun z hz _ hne => by rw [hm3]; upd_o)), ?_⟩
      rw [hopt_some, hraw_nil, hhp1_eq]; simp only [goto]
      have hd1' : c3.data.mem (hpDyn + 1) = hpDyn + 5 := by rw [hm3]; upd_o
      have hr5' : c3.data.mem (hpDyn + 5) = hpDyn + 6 := by rw [hm3]; upd_o
      have hr6' : c3.data.mem (hpDyn + 6) = 1 := by rw [hm3]; upd_o
      have hr7' : c3.data.mem (hpDyn + 7) = 0 := by rw [hm3, Function.update_self]
      rw [hd1']; have hLb : (BitCodec.encode ([] : Bytes)).length = 1 := enc_len []
      have hwf : wordsFor w (BitCodec.encode ([] : Bytes)).length = 1 := by
        rw [hLb, wordsFor_eq hw0 (by decide)]; simp only [Nat.sub_self, Nat.zero_div, Nat.zero_add]
      have hBlobNil : BlobAt w c3.data.mem (hpDyn + 5) (hpDyn + 8) (hpDyn + 6) (BitCodec.encode ([] : Bytes)) :=
        ⟨hr6'.trans hLb.symm, by pm_omega, by rw [hwf], by
          rw [unpackWords_eq_iff_sb hw0]; intro i hi; rw [hLb] at hi; obtain rfl : i = 0 := by pm_omega
          simp only [sb, Nat.zero_div, show hpDyn + 6 + 1 = hpDyn + 7 by pm_omega, hr7', Nat.zero_testBit]; rfl⟩
      exact repr_some_mk (bytes_repr ([] : Bytes) (by pm_omega) (fits_64 hw (by decide)) hBlobNil) hr5' (by pm_omega) le_rfl (by pm_omega))
    (fun hvt0 hbNZ => by
      v1_len; let hp_rev := hpDyn + 5 + 3 * (v1.encPts.length + v1.encPolys.length + v1.decPts.length)
      have hdiv576 : 576000 / w ≤ 9000 := by have := Nat.div_le_div (show 576000 ≤ 576000 by pm_omega) hw (by decide : 64 ≠ 0); pm_omega
      have hk64 := List.length_take_le 64000 (v1.encodeRawBytes bs)
      have hdivk : (9 * ((v1.encodeRawBytes bs).take 64000).length) / w ≤ 9000 := by
        have := Nat.div_le_div (show 9 * ((v1.encodeRawBytes bs).take 64000).length ≤ 576000 by pm_omega) hw (by decide : 64 ≠ 0); pm_omega
      let E : EmitCtx w := ⟨⟨fp, hp, hpDyn, q0, m_in⟩, hb0, dst, x, hp_rev, B0, m0, bs, v1, hw,
        hEnv, hv1V, hS, fits_mono hfh (by dsimp only [hp_rev]; pm_omega), by dsimp only [hp_rev]; pm_omega⟩
      have hhp1_eq : hp1 = hp_rev + (9 * ((v1.encodeRawBytes bs).take 64000).length) / w + 3 := by
        simp only [hp1, v1HeapEnd, hop1, hvt0, show ¬(1 = 0) by decide, ↓reduceIte, hp_rev]
      exact sTBe (v1NonZeroArm_detTB (E := E) ℓ Pt (o + 10) hbNZ encPtsRev encPolysRev decPtsRev
          hhd hvt0 rfl heqPts heqPol heqDec hSCPts hSCPol hSCDec (fits_mono hfh (by dsimp only [E, hp_rev]; pm_omega)))
        (outInv_goto _ _ hI2)
        (fun _ ⟨hIO, hRO⟩ => ⟨hhp1_eq.symm ▸ outInv_repc (outInv_goto _ _ hIO), by rw [hopt_some, hhp1_eq]; exact hRO⟩)
        (hT := by dsimp only [E]; pm_omega))
    (hL := by clear * -; v1_len)

end PublicDetV1

end Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesSpqrOutV1
