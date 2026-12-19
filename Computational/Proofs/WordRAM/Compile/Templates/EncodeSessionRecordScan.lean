/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecord -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineGhostState -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineWrapPreKey -- proof-setup: allow-public-import
meta import Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec
meta import Computational.Proofs.WordRAM.Compile.RamSymExec.MicroTemplates
meta import Computational.Proofs.WordRAM.Compile.AutoCodec.Tactic
import Computational.Proofs.WordRAM.Compile.AutoCodec.Micro
import Computational.Proofs.WordRAM.Compile.AutoCodec.Tactic
import Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4
import Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec
import Computational.Proofs.WordRAM.Compile.RamSymExec.MicroTemplates
meta import Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble
meta import Lean

/-!
# Clamped emitters, bit-slice abstractions, and 1-bit scanners for `encodeSessionRecord`
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecordScan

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

private meta def fvarsSubset (a b : Lean.FVarIdSet) : Bool :=
  a.all fun fv => b.contains fv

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
      if !isArithProp ty then continue
      if !(← Lean.Meta.isProp ty) then continue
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
      let mut t1s : Array Lean.Expr := #[negExpr]
      let mut t1a : Array Lean.Expr := #[negExpr]
      let mut t1b : Array Lean.Expr := #[negExpr]
      let mut fvs1 := seed0
      for (e, fvs, nonAnd, nonRam) in cands do
        if (nonRam || goalRam) && fvarsOverlap fvs seed0 then
          t1b := t1b.push e
          if nonAnd then
            t1a := t1a.push e
            if fvarsSubset fvs seed0 then t1s := t1s.push e
          fvs1 := fvs.foldl (init := fvs1) fun acc fv => acc.insert fv
      if t1s.size > 1 && t1s.size < t1a.size && (← tryFacts t1s.toList) then return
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

private meta def pmCsymFitsCore : Lean.Elab.Tactic.TacticM Unit := Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let ty ← Lean.instantiateMVars (← g.getType)
  if ty.isConstOf ``True then
    g.assign (Lean.mkConst ``True.intro); return
  if (← Lean.Elab.Tactic.tryTactic (Lean.Elab.Tactic.evalTactic (← `(tactic| with_reducible assumption)))) then return
  if (← Lean.Elab.Tactic.tryTactic (Lean.Elab.Tactic.evalTactic (← `(tactic| with_reducible rfl)))) then return
  if ty.isAppOfArity ``_root_.MainSecurity.Fits 2 then
    let wExpr := ty.appFn!.appArg!
    let target := ty.appArg!
    let lctx ← Lean.getLCtx
    for ld in lctx do
      if ld.isImplementationDetail then continue
      let lty ← if ld.type.hasExprMVar then Lean.instantiateMVars ld.type else pure ld.type
      if lty.isAppOf ``LE.le then
        if (← Lean.Elab.Tactic.tryTactic do
          let gs ← g.apply (← Lean.Meta.mkAppOptM ``Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble.fits_64 #[some wExpr, some target, some ld.toExpr])
          Lean.Elab.Tactic.setGoals gs
          Lean.Elab.Tactic.evalTactic (← `(tactic| decide))
          if !(← Lean.Elab.Tactic.getGoals).isEmpty then throwError "unsolved") then return
    for ld in lctx do
      if ld.isImplementationDetail then continue
      let lty ← if ld.type.hasExprMVar then Lean.instantiateMVars ld.type else pure ld.type
      if lty.isAppOfArity ``_root_.MainSecurity.Fits 2 then
        if (← Lean.Elab.Tactic.tryTactic do
          let gs ← g.apply (← Lean.Meta.mkAppOptM ``Computational.Proofs.WordRAM.Compile.MacroWord.Nav.fits_mono #[some wExpr, some target, some lty.appArg!, some ld.toExpr])
          Lean.Elab.Tactic.setGoals gs
          Lean.Elab.Tactic.evalTactic (← `(tactic| pm_omega))
          if !(← Lean.Elab.Tactic.getGoals).isEmpty then throwError "unsolved") then return
    for ld in lctx do
      if ld.isImplementationDetail then continue
      let lty ← if ld.type.hasExprMVar then Lean.instantiateMVars ld.type else pure ld.type
      if lty.isAppOf ``LE.le then
        if (← Lean.Elab.Tactic.tryTactic do
          let gs ← g.apply (← Lean.Meta.mkAppOptM ``Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble.fits_64 #[some wExpr, some target, some ld.toExpr])
          Lean.Elab.Tactic.setGoals gs
          Lean.Elab.Tactic.evalTactic (← `(tactic| pm_omega))
          if !(← Lean.Elab.Tactic.getGoals).isEmpty then throwError "unsolved") then return
  Lean.Elab.Tactic.evalTactic (← `(tactic| pm_omega))

local syntax (name := pmCsymFitsTac) "pm_csym_fits" : tactic

@[local tactic pmCsymFitsTac]
private meta def elabPmCsymFits : Lean.Elab.Tactic.Tactic
  | `(tactic| pm_csym_fits) => pmCsymFitsCore
  | _ => Lean.Elab.throwUnsupportedSyntax

local macro "pm_csym_safe" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    csym_eval [$ls,*]
    try (repeat' with_reducible refine And.intro ?_ ?_)
    all_goals try pm_csym_fits))

local macro "pm_csym_touch" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    csym_eval [$ls,*]
    try (repeat' with_reducible refine And.intro ?_ ?_)
    all_goals try (first | exact True.intro | with_reducible rfl | with_reducible assumption | pm_omega)))

local macro "pm_upd_fast" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| (
    try simp (discharger := csym_dec) only [Function.update_self,
      Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble.upd_add_ne,
      Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble.upd_add_ne0] $(loc)?
    try simp (discharger := pm_omega) only [Function.update_self, Function.update_of_ne] $(loc)?))

local macro "pm_csym_step" la:term:max hb:term:max "[" ds:Lean.Parser.Tactic.simpLemma,* "]"
    "[" ls:Lean.Parser.Tactic.simpLemma,* "]" " => " c1:ident hq:ident hr:ident hm:ident : tactic =>
  `(tactic| refine Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble.detTAt_csym $la $hb (by (try dsimp only [$ds,*]); csym_run)
      (by pm_csym_safe [$ls,*]) (by pm_csym_touch [$ls,*]) (fun $c1 $hq $hr $hm => ?_))
local macro "pm_csym_step" la:term:max hb:term:max "[" ls:Lean.Parser.Tactic.simpLemma,* "]"
    " => " c1:ident hq:ident hr:ident hm:ident : tactic =>
  `(tactic| refine Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble.detTAt_csym $la $hb (by csym_run)
      (by pm_csym_safe [$ls,*]) (by pm_csym_touch [$ls,*]) (fun $c1 $hq $hr $hm => ?_))
local macro "pm_csym_step_ns" la:term:max hb:term:max "[" ds:Lean.Parser.Tactic.simpLemma,* "]"
    "[" ls:Lean.Parser.Tactic.simpLemma,* "]" " => " c1:ident hq:ident hr:ident hm:ident : tactic =>
  `(tactic| refine Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble.detTAt_csym_ns $la $hb (by (try dsimp only [$ds,*]); csym_run)
      (by pm_csym_safe [$ls,*]) (by pm_csym_touch [$ls,*]) (fun $c1 $hq $hr $hm => ?_))
local macro "pm_csym_step_ns" la:term:max hb:term:max "[" ls:Lean.Parser.Tactic.simpLemma,* "]"
    " => " c1:ident hq:ident hr:ident hm:ident : tactic =>
  `(tactic| refine Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble.detTAt_csym_ns $la $hb (by csym_run)
      (by pm_csym_safe [$ls,*]) (by pm_csym_touch [$ls,*]) (fun $c1 $hq $hr $hm => ?_))
local macro "pm_csym_end" hb:term:max "[" ds:Lean.Parser.Tactic.simpLemma,* "]"
    "[" ls:Lean.Parser.Tactic.simpLemma,* "]" " => " c1:ident hq:ident hr:ident hm:ident : tactic =>
  `(tactic| refine Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble.detTAt_csym_end $hb (by (try dsimp only [$ds,*]); csym_run)
      (by pm_csym_safe [$ls,*]) (by pm_csym_touch [$ls,*]) (fun $c1 $hq $hr $hm => ?_))
local macro "pm_csym_end" hb:term:max "[" ls:Lean.Parser.Tactic.simpLemma,* "]"
    " => " c1:ident hq:ident hr:ident hm:ident : tactic =>
  `(tactic| refine Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble.detTAt_csym_end $hb (by csym_run)
      (by pm_csym_safe [$ls,*]) (by pm_csym_touch [$ls,*]) (fun $c1 $hq $hr $hm => ?_))
local macro "pm_csym_end_ns" hb:term:max "[" ds:Lean.Parser.Tactic.simpLemma,* "]"
    "[" ls:Lean.Parser.Tactic.simpLemma,* "]" " => " c1:ident hq:ident hr:ident hm:ident : tactic =>
  `(tactic| refine Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble.detTAt_csym_ns_end $hb (by (try dsimp only [$ds,*]); csym_run)
      (by pm_csym_safe [$ls,*]) (by pm_csym_touch [$ls,*]) (fun $c1 $hq $hr $hm => ?_))
local macro "pm_csym_end_ns" hb:term:max "[" ls:Lean.Parser.Tactic.simpLemma,* "]"
    " => " c1:ident hq:ident hr:ident hm:ident : tactic =>
  `(tactic| refine Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble.detTAt_csym_ns_end $hb (by csym_run)
      (by pm_csym_safe [$ls,*]) (by pm_csym_touch [$ls,*]) (fun $c1 $hq $hr $hm => ?_))


open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond
  Fits wordsFor unpackWords natToBits instBitCodecList)
open _root_.ReductionDsl (partyToBool hdrT hdrOfV e2eRecordExtras e2eEncodeSessionRecord ghostStIo)
open CryptoGames (Party)
open CryptoGames.LibsignalSession (PublicKey IdentityKey PrivateKey KeyPair ChainKey
  MessageKeyGenerator SenderChain ReceiverChain SessionState GhostState)
open CryptoGames.HMAC (keyToBytes32)
open CryptoVerification.E2E (Bytes EpochGhost lenField bytesField uint32Field msgField
  uint64FieldX int32FieldX optUint32FieldX encPendingPreKeyX encPendingKyberX encChainKey
  encMessageKey encSenderChain encReceiverChain encStateUnderExtras encodeRecordUnderExtras
  binStateOfUnderExtras kyberKey u8Vec ofU8 fitVec)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll execs_queries)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallP)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs)
open Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4 (DetBT4)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (TouchedBelow InstrTouchedBelow
  InstrsTouchedBelow execs_touchedBelow)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (and_two_pow_sub_one
  and_two_pow_sub_one_lt)
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (sb rdVal rdVal_lt rdVal_sb
  unpackWords_eq_iff_sb testBit_false_of_lt_pow)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2
  u3 u4 u5 rdCode copyLoop CopyInv rd_det Keep)
open Computational.Proofs.WordRAM.Compile.Templates.BlobCopy (fl fl_nil fl_cons fl_append
  fl_length fl_take encode_eq_fl enc8_length)
open Computational.Proofs.WordRAM.Compile.Templates.BytesOps (sb_blob_fl gD_app_l gD_app_r)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (div_lt_wordsFor encode_bv_length)
open Computational.Proofs.WordRAM.Compile.Templates.Varint (vbyte vbyte_succ vbyte_lt frame_lt
  frame_testBit_zero frame_testBit_succ)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (fits_64 DetTAt DetTB
  detTAt_intro detTAt_done detTAt_mono detTAt_reidx detTAt_step detTAt_ite_cases
  detTAt_ite_true_seq detTAt_ite_false_seq detTAt_loop_done detTAt_loop_step csym_reg_keep
  detT_csym_ns_mk sTB sTBe sT sTe)
open Computational.Proofs.WordRAM.Compile.InlineGhostState (encodeList_eq_flatMap
  encode_privateKey_keyToBytesVec32 copyLoop_detBT4)
open Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecord (leb lebLen leb_lt128
  leb_ge128 lebLen_pos lebLen_step lebLen_u32 lebLen_u64 lebLen_mod64 sext32 sext32_lt u32Fld
  u32FldLen i32Fld i32FldLen lenFld bytesFld u32Fld_length i32Fld_length lenFld_length
  u32FldLen_le_6 i32FldLen_le_11 uint32Field_eq int32FieldX_eq optUint32FieldX_eq lenField_eq
  bytesField_eq msgField_some_eq sRem recCapBytes AppendSt17 st17Regs appendSt17_tr_mem
  appendSt17_tr appendSt17_csym RecOutSt recOutSt_goto recOutSt_tr recOutSt_csym
  csym_regs_keep csym_keep csym_keep11_ne csym_keep11_excl esr_for_det KeepScr1 KeepScrAll
  recOut_bits_le ldScr stScr constByte const32 const256 maskMod64XACode maskMod64XACode_length
  sext32XACode lebLenCode lebLenCode_length u32FldLenCode emitField17Code emitField17Code_length
  emitField32Code rdKCode rdKCode_length emitField17_detT
  emitField32_detT rdK_detT lebLen_detT u32FldLen_detT sext32XA_detT emitCByteWriteArm
  emitCByteReg emitCRaw32Loop emitCRaw32 emitCFramedPrep emitCFramedBytes emitCPadBody
  emitCPadLoop emitCPad copyRaw256Loop copyRaw256Code natMask16 loadNatMask16 copyNatPre
  copyNatFastLoop copyNatTailProbe copyNatTailLoop copyNatCode sp_app sp_constByte sp_rdK
  sp_u32FldLen sp_sext32XA sp_lebLen sp_emitCByteReg)
open Computational.Proofs.WordRAM.Compile.AutoCodec.Micro (iteCode iteCode_length loopParts)

/-! ## 1. Arithmetic, LEB128 byte indexing, and scratch/constant `DetB` helpers -/

local notation "RIs" => List (RAMInstr numRegs)

private theorem ks1_trans {hp : Nat} {c0 c1 c2 : RAMCfg numRegs}
    (h1 : KeepScr1 hp c0 c1) (h2 : KeepScr1 hp c1 c2) : KeepScr1 hp c0 c2 :=
  fun s hs1 hs16 => (h2 s hs1 hs16).trans (h1 s hs1 hs16)

private theorem ks1_mem {hp : Nat} {c1 c2 : RAMCfg numRegs}
    (hm : c2.data.mem = c1.data.mem) : KeepScr1 hp c1 c2 :=
  fun s _ _ => congrFun hm (hp + s)

private theorem ksA_trans {hp : Nat} {c0 c1 c2 : RAMCfg numRegs}
    (h1 : KeepScrAll hp c0 c1) (h2 : KeepScrAll hp c1 c2) : KeepScrAll hp c0 c2 :=
  fun s hs16 => (h2 s hs16).trans (h1 s hs16)

private theorem ksA_mem {hp : Nat} {c1 c2 : RAMCfg numRegs}
    (hm : c2.data.mem = c1.data.mem) : KeepScrAll hp c1 c2 :=
  fun s _ => congrFun hm (hp + s)

private theorem st17_lt11 {i : Fin numRegs} (hi : i ∈ st17Regs) : i.val < 11 := by
  simp only [st17Regs, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem appendSt17_keep {w fp hp q0 : Nat} {m0 : Nat → Nat} {out : List Bool}
    {c c' : RAMCfg numRegs} (hA : AppendSt17 w fp hp m0 q0 out c)
    (hq : c'.queries = c.queries) (hm : c'.data.mem = c.data.mem) (hK : Keep c c') :
    AppendSt17 w fp hp m0 q0 out c' :=
  appendSt17_tr hA hq hm fun i hi => hK i (st17_lt11 hi)

private theorem recOutSt_keep1 {w fp hp q0 : Nat} {m0 : Nat → Nat} {isB : Bool}
    {xs : List (BitVec 8)} {r : Fin numRegs} {c c' : RAMCfg numRegs}
    (hR : RecOutSt w fp hp m0 q0 isB xs c) (hq : c'.queries = c.queries)
    (hm : c'.data.mem = c.data.mem) (hr : r ∉ st17Regs := by decide)
    (hK : ∀ i : Fin numRegs, i.val < 11 → i ≠ r → c'.data.regs i = c.data.regs i) :
    RecOutSt w fp hp m0 q0 isB xs c' :=
  recOutSt_tr hR hq hm fun i hi => hK i (st17_lt11 hi) fun h => hr (h ▸ hi)

section Helpers

theorem leb_getElem_toNat :
    ∀ (n j : Nat) (hj : j < (leb n).length), ((leb n)[j]'hj).toNat = vbyte n j := fun n => by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro j hj; by_cases hlt : n < 128
    · have hl := leb_lt128 hlt; simp only [hl, List.length_singleton] at hj
      obtain rfl : j = 0 := by pm_omega
      simp only [hl, List.getElem_cons_zero, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by pm_omega : n < 256), vbyte, Nat.pow_zero, Nat.div_one,
        Nat.zero_add, Nat.pow_one, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]; pm_omega
    · have hl := leb_ge128 (by pm_omega : 128 ≤ n); rcases j with _ | j'
      · simp only [hl, List.getElem_cons_zero, BitVec.toNat_ofNat, vbyte, Nat.pow_zero,
          Nat.div_one, Nat.zero_add, Nat.pow_one]
        have := Nat.mod_lt n (by decide : 0 < 128)
        rw [Nat.mod_eq_of_lt (by pm_omega : n % 128 + 128 < 256)]; pm_omega
      · simp only [hl, List.length_cons] at hj; simp only [hl, List.getElem_cons_succ]
        rw [ih (n / 128) (Nat.div_lt_self (by pm_omega) (by decide)) j' (by pm_omega), vbyte_succ]

theorem leb_take_step {n j : Nat} (hj : j < lebLen n) :
    (leb n).take (j + 1) = (leb n).take j ++ [BitVec.ofNat 8 (vbyte n j)] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some]; congr 2
  apply BitVec.eq_of_toNat_eq
  rw [leb_getElem_toNat n j hj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (vbyte_lt n j)]

theorem leb_div_pos : ∀ (j n : Nat), j + 1 < lebLen n → 1 ≤ n / 128 ^ (j + 1) := by
  have haux : ∀ (k m : Nat), 1 ≤ k → m < 128 ^ k → lebLen m ≤ k := fun k => by
    induction k with
    | zero => intro _ hk _; pm_omega
    | succ k ih =>
      intro m _ hm; by_cases h1 : m < 128
      · unfold lebLen; rw [leb_lt128 h1]; simp
      · rw [lebLen_step (by pm_omega)]; rcases k with _ | k'
        · simp at hm; pm_omega
        · have := ih (m / 128) (by pm_omega) (by rw [Nat.pow_succ'] at hm; pm_omega); pm_omega
  intro j n hj; by_contra h0
  have hd := Nat.div_add_mod n (128 ^ (j + 1))
  have hm := Nat.mod_lt n (show 0 < 128 ^ (j + 1) by positivity)
  rw [Nat.eq_zero_of_not_pos h0, Nat.mul_zero, Nat.zero_add] at hd
  have := haux (j + 1) n (by pm_omega) (by pm_omega); pm_omega

theorem leb_div_end (n : Nat) : n / 128 ^ lebLen n = 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : n < 128
    · rw [show lebLen n = 1 by unfold lebLen; rw [leb_lt128 hlt]; rfl, Nat.pow_one]
      exact Nat.div_eq_of_lt hlt
    · rw [lebLen_step (by pm_omega), Nat.pow_succ', ← Nat.div_div_eq_div_mul]
      exact ih (n / 128) (Nat.div_lt_self (by pm_omega) (by decide))

theorem recOut_fits_step {w hp : Nat} (hw : 64 ≤ w) (hfh : Fits w (hp + 108020))
    (isB : Bool) (xs : List (BitVec 8)) (k : Nat) (hk : k ≤ 9) :
    Fits w ((isB :: fl (xs.take recCapBytes)).length + k) ∧
      Fits w (hp + 17 + (isB :: fl (xs.take recCapBytes)).length / w + 1) := by
  have hlen := recOut_bits_le isB xs
  have hdiv : (isB :: fl (xs.take recCapBytes)).length / w ≤ 6912001 / 64 :=
    le_trans (Nat.div_le_div_right hlen) (Nat.div_le_div_left hw (by decide))
  exact ⟨fits_64 hw (by pm_omega), fits_mono hfh (by pm_omega)⟩

theorem take_append_one_of_lt {α : Type} (xs : List α) (x : α) {C : Nat} (h : xs.length < C) :
    (xs ++ [x]).take C = xs.take C ++ [x] := by
  rw [List.take_of_length_le (by simp; pm_omega), List.take_of_length_le (by pm_omega)]

theorem take_append_of_ge {α : Type} (xs ys : List α) {C : Nat} (h : C ≤ xs.length) :
    (xs ++ ys).take C = xs.take C := List.take_append_of_le_length h

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

theorem ldScr_detT (o s B0 : Nat) (d : Fin numRegs) (hb : BlockAt p o (ldScr s d))
    (hp : Nat) (hw : 64 ≤ w) (hs : s ≤ 15) (hd : d ≠ u5)
    (hfh : Fits w (hp + 15)) (hB : hp + 15 < B0) :
    DetB (spec := spec) w M p o 3 (fun c => c.data.regs regHp = hp) (execs (ldScr s d))
      (fun c c' => (c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs d = c.data.mem (hp + s) ∧
        ∀ i : Fin numRegs, i ≠ d → i ≠ u5 → c'.data.regs i = c.data.regs i) ∧
        TouchedBelow B0 c c') 3 := by
  suffices h : DetBT4 (spec := spec) w M p o (ldScr s d) 15 (fun c => c.data.regs regHp = hp)
      (execs (ldScr s d)) (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs d = c.data.mem (hp + s) ∧
        ∀ i : Fin numRegs, i ≠ d → i ≠ u5 → c'.data.regs i = c.data.regs i) 3 (fun _ => B0) from h.det
  ram_symexec using hb [ldScr]; simp [hc]

theorem stScr_detT (o s B0 : Nat) (src : Fin numRegs) (hb : BlockAt p o (stScr s src))
    (hp : Nat) (hw : 64 ≤ w) (hs : s ≤ 15) (hsrc : src ≠ u5)
    (hfh : Fits w (hp + 15)) (hB : hp + 15 < B0) :
    DetB (spec := spec) w M p o 3 (fun c => c.data.regs regHp = hp) (execs (stScr s src))
      (fun c c' => (c'.queries = c.queries ∧
        c'.data.mem = Function.update c.data.mem (hp + s) (c.data.regs src) ∧
        ∀ i : Fin numRegs, i ≠ u5 → c'.data.regs i = c.data.regs i) ∧
        TouchedBelow B0 c c') 3 := by
  suffices h : DetBT4 (spec := spec) w M p o (stScr s src) 15 (fun c => c.data.regs regHp = hp)
      (execs (stScr s src)) (fun c c' => c'.queries = c.queries ∧
        c'.data.mem = Function.update c.data.mem (hp + s) (c.data.regs src) ∧
        ∀ i : Fin numRegs, i ≠ u5 → c'.data.regs i = c.data.regs i) 3 (fun _ => B0) from h.det
  ram_symexec using hb [stScr]; simp [hc]

theorem constByte_detT (o B0 : Nat) (d : Fin numRegs) (b : BitVec 8)
    (hb : BlockAt p o (constByte d b)) (hw : 64 ≤ w) (hd : d ≠ u5) :
    DetB (spec := spec) w M p o 5 (fun _ => True) (execs (constByte d b))
      (fun c c' => (c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧ c'.data.regs d = b.toNat ∧
        ∀ i : Fin numRegs, i ≠ d → i ≠ u5 → c'.data.regs i = c.data.regs i) ∧
        TouchedBelow B0 c c') 5 := by
  have hlt := b.isLt; have hsh : (b.toNat / 16) <<< 4 = (b.toNat / 16) * 16 := Nat.shiftLeft_eq _ _
  suffices h : DetBT4 (spec := spec) w M p o (constByte d b) 15 (fun _ => True)
      (execs (constByte d b)) (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs d = b.toNat ∧
        ∀ i : Fin numRegs, i ≠ d → i ≠ u5 → c'.data.regs i = c.data.regs i) 5 (fun _ => B0) from h.det
  ram_symexec using hb [constByte]

theorem maskMod64XA_detT (o B0 : Nat) (hb : BlockAt p o maskMod64XACode) (hw : 64 ≤ w) :
    DetB (spec := spec) w M p o 9 (fun _ => True) (execs maskMod64XACode)
      (fun c c' => (c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs xA = c.data.regs xA % 2 ^ 64 ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c'.data.regs i = c.data.regs i) ∧
        TouchedBelow B0 c c') 9 := by
  have hm : (1 : Nat) <<< 63 + ((1 : Nat) <<< 63 - 1) = 2 ^ 64 - 1 := by decide
  exact detT_csym_ns_mk hb (by dsimp only [maskMod64XACode]; csym_run)
    (fun _ _ => by pm_csym_safe []; exact fits_64 hw (lt_of_le_of_lt Nat.and_le_right (by rw [hm]; decide)))
    (fun _ _ => by pm_csym_touch [])
    fun c _ c' hq hr hmem => ⟨hq, hmem, by csym_reg hr [hm, and_two_pow_sub_one], csym_keep11_ne hr xA⟩

end Helpers

/-! ## 2. `DetB` specs for clamped `RecOutSt` emitters -/

section ClampedEmitterSpecs

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

private theorem rdVal_eq_of_sb {w a S k g : Nat} {mem : Nat → Nat} (hw0 : 0 < w) (hk : k ≤ w)
    (hg : g < 2 ^ k) (hbits : ∀ t, t < k → sb w mem a (S + t) = g.testBit t) :
    rdVal w (mem (a + S / w)) (mem (a + S / w + 1)) (S % w) k = g := by
  apply Nat.eq_of_testBit_eq; intro t; by_cases ht : t < k
  · rw [rdVal_sb hw0 mem a S k t hk ht, hbits t ht]
  · rw [testBit_false_of_lt_pow (rdVal_lt _ _ _ k hk) (by pm_omega), testBit_false_of_lt_pow hg (by pm_omega)]

theorem emitCByteReg_detT (o B0 : Nat) (hb : BlockAt p o (emitCByteReg o))
    (fp hp : Nat) (m0 : Nat → Nat) (q0 : Nat) (isB : Bool) (xs : List (BitVec 8)) (b : BitVec 8)
    (hw : 64 ≤ w) (hfh : Fits w (hp + 108020)) (hB : hp + 108020 < B0) :
    ∃ g, DetB (spec := spec) w M p o 25
      (fun c => RecOutSt w fp hp m0 q0 isB xs c ∧ c.data.regs xE = b.toNat) g
      (fun c c' => (RecOutSt w fp hp m0 q0 isB (xs ++ [b]) c' ∧ KeepScr1 hp c c' ∧
        c'.data.regs xA = c.data.regs xA ∧ c'.data.regs xS = c.data.regs xS ∧
        c'.data.regs xE = b.toNat ∧ c'.data.regs xF = c.data.regs xF) ∧
        TouchedBelow B0 c c') 27 := by
  refine detTAt_intro fun c0 ⟨hR0, hxE0⟩ => ?_
  set rem := recCapBytes - xs.length
  have hHp0 : c0.data.regs regHp = hp := hR0.1.2.2.1
  have hrem0 : c0.data.mem hp = rem := by simpa [sRem] using hR0.2
  pm_csym_step_ns 2 hb.left [hHp0, hrem0] => s1 hq1 hr1 hm1
  have hR1 : RecOutSt w fp hp m0 q0 isB xs s1 := recOutSt_csym hR0 hq1 hr1 hm1
  have hA1 := csym_reg_keep hr1 xA; have hS1 := csym_reg_keep hr1 xS
  have hE1 : s1.data.regs xE = b.toNat := (csym_reg_keep hr1 xE).trans hxE0
  have hF1 := csym_reg_keep hr1 xF
  have hu1_1 : s1.data.regs u1 = rem := by csym_reg hr1 [hHp0, hrem0]
  have hbIte : BlockAt p (o + 2) (iteCode (.eq u1 u4) emitCByteWriteArm ([] : RIs) (o + 2)) := hb.right
  refine detTAt_ite_cases (rem = 0) hbIte
    (by simp [condHolds, hu1_1, show s1.data.regs u4 = 0 by csym_reg hr1 []])
    (fun hremZ _ => by
      have hge : recCapBytes ≤ xs.length := by pm_omega
      have hR1g := recOutSt_goto (o + 2 + 21 + 2) hR1
      exact detTAt_done ⟨⟨by simpa [take_append_of_ge xs [b] hge] using hR1g.1,
        by rw [show recCapBytes - (xs ++ [b]).length = recCapBytes - xs.length by simp; pm_omega]
           exact hR1g.2⟩, ks1_mem hm1, hA1, hS1, hE1, hF1⟩)
    (fun hremNZ hbE => by
      have hlt : xs.length < recCapBytes := by pm_omega
      have hrem_le : rem ≤ recCapBytes := Nat.sub_le _ _
      have ⟨hfP, hfd⟩ := recOut_fits_step hw hfh isB xs 9 le_rfl; have hb_lt := b.isLt
      have hdivB : hp + 17 + (isB :: fl (xs.take recCapBytes)).length / w + 1 < B0 := by
        have hlen := recOut_bits_le isB xs
        have := le_trans (Nat.div_le_div_right hlen) (Nat.div_le_div_left hw (by decide)); pm_omega
      have hHp_1 : s1.data.regs regHp = hp := hR1.1.2.2.1
      have hrem_64 : rem < 2 ^ 64 := by dsimp [recCapBytes] at hrem_le; pm_omega
      have hbE' : BlockAt p (o + 3)
          ([.const u4 1, .bin .sub u1 u1 u4, .store regHp u1, .bin .add u3 xE xE, .bin .add u3 u3 u4] ++
            emitField17Code 9) := by simpa [emitCByteWriteArm, Nat.add_assoc] using hbE
      simp only [emitCByteWriteArm, List.length_append, List.length_cons, List.length_nil, emitField17Code_length]
      pm_csym_step 5 hbE'.left [hHp_1, hE1, hu1_1] => s2 hq2 hr2 hm2
      have hm2' : s2.data.mem = Function.update s1.data.mem hp (rem - 1) := by
        rw [hm2]; csym_eval [hHp_1, hu1_1]
      have hApp2 := appendSt17_tr_mem hR1.1 hq2
        (fun x hx => by rw [hm2', Function.update_of_ne (by pm_omega)])
        (fun x hx => by rw [hm2', Function.update_of_ne (by pm_omega)]) (csym_regs_keep hr2)
      exact sTBe (emitField17_detT (spec := spec) (M := M) (o + 3 + 5) 9 B0 hbE'.right fp hp
          (2 * b.toNat + 1) m0 q0 (isB :: fl (xs.take recCapBytes)) (true :: BitCodec.encode b)
          hw (by pm_omega) le_rfl (frame_lt _ hb_lt) (by rw [List.length_cons, enc8_length])
          (fun t ht => by
            cases t with
            | zero => simp
            | succ t' => rw [frame_testBit_succ]; simp only [List.getElem_cons_succ, BitCodec.encode, List.getElem_ofFn]; rfl)
          hfP hfd hdivB) ⟨hApp2, by csym_reg hr2 [hE1]; pm_omega⟩
        (fun _ ⟨hApp', hlow17, hK17⟩ => by
          have hfl : isB :: fl ((xs ++ [b]).take recCapBytes) =
              (isB :: fl (xs.take recCapBytes)) ++ (true :: BitCodec.encode b) := by
            rw [take_append_one_of_lt xs b hlt, fl_append, fl_cons, fl_nil, List.append_nil, List.cons_append]
          exact ⟨⟨by rwa [hfl], (hlow17 (hp + sRem) (by dsimp [sRem]; pm_omega)).trans (by
              rw [hm2']; simp only [sRem, Nat.add_zero, Function.update_self, List.length_append, List.length_singleton]; pm_omega)⟩,
            fun k hk1 hk16 => (hlow17 (hp + k) (by pm_omega)).trans (by
              rw [hm2', Function.update_of_ne (by pm_omega)]; exact congrFun hm1 (hp + k)),
            (hK17 xA (by decide) (by decide)).trans ((csym_reg_keep hr2 xA).trans hA1),
            (hK17 xS (by decide) (by decide)).trans ((csym_reg_keep hr2 xS).trans hS1),
            (hK17 xE (by decide) (by decide)).trans ((csym_reg_keep hr2 xE).trans hE1),
            (hK17 xF (by decide) (by decide)).trans ((csym_reg_keep hr2 xF).trans hF1)⟩)
        (by pm_omega) rfl (by pm_omega))
    rfl (by simp [emitCByteWriteArm]) (by pm_omega)

theorem emitCFld_ite_detT {o lE l T B0 : Nat} {armE : RIs}
    (hb : BlockAt p o (([.const u1 0] : RIs) ++ iteCode (.eq xA u1) armE ([] : RIs) (o + 1)))
    (hlE : armE.length = lE) (hl : lE + 3 = l) (hT3 : 3 ≤ T)
    (fp hp u : Nat) (m0 : Nat → Nat) (q0 : Nat) (isB : Bool) (xs fld : List (BitVec 8))
    (hw : 64 ≤ w) (h0 : u = 0 → fld = [])
    (hnz : u ≠ 0 → BlockAt p (o + 2) armE →
      ∃ gE, DetB (spec := spec) w M p (o + 2) lE
        (fun c => RecOutSt w fp hp m0 q0 isB xs c ∧ c.data.regs xA = u) gE
        (fun c c' => (RecOutSt w fp hp m0 q0 isB (xs ++ fld) c' ∧ KeepScr1 hp c c' ∧
          c'.data.regs xS = c.data.regs xS) ∧ TouchedBelow B0 c c') (T - 3)) :
    ∃ g, DetB (spec := spec) w M p o l
      (fun c => RecOutSt w fp hp m0 q0 isB xs c ∧ c.data.regs xA = u) g
      (fun c c' => (RecOutSt w fp hp m0 q0 isB (xs ++ fld) c' ∧ KeepScr1 hp c c' ∧
        c'.data.regs xS = c.data.regs xS) ∧ TouchedBelow B0 c c') T := by
  refine detTAt_intro fun c0 ⟨hR0, hxA0⟩ => ?_
  pm_csym_step_ns 1 hb.left [] => c1 hq1 hr1 hm1
  have hR1 := recOutSt_csym hR0 hq1 hr1 hm1
  have hxA1 : c1.data.regs xA = u := (csym_reg_keep hr1 xA).trans hxA0
  have hbI : BlockAt p (o + 1) (iteCode (.eq xA u1) armE ([] : RIs) (o + 1)) := hb.right
  refine detTAt_ite_cases (u = 0) hbI
    (by simp [condHolds, hxA1, show c1.data.regs u1 = 0 by csym_reg hr1 []])
    (fun hu0 _ => detTAt_done ⟨by simpa [h0 hu0] using recOutSt_goto _ hR1, ks1_mem hm1, csym_reg_keep hr1 xS⟩)
    (fun hu0 hbE => sTBe (hnz hu0 (by simpa only [Nat.add_assoc] using hbE)) ⟨hR1, hxA1⟩
      (fun _ ⟨hR', hscr', hS'⟩ => ⟨hR', ks1_trans (ks1_mem hm1) hscr', hS'.trans (csym_reg_keep hr1 xS)⟩)
      (by pm_omega) hlE.symm (by pm_omega))
    rfl (by simp [hlE]; pm_omega) (by pm_omega)

private theorem getElem_idx_eq {α : Type} (xs : List α) {i j : Nat} (h : i = j)
    (hi : i < xs.length) : xs[i]'hi = xs[j]'(h ▸ hi) := by subst h; rfl

theorem flatMap_enc8_length : ∀ bs : List (BitVec 8), (bs.flatMap BitCodec.encode).length = 8 * bs.length
  | [] => rfl
  | b :: bs => by rw [List.flatMap_cons, List.length_append, enc8_length, flatMap_enc8_length bs, List.length_cons]; pm_omega

theorem flatMap_enc8_getElem :
    ∀ (bs : List (BitVec 8)) (j t : Nat) (hj : j < bs.length) (ht : t < 8),
      (bs.flatMap BitCodec.encode)[8 * j + t]'(by rw [flatMap_enc8_length]; pm_omega) = (bs[j]'hj).toNat.testBit t
  | [], _, _, hj, _ => by simp at hj
  | b :: _, 0, t, _, ht => by
    simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
    rw [List.getElem_append_left (by rw [enc8_length]; exact ht)]; simp only [BitCodec.encode, List.getElem_ofFn]; rfl
  | b :: bs, j + 1, t, hj, ht => by
    have h8 := enc8_length b; simp only [List.flatMap_cons, List.getElem_cons_succ]
    rw [List.getElem_append_right (by pm_omega),
      getElem_idx_eq _ (show 8 * (j + 1) + t - (BitCodec.encode b).length = 8 * j + t by pm_omega)
        (by rw [flatMap_enc8_length]; simp only [List.length_cons] at hj; pm_omega)]
    exact flatMap_enc8_getElem bs j t (by simp only [List.length_cons] at hj; pm_omega) ht

theorem emitCRaw32_detT (o B0 : Nat) (hb : BlockAt p o (emitCRaw32 o))
    (fp hp a S0 : Nat) (bs32 : List (BitVec 8)) (m0 : Nat → Nat) (q0 : Nat) (isB : Bool)
    (xs : List (BitVec 8)) (hw : 64 ≤ w) (hlen32 : bs32.length = 32)
    (ha_lt : ∀ i, i < S0 + 256 → a + i / w < hp)
    (hbs : ∀ i (hi : i < 256), sb w m0 a (S0 + i) = (bs32.flatMap BitCodec.encode)[i]'(by rw [flatMap_enc8_length, hlen32]; pm_omega))
    (hfS : Fits w (S0 + 256)) (hfh : Fits w (hp + 108020)) (hB : hp + 108020 < B0) :
    ∃ g, DetB (spec := spec) w M p o 65
      (fun c => RecOutSt w fp hp m0 q0 isB xs c ∧ c.data.regs xA = a ∧ c.data.regs xS = S0) g
      (fun c c' => (RecOutSt w fp hp m0 q0 isB (xs ++ bs32) c' ∧ KeepScr1 hp c c' ∧
        c'.data.regs xA = a ∧ c'.data.regs xS = S0 + 256) ∧ TouchedBelow B0 c c') 2000 := by
  have hw0 : 0 < w := by pm_omega
  refine detTAt_intro fun c0 ⟨hR0, hxA0, hxS0⟩ => ?_
  let Inv (k : Nat) (c : RAMCfg numRegs) : Prop :=
    k ≤ 32 ∧ RecOutSt w fp hp m0 q0 isB (xs ++ bs32.take (32 - k)) c ∧ KeepScr1 hp c0 c ∧
    c.data.regs xA = a ∧ c.data.regs xS = S0 + 8 * (32 - k) ∧ c.data.regs xF = k ∧ c.data.regs u4 = 0
  pm_csym_step_ns 5 hb.left [const32] [] => cInit hqI hrI hmI
  obtain ⟨hbr, hbB, hjmp⟩ := loopParts 58 (by simpa [const32] using hb.right : BlockAt p (o + 5) (emitCRaw32Loop (o + 5))) rfl
  have hLoop := esr_for_det (spec := spec) (M := M) (w := w) (tB := 60) B0 hbr hjmp Inv (fun _ _ _ h => h)
    (fun _ ⟨_, _, _, _, _, hxF, hu4⟩ => by simp [condHolds, hxF, hu4])
    (fun _ _ ⟨_, _, _, _, _, hxF, hu4⟩ => by simp [condHolds, hxF, hu4]) fun k c ⟨hk, hR, hscr, hxA, hxS, hxF, _⟩ => by
      set j := 32 - (k + 1); set S := S0 + 8 * j; have hj_lt : j < bs32.length := by pm_omega
      refine sT (rdK_detT (spec := spec) (M := M) (o + 6) 8 1 B0 hbB.left.left.left a S hw
          (by decide) (by decide) (by decide) (fits_mono hfh (by have := ha_lt S (by pm_omega); pm_omega))
          (fits_mono hfS (by pm_omega)) (by have := ha_lt S (by pm_omega); pm_omega))
        ⟨hR.1.2.2.2.1, hR.1.2.2.2.2.1, hxA, hxS⟩ (fun c1 ⟨hq1, hm1, hK1, hu3_1⟩ => ?_) rfl (by pm_omega) (by pm_omega)
      have hrd := rdVal_eq_of_sb (a := a) (S := S) (k := 8) (g := (bs32[j]'hj_lt).toNat) (mem := c.data.mem) hw0 (by pm_omega) (bs32[j]'hj_lt).isLt fun t ht => by
        rw [show sb w c.data.mem a (S + t) = sb w m0 a (S + t) by unfold sb; rw [hR.1.2.2.2.2.2.2.2.2.1 _ (ha_lt (S + t) (by pm_omega))],
          show S + t = S0 + (8 * j + t) by pm_omega, hbs (8 * j + t) (by pm_omega), flatMap_enc8_getElem bs32 j t hj_lt ht]
      have hR1 : RecOutSt w fp hp m0 q0 isB (xs ++ bs32.take j) c1 :=
        ⟨appendSt17_keep hR.1 hq1 hm1 hK1, (congrFun hm1 (hp + sRem)).trans hR.2⟩
      pm_csym_step_ns 1 (by simpa using hbB.left.left.right : BlockAt p (o + 33) [.copy xE u3]) [] => c1e hq1e hr1e hm1e
      refine sTB (emitCByteReg_detT (spec := spec) (M := M) (o + 34) B0 hbB.left.right fp hp m0 q0 isB
          (xs ++ bs32.take j) (bs32[j]'hj_lt) hw hfh hB)
        ⟨recOutSt_csym hR1 hq1e hr1e hm1e, by csym_reg hr1e [hu3_1, hrd]⟩
        (fun c2 ⟨hR2, hscr2, hA2, hS2, _, hF2⟩ => ?_) (by pm_omega) (by pm_omega) (by pm_omega)
      have hS2' : c2.data.regs xS = S := hS2.trans ((csym_reg_keep hr1e xS).trans ((hK1 xS (by decide)).trans hxS))
      have hF2' : c2.data.regs xF = k + 1 := hF2.trans ((csym_reg_keep hr1e xF).trans ((hK1 xF (by decide)).trans hxF))
      have hA2' : c2.data.regs xA = a := hA2.trans ((csym_reg_keep hr1e xA).trans ((hK1 xA (by decide)).trans hxA))
      have hfS8 : Fits w (S + 8) := fits_mono hfS (by pm_omega)
      pm_csym_end_ns (by simpa using hbB.right : BlockAt p (o + 59) ([.const u4 8, .bin .add xS xS u4, .const u4 1, .bin .sub xF xF u4, .const u4 0] : RIs))
        [hS2', hF2'] => c3 hq3 hr3 hm3
      have htk : xs ++ bs32.take (32 - k) = (xs ++ bs32.take j) ++ [bs32[j]'hj_lt] := by
        rw [show 32 - k = j + 1 by pm_omega, List.take_add_one, List.getElem?_eq_getElem hj_lt, Option.toList_some, List.append_assoc]
      exact ⟨by pm_omega, by rw [htk]; exact recOutSt_csym hR2 hq3 hr3 hm3,
        ks1_trans (ks1_trans hscr (ks1_mem (hm1e.trans hm1))) (ks1_trans hscr2 (ks1_mem hm3)),
        (csym_reg_keep hr3 xA).trans hA2', by csym_reg hr3 [hS2']; pm_omega,
        by csym_reg hr3 [hF2']; pm_omega, by csym_reg hr3 []⟩
  exact detTAt_mono (hLoop 32 cInit ⟨le_rfl, by simpa using recOutSt_csym hR0 hqI hrI hmI, ks1_mem hmI,
      (csym_reg_keep hrI xA).trans hxA0, by rw [csym_reg_keep hrI xS, hxS0]; pm_omega,
      by csym_reg hrI [], by csym_reg hrI []⟩)
    (fun _ ⟨_, hR, hscr, hxA, hxS, _⟩ => ⟨by simpa [List.take_of_length_le (by pm_omega : bs32.length ≤ 32)] using hR, hscr, hxA, hxS⟩)
    rfl (by pm_omega) le_rfl

private theorem take_append_min (xs bs : List (BitVec 8)) (C : Nat) :
    (xs ++ bs).take C = xs.take C ++ bs.take (min (C - xs.length) bs.length) := by
  rw [List.take_append]; congr 1; exact List.take_eq_take_min

private theorem fl_getElem_take (bs : List (BitVec 8)) (N t : Nat) (hN : N ≤ bs.length) (ht : t < 9 * N) :
    (fl (bs.take N))[t]'(by rw [fl_length, List.length_take, Nat.min_eq_left hN]; exact ht) =
      (fl bs)[t]'(by rw [fl_length]; pm_omega) := by
  simp only [fl_take bs N]; exact List.getElem_take

private theorem emitCFramedBytes_post (fp hp a S0 : Nat) (bs : List (BitVec 8))
    (m0 : Nat → Nat) (q0 : Nat) (isB : Bool) (xs : List (BitVec 8)) (c0 c' : RAMCfg numRegs)
    (ha_lt : ∀ i, i < S0 + 9 * bs.length → a + i / w < hp)
    (hbs : ∀ i (hi : i < 9 * bs.length), sb w m0 a (S0 + i) = (fl bs)[i]'(by rw [fl_length]; exact hi))
    (hFp0 : c0.data.regs regFp = fp) (hHp0 : c0.data.regs regHp = hp)
    (hlow0 : ∀ x, x < hp → c0.data.mem x = m0 x)
    (hbits0 : ∀ i (hi : i < (isB :: fl (xs.take recCapBytes)).length),
      sb w c0.data.mem (hp + 17) i = (isB :: fl (xs.take recCapBytes))[i]'hi)
    (hCI' : CopyInv w a (hp + 17) S0 (isB :: fl (xs.take recCapBytes)).length
      (min (recCapBytes - xs.length) bs.length)
      (Function.update c0.data.mem hp ((recCapBytes - xs.length) - min (recCapBytes - xs.length) bs.length))
      (Function.update c0.data.regs xE (S0 + 9 * min (recCapBytes - xs.length) bs.length)) q0 0 c') :
    RecOutSt w fp hp m0 q0 isB (xs ++ bs) c' ∧ KeepScr1 hp c0 c' ∧ c'.data.regs xA = a := by
  set rem := recCapBytes - xs.length; set N := min rem bs.length
  have hN_le_bs : N ≤ bs.length := Nat.min_le_right _ _
  have hN_diff : N = rem - (recCapBytes - (xs ++ bs).length) := by simp only [N, rem, List.length_append]; pm_omega
  set P0 := (isB :: fl (xs.take recCapBytes)).length
  set m1 := Function.update c0.data.mem hp (rem - N)
  set rs1 := Function.update c0.data.regs xE (S0 + 9 * N)
  obtain ⟨_, hq1, hW1, hM1, hA1, hD1, _, hB1, _, hP1, hrs1, hlow1, hpre1, hcopy1, hinv1⟩ := hCI'
  simp only [Nat.sub_zero] at hP1 hcopy1 hinv1
  have hfl_all : isB :: fl ((xs ++ bs).take recCapBytes) = (isB :: fl (xs.take recCapBytes)) ++ fl (bs.take N) := by
    rw [take_append_min xs bs recCapBytes, fl_append, List.cons_append]
  have hflN_len : (fl (bs.take N)).length = 9 * N := by rw [fl_length, List.length_take, Nat.min_eq_left hN_le_bs]
  have hout_len : (isB :: fl ((xs ++ bs).take recCapBytes)).length = P0 + 9 * N := by
    rw [hfl_all, List.length_append, hflN_len]
  refine ⟨⟨⟨hq1,
    by rw [hrs1 regFp (by decide) (by decide) (by decide)]; dsimp only [rs1]; rw [Function.update_of_ne (by decide)]; exact hFp0,
    by rw [hrs1 regHp (by decide) (by decide) (by decide)]; dsimp only [rs1]; rw [Function.update_of_ne (by decide)]; exact hHp0,
    hW1, hM1, hB1, hD1, by rw [hout_len]; exact hP1,
    fun x hx => by rw [hlow1 x (by pm_omega)]; dsimp only [m1]; rw [Function.update_of_ne (by pm_omega)]; exact hlow0 x hx,
    fun i hi => by
      simp only [hfl_all]; by_cases hilt : i < P0
      · rw [hpre1 i hilt, List.getElem_append_left hilt]; unfold sb; dsimp only [m1]
        rw [Function.update_of_ne (by generalize i / w = q; pm_omega)]; exact hbits0 i hilt
      · obtain ⟨t, rfl⟩ : ∃ t, i = P0 + t := ⟨i - P0, by pm_omega⟩
        have ht : t < 9 * N := by rw [hfl_all, List.length_append, hflN_len] at hi; pm_omega
        rw [hcopy1 t ht, List.getElem_append_right (by dsimp [P0]; pm_omega),
          getElem_idx_eq (fl (bs.take N)) (show P0 + t - (isB :: fl (xs.take recCapBytes)).length = t by dsimp [P0]; pm_omega)
            (by rw [hflN_len]; dsimp [P0]; pm_omega)]
        have hm1_sb : sb w m1 a (S0 + t) = sb w m0 a (S0 + t) := by
          unfold sb; dsimp only [m1]
          rw [Function.update_of_ne (by have := ha_lt (S0 + t) (by pm_omega); pm_omega)]
          exact congrArg (fun v => v.testBit ((S0 + t) % w)) (hlow0 _ (ha_lt (S0 + t) (by pm_omega)))
        rw [hm1_sb, hbs t (by pm_omega), fl_getElem_take bs N t hN_le_bs ht],
    by rw [hout_len]; exact hinv1⟩,
    by rw [hlow1 (hp + sRem) (by dsimp [sRem]; pm_omega)]; dsimp only [m1, sRem, rem]
       simp only [Nat.add_zero, Function.update_self, hN_diff, List.length_append]; pm_omega⟩,
    fun s hs1 hs16 => by rw [hlow1 (hp + s) (by pm_omega)]; dsimp only [m1]; rw [Function.update_of_ne (by pm_omega)], hA1⟩

theorem emitCFramedBytes_detT (o B0 : Nat) (hb : BlockAt p o (emitCFramedBytes o))
    (fp hp a S0 : Nat) (bs : List (BitVec 8)) (m0 : Nat → Nat) (q0 : Nat) (isB : Bool)
    (xs : List (BitVec 8)) (hw : 64 ≤ w)
    (ha_lt : ∀ i, i < S0 + 9 * bs.length → a + i / w < hp)
    (hbs : ∀ i (hi : i < 9 * bs.length), sb w m0 a (S0 + i) = (fl bs)[i]'(by rw [fl_length]; exact hi))
    (hfS : Fits w (S0 + 9 * bs.length)) (hfa : Fits w (a + (S0 + 9 * bs.length) / w + 1))
    (hfh : Fits w (hp + 108020)) (hB : hp + 108020 < B0) :
    ∃ g, DetB (spec := spec) w M p o 46
      (fun c => RecOutSt w fp hp m0 q0 isB xs c ∧ c.data.regs xA = a ∧ c.data.regs xS = S0 ∧ c.data.regs xF = bs.length) g
      (fun c c' => (RecOutSt w fp hp m0 q0 isB (xs ++ bs) c' ∧ KeepScr1 hp c c' ∧ c'.data.regs xA = a) ∧
        TouchedBelow B0 c c')
      (38 * ((recCapBytes - xs.length) - (recCapBytes - (xs ++ bs).length)) + 10) := by
  refine detTAt_intro fun c0 ⟨⟨hA0, hrem0⟩, hxA0, hxS0, hxF0⟩ => ?_
  set rem := recCapBytes - xs.length; set N := min rem bs.length
  have hN_le_rem : N ≤ rem := Nat.min_le_left _ _; have hN_le_bs : N ≤ bs.length := Nat.min_le_right _ _
  have hrem_le : rem ≤ recCapBytes := Nat.sub_le _ _
  have hrem_64 : rem < 2 ^ 64 := by dsimp [recCapBytes] at hrem_le; pm_omega
  have hmin_eq : rem - (rem - bs.length) = N := by dsimp [N]; pm_omega
  have hN_diff : N = rem - (recCapBytes - (xs ++ bs).length) := by simp only [N, rem, List.length_append]; pm_omega
  set P0 := (isB :: fl (xs.take recCapBytes)).length
  have hP0_N : P0 + 9 * N ≤ 6912001 := by
    dsimp only [P0]; rw [List.length_cons, fl_length, List.length_take]; dsimp only [rem, recCapBytes] at hN_le_rem ⊢; pm_omega
  set m1 := Function.update c0.data.mem hp (rem - N); set rs1 := Function.update c0.data.regs xE (S0 + 9 * N)
  have hHp0 : c0.data.regs regHp = hp := hA0.2.2.1; have hrem_hp : c0.data.mem hp = rem := by simpa [sRem] using hrem0
  have hfSN : Fits w (S0 + N * 9) := fits_mono hfS (by pm_omega)
  pm_csym_step 8 hb.left [emitCFramedPrep] [hHp0, hxS0, hxF0, hrem_hp, hmin_eq] => c1 hq1 hr1 hm1
  have hm1' : c1.data.mem = m1 := by rw [hm1]; csym_eval [hHp0, hxF0, hrem_hp, hmin_eq, m1]
  have hxE1 : c1.data.regs xE = S0 + 9 * N := by csym_reg hr1 [hHp0, hxS0, hxF0, hrem_hp, hmin_eq]; pm_omega
  have hK1 := csym_keep11_ne hr1 xE
  obtain ⟨hq0, hFp0, _, hW0, hM0, hB0, hD0, hP0, hlow0, hbits0, hinv0⟩ := hA0
  have hCI : CopyInv w a (hp + 17) S0 P0 N m1 rs1 q0 N c1 := by
    simp only [CopyInv, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
    refine ⟨le_rfl, hq1.trans hq0, (hK1 xW (by decide) (by decide)).trans hW0, (hK1 xMask (by decide) (by decide)).trans hM0,
      (hK1 xA (by decide) (by decide)).trans hxA0, (hK1 xD (by decide) (by decide)).trans hD0,
      hxE1, (hK1 xB (by decide) (by decide)).trans hB0,
      (hK1 xS (by decide) (by decide)).trans hxS0, (hK1 xP (by decide) (by decide)).trans hP0,
      fun i hi _ _ => by
        by_cases hE' : i = xE
        · subst hE'; simp [rs1, hxE1, N]
        · simp [rs1, hE', hK1 i hi hE'],
      fun _ _ => by rw [hm1'], fun _ _ => by rw [hm1'], fun _ ht => by simp at ht,
      by rw [hm1']; dsimp only [m1]; rw [Function.update_of_ne (by generalize P0 / w = q; pm_omega)]; exact hinv0⟩
  have hdiv_N : (P0 + 9 * N) / w ≤ 6912001 / 64 :=
    le_trans (Nat.div_le_div_right hP0_N) (Nat.div_le_div_left hw (by decide))
  have hbC : BlockAt p (o + 8) (copyLoop (o + 8)) := by simpa [emitCFramedPrep] using hb.right
  have hCopyT : DetTB (spec := spec) w M p (o + 8) 38 (CopyInv w a (hp + 17) S0 P0 N m1 rs1 q0 N)
      (fun _ c' => CopyInv w a (hp + 17) S0 P0 N m1 rs1 q0 0 c') (N * 38 + 1) (fun _ => B0) := by
    rcases Nat.eq_zero_or_pos N with hN0 | hNpos
    · rw [hN0]; obtain ⟨hbr, _, _⟩ := loopParts 36 hbC rfl
      exact detTAt_intro fun c hI => detTAt_loop_done hbr (by simp [condHolds, hI.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2.1]) hI rfl le_rfl
    · have hBa_c : a + (S0 + 9 * N) / w + 1 < B0 := by
        have h1 := ha_lt (S0 + 9 * N - 1) (by pm_omega)
        have h2 : (S0 + 9 * N) / w ≤ (S0 + 9 * N - 1) / w + 1 := by
          have := Nat.div_le_div_right (c := w) (show S0 + 9 * N ≤ S0 + 9 * N - 1 + w by pm_omega)
          rw [Nat.add_div_right _ (by pm_omega)] at this; exact this
        pm_omega
      exact ⟨_, (copyLoop_detBT4 (spec := spec) (M := M) (N_sm := max 15 (o + 46)) (B0 := B0) hbC
        a (hp + 17) S0 P0 N m1 rs1 q0 (by pm_omega) (fits_mono hfS (by pm_omega))
        (fits_mono hfa (by have := Nat.div_le_div_right (c := w) (show S0 + 9 * N ≤ S0 + 9 * bs.length by pm_omega); pm_omega))
        (fits_64 hw (by pm_omega)) (fits_mono hfh (by pm_omega)) (fun i hi => lt_trans (ha_lt i (by pm_omega)) (by pm_omega))
        (le_max_left _ _) (le_max_right _ _) hBa_c (by pm_omega)).det⟩
  exact sTBe hCopyT hCI
    (fun c' hCI' => emitCFramedBytes_post fp hp a S0 bs m0 q0 isB xs c0 c' ha_lt hbs hFp0 hHp0 hlow0 hbits0 hCI')
    rfl rfl (by rw [hN_diff]; pm_omega)

private def padBytes (K : Nat) (bs : List (BitVec 8)) : List (BitVec 8) :=
  bs.take K ++ List.replicate (K - bs.length) 0#8

private theorem padBytes_length (K : Nat) (bs : List (BitVec 8)) : (padBytes K bs).length = K := by
  simp only [padBytes, List.length_append, List.length_take, List.length_replicate]; pm_omega

private theorem padBytes_getElem (K : Nat) (bs : List (BitVec 8)) (j : Nat) (hj : j < K) :
    (padBytes K bs)[j]'(by rw [padBytes_length]; exact hj) = if h : j < bs.length then bs[j]'h else 0#8 := by
  unfold padBytes; split_ifs with h
  · rw [List.getElem_append_left (by rw [List.length_take]; pm_omega), List.getElem_take]
  · rw [List.getElem_append_right (by rw [List.length_take]; pm_omega), List.getElem_replicate]

theorem fl_getD_byte :
    ∀ (bs : List (BitVec 8)) (j t : Nat) (hj : j < bs.length) (_ : t < 9),
      (fl bs).getD (9 * j + t) false = (2 * (bs[j]'hj).toNat + 1).testBit t
  | [], _, _, hj, _ => by simp at hj
  | b :: _, 0, t, _, ht => by
    have h9 : t < (true :: BitCodec.encode b).length := by rw [List.length_cons, enc8_length]; exact ht
    rw [fl_cons, Nat.mul_zero, Nat.zero_add, gD_app_l h9]
    simp only [List.getD, List.getElem?_eq_getElem h9, Option.getD_some, List.getElem_cons_zero]
    rcases t with _ | t'
    · exact (frame_testBit_zero _).symm
    · rw [frame_testBit_succ]; simp only [List.getElem_cons_succ, BitCodec.encode, List.getElem_ofFn]; rfl
  | b :: bs, j + 1, t, hj, ht => by
    rw [fl_cons, gD_app_r (by rw [List.length_cons, enc8_length]; pm_omega)]
    simp only [List.length_cons, enc8_length, show 9 * (j + 1) + t - (8 + 1) = 9 * j + t by pm_omega, List.getElem_cons_succ]
    exact fl_getD_byte bs j t (by simp only [List.length_cons] at hj; pm_omega) ht

private theorem rd_det_u4T (o B0 : Nat) (hb : BlockAt p o rdCode) (a S : Nat) (hw : 16 ≤ w)
    (hfa : Fits w (a + S / w + 1)) (hfS : Fits w S) (hB : a + S / w + 1 < B0) :
    DetB (spec := spec) w M p o 19
      (fun c => c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧ c.data.regs xA = a ∧
        c.data.regs xS = S ∧ c.data.regs xB = 511) (execs rdCode)
      (fun c c' => (c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧ Keep c c' ∧
        c'.data.regs u3 = rdVal w (c.data.mem (a + S / w)) (c.data.mem (a + S / w + 1)) (S % w) 9 ∧
        c'.data.regs u4 = 1) ∧ TouchedBelow B0 c c') 19 :=
  (rd_det (spec := spec) (M := M) o hb a S hw hfa hfS).mono' (fun _ h => h)
    (fun _ _ ⟨hW, _, hA, hS, _⟩ ⟨hq, hm, hK, hu3⟩ =>
      ⟨⟨hq, hm, hK, hu3, by simp +decide only [rdCode, execs, exec, RAMBinOp.eval, set_regs, Function.update_apply, ite_true, ite_false]⟩,
        execs_touchedBelow (by
          simp +decide only [rdCode, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
            set_regs, Function.update_apply, ite_true, ite_false, true_and, and_true, hW, hA, hS]
          exact ⟨by pm_omega, hB⟩)⟩) le_rfl

theorem emitCPad_detT (k1 k2 o B0 : Nat) (hb : BlockAt p o (emitCPad k1 k2 o))
    (fp hp hb_base p_bs : Nat) (bs : List (BitVec 8)) (m0 : Nat → Nat) (q0 : Nat) (isB : Bool)
    (xs : List (BitVec 8)) (hw : 64 ≤ w)
    (hk1 : k1 < 2 ^ 64) (hk2 : k2 < 2 ^ 64) (hK64 : 9 * (k1 * k2) < 2 ^ 64)
    (hblob : BlobAt w m0 hb_base hp p_bs (BitCodec.encode bs))
    (hf_enc : Fits w (9 * bs.length + 1)) (hfh : Fits w (hp + 108020)) (hB : hp + 108020 < B0) :
    ∃ g, DetB (spec := spec) w M p o 67
      (fun c => RecOutSt w fp hp m0 q0 isB xs c ∧ c.data.regs u1 = p_bs) g
      (fun c c' => (RecOutSt w fp hp m0 q0 isB
        (xs ++ (bs.take (k1 * k2) ++ List.replicate (k1 * k2 - bs.length) 0#8)) c' ∧ KeepScr1 hp c c') ∧
        TouchedBelow B0 c c')
      (63 * (k1 * k2) + 10) := by
  have hw0 : 0 < w := by pm_omega
  set K := k1 * k2; have ⟨hm_hdr, _, hp_top, _⟩ := hblob
  have henc_len : (BitCodec.encode bs).length = 9 * bs.length + 1 := by
    rw [encode_eq_fl, List.length_append, fl_length]; simp
  refine detTAt_intro fun c0 ⟨hR0, hu1_0⟩ => ?_
  let PadSt (k : Nat) (c : RAMCfg numRegs) : Prop :=
    k ≤ K ∧ RecOutSt w fp hp m0 q0 isB (xs ++ (padBytes K bs).take (K - k)) c ∧ KeepScr1 hp c0 c ∧
    c.data.regs xA = p_bs ∧ c.data.regs xS = 9 * min (K - k) bs.length ∧ c.data.regs xF = k ∧ c.data.regs u4 = 0
  pm_csym_step_ns 6 hb.left [hu1_0] => cInit hqI hrI hmI
  obtain ⟨hbr, hbB, hjmp⟩ := loopParts 59 (by simpa using hb.right : BlockAt p (o + 6) (emitCPadLoop (o + 6))) rfl
  have hLoop := esr_for_det (spec := spec) (M := M) (w := w) (tB := 61) B0 hbr hjmp PadSt (fun _ _ _ h => h)
    (fun _ ⟨_, _, _, _, _, hxF, hu4⟩ => by simp [condHolds, hxF, hu4])
    (fun _ _ ⟨_, _, _, _, _, hxF, hu4⟩ => by simp [condHolds, hxF, hu4]) fun k c ⟨hk, hR, hscr, hxA, hxS, hxF, _⟩ => by
      set j := K - (k + 1); have hjK : j < K := by pm_omega
      set bCur : BitVec 8 := (padBytes K bs)[j]'(by rw [padBytes_length]; exact hjK)
      have hm_p : c.data.mem p_bs = 9 * bs.length + 1 := by
        rw [hR.1.2.2.2.2.2.2.2.2.1 p_bs (by pm_omega), hm_hdr, henc_len]
      have hf_enc' : Fits w (9 * bs.length + 1 - 1) := fits_mono hf_enc (by pm_omega)
      pm_csym_step_ns 3 hbB.left.left.left [hxA, hm_p] => s1 hq1 hr1 hm1
      have hR1 := recOutSt_csym hR hq1 hr1 hm1
      have hscr1 := ks1_trans hscr (ks1_mem hm1)
      have hxA1 : s1.data.regs xA = p_bs := (csym_reg_keep hr1 xA).trans hxA
      have hxS1 : s1.data.regs xS = 9 * min j bs.length := (csym_reg_keep hr1 xS).trans hxS
      have hxF1 : s1.data.regs xF = k + 1 := (csym_reg_keep hr1 xF).trans hxF
      have hu2_1 : s1.data.regs u2 = 9 * bs.length := by csym_reg hr1 [hxA, hm_p]; pm_omega
      have hu4_1 : s1.data.regs u4 = 1 := by csym_reg hr1 []
      have hAfter : ∀ c2, RecOutSt w fp hp m0 q0 isB (xs ++ (padBytes K bs).take j) c2 → c2.data.regs xE = bCur.toNat →
          c2.data.regs xA = p_bs → c2.data.regs xS = 9 * min (j + 1) bs.length → c2.data.regs xF = k + 1 → KeepScr1 hp c0 c2 →
          DetTAt (spec := spec) w M p (o + 38) 28 c2 (PadSt k) 30 B0 :=
        fun c2 hR2 hxE2 hxA2 hxS2 hxF2 hscr2 =>
          sTB (emitCByteReg_detT (spec := spec) (M := M) (o + 38) B0 hbB.left.right fp hp m0 q0 isB
              (xs ++ (padBytes K bs).take j) bCur hw hfh hB) ⟨hR2, hxE2⟩
            (fun c3 ⟨hR3, hscr3, hA3, hS3, _, hF3⟩ => by
              have hF3' : c3.data.regs xF = k + 1 := hF3.trans hxF2
              pm_csym_end_ns (by simpa [emitCPadBody, rdCode] using hbB.right : BlockAt p (o + 63) ([.const u4 1, .bin .sub xF xF u4, .const u4 0] : RIs))
                [hF3'] => c4 hq4 hr4 hm4
              have htk : xs ++ (padBytes K bs).take (K - k) = (xs ++ (padBytes K bs).take j) ++ [bCur] := by
                rw [show K - k = j + 1 by pm_omega, List.take_add_one,
                  List.getElem?_eq_getElem (by rw [padBytes_length]; exact hjK), Option.toList_some, List.append_assoc]
              exact ⟨by pm_omega, by rw [htk]; exact recOutSt_csym hR3 hq4 hr4 hm4,
                ks1_trans (ks1_trans hscr2 hscr3) (ks1_mem hm4),
                (csym_reg_keep hr4 xA).trans (hA3.trans hxA2),
                by rw [show K - k = j + 1 by pm_omega, csym_reg_keep hr4 xS]; exact hS3.trans hxS2,
                by csym_reg hr4 [hF3']; pm_omega, by csym_reg hr4 []⟩) rfl (by pm_omega) (by pm_omega)
      by_cases hj_bs : j < bs.length
      · have hmin_j := Nat.min_eq_left (le_of_lt hj_bs); have hmin_j1 := Nat.min_eq_left (show j + 1 ≤ bs.length by pm_omega)
        have hbCur_eq : bCur = bs[j]'hj_bs := by simp [bCur, padBytes_getElem K bs j hjK, hj_bs]
        have hdiv_le : (9 * j) / w + 1 ≤ wordsFor w (BitCodec.encode bs).length := by
          rw [henc_len]; have := div_lt_wordsFor hw0 (show 9 * j < 9 * bs.length + 1 by pm_omega); pm_omega
        refine detTAt_ite_true_seq (lIte := 28) (tT := 26) hbB.left.left.right
          (by simp [condHolds, hxS1, hu2_1, hmin_j, hj_bs]) (fun hbT => ?_) (by simp) (by simp [rdCode]) (by pm_omega) (by pm_omega)
        change DetTAt (spec := spec) _ _ _ (o + 13) 25 (goto s1 (o + 13)) _ 26 B0
        have hfp1 : Fits w (p_bs + 1) := fits_mono hfh (by pm_omega)
        pm_csym_step_ns 1 (by simpa using hbT.left.left : BlockAt p (o + 13) [.bin .add xA xA u4]) [hxA1, hu4_1] => sA hqA hrA hmA
        have hxA_add : sA.data.regs xA = p_bs + 1 := by csym_reg hrA [hxA1, hu4_1]
        have hxS_add : sA.data.regs xS = 9 * j := (csym_reg_keep hrA xS).trans (hxS1.trans (by rw [hmin_j]))
        have hR_add := recOutSt_csym hR1 hqA hrA hmA
        refine sT (rd_det_u4T (o + 14) B0 (by simpa using hbT.left.right) (p_bs + 1) (9 * j) (by pm_omega)
            (fits_mono hfh (by pm_omega)) (fits_mono hf_enc (by pm_omega)) (by pm_omega))
          ⟨hR_add.1.2.2.2.1, hR_add.1.2.2.2.2.1, hxA_add, hxS_add, hR_add.1.2.2.2.2.2.1⟩
          (fun cR ⟨hqR, hmR, hKR, hu3R, hu4_R⟩ => ?_) (by pm_omega) (by pm_omega) (by pm_omega)
        have hrd_eq := rdVal_eq_of_sb (a := p_bs + 1) (S := 9 * j) (k := 9) (g := 2 * bCur.toNat + 1) (mem := s1.data.mem)
          hw0 (by pm_omega) (frame_lt _ bCur.isLt) fun t ht' => by
            have hdiv_t : (9 * j + t) / w + 1 ≤ wordsFor w (BitCodec.encode bs).length := by
              rw [henc_len]; have := div_lt_wordsFor hw0 (show 9 * j + t < 9 * bs.length + 1 by pm_omega); pm_omega
            rw [show sb w s1.data.mem (p_bs + 1) (9 * j + t) = sb w m0 (p_bs + 1) (9 * j + t) by
                unfold sb; rw [hR1.1.2.2.2.2.2.2.2.2.1 _ (by pm_omega)],
              sb_blob_fl hw0 hblob (9 * j + t) (by pm_omega), fl_getD_byte bs j t hj_bs ht', ← hbCur_eq]
        have hu3_R : cR.data.regs u3 = 2 * bCur.toNat + 1 := hu3R.trans (hmA.symm ▸ hrd_eq)
        have hxA_R : cR.data.regs xA = p_bs + 1 := (hKR xA (by decide)).trans hxA_add
        have hxS_R : cR.data.regs xS = 9 * j := (hKR xS (by decide)).trans hxS_add
        have hxF_R : cR.data.regs xF = k + 1 := (hKR xF (by decide)).trans ((csym_reg_keep hrA xF).trans hxF1)
        have hb_lt := bCur.isLt; have hshr_b : (2 * bCur.toNat + 1) >>> 1 = bCur.toNat := by rw [Nat.shiftRight_eq_div_pow]; pm_omega
        have hfS9 : Fits w (9 * j + 9) := fits_mono hf_enc (by pm_omega); have hfp_b : Fits w (p_bs + 1 - 1) := fits_mono hfh (by pm_omega)
        pm_csym_end_ns (by simpa [rdCode] using hbT.right : BlockAt p (o + 33)
            ([.bin .sub xA xA u4, .const u4 1, .bin .shiftRight xE u3 u4, .const u4 9, .bin .add xS xS u4] : RIs))
          [hu3_R, hu4_R, hxA_R, hxS_R, hshr_b] => c4 hq4 hr4 hm4
        have hRcR : RecOutSt w fp hp m0 q0 isB (xs ++ (padBytes K bs).take j) cR :=
          ⟨appendSt17_keep hR_add.1 hqR hmR hKR, (congrFun hmR (hp + sRem)).trans hR_add.2⟩
        exact detTAt_reidx (hAfter c4 (recOutSt_csym hRcR hq4 hr4 hm4)
          (by csym_reg hr4 [hu3_R, hshr_b]) (by csym_reg hr4 [hxA_R, hu4_R]; pm_omega)
          (by rw [hmin_j1]; csym_reg hr4 [hxS_R]; pm_omega) ((csym_reg_keep hr4 xF).trans hxF_R)
          (ks1_trans (ks1_trans hscr1 (ks1_mem (hmR.trans hmA))) (ks1_mem hm4)))
          (by simp only [List.length_cons, List.length_nil]) (by pm_omega) (by pm_omega)
      · have hmin_j := Nat.min_eq_right (show bs.length ≤ j by pm_omega)
        have hmin_j1 := Nat.min_eq_right (show bs.length ≤ j + 1 by pm_omega)
        have hbCur_eq : bCur = 0#8 := by simp [bCur, padBytes_getElem K bs j hjK, hj_bs]
        refine detTAt_ite_false_seq (lIte := 28) (tE := 1) hbB.left.left.right
          (by simp [condHolds, hxS1, hu2_1, hmin_j]) (fun hbE => ?_) (by simp) (by simp [rdCode]) (by pm_omega) (by pm_omega)
        change DetTAt (spec := spec) _ _ _ (o + 11) 1 (goto s1 (o + 11)) _ 1 B0
        pm_csym_end_ns (by simpa using hbE : BlockAt p (o + 11) [.const xE 0]) [] => sE hqE hrE hmE
        exact detTAt_reidx (hAfter (goto sE _) (recOutSt_csym hR1 hqE hrE hmE)
          (by csym_reg hrE [hbCur_eq]) ((csym_reg_keep hrE xA).trans hxA1)
          (by rw [hmin_j1, ← hmin_j]; exact (csym_reg_keep hrE xS).trans hxS1)
          ((csym_reg_keep hrE xF).trans hxF1) (ks1_trans hscr1 (ks1_mem hmE)))
          (by simp only [List.length_cons, List.length_nil]) (by pm_omega) (by pm_omega)
  exact detTAt_mono (hLoop K cInit ⟨le_rfl, by simpa using recOutSt_csym hR0 hqI hrI hmI, ks1_mem hmI,
      by csym_reg hrI [hu1_0], by csym_reg hrI []; pm_omega, by csym_reg hrI []; rfl, by csym_reg hrI []⟩)
    (fun _ ⟨_, hR, hscr, _⟩ => ⟨by rwa [Nat.sub_zero, List.take_of_length_le (by rw [padBytes_length] : (padBytes K bs).length ≤ K)] at hR, hscr⟩)
    rfl (by pm_omega) le_rfl

end ClampedEmitterSpecs

/-! ## 3. `DetB` specs for Stage-(c) raw bit-stream copiers (`copyRaw256Code`, `copyNatCode`) -/

section StageCCopierSpecs

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

private theorem fits_src_word {w a S hp outLen : Nat} (hlt_hp : a + S / w < hp)
    (hfd : Fits w (hp + 17 + outLen / w + 1)) : Fits w (a + S / w + 1) :=
  fits_mono hfd (by generalize outLen / w = qr; generalize a + S / w = r at hlt_hp ⊢; pm_omega)

private theorem fits_out_prefix {w hp outL prefL totL : Nat}
    (hfd : Fits w (hp + 17 + (outL + totL) / w + 1)) (h : prefL ≤ totL) :
    Fits w (hp + 17 + (outL + prefL) / w + 1) :=
  fits_mono hfd (by have := Nat.div_le_div_right (c := w) (show outL + prefL ≤ outL + totL by pm_omega); pm_omega)

private theorem app17_rdKT {o L B0 T fp hp q0 a S k1 k2 : Nat} {m0 : Nat → Nat} {out : List Bool}
    {c c0 : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o (rdKCode k1 k2)) (hw : 64 ≤ w) (hk1 : k1 ≤ 15) (hk2 : k2 ≤ 15) (hk : k1 * k2 ≤ 32)
    (hfa : Fits w (a + S / w + 1)) (hfS : Fits w S) (hB : a + S / w + 1 < B0)
    (hA : AppendSt17 w fp hp m0 q0 out c) (hscr : KeepScrAll hp c0 c)
    (hxA : c.data.regs xA = a) (hxS : c.data.regs xS = S)
    (hCont : ∀ c1, AppendSt17 w fp hp m0 q0 out c1 → KeepScrAll hp c0 c1 → c1.data.regs xA = a →
      c1.data.regs xS = S → c1.data.regs xF = c.data.regs xF →
      c1.data.regs u3 = rdVal w (c1.data.mem (a + S / w)) (c1.data.mem (a + S / w + 1)) (S % w) (k1 * k2) →
      DetTAt (spec := spec) w M p (o + 27) (L - 27) c1 Post (T - 27) B0)
    (hL : 27 ≤ L := by pm_omega) (hT : 27 ≤ T := by pm_omega) : DetTAt (spec := spec) w M p o L c Post T B0 :=
  sT (rdK_detT (spec := spec) (M := M) o k1 k2 B0 hb a S hw hk1 hk2 hk hfa hfS hB)
    ⟨hA.2.2.2.1, hA.2.2.2.2.1, hxA, hxS⟩
    (fun c1 ⟨hq1, hm1, hK1, hu3_1⟩ => hCont c1 (appendSt17_keep hA hq1 hm1 hK1)
      (ksA_trans hscr (ksA_mem hm1)) ((hK1 xA (by decide)).trans hxA) ((hK1 xS (by decide)).trans hxS)
      (hK1 xF (by decide)) (by rw [hm1]; exact hu3_1)) rfl hL hT

private theorem app17_emitT {o la ta L B0 T fp hp q0 g prefL k : Nat} {m0 : Nat → Nat} {out src : List Bool}
    {c c0 : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (hDet : DetTB (spec := spec) w M p o la
      (fun c => AppendSt17 w fp hp m0 q0 (out ++ src.take prefL) c ∧ c.data.regs u3 = g)
      (fun c c' => AppendSt17 w fp hp m0 q0 ((out ++ src.take prefL) ++ (src.drop prefL).take k) c' ∧
        (∀ x, x < hp + 17 → c'.data.mem x = c.data.mem x) ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xP → c'.data.regs i = c.data.regs i) ta (fun _ => B0))
    (hA : AppendSt17 w fp hp m0 q0 (out ++ src.take prefL) c) (hscr : KeepScrAll hp c0 c) (hu3 : c.data.regs u3 = g)
    (hCont : ∀ c1, AppendSt17 w fp hp m0 q0 (out ++ src.take (prefL + k)) c1 → KeepScrAll hp c0 c1 →
      c1.data.regs xA = c.data.regs xA → c1.data.regs xS = c.data.regs xS → c1.data.regs xF = c.data.regs xF →
      DetTAt (spec := spec) w M p (o + la) (L - la) c1 Post (T - ta) B0)
    (hL : la ≤ L := by pm_omega) (hT : ta ≤ T := by pm_omega) : DetTAt (spec := spec) w M p o L c Post T B0 :=
  sTB hDet ⟨hA, hu3⟩ (fun c1 ⟨hA1, hlow17, hK1⟩ => hCont c1 (by rw [List.take_add, ← List.append_assoc]; exact hA1)
    (fun s hs16 => (hlow17 (hp + s) (by pm_omega)).trans (hscr s hs16))
    (hK1 xA (by decide) (by decide)) (hK1 xS (by decide) (by decide)) (hK1 xF (by decide) (by decide))) rfl hL hT

private theorem app17_emit32T {o L B0 T fp hp q0 g32 prefL : Nat} {m0 : Nat → Nat} {out src : List Bool}
    {c c0 : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o emitField32Code) (hw : 64 ≤ w) (hg : g32 < 2 ^ 32) (hp32 : prefL + 32 ≤ src.length)
    (hbits : ∀ t (ht : t < 32), g32.testBit t = src[prefL + t]'(by pm_omega))
    (hfP : Fits w (out.length + src.length)) (hfd : Fits w (hp + 17 + (out.length + src.length) / w + 1))
    (hB : hp + 17 + (out.length + src.length) / w + 1 < B0)
    (hA : AppendSt17 w fp hp m0 q0 (out ++ src.take prefL) c) (hscr : KeepScrAll hp c0 c) (hu3 : c.data.regs u3 = g32)
    (hCont : ∀ c1, AppendSt17 w fp hp m0 q0 (out ++ src.take (prefL + 32)) c1 → KeepScrAll hp c0 c1 →
      c1.data.regs xA = c.data.regs xA → c1.data.regs xS = c.data.regs xS → c1.data.regs xF = c.data.regs xF →
      DetTAt (spec := spec) w M p (o + 19) (L - 19) c1 Post (T - 19) B0)
    (hL : 19 ≤ L := by pm_omega) (hT : 19 ≤ T := by pm_omega) : DetTAt (spec := spec) w M p o L c Post T B0 := by
  have hcl : (out ++ src.take prefL).length = out.length + prefL := by
    rw [List.length_append, List.length_take, Nat.min_eq_left (by pm_omega)]
  have hB' : hp + 17 + (out ++ src.take prefL).length / w + 1 < B0 := by
    rw [hcl]; have := Nat.div_le_div_right (c := w) (show out.length + prefL ≤ out.length + src.length by pm_omega); pm_omega
  exact app17_emitT (emitField32_detT (spec := spec) (M := M) o B0 hb fp hp g32 m0 q0 (out ++ src.take prefL)
    ((src.drop prefL).take 32) hw hg (by simp; pm_omega) (fun t ht => by simp [hbits t ht])
    (fits_mono hfP (by rw [hcl]; pm_omega)) (by rw [hcl]; exact fits_out_prefix hfd (by pm_omega)) hB') hA hscr hu3 hCont hL hT

private theorem app17_emit2T {o L B0 T fp hp q0 g2 prefL : Nat} {m0 : Nat → Nat} {out src : List Bool}
    {c c0 : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o (emitField17Code 2)) (hw : 64 ≤ w) (hg : g2 < 2 ^ 2) (hp2 : prefL + 2 ≤ src.length)
    (hbits : ∀ t (ht : t < 2), g2.testBit t = src[prefL + t]'(by pm_omega))
    (hfP : Fits w (out.length + src.length)) (hfd : Fits w (hp + 17 + (out.length + src.length) / w + 1))
    (hB : hp + 17 + (out.length + src.length) / w + 1 < B0)
    (hA : AppendSt17 w fp hp m0 q0 (out ++ src.take prefL) c) (hscr : KeepScrAll hp c0 c) (hu3 : c.data.regs u3 = g2)
    (hCont : ∀ c1, AppendSt17 w fp hp m0 q0 (out ++ src.take (prefL + 2)) c1 → KeepScrAll hp c0 c1 →
      c1.data.regs xA = c.data.regs xA → c1.data.regs xS = c.data.regs xS →
      DetTAt (spec := spec) w M p (o + 16) (L - 16) c1 Post (T - 16) B0)
    (hL : 16 ≤ L := by pm_omega) (hT : 16 ≤ T := by pm_omega) : DetTAt (spec := spec) w M p o L c Post T B0 := by
  have hcl : (out ++ src.take prefL).length = out.length + prefL := by
    rw [List.length_append, List.length_take, Nat.min_eq_left (by pm_omega)]
  have hB' : hp + 17 + (out ++ src.take prefL).length / w + 1 < B0 := by
    rw [hcl]; have := Nat.div_le_div_right (c := w) (show out.length + prefL ≤ out.length + src.length by pm_omega); pm_omega
  exact app17_emitT (emitField17_detT (spec := spec) (M := M) o 2 B0 hb fp hp g2 m0 q0 (out ++ src.take prefL)
    ((src.drop prefL).take 2) hw (by pm_omega) (by pm_omega) hg (by simp; pm_omega) (fun t ht => by simp [hbits t ht])
    (fits_mono hfP (by rw [hcl]; pm_omega)) (by rw [hcl]; exact fits_out_prefix hfd (by pm_omega)) hB')
    hA hscr hu3 (fun c1 hA1 hscr1 hA' hS' _ => hCont c1 hA1 hscr1 hA' hS') hL hT

theorem copyRaw256_detT (o B0 : Nat) (hb : BlockAt p o (copyRaw256Code o))
    (fp hp a S0 : Nat) (raw out : List Bool) (m0 : Nat → Nat) (q0 : Nat) (hw : 64 ≤ w)
    (hlen256 : raw.length = 256) (ha_lt : ∀ i, i < S0 + 256 → a + i / w < hp)
    (hraw : ∀ i (hi : i < 256), sb w m0 a (S0 + i) = raw[i]'(by pm_omega))
    (hfS : Fits w (S0 + 256)) (hfP : Fits w (out.length + 256))
    (hfd : Fits w (hp + 17 + (out.length + 256) / w + 1))
    (hB : hp + 17 + (out.length + 256) / w + 1 < B0) :
    ∃ g, DetB (spec := spec) w M p o 58
      (fun c => AppendSt17 w fp hp m0 q0 out c ∧ c.data.regs xA = a ∧ c.data.regs xS = S0) g
      (fun c c' => (AppendSt17 w fp hp m0 q0 (out ++ raw) c' ∧ KeepScrAll hp c c' ∧
        c'.data.regs xA = a ∧ c'.data.regs xS = S0 + 256) ∧ TouchedBelow B0 c c') 480 := by
  have hw0 : 0 < w := by pm_omega
  refine detTAt_intro fun c0 ⟨hA0, hxA0, hxS0⟩ => ?_
  let Inv (k : Nat) (c : RAMCfg numRegs) : Prop :=
    k ≤ 8 ∧ AppendSt17 w fp hp m0 q0 (out ++ raw.take (32 * (8 - k))) c ∧ KeepScrAll hp c0 c ∧
    c.data.regs xA = a ∧ c.data.regs xS = S0 + 32 * (8 - k) ∧ c.data.regs xF = k ∧ c.data.regs u4 = 0
  pm_csym_step_ns 2 hb.left [] => cInit hqI hrI hmI
  obtain ⟨hbr, hbB, hjmp⟩ := loopParts 54 (by simpa using hb.right : BlockAt p (o + 2) (copyRaw256Loop (o + 2))) rfl
  have hLoop := esr_for_det (spec := spec) (M := M) (w := w) (tB := 54) B0 hbr hjmp Inv (fun _ _ _ h => h)
    (fun _ ⟨_, _, _, _, _, hxF, hu4⟩ => by simp [condHolds, hxF, hu4])
    (fun _ _ ⟨_, _, _, _, _, hxF, hu4⟩ => by simp [condHolds, hxF, hu4]) fun k c ⟨hk, hA, hscr, hxA, hxS, hxF, _⟩ => by
      set j := 8 - (k + 1); set S := S0 + 32 * j
      refine app17_rdKT hbB.left hw (by decide) (by decide) (by decide) (fits_src_word (ha_lt S (by pm_omega)) hfd)
        (fits_mono hfS (by pm_omega)) (by have := ha_lt S (by pm_omega); have := Nat.zero_le ((out.length + 256) / w); pm_omega)
        hA hscr hxA hxS fun c1 hA1 hscr1 hxA1 hxS1 hxF1 hu3_1 => ?_
      refine app17_emit32T (prefL := 32 * j) (src := raw) (g32 := c1.data.regs u3) hbB.right.left hw
        (by rw [hu3_1]; exact rdVal_lt _ _ _ 32 (by pm_omega)) (by pm_omega)
        (fun t ht => by
          rw [hu3_1, rdVal_sb hw0 c1.data.mem a S 32 t (by pm_omega) ht, show S + t = S0 + (32 * j + t) by pm_omega,
            show sb w c1.data.mem a (S0 + (32 * j + t)) = sb w m0 a (S0 + (32 * j + t)) by
              unfold sb; rw [hA1.2.2.2.2.2.2.2.2.1 _ (ha_lt _ (by pm_omega))],
            hraw (32 * j + t) (by pm_omega)])
        (by rwa [hlen256]) (by rwa [hlen256]) (by rwa [hlen256]) hA1 hscr1 rfl fun c2 hA2 hscr2 hxA2 hxS2 hxF2 => ?_
      have hxS2' : c2.data.regs xS = S := hxS2.trans hxS1
      have hxF2' : c2.data.regs xF = k + 1 := hxF2.trans (hxF1.trans hxF)
      have hfS32 : Fits w (S + 32) := fits_mono hfS (by pm_omega)
      pm_csym_end_ns (by simpa using hbB.right.right : BlockAt p (o + 49)
          (const32 u5 ++ ([.bin .add xS xS u5, .const u4 1, .bin .sub xF xF u4, .const u4 0] : RIs)))
        [const32] [hxS2', hxF2'] => c3 hq3 hr3 hm3
      exact ⟨by pm_omega, by rw [show 32 * (8 - k) = 32 * j + 32 by pm_omega]; exact appendSt17_csym hA2 hq3 hr3 hm3,
        ksA_trans hscr2 (ksA_mem hm3), (csym_reg_keep hr3 xA).trans (hxA2.trans hxA1),
        by csym_reg hr3 [hxS2']; pm_omega, by csym_reg hr3 [hxF2']; pm_omega, by csym_reg hr3 []⟩
  exact detTAt_mono (hLoop 8 cInit ⟨le_rfl, by simpa using appendSt17_csym hA0 hqI hrI hmI, ksA_mem hmI,
      (csym_reg_keep hrI xA).trans hxA0, by rw [csym_reg_keep hrI xS, hxS0]; pm_omega,
      by csym_reg hrI [], by csym_reg hrI []⟩)
    (fun _ ⟨_, hA, hscr, hxA, hxS, _⟩ => ⟨by simpa [List.take_of_length_le (by pm_omega : raw.length ≤ 256)] using hA, hscr, hxA, hxS⟩)
    rfl (by pm_omega) le_rfl

private theorem natBody_length_eq (bs : List Bool) : (bs.flatMap fun b => [true, b]).length = 2 * bs.length := by
  induction bs with | nil => rfl | cons _ _ ih => simp [List.flatMap_cons, ih]; pm_omega

private theorem natEnc_getElem (bs : List Bool) (j : Nat) (hj : j < bs.length) :
    ((bs.flatMap fun b => [true, b]) ++ [false, false])[2 * j]'(by rw [List.length_append, natBody_length_eq]; simp; pm_omega) = true ∧
    ((bs.flatMap fun b => [true, b]) ++ [false, false])[2 * j + 1]'(by rw [List.length_append, natBody_length_eq]; simp; pm_omega) = bs[j]'hj := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons b bs ih =>
    rcases j with _ | j
    · exact ⟨rfl, rfl⟩
    · have heq : ((b :: bs).flatMap fun x => [true, x]) ++ [false, false] =
          [true, b] ++ ((bs.flatMap fun x => [true, x]) ++ [false, false]) := by simp [List.flatMap_cons]
      have ⟨h0, h1⟩ := ih j (by simp only [List.length_cons] at hj; pm_omega)
      refine ⟨?_, ?_⟩ <;>
        (simp only [heq]; rw [List.getElem_append_right (by simp; try pm_omega)]
         simpa [show 2 * (j + 1) - 2 = 2 * j by pm_omega, show 2 * (j + 1) + 1 - 2 = 2 * j + 1 by pm_omega])

private theorem natEnc_end (bs : List Bool) :
    ((bs.flatMap fun b => [true, b]) ++ [false, false])[2 * bs.length]'(by rw [List.length_append, natBody_length_eq]; simp) = false ∧
    ((bs.flatMap fun b => [true, b]) ++ [false, false])[2 * bs.length + 1]'(by rw [List.length_append, natBody_length_eq]; simp) = false :=
  ⟨by rw [List.getElem_append_right (by rw [natBody_length_eq]),
      getElem_idx_eq [false, false] (show 2 * bs.length - _ = 0 by rw [natBody_length_eq]; pm_omega) (by rw [natBody_length_eq]; simp)]; rfl,
   by rw [List.getElem_append_right (by rw [natBody_length_eq]; pm_omega),
      getElem_idx_eq [false, false] (show 2 * bs.length + 1 - _ = 1 by rw [natBody_length_eq]; pm_omega) (by rw [natBody_length_eq]; simp)]; rfl⟩

private theorem natMask16_testBit (t : Nat) : natMask16.testBit t = decide (t < 32 ∧ t % 2 = 0) := by
  by_cases ht : t < 32
  · interval_cases t <;> decide
  · rw [testBit_false_of_lt_pow (by decide : natMask16 < 2 ^ 32) (by pm_omega)]; simp [ht]

private theorem probe16_natMask {w a S : Nat} {mem : Nat → Nat} (hw0 : 0 < w) (hw32 : 32 ≤ w)
    (n S0 j : Nat) (hS : S = S0 + 2 * j)
    (hbs : ∀ i (hi : i < (BitCodec.encode n).length), sb w mem a (S0 + i) = (BitCodec.encode n)[i]'hi) :
    (j + 16 ≤ (natToBits n).length → (rdVal w (mem (a + S / w)) (mem (a + S / w + 1)) (S % w) 32 &&& natMask16) = natMask16) ∧
    (j ≤ (natToBits n).length → (natToBits n).length < j + 16 →
      (rdVal w (mem (a + S / w)) (mem (a + S / w + 1)) (S % w) 32 &&& natMask16) < natMask16) := by
  have henc_eq : BitCodec.encode n = ((natToBits n).flatMap fun b => [true, b]) ++ [false, false] := rfl
  have henc_len : (BitCodec.encode n).length = 2 * (natToBits n).length + 2 := by
    rw [henc_eq, List.length_append, natBody_length_eq]; simp
  refine ⟨fun hj16 => Nat.eq_of_testBit_eq fun t => by
    rw [Nat.testBit_and, natMask16_testBit]; by_cases ht : t < 32 ∧ t % 2 = 0
    · simp only [ht, and_self, decide_true, Bool.and_true]
      rw [rdVal_sb hw0 mem a S 32 t hw32 ht.1, hS, show S0 + 2 * j + t = S0 + 2 * (j + t / 2) by pm_omega,
        hbs (2 * (j + t / 2)) (by rw [henc_len]; pm_omega)]; simp only [henc_eq]; exact (natEnc_getElem _ _ (by pm_omega)).1
    · simp [ht],
  fun hjle hjlt => lt_of_le_of_ne Nat.and_le_right fun heq => by
    set r := (natToBits n).length - j; have hbit := congrArg (fun v => v.testBit (2 * r)) heq
    rw [Nat.testBit_and, natMask16_testBit, decide_eq_true (show 2 * r < 32 ∧ (2 * r) % 2 = 0 by pm_omega), Bool.and_true,
      rdVal_sb hw0 mem a S 32 (2 * r) hw32 (by pm_omega), hS,
      show S0 + 2 * j + 2 * r = S0 + 2 * (natToBits n).length by pm_omega,
      hbs (2 * (natToBits n).length) (by rw [henc_len]; pm_omega)] at hbit
    simp only [henc_eq] at hbit; rw [(natEnc_end _).1] at hbit; exact Bool.false_ne_true hbit⟩

theorem copyNat_detT (o B0 : Nat) (hb : BlockAt p o (copyNatCode o))
    (fp hp a S0 n : Nat) (out : List Bool) (m0 : Nat → Nat) (q0 : Nat) (hw : 64 ≤ w)
    (ha_lt : ∀ i, i < S0 + (BitCodec.encode n).length → a + i / w < hp)
    (hbits_in : ∀ i (hi : i < (BitCodec.encode n).length), sb w m0 a (S0 + i) = (BitCodec.encode n)[i]'hi)
    (hfS : Fits w (S0 + (BitCodec.encode n).length)) (hfP : Fits w (out.length + (BitCodec.encode n).length))
    (hfd : Fits w (hp + 17 + (out.length + (BitCodec.encode n).length) / w + 1))
    (hB : hp + 17 + (out.length + (BitCodec.encode n).length) / w + 1 < B0) :
    ∃ g, DetB (spec := spec) w M p o 187 (fun c => AppendSt17 w fp hp m0 q0 out c ∧ c.data.regs xA = a ∧ c.data.regs xS = S0) g
      (fun c c' => (AppendSt17 w fp hp m0 q0 (out ++ BitCodec.encode n) c' ∧ KeepScrAll hp c c' ∧
        c'.data.regs xA = a ∧ c'.data.regs xS = S0 + (BitCodec.encode n).length) ∧ TouchedBelow B0 c c')
      (54 * ((natToBits n).length / 16) + 810) := by
  have hw0 : 0 < w := by pm_omega
  set nb := natToBits n; set Mlen := nb.length; set encN := BitCodec.encode n
  have henc_eq : encN = (nb.flatMap fun b => [true, b]) ++ [false, false] := rfl
  have henc_len : encN.length = 2 * Mlen + 2 := by rw [henc_eq, List.length_append, natBody_length_eq]; rfl
  set Q := Mlen / 16; set R := Mlen % 16
  have hbits_m : ∀ {mem : Nat → Nat}, (∀ x < hp, mem x = m0 x) →
      ∀ i (hi : i < encN.length), sb w mem a (S0 + i) = encN[i]'hi := fun hlow i hi => by
    unfold sb; rw [hlow _ (ha_lt (S0 + i) (by pm_omega))]; exact hbits_in i hi
  have hrd2_val : ∀ (idx : Nat) (mem : Nat → Nat), idx ≤ Mlen → (∀ x < hp, mem x = m0 x) →
      rdVal w (mem (a + (S0 + 2 * idx) / w)) (mem (a + (S0 + 2 * idx) / w + 1)) ((S0 + 2 * idx) % w) 2 =
        if h : idx < Mlen then 1 + 2 * (nb[idx]'h).toNat else 0 := fun idx mem hidx hlow_m => by
    have hget : ∀ d (hd : d < 2), sb w mem a (S0 + 2 * idx + d) = encN[2 * idx + d]'(by rw [henc_len]; pm_omega) := fun d hd => by
      rw [show S0 + 2 * idx + d = S0 + (2 * idx + d) by pm_omega]; exact hbits_m hlow_m _ _
    split_ifs with hlt
    · exact rdVal_eq_of_sb hw0 (by pm_omega) (by cases nb[idx]'hlt <;> decide) fun d hd => by
        rw [hget d hd]; simp only [henc_eq]; interval_cases d
        · rw [getElem_idx_eq _ (Nat.add_zero _) _, (natEnc_getElem nb idx hlt).1]; cases nb[idx]'hlt <;> decide
        · rw [(natEnc_getElem nb idx hlt).2]; cases nb[idx]'hlt <;> decide
    · obtain rfl : idx = Mlen := by pm_omega
      exact rdVal_eq_of_sb hw0 (by pm_omega) (by decide) fun d hd => by
        rw [hget d hd]; simp only [henc_eq]; interval_cases d
        · rw [getElem_idx_eq _ (Nat.add_zero _) _, (natEnc_end nb).1]; rfl
        · rw [(natEnc_end nb).2]; rfl
  refine detTAt_intro fun c0 ⟨hA0, hxA0, hxS0⟩ => ?_
  let Inv (m : Nat) (c : RAMCfg numRegs) : Prop :=
    AppendSt17 w fp hp m0 q0 (out ++ encN.take m) c ∧ KeepScrAll hp c0 c ∧ c.data.regs xA = a ∧ c.data.regs xS = S0 + m
  let rdV (c : RAMCfg numRegs) (m k : Nat) : Nat :=
    rdVal w (c.data.mem (a + (S0 + m) / w)) (c.data.mem (a + (S0 + m) / w + 1)) ((S0 + m) % w) k
  have hbPre : BlockAt p o copyNatPre := hb.left
  have hbFast : BlockAt p (o + 38) (copyNatFastLoop (o + 38)) := by simpa [copyNatCode] using hb.right.left
  have hbProbeT : BlockAt p (o + 92) copyNatTailProbe := by simpa [copyNatCode, Nat.add_assoc] using hb.right.right.left
  have hbTail : BlockAt p (o + 120) (copyNatTailLoop (o + 120)) := by simpa [copyNatCode, Nat.add_assoc] using hb.right.right.right.left
  have hbEnd : BlockAt p (o + 168) (([.const u3 0] : RIs) ++ (emitField17Code 2 ++ ([.const u4 2, .bin .add xS xS u4] : RIs))) := by
    simpa [copyNatCode, Nat.add_assoc] using hb.right.right.right.right
  have runP32 : ∀ {oP L T m : Nat} {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop},
      BlockAt p oP (rdKCode 4 8 ++ ([.bin .and u2 u3 xF] : RIs)) → Inv m c → c.data.regs xF = natMask16 → m < encN.length → 28 ≤ L → 28 ≤ T →
      (∀ c', Inv m c' → c'.data.regs xF = natMask16 → c'.data.regs u3 = rdV c' m 32 → c'.data.regs u2 = (c'.data.regs u3 &&& natMask16) →
        DetTAt (spec := spec) w M p (oP + 28) (L - 28) c' Post (T - 28) B0) → DetTAt (spec := spec) w M p oP L c Post T B0 :=
    fun {_ _ _ m _ _} hbP ⟨hA, hscr, hxA, hxS⟩ hxF hm hL hT hCont =>
      app17_rdKT hbP.left hw (by decide) (by decide) (by decide) (fits_src_word (ha_lt (S0 + m) (by pm_omega)) hfd)
        (fits_mono hfS (by pm_omega)) (by have := ha_lt (S0 + m) (by pm_omega); have := Nat.zero_le ((out.length + encN.length) / w); pm_omega)
        hA hscr hxA hxS fun c1 hA1 hscr1 hxA1 hxS1 hxF1 hu3_1 => by
        have hxF1' : c1.data.regs xF = natMask16 := hxF1.trans hxF
        have hband : Fits w (c1.data.regs u3 &&& natMask16) := lt_of_le_of_lt Nat.and_le_right (fits_64 hw (by decide))
        pm_csym_step_ns 1 (by simpa only [rdKCode_length] using hbP.right : BlockAt p (_ + 27) [.bin .and u2 u3 xF]) [hxF1'] => c2 hq2 hr2 hm2
        exact detTAt_reidx (hCont c2 ⟨appendSt17_csym hA1 hq2 hr2 hm2, ksA_trans hscr1 (ksA_mem hm2),
          (csym_reg_keep hr2 xA).trans hxA1, (csym_reg_keep hr2 xS).trans hxS1⟩
          ((csym_reg_keep hr2 xF).trans hxF1') ((csym_reg_keep hr2 u3).trans (by dsimp only [rdV]; rw [hm2]; exact hu3_1))
          (by rw [csym_reg_keep hr2 u3]; csym_reg hr2 [hxF1'])) (by pm_omega) (by pm_omega) (by pm_omega)
  have runP2 : ∀ {oP L T m : Nat} {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop},
      BlockAt p oP copyNatTailProbe → Inv m c → m < encN.length → 28 ≤ L → 28 ≤ T →
      (∀ c', Inv m c' → c'.data.regs u3 = rdV c' m 2 → c'.data.regs u4 = 0 →
        DetTAt (spec := spec) w M p (oP + 28) (L - 28) c' Post (T - 28) B0) → DetTAt (spec := spec) w M p oP L c Post T B0 :=
    fun {_ _ _ m _ _} hbP ⟨hA, hscr, hxA, hxS⟩ hm hL hT hCont =>
      app17_rdKT hbP.left hw (by decide) (by decide) (by decide) (fits_src_word (ha_lt (S0 + m) (by pm_omega)) hfd)
        (fits_mono hfS (by pm_omega)) (by have := ha_lt (S0 + m) (by pm_omega); have := Nat.zero_le ((out.length + encN.length) / w); pm_omega)
        hA hscr hxA hxS fun c1 hA1 hscr1 hxA1 hxS1 _ hu3_1 => by
        pm_csym_step_ns 1 (by simpa only [rdKCode_length] using hbP.right : BlockAt p (_ + 27) [.const u4 0]) [] => c2 hq2 hr2 hm2
        exact detTAt_reidx (hCont c2 ⟨appendSt17_csym hA1 hq2 hr2 hm2, ksA_trans hscr1 (ksA_mem hm2),
          (csym_reg_keep hr2 xA).trans hxA1, (csym_reg_keep hr2 xS).trans hxS1⟩
          ((csym_reg_keep hr2 u3).trans (by dsimp only [rdV]; rw [hm2]; exact hu3_1)) (by csym_reg hr2 [])) (by pm_omega) (by pm_omega) (by pm_omega)
  have hEnd : ∀ c, Inv (2 * Mlen) c → DetTAt (spec := spec) w M p (o + 168) 19 c (Inv encN.length) 19 B0 := fun c ⟨hA, hscr, hxA, hxS⟩ => by
    pm_csym_step_ns 1 hbEnd.left [] => c0' hq0' hr0' hm0'
    refine app17_emit2T (prefL := 2 * Mlen) (src := encN) (g2 := 0) (by simpa using hbEnd.right.left) hw (by decide) (by rw [henc_len])
      (fun t ht => by simp only [henc_eq]; interval_cases t
                      · rw [getElem_idx_eq _ (Nat.add_zero _) _, (natEnc_end nb).1]; rfl
                      · rw [(natEnc_end nb).2]; rfl)
      hfP hfd hB (appendSt17_csym hA hq0' hr0' hm0') (ksA_trans hscr (ksA_mem hm0')) (by csym_reg hr0' []) fun c1 hA1 hscr1 hxA1 hxS1 => ?_
    have hxS1' : c1.data.regs xS = S0 + 2 * Mlen := hxS1.trans ((csym_reg_keep hr0' xS).trans hxS)
    have hfSe : Fits w (S0 + 2 * Mlen + 2) := fits_mono hfS (by rw [henc_len]; pm_omega)
    pm_csym_end_ns (by simpa using hbEnd.right.right : BlockAt p (o + 185) [.const u4 2, .bin .add xS xS u4]) [hxS1'] => c2 hq2 hr2 hm2
    exact ⟨by rw [← henc_len] at hA1; exact appendSt17_csym hA1 hq2 hr2 hm2, ksA_trans hscr1 (ksA_mem hm2),
      (csym_reg_keep hr2 xA).trans (hxA1.trans ((csym_reg_keep hr0' xA).trans hxA)), by csym_reg hr2 [hxS1', henc_len]; pm_omega⟩
  obtain ⟨hbrT, hbTB, hjmpT⟩ := loopParts 46 hbTail rfl
  let TInv (k : Nat) (c : RAMCfg numRegs) : Prop :=
    k ≤ R ∧ Inv (2 * (16 * Q + (R - k))) c ∧ c.data.regs u3 = rdV c (2 * (16 * Q + (R - k))) 2 ∧ c.data.regs u4 = 0
  have hTail := esr_for_det (spec := spec) (M := M) (w := w) (tB := 46) B0 hbrT hjmpT TInv (fun _ _ _ h => h)
    (fun c ⟨_, hI, hu3, hu4⟩ => by
      have hidx_M : 16 * Q + (R - 0) = Mlen := by pm_omega
      rw [hidx_M] at hI hu3
      rw [show rdV c (2 * Mlen) 2 = 0 by dsimp only [rdV]; rw [hrd2_val Mlen c.data.mem le_rfl hI.1.2.2.2.2.2.2.2.2.1]; simp] at hu3
      simp [condHolds, hu3, hu4])
    (fun k c ⟨hk, ⟨hA, _⟩, hu3, hu4⟩ => by
      set idx := 16 * Q + (R - (k + 1)); have hidx_lt : idx < Mlen := by pm_omega
      have hu3_g2 : c.data.regs u3 = 1 + 2 * (nb[idx]'hidx_lt).toNat := by
        rw [hu3]; dsimp only [rdV]; rw [hrd2_val idx c.data.mem (le_of_lt hidx_lt) hA.2.2.2.2.2.2.2.2.1]; simp [hidx_lt]
      simp [condHolds, hu3_g2, hu4])
    fun k c ⟨hk, ⟨hA, hscr, hxA, hxS⟩, hu3, _⟩ => by
      set idx := 16 * Q + (R - (k + 1))
      have hidx_lt : idx < Mlen := by pm_omega
      have hidx_next : 16 * Q + (R - k) = idx + 1 := by pm_omega
      set g2 := 1 + 2 * (nb[idx]'hidx_lt).toNat
      have hu3_g2 : c.data.regs u3 = g2 := by
        rw [hu3]; dsimp only [rdV]; rw [hrd2_val idx c.data.mem (le_of_lt hidx_lt) hA.2.2.2.2.2.2.2.2.1]; simp [hidx_lt, g2]
      refine app17_emit2T (prefL := 2 * idx) (src := encN) (g2 := g2) hbTB.left hw (by dsimp [g2]; cases nb[idx]'hidx_lt <;> decide)
        (by rw [henc_len]; pm_omega)
        (fun t ht => by simp only [henc_eq]; interval_cases t
                        · rw [getElem_idx_eq _ (Nat.add_zero _) _, (natEnc_getElem nb idx hidx_lt).1]; dsimp [g2]; cases nb[idx]'hidx_lt <;> decide
                        · rw [(natEnc_getElem nb idx hidx_lt).2]; dsimp [g2]; cases nb[idx]'hidx_lt <;> decide)
        hfP hfd hB hA hscr hu3_g2 fun c1 hA1 hscr1 hxA1 hxS1 => ?_
      have hxS1' : c1.data.regs xS = S0 + 2 * idx := hxS1.trans hxS
      have hfS2 : Fits w (S0 + 2 * idx + 2) := fits_mono hfS (by rw [henc_len]; pm_omega)
      pm_csym_step_ns 2 (by simpa using hbTB.right.left : BlockAt p (o + 137) [.const u4 2, .bin .add xS xS u4]) [hxS1'] => c1s hqs hrs hms
      exact runP2 (m := 2 * (idx + 1)) (by simpa using hbTB.right.right)
        ⟨by rw [show 2 * (idx + 1) = 2 * idx + 2 by pm_omega]; exact appendSt17_csym hA1 hqs hrs hms,
         ksA_trans hscr1 (ksA_mem hms), (csym_reg_keep hrs xA).trans (hxA1.trans hxA), by csym_reg hrs [hxS1']; pm_omega⟩
        (by rw [henc_len]; pm_omega) (by pm_omega) (by pm_omega) fun c2 hI2 hu3_2 hu4_2 =>
        detTAt_done ⟨by pm_omega, by simpa [hidx_next] using hI2, by simpa [rdV, hidx_next] using hu3_2, hu4_2⟩
  obtain ⟨hbrF, hbFB, hjmpF⟩ := loopParts 52 hbFast rfl
  let FInv (k : Nat) (c : RAMCfg numRegs) : Prop :=
    k ≤ Q ∧ Inv (32 * (Q - k)) c ∧ c.data.regs xF = natMask16 ∧
    c.data.regs u3 = rdV c (32 * (Q - k)) 32 ∧ c.data.regs u2 = (c.data.regs u3 &&& natMask16)
  have hFast := esr_for_det (spec := spec) (M := M) (w := w) (tB := 52) B0 hbrF hjmpF FInv (fun _ _ _ h => h)
    (fun c ⟨_, hI, hxF, hu3, hu2⟩ => by
      simp only [Nat.sub_zero] at hI hu3
      have hlt := (probe16_natMask (a := a) (S := S0 + 32 * Q) hw0 (by pm_omega) n S0 (16 * Q) (by pm_omega)
        (hbits_m hI.1.2.2.2.2.2.2.2.2.1)).2 (by dsimp [Q, Mlen, nb]; pm_omega) (by dsimp [Q, Mlen, nb]; pm_omega)
      simp [condHolds, hu2, hu3, rdV, hxF, hlt])
    (fun k c ⟨hk, ⟨hA, _⟩, hxF, hu3, hu2⟩ => by
      have heq := (probe16_natMask (a := a) (S := S0 + 32 * (Q - (k + 1))) hw0 (by pm_omega) n S0 (16 * (Q - (k + 1))) (by pm_omega)
        (hbits_m hA.2.2.2.2.2.2.2.2.1)).1 (by dsimp [Q, Mlen, nb] at hk ⊢; pm_omega)
      simp [condHolds, hu2, hu3, rdV, hxF, heq])
    fun k c ⟨hk, ⟨hA, hscr, hxA, hxS⟩, hxF, hu3, _⟩ => by
      set q := Q - (k + 1)
      have hq_next : Q - k = q + 1 := by pm_omega
      have hbs_c := hbits_m hA.2.2.2.2.2.2.2.2.1
      have hFB_r : BlockAt p (o + 58) ((const32 u5 ++ ([.bin .add xS xS u5] : RIs)) ++ (rdKCode 4 8 ++ ([.bin .and u2 u3 xF] : RIs))) := by
        simpa [List.append_assoc] using hbFB.right
      refine app17_emit32T (prefL := 32 * q) (src := encN) (g32 := c.data.regs u3) hbFB.left hw
        (by rw [hu3]; exact rdVal_lt _ _ _ 32 (by pm_omega)) (by rw [henc_len]; pm_omega)
        (fun t ht => by
          rw [hu3, rdVal_sb hw0 c.data.mem a (S0 + 32 * q) 32 t (by pm_omega) ht,
            show S0 + 32 * q + t = S0 + (32 * q + t) by pm_omega, hbs_c _ (by rw [henc_len]; pm_omega)])
        hfP hfd hB hA hscr rfl fun c1 hA1 hscr1 hxA1 hxS1 hxF1 => ?_
      have hxS1' : c1.data.regs xS = S0 + 32 * q := hxS1.trans hxS
      have hfSq : Fits w (S0 + 32 * q + 32) := fits_mono hfS (by rw [henc_len]; pm_omega)
      pm_csym_step_ns 5 hFB_r.left [const32] [hxS1'] => c1s hqs hrs hms
      exact runP32 (m := 32 * (q + 1)) (by simpa [const32] using hFB_r.right)
        ⟨by rw [show 32 * (q + 1) = 32 * q + 32 by pm_omega]; exact appendSt17_csym hA1 hqs hrs hms,
         ksA_trans hscr1 (ksA_mem hms), (csym_reg_keep hrs xA).trans (hxA1.trans hxA), by csym_reg hrs [hxS1']; pm_omega⟩
        ((csym_reg_keep hrs xF).trans (hxF1.trans hxF)) (by rw [henc_len]; pm_omega) (by pm_omega) (by pm_omega) fun c2 hI2 hxF2 hu3_2 hu2_2 =>
        detTAt_done ⟨by pm_omega, by simpa [hq_next] using hI2, hxF2, by simpa [rdV, hq_next] using hu3_2, hu2_2⟩
  have hR_lt16 : R < 16 := Nat.mod_lt _ (by decide)
  pm_csym_step_ns 10 hbPre.left [loadNatMask16] [] => cM hqM hrM hmM
  refine runP32 (m := 0) (by simpa [loadNatMask16] using hbPre.right)
    ⟨by simpa using appendSt17_csym hA0 hqM hrM hmM, ksA_mem hmM,
     (csym_reg_keep hrM xA).trans hxA0, by rw [csym_reg_keep hrM xS, hxS0]; pm_omega⟩
    (by csym_reg hrM []; rfl) (by rw [henc_len]; pm_omega) (by pm_omega) (by pm_omega) fun c1 hI1 hxF1 hu3_1 hu2_1 =>
    detTAt_step (hFast Q c1 ⟨le_rfl, by simpa using hI1, hxF1, by simpa using hu3_1, hu2_1⟩) (by pm_omega)
      (fun c2 ⟨_, hI2, _⟩ =>
        runP2 (m := 32 * Q) hbProbeT (by simpa using hI2) (by rw [henc_len]; pm_omega) (by pm_omega) (by pm_omega) fun c3 hI3 hu3_3 hu4_3 =>
          detTAt_step (hTail R c3 ⟨le_rfl, by simpa [show 2 * (16 * Q) = 32 * Q by pm_omega] using hI3,
              by simpa [show 2 * (16 * Q) = 32 * Q by pm_omega] using hu3_3, hu4_3⟩) (by pm_omega)
            (fun c4 ⟨_, hI4, _⟩ => detTAt_mono (hEnd c4 (by simpa [show 16 * Q + R = Mlen by pm_omega] using hI4))
              (fun _ ⟨hA, h⟩ => ⟨by simpa only [List.take_length] using hA, h⟩) rfl (by pm_omega) le_rfl)
            (by pm_omega) (by pm_omega)) (by pm_omega) (by pm_omega)

end StageCCopierSpecs

/-! ## 4. Pure wire & bit-stream decomposition of `e2eEncodeSessionRecord` -/

section WireDecomp

theorem encode_pk_eq (pk : PublicKey) : BitCodec.encode pk = pk.bytes.toList.flatMap BitCodec.encode := rfl
theorem encode_idKey_eq (ik : IdentityKey) : BitCodec.encode ik = ik.publicKey.bytes.toList.flatMap BitCodec.encode := rfl
theorem encode_privKey_eq (sk : PrivateKey) : BitCodec.encode sk = sk.bytes.toList.flatMap BitCodec.encode := rfl
theorem encode_bv256_keyToBytes32 (k : BitVec 256) : BitCodec.encode k = (keyToBytes32 k).flatMap BitCodec.encode :=
  (encode_privateKey_keyToBytesVec32 k).symm
theorem keyToBytes32_length (k : BitVec 256) : (keyToBytes32 k).length = 32 := by unfold keyToBytes32; rw [List.length_ofFn]

private theorem leb_32 : leb 32 = [0x20#8] := by rw [leb_lt128 (by decide)]
private theorem leb_33 : leb 33 = [0x21#8] := by rw [leb_lt128 (by decide)]
private theorem leb_35 : leb 35 = [0x23#8] := by rw [leb_lt128 (by decide)]
private theorem leb_1569 : leb 1569 = [0xa1#8, 0x0c#8] := by rw [leb_ge128 (by decide), leb_lt128 (by decide)]

private theorem bytesField_pk_eq (t : Nat) (ht : t * 8 + 2 < 128) (pk : PublicKey) :
    bytesField t pk.serialize = [BitVec.ofNat 8 (t * 8 + 2), 0x21#8, 0x05#8] ++ pk.bytes.toList := by
  rw [bytesField_eq t _ ht]; change bytesFld _ (0x05#8 :: pk.bytes.toList) = _; simp [bytesFld, lenFld, leb_33]

private theorem bytesField_len32_eq (t : Nat) (ht : t * 8 + 2 < 128) (bs : List (BitVec 8)) (hl : bs.length = 32) :
    bytesField t bs = [BitVec.ofNat 8 (t * 8 + 2), 0x20#8] ++ bs := by
  have hne : bs ≠ [] := fun h => by simp [h] at hl
  rw [bytesField_eq t _ ht]; simp [bytesFld, hne, lenFld, hl, leb_32]

theorem encChainKey_eq (ck : ChainKey) : encChainKey ck = u32Fld 0x08#8 ck.index.toNat ++ ([0x12#8, 0x20#8] ++ keyToBytes32 ck.key) := by
  simp only [encChainKey, uint32Field_eq 1 ck.index (by decide), bytesField_len32_eq 2 (by decide) _ (keyToBytes32_length ck.key)]

theorem encChainKey_length (ck : ChainKey) : (encChainKey ck).length = 34 + u32FldLen ck.index.toNat := by
  rw [encChainKey_eq, List.length_append, List.length_append, keyToBytes32_length, u32Fld_length]; simp; pm_omega

private theorem msg3_ck_eq (ck : ChainKey) :
    msgField 3 (some (encChainKey ck)) =
      [0x1a#8, BitVec.ofNat 8 (34 + u32FldLen ck.index.toNat)] ++ u32Fld 0x08#8 ck.index.toNat ++ ([0x12#8, 0x20#8] ++ keyToBytes32 ck.key) := by
  have := u32FldLen_le_6 ck.index.isLt
  rw [msgField_some_eq 3 _ (by decide), lenFld, encChainKey_length,
    Nat.mod_eq_of_lt (by pm_omega : 34 + u32FldLen ck.index.toNat < 2 ^ 64), leb_lt128 (by pm_omega), encChainKey_eq]; simp

theorem encMessageKey_eq (mk : MessageKeyGenerator) :
    lenField 4 (encMessageKey mk) = lenFld 0x22#8 (u32Fld 0x08#8 mk.counter.toNat ++ bytesFld 0x2a#8 mk.seed) := by
  rw [lenField_eq 4 _ (by decide)]; congr 1
  simp only [encMessageKey, uint32Field_eq 1 mk.counter (by decide), bytesField_eq 5 mk.seed (by decide)]

theorem encSenderChain_msg_eq (sc : SenderChain) :
    msgField 6 (some (encSenderChain sc)) =
      [0x32#8, BitVec.ofNat 8 (105 + u32FldLen sc.chainKey.index.toNat), 0x0a#8, 0x21#8, 0x05#8] ++ sc.ratchetKey.publicKey.bytes.toList ++
      ([0x12#8, 0x20#8] ++ sc.ratchetKey.privateKey.bytes.toList) ++
      ([0x1a#8, BitVec.ofNat 8 (34 + u32FldLen sc.chainKey.index.toNat)] ++ u32Fld 0x08#8 sc.chainKey.index.toNat ++ ([0x12#8, 0x20#8] ++ keyToBytes32 sc.chainKey.key)) := by
  have := u32FldLen_le_6 sc.chainKey.index.isLt
  have hpk_l : sc.ratchetKey.publicKey.bytes.toList.length = 32 := sc.ratchetKey.publicKey.bytes.2
  have hsk_l : sc.ratchetKey.privateKey.bytes.toList.length = 32 := sc.ratchetKey.privateKey.bytes.2
  have hsc_eq : encSenderChain sc = ([0x0a#8, 0x21#8, 0x05#8] ++ sc.ratchetKey.publicKey.bytes.toList) ++
      ([0x12#8, 0x20#8] ++ sc.ratchetKey.privateKey.bytes.toList) ++
      ([0x1a#8, BitVec.ofNat 8 (34 + u32FldLen sc.chainKey.index.toNat)] ++ u32Fld 0x08#8 sc.chainKey.index.toNat ++ ([0x12#8, 0x20#8] ++ keyToBytes32 sc.chainKey.key)) := by
    simp only [encSenderChain, bytesField_pk_eq 1 (by decide), bytesField_len32_eq 2 (by decide) _ hsk_l, msg3_ck_eq, List.append_assoc]
  have hsc_len : (encSenderChain sc).length = 105 + u32FldLen sc.chainKey.index.toNat := by
    rw [hsc_eq]; simp only [List.length_append, List.length_cons, List.length_nil, hpk_l, hsk_l, keyToBytes32_length, u32Fld_length]; pm_omega
  rw [msgField_some_eq 6 _ (by decide), lenFld, hsc_len,
    Nat.mod_eq_of_lt (by pm_omega : 105 + u32FldLen sc.chainKey.index.toNat < 2 ^ 64), leb_lt128 (by pm_omega), hsc_eq]
  simp [List.append_assoc]

theorem encReceiverChain_eq (rc : ReceiverChain) :
    lenField 7 (encReceiverChain rc) =
      lenFld 0x3a#8
        (([0x0a#8, 0x21#8, 0x05#8] ++ rc.senderRatchetKey.bytes.toList) ++
         (match rc.chainKey with
          | none => []
          | some ck => [0x1a#8, BitVec.ofNat 8 (34 + u32FldLen ck.index.toNat)] ++ u32Fld 0x08#8 ck.index.toNat ++ ([0x12#8, 0x20#8] ++ keyToBytes32 ck.key)) ++
         (rc.messageKeys.map fun mk => lenFld 0x22#8 (u32Fld 0x08#8 mk.counter.toNat ++ bytesFld 0x2a#8 mk.seed)).flatten) := by
  rw [lenField_eq 7 _ (by decide)]; congr 1
  have hck : msgField 3 (rc.chainKey.map encChainKey) = (match rc.chainKey with
      | none => []
      | some ck => [0x1a#8, BitVec.ofNat 8 (34 + u32FldLen ck.index.toNat)] ++ u32Fld 0x08#8 ck.index.toNat ++ ([0x12#8, 0x20#8] ++ keyToBytes32 ck.key)) := by
    cases rc.chainKey with | none => rfl | some ck => exact msg3_ck_eq ck
  simp only [encReceiverChain, bytesField_pk_eq 1 (by decide), hck, List.map_congr_left fun mk _ => encMessageKey_eq mk]

private theorem u8Vec_toList_eq (K : Nat) (bs : List UInt8) :
    (u8Vec K bs).toList = (ofU8 bs).take K ++ List.replicate (K - (ofU8 bs).length) 0#8 := by
  simp only [u8Vec, fitVec, List.Vector.toList_mk, List.take_append, List.take_replicate,
    Nat.min_eq_left (Nat.sub_le K (ofU8 bs).length)]

theorem encode_e2eEncodeSessionRecord_eq {ℓ : Nat} {Pt : Type}
    (regIdA regIdB bobRemoteRegId : BitVec 32) (hdr : (hdrT (ℓ := ℓ) (Pt := Pt)).denote) (g : GhostState Bytes) :
    BitCodec.encode (e2eEncodeSessionRecord ((regIdA, (regIdB, (bobRemoteRegId, hdr))), g)) =
      ((partyToBool g.party :: fl ((encodeRecordUnderExtras (e2eRecordExtras regIdA regIdB bobRemoteRegId (hdrOfV hdr)) g).take recCapBytes)) ++ [false]) ++
      BitCodec.encode g.epoch ++
      ((((g.session.receiverChains.map (·.senderRatchetKey)).zip g.chainEpochs).flatMap fun p => true :: (BitCodec.encode p.1 ++ BitCodec.encode p.2)) ++ [false]) := by
  have hp_enc : BitCodec.encode g.party = [partyToBool g.party] := by cases g.party <;> rfl
  simp only [e2eEncodeSessionRecord, binStateOfUnderExtras, EpochGhost.ofGhost, show 32 * 24000 = recCapBytes from rfl]
  change BitCodec.encode g.party ++
    (BitCodec.encode ((encodeRecordUnderExtras (e2eRecordExtras regIdA regIdB bobRemoteRegId (hdrOfV hdr)) g).take recCapBytes) ++
      (BitCodec.encode g.epoch ++ BitCodec.encode ((g.session.receiverChains.map (·.senderRatchetKey)).zip g.chainEpochs))) = _
  rw [hp_enc, encode_eq_fl, encodeList_eq_flatMap]; simp only [List.cons_append, List.nil_append, List.append_assoc]; rfl

end WireDecomp

/-! ## 5. Composable bit-slice predicate (`SliceAt`) and `GhostState Bytes` stream layout -/

section SliceAndWire

/-- Packed bit-slice `seg` starting at bit offset `S` from word base `a` below `hp`. -/
@[expose] def SliceAt (w : Nat) (m : Nat → Nat) (a hp S : Nat) (seg : List Bool) : Prop :=
  Fits w (S + seg.length) ∧ (∀ i, i < S + seg.length → a + i / w < hp) ∧
  (∀ i (hi : i < seg.length), sb w m a (S + i) = seg[i]'hi)

theorem SliceAt.of_blob {w hb hp p : Nat} {m : Nat → Nat} {bs : List Bool}
    (hw0 : 0 < w) (hblob : BlobAt w m hb hp p bs) (hf : Fits w bs.length) :
    SliceAt w m (p + 1) hp 0 bs := by
  obtain ⟨_, _, hp_top, hunp⟩ := hblob
  have hsb := (unpackWords_eq_iff_sb hw0 m (p + 1) bs).mp hunp
  exact ⟨by simpa using hf, fun i hi => by have := div_lt_wordsFor hw0 (by pm_omega : i < bs.length); pm_omega,
    fun i hi => by simpa using hsb i hi⟩

theorem SliceAt.left {w a hp S : Nat} {m : Nat → Nat} {s1 s2 : List Bool}
    (h : SliceAt w m a hp S (s1 ++ s2)) : SliceAt w m a hp S s1 := by
  obtain ⟨hf, ha, hbs⟩ := h; rw [List.length_append] at hf ha
  exact ⟨fits_mono hf (by pm_omega), fun i hi => ha i (by pm_omega),
    fun i hi => by rw [hbs i (by rw [List.length_append]; pm_omega), List.getElem_append_left hi]⟩

theorem SliceAt.right {w a hp S : Nat} {m : Nat → Nat} {s1 s2 : List Bool}
    (h : SliceAt w m a hp S (s1 ++ s2)) : SliceAt w m a hp (S + s1.length) s2 := by
  obtain ⟨hf, ha, hbs⟩ := h; rw [List.length_append] at hf ha
  exact ⟨by simpa only [Nat.add_assoc] using hf, fun i hi => ha i (by pm_omega), fun i hi => by
    have h1 := hbs (s1.length + i) (by rw [List.length_append]; pm_omega)
    rw [← Nat.add_assoc] at h1; rw [h1, List.getElem_append_right (by pm_omega)]; simp⟩

theorem SliceAt.mono_hp {w a hp hp' S : Nat} {m : Nat → Nat} {seg : List Bool}
    (h : SliceAt w m a hp S seg) (hle : hp ≤ hp') : SliceAt w m a hp' S seg :=
  ⟨h.1, fun i hi => lt_of_lt_of_le (h.2.1 i hi) hle, h.2.2⟩
theorem SliceAt.ext_mem {w a hp S : Nat} {m m' : Nat → Nat} {seg : List Bool}
    (h : SliceAt w m a hp S seg) (hm : ∀ x, x < hp → m' x = m x) : SliceAt w m' a hp S seg :=
  ⟨h.1, h.2.1, fun i hi => by unfold sb; rw [hm _ (h.2.1 (S + i) (by pm_omega))]; exact h.2.2 i hi⟩
theorem SliceAt.fits_addr1 {w a hp S : Nat} {m : Nat → Nat} {seg : List Bool}
    (h : SliceAt w m a hp S seg) (hne : 0 < seg.length) (hfh : Fits w hp) : Fits w (a + S / w + 1) := by
  have hlt := h.2.1 S (by pm_omega); exact fits_mono hfh (by generalize a + S / w = q at hlt ⊢; pm_omega)
theorem SliceAt.fits_addr0 {w a hp S : Nat} {m : Nat → Nat} {seg : List Bool}
    (h : SliceAt w m a hp S seg) (hne : 0 < seg.length) (hfh : Fits w hp) : Fits w (a + S / w) :=
  fits_mono (h.fits_addr1 hne hfh) (by pm_omega)
theorem rdBit_of_slice {w a hp S : Nat} {m : Nat → Nat} {b : Bool}
    (h : SliceAt w m a hp S [b]) : (sb w m a S).toNat = b.toNat := by
  have hb0 := h.2.2 0 (by simp); simpa using congrArg Bool.toNat hb0

theorem rd32_of_slice {w a hp S : Nat} {m : Nat → Nat} (hw : 64 ≤ w) (v : BitVec 32)
    (h : SliceAt w m a hp S (BitCodec.encode v)) :
    rdVal w (m (a + S / w)) (m (a + S / w + 1)) (S % w) 32 = v.toNat := by
  have hw0 : 0 < w := by pm_omega
  have hlen : (BitCodec.encode v).length = 32 := encode_bv_length v
  apply Nat.eq_of_testBit_eq; intro t; by_cases ht : t < 32
  · rw [rdVal_sb hw0 m a S 32 t (by pm_omega) ht, h.2.2 t (by rw [hlen]; exact ht)]
    simp only [BitCodec.encode, List.getElem_ofFn]; rw [BitVec.getLsbD_eq_getElem ht, BitVec.getElem_eq_testBit_toNat]
  · rw [testBit_false_of_lt_pow (rdVal_lt _ _ _ 32 (by pm_omega)) (by pm_omega), testBit_false_of_lt_pow v.isLt (by pm_omega)]

theorem encode_pk_len (pk : PublicKey) : (BitCodec.encode pk).length = 256 := by
  change (pk.bytes.toList.flatMap BitCodec.encode).length = 256; rw [flatMap_enc8_length, List.Vector.toList_length]
theorem encode_idKey_len (ik : IdentityKey) : (BitCodec.encode ik).length = 256 := encode_pk_len ik.publicKey
theorem encode_privKey_len (sk : PrivateKey) : (BitCodec.encode sk).length = 256 := by
  change (sk.bytes.toList.flatMap BitCodec.encode).length = 256; rw [flatMap_enc8_length, List.Vector.toList_length]
theorem encode_ghostState_eq (g : GhostState Bytes) :
    BitCodec.encode g = [partyToBool g.party] ++ (BitCodec.encode g.session.sessionVersion ++ (BitCodec.encode g.session.localIdentity ++
      (BitCodec.encode g.session.remoteIdentity ++ (BitCodec.encode g.session.rootKey ++ (BitCodec.encode g.session.previousCounter ++
        (BitCodec.encode g.session.senderChain ++ (BitCodec.encode g.session.receiverChains ++ ([g.session.pendingPreKey] ++
          ((fl g.session.pqRatchetState ++ [false]) ++ (BitCodec.encode g.epoch ++ BitCodec.encode g.chainEpochs)))))))))) := by
  have hp : BitCodec.encode g.party = [partyToBool g.party] := by cases g.party <;> rfl
  change BitCodec.encode g.party ++ ((BitCodec.encode g.session.sessionVersion ++ (BitCodec.encode g.session.localIdentity ++
    (BitCodec.encode g.session.remoteIdentity ++ (BitCodec.encode g.session.rootKey ++ (BitCodec.encode g.session.previousCounter ++
      (BitCodec.encode g.session.senderChain ++ (BitCodec.encode g.session.receiverChains ++ (BitCodec.encode g.session.pendingPreKey ++
        BitCodec.encode g.session.pqRatchetState)))))))) ++ (BitCodec.encode g.epoch ++ BitCodec.encode g.chainEpochs)) = _
  rw [hp, show BitCodec.encode g.session.pendingPreKey = [g.session.pendingPreKey] from rfl, encode_eq_fl]; simp only [List.append_assoc]
theorem encode_opt_none {α : Type} [BitCodec α] : BitCodec.encode (none : Option α) = [false] := rfl
theorem encode_opt_some {α : Type} [BitCodec α] (x : α) : BitCodec.encode (some x) = [true] ++ BitCodec.encode x := rfl
theorem encode_senderChain_eq (sc : SenderChain) :
    BitCodec.encode sc = BitCodec.encode sc.ratchetKey.publicKey ++ (BitCodec.encode sc.ratchetKey.privateKey ++
      (BitCodec.encode sc.chainKey.key ++ BitCodec.encode sc.chainKey.index)) := by
  change (BitCodec.encode sc.ratchetKey.publicKey ++ BitCodec.encode sc.ratchetKey.privateKey) ++
    (BitCodec.encode sc.chainKey.key ++ BitCodec.encode sc.chainKey.index) = _
  simp only [List.append_assoc]
theorem encode_chainKey_eq (ck : ChainKey) : BitCodec.encode ck = BitCodec.encode ck.key ++ BitCodec.encode ck.index := rfl
theorem encode_receiverChain_eq (rc : ReceiverChain) :
    BitCodec.encode rc = BitCodec.encode rc.senderRatchetKey ++ (BitCodec.encode rc.chainKey ++ BitCodec.encode rc.messageKeys) := rfl
theorem encode_messageKey_eq (mk : MessageKeyGenerator) : BitCodec.encode mk = (fl mk.seed ++ [false]) ++ BitCodec.encode mk.counter := by
  change BitCodec.encode mk.seed ++ BitCodec.encode mk.counter = _; rw [encode_eq_fl]
theorem encode_list_nil {α : Type} [BitCodec α] : BitCodec.encode ([] : List α) = [false] := rfl
theorem encode_list_cons {α : Type} [BitCodec α] (x : α) (xs : List α) : BitCodec.encode (x :: xs) = [true] ++ (BitCodec.encode x ++ BitCodec.encode xs) := rfl

/-! ### Wire body definitions, metadata table predicates, and `< 2^w` length bound -/

@[expose] def mkWireBody (mk : MessageKeyGenerator) : List (BitVec 8) :=
  u32Fld 0x08#8 mk.counter.toNat ++ bytesFld 0x2a#8 mk.seed

@[expose] def rcWireBody (rc : ReceiverChain) : List (BitVec 8) :=
  ([0x0a#8, 0x21#8, 0x05#8] ++ rc.senderRatchetKey.bytes.toList) ++
  (match rc.chainKey with
   | none => []
   | some ck =>
     [0x1a#8, BitVec.ofNat 8 (34 + u32FldLen ck.index.toNat)] ++
       u32Fld 0x08#8 ck.index.toNat ++ ([0x12#8, 0x20#8] ++ keyToBytes32 ck.key)) ++
  (rc.messageKeys.map fun mk => lenFld 0x22#8 (mkWireBody mk)).flatten

/-- Per-`mk` 2-word metadata `[mkWireBody.length, mk.seed.length]` starting at `p`. -/
@[expose] def MkTableAt (m : Nat → Nat) : Nat → List MessageKeyGenerator → Prop
  | _, [] => True
  | p, mk :: mks => m p = (mkWireBody mk).length ∧ m (p + 1) = mk.seed.length ∧ MkTableAt m (p + 2) mks

/-- Word count of `RcTableAt` for `rcs`: `3` words per `rc` + `2` words per `mk`. -/
@[expose] def tblSize : List ReceiverChain → Nat
  | [] => 0
  | rc :: rcs => 3 + 2 * rc.messageKeys.length + tblSize rcs

/-- Per-`rc` metadata `[rcWireBody.length, S + 1, nextPtr]` + inline `MkTableAt` starting at `p`. -/
@[expose] def RcTableAt (m : Nat → Nat) : Nat → Nat → List ReceiverChain → Prop
  | _, _, [] => True
  | p, S, rc :: rcs =>
    let p_next := p + 3 + 2 * rc.messageKeys.length
    let S_next := S + 1 + (BitCodec.encode rc).length
    m p = (rcWireBody rc).length ∧ m (p + 1) = S + 1 ∧ m (p + 2) = p_next ∧
    MkTableAt m (p + 3) rc.messageKeys ∧ RcTableAt m p_next S_next rcs

theorem MkTableAt.ext {m m' : Nat → Nat} :
    ∀ (p : Nat) (mks : List MessageKeyGenerator),
      MkTableAt m p mks → (∀ x, p ≤ x → x < p + 2 * mks.length → m' x = m x) → MkTableAt m' p mks
  | _, [], _, _ => trivial
  | p, _ :: mks, ⟨h0, h1, hrest⟩, hm =>
    ⟨(hm p le_rfl (by simp only [List.length_cons]; pm_omega)).trans h0,
      (hm (p + 1) (by pm_omega) (by simp only [List.length_cons]; pm_omega)).trans h1,
      hrest.ext (p + 2) mks (fun x hx1 hx2 => hm x (by pm_omega) (by simp only [List.length_cons]; pm_omega))⟩

theorem RcTableAt.ext {m m' : Nat → Nat} :
    ∀ (p S : Nat) (rcs : List ReceiverChain),
      RcTableAt m p S rcs → (∀ x, p ≤ x → x < p + tblSize rcs → m' x = m x) → RcTableAt m' p S rcs
  | _, _, [], _, _ => trivial
  | p, S, rc :: rcs, ⟨h0, h1, h2, hmk, hrc⟩, hm =>
    ⟨(hm p le_rfl (by simp only [tblSize]; pm_omega)).trans h0,
      (hm (p + 1) (by pm_omega) (by simp only [tblSize]; pm_omega)).trans h1,
      (hm (p + 2) (by pm_omega) (by simp only [tblSize]; pm_omega)).trans h2,
      hmk.ext (p + 3) rc.messageKeys (fun x hx1 hx2 => hm x (by pm_omega) (by simp only [tblSize]; pm_omega)),
      hrc.ext (p + 3 + 2 * rc.messageKeys.length) (S + 1 + (BitCodec.encode rc).length) rcs
        (fun x hx1 hx2 => hm x (by pm_omega) (by simp only [tblSize]; pm_omega))⟩

/-- Unified handoff state between `stage0ACode` and `stageBCCode`: `RecOutSt` at `hp1`, scratch slots `hp1 + 1 .. 15`, and `RcTableAt` in `m1`. -/
structure Stage0APost (w fp hp0 hp1 : Nat) (m0 : Nat → Nat) (q0 a_g totLen : Nat)
    (isB : Bool) (pEk pKem mode remReg locReg spkU : Nat) (opkOpt : Option Nat) (pqspkU : Nat)
    (rcs : List ReceiverChain) (S_rcs : Nat) (c : RAMCfg numRegs) where
  m1 : Nat → Nat
  hRec : RecOutSt w fp hp1 m1 q0 isB [] c
  hxA : c.data.regs xA = a_g
  hxS : c.data.regs xS = 1
  hm0 : ∀ x, x < hp0 → m1 x = m0 x
  hRcTbl : RcTableAt m1 (hp0 + 16) S_rcs rcs
  s1 : c.data.mem (hp1 + 1) = a_g
  s2 : c.data.mem (hp1 + 2) = isB.toNat
  s3 : c.data.mem (hp1 + 3) = totLen
  s4 : c.data.mem (hp1 + 4) = pEk
  s5 : c.data.mem (hp1 + 5) = pKem
  s6 : c.data.mem (hp1 + 6) = hp0 + 16
  s7 : c.data.mem (hp1 + 7) = hp0 + 16
  s8 : c.data.mem (hp1 + 8) = mode
  s9 : c.data.mem (hp1 + 9) = remReg
  s10 : c.data.mem (hp1 + 10) = locReg
  s11 : c.data.mem (hp1 + 11) = spkU
  s12 : c.data.mem (hp1 + 12) = (if opkOpt.isSome then 1 else 0)
  s13 : c.data.mem (hp1 + 13) = opkOpt.getD 0
  s14 : c.data.mem (hp1 + 14) = pqspkU
  s15 : c.data.mem (hp1 + 15) = rcs.length

private theorem two_mul_mks_le_sum :
    ∀ mks : List MessageKeyGenerator, 2 * mks.length ≤ (mks.map fun mk => (mk.seed.length + 31) / 32 + 2).sum
  | [] => by simp
  | _ :: mks => by simp only [List.length_cons, List.map_cons, List.sum_cons]; have := two_mul_mks_le_sum mks; pm_omega

theorem tblSize_le_rcs_io :
    ∀ rcs : List ReceiverChain,
      tblSize rcs ≤ (rcs.map fun rc => 8 + (rc.messageKeys.map fun mk => (mk.seed.length + 31) / 32 + 2).sum).sum
  | [] => by simp [tblSize]
  | rc :: rcs => by
    simp only [tblSize, List.map_cons, List.sum_cons]
    have := two_mul_mks_le_sum rc.messageKeys; have := tblSize_le_rcs_io rcs; pm_omega

theorem tblSize_le_ghostStIo (g : GhostState Bytes) : tblSize g.session.receiverChains ≤ ghostStIo g := by
  unfold ghostStIo; have := tblSize_le_rcs_io g.session.receiverChains; pm_omega

@[expose] def sessWireBody (regA regB bobR spkU pqspkU : Nat) (opkOpt : Option Nat)
    (ek32 kem1568 : List (BitVec 8)) (g : GhostState Bytes) : List (BitVec 8) :=
  let st := g.session
  let isB := partyToBool g.party
  let remReg := if isB then bobR else regB
  let locReg := if isB then regB else regA
  u32Fld 0x08#8 st.sessionVersion.toNat ++
  ([0x12#8, 0x21#8, 0x05#8] ++ st.localIdentity.publicKey.bytes.toList) ++
  (match st.remoteIdentity with | none => [] | some r => [0x1a#8, 0x21#8, 0x05#8] ++ r.publicKey.bytes.toList) ++
  ([0x22#8, 0x20#8] ++ keyToBytes32 st.rootKey) ++
  u32Fld 0x28#8 st.previousCounter.toNat ++
  (match st.senderChain with
   | none => []
   | some sc =>
     [0x32#8, BitVec.ofNat 8 (105 + u32FldLen sc.chainKey.index.toNat),
      0x0a#8, 0x21#8, 0x05#8] ++ sc.ratchetKey.publicKey.bytes.toList ++
     ([0x12#8, 0x20#8] ++ sc.ratchetKey.privateKey.bytes.toList) ++
     ([0x1a#8, BitVec.ofNat 8 (34 + u32FldLen sc.chainKey.index.toNat)] ++
       u32Fld 0x08#8 sc.chainKey.index.toNat ++ ([0x12#8, 0x20#8] ++ keyToBytes32 sc.chainKey.key))) ++
  (st.receiverChains.map fun rc => lenFld 0x3a#8 (rcWireBody rc)).flatten ++
  (if st.pendingPreKey then
     let opkB := if isB then [] else match opkOpt with | none => [] | some u => 0x08#8 :: leb u
     let spkB := if isB then [] else i32Fld 0x18#8 spkU
     [0x4a#8, BitVec.ofNat 8 (35 + opkB.length + spkB.length)] ++
       opkB ++ ([0x12#8, 0x21#8, 0x05#8] ++ ek32) ++ spkB
   else []) ++
  u32Fld 0x50#8 remReg ++ u32Fld 0x58#8 locReg ++ ([0x6a#8, 0x21#8, 0x05#8] ++ ek32) ++
  (if st.pendingPreKey && !isB then
     lenFld 0x72#8 (u32Fld 0x08#8 pqspkU ++ ([0x12#8, 0xa1#8, 0x0c#8, 0x08#8] ++ kem1568))
   else []) ++
  bytesFld 0x7a#8 st.pqRatchetState

theorem lenFld_sessWireBody_eq {ℓ : Nat} {Pt : Type} (regIdA regIdB bobRemoteRegId : BitVec 32)
    (hdr : (hdrT (ℓ := ℓ) (Pt := Pt)).denote) (g : GhostState Bytes) :
    lenFld 0x0a#8 (sessWireBody regIdA.toNat regIdB.toNat bobRemoteRegId.toNat hdr.2.2.1.toNat hdr.2.2.2.2.1.toNat
      (hdr.2.2.2.1.map UInt32.toNat) ((ofU8 hdr.2.1).take 32 ++ List.replicate (32 - (ofU8 hdr.2.1).length) 0#8)
      ((ofU8 hdr.2.2.2.2.2).take 1568 ++ List.replicate (1568 - (ofU8 hdr.2.2.2.2.2).length) 0#8) g) =
      encodeRecordUnderExtras (e2eRecordExtras regIdA regIdB bobRemoteRegId (hdrOfV hdr)) g := by
  symm; rcases g with ⟨party, st, _, _⟩
  rw [encodeRecordUnderExtras, msgField_some_eq 1 _ (by decide)]; congr 1
  unfold encStateUnderExtras sessWireBody rcWireBody mkWireBody; dsimp only
  set ek32 := (ofU8 hdr.2.1).take 32 ++ List.replicate (32 - (ofU8 hdr.2.1).length) 0#8
  set kem1568 := (ofU8 hdr.2.2.2.2.2).take 1568 ++ List.replicate (1568 - (ofU8 hdr.2.2.2.2.2).length) 0#8
  have hek_len : ek32.length = 32 := by simp only [ek32, List.length_append, List.length_take, List.length_replicate]; pm_omega
  have hkem_len : kem1568.length = 1568 := by simp only [kem1568, List.length_append, List.length_take, List.length_replicate]; pm_omega
  have hf3 : bytesField 3 ((st.remoteIdentity.map IdentityKey.serialize).getD []) =
      (match st.remoteIdentity with | none => [] | some r => [0x1a#8, 0x21#8, 0x05#8] ++ r.publicKey.bytes.toList) := by
    cases st.remoteIdentity with | none => simp [bytesField] | some r => exact bytesField_pk_eq 3 (by decide) r.publicKey
  have hf6 : msgField 6 (st.senderChain.map encSenderChain) = (match st.senderChain with
      | none => []
      | some sc =>
        [0x32#8, BitVec.ofNat 8 (105 + u32FldLen sc.chainKey.index.toNat), 0x0a#8, 0x21#8, 0x05#8] ++
        sc.ratchetKey.publicKey.bytes.toList ++ ([0x12#8, 0x20#8] ++ sc.ratchetKey.privateKey.bytes.toList) ++
        ([0x1a#8, BitVec.ofNat 8 (34 + u32FldLen sc.chainKey.index.toNat)] ++ u32Fld 0x08#8 sc.chainKey.index.toNat ++
          ([0x12#8, 0x20#8] ++ keyToBytes32 sc.chainKey.key))) := by
    cases st.senderChain with | none => rfl | some sc => exact encSenderChain_msg_eq sc
  have hbk13 : bytesField 13 (⟨u8Vec 32 hdr.2.1⟩ : PublicKey).serialize = [0x6a#8, 0x21#8, 0x05#8] ++ ek32 := by
    rw [bytesField_pk_eq 13 (by decide), u8Vec_toList_eq]
  have hbk2 : bytesField 2 (⟨u8Vec 32 hdr.2.1⟩ : PublicKey).serialize = [0x12#8, 0x21#8, 0x05#8] ++ ek32 := by
    rw [bytesField_pk_eq 2 (by decide), u8Vec_toList_eq]
  rw [uint32Field_eq 1 _ (by decide), IdentityKey.serialize, bytesField_pk_eq 2 (by decide) st.localIdentity.publicKey, hf3,
    bytesField_len32_eq 4 (by decide) _ (keyToBytes32_length _), uint32Field_eq 5 _ (by decide), hf6,
    List.map_congr_left (l := st.receiverChains) (fun rc _ => encReceiverChain_eq rc), bytesField_eq 15 _ (by decide)]
  rw [show BitVec.ofNat 8 (1 * 8) = 0x08#8 by decide, show BitVec.ofNat 8 (2 * 8 + 2) = 0x12#8 by decide,
    show BitVec.ofNat 8 (4 * 8 + 2) = 0x22#8 by decide, show BitVec.ofNat 8 (5 * 8) = 0x28#8 by decide,
    show BitVec.ofNat 8 (15 * 8 + 2) = 0x7a#8 by decide]
  apply congrArg (· ++ bytesFld 0x7a#8 st.pqRatchetState); simp only [List.append_assoc]
  repeat (first | rfl | apply congrArg (_ ++ ·))
  have hmf_none : ∀ t, msgField t none = [] := fun _ => rfl
  cases party <;> cases hpend : st.pendingPreKey
  all_goals
    simp only [partyToBool, e2eRecordExtras, hdrOfV, Bool.false_eq_true, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false,
      ↓reduceIte, Option.map_some, Option.map_none, hmf_none, uint32Field_eq 10 _ (by decide), uint32Field_eq 11 _ (by decide), hbk13]
    try simp [List.append_assoc]
  · set opkB := match hdr.2.2.2.1.map UInt32.toNat with | none => ([] : List (BitVec 8)) | some u => 0x08#8 :: leb u
    have hopk : optUint32FieldX 1 (hdr.2.2.2.1.map fun id => id.toBitVec) = opkB := by
      rw [optUint32FieldX_eq 1 _ (by decide)]; cases hopt : hdr.2.2.2.1 <;> simp [opkB, hopt]
    have hopk_len : opkB.length ≤ 6 := by
      cases hopt : hdr.2.2.2.1 with
      | none => simp [opkB, hopt]
      | some id => simp only [opkB, hopt, Option.map_some, List.length_cons]; have : (leb id.toNat).length ≤ 5 := lebLen_u32 id.toBitVec.isLt; pm_omega
    have hspk_len : (i32Fld 0x18#8 hdr.2.2.1.toNat).length ≤ 11 := by
      rw [i32Fld_length]; exact i32FldLen_le_11 hdr.2.2.1.toBitVec.isLt
    have hpendA : msgField 9 (some (encPendingPreKeyX
          { preKeyId := hdr.2.2.2.1.map fun id => id.toBitVec, signedPreKeyId := hdr.2.2.1.toBitVec,
            baseKey := ⟨u8Vec 32 hdr.2.1⟩, timestamp := 0#64 })) =
        [0x4a#8, BitVec.ofNat 8 (35 + opkB.length + (i32Fld 0x18#8 hdr.2.2.1.toNat).length)] ++
          opkB ++ ([0x12#8, 0x21#8, 0x05#8] ++ ek32) ++ i32Fld 0x18#8 hdr.2.2.1.toNat := by
      rw [msgField_some_eq 9 _ (by decide), encPendingPreKeyX, hopk, hbk2, int32FieldX_eq 3 _ (by decide),
        show uint64FieldX 4 0#64 = [] from rfl, List.append_nil, lenFld]; dsimp only
      rw [show BitVec.ofNat 8 (3 * 8) = 0x18#8 by decide, show BitVec.ofNat 8 (9 * 8 + 2) = 0x4a#8 by decide,
        show hdr.2.2.1.toBitVec.toNat = hdr.2.2.1.toNat from rfl]
      rw [show (opkB ++ ([0x12#8, 0x21#8, 0x05#8] ++ ek32) ++ i32Fld 0x18#8 hdr.2.2.1.toNat).length =
            35 + opkB.length + (i32Fld 0x18#8 hdr.2.2.1.toNat).length by
            simp only [List.length_append, List.length_cons, List.length_nil, hek_len]; pm_omega,
        Nat.mod_eq_of_lt (by pm_omega), leb_lt128 (by pm_omega)]; simp [List.append_assoc]
    have hkybA : msgField 14 (some (encPendingKyberX
          { preKeyId := hdr.2.2.2.2.1.toBitVec, ciphertext := kyberKey (u8Vec 1568 hdr.2.2.2.2.2) })) =
        lenFld 0x72#8 (u32Fld 0x08#8 hdr.2.2.2.2.1.toNat ++ ([0x12#8, 0xa1#8, 0x0c#8, 0x08#8] ++ kem1568)) := by
      rw [msgField_some_eq 14 _ (by decide)]; congr 1
      simp only [encPendingKyberX, uint32Field_eq 1 _ (by decide), bytesField_eq 2 _ (by decide), kyberKey, u8Vec_toList_eq]
      simp [kem1568, bytesFld, lenFld, hkem_len, leb_1569]
    rw [hpendA, hkybA]; simp [opkB, i32Fld_length, List.append_assoc]
  · have hpendB : msgField 9 (some (encPendingPreKeyX
          { preKeyId := none, signedPreKeyId := 0#32, baseKey := ⟨u8Vec 32 hdr.2.1⟩, timestamp := 0#64 })) = [0x4a#8, 0x23#8, 0x12#8, 0x21#8, 0x05#8] ++ ek32 := by
      rw [msgField_some_eq 9 _ (by decide), encPendingPreKeyX]; dsimp only
      rw [show optUint32FieldX 1 none = [] from rfl, show int32FieldX 3 0#32 = [] from rfl,
        show uint64FieldX 4 0#64 = [] from rfl, hbk2, List.nil_append, List.append_nil, List.append_nil, lenFld,
        show ([0x12#8, 0x21#8, 0x05#8] ++ ek32).length = 35 by simp [hek_len],
        Nat.mod_eq_of_lt (by decide), leb_35]; rfl
    rw [hpendB]; simp

private theorem lebLen_eq_one {n : Nat} (h : n < 128) : lebLen n = 1 := by unfold lebLen; rw [leb_lt128 h]; rfl

private theorem list_wire_le_bits {α : Type} [BitCodec α] (f : α → List (BitVec 8))
    (hf : ∀ x, 2 * (f x).length ≤ (true :: BitCodec.encode x).length) :
    ∀ xs : List α, 2 * (xs.map f).flatten.length ≤ (BitCodec.encode xs).length
  | [] => by simp [encode_list_nil]
  | x :: xs => by
    rw [List.map_cons, List.flatten_cons, List.length_append, encode_list_cons,
      List.length_append, List.length_append, List.length_singleton]
    have h1 := hf x; have := list_wire_le_bits f hf xs; simp only [List.length_cons] at h1; pm_omega

private theorem mk_wire_le_half_bits (mk : MessageKeyGenerator) :
    2 * (lenFld 0x22#8 (mkWireBody mk)).length ≤ (true :: BitCodec.encode mk).length := by
  rw [List.length_cons, encode_messageKey_eq, List.length_append, List.length_append, fl_length,
    List.length_singleton, encode_bv_length, lenFld_length]
  have hctr : (u32Fld 0x08#8 mk.counter.toNat).length ≤ 6 := by rw [u32Fld_length]; exact u32FldLen_le_6 mk.counter.isLt
  unfold mkWireBody bytesFld; rcases mk.seed with _ | ⟨_, rest⟩
  · simp only [List.isEmpty_nil, ↓reduceIte, List.append_nil, List.length_nil, Nat.mul_zero, Nat.zero_add]
    have := lebLen_eq_one (n := (u32Fld 0x08#8 mk.counter.toNat).length % 2 ^ 64) (by pm_omega); pm_omega
  · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_append, lenFld_length, List.length_cons]
    by_cases hsmall : rest.length ≤ 2
    · have := lebLen_eq_one (n := (rest.length + 1) % 2 ^ 64) (by pm_omega)
      have := lebLen_eq_one (n := ((u32Fld 0x08#8 mk.counter.toNat).length +
        (1 + lebLen ((rest.length + 1) % 2 ^ 64) + (rest.length + 1))) % 2 ^ 64) (by pm_omega); pm_omega
    · have := lebLen_mod64 (rest.length + 1)
      have := lebLen_mod64 ((u32Fld 0x08#8 mk.counter.toNat).length +
        (1 + lebLen ((rest.length + 1) % 2 ^ 64) + (rest.length + 1))); pm_omega

private theorem rc_wire_le_half_bits (rc : ReceiverChain) :
    2 * (lenFld 0x3a#8 (rcWireBody rc)).length ≤ (true :: BitCodec.encode rc).length := by
  rw [List.length_cons, encode_receiverChain_eq, List.length_append, List.length_append, encode_pk_len, lenFld_length]
  have := lebLen_mod64 (rcWireBody rc).length; have := list_wire_le_bits _ mk_wire_le_half_bits rc.messageKeys
  cases hck : rc.chainKey with
  | none =>
    have : (rcWireBody rc).length = 35 + (rc.messageKeys.map fun mk => lenFld 0x22#8 (mkWireBody mk)).flatten.length := by
      unfold rcWireBody; simp [hck]; pm_omega
    simp only [encode_opt_none, List.length_singleton]; pm_omega
  | some ck =>
    have : (u32Fld 0x08#8 ck.index.toNat).length ≤ 6 := by rw [u32Fld_length]; exact u32FldLen_le_6 ck.index.isLt
    have : (rcWireBody rc).length ≤ 109 + (rc.messageKeys.map fun mk => lenFld 0x22#8 (mkWireBody mk)).flatten.length := by
      unfold rcWireBody; simp only [hck, List.length_append, List.length_cons, List.length_nil,
        List.Vector.toList_length, keyToBytes32_length]; pm_omega
    simp only [encode_opt_some, encode_chainKey_eq, List.length_append, List.length_singleton, encode_bv_length]; pm_omega

theorem sessWireBody_length_lt {w : Nat} (hw : 64 ≤ w) (regA regB bobR spkU pqspkU : Nat) (opkOpt : Option Nat)
    (ek32 kem1568 : List (BitVec 8)) (g : GhostState Bytes)
    (hregA : regA < 2 ^ 32) (hregB : regB < 2 ^ 32) (hbobR : bobR < 2 ^ 32) (hspk : spkU < 2 ^ 32) (hpqspk : pqspkU < 2 ^ 32)
    (hopk : ∀ u, opkOpt = some u → u < 2 ^ 32) (hek : ek32.length = 32) (hkem : kem1568.length = 1568)
    (hg_fits : Fits w (BitCodec.encode g).length) : (sessWireBody regA regB bobR spkU pqspkU opkOpt ek32 kem1568 g).length < 2 ^ w := by
  have hrcs := list_wire_le_bits _ rc_wire_le_half_bits g.session.receiverChains
  have hg_len : (BitCodec.encode g.session.receiverChains).length + (9 * g.session.pqRatchetState.length + 1) ≤ (BitCodec.encode g).length := by
    rw [encode_ghostState_eq]; simp only [List.length_append, fl_length, List.length_singleton]; pm_omega
  have hu32 : ∀ (tag : BitVec 8) {u : Nat}, u < 2 ^ 32 → (u32Fld tag u).length ≤ 6 := fun _ _ h => by
    rw [u32Fld_length]; exact u32FldLen_le_6 h
  have hver := hu32 0x08#8 g.session.sessionVersion.isLt; have hprev := hu32 0x28#8 g.session.previousCounter.isLt
  have hremR : (u32Fld 0x50#8 (if partyToBool g.party then bobR else regB)).length ≤ 6 := by split_ifs <;> exact hu32 _ (by pm_omega)
  have hlocR : (u32Fld 0x58#8 (if partyToBool g.party then regB else regA)).length ≤ 6 := by split_ifs <;> exact hu32 _ (by pm_omega)
  have hrem_id : (match g.session.remoteIdentity with | none => ([] : List (BitVec 8)) | some r => [0x1a#8, 0x21#8, 0x05#8] ++ r.publicKey.bytes.toList).length ≤ 35 := by
    cases g.session.remoteIdentity <;> simp
  have hsc : (match g.session.senderChain with
      | none => ([] : List (BitVec 8))
      | some sc => [0x32#8, BitVec.ofNat 8 (105 + u32FldLen sc.chainKey.index.toNat), 0x0a#8, 0x21#8, 0x05#8] ++ sc.ratchetKey.publicKey.bytes.toList ++
          ([0x12#8, 0x20#8] ++ sc.ratchetKey.privateKey.bytes.toList) ++ ([0x1a#8, BitVec.ofNat 8 (34 + u32FldLen sc.chainKey.index.toNat)] ++
            u32Fld 0x08#8 sc.chainKey.index.toNat ++ ([0x12#8, 0x20#8] ++ keyToBytes32 sc.chainKey.key))).length ≤ 113 := by
    cases g.session.senderChain with | none => simp | some sc =>
      have := hu32 0x08#8 sc.chainKey.index.isLt
      simp only [List.length_append, List.length_cons, List.length_nil, List.Vector.toList_length, keyToBytes32_length]; pm_omega
  have hpend : (if g.session.pendingPreKey then
      let opkB := if partyToBool g.party then [] else match opkOpt with | none => [] | some u => 0x08#8 :: leb u
      let spkB := if partyToBool g.party then [] else i32Fld 0x18#8 spkU
      [0x4a#8, BitVec.ofNat 8 (35 + opkB.length + spkB.length)] ++ opkB ++ ([0x12#8, 0x21#8, 0x05#8] ++ ek32) ++ spkB else []).length ≤ 54 := by
    dsimp only; split_ifs with hp1 hp2; · simp [hek]
    · have hopk_l : (match opkOpt with | none => ([] : List (BitVec 8)) | some u => 0x08#8 :: leb u).length ≤ 6 := by
        cases ho : opkOpt with | none => simp | some u => simp only [List.length_cons]; have := lebLen_u32 (hopk u ho); unfold lebLen at this; pm_omega
      have hspk_l : (i32Fld 0x18#8 spkU).length ≤ 11 := by rw [i32Fld_length]; exact i32FldLen_le_11 hspk
      simp only [List.length_append, List.length_cons, List.length_nil, hek]; pm_omega
    · simp
  dsimp only at hpend
  have hkyb : (if g.session.pendingPreKey && !partyToBool g.party then
      lenFld 0x72#8 (u32Fld 0x08#8 pqspkU ++ ([0x12#8, 0xa1#8, 0x0c#8, 0x08#8] ++ kem1568)) else []).length ≤ 1589 := by
    split_ifs
    · rw [lenFld_length]; have h1 := lebLen_mod64 (u32Fld 0x08#8 pqspkU ++ ([0x12#8, 0xa1#8, 0x0c#8, 0x08#8] ++ kem1568)).length
      have := hu32 0x08#8 hpqspk; simp only [List.length_append, List.length_cons, List.length_nil, hkem] at h1 ⊢; pm_omega
    · simp
  have hpq : (bytesFld 0x7a#8 g.session.pqRatchetState).length ≤ 11 + g.session.pqRatchetState.length := by
    unfold bytesFld; split_ifs; · simp
    · rw [lenFld_length]; have := lebLen_mod64 g.session.pqRatchetState.length; pm_omega
  have hbody_le : (sessWireBody regA regB bobR spkU pqspkU opkOpt ek32 kem1568 g).length ≤ (BitCodec.encode g).length / 2 + 1950 := by
    unfold sessWireBody; dsimp only
    simp only [List.length_append, List.length_cons, List.length_nil, List.Vector.toList_length, keyToBytes32_length, hek]; pm_omega
  have : (2 : Nat) ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have : (BitCodec.encode g).length < 2 ^ w := hg_fits
  have : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  pm_omega

end SliceAndWire

/-! ## 6. 1-bit reader (`rdBitCode`), 1-byte scanner (`scan1BytesCode`), and compact emitters -/

section CompactOps

@[expose] def rdBitCode : RIs :=
  [.bin .div u1 xS xW, .bin .mod u2 xS xW, .bin .add u1 xA u1, .load u3 u1, .bin .and u3 u3 xMask, .bin .shiftRight u3 u3 u2, .const u4 1, .bin .and u3 u3 u4, .const u4 0]
@[expose] def scan1Body : RIs := ([.const u4 9, .bin .add xS xS u4, .const u4 1, .bin .add xE xE u4] : RIs) ++ rdBitCode
@[expose] def scan1Loop (oL : Nat) : RIs := .branch (.eq u3 u4) (oL + 13 + 2) :: (scan1Body ++ ([.jump oL] : RIs))
@[expose] def scan1BytesCode (o : Nat) : RIs := ([.const xE 0] : RIs) ++ rdBitCode ++ scan1Loop (o + 10) ++ ([.const u4 1, .bin .add xS xS u4] : RIs)
@[expose] def packBytesLE : List (BitVec 8) → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * packBytesLE bs
@[expose] def loadPackBytes : List (BitVec 8) → RIs
  | [] => [.const xA 0]
  | [b] => constByte xA b
  | b :: bs => loadPackBytes bs ++ ([.const u5 8, .bin .shiftLeft xA xA u5] : RIs) ++ constByte u2 b ++ ([.bin .add xA xA u2] : RIs)
@[expose] def emitCPackBody (oB : Nat) : RIs :=
  const256 u1 ++ ([.bin .mod xE xA u1, .bin .div xA xA u1] : RIs) ++ emitCByteReg (oB + 6) ++ ([.const u4 1, .bin .sub xF xF u4, .const u4 0] : RIs)
@[expose] def emitCPackLoop (oL : Nat) : RIs := .branch (.eq xF u4) (oL + 34 + 2) :: (emitCPackBody (oL + 1) ++ ([.jump oL] : RIs))
@[expose] def emitCPack (bs : List (BitVec 8)) (o : Nat) : RIs :=
  let pre : RIs := loadPackBytes bs ++ ([.const xF bs.length, .const u4 0] : RIs); pre ++ emitCPackLoop (o + pre.length)
@[expose] def emitCTagDynLen (tag : BitVec 8) (base : Nat) (o : Nat) : RIs :=
  constByte xA (BitVec.ofNat 8 base) ++ ([.bin .add xA xA u3, .const u5 8, .bin .shiftLeft xA xA u5] : RIs) ++
    constByte u2 tag ++ ([.bin .add xA xA u2, .const xF 2, .const u4 0] : RIs) ++ emitCPackLoop (o + 16)
@[expose] def emitCTagVarStep : RIs :=
  [.const u1 8, .const u2 8, .bin .mul u1 u1 u2, .bin .add u1 u1 u1, .bin .mod xE xA u1, .bin .div xA xA u1,
   .const u5 1, .bin .sub u2 u5 xA, .bin .sub u2 u5 u2, .bin .mul u2 u2 u1, .bin .add xE xE u2]
@[expose] def emitCTagVarBody (oB : Nat) : RIs :=
  emitCByteReg oB ++ ([.const u4 1, .bin .sub u3 xF u4, .bin .sub u2 u4 xA, .bin .sub u2 u4 u2,
    .bin .add u2 u2 u3, .bin .sub xF u4 u2, .bin .sub xF u4 xF] : RIs) ++ emitCTagVarStep ++ ([.const u4 0] : RIs)
@[expose] def emitCTagVarLoop (oL : Nat) : RIs := .branch (.eq xF u4) (oL + 44 + 2) :: (emitCTagVarBody (oL + 1) ++ ([.jump oL] : RIs))
@[expose] def emitCTagVar (tag : BitVec 8) (o : Nat) : RIs := constByte xE tag ++ ([.const xF 2, .const u4 0] : RIs) ++ emitCTagVarLoop (o + 7)
@[expose] def emitCU32C (tag : BitVec 8) (o : Nat) : RIs := ([.const u1 0] : RIs) ++ iteCode (.eq xA u1) (emitCTagVar tag (o + 2)) ([] : RIs) (o + 1)
@[expose] def emitCI32C (tag : BitVec 8) (o : Nat) : RIs := ([.const u1 0] : RIs) ++ iteCode (.eq xA u1) (sext32XACode ++ emitCTagVar tag (o + 13)) ([] : RIs) (o + 1)
@[expose] def emitCLenHdr (tag : BitVec 8) (o : Nat) : RIs := maskMod64XACode ++ emitCTagVar tag (o + 9)
@[expose] def mkBodyLenCode (o : Nat) : RIs :=
  ([.copy xA u3] : RIs) ++ u32FldLenCode (o + 1) ++ ([.copy xF u3, .const u1 0] : RIs) ++
    iteCode (.eq xE u1) (([.copy xA xE] : RIs) ++ maskMod64XACode ++ lebLenCode (o + 30) ++
      ([.const u4 1, .bin .add u3 u3 u4, .bin .add u3 u3 xE, .bin .add xF xF u3] : RIs)) ([] : RIs) (o + 19)

@[simp] theorem rdBitCode_length : rdBitCode.length = 9 := rfl
@[simp] theorem scan1Body_length : scan1Body.length = 13 := rfl
@[simp] theorem scan1Loop_length (oL : Nat) : (scan1Loop oL).length = 15 := rfl
@[simp] theorem scan1BytesCode_length (o : Nat) : (scan1BytesCode o).length = 27 := rfl
@[simp] theorem emitCPackBody_length (oB : Nat) : (emitCPackBody oB).length = 34 := rfl
@[simp] theorem emitCPackLoop_length (oL : Nat) : (emitCPackLoop oL).length = 36 := rfl
@[simp] theorem emitCTagDynLen_length (tag : BitVec 8) (base o : Nat) : (emitCTagDynLen tag base o).length = 52 := rfl
@[simp] theorem emitCTagVarStep_length : emitCTagVarStep.length = 11 := rfl
@[simp] theorem emitCTagVarBody_length (oB : Nat) : (emitCTagVarBody oB).length = 44 := rfl
@[simp] theorem emitCTagVarLoop_length (oL : Nat) : (emitCTagVarLoop oL).length = 46 := rfl
@[simp] theorem emitCTagVar_length (tag : BitVec 8) (o : Nat) : (emitCTagVar tag o).length = 53 := rfl
@[simp] theorem emitCU32C_length (tag : BitVec 8) (o : Nat) : (emitCU32C tag o).length = 56 := rfl
@[simp] theorem emitCI32C_length (tag : BitVec 8) (o : Nat) : (emitCI32C tag o).length = 67 := rfl
@[simp] theorem emitCLenHdr_length (tag : BitVec 8) (o : Nat) : (emitCLenHdr tag o).length = 62 := rfl
@[simp] theorem mkBodyLenCode_length (o : Nat) : (mkBodyLenCode o).length = 45 := rfl

section SmallPCompact
theorem sp_rdBit {N : Nat} (hN : 15 ≤ N) : SmallP N rdBitCode := by ram_smallp [rdBitCode]
theorem sp_maskMod64XA {N : Nat} (hN : 15 ≤ N) : SmallP N maskMod64XACode := by ram_smallp [maskMod64XACode]
theorem sp_scan1Bytes {N o : Nat} (hN : 15 ≤ N) (ho : o + 27 ≤ N) : SmallP N (scan1BytesCode o) := by
  smallP_auto [sp_rdBit]
theorem sp_loadPackBytes {N : Nat} (hN : 15 ≤ N) : ∀ bs : List (BitVec 8), SmallP N (loadPackBytes bs)
  | [] => by unfold loadPackBytes; ram_smallp
  | [b] => sp_constByte hN xA b
  | b :: b2 :: bs => by
    unfold loadPackBytes
    exact sp_app (sp_app (sp_app (sp_loadPackBytes hN (b2 :: bs)) (by ram_smallp)) (sp_constByte hN u2 b)) (by ram_smallp)
theorem sp_emitCPackLoop {N oL : Nat} (hN : 15 ≤ N) (ho : oL + 36 ≤ N) : SmallP N (emitCPackLoop oL) := by
  smallP_auto [sp_emitCByteReg]
theorem sp_emitCPack {N o : Nat} (hN : 15 ≤ N) (bs : List (BitVec 8)) (hl : bs.length ≤ N)
    (ho : o + (emitCPack bs o).length ≤ N) : SmallP N (emitCPack bs o) := by
  simp only [emitCPack, List.length_append, emitCPackLoop_length, List.length_cons, List.length_nil] at ho ⊢
  exact sp_app (sp_app (sp_loadPackBytes hN bs) (by ram_smallp)) (sp_emitCPackLoop hN (by pm_omega))
theorem sp_emitCTagDynLen {N o : Nat} (hN : 15 ≤ N) (tag : BitVec 8) (base : Nat) (ho : o + 52 ≤ N) :
    SmallP N (emitCTagDynLen tag base o) := by smallP_auto [sp_constByte, sp_emitCPackLoop]
theorem sp_emitCTagVar {N o : Nat} (hN : 15 ≤ N) (tag : BitVec 8) (ho : o + 53 ≤ N) :
    SmallP N (emitCTagVar tag o) := by smallP_auto [sp_constByte, sp_emitCByteReg]
theorem sp_emitCU32C {N o : Nat} (hN : 15 ≤ N) (tag : BitVec 8) (ho : o + 56 ≤ N) :
    SmallP N (emitCU32C tag o) := by smallP_auto [sp_emitCTagVar]
theorem sp_emitCI32C {N o : Nat} (hN : 15 ≤ N) (tag : BitVec 8) (ho : o + 67 ≤ N) :
    SmallP N (emitCI32C tag o) := by smallP_auto [sp_sext32XA, sp_emitCTagVar]
theorem sp_emitCLenHdr {N o : Nat} (hN : 15 ≤ N) (tag : BitVec 8) (ho : o + 62 ≤ N) :
    SmallP N (emitCLenHdr tag o) := by smallP_auto [sp_maskMod64XA, sp_emitCTagVar]
theorem sp_mkBodyLen {N o : Nat} (hN : 15 ≤ N) (ho : o + 45 ≤ N) : SmallP N (mkBodyLenCode o) := by
  smallP_auto [sp_u32FldLen, sp_maskMod64XA, sp_lebLen]
end SmallPCompact

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

private theorem rdBit_eval_eq {w : Nat} (x r : Nat) (hr : r < w) :
    (((x &&& (2 ^ w - 1)) >>> r) &&& 1) = (x.testBit r).toNat := by
  apply Nat.eq_of_testBit_eq; intro t; rcases t with _ | t'
  · simp only [Nat.testBit_and, show (1 : Nat).testBit 0 = true by decide, Bool.and_true,
      Nat.testBit_shiftRight, Nat.add_zero, Nat.testBit_two_pow_sub_one, hr, decide_true]; cases x.testBit r <;> rfl
  · rw [testBit_false_of_lt_pow (lt_of_le_of_lt Nat.and_le_right (by decide) : _ < 2 ^ 1) (by pm_omega),
      testBit_false_of_lt_pow (by cases x.testBit r <;> decide : _ < 2 ^ 1) (by pm_omega)]

theorem rdBit_detT (o B0 : Nat) (hb : BlockAt p o rdBitCode) (a S : Nat)
    (hw : 64 ≤ w) (hfa : Fits w (a + S / w)) (hfS : Fits w S) (hB : a + S / w < B0) :
    DetB (spec := spec) w M p o 9
      (fun c => c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧ c.data.regs xA = a ∧ c.data.regs xS = S)
      (execs rdBitCode)
      (fun c c' => (c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧ Keep c c' ∧
        c'.data.regs u3 = (sb w c.data.mem a S).toNat ∧ c'.data.regs u4 = 0) ∧ TouchedBelow B0 c c') 9 := by
  have hr : S % w < w := Nat.mod_lt _ (by pm_omega)
  have hdiv : Fits w (S / w) := fits_mono hfS (Nat.div_le_self _ _)
  have hr_f : Fits w (S % w) := fits_mono Nat.lt_two_pow_self (le_of_lt hr)
  exact detT_csym_ns_mk hb (by dsimp only [rdBitCode]; csym_run)
    (fun _ ⟨hW, hM, hA, hS⟩ => by
      pm_csym_safe [hW, hM, hA, hS]
      all_goals first
        | exact and_two_pow_sub_one_lt le_rfl
        | exact lt_of_le_of_lt (Nat.shiftRight_le _ _) (and_two_pow_sub_one_lt le_rfl)
        | exact lt_of_le_of_lt Nat.and_le_right (fits_64 hw (by decide)))
    (fun _ ⟨hW, _, hA, hS⟩ => by pm_csym_touch [hW, hA, hS])
    fun c ⟨hW, hM, hA, hS⟩ c' hq hrg hm => ⟨hq, hm, csym_keep hrg,
      by csym_reg hrg [hW, hM, hA, hS]; exact rdBit_eval_eq (c.data.mem (a + S / w)) (S % w) hr,
      by csym_reg hrg []⟩

private theorem fl_tag_bit1 : ∀ (bs : List (BitVec 8)) (j : Nat) (hj : j < bs.length),
    (fl bs ++ [false])[9 * j]'(by rw [List.length_append, fl_length]; simp; pm_omega) = true
  | [], _, hj => by simp at hj
  | _ :: _, 0, _ => rfl
  | b :: bs, j + 1, hj => by
    have h9 : (true :: BitCodec.encode b).length = 9 := by rw [List.length_cons, enc8_length]
    simp only [show fl (b :: bs) ++ [false] = (true :: BitCodec.encode b) ++ (fl bs ++ [false]) by rw [fl_cons, List.append_assoc]]
    rw [List.getElem_append_right (by rw [h9]; pm_omega)]
    simp only [show 9 * (j + 1) - (true :: BitCodec.encode b).length = 9 * j by rw [h9]; pm_omega]
    exact fl_tag_bit1 bs j (by simp only [List.length_cons] at hj; pm_omega)

private theorem fl_end_bit1 (bs : List (BitVec 8)) :
    (fl bs ++ [false])[9 * bs.length]'(by rw [List.length_append, fl_length]; simp) = false := by
  rw [List.getElem_append_right (by rw [fl_length])]; simp [fl_length]

theorem scan1Bytes_detT (o B0 : Nat) (hb : BlockAt p o (scan1BytesCode o))
    (a S0 : Nat) (bs : List (BitVec 8)) (m0 : Nat → Nat) (rs : Fin numRegs → Nat) (q0 : Nat)
    (hw : 64 ≤ w)
    (hbs : ∀ i (hi : i < 9 * bs.length + 1), sb w m0 a (S0 + i) =
      (fl bs ++ [false])[i]'(by rw [List.length_append, fl_length]; simp; pm_omega))
    (hfS_end : Fits w (S0 + 9 * bs.length + 1)) (hfa_end : Fits w (a + (S0 + 9 * bs.length) / w))
    (hB : a + (S0 + 9 * bs.length) / w < B0) :
    ∃ g, DetB (spec := spec) w M p o 27
      (fun c => c.queries = q0 ∧ c.data.mem = m0 ∧ c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧
        c.data.regs xA = a ∧ c.data.regs xS = S0 ∧ (∀ i : Fin numRegs, i.val < 11 → i ≠ xS → i ≠ xE → c.data.regs i = rs i)) g
      (fun c c' => (c'.queries = q0 ∧ c'.data.mem = m0 ∧ c'.data.regs xS = S0 + 9 * bs.length + 1 ∧
        c'.data.regs xE = bs.length ∧ (∀ i : Fin numRegs, i.val < 11 → i ≠ xS → i ≠ xE → c'.data.regs i = rs i)) ∧
        TouchedBelow B0 c c')
      (15 * bs.length + 13) := by
  set L := bs.length
  have hbRd0 : BlockAt p (o + 1) rdBitCode := hb.left.left.right
  have hbL : BlockAt p (o + 10) (scan1Loop (o + 10)) := hb.left.right
  have hbEnd : BlockAt p (o + 25) ([.const u4 1, .bin .add xS xS u4] : RIs) := hb.right
  obtain ⟨hbr, hbB, hjmp⟩ := loopParts 13 hbL rfl
  have hbB_rd : BlockAt p (o + 15) rdBitCode := hbB.right
  let Base := fun c : RAMCfg numRegs => c.queries = q0 ∧ c.data.mem = m0 ∧ c.data.regs xW = w ∧
    c.data.regs xMask = 2 ^ w - 1 ∧ c.data.regs xA = a ∧
    ∀ i : Fin numRegs, i.val < 11 → i ≠ xS → i ≠ xE → c.data.regs i = rs i
  have base_tr : ∀ {c c' : RAMCfg numRegs}, Base c → c'.queries = c.queries → c'.data.mem = c.data.mem →
      (∀ i : Fin numRegs, i.val < 11 → i ≠ xS → i ≠ xE → c'.data.regs i = c.data.regs i) → Base c' :=
    fun ⟨hq, hm, hW, hM, hA, hrs⟩ hq' hm' hK => ⟨hq'.trans hq, hm'.trans hm, (hK xW (by decide) (by decide) (by decide)).trans hW,
      (hK xMask (by decide) (by decide) (by decide)).trans hM, (hK xA (by decide) (by decide) (by decide)).trans hA,
      fun i hi h1 h2 => (hK i hi h1 h2).trans (hrs i hi h1 h2)⟩
  refine detTAt_intro fun c0 ⟨hq0, hm0, hW0, hM0, hA0, hS0, hrs0⟩ => ?_
  have hB0 : Base c0 := ⟨hq0, hm0, hW0, hM0, hA0, hrs0⟩
  let SInv (k : Nat) (c : RAMCfg numRegs) : Prop :=
    k ≤ L ∧ Base c ∧ c.data.regs xS = S0 + 9 * (L - k) ∧ c.data.regs xE = L - k ∧
    c.data.regs u3 = (sb w m0 a (S0 + 9 * (L - k))).toNat ∧ c.data.regs u4 = 0
  have hLoop := esr_for_det (spec := spec) (M := M) (w := w) (tB := 13) B0 hbr hjmp SInv (fun _ _ _ h => h)
    (fun c ⟨_, _, _, _, hu3, hu4⟩ => by
      simp only [Nat.sub_zero] at hu3; rw [hbs (9 * L) (by pm_omega), fl_end_bit1] at hu3; simp [condHolds, hu3, hu4])
    (fun k c ⟨hk, _, _, _, hu3, hu4⟩ => by
      rw [hbs (9 * (L - (k + 1))) (by pm_omega), fl_tag_bit1 bs _ (by pm_omega)] at hu3; simp [condHolds, hu3, hu4])
    fun k c ⟨hk, hB, hxS, hxE, _, _⟩ => by
      set j := L - (k + 1); have hj_next : L - k = j + 1 := by pm_omega
      have hfj1 : Fits w (j + 1) := fits_mono hfS_end (by pm_omega); have hfS9 : Fits w (S0 + 9 * j + 9) := fits_mono hfS_end (by pm_omega)
      pm_csym_step_ns 4 hbB.left [hxS, hxE] => c1 hq1 hr1 hm1
      have hB1 : Base c1 := base_tr hB hq1 hm1 fun i hi h1 h2 => (csym_keep11_excl hr1 [xS, xE]) i hi (by simp [h1, h2])
      have hS1 : c1.data.regs xS = S0 + 9 * (j + 1) := by csym_reg hr1 [hxS]; pm_omega
      have hE1 : c1.data.regs xE = j + 1 := by csym_reg hr1 [hxE]
      exact sTe (rdBit_detT (spec := spec) (M := M) (o + 15) B0 hbB_rd a (S0 + 9 * (j + 1)) hw
          (fits_mono hfa_end (by have := Nat.div_le_div_right (c := w) (show S0 + 9 * (j + 1) ≤ S0 + 9 * L by pm_omega); pm_omega))
          (fits_mono hfS_end (by pm_omega))
          (by have := Nat.div_le_div_right (c := w) (show S0 + 9 * (j + 1) ≤ S0 + 9 * L by pm_omega); pm_omega))
        ⟨hB1.2.2.1, hB1.2.2.2.1, hB1.2.2.2.2.1, hS1⟩
        (fun c2 ⟨hq2, hm2, hK2, hu3_2, hu4_2⟩ => ⟨by pm_omega, base_tr hB1 hq2 hm2 (fun i hi _ _ => hK2 i hi),
          by rw [hj_next]; exact (hK2 xS (by decide)).trans hS1, by rw [hj_next]; exact (hK2 xE (by decide)).trans hE1,
          by rw [hj_next]; exact hu3_2.trans (by rw [hB1.2.1]), hu4_2⟩) (by pm_omega) rfl (by pm_omega)
  pm_csym_step_ns 1 hb.left.left.left [] => c0' hq0' hr0' hm0'
  have hB0' : Base c0' := base_tr hB0 hq0' hm0' fun i hi _ h2 => (csym_keep11_ne hr0' xE) i hi h2
  refine sT (rdBit_detT (spec := spec) (M := M) (o + 1) B0 hbRd0 a S0 hw
      (fits_mono hfa_end (by have := Nat.div_le_div_right (c := w) (show S0 ≤ S0 + 9 * L by pm_omega); pm_omega))
      (fits_mono hfS_end (by pm_omega)) (by have := Nat.div_le_div_right (c := w) (show S0 ≤ S0 + 9 * L by pm_omega); pm_omega))
    ⟨hB0'.2.2.1, hB0'.2.2.2.1, hB0'.2.2.2.2.1, (csym_reg_keep hr0' xS).trans hS0⟩
    (fun c1 ⟨hq1, hm1, hK1, hu3_1, hu4_1⟩ => ?_) (by pm_omega) (by pm_omega) (by pm_omega)
  refine detTAt_step (hLoop L c1 ⟨le_rfl, base_tr hB0' hq1 hm1 (fun i hi _ _ => hK1 i hi),
      by simpa using (hK1 xS (by decide)).trans ((csym_reg_keep hr0' xS).trans hS0),
      by rw [Nat.sub_self, hK1 xE (by decide)]; csym_reg hr0' [],
      by simpa [hB0'.2.1, Nat.sub_self, Nat.mul_zero, Nat.add_zero] using hu3_1, hu4_1⟩) (by pm_omega)
    (fun c2 ⟨_, hB2, hxS2, hxE2, _, _⟩ => ?_) (by pm_omega) (by pm_omega)
  simp only [Nat.sub_zero] at hxS2 hxE2
  pm_csym_end_ns hbEnd [hxS2] => c3 hq3 hr3 hm3
  exact ⟨hq3.trans hB2.1, hm3.trans hB2.2.1, by csym_reg hr3 [hxS2, L],
    (csym_reg_keep hr3 xE).trans hxE2,
    fun i hi h1 h2 => ((csym_keep11_ne hr3 xS) i hi h1).trans (hB2.2.2.2.2.2 i hi h1 h2)⟩

/-! ### `emitCPack` and `emitCTagDynLen` specs -/

theorem packBytesLE_lt : ∀ (bs : List (BitVec 8)), packBytesLE bs < 256 ^ bs.length
  | [] => by simp [packBytesLE]
  | b :: bs => by simp only [packBytesLE, List.length_cons, Nat.pow_succ']; have := b.isLt; have := packBytesLE_lt bs; pm_omega

private theorem packBytesLE_drop_mod : ∀ (bs : List (BitVec 8)) (j : Nat) (hj : j < bs.length),
    (packBytesLE (bs.drop j)) % 256 = (bs[j]'hj).toNat
  | [], _, hj => by simp at hj
  | b :: _, 0, _ => by simp only [List.drop_zero, packBytesLE, List.getElem_cons_zero]; have := b.isLt; pm_omega
  | _ :: bs, j + 1, hj => by simp only [List.drop_succ_cons, List.getElem_cons_succ]; exact packBytesLE_drop_mod bs j (by simp only [List.length_cons] at hj; pm_omega)

private theorem packBytesLE_drop_div : ∀ (bs : List (BitVec 8)) (j : Nat), (packBytesLE (bs.drop j)) / 256 = packBytesLE (bs.drop (j + 1))
  | [], _ => by simp [packBytesLE]
  | b :: bs, 0 => by simp only [List.drop_zero, List.drop_succ_cons, packBytesLE]; have := b.isLt; pm_omega
  | _ :: bs, j + 1 => by simp only [List.drop_succ_cons]; exact packBytesLE_drop_div bs j

theorem loadPackBytes_detT :
    ∀ (bs : List (BitVec 8)) (o B0 : Nat) (_ : BlockAt p o (loadPackBytes bs)) (_ : 64 ≤ w) (_ : bs.length ≤ 8),
      ∃ g, DetB (spec := spec) w M p o (loadPackBytes bs).length (fun _ => True) g
        (fun c c' => (c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧ c'.data.regs xA = packBytesLE bs ∧
          ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c'.data.regs i = c.data.regs i) ∧ TouchedBelow B0 c c')
        (loadPackBytes bs).length
  | [], o, B0, hb, hw, _ =>
    ⟨_, detT_csym_ns_mk hb (by dsimp only [loadPackBytes]; csym_run)
      (fun _ _ => by pm_csym_safe []) (fun _ _ => by pm_csym_touch [])
      fun _ _ _ hq hr hm => ⟨hq, hm, by csym_reg hr []; rfl, csym_keep11_ne hr xA⟩⟩
  | [b], o, B0, hb, hw, _ =>
    ⟨_, (constByte_detT (spec := spec) (M := M) o B0 xA b hb hw (by decide)).mono' (fun _ _ => trivial)
      (fun _ _ _ ⟨⟨hq, hm, hxA, hK⟩, ht⟩ =>
        ⟨⟨hq, hm, by simp [packBytesLE, hxA], fun i hi hne => hK i hne (fun h => by subst h; simp at hi)⟩, ht⟩) le_rfl⟩
  | b :: b2 :: rest, o, B0, hb, hw, hlen => by
    set tail := b2 :: rest
    have hpack_tail : packBytesLE tail < 256 ^ 7 :=
      lt_of_lt_of_le (packBytesLE_lt tail) (Nat.pow_le_pow_right (by norm_num) (by simp only [List.length_cons] at hlen; pm_omega))
    have hlen_cons : (loadPackBytes (b :: tail)).length = (loadPackBytes tail).length + 8 := by dsimp only [tail]; simp [loadPackBytes]
    have hb' : BlockAt p o (loadPackBytes tail ++
        ((([.const u5 8, .bin .shiftLeft xA xA u5] : RIs) ++ constByte u2 b) ++ [.bin .add xA xA u2])) := by
      simpa only [loadPackBytes, tail, List.append_assoc] using hb
    have hb_lt := b.isLt; have hsh_b : (b.toNat / 16) <<< 4 = (b.toNat / 16) * 16 := Nat.shiftLeft_eq _ _
    have hsh_t : (packBytesLE tail) <<< 8 = 256 * packBytesLE tail := by rw [Nat.shiftLeft_eq]; pm_omega
    refine detTAt_intro fun c0 _ =>
      sTB (loadPackBytes_detT tail o B0 hb'.left hw (by simp only [List.length_cons] at hlen; pm_omega)) trivial
        (fun c1 ⟨hq1, hm1, hxA1, hK1⟩ => by
          rw [show (loadPackBytes (b :: tail)).length - (loadPackBytes tail).length = 8 by rw [hlen_cons]; pm_omega]
          pm_csym_end_ns hb'.right [constByte] [hxA1, hsh_b, hsh_t] => c2 hq2 hr2 hm2
          exact ⟨hq2.trans hq1, hm2.trans hm1, by csym_reg hr2 [hxA1, hsh_b, hsh_t, packBytesLE]; pm_omega,
            fun i hi hne => ((csym_keep11_ne hr2 xA) i hi hne).trans (hK1 i hi hne)⟩) rfl (by pm_omega) (by pm_omega)

theorem emitCPackLoop_detT (oL B0 : Nat) (hb : BlockAt p oL (emitCPackLoop oL))
    (fp hp : Nat) (bs : List (BitVec 8)) (m0 : Nat → Nat) (q0 : Nat)
    (isB : Bool) (xs : List (BitVec 8)) (hw : 64 ≤ w) (hlen : bs.length ≤ 8)
    (hfh : Fits w (hp + 108020)) (hB : hp + 108020 < B0) :
    ∃ g, DetB (spec := spec) w M p oL 36
      (fun c => RecOutSt w fp hp m0 q0 isB xs c ∧ c.data.regs xA = packBytesLE bs ∧ c.data.regs xF = bs.length ∧ c.data.regs u4 = 0) g
      (fun c c' => (RecOutSt w fp hp m0 q0 isB (xs ++ bs) c' ∧ KeepScr1 hp c c' ∧ c'.data.regs xS = c.data.regs xS) ∧
        TouchedBelow B0 c c') (38 * bs.length + 1) := by
  set K := bs.length; obtain ⟨hbr, hbB, hjmp⟩ := loopParts 34 hb rfl
  have hbB_emit : BlockAt p (oL + 7) (emitCByteReg (oL + 7)) := by simpa [const256] using hbB.left.right
  have hbB_tail : BlockAt p (oL + 32) ([.const u4 1, .bin .sub xF xF u4, .const u4 0] : RIs) := by simpa [const256] using hbB.right
  refine detTAt_intro fun c0 ⟨hR0, hxA0, hxF0, hu4_0⟩ => ?_
  let PInv (k : Nat) (c : RAMCfg numRegs) : Prop :=
    k ≤ K ∧ RecOutSt w fp hp m0 q0 isB (xs ++ bs.take (K - k)) c ∧ KeepScr1 hp c0 c ∧
    c.data.regs xA = packBytesLE (bs.drop (K - k)) ∧ c.data.regs xF = k ∧ c.data.regs u4 = 0 ∧ c.data.regs xS = c0.data.regs xS
  have hLoop := esr_for_det (spec := spec) (M := M) (w := w) (tB := 36) B0 hbr hjmp PInv (fun _ _ _ h => h)
    (fun _ ⟨_, _, _, _, hxF, hu4, _⟩ => by simp [condHolds, hxF, hu4])
    (fun _ _ ⟨_, _, _, _, hxF, hu4, _⟩ => by simp [condHolds, hxF, hu4]) fun k c ⟨hk, hR, hscr, hxA, hxF, _, hS⟩ => by
      set j := K - (k + 1)
      have hj_lt : j < bs.length := by pm_omega
      have hj_next : K - k = j + 1 := by pm_omega
      have hv_lt : packBytesLE (bs.drop j) < 2 ^ 64 := by
        have := packBytesLE_lt (bs.drop j)
        have := Nat.pow_le_pow_right (n := 256) (by norm_num) (show (bs.drop j).length ≤ 8 by simp; pm_omega)
        have : (256 : Nat) ^ 8 = 2 ^ 64 := by norm_num
        pm_omega
      have hmod_lt : packBytesLE (bs.drop j) % 256 < 2 ^ 64 := lt_of_le_of_lt (Nat.mod_le _ _) hv_lt
      have hdiv_lt : packBytesLE (bs.drop j) / 256 < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hv_lt
      pm_csym_step_ns 6 hbB.left.left [const256] [hxA] => c1 hq1 hr1 hm1
      have hxE1 : c1.data.regs xE = (bs[j]'hj_lt).toNat := by csym_reg hr1 [hxA]; exact packBytesLE_drop_mod bs j hj_lt
      have hxA1 : c1.data.regs xA = packBytesLE (bs.drop (j + 1)) := by csym_reg hr1 [hxA]; exact packBytesLE_drop_div bs j
      refine sTB (emitCByteReg_detT (spec := spec) (M := M) (oL + 7) B0 hbB_emit fp hp m0 q0 isB (xs ++ bs.take j) (bs[j]'hj_lt) hw hfh hB)
        ⟨recOutSt_csym hR hq1 hr1 hm1, hxE1⟩ (fun c2 ⟨hR2, hscr2, hA2, hS2, _, hF2⟩ => ?_) (by pm_omega) (by pm_omega) (by pm_omega)
      have hxF2 : c2.data.regs xF = k + 1 := hF2.trans ((csym_reg_keep hr1 xF).trans hxF)
      pm_csym_end_ns hbB_tail [hxF2] => c3 hq3 hr3 hm3
      have htk : xs ++ bs.take (K - k) = (xs ++ bs.take j) ++ [bs[j]'hj_lt] := by
        rw [hj_next, List.take_add_one, List.getElem?_eq_getElem hj_lt, Option.toList_some, List.append_assoc]
      exact ⟨by pm_omega, by rw [htk]; exact recOutSt_csym hR2 hq3 hr3 hm3,
        ks1_trans (ks1_trans hscr (ks1_mem hm1)) (ks1_trans hscr2 (ks1_mem hm3)),
        by rw [hj_next]; exact (csym_reg_keep hr3 xA).trans (hA2.trans hxA1),
        by csym_reg hr3 [hxF2]; pm_omega, by csym_reg hr3 [],
        (csym_reg_keep hr3 xS).trans (hS2.trans ((csym_reg_keep hr1 xS).trans hS))⟩
  exact detTAt_mono (hLoop K c0 ⟨le_rfl, by simpa using hR0, fun _ _ _ => rfl, by simpa using hxA0, hxF0, hu4_0, rfl⟩)
    (fun _ ⟨_, hR, hscr, _, _, _, hS⟩ => ⟨by simpa [K] using hR, hscr, hS⟩) rfl (by pm_omega) le_rfl

theorem emitCPack_detT (bs : List (BitVec 8)) (o B0 : Nat) (hb : BlockAt p o (emitCPack bs o))
    (fp hp : Nat) (m0 : Nat → Nat) (q0 : Nat) (isB : Bool) (xs : List (BitVec 8))
    (hw : 64 ≤ w) (hlen : bs.length ≤ 8) (hfh : Fits w (hp + 108020)) (hB : hp + 108020 < B0) :
    ∃ g, DetB (spec := spec) w M p o (emitCPack bs o).length (RecOutSt w fp hp m0 q0 isB xs) g
      (fun c c' => (RecOutSt w fp hp m0 q0 isB (xs ++ bs) c' ∧ KeepScr1 hp c c' ∧ c'.data.regs xS = c.data.regs xS) ∧
        TouchedBelow B0 c c')
      (38 * bs.length + (loadPackBytes bs).length + 3) := by
  have hLen : (emitCPack bs o).length = (loadPackBytes bs).length + 38 := by simp [emitCPack]
  have hbL : BlockAt p (o + (loadPackBytes bs).length + 2) (emitCPackLoop (o + (loadPackBytes bs).length + 2)) := by
    simpa [emitCPack, Nat.add_assoc] using hb.right
  refine detTAt_intro fun c0 hR0 => sTB (loadPackBytes_detT (spec := spec) (M := M) bs o B0 hb.left.left hw hlen) trivial
    (fun c1 ⟨hq1, hm1, hxA1, hK1⟩ => by
      pm_csym_step_ns 2 hb.left.right [] => c2 hq2 hr2 hm2
      exact sTBe (emitCPackLoop_detT (spec := spec) (M := M) (o + (loadPackBytes bs).length + 2) B0 hbL fp hp bs m0 q0 isB xs hw hlen hfh hB)
        ⟨recOutSt_csym (recOutSt_keep1 hR0 hq1 hm1 (by decide) hK1) hq2 hr2 hm2,
          (csym_reg_keep hr2 xA).trans hxA1, by csym_reg hr2 [], by csym_reg hr2 []⟩
        (fun _ ⟨hR', hscr', hS'⟩ => ⟨hR', ks1_trans (ks1_mem (hm2.trans hm1)) hscr',
          hS'.trans ((csym_reg_keep hr2 xS).trans (hK1 xS (by decide) (by decide)))⟩)
        (by pm_omega) (by pm_omega) (by pm_omega)) rfl (by pm_omega) (by pm_omega)

theorem emitCTagDynLen_detT (tag : BitVec 8) (base o B0 : Nat) (hb : BlockAt p o (emitCTagDynLen tag base o))
    (fp hp u : Nat) (m0 : Nat → Nat) (q0 : Nat) (isB : Bool) (xs : List (BitVec 8))
    (hw : 64 ≤ w) (hbase : base + u < 256) (hfh : Fits w (hp + 108020)) (hB : hp + 108020 < B0) :
    ∃ g, DetB (spec := spec) w M p o 52 (fun c => RecOutSt w fp hp m0 q0 isB xs c ∧ c.data.regs u3 = u) g
      (fun c c' => (RecOutSt w fp hp m0 q0 isB (xs ++ [tag, BitVec.ofNat 8 (base + u)]) c' ∧
        KeepScr1 hp c c' ∧ c'.data.regs xS = c.data.regs xS) ∧ TouchedBelow B0 c c') 100 := by
  have hbase_bv : (BitVec.ofNat 8 base).toNat = base := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by pm_omega)]
  have hsum_bv : (BitVec.ofNat 8 (base + u)).toNat = base + u := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbase]
  have htag := tag.isLt
  have hsh1 : (base / 16) <<< 4 = (base / 16) * 16 := Nat.shiftLeft_eq _ _
  have hsh2 : (base / 16 * 16 + base % 16 + u) <<< 8 = 256 * (base + u) := by rw [Nat.shiftLeft_eq]; pm_omega
  have hsh3 : (tag.toNat / 16) <<< 4 = (tag.toNat / 16) * 16 := Nat.shiftLeft_eq _ _
  have hbL : BlockAt p (o + 16) (emitCPackLoop (o + 16)) := hb.right
  refine detTAt_intro fun c0 ⟨hR0, hu3_0⟩ => ?_
  pm_csym_step_ns 16 hb.left [constByte] [hu3_0, hbase_bv, hsh1, hsh2, hsh3] => c4 hq4 hr4 hm4
  exact sTBe (emitCPackLoop_detT (spec := spec) (M := M) (o + 16) B0 hbL fp hp [tag, BitVec.ofNat 8 (base + u)] m0 q0 isB xs hw (by simp) hfh hB)
    ⟨recOutSt_csym hR0 hq4 hr4 hm4,
      by csym_reg hr4 [hu3_0, hbase_bv, hsh1, hsh2, hsh3, packBytesLE, hsum_bv]; pm_omega,
      by csym_reg hr4 []; rfl, by csym_reg hr4 []⟩
    (fun _ ⟨hR', hscr', hS'⟩ => ⟨hR', ks1_trans (ks1_mem hm4) hscr', hS'.trans (csym_reg_keep hr4 xS)⟩)
    (by pm_omega) (by pm_omega) (by simp)

/-! ### `emitCTagVar`, `emitCU32C`, `emitCI32C`, `emitCLenHdr`, and `mkBodyLenCode` specs -/

private def emitCTagVarTail : RIs :=
  ([.const u4 1, .bin .sub u3 xF u4, .bin .sub u2 u4 xA, .bin .sub u2 u4 u2,
    .bin .add u2 u2 u3, .bin .sub xF u4 u2, .bin .sub xF u4 xF] : RIs) ++ emitCTagVarStep ++ ([.const u4 0] : RIs)

private theorem emitCTagVarTail_detT (oT B0 : Nat) (hb : BlockAt p oT emitCTagVarTail)
    (v f : Nat) (hw : 64 ≤ w) (hv : v < 2 ^ 64) (hf : f = 1 ∨ f = 2) :
    DetB (spec := spec) w M p oT 19 (fun c => c.data.regs xA = v ∧ c.data.regs xF = f) (execs emitCTagVarTail)
      (fun c c' => (c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧ c'.data.regs xA = v / 128 ∧
        c'.data.regs xE = v % 128 + (1 - (1 - v / 128)) * 128 ∧ c'.data.regs xF = (if f = 2 then 1 else 1 - (1 - v)) ∧
        c'.data.regs u4 = 0 ∧ ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → i ≠ xE → i ≠ xF → c'.data.regs i = c.data.regs i) ∧
        TouchedBelow B0 c c') 19 := by
  have hv_mod : v % 128 < 128 := Nat.mod_lt v (by decide)
  have hv_div : v / 128 ≤ v := Nat.div_le_self v 128
  exact detT_csym_ns_mk hb (by dsimp only [emitCTagVarTail, emitCTagVarStep]; csym_run)
    (fun _ ⟨hA, hF⟩ => by pm_csym_safe [hA, hF]) (fun _ _ => by pm_csym_touch [])
    fun _ ⟨hA, hF⟩ _ hq hr hm => ⟨hq, hm, by csym_reg hr [hA], by csym_reg hr [hA],
      by csym_reg hr [hA, hF]; rcases hf with rfl | rfl <;> (simp; try pm_omega),
      by csym_reg hr [], fun i hi h1 h2 h3 => (csym_keep11_excl hr [xA, xE, xF]) i hi (by simp [h1, h2, h3])⟩

theorem emitCTagVar_detT (tag : BitVec 8) (o B0 : Nat) (hb : BlockAt p o (emitCTagVar tag o))
    (fp hp n : Nat) (m0 : Nat → Nat) (q0 : Nat) (isB : Bool) (xs : List (BitVec 8))
    (hw : 64 ≤ w) (hn : n < 2 ^ 64) (hfh : Fits w (hp + 108020)) (hB : hp + 108020 < B0) :
    ∃ g, DetB (spec := spec) w M p o 53 (fun c => RecOutSt w fp hp m0 q0 isB xs c ∧ c.data.regs xA = n) g
      (fun c c' => (RecOutSt w fp hp m0 q0 isB (xs ++ (tag :: leb n)) c' ∧ KeepScr1 hp c c' ∧
        c'.data.regs xS = c.data.regs xS) ∧ TouchedBelow B0 c c')
      (48 * lebLen n + 56) := by
  set K := lebLen n; have hK_pos : 1 ≤ K := lebLen_pos n
  have hbL : BlockAt p (o + 7) (emitCTagVarLoop (o + 7)) := hb.right
  obtain ⟨hbr, hbB, hjmp⟩ := loopParts 44 hbL rfl
  have hbBT : BlockAt p (o + 33) emitCTagVarTail :=
    (show BlockAt p (o + 8) (emitCByteReg (o + 8) ++ emitCTagVarTail) by
      simpa [emitCTagVarBody, emitCTagVarTail, List.append_assoc] using hbB).right
  refine detTAt_intro fun c0 ⟨hR0, hxA0⟩ => ?_
  have runBody : ∀ {c : RAMCfg numRegs} {ys : List (BitVec 8)} {bCur : BitVec 8} {v f : Nat} {Post : RAMCfg numRegs → Prop},
      v < 2 ^ 64 → (f = 1 ∨ f = 2) → RecOutSt w fp hp m0 q0 isB ys c → KeepScr1 hp c0 c →
      c.data.regs xE = bCur.toNat → c.data.regs xA = v → c.data.regs xF = f → c.data.regs xS = c0.data.regs xS →
      (∀ c', RecOutSt w fp hp m0 q0 isB (ys ++ [bCur]) c' → KeepScr1 hp c0 c' → c'.data.regs xA = v / 128 →
        c'.data.regs xE = v % 128 + (1 - (1 - v / 128)) * 128 → c'.data.regs xF = (if f = 2 then 1 else 1 - (1 - v)) →
        c'.data.regs u4 = 0 → c'.data.regs xS = c0.data.regs xS → Post c') →
      DetTAt (spec := spec) w M p (o + 8) 44 c Post 46 B0 :=
    fun {c ys bCur v f Post} hv hf hR hscr hxE hxA hxF hxS hCont =>
      sTB (emitCByteReg_detT (spec := spec) (M := M) (o + 8) B0 hbB.left.left.left fp hp m0 q0 isB ys bCur hw hfh hB) ⟨hR, hxE⟩
        (fun c1 ⟨hR1, hscr1, hA1, hS1, _, hF1⟩ =>
          sTe (emitCTagVarTail_detT (spec := spec) (M := M) (o + 33) B0 hbBT v f hw hv hf) ⟨hA1.trans hxA, hF1.trans hxF⟩
            (fun c2 ⟨hq2, hm2, hxA2, hxE2, hxF2, hu4_2, hK2⟩ => hCont c2
              (recOutSt_tr hR1 hq2 hm2 fun i hi => hK2 i (st17_lt11 hi)
                (fun h => by subst h; simp +decide at hi)
                (fun h => by subst h; simp +decide at hi)
                (fun h => by subst h; simp +decide at hi))
              (ks1_trans (ks1_trans hscr hscr1) (ks1_mem hm2))
              hxA2 hxE2 hxF2 hu4_2 ((hK2 xS (by decide) (by decide) (by decide) (by decide)).trans (hS1.trans hxS)))
            (by pm_omega) (by pm_omega) (by pm_omega)) rfl (by pm_omega) (by pm_omega)
  let VInv (k : Nat) (c : RAMCfg numRegs) : Prop :=
    k ≤ K ∧ RecOutSt w fp hp m0 q0 isB (xs ++ (tag :: (leb n).take (K - k))) c ∧ KeepScr1 hp c0 c ∧
    (K - k < K → c.data.regs xE = vbyte n (K - k)) ∧ c.data.regs xA = n / 128 ^ ((K - k) + 1) ∧
    c.data.regs xF = (if K - k < K then 1 else 0) ∧ c.data.regs u4 = 0 ∧ c.data.regs xS = c0.data.regs xS
  have hLoop := esr_for_det (spec := spec) (M := M) (w := w) (tB := 46) B0 hbr hjmp VInv (fun _ _ _ h => h)
    (fun _ ⟨_, _, _, _, _, hxF, hu4, _⟩ => by simp only [Nat.sub_zero, lt_irrefl, ↓reduceIte] at hxF; simp [condHolds, hxF, hu4])
    (fun k _ ⟨hk, _, _, _, _, hxF, hu4, _⟩ => by simp only [show K - (k + 1) < K by pm_omega, ↓reduceIte] at hxF; simp [condHolds, hxF, hu4])
    fun k c ⟨hk, hR, hscr, hxE, hxA, hxF, _, hS⟩ => by
      set j := K - (k + 1)
      have hj_lt : j < K := by pm_omega
      have hj_next : K - k = j + 1 := by pm_omega
      simp only [hj_lt, ↓reduceIte] at hxF; set v := n / 128 ^ (j + 1)
      have hb_eq : (BitVec.ofNat 8 (vbyte n j)).toNat = vbyte n j := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (vbyte_lt n j)]
      exact runBody (ys := xs ++ (tag :: (leb n).take j)) (bCur := BitVec.ofNat 8 (vbyte n j))
        (lt_of_le_of_lt (Nat.div_le_self _ _) hn) (.inl rfl) (recOutSt_goto _ hR) hscr (by rw [hb_eq]; exact hxE hj_lt) hxA hxF hS
        fun c' hR' hscr' hxA' hxE' hxF' hu4' hS' => by
          have htk : xs ++ (tag :: (leb n).take (K - k)) = (xs ++ (tag :: (leb n).take j)) ++ [BitVec.ofNat 8 (vbyte n j)] := by
            rw [hj_next, leb_take_step hj_lt]; simp [List.append_assoc]
          have hv_div : v / 128 = n / 128 ^ (j + 2) := by dsimp only [v]; rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
          refine ⟨by pm_omega, by rw [htk]; exact hR', hscr',
            fun _ => by rw [hj_next]; exact hxE'.trans (by unfold vbyte; rw [hv_div]),
            by rw [hj_next]; exact hxA'.trans hv_div, ?_, hu4', hS'⟩
          rw [hj_next, hxF']; simp only [show (1 : Nat) ≠ 2 by decide, ↓reduceIte]
          by_cases hj1_lt : j + 1 < K
          · have := leb_div_pos j n hj1_lt; simp only [hj1_lt, ↓reduceIte]; pm_omega
          · have hz : n / 128 ^ (j + 1) = 0 := by rw [show j + 1 = K by pm_omega]; exact leb_div_end n
            simp [hj1_lt, hz]
  have htag := tag.isLt; have hsh_t : (tag.toNat / 16) <<< 4 = (tag.toNat / 16) * 16 := Nat.shiftLeft_eq _ _
  pm_csym_step_ns 7 hb.left [constByte] [hsh_t] => c2 hq2 hr2 hm2
  refine detTAt_reidx (detTAt_loop_step (tB := 46) (T := 48 * K + 49) hbr hjmp
      (by simp [condHolds, show c2.data.regs xF = 2 by csym_reg hr2 [], show c2.data.regs u4 = 0 by csym_reg hr2 []]) ?_ rfl (by pm_omega))
    (by pm_omega) (by pm_omega) (by pm_omega)
  exact runBody (ys := xs) (bCur := tag) hn (.inr rfl) (recOutSt_csym hR0 hq2 hr2 hm2) (ks1_mem hm2)
    (by csym_reg hr2 [hsh_t]; pm_omega) ((csym_reg_keep hr2 xA).trans hxA0) (by csym_reg hr2 []) (csym_reg_keep hr2 xS)
    fun c' hR' hscr' hxA' hxE' hxF' hu4' hS' =>
      detTAt_mono (hLoop K (goto c' (o + 7)) ⟨le_rfl, by simpa using recOutSt_goto _ hR', hscr',
        fun _ => by simpa [vbyte] using hxE', by simpa using hxA', by simpa [show 0 < K by pm_omega] using hxF', hu4', hS'⟩)
        (fun _ ⟨_, hR, hscr, _, _, _, _, hS⟩ => ⟨by simpa [K, lebLen] using hR, hscr, hS⟩) rfl (by pm_omega) le_rfl

private theorem pre_tagVar_detT {o la l ta T B0 fp hp n : Nat} {tag : BitVec 8} {m0 : Nat → Nat} {q0 : Nat} {isB : Bool} {xs : List (BitVec 8)}
    {Pre : RAMCfg numRegs → Prop} {g : RAMCfg numRegs → RAMCfg numRegs}
    (hPre : DetB (spec := spec) w M p o la Pre g (fun c c' => (c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧
      c'.data.regs xA = n ∧ ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c'.data.regs i = c.data.regs i) ∧ TouchedBelow B0 c c') ta)
    (hbV : BlockAt p (o + la) (emitCTagVar tag (o + la))) (hw : 64 ≤ w) (hn : n < 2 ^ 64)
    (hfh : Fits w (hp + 108020)) (hB : hp + 108020 < B0) (hL : la + 53 = l) (hT : ta + (48 * lebLen n + 56) ≤ T) :
    ∃ f, DetB (spec := spec) w M p o l (fun c => RecOutSt w fp hp m0 q0 isB xs c ∧ Pre c) f
      (fun c c' => (RecOutSt w fp hp m0 q0 isB (xs ++ (tag :: leb n)) c' ∧ KeepScr1 hp c c' ∧
        c'.data.regs xS = c.data.regs xS) ∧ TouchedBelow B0 c c') T :=
  detTAt_intro fun c0 ⟨hR0, hP0⟩ =>
    sT hPre hP0 (fun c1 ⟨hq1, hm1, hxA1, hK1⟩ =>
      sTBe (emitCTagVar_detT (spec := spec) (M := M) tag (o + la) B0 hbV fp hp n m0 q0 isB xs hw hn hfh hB)
        ⟨recOutSt_keep1 hR0 hq1 hm1 (by decide) hK1, hxA1⟩
        (fun _ ⟨hR', hscr', hS'⟩ => ⟨hR', ks1_trans (ks1_mem hm1) hscr', hS'.trans (hK1 xS (by decide) (by decide))⟩)
        rfl (by pm_omega) (by pm_omega)) rfl (by pm_omega) (by pm_omega)

theorem emitCU32C_detT (tag : BitVec 8) (o B0 : Nat) (hb : BlockAt p o (emitCU32C tag o))
    (fp hp u : Nat) (m0 : Nat → Nat) (q0 : Nat) (isB : Bool) (xs : List (BitVec 8))
    (hw : 64 ≤ w) (hu : u < 2 ^ 32) (hfh : Fits w (hp + 108020)) (hB : hp + 108020 < B0) :
    ∃ g, DetB (spec := spec) w M p o 56 (fun c => RecOutSt w fp hp m0 q0 isB xs c ∧ c.data.regs xA = u) g
      (fun c c' => (RecOutSt w fp hp m0 q0 isB (xs ++ u32Fld tag u) c' ∧ KeepScr1 hp c c' ∧
        c'.data.regs xS = c.data.regs xS) ∧ TouchedBelow B0 c c') 305 :=
  emitCFld_ite_detT hb rfl rfl (by decide) fp hp u m0 q0 isB xs (u32Fld tag u) hw (fun h => by simp [u32Fld, h])
    (fun hnz hbE =>
      let ⟨gV, hgV⟩ := emitCTagVar_detT (spec := spec) (M := M) tag (o + 2) B0 hbE fp hp u m0 q0 isB xs hw (lt_trans hu (by decide)) hfh hB
      have := lebLen_u32 hu
      ⟨gV, hgV.mono' (fun _ h => h) (fun _ _ _ ⟨⟨hR, hscr, hS⟩, ht⟩ => ⟨⟨by simpa [u32Fld, hnz] using hR, hscr, hS⟩, ht⟩) (by pm_omega)⟩)

theorem emitCI32C_detT (tag : BitVec 8) (o B0 : Nat) (hb : BlockAt p o (emitCI32C tag o))
    (fp hp u : Nat) (m0 : Nat → Nat) (q0 : Nat) (isB : Bool) (xs : List (BitVec 8))
    (hw : 64 ≤ w) (hu : u < 2 ^ 32) (hfh : Fits w (hp + 108020)) (hB : hp + 108020 < B0) :
    ∃ g, DetB (spec := spec) w M p o 67 (fun c => RecOutSt w fp hp m0 q0 isB xs c ∧ c.data.regs xA = u) g
      (fun c c' => (RecOutSt w fp hp m0 q0 isB (xs ++ i32Fld tag u) c' ∧ KeepScr1 hp c c' ∧
        c'.data.regs xS = c.data.regs xS) ∧ TouchedBelow B0 c c') 555 :=
  emitCFld_ite_detT hb rfl rfl (by decide) fp hp u m0 q0 isB xs (i32Fld tag u) hw (fun h => by simp [i32Fld, h])
    (fun hnz hbE =>
      have := lebLen_u64 (sext32_lt hu)
      let ⟨g, hg⟩ := pre_tagVar_detT (sext32XA_detT (spec := spec) (M := M) (o + 2) B0 hbE.left u hw hu) hbE.right hw (sext32_lt hu) hfh hB rfl (by pm_omega) (T := 552)
      ⟨g, hg.mono' (fun _ h => h) (fun _ _ _ ⟨⟨hR, hscr, hS⟩, ht⟩ => ⟨⟨by simpa [i32Fld, hnz] using hR, hscr, hS⟩, ht⟩) le_rfl⟩)

theorem emitCLenHdr_detT (tag : BitVec 8) (o B0 : Nat) (hb : BlockAt p o (emitCLenHdr tag o))
    (fp hp L : Nat) (m0 : Nat → Nat) (q0 : Nat) (isB : Bool) (xs : List (BitVec 8))
    (hw : 64 ≤ w) (hfh : Fits w (hp + 108020)) (hB : hp + 108020 < B0) :
    ∃ g, DetB (spec := spec) w M p o 62 (fun c => RecOutSt w fp hp m0 q0 isB xs c ∧ c.data.regs xA = L) g
      (fun c c' => (RecOutSt w fp hp m0 q0 isB (xs ++ (tag :: leb (L % 2 ^ 64))) c' ∧ KeepScr1 hp c c' ∧
        c'.data.regs xS = c.data.regs xS) ∧ TouchedBelow B0 c c') 546 :=
  have := lebLen_mod64 L
  pre_tagVar_detT ((maskMod64XA_detT (spec := spec) (M := M) o B0 hb.left hw).mono' (fun _ _ => trivial)
    (fun _ _ hA ⟨⟨hq, hm, hxA, hK⟩, ht⟩ => ⟨⟨hq, hm, hA ▸ hxA, hK⟩, ht⟩) le_rfl) hb.right hw (Nat.mod_lt _ (by positivity)) hfh hB rfl (by pm_omega)

theorem mkBodyLen_detT (o B0 : Nat) (hb : BlockAt p o (mkBodyLenCode o))
    (mk : MessageKeyGenerator) (hw : 64 ≤ w) (hfit : Fits w (mk.seed.length + 20)) :
    ∃ g, DetB (spec := spec) w M p o 45 (fun c => c.data.regs u3 = mk.counter.toNat ∧ c.data.regs xE = mk.seed.length) g
      (fun c c' => (c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧ c'.data.regs xF = (mkWireBody mk).length ∧
        c'.data.regs xE = mk.seed.length ∧ (∀ i : Fin numRegs, i.val < 11 → i ≠ xA → i ≠ xF → c'.data.regs i = c.data.regs i)) ∧
        TouchedBelow B0 c c') 160 := by
  set ctr := mk.counter.toNat; set L := mk.seed.length
  have hctr_le : u32FldLen ctr ≤ 6 := u32FldLen_le_6 mk.counter.isLt
  have hbU32 : BlockAt p (o + 1) (u32FldLenCode (o + 1)) := hb.left.left.right
  have hbMid : BlockAt p (o + 17) ([.copy xF u3, .const u1 0] : RIs) := hb.left.right
  have hbIte : BlockAt p (o + 19) (iteCode (.eq xE u1)
      ((([.copy xA xE] : RIs) ++ maskMod64XACode ++ lebLenCode (o + 30) ++
        ([.const u4 1, .bin .add u3 u3 u4, .bin .add u3 u3 xE, .bin .add xF xF u3] : RIs))) ([] : RIs) (o + 19)) := hb.right
  refine detTAt_intro fun c0 ⟨hu3_0, hxE0⟩ => ?_
  pm_csym_step_ns 1 hb.left.left.left [] => c0' hq0' hr0' hm0'
  refine sTB (u32FldLen_detT (spec := spec) (M := M) (o + 1) B0 hbU32 ctr c0.data.mem c0.data.regs c0.queries hw mk.counter.isLt)
    ⟨hq0', hm0', by csym_reg hr0' [hu3_0], csym_keep11_ne hr0' xA⟩ (fun c1 ⟨hq1, hm1, hu3_1, hrs1⟩ => ?_) rfl (by pm_omega) (by pm_omega)
  pm_csym_step_ns 2 hbMid [] => c2 hq2 hr2 hm2
  have hxE2 : c2.data.regs xE = L := (csym_reg_keep hr2 xE).trans ((hrs1 xE (by decide) (by decide)).trans hxE0)
  have hxF2 : c2.data.regs xF = u32FldLen ctr := by csym_reg hr2 [hu3_1]
  have hrs2 : ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → i ≠ xF → c2.data.regs i = c0.data.regs i :=
    fun i hi hA' hF' => ((csym_keep11_ne hr2 xF) i hi hF').trans (hrs1 i hi hA')
  refine detTAt_ite_cases (L = 0) hbIte
    (by simp [condHolds, hxE2, show c2.data.regs u1 = 0 by csym_reg hr2 []])
    (fun hL0 _ => detTAt_done ⟨hq2.trans hq1, hm2.trans hm1,
      by simpa [mkWireBody, List.eq_nil_of_length_eq_zero hL0, bytesFld] using hxF2, hxE2, hrs2⟩)
    (fun hL0 hbE => by
      have hseed_ne : mk.seed.isEmpty = false := by
        cases hs : mk.seed with | nil => exact (hL0 (by simp [L, hs])).elim | cons _ _ => rfl
      have hleb10 := lebLen_mod64 L; let rs2 := Function.update c0.data.regs xF (u32FldLen ctr)
      have hmask : (1 : Nat) <<< 63 + ((1 : Nat) <<< 63 - 1) = 2 ^ 64 - 1 := by decide
      have hband : Fits w (L &&& (2 ^ 64 - 1)) := fits_64 hw (lt_of_le_of_lt Nat.and_le_right (by decide))
      have hbPre : BlockAt p (o + 20) (([.copy xA xE] : RIs) ++ maskMod64XACode) := hbE.left.left
      have hbLeb : BlockAt p (o + 30) (lebLenCode (o + 30)) := by simpa [Nat.add_assoc] using hbE.left.right
      have hbAdd : BlockAt p (o + 40) ([.const u4 1, .bin .add u3 u3 u4, .bin .add u3 u3 xE, .bin .add xF xF u3] : RIs) := by
        simpa [Nat.add_assoc] using hbE.right
      simp only [List.length_append, List.length_cons, List.length_nil, maskMod64XACode_length, lebLenCode_length]
      pm_csym_step_ns 10 hbPre [maskMod64XACode] [hxE2, hmask] => c3 hq3 hr3 hm3
      refine sTB (lebLen_detT (spec := spec) (M := M) (o + 30) B0 hbLeb (L % 2 ^ 64) c0.data.mem rs2 c0.queries hw (Nat.mod_lt _ (by positivity)))
        ⟨hq3.trans (hq2.trans hq1), hm3.trans (hm2.trans hm1), by csym_reg hr3 [hxE2, hmask, and_two_pow_sub_one],
          fun i hi hA' => by
            rw [(csym_keep11_ne hr3 xA) i hi hA']
            by_cases hF' : i = xF
            · subst hF'; simp [rs2, hxF2]
            · simp only [rs2, Function.update_apply, hF', ↓reduceIte]; exact hrs2 i hi hA' hF'⟩
        (fun c4 ⟨hq4, hm4, hu3_4, hrs4⟩ => ?_) (by pm_omega) (by pm_omega) (by pm_omega)
      have hxE4 : c4.data.regs xE = L := by
        rw [hrs4 xE (by decide) (by decide)]; simp only [rs2, Function.update_apply, show xE ≠ xF by decide, ↓reduceIte]; exact hxE0
      have hxF4 : c4.data.regs xF = u32FldLen ctr := by simpa [rs2] using hrs4 xF (by decide) (by decide)
      pm_csym_end_ns hbAdd [hu3_4, hxE4, hxF4] => c5 hq5 hr5 hm5
      exact ⟨hq5.trans hq4, hm5.trans hm4,
        by csym_reg hr5 [hu3_4, hxE4, hxF4, mkWireBody, bytesFld, hseed_ne, Bool.false_eq_true,
             List.length_append, u32Fld_length, lenFld_length]; dsimp only [ctr, L]; pm_omega,
        (csym_reg_keep hr5 xE).trans hxE4,
        fun i hi hA' hF' => ((csym_keep11_ne hr5 xF) i hi hF').trans (by simpa [rs2, Function.update_apply, hF'] using hrs4 i hi hA')⟩)
    (by pm_omega) (by simp) (by pm_omega)

end CompactOps

end Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecordScan
