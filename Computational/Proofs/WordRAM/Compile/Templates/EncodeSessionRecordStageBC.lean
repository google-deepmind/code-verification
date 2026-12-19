/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecordScan -- proof-setup: allow-public-import
meta import Computational.Proofs.WordRAM.Compile.AutoCodec.Tactic
meta import Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec
meta import Computational.Proofs.WordRAM.Compile.RamSymExec.MicroTemplates
import Computational.Proofs.WordRAM.Compile.AutoCodec.Micro
import Computational.Proofs.WordRAM.Compile.AutoCodec.Tactic
import Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec
import Computational.Proofs.WordRAM.Compile.RamSymExec.MicroTemplates
meta import Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble
meta import Lean

/-!
# Stage (b) (clamped `SessionRecord` wire emitter) and Stage (c) (`EpochGhost` trailer & blob close)

Untrusted. Implements `stageBCCode dst o` (`≤ 3086` instructions, zero wide bits at `15 ≤ N`,
`dst ≤ N`, `o + stageBCCodeLen ≤ N`):

1. `StageBCPre`: post-Stage-(a) machine state (`RecOutSt` opened at `hp1`, `RcTableAt` in
   `[hp0 + 16, hp1)`, and precomputed metadata in scratch slots `hp1 + 1 .. 15`).
2. `stageBCode o`: emits `0x0a :: leb (totLen % 2^64) ++ sessWireBody` into `RecOutSt` at `hp1`
   using compact zero-wide-bit emitters and `RcTableAt` lengths, positioning `(xA, xS)` at
   `BitCodec.encode g.epoch ++ BitCodec.encode g.chainEpochs`.
3. `stageCCode dst o`: closes `BitCodec.encode bs.bytes` with `[false]`, copies
   `BitCodec.encode g.epoch` and lockstep `(senderRatchetKey, chainEpoch)` pairs via a shared
   `copyNatCode` loop, appends trailing `[false]`, and closes the `BinState` output blob at
   `hp1 + 16` into `mem[fp + dst]` via `append17FinCode dst`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecordStageBC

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

local macro_rules
  | `(tactic| esr_dstep_arith) =>
    `(tactic| first | with_reducible rfl | decide | pm_omega | (simp; try pm_omega))

local macro_rules
  | `(tactic| esr_dstep_leaf) =>
    `(tactic| (
      try repeat (with_reducible (first
        | apply Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecord.rst_goto'
        | apply Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecord.ast_goto'
        | apply Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecord.goto_mem
        | apply Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecord.goto_regs))
      first
        | with_reducible assumption | with_reducible rfl | exact True.intro
        | (with_reducible apply Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecord.rst_eq_xs; with_reducible assumption; rfl)
        | (with_reducible apply Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecord.ast_eq_out; with_reducible assumption; rfl)
        | (intro _ _ _; pm_omega) | skip))


open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond
  Fits wordsFor unpackWords natToBits instBitCodecList)
open _root_.ReductionDsl (bits partyToBool hdrT hdrOfV e2eRecordExtras e2eEncodeSessionRecord
  ghostStIo binStIo)
open CryptoGames (Party)
open CryptoGames.LibsignalSession (PublicKey IdentityKey PrivateKey KeyPair ChainKey
  MessageKeyGenerator SenderChain ReceiverChain SessionState GhostState)
open CryptoGames.HMAC (keyToBytes32)
open CryptoVerification.E2E (Bytes BinState EpochGhost encodeRecordUnderExtras
  binStateOfUnderExtras ofU8)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_cons execs_nil
  execs_queries)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (DetB.len_eq)
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (sb unpackWords_eq_iff_sb)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2
  u3 u4 u5 Keep)
open Computational.Proofs.WordRAM.Compile.Templates.BlobCopy (fl fl_length encode_eq_fl)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length div_lt_wordsFor)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (fits_64 DetT DetTAt
  detTAt_intro detTAt_done detTAt_mono detTAt_reidx detTAt_seq detTAt_ite_true1
  detTAt_ite_false detTAt_ite_true_nil_seq detTAt_ite_true_seq detTAt_ite_false_seq
  detTAt_loop_done detTAt_loop_step symExecC csym_reg_keep detTAt_csym detTAt_csym_end
  detTAt_csym_ns detTAt_csym_ns_end detT_csym_mk detT_csym_ns_mk sTB sTBe sTe)
open Computational.Proofs.WordRAM.DslBitCodecProofs (natToBits_length_le encode_nat_length_le)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (TouchedBelow)
open Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecord (leb lebLen
  lebLen_u32 lebLen_u64 sext32_lt u32Fld u32FldLen i32Fld i32FldLen lenFld lenFld_length
  bytesFld u32Fld_length i32Fld_length sRem recCapBytes
  AppendSt17 RecOutSt recOutSt_goto KeepScr1 st17Regs csym_regs_keep
  appendSt17_tr_mem appendSt17_tr appendSt17_csym recOutSt_tr recOutSt_csym recOutSt_of_upd_scr recOutSt_csym_upd1
  ldScr ldScr_length stScr stScr_length constByte constByte_length const32 const32_length
  const256 const256_length append17FinCode append17FinCode_length emitFalse17Code emitFalse17Code_length
  emitTrue17Code emitTrue17Code_length rdKCode rdKCode_length lebLenCode lebLenCode_length
  u32FldLenCode u32FldLenCode_length i32FldLenCode
  emitCRaw32 emitCRaw32_length emitCFramedBytes emitCFramedBytes_length emitCPad emitCPad_length
  copyRaw256Code copyRaw256Code_length copyNatCode copyNatCode_length
  DetE u32FldLen_le_6 i32FldLen_le_11
  append17Fin_detT emitBool17_detT rdK_detT lebLen_detT u32FldLen_detT i32FldLen_detT
  sp_ite sp_app sp_loop sp_constByte sp_wrCode sp_rdCode sp_lebLen sp_rdK sp_u32FldLen sp_i32FldLen
  sp_emitField17 sp_emitCRaw32 sp_emitCFramedBytes sp_emitCPad sp_copyRaw256 sp_copyNat)
open Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec (SymExpr SymMem SymRegs)
open Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecordScan (ldScr_detT
  stScr_detT emitCRaw32_detT emitCFramedBytes_detT emitCPad_detT copyRaw256_detT copyNat_detT
  flatMap_enc8_length encode_pk_eq encode_idKey_eq encode_privKey_eq encode_bv256_keyToBytes32
  keyToBytes32_length encode_e2eEncodeSessionRecord_eq SliceAt
  rdBit_of_slice rd32_of_slice encode_pk_len encode_idKey_len encode_privKey_len
  encode_ghostState_eq encode_opt_none encode_opt_some encode_senderChain_eq encode_chainKey_eq
  encode_receiverChain_eq encode_messageKey_eq encode_list_nil encode_list_cons
  mkWireBody rcWireBody MkTableAt tblSize RcTableAt Stage0APost
  sessWireBody lenFld_sessWireBody_eq
  rdBitCode rdBitCode_length scan1BytesCode scan1BytesCode_length loadPackBytes emitCPack
  emitCTagDynLen emitCTagDynLen_length emitCTagVar emitCTagVar_length
  emitCU32C emitCU32C_length emitCI32C emitCI32C_length emitCLenHdr emitCLenHdr_length
  sp_rdBit sp_scan1Bytes sp_emitCPack sp_emitCTagDynLen sp_emitCTagVar sp_emitCU32C
  sp_emitCI32C sp_emitCLenHdr
  rdBit_detT scan1Bytes_detT emitCPack_detT emitCTagDynLen_detT emitCTagVar_detT emitCU32C_detT
  emitCI32C_detT emitCLenHdr_detT)
open Computational.Proofs.WordRAM.Compile.AutoCodec.Micro (iteCode iteCode_length blkSplit loopParts)

local notation "RIs" => List (RAMInstr numRegs)
local syntax "clen " term:max " [" term,* "]" : tactic
local macro_rules
  | `(tactic| clen $d [$ls,*]) => do
    let all ← RamSymExec.SymExec.mkSimpArgs (#[d] ++ ls.getElems) #[
      ``List.length_append, ``List.length_cons, ``List.length_nil]
    `(tactic| simp only [$all,*])

/-! ## 1. Scratch invariants, `StageBCPre`, and `SrkTableAt` -/

section CombinatorsAndState

/-- Unified scratch preservation on `k ∈ [1, 16) \ excl`. -/
private def KeepExcl (excl : List Nat) (hp : Nat) (c c' : RAMCfg numRegs) : Prop :=
  ∀ k, 1 ≤ k → k < 16 → k ∉ excl → c'.data.mem (hp + k) = c.data.mem (hp + k)

private theorem KeepExcl.refl {e : List Nat} {hp : Nat} {c : RAMCfg numRegs} : KeepExcl e hp c c := fun _ _ _ _ => rfl
private theorem KeepExcl.trans {e : List Nat} {hp : Nat} {c1 c2 c3 : RAMCfg numRegs} (h1 : KeepExcl e hp c1 c2)
    (h2 : KeepExcl e hp c2 c3) : KeepExcl e hp c1 c3 := fun k h1' h16 hn => (h2 k h1' h16 hn).trans (h1 k h1' h16 hn)
private theorem KeepExcl.mono {e1 e2 : List Nat} {hp : Nat} {c c' : RAMCfg numRegs} (h : KeepExcl e1 hp c c')
    (hs : ∀ x ∈ e1, x ∈ e2 := by decide) : KeepExcl e2 hp c c' := fun k h1 h16 hn => h k h1 h16 fun hm => hn (hs k hm)
private theorem KeepExcl.of_scr {e : List Nat} {hp : Nat} {c c' : RAMCfg numRegs} (h : KeepScr1 hp c c') :
    KeepExcl e hp c c' := fun k h1 h16 _ => h k h1 h16
private theorem KeepExcl.of_mem {e : List Nat} {hp : Nat} {c c' : RAMCfg numRegs} (hm : c'.data.mem = c.data.mem) :
    KeepExcl e hp c c' := fun k _ _ _ => congrFun hm (hp + k)
private theorem KeepExcl.of_upd {e : List Nat} {hp s v : Nat} {c c' : RAMCfg numRegs}
    (hm : c'.data.mem = Function.update c.data.mem (hp + s) v) (hs : s ∈ e := by decide) : KeepExcl e hp c c' :=
  fun k _ _ hn => by rw [hm, Function.update_of_ne (by intro h; exact hn (show k = s by pm_omega ▸ hs))]
private theorem KeepExcl.of_upd2 {e : List Nat} {hp s1 v1 s2 v2 : Nat} {c c' : RAMCfg numRegs}
    (hm : c'.data.mem = Function.update (Function.update c.data.mem (hp + s1) v1) (hp + s2) v2)
    (hs1 : s1 ∈ e := by decide) (hs2 : s2 ∈ e := by decide) : KeepExcl e hp c c' :=
  fun k _ _ hn => by
    rw [hm, Function.update_of_ne (by intro h; exact hn (show k = s2 by pm_omega ▸ hs2)),
      Function.update_of_ne (by intro h; exact hn (show k = s1 by pm_omega ▸ hs1))]
private theorem KeepExcl.slot {e : List Nat} {hp : Nat} {c c' : RAMCfg numRegs} (h : KeepExcl e hp c c')
    (k : Nat) (h1 : 1 ≤ k := by decide) (h16 : k < 16 := by decide) (hn : k ∉ e := by decide) :
    c'.data.mem (hp + k) = c.data.mem (hp + k) := h k h1 h16 hn
private theorem kslot {hp : Nat} {c c' : RAMCfg numRegs} (h : KeepScr1 hp c c') (k : Nat)
    (h1 : 1 ≤ k := by decide) (h16 : k < 16 := by decide) : c'.data.mem (hp + k) = c.data.mem (hp + k) := h k h1 h16
private theorem KeepExcl.trScr {e : List Nat} {hp : Nat} {c1 c2 c3 : RAMCfg numRegs}
    (h1 : KeepExcl e hp c1 c2) (h2 : KeepScr1 hp c2 c3) : KeepExcl e hp c1 c3 := h1.trans (.of_scr h2)
private theorem KeepExcl.trMem {e : List Nat} {hp : Nat} {c1 c2 c3 : RAMCfg numRegs}
    (h1 : KeepExcl e hp c1 c2) (hm : c3.data.mem = c2.data.mem) : KeepExcl e hp c1 c3 := h1.trans (.of_mem hm)
private theorem KeepExcl.trUpd {e : List Nat} {hp s v : Nat} {c1 c2 c3 : RAMCfg numRegs}
    (h1 : KeepExcl e hp c1 c2) (hm : c3.data.mem = Function.update c2.data.mem (hp + s) v)
    (hs : s ∈ e := by decide) : KeepExcl e hp c1 c3 := h1.trans (.of_upd hm hs)
private theorem KeepExcl.trR {e1 e2 : List Nat} {hp : Nat} {c1 c2 c3 : RAMCfg numRegs}
    (h1 : KeepExcl e1 hp c1 c2) (h2 : KeepExcl e2 hp c2 c3) (hs : ∀ x ∈ e2, x ∈ e1 := by decide) :
    KeepExcl e1 hp c1 c3 := h1.trans (h2.mono hs)

/-- Lockstep extraction of `senderRatchetKey` slices along `RcTableAt` for Stage (c). -/
@[expose] def SrkTableAt (w : Nat) (m : Nat → Nat) (a hp : Nat) : Nat → List PublicKey → Prop
  | _, [] => True
  | q, srk :: srks => q + 2 < hp ∧ SliceAt w m a hp (m (q + 1)) (BitCodec.encode srk) ∧ SrkTableAt w m a hp (m (q + 2)) srks

theorem srkTableAt_of_rcTableAt {w a hp0 hp1 : Nat} {m0 m1 : Nat → Nat} (hm0 : ∀ x, x < hp0 → m1 x = m0 x) :
    ∀ (q S : Nat) (rcs : List ReceiverChain) (tail : List Bool),
      q + tblSize rcs ≤ hp1 → hp0 ≤ hp1 → RcTableAt m1 q S rcs →
      SliceAt w m0 a hp0 S (BitCodec.encode rcs ++ tail) → SrkTableAt w m1 a hp1 q (rcs.map (·.senderRatchetKey))
  | _, _, [], _, _, _, _, _ => trivial
  | q, S, rc :: rcs, tail, hq_le, h01, ⟨_, hS1, hq2, _, hrest⟩, hsl => by
    rw [encode_list_cons, List.append_assoc, List.append_assoc] at hsl
    have hsl1 := hsl.right; simp only [List.length_singleton] at hsl1
    have hsl_rc := hsl1.left; rw [encode_receiverChain_eq] at hsl_rc
    simp only [tblSize] at hq_le
    refine ⟨by pm_omega, by rw [hS1]; exact (hsl_rc.left.ext_mem hm0).mono_hp h01, ?_⟩
    rw [hq2]; exact srkTableAt_of_rcTableAt hm0 (q + 3 + 2 * rc.messageKeys.length) (S + 1 + (BitCodec.encode rc).length) rcs tail (by pm_omega) h01 hrest hsl1.right

theorem BlobAt.mono_ext {w hb hp0 hp1 pb : Nat} {m0 m1 : Nat → Nat} {bs : List Bool}
    (hw0 : 0 < w) (h : BlobAt w m0 hb hp0 pb bs) (hm : ∀ x, x < hp0 → m1 x = m0 x) (hle : hp0 ≤ hp1) :
    BlobAt w m1 hb hp1 pb bs := by
  obtain ⟨h0, h1, h2, hunp⟩ := h
  refine ⟨(hm pb (by pm_omega)).trans h0, h1, by pm_omega, ?_⟩
  rw [unpackWords_eq_iff_sb hw0] at hunp ⊢
  intro i hi
  have hdiv := div_lt_wordsFor hw0 hi; unfold sb; rw [hm (pb + 1 + i / w) (by pm_omega)]; exact hunp i hi

end CombinatorsAndState

/-! ## 2. Code definitions (`stageBCode`, `stageCCode`, `stageBCCode`) and exact lengths -/

section CodeDefs

@[expose] def emitPack2Raw32Code (b1 b2 : BitVec 8) (o : Nat) : List (RAMInstr numRegs) := emitCPack [b1, b2] o ++ (ldScr 1 xA ++ emitCRaw32 (o + 54))
@[expose] def emitPack3Raw32Code (b1 b2 b3 : BitVec 8) (o : Nat) : List (RAMInstr numRegs) := emitCPack [b1, b2, b3] o ++ (ldScr 1 xA ++ emitCRaw32 (o + 62))
@[expose] def emitReadU32FldCode (tag : BitVec 8) (o : Nat) : List (RAMInstr numRegs) := rdKCode 4 8 ++ (const32 u5 ++ (([.bin .add xS xS u5, .copy xA u3] : RIs) ++ (emitCU32C tag (o + 33) ++ ldScr 1 xA)))
@[expose] def emitScrU32FldCode (s : Nat) (tag : BitVec 8) (o : Nat) : List (RAMInstr numRegs) := ldScr s xA ++ emitCU32C tag (o + 3)
@[expose] def peekCkIdxCode : List (RAMInstr numRegs) := ([.copy xE xS] : RIs) ++ (const256 u5 ++ (([.bin .add xS xS u5] : RIs) ++ (rdKCode 4 8 ++ (([.copy xS xE] : RIs) ++ (stScr 2 u3 ++ ([.copy xA u3] : RIs))))))
@[expose] def emitChainKeyHdr (oH : Nat) : List (RAMInstr numRegs) := peekCkIdxCode ++ (u32FldLenCode (oH + 38) ++ (emitCTagDynLen 0x1a#8 34 (oH + 54) ++ (emitScrU32FldCode 2 0x08#8 (oH + 106) ++ (([.const u1 2] : RIs) ++ stScr 2 u1))))
@[expose] def skCkBody (oK : Nat) : List (RAMInstr numRegs) :=
  ldScr 2 u1 ++ ([.const u4 0] : RIs) ++ iteCode (.eq u1 u4) (emitChainKeyHdr (oK + 5)) (([.const u1 1] : RIs) ++ stScr 2 u1) (oK + 4) ++
    emitPack2Raw32Code 0x12#8 0x20#8 (oK + 179) ++ (ldScr 2 u1 ++ ([.const u4 1, .bin .sub u2 u1 u4] : RIs) ++ (const32 u5 ++ ([.bin .mul u5 u5 u2, .bin .add xS xS u5, .const u4 2] : RIs)))
@[expose] def skCkLoop (oS : Nat) : List (RAMInstr numRegs) := .branch (.eq u1 u4) (oS + 310 + 2) :: (skCkBody (oS + 1) ++ ([.jump oS] : RIs))
@[expose] def skCkSetup (oP : Nat) : List (RAMInstr numRegs) := ldScr 3 u2 ++ ([.const u4 1] : RIs) ++ iteCode (.eq u2 u4) (rdBitCode ++ ([.const u5 1, .bin .add xS xS u5, .const u1 2, .bin .sub u1 u1 u3] : RIs)) [.const u1 0] (oP + 4) ++ (stScr 2 u1 ++ ([.const u4 2] : RIs))
@[expose] def segB0Code (o : Nat) : List (RAMInstr numRegs) := ldScr 3 xA ++ (emitCLenHdr 0x0a#8 (o + 3) ++ ldScr 1 xA)
@[expose] def b1KeyStepBody (oB : Nat) : List (RAMInstr numRegs) :=
  ldScr 3 u1 ++ ([.const u4 0] : RIs) ++ iteCode (.eq u1 u4) (ldScr 3 u1 ++ ([.const u4 1] : RIs) ++ iteCode (.eq u1 u4) (emitCPack [0x22#8, 0x20#8] (oB + 10) ++ ([.const u3 1] : RIs))
      (rdBitCode ++ ([.const u5 1, .bin .add xS xS u5] : RIs) ++ iteCode (.eq u3 u4) (emitCPack [0x1a#8, 0x21#8, 0x05#8] (oB + 75) ++ ([.const u3 1] : RIs)) [.const u3 0] (oB + 74)) (oB + 9))
      (emitCPack [0x12#8, 0x21#8, 0x05#8] (oB + 138) ++ ([.const u3 1] : RIs)) (oB + 4) ++
    ([.const u4 0] : RIs) ++ iteCode (.eq u3 u4) (ldScr 1 xA ++ emitCRaw32 (oB + 203)) [] (oB + 199) ++ ldScr 3 u1 ++ ([.const u4 1, .bin .add u1 u1 u4] : RIs) ++ stScr 3 u1 ++ ([.const u4 3] : RIs)
@[expose] def b1KeyStepLoop (oL : Nat) : List (RAMInstr numRegs) := .branch (.eq u1 u4) (oL + 278 + 2) :: (b1KeyStepBody (oL + 1) ++ ([.jump oL] : RIs))
@[expose] def segB1Code (o : Nat) : List (RAMInstr numRegs) := emitReadU32FldCode 0x08#8 o ++ (([.const u1 0] : RIs) ++ stScr 3 u1 ++ ([.const u4 3] : RIs) ++ b1KeyStepLoop (o + 97) ++ (ldScr 1 xA ++ emitReadU32FldCode 0x28#8 (o + 380)))
@[expose] def mkSeedArm (oS : Nat) : List (RAMInstr numRegs) := emitCLenHdr 0x2a#8 oS ++ (ldScr 6 u1 ++ (([.const u5 1, .bin .add u1 u1 u5, .load xF u1] : RIs) ++ (ldScr 1 xA ++ (ldScr 2 xS ++ emitCFramedBytes (oS + 74)))))
@[expose] def mkEmitBody (oB : Nat) : List (RAMInstr numRegs) :=
  ([.const u5 1, .bin .add xS xS u5] : RIs) ++ (stScr 2 xS ++ (ldScr 6 u1 ++ ([.load xA u1] : RIs))) ++ emitCLenHdr 0x22#8 (oB + 9) ++
    (ldScr 6 u1 ++ (([.const u5 1, .bin .add u1 u1 u5, .load u2 u1, .const u4 9, .bin .mul u2 u2 u4, .bin .add u2 u2 u5, .bin .add xS xS u2] : RIs) ++ (ldScr 1 xA ++ (rdKCode 4 8 ++ ([.copy xA u3] : RIs))))) ++
    emitCU32C 0x08#8 (oB + 112) ++ (ldScr 6 u1 ++ ([.const u5 1, .bin .add u1 u1 u5, .load xA u1, .const u1 0] : RIs)) ++ iteCode (.eq xA u1) (mkSeedArm (oB + 176)) [] (oB + 175) ++
    (ldScr 2 xS ++ (ldScr 6 u1 ++ (([.const u5 1, .bin .add u2 u1 u5, .load u2 u2, .const u5 2, .bin .add u1 u1 u5] : RIs) ++ (stScr 6 u1 ++ (([.const u4 9, .bin .mul u2 u2 u4] : RIs) ++ (constByte u3 33#8 ++ (([.bin .add u2 u2 u3, .bin .add xS xS u2] : RIs) ++ (ldScr 1 xA ++ rdBitCode))))))))
@[expose] def mkEmitLoop (oM : Nat) : List (RAMInstr numRegs) := .branch (.eq u3 u4) (oM + 332 + 2) :: (mkEmitBody (oM + 1) ++ ([.jump oM] : RIs))
@[expose] def peekScIdxCode : List (RAMInstr numRegs) := ([.copy xE xS] : RIs) ++ (const256 u5 ++ (([.const u2 3, .bin .mul u5 u5 u2, .bin .add xS xS u5] : RIs) ++ (rdKCode 4 8 ++ ([.copy xS xE, .copy xA u3] : RIs))))
@[expose] def chainHdrSender (oS : Nat) : List (RAMInstr numRegs) := peekScIdxCode ++ (u32FldLenCode (oS + 37) ++ emitCTagDynLen 0x32#8 105 (oS + 53))
@[expose] def chainHdrRecv (oR : Nat) : List (RAMInstr numRegs) := ([.const u5 1, .bin .add xS xS u5] : RIs) ++ (ldScr 6 u1 ++ (([.load xA u1, .const u4 3, .bin .add u1 u1 u4] : RIs) ++ stScr 6 u1)) ++ emitCLenHdr 0x3a#8 (oR + 11)
@[expose] def chainLoopBody (oC : Nat) : List (RAMInstr numRegs) :=
  ldScr 3 u2 ++ ([.const u4 1] : RIs) ++ iteCode (.eq u2 u4) (chainHdrRecv (oC + 5)) (chainHdrSender (oC + 79)) (oC + 4) ++ emitPack3Raw32Code 0x0a#8 0x21#8 0x05#8 (oC + 184) ++ skCkSetup (oC + 311) ++ skCkLoop (oC + 335) ++
    (ldScr 3 u2 ++ ([.const u4 1] : RIs) ++ iteCode (.eq u2 u4) (rdBitCode ++ mkEmitLoop (oC + 661) ++ ([.const u5 1, .bin .add xS xS u5] : RIs) ++ rdBitCode) (([.const u1 0] : RIs) ++ stScr 3 u1 ++ rdBitCode) (oC + 651))
@[expose] def chainLoop (oL : Nat) : List (RAMInstr numRegs) := .branch (.eq u3 u4) (oL + 1020 + 2) :: (chainLoopBody (oL + 1) ++ ([.jump oL] : RIs))
@[expose] def segB23Code (o : Nat) : List (RAMInstr numRegs) :=
  rdBitCode ++ ([.const u5 1, .bin .add xS xS u5] : RIs) ++ iteCode (.eq u3 u4) (([.const u1 1] : RIs) ++ stScr 3 u1 ++ ([.const u3 1, .const u4 0] : RIs)) (([.const u1 0] : RIs) ++ stScr 3 u1 ++ rdBitCode) (o + 11) ++ chainLoop (o + 32) ++ ([.const u5 1, .bin .add xS xS u5] : RIs)
@[expose] def pendLenAlice (oL : Nat) : List (RAMInstr numRegs) :=
  ldScr 12 u2 ++ ([.const u4 0] : RIs) ++ iteCode (.eq u2 u4) (ldScr 13 xA ++ lebLenCode (oL + 8) ++ ([.const u4 1, .bin .add xF u3 u4] : RIs)) [.const xF 0] (oL + 4) ++ (ldScr 11 xA ++ i32FldLenCode (oL + 25) ++ ([.bin .add u3 xF u3] : RIs))
@[expose] def pendPreArm (oP : Nat) : List (RAMInstr numRegs) :=
  ldScr 8 u2 ++ ([.const u4 2] : RIs) ++ iteCode (.eq u2 u4) [.const u3 0] (pendLenAlice (oP + 7)) (oP + 4) ++ emitCTagDynLen 0x4a#8 35 (oP + 60) ++
    (ldScr 8 u1 ++ ldScr 12 u2 ++ ([.const u4 1, .bin .sub u1 u1 u4, .bin .mul u2 u1 u2, .const u4 0] : RIs)) ++ iteCode (.eq u2 u4) (ldScr 13 xA ++ emitCTagVar 0x08#8 (oP + 126)) [] (oP + 122)
@[expose] def b4EkLoopBody (oE : Nat) : List (RAMInstr numRegs) :=
  ldScr 3 u1 ++ ([.const u4 0] : RIs) ++ iteCode (.eq u1 u4) (emitCPack [0x6a#8, 0x21#8, 0x05#8] (oE + 5) ++ ([.const u3 1] : RIs))
      (ldScr 8 u2 ++ ([.const u4 0] : RIs) ++ iteCode (.eq u2 u4) (pendPreArm (oE + 71) ++ emitCPack [0x12#8, 0x21#8, 0x05#8] (oE + 251) ++ ([.const u3 1] : RIs)) [.const u3 0] (oE + 70)) (oE + 4) ++
    ([.const u4 0] : RIs) ++ iteCode (.eq u3 u4) (ldScr 4 u1 ++ emitCPad 4 8 (oE + 318)) [] (oE + 314) ++
    (ldScr 3 u1 ++ ([.const u4 0] : RIs) ++ iteCode (.eq u1 u4) [] ((ldScr 8 u2 ++ ([.const u4 2] : RIs) ++ iteCode (.eq u2 u4) [] (ldScr 11 xA ++ emitCI32C 0x18#8 (oE + 401)) (oE + 396)) ++ emitScrU32FldCode 9 0x50#8 (oE + 468) ++ emitScrU32FldCode 10 0x58#8 (oE + 527)) (oE + 390)) ++
    (ldScr 3 u1 ++ ([.const u4 1, .bin .add u1 u1 u4] : RIs) ++ stScr 3 u1 ++ ([.const u4 2] : RIs))
@[expose] def b4EkLoop (oL : Nat) : List (RAMInstr numRegs) := .branch (.eq u1 u4) (oL + 595 + 2) :: (b4EkLoopBody (oL + 1) ++ ([.jump oL] : RIs))
@[expose] def kybEmitArm (oA : Nat) : List (RAMInstr numRegs) :=
  ldScr 14 xA ++ u32FldLenCode (oA + 3) ++ constByte xA 98#8 ++ ([.const u5 4, .bin .shiftLeft xA xA u5, .bin .add xA xA u5, .bin .add xA xA u3] : RIs) ++
    emitCLenHdr 0x72#8 (oA + 28) ++ emitScrU32FldCode 14 0x08#8 (oA + 90) ++ emitCPack [0x12#8, 0xa1#8, 0x0c#8, 0x08#8] (oA + 149) ++ (ldScr 5 u1 ++ emitCPad 32 49 (oA + 219))
@[expose] def b4Field14Code (oK : Nat) : List (RAMInstr numRegs) := ldScr 8 u2 ++ ([.const u4 2] : RIs) ++ iteCode (.eq u2 u4) [] (kybEmitArm (oK + 6)) (oK + 4)
@[expose] def b4Field15Code (oP : Nat) : List (RAMInstr numRegs) :=
  ldScr 1 xA ++ ldScr 2 xS ++ scan1BytesCode (oP + 6) ++ stScr 3 xS ++ stScr 6 xE ++ ([.copy xA xE, .const u1 0] : RIs) ++
    iteCode (.eq xA u1) (emitCLenHdr 0x7a#8 (oP + 42) ++ ldScr 1 xA ++ ldScr 2 xS ++ ldScr 6 xF ++ emitCFramedBytes (oP + 113)) [] (oP + 41) ++ (ldScr 1 xA ++ ldScr 3 xS)
@[expose] def segB4Code (o : Nat) : List (RAMInstr numRegs) := ([.const u5 1, .bin .add xS xS u5] : RIs) ++ stScr 2 xS ++ (([.const u1 0] : RIs) ++ stScr 3 u1 ++ ([.const u4 2] : RIs)) ++ b4EkLoop (o + 10) ++ b4Field14Code (o + 607) ++ b4Field15Code (o + 899)
@[expose] def stageBCode (o : Nat) : List (RAMInstr numRegs) := segB0Code o ++ segB1Code (o + 68) ++ segB23Code (o + 540) ++ segB4Code (o + 1596)
@[expose] def zipProbeCode : List (RAMInstr numRegs) := rdBitCode ++ ldScr 15 u1 ++ ([.const u2 1, .bin .sub u1 u2 u1, .bin .sub u1 u2 u1, .bin .mul u3 u1 u3, .const u4 0] : RIs)
@[expose] def zipSrkStep (oZ : Nat) : List (RAMInstr numRegs) :=
  ([.const u5 1, .bin .add u1 xS u5] : RIs) ++ stScr 2 u1 ++ ldScr 15 u1 ++ ([.const u5 1, .bin .sub u1 u1 u5] : RIs) ++ stScr 15 u1 ++
    emitTrue17Code ++ ldScr 7 u1 ++ ([.const u5 1, .bin .add u2 u1 u5, .load xS u2, .const u5 2, .bin .add u2 u1 u5, .load u2 u2] : RIs) ++ stScr 7 u2 ++ copyRaw256Code (oZ + 42) ++ ldScr 2 xS
@[expose] def stageCLoopBody (oB : Nat) : List (RAMInstr numRegs) := ldScr 3 u1 ++ ([.const u4 1] : RIs) ++ iteCode (.eq u1 u4) (zipSrkStep (oB + 5)) (([.const u1 0] : RIs) ++ stScr 3 u1) (oB + 4) ++ copyNatCode (oB + 113) ++ zipProbeCode
@[expose] def stageCLoop (oL : Nat) : List (RAMInstr numRegs) := .branch (.eq u3 u4) (oL + 317 + 2) :: (stageCLoopBody (oL + 1) ++ ([.jump oL] : RIs))
@[expose] def stageCCode (dst o : Nat) : List (RAMInstr numRegs) := emitFalse17Code ++ (([.const u1 1] : RIs) ++ stScr 3 u1 ++ ([.const u3 1, .const u4 0] : RIs)) ++ stageCLoop (o + 23) ++ emitFalse17Code ++ append17FinCode dst
@[expose] def stageBCCode (dst o : Nat) : List (RAMInstr numRegs) := stageBCode o ++ stageCCode dst (o + 2661)

@[simp] theorem emitCPack2_length (b1 b2 : BitVec 8) (o : Nat) : (emitCPack [b1, b2] o).length = 51 := rfl
@[simp] theorem emitCPack3_length (b1 b2 b3 : BitVec 8) (o : Nat) : (emitCPack [b1, b2, b3] o).length = 59 := rfl
@[simp] theorem emitCPack4_length (b1 b2 b3 b4 : BitVec 8) (o : Nat) : (emitCPack [b1, b2, b3, b4] o).length = 67 := rfl
@[simp] theorem emitPack2Raw32Code_length (b1 b2 : BitVec 8) (o : Nat) : (emitPack2Raw32Code b1 b2 o).length = 119 := by clen emitPack2Raw32Code [emitCPack2_length, ldScr_length, emitCRaw32_length]
@[simp] theorem emitPack3Raw32Code_length (b1 b2 b3 : BitVec 8) (o : Nat) : (emitPack3Raw32Code b1 b2 b3 o).length = 127 := by clen emitPack3Raw32Code [emitCPack3_length, ldScr_length, emitCRaw32_length]
@[simp] theorem emitReadU32FldCode_length (tag : BitVec 8) (o : Nat) : (emitReadU32FldCode tag o).length = 92 := by clen emitReadU32FldCode [rdKCode_length, const32_length, emitCU32C_length, ldScr_length]
@[simp] theorem emitScrU32FldCode_length (s : Nat) (tag : BitVec 8) (o : Nat) : (emitScrU32FldCode s tag o).length = 59 := rfl
@[simp] theorem peekCkIdxCode_length : peekCkIdxCode.length = 38 := rfl
@[simp] theorem emitChainKeyHdr_length (oH : Nat) : (emitChainKeyHdr oH).length = 169 := by clen emitChainKeyHdr [peekCkIdxCode_length, u32FldLenCode_length, emitCTagDynLen_length, emitScrU32FldCode_length, stScr_length]
@[simp] theorem skCkBody_length (oK : Nat) : (skCkBody oK).length = 310 := by clen skCkBody [ldScr_length, stScr_length, iteCode_length, emitChainKeyHdr_length, emitPack2Raw32Code_length, const32_length]
@[simp] theorem skCkLoop_length (oS : Nat) : (skCkLoop oS).length = 312 := by clen skCkLoop [skCkBody_length]
@[simp] theorem skCkSetup_length (oP : Nat) : (skCkSetup oP).length = 24 := rfl
@[simp] theorem segB0Code_length (o : Nat) : (segB0Code o).length = 68 := rfl
@[simp] theorem b1KeyStepBody_length (oB : Nat) : (b1KeyStepBody oB).length = 278 := by clen b1KeyStepBody [ldScr_length, stScr_length, iteCode_length, emitCPack2_length, emitCPack3_length, rdBitCode_length, emitCRaw32_length]
@[simp] theorem b1KeyStepLoop_length (oL : Nat) : (b1KeyStepLoop oL).length = 280 := by clen b1KeyStepLoop [b1KeyStepBody_length]
@[simp] theorem segB1Code_length (o : Nat) : (segB1Code o).length = 472 := by clen segB1Code [emitReadU32FldCode_length, stScr_length, ldScr_length, b1KeyStepLoop_length]
@[simp] theorem mkSeedArm_length (oS : Nat) : (mkSeedArm oS).length = 120 := by clen mkSeedArm [emitCLenHdr_length, ldScr_length, emitCFramedBytes_length]
@[simp] theorem mkEmitBody_length (oB : Nat) : (mkEmitBody oB).length = 332 := by clen mkEmitBody [stScr_length, ldScr_length, emitCLenHdr_length, rdKCode_length, emitCU32C_length, iteCode_length, mkSeedArm_length, constByte_length, rdBitCode_length]
@[simp] theorem mkEmitLoop_length (oM : Nat) : (mkEmitLoop oM).length = 334 := by clen mkEmitLoop [mkEmitBody_length]
@[simp] theorem peekScIdxCode_length : peekScIdxCode.length = 37 := rfl
@[simp] theorem chainHdrSender_length (oS : Nat) : (chainHdrSender oS).length = 105 := by clen chainHdrSender [peekScIdxCode_length, u32FldLenCode_length, emitCTagDynLen_length]
@[simp] theorem chainHdrRecv_length (oR : Nat) : (chainHdrRecv oR).length = 73 := rfl
@[simp] theorem chainLoopBody_length (oC : Nat) : (chainLoopBody oC).length = 1020 := by clen chainLoopBody [ldScr_length, stScr_length, iteCode_length, chainHdrRecv_length, chainHdrSender_length, emitPack3Raw32Code_length, skCkSetup_length, skCkLoop_length, rdBitCode_length, mkEmitLoop_length]
@[simp] theorem chainLoop_length (oL : Nat) : (chainLoop oL).length = 1022 := by clen chainLoop [chainLoopBody_length]
@[simp] theorem segB23Code_length (o : Nat) : (segB23Code o).length = 1056 := by clen segB23Code [rdBitCode_length, iteCode_length, stScr_length, chainLoop_length]
@[simp] theorem pendLenAlice_length (oL : Nat) : (pendLenAlice oL).length = 53 := rfl
@[simp] theorem pendPreArm_length (oP : Nat) : (pendPreArm oP).length = 180 := by clen pendPreArm [ldScr_length, iteCode_length, pendLenAlice_length, emitCTagDynLen_length, emitCTagVar_length]
@[simp] theorem b4EkLoopBody_length (oE : Nat) : (b4EkLoopBody oE).length = 595 := by clen b4EkLoopBody [ldScr_length, stScr_length, iteCode_length, emitCPack3_length, pendPreArm_length, emitCPad_length, emitCI32C_length, emitScrU32FldCode_length]
@[simp] theorem b4EkLoop_length (oL : Nat) : (b4EkLoop oL).length = 597 := by clen b4EkLoop [b4EkLoopBody_length]
@[simp] theorem kybEmitArm_length (oA : Nat) : (kybEmitArm oA).length = 286 := by clen kybEmitArm [ldScr_length, u32FldLenCode_length, constByte_length, emitCLenHdr_length, emitScrU32FldCode_length, emitCPack4_length, emitCPad_length]
@[simp] theorem b4Field14Code_length (oK : Nat) : (b4Field14Code oK).length = 292 := by clen b4Field14Code [ldScr_length, iteCode_length, kybEmitArm_length]
@[simp] theorem b4Field15Code_length (oP : Nat) : (b4Field15Code oP).length = 166 := by clen b4Field15Code [ldScr_length, stScr_length, scan1BytesCode_length, iteCode_length, emitCLenHdr_length, emitCFramedBytes_length]
@[simp] theorem segB4Code_length (o : Nat) : (segB4Code o).length = 1065 := by clen segB4Code [stScr_length, b4EkLoop_length, b4Field14Code_length, b4Field15Code_length]
@[simp] theorem stageBCode_length (o : Nat) : (stageBCode o).length = 2661 := by clen stageBCode [segB0Code_length, segB1Code_length, segB23Code_length, segB4Code_length]
@[simp] theorem zipProbeCode_length : zipProbeCode.length = 17 := rfl
@[simp] theorem zipSrkStep_length (oZ : Nat) : (zipSrkStep oZ).length = 103 := by clen zipSrkStep [stScr_length, ldScr_length, emitTrue17Code_length, copyRaw256Code_length]
@[simp] theorem stageCLoopBody_length (oB : Nat) : (stageCLoopBody oB).length = 317 := by clen stageCLoopBody [ldScr_length, stScr_length, iteCode_length, zipSrkStep_length, copyNatCode_length, zipProbeCode_length]
@[simp] theorem stageCLoop_length (oL : Nat) : (stageCLoop oL).length = 319 := by clen stageCLoop [stageCLoopBody_length]
@[simp] theorem stageCCode_length (dst o : Nat) : (stageCCode dst o).length = 375 := by clen stageCCode [emitFalse17Code_length, stScr_length, stageCLoop_length, append17FinCode_length]
@[simp] theorem stageBCCode_length (dst o : Nat) : (stageBCCode dst o).length = 3036 := by clen stageBCCode [stageBCode_length, stageCCode_length]

@[expose] def rcCkWire : Option ChainKey → List (BitVec 8)
  | none => []
  | some ck => [0x1a#8, BitVec.ofNat 8 (34 + u32FldLen ck.index.toNat)] ++ u32Fld 0x08#8 ck.index.toNat ++ ([0x12#8, 0x20#8] ++ keyToBytes32 ck.key)

@[expose] def scWireOut : Option SenderChain → List (BitVec 8)
  | none => []
  | some sc => [0x32#8, BitVec.ofNat 8 (105 + u32FldLen sc.chainKey.index.toNat), 0x0a#8, 0x21#8, 0x05#8] ++ sc.ratchetKey.publicKey.bytes.toList ++
      ([0x12#8, 0x20#8] ++ sc.ratchetKey.privateKey.bytes.toList) ++
      ([0x1a#8, BitVec.ofNat 8 (34 + u32FldLen sc.chainKey.index.toNat)] ++ u32Fld 0x08#8 sc.chainKey.index.toNat ++ ([0x12#8, 0x20#8] ++ keyToBytes32 sc.chainKey.key))

@[expose] def rcsIoSum : List ReceiverChain → Nat
  | [] => 0
  | rc :: rcs => (8 + (rc.messageKeys.map fun mk => (mk.seed.length + 31) / 32 + 2).sum) + rcsIoSum rcs

@[expose] def opkWireLen : Option Nat → Nat | none => 0 | some u => 1 + lebLen u
@[expose] def opkWireOut : Option Nat → List (BitVec 8) | none => [] | some u => 0x08#8 :: leb u
@[simp] theorem opkWireOut_length (o : Option Nat) : (opkWireOut o).length = opkWireLen o := by cases o <;> simp [opkWireOut, opkWireLen, lebLen, Nat.add_comm]

@[expose] def pendWireOut (isB pend : Bool) (spkU : Nat) (opkOpt : Option Nat) (ek32 : List (BitVec 8)) : List (BitVec 8) :=
  if pend then
    let opkB := if isB then [] else opkWireOut opkOpt; let spkB := if isB then [] else i32Fld 0x18#8 spkU
    [0x4a#8, BitVec.ofNat 8 (35 + opkB.length + spkB.length)] ++ opkB ++ ([0x12#8, 0x21#8, 0x05#8] ++ ek32) ++ spkB
  else []

@[expose] def kybWireOut (isB pend : Bool) (pqspkU : Nat) (kem1568 : List (BitVec 8)) : List (BitVec 8) :=
  if pend && !isB then lenFld 0x72#8 (u32Fld 0x08#8 pqspkU ++ ([0x12#8, 0xa1#8, 0x0c#8, 0x08#8] ++ kem1568)) else []

end CodeDefs

/-! ## 3. Zero-wide-bit (`SmallP N`) proofs for `stageBCCode` -/

section SmallPLemmas

theorem sp_stageBC {N dst o : Nat} (hN : 15 ≤ N) (hd : dst ≤ N) (ho : o + 3036 ≤ N) :
    SmallP N (stageBCCode dst o) := by
  have hR := sp_rdK (N := N) (k1 := 4) (k2 := 8) hN (by decide) (by decide)
  have hB0 : SmallP N (segB0Code o) := by smallP_auto [sp_emitCLenHdr]
  have hB1 : SmallP N (segB1Code (o + 68)) := by smallP_auto [hR, sp_emitCU32C, sp_emitCPack, sp_rdBit, sp_emitCRaw32]
  have hB23_ck : SmallP N (skCkLoop (o + 540 + 32 + 1 + 335)) := by
    smallP_auto [hR, sp_u32FldLen, sp_emitCTagDynLen, sp_emitCU32C, sp_emitCPack, sp_emitCRaw32]
  have hB23_mk : SmallP N (mkEmitLoop (o + 540 + 32 + 1 + 661)) := by
    smallP_auto [sp_emitCLenHdr, hR, sp_emitCU32C, sp_emitCFramedBytes, sp_rdBit]
  have hB23 : SmallP N (segB23Code (o + 540)) := by
    smallP_auto [sp_rdBit, sp_emitCLenHdr, hR, sp_u32FldLen, sp_emitCTagDynLen, sp_emitCPack, sp_emitCRaw32, hB23_ck, hB23_mk]
  have hB4_ek : SmallP N (b4EkLoop (o + 1596 + 10)) := by
    smallP_auto [sp_emitCPack, sp_lebLen, sp_i32FldLen, sp_emitCTagDynLen, sp_emitCTagVar, sp_emitCPad, sp_emitCI32C, sp_emitCU32C]
  have hB4_14 : SmallP N (b4Field14Code (o + 1596 + 607)) := by
    smallP_auto [sp_u32FldLen, sp_emitCLenHdr, sp_emitCU32C, sp_emitCPack, sp_emitCPad]
  have hB4_15 : SmallP N (b4Field15Code (o + 1596 + 899)) := by
    smallP_auto [sp_scan1Bytes, sp_emitCLenHdr, sp_emitCFramedBytes]
  have hB4 : SmallP N (segB4Code (o + 1596)) := by smallP_auto [hB4_ek, hB4_14, hB4_15]
  have hC : SmallP N (stageCCode dst (o + 2661)) := by
    smallP_auto [sp_emitField17, sp_copyRaw256, sp_copyNat, sp_rdBit]
  smallP_auto [hB0, hB1, hB23, hB4, hC]

end SmallPLemmas

/-! ## 4. Composable `RecOutSt` / `AppendSt17` WP Micro-Combinators (`DetAt`) -/

section StageBSpecs

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

section Helpers
variable {B0 : Nat}

local notation "EDet" => DetE spec w M p B0

private structure RecCtx where
  fp : Nat
  hp : Nat
  m1 : Nat → Nat
  q0 : Nat
  isB : Bool

private abbrev RSt (w : Nat) (C : RecCtx) (xs : List (BitVec 8)) := RecOutSt w C.fp C.hp C.m1 C.q0 C.isB xs

private theorem st17Regs_lt11 : ∀ r ∈ st17Regs, r.val < 11 := by decide
private theorem st17Regs_ne_xA : ∀ r ∈ st17Regs, r ≠ xA := by decide
private theorem st17Regs_ne_u5 : ∀ r ∈ st17Regs, r ≠ u5 := by decide

/-- Unified register preservation outside `excl`. -/
private def KeepR (excl : List (Fin numRegs)) (c c' : RAMCfg numRegs) : Prop :=
  ∀ i : Fin numRegs, i ∉ excl → c'.data.regs i = c.data.regs i

private theorem KeepR.at {e : List (Fin numRegs)} {c c' : RAMCfg numRegs} (h : KeepR e c c')
    (r : Fin numRegs) (hn : r ∉ e := by decide) : c'.data.regs r = c.data.regs r := h r hn

private theorem keepAt {c c' : RAMCfg numRegs} (h : Keep c c') (r : Fin numRegs)
    (hr : r.val < 11 := by decide) : c'.data.regs r = c.data.regs r := h r hr

private theorem mEq {c1 c0 : RAMCfg numRegs} {a v : Nat} (hm : c1.data.mem = c0.data.mem)
    (h : c0.data.mem a = v) : c1.data.mem a = v := by rw [hm, h]

private theorem app_csym_upd1 {fp hp s v q0 : Nat} {m0 : Nat → Nat} {bs : List Bool}
    {regs : SymRegs numRegs} {c c' : RAMCfg numRegs} (hA : AppendSt17 w fp hp m0 q0 bs c)
    (hq : c'.queries = c.queries) (hr : c'.data.regs = SymRegs.eval regs c.data)
    (hm : c'.data.mem = Function.update c.data.mem (hp + s) v)
    (hs1 : 1 ≤ s := by decide) (hs16 : s < 16 := by decide)
    (hav : st17Regs.all (fun r => !SymRegs.hasReg regs r) = true := by rfl) :
    AppendSt17 w fp hp m0 q0 bs c' :=
  appendSt17_tr_mem hA hq (fun _ hx => by rw [hm, Function.update_of_ne (by pm_omega)])
    (fun _ hx => by rw [hm, Function.update_of_ne (by pm_omega)]) (csym_regs_keep hr hav)

private theorem app_csym_upd2 {fp hp s1 v1 s2 v2 q0 : Nat} {m0 : Nat → Nat} {bs : List Bool}
    {regs : SymRegs numRegs} {c c' : RAMCfg numRegs} (hA : AppendSt17 w fp hp m0 q0 bs c)
    (hq : c'.queries = c.queries) (hr : c'.data.regs = SymRegs.eval regs c.data)
    (hm : c'.data.mem = Function.update (Function.update c.data.mem (hp + s1) v1) (hp + s2) v2)
    (h1 : 1 ≤ s1 := by decide) (h1' : s1 < 16 := by decide)
    (h2 : 1 ≤ s2 := by decide) (h2' : s2 < 16 := by decide)
    (hav : st17Regs.all (fun r => !SymRegs.hasReg regs r) = true := by rfl) :
    AppendSt17 w fp hp m0 q0 bs c' :=
  appendSt17_tr_mem hA hq (fun _ hx => by rw [hm, Function.update_of_ne (by pm_omega), Function.update_of_ne (by pm_omega)])
    (fun _ hx => by rw [hm, Function.update_of_ne (by pm_omega), Function.update_of_ne (by pm_omega)]) (csym_regs_keep hr hav)

private theorem rec_csym_upd2 {C : RecCtx} {s1 v1 s2 v2 : Nat} {xs : List (BitVec 8)}
    {regs : SymRegs numRegs} {c c' : RAMCfg numRegs} (hR : RSt w C xs c)
    (hq : c'.queries = c.queries) (hr : c'.data.regs = SymRegs.eval regs c.data)
    (hm : c'.data.mem = Function.update (Function.update c.data.mem (C.hp + s1) v1) (C.hp + s2) v2)
    (h1 : 1 ≤ s1 := by decide) (h1' : s1 < 16 := by decide)
    (h2 : 1 ≤ s2 := by decide) (h2' : s2 < 16 := by decide)
    (hav : st17Regs.all (fun r => !SymRegs.hasReg regs r) = true := by rfl) : RSt w C xs c' :=
  ⟨app_csym_upd2 hR.1 hq hr hm h1 h1' h2 h2' hav,
    by rw [hm, Function.update_of_ne (by unfold sRem; pm_omega), Function.update_of_ne (by unfold sRem; pm_omega)]; exact hR.2⟩

/-- Atomic `RSt` micro-specs with default arguments. -/
private theorem recConst_det (o : Nat) (d : Fin numRegs) (v : Nat)
    (hb : BlockAt p o [.const d v]) (C : RecCtx) (xs : List (BitVec 8)) (_hw : 64 ≤ w)
    (hv : Fits w v := by exact fits_64 (by assumption) (by first | decide | pm_omega))
    (hd : d ∉ st17Regs := by decide) :
    DetB (spec := spec) w M p o 1 (RSt w C xs) (execs [.const d v])
      (fun c c' => (RSt w C xs c' ∧ c'.data.mem = c.data.mem ∧ c'.data.regs d = v ∧ KeepR [d] c c') ∧
        TouchedBelow B0 c c') 1 :=
  detT_csym_ns_mk hb (by csym_run) (fun _ _ => by pm_csym_safe [hv]) (fun _ _ => by pm_csym_touch [])
    fun c hR _ hq hr hm =>
      have hK : KeepR [d] c _ := fun i hi => by
        rw [hr]; simp [SymRegs.eval, SymRegs.get, SymExpr.eval, List.mem_singleton.not.mp hi]
      ⟨recOutSt_tr hR hq hm (fun r h => hK r (by simp [show r ≠ d from fun he => hd (he ▸ h)])),
        hm, by rw [hr]; simp [SymRegs.eval, SymRegs.get, SymExpr.eval], hK⟩

private theorem recLdScr_det (o s : Nat) (d : Fin numRegs) (hb : BlockAt p o (ldScr s d))
    (C : RecCtx) (xs : List (BitVec 8)) (hw : 64 ≤ w) (hfh : Fits w (C.hp + 108020))
    (hs : s ≤ 15 := by decide) (hd5 : d ≠ u5 := by decide) (hd : d ∉ st17Regs := by decide)
    (hB : C.hp + 15 < B0 := by pm_omega) :
    DetB (spec := spec) w M p o 3 (RSt w C xs) (execs (ldScr s d))
      (fun c c' => (RSt w C xs c' ∧ c'.data.mem = c.data.mem ∧ c'.data.regs d = c.data.mem (C.hp + s) ∧
        KeepR [d, u5] c c') ∧ TouchedBelow B0 c c') 3 :=
  (ldScr_detT (spec := spec) (M := M) o s B0 d hb C.hp hw hs hd5 (fits_mono hfh (by pm_omega)) hB).mono'
    (fun _ hR => hR.1.2.2.1)
    (fun _ _ hR ⟨⟨hq, hm, hdv, hr⟩, ht⟩ =>
      ⟨⟨recOutSt_tr hR hq hm (fun r h => hr r (fun he => hd (he ▸ h)) (st17Regs_ne_u5 r h)), hm, hdv,
        fun i hi => hr i (fun h => hi (by simp [h])) (fun h => hi (by simp [h]))⟩, ht⟩) le_rfl

private theorem recConstStScr_det (o s : Nat) (d : Fin numRegs) (v : Nat)
    (hb : BlockAt p o (([.const d v] : RIs) ++ stScr s d)) (C : RecCtx) (xs : List (BitVec 8))
    (hw : 64 ≤ w) (hfh : Fits w (C.hp + 108020)) (hs1 : 1 ≤ s := by decide) (hs16 : s < 16 := by decide)
    (hv : Fits w v := by exact fits_64 (by assumption) (by first | decide | pm_omega))
    (hd5 : d ≠ u5 := by decide) (hd : d ∉ st17Regs := by decide) (hB : C.hp + 15 < B0 := by pm_omega) :
    EDet o 4 (RSt w C xs) (fun c c' => RSt w C xs c' ∧ c'.data.mem = Function.update c.data.mem (C.hp + s) v ∧
      c'.data.regs d = v ∧ KeepR [d, u5] c c') 4 := by
  det_split hb => [hb1, hb2]; refine detTAt_intro fun c0 hR => ?_
  esr_dstep0 recConst_det o d v hb1 C xs hw hv hd => ⟨hR, hm1, hdv, hr1⟩
  esr_dstep0_end stScr_detT (o + 1) s d hb2 C.hp hw (by pm_omega) hd5 (fits_mono hfh (by pm_omega)) hB => ⟨hq2, hm2, hr2⟩
  · exact hR.1.2.2.1
  · exact ⟨recOutSt_of_upd_scr hR hq2 hm2 (fun r h => hr2 r (st17Regs_ne_u5 r h)) hs1 hs16, by rw [hm2, hm1, hdv],
      (hr2 d hd5).trans hdv, fun i hi => (hr2 i (fun h => hi (by simp_all))).trans (hr1 i (fun h => hi (by simp_all)))⟩

private theorem recIncScr3_det (o k lim : Nat)
    (hb : BlockAt p o (ldScr 3 u1 ++ ([.const u4 1, .bin .add u1 u1 u4] : RIs) ++ stScr 3 u1 ++ ([.const u4 lim] : RIs)))
    (C : RecCtx) (xs : List (BitVec 8)) (hw : 64 ≤ w) (hfh : Fits w (C.hp + 108020))
    (hk : Fits w (k + 1) := by exact fits_64 (by assumption) (by pm_omega))
    (hlim : Fits w lim := by exact fits_64 (by assumption) (by first | decide | pm_omega))
    (hB : C.hp + 15 < B0 := by pm_omega) :
    DetB (spec := spec) w M p o 9 (fun c => RSt w C xs c ∧ c.data.mem (C.hp + 3) = k)
      (execs (ldScr 3 u1 ++ ([.const u4 1, .bin .add u1 u1 u4] : RIs) ++ stScr 3 u1 ++ ([.const u4 lim] : RIs)))
      (fun c c' => (RSt w C xs c' ∧ c'.data.mem = Function.update c.data.mem (C.hp + 3) (k + 1) ∧
        c'.data.regs u1 = k + 1 ∧ c'.data.regs u4 = lim ∧ KeepR [u1, u4, u5] c c') ∧ TouchedBelow B0 c c') 9 :=
  detT_csym_mk hb (by dsimp only [ldScr, stScr]; csym_run)
    (fun _ ⟨hR, hs3⟩ => by pm_csym_safe [hR.1.2.2.1, hs3, hk, hlim])
    (fun _ ⟨hR, _⟩ => by pm_csym_touch [hR.1.2.2.1])
    fun c ⟨hR, hs3⟩ c' hq hr hm => by
      have hm' : c'.data.mem = Function.update c.data.mem (C.hp + 3) (k + 1) := by rw [hm]; csym_eval [hR.1.2.2.1, hs3]
      exact ⟨recOutSt_csym_upd1 hR hq hr hm', hm', by csym_reg hr [hR.1.2.2.1, hs3], by csym_reg hr [],
        fun i hi => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
          rw [hr]; simp [SymRegs.eval, SymRegs.get, SymExpr.eval, hi.1, hi.2.1, hi.2.2]⟩

private theorem recAdvXS_det (o d S : Nat) (hb : BlockAt p o [.const u5 d, .bin .add xS xS u5])
    (C : RecCtx) (xs : List (BitVec 8)) (_hw : 64 ≤ w) (hS : Fits w (S + d))
    (hd : Fits w d := by exact fits_64 (by assumption) (by first | decide | pm_omega)) :
    DetB (spec := spec) w M p o 2 (fun c => RSt w C xs c ∧ c.data.regs xS = S)
      (execs [.const u5 d, .bin .add xS xS u5])
      (fun c c' => (RSt w C xs c' ∧ c'.data.mem = c.data.mem ∧ c'.data.regs xS = S + d ∧ KeepR [xS, u5] c c') ∧
        TouchedBelow B0 c c') 2 :=
  detT_csym_ns_mk hb (by csym_run) (fun _ ⟨_, hxS⟩ => by pm_csym_safe [hxS, hd, hS]) (fun _ _ => by pm_csym_touch [])
    fun _ ⟨hR, hxS⟩ _ hq hr hm => ⟨recOutSt_csym hR hq hr hm, hm, by csym_reg hr [hxS],
      fun i hi => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
        rw [hr]; simp [SymRegs.eval, SymRegs.get, SymExpr.eval, hi.1, hi.2]⟩

private theorem rec_rdBit_det (o a S : Nat) (hb : BlockAt p o rdBitCode) (C : RecCtx) (b : Bool)
    (rest : List Bool) (xs : List (BitVec 8)) (hw : 64 ≤ w) (hfh : Fits w (C.hp + 108020))
    (hsl : SliceAt w C.m1 a C.hp S ([b] ++ rest)) (hB : C.hp ≤ B0 := by pm_omega) :
    DetB (spec := spec) w M p o 9 (fun c => RSt w C xs c ∧ c.data.regs xA = a ∧ c.data.regs xS = S)
      (execs rdBitCode)
      (fun c c' => (RSt w C xs c' ∧ c'.data.mem = c.data.mem ∧ Keep c c' ∧
        c'.data.regs u3 = b.toNat ∧ c'.data.regs u4 = 0) ∧ TouchedBelow B0 c c') 9 := by
  have hsl_b := hsl.left
  refine (rdBit_detT (spec := spec) (M := M) o B0 hb a S hw
      (hsl_b.fits_addr0 (by simp) (fits_mono hfh (by pm_omega))) (fits_mono hsl_b.1 (by pm_omega))
      (lt_of_lt_of_le (hsl_b.2.1 S (by simp)) hB)).mono'
    (fun _ ⟨hR, hxA, hxS⟩ => ⟨hR.1.2.2.2.1, hR.1.2.2.2.2.1, hxA, hxS⟩)
    (fun _ _ ⟨hR, _, _⟩ ⟨⟨hq, hm, hK, hu3, hu4⟩, ht⟩ =>
      ⟨⟨recOutSt_tr hR hq hm (fun r h => hK r (st17Regs_lt11 r h)), hm, hK,
        hu3.trans (rdBit_of_slice (hsl_b.ext_mem hR.1.2.2.2.2.2.2.2.2.1)), hu4⟩, ht⟩) le_rfl

private theorem rec_rd32_det (o a S : Nat) (hb : BlockAt p o (rdKCode 4 8)) (C : RecCtx)
    (v : BitVec 32) (rest : List Bool) (xs : List (BitVec 8)) (hw : 64 ≤ w)
    (hfh : Fits w (C.hp + 108020)) (hsl : SliceAt w C.m1 a C.hp S (BitCodec.encode v ++ rest))
    (hB : C.hp + 1 < B0 := by pm_omega) :
    DetB (spec := spec) w M p o 27 (fun c => RSt w C xs c ∧ c.data.regs xA = a ∧ c.data.regs xS = S)
      (execs (rdKCode 4 8))
      (fun c c' => (RSt w C xs c' ∧ c'.data.mem = c.data.mem ∧ Keep c c' ∧ c'.data.regs u3 = v.toNat) ∧
        TouchedBelow B0 c c') 27 := by
  have hsl_v := hsl.left
  have hlt1 : a + S / w + 1 < B0 := by have := hsl_v.2.1 S (by rw [encode_bv_length]; pm_omega); pm_omega
  refine (rdK_detT (spec := spec) (M := M) o 4 8 B0 hb a S hw (by decide) (by decide) (by decide)
    (hsl_v.fits_addr1 (by rw [encode_bv_length]; decide) (fits_mono hfh (by pm_omega)))
    (fits_mono hsl_v.1 (by pm_omega)) hlt1).mono'
    (fun _ ⟨hR, hxA, hxS⟩ => ⟨hR.1.2.2.2.1, hR.1.2.2.2.2.1, hxA, hxS⟩)
    (fun _ _ ⟨hR, _, _⟩ ⟨⟨hq, hm, hK, hu3⟩, ht⟩ =>
      ⟨⟨recOutSt_tr hR hq hm (fun r h => hK r (st17Regs_lt11 r h)), hm, hK,
        hu3.trans (rd32_of_slice hw v (hsl_v.ext_mem hR.1.2.2.2.2.2.2.2.2.1))⟩, ht⟩) le_rfl

private theorem recLiftPureLen {o l t u res : Nat} {C : RecCtx} {xs : List (BitVec 8)}
    (h : ∀ (mc : Nat → Nat) (rs : Fin numRegs → Nat), EDet o l
      (fun c => c.queries = C.q0 ∧ c.data.mem = mc ∧ c.data.regs xA = u ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c.data.regs i = rs i)
      (fun _ c' => c'.queries = C.q0 ∧ c'.data.mem = mc ∧ c'.data.regs u3 = res ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c'.data.regs i = rs i) t) :
    EDet o l (fun c => RSt w C xs c ∧ c.data.regs xA = u)
      (fun c c' => RSt w C xs c' ∧ c'.data.mem = c.data.mem ∧ c'.data.regs u3 = res ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c'.data.regs i = c.data.regs i) t :=
  detTAt_intro fun c ⟨hR, hxA⟩ =>
    sTBe (h c.data.mem c.data.regs) ⟨hR.1.1, rfl, hxA, fun _ _ _ => rfl⟩
      (fun _ ⟨hq, hm, hu3, hr⟩ =>
        ⟨recOutSt_tr hR (hq.trans hR.1.1.symm) hm
          (fun r hr' => hr r (st17Regs_lt11 r hr') (st17Regs_ne_xA r hr')), hm, hu3, hr⟩) rfl rfl le_rfl

private theorem rec_u32FldLen_det (o : Nat) (hb : BlockAt p o (u32FldLenCode o)) (C : RecCtx)
    (u : Nat) (xs : List (BitVec 8)) (hw : 64 ≤ w) (hu : u < 2 ^ 32) :
    EDet o 16 (fun c => RSt w C xs c ∧ c.data.regs xA = u)
      (fun c c' => RSt w C xs c' ∧ c'.data.mem = c.data.mem ∧ c'.data.regs u3 = u32FldLen u ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c'.data.regs i = c.data.regs i) 75 :=
  recLiftPureLen fun mc rs => u32FldLen_detT (spec := spec) (M := M) o B0 hb u mc rs C.q0 hw hu

private theorem rec_lebLen_det (o : Nat) (hb : BlockAt p o (lebLenCode o)) (C : RecCtx)
    (n : Nat) (xs : List (BitVec 8)) (hw : 64 ≤ w) (hn : n < 2 ^ 64) :
    EDet o 10 (fun c => RSt w C xs c ∧ c.data.regs xA = n)
      (fun c c' => RSt w C xs c' ∧ c'.data.mem = c.data.mem ∧ c'.data.regs u3 = lebLen n ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c'.data.regs i = c.data.regs i) 65 :=
  recLiftPureLen fun mc rs => lebLen_detT (spec := spec) (M := M) o B0 hb n mc rs C.q0 hw hn

private theorem rec_i32FldLen_det (o : Nat) (hb : BlockAt p o (i32FldLenCode o)) (C : RecCtx)
    (u : Nat) (xs : List (BitVec 8)) (hw : 64 ≤ w) (hu : u < 2 ^ 32) :
    EDet o 27 (fun c => RSt w C xs c ∧ c.data.regs xA = u)
      (fun c c' => RSt w C xs c' ∧ c'.data.mem = c.data.mem ∧ c'.data.regs u3 = i32FldLen u ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c'.data.regs i = c.data.regs i) 90 :=
  recLiftPureLen fun mc rs => i32FldLen_detT (spec := spec) (M := M) o B0 hb u mc rs C.q0 hw hu

/-- WP combinators for `(ldScr s d ++ ([.const u4 v] : RIs)) ++ iteCode (.eq d u4) e t (o1 + 4)`. -/
private theorem recAt_scrIte_t {o o1 s v L T : Nat} {d : Fin numRegs}
    {e t : List (RAMInstr numRegs)} {C : RecCtx} {xs : List (BitVec 8)} {c : RAMCfg numRegs}
    {Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o1 ((ldScr s d ++ ([.const u4 v] : RIs)) ++ iteCode (.eq d u4) e t (o1 + 4)))
    (hR : RSt w C xs c) (hms : c.data.mem (C.hp + s) = v) (hw : 64 ≤ w) (hfh : Fits w (C.hp + 108020))
    (hT : BlockAt p (o1 + 4 + e.length + 2) t → ∀ c1, RSt w C xs c1 → c1.data.mem = c.data.mem →
      KeepR [d, u4, u5] c c1 → DetTAt (spec := spec) w M p (o1 + 4 + e.length + 2) t.length c1 Post (T - 5) B0)
    (hs : s ≤ 15 := by decide) (hv : Fits w v := by exact fits_64 (by assumption) (by first | decide | pm_omega))
    (hd5 : d ≠ u5 := by decide) (hd4 : d ≠ u4 := by decide) (hd : d ∉ st17Regs := by decide)
    (ho : o1 = o := by pm_omega) (hL : 4 + (e.length + 2 + t.length) = L := by first | rfl | pm_omega)
    (hT5 : 5 ≤ T := by pm_omega) (hB : C.hp + 15 < B0 := by pm_omega) :
    DetTAt (spec := spec) w M p o L c Post T B0 := by
  subst ho; det_split hb => [hbL, hbC, hbI]
  esr_dstep0 recLdScr_det o1 s d hbL C xs hw hfh hs hd5 hd => ⟨hR1, hm1, hd1, hr1⟩
  esr_dstep0 recConst_det (o1 + 3) u4 v hbC C xs hw hv => ⟨hR2, hm2, hu4, hr2⟩
  exact detTAt_ite_true1 hbI (by simp [condHolds, hr2 d (by simp [hd4]), hd1, hms, hu4])
    (fun hbT => hT hbT _ (recOutSt_goto _ hR2) (hm2.trans hm1)
      (fun i hi => (hr2 i (fun h => hi (by simp_all))).trans (hr1 i (fun h => hi (by simp_all)))))
    (by pm_omega) (by pm_omega) (by pm_omega)

private theorem recAt_scrIte_f {o o1 s v val L T : Nat} {d : Fin numRegs}
    {e t : List (RAMInstr numRegs)} {C : RecCtx} {xs : List (BitVec 8)} {c : RAMCfg numRegs}
    {Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o1 ((ldScr s d ++ ([.const u4 v] : RIs)) ++ iteCode (.eq d u4) e t (o1 + 4)))
    (hR : RSt w C xs c) (hms : c.data.mem (C.hp + s) = val) (hne : val ≠ v) (hw : 64 ≤ w) (hfh : Fits w (C.hp + 108020))
    (hE : BlockAt p (o1 + 5) e → ∀ c1, RSt w C xs c1 → c1.data.mem = c.data.mem → KeepR [d, u4, u5] c c1 →
      DetTAt (spec := spec) w M p (o1 + 5) e.length c1 (fun c2 => Post (goto c2 (o1 + 4 + (e.length + 2 + t.length)))) (T - 6) B0)
    (hs : s ≤ 15 := by decide) (hv : Fits w v := by exact fits_64 (by assumption) (by first | decide | pm_omega))
    (hd5 : d ≠ u5 := by decide) (hd4 : d ≠ u4 := by decide) (hd : d ∉ st17Regs := by decide)
    (ho : o1 = o := by pm_omega) (hL : 4 + (e.length + 2 + t.length) = L := by first | rfl | pm_omega)
    (hT6 : 6 ≤ T := by pm_omega) (hB : C.hp + 15 < B0 := by pm_omega) :
    DetTAt (spec := spec) w M p o L c Post T B0 := by
  subst ho; subst hL; det_split hb => [hbL, hbC, hbI]
  esr_dstep0 recLdScr_det o1 s d hbL C xs hw hfh hs hd5 hd => ⟨hR1, hm1, hd1, hr1⟩
  esr_dstep0 recConst_det (o1 + 3) u4 v hbC C xs hw hv => ⟨hR2, hm2, hu4, hr2⟩
  refine detTAt_reidx (o' := o1 + 4) (L' := e.length + 2 + t.length) ?_ (by pm_omega) (by pm_omega) le_rfl
  exact detTAt_ite_false hbI (by simp [condHolds, hr2 d (by simp [hd4]), hd1, hms, hu4, hne])
    (fun hbE => detTAt_mono
      (hE (by simpa only [Nat.add_assoc] using hbE) (goto _ (o1 + 4 + 1)) (recOutSt_goto _ hR2) (hm2.trans hm1)
        (fun i hi => (hr2 i (fun h => hi (by simp_all))).trans (hr1 i (fun h => hi (by simp_all)))))
      (fun _ hp => hp) (by pm_omega) (by pm_omega))
    rfl (by pm_omega)

private theorem recAt_scrIte_t_seq {o o1 s v lIte L tArm T : Nat} {d : Fin numRegs}
    {e t : List (RAMInstr numRegs)} {C : RecCtx} {xs : List (BitVec 8)} {c : RAMCfg numRegs}
    {Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o1 ((ldScr s d ++ ([.const u4 v] : RIs)) ++ iteCode (.eq d u4) e t (o1 + 4)))
    (hR : RSt w C xs c) (hms : c.data.mem (C.hp + s) = v) (hw : 64 ≤ w) (hfh : Fits w (C.hp + 108020))
    (hT : BlockAt p (o1 + 4 + e.length + 2) t → ∀ c1, RSt w C xs c1 → c1.data.mem = c.data.mem →
      KeepR [d, u4, u5] c c1 → DetTAt (spec := spec) w M p (o1 + 4 + e.length + 2) t.length c1
        (fun c2 => DetTAt (spec := spec) w M p (o1 + lIte) (L - lIte) c2 Post (T - (tArm + 5)) B0) tArm B0)
    (hs : s ≤ 15 := by decide) (hv : Fits w v := by exact fits_64 (by assumption) (by first | decide | pm_omega))
    (hd5 : d ≠ u5 := by decide) (hd4 : d ≠ u4 := by decide) (hd : d ∉ st17Regs := by decide)
    (ho : o1 = o := by pm_omega) (hl : 4 + (e.length + 2 + t.length) = lIte := by first | rfl | pm_omega)
    (hL : lIte ≤ L := by pm_omega) (hT5 : tArm + 5 ≤ T := by pm_omega) (hB : C.hp + 15 < B0 := by pm_omega) :
    DetTAt (spec := spec) w M p o L c Post T B0 := by
  subst ho; refine detTAt_seq (la := lIte) (tA := tArm + 5) ?_ hL hT5
  exact recAt_scrIte_t hb hR hms hw hfh
    (fun hbT c1 hR1 hm1 hr1 => by simpa only [Nat.add_sub_cancel] using hT hbT c1 hR1 hm1 hr1)
    hs hv hd5 hd4 hd rfl hl (by pm_omega) hB

private theorem recAt_scrIte_f_seq {o o1 s v val lIte L tArm T : Nat} {d : Fin numRegs}
    {e t : List (RAMInstr numRegs)} {C : RecCtx} {xs : List (BitVec 8)} {c : RAMCfg numRegs}
    {Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o1 ((ldScr s d ++ ([.const u4 v] : RIs)) ++ iteCode (.eq d u4) e t (o1 + 4)))
    (hR : RSt w C xs c) (hms : c.data.mem (C.hp + s) = val) (hne : val ≠ v) (hw : 64 ≤ w) (hfh : Fits w (C.hp + 108020))
    (hE : BlockAt p (o1 + 5) e → ∀ c1, RSt w C xs c1 → c1.data.mem = c.data.mem → KeepR [d, u4, u5] c c1 →
      DetTAt (spec := spec) w M p (o1 + 5) e.length c1
        (fun c2 => DetTAt (spec := spec) w M p (o1 + lIte) (L - lIte)
          (goto c2 (o1 + 4 + (e.length + 2 + t.length))) Post (T - (tArm + 6)) B0) tArm B0)
    (hs : s ≤ 15 := by decide) (hv : Fits w v := by exact fits_64 (by assumption) (by first | decide | pm_omega))
    (hd5 : d ≠ u5 := by decide) (hd4 : d ≠ u4 := by decide) (hd : d ∉ st17Regs := by decide)
    (ho : o1 = o := by pm_omega) (hl : 4 + (e.length + 2 + t.length) = lIte := by first | rfl | pm_omega)
    (hL : lIte ≤ L := by pm_omega) (hT6 : tArm + 6 ≤ T := by pm_omega) (hB : C.hp + 15 < B0 := by pm_omega) :
    DetTAt (spec := spec) w M p o L c Post T B0 := by
  subst ho; refine detTAt_seq (la := lIte) (tA := tArm + 6) ?_ hL hT6
  exact recAt_scrIte_f hb hR hms hne hw hfh
    (fun hbE c1 hR1 hm1 hr1 => by simpa only [Nat.add_sub_cancel] using hE hbE c1 hR1 hm1 hr1)
    hs hv hd5 hd4 hd rfl hl (by pm_omega) hB

/-! ## 5. Stage-(b) deterministic block specifications (`segB0` – `stageB`) -/

private theorem emitPackSetU3_det (bs : List (BitVec 8)) (o : Nat)
    (hb : BlockAt p o (emitCPack bs o ++ ([.const u3 1] : RIs))) (C : RecCtx) (xs : List (BitVec 8))
    (hw : 64 ≤ w) (hlen : bs.length ≤ 8) (hfh : Fits w (C.hp + 108020))
    (hB : C.hp + 108020 < B0 := by pm_omega) :
    EDet o ((emitCPack bs o).length + 1) (RSt w C xs)
      (fun c c' => RSt w C (xs ++ bs) c' ∧ KeepExcl [] C.hp c c' ∧
        c'.data.regs xS = c.data.regs xS ∧ c'.data.regs u3 = 1)
      (38 * bs.length + (loadPackBytes bs).length + 4) := by
  det_split hb => [hbP, hbC]; refine detTAt_intro fun c0 hR => ?_
  esr_dstep emitCPack_detT bs o hbP C.fp C.hp C.m1 C.q0 C.isB xs hw hlen hfh hB => ⟨hR, hscr, hxS⟩
  esr_dstep0_end recConst_det (o + (emitCPack bs o).length) u3 1 hbC C (xs ++ bs) hw => ⟨hR, hm, hu3, hr⟩
  exact ⟨hR, (KeepExcl.of_scr hscr).trMem hm, (hr.at xS).trans hxS, hu3⟩

private theorem emitPackRaw32_det (bs : List (BitVec 8)) (o : Nat)
    (hb : BlockAt p o (emitCPack bs o ++ (ldScr 1 xA ++ emitCRaw32 (o + (emitCPack bs o).length + 3))))
    (C : RecCtx) (a S0 : Nat) (bs32 : List (BitVec 8)) (xs : List (BitVec 8)) (hw : 64 ≤ w)
    (hlen : bs.length ≤ 8) (hlen32 : bs32.length = 32)
    (hsl : SliceAt w C.m1 a C.hp S0 (bs32.flatMap BitCodec.encode)) (hfh : Fits w (C.hp + 108020))
    (hB : C.hp + 108020 < B0 := by pm_omega) :
    EDet o ((emitCPack bs o).length + 68)
      (fun c => RSt w C xs c ∧ c.data.mem (C.hp + 1) = a ∧ c.data.regs xS = S0)
      (fun c c' => RSt w C (xs ++ (bs ++ bs32)) c' ∧ KeepExcl [] C.hp c c' ∧
        c'.data.regs xA = a ∧ c'.data.regs xS = S0 + 256)
      (38 * bs.length + (loadPackBytes bs).length + 2006) := by
  det_split hb => [hbP, hbL, hbR]
  have hraw : (bs32.flatMap BitCodec.encode).length = 256 := by rw [flatMap_enc8_length, hlen32]
  refine detTAt_intro fun c0 ⟨hR, hs1, hxS⟩ => ?_
  esr_dstep emitCPack_detT bs o hbP C.fp C.hp C.m1 C.q0 C.isB xs hw hlen hfh hB => ⟨hR, hscr1, hxS1⟩
  esr_dstep0 recLdScr_det (o + (emitCPack bs o).length) 1 xA hbL C (xs ++ bs) hw hfh => ⟨hR, hm2, hxA2, hr2⟩
  esr_dstep_end emitCRaw32_detT (o + (emitCPack bs o).length + 3) hbR C.fp C.hp a S0 bs32 C.m1 C.q0
    C.isB (xs ++ bs) hw hlen32 (fun i hi => hsl.2.1 i (hraw ▸ hi))
    (fun i hi => hsl.2.2 i (hraw ▸ hi)) (by simpa [hraw] using hsl.1) hfh hB => ⟨hR, hscr3, hxA3, hxS3⟩
  · exact hxA2.trans ((kslot hscr1 1).trans hs1)
  · exact (hr2.at xS).trans (hxS1.trans hxS)
  · exact ⟨by simpa only [List.append_assoc] using hR, ((KeepExcl.of_scr hscr1).trMem hm2).trScr hscr3, hxA3, hxS3⟩

private theorem emitPack2Raw32_det (b1 b2 : BitVec 8) (o : Nat)
    (hb : BlockAt p o (emitPack2Raw32Code b1 b2 o)) (C : RecCtx) (a S0 : Nat)
    (bs32 : List (BitVec 8)) (xs : List (BitVec 8)) (hw : 64 ≤ w) (hlen32 : bs32.length = 32)
    (hsl : SliceAt w C.m1 a C.hp S0 (bs32.flatMap BitCodec.encode)) (hfh : Fits w (C.hp + 108020))
    (hB : C.hp + 108020 < B0 := by pm_omega) :
    EDet o 119
      (fun c => RSt w C xs c ∧ c.data.mem (C.hp + 1) = a ∧ c.data.regs xS = S0)
      (fun c c' => RSt w C (xs ++ ([b1, b2] ++ bs32)) c' ∧ KeepExcl [] C.hp c c' ∧
        c'.data.regs xA = a ∧ c'.data.regs xS = S0 + 256) 2100 :=
  let ⟨g, hg⟩ := emitPackRaw32_det (spec := spec) (M := M) (B0 := B0) [b1, b2] o hb C a S0 bs32 xs hw (by simp) hlen32 hsl hfh hB
  ⟨g, (DetB.len_eq hg (by simp)).mono' (fun _ h => h) (fun _ _ _ h => h) (by simp [loadPackBytes])⟩

private theorem emitPack3Raw32_det (b1 b2 b3 : BitVec 8) (o : Nat)
    (hb : BlockAt p o (emitPack3Raw32Code b1 b2 b3 o)) (C : RecCtx) (a S0 : Nat)
    (bs32 : List (BitVec 8)) (xs : List (BitVec 8)) (hw : 64 ≤ w) (hlen32 : bs32.length = 32)
    (hsl : SliceAt w C.m1 a C.hp S0 (bs32.flatMap BitCodec.encode)) (hfh : Fits w (C.hp + 108020))
    (hB : C.hp + 108020 < B0 := by pm_omega) :
    EDet o 127
      (fun c => RSt w C xs c ∧ c.data.mem (C.hp + 1) = a ∧ c.data.regs xS = S0)
      (fun c c' => RSt w C (xs ++ ([b1, b2, b3] ++ bs32)) c' ∧ KeepExcl [] C.hp c c' ∧
        c'.data.regs xA = a ∧ c'.data.regs xS = S0 + 256) 2150 :=
  let ⟨g, hg⟩ := emitPackRaw32_det (spec := spec) (M := M) (B0 := B0) [b1, b2, b3] o hb C a S0 bs32 xs hw (by simp) hlen32 hsl hfh hB
  ⟨g, (DetB.len_eq hg (by simp)).mono' (fun _ h => h) (fun _ _ _ h => h) (by simp [loadPackBytes])⟩

private theorem emitReadU32Fld_det (tag : BitVec 8) (o : Nat)
    (hb : BlockAt p o (emitReadU32FldCode tag o)) (C : RecCtx) (a S0 : Nat) (v : BitVec 32)
    (rest : List Bool) (xs : List (BitVec 8)) (hw : 64 ≤ w)
    (hsl : SliceAt w C.m1 a C.hp S0 (BitCodec.encode v ++ rest)) (hfh : Fits w (C.hp + 108020))
    (hB : C.hp + 108020 < B0 := by pm_omega) :
    EDet o 92
      (fun c => RSt w C xs c ∧ c.data.mem (C.hp + 1) = a ∧ c.data.regs xA = a ∧ c.data.regs xS = S0)
      (fun c c' => RSt w C (xs ++ u32Fld tag v.toNat) c' ∧ KeepExcl [] C.hp c c' ∧
        c'.data.regs xA = a ∧ c'.data.regs xS = S0 + 32) 350 := by
  have hfS32 : Fits w (S0 + 32) := by have h1 := hsl.left.1; rwa [encode_bv_length] at h1
  let cMid : RIs := const32 u5 ++ ([.bin .add xS xS u5, .copy xA u3] : RIs)
  have hb' : BlockAt p o (rdKCode 4 8 ++ (cMid ++ (emitCU32C tag (o + 33) ++ ldScr 1 xA))) := by
    unfold emitReadU32FldCode at hb; simpa only [cMid, List.append_assoc] using hb
  det_split! hb' => [hbR, hbMid, hbE, hbL]
  refine detTAt_intro fun c0 ⟨hR, hs1, hxA, hxS⟩ => ?_
  esr_dstep0 rec_rd32_det o a S0 hbR C v rest xs hw hfh hsl | c1 => ⟨hR, hm1, hK1, hu3⟩
  have hxS1 : c1.data.regs xS = S0 := (keepAt hK1 xS).trans hxS
  pm_csym_step_ns 6 hbMid [cMid, const32] [hxS1, hu3] => c2 hqMid hrMid hmMid
  have hR2 := recOutSt_csym hR hqMid hrMid hmMid
  have hxA2 : c2.data.regs xA = v.toNat := by csym_reg hrMid [hu3]
  esr_dstep emitCU32C_detT tag (o + 33) hbE C.fp C.hp v.toNat C.m1 C.q0 C.isB xs hw v.isLt hfh hB => ⟨hR, hscr, hxS3⟩
  esr_dstep0_end recLdScr_det (o + 89) 1 xA hbL C (xs ++ u32Fld tag v.toNat) hw hfh => ⟨hR, hm4, hxA4, hr4⟩
  exact ⟨hR, ((KeepExcl.of_mem (hmMid.trans hm1)).trScr hscr).trMem hm4,
    hxA4.trans ((kslot hscr 1).trans (mEq (hmMid.trans hm1) hs1)),
    (hr4.at xS).trans (hxS3.trans (by csym_reg hrMid [hxS1]))⟩

private theorem emitScrU32Fld_det (s : Nat) (tag : BitVec 8) (o : Nat)
    (hb : BlockAt p o (emitScrU32FldCode s tag o)) (C : RecCtx) (u : Nat) (xs : List (BitVec 8))
    (hw : 64 ≤ w) (hu : u < 2 ^ 32) (hfh : Fits w (C.hp + 108020)) (hs : s ≤ 15 := by decide)
    (hB : C.hp + 108020 < B0 := by pm_omega) :
    EDet o 59 (fun c => RSt w C xs c ∧ c.data.mem (C.hp + s) = u)
      (fun c c' => RSt w C (xs ++ u32Fld tag u) c' ∧ KeepExcl [] C.hp c c' ∧
        c'.data.regs xS = c.data.regs xS) 310 := by
  det_split hb [emitScrU32FldCode] => [hbL, hbE]; refine detTAt_intro fun c0 ⟨hR, hms⟩ => ?_
  esr_dstep0 recLdScr_det o s xA hbL C xs hw hfh hs => ⟨hR, hm1, hxA1, hr1⟩
  esr_dstep_end emitCU32C_detT tag (o + 3) hbE C.fp C.hp u C.m1 C.q0 C.isB xs hw hu hfh hB => ⟨hR, hscr, hxS⟩
  · exact hxA1.trans hms
  exact ⟨hR, (KeepExcl.of_mem hm1).trScr hscr, hxS.trans (hr1.at xS)⟩

private theorem segB0_det' (o : Nat) (hb : BlockAt p o (segB0Code o)) (C : RecCtx)
    (a totLen S0 : Nat) (hw : 64 ≤ w) (hfh : Fits w (C.hp + 108020))
    (hB : C.hp + 108020 < B0 := by pm_omega) :
    EDet o 68
      (fun c => RSt w C [] c ∧ c.data.mem (C.hp + 1) = a ∧ c.data.mem (C.hp + 3) = totLen ∧ c.data.regs xS = S0)
      (fun c c' => RSt w C (0x0a#8 :: leb (totLen % 2 ^ 64)) c' ∧ KeepExcl [] C.hp c c' ∧
        c'.data.regs xA = a ∧ c'.data.regs xS = S0) 560 := by
  det_split hb [segB0Code] => [hb0, hbE, hb2]; refine detTAt_intro fun c0 ⟨hR, hs1, hs3, hxS⟩ => ?_
  esr_dstep0 recLdScr_det o 3 xA hb0 C [] hw hfh => ⟨hR, hm0, hxA0, hr0⟩
  esr_dstep emitCLenHdr_detT 0x0a#8 (o + 3) hbE C.fp C.hp totLen C.m1 C.q0 C.isB [] hw hfh hB => ⟨hR, hscr, hxS1⟩
  · exact hxA0.trans hs3
  esr_dstep0_end recLdScr_det (o + 65) 1 xA hb2 C (0x0a#8 :: leb (totLen % 2 ^ 64)) hw hfh => ⟨hR, hm2, hxA2, hr2⟩
  · simpa only [List.nil_append] using hR
  exact ⟨hR, ((KeepExcl.of_mem hm0).trScr hscr).trMem hm2, hxA2.trans ((kslot hscr 1).trans (mEq hm0 hs1)),
    (hr2.at xS).trans (hxS1.trans ((hr0.at xS).trans hxS))⟩

private theorem b1KeyStepTail_det (oB : Nat)
    (hb : BlockAt p (oB + 198) (([.const u4 0] : RIs) ++ iteCode (.eq u3 u4) (ldScr 1 xA ++ emitCRaw32 (oB + 203)) [] (oB + 199) ++
      ldScr 3 u1 ++ ([.const u4 1, .bin .add u1 u1 u4] : RIs) ++ stScr 3 u1 ++ ([.const u4 3] : RIs)))
    (C : RecCtx) (a S k : Nat) (xs : List (BitVec 8)) (opt32 : Option (List (BitVec 8))) (rest : List Bool)
    (hw : 64 ≤ w) (hk : k < 3) (hfh : Fits w (C.hp + 108020)) (hlen32 : ∀ bs, opt32 = some bs → bs.length = 32)
    (hsl : SliceAt w C.m1 a C.hp S ((opt32.getD []).flatMap BitCodec.encode ++ rest))
    (hB : C.hp + 108020 < B0 := by pm_omega) :
    EDet (oB + 198) 80
      (fun c => RSt w C xs c ∧ c.data.mem (C.hp + 1) = a ∧ c.data.mem (C.hp + 3) = k ∧
        c.data.regs xS = S ∧ c.data.regs u3 = (if opt32.isSome then 1 else 0))
      (fun c c' => RSt w C (xs ++ opt32.getD []) c' ∧ KeepExcl [3] C.hp c c' ∧
        c'.data.mem (C.hp + 3) = k + 1 ∧ (opt32.isSome → c'.data.regs xA = a) ∧
        c'.data.regs xS = S + (if opt32.isSome then 256 else 0) ∧ c'.data.regs u1 = k + 1 ∧
        c'.data.regs u4 = 3) 2050 := by
  let armRaw : RIs := ldScr 1 xA ++ emitCRaw32 (oB + 203)
  let incTail : RIs := ldScr 3 u1 ++ ([.const u4 1, .bin .add u1 u1 u4] : RIs) ++ stScr 3 u1 ++ ([.const u4 3] : RIs)
  have hb' : BlockAt p (oB + 198) (([.const u4 0] : RIs) ++ (iteCode (.eq u3 u4) armRaw [] (oB + 199) ++ incTail)) := by
    simpa only [armRaw, incTail, List.append_assoc] using hb
  det_split! hb' => [hbZ, hbI, hbInc]; refine detTAt_intro fun c0 ⟨hR, hs1, hs3, hxS, hu3⟩ => ?_
  esr_dstep0 recConst_det (oB + 198) u4 0 hbZ C xs hw => ⟨hR, hm1, hu4, hr1⟩
  cases opt32 with
  | none =>
    refine detTAt_ite_true_nil_seq hbI (by simp [condHolds, hr1.at u3, hu3, hu4]) ?_ (by pm_omega)
      (by simp [armRaw]; rfl) (by pm_omega) (by pm_omega)
    esr_dstep0_end recIncScr3_det (oB + 269) k 3 hbInc C xs hw hfh => ⟨hR, hm2, hu1', hu4', hr2⟩
    · exact mEq hm1 hs3
    exact ⟨by simpa using hR, (KeepExcl.of_mem hm1).trUpd hm2, by rw [hm2, Function.update_self], nofun,
      (hr2.at xS).trans ((hr1.at xS).trans hxS), hu1', hu4'⟩
  | some bs32 =>
    have h32 := hlen32 bs32 rfl; have hsl_bs := hsl.left
    have hraw : (bs32.flatMap BitCodec.encode).length = 256 := by rw [flatMap_enc8_length, h32]
    refine detTAt_ite_false_seq (tE := 2005) hbI (by simp [condHolds, hr1.at u3, hu3, hu4]) (fun hbE => ?_)
      (by pm_omega) (by simp [armRaw]; rfl) (by pm_omega) (by pm_omega)
    det_split hbE [armRaw] => [hbL, hbR]
    have harmRaw : armRaw.length = 68 := by simp only [armRaw, List.length_append, ldScr_length, EncodeSessionRecord.emitCRaw32_length]
    rw [harmRaw]
    esr_dstep0 recLdScr_det (oB + 200) 1 xA hbL C xs hw hfh => ⟨hR, hm2, hxA2, hr2⟩
    esr_dstep_end emitCRaw32_detT (oB + 203) hbR C.fp C.hp a S bs32 C.m1 C.q0 C.isB xs hw h32
      (fun i hi => hsl_bs.2.1 i (by simpa [hraw] using hi))
      (fun i hi => hsl_bs.2.2 i (by simpa [hraw] using hi)) (by simpa [hraw] using hsl_bs.1) hfh hB => ⟨hR, hscr3, hxA3, hxS3⟩
    · exact hxA2.trans (mEq hm1 hs1)
    · exact (hr2.at xS).trans ((hr1.at xS).trans hxS)
    esr_dstep0_end recIncScr3_det (oB + 269) k 3 hbInc C (xs ++ bs32) hw hfh => ⟨hR, hm4, hu1', hu4', hr4⟩
    · exact (kslot hscr3 3).trans (mEq hm2 (mEq hm1 hs3))
    exact ⟨by simpa using hR, ((KeepExcl.of_mem (hm2.trans hm1)).trScr hscr3).trUpd hm4,
      by rw [hm4, Function.update_self], fun _ => (hr4.at xA).trans hxA3, (hr4.at xS).trans hxS3, hu1', hu4'⟩

private theorem b1RemHead_det (oB : Nat)
    (hb : BlockAt p (oB + 63) (rdBitCode ++ ([.const u5 1, .bin .add xS xS u5] : RIs) ++
      iteCode (.eq u3 u4) (emitCPack [0x1a#8, 0x21#8, 0x05#8] (oB + 75) ++ ([.const u3 1] : RIs)) [.const u3 0] (oB + 74)))
    (C : RecCtx) (a S : Nat) (remId : Option IdentityKey) (tail : List Bool) (xs : List (BitVec 8))
    (hw : 64 ≤ w) (hfh : Fits w (C.hp + 108020)) (hfS1 : Fits w (S + 1))
    (hsl : SliceAt w C.m1 a C.hp S (BitCodec.encode remId ++ tail)) (hB : C.hp + 108020 < B0 := by pm_omega) :
    let remHdr : List (BitVec 8) := if remId.isSome then [0x1a#8, 0x21#8, 0x05#8] else []
    EDet (oB + 63) 74 (fun c => RSt w C xs c ∧ c.data.regs xA = a ∧ c.data.regs xS = S)
      (fun c c' => RSt w C (xs ++ remHdr) c' ∧ KeepExcl [] C.hp c c' ∧
        c'.data.regs xS = S + 1 ∧ c'.data.regs u3 = (if remId.isSome then 1 else 0)) 175 := by
  have hb' : BlockAt p (oB + 63) (rdBitCode ++ (([.const u5 1, .bin .add xS xS u5] : RIs) ++
      iteCode (.eq u3 u4) (emitCPack [0x1a#8, 0x21#8, 0x05#8] (oB + 75) ++ ([.const u3 1] : RIs)) [.const u3 0] (oB + 74))) := by
    simpa only [List.append_assoc] using hb
  det_split! hb' => [hbRB, hbInc, hbI]; let bTag := remId.isSome
  have hsl_tag : SliceAt w C.m1 a C.hp S ([bTag] ++ ((match remId with | none => [] | some r => BitCodec.encode r) ++ tail)) := by
    dsimp only [bTag]; cases remId with
    | none => simpa [encode_opt_none] using hsl
    | some r => simpa [encode_opt_some, List.append_assoc] using hsl
  have hlp : (loadPackBytes [0x1a#8, 0x21#8, 0x05#8]).length = 21 := rfl
  refine detTAt_intro fun c0 ⟨hR, hxA, hxS⟩ => ?_
  esr_dstep0 rec_rdBit_det (oB + 63) a S hbRB C bTag _ xs hw hfh hsl_tag => ⟨hR, hm1, hK1, hu3, hu4⟩
  esr_dstep0 recAdvXS_det (oB + 72) 1 S hbInc C xs hw hfS1 => ⟨hR, hm2, hxS2, hr2⟩
  · exact (keepAt hK1 xS).trans hxS
  have hm12 := hm2.trans hm1
  cases hrem : remId with
  | none =>
    refine detTAt_ite_true1 hbI (by simp [condHolds, hr2.at u3, hr2.at u4, hu3, hu4, bTag, hrem]) (fun hbT => ?_)
      (by pm_omega) (by simp only [List.length_append, List.length_cons, List.length_nil, emitCPack3_length]) (by pm_omega)
    esr_dstep0_end recConst_det (oB + 136) u3 0 hbT C xs hw => ⟨hR, hmC, hu3C, hrC⟩
    exact ⟨by simpa [hrem] using hR, KeepExcl.of_mem (hmC.trans hm12), (hrC.at xS).trans hxS2, by simpa [hrem] using hu3C⟩
  | some r =>
    refine detTAt_ite_false hbI (by simp [condHolds, hr2.at u3, hr2.at u4, hu3, hu4, bTag, hrem]) (fun hbE => ?_)
      (by simp only [List.length_append, List.length_cons, List.length_nil, emitCPack3_length]) (by pm_omega)
    esr_dstep_end emitPackSetU3_det [0x1a#8, 0x21#8, 0x05#8] (oB + 75) hbE C xs hw (by decide) hfh => ⟨hR, hscr, hxSR, hu3R⟩
    exact ⟨by simpa [hrem] using recOutSt_goto _ hR, (KeepExcl.of_mem hm12).trans hscr, hxSR.trans hxS2, by simpa [hrem] using hu3R⟩

private theorem segB1_det' (o : Nat) (hb : BlockAt p o (segB1Code o)) (C : RecCtx) (a S1 : Nat)
    (ver prevCtr : BitVec 32) (locId : IdentityKey) (remId : Option IdentityKey) (rk : BitVec 256)
    (tail : List Bool) (xs : List (BitVec 8)) (hw : 64 ≤ w) (hfh : Fits w (C.hp + 108020))
    (hsl : SliceAt w C.m1 a C.hp S1 (BitCodec.encode ver ++ (BitCodec.encode locId ++
      (BitCodec.encode remId ++ (BitCodec.encode rk ++ (BitCodec.encode prevCtr ++ tail))))))
    (hB : C.hp + 108020 < B0 := by pm_omega) :
    let remBits := if remId.isSome then 257 else 1
    let outB1 := u32Fld 0x08#8 ver.toNat ++ ([0x12#8, 0x21#8, 0x05#8] ++ locId.publicKey.bytes.toList) ++
      (remId.map fun r => [0x1a#8, 0x21#8, 0x05#8] ++ r.publicKey.bytes.toList).getD [] ++
      ([0x22#8, 0x20#8] ++ keyToBytes32 rk) ++ u32Fld 0x28#8 prevCtr.toNat
    EDet o 472
      (fun c => RSt w C xs c ∧ c.data.mem (C.hp + 1) = a ∧ c.data.regs xA = a ∧ c.data.regs xS = S1)
      (fun c c' => RSt w C (xs ++ outB1) c' ∧ KeepExcl [3] C.hp c c' ∧
        c'.data.regs xA = a ∧ c'.data.regs xS = S1 + 288 + remBits + 288) 7800 := by
  intro remBits outB1
  have hrem_len : (BitCodec.encode remId).length = remBits := by
    dsimp only [remBits]; cases remId <;> simp [encode_opt_none, encode_opt_some, encode_idKey_len]
  have hsl_loc : SliceAt w C.m1 a C.hp (S1 + 32) (BitCodec.encode locId ++ (BitCodec.encode remId ++
      (BitCodec.encode rk ++ (BitCodec.encode prevCtr ++ tail)))) := by simpa [encode_bv_length] using hsl.right
  have hsl_rem : SliceAt w C.m1 a C.hp (S1 + 288) (BitCodec.encode remId ++
      (BitCodec.encode rk ++ (BitCodec.encode prevCtr ++ tail))) := by simpa [encode_idKey_len, Nat.add_assoc] using hsl_loc.right
  have hsl_rk : SliceAt w C.m1 a C.hp (S1 + 288 + remBits) (BitCodec.encode rk ++ (BitCodec.encode prevCtr ++ tail)) := by
    simpa [hrem_len, Nat.add_assoc] using hsl_rem.right
  have hsl_prev : SliceAt w C.m1 a C.hp (S1 + 288 + remBits + 256) (BitCodec.encode prevCtr ++ tail) := by
    simpa [encode_bv_length, Nat.add_assoc] using hsl_rk.right
  let initB1 : RIs := ([.const u1 0] : RIs) ++ stScr 3 u1
  have hb' : BlockAt p o (emitReadU32FldCode 0x08#8 o ++ (initB1 ++ (([.const u4 3] : RIs) ++
      (b1KeyStepLoop (o + 97) ++ (ldScr 1 xA ++ emitReadU32FldCode 0x28#8 (o + 380)))))) := by
    unfold segB1Code at hb; simpa only [initB1, List.append_assoc] using hb
  det_split! hb' => [hbF1, hbI1, hbI2, hbLoop, hbLd1, hbF5]
  obtain ⟨hbrL, hbBody_raw, hjL⟩ := loopParts 278 hbLoop; let oB := o + 98
  let inE2 : RIs := emitCPack [0x22#8, 0x20#8] (oB + 10) ++ ([.const u3 1] : RIs)
  let inT1 : RIs := rdBitCode ++ ([.const u5 1, .bin .add xS xS u5] : RIs) ++
    iteCode (.eq u3 u4) (emitCPack [0x1a#8, 0x21#8, 0x05#8] (oB + 75) ++ ([.const u3 1] : RIs)) [.const u3 0] (oB + 74)
  let inArmE : RIs := (ldScr 3 u1 ++ ([.const u4 1] : RIs)) ++ iteCode (.eq u1 u4) inE2 inT1 (oB + 9)
  let inArmT : RIs := emitCPack [0x12#8, 0x21#8, 0x05#8] (oB + 138) ++ ([.const u3 1] : RIs)
  let tailCode : RIs := ([.const u4 0] : RIs) ++ iteCode (.eq u3 u4) (ldScr 1 xA ++ emitCRaw32 (oB + 203)) [] (oB + 199) ++
    ldScr 3 u1 ++ ([.const u4 1, .bin .add u1 u1 u4] : RIs) ++ stScr 3 u1 ++ ([.const u4 3] : RIs)
  have hinE2 : inE2.length = 52 := by simp only [inE2, List.length_append, List.length_cons, List.length_nil, emitCPack2_length]
  have hinT1 : inT1.length = 74 := by simp only [inT1, List.length_append, List.length_cons, List.length_nil, rdBitCode_length, iteCode_length, emitCPack3_length]
  have hinArmE : inArmE.length = 132 := by simp only [inArmE, List.length_append, List.length_cons, List.length_nil, ldScr_length, iteCode_length, hinE2, hinT1]
  have hinArmT : inArmT.length = 60 := by simp only [inArmT, List.length_append, List.length_cons, List.length_nil, emitCPack3_length]
  have hlp3_12 : (loadPackBytes [0x12#8, 0x21#8, 0x05#8]).length = 21 := rfl
  have hlp2_22 : (loadPackBytes [0x22#8, 0x20#8]).length = 13 := rfl
  have hbB' : BlockAt p oB (((ldScr 3 u1 ++ ([.const u4 0] : RIs)) ++ iteCode (.eq u1 u4) inArmE inArmT (oB + 4)) ++ tailCode) := by
    have hB : BlockAt p oB (b1KeyStepBody oB) := by simpa only [oB, Nat.add_assoc] using hbBody_raw
    unfold b1KeyStepBody at hB; simpa only [inArmE, inE2, inT1, inArmT, tailCode, List.append_assoc] using hB
  obtain ⟨hbTop, hbTail⟩ := blkSplit (oB := oB + 198) hbB' (by simp only [List.length_append, List.length_cons, List.length_nil, ldScr_length, iteCode_length, hinArmE, hinArmT])
  let xs1 := xs ++ u32Fld 0x08#8 ver.toNat
  let xs2 := xs1 ++ ([0x12#8, 0x21#8, 0x05#8] ++ locId.publicKey.bytes.toList)
  let xs3 := xs2 ++ (remId.map fun r => [0x1a#8, 0x21#8, 0x05#8] ++ r.publicKey.bytes.toList).getD []
  let xs4 := xs3 ++ ([0x22#8, 0x20#8] ++ keyToBytes32 rk)
  let remOpt32 : Option (List (BitVec 8)) := remId.map (·.publicKey.bytes.toList)
  let remHdr : List (BitVec 8) := if remId.isSome then [0x1a#8, 0x21#8, 0x05#8] else []
  have hf289 : Fits w (S1 + 289) := by
    have h1 := hsl_rem.1; rw [List.length_append, hrem_len] at h1
    have : 1 ≤ remBits := by dsimp only [remBits]; split_ifs <;> decide
    exact fits_mono h1 (by pm_omega)
  have hsl_rem_tail : SliceAt w C.m1 a C.hp (S1 + 289) ((remOpt32.getD []).flatMap BitCodec.encode ++
      (BitCodec.encode rk ++ (BitCodec.encode prevCtr ++ tail))) := by
    dsimp only [remOpt32]; cases remId with
    | none => simpa [encode_opt_none, Nat.add_assoc] using hsl_rem.right
    | some r => rw [encode_opt_some, List.append_assoc] at hsl_rem; simpa [encode_idKey_eq, Nat.add_assoc] using hsl_rem.right
  refine detTAt_intro fun c0 ⟨hR, hs1, hxA, hxS⟩ => ?_
  esr_dstep emitReadU32Fld_det 0x08#8 o hbF1 C a S1 ver _ xs hw hsl hfh => ⟨hR, hscrF1, _, hxS⟩
  esr_dstep recConstStScr_det (o + 92) 3 u1 0 hbI1 C xs1 hw hfh => ⟨hR, hmI1, hu1, hrI1⟩
  esr_dstep0 recConst_det (o + 96) u4 3 hbI2 C xs1 hw | cI2 => ⟨hR, hmI2, hu4, hrI2⟩
  have hK0 : KeepExcl [3] C.hp c0 cI2 := ((hscrF1.mono).trUpd hmI1).trMem hmI2
  have hs1' := (hK0.slot 1).trans hs1; have hs3' : cI2.data.mem (C.hp + 3) = 0 := by rw [hmI2, hmI1, Function.update_self]
  have hxS' := (hrI2.at xS).trans ((hrI1.at xS).trans hxS); have hu1' := (hrI2.at u1).trans hu1
  refine detTAt_seq (la := 280) (tA := 6730) ?_ (by pm_omega) (by pm_omega)
  -- Iteration 0: localIdentity
  refine detTAt_loop_step (tB := 2220) hbrL hjL (by simp [condHolds, hu1', hu4]) ?_ rfl (by pm_omega)
  refine recAt_scrIte_t_seq (lIte := 198) (tArm := 155) hbTop hR hs3' hw hfh (fun hbT c1 hR1 hm1 hr1 => ?_) (hl := by pm_omega)
  rw [hinArmE] at hbT ⊢; rw [hinArmT]
  esr_dstep_end emitPackSetU3_det [0x12#8, 0x21#8, 0x05#8] (oB + 138) (by simpa only [Nat.add_assoc] using hbT) C xs1 hw (by decide) hfh => ⟨hR, hscr, hxS0, hu3⟩
  esr_dstep_end b1KeyStepTail_det oB hbTail C a (S1 + 32) 0 (xs1 ++ [0x12#8, 0x21#8, 0x05#8]) (some locId.publicKey.bytes.toList) _ hw
    (by decide) hfh (fun _ h => Option.some.inj h ▸ locId.publicKey.bytes.2)
    (by simpa only [encode_idKey_eq, Option.getD_some] using hsl_loc) | cT0 => ⟨hR, hKt0, hs3, hxA, hxS, hu1, hu4⟩
  · exact (hscr.slot 1).trans (mEq hm1 hs1')
  · exact (hscr.slot 3).trans (mEq hm1 hs3')
  · exact hxS0.trans ((hr1.at xS).trans hxS')
  · exact hu3
  have hK1 := ((hK0.trMem hm1).trR hscr).trans hKt0; have hs1_1 := (hK1.slot 1).trans hs1
  have hR_1 : RSt w C xs2 cT0 := by simpa only [xs2, List.append_assoc, Option.getD_some] using hR
  -- Iteration 1: remoteIdentity (optional)
  refine detTAt_loop_step (tB := 2280) hbrL hjL (by simp [condHolds, hu1, hu4]) ?_ rfl (by pm_omega)
  refine recAt_scrIte_f_seq (lIte := 198) (tArm := 214) hbTop hR_1 hs3 (by decide) hw hfh (fun hbE c1 hR1 hm1 hr1 => ?_) (hl := by pm_omega)
  rw [hinArmE, hinArmT]
  refine recAt_scrIte_t hbE hR1 (mEq hm1 hs3) hw hfh (fun hbT1 c2 hR2 hm2 hr2 => ?_) (hL := by pm_omega)
  rw [hinE2] at hbT1 ⊢; rw [hinT1]
  esr_dstep_end b1RemHead_det oB (by simpa only [Nat.add_assoc] using hbT1) C a (S1 + 288) remId _ xs2 hw hfh hf289 hsl_rem => ⟨hR, hscrR, hxSR, hu3R⟩
  · exact (hr2.at xA).trans ((hr1.at xA).trans (hxA rfl))
  · exact ((hr2.at xS).trans ((hr1.at xS).trans hxS)).trans (by simp)
  esr_dstep_end b1KeyStepTail_det oB hbTail C a (S1 + 289) 1 (xs2 ++ remHdr) remOpt32 _ hw (by decide) hfh
    (fun _ h => by dsimp only [remOpt32] at h; cases remId with | none => simp at h | some r => simp only [Option.map_some, Option.some.injEq] at h; exact h ▸ r.publicKey.bytes.2)
    hsl_rem_tail | cT1 => ⟨hR, hKt1, hs3_2, _, hxS_2, hu1_2, hu4_2⟩
  · exact (hscrR.slot 1).trans (mEq (hm2.trans hm1) hs1_1)
  · exact (hscrR.slot 3).trans (mEq (hm2.trans hm1) hs3)
  · simpa [remOpt32] using hu3R
  have hK2 := ((hK1.trMem (hm2.trans hm1)).trR hscrR).trans hKt1; have hs1_2 := (hK2.slot 1).trans hs1
  have hR_2 : RSt w C xs3 cT1 := by
    have : (xs2 ++ remHdr) ++ remOpt32.getD [] = xs3 := by dsimp only [xs3, remHdr, remOpt32]; cases remId <;> simp [List.append_assoc]
    exact this ▸ hR
  have hxS_2' : cT1.data.regs xS = S1 + 288 + remBits := hxS_2.trans (by dsimp only [remOpt32, remBits]; cases remId <;> simp)
  -- Iteration 2: rootKey
  refine detTAt_loop_step (tB := 2220) hbrL hjL (by simp [condHolds, hu1_2, hu4_2]) ?_ rfl (by pm_omega)
  refine recAt_scrIte_f_seq (lIte := 198) (tArm := 154) hbTop hR_2 hs3_2 (by decide) hw hfh (fun hbE c5 hR5 hm5 hr5 => ?_) (hl := by pm_omega)
  rw [hinArmE, hinArmT]
  refine recAt_scrIte_f hbE hR5 (mEq hm5 hs3_2) (by decide) hw hfh (fun hbE2 c6 hR6 hm6 hr6 => ?_) (hL := by pm_omega)
  rw [hinE2, hinT1]
  esr_dstep_end emitPackSetU3_det [0x22#8, 0x20#8] (oB + 10) hbE2 C xs3 hw (by decide) hfh => ⟨hR, hscr6, hxS6, hu3_6⟩
  esr_dstep_end b1KeyStepTail_det oB hbTail C a (S1 + 288 + remBits) 2 (xs3 ++ [0x22#8, 0x20#8]) (some (keyToBytes32 rk)) _ hw
    (by decide) hfh (fun _ h => Option.some.inj h ▸ keyToBytes32_length rk)
    (by simpa only [encode_bv256_keyToBytes32, Option.getD_some] using hsl_rk) | cT2 => ⟨hR, hKt2, _, _, hxS_3, hu1_3, hu4_3⟩
  · exact (hscr6.slot 1).trans (mEq (hm6.trans hm5) hs1_2)
  · exact (hscr6.slot 3).trans (mEq (hm6.trans hm5) hs3_2)
  · exact hxS6.trans ((hr6.at xS).trans ((hr5.at xS).trans hxS_2'))
  · exact hu3_6
  have hK3f := ((hK2.trMem (hm6.trans hm5)).trR hscr6).trans hKt2
  have hR_3 : RSt w C xs4 cT2 := by simpa only [xs4, List.append_assoc, Option.getD_some] using hR
  refine detTAt_loop_done hbrL (by simp [condHolds, hu1_3, hu4_3]) ?_ rfl (by pm_omega)
  esr_dstep0 recLdScr_det (o + 377) 1 xA hbLd1 C xs4 hw hfh => ⟨hR, hmLd, hxA_L, hrLd⟩
  esr_dstep_end emitReadU32Fld_det 0x28#8 (o + 380) hbF5 C a (S1 + 288 + remBits + 256) prevCtr tail xs4 hw hsl_prev hfh => ⟨hR, hscr5, hxA5, hxS5⟩
  · exact mEq hmLd ((hK3f.slot 1).trans hs1)
  · exact hxA_L.trans ((hK3f.slot 1).trans hs1)
  · exact (hrLd.at xS).trans (by simpa using hxS_3)
  · exact ⟨by simpa only [outB1, xs1, xs2, xs3, xs4, List.append_assoc] using hR, (hK3f.trMem hmLd).trR hscr5, hxA5, by pm_omega⟩

private theorem emitChainKeyHdr_det (oH : Nat) (hb : BlockAt p oH (emitChainKeyHdr oH)) (C : RecCtx) (a S0 : Nat)
    (ck : ChainKey) (rest : List Bool) (xs : List (BitVec 8)) (hw : 64 ≤ w)
    (hsl : SliceAt w C.m1 a C.hp S0 (BitCodec.encode ck ++ rest)) (hfh : Fits w (C.hp + 108020))
    (hB : C.hp + 108020 < B0 := by pm_omega) :
    let hdrCk := [0x1a#8, BitVec.ofNat 8 (34 + u32FldLen ck.index.toNat)] ++ u32Fld 0x08#8 ck.index.toNat
    EDet oH 169 (fun c => RSt w C xs c ∧ c.data.regs xA = a ∧ c.data.regs xS = S0)
      (fun c c' => RSt w C (xs ++ hdrCk) c' ∧ KeepExcl [2] C.hp c c' ∧ c'.data.mem (C.hp + 2) = 2 ∧
        c'.data.regs xS = S0) 540 := by
  have hsl_idx : SliceAt w C.m1 a C.hp (S0 + 256) (BitCodec.encode ck.index ++ rest) := by
    rw [encode_chainKey_eq, List.append_assoc] at hsl; simpa [encode_bv_length] using hsl.right
  have hf256 : Fits w (S0 + 256) := fits_mono hsl_idx.1 (by pm_omega)
  have hck_u32 := u32FldLen_le_6 ck.index.isLt
  let p0 : RIs := ([.copy xE xS] : RIs) ++ const256 u5 ++ ([.bin .add xS xS u5] : RIs)
  let p2 : RIs := ([.copy xS xE] : RIs) ++ stScr 2 u3 ++ ([.copy xA u3] : RIs)
  let set2 : RIs := ([.const u1 2] : RIs) ++ stScr 2 u1
  have hb' : BlockAt p oH (p0 ++ (rdKCode 4 8 ++ (p2 ++ (u32FldLenCode (oH + 38) ++
      (emitCTagDynLen 0x1a#8 34 (oH + 54) ++ (emitScrU32FldCode 2 0x08#8 (oH + 106) ++ set2)))))) := by
    unfold emitChainKeyHdr peekCkIdxCode at hb; simpa only [p0, p2, set2, List.append_assoc] using hb
  det_split! hb' => [hb0, hbR, hb2, hbU, hbDyn, hbScr, hbSet2]
  let xs1 := xs ++ [0x1a#8, BitVec.ofNat 8 (34 + u32FldLen ck.index.toNat)]
  refine detTAt_intro fun c0 ⟨hR, hxA, hxS⟩ => ?_
  pm_csym_step_ns 6 hb0 [p0, const256] [hxS] => c0' hq0 hr0 hm0
  have hR1 := recOutSt_csym hR hq0 hr0 hm0
  have hxA1 : c0'.data.regs xA = a := (csym_reg_keep hr0 xA).trans hxA
  have hxS1 : c0'.data.regs xS = S0 + 256 := by csym_reg hr0 [hxS]
  esr_dstep0 rec_rd32_det (oH + 6) a (S0 + 256) hbR C ck.index rest xs hw hfh hsl_idx | c1 => ⟨hR, hm1, hK1, hu3⟩
  have hxE1 := (keepAt hK1 xE).trans (show c0'.data.regs xE = S0 by csym_reg hr0 [hxS])
  pm_csym_step 5 hb2 [p2, stScr] [hR.1.2.2.1] => c2 hq2 hr2 hm2_s
  have hm2 : c2.data.mem = Function.update c1.data.mem (C.hp + 2) ck.index.toNat := by
    rw [hm2_s]; csym_eval [hR.1.2.2.1, hu3]
  have hR2 := recOutSt_csym_upd1 hR hq2 hr2 hm2
  have hxA2 : c2.data.regs xA = ck.index.toNat := by csym_reg hr2 [hu3]
  esr_dstep rec_u32FldLen_det (oH + 38) hbU C ck.index.toNat xs hw ck.index.isLt => ⟨hR, hm3, hu3', hr3⟩
  esr_dstep emitCTagDynLen_detT 0x1a#8 34 (oH + 54) hbDyn C.fp C.hp (u32FldLen ck.index.toNat) C.m1 C.q0 C.isB xs hw (by pm_omega) hfh hB => ⟨hR, hscr4, hxS4⟩
  esr_dstep emitScrU32Fld_det 2 0x08#8 (oH + 106) hbScr C ck.index.toNat xs1 hw ck.index.isLt hfh => ⟨hR, hscr5, hxS5⟩
  · exact (kslot hscr4 2).trans (mEq hm3 (by rw [hm2, Function.update_self]))
  esr_dstep_end recConstStScr_det (oH + 165) 2 u1 2 hbSet2 C (xs1 ++ u32Fld 0x08#8 ck.index.toNat) hw hfh => ⟨hR, hm6, _, hr6⟩
  exact ⟨by simpa only [xs1, List.append_assoc] using hR,
    (((((KeepExcl.of_mem (hm1.trans hm0)).trUpd hm2).trMem hm3).trScr hscr4).trR hscr5).trUpd hm6,
    by rw [hm6, Function.update_self],
    (hr6.at xS).trans (hxS5.trans (hxS4.trans ((hr3 xS (by decide) (by decide)).trans (by csym_reg hr2 [hxE1]))))⟩

private theorem skCkBody_tail_det (oK : Nat)
    (hb : BlockAt p (oK + 298) (ldScr 2 u1 ++ ([.const u4 1, .bin .sub u2 u1 u4] : RIs) ++ (const32 u5 ++ ([.bin .mul u5 u5 u2, .bin .add xS xS u5, .const u4 2] : RIs))))
    (C : RecCtx) (a S_mid s2Val : Nat) (xs : List (BitVec 8)) (hw : 64 ≤ w)
    (hs2 : s2Val = 1 ∨ s2Val = 2) (hfS : Fits w (S_mid + 32 * (s2Val - 1)))
    (hfh : Fits w (C.hp + 108020)) (hB : C.hp + 15 < B0 := by pm_omega) :
    DetB (spec := spec) w M p (oK + 298) 12
      (fun c => RSt w C xs c ∧ c.data.mem (C.hp + 2) = s2Val ∧ c.data.regs xA = a ∧ c.data.regs xS = S_mid)
      (execs (ldScr 2 u1 ++ ([.const u4 1, .bin .sub u2 u1 u4] : RIs) ++ (const32 u5 ++ ([.bin .mul u5 u5 u2, .bin .add xS xS u5, .const u4 2] : RIs))))
      (fun c c' => (RSt w C xs c' ∧ c'.data.mem = c.data.mem ∧ c'.data.regs xA = a ∧
        c'.data.regs xS = S_mid + 32 * (s2Val - 1) ∧ c'.data.regs u1 = s2Val ∧ c'.data.regs u4 = 2) ∧
        TouchedBelow B0 c c') 12 :=
  detT_csym_ns_mk hb (by dsimp only [ldScr, const32]; csym_run)
    (fun _ ⟨hR, hs2_c, _, hxS⟩ => by
      have : s2Val ≤ 2 := by rcases hs2 with rfl | rfl <;> pm_omega
      have hfit_mul : Fits w (32 * (s2Val - 1)) := fits_64 hw (by pm_omega)
      have hfit_add : Fits w (S_mid + 32 * (s2Val - 1)) := hfS
      pm_csym_safe [hR.1.2.2.1, hs2_c, hxS])
    (fun _ ⟨hR, _, _, _⟩ => by pm_csym_touch [hR.1.2.2.1])
    fun _ ⟨hR, hs2_c, hxA, hxS⟩ _ hq hr hm =>
      ⟨recOutSt_csym hR hq hr hm, hm, (csym_reg_keep hr xA).trans hxA,
        by csym_reg hr [hR.1.2.2.1, hs2_c, hxS], by csym_reg hr [hR.1.2.2.1, hs2_c], by csym_reg hr []⟩

private theorem skCkLoop_ck (oS : Nat) (hb : BlockAt p oS (skCkLoop oS)) (C : RecCtx) (a S0 : Nat)
    (ck : ChainKey) (rest : List Bool) (xs : List (BitVec 8)) (hw : 64 ≤ w)
    (hsl : SliceAt w C.m1 a C.hp S0 (BitCodec.encode ck ++ rest)) (hfh : Fits w (C.hp + 108020))
    (hB : C.hp + 108020 < B0 := by pm_omega) :
    let outCk := [0x1a#8, BitVec.ofNat 8 (34 + u32FldLen ck.index.toNat)] ++ u32Fld 0x08#8 ck.index.toNat ++
      ([0x12#8, 0x20#8] ++ keyToBytes32 ck.key)
    EDet oS 312
      (fun c => RSt w C xs c ∧ c.data.mem (C.hp + 1) = a ∧ c.data.mem (C.hp + 2) = 1 ∧
        c.data.regs xA = a ∧ c.data.regs xS = S0 ∧ c.data.regs u1 = 1 ∧ c.data.regs u4 = 2)
      (fun c c' => RSt w C (xs ++ outCk) c' ∧ KeepExcl [2] C.hp c c' ∧ c'.data.regs xA = a ∧
        c'.data.regs xS = S0 + 288) 2670 := by
  obtain ⟨hbr, hbB_raw, hj⟩ := loopParts 310 hb; let oK := oS + 1
  have hbB' : BlockAt p oK (((ldScr 2 u1 ++ ([.const u4 0] : RIs)) ++ iteCode (.eq u1 u4) (emitChainKeyHdr (oK + 5)) (([.const u1 1] : RIs) ++ stScr 2 u1) (oK + 4)) ++
      (emitPack2Raw32Code 0x12#8 0x20#8 (oK + 179) ++ (ldScr 2 u1 ++ ([.const u4 1, .bin .sub u2 u1 u4] : RIs) ++ (const32 u5 ++ ([.bin .mul u5 u5 u2, .bin .add xS xS u5, .const u4 2] : RIs))))) := by
    have hB : BlockAt p oK (skCkBody oK) := hbB_raw; unfold skCkBody at hB; simpa only [List.append_assoc] using hB
  det_split! hbB' => [hbTop, hbP2, hbTl]
  have hsl_key : SliceAt w C.m1 a C.hp S0 ((keyToBytes32 ck.key).flatMap BitCodec.encode) := by
    have hk := hsl.left; rw [encode_chainKey_eq] at hk; simpa only [encode_bv256_keyToBytes32] using hk.left
  have hf288 : Fits w (S0 + 288) := by
    have hk := hsl.left.1; rwa [encode_chainKey_eq, List.length_append, encode_bv_length, encode_bv_length] at hk
  let hdrCk := [0x1a#8, BitVec.ofNat 8 (34 + u32FldLen ck.index.toNat)] ++ u32Fld 0x08#8 ck.index.toNat
  refine detTAt_intro fun c0 ⟨hR, hs1, hs2, hxA, hxS, hu1, hu4⟩ => ?_
  refine detTAt_loop_step (tB := 2665) hbr hj (by simp [condHolds, hu1, hu4]) ?_ rfl (by pm_omega)
  refine recAt_scrIte_f_seq (lIte := 179) (tArm := 540) hbTop hR hs2 (by decide) hw hfh (fun hbHdr c1 hR1 hm1 hr1 => ?_)
    (hl := by simp only [emitChainKeyHdr_length, List.length_append, List.length_cons, List.length_nil, stScr_length])
  esr_dstep_end emitChainKeyHdr_det (oK + 5) hbHdr C a S0 ck rest xs hw hsl hfh => ⟨hR, hK1, hs2', hxS'⟩
  · exact (hr1.at xA).trans hxA
  · exact (hr1.at xS).trans hxS
  esr_dstep emitPack2Raw32_det 0x12#8 0x20#8 (oK + 179) hbP2 C a S0 (keyToBytes32 ck.key) (xs ++ hdrCk) hw
    (keyToBytes32_length ck.key) hsl_key hfh => ⟨hR, hscr2, hxA2, hxS2⟩
  · exact (hK1.slot 1).trans (mEq hm1 hs1)
  esr_dstep0_end skCkBody_tail_det oK hbTl C a (S0 + 256) 2 ((xs ++ hdrCk) ++ ([0x12#8, 0x20#8] ++ keyToBytes32 ck.key))
    hw (.inr rfl) (by simpa using hf288) hfh => ⟨hR, hm3, hxA3, hxS3, hu1_3, hu4_3⟩
  · exact (hscr2.slot 2).trans hs2'
  refine detTAt_loop_done hbr (by simp [condHolds, hu1_3, hu4_3]) ?_ rfl (by pm_omega)
  exact ⟨by simpa only [hdrCk, List.append_assoc] using recOutSt_goto _ (recOutSt_goto _ hR),
    (((KeepExcl.of_mem hm1).trans hK1).trR hscr2).trMem hm3, hxA3, by simpa using hxS3⟩

private theorem skCkLoop_sk_ck (oS : Nat) (hb : BlockAt p oS (skCkLoop oS)) (C : RecCtx) (a S0 : Nat)
    (sk : PrivateKey) (ck : ChainKey) (rest : List Bool) (xs : List (BitVec 8)) (hw : 64 ≤ w)
    (hsl : SliceAt w C.m1 a C.hp S0 (BitCodec.encode sk ++ (BitCodec.encode ck ++ rest))) (hfh : Fits w (C.hp + 108020))
    (hB : C.hp + 108020 < B0 := by pm_omega) :
    let outSkCk := ([0x12#8, 0x20#8] ++ sk.bytes.toList) ++
      ([0x1a#8, BitVec.ofNat 8 (34 + u32FldLen ck.index.toNat)] ++ u32Fld 0x08#8 ck.index.toNat ++
        ([0x12#8, 0x20#8] ++ keyToBytes32 ck.key))
    EDet oS 312
      (fun c => RSt w C xs c ∧ c.data.mem (C.hp + 1) = a ∧ c.data.mem (C.hp + 2) = 0 ∧
        c.data.regs xS = S0 ∧ c.data.regs u1 = 0 ∧ c.data.regs u4 = 2)
      (fun c c' => RSt w C (xs ++ outSkCk) c' ∧ KeepExcl [2] C.hp c c' ∧ c'.data.regs xA = a ∧
        c'.data.regs xS = S0 + 544) 4900 := by
  obtain ⟨hbr, hbB_raw, hj⟩ := loopParts 310 hb; let oK := oS + 1
  have hbB' : BlockAt p oK (((ldScr 2 u1 ++ ([.const u4 0] : RIs)) ++ iteCode (.eq u1 u4) (emitChainKeyHdr (oK + 5)) (([.const u1 1] : RIs) ++ stScr 2 u1) (oK + 4)) ++
      (emitPack2Raw32Code 0x12#8 0x20#8 (oK + 179) ++ (ldScr 2 u1 ++ ([.const u4 1, .bin .sub u2 u1 u4] : RIs) ++ (const32 u5 ++ ([.bin .mul u5 u5 u2, .bin .add xS xS u5, .const u4 2] : RIs))))) := by
    have hB : BlockAt p oK (skCkBody oK) := hbB_raw; unfold skCkBody at hB; simpa only [List.append_assoc] using hB
  det_split! hbB' => [hbTop, hbP2, hbTl]
  have hsl_sk : SliceAt w C.m1 a C.hp S0 (sk.bytes.toList.flatMap BitCodec.encode) := by
    simpa only [encode_privKey_eq] using hsl.left
  have hsl_ck : SliceAt w C.m1 a C.hp (S0 + 256) (BitCodec.encode ck ++ rest) := by
    simpa [encode_privKey_len] using hsl.right
  let xs1 := xs ++ ([0x12#8, 0x20#8] ++ sk.bytes.toList)
  refine detTAt_intro fun c0 ⟨hR, hs1, hs2, hxS, hu1, hu4⟩ => ?_
  refine detTAt_loop_step (tB := 2130) hbr hj (by simp [condHolds, hu1, hu4]) ?_ rfl (by pm_omega)
  refine recAt_scrIte_t_seq (lIte := 179) (tArm := 4) hbTop hR hs2 hw hfh (fun hbSet1 c1 hR1 hm1 hr1 => ?_)
    (hl := by simp only [emitChainKeyHdr_length, List.length_append, List.length_cons, List.length_nil, stScr_length])
  rw [emitChainKeyHdr_length] at hbSet1 ⊢
  esr_dstep_end recConstStScr_det (oK + 175) 2 u1 1 (by simpa [Nat.add_assoc] using hbSet1) C xs hw hfh => ⟨hR, hm2, _, hr2⟩
  esr_dstep emitPack2Raw32_det 0x12#8 0x20#8 (oK + 179) hbP2 C a S0 sk.bytes.toList xs hw sk.bytes.2 hsl_sk hfh => ⟨hR, hscr3, hxA3, hxS3⟩
  · exact (by rw [hm2, Function.update_of_ne (by pm_omega)]; exact mEq hm1 hs1)
  · exact (hr2.at xS).trans ((hr1.at xS).trans hxS)
  esr_dstep0_end skCkBody_tail_det oK hbTl C a (S0 + 256) 1 xs1 hw (.inl rfl) (by simpa using fits_mono hsl_ck.1 (by pm_omega)) hfh => ⟨hR, hm4, hxA4, hxS4, hu1_4, hu4_4⟩
  · exact (hscr3.slot 2).trans (by rw [hm2, Function.update_self])
  have hK1 : KeepExcl [2] C.hp c0 _ := (((KeepExcl.of_mem hm1).trUpd hm2).trR hscr3).trMem hm4
  esr_dstep_end skCkLoop_ck oS hb C a (S0 + 256) ck rest xs1 hw hsl_ck hfh => ⟨hR, hK2, hxA5, hxS5⟩
  · exact (hK1.slot 1).trans hs1
  · exact mEq hm4 ((hscr3.slot 2).trans (by rw [hm2, Function.update_self]))
  · exact ⟨by simpa only [xs1, List.append_assoc] using hR, hK1.trans hK2, hxA5, by pm_omega⟩

private theorem mkSeedArm_det (oS : Nat) (hb : BlockAt p oS (mkSeedArm oS)) (C : RecCtx)
    (a q S1 : Nat) (seed : List (BitVec 8)) (xs2 : List (BitVec 8)) (hw : 64 ≤ w)
    (hfh : Fits w (C.hp + 108020)) (hq_le : q + 2 ≤ C.hp) (hq1_eq : C.m1 (q + 1) = seed.length)
    (hsl_seed : SliceAt w C.m1 a C.hp S1 (fl seed ++ [false])) (hB : C.hp + 108020 < B0 := by pm_omega) :
    let outSeed := (0x2a#8 :: leb (seed.length % 2 ^ 64)) ++ seed
    EDet oS 120
      (fun c => RSt w C xs2 c ∧ c.data.mem (C.hp + 1) = a ∧ c.data.mem (C.hp + 2) = S1 ∧
        c.data.mem (C.hp + 6) = q ∧ c.data.regs xA = seed.length)
      (fun c c' => RSt w C (xs2 ++ outSeed) c' ∧ KeepExcl [] C.hp c c')
      (38 * ((recCapBytes - xs2.length) - (recCapBytes - (xs2 ++ outSeed).length)) + 575) := by
  let xs2h := xs2 ++ (0x2a#8 :: leb (seed.length % 2 ^ 64))
  have hxs3 : xs2h ++ seed = xs2 ++ ((0x2a#8 :: leb (seed.length % 2 ^ 64)) ++ seed) := by simp [xs2h, List.append_assoc]
  have hfa : Fits w (a + (S1 + 9 * seed.length) / w + 1) := by
    have hlt := hsl_seed.2.1 (S1 + 9 * seed.length) (by rw [List.length_append, fl_length, List.length_singleton]; pm_omega)
    exact fits_mono hfh (by generalize (S1 + 9 * seed.length) / w = qw at hlt ⊢; pm_omega)
  let prep : RIs := ldScr 6 u1 ++ ([.const u5 1, .bin .add u1 u1 u5, .load xF u1] : RIs) ++ ldScr 1 xA ++ ldScr 2 xS
  have hb' : BlockAt p oS (emitCLenHdr 0x2a#8 oS ++ (prep ++ emitCFramedBytes (oS + 74))) := by
    unfold mkSeedArm at hb; simpa only [prep, List.append_assoc] using hb
  det_split! hb' => [hbSH, hbSPrep, hbSF]
  refine detTAt_intro fun c0 ⟨hR, hs1, hs2, hs6, hxA⟩ => ?_
  esr_dstep emitCLenHdr_detT 0x2a#8 oS hbSH C.fp C.hp seed.length C.m1 C.q0 C.isB xs2 hw hfh hB | c1 => ⟨hR, hscrH, _⟩
  have hs1_H := (kslot hscrH 1).trans hs1; have hs2_H := (kslot hscrH 2).trans hs2
  have hs6_H := (kslot hscrH 6).trans hs6; have hmq1_H := (hR.1.2.2.2.2.2.2.2.2.1 (q + 1) (by pm_omega)).trans hq1_eq
  pm_csym_step_ns 12 hbSPrep [prep, ldScr] [hR.1.2.2.1, hs6_H] => c2 hqP hrP hmP
  have hRP := recOutSt_csym hR hqP hrP hmP
  refine detTAt_mono (T := 38 * ((recCapBytes - xs2h.length) - (recCapBytes - (xs2h ++ seed).length)) + 10)
    ?_ (fun _ h => h) rfl (by have := congrArg List.length hxs3; simp only [xs2h, List.length_append] at *; pm_omega) le_rfl
  have hxA_p : c2.data.regs xA = a := by csym_reg hrP [hR.1.2.2.1, hs1_H]
  have hxS_p : c2.data.regs xS = S1 := by csym_reg hrP [hR.1.2.2.1, hs2_H]
  have hxF_p : c2.data.regs xF = seed.length := by csym_reg hrP [hR.1.2.2.1, hs6_H, hmq1_H]
  esr_dstep_end emitCFramedBytes_detT (oS + 74) hbSF C.fp C.hp a S1 seed C.m1 C.q0 C.isB xs2h hw
    (fun i hi => hsl_seed.left.2.1 i (by rw [fl_length]; exact hi))
    (fun i hi => hsl_seed.left.2.2 i (by rw [fl_length]; exact hi))
    (by simpa [fl_length] using hsl_seed.left.1) hfa hfh hB => ⟨hR, hscrF, _⟩
  exact ⟨hxs3 ▸ hR, ((KeepExcl.of_scr hscrH).trMem hmP).trScr hscrF⟩

private theorem mkSeedIte_det (oB : Nat) (hb : BlockAt p (oB + 175) (iteCode (.eq xA u1) (mkSeedArm (oB + 176)) [] (oB + 175)))
    (C : RecCtx) (a q S1 : Nat) (seed : List (BitVec 8)) (xs2 : List (BitVec 8)) (hw : 64 ≤ w)
    (hfh : Fits w (C.hp + 108020)) (hq_le : q + 2 ≤ C.hp) (hq1_eq : C.m1 (q + 1) = seed.length)
    (hsl_seed : SliceAt w C.m1 a C.hp S1 (fl seed ++ [false])) (hB : C.hp + 108020 < B0 := by pm_omega) :
    let outSeed := bytesFld 0x2a#8 seed
    EDet (oB + 175) 122
      (fun c => RSt w C xs2 c ∧ c.data.mem (C.hp + 1) = a ∧ c.data.mem (C.hp + 2) = S1 ∧
        c.data.mem (C.hp + 6) = q ∧ c.data.regs xA = seed.length ∧ c.data.regs u1 = 0)
      (fun c c' => RSt w C (xs2 ++ outSeed) c' ∧ KeepExcl [] C.hp c c')
      (38 * ((recCapBytes - xs2.length) - (recCapBytes - (xs2 ++ outSeed).length)) + 580) := by
  have hmkSeed : (mkSeedArm (oB + 176)).length = 120 := mkSeedArm_length _
  refine detTAt_intro fun c0 ⟨hR, hs1, hs2, hs6, hxA, hu1⟩ => ?_
  cases seed with
  | nil =>
    exact detTAt_ite_true1 hb (by simp [condHolds, hxA, hu1])
      (fun _ => detTAt_done ⟨by simpa [bytesFld] using recOutSt_goto _ hR, .refl⟩)
      (by pm_omega) (by simp only [hmkSeed, List.length_nil]) (by pm_omega)
  | cons b0 bs_rest =>
    have hbf : bytesFld 0x2a#8 (b0 :: bs_rest) = (0x2a#8 :: leb ((b0 :: bs_rest).length % 2 ^ 64)) ++ (b0 :: bs_rest) := by
      simp [bytesFld, lenFld]
    refine detTAt_ite_false hb (by simp [condHolds, hxA, hu1]) (fun hbE => ?_)
      (by simp only [hmkSeed, List.length_nil]) (by pm_omega)
    rw [hmkSeed]
    refine sTBe (mkSeedArm_det (spec := spec) (M := M) (B0 := B0) (oB + 176) hbE C a q S1 (b0 :: bs_rest) xs2
        hw hfh hq_le hq1_eq hsl_seed) ⟨recOutSt_goto _ hR, hs1, hs2, hs6, hxA⟩
      (fun _ ⟨hR, hscr⟩ => ⟨by simpa only [hbf, List.append_assoc] using recOutSt_goto _ hR, hscr⟩)
      (by pm_omega) (by pm_omega) (by rw [hbf]; simp only [List.length_append, List.length_cons]; pm_omega)

private theorem mkEmitBody_det (oB : Nat) (hb : BlockAt p oB (mkEmitBody oB)) (C : RecCtx) (a q S : Nat)
    (mk : MessageKeyGenerator) (mks : List MessageKeyGenerator) (tail : List Bool) (xs : List (BitVec 8))
    (hw : 64 ≤ w) (hfh : Fits w (C.hp + 108020)) (hq_lt : q + 2 ≤ C.hp) (hq0_eq : C.m1 q = (mkWireBody mk).length)
    (hq1_eq : C.m1 (q + 1) = mk.seed.length) (hsl : SliceAt w C.m1 a C.hp S (BitCodec.encode (mk :: mks) ++ tail))
    (hB : C.hp + 108020 < B0 := by pm_omega) :
    let outMk := lenFld 0x22#8 (mkWireBody mk); let S_next := S + 1 + (BitCodec.encode mk).length
    EDet oB 332
      (fun c => RSt w C xs c ∧ c.data.mem (C.hp + 1) = a ∧ c.data.mem (C.hp + 6) = q ∧
        c.data.regs xA = a ∧ c.data.regs xS = S)
      (fun c c' => RSt w C (xs ++ outMk) c' ∧ KeepExcl [2, 6] C.hp c c' ∧ c'.data.mem (C.hp + 1) = a ∧
        c'.data.mem (C.hp + 6) = q + 2 ∧ c'.data.regs xA = a ∧ c'.data.regs xS = S_next ∧
        c'.data.regs u3 = (if mks.isEmpty then 0 else 1) ∧ c'.data.regs u4 = 0)
      (38 * ((recCapBytes - xs.length) - (recCapBytes - (xs ++ outMk).length)) + 1545) := by
  rw [encode_list_cons, List.append_assoc, List.append_assoc] at hsl
  have hsl_mk_rest : SliceAt w C.m1 a C.hp (S + 1) (BitCodec.encode mk ++ (BitCodec.encode mks ++ tail)) := by
    simpa [List.length_singleton] using hsl.right
  have hsl_mks := hsl_mk_rest.right
  have hmk_len : (BitCodec.encode mk).length = 9 * mk.seed.length + 33 := by
    rw [encode_messageKey_eq, List.length_append, List.length_append, fl_length, List.length_singleton, encode_bv_length]
  have hsl_sc : SliceAt w C.m1 a C.hp (S + 1) ((fl mk.seed ++ [false]) ++
      (BitCodec.encode mk.counter ++ (BitCodec.encode mks ++ tail))) := by
    rw [encode_messageKey_eq, List.append_assoc] at hsl_mk_rest; exact hsl_mk_rest
  have hsl_seed := hsl_sc.left
  have hsl_ctr : SliceAt w C.m1 a C.hp ((S + 1) + (9 * mk.seed.length + 1))
      (BitCodec.encode mk.counter ++ (BitCodec.encode mks ++ tail)) := by
    simpa [fl_length, List.length_append, List.length_singleton] using hsl_sc.right
  have hf_q1 : Fits w (q + 1) := fits_mono hfh (by pm_omega)
  have hf_q2 : Fits w (q + 2) := fits_mono hfh (by pm_omega)
  have hf_end : Fits w ((S + 1) + (9 * mk.seed.length + 33)) := by
    have h1 := hsl_mks.1; rw [hmk_len] at h1; exact fits_mono h1 (by pm_omega)
  let p1 : RIs := ([.const u5 1, .bin .add xS xS u5] : RIs) ++ (stScr 2 xS ++ (ldScr 6 u1 ++ ([.load xA u1] : RIs)))
  let p2a : RIs := ldScr 6 u1 ++ ([.const u5 1, .bin .add u1 u1 u5, .load u2 u1, .const u4 9, .bin .mul u2 u2 u4,
    .bin .add u2 u2 u5, .bin .add xS xS u2] : RIs) ++ ldScr 1 xA
  let p3 : RIs := ldScr 6 u1 ++ ([.const u5 1, .bin .add u1 u1 u5, .load xA u1, .const u1 0] : RIs)
  let p4 : RIs := ldScr 2 xS ++ (ldScr 6 u1 ++ (([.const u5 1, .bin .add u2 u1 u5, .load u2 u2, .const u5 2, .bin .add u1 u1 u5] : RIs) ++
    (stScr 6 u1 ++ (([.const u4 9, .bin .mul u2 u2 u4] : RIs) ++ (constByte u3 33#8 ++ (([.bin .add u2 u2 u3, .bin .add xS xS u2] : RIs) ++ ldScr 1 xA))))))
  have hb' : BlockAt p oB (p1 ++ (emitCLenHdr 0x22#8 (oB + 9) ++ (p2a ++ (rdKCode 4 8 ++ (([.copy xA u3] : RIs) ++
      (emitCU32C 0x08#8 (oB + 112) ++ (p3 ++ (iteCode (.eq xA u1) (mkSeedArm (oB + 176)) [] (oB + 175) ++ (p4 ++ rdBitCode))))))))) := by
    unfold mkEmitBody at hb; simpa only [p1, p2a, p3, p4, List.append_assoc] using hb
  det_split! hb' => [hbP1, hbH22, hbP2a, hbRdC, hbCpC, hbE08, hbP3, hbSeedI, hbP4, hbEndBit]
  let xs1 := xs ++ (0x22#8 :: leb ((mkWireBody mk).length % 2 ^ 64))
  let xs2 := xs1 ++ u32Fld 0x08#8 mk.counter.toNat
  let xs3 := xs2 ++ bytesFld 0x2a#8 mk.seed
  have houtMk : xs3 = xs ++ lenFld 0x22#8 (mkWireBody mk) := by simp [xs3, xs2, xs1, lenFld, mkWireBody, List.append_assoc]
  have hrem2 : recCapBytes - xs2.length ≤ recCapBytes - xs.length := by simp only [xs2, xs1, List.length_append]; pm_omega
  let bNext := !mks.isEmpty
  have hbNext : bNext.toNat = (if mks.isEmpty then 0 else 1) := by dsimp only [bNext]; cases mks <;> rfl
  have hsl_next : SliceAt w C.m1 a C.hp (S + 1 + (BitCodec.encode mk).length) ([bNext] ++
      match mks with | [] => tail | mk' :: mks' => BitCodec.encode mk' ++ (BitCodec.encode mks' ++ tail)) := by
    dsimp only [bNext]; cases mks with
    | nil => simpa [encode_list_nil] using hsl_mks
    | cons _ _ => simpa [encode_list_cons, List.append_assoc] using hsl_mks
  refine detTAt_intro fun c0 ⟨hR, hs1, hs6, _, hxS⟩ => ?_
  have hmq : c0.data.mem q = (mkWireBody mk).length := (hR.1.2.2.2.2.2.2.2.2.1 q (by pm_omega)).trans hq0_eq
  have hne62 : C.hp + 6 ≠ C.hp + 2 := by pm_omega
  have hneq2 : q ≠ C.hp + 2 := by pm_omega
  pm_csym_step 9 hbP1 [p1, stScr, ldScr] [hR.1.2.2.1, hs6, hxS, Function.update_of_ne hne62] => c1 hqP1 hrP1 hmP1
  have hm1 : c1.data.mem = Function.update c0.data.mem (C.hp + 2) (S + 1) := by rw [hmP1]; csym_eval [hR.1.2.2.1, hxS]
  have hR1 := recOutSt_csym_upd1 hR hqP1 hrP1 hm1
  have hxA1 : c1.data.regs xA = (mkWireBody mk).length := by
    csym_reg hrP1 [hR.1.2.2.1, Function.update_of_ne hne62, hs6, Function.update_of_ne hneq2, hmq]
  esr_dstep emitCLenHdr_detT 0x22#8 (oB + 9) hbH22 C.fp C.hp (mkWireBody mk).length C.m1 C.q0 C.isB xs hw hfh hB | c2 => ⟨hR, hscr2, hxS2⟩
  have hs1_2 : c2.data.mem (C.hp + 1) = a := (kslot hscr2 1).trans (by rw [hm1, Function.update_of_ne (by pm_omega)]; exact hs1)
  have hs2_2 : c2.data.mem (C.hp + 2) = S + 1 := (kslot hscr2 2).trans (by rw [hm1, Function.update_self])
  have hs6_2 : c2.data.mem (C.hp + 6) = q := (kslot hscr2 6).trans (by rw [hm1, Function.update_of_ne (by pm_omega)]; exact hs6)
  have hmq1_2 := (hR.1.2.2.2.2.2.2.2.2.1 (q + 1) (by pm_omega)).trans hq1_eq
  have hxS2' := hxS2.trans (show c1.data.regs xS = S + 1 by csym_reg hrP1 [hxS])
  have hf_9seed : Fits w (9 * mk.seed.length) := fits_mono hf_end (by pm_omega)
  have hf_9seed1 : Fits w (9 * mk.seed.length + 1) := fits_mono hf_end (by pm_omega)
  have hf_ctr_s : Fits w (S + 1 + (9 * mk.seed.length + 1)) := fits_mono hf_end (by pm_omega)
  pm_csym_step_ns 13 hbP2a [p2a, ldScr] [hR.1.2.2.1, hs6_2, hmq1_2, hxS2'] => c3 hqP2a hrP2a hmP2a
  have hR3 := recOutSt_csym hR hqP2a hrP2a hmP2a
  have hxA3 : c3.data.regs xA = a := by csym_reg hrP2a [hR.1.2.2.1, hs1_2]
  have hxS3 : c3.data.regs xS = (S + 1) + (9 * mk.seed.length + 1) := by csym_reg hrP2a [hR.1.2.2.1, hs6_2, hmq1_2, hxS2']; pm_omega
  esr_dstep0 rec_rd32_det (oB + 84) a ((S + 1) + (9 * mk.seed.length + 1)) hbRdC C mk.counter _ xs1 hw hfh hsl_ctr | c4 => ⟨hR, hm4, _, hu3⟩
  pm_csym_step_ns 1 hbCpC [] => c5 hqCpC hrCpC hmCpC
  have hR5 := recOutSt_csym hR hqCpC hrCpC hmCpC
  have hxA5 : c5.data.regs xA = mk.counter.toNat := by csym_reg hrCpC [hu3]
  esr_dstep emitCU32C_detT 0x08#8 (oB + 112) hbE08 C.fp C.hp mk.counter.toNat C.m1 C.q0 C.isB xs1 hw mk.counter.isLt hfh hB | c6 => ⟨hR, hscr6, _⟩
  have hs1_6 : c6.data.mem (C.hp + 1) = a := (kslot hscr6 1).trans (mEq (hmCpC.trans (hm4.trans hmP2a)) hs1_2)
  have hs2_6 : c6.data.mem (C.hp + 2) = S + 1 := (kslot hscr6 2).trans (mEq (hmCpC.trans (hm4.trans hmP2a)) hs2_2)
  have hs6_6 : c6.data.mem (C.hp + 6) = q := (kslot hscr6 6).trans (mEq (hmCpC.trans (hm4.trans hmP2a)) hs6_2)
  have hK6 : KeepExcl [2, 6] C.hp c0 c6 := (((KeepExcl.of_upd hm1).trScr hscr2).trMem (hmCpC.trans (hm4.trans hmP2a))).trScr hscr6
  have hmq1_6 := (hR.1.2.2.2.2.2.2.2.2.1 (q + 1) (by pm_omega)).trans hq1_eq
  pm_csym_step_ns 7 hbP3 [p3, ldScr] [hR.1.2.2.1, hs6_6] => c7 hqP3 hrP3 hmP3
  have hR7 := recOutSt_csym hR hqP3 hrP3 hmP3
  have hxA7 : c7.data.regs xA = mk.seed.length := by csym_reg hrP3 [hR.1.2.2.1, hs6_6, hmq1_6]
  have hu1_7 : c7.data.regs u1 = 0 := by csym_reg hrP3 []
  have hxs3_eq : (xs2 ++ bytesFld 0x2a#8 mk.seed).length = (xs ++ lenFld 0x22#8 (mkWireBody mk)).length :=
    congrArg List.length houtMk
  have hcap_le : recCapBytes - (xs2.length + (recCapBytes - (xs2 ++ bytesFld 0x2a#8 mk.seed).length)) ≤
      (recCapBytes - xs.length) - (recCapBytes - (xs ++ lenFld 0x22#8 (mkWireBody mk)).length) := by
    rw [← Nat.sub_sub, hxs3_eq]; exact Nat.sub_le_sub_right hrem2 _
  esr_dstep mkSeedIte_det oB hbSeedI C a q (S + 1) mk.seed xs2 hw hfh (by pm_omega) hq1_eq hsl_seed | c8 => ⟨hR8, hscr8⟩
  · exact mEq hmP3 hs1_6
  · exact mEq hmP3 hs2_6
  · exact mEq hmP3 hs6_6
  have hs1_8 := (hscr8.slot 1).trans (mEq hmP3 hs1_6)
  have hs2_8 := (hscr8.slot 2).trans (mEq hmP3 hs2_6)
  have hs6_8 := (hscr8.slot 6).trans (mEq hmP3 hs6_6)
  have hmq1_8 := (hR8.1.2.2.2.2.2.2.2.2.1 (q + 1) (by pm_omega)).trans hq1_eq
  have hf_9s33 : Fits w (mk.seed.length * 9 + 33) := fits_mono hf_end (by pm_omega)
  have hf_end' : Fits w (S + 1 + (mk.seed.length * 9 + 33)) := fits_mono hf_end (by pm_omega)
  have hne16 : C.hp + 1 ≠ C.hp + 6 := by pm_omega
  pm_csym_step 26 hbP4 [p4, ldScr, stScr, constByte]
    [hR8.1.2.2.1, hs2_8, hs6_8, hmq1_8, show (33 % 2 ^ 8 / 16) <<< 4 + 33 % 2 ^ 8 % 16 = 33 from rfl] => c9 hqP4 hrP4 hmP4
  have hm9 : c9.data.mem = Function.update c8.data.mem (C.hp + 6) (q + 2) := by rw [hmP4]; csym_eval [hR8.1.2.2.1, hs6_8]
  have hR9 := recOutSt_csym_upd1 hR8 hqP4 hrP4 hm9
  have hxA9 : c9.data.regs xA = a := by csym_reg hrP4 [hR8.1.2.2.1, Function.update_of_ne hne16, hs1_8]
  have hxS9 : c9.data.regs xS = S + 1 + (BitCodec.encode mk).length := by
    rw [hmk_len]; csym_reg hrP4 [hR8.1.2.2.1, hs2_8, hs6_8, hmq1_8,
      show (33 % 2 ^ 8 / 16) <<< 4 + 33 % 2 ^ 8 % 16 = 33 from rfl]; pm_omega
  esr_dstep0_end rec_rdBit_det (oB + 323) a (S + 1 + (BitCodec.encode mk).length) hbEndBit C bNext _ xs3 hw hfh hsl_next => ⟨hR, hm10, hK10, hu3', hu4'⟩
  exact ⟨houtMk ▸ hR, (((hK6.trMem hmP3).trR hscr8).trUpd hm9).trMem hm10,
    mEq hm10 (by rw [hm9, Function.update_of_ne (by pm_omega)]; exact hs1_8),
    mEq hm10 (by rw [hm9, Function.update_self]),
    (keepAt hK10 xA).trans hxA9, (keepAt hK10 xS).trans hxS9, hu3'.trans hbNext, hu4'⟩

private theorem mkEmitLoop_det (oM : Nat) (hb : BlockAt p oM (mkEmitLoop oM)) (C : RecCtx) (a : Nat)
    (tail : List Bool) (hw : 64 ≤ w) (hfh : Fits w (C.hp + 108020)) (hB : C.hp + 108020 < B0) :
    ∀ (mks : List MessageKeyGenerator) (q S : Nat) (xs : List (BitVec 8)), MkTableAt C.m1 q mks → q + 2 * mks.length ≤ C.hp →
      SliceAt w C.m1 a C.hp S (BitCodec.encode mks ++ tail) →
      let outMks := (mks.map fun mk => lenFld 0x22#8 (mkWireBody mk)).flatten
      EDet oM 334
        (fun c => RSt w C xs c ∧ c.data.mem (C.hp + 1) = a ∧ c.data.mem (C.hp + 6) = q ∧
          c.data.regs xA = a ∧ c.data.regs xS = S ∧ c.data.regs u3 = (if mks.isEmpty then 0 else 1) ∧ c.data.regs u4 = 0)
        (fun c c' => RSt w C (xs ++ outMks) c' ∧ KeepExcl [2, 6] C.hp c c' ∧ c'.data.mem (C.hp + 1) = a ∧
          c'.data.mem (C.hp + 6) = q + 2 * mks.length ∧ c'.data.regs xA = a ∧
          c'.data.regs xS = S + ((BitCodec.encode mks).length - 1))
        (38 * ((recCapBytes - xs.length) - (recCapBytes - (xs ++ outMks).length)) + 1550 * mks.length + 1)
  | [], q, S, xs, _, _, _ => by
    obtain ⟨hbr, _, _⟩ := loopParts 332 hb; refine detTAt_intro fun c0 ⟨hR, hs1, hs6, hxA, hxS, hu3, hu4⟩ => ?_
    exact detTAt_loop_done hbr (by simp [condHolds, hu3, hu4])
      ⟨by simpa using recOutSt_goto _ hR, .refl, hs1, by simpa using hs6, hxA, by simpa [encode_list_nil] using hxS⟩ rfl (by simp)
  | mk :: mks, q, S, xs, ⟨hq0_eq, hq1_eq, hmk_rest⟩, hq_le, hsl => by
    obtain ⟨hbr, hbB, hj⟩ := loopParts 332 hb; simp only [List.length_cons] at hq_le
    let out1 := lenFld 0x22#8 (mkWireBody mk); let outRest := (mks.map fun m => lenFld 0x22#8 (mkWireBody m)).flatten
    have hsl_rest : SliceAt w C.m1 a C.hp (S + 1 + (BitCodec.encode mk).length) (BitCodec.encode mks ++ tail) := by
      rw [encode_list_cons, List.append_assoc, List.append_assoc] at hsl
      exact (by simpa [List.length_singleton] using hsl.right : SliceAt w C.m1 a C.hp (S + 1) (BitCodec.encode mk ++ (BitCodec.encode mks ++ tail))).right
    have henc_pos : 1 ≤ (BitCodec.encode mks).length := by cases mks <;> simp [encode_list_nil, encode_list_cons]
    have hfl : (xs ++ out1) ++ outRest = xs ++ ((mk :: mks).map fun m => lenFld 0x22#8 (mkWireBody m)).flatten := by
      simp [out1, outRest, List.append_assoc]
    have hrem : recCapBytes - ((xs ++ out1) ++ outRest).length ≤ recCapBytes - (xs ++ out1).length ∧
        recCapBytes - (xs ++ out1).length ≤ recCapBytes - xs.length := by simp only [List.length_append]; pm_omega
    have hout1 := lenFld_length 0x22#8 (mkWireBody mk)
    have houtR : outRest.length = (mks.map (List.length ∘ fun m => lenFld 0x22#8 (mkWireBody m))).sum := by
      simp [outRest, List.length_flatten]
    have hsub38 : 38 * ((recCapBytes - xs.length) - (recCapBytes - (xs ++ out1).length)) +
        38 * ((recCapBytes - (xs ++ out1).length) - (recCapBytes - ((xs ++ out1) ++ outRest).length)) =
        38 * ((recCapBytes - xs.length) - (recCapBytes - (xs ++ ((mk :: mks).map fun m => lenFld 0x22#8 (mkWireBody m)).flatten).length)) := by
      rw [← hfl, ← Nat.mul_add, Nat.sub_add_sub_cancel hrem.2 hrem.1]
    refine detTAt_intro fun c0 ⟨hR, hs1, hs6, hxA, hxS, hu3, hu4⟩ => ?_
    refine detTAt_loop_step (tB := 38 * ((recCapBytes - xs.length) - (recCapBytes - (xs ++ out1).length)) + 1545) hbr hj
      (by simp [condHolds, hu3, hu4]) ?_ rfl
      (by rw [← hfl]; generalize recCapBytes - xs.length = a0 at hrem ⊢; generalize recCapBytes - (xs ++ out1).length = a1 at hrem ⊢; generalize recCapBytes - ((xs ++ out1) ++ outRest).length = a2 at hrem ⊢; simp only [List.length_cons]; pm_omega)
    esr_dstep_end mkEmitBody_det (oM + 1) hbB C a q S mk mks tail xs hw hfh (by pm_omega) hq0_eq hq1_eq hsl => ⟨hR, hK1, hs1', hs6', hxA', hxS', hu3', hu4'⟩
    refine detTAt_mono (T := 38 * ((recCapBytes - (xs ++ out1).length) - (recCapBytes - ((xs ++ out1) ++ outRest).length)) + 1550 * mks.length + 1)
      ?_ (fun _ h => h) rfl (by simp only [List.length_cons] at *; pm_omega) le_rfl
    exact sTBe (mkEmitLoop_det oM hb C a tail hw hfh hB mks (q + 2) (S + 1 + (BitCodec.encode mk).length) (xs ++ out1) hmk_rest (by pm_omega) hsl_rest)
      ⟨recOutSt_goto _ hR, hs1', hs6', hxA', hxS', hu3', hu4'⟩
      (fun _ ⟨hR, hK2, hs1'', hs6'', hxA'', hxS''⟩ => ⟨hfl ▸ hR, hK1.trans hK2, hs1'', by simp only [List.length_cons]; pm_omega, hxA'',
        by rw [encode_list_cons, List.length_append, List.length_append, List.length_singleton]; pm_omega⟩) rfl rfl le_rfl

private theorem skCkSetup_det (oP : Nat) (hb : BlockAt p oP (skCkSetup oP)) (C : RecCtx)
    (a S s3Val s2Val dS : Nat) (xs : List (BitVec 8)) (hw : 64 ≤ w) (hfh : Fits w (C.hp + 108020))
    (hcase : (s3Val = 1 ∧ s2Val = 0 ∧ dS = 0) ∨
      (s3Val = 0 ∧ dS = 1 ∧ ∃ (b : Bool) (rest : List Bool), s2Val = 2 - b.toNat ∧ SliceAt w C.m1 a C.hp S ([b] ++ rest)))
    (hB : C.hp + 15 < B0 := by pm_omega) :
    EDet oP 24
      (fun c => RSt w C xs c ∧ c.data.mem (C.hp + 3) = s3Val ∧ c.data.regs xA = a ∧ c.data.regs xS = S)
      (fun c c' => RSt w C xs c' ∧ KeepExcl [2] C.hp c c' ∧ c'.data.mem (C.hp + 2) = s2Val ∧
        c'.data.mem (C.hp + 3) = s3Val ∧ c'.data.regs xA = a ∧ c'.data.regs xS = S + dS ∧
        c'.data.regs u1 = s2Val ∧ c'.data.regs u4 = 2) 25 := by
  let armE : RIs := rdBitCode ++ ([.const u5 1, .bin .add xS xS u5, .const u1 2, .bin .sub u1 u1 u3] : RIs)
  have harmE : armE.length = 13 := by simp only [armE, List.length_append, List.length_cons, List.length_nil, rdBitCode_length]
  have hb' : BlockAt p oP (((ldScr 3 u2 ++ ([.const u4 1] : RIs)) ++ iteCode (.eq u2 u4) armE [.const u1 0] (oP + 4)) ++
      (stScr 2 u1 ++ ([.const u4 2] : RIs))) := by unfold skCkSetup at hb; simpa only [armE, List.append_assoc] using hb
  det_split! hb' => [hbIte, hbEnd]
  have hTail : ∀ c0 c1, RSt w C xs c1 → c1.data.mem = c0.data.mem → c0.data.mem (C.hp + 3) = s3Val →
      c1.data.regs xA = a → c1.data.regs xS = S + dS → c1.data.regs u1 = s2Val →
      DetTAt (spec := spec) w M p (oP + 20) 4 c1
        (fun c' => RSt w C xs c' ∧ KeepExcl [2] C.hp c0 c' ∧ c'.data.mem (C.hp + 2) = s2Val ∧
          c'.data.mem (C.hp + 3) = s3Val ∧ c'.data.regs xA = a ∧ c'.data.regs xS = S + dS ∧
          c'.data.regs u1 = s2Val ∧ c'.data.regs u4 = 2) 4 B0 := by
    intro c0 c1 hR1 hm1 hs3 hxA1 hxS1 hu1
    pm_csym_end hbEnd [stScr] [hR1.1.2.2.1] => cE hqE hrE hmE
    have hm : cE.data.mem = Function.update c0.data.mem (C.hp + 2) s2Val := by rw [hmE]; csym_eval [hR1.1.2.2.1, hm1, hu1]
    exact ⟨recOutSt_csym_upd1 hR1 hqE hrE (by rw [hm, hm1]), .of_upd hm, by rw [hm, Function.update_self],
      by rw [hm, Function.update_of_ne (by pm_omega)]; exact hs3,
      (csym_reg_keep hrE xA).trans hxA1, (csym_reg_keep hrE xS).trans hxS1,
      (csym_reg_keep hrE u1).trans hu1, by csym_reg hrE []⟩
  refine detTAt_intro fun c0 ⟨hR, hs3, hxA, hxS⟩ => ?_
  rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, b, rest, rfl, hsl_bit⟩
  · refine recAt_scrIte_t_seq (lIte := 20) (tArm := 1) hbIte hR hs3 hw hfh (fun hbT c1 hR1 hm1 hr1 => ?_) (hl := by simp [harmE])
    esr_dstep0_end recConst_det (oP + 19) u1 0 (by simpa [harmE, Nat.add_assoc] using hbT) C xs hw => ⟨hR, hm2, hu1, hr2⟩
    exact detTAt_mono (hTail c0 _ hR (hm2.trans hm1) hs3 ((hr2.at xA).trans ((hr1.at xA).trans hxA))
      ((hr2.at xS).trans ((hr1.at xS).trans hxS)) hu1) (fun _ h => h) rfl (by pm_omega)
  · have hfS1 : Fits w (S + 1) := fits_mono hsl_bit.1 (by simp); have hble : b.toNat ≤ 1 := by cases b <;> decide
    refine recAt_scrIte_f_seq (lIte := 20) (tArm := 13) hbIte hR hs3 (by decide) hw hfh (fun hbE c1 hR1 hm1 hr1 => ?_) (hl := by simp [harmE])
    det_split hbE [armE] => [hbRB, hbSub]
    esr_dstep0 rec_rdBit_det (oP + 5) a S hbRB C b rest xs hw hfh hsl_bit | c2 => ⟨hR, hm2, hK2, hu3, _⟩
    · exact (hr1.at xA).trans hxA
    · exact (hr1.at xS).trans hxS
    have hxA2 := (keepAt hK2 xA).trans ((hr1.at xA).trans hxA)
    have hxS2 := (keepAt hK2 xS).trans ((hr1.at xS).trans hxS)
    pm_csym_end_ns hbSub [hxS2, hu3] => c3 hqSub hrSub hmSub
    exact detTAt_mono (hTail c0 (goto c3 _) (recOutSt_goto _ (recOutSt_csym hR hqSub hrSub hmSub))
      (hmSub.trans (hm2.trans hm1)) hs3 ((csym_reg_keep hrSub xA).trans hxA2)
      (by csym_reg hrSub [hxS2]) (by csym_reg hrSub [hu3])) (fun _ h => h) rfl (by pm_omega)

private theorem rcsIoSum_eq : ∀ rcs : List ReceiverChain,
    rcsIoSum rcs = (rcs.map fun rc => 8 + (rc.messageKeys.map fun mk => (mk.seed.length + 31) / 32 + 2).sum).sum
  | [] => rfl | _ :: rcs => by simp only [rcsIoSum, List.map_cons, List.sum_cons, rcsIoSum_eq rcs]

private theorem two_mul_mks_le_io : ∀ mks : List MessageKeyGenerator,
    2 * mks.length ≤ (mks.map fun mk => (mk.seed.length + 31) / 32 + 2).sum
  | [] => by simp | _ :: mks => by simp only [List.length_cons, List.map_cons, List.sum_cons]; have := two_mul_mks_le_io mks; pm_omega

private theorem bool_not_isEmpty_toNat {α : Type} (xs : List α) :
    (!xs.isEmpty).toNat = if xs.isEmpty then 0 else 1 := by cases xs <;> rfl

private theorem slice_list_tag {α : Type} [BitCodec α] {a hp S : Nat} {m : Nat → Nat} {xs : List α} {tail : List Bool}
    (hsl : SliceAt w m a hp S (BitCodec.encode xs ++ tail)) : ∃ rest, SliceAt w m a hp S ([!xs.isEmpty] ++ rest) := by
  cases xs with
  | nil => exact ⟨tail, by simpa [encode_list_nil] using hsl⟩
  | cons x xs' => exact ⟨BitCodec.encode x ++ (BitCodec.encode xs' ++ tail), by simpa [encode_list_cons, List.append_assoc] using hsl⟩

private theorem chainHdrSender_det (oS : Nat) (hb : BlockAt p oS (chainHdrSender oS)) (C : RecCtx) (a S0 : Nat)
    (sc : SenderChain) (rest : List Bool) (xs : List (BitVec 8)) (hw : 64 ≤ w)
    (hsl : SliceAt w C.m1 a C.hp S0 (BitCodec.encode sc ++ rest)) (hfh : Fits w (C.hp + 108020))
    (hB : C.hp + 108020 < B0 := by pm_omega) :
    let hdrSc := [0x32#8, BitVec.ofNat 8 (105 + u32FldLen sc.chainKey.index.toNat)]
    EDet oS 105 (fun c => RSt w C xs c ∧ c.data.regs xA = a ∧ c.data.regs xS = S0)
      (fun c c' => RSt w C (xs ++ hdrSc) c' ∧ KeepExcl [] C.hp c c' ∧ c'.data.regs xS = S0) 220 := by
  have hsl_idx : SliceAt w C.m1 a C.hp (S0 + 768) (BitCodec.encode sc.chainKey.index ++ rest) := by
    rw [encode_senderChain_eq, List.append_assoc, List.append_assoc, List.append_assoc] at hsl
    simpa [encode_pk_len, encode_privKey_len, encode_bv_length, Nat.add_assoc] using hsl.right.right.right
  have hf768 : Fits w (S0 + 768) := fits_mono hsl_idx.1 (by pm_omega)
  have hsc_u32 := u32FldLen_le_6 sc.chainKey.index.isLt
  let pk0 : RIs := ([.copy xE xS] : RIs) ++ const256 u5 ++ ([.const u2 3, .bin .mul u5 u5 u2, .bin .add xS xS u5] : RIs)
  have hb' : BlockAt p oS (pk0 ++ (rdKCode 4 8 ++ (([.copy xS xE, .copy xA u3] : RIs) ++
      (u32FldLenCode (oS + 37) ++ emitCTagDynLen 0x32#8 105 (oS + 53))))) := by
    unfold chainHdrSender peekScIdxCode at hb; simpa only [pk0, List.append_assoc] using hb
  det_split! hb' => [hb0, hbR, hb2, hbU, hbDyn]; refine detTAt_intro fun c0 ⟨hR, hxA, hxS⟩ => ?_
  pm_csym_step_ns 8 hb0 [pk0, const256] [hxS] => c0' hq0 hr0 hm0
  have hR1 := recOutSt_csym hR hq0 hr0 hm0
  have hxA1 : c0'.data.regs xA = a := (csym_reg_keep hr0 xA).trans hxA
  have hxS1 : c0'.data.regs xS = S0 + 768 := by csym_reg hr0 [hxS]
  esr_dstep0 rec_rd32_det (oS + 8) a (S0 + 768) hbR C sc.chainKey.index rest xs hw hfh hsl_idx | c1 => ⟨hR, hm1, hK1, hu3⟩
  have hxE1 := (keepAt hK1 xE).trans (show c0'.data.regs xE = S0 by csym_reg hr0 [hxS])
  pm_csym_step_ns 2 hb2 [] => c2 hq2 hr2 hm2
  have hR2 := recOutSt_csym hR hq2 hr2 hm2
  have hxA2 : c2.data.regs xA = sc.chainKey.index.toNat := by csym_reg hr2 [hu3]
  esr_dstep rec_u32FldLen_det (oS + 37) hbU C sc.chainKey.index.toNat xs hw sc.chainKey.index.isLt => ⟨hR, hm3, hu3', hr3⟩
  esr_dstep_end emitCTagDynLen_detT 0x32#8 105 (oS + 53) hbDyn C.fp C.hp (u32FldLen sc.chainKey.index.toNat) C.m1 C.q0 C.isB xs hw (by pm_omega) hfh hB => ⟨hR, hscr4, hxS4⟩
  exact ⟨hR, (KeepExcl.of_mem (hm3.trans (hm2.trans (hm1.trans hm0)))).trScr hscr4,
    hxS4.trans ((hr3 xS (by decide) (by decide)).trans (by csym_reg hr2 [hxE1]))⟩

private theorem chainHdrRecv_det (oR : Nat) (hb : BlockAt p oR (chainHdrRecv oR)) (C : RecCtx)
    (q S L : Nat) (xs : List (BitVec 8)) (hw : 64 ≤ w) (hfh : Fits w (C.hp + 108020))
    (hfS1 : Fits w (S + 1)) (hq_le : q + 3 ≤ C.hp) (hq0_eq : C.m1 q = L) (hB : C.hp + 108020 < B0 := by pm_omega) :
    EDet oR 73 (fun c => RSt w C xs c ∧ c.data.mem (C.hp + 6) = q ∧ c.data.regs xS = S)
      (fun c c' => RSt w C (xs ++ (0x3a#8 :: leb (L % 2 ^ 64))) c' ∧ KeepExcl [2, 6] C.hp c c' ∧
        c'.data.mem (C.hp + 6) = q + 3 ∧ c'.data.regs xS = S + 1) 560 := by
  let hdrPre : RIs := ([.const u5 1, .bin .add xS xS u5] : RIs) ++ (ldScr 6 u1 ++ (([.load xA u1, .const u4 3, .bin .add u1 u1 u4] : RIs) ++ stScr 6 u1))
  have hb' : BlockAt p oR (hdrPre ++ emitCLenHdr 0x3a#8 (oR + 11)) := by
    unfold chainHdrRecv at hb; simpa only [hdrPre, List.append_assoc] using hb
  det_split! hb' => [hb0, hbE]; refine detTAt_intro fun c0 ⟨hR, hs6, hxS⟩ => ?_
  have hmq : c0.data.mem q = L := (hR.1.2.2.2.2.2.2.2.2.1 q (by pm_omega)).trans hq0_eq
  pm_csym_step 11 hb0 [hdrPre, ldScr, stScr] [hR.1.2.2.1, hs6, hxS] => c1 hq0 hr0 hm0
  have hm1 : c1.data.mem = Function.update c0.data.mem (C.hp + 6) (q + 3) := by rw [hm0]; csym_eval [hR.1.2.2.1, hs6]
  have hR1 := recOutSt_csym_upd1 hR hq0 hr0 hm1
  have hxA1 : c1.data.regs xA = L := by csym_reg hr0 [hR.1.2.2.1, hs6, hmq]
  esr_dstep_end emitCLenHdr_detT 0x3a#8 (oR + 11) hbE C.fp C.hp L C.m1 C.q0 C.isB xs hw hfh hB => ⟨hR, hscr, hxS2⟩
  exact ⟨hR, (KeepExcl.of_upd hm1).trScr hscr, (kslot hscr 6).trans (by rw [hm1, Function.update_self]),
    hxS2.trans (by csym_reg hr0 [hxS])⟩

private theorem skCkRecv_det (oP : Nat) (hb : BlockAt p oP (skCkSetup oP ++ skCkLoop (oP + 24)))
    (C : RecCtx) (a S : Nat) (ckOpt : Option ChainKey) (rest : List Bool) (xs : List (BitVec 8))
    (hw : 64 ≤ w) (hfh : Fits w (C.hp + 108020)) (hsl : SliceAt w C.m1 a C.hp S (BitCodec.encode ckOpt ++ rest))
    (hB : C.hp + 108020 < B0 := by pm_omega) :
    EDet oP 336
      (fun c => RSt w C xs c ∧ c.data.mem (C.hp + 1) = a ∧ c.data.mem (C.hp + 3) = 0 ∧ c.data.regs xA = a ∧ c.data.regs xS = S)
      (fun c c' => RSt w C (xs ++ rcCkWire ckOpt) c' ∧ KeepExcl [2] C.hp c c' ∧ c'.data.mem (C.hp + 3) = 0 ∧
        c'.data.regs xA = a ∧ c'.data.regs xS = S + (BitCodec.encode ckOpt).length) 2700 := by
  det_split hb => [hbSet, hbLoop]; refine detTAt_intro fun c0 ⟨hR, hs1, hs3, hxA, hxS⟩ => ?_
  cases ckOpt with
  | none =>
    esr_dstep skCkSetup_det oP hbSet C a S 0 2 1 xs hw hfh (.inr ⟨rfl, rfl, false, rest, rfl, by simpa [encode_opt_none] using hsl⟩) => ⟨hR, hK1, _, hs3', hxA', hxS', hu1', hu4'⟩
    obtain ⟨hbr, _, _⟩ := loopParts 310 hbLoop
    exact detTAt_loop_done (lb := 310) (cnd := .eq u1 u4) hbr (by simp [condHolds, hu1', hu4'])
      ⟨by simpa [rcCkWire] using recOutSt_goto _ hR, hK1, hs3', hxA', by simpa [encode_opt_none] using hxS'⟩ (by pm_omega) (by pm_omega)
  | some ck =>
    rw [encode_opt_some, List.append_assoc] at hsl
    have hsl_ck : SliceAt w C.m1 a C.hp (S + 1) (BitCodec.encode ck ++ rest) := by simpa [List.length_singleton] using hsl.right
    esr_dstep skCkSetup_det oP hbSet C a S 0 1 1 xs hw hfh (.inr ⟨rfl, rfl, true, BitCodec.encode ck ++ rest, rfl, hsl⟩) => ⟨hR, hK1, hs2', hs3', hxA', hxS', hu1', hu4'⟩
    esr_dstep_end skCkLoop_ck (oP + 24) hbLoop C a (S + 1) ck rest xs hw hsl_ck hfh => ⟨hR, hK2, hxA2, hxS2⟩
    · exact (hK1.slot 1).trans hs1
    · exact ⟨by simpa only [rcCkWire, List.append_assoc] using hR, hK1.trans hK2, (hK2.slot 3).trans hs3', hxA2,
        by rw [encode_opt_some, encode_chainKey_eq, List.length_append, List.length_append, List.length_singleton, encode_bv_length, encode_bv_length]; pm_omega⟩

private theorem chainLoopBody_recv_det (oC : Nat) (hb : BlockAt p oC (chainLoopBody oC)) (C : RecCtx) (a q S : Nat)
    (rc : ReceiverChain) (rcs : List ReceiverChain) (tail : List Bool) (xs : List (BitVec 8))
    (hw : 64 ≤ w) (hfh : Fits w (C.hp + 108020)) (hq_le : q + 3 + 2 * rc.messageKeys.length ≤ C.hp)
    (hq0_eq : C.m1 q = (rcWireBody rc).length) (hmk_tbl : MkTableAt C.m1 (q + 3) rc.messageKeys)
    (hsl : SliceAt w C.m1 a C.hp S (BitCodec.encode (rc :: rcs) ++ tail)) (hB : C.hp + 108020 < B0 := by pm_omega) :
    let outRc := lenFld 0x3a#8 (rcWireBody rc)
    let q_next := q + 3 + 2 * rc.messageKeys.length; let S_next := S + 1 + (BitCodec.encode rc).length
    EDet oC 1020
      (fun c => RSt w C xs c ∧ c.data.mem (C.hp + 1) = a ∧ c.data.mem (C.hp + 3) = 0 ∧
        c.data.mem (C.hp + 6) = q ∧ c.data.regs xA = a ∧ c.data.regs xS = S)
      (fun c c' => RSt w C (xs ++ outRc) c' ∧ KeepExcl [2, 6] C.hp c c' ∧ c'.data.mem (C.hp + 1) = a ∧
        c'.data.mem (C.hp + 3) = 0 ∧ c'.data.mem (C.hp + 6) = q_next ∧ c'.data.regs xA = a ∧
        c'.data.regs xS = S_next ∧ c'.data.regs u3 = (if rcs.isEmpty then 0 else 1) ∧ c'.data.regs u4 = 0)
      (38 * ((recCapBytes - xs.length) - (recCapBytes - (xs ++ outRc).length)) + 1550 * rc.messageKeys.length + 5450) := by
  rw [encode_list_cons, List.append_assoc, List.append_assoc] at hsl
  have hsl_rc_rest : SliceAt w C.m1 a C.hp (S + 1) (BitCodec.encode rc ++ (BitCodec.encode rcs ++ tail)) := by
    simpa [List.length_singleton] using hsl.right
  have hsl_rcs := hsl_rc_rest.right
  have hsl_rc_p : SliceAt w C.m1 a C.hp (S + 1) (BitCodec.encode rc.senderRatchetKey ++
      (BitCodec.encode rc.chainKey ++ (BitCodec.encode rc.messageKeys ++ (BitCodec.encode rcs ++ tail)))) := by
    rw [encode_receiverChain_eq, List.append_assoc, List.append_assoc] at hsl_rc_rest; exact hsl_rc_rest
  have hsl_srk : SliceAt w C.m1 a C.hp (S + 1) (rc.senderRatchetKey.bytes.toList.flatMap BitCodec.encode) := by
    simpa only [encode_pk_eq] using hsl_rc_p.left
  have hsl_ck : SliceAt w C.m1 a C.hp (S + 257) (BitCodec.encode rc.chainKey ++
      (BitCodec.encode rc.messageKeys ++ (BitCodec.encode rcs ++ tail))) := by
    simpa [encode_pk_len, Nat.add_assoc] using hsl_rc_p.right
  let S_mks := S + 257 + (BitCodec.encode rc.chainKey).length; have hsl_mks : SliceAt w C.m1 a C.hp S_mks _ := hsl_ck.right
  have hrc_len : (BitCodec.encode rc).length = 256 + (BitCodec.encode rc.chainKey).length + (BitCodec.encode rc.messageKeys).length := by
    rw [encode_receiverChain_eq, List.length_append, List.length_append, encode_pk_len]; pm_omega
  have hmks_pos : 1 ≤ (BitCodec.encode rc.messageKeys).length := by cases rc.messageKeys <;> simp [encode_list_nil, encode_list_cons]
  have hS_next : (S_mks + ((BitCodec.encode rc.messageKeys).length - 1)) + 1 = S + 1 + (BitCodec.encode rc).length := by dsimp only [S_mks]; pm_omega
  let armE2 : RIs := rdBitCode ++ mkEmitLoop (oC + 661) ++ ([.const u5 1, .bin .add xS xS u5] : RIs) ++ rdBitCode
  let armT2 : RIs := ([.const u1 0] : RIs) ++ stScr 3 u1 ++ rdBitCode
  have harmE2 : armE2.length = 354 := by simp only [armE2, List.length_append, List.length_cons, List.length_nil, rdBitCode_length, mkEmitLoop_length]
  have harmT2 : armT2.length = 13 := by simp only [armT2, List.length_append, List.length_cons, List.length_nil, stScr_length, rdBitCode_length]
  have hb' : BlockAt p oC (((ldScr 3 u2 ++ ([.const u4 1] : RIs)) ++ iteCode (.eq u2 u4) (chainHdrRecv (oC + 5)) (chainHdrSender (oC + 79)) (oC + 4)) ++
      (emitPack3Raw32Code 0x0a#8 0x21#8 0x05#8 (oC + 184) ++ ((skCkSetup (oC + 311) ++ skCkLoop (oC + 335)) ++
        ((ldScr 3 u2 ++ ([.const u4 1] : RIs)) ++ iteCode (.eq u2 u4) armE2 armT2 (oC + 651))))) := by
    unfold chainLoopBody at hb; simpa only [armE2, armT2, List.append_assoc] using hb
  det_split! hb' => [hbHdr, hbP3, hbSkCk, hbTail]
  let xs1 := xs ++ (0x3a#8 :: leb ((rcWireBody rc).length % 2 ^ 64))
  let xs2 := xs1 ++ ([0x0a#8, 0x21#8, 0x05#8] ++ rc.senderRatchetKey.bytes.toList)
  let xs3 := xs2 ++ rcCkWire rc.chainKey; let outMks := (rc.messageKeys.map fun mk => lenFld 0x22#8 (mkWireBody mk)).flatten
  have hxs3_out : xs3 ++ outMks = xs ++ lenFld 0x3a#8 (rcWireBody rc) := by
    have hbody : ([0x0a#8, 0x21#8, 0x05#8] ++ rc.senderRatchetKey.bytes.toList) ++ rcCkWire rc.chainKey ++ outMks = rcWireBody rc := by
      dsimp only [outMks]; unfold rcWireBody rcCkWire; cases rc.chainKey <;> rfl
    simp only [xs3, xs2, xs1, lenFld, ← hbody, List.cons_append, List.nil_append, List.append_assoc]
  have hlen_le : xs.length ≤ xs3.length := by dsimp only [xs3, xs2, xs1]; simp only [List.length_append]; pm_omega
  obtain ⟨rest_mks, hsl_mks_tag⟩ := slice_list_tag hsl_mks
  obtain ⟨rest_rcs, hsl_rcs_tag⟩ := slice_list_tag hsl_rcs
  refine detTAt_intro fun c0 ⟨hR, hs1, hs3, hs6, _, hxS⟩ => ?_
  refine recAt_scrIte_f_seq (lIte := 184) (tArm := 560) hbHdr hR hs3 (by decide) hw hfh (fun hbE c1 hR1 hm1 hr1 => ?_)
    (hl := by simp only [chainHdrRecv_length, chainHdrSender_length])
  esr_dstep_end chainHdrRecv_det (oC + 5) hbE C q S (rcWireBody rc).length xs hw hfh (fits_mono hsl_rc_rest.1 (by pm_omega)) (by pm_omega) hq0_eq => ⟨hR, hK1, hs6_1, hxS1⟩
  · exact mEq hm1 hs6
  · exact (hr1.at xS).trans hxS
  have hK1' := (KeepExcl.of_mem hm1).trans hK1
  esr_dstep emitPack3Raw32_det 0x0a#8 0x21#8 0x05#8 (oC + 184) hbP3 C a (S + 1) rc.senderRatchetKey.bytes.toList xs1 hw rc.senderRatchetKey.bytes.2 hsl_srk hfh => ⟨hR, hscr2, hxA2, hxS2⟩
  · exact (hK1'.slot 1).trans hs1
  esr_dstep skCkRecv_det (oC + 311) hbSkCk C a (S + 257) rc.chainKey _ xs2 hw hfh hsl_ck => ⟨hR, hK3, hs3_3, hxA3, hxS3⟩
  · exact (hscr2.slot 1).trans ((hK1'.slot 1).trans hs1)
  · exact (hscr2.slot 3).trans ((hK1'.slot 3).trans hs3)
  have hK3' : KeepExcl [2, 6] C.hp c0 _ := (hK1'.trR hscr2).trR hK3
  have hs1_3 := (hK3'.slot 1).trans hs1; have hs6_3 := (hK3.slot 6).trans ((hscr2.slot 6).trans hs6_1)
  refine recAt_scrIte_f hbTail hR hs3_3 (by decide) hw hfh (fun hbE c4 hR4 hm4 hr4 => ?_) (hL := by pm_omega)
  rw [harmE2]
  have hbE' : BlockAt p (oC + 652) (rdBitCode ++ (mkEmitLoop (oC + 661) ++ (([.const u5 1, .bin .add xS xS u5] : RIs) ++ rdBitCode))) := by
    simpa only [armE2, List.append_assoc] using hbE
  det_split! hbE' => [hbRB1, hbMk, hbInc, hbRB2]
  esr_dstep0 rec_rdBit_det (oC + 652) a S_mks hbRB1 C (!rc.messageKeys.isEmpty) rest_mks xs3 hw hfh hsl_mks_tag => ⟨hR, hm5, hK5, hu3_5, hu4_5⟩
  · exact (hr4.at xA).trans hxA3
  · exact (hr4.at xS).trans hxS3
  have hxs3_out_len : (xs3 ++ (rc.messageKeys.map fun mk => lenFld 0x22#8 (mkWireBody mk)).flatten).length =
      (xs ++ lenFld 0x3a#8 (rcWireBody rc)).length := congrArg List.length hxs3_out
  esr_dstep mkEmitLoop_det (oC + 661) hbMk C a (BitCodec.encode rcs ++ tail) hw hfh hB rc.messageKeys (q + 3) S_mks xs3 hmk_tbl (by pm_omega) hsl_mks => ⟨hR, hK6, hs1_6, hs6_6, hxA6, hxS6⟩
  · exact mEq (hm5.trans hm4) hs1_3
  · exact mEq (hm5.trans hm4) hs6_3
  · exact (keepAt hK5 xA).trans ((hr4.at xA).trans hxA3)
  · exact (keepAt hK5 xS).trans ((hr4.at xS).trans hxS3)
  · exact hu3_5.trans (bool_not_isEmpty_toNat rc.messageKeys)
  esr_dstep0 recAdvXS_det (oC + 995) 1 (S_mks + ((BitCodec.encode rc.messageKeys).length - 1)) hbInc C (xs3 ++ outMks) hw
    (by rw [hS_next]; exact fits_mono hsl_rcs.1 (by pm_omega)) => ⟨hR, hm7, hxS7, hr7⟩
  esr_dstep0_end rec_rdBit_det (oC + 997) a (S + 1 + (BitCodec.encode rc).length) hbRB2 C (!rcs.isEmpty) rest_rcs (xs3 ++ outMks) hw hfh hsl_rcs_tag => ⟨hR, hm8, hK8, hu3_8, hu4_8⟩
  · exact (hr7.at xA).trans hxA6
  · exact hxS7.trans hS_next
  have hKfin := ((hK3'.trMem (hm5.trans hm4)).trans hK6).trMem (hm8.trans hm7)
  exact ⟨hxs3_out ▸ hR, hKfin, mEq (hm8.trans hm7) hs1_6, (hKfin.slot 3).trans hs3, mEq (hm8.trans hm7) hs6_6,
    (keepAt hK8 xA).trans ((hr7.at xA).trans hxA6), (keepAt hK8 xS).trans (hxS7.trans hS_next),
    hu3_8.trans (bool_not_isEmpty_toNat rcs), hu4_8⟩

private theorem chainLoop_rcs_det (oL : Nat) (hb : BlockAt p oL (chainLoop oL)) (C : RecCtx) (a : Nat)
    (tail : List Bool) (hw : 64 ≤ w) (hfh : Fits w (C.hp + 108020)) (hB : C.hp + 108020 < B0) :
    ∀ (rcs : List ReceiverChain) (q S : Nat) (xs : List (BitVec 8)), RcTableAt C.m1 q S rcs → q + tblSize rcs ≤ C.hp →
      SliceAt w C.m1 a C.hp S (BitCodec.encode rcs ++ tail) →
      let outRcs := (rcs.map fun rc => lenFld 0x3a#8 (rcWireBody rc)).flatten
      EDet oL 1022
        (fun c => RSt w C xs c ∧ c.data.mem (C.hp + 1) = a ∧ c.data.mem (C.hp + 3) = 0 ∧
          c.data.mem (C.hp + 6) = q ∧ c.data.regs xA = a ∧ c.data.regs xS = S ∧
          c.data.regs u3 = (if rcs.isEmpty then 0 else 1) ∧ c.data.regs u4 = 0)
        (fun c c' => RSt w C (xs ++ outRcs) c' ∧ KeepExcl [2, 6] C.hp c c' ∧ c'.data.mem (C.hp + 1) = a ∧
          c'.data.mem (C.hp + 3) = 0 ∧ c'.data.regs xA = a ∧
          c'.data.regs xS = S + ((BitCodec.encode rcs).length - 1))
        (38 * ((recCapBytes - xs.length) - (recCapBytes - (xs ++ outRcs).length)) + 775 * rcsIoSum rcs + 1)
  | [], q, S, xs, _, _, _ => by
    obtain ⟨hbr, _, _⟩ := loopParts 1020 hb; refine detTAt_intro fun c0 ⟨hR, hs1, hs3, _, hxA, hxS, hu3, hu4⟩ => ?_
    exact detTAt_loop_done hbr (by simp [condHolds, hu3, hu4])
      ⟨by simpa using recOutSt_goto _ hR, .refl, hs1, hs3, hxA, by simpa [encode_list_nil] using hxS⟩ rfl (by simp [rcsIoSum])
  | rc :: rcs, q, S, xs, ⟨hq0_eq, _, _, hmk_tbl, hrc_rest⟩, hq_le, hsl => by
    obtain ⟨hbr, hbB, hj⟩ := loopParts 1020 hb; simp only [tblSize] at hq_le
    let out1 := lenFld 0x3a#8 (rcWireBody rc); let outRest := (rcs.map fun r => lenFld 0x3a#8 (rcWireBody r)).flatten
    let q_next := q + 3 + 2 * rc.messageKeys.length; let S_next := S + 1 + (BitCodec.encode rc).length
    have hsl_rest : SliceAt w C.m1 a C.hp S_next (BitCodec.encode rcs ++ tail) := by
      rw [encode_list_cons, List.append_assoc, List.append_assoc] at hsl
      exact (by simpa [List.length_singleton] using hsl.right : SliceAt w C.m1 a C.hp (S + 1) (BitCodec.encode rc ++ (BitCodec.encode rcs ++ tail))).right
    have henc_pos : 1 ≤ (BitCodec.encode rcs).length := by cases rcs <;> simp [encode_list_nil, encode_list_cons]
    have hfl : (xs ++ out1) ++ outRest = xs ++ ((rc :: rcs).map fun r => lenFld 0x3a#8 (rcWireBody r)).flatten := by
      simp [out1, outRest, List.append_assoc]
    have hrem : recCapBytes - ((xs ++ out1) ++ outRest).length ≤ recCapBytes - (xs ++ out1).length ∧
        recCapBytes - (xs ++ out1).length ≤ recCapBytes - xs.length := by simp only [List.length_append]; pm_omega
    have hmks_io := two_mul_mks_le_io rc.messageKeys; have hout1 := lenFld_length 0x3a#8 (rcWireBody rc)
    have houtR : outRest.length = (rcs.map (List.length ∘ fun r => lenFld 0x3a#8 (rcWireBody r))).sum := by
      simp [outRest, List.length_flatten]
    have hsub38 : 38 * ((recCapBytes - xs.length) - (recCapBytes - (xs ++ out1).length)) +
        38 * ((recCapBytes - (xs ++ out1).length) - (recCapBytes - ((xs ++ out1) ++ outRest).length)) =
        38 * ((recCapBytes - xs.length) - (recCapBytes - (xs ++ ((rc :: rcs).map fun r => lenFld 0x3a#8 (rcWireBody r)).flatten).length)) := by
      rw [← hfl, ← Nat.mul_add, Nat.sub_add_sub_cancel hrem.2 hrem.1]
    refine detTAt_intro fun c0 ⟨hR, hs1, hs3, hs6, hxA, hxS, hu3, hu4⟩ => ?_
    refine detTAt_loop_step (tB := 38 * ((recCapBytes - xs.length) - (recCapBytes - (xs ++ out1).length)) + 1550 * rc.messageKeys.length + 5450)
      hbr hj (by simp [condHolds, hu3, hu4]) ?_ rfl
      (by rw [← hfl]; generalize recCapBytes - xs.length = a0 at hrem ⊢; generalize recCapBytes - (xs ++ out1).length = a1 at hrem ⊢; generalize recCapBytes - ((xs ++ out1) ++ outRest).length = a2 at hrem ⊢; simp only [rcsIoSum]; pm_omega)
    esr_dstep_end chainLoopBody_recv_det (oL + 1) hbB C a q S rc rcs tail xs hw hfh (by pm_omega) hq0_eq hmk_tbl hsl => ⟨hR, hK1, hs1', hs3', hs6', hxA', hxS', hu3', hu4'⟩
    refine detTAt_mono (T := 38 * ((recCapBytes - (xs ++ out1).length) - (recCapBytes - ((xs ++ out1) ++ outRest).length)) + 775 * rcsIoSum rcs + 1)
      ?_ (fun _ h => h) rfl (by simp only [rcsIoSum] at *; pm_omega) le_rfl
    exact sTBe (chainLoop_rcs_det oL hb C a tail hw hfh hB rcs q_next S_next (xs ++ out1) hrc_rest (by pm_omega) hsl_rest)
      ⟨recOutSt_goto _ hR, hs1', hs3', hs6', hxA', hxS', hu3', hu4'⟩
      (fun _ ⟨hR, hK2, hs1'', hs3'', hxA'', hxS''⟩ => ⟨hfl ▸ hR, hK1.trans hK2, hs1'', hs3'', hxA'',
        by dsimp only [S_next] at hxS''; rw [encode_list_cons, List.length_append, List.length_append, List.length_singleton]; pm_omega⟩) rfl rfl le_rfl

private theorem chainLoopBody_sender_det (oC : Nat) (hb : BlockAt p oC (chainLoopBody oC)) (C : RecCtx) (a q S0 : Nat)
    (sc : SenderChain) (rcs : List ReceiverChain) (tail : List Bool) (xs : List (BitVec 8)) (hw : 64 ≤ w)
    (hfh : Fits w (C.hp + 108020)) (hsl : SliceAt w C.m1 a C.hp S0 (BitCodec.encode sc ++ (BitCodec.encode rcs ++ tail)))
    (hB : C.hp + 108020 < B0 := by pm_omega) :
    EDet oC 1020
      (fun c => RSt w C xs c ∧ c.data.mem (C.hp + 1) = a ∧ c.data.mem (C.hp + 3) = 1 ∧
        c.data.mem (C.hp + 6) = q ∧ c.data.regs xA = a ∧ c.data.regs xS = S0)
      (fun c c' => RSt w C (xs ++ scWireOut (some sc)) c' ∧ KeepExcl [2, 3, 6] C.hp c c' ∧
        c'.data.mem (C.hp + 1) = a ∧ c'.data.mem (C.hp + 3) = 0 ∧ c'.data.mem (C.hp + 6) = q ∧
        c'.data.regs xA = a ∧ c'.data.regs xS = S0 + (BitCodec.encode sc).length ∧
        c'.data.regs u3 = (if rcs.isEmpty then 0 else 1) ∧ c'.data.regs u4 = 0) 7320 := by
  have hsc_len : (BitCodec.encode sc).length = 800 := by
    rw [encode_senderChain_eq, List.length_append, List.length_append, List.length_append, encode_pk_len, encode_privKey_len, encode_bv_length, encode_bv_length]
  have hsl_rcs : SliceAt w C.m1 a C.hp (S0 + 800) (BitCodec.encode rcs ++ tail) := by simpa [hsc_len] using hsl.right
  have hsl_sc_p : SliceAt w C.m1 a C.hp S0 (BitCodec.encode sc.ratchetKey.publicKey ++
      (BitCodec.encode sc.ratchetKey.privateKey ++ (BitCodec.encode sc.chainKey ++ (BitCodec.encode rcs ++ tail)))) := by
    rw [encode_senderChain_eq, ← encode_chainKey_eq, List.append_assoc, List.append_assoc] at hsl; exact hsl
  have hsl_pk : SliceAt w C.m1 a C.hp S0 (sc.ratchetKey.publicKey.bytes.toList.flatMap BitCodec.encode) := by
    simpa only [encode_pk_eq] using hsl_sc_p.left
  have hsl_sk_ck : SliceAt w C.m1 a C.hp (S0 + 256) (BitCodec.encode sc.ratchetKey.privateKey ++
      (BitCodec.encode sc.chainKey ++ (BitCodec.encode rcs ++ tail))) := by simpa [encode_pk_len] using hsl_sc_p.right
  let armE2 : RIs := rdBitCode ++ mkEmitLoop (oC + 661) ++ ([.const u5 1, .bin .add xS xS u5] : RIs) ++ rdBitCode
  let armT2 : RIs := (([.const u1 0] : RIs) ++ stScr 3 u1) ++ rdBitCode
  have harmE2 : armE2.length = 354 := by simp only [armE2, List.length_append, List.length_cons, List.length_nil, rdBitCode_length, mkEmitLoop_length]
  have harmT2 : armT2.length = 13 := by simp only [armT2, List.length_append, List.length_cons, List.length_nil, stScr_length, rdBitCode_length]
  have hb' : BlockAt p oC (((ldScr 3 u2 ++ ([.const u4 1] : RIs)) ++ iteCode (.eq u2 u4) (chainHdrRecv (oC + 5)) (chainHdrSender (oC + 79)) (oC + 4)) ++
      (emitPack3Raw32Code 0x0a#8 0x21#8 0x05#8 (oC + 184) ++ (skCkSetup (oC + 311) ++ (skCkLoop (oC + 335) ++
        ((ldScr 3 u2 ++ ([.const u4 1] : RIs)) ++ iteCode (.eq u2 u4) armE2 armT2 (oC + 651)))))) := by
    unfold chainLoopBody at hb; simpa only [armE2, armT2, List.append_assoc] using hb
  det_split! hb' => [hbHdr, hbP3, hbSet, hbSkCk, hbTail]
  let xs1 := xs ++ [0x32#8, BitVec.ofNat 8 (105 + u32FldLen sc.chainKey.index.toNat)]
  let xs2 := xs1 ++ ([0x0a#8, 0x21#8, 0x05#8] ++ sc.ratchetKey.publicKey.bytes.toList)
  let outSkCk := ([0x12#8, 0x20#8] ++ sc.ratchetKey.privateKey.bytes.toList) ++
    ([0x1a#8, BitVec.ofNat 8 (34 + u32FldLen sc.chainKey.index.toNat)] ++ u32Fld 0x08#8 sc.chainKey.index.toNat ++
      ([0x12#8, 0x20#8] ++ keyToBytes32 sc.chainKey.key))
  have hxs3 : xs2 ++ outSkCk = xs ++ scWireOut (some sc) := by
    simp only [xs2, xs1, outSkCk, scWireOut, List.cons_append, List.nil_append, List.append_assoc]
  obtain ⟨rest_rcs, hsl_rcs_tag⟩ := slice_list_tag hsl_rcs
  refine detTAt_intro fun c0 ⟨hR, hs1, hs3, hs6, hxA, hxS⟩ => ?_
  refine recAt_scrIte_t_seq (lIte := 184) (tArm := 220) hbHdr hR hs3 hw hfh (fun hbT c1 hR1 hm1 hr1 => ?_)
    (hl := by simp only [chainHdrRecv_length, chainHdrSender_length])
  esr_dstep_end chainHdrSender_det (oC + 79) hbT C a S0 sc _ xs hw hsl hfh => ⟨hR, hscr1, hxS1⟩
  · exact (hr1.at xA).trans hxA
  · exact (hr1.at xS).trans hxS
  have hscr1' := (KeepExcl.of_mem hm1).trans hscr1
  esr_dstep emitPack3Raw32_det 0x0a#8 0x21#8 0x05#8 (oC + 184) hbP3 C a S0 sc.ratchetKey.publicKey.bytes.toList xs1 hw sc.ratchetKey.publicKey.bytes.2 hsl_pk hfh => ⟨hR, hscr2, hxA2, hxS2⟩
  · exact (hscr1'.slot 1).trans hs1
  have hscr2' := hscr1'.trans hscr2
  esr_dstep skCkSetup_det (oC + 311) hbSet C a (S0 + 256) 1 0 0 xs2 hw hfh (.inl ⟨rfl, rfl, rfl⟩) => ⟨hR, hK3, hs2_3, hs3_3, hxA3, hxS3, hu1_3, hu4_3⟩
  · exact (hscr2'.slot 3).trans hs3
  have hK3' : KeepExcl [2] C.hp c0 _ := hscr2'.mono.trans hK3
  esr_dstep skCkLoop_sk_ck (oC + 335) hbSkCk C a (S0 + 256) sc.ratchetKey.privateKey sc.chainKey _ xs2 hw hsl_sk_ck hfh => ⟨hR, hK4, hxA4, hxS4⟩
  · exact (hK3'.slot 1).trans hs1
  have hK4' := hK3'.trans hK4
  refine recAt_scrIte_t hbTail hR ((hK4'.slot 3).trans hs3) hw hfh (fun hbT c5 hR5 hm5 hr5 => ?_) (hL := by pm_omega)
  have hbT' : BlockAt p (oC + 1007) ((([.const u1 0] : RIs) ++ stScr 3 u1) ++ rdBitCode) := by
    simpa only [armT2, harmE2, Nat.add_assoc] using hbT
  det_split! hbT' => [hbZ, hbRB]
  esr_dstep recConstStScr_det (oC + 1007) 3 u1 0 hbZ C (xs2 ++ outSkCk) hw hfh => ⟨hR, hm6, _, hr6⟩
  esr_dstep0_end rec_rdBit_det (oC + 1011) a (S0 + 800) hbRB C (!rcs.isEmpty) rest_rcs (xs2 ++ outSkCk) hw hfh hsl_rcs_tag => ⟨hR, hm7, hK7, hu3_7, hu4_7⟩
  · exact (hr6.at xA).trans ((hr5.at xA).trans hxA4)
  · exact (hr6.at xS).trans ((hr5.at xS).trans (hxS4.trans (by pm_omega)))
  have hKfin : KeepExcl [2, 3, 6] C.hp c0 _ := (((hK4'.mono).trMem hm5).trUpd hm6).trMem hm7
  exact ⟨hxs3 ▸ hR, hKfin, (hKfin.slot 1).trans hs1, mEq hm7 (by rw [hm6, Function.update_self]),
    mEq hm7 (by rw [hm6, Function.update_of_ne (by pm_omega)]; exact mEq hm5 ((hK4'.slot 6).trans hs6)),
    (keepAt hK7 xA).trans ((hr6.at xA).trans ((hr5.at xA).trans hxA4)),
    (keepAt hK7 xS).trans ((hr6.at xS).trans ((hr5.at xS).trans (by rw [hsc_len]; pm_omega))),
    hu3_7.trans (bool_not_isEmpty_toNat rcs), hu4_7⟩

private theorem segB23_det' (o : Nat) (hb : BlockAt p o (segB23Code o)) (C : RecCtx) (a q S_sc : Nat)
    (scOpt : Option SenderChain) (rcs : List ReceiverChain) (tail : List Bool) (xs : List (BitVec 8))
    (hw : 64 ≤ w) (hfh : Fits w (C.hp + 108020)) (hq_le : q + tblSize rcs ≤ C.hp)
    (hrc_tbl : RcTableAt C.m1 q (S_sc + (BitCodec.encode scOpt).length) rcs)
    (hsl : SliceAt w C.m1 a C.hp S_sc (BitCodec.encode scOpt ++ (BitCodec.encode rcs ++ tail)))
    (hB : C.hp + 108020 < B0 := by pm_omega) :
    let outB23 := scWireOut scOpt ++ (rcs.map fun rc => lenFld 0x3a#8 (rcWireBody rc)).flatten
    let S_pend := S_sc + (BitCodec.encode scOpt).length + (BitCodec.encode rcs).length
    EDet o 1056
      (fun c => RSt w C xs c ∧ c.data.mem (C.hp + 1) = a ∧ c.data.mem (C.hp + 6) = q ∧ c.data.regs xA = a ∧ c.data.regs xS = S_sc)
      (fun c c' => RSt w C (xs ++ outB23) c' ∧ KeepExcl [2, 3, 6] C.hp c c' ∧ c'.data.regs xA = a ∧ c'.data.regs xS = S_pend)
      (38 * ((recCapBytes - xs.length) - (recCapBytes - (xs ++ outB23).length)) + 775 * rcsIoSum rcs + 7350) := by
  let S_rcs := S_sc + (BitCodec.encode scOpt).length; have hsl_rcs := hsl.right; have hsl_pend := hsl_rcs.right
  have hrcs_pos : 1 ≤ (BitCodec.encode rcs).length := by cases rcs <;> simp [encode_list_nil, encode_list_cons]
  let armE0 : RIs := ([.const u1 1] : RIs) ++ stScr 3 u1 ++ ([.const u3 1, .const u4 0] : RIs)
  let armT0 : RIs := (([.const u1 0] : RIs) ++ stScr 3 u1) ++ rdBitCode
  have harmE0 : armE0.length = 6 := by simp only [armE0, List.length_append, List.length_cons, List.length_nil, stScr_length]
  have harmT0 : armT0.length = 13 := by simp only [armT0, List.length_append, List.length_cons, List.length_nil, stScr_length, rdBitCode_length]
  have hb' : BlockAt p o (rdBitCode ++ (([.const u5 1, .bin .add xS xS u5] : RIs) ++
      (iteCode (.eq u3 u4) armE0 armT0 (o + 11) ++ (chainLoop (o + 32) ++ ([.const u5 1, .bin .add xS xS u5] : RIs))))) := by
    unfold segB23Code at hb; simpa only [armE0, armT0, List.append_assoc] using hb
  det_split! hb' => [hbRB0, hbInc0, hbI0, hbLoop, hbEnd]
  let bTag := scOpt.isSome; let outRcs := (rcs.map fun rc => lenFld 0x3a#8 (rcWireBody rc)).flatten
  have hsl_tag : SliceAt w C.m1 a C.hp S_sc ([bTag] ++
      ((match scOpt with | none => [] | some sc => BitCodec.encode sc) ++ (BitCodec.encode rcs ++ tail))) := by
    dsimp only [bTag]; cases scOpt with
    | none => simpa [encode_opt_none] using hsl
    | some sc => simpa [encode_opt_some, List.append_assoc] using hsl
  refine detTAt_intro fun c0 ⟨hR, hs1, hs6, hxA, hxS⟩ => ?_
  esr_dstep0 rec_rdBit_det o a S_sc hbRB0 C bTag _ xs hw hfh hsl_tag => ⟨hR, hm1, hK1, hu3_1, hu4_1⟩
  esr_dstep0 recAdvXS_det (o + 9) 1 S_sc hbInc0 C xs hw (fits_mono hsl_tag.1 (by simp)) | c2 => ⟨hR, hm2, hxS2, hr2⟩
  · exact (keepAt hK1 xS).trans hxS
  have hxA2 := (hr2.at xA).trans ((keepAt hK1 xA).trans hxA)
  have hu3_2 := (hr2.at u3).trans hu3_1; have hu4_2 := (hr2.at u4).trans hu4_1; have hm12 := hm2.trans hm1
  cases hsc : scOpt with
  | none =>
    have hS_rcs : S_rcs = S_sc + 1 := by simp [S_rcs, hsc, encode_opt_none]
    obtain ⟨rest_rcs, hsl_rcs_tag⟩ := slice_list_tag hsl_rcs
    refine detTAt_ite_true_seq (lIte := 21) (tT := 13) hbI0 (by simp [condHolds, hu3_2, hu4_2, bTag, hsc]) (fun hbT => ?_)
      (by pm_omega) (by simp only [harmE0, harmT0]) (by pm_omega) (by pm_omega)
    have hbT' : BlockAt p (o + 19) ((([.const u1 0] : RIs) ++ stScr 3 u1) ++ rdBitCode) := by
      simpa only [armT0, harmE0, Nat.add_assoc] using hbT
    det_split! hbT' => [hbZ, hbRB]
    esr_dstep recConstStScr_det (o + 19) 3 u1 0 hbZ C xs hw hfh => ⟨hR, hm3, _, hr3⟩
    esr_dstep0_end rec_rdBit_det (o + 23) a S_rcs hbRB C (!rcs.isEmpty) rest_rcs xs hw hfh hsl_rcs_tag => ⟨hR, hm4, hK4, hu3_4, hu4_4⟩
    · exact (hr3.at xA).trans hxA2
    · exact (hr3.at xS).trans (hxS2.trans hS_rcs.symm)
    simp only [scWireOut, List.nil_append]
    esr_dstep chainLoop_rcs_det (o + 32) hbLoop C a tail hw hfh hB rcs q S_rcs xs hrc_tbl hq_le hsl_rcs => ⟨hR, hK5, _, _, hxA5, hxS5⟩
    · exact mEq hm4 (by rw [hm3, Function.update_of_ne (by pm_omega)]; exact mEq hm12 hs1)
    · exact mEq hm4 (by rw [hm3, Function.update_self])
    · exact mEq hm4 (by rw [hm3, Function.update_of_ne (by pm_omega)]; exact mEq hm12 hs6)
    · exact (keepAt hK4 xA).trans ((hr3.at xA).trans hxA2)
    · exact (keepAt hK4 xS).trans ((hr3.at xS).trans (hxS2.trans hS_rcs.symm))
    · exact hu3_4.trans (bool_not_isEmpty_toNat rcs)
    esr_dstep0_end recAdvXS_det (o + 1054) 1 (S_rcs + ((BitCodec.encode rcs).length - 1)) hbEnd C (xs ++ outRcs) hw
      (by rw [show S_rcs + ((BitCodec.encode rcs).length - 1) + 1 = S_rcs + (BitCodec.encode rcs).length by pm_omega]; exact fits_mono hsl_pend.1 (by pm_omega)) => ⟨hR, hm6, hxS6, hr6⟩
    exact ⟨hR, ((((KeepExcl.of_mem hm12).trUpd hm3).trMem hm4).trR hK5).trMem hm6, (hr6.at xA).trans hxA5,
      by dsimp only [S_rcs] at hxS6; rw [hsc] at hxS6; pm_omega⟩
  | some sc =>
    have hsl_sc : SliceAt w C.m1 a C.hp (S_sc + 1) (BitCodec.encode sc ++ (BitCodec.encode rcs ++ tail)) := by
      rw [hsc, encode_opt_some, List.append_assoc] at hsl; simpa [List.length_singleton] using hsl.right
    have hS_rcs : S_sc + 1 + (BitCodec.encode sc).length = S_rcs := by
      simp only [S_rcs, hsc, encode_opt_some, List.length_append, List.length_singleton]; pm_omega
    let xsSc := xs ++ scWireOut (some sc)
    have hxsSc_eq : xsSc.length = xs.length + (scWireOut (some sc)).length := List.length_append
    have hfl : xsSc ++ outRcs = xs ++ (scWireOut (some sc) ++ outRcs) := by simp [xsSc, List.append_assoc]
    refine detTAt_ite_false_seq (lIte := 21) (tE := 6) hbI0 (by simp [condHolds, hu3_2, hu4_2, bTag, hsc]) (fun hbE => ?_)
      (by pm_omega) (by simp only [harmE0, harmT0]) (by pm_omega) (by pm_omega)
    pm_csym_step 6 hbE [armE0, stScr] [hR.1.2.2.1] => c3 hqE hrE hmE
    have hm3 : c3.data.mem = Function.update c2.data.mem (C.hp + 3) 1 := by rw [hmE]; csym_eval [hR.1.2.2.1]
    have hR3 := recOutSt_csym_upd1 (recOutSt_goto _ hR) hqE hrE hm3
    have hu3_3 : c3.data.regs u3 = 1 := by csym_reg hrE []
    have hu4_3 : c3.data.regs u4 = 0 := by csym_reg hrE []
    have hxA3 : c3.data.regs xA = a := (csym_reg_keep hrE xA).trans hxA2
    have hxS3 : c3.data.regs xS = S_sc + 1 := (csym_reg_keep hrE xS).trans hxS2
    refine detTAt_done ?_; obtain ⟨hbrL, hbBL, hjL⟩ := loopParts 1020 hbLoop
    refine detTAt_reidx (o' := o + 32) ?_ (by pm_omega) rfl le_rfl
    refine detTAt_seq (la := 1022) (tA := 38 * ((recCapBytes - xs.length) -
        (recCapBytes - (xs.length + ((scWireOut (some sc)).length + (rcs.map fun rc => lenFld 0x3a#8 (rcWireBody rc)).flatten.length)))) +
        775 * rcsIoSum rcs + 7325) ?_ (by pm_omega) (by simp only [List.length_append]; pm_omega)
    refine detTAt_loop_step (tB := 7320) hbrL hjL (by simp [condHolds, hu3_3, hu4_3]) ?_ rfl (by pm_omega)
    esr_dstep_end chainLoopBody_sender_det (o + 33) hbBL C a q (S_sc + 1) sc rcs tail xs hw hfh hsl_sc => ⟨hR, hK4, hs1_4, hs3_4, hs6_4, hxA4, hxS4, hu3_4, hu4_4⟩
    · rw [hm3, Function.update_of_ne (by pm_omega), hm12]; exact hs1
    · rw [hm3, Function.update_self]
    · rw [hm3, Function.update_of_ne (by pm_omega), hm12]; exact hs6
    esr_dstep_end chainLoop_rcs_det (o + 32) hbLoop C a tail hw hfh hB rcs q S_rcs xsSc hrc_tbl hq_le hsl_rcs => ⟨hR, hK5, _, _, hxA5, hxS5⟩
    · exact hxS4.trans hS_rcs
    esr_dstep0_end recAdvXS_det (o + 1054) 1 (S_rcs + ((BitCodec.encode rcs).length - 1)) hbEnd C (xsSc ++ outRcs) hw
      (by rw [show S_rcs + ((BitCodec.encode rcs).length - 1) + 1 = S_rcs + (BitCodec.encode rcs).length by pm_omega]; exact fits_mono hsl_pend.1 (by pm_omega)) => ⟨hR, hm6, hxS6, hr6⟩
    exact ⟨by simpa only [xsSc, List.append_assoc] using hR, ((((KeepExcl.of_mem hm12).trUpd hm3).trans hK4).trR hK5).trMem hm6,
      (hr6.at xA).trans hxA5, by dsimp only [S_rcs] at hxS6; rw [hsc] at hxS6; pm_omega⟩

private theorem pendLenAlice_det (oL : Nat) (hb : BlockAt p oL (pendLenAlice oL)) (C : RecCtx)
    (spkU : Nat) (opkOpt : Option Nat) (xs : List (BitVec 8))
    (hw : 64 ≤ w) (hfh : Fits w (C.hp + 108020)) (hspk : spkU < 2 ^ 32) (hopk : ∀ u, opkOpt = some u → u < 2 ^ 32)
    (hB : C.hp + 15 < B0 := by pm_omega) :
    EDet oL 53
      (fun c => RSt w C xs c ∧ c.data.mem (C.hp + 11) = spkU ∧
        c.data.mem (C.hp + 12) = (if opkOpt.isSome then 1 else 0) ∧ c.data.mem (C.hp + 13) = opkOpt.getD 0)
      (fun c c' => RSt w C xs c' ∧ c'.data.mem = c.data.mem ∧ c'.data.regs u3 = opkWireLen opkOpt + i32FldLen spkU) 185 := by
  let armOpk : RIs := ldScr 13 xA ++ lebLenCode (oL + 8) ++ ([.const u4 1, .bin .add xF u3 u4] : RIs)
  have harmOpk : armOpk.length = 15 := by simp only [armOpk, List.length_append, List.length_cons, List.length_nil, ldScr_length, lebLenCode_length]
  have hb' : BlockAt p oL (((ldScr 12 u2 ++ ([.const u4 0] : RIs)) ++ iteCode (.eq u2 u4) armOpk [.const xF 0] (oL + 4)) ++
      (ldScr 11 xA ++ (i32FldLenCode (oL + 25) ++ ([.bin .add u3 xF u3] : RIs)))) := by
    unfold pendLenAlice at hb; simpa only [armOpk, List.append_assoc] using hb
  det_split! hb' => [hbOpk, hbLd11, hbI32, hbAdd]
  have hopk_le : opkWireLen opkOpt ≤ 6 := by
    cases ho : opkOpt with | none => simp [opkWireLen] | some u => simp only [opkWireLen]; have := lebLen_u32 (hopk u ho); pm_omega
  have hspk_le := i32FldLen_le_11 hspk
  have hOpk : EDet oL 22
      (fun c => RSt w C xs c ∧ c.data.mem (C.hp + 12) = (if opkOpt.isSome then 1 else 0) ∧ c.data.mem (C.hp + 13) = opkOpt.getD 0)
      (fun c c' => RSt w C xs c' ∧ c'.data.mem = c.data.mem ∧ c'.data.regs xF = opkWireLen opkOpt) 80 := by
    refine detTAt_intro fun c0 ⟨hR, hs12, hs13⟩ => ?_
    cases ho : opkOpt with
    | none =>
      refine recAt_scrIte_t hbOpk hR (by simpa [ho] using hs12) hw hfh (fun hbT c1 hR1 hm1 _ => ?_) (hL := by simp [harmOpk])
      rw [harmOpk] at hbT ⊢
      esr_dstep0_end recConst_det (oL + 21) xF 0 hbT C xs hw => ⟨hR, hm2, hxF2, _⟩
      exact ⟨hR, hm2.trans hm1, by simpa [ho, opkWireLen] using hxF2⟩
    | some u =>
      have hu32 := hopk u ho; have hleb5 := lebLen_u32 hu32
      refine recAt_scrIte_f hbOpk hR (by simpa [ho] using hs12) (by decide) hw hfh (fun hbE c1 hR1 hm1 _ => ?_) (hL := by simp [harmOpk])
      rw [harmOpk]; det_split hbE [armOpk] => [hbL13, hbLeb, hbIncF]
      esr_dstep0 recLdScr_det (oL + 5) 13 xA hbL13 C xs hw hfh => ⟨hR, hm2, hxA2, _⟩
      esr_dstep rec_lebLen_det (oL + 8) hbLeb C u xs hw (lt_trans hu32 (by norm_num)) | c3 => ⟨hR, hm3, hu3, _⟩
      · exact hxA2.trans (mEq hm1 (by simpa [ho] using hs13))
      pm_csym_end_ns hbIncF [hu3] => c4 hqInc hrInc hmInc
      exact ⟨recOutSt_goto _ (recOutSt_csym hR hqInc hrInc hmInc), hmInc.trans (hm3.trans (hm2.trans hm1)),
        by change c4.data.regs xF = opkWireLen (some u); csym_reg hrInc [opkWireLen, hu3]; pm_omega⟩
  refine detTAt_intro fun c0 ⟨hR, hs11, hs12, hs13⟩ => ?_
  refine sTB hOpk ⟨hR, hs12, hs13⟩ (fun c1 ⟨hR1, hm1, hxF1⟩ => ?_) rfl (by pm_omega) (by pm_omega)
  esr_dstep0 recLdScr_det (oL + 22) 11 xA hbLd11 C xs hw hfh => ⟨hR, hm2, hxA2, hr2⟩
  esr_dstep rec_i32FldLen_det (oL + 25) hbI32 C spkU xs hw hspk => ⟨hR, hm3, hu3, hr3⟩
  · exact hxA2.trans (mEq hm1 hs11)
  have hxF3 := (hr3 xF (by decide) (by decide)).trans ((hr2.at xF).trans hxF1)
  pm_csym_end_ns hbAdd [hxF3, hu3] => cAdd hqAdd hrAdd hmAdd
  exact ⟨recOutSt_csym hR hqAdd hrAdd hmAdd, hmAdd.trans (hm3.trans (hm2.trans hm1)), by csym_reg hrAdd [hxF3, hu3]⟩

private theorem pendPreArm_det (oP : Nat) (hb : BlockAt p oP (pendPreArm oP)) (C : RecCtx)
    (spkU : Nat) (opkOpt : Option Nat) (xs : List (BitVec 8))
    (hw : 64 ≤ w) (hfh : Fits w (C.hp + 108020)) (hspk : spkU < 2 ^ 32) (hopk : ∀ u, opkOpt = some u → u < 2 ^ 32)
    (hB : C.hp + 108020 < B0 := by pm_omega) :
    let mode := if C.isB then 1 else 2
    let opkB : List (BitVec 8) := if C.isB then [] else opkWireOut opkOpt
    let spkB : List (BitVec 8) := if C.isB then [] else i32Fld 0x18#8 spkU
    let outPre := [0x4a#8, BitVec.ofNat 8 (35 + opkB.length + spkB.length)] ++ opkB
    EDet oP 180
      (fun c => RSt w C xs c ∧ c.data.mem (C.hp + 8) = mode ∧ c.data.mem (C.hp + 11) = spkU ∧
        c.data.mem (C.hp + 12) = (if opkOpt.isSome then 1 else 0) ∧ c.data.mem (C.hp + 13) = opkOpt.getD 0)
      (fun c c' => RSt w C (xs ++ outPre) c' ∧ KeepExcl [] C.hp c c') 620 := by
  let mode := if C.isB then 1 else 2
  let opkB : List (BitVec 8) := if C.isB then [] else opkWireOut opkOpt
  let spkB : List (BitVec 8) := if C.isB then [] else i32Fld 0x18#8 spkU
  let midChk : RIs := ldScr 8 u1 ++ ldScr 12 u2 ++ ([.const u4 1, .bin .sub u1 u1 u4, .bin .mul u2 u1 u2, .const u4 0] : RIs)
  let armEmitOpk : RIs := ldScr 13 xA ++ emitCTagVar 0x08#8 (oP + 126)
  have harmEmitOpk : armEmitOpk.length = 56 := by simp only [armEmitOpk, List.length_append, ldScr_length, emitCTagVar_length]
  have hb' : BlockAt p oP (((ldScr 8 u2 ++ ([.const u4 2] : RIs)) ++ iteCode (.eq u2 u4) [.const u3 0] (pendLenAlice (oP + 7)) (oP + 4)) ++
      (emitCTagDynLen 0x4a#8 35 (oP + 60) ++ (midChk ++ iteCode (.eq u2 u4) armEmitOpk [] (oP + 122)))) := by
    unfold pendPreArm at hb; simpa only [midChk, armEmitOpk, List.append_assoc] using hb
  det_split! hb' => [hbLen, hbDyn, hbMid, hbI2]
  have hopkB_le : opkB.length ≤ 6 := by
    dsimp only [opkB]; cases C.isB; · simp only [Bool.false_eq_true, ↓reduceIte, opkWireOut_length]; cases ho : opkOpt with | none => simp [opkWireLen] | some u => simp only [opkWireLen]; have := lebLen_u32 (hopk u ho); pm_omega
    · simp
  have hspkB_le : spkB.length ≤ 11 := by
    dsimp only [spkB]; cases C.isB with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, i32Fld_length]; exact i32FldLen_le_11 hspk
    | true => simp
  let xs1 := xs ++ [0x4a#8, BitVec.ofNat 8 (35 + opkB.length + spkB.length)]
  have hLenDet : EDet oP 60
      (fun c => RSt w C xs c ∧ c.data.mem (C.hp + 8) = mode ∧ c.data.mem (C.hp + 11) = spkU ∧
        c.data.mem (C.hp + 12) = (if opkOpt.isSome then 1 else 0) ∧ c.data.mem (C.hp + 13) = opkOpt.getD 0)
      (fun c c' => RSt w C xs c' ∧ c'.data.mem = c.data.mem ∧ c'.data.regs u3 = opkB.length + spkB.length) 195 := by
    refine detTAt_intro fun c0 ⟨hR, hs8, hs11, hs12, hs13⟩ => ?_
    cases hIsB : C.isB with
    | true =>
      refine recAt_scrIte_f hbLen hR (by simpa [mode, hIsB] using hs8) (by decide) hw hfh (fun hbE c1 hR1 hm1 _ => ?_)
        (hL := by simp only [List.length_cons, List.length_nil, pendLenAlice_length])
      esr_dstep0_end recConst_det (oP + 5) u3 0 hbE C xs hw => ⟨hR, hm2, hu3, _⟩
      exact ⟨recOutSt_goto _ hR, hm2.trans hm1, by simpa [opkB, spkB, hIsB] using hu3⟩
    | false =>
      refine recAt_scrIte_t hbLen hR (by simpa [mode, hIsB] using hs8) hw hfh (fun hbT c1 hR1 hm1 _ => ?_)
        (hL := by simp only [List.length_cons, List.length_nil, pendLenAlice_length])
      esr_dstep_end pendLenAlice_det (oP + 7) hbT C spkU opkOpt xs hw hfh hspk hopk => ⟨hR, hm2, hu3⟩
      · exact mEq hm1 hs11
      · exact mEq hm1 hs12
      · exact mEq hm1 hs13
      exact ⟨hR, hm2.trans hm1, by simpa [opkB, spkB, hIsB, opkWireOut_length, i32Fld_length] using hu3⟩
  refine detTAt_intro fun c0 ⟨hR, hs8, hs11, hs12, hs13⟩ => ?_
  refine sTB hLenDet ⟨hR, hs8, hs11, hs12, hs13⟩ (fun c1 ⟨hR1, hm1, hu3⟩ => ?_) rfl (by pm_omega) (by pm_omega)
  esr_dstep emitCTagDynLen_detT 0x4a#8 35 (oP + 60) hbDyn C.fp C.hp (opkB.length + spkB.length) C.m1 C.q0 C.isB xs hw (by pm_omega) hfh hB | c2 => ⟨hR, hscr2, _⟩
  have hR2 : RSt w C xs1 c2 := by simpa only [xs1, Nat.add_assoc] using hR
  have hs8_2 := (kslot hscr2 8).trans (mEq hm1 hs8)
  have hs12_2 := (kslot hscr2 12).trans (mEq hm1 hs12)
  have hs13_2 := (kslot hscr2 13).trans (mEq hm1 hs13)
  have hm_le : (if C.isB then 1 else 2) ≤ 2 := by cases C.isB <;> decide
  have hmul_le : ((if C.isB then 1 else 2) - 1) * (if opkOpt.isSome then 1 else 0) ≤ 1 := by cases C.isB <;> cases opkOpt <;> simp
  have hfm1 : Fits w ((if C.isB then 1 else 2) - 1) := fits_64 hw (by pm_omega)
  have hfmul : Fits w (((if C.isB then 1 else 2) - 1) * (if opkOpt.isSome then 1 else 0)) := fits_64 hw (by pm_omega)
  pm_csym_step_ns 10 hbMid [midChk, ldScr] [hR2.1.2.2.1, hs8_2, hs12_2] => c3 hqMid hrMid hmMid
  have hR3 := recOutSt_csym hR2 hqMid hrMid hmMid
  have hscr3 : KeepExcl [] C.hp c0 c3 := ((KeepExcl.of_mem hm1).trScr hscr2).trMem hmMid
  have hu2_3 : c3.data.regs u2 = (mode - 1) * (if opkOpt.isSome then 1 else 0) := by csym_reg hrMid [hR2.1.2.2.1, hs8_2, hs12_2, mode]
  have hu4_3 : c3.data.regs u4 = 0 := by csym_reg hrMid []
  by_cases hA_some : !C.isB && opkOpt.isSome
  · have hIsB : C.isB = false := by cases hB' : C.isB <;> simp [hB'] at hA_some ⊢
    obtain ⟨u, ho⟩ : ∃ u, opkOpt = some u := by cases opkOpt <;> simp at hA_some ⊢
    have hu32 := hopk u ho; have hleb5 := lebLen_u32 hu32
    refine detTAt_ite_false hbI2 (by simp [condHolds, hu2_3, hu4_3, mode, hIsB, ho]) (fun hbE => ?_)
      (by simp only [harmEmitOpk, List.length_nil]) (by pm_omega)
    rw [harmEmitOpk]; det_split hbE [armEmitOpk] => [hbL13, hbTV]
    esr_dstep0 recLdScr_det (oP + 123) 13 xA hbL13 C xs1 hw hfh => ⟨hR, hm4, hxA4, _⟩
    esr_dstep_end emitCTagVar_detT 0x08#8 (oP + 126) hbTV C.fp C.hp u C.m1 C.q0 C.isB xs1 hw (lt_trans hu32 (by norm_num)) hfh hB => ⟨hR, hscr5, _⟩
    · exact hxA4.trans (by rw [show (goto c3 _).data.mem = c2.data.mem from hmMid]; simpa [ho] using hs13_2)
    · exact ⟨(show xs1 ++ (0x08#8 :: leb u) = xs ++ ([0x4a#8, BitVec.ofNat 8 (35 + opkB.length + spkB.length)] ++ opkB) by
        simp [xs1, opkB, opkWireOut, hIsB, ho, List.append_assoc]) ▸ recOutSt_goto _ hR, (hscr3.trMem hm4).trScr hscr5⟩
  · have hflag0 : (mode - 1) * (if opkOpt.isSome then 1 else 0) = 0 := by
      dsimp only [mode]; cases hB : C.isB <;> cases ho : opkOpt <;> simp [hB, ho] at hA_some ⊢
    have hopkB_nil : opkB = [] := by
      dsimp only [opkB]; cases hB : C.isB <;> cases ho : opkOpt <;> simp [hB, ho, opkWireOut] at hA_some ⊢
    refine detTAt_ite_true1 hbI2 (by simp [condHolds, hu2_3, hu4_3, hflag0]) (fun _ => ?_)
      (by pm_omega) (by simp only [harmEmitOpk, List.length_nil]) (by pm_omega)
    exact detTAt_done ⟨(show xs1 = xs ++ ([0x4a#8, BitVec.ofNat 8 (35 + opkB.length + spkB.length)] ++ opkB) by
      dsimp only [xs1]; rw [hopkB_nil, List.append_nil]) ▸ recOutSt_goto _ hR3, hscr3⟩

private theorem b4EkPadIte_det (oE : Nat)
    (hb : BlockAt p (oE + 313) (([.const u4 0] : RIs) ++ iteCode (.eq u3 u4) (ldScr 4 u1 ++ emitCPad 4 8 (oE + 318)) [] (oE + 314)))
    (C : RecCtx) (hb0 pEk : Nat) (ek : List (BitVec 8)) (doEmit : Bool) (xs : List (BitVec 8)) (hw : 64 ≤ w)
    (hfh : Fits w (C.hp + 108020)) (hblob : BlobAt w C.m1 hb0 C.hp pEk (BitCodec.encode ek))
    (hf_ek : Fits w (9 * ek.length + 1)) (hB : C.hp + 108020 < B0 := by pm_omega) :
    let ekOut := if doEmit then ek.take 32 ++ List.replicate (32 - ek.length) 0#8 else []
    EDet (oE + 313) 73 (fun c => RSt w C xs c ∧ c.data.mem (C.hp + 4) = pEk ∧ c.data.regs u3 = doEmit.toNat)
      (fun c c' => RSt w C (xs ++ ekOut) c' ∧ KeepExcl [] C.hp c c') 2035 := by
  det_split hb => [hbZ, hbI]; refine detTAt_intro fun c0 ⟨hR, hs4, hu3⟩ => ?_
  esr_dstep0 recConst_det (oE + 313) u4 0 hbZ C xs hw => ⟨hR, hm1, hu4, hr1⟩
  cases doEmit with
  | false =>
    exact detTAt_ite_true1 hbI (by simp [condHolds, hr1.at u3, hu3, hu4])
      (fun _ => detTAt_done ⟨by simpa using recOutSt_goto _ hR, .of_mem hm1⟩) (by pm_omega)
      (by simp only [List.length_append, ldScr_length, emitCPad_length, List.length_nil]) (by pm_omega)
  | true =>
    refine detTAt_ite_false hbI (by simp [condHolds, hr1.at u3, hu3, hu4]) (fun hbE => ?_)
      (by simp only [List.length_append, ldScr_length, emitCPad_length, List.length_nil]) (by pm_omega)
    det_split hbE => [hbL4, hbP]
    esr_dstep0 recLdScr_det (oE + 315) 4 u1 hbL4 C xs hw hfh => ⟨hR, hm2, hu1, _⟩
    esr_dstep_end emitCPad_detT 4 8 (oE + 318) hbP C.fp C.hp hb0 pEk ek C.m1 C.q0 C.isB xs hw (by decide) (by decide) (by decide) hblob hf_ek hfh hB => ⟨hR, hscr3⟩
    · exact hu1.trans (mEq hm1 hs4)
    have hpad_len : (ldScr 4 u1 ++ emitCPad 4 8 (oE + 318)).length = 70 := by simp only [List.length_append, ldScr_length, emitCPad_length]
    exact ⟨by simpa only [show 4 * 8 = 32 from rfl, hpad_len, List.length_nil, ↓reduceIte] using recOutSt_goto (oE + 314 + (70 + 2 + 0)) hR,
      (KeepExcl.of_mem (hm2.trans hm1)).trScr hscr3⟩

private theorem b4EkLoop_det (oL : Nat) (hb : BlockAt p oL (b4EkLoop oL)) (C : RecCtx)
    (hb0 pEk remReg locReg spkU : Nat) (opkOpt : Option Nat) (ek : List (BitVec 8))
    (pend : Bool) (xs : List (BitVec 8)) (hw : 64 ≤ w) (hfh : Fits w (C.hp + 108020))
    (hremR : remReg < 2 ^ 32) (hlocR : locReg < 2 ^ 32) (hspk : spkU < 2 ^ 32)
    (hopk : ∀ u, opkOpt = some u → u < 2 ^ 32) (hblob_ek : BlobAt w C.m1 hb0 C.hp pEk (BitCodec.encode ek))
    (hf_ek : Fits w (9 * ek.length + 1)) (hB : C.hp + 108020 < B0 := by pm_omega) :
    let mode := if !pend then 0 else if C.isB then 1 else 2
    let ek32 := ek.take 32 ++ List.replicate (32 - ek.length) 0#8
    let outEk := pendWireOut C.isB pend spkU opkOpt ek32 ++ u32Fld 0x50#8 remReg ++ u32Fld 0x58#8 locReg ++ ([0x6a#8, 0x21#8, 0x05#8] ++ ek32)
    EDet oL 597
      (fun c => RSt w C xs c ∧ c.data.mem (C.hp + 3) = 0 ∧ c.data.mem (C.hp + 4) = pEk ∧ c.data.mem (C.hp + 8) = mode ∧
        c.data.mem (C.hp + 9) = remReg ∧ c.data.mem (C.hp + 10) = locReg ∧ c.data.mem (C.hp + 11) = spkU ∧
        c.data.mem (C.hp + 12) = (if opkOpt.isSome then 1 else 0) ∧ c.data.mem (C.hp + 13) = opkOpt.getD 0 ∧
        c.data.regs u1 = 0 ∧ c.data.regs u4 = 2)
      (fun c c' => RSt w C (xs ++ outEk) c' ∧ KeepExcl [3] C.hp c c') 6500 := by
  obtain ⟨hbrL, hbB_raw, hjL⟩ := loopParts 595 hb; let oE := oL + 1
  let mode := if !pend then 0 else if C.isB then 1 else 2
  let ek32 := ek.take 32 ++ List.replicate (32 - ek.length) 0#8
  let topE : RIs := emitCPack [0x6a#8, 0x21#8, 0x05#8] (oE + 5) ++ ([.const u3 1] : RIs)
  let inPendE : RIs := pendPreArm (oE + 71) ++ (emitCPack [0x12#8, 0x21#8, 0x05#8] (oE + 251) ++ ([.const u3 1] : RIs))
  let topT : RIs := (ldScr 8 u2 ++ ([.const u4 0] : RIs)) ++ iteCode (.eq u2 u4) inPendE [.const u3 0] (oE + 70)
  let padBlk : RIs := ([.const u4 0] : RIs) ++ iteCode (.eq u3 u4) (ldScr 4 u1 ++ emitCPad 4 8 (oE + 318)) [] (oE + 314)
  let spkArm : RIs := ldScr 11 xA ++ emitCI32C 0x18#8 (oE + 401)
  let botT : RIs := ((ldScr 8 u2 ++ ([.const u4 2] : RIs)) ++ iteCode (.eq u2 u4) [] spkArm (oE + 396)) ++
    (emitScrU32FldCode 9 0x50#8 (oE + 468) ++ emitScrU32FldCode 10 0x58#8 (oE + 527))
  let incTail : RIs := ldScr 3 u1 ++ ([.const u4 1, .bin .add u1 u1 u4] : RIs) ++ stScr 3 u1 ++ ([.const u4 2] : RIs)
  have htopE : topE.length = 60 := by simp only [topE, List.length_append, List.length_cons, List.length_nil, emitCPack3_length]
  have hinPendE : inPendE.length = 240 := by simp only [inPendE, List.length_append, List.length_cons, List.length_nil, pendPreArm_length, emitCPack3_length]
  have htopT : topT.length = 247 := by simp only [topT, List.length_append, List.length_cons, List.length_nil, ldScr_length, iteCode_length, hinPendE]
  have hspkArm : spkArm.length = 70 := by simp only [spkArm, List.length_append, ldScr_length, emitCI32C_length]
  have hbotT : botT.length = 194 := by simp only [botT, List.length_append, List.length_cons, List.length_nil, ldScr_length, iteCode_length, hspkArm, emitScrU32FldCode_length]
  have hbB' : BlockAt p oE (((ldScr 3 u1 ++ ([.const u4 0] : RIs)) ++ iteCode (.eq u1 u4) topE topT (oE + 4)) ++
      (padBlk ++ (((ldScr 3 u1 ++ ([.const u4 0] : RIs)) ++ iteCode (.eq u1 u4) [] botT (oE + 390)) ++ incTail))) := by
    have hB : BlockAt p oE (b4EkLoopBody oE) := hbB_raw
    unfold b4EkLoopBody at hB; simpa only [topE, inPendE, topT, padBlk, spkArm, botT, incTail, List.append_assoc] using hB
  have hpadBlk : padBlk.length = 73 := by simp only [padBlk, List.length_append, List.length_cons, List.length_nil, iteCode_length, ldScr_length, emitCPad_length]
  obtain ⟨hbTop, hbR1⟩ := blkSplit (oB := oE + 313) hbB' (by simp only [List.length_append, List.length_cons, List.length_nil, ldScr_length, iteCode_length, htopE, htopT])
  obtain ⟨hbPad, hbR2⟩ := blkSplit (oB := oE + 386) hbR1 (by rw [hpadBlk])
  obtain ⟨hbBot, hbInc'⟩ := blkSplit (oB := oE + 586) hbR2 (by simp only [List.length_append, List.length_cons, List.length_nil, ldScr_length, iteCode_length, hbotT])
  let opkB : List (BitVec 8) := if C.isB then [] else opkWireOut opkOpt
  let spkB : List (BitVec 8) := if C.isB then [] else i32Fld 0x18#8 spkU
  let prePend : List (BitVec 8) := if pend then [0x4a#8, BitVec.ofNat 8 (35 + opkB.length + spkB.length)] ++ opkB ++ [0x12#8, 0x21#8, 0x05#8] else []
  let xsMid0 := (xs ++ prePend) ++ (if pend then ek32 else [])
  let spkOptOut : List (BitVec 8) := if pend && !C.isB then i32Fld 0x18#8 spkU else []
  let xsIter0 := xs ++ pendWireOut C.isB pend spkU opkOpt ek32 ++ u32Fld 0x50#8 remReg ++ u32Fld 0x58#8 locReg
  let xsIter1 := xsIter0 ++ ([0x6a#8, 0x21#8, 0x05#8] ++ ek32)
  have hxs0 : xsMid0 ++ spkOptOut ++ u32Fld 0x50#8 remReg ++ u32Fld 0x58#8 locReg = xsIter0 := by
    dsimp only [xsMid0, xsIter0, prePend, spkOptOut, opkB, spkB, pendWireOut, ek32]; cases pend <;> cases C.isB <;> simp [List.append_assoc]
  have hTop0 : EDet oE 313
      (fun c => RSt w C xs c ∧ c.data.mem (C.hp + 3) = 0 ∧ c.data.mem (C.hp + 8) = mode ∧
        c.data.mem (C.hp + 11) = spkU ∧ c.data.mem (C.hp + 12) = (if opkOpt.isSome then 1 else 0) ∧ c.data.mem (C.hp + 13) = opkOpt.getD 0)
      (fun c c' => RSt w C (xs ++ prePend) c' ∧ KeepExcl [] C.hp c c' ∧ c'.data.regs u3 = pend.toNat) 810 := by
    refine detTAt_intro fun c0 ⟨hR, hs3, hs8, hs11, hs12, hs13⟩ => ?_
    refine recAt_scrIte_t hbTop hR hs3 hw hfh (fun hbTT c1 hR1 hm1 _ => ?_) (hL := by simp only [htopE, htopT])
    rw [htopE] at hbTT ⊢; rw [htopT]
    cases hpnd : pend with
    | false =>
      refine recAt_scrIte_t hbTT hR1 (by simpa [mode, hpnd] using mEq hm1 hs8) hw hfh (fun hbC c2 hR2 hm2 _ => ?_) (hL := by simp only [hinPendE, List.length_cons, List.length_nil])
      rw [hinPendE] at hbC ⊢
      esr_dstep0_end recConst_det (oE + 312) u3 0 hbC C xs hw => ⟨hR, hm3, hu3, _⟩
      exact ⟨by simpa [prePend, hpnd] using hR, .of_mem (hm3.trans (hm2.trans hm1)), by simpa [hpnd] using hu3⟩
    | true =>
      have hmne : (if C.isB then 1 else 2) ≠ 0 := by cases C.isB <;> decide
      refine recAt_scrIte_f hbTT hR1 (by simpa [mode, hpnd] using mEq hm1 hs8) hmne hw hfh (fun hbPE c2 hR2 hm2 _ => ?_) (hL := by simp only [hinPendE, List.length_cons, List.length_nil])
      rw [hinPendE]; det_split! hbPE [inPendE] => [hbPA, hbP12]
      let outPA := [0x4a#8, BitVec.ofNat 8 (35 + opkB.length + spkB.length)] ++ opkB
      esr_dstep pendPreArm_det (oE + 71) hbPA C spkU opkOpt xs hw hfh hspk hopk => ⟨hR, hscr3⟩
      · exact mEq (hm2.trans hm1) (by simpa [mode, hpnd] using hs8)
      · exact mEq (hm2.trans hm1) hs11
      · exact mEq (hm2.trans hm1) hs12
      · exact mEq (hm2.trans hm1) hs13
      have hlp_12 : (loadPackBytes [0x12#8, 0x21#8, 0x05#8]).length ≤ 30 := by decide
      esr_dstep_end emitPackSetU3_det [0x12#8, 0x21#8, 0x05#8] (oE + 251) hbP12 C (xs ++ outPA) hw (by decide) hfh => ⟨hR, hscr4, _, hu3⟩
      exact ⟨by simpa only [prePend, hpnd, outPA, opkB, spkB, List.append_assoc, ↓reduceIte] using recOutSt_goto _ hR,
        ((KeepExcl.of_mem (hm2.trans hm1)).trans hscr3).trans hscr4, by simpa [hpnd] using hu3⟩
  have hBot0 : EDet (oE + 386) 200
      (fun c => RSt w C xsMid0 c ∧ c.data.mem (C.hp + 3) = 0 ∧ c.data.mem (C.hp + 8) = mode ∧
        c.data.mem (C.hp + 9) = remReg ∧ c.data.mem (C.hp + 10) = locReg ∧ c.data.mem (C.hp + 11) = spkU)
      (fun c c' => RSt w C xsIter0 c' ∧ KeepExcl [] C.hp c c') 1200 := by
    refine detTAt_intro fun c0 ⟨hR, hs3, hs8, hs9, hs10, hs11⟩ => ?_
    refine recAt_scrIte_t hbBot hR hs3 hw hfh (fun hbBT c4 hR4 hm4 _ => ?_) (hL := by simp only [List.length_nil, hbotT])
    rw [hbotT]; simp only [List.length_nil] at hbBT ⊢; det_split! hbBT [botT] => [hbSpk, hb50, hb58]
    have hSpkDet : EDet (oE + 392) 76
        (fun c => RSt w C xsMid0 c ∧ c.data.mem (C.hp + 8) = mode ∧ c.data.mem (C.hp + 11) = spkU)
        (fun c c' => RSt w C (xsMid0 ++ spkOptOut) c' ∧ KeepExcl [] C.hp c c') 570 := by
      refine detTAt_intro fun s0 ⟨hRs, hs8s, hs11s⟩ => ?_
      by_cases hM2 : pend && !C.isB
      · have hm2 : mode = 2 := by dsimp only [mode]; cases pend <;> cases hB : C.isB <;> simp [hB] at hM2 ⊢
        refine recAt_scrIte_t hbSpk hRs (hs8s.trans hm2) hw hfh (fun hbST c5 hR5 hm5 _ => ?_) (hL := by simp only [List.length_nil, hspkArm])
        rw [hspkArm]; det_split hbST [spkArm] => [hbL11, hbI18]
        esr_dstep0 recLdScr_det (oE + 398) 11 xA hbL11 C xsMid0 hw hfh => ⟨hR, hm6, hxA6, _⟩
        esr_dstep_end emitCI32C_detT 0x18#8 (oE + 401) hbI18 C.fp C.hp spkU C.m1 C.q0 C.isB xsMid0 hw hspk hfh hB => ⟨hR, hscr6, _⟩
        · exact hxA6.trans (mEq hm5 hs11s)
        exact ⟨by simpa only [spkOptOut, hM2, ↓reduceIte] using hR, (KeepExcl.of_mem (hm6.trans hm5)).trScr hscr6⟩
      · have hmne : mode ≠ 2 := by dsimp only [mode]; cases pend <;> cases hB : C.isB <;> simp [hB] at hM2 ⊢
        refine recAt_scrIte_f hbSpk hRs hs8s hmne hw hfh (fun _ c5 hR5 hm5 _ => detTAt_done ?_) (hL := by simp only [List.length_nil, hspkArm])
        exact ⟨by simpa only [spkOptOut, hM2, Bool.false_eq_true, ↓reduceIte, List.append_nil] using recOutSt_goto _ hR5, .of_mem hm5⟩
    refine sTB hSpkDet ⟨hR4, mEq hm4 hs8, mEq hm4 hs11⟩ (fun _ ⟨hR5, hscr5⟩ => ?_) rfl (by pm_omega) (by pm_omega)
    have hscr5' := (KeepExcl.of_mem hm4).trans hscr5
    esr_dstep emitScrU32Fld_det 9 0x50#8 (oE + 468) hb50 C remReg (xsMid0 ++ spkOptOut) hw hremR hfh => ⟨hR, hscr6, _⟩
    · exact (hscr5'.slot 9).trans hs9
    esr_dstep_end emitScrU32Fld_det 10 0x58#8 (oE + 527) hb58 C locReg ((xsMid0 ++ spkOptOut) ++ u32Fld 0x50#8 remReg) hw hlocR hfh => ⟨hR, hscr7, _⟩
    · exact ((hscr5'.trans hscr6).slot 10).trans hs10
    exact ⟨hxs0 ▸ hR, (hscr5'.trans hscr6).trans hscr7⟩
  refine detTAt_intro fun c0 ⟨hR, hs3, hs4, hs8, hs9, hs10, hs11, hs12, hs13, hu1, hu4⟩ => ?_
  -- Iteration 0: pendingPreKey + remReg + locReg
  refine detTAt_loop_step (tB := 4250) hbrL hjL (by simp [condHolds, hu1, hu4]) ?_ rfl (by pm_omega)
  refine sTB hTop0 ⟨hR, hs3, hs8, hs11, hs12, hs13⟩ (fun _ ⟨hR2, hscr2, hu3_2⟩ => ?_) rfl (by pm_omega) (by pm_omega)
  esr_dstep b4EkPadIte_det oE hbPad C hb0 pEk ek pend (xs ++ prePend) hw hfh hblob_ek hf_ek => ⟨hR3, hscr3⟩
  · exact (hscr2.slot 4).trans hs4
  have hscr3' := hscr2.trans hscr3
  refine sTB hBot0 ⟨hR3, (hscr3'.slot 3).trans hs3, (hscr3'.slot 8).trans hs8, (hscr3'.slot 9).trans hs9,
    (hscr3'.slot 10).trans hs10, (hscr3'.slot 11).trans hs11⟩ (fun _ ⟨hR7, hscr7⟩ => ?_) rfl (by pm_omega) (by pm_omega)
  have hscr7' := hscr3'.trans hscr7
  esr_dstep0_end recIncScr3_det (oE + 586) 0 2 hbInc' C xsIter0 hw hfh | c8 => ⟨hR, hm8, hu1_8, hu4_8, _⟩
  · exact (hscr7'.slot 3).trans hs3
  have hK8 : KeepExcl [3] C.hp c0 c8 := hscr7'.mono.trUpd hm8; have hs3_8 : c8.data.mem (C.hp + 3) = 1 := by rw [hm8, Function.update_self]
  -- Iteration 1: aliceBaseKey (`0x6a 0x21 0x05 ++ ek32`)
  refine detTAt_loop_step (tB := 2210) hbrL hjL (by simp [condHolds, hu1_8, hu4_8]) ?_ rfl (by pm_omega)
  refine recAt_scrIte_f_seq (lIte := 313) (tArm := 148) hbTop hR hs3_8 (by decide) hw hfh (fun hbTE c9 hR9 hm9 _ => ?_) (hl := by pm_omega)
  rw [htopE, htopT]; have hlp_6a : (loadPackBytes [0x6a#8, 0x21#8, 0x05#8]).length ≤ 30 := by decide
  esr_dstep_end emitPackSetU3_det [0x6a#8, 0x21#8, 0x05#8] (oE + 5) hbTE C xsIter0 hw (by decide) hfh => ⟨hR, hscr10, _, hu3_10⟩
  have hK10 := (hK8.trMem hm9).trR hscr10
  esr_dstep b4EkPadIte_det oE hbPad C hb0 pEk ek true (xsIter0 ++ [0x6a#8, 0x21#8, 0x05#8]) hw hfh hblob_ek hf_ek | c11 => ⟨hR, hscr11⟩
  · exact (hK10.slot 4).trans hs4
  · exact hu3_10
  have hR11 : RSt w C xsIter1 c11 := by simpa only [xsIter1, ek32, List.append_assoc, ↓reduceIte] using hR
  have hK11 := hK10.trR hscr11; have hs3_11 := (hscr11.slot 3).trans ((hscr10.slot 3).trans (mEq hm9 hs3_8))
  refine recAt_scrIte_f_seq (lIte := 200) (tArm := 0) hbBot hR11 hs3_11 (by decide) hw hfh (fun _ c12 hR12 hm12 _ => detTAt_done ?_) (hl := by simp only [List.length_nil, hbotT])
  esr_dstep0_end recIncScr3_det (oE + 586) 1 2 hbInc' C xsIter1 hw hfh => ⟨hR, hm13, hu1_13, hu4_13, _⟩
  · exact mEq hm12 hs3_11
  exact detTAt_loop_done hbrL (by simp [condHolds, hu1_13, hu4_13])
    ⟨by simpa only [xsIter1, xsIter0, List.append_assoc] using recOutSt_goto _ (recOutSt_goto _ hR), (hK11.trMem hm12).trUpd hm13⟩ rfl (by pm_omega)

private theorem b4Field14_det (oK : Nat) (hb : BlockAt p oK (b4Field14Code oK)) (C : RecCtx)
    (hb0 pKem pqspkU : Nat) (kem : List (BitVec 8)) (pend : Bool) (xs : List (BitVec 8)) (hw : 64 ≤ w)
    (hfh : Fits w (C.hp + 108020)) (hpqspk : pqspkU < 2 ^ 32)
    (hblob_kem : BlobAt w C.m1 hb0 C.hp pKem (BitCodec.encode kem)) (hf_kem : Fits w (9 * kem.length + 1))
    (hB : C.hp + 108020 < B0 := by pm_omega) :
    let mode := if !pend then 0 else if C.isB then 1 else 2
    let kem1568 := kem.take 1568 ++ List.replicate (1568 - kem.length) 0#8
    EDet oK 292
      (fun c => RSt w C xs c ∧ c.data.mem (C.hp + 5) = pKem ∧ c.data.mem (C.hp + 8) = mode ∧ c.data.mem (C.hp + 14) = pqspkU)
      (fun c c' => RSt w C (xs ++ kybWireOut C.isB pend pqspkU kem1568) c' ∧ KeepExcl [] C.hp c c') 100500 := by
  let mode := if !pend then 0 else if C.isB then 1 else 2
  let kem1568 := kem.take 1568 ++ List.replicate (1568 - kem.length) 0#8
  have hb' : BlockAt p oK ((ldScr 8 u2 ++ ([.const u4 2] : RIs)) ++ iteCode (.eq u2 u4) [] (kybEmitArm (oK + 6)) (oK + 4)) := hb
  have hkyb_len : (kybEmitArm (oK + 6)).length = 286 := kybEmitArm_length _
  refine detTAt_intro fun c0 ⟨hR, hs5, hs8, hs14⟩ => ?_
  by_cases hKyb : pend && !C.isB
  · have hmode : mode = 2 := by dsimp only [mode]; cases pend <;> cases hB : C.isB <;> simp [hB] at hKyb ⊢
    refine recAt_scrIte_t hb' hR (hs8.trans hmode) hw hfh (fun hbArm c1 hR1 hm1 _ => ?_) (hL := by simp only [List.length_nil, hkyb_len])
    rw [hkyb_len]; let oA := oK + 6
    let calc1572 : RIs := constByte xA 98#8 ++ ([.const u5 4, .bin .shiftLeft xA xA u5, .bin .add xA xA u5, .bin .add xA xA u3] : RIs)
    have hbA' : BlockAt p oA (ldScr 14 xA ++ (u32FldLenCode (oA + 3) ++ (calc1572 ++ (emitCLenHdr 0x72#8 (oA + 28) ++
        (emitScrU32FldCode 14 0x08#8 (oA + 90) ++ (emitCPack [0x12#8, 0xa1#8, 0x0c#8, 0x08#8] (oA + 149) ++
          (ldScr 5 u1 ++ emitCPad 32 49 (oA + 219)))))))) := by
      unfold kybEmitArm at hbArm; simpa only [oA, calc1572, List.append_assoc, List.length_nil] using hbArm
    det_split! hbA' => [hbLd14, hbULen, hbCalc, hbHdr72, hbF08, hbP4, hbLd5_0, hbPadK_0]
    have hbLd5 : BlockAt p (oA + 216) (ldScr 5 u1) := by simpa only [emitCPack4_length, Nat.add_assoc] using hbLd5_0
    have hbPadK : BlockAt p (oA + 219) (emitCPad 32 49 (oA + 219)) := by simpa only [emitCPack4_length, Nat.add_assoc] using hbPadK_0
    have hpq_le6 := u32FldLen_le_6 hpqspk; let L72 := 1572 + u32FldLen pqspkU
    let xs1 := xs ++ (0x72#8 :: leb (L72 % 2 ^ 64))
    let xs2 := xs1 ++ u32Fld 0x08#8 pqspkU; let xs3 := xs2 ++ [0x12#8, 0xa1#8, 0x0c#8, 0x08#8]
    have hkem_len : kem1568.length = 1568 := by simp only [kem1568, List.length_append, List.length_take, List.length_replicate]; pm_omega
    have hL72 : (u32Fld 0x08#8 pqspkU ++ ([0x12#8, 0xa1#8, 0x0c#8, 0x08#8] ++ kem1568)).length = L72 := by
      simp only [L72, List.length_append, List.length_cons, List.length_nil, u32Fld_length, hkem_len]; pm_omega
    have hxs_eq : xs3 ++ (kem.take (32 * 49) ++ List.replicate (32 * 49 - kem.length) 0#8) = xs ++ kybWireOut C.isB pend pqspkU kem1568 := by
      have h1568 : 32 * 49 = 1568 := rfl; rw [kybWireOut, ite_eq_left hKyb, lenFld, hL72]
      simp only [h1568, xs3, xs2, xs1, kem1568, List.cons_append, List.nil_append, List.append_assoc]
    have h1572 : (((98#8).toNat / 16) <<< 4 + (98#8).toNat % 16) <<< 4 + 4 = 1572 := rfl
    have hlp4 : (loadPackBytes [0x12#8, 0xa1#8, 0x0c#8, 0x08#8]).length = 29 := rfl
    esr_dstep0 recLdScr_det oA 14 xA hbLd14 C xs hw hfh => ⟨hR, hm2, hxA2, _⟩
    esr_dstep rec_u32FldLen_det (oA + 3) hbULen C pqspkU xs hw hpqspk => ⟨hR, hm3, hu3, _⟩
    · exact hxA2.trans (mEq hm1 hs14)
    pm_csym_step_ns 9 hbCalc [calc1572, constByte] [hu3] => c4 hqC hrC hmC
    have hR4 := recOutSt_csym hR hqC hrC hmC
    refine sTB (emitCLenHdr_detT (spec := spec) (M := M) 0x72#8 (oA + 28) B0 hbHdr72 C.fp C.hp L72 C.m1 C.q0 C.isB xs hw hfh hB)
      ⟨hR4, by csym_reg hrC [hu3, L72]; pm_omega⟩
      (fun _ ⟨hR, hscr5, _⟩ => ?_) (by pm_omega) (by pm_omega) (by pm_omega)
    have hK5 : KeepExcl [] C.hp c0 _ := (KeepExcl.of_mem (hmC.trans (hm3.trans (hm2.trans hm1)))).trScr hscr5
    esr_dstep emitScrU32Fld_det 14 0x08#8 (oA + 90) hbF08 C pqspkU xs1 hw hpqspk hfh => ⟨hR, hscr6, _⟩
    · exact (hK5.slot 14).trans hs14
    esr_dstep emitCPack_detT [0x12#8, 0xa1#8, 0x0c#8, 0x08#8] (oA + 149) hbP4 C.fp C.hp C.m1 C.q0 C.isB xs2 hw (by simp) hfh hB => ⟨hR, hscr7, _⟩
    have hK7 := (hK5.trans hscr6).trScr hscr7
    esr_dstep0 recLdScr_det (oA + 216) 5 u1 hbLd5 C xs3 hw hfh => ⟨hR, hm8, hu1_8, _⟩
    esr_dstep_end emitCPad_detT 32 49 (oA + 219) hbPadK C.fp C.hp hb0 pKem kem C.m1 C.q0 C.isB xs3 hw (by decide) (by decide) (by decide) hblob_kem hf_kem hfh hB => ⟨hR, hscr9⟩
    · exact hu1_8.trans ((hK7.slot 5).trans hs5)
    · exact ⟨by simpa only [hkyb_len, List.length_nil] using (hxs_eq ▸ recOutSt_goto (oK + 4 + (0 + 2 + 286)) hR), (hK7.trMem hm8).trScr hscr9⟩
  · have hne : mode ≠ 2 := by dsimp only [mode]; cases pend <;> cases hB : C.isB <;> simp [hB] at hKyb ⊢
    exact recAt_scrIte_f hb' hR hs8 hne hw hfh (fun _ _ hR1 hm1 _ => detTAt_done ⟨by simp [kybWireOut, hKyb]; exact hR1, .of_mem hm1⟩)
      (hL := by simp only [List.length_nil, hkyb_len])

private theorem rec_scan1Bytes_det (oP : Nat) (hb : BlockAt p oP (scan1BytesCode oP)) (C : RecCtx)
    (a S_pq : Nat) (pq : List (BitVec 8)) (tail : List Bool) (xs : List (BitVec 8))
    (hw : 64 ≤ w) (hfh : Fits w (C.hp + 108020)) (hsl : SliceAt w C.m1 a C.hp S_pq ((fl pq ++ [false]) ++ tail))
    (hB : C.hp ≤ B0 := by pm_omega) :
    EDet oP 27 (fun c => RSt w C xs c ∧ c.data.regs xA = a ∧ c.data.regs xS = S_pq)
      (fun c c' => RSt w C xs c' ∧ c'.data.mem = c.data.mem ∧ c'.data.regs xA = a ∧
        c'.data.regs xS = S_pq + 9 * pq.length + 1 ∧ c'.data.regs xE = pq.length) (15 * pq.length + 13) := by
  have hsl_pq := hsl.left; have hfS_end : Fits w (S_pq + 9 * pq.length + 1) := by simpa [List.length_append, fl_length, Nat.add_assoc] using hsl_pq.1
  have hfa_lt : a + (S_pq + 9 * pq.length) / w < C.hp := hsl_pq.2.1 (S_pq + 9 * pq.length) (by rw [List.length_append, fl_length]; simp)
  have hfa_end : Fits w (a + (S_pq + 9 * pq.length) / w) := fits_mono hfh (by generalize a + (S_pq + 9 * pq.length) / w = z at hfa_lt ⊢; pm_omega)
  refine detTAt_intro fun c0 ⟨hR, hxA, hxS⟩ => ?_; have hsl_c := hsl_pq.ext_mem hR.1.2.2.2.2.2.2.2.2.1
  esr_dstep_end scan1Bytes_detT oP hb a S_pq pq c0.data.mem c0.data.regs C.q0 hw
    (fun i hi => hsl_c.2.2 i (by rw [List.length_append, fl_length]; simp; pm_omega)) hfS_end hfa_end (lt_of_lt_of_le hfa_lt hB) => ⟨hq', hm', hxS', hxE', hr'⟩
  · exact hR.1.1
  · exact hR.1.2.2.2.1
  · exact hR.1.2.2.2.2.1
  · exact ⟨recOutSt_tr hR (hq'.trans hR.1.1.symm) hm'
      (fun r hr => hr' r (st17Regs_lt11 r hr) (by intro e; subst e; simp +decide at hr) (by intro e; subst e; simp +decide at hr)),
      hm', (hr' xA (by decide) (by decide) (by decide)).trans hxA, hxS', hxE'⟩

private theorem b4Field15_det (oP : Nat) (hb : BlockAt p oP (b4Field15Code oP)) (C : RecCtx)
    (a S_pq : Nat) (pq : List (BitVec 8)) (tail : List Bool) (xs : List (BitVec 8))
    (hw : 64 ≤ w) (hfh : Fits w (C.hp + 108020)) (hsl : SliceAt w C.m1 a C.hp S_pq ((fl pq ++ [false]) ++ tail))
    (hB : C.hp + 108020 < B0 := by pm_omega) :
    let outPq := bytesFld 0x7a#8 pq
    EDet oP 166 (fun c => RSt w C xs c ∧ c.data.mem (C.hp + 1) = a ∧ c.data.mem (C.hp + 2) = S_pq)
      (fun c c' => RSt w C (xs ++ outPq) c' ∧ KeepExcl [2, 3, 6] C.hp c c' ∧ c'.data.regs xA = a ∧
        c'.data.regs xS = S_pq + 9 * pq.length + 1)
      (38 * ((recCapBytes - xs.length) - (recCapBytes - (xs ++ outPq).length)) + 15 * pq.length + 620) := by
  let S_ep := S_pq + 9 * pq.length + 1; let outPq := bytesFld 0x7a#8 pq
  let armPq : RIs := emitCLenHdr 0x7a#8 (oP + 42) ++ ldScr 1 xA ++ ldScr 2 xS ++ ldScr 6 xF ++ emitCFramedBytes (oP + 113)
  let saveBlk : RIs := stScr 3 xS ++ stScr 6 xE ++ ([.copy xA xE, .const u1 0] : RIs)
  have harmPq : armPq.length = 117 := by simp only [armPq, List.length_append, emitCLenHdr_length, ldScr_length, emitCFramedBytes_length]
  have hb' : BlockAt p oP ((ldScr 1 xA ++ ldScr 2 xS) ++ (scan1BytesCode (oP + 6) ++
      (saveBlk ++ (iteCode (.eq xA u1) armPq [] (oP + 41) ++ (ldScr 1 xA ++ ldScr 3 xS))))) := by
    unfold b4Field15Code at hb; simpa only [armPq, saveBlk, List.append_assoc] using hb
  det_split! hb' => [hbLd12, hbScan, hbSave, hbI, hbEnd]
  have hIte : EDet (oP + 41) 119
      (fun c => RSt w C xs c ∧ c.data.mem (C.hp + 1) = a ∧ c.data.mem (C.hp + 2) = S_pq ∧
        c.data.mem (C.hp + 6) = pq.length ∧ c.data.regs xA = pq.length ∧ c.data.regs u1 = 0)
      (fun c c' => RSt w C (xs ++ outPq) c' ∧ KeepExcl [] C.hp c c')
      (38 * ((recCapBytes - xs.length) - (recCapBytes - (xs ++ outPq).length)) + 575) := by
    refine detTAt_intro fun c0 ⟨hR, hs1, hs2, hs6, hxA, hu1⟩ => ?_
    rcases hpq : pq with _ | ⟨b0, bs_r⟩
    · exact detTAt_ite_true1 hbI (by simp [condHolds, hxA, hu1, hpq])
        (fun _ => detTAt_done ⟨by simpa [outPq, hpq, bytesFld] using recOutSt_goto _ hR, .refl⟩)
        (by pm_omega) (by simp only [harmPq, List.length_nil]) (by pm_omega)
    · have hne : pq.length ≠ 0 := by simp [hpq]
      have hbf : outPq = (0x7a#8 :: leb (pq.length % 2 ^ 64)) ++ pq := by simp [outPq, bytesFld, hpq, lenFld]
      let xsH := xs ++ (0x7a#8 :: leb (pq.length % 2 ^ 64)); have hxsF : xsH ++ pq = xs ++ outPq := by simp [xsH, hbf, List.append_assoc]
      have hfa : Fits w (a + (S_pq + 9 * pq.length) / w + 1) := by
        have hlt := hsl.left.2.1 (S_pq + 9 * pq.length) (by rw [List.length_append, fl_length, List.length_singleton]; pm_omega)
        exact fits_mono hfh (by generalize (S_pq + 9 * pq.length) / w = qw at hlt ⊢; pm_omega)
      refine detTAt_ite_false hbI (by simp [condHolds, hxA, hu1, hne]) (fun hbE => ?_)
        (by simp only [harmPq, List.length_nil]) (by simp only [outPq, hpq]; pm_omega)
      rw [harmPq]
      have hbE' : BlockAt p (oP + 42) (emitCLenHdr 0x7a#8 (oP + 42) ++ ((ldScr 1 xA ++ ldScr 2 xS ++ ldScr 6 xF) ++ emitCFramedBytes (oP + 113))) := by
        simpa only [armPq, List.append_assoc] using hbE
      det_split! hbE' => [hbH, hbLd, hbFr]
      esr_dstep emitCLenHdr_detT 0x7a#8 (oP + 42) hbH C.fp C.hp pq.length C.m1 C.q0 C.isB xs hw hfh hB | c4 => ⟨hR, hscrH, _⟩
      pm_csym_step_ns 9 hbLd [ldScr] [hR.1.2.2.1] => c5 hqLd hrLd hmLd
      have hRLd := recOutSt_csym hR hqLd hrLd hmLd
      refine detTAt_mono (T := 38 * ((recCapBytes - xsH.length) - (recCapBytes - (xsH ++ pq).length)) + 10)
        ?_ (fun _ h => h) rfl (by have := congrArg List.length hxsF; simp only [xsH, outPq, hpq, List.length_append] at *; pm_omega) le_rfl
      have hxA_ld : c5.data.regs xA = a := by csym_reg hrLd [hR.1.2.2.1, (kslot hscrH 1).trans hs1]
      have hxS_ld : c5.data.regs xS = S_pq := by csym_reg hrLd [hR.1.2.2.1, (kslot hscrH 2).trans hs2]
      have hxF_ld : c5.data.regs xF = pq.length := by csym_reg hrLd [hR.1.2.2.1, (kslot hscrH 6).trans hs6]
      esr_dstep_end emitCFramedBytes_detT (oP + 113) hbFr C.fp C.hp a S_pq pq C.m1 C.q0 C.isB xsH hw
        (fun i hi => hsl.left.left.2.1 i (by rw [fl_length]; exact hi))
        (fun i hi => hsl.left.left.2.2 i (by rw [fl_length]; exact hi)) (by simpa [fl_length] using hsl.left.left.1) hfa hfh hB => ⟨hR, hscrF, _⟩
      exact ⟨by simpa only [hpq] using (hxsF ▸ recOutSt_goto _ hR), ((KeepExcl.of_scr hscrH).trMem hmLd).trScr hscrF⟩
  refine detTAt_intro fun c0 ⟨hR, hs1, hs2⟩ => ?_
  pm_csym_step_ns 6 hbLd12 [ldScr] [hR.1.2.2.1] => c1 hqLd12 hrLd12 hmLd12
  have hR1 := recOutSt_csym hR hqLd12 hrLd12 hmLd12
  have hxA1 : c1.data.regs xA = a := by csym_reg hrLd12 [hR.1.2.2.1, hs1]
  have hxS1 : c1.data.regs xS = S_pq := by csym_reg hrLd12 [hR.1.2.2.1, hs2]
  esr_dstep rec_scan1Bytes_det (oP + 6) hbScan C a S_pq pq tail xs hw hfh hsl | c2 => ⟨hR, hm2, _, hxS2, hxE2⟩
  pm_csym_step 8 hbSave [saveBlk, stScr] [hR.1.2.2.1] => c3 hqSave hrSave hmSave
  have hm3 : c3.data.mem = Function.update (Function.update c0.data.mem (C.hp + 3) S_ep) (C.hp + 6) pq.length := by
    rw [hmSave]; csym_eval [hR.1.2.2.1, hm2, hmLd12, hxS2, hxE2, S_ep]
  have hR3 := rec_csym_upd2 hR hqSave hrSave (by rw [hm3, hm2, hmLd12])
  have hK3 : KeepExcl [2, 3, 6] C.hp c0 c3 := .of_upd2 hm3
  have hs1_3 := (hK3.slot 1).trans hs1
  have hs2_3 : c3.data.mem (C.hp + 2) = S_pq := by rw [hm3, Function.update_of_ne (by pm_omega), Function.update_of_ne (by pm_omega)]; exact hs2
  have hs3_3 : c3.data.mem (C.hp + 3) = S_ep := by rw [hm3, Function.update_of_ne (by pm_omega), Function.update_self]
  have hs6_3 : c3.data.mem (C.hp + 6) = pq.length := by rw [hm3, Function.update_self]
  have hxA3 : c3.data.regs xA = pq.length := by csym_reg hrSave [hxE2]
  have hu1_3 : c3.data.regs u1 = 0 := by csym_reg hrSave []
  refine sTB hIte ⟨hR3, hs1_3, hs2_3, hs6_3, hxA3, hu1_3⟩ (fun c4 ⟨hR4, hscr4⟩ => ?_) rfl (by pm_omega) (by dsimp only [outPq]; pm_omega)
  dsimp only [outPq]
  pm_csym_end_ns hbEnd [ldScr] [hR4.1.2.2.1] => c5 hqEnd hrEnd hmEnd
  exact ⟨recOutSt_csym hR4 hqEnd hrEnd hmEnd, (hK3.trR hscr4).trMem hmEnd,
    by csym_reg hrEnd [hR4.1.2.2.1, (hscr4.slot 1).trans hs1_3],
    by csym_reg hrEnd [hR4.1.2.2.1, (hscr4.slot 3).trans hs3_3, S_ep]⟩

private theorem segB4_det' (o : Nat) (hb : BlockAt p o (segB4Code o)) (C : RecCtx) (hb0 a S_pend pEk pKem remReg locReg spkU pqspkU : Nat)
    (opkOpt : Option Nat) (ek kem pq : List (BitVec 8)) (tail : List Bool) (pend : Bool) (xs : List (BitVec 8))
    (hw : 64 ≤ w) (hfh : Fits w (C.hp + 108020)) (hremR : remReg < 2 ^ 32) (hlocR : locReg < 2 ^ 32)
    (hspk : spkU < 2 ^ 32) (hpqspk : pqspkU < 2 ^ 32) (hopk : ∀ u, opkOpt = some u → u < 2 ^ 32)
    (hblob_ek : BlobAt w C.m1 hb0 C.hp pEk (BitCodec.encode ek)) (hf_ek : Fits w (9 * ek.length + 1))
    (hblob_kem : BlobAt w C.m1 hb0 C.hp pKem (BitCodec.encode kem)) (hf_kem : Fits w (9 * kem.length + 1))
    (hsl : SliceAt w C.m1 a C.hp S_pend ([pend] ++ ((fl pq ++ [false]) ++ tail))) (hB : C.hp + 108020 < B0 := by pm_omega) :
    let mode := if !pend then 0 else if C.isB then 1 else 2
    let ek32 := ek.take 32 ++ List.replicate (32 - ek.length) 0#8
    let kem1568 := kem.take 1568 ++ List.replicate (1568 - kem.length) 0#8
    let outB4 := pendWireOut C.isB pend spkU opkOpt ek32 ++ u32Fld 0x50#8 remReg ++ u32Fld 0x58#8 locReg ++
      ([0x6a#8, 0x21#8, 0x05#8] ++ ek32) ++ kybWireOut C.isB pend pqspkU kem1568 ++ bytesFld 0x7a#8 pq
    EDet o 1065
      (fun c => RSt w C xs c ∧ c.data.mem (C.hp + 1) = a ∧ c.data.mem (C.hp + 4) = pEk ∧ c.data.mem (C.hp + 5) = pKem ∧
        c.data.mem (C.hp + 8) = mode ∧ c.data.mem (C.hp + 9) = remReg ∧ c.data.mem (C.hp + 10) = locReg ∧
        c.data.mem (C.hp + 11) = spkU ∧ c.data.mem (C.hp + 12) = (if opkOpt.isSome then 1 else 0) ∧
        c.data.mem (C.hp + 13) = opkOpt.getD 0 ∧ c.data.mem (C.hp + 14) = pqspkU ∧ c.data.regs xS = S_pend)
      (fun c c' => RSt w C (xs ++ outB4) c' ∧ KeepExcl [2, 3, 6] C.hp c c' ∧ c'.data.regs xA = a ∧
        c'.data.regs xS = S_pend + 1 + 9 * pq.length + 1)
      (38 * ((recCapBytes - xs.length) - (recCapBytes - (xs ++ outB4).length)) + 15 * pq.length + 107700) := by
  let mode := if !pend then 0 else if C.isB then 1 else 2
  let ek32 := ek.take 32 ++ List.replicate (32 - ek.length) 0#8
  let kem1568 := kem.take 1568 ++ List.replicate (1568 - kem.length) 0#8
  let S_pq := S_pend + 1; have hsl_pq : SliceAt w C.m1 a C.hp S_pq ((fl pq ++ [false]) ++ tail) := by simpa [S_pq, List.length_singleton] using hsl.right
  have hfSpq : Fits w S_pq := fits_mono hsl_pq.1 (by pm_omega)
  let initB4 : RIs := ([.const u5 1, .bin .add xS xS u5] : RIs) ++ stScr 2 xS ++ (([.const u1 0] : RIs) ++ stScr 3 u1 ++ ([.const u4 2] : RIs))
  have hb' : BlockAt p o (initB4 ++ (b4EkLoop (o + 10) ++ (b4Field14Code (o + 607) ++ b4Field15Code (o + 899)))) := by
    unfold segB4Code at hb; simpa only [initB4, List.append_assoc] using hb
  det_split! hb' => [hbInit, hbEk, hbF14, hbF15]
  let outEk := pendWireOut C.isB pend spkU opkOpt ek32 ++ u32Fld 0x50#8 remReg ++ u32Fld 0x58#8 locReg ++ ([0x6a#8, 0x21#8, 0x05#8] ++ ek32)
  let xs1 := xs ++ outEk; let xs2 := xs1 ++ kybWireOut C.isB pend pqspkU kem1568
  have hxs2_le : xs.length ≤ xs2.length := by dsimp only [xs2, xs1]; simp only [List.length_append]; pm_omega
  have hfl : xs2 ++ bytesFld 0x7a#8 pq = xs ++ (outEk ++ kybWireOut C.isB pend pqspkU kem1568 ++ bytesFld 0x7a#8 pq) := by
    simp [xs2, xs1, List.append_assoc]
  refine detTAt_intro fun c0 ⟨hR, hs1, hs4, hs5, hs8, hs9, hs10, hs11, hs12, hs13, hs14, hxS⟩ => ?_
  pm_csym_step 10 hbInit [initB4, stScr] [hR.1.2.2.1, hxS] => c1 hqInit hrInit hmInit
  have hm1 : c1.data.mem = Function.update (Function.update c0.data.mem (C.hp + 2) S_pq) (C.hp + 3) 0 := by
    rw [hmInit]; csym_eval [hR.1.2.2.1, hxS, S_pq]
  have hR1 := rec_csym_upd2 hR hqInit hrInit hm1; have hK1 : KeepExcl [2, 3, 6] C.hp c0 c1 := .of_upd2 hm1
  have hs3_1 : c1.data.mem (C.hp + 3) = 0 := by rw [hm1, Function.update_self]
  have hu1_1 : c1.data.regs u1 = 0 := by csym_reg hrInit []
  have hu4_1 : c1.data.regs u4 = 2 := by csym_reg hrInit []
  esr_dstep b4EkLoop_det (o + 10) hbEk C hb0 pEk remReg locReg spkU opkOpt ek pend xs hw hfh hremR hlocR hspk hopk hblob_ek hf_ek => ⟨hR, hK2⟩
  · exact (hK1.slot 4).trans hs4
  · exact (hK1.slot 8).trans hs8
  · exact (hK1.slot 9).trans hs9
  · exact (hK1.slot 10).trans hs10
  · exact (hK1.slot 11).trans hs11
  · exact (hK1.slot 12).trans hs12
  · exact (hK1.slot 13).trans hs13
  have hK2' := hK1.trR hK2
  esr_dstep b4Field14_det (o + 607) hbF14 C hb0 pKem pqspkU kem pend xs1 hw hfh hpqspk hblob_kem hf_kem => ⟨hR, hscr3⟩
  · exact (hK2'.slot 5).trans hs5
  · exact (hK2'.slot 8).trans hs8
  · exact (hK2'.slot 14).trans hs14
  have hK3' := hK2'.trR hscr3
  esr_dstep_end b4Field15_det (o + 899) hbF15 C a S_pq pq tail xs2 hw hfh hsl_pq => ⟨hR, hK4, hxA4, hxS4⟩
  · exact (hK3'.slot 1).trans hs1
  · exact (hscr3.slot 2).trans ((hK2.slot 2).trans (by rw [hm1, Function.update_of_ne (by pm_omega), Function.update_self]))
  · exact ⟨by simpa only [xs2, xs1, outEk, ek32, kem1568, List.append_assoc] using hR, hK3'.trans hK4, hxA4, hxS4⟩

private theorem outB1234_eq_sessWireBody (regA regB bobR spkU pqspkU : Nat) (opkOpt : Option Nat)
    (ek32 kem1568 : List (BitVec 8)) (g : GhostState Bytes) :
    let isB := partyToBool g.party; let remReg := if isB then bobR else regB; let locReg := if isB then regB else regA
    (u32Fld 0x08#8 g.session.sessionVersion.toNat ++ ([0x12#8, 0x21#8, 0x05#8] ++ g.session.localIdentity.publicKey.bytes.toList) ++
      (match g.session.remoteIdentity with | none => [] | some r => [0x1a#8, 0x21#8, 0x05#8] ++ r.publicKey.bytes.toList) ++
      ([0x22#8, 0x20#8] ++ keyToBytes32 g.session.rootKey) ++ u32Fld 0x28#8 g.session.previousCounter.toNat) ++
    (scWireOut g.session.senderChain ++ (g.session.receiverChains.map fun rc => lenFld 0x3a#8 (rcWireBody rc)).flatten) ++
    (pendWireOut isB g.session.pendingPreKey spkU opkOpt ek32 ++ u32Fld 0x50#8 remReg ++ u32Fld 0x58#8 locReg ++ ([0x6a#8, 0x21#8, 0x05#8] ++ ek32) ++
      kybWireOut isB g.session.pendingPreKey pqspkU kem1568 ++ bytesFld 0x7a#8 g.session.pqRatchetState) =
      sessWireBody regA regB bobR spkU pqspkU opkOpt ek32 kem1568 g := by
  dsimp only; unfold sessWireBody scWireOut pendWireOut kybWireOut opkWireOut; dsimp only
  rcases g with ⟨party, ⟨ver, locId, remId, rk, prevCtr, sc, rcs, pend, pq⟩, epoch, chainEpochs⟩; dsimp only
  cases remId <;> cases sc <;> cases pend <;> cases party <;> cases opkOpt <;>
    simp only [partyToBool, Bool.false_eq_true, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, ↓reduceIte, List.cons_append, List.nil_append, List.append_nil, List.append_assoc]

/-! ## 6. Stage (c) (`EpochGhost` trailer & blob close) and combined `stageBC_det` -/

private structure AppCtx where
  fp : Nat
  hp : Nat
  m1 : Nat → Nat
  q0 : Nat

private abbrev ASt (w : Nat) (A : AppCtx) (out : List Bool) := AppendSt17 w A.fp A.hp A.m1 A.q0 out

private theorem rcs_length_le_tblSize : ∀ rcs : List ReceiverChain, rcs.length ≤ tblSize rcs
  | [] => by simp [tblSize]
  | _ :: rcs => by simp only [List.length_cons, tblSize]; have := rcs_length_le_tblSize rcs; pm_omega

private theorem encode_chains_length_le : ∀ cs : List (PublicKey × Nat), (BitCodec.encode cs).length ≤
    1 + 512 * (cs.map fun x => 3 + bits x.2 / 256).sum
  | [] => by simp [encode_list_nil]
  | x :: cs => by
    rw [encode_list_cons, List.length_append, List.length_append, List.length_singleton]
    have hx : (BitCodec.encode x).length = 256 + (BitCodec.encode x.2).length := by
      change (BitCodec.encode x.1 ++ BitCodec.encode x.2).length = _; rw [List.length_append, encode_pk_len]
    have := encode_nat_length_le x.2; have := encode_chains_length_le cs; simp only [List.map_cons, List.sum_cons]; pm_omega

/-- Bit-length bound `(BitCodec.encode bs).length ≤ 512 * binStIo bs` for any `BinState`. -/
theorem encode_binState_length_le (bs : BinState) :
    (BitCodec.encode bs).length ≤ 512 * binStIo bs := by
  have hp : (BitCodec.encode bs.party).length = 1 := by cases bs.party <;> rfl
  have hby : (BitCodec.encode bs.bytes).length = 9 * bs.bytes.length + 1 := by rw [encode_eq_fl, List.length_append, fl_length, List.length_singleton]
  have := encode_nat_length_le bs.epochs.epoch; have := encode_chains_length_le bs.epochs.chains
  change (BitCodec.encode bs.party ++ (BitCodec.encode bs.bytes ++ (BitCodec.encode bs.epochs.epoch ++ BitCodec.encode bs.epochs.chains))).length ≤ _
  simp only [List.length_append, hp, hby]; unfold binStIo; pm_omega

private theorem app_rdBit_det (o a S : Nat) (hb : BlockAt p o rdBitCode) (A : AppCtx) (b : Bool)
    (rest out : List Bool) (hw : 64 ≤ w) (hfh : Fits w (A.hp + 20))
    (hsl : SliceAt w A.m1 a A.hp S ([b] ++ rest)) (hB : A.hp ≤ B0 := by pm_omega) :
    DetB (spec := spec) w M p o 9 (fun c => ASt w A out c ∧ c.data.regs xA = a ∧ c.data.regs xS = S)
      (execs rdBitCode)
      (fun c c' => (ASt w A out c' ∧ c'.data.mem = c.data.mem ∧ Keep c c' ∧
        c'.data.regs u3 = b.toNat ∧ c'.data.regs u4 = 0) ∧ TouchedBelow B0 c c') 9 := by
  have hsl_b := hsl.left
  refine (rdBit_detT (spec := spec) (M := M) o B0 hb a S hw
      (hsl_b.fits_addr0 (by simp) (fits_mono hfh (by pm_omega))) (fits_mono hsl_b.1 (by pm_omega))
      (lt_of_lt_of_le (hsl_b.2.1 S (by simp)) hB)).mono'
    (fun _ ⟨hA, hxA, hxS⟩ => ⟨hA.2.2.2.1, hA.2.2.2.2.1, hxA, hxS⟩)
    (fun _ _ ⟨hA, _, _⟩ ⟨⟨hq, hm, hK, hu3, hu4⟩, ht⟩ =>
      ⟨⟨appendSt17_tr hA hq hm (fun r hr => hK r (st17Regs_lt11 r hr)), hm, hK,
        hu3.trans (rdBit_of_slice (hsl_b.ext_mem hA.2.2.2.2.2.2.2.2.1)), hu4⟩, ht⟩) le_rfl

private theorem zipProbe_det (o : Nat) (hb : BlockAt p o zipProbeCode) (A : AppCtx) (a S remRcs : Nat)
    (ces : List Nat) (out : List Bool) (hw : 64 ≤ w) (hfh : Fits w (A.hp + 20))
    (hsl : SliceAt w A.m1 a A.hp S (BitCodec.encode ces)) (hB : A.hp + 16 ≤ B0 := by pm_omega) :
    EDet o 17 (fun c => ASt w A out c ∧ c.data.mem (A.hp + 15) = remRcs ∧ c.data.regs xA = a ∧ c.data.regs xS = S)
      (fun c c' => ASt w A out c' ∧ c'.data.mem = c.data.mem ∧ c'.data.regs xA = a ∧ c'.data.regs xS = S ∧
        c'.data.regs u3 = (if 0 < remRcs && !ces.isEmpty then 1 else 0) ∧ c'.data.regs u4 = 0) 17 := by
  obtain ⟨rest_ces, hsl_tag⟩ := slice_list_tag (by simpa using hsl : SliceAt w A.m1 a A.hp S (BitCodec.encode ces ++ []))
  let probeTail : RIs := ldScr 15 u1 ++ ([.const u2 1, .bin .sub u1 u2 u1, .bin .sub u1 u2 u1, .bin .mul u3 u1 u3, .const u4 0] : RIs)
  have hb' : BlockAt p o (rdBitCode ++ probeTail) := by unfold zipProbeCode at hb; simpa only [probeTail, List.append_assoc] using hb
  det_split! hb' => [hbRB, hbTl]
  have hb_le : (!ces.isEmpty).toNat ≤ 1 := by cases ces <;> simp
  have hmul_le : (1 - (1 - remRcs)) * (!ces.isEmpty).toNat ≤ 1 := by cases remRcs <;> cases ces <;> simp
  refine detTAt_intro fun c0 ⟨hA, hs15, hxA, hxS⟩ => ?_
  esr_dstep0 app_rdBit_det o a S hbRB A (!ces.isEmpty) rest_ces out hw hfh hsl_tag => ⟨hA, hm1, hK1, hu3, _⟩
  have hs15' := mEq hm1 hs15; have hxA' := (keepAt hK1 xA).trans hxA; have hxS' := (keepAt hK1 xS).trans hxS
  have hsub_le : 1 - (1 - remRcs) ≤ 1 := by pm_omega
  have hfit_mul : Fits w ((1 - (1 - remRcs)) * (!ces.isEmpty).toNat) := fits_64 hw (by pm_omega)
  pm_csym_end_ns hbTl [probeTail, ldScr] [hA.2.2.1, hs15', hu3, hxA', hxS'] => c2 hqTl hrTl hmTl
  exact ⟨appendSt17_csym hA hqTl hrTl hmTl, hmTl.trans hm1,
    (csym_reg_keep hrTl xA).trans hxA', (csym_reg_keep hrTl xS).trans hxS',
    by cases remRcs <;> cases ces <;> (csym_reg hrTl [hA.2.2.1, hs15', hu3]; try simp),
    by csym_reg hrTl []⟩

private theorem zipSrkStep_det (oZ : Nat) (hb : BlockAt p oZ (zipSrkStep oZ)) (A : AppCtx)
    (a q S : Nat) (srk : PublicKey) (srks : List PublicKey) (out : List Bool)
    (hw : 64 ≤ w) (hfS1 : Fits w (S + 1)) (hsrks_le : (srk :: srks).length ≤ A.hp) (hfh_out : Fits w (A.hp + 20 + (out.length + 257)))
    (hsrk : SrkTableAt w A.m1 a A.hp q (srk :: srks)) (hB : A.hp + 20 + (out.length + 257) < B0 := by pm_omega) :
    EDet oZ 103
      (fun c => ASt w A out c ∧ c.data.mem (A.hp + 3) = 0 ∧ c.data.mem (A.hp + 7) = q ∧ c.data.mem (A.hp + 15) = (srk :: srks).length ∧ c.data.regs xA = a ∧ c.data.regs xS = S)
      (fun _ c' => ASt w A (out ++ ([true] ++ BitCodec.encode srk)) c' ∧ c'.data.mem (A.hp + 3) = 0 ∧
        c'.data.mem (A.hp + 7) = A.m1 (q + 2) ∧ c'.data.mem (A.hp + 15) = srks.length ∧ c'.data.regs xA = a ∧ c'.data.regs xS = S + 1) 525 := by
  obtain ⟨hq2_lt, hsl_srk, _⟩ := hsrk; have hsrk_len : (BitCodec.encode srk).length = 256 := encode_pk_len srk
  let preZ : RIs := ([.const u5 1, .bin .add u1 xS u5] : RIs) ++ stScr 2 u1 ++ (ldScr 15 u1 ++ ([.const u5 1, .bin .sub u1 u1 u5] : RIs) ++ stScr 15 u1)
  let ldSrk : RIs := ldScr 7 u1 ++ ([.const u5 1, .bin .add u2 u1 u5, .load xS u2, .const u5 2, .bin .add u2 u1 u5, .load u2 u2] : RIs) ++ stScr 7 u2
  have hb' : BlockAt p oZ (preZ ++ (emitTrue17Code ++ (ldSrk ++ (copyRaw256Code (oZ + 42) ++ ldScr 2 xS)))) := by
    unfold zipSrkStep at hb; simpa only [preZ, ldSrk, List.append_assoc] using hb
  det_split! hb' => [hbPre, hbT17, hbLdSrk, hbCp, hbLd2]
  have hfh20 : Fits w (A.hp + 20) := fits_mono hfh_out (by pm_omega)
  let out1 := out ++ [true]; let out2 := out1 ++ BitCodec.encode srk
  have hout1 : out1.length = out.length + 1 := by simp [out1]
  have hd0 : out.length / w ≤ out.length := Nat.div_le_self _ _
  have hd256 : (out1.length + 256) / w ≤ out1.length + 256 := Nat.div_le_self _ _
  simp only [List.length_cons] at hsrks_le; refine detTAt_intro fun c0 ⟨hA, hs3, hs7, hs15, hxA, hxS⟩ => ?_
  have hne152 : A.hp + 15 ≠ A.hp + 2 := by pm_omega
  pm_csym_step 13 hbPre [preZ, stScr, ldScr] [hA.2.2.1, hs15, hxS, List.length_cons, Function.update_of_ne hne152] => c1 hqPre hrPre hmPre
  have hm1 : c1.data.mem = Function.update (Function.update c0.data.mem (A.hp + 2) (S + 1)) (A.hp + 15) srks.length := by
    rw [hmPre]; csym_eval [hA.2.2.1, Function.update_of_ne hne152, hs15, hxS, List.length_cons, Nat.add_sub_cancel]
  have hA1 := app_csym_upd2 hA hqPre hrPre hm1
  esr_dstep emitBool17_detT (oZ + 13) true (by simpa using hbT17) A.fp A.hp A.m1 A.q0 out hw (fits_mono hfh_out (by pm_omega)) (fits_mono hfh_out (by pm_omega)) (by pm_omega) | c2 => ⟨hA, hm2, hr2⟩
  have hs2_2 : c2.data.mem (A.hp + 2) = S + 1 := (hm2 (A.hp + 2) (by pm_omega)).trans (by rw [hm1, Function.update_of_ne (by pm_omega), Function.update_self])
  have hs3_2 : c2.data.mem (A.hp + 3) = 0 := (hm2 (A.hp + 3) (by pm_omega)).trans (by rw [hm1, Function.update_of_ne (by pm_omega), Function.update_of_ne (by pm_omega)]; exact hs3)
  have hs7_2 : c2.data.mem (A.hp + 7) = q := (hm2 (A.hp + 7) (by pm_omega)).trans (by rw [hm1, Function.update_of_ne (by pm_omega), Function.update_of_ne (by pm_omega)]; exact hs7)
  have hs15_2 : c2.data.mem (A.hp + 15) = srks.length := (hm2 (A.hp + 15) (by pm_omega)).trans (by rw [hm1, Function.update_self])
  have hxA2 := (hr2 xA (by decide) (by decide)).trans ((csym_reg_keep hrPre xA).trans hxA)
  have hmq1 := hA.2.2.2.2.2.2.2.2.1 (q + 1) (by pm_omega); have hmq2 := hA.2.2.2.2.2.2.2.2.1 (q + 2) hq2_lt
  pm_csym_step 12 hbLdSrk [ldSrk, ldScr, stScr] [hA.2.2.1, hs7_2] => c3 hqLdSrk hrLdSrk hmLdSrk
  have hm3 : c3.data.mem = Function.update c2.data.mem (A.hp + 7) (A.m1 (q + 2)) := by rw [hmLdSrk]; csym_eval [hA.2.2.1, hs7_2, hmq2]
  have hA3 := app_csym_upd1 hA hqLdSrk hrLdSrk hm3
  have hxA3 : c3.data.regs xA = a := (csym_reg_keep hrLdSrk xA).trans hxA2
  have hxS3 : c3.data.regs xS = A.m1 (q + 1) := by csym_reg hrLdSrk [hA.2.2.1, hs7_2, hmq1]
  esr_dstep copyRaw256_detT (oZ + 42) hbCp A.fp A.hp a (A.m1 (q + 1)) (BitCodec.encode srk) out1 A.m1 A.q0 hw hsrk_len
    (fun i hi => hsl_srk.2.1 i (hsrk_len ▸ hi)) (fun i hi => hsl_srk.2.2 i (hsrk_len ▸ hi)) (by simpa [hsrk_len] using hsl_srk.1)
    (fits_mono hfh_out (by pm_omega)) (fits_mono hfh_out (by pm_omega)) (by pm_omega) | c4 => ⟨hA, hscr4, hxA4, _⟩
  have hs2_4 : c4.data.mem (A.hp + 2) = S + 1 := (hscr4 2 (by decide)).trans (by rw [hm3, Function.update_of_ne (by pm_omega)]; exact hs2_2)
  have hs3_4 : c4.data.mem (A.hp + 3) = 0 := (hscr4 3 (by decide)).trans (by rw [hm3, Function.update_of_ne (by pm_omega)]; exact hs3_2)
  have hs7_4 : c4.data.mem (A.hp + 7) = A.m1 (q + 2) := (hscr4 7 (by decide)).trans (by rw [hm3, Function.update_self])
  have hs15_4 : c4.data.mem (A.hp + 15) = srks.length := (hscr4 15 (by decide)).trans (by rw [hm3, Function.update_of_ne (by pm_omega)]; exact hs15_2)
  pm_csym_end_ns hbLd2 [ldScr] [hA.2.2.1, hs2_4, hxA4] => c5 hqLd2 hrLd2 hmLd2
  exact ⟨by simpa only [out2, out1, List.append_assoc] using appendSt17_csym hA hqLd2 hrLd2 hmLd2,
    by rw [hmLd2]; exact hs3_4, by rw [hmLd2]; exact hs7_4, by rw [hmLd2]; exact hs15_4,
    (csym_reg_keep hrLd2 xA).trans hxA4, by csym_reg hrLd2 [hA.2.2.1, hs2_4]⟩

private theorem stageCLoopTail_det (oB : Nat) (hb : BlockAt p (oB + 113) (copyNatCode (oB + 113) ++ zipProbeCode))
    (A : AppCtx) (a S q n remRcs : Nat) (ces : List Nat) (out : List Bool) (hw : 64 ≤ w) (hfh20 : Fits w (A.hp + 20))
    (hsl_n : SliceAt w A.m1 a A.hp S (BitCodec.encode n)) (hsl_ces : SliceAt w A.m1 a A.hp (S + (BitCodec.encode n).length) (BitCodec.encode ces))
    (hf_n1 : Fits w (out.length + (BitCodec.encode n).length))
    (hf_n2 : Fits w (A.hp + 17 + (out.length + (BitCodec.encode n).length) / w + 1))
    (hB : A.hp + 20 + (out.length + (BitCodec.encode n).length) / w < B0 := by pm_omega) :
    EDet (oB + 113) 204
      (fun c => ASt w A out c ∧ c.data.mem (A.hp + 3) = 0 ∧ c.data.mem (A.hp + 7) = q ∧ c.data.mem (A.hp + 15) = remRcs ∧ c.data.regs xA = a ∧ c.data.regs xS = S)
      (fun _ c' => ASt w A (out ++ BitCodec.encode n) c' ∧ c'.data.mem (A.hp + 3) = 0 ∧ c'.data.mem (A.hp + 7) = q ∧
        c'.data.mem (A.hp + 15) = remRcs ∧ c'.data.regs xA = a ∧ c'.data.regs xS = S + (BitCodec.encode n).length ∧
        c'.data.regs u3 = (if 0 < remRcs && !ces.isEmpty then 1 else 0) ∧ c'.data.regs u4 = 0)
      (54 * ((natToBits n).length / 16) + 827) := by
  det_split hb => [hbCN, hbZP]; refine detTAt_intro fun c0 ⟨hA, hs3, hs7, hs15, hxA, hxS⟩ => ?_
  esr_dstep copyNat_detT (oB + 113) hbCN A.fp A.hp a S n out A.m1 A.q0 hw hsl_n.2.1 hsl_n.2.2 hsl_n.1 hf_n1 hf_n2 (by pm_omega) => ⟨hA, hscr1, hxA1, hxS1⟩
  have hq0 := Nat.zero_le ((out.length + (BitCodec.encode n).length) / w)
  esr_dstep_end zipProbe_det (oB + 300) hbZP A a (S + (BitCodec.encode n).length) remRcs ces (out ++ BitCodec.encode n) hw hfh20 hsl_ces => ⟨hA, hm2, hxA2, hxS2, hu3, hu4⟩
  · exact (hscr1 15 (by decide)).trans hs15
  · exact ⟨hA, mEq hm2 ((hscr1 3 (by decide)).trans hs3), mEq hm2 ((hscr1 7 (by decide)).trans hs7),
      mEq hm2 ((hscr1 15 (by decide)).trans hs15), hxA2, hxS2, hu3, hu4⟩

private theorem stageCLoop_zip_det (oL : Nat) (hb : BlockAt p oL (stageCLoop oL)) (A : AppCtx) (a : Nat) (hw : 64 ≤ w) :
    ∀ (srks : List PublicKey) (ces : List Nat) (q S : Nat) (out : List Bool),
      srks.length ≤ A.hp → SrkTableAt w A.m1 a A.hp q srks → SliceAt w A.m1 a A.hp S (BitCodec.encode ces) →
      Fits w (A.hp + 20 + (out.length + ((srks.zip ces).flatMap fun p => true :: (BitCodec.encode p.1 ++ BitCodec.encode p.2)).length)) →
      A.hp + 20 + (out.length + ((srks.zip ces).flatMap fun p => true :: (BitCodec.encode p.1 ++ BitCodec.encode p.2)).length) < B0 →
      let zipBits := (srks.zip ces).flatMap fun p => true :: (BitCodec.encode p.1 ++ BitCodec.encode p.2)
      EDet oL 319
        (fun c => ASt w A out c ∧ c.data.mem (A.hp + 3) = 0 ∧ c.data.mem (A.hp + 7) = q ∧ c.data.mem (A.hp + 15) = srks.length ∧
          c.data.regs xA = a ∧ c.data.regs xS = S ∧ c.data.regs u3 = (if 0 < srks.length && !ces.isEmpty then 1 else 0) ∧ c.data.regs u4 = 0)
        (fun _ c' => ASt w A (out ++ zipBits) c')
        (864 * ((srks.zip ces).map fun p => 3 + bits p.2 / 256).sum + 1)
  | [], _, _, _, out, _, _, _, _, _ | _ :: _, [], _, _, out, _, _, _, _, _ => by
    obtain ⟨hbr, _, _⟩ := loopParts 317 hb; refine detTAt_intro fun c0 ⟨hA, _, _, _, _, _, hu3, hu4⟩ => ?_
    exact detTAt_loop_done hbr (by simp [condHolds, hu3, hu4]) (by simpa using (show ASt w A out (goto c0 _) from hA)) rfl (by simp)
  | srk :: srks, ce :: ces, q, S, out, hsrks_le, hsrk, hsl_ces, hfh_all, hB_all => by
    obtain ⟨hbr, hbB_raw, hj⟩ := loopParts 317 hb; let oB := oL + 1
    let zero3 : RIs := ([.const u1 0] : RIs) ++ stScr 3 u1
    have hbB' : BlockAt p oB ((ldScr 3 u1 ++ ([.const u4 1] : RIs)) ++
        (iteCode (.eq u1 u4) (zipSrkStep (oB + 5)) zero3 (oB + 4) ++ (copyNatCode (oB + 113) ++ zipProbeCode))) := by
      have hB : BlockAt p oB (stageCLoopBody oB) := hbB_raw; unfold stageCLoopBody at hB; simpa only [zero3, List.append_assoc] using hB
    det_split! hbB' => [hbLd0, hbI, hbTail]; rw [encode_list_cons] at hsl_ces
    have hsl_ce_rest : SliceAt w A.m1 a A.hp (S + 1) (BitCodec.encode ce ++ BitCodec.encode ces) := by
      simpa [List.length_singleton] using hsl_ces.right
    let stepBits := true :: (BitCodec.encode srk ++ BitCodec.encode ce)
    let restBits := (srks.zip ces).flatMap fun x => true :: (BitCodec.encode x.1 ++ BitCodec.encode x.2)
    have hstep_len : stepBits.length = 257 + (BitCodec.encode ce).length := by simp [stepBits, encode_pk_len]; pm_omega
    have hall : ((srk :: srks).zip (ce :: ces)).flatMap (fun x => true :: (BitCodec.encode x.1 ++ BitCodec.encode x.2)) = stepBits ++ restBits := rfl
    rw [hall, List.length_append] at hfh_all hB_all
    have hfh20 : Fits w (A.hp + 20) := fits_mono hfh_all (by pm_omega)
    let outSrk := out ++ ([true] ++ BitCodec.encode srk); have houtSrk : outSrk.length = out.length + 257 := by simp [outSrk, encode_pk_len]
    have hd_cn : (outSrk.length + (BitCodec.encode ce).length) / w ≤ outSrk.length + (BitCodec.encode ce).length := Nat.div_le_self _ _
    have houtStep : outSrk ++ BitCodec.encode ce = out ++ stepBits := by simp [outSrk, stepBits, List.append_assoc]
    have hnb_ce := natToBits_length_le ce
    refine detTAt_intro fun c0 ⟨hA, hs3, hs7, hs15, hxA, hxS, hu3, hu4⟩ => ?_
    refine detTAt_loop_step (tB := 54 * ((natToBits ce).length / 16) + 1358) hbr hj (by simp [condHolds, hu3, hu4]) ?_ rfl
      (by simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]; pm_omega)
    pm_csym_step_ns 4 hbLd0 [ldScr] [hA.2.2.1] => c1 hqLd0 hrLd0 hmLd0
    have hA1 := appendSt17_csym (show ASt w A out (goto c0 (oL + 1)) from hA) hqLd0 hrLd0 hmLd0
    have hu1_1 : c1.data.regs u1 = 0 := by csym_reg hrLd0 [hA.2.2.1, hs3]
    have hu4_1 : c1.data.regs u4 = 1 := by csym_reg hrLd0 []
    have hxA1 : c1.data.regs xA = a := (csym_reg_keep hrLd0 xA).trans hxA
    have hxS1 : c1.data.regs xS = S := (csym_reg_keep hrLd0 xS).trans hxS
    refine detTAt_ite_false_seq (lIte := 109) (tE := 525) hbI (by simp [condHolds, hu1_1, hu4_1]) (fun hbE => ?_)
      (by pm_omega) (by simp only [zipSrkStep_length, zero3, List.length_append, List.length_cons, List.length_nil, stScr_length]) (by pm_omega) (by pm_omega)
    esr_dstep_end zipSrkStep_det (oB + 5) hbE A a q S srk srks out hw (fits_mono hsl_ce_rest.1 (by pm_omega)) hsrks_le
      (fits_mono hfh_all (by rw [hstep_len]; pm_omega)) hsrk (by rw [hstep_len] at hB_all; pm_omega) => ⟨hA, hs3', hs7', hs15', hxA', hxS'⟩
    · exact mEq hmLd0 hs3
    · exact mEq hmLd0 hs7
    · exact mEq hmLd0 hs15
    esr_dstep_end stageCLoopTail_det oB hbTail A a (S + 1) (A.m1 (q + 2)) ce srks.length ces outSrk hw hfh20 hsl_ce_rest.left hsl_ce_rest.right
      (fits_mono hfh_all (by rw [houtSrk, hstep_len]; pm_omega)) (fits_mono hfh_all (by rw [houtSrk] at hd_cn; rw [houtSrk, hstep_len]; pm_omega))
      (by rw [houtSrk] at hd_cn ⊢; pm_omega) => ⟨hA, hs3'', hs7'', hs15'', hxA'', hxS'', hu3'', hu4''⟩
    exact sTBe (stageCLoop_zip_det oL hb A a hw srks ces (A.m1 (q + 2)) (S + 1 + (BitCodec.encode ce).length) (out ++ stepBits)
        (by simp only [List.length_cons] at hsrks_le; pm_omega) hsrk.2.2 hsl_ce_rest.right
        (by simpa only [List.length_append, Nat.add_assoc] using hfh_all) (by simpa only [List.length_append, Nat.add_assoc] using hB_all))
      ⟨houtStep ▸ hA, hs3'', hs7'', hs15'', hxA'', hxS'', hu3'', hu4''⟩
      (fun _ hA_end => by simpa only [hall, List.append_assoc] using hA_end) rfl (by pm_omega) (by simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]; pm_omega)

private theorem stageC_core_detT (dst o : Nat) (hb : BlockAt p o (stageCCode dst o))
    (fp hp0 hb0 q0 a_g S_ep : Nat) (m1 : Nat → Nat) (isB : Bool) (wireBytes : List (BitVec 8))
    (out : BinState) (ep : Nat) (srks : List PublicKey) (ces : List Nat) (tblSz : Nat)
    (hw : 64 ≤ w) (hfp_dst : fp + dst < hp0) (hhb : hb0 ≤ hp0) (hsrks_le : srks.length ≤ hp0 + 16 + tblSz)
    (hsrk : SrkTableAt w m1 a_g (hp0 + 16 + tblSz) (hp0 + 16) srks)
    (hsl_ep : SliceAt w m1 a_g (hp0 + 16 + tblSz) S_ep (BitCodec.encode ep ++ BitCodec.encode ces))
    (hbs_eq : (isB :: fl (wireBytes.take recCapBytes) ++ [false]) ++ BitCodec.encode ep ++
      ((srks.zip ces).flatMap fun p => true :: (BitCodec.encode p.1 ++ BitCodec.encode p.2)) ++ [false] = BitCodec.encode out)
    (hbin : out.epochs.epoch = ep ∧ out.epochs.chains = srks.zip ces)
    (hfhC : Fits w ((hp0 + 16 + tblSz) + 20 + (BitCodec.encode out).length))
    (hB : (hp0 + 16 + tblSz) + 20 + (BitCodec.encode out).length < B0) :
    let hp1 := hp0 + 16 + tblSz; let bs_out := BitCodec.encode out
    EDet o 375
      (fun c => RecOutSt w fp hp1 m1 q0 isB wireBytes c ∧ c.data.mem (hp1 + 7) = hp0 + 16 ∧
        c.data.mem (hp1 + 15) = srks.length ∧ c.data.regs xA = a_g ∧ c.data.regs xS = S_ep)
      (fun _ c' => c'.queries = q0 ∧ c'.data.regs regFp = fp ∧ c'.data.regs regHp = hp1 + 17 + wordsFor w bs_out.length ∧
        (∀ x, x < hp1 → x ≠ fp + dst → c'.data.mem x = m1 x) ∧ 0 < hp1 + 16 ∧ Fits w bs_out.length ∧
        BlobAt w c'.data.mem hb0 (c'.data.regs regHp) (hp1 + 16) bs_out ∧ c'.data.mem (fp + dst) = hp1 + 16) (864 * binStIo out) := by
  intro hp1 bs_out; let A : AppCtx := ⟨fp, hp1, m1, q0⟩
  change Fits w (hp1 + 20 + bs_out.length) at hfhC; change hp1 + 20 + bs_out.length < B0 at hB
  let zipBits := (srks.zip ces).flatMap fun p => true :: (BitCodec.encode p.1 ++ BitCodec.encode p.2)
  let out0 := isB :: fl (wireBytes.take recCapBytes); let out1 := out0 ++ [false]
  let out2 := out1 ++ BitCodec.encode ep ++ zipBits; let out3 := out2 ++ [false]
  have hbs_len : out3.length = bs_out.length := congrArg List.length hbs_eq
  have hout3 : bs_out.length = out1.length + (BitCodec.encode ep).length + zipBits.length + 1 := by
    rw [← hbs_len]; simp only [out3, out2, List.length_append, List.length_singleton]
  have hout1 : out1.length = out0.length + 1 := by simp only [out1, List.length_append, List.length_singleton]
  have hout2 : out2.length + 1 = bs_out.length := by rw [← hbs_len]; simp only [out3, List.length_append, List.length_singleton]
  have hbs_pos : 1 ≤ bs_out.length := by pm_omega
  let initC : RIs := ([.const u1 1] : RIs) ++ stScr 3 u1 ++ ([.const u3 1, .const u4 0] : RIs)
  have hb' : BlockAt p o (emitFalse17Code ++ (initC ++ (stageCLoop (o + 23) ++ (emitFalse17Code ++ append17FinCode dst)))) := by
    unfold stageCCode at hb; simpa only [initC, List.append_assoc] using hb
  det_split! hb' => [hbF1, hbInit, hbLoop, hbF2, hbFin]
  obtain ⟨hbrL, hbB_raw, hjL⟩ := loopParts 317 hbLoop; let oB := o + 24
  let zero3 : RIs := ([.const u1 0] : RIs) ++ stScr 3 u1
  have hbB' : BlockAt p oB ((ldScr 3 u1 ++ ([.const u4 1] : RIs)) ++
      (iteCode (.eq u1 u4) (zipSrkStep (oB + 5)) zero3 (oB + 4) ++ (copyNatCode (oB + 113) ++ zipProbeCode))) := by
    have hB' : BlockAt p oB (stageCLoopBody oB) := hbB_raw; unfold stageCLoopBody at hB'; simpa only [zero3, List.append_assoc] using hB'
  det_split! hbB' => [hbLd0, hbI, hbTail]
  have hd0 : out0.length / w ≤ out0.length := Nat.div_le_self _ _
  have hdep : (out1.length + (BitCodec.encode ep).length) / w ≤ out1.length + (BitCodec.encode ep).length := Nat.div_le_self _ _
  have hd2 : out2.length / w ≤ out2.length := Nat.div_le_self _ _
  have hdf : (bs_out.length - 1) / w ≤ bs_out.length - 1 := Nat.div_le_self _ _
  have hfh20 : Fits w (hp1 + 20) := fits_mono hfhC (by pm_omega)
  have hB20 : hp1 + 16 < B0 := by pm_omega
  have hnb_ep := natToBits_length_le ep
  let TL : Nat := 54 * ((natToBits ep).length / 16) + 840 + 864 * ((srks.zip ces).map fun p => 3 + bits p.2 / 256).sum
  have htime : 17 + 6 + TL + 17 + 16 ≤ 864 * binStIo out := by unfold binStIo; rw [hbin.1, hbin.2]; dsimp only [TL]; pm_omega
  refine detTAt_intro fun c0 ⟨hR, hs7, hs15, hxA, hxS⟩ => ?_
  refine detTAt_mono (T := 17 + 6 + TL + 17 + 16) ?_ (fun _ h => h) rfl htime le_rfl
  refine sTB (emitBool17_detT (spec := spec) (M := M) o B0 false hbF1 fp hp1 m1 q0 out0 hw
      (fits_mono hfhC (by pm_omega)) (fits_mono hfhC (by pm_omega)) (by pm_omega)) hR.1 (fun c1 ⟨hA1, hm1, hr1⟩ => ?_) rfl (by pm_omega) (by pm_omega)
  pm_csym_step 6 hbInit [initC, stScr] [hA1.2.2.1] => c2 hq2 hrInit hmInit
  have hm2 : c2.data.mem = Function.update c1.data.mem (hp1 + 3) 1 := by rw [hmInit]; csym_eval [hA1.2.2.1]
  have hA2 : ASt w A out1 c2 := app_csym_upd1 hA1 hq2 hrInit hm2
  have hs7_2 : c2.data.mem (hp1 + 7) = hp0 + 16 := by rw [hm2, Function.update_of_ne (by pm_omega)]; exact (hm1 _ (by pm_omega)).trans hs7
  have hs15_2 : c2.data.mem (hp1 + 15) = srks.length := by rw [hm2, Function.update_of_ne (by pm_omega)]; exact (hm1 _ (by pm_omega)).trans hs15
  have hxA2 : c2.data.regs xA = a_g := (csym_reg_keep hrInit xA).trans ((hr1 xA (by decide) (by decide)).trans hxA)
  have hxS2 : c2.data.regs xS = S_ep := (csym_reg_keep hrInit xS).trans ((hr1 xS (by decide) (by decide)).trans hxS)
  have hu3_2 : c2.data.regs u3 = 1 := by csym_reg hrInit []
  have hu4_2 : c2.data.regs u4 = 0 := by csym_reg hrInit []
  refine detTAt_seq (la := 319) (tA := TL) ?_ (by pm_omega) (by dsimp only [TL]; pm_omega)
  refine detTAt_loop_step (tB := 54 * ((natToBits ep).length / 16) + 837) hbrL hjL (by simp [condHolds, hu3_2, hu4_2]) ?_ rfl (by dsimp only [TL]; pm_omega)
  have hHp2 : c2.data.regs regHp = hp1 := hA2.2.2.1
  pm_csym_step_ns 4 hbLd0 [ldScr] [hHp2] => c3 hq3 hrLd0 hmLd0
  have hA3 : ASt w A out1 c3 := appendSt17_csym (show ASt w A out1 (goto c2 (o + 24)) from hA2) hq3 hrLd0 hmLd0
  have hu1_3 : c3.data.regs u1 = 1 := by csym_reg hrLd0 [hHp2, show c2.data.mem (hp1 + 3) = 1 by rw [hm2, Function.update_self]]
  have hu4_3 : c3.data.regs u4 = 1 := by csym_reg hrLd0 []
  have hxA3 : c3.data.regs xA = a_g := (csym_reg_keep hrLd0 xA).trans hxA2
  have hxS3 : c3.data.regs xS = S_ep := (csym_reg_keep hrLd0 xS).trans hxS2
  refine detTAt_ite_true_seq (lIte := 109) (tT := 4) hbI (by simp [condHolds, hu1_3, hu4_3]) (fun hbZ => ?_)
    (by pm_omega) (by simp only [zipSrkStep_length, zero3, List.length_append, List.length_cons, List.length_nil, stScr_length]) (by pm_omega) (by pm_omega)
  rw [zipSrkStep_length] at hbZ ⊢
  have hHp3 : c3.data.regs regHp = hp1 := hA3.2.2.1
  have hzero3 : zero3.length = 4 := rfl
  pm_csym_end hbZ [zero3, stScr] [hHp3] => c4 hq4 hrZ hmZ
  have hm4 : c4.data.mem = Function.update c2.data.mem (hp1 + 3) 0 := by rw [hmZ]; csym_eval [hHp3, hmLd0]
  have hA4 : ASt w A out1 c4 := app_csym_upd1 (s := 3) (v := 0) (show ASt w A out1 (goto c3 _) from hA3) hq4 hrZ (by rw [hmZ]; csym_eval [hHp3]; rfl)
  have hxA4 : c4.data.regs xA = a_g := (csym_reg_keep hrZ xA).trans hxA3
  have hxS4 : c4.data.regs xS = S_ep := (csym_reg_keep hrZ xS).trans hxS3
  esr_dstep_end stageCLoopTail_det oB hbTail A a_g S_ep (hp0 + 16) ep srks.length ces out1 hw hfh20 hsl_ep.left hsl_ep.right
    (fits_mono hfhC (by pm_omega)) (fits_mono hfhC (by dsimp only [A]; pm_omega)) (by dsimp only [A]; pm_omega) => ⟨hA5, hs3_5, hs7_5, hs15_5, hxA5, hxS5, hu3_5, hu4_5⟩
  · change c4.data.mem (hp1 + 3) = 0; rw [hm4, Function.update_self]
  · change c4.data.mem (hp1 + 7) = hp0 + 16; rw [hm4, Function.update_of_ne (by pm_omega)]; exact hs7_2
  · change c4.data.mem (hp1 + 15) = srks.length; rw [hm4, Function.update_of_ne (by pm_omega)]; exact hs15_2
  have hzb : (List.flatMap (fun p => true :: (BitCodec.encode p.1 ++ BitCodec.encode p.2)) (srks.zip ces)).length = zipBits.length := rfl
  refine sTBe (stageCLoop_zip_det (spec := spec) (M := M) (o + 23) hbLoop A a_g hw srks ces (hp0 + 16)
      (S_ep + (BitCodec.encode ep).length) (out1 ++ BitCodec.encode ep) hsrks_le hsrk hsl_ep.right
      (fits_mono hfhC (by dsimp only [A]; simp only [List.length_append]; pm_omega)) (by dsimp only [A]; simp only [List.length_append]; pm_omega))
    ⟨hA5, hs3_5, hs7_5, hs15_5, hxA5, hxS5, hu3_5, hu4_5⟩ (fun _ hA6 => ?_) rfl (by pm_omega) (by dsimp only [TL]; pm_omega)
  refine sTB (emitBool17_detT (spec := spec) (M := M) (o + 342) B0 false hbF2 fp hp1 m1 q0 out2 hw
      (fits_mono hfhC (by pm_omega)) (fits_mono hfhC (by pm_omega)) (by pm_omega)) hA6 (fun _ ⟨hA7, _, _⟩ => ?_) rfl (by pm_omega) (by pm_omega)
  exact sTe (append17Fin_detT (spec := spec) (M := M) (o + 359) dst B0 hbFin fp hp1 hb0 m1 q0 bs_out hw
      hbs_pos (fits_mono hfhC (by pm_omega)) (fits_mono hfhC (by pm_omega)) (by dsimp only [hp1]; pm_omega) (by dsimp only [hp1]; pm_omega)
      (fits_mono hfhC (by pm_omega)) (by pm_omega))
    ((show out2 ++ [false] = bs_out from hbs_eq) ▸ hA7) (fun _ h => h) rfl (by pm_omega) (by pm_omega)

end Helpers

/-- Combined Stage (b) + Stage (c) touched-deterministic specification (`3036` instructions,
`≤ 29350000 + 775 * ghostStIo g + 864 * binStIo out` steps) from `StageBCPre`. -/
theorem stageBC_detT {ℓ : Nat} {Pt : Type} (dst o B0 : Nat) (hb : BlockAt p o (stageBCCode dst o))
    (fp hp0 hb0 q0 pGhost pEk pKem : Nat) (m0 : Nat → Nat)
    (regIdA regIdB bobRemoteRegId : BitVec 32)
    (hdr : (hdrT (ℓ := ℓ) (Pt := Pt)).denote) (g : GhostState Bytes)
    (hw : 64 ≤ w) (hfp_dst : fp + dst < hp0) (hhb : hb0 ≤ hp0)
    (hbEk : BlobAt w m0 hb0 hp0 pEk (BitCodec.encode (ofU8 hdr.2.1)))
    (hfEk : Fits w (9 * (ofU8 hdr.2.1).length + 1))
    (hbKem : BlobAt w m0 hb0 hp0 pKem (BitCodec.encode (ofU8 hdr.2.2.2.2.2)))
    (hfKem : Fits w (9 * (ofU8 hdr.2.2.2.2.2).length + 1))
    (hbGhost : BlobAt w m0 hb0 hp0 pGhost (BitCodec.encode g))
    (hfGhost : Fits w (BitCodec.encode g).length)
    (hfhB : Fits w (hp0 + 16 + tblSize g.session.receiverChains + 108020))
    (hfhC : Fits w ((hp0 + 16 + tblSize g.session.receiverChains) + 20 +
      (BitCodec.encode (e2eEncodeSessionRecord ((regIdA, (regIdB, (bobRemoteRegId, hdr))), g))).length))
    (hB1 : hp0 + 16 + tblSize g.session.receiverChains + 108020 < B0)
    (hB2 : (hp0 + 16 + tblSize g.session.receiverChains) + 20 +
      (BitCodec.encode (e2eEncodeSessionRecord ((regIdA, (regIdB, (bobRemoteRegId, hdr))), g))).length < B0) :
    let hp1 := hp0 + 16 + tblSize g.session.receiverChains
    let ek := ofU8 hdr.2.1
    let kem := ofU8 hdr.2.2.2.2.2
    let ek32 := ek.take 32 ++ List.replicate (32 - ek.length) 0#8
    let kem1568 := kem.take 1568 ++ List.replicate (1568 - kem.length) 0#8
    let spkU := hdr.2.2.1.toNat
    let opkOpt := hdr.2.2.2.1.map UInt32.toNat
    let pqspkU := hdr.2.2.2.2.1.toNat
    let totLen := (sessWireBody regIdA.toNat regIdB.toNat bobRemoteRegId.toNat
      spkU pqspkU opkOpt ek32 kem1568 g).length
    let isB := partyToBool g.party
    let mode := if !g.session.pendingPreKey then 0 else if isB then 1 else 2
    let remReg := if isB then bobRemoteRegId.toNat else regIdB.toNat
    let locReg := if isB then regIdB.toNat else regIdA.toNat
    let remBits := match g.session.remoteIdentity with | none => 1 | some _ => 257
    let S_rcs := 1 + 288 + remBits + 288 + (BitCodec.encode g.session.senderChain).length
    let out := e2eEncodeSessionRecord ((regIdA, (regIdB, (bobRemoteRegId, hdr))), g)
    let bs_out := BitCodec.encode out
    ∃ gBC, DetB (spec := spec) w M p o 3036
      (fun c => Nonempty (Stage0APost w fp hp0 hp1 m0 q0 (pGhost + 1) totLen isB pEk pKem mode
        remReg locReg spkU opkOpt pqspkU g.session.receiverChains S_rcs c))
      gBC
      (fun c c' => (c'.queries = q0 ∧ c'.data.regs regFp = fp ∧
        c'.data.regs regHp = hp1 + 17 + wordsFor w bs_out.length ∧
        (∀ x, x < hp0 → x ≠ fp + dst → c'.data.mem x = m0 x) ∧
        0 < hp1 + 16 ∧ Fits w bs_out.length ∧
        BlobAt w c'.data.mem hb0 (c'.data.regs regHp) (hp1 + 16) bs_out ∧
        c'.data.mem (fp + dst) = hp1 + 16) ∧ TouchedBelow B0 c c')
      (29350000 + 775 * ghostStIo g + 864 * binStIo out) := by
  intro hp1 ek kem ek32 kem1568 spkU opkOpt pqspkU totLen isB mode remReg locReg remBits S_rcs out bs_out
  have hw0 : 0 < w := by pm_omega
  let a_g := pGhost + 1
  let S_sc := 1 + 288 + remBits + 288
  let S_pend := S_rcs + (BitCodec.encode g.session.receiverChains).length
  let S_ep := S_pend + 1 + 9 * g.session.pqRatchetState.length + 1
  let wireBytes := encodeRecordUnderExtras (e2eRecordExtras regIdA regIdB bobRemoteRegId (hdrOfV hdr)) g
  let srks := g.session.receiverChains.map (·.senderRatchetKey)
  change Fits w (hp1 + 20 + bs_out.length) at hfhC
  det_split hb [stageBCCode] => [hbB, hbC]; det_split hbB [stageBCode] => [hblk0, hb1, hb23, hb4]
  have hopk_lt : ∀ u, opkOpt = some u → u < 2 ^ 32 := fun u hu => by rcases ho : hdr.2.2.2.1 with _ | v <;> simp [opkOpt, ho] at hu; exact hu ▸ v.toBitVec.isLt
  have hremR_lt : remReg < 2 ^ 32 := by dsimp only [remReg]; cases isB <;> [exact regIdB.isLt; exact bobRemoteRegId.isLt]
  have hlocR_lt : locReg < 2 ^ 32 := by dsimp only [locReg]; cases isB <;> [exact regIdA.isLt; exact regIdB.isLt]
  have hsl0 : SliceAt w m0 a_g hp0 0 (BitCodec.encode g) := SliceAt.of_blob hw0 hbGhost hfGhost
  rw [encode_ghostState_eq] at hsl0
  have hsl1_m0 := hsl0.right; simp only [List.length_singleton, Nat.zero_add] at hsl1_m0
  have hrem_enc : (BitCodec.encode g.session.remoteIdentity).length = remBits := by
    dsimp only [remBits]; cases g.session.remoteIdentity <;> simp [encode_opt_none, encode_opt_some, encode_idKey_len]
  have hsl2_m0 : SliceAt w m0 a_g hp0 S_sc (BitCodec.encode g.session.senderChain ++ (BitCodec.encode g.session.receiverChains ++
      ([g.session.pendingPreKey] ++ ((fl g.session.pqRatchetState ++ [false]) ++ (BitCodec.encode g.epoch ++ BitCodec.encode g.chainEpochs))))) := by
    simpa [S_sc, encode_bv_length, encode_idKey_len, hrem_enc, Nat.add_assoc] using hsl1_m0.right.right.right.right.right
  have hsl_rcs_m0 := hsl2_m0.right; have hsl_ep_m0 : SliceAt w m0 a_g hp0 S_ep (BitCodec.encode g.epoch ++ BitCodec.encode g.chainEpochs) := by
    simpa [S_ep, S_pend, S_rcs, S_sc, List.length_append, fl_length, List.length_singleton, Nat.add_assoc] using hsl_rcs_m0.right.right.right
  let xs0 := 0x0a#8 :: leb (totLen % 2 ^ 64)
  let outB1 := u32Fld 0x08#8 g.session.sessionVersion.toNat ++ ([0x12#8, 0x21#8, 0x05#8] ++ g.session.localIdentity.publicKey.bytes.toList) ++
    (match g.session.remoteIdentity with | none => [] | some r => [0x1a#8, 0x21#8, 0x05#8] ++ r.publicKey.bytes.toList) ++
    ([0x22#8, 0x20#8] ++ keyToBytes32 g.session.rootKey) ++ u32Fld 0x28#8 g.session.previousCounter.toNat
  let xs1 := xs0 ++ outB1; let outB23 := scWireOut g.session.senderChain ++ (g.session.receiverChains.map fun rc => lenFld 0x3a#8 (rcWireBody rc)).flatten; let xs2 := xs1 ++ outB23
  let outB4 := pendWireOut isB g.session.pendingPreKey spkU opkOpt ek32 ++ u32Fld 0x50#8 remReg ++ u32Fld 0x58#8 locReg ++
    ([0x6a#8, 0x21#8, 0x05#8] ++ ek32) ++ kybWireOut isB g.session.pendingPreKey pqspkU kem1568 ++ bytesFld 0x7a#8 g.session.pqRatchetState
  have hwire : xs2 ++ outB4 = wireBytes := by
    dsimp only [wireBytes]; rw [← lenFld_sessWireBody_eq (ℓ := ℓ) (Pt := Pt) regIdA regIdB bobRemoteRegId hdr g]
    have hbody := outB1234_eq_sessWireBody regIdA.toNat regIdB.toNat bobRemoteRegId.toNat spkU pqspkU opkOpt ek32 kem1568 g
    calc xs2 ++ outB4 = xs0 ++ (outB1 ++ outB23 ++ outB4) := by dsimp only [xs2, xs1]; simp only [List.append_assoc]
      _ = lenFld 0x0a#8 (sessWireBody regIdA.toNat regIdB.toNat bobRemoteRegId.toNat spkU pqspkU opkOpt ek32 kem1568 g) := by
        rw [hbody]; dsimp only [xs0, totLen, spkU, opkOpt, pqspkU, ek, kem, ek32, kem1568]; rw [lenFld]
  have hrem_ch : recCapBytes - (xs2 ++ outB4).length ≤ recCapBytes - xs2.length ∧ recCapBytes - xs2.length ≤ recCapBytes - xs1.length := by
    dsimp only [xs2, xs1]; simp only [List.length_append]; pm_omega
  have hio_b : 775 * rcsIoSum g.session.receiverChains + 15 * g.session.pqRatchetState.length ≤ 775 * ghostStIo g := by
    rw [rcsIoSum_eq]; unfold ghostStIo; pm_omega
  have hxS2_eq : 1 + 288 + (if g.session.remoteIdentity.isSome then 257 else 1) + 288 = S_sc := by
    dsimp only [S_sc, remBits]; cases g.session.remoteIdentity <;> rfl
  have houtB1_eq : xs0 ++ (u32Fld 0x08#8 g.session.sessionVersion.toNat ++ ([0x12#8, 0x21#8, 0x05#8] ++ g.session.localIdentity.publicKey.bytes.toList) ++
      (g.session.remoteIdentity.map fun r => [0x1a#8, 0x21#8, 0x05#8] ++ r.publicKey.bytes.toList).getD [] ++
      ([0x22#8, 0x20#8] ++ keyToBytes32 g.session.rootKey) ++ u32Fld 0x28#8 g.session.previousCounter.toNat) = xs1 := by
    dsimp only [xs1, outB1]; cases g.session.remoteIdentity <;> rfl
  have hcap : recCapBytes = 768000 := rfl
  have hsrks_len : srks.length = g.session.receiverChains.length := List.length_map _
  have hsrks_le : srks.length ≤ hp1 := by have := rcs_length_le_tblSize g.session.receiverChains; dsimp only [hp1]; pm_omega
  have hbs_eq : (isB :: fl (wireBytes.take recCapBytes) ++ [false]) ++ BitCodec.encode g.epoch ++
      ((srks.zip g.chainEpochs).flatMap fun p => true :: (BitCodec.encode p.1 ++ BitCodec.encode p.2)) ++ [false] = bs_out := by
    rw [show bs_out = _ from encode_e2eEncodeSessionRecord_eq (ℓ := ℓ) (Pt := Pt) regIdA regIdB bobRemoteRegId hdr g]
    dsimp only [wireBytes, srks, isB]; simp only [List.append_assoc]
  refine detTAt_intro fun c0 ⟨st0⟩ => ?_; have h01 : hp0 ≤ hp1 := by dsimp only [hp1]; pm_omega
  have hmc_eq : ∀ x, x < hp1 → c0.data.mem x = st0.m1 x := fun x hx => st0.hRec.1.2.2.2.2.2.2.2.2.1 x hx
  have hm0_mc : ∀ x, x < hp0 → c0.data.mem x = m0 x := fun x hx => (hmc_eq x (by dsimp only [hp1]; pm_omega)).trans (st0.hm0 x hx)
  have hRc_mc : RcTableAt c0.data.mem (hp0 + 16) S_rcs g.session.receiverChains :=
    st0.hRcTbl.ext (hp0 + 16) S_rcs g.session.receiverChains (fun x _ _ => hmc_eq x (by dsimp only [hp1]; pm_omega))
  have hsrk := srkTableAt_of_rcTableAt hm0_mc (hp0 + 16) S_rcs g.session.receiverChains _ (by dsimp only [hp1]; pm_omega) h01 hRc_mc hsl_rcs_m0
  let C : RecCtx := ⟨fp, hp1, c0.data.mem, q0, isB⟩
  have hRec0 : RSt w C [] c0 := by
    obtain ⟨⟨hq, hFp, hHp, hW, hM, hB, hD, hP, _, hbits, hinv⟩, hrem⟩ := st0.hRec
    exact ⟨⟨hq, hFp, hHp, hW, hM, hB, hD, hP, fun _ _ => rfl, hbits, hinv⟩, hrem⟩
  have hsl1 := (hsl1_m0.ext_mem hm0_mc).mono_hp h01; have hsl2 := (hsl2_m0.ext_mem hm0_mc).mono_hp h01
  refine sTB (segB0_det' (spec := spec) (M := M) (B0 := B0) o hblk0 C a_g totLen 1 hw hfhB)
    ⟨hRec0, st0.s1, st0.s3, st0.hxS⟩ (fun _ ⟨hR, hscr0, hxA0, hxS0⟩ => ?_) rfl (by pm_omega) (by pm_omega)
  refine sTB (segB1_det' (spec := spec) (M := M) (B0 := B0) (o + 68) hb1 C a_g 1 g.session.sessionVersion g.session.previousCounter
      g.session.localIdentity g.session.remoteIdentity g.session.rootKey _ xs0 hw hfhB hsl1)
    ⟨hR, (hscr0.slot 1).trans st0.s1, hxA0, hxS0⟩ (fun _ ⟨hR, hK1, hxA1, hxS1⟩ => ?_) rfl (by pm_omega) (by pm_omega)
  have hK01 : KeepExcl [2, 3, 6] hp1 c0 _ := hscr0.mono.trR hK1
  refine sTB (segB23_det' (spec := spec) (M := M) (B0 := B0) (o + 540) hb23 C a_g (hp0 + 16) S_sc g.session.senderChain
      g.session.receiverChains _ xs1 hw hfhB (by dsimp only [C, hp1]; pm_omega) hRc_mc hsl2)
    ⟨houtB1_eq ▸ hR, (hK01.slot 1).trans st0.s1, (hK1.slot 6).trans ((hscr0.slot 6).trans st0.s6), hxA1, hxS1.trans hxS2_eq⟩
    (fun _ ⟨hR, hK2, _, hxS2⟩ => ?_) rfl (by pm_omega) (by pm_omega)
  have hK02 := hK01.trans hK2
  have hxs2_eq : (xs1 ++ (scWireOut g.session.senderChain ++ (g.session.receiverChains.map fun rc => lenFld 0x3a#8 (rcWireBody rc)).flatten)).length = xs2.length := rfl
  refine sTB (segB4_det' (spec := spec) (M := M) (B0 := B0) (o + 1596) hb4 C hb0 a_g S_pend pEk pKem remReg locReg spkU pqspkU opkOpt
      ek kem g.session.pqRatchetState _ g.session.pendingPreKey xs2 hw hfhB hremR_lt hlocR_lt hdr.2.2.1.toBitVec.isLt
      hdr.2.2.2.2.1.toBitVec.isLt hopk_lt (BlobAt.mono_ext hw0 hbEk hm0_mc h01) hfEk (BlobAt.mono_ext hw0 hbKem hm0_mc h01) hfKem hsl2.right.right)
    ⟨hR, (hK02.slot 1).trans st0.s1, (hK02.slot 4).trans st0.s4, (hK02.slot 5).trans st0.s5, (hK02.slot 8).trans st0.s8,
      (hK02.slot 9).trans st0.s9, (hK02.slot 10).trans st0.s10, (hK02.slot 11).trans st0.s11, (hK02.slot 12).trans st0.s12,
      (hK02.slot 13).trans st0.s13, (hK02.slot 14).trans st0.s14, hxS2⟩
    (fun _ ⟨hR, hK3, hxA3, hxS3⟩ => ?_) rfl (by pm_omega) (by pm_omega)
  have hK03 := hK02.trans hK3
  exact sTBe (stageC_core_detT (spec := spec) (M := M) (B0 := B0) dst (o + 2661) hbC fp hp0 hb0 q0 a_g S_ep c0.data.mem
      isB wireBytes out g.epoch srks g.chainEpochs (tblSize g.session.receiverChains) hw hfp_dst hhb hsrks_le hsrk
      ((hsl_ep_m0.ext_mem hm0_mc).mono_hp h01) hbs_eq ⟨rfl, rfl⟩ hfhC hB2)
    ⟨hwire ▸ hR, (hK03.slot 7).trans st0.s7, ((hK03.slot 15).trans st0.s15).trans hsrks_len.symm, hxA3, hxS3⟩
    (fun _ ⟨hq', hFp', hHp', hmem', hpos', hfbs', hblob', hdst'⟩ =>
      ⟨hq', hFp', hHp', fun x hx hne => (hmem' x (lt_of_lt_of_le hx h01) hne).trans (hm0_mc x hx), hpos', hfbs', hblob', hdst'⟩)
    rfl (by pm_omega) (by dsimp only [out]; pm_omega)

end StageBSpecs

end Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecordStageBC
