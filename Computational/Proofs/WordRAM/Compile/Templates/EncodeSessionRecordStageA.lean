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
# Stage 0 (prologue) and Stage (a) (wire-length & metadata table builder) for `encodeSessionRecord`
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecordStageA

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
  Fits wordsFor unpackWords instBitCodecList)
open _root_.ReductionDsl (partyToBool ghostStIo)
open CryptoGames (Party)
open CryptoGames.LibsignalSession (PublicKey IdentityKey PrivateKey KeyPair ChainKey
  MessageKeyGenerator SenderChain ReceiverChain SessionState GhostState)
open CryptoGames.HMAC (keyToBytes32)
open CryptoVerification.E2E (Bytes)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll execs_queries)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallP smallP_append)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (and_two_pow_sub_one shift_mask_full
  shift_mask_full_lt shift_one_lt)
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (sb)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2
  u3 u4 u5 Keep)
open Computational.Proofs.WordRAM.Compile.Templates.BlobCopy (fl fl_nil fl_length)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Compile.Templates.BytesFin (ProPre)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (fits_64 DetTAt
  detTAt_intro detTAt_done detTAt_mono detTAt_seq detTAt_step_detTB_end detTAt_loop_done
  detTAt_loop_step detTAt_ite_true1 detTAt_ite_false detTAt_ite_true_seq
  detTAt_ite_false_seq csym_reg_keep detT_csym_mk detT_csym_ns_mk sTB sTBe sT sTe)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (TouchedBelow)
open Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec (SymRegs)
open Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecord (leb lebLen leb_lt128
  lebLen_step lebLen_u32 lebLen_mod64 u32Fld u32FldLen i32Fld i32FldLen lenFld bytesFld
  u32Fld_length i32Fld_length lenFld_length sRem recCapBytes AppendSt17 appendSt17_tr_mem
  appendSt17_csym RecOutSt ldScr stScr constByte const32 const256 const768000 maskMod64XACode
  ldScr_length stScr_length constByte_length const32_length const256_length const768000_length
  maskMod64XACode_length append17SetupCode_length emitField17Code_length rdKCode_length
  lebLenCode_length u32FldLenCode_length i32FldLenCode_length append17SetupCode emitField17Code
  rdKCode lebLenCode u32FldLenCode i32FldLenCode DetE u32FldLen_le_6 i32FldLen_le_11 esr_for_det
  csym_regs_keep csym_keep11_ne csym_keep11_excl append17Setup_detT emitField17_detT rdK_detT
  lebLen_detT u32FldLen_detT i32FldLen_detT sp_lebLen sp_rdK sp_u32FldLen sp_i32FldLen
  sp_emitField17)
open Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecordScan (ldScr_detT
  maskMod64XA_detT keyToBytes32_length SliceAt rdBit_of_slice rd32_of_slice encode_pk_len
  encode_idKey_len encode_privKey_len encode_ghostState_eq encode_opt_none encode_opt_some
  encode_senderChain_eq encode_chainKey_eq encode_receiverChain_eq encode_messageKey_eq
  encode_list_nil encode_list_cons mkWireBody rcWireBody MkTableAt tblSize RcTableAt Stage0APost
  sessWireBody sessWireBody_length_lt rdBitCode rdBitCode_length scan1BytesCode
  scan1BytesCode_length mkBodyLenCode mkBodyLenCode_length rdBit_detT scan1Bytes_detT
  mkBodyLen_detT sp_rdBit sp_maskMod64XA sp_scan1Bytes sp_mkBodyLen)
open Computational.Proofs.WordRAM.Compile.AutoCodec.Micro (iteCode iteCode_length loopParts)

local notation "RIs" => List (RAMInstr numRegs)
local syntax "clen " term:max " [" term,* "]" : tactic
local macro_rules
  | `(tactic| clen $d [$ls,*]) => do
    let all ← RamSymExec.SymExec.mkSimpArgs (#[d] ++ ls.getElems) #[
      ``List.length_append, ``List.length_cons, ``List.length_nil]
    `(tactic| simp only [$all,*])

/-! ## 1. Input heap layout (`RecordLayout`) -/

section Layout

@[expose] def rTop (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (fp + (dst + 1))
@[expose] def rLeft (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (rTop m0 fp dst)
@[expose] def rGhost (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (rTop m0 fp dst + 1)
@[expose] def rRegA (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (rLeft m0 fp dst)
@[expose] def rL1 (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (rLeft m0 fp dst + 1)
@[expose] def rRegB (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (rL1 m0 fp dst)
@[expose] def rL2 (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (rL1 m0 fp dst + 1)
@[expose] def rBobR (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (rL2 m0 fp dst)
@[expose] def rH0 (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (rL2 m0 fp dst + 1)
@[expose] def rH1 (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (rH0 m0 fp dst + 1)
@[expose] def rEk (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (rH1 m0 fp dst)
@[expose] def rH2 (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (rH1 m0 fp dst + 1)
@[expose] def rSpk (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (rH2 m0 fp dst)
@[expose] def rH3 (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (rH2 m0 fp dst + 1)
@[expose] def rOpkOpt (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (rH3 m0 fp dst)
@[expose] def rH4 (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (rH3 m0 fp dst + 1)
@[expose] def rPqspk (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (rH4 m0 fp dst)
@[expose] def rKem (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (rH4 m0 fp dst + 1)

/-- Heap pointer invariant for `((regIdA, (regIdB, (bobRemoteRegId, hdr))), g)` at `m0 (fp + (dst + 1))`. -/
structure RecordLayout (w fp hp0 hb0 dst : Nat) (m0 : Nat → Nat)
    (regA regB bobR spkU pqspkU : Nat) (opkOpt : Option Nat)
    (ek kem : List (BitVec 8)) (g : GhostState Bytes) : Prop where
  hdst : fp + (dst + 1) < hb0
  hhb : hb0 ≤ hp0
  htop : rTop m0 fp dst + 2 ≤ hp0
  hleft : rLeft m0 fp dst + 2 ≤ hp0
  hl1 : rL1 m0 fp dst + 2 ≤ hp0
  hl2 : rL2 m0 fp dst + 2 ≤ hp0
  hh0 : rH0 m0 fp dst + 2 ≤ hp0
  hh1 : rH1 m0 fp dst + 2 ≤ hp0
  hh2 : rH2 m0 fp dst + 2 ≤ hp0
  hh3 : rH3 m0 fp dst + 2 ≤ hp0
  hh4 : rH4 m0 fp dst + 2 ≤ hp0
  pRegA : rRegA m0 fp dst + 2 ≤ hp0
  vRegA : regA = m0 (rRegA m0 fp dst + 1) % 2 ^ 32
  pRegB : rRegB m0 fp dst + 2 ≤ hp0
  vRegB : regB = m0 (rRegB m0 fp dst + 1) % 2 ^ 32
  pBobR : rBobR m0 fp dst + 2 ≤ hp0
  vBobR : bobR = m0 (rBobR m0 fp dst + 1) % 2 ^ 32
  pSpk : rSpk m0 fp dst + 2 ≤ hp0
  vSpk : spkU = m0 (rSpk m0 fp dst + 1) % 2 ^ 32
  pPqspk : rPqspk m0 fp dst + 2 ≤ hp0
  vPqspk : pqspkU = m0 (rPqspk m0 fp dst + 1) % 2 ^ 32
  opkNone : opkOpt = none → rOpkOpt m0 fp dst = 0
  opkSome : ∀ u, opkOpt = some u →
    let cOpt := rOpkOpt m0 fp dst
    0 < cOpt ∧ cOpt + 1 ≤ hp0 ∧ m0 cOpt + 2 ≤ hp0 ∧ u = m0 (m0 cOpt + 1) % 2 ^ 32
  bEk : BlobAt w m0 hb0 hp0 (rEk m0 fp dst) (BitCodec.encode ek)
  fEk : Fits w (9 * ek.length + 1)
  bKem : BlobAt w m0 hb0 hp0 (rKem m0 fp dst) (BitCodec.encode kem)
  fKem : Fits w (9 * kem.length + 1)
  bGhost : BlobAt w m0 hb0 hp0 (rGhost m0 fp dst) (BitCodec.encode g)
  fGhost : Fits w (BitCodec.encode g).length

end Layout

/-! ## 2. Code definitions (`prologueCode`, `stageACode`, `stage0ACode`) -/

section CodeDefs

@[expose] def ldArgX (dst : Nat) : List (RAMInstr numRegs) := [.const u1 dst, .const u5 1, .bin .add u1 u1 u5, .bin .add u1 regFp u1, .load xF u1]
@[expose] def maskLoad32E : List (RAMInstr numRegs) := ([.const u5 1, .bin .add u1 u1 u5, .load xA u1] : RIs) ++ const32 u3 ++ ([.bin .shiftLeft u3 u5 u3, .bin .sub u3 u3 u5, .bin .and xA xA u3] : RIs)
@[expose] def pro0Code (w dst : Nat) : List (RAMInstr numRegs) :=
  ([.const u1 1, .const xW w, .bin .sub xMask xW u1, .bin .shiftLeft u2 u1 xMask, .bin .sub xMask u2 u1, .bin .add xMask u2 xMask] : RIs) ++
    ldArgX dst ++ ([.const u5 1, .bin .add u1 xF u5, .load xA u1, .bin .add xA xA u5] : RIs) ++ stScr 1 xA ++ ([.const xS 0] : RIs) ++ rdBitCode ++ stScr 2 u3 ++ ([.copy xB u3] : RIs)
@[expose] def pro1aCode : List (RAMInstr numRegs) :=
  ([.load xF xF, .load u1 xF] : RIs) ++ maskLoad32E ++ ([.copy xE xA] : RIs) ++ ([.const u5 1, .bin .add xF xF u5, .load xF xF, .load u1 xF] : RIs) ++ maskLoad32E ++ ([.copy xD xA] : RIs)
@[expose] def pro1bCode : List (RAMInstr numRegs) :=
  ([.const u5 1, .bin .add xF xF u5, .load xF xF, .load u1 xF] : RIs) ++ maskLoad32E ++
    ([.const u2 1, .bin .sub u2 u2 xB, .bin .mul u3 xB xA, .bin .mul u4 u2 xD, .bin .add u3 u3 u4] : RIs) ++ stScr 9 u3 ++
    ([.bin .mul u3 xB xD, .bin .mul u4 u2 xE, .bin .add u3 u3 u4] : RIs) ++ stScr 10 u3
@[expose] def pro2Code : List (RAMInstr numRegs) :=
  ([.const u5 1, .bin .add xF xF u5, .load xF xF, .bin .add xF xF u5, .load xF xF, .load u1 xF] : RIs) ++ stScr 4 u1 ++
    ([.const u5 1, .bin .add xF xF u5, .load xF xF, .load u1 xF] : RIs) ++ maskLoad32E ++ stScr 11 xA ++ ([.const u5 1, .bin .add xF xF u5, .load xF xF, .load u1 xF, .const u4 0] : RIs)
@[expose] def pro3Code (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.eq u1 u4) (([.load u1 u1] : RIs) ++ maskLoad32E ++ ([.const u2 1] : RIs) ++ stScr 12 u2 ++ stScr 13 xA) (([.const u2 0] : RIs) ++ stScr 12 u2 ++ stScr 13 u2) o
@[expose] def pro4Code : List (RAMInstr numRegs) :=
  ([.const u5 1, .bin .add xF xF u5, .load xF xF, .load u1 xF] : RIs) ++ maskLoad32E ++ stScr 14 xA ++ ([.const u5 1, .bin .add u1 xF u5, .load u1 u1] : RIs) ++ stScr 5 u1 ++
    ([.const u1 0] : RIs) ++ stScr 3 u1 ++ stScr 15 u1 ++ ([.const u1 8, .const u5 8, .bin .add u1 u1 u5, .bin .add u1 regHp u1] : RIs) ++ stScr 6 u1 ++ ldScr 1 xA ++ ([.const xS 1] : RIs)
@[expose] def prologueCode (w dst o : Nat) : List (RAMInstr numRegs) := pro0Code w dst ++ pro1aCode ++ pro1bCode ++ pro2Code ++ pro3Code (o + 119) ++ pro4Code
@[expose] def addTot (r : Fin numRegs) : List (RAMInstr numRegs) := ldScr 3 u1 ++ ([.bin .add u1 u1 r] : RIs) ++ stScr 3 u1
@[expose] def segA1aCode (o : Nat) : List (RAMInstr numRegs) :=
  rdKCode 4 8 ++ ([.copy xA u3] : RIs) ++ u32FldLenCode (o + 28) ++ constByte u2 35#8 ++ ([.bin .add u3 u3 u2] : RIs) ++ addTot u3 ++ ldScr 1 xA ++ const32 u4 ++ const256 u5 ++ ([.bin .add u4 u4 u5, .bin .add xS xS u4] : RIs)
@[expose] def segA1bCode : List (RAMInstr numRegs) :=
  rdBitCode ++ const256 u5 ++ ([.bin .mul u5 u5 u3, .const u4 1, .bin .add u5 u5 u4, .bin .add xS xS u5] : RIs) ++ constByte u2 35#8 ++ ([.bin .mul u2 u2 u3] : RIs) ++ addTot u2 ++ const256 u5 ++ ([.bin .add xS xS u5] : RIs)
@[expose] def segA1cCode (o : Nat) : List (RAMInstr numRegs) :=
  rdKCode 4 8 ++ const32 u5 ++ ([.bin .add xS xS u5, .copy xA u3] : RIs) ++ u32FldLenCode (o + 33) ++ constByte u2 34#8 ++ ([.bin .add u3 u3 u2] : RIs) ++ addTot u3 ++ ldScr 1 xA
@[expose] def segA1Code (o : Nat) : List (RAMInstr numRegs) := segA1aCode o ++ segA1bCode ++ segA1cCode (o + 105)
@[expose] def scSomeArm (oE : Nat) : List (RAMInstr numRegs) :=
  const256 u5 ++ ([.const u2 3, .bin .mul u5 u5 u2, .bin .add xS xS u5] : RIs) ++ rdKCode 4 8 ++ const32 u5 ++ ([.bin .add xS xS u5, .copy xA u3] : RIs) ++ u32FldLenCode (oE + 40) ++ constByte u2 107#8 ++ ([.bin .add u3 u3 u2] : RIs) ++ addTot u3 ++ ldScr 1 xA
@[expose] def segA2Code (o : Nat) : List (RAMInstr numRegs) := rdBitCode ++ ([.const u5 1, .bin .add xS xS u5] : RIs) ++ iteCode (.eq u3 u4) (scSomeArm (o + 12)) [] (o + 11)
@[expose] def mkScanBody (oB : Nat) : List (RAMInstr numRegs) :=
  ([.const u5 1, .bin .add xS xS u5] : RIs) ++ scan1BytesCode (oB + 2) ++ rdKCode 4 8 ++ const32 u5 ++ ([.bin .add xS xS u5] : RIs) ++ mkBodyLenCode (oB + 61) ++
    ldScr 6 u1 ++ ([.store u1 xF, .const u4 1, .bin .add u2 u1 u4, .store u2 xE, .const u4 2, .bin .add u1 u1 u4] : RIs) ++ stScr 6 u1 ++
    ([.copy xA xF] : RIs) ++ maskMod64XACode ++ lebLenCode (oB + 128) ++ ([.const u4 1, .bin .add u3 u3 u4, .bin .add u3 u3 xF] : RIs) ++ ldScr 0 u1 ++ ([.bin .add u1 u1 u3] : RIs) ++ stScr 0 u1 ++ ldScr 1 xA ++ rdBitCode
@[expose] def mkScanLoop (oM : Nat) : List (RAMInstr numRegs) := .branch (.eq u3 u4) (oM + 160 + 2) :: (mkScanBody (oM + 1) ++ ([.jump oM] : RIs))
@[expose] def rcHeadCode : List (RAMInstr numRegs) :=
  ldScr 6 u1 ++ stScr 7 u1 ++ ([.const u4 1, .bin .add u2 xS u4, .bin .add u3 u1 u4, .store u3 u2, .const u4 3, .bin .add u1 u1 u4] : RIs) ++ stScr 6 u1 ++
    ldScr 15 u1 ++ ([.const u4 1, .bin .add u1 u1 u4] : RIs) ++ stScr 15 u1 ++ constByte u1 35#8 ++ stScr 0 u1 ++ const256 u5 ++ ([.const u4 1, .bin .add u5 u5 u4, .bin .add xS xS u5] : RIs) ++ rdBitCode ++ ([.const u5 1, .bin .add xS xS u5] : RIs)
@[expose] def ckSomeArm (oC : Nat) : List (RAMInstr numRegs) :=
  const256 u5 ++ ([.bin .add xS xS u5] : RIs) ++ rdKCode 4 8 ++ const32 u5 ++ ([.bin .add xS xS u5, .copy xA u3] : RIs) ++ u32FldLenCode (oC + 38) ++ constByte u2 36#8 ++ ([.bin .add u2 u2 u3] : RIs) ++ ldScr 0 u1 ++ ([.bin .add u1 u1 u2] : RIs) ++ stScr 0 u1 ++ ldScr 1 xA
@[expose] def rcTailCode (oT : Nat) : List (RAMInstr numRegs) :=
  ([.const u5 1, .bin .add xS xS u5] : RIs) ++ ldScr 0 xF ++ ldScr 7 u1 ++ ldScr 6 u2 ++ ([.store u1 xF, .const u4 2, .bin .add u1 u1 u4, .store u1 u2, .copy xA xF] : RIs) ++
    maskMod64XACode ++ lebLenCode (oT + 25) ++ ([.const u4 1, .bin .add u3 u3 u4, .bin .add u3 u3 xF] : RIs) ++ addTot u3 ++ ldScr 1 xA ++ rdBitCode
@[expose] def rcScanBody (oR : Nat) : List (RAMInstr numRegs) := rcHeadCode ++ iteCode (.eq u3 u4) (ckSomeArm (oR + 50)) [] (oR + 49) ++ rdBitCode ++ mkScanLoop (oR + 130) ++ rcTailCode (oR + 292)
@[expose] def rcScanLoop (oL : Nat) : List (RAMInstr numRegs) := .branch (.eq u3 u4) (oL + 349 + 2) :: (rcScanBody (oL + 1) ++ ([.jump oL] : RIs))
@[expose] def segA3Code (o : Nat) : List (RAMInstr numRegs) := rdBitCode ++ rcScanLoop (o + 9) ++ ([.const u5 1, .bin .add xS xS u5] : RIs)
@[expose] def pendAliceArm (oA : Nat) : List (RAMInstr numRegs) :=
  ([.const u1 2] : RIs) ++ stScr 8 u1 ++ ldScr 12 u2 ++ ([.const u4 0] : RIs) ++
    iteCode (.eq u2 u4) (ldScr 13 xA ++ lebLenCode (oA + 12) ++ ([.const u4 1, .bin .add xF u3 u4] : RIs)) [.const xF 0] (oA + 8) ++
    ldScr 11 xA ++ i32FldLenCode (oA + 29) ++ ([.bin .add xF xF u3] : RIs) ++ ldScr 14 xA ++ u32FldLenCode (oA + 60) ++
    constByte u2 100#8 ++ ([.const u5 4, .bin .shiftLeft u2 u2 u5, .const u5 12, .bin .add u2 u2 u5, .bin .add u2 u2 xF, .bin .add u2 u2 u3] : RIs) ++ addTot u2 ++ ldScr 1 xA
@[expose] def pendBobArm : List (RAMInstr numRegs) := ([.const u1 1] : RIs) ++ stScr 8 u1 ++ constByte u2 37#8 ++ addTot u2
@[expose] def pendTrueArm (oP : Nat) : List (RAMInstr numRegs) := ldScr 2 u2 ++ ([.const u4 0] : RIs) ++ iteCode (.eq u2 u4) pendBobArm (pendAliceArm (oP + 22)) (oP + 4)
@[expose] def segA4Code (o : Nat) : List (RAMInstr numRegs) := rdBitCode ++ ([.const u5 1, .bin .add xS xS u5] : RIs) ++ iteCode (.eq u3 u4) (pendTrueArm (o + 12)) (([.const u1 0] : RIs) ++ stScr 8 u1) (o + 11)
@[expose] def segA5Code (o : Nat) : List (RAMInstr numRegs) := ldScr 9 xA ++ u32FldLenCode (o + 3) ++ addTot u3 ++ ldScr 10 xA ++ u32FldLenCode (o + 29) ++ constByte u2 35#8 ++ ([.bin .add u3 u3 u2] : RIs) ++ addTot u3 ++ ldScr 1 xA
@[expose] def segA6Code (o : Nat) : List (RAMInstr numRegs) :=
  scan1BytesCode o ++ ([.const u1 0] : RIs) ++ iteCode (.eq xE u1) (([.copy xA xE] : RIs) ++ maskMod64XACode ++ lebLenCode (o + 39) ++ ([.const u4 1, .bin .add u3 u3 u4, .bin .add u3 u3 xE] : RIs) ++ addTot u3) [] (o + 28)
@[expose] def copyScrBody : List (RAMInstr numRegs) := [.bin .add u1 regHp xF, .load u2 u1, .bin .add u1 xE xF, .store u1 u2, .const u5 1, .bin .add xF xF u5]
@[expose] def copyScrLoop (oL : Nat) : List (RAMInstr numRegs) := .branch (.eq xF u4) (oL + 6 + 2) :: (copyScrBody ++ ([.jump oL] : RIs))
@[expose] def segA7Code (w o : Nat) : List (RAMInstr numRegs) :=
  ldScr 6 xE ++ ([.const xF 1, .const u4 8, .const u5 8, .bin .add u4 u4 u5] : RIs) ++ copyScrLoop (o + 7) ++
    ([.const u4 8, .const u5 8, .bin .add u4 u4 u5, .bin .add u4 regHp u4, .const u5 6, .bin .add u1 xE u5, .store u1 u4, .const u5 7, .bin .add u1 xE u5, .store u1 u4, .copy regHp xE] : RIs) ++
    append17SetupCode w ++ ldScr 2 u3 ++ emitField17Code 1 ++ const768000 u1 ++ ([.store regHp u1] : RIs) ++ ldScr 1 xA ++ ([.const xS 1] : RIs)
@[expose] def stageACode (w o : Nat) : List (RAMInstr numRegs) := segA1Code o ++ segA2Code (o + 170) ++ segA3Code (o + 255) ++ segA4Code (o + 617) ++ segA5Code (o + 753) ++ segA6Code (o + 814) ++ segA7Code w (o + 874)
@[expose] def stage0ACode (w dst o : Nat) : List (RAMInstr numRegs) := prologueCode w dst o ++ stageACode w (o + 187)

@[simp] theorem ldArgX_length (dst : Nat) : (ldArgX dst).length = 5 := rfl
@[simp] theorem maskLoad32E_length : maskLoad32E.length = 10 := rfl
@[simp] theorem pro0Code_length (w dst : Nat) : (pro0Code w dst).length = 32 := rfl
@[simp] theorem pro1aCode_length : pro1aCode.length = 28 := rfl
@[simp] theorem pro1bCode_length : pro1bCode.length = 28 := rfl
@[simp] theorem pro2Code_length : pro2Code.length = 31 := rfl
@[simp] theorem pro3Code_length (o : Nat) : (pro3Code o).length = 27 := rfl
@[simp] theorem pro4Code_length : pro4Code.length = 41 := rfl
@[simp] theorem prologueCode_length (w dst o : Nat) : (prologueCode w dst o).length = 187 := by
  clen prologueCode [pro0Code_length, pro1aCode_length, pro1bCode_length, pro2Code_length, pro3Code_length, pro4Code_length]
@[simp] theorem addTot_length (r : Fin numRegs) : (addTot r).length = 7 := rfl
@[simp] theorem segA1aCode_length (o : Nat) : (segA1aCode o).length = 70 := rfl
@[simp] theorem segA1bCode_length : segA1bCode.length = 35 := rfl
@[simp] theorem segA1cCode_length (o : Nat) : (segA1cCode o).length = 65 := rfl
@[simp] theorem segA1Code_length (o : Nat) : (segA1Code o).length = 170 := by clen segA1Code [segA1aCode_length, segA1bCode_length, segA1cCode_length]
@[simp] theorem scSomeArm_length (oE : Nat) : (scSomeArm oE).length = 72 := rfl
@[simp] theorem segA2Code_length (o : Nat) : (segA2Code o).length = 85 := by clen segA2Code [rdBitCode_length, iteCode_length, scSomeArm_length]
@[simp] theorem mkScanBody_length (oB : Nat) : (mkScanBody oB).length = 160 := by
  clen mkScanBody [scan1BytesCode_length, rdKCode_length, const32_length, mkBodyLenCode_length, ldScr_length, stScr_length, maskMod64XACode_length, lebLenCode_length, rdBitCode_length]
@[simp] theorem mkScanLoop_length (oM : Nat) : (mkScanLoop oM).length = 162 := by clen mkScanLoop [mkScanBody_length]
@[simp] theorem rcHeadCode_length : rcHeadCode.length = 49 := rfl
@[simp] theorem ckSomeArm_length (oC : Nat) : (ckSomeArm oC).length = 70 := rfl
@[simp] theorem rcTailCode_length (oT : Nat) : (rcTailCode oT).length = 57 := rfl
@[simp] theorem rcScanBody_length (oR : Nat) : (rcScanBody oR).length = 349 := by
  clen rcScanBody [rcHeadCode_length, iteCode_length, ckSomeArm_length, rdBitCode_length, mkScanLoop_length, rcTailCode_length]
@[simp] theorem rcScanLoop_length (oL : Nat) : (rcScanLoop oL).length = 351 := by clen rcScanLoop [rcScanBody_length]
@[simp] theorem segA3Code_length (o : Nat) : (segA3Code o).length = 362 := by clen segA3Code [rdBitCode_length, rcScanLoop_length]
@[simp] theorem pendAliceArm_length (oA : Nat) : (pendAliceArm oA).length = 97 := rfl
@[simp] theorem pendBobArm_length : pendBobArm.length = 16 := rfl
@[simp] theorem pendTrueArm_length (oP : Nat) : (pendTrueArm oP).length = 119 := by clen pendTrueArm [ldScr_length, iteCode_length, pendBobArm_length, pendAliceArm_length]
@[simp] theorem segA4Code_length (o : Nat) : (segA4Code o).length = 136 := by clen segA4Code [rdBitCode_length, iteCode_length, pendTrueArm_length, stScr_length]
@[simp] theorem segA5Code_length (o : Nat) : (segA5Code o).length = 61 := rfl
@[simp] theorem segA6Code_length (o : Nat) : (segA6Code o).length = 60 := rfl
@[simp] theorem copyScrBody_length : copyScrBody.length = 6 := rfl
@[simp] theorem copyScrLoop_length (oL : Nat) : (copyScrLoop oL).length = 8 := rfl
@[simp] theorem segA7Code_length (w o : Nat) : (segA7Code w o).length = 74 := rfl
@[simp] theorem stageACode_length (w o : Nat) : (stageACode w o).length = 948 := by
  clen stageACode [segA1Code_length, segA2Code_length, segA3Code_length, segA4Code_length, segA5Code_length, segA6Code_length, segA7Code_length]
@[simp] theorem stage0ACode_length (w dst o : Nat) : (stage0ACode w dst o).length = 1135 := by clen stage0ACode [prologueCode_length, stageACode_length]

end CodeDefs

/-! ## 3. `SmallP N` proof -/

section SmallPStage0A

private theorem sp_rdK48 {N : Nat} (hN : 15 ≤ N) : SmallP N (rdKCode 4 8) := sp_rdK hN (by decide) (by decide)

private theorem sp_stage0A_aux {N w dst o : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) (hdst : dst ≤ N) (ho : o + 1135 ≤ N) :
    SmallP N (prologueCode w dst o) ∧ SmallP N (segA1Code (o + 187)) ∧ SmallP N (segA2Code (o + 357)) ∧
    SmallP N (segA3Code (o + 442)) ∧ SmallP N (segA4Code (o + 804)) ∧ SmallP N (segA5Code (o + 940)) ∧
    SmallP N (segA6Code (o + 1001)) ∧ SmallP N (segA7Code w (o + 1061)) := by
  have hS := sp_rdBit hN; have hR := sp_rdK48 hN; have hM := sp_maskMod64XA hN
  refine ⟨by smallP_auto [hS], by smallP_auto [hS, hR, sp_u32FldLen], by smallP_auto [hS, hR, sp_u32FldLen], ?_, ?_,
    by smallP_auto [sp_u32FldLen], by smallP_auto [sp_scan1Bytes, hM, sp_lebLen],
    by smallP_auto [sp_emitField17]⟩
  · have hMk : SmallP N (mkScanLoop (o + 442 + 9 + 1 + 130)) := by smallP_auto [sp_scan1Bytes, hR, sp_mkBodyLen, hM, sp_lebLen, hS]
    have hCk : SmallP N (ckSomeArm (o + 442 + 9 + 1 + 50)) := by smallP_auto [hR, sp_u32FldLen]
    have hTl : SmallP N (rcTailCode (o + 442 + 9 + 1 + 292)) := by smallP_auto [hM, sp_lebLen, hS]
    smallP_auto [hS, hCk, hMk, hTl]
  · have hPA : SmallP N (pendAliceArm (o + 804 + 12 + 22)) := by smallP_auto [sp_lebLen, sp_i32FldLen, sp_u32FldLen]
    smallP_auto [hS, hPA]

theorem sp_stage0A {N w dst o : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) (hdst : dst ≤ N) (ho : o + 1135 ≤ N) : SmallP N (stage0ACode w dst o) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := sp_stage0A_aux (N := N) (w := w) (dst := dst) (o := o) hN hwN hdst ho
  unfold stage0ACode stageACode; simp only [smallP_append, Nat.add_assoc, Nat.reduceAdd]
  exact ⟨h0, ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩⟩

end SmallPStage0A

/-! ## 4. Stage 0 (`prologue_det`) and Stage (a) (`stage0A_det`) proofs -/

section Stage0AProofs

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

section Helpers
variable {B0 : Nat}

local notation "EDet" => DetE spec w M p B0

private abbrev core4Regs : List (Fin numRegs) := [regFp, regHp, xW, xMask]
private abbrev core5Regs : List (Fin numRegs) := [regFp, regHp, xW, xMask, xS]

private structure ScanCtx where
  fp : Nat
  hp0 : Nat
  m0 : Nat → Nat
  q0 : Nat
  a_g : Nat
  isB : Bool
  pEk : Nat
  pKem : Nat
  remReg : Nat
  locReg : Nat
  spkU : Nat
  opkOpt : Option Nat
  pqspkU : Nat

private structure ScanMem (K : ScanCtx) (tot rcPos rcCnt : Nat) (m : Nat → Nat) : Prop where
  lo : ∀ x, x < K.hp0 → m x = K.m0 x
  s1 : m (K.hp0 + 1) = K.a_g
  s2 : m (K.hp0 + 2) = K.isB.toNat
  s3 : m (K.hp0 + 3) = tot
  s4 : m (K.hp0 + 4) = K.pEk
  s5 : m (K.hp0 + 5) = K.pKem
  s6 : m (K.hp0 + 6) = rcPos
  s9 : m (K.hp0 + 9) = K.remReg
  s10 : m (K.hp0 + 10) = K.locReg
  s11 : m (K.hp0 + 11) = K.spkU
  s12 : m (K.hp0 + 12) = (if K.opkOpt.isSome then 1 else 0)
  s13 : m (K.hp0 + 13) = K.opkOpt.getD 0
  s14 : m (K.hp0 + 14) = K.pqspkU
  s15 : m (K.hp0 + 15) = rcCnt

private structure SCore (w : Nat) (K : ScanCtx) (S : Nat) (c : RAMCfg numRegs) : Prop where
  hq : c.queries = K.q0
  hFp : c.data.regs regFp = K.fp
  hHp : c.data.regs regHp = K.hp0
  hW : c.data.regs xW = w
  hM : c.data.regs xMask = 2 ^ w - 1
  hxS : c.data.regs xS = S

private structure SSt (w : Nat) (K : ScanCtx) (S tot rcPos rcCnt : Nat) (c : RAMCfg numRegs) : Prop where
  core : SCore w K S c
  hxA : c.data.regs xA = K.a_g
  mem : ScanMem K tot rcPos rcCnt c.data.mem

private theorem SSt.goto {K : ScanCtx} {S tot rcPos rcCnt o' : Nat} {c : RAMCfg numRegs}
    (h : SSt w K S tot rcPos rcCnt c) : SSt w K S tot rcPos rcCnt (goto c o') :=
  ⟨⟨h.core.hq, h.core.hFp, h.core.hHp, h.core.hW, h.core.hM, h.core.hxS⟩, h.hxA, h.mem⟩

private structure SMem8 (K : ScanCtx) (tot hp1 mode rcCnt : Nat) (rcs : List ReceiverChain) (S_rcs : Nat) (m : Nat → Nat) : Prop where
  mem : ScanMem K tot hp1 rcCnt m
  s8 : m (K.hp0 + 8) = mode
  rc : RcTableAt m (K.hp0 + 16) S_rcs rcs

private theorem ScanMem.upd {K : ScanCtx} {tot tot' rcPos rcPos' rcCnt rcCnt' : Nat} {m m' : Nat → Nat}
    (h : ScanMem K tot rcPos rcCnt m)
    (hk : ∀ z, z < K.hp0 + 16 → z ≠ K.hp0 → z ≠ K.hp0 + 3 → z ≠ K.hp0 + 6 → z ≠ K.hp0 + 7 → z ≠ K.hp0 + 8 → z ≠ K.hp0 + 15 → m' z = m z)
    (hm3 : m' (K.hp0 + 3) = tot') (hm6 : m' (K.hp0 + 6) = rcPos') (hm15 : m' (K.hp0 + 15) = rcCnt') :
    ScanMem K tot' rcPos' rcCnt' m' := by
  have a (k : Nat) (h16 : k < 16 := by decide) (h0 : k ≠ 0 := by decide) (h3 : k ≠ 3 := by decide)
      (h6 : k ≠ 6 := by decide) (h7 : k ≠ 7 := by decide) (h8 : k ≠ 8 := by decide) (h15 : k ≠ 15 := by decide) :=
    hk (K.hp0 + k) (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega)
  exact ⟨fun x hx => (hk x (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega)).trans (h.lo x hx),
    (a 1).trans h.s1, (a 2).trans h.s2, hm3, (a 4).trans h.s4, (a 5).trans h.s5, hm6,
    (a 9).trans h.s9, (a 10).trans h.s10, (a 11).trans h.s11, (a 12).trans h.s12, (a 13).trans h.s13, (a 14).trans h.s14, hm15⟩

private theorem ScanMem.upd0 {K : ScanCtx} {tot rcPos rcCnt v0 : Nat} {m m' : Nat → Nat}
    (h : ScanMem K tot rcPos rcCnt m) (hm : m' = Function.update m K.hp0 v0) : ScanMem K tot rcPos rcCnt m' :=
  h.upd (fun _ _ h0 _ _ _ _ _ => by rw [hm, Function.update_of_ne h0])
    (by rw [hm]; pm_upd_fast; exact h.s3) (by rw [hm]; pm_upd_fast; exact h.s6) (by rw [hm]; pm_upd_fast; exact h.s15)

private theorem ScanMem.upd3 {K : ScanCtx} {tot tot' rcPos rcCnt : Nat} {m m' : Nat → Nat}
    (h : ScanMem K tot rcPos rcCnt m) (hm : m' = Function.update m (K.hp0 + 3) tot') : ScanMem K tot' rcPos rcCnt m' :=
  h.upd (fun _ _ _ h3 _ _ _ _ => by rw [hm, Function.update_of_ne h3])
    (by rw [hm]; pm_upd_fast) (by rw [hm]; pm_upd_fast; exact h.s6) (by rw [hm]; pm_upd_fast; exact h.s15)

private theorem SMem8.upd3 {K : ScanCtx} {tot tot' hp1 mode rcCnt S_rcs : Nat} {rcs : List ReceiverChain} {m m' : Nat → Nat}
    (h : SMem8 K tot hp1 mode rcCnt rcs S_rcs m) (hm : m' = Function.update m (K.hp0 + 3) tot') :
    SMem8 K tot' hp1 mode rcCnt rcs S_rcs m' :=
  ⟨h.mem.upd3 hm, by rw [hm]; pm_upd_fast; exact h.s8,
    h.rc.ext (K.hp0 + 16) S_rcs rcs fun _ _ _ => by rw [hm, Function.update_of_ne (by pm_omega)]⟩

private theorem SCore.csym {K : ScanCtx} {S S' : Nat} {regs : SymRegs numRegs} {c c' : RAMCfg numRegs}
    (hC : SCore w K S c) (hq : c'.queries = c.queries) (hr : c'.data.regs = SymRegs.eval regs c.data)
    (hxS : c'.data.regs xS = S') (hav : core4Regs.all (fun r => !SymRegs.hasReg regs r) = true := by rfl) :
    SCore w K S' c' :=
  let h := csym_regs_keep hr hav
  ⟨hq.trans hC.hq, (h regFp (by decide)).trans hC.hFp, (h regHp (by decide)).trans hC.hHp,
    (h xW (by decide)).trans hC.hW, (h xMask (by decide)).trans hC.hM, hxS⟩

private theorem SCore.csymS {K : ScanCtx} {S : Nat} {regs : SymRegs numRegs} {c c' : RAMCfg numRegs}
    (hC : SCore w K S c) (hq : c'.queries = c.queries) (hr : c'.data.regs = SymRegs.eval regs c.data)
    (hav : core5Regs.all (fun r => !SymRegs.hasReg regs r) = true := by rfl) : SCore w K S c' :=
  let h := csym_regs_keep hr hav
  ⟨hq.trans hC.hq, (h regFp (by decide)).trans hC.hFp, (h regHp (by decide)).trans hC.hHp,
    (h xW (by decide)).trans hC.hW, (h xMask (by decide)).trans hC.hM, (h xS (by decide)).trans hC.hxS⟩

private theorem SCore.k11 {K : ScanCtx} {S S' : Nat} {c c' : RAMCfg numRegs}
    (hC : SCore w K S c) (hq : c'.queries = K.q0) (hxS : c'.data.regs xS = S')
    (hK : ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → i ≠ xS → i ≠ xE → i ≠ xF → c'.data.regs i = c.data.regs i) :
    SCore w K S' c' :=
  ⟨hq, (hK regFp (by decide) (by decide) (by decide) (by decide) (by decide)).trans hC.hFp,
    (hK regHp (by decide) (by decide) (by decide) (by decide) (by decide)).trans hC.hHp,
    (hK xW (by decide) (by decide) (by decide) (by decide) (by decide)).trans hC.hW,
    (hK xMask (by decide) (by decide) (by decide) (by decide) (by decide)).trans hC.hM, hxS⟩

private theorem SSt.of_keep {K : ScanCtx} {S tot rcPos rcCnt : Nat} {c c' : RAMCfg numRegs}
    (hS : SSt w K S tot rcPos rcCnt c) (hq : c'.queries = c.queries) (hm : c'.data.mem = c.data.mem) (hK : Keep c c') :
    SSt w K S tot rcPos rcCnt c' :=
  ⟨hS.core.k11 (hq.trans hS.core.hq) ((hK xS (by decide)).trans hS.core.hxS) (fun i hi _ _ _ _ => hK i hi),
    (hK xA (by decide)).trans hS.hxA, hm.symm ▸ hS.mem⟩

private theorem SSt.csym {K : ScanCtx} {S S' tot rcPos rcCnt : Nat} {regs : SymRegs numRegs} {c c' : RAMCfg numRegs}
    (hS : SSt w K S tot rcPos rcCnt c) (hq : c'.queries = c.queries) (hr : c'.data.regs = SymRegs.eval regs c.data)
    (hm : c'.data.mem = c.data.mem) (hxS : c'.data.regs xS = S')
    (hav : (xA :: core4Regs).all (fun r => !SymRegs.hasReg regs r) = true := by rfl) :
    SSt w K S' tot rcPos rcCnt c' :=
  let h := csym_regs_keep hr hav
  ⟨⟨hq.trans hS.core.hq, (h regFp (by decide)).trans hS.core.hFp, (h regHp (by decide)).trans hS.core.hHp,
    (h xW (by decide)).trans hS.core.hW, (h xMask (by decide)).trans hS.core.hM, hxS⟩,
   (h xA (by decide)).trans hS.hxA, hm.symm ▸ hS.mem⟩

private theorem SSt.csym_upd {K : ScanCtx} {S S' tot tot' rcPos rcPos' rcCnt rcCnt' : Nat} {regs : SymRegs numRegs}
    {c c' : RAMCfg numRegs} (hS : SSt w K S tot rcPos rcCnt c) (hq : c'.queries = c.queries)
    (hr : c'.data.regs = SymRegs.eval regs c.data) (hxS : c'.data.regs xS = S')
    (hk : ∀ z, z < K.hp0 + 16 → z ≠ K.hp0 → z ≠ K.hp0 + 3 → z ≠ K.hp0 + 6 → z ≠ K.hp0 + 7 → z ≠ K.hp0 + 8 → z ≠ K.hp0 + 15 → c'.data.mem z = c.data.mem z)
    (hm3 : c'.data.mem (K.hp0 + 3) = tot') (hm6 : c'.data.mem (K.hp0 + 6) = rcPos') (hm15 : c'.data.mem (K.hp0 + 15) = rcCnt')
    (hav : (xA :: core4Regs).all (fun r => !SymRegs.hasReg regs r) = true := by rfl) :
    SSt w K S' tot' rcPos' rcCnt' c' :=
  let h := csym_regs_keep hr hav
  ⟨⟨hq.trans hS.core.hq, (h regFp (by decide)).trans hS.core.hFp, (h regHp (by decide)).trans hS.core.hHp,
    (h xW (by decide)).trans hS.core.hW, (h xMask (by decide)).trans hS.core.hM, hxS⟩,
   (h xA (by decide)).trans hS.hxA, hS.mem.upd hk hm3 hm6 hm15⟩

private theorem SSt.csym_upd8 {K : ScanCtx} {S tot rcPos rcCnt v8 S_rcs : Nat} {rcs : List ReceiverChain}
    {regs : SymRegs numRegs} {c c' : RAMCfg numRegs} (hS : SSt w K S tot rcPos rcCnt c)
    (hrc : RcTableAt c.data.mem (K.hp0 + 16) S_rcs rcs) (hq : c'.queries = c.queries)
    (hr : c'.data.regs = SymRegs.eval regs c.data) (hm : c'.data.mem = Function.update c.data.mem (K.hp0 + 8) v8)
    (hav : (xA :: core5Regs).all (fun r => !SymRegs.hasReg regs r) = true := by rfl) :
    SSt w K S tot rcPos rcCnt c' ∧ SMem8 K tot rcPos v8 rcCnt rcs S_rcs c'.data.mem := by
  let h := csym_regs_keep hr hav
  have hS' : SSt w K S tot rcPos rcCnt c' :=
    ⟨⟨hq.trans hS.core.hq, (h regFp (by decide)).trans hS.core.hFp, (h regHp (by decide)).trans hS.core.hHp,
      (h xW (by decide)).trans hS.core.hW, (h xMask (by decide)).trans hS.core.hM, (h xS (by decide)).trans hS.core.hxS⟩,
     (h xA (by decide)).trans hS.hxA, hS.mem.upd (fun _ _ _ _ _ _ h8 _ => by rw [hm, Function.update_of_ne h8])
       (by rw [hm]; pm_upd_fast; exact hS.mem.s3) (by rw [hm]; pm_upd_fast; exact hS.mem.s6) (by rw [hm]; pm_upd_fast; exact hS.mem.s15)⟩
  exact ⟨hS', ⟨hS'.mem, by rw [hm]; pm_upd_fast, hrc.ext (K.hp0 + 16) S_rcs rcs fun _ _ _ => by rw [hm, Function.update_of_ne (by pm_omega)]⟩⟩

private theorem slice_opt_tag {α : Type} [BitCodec α] {a hp S : Nat} {m : Nat → Nat} {x? : Option α} {tail : List Bool}
    (hsl : SliceAt w m a hp S (BitCodec.encode x? ++ tail)) : SliceAt w m a hp S [x?.isSome] := by
  cases x? with | none => rw [encode_opt_none] at hsl; simpa using hsl.left | some _ => rw [encode_opt_some] at hsl; simpa using hsl.left.left

private theorem slice_list_tag {α : Type} [BitCodec α] {a hp S : Nat} {m : Nat → Nat} {xs : List α} {tail : List Bool}
    (hsl : SliceAt w m a hp S (BitCodec.encode xs ++ tail)) : SliceAt w m a hp S [!xs.isEmpty] := by
  cases xs with | nil => rw [encode_list_nil] at hsl; simpa using hsl.left | cons _ _ => rw [encode_list_cons, List.append_assoc] at hsl; simpa using hsl.left

private theorem mask32_const_eq : 1 <<< (4 + 4 + (4 + 4) + (4 + 4 + (4 + 4))) - 1 = 4294967295 := by decide
private theorem and_4294967295 (x : Nat) : x &&& 4294967295 = x % 2 ^ 32 := and_two_pow_sub_one x 32
private theorem lebLen_1572_add {d : Nat} (hd : d ≤ 6) : lebLen ((1572 + d) % 2 ^ 64) = 2 := by
  rw [Nat.mod_eq_of_lt (by pm_omega), lebLen_step (by pm_omega), lebLen, leb_lt128 (by pm_omega)]; rfl
private theorem upd_lt_ne {m : Nat → Nat} {b j x v : Nat} (hx : x < b) :
    Function.update m (b + j) v x = m x := Function.update_of_ne (by pm_omega) v m

private theorem scan_rdBit_det (o : Nat) (hb : BlockAt p o rdBitCode) (K : ScanCtx)
    (S tot rcPos rcCnt : Nat) (b : Bool) (hw : 64 ≤ w) (hfp : Fits w K.hp0) (hfS : Fits w S)
    (hsl : SliceAt w K.m0 K.a_g K.hp0 S [b]) (hB : K.hp0 ≤ B0 := by pm_omega) :
    DetB (spec := spec) w M p o 9 (SSt w K S tot rcPos rcCnt) (execs rdBitCode)
      (fun c c' => (SSt w K S tot rcPos rcCnt c' ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs u3 = b.toNat ∧ c'.data.regs u4 = 0 ∧ Keep c c') ∧ TouchedBelow B0 c c') 9 :=
  (rdBit_detT o B0 hb K.a_g S hw (hsl.fits_addr0 (by simp) hfp) hfS (lt_of_lt_of_le (hsl.2.1 S (by simp)) hB)).mono'
    (fun _ hS => ⟨hS.core.hW, hS.core.hM, hS.hxA, hS.core.hxS⟩)
    (fun _ _ hS ⟨⟨hq1, hm1, hK1, hu3, hu4⟩, ht⟩ =>
      ⟨⟨hS.of_keep hq1 hm1 hK1, hm1, hu3.trans (rdBit_of_slice (hsl.ext_mem hS.mem.lo)), hu4, hK1⟩, ht⟩) le_rfl

private theorem scan_rd32_det (o : Nat) (hb : BlockAt p o (rdKCode 4 8)) (K : ScanCtx)
    (S tot rcPos rcCnt : Nat) (v : BitVec 32) (hw : 64 ≤ w) (hfp : Fits w K.hp0)
    (hsl : SliceAt w K.m0 K.a_g K.hp0 S (BitCodec.encode v)) (hB : K.hp0 + 1 ≤ B0 := by pm_omega) :
    DetB (spec := spec) w M p o 27 (SSt w K S tot rcPos rcCnt) (execs (rdKCode 4 8))
      (fun c c' => (SSt w K S tot rcPos rcCnt c' ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs u3 = v.toNat ∧ Keep c c') ∧ TouchedBelow B0 c c') 27 :=
  (rdK_detT o 4 8 B0 hb K.a_g S hw (by decide) (by decide) (by decide)
      (hsl.fits_addr1 (by rw [encode_bv_length]; decide) hfp) (fits_mono hsl.1 (by pm_omega))
      (by have := hsl.2.1 S (by rw [encode_bv_length]; pm_omega); pm_omega)).mono'
    (fun _ hS => ⟨hS.core.hW, hS.core.hM, hS.hxA, hS.core.hxS⟩)
    (fun _ _ hS ⟨⟨hq1, hm1, hK1, hu3⟩, ht⟩ =>
      ⟨⟨hS.of_keep hq1 hm1 hK1, hm1, hu3.trans (rd32_of_slice hw v (hsl.ext_mem hS.mem.lo)), hK1⟩, ht⟩) le_rfl

private theorem scan_rdBitInc_det (o : Nat)
    (hb : BlockAt p o (rdBitCode ++ ([.const u5 1, .bin .add xS xS u5] : RIs))) (K : ScanCtx)
    (S tot rcPos rcCnt : Nat) (b : Bool) (hw : 64 ≤ w) (hfp : Fits w K.hp0)
    (hfS1 : Fits w (S + 1)) (hsl : SliceAt w K.m0 K.a_g K.hp0 S [b]) (hB : K.hp0 ≤ B0 := by pm_omega) :
    EDet o 11 (SSt w K S tot rcPos rcCnt)
      (fun c c' => SSt w K (S + 1) tot rcPos rcCnt c' ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs u3 = b.toNat ∧ c'.data.regs u4 = 0) 11 := by
  det_split hb => [hbR, hbI]; refine detTAt_intro fun c0 hS => ?_
  esr_dstep0 scan_rdBit_det o hbR K S tot rcPos rcCnt b hw hfp (fits_mono hfS1 (by pm_omega)) hsl
    | c1 => ⟨hS1, hm1, hu3, hu4, _⟩
  pm_csym_end_ns hbI [hS1.core.hxS] => c2 hq2 hr2 hm2
  exact ⟨hS1.csym hq2 hr2 hm2 (by csym_reg hr2 [hS1.core.hxS]), hm2.trans hm1,
    (csym_reg_keep hr2 u3).trans hu3, (csym_reg_keep hr2 u4).trans hu4⟩

private theorem scan_scan1_det (o : Nat) (hb : BlockAt p o (scan1BytesCode o)) (K : ScanCtx)
    (S tot rcPos rcCnt : Nat) (bs : List (BitVec 8)) (hw : 64 ≤ w) (hfp : Fits w K.hp0)
    (hsl : SliceAt w K.m0 K.a_g K.hp0 S (fl bs ++ [false])) (hB : K.hp0 ≤ B0 := by pm_omega) :
    EDet o 27 (SSt w K S tot rcPos rcCnt)
      (fun c c' => SSt w K (S + 9 * bs.length + 1) tot rcPos rcCnt c' ∧
        c'.data.mem = c.data.mem ∧ c'.data.regs xE = bs.length) (15 * bs.length + 13) := by
  refine detTAt_intro fun c0 hS => ?_; have hs_c := hsl.ext_mem hS.mem.lo
  have hlt_end := hs_c.2.1 (S + 9 * bs.length) (by simp [fl_length])
  exact sTBe (scan1Bytes_detT (spec := spec) (M := M) o B0 hb K.a_g S bs
      c0.data.mem c0.data.regs K.q0 hw (fun i hi => hs_c.2.2 i (by simpa [fl_length] using hi))
      (by simpa [fl_length, Nat.add_assoc] using hs_c.1) (fits_mono hfp (le_of_lt hlt_end)) (lt_of_lt_of_le hlt_end hB))
    ⟨hS.core.hq, rfl, hS.core.hW, hS.core.hM, hS.hxA, hS.core.hxS, fun _ _ _ _ => rfl⟩
    (fun _ ⟨hq1, hm1, hxS1, hxE1, hK1⟩ =>
      ⟨⟨hS.core.k11 hq1 hxS1 (fun i hi _ hS' hE' _ => hK1 i hi hS' hE'),
        (hK1 xA (by decide) (by decide) (by decide)).trans hS.hxA, hm1.symm ▸ hS.mem⟩, hm1, hxE1⟩) rfl rfl le_rfl

private theorem scLdPure_det (o s : Nat) (K : ScanCtx) (S u : Nat) {l t res : Nat}
    {code : List (RAMInstr numRegs)} (hb : BlockAt p o (ldScr s xA ++ code)) (hw : 64 ≤ w)
    (hfh : Fits w (K.hp0 + 20))
    (h : ∀ (mc : Nat → Nat) (rs : Fin numRegs → Nat), EDet (o + 3) l
      (fun c => c.queries = K.q0 ∧ c.data.mem = mc ∧ c.data.regs xA = u ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c.data.regs i = rs i)
      (fun _ c' => c'.queries = K.q0 ∧ c'.data.mem = mc ∧ c'.data.regs u3 = res ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c'.data.regs i = rs i) t)
    (hs : s ≤ 15 := by decide) (hB : K.hp0 + 16 ≤ B0 := by pm_omega) :
    EDet o (3 + l) (fun c => SCore w K S c ∧ c.data.mem (K.hp0 + s) = u)
      (fun c c' => SCore w K S c' ∧ c'.data.mem = c.data.mem ∧ c'.data.regs u3 = res ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c'.data.regs i = c.data.regs i) (t + 3) := by
  det_split hb => [hbL, hbC]; refine detTAt_intro fun c0 ⟨hC, hms⟩ => ?_
  esr_dstep0 ldScr_detT o s xA hbL K.hp0 hw hs (by decide) (fits_mono hfh (by pm_omega)) (by pm_omega)
    | c1 => ⟨hq1, hm1, hxA1, hr1⟩
  · exact hC.hHp
  have hC1 : SCore w K S c1 := hC.k11 (hq1.trans hC.hq) ((hr1 xS (by decide) (by decide)).trans hC.hxS)
    fun i hi hA _ _ _ => hr1 i hA (by intro h; subst h; simp at hi)
  exact sTBe (h c0.data.mem c1.data.regs) ⟨hC1.hq, hm1, hxA1.trans hms, fun _ _ _ => rfl⟩
    (fun _ ⟨hq', hm', hu3', hK'⟩ => ⟨hC1.k11 hq' ((hK' xS (by decide) (by decide)).trans hC1.hxS) (fun i hi hA _ _ _ => hK' i hi hA),
      hm', hu3', fun i hi hA => (hK' i hi hA).trans (hr1 i hA (by intro h; subst h; simp at hi))⟩) (by pm_omega) (by pm_omega) (by pm_omega)

private theorem scan_rd32_u32Len_det (o : Nat)
    (hb : BlockAt p o (rdKCode 4 8 ++ const32 u5 ++ ([.bin .add xS xS u5, .copy xA u3] : RIs) ++ u32FldLenCode (o + 33)))
    (a_g S hp0 q0 : Nat) (m0 : Nat → Nat) (v : BitVec 32) (hw : 64 ≤ w) (hfp : Fits w hp0)
    (hfS32 : Fits w (S + 32)) (hsl : SliceAt w m0 a_g hp0 S (BitCodec.encode v)) (hB : hp0 + 1 ≤ B0 := by pm_omega) :
    EDet o 49
      (fun c => c.queries = q0 ∧ c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧
        c.data.regs xA = a_g ∧ c.data.regs xS = S ∧ ∀ x, x < hp0 → c.data.mem x = m0 x)
      (fun c c' => c'.queries = q0 ∧ c'.data.mem = c.data.mem ∧ c'.data.regs u3 = u32FldLen v.toNat ∧
        c'.data.regs xS = S + 32 ∧ ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → i ≠ xS → c'.data.regs i = c.data.regs i) 108 := by
  let cA : RIs := const32 u5 ++ ([.bin .add xS xS u5, .copy xA u3] : RIs)
  have hb' : BlockAt p o (rdKCode 4 8 ++ (cA ++ u32FldLenCode (o + 33))) := by simpa only [cA, List.append_assoc] using hb
  det_split! hb' => [hbR, hbA, hbU]; refine detTAt_intro fun c0 ⟨hq, hW, hM, hxA, hxS, hlo⟩ => ?_
  have hlt1 : a_g + S / w + 1 < B0 := by have := hsl.2.1 S (by rw [encode_bv_length]; pm_omega); pm_omega
  esr_dstep0 rdK_detT o 4 8 hbR a_g S hw (by decide) (by decide) (by decide)
    (hsl.fits_addr1 (by rw [encode_bv_length]; decide) hfp) (fits_mono hfS32 (by pm_omega)) hlt1 | c1 => ⟨hq1, hm1, hK1, hu3⟩
  have hu3_v : c1.data.regs u3 = v.toNat := hu3.trans (rd32_of_slice hw v (hsl.ext_mem hlo))
  have hxS1 : c1.data.regs xS = S := (hK1 xS (by decide)).trans hxS
  pm_csym_step_ns 6 hbA [cA, const32] [hxS1, hu3_v] => c2 hq2 hr2 hm2
  have hxS2 : c2.data.regs xS = S + 32 := by csym_reg hr2 [hxS1]
  exact sTBe (u32FldLen_detT (o + 33) B0 hbU v.toNat c1.data.mem c2.data.regs q0 hw v.isLt)
    ⟨hq2.trans (hq1.trans hq), hm2, by csym_reg hr2 [hu3_v], fun _ _ _ => rfl⟩
    (fun _ ⟨hq3, hm3, hu3', hK3⟩ => ⟨hq3, hm3.trans hm1, hu3', (hK3 xS (by decide) (by decide)).trans hxS2,
      fun i hi hA' hS' => (hK3 i hi hA').trans (((csym_keep11_excl hr2 [xA, xS]) i hi (by simp [hA', hS'])).trans (hK1 i hi))⟩)
    (by pm_omega) (by pm_omega) (by pm_omega)

private theorem scan_addByteTot_det (o : Nat) (B : BitVec 8)
    (hb : BlockAt p o (constByte u2 B ++ ([.bin .add u3 u3 u2] : RIs) ++ addTot u3 ++ ldScr 1 xA))
    (K : ScanCtx) (S' tot rcPos rcCnt u : Nat) (hw : 64 ≤ w) (hfh : Fits w (K.hp0 + 20))
    (_hu : u ≤ 11) (htot : Fits w (tot + (u + B.toNat))) (hB0 : K.hp0 + 16 ≤ B0 := by pm_omega) :
    DetB (spec := spec) w M p o 16
      (fun c => SCore w K S' c ∧ ScanMem K tot rcPos rcCnt c.data.mem ∧ c.data.regs u3 = u)
      (execs (constByte u2 B ++ ([.bin .add u3 u3 u2] : RIs) ++ addTot u3 ++ ldScr 1 xA))
      (fun c c' => (SSt w K S' (tot + (u + B.toNat)) rcPos rcCnt c' ∧
        c'.data.mem = Function.update c.data.mem (K.hp0 + 3) (tot + (u + B.toNat))) ∧ TouchedBelow B0 c c') 16 := by
  have hB := B.isLt; have hsh : (B.toNat / 16) <<< 4 = 16 * (B.toNat / 16) := by rw [Nat.shiftLeft_eq]; pm_omega
  have hB_eq : 16 * (B.toNat / 16) + B.toNat % 16 = B.toNat := by pm_omega
  exact detT_csym_mk hb (by dsimp only [constByte, addTot, ldScr, stScr]; csym_run)
    (fun _ ⟨hC, hMem, hu3⟩ => by pm_csym_safe [hC.hHp, hu3, hMem.s3, hsh, hB_eq])
    (fun _ ⟨hC, _, _⟩ => by pm_csym_touch [hC.hHp])
    fun c ⟨hC, hMem, hu3⟩ c' hq hr hm => by
      have hm' : c'.data.mem = Function.update c.data.mem (K.hp0 + 3) (tot + (u + B.toNat)) := by
        rw [hm]; csym_eval [hC.hHp, hu3, hMem.s3, hsh, hB_eq]
      exact ⟨⟨hC.csymS hq hr, by csym_reg hr [hC.hHp, hMem.s1], hMem.upd3 hm'⟩, hm'⟩

private theorem scan_rd32_addByteTot_det (o : Nat) (B : BitVec 8)
    (hb : BlockAt p o (rdKCode 4 8 ++ const32 u5 ++ ([.bin .add xS xS u5, .copy xA u3] : RIs) ++
      u32FldLenCode (o + 33) ++ constByte u2 B ++ ([.bin .add u3 u3 u2] : RIs) ++ addTot u3 ++ ldScr 1 xA))
    (K : ScanCtx) (S tot rcPos rcCnt : Nat) (v : BitVec 32) (hw : 64 ≤ w) (hfh : Fits w (K.hp0 + 20))
    (hfS32 : Fits w (S + 32)) (htot : Fits w (tot + (u32FldLen v.toNat + B.toNat)))
    (hsl : SliceAt w K.m0 K.a_g K.hp0 S (BitCodec.encode v)) (hB : K.hp0 + 16 ≤ B0 := by pm_omega) :
    EDet o 65 (SSt w K S tot rcPos rcCnt)
      (fun _ c' => SSt w K (S + 32) (tot + (u32FldLen v.toNat + B.toNat)) rcPos rcCnt c') 124 := by
  have hb' : BlockAt p o ((rdKCode 4 8 ++ const32 u5 ++ ([.bin .add xS xS u5, .copy xA u3] : RIs) ++ u32FldLenCode (o + 33)) ++
      (constByte u2 B ++ ([.bin .add u3 u3 u2] : RIs) ++ addTot u3 ++ ldScr 1 xA)) := by simpa only [List.append_assoc] using hb
  det_split! hb' => [hb1, hb2]; have := u32FldLen_le_6 v.isLt; refine detTAt_intro fun c0 hS => ?_
  esr_dstep scan_rd32_u32Len_det o hb1 K.a_g S K.hp0 K.q0 K.m0 v hw (fits_mono hfh (by pm_omega)) hfS32 hsl => ⟨hq1, hm1, hu3, hxS1, hK1⟩
  · exact hS.core.hq
  · exact hS.core.hW
  · exact hS.core.hM
  · exact hS.hxA
  · exact hS.core.hxS
  · exact hS.mem.lo
  esr_dstep0_end scan_addByteTot_det (o + 49) B hb2 K (S + 32) tot rcPos rcCnt (u32FldLen v.toNat) hw hfh (by pm_omega) htot => ⟨hS', _⟩
  · exact hS.core.k11 hq1 hxS1 (fun i hi hA hS' _ _ => hK1 i hi hA hS')
  · exact hm1.symm ▸ hS.mem
  exact hS'

private theorem scan_maskLeb_det (o : Nat) (hb : BlockAt p o (maskMod64XACode ++ lebLenCode (o + 9)))
    (K : ScanCtx) (S n : Nat) (hw : 64 ≤ w) :
    EDet o 19 (fun c => SCore w K S c ∧ c.data.regs xA = n)
      (fun c c' => SCore w K S c' ∧ c'.data.mem = c.data.mem ∧ c'.data.regs u3 = lebLen (n % 2 ^ 64) ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c'.data.regs i = c.data.regs i) 74 := by
  det_split hb => [hbM, hbL]; refine detTAt_intro fun c0 ⟨hC, hxA⟩ => ?_
  esr_dstep0 maskMod64XA_detT o hbM hw | c1 => ⟨hq1, hm1, hxA1, hK1⟩
  exact sTBe (lebLen_detT (o + 9) B0 hbL (n % 2 ^ 64) c1.data.mem c1.data.regs K.q0 hw (Nat.mod_lt _ (by positivity)))
    ⟨hq1.trans hC.hq, rfl, hxA1.trans (by rw [hxA]), fun _ _ _ => rfl⟩
    (fun _ ⟨hq2, hm2, hu3, hK2⟩ =>
      ⟨hC.k11 hq2 ((hK2 xS (by decide) (by decide)).trans ((hK1 xS (by decide) (by decide)).trans hC.hxS))
        (fun i hi hA _ _ _ => (hK2 i hi hA).trans (hK1 i hi hA)),
       hm2.trans hm1, hu3, fun i hi hne => (hK2 i hi hne).trans (hK1 i hi hne)⟩) (by pm_omega) (by pm_omega) (by pm_omega)

private structure ProBase (w fp hp0 q0 : Nat) (c : RAMCfg numRegs) : Prop where
  hq : c.queries = q0
  hFp : c.data.regs regFp = fp
  hHp : c.data.regs regHp = hp0
  hW : c.data.regs xW = w
  hM : c.data.regs xMask = 2 ^ w - 1

private theorem ProBase.csym {fp hp0 q0 : Nat} {regs : SymRegs numRegs} {c c' : RAMCfg numRegs}
    (h : ProBase w fp hp0 q0 c) (hq : c'.queries = c.queries) (hr : c'.data.regs = SymRegs.eval regs c.data)
    (hav : core4Regs.all (fun r => !SymRegs.hasReg regs r) = true := by rfl) : ProBase w fp hp0 q0 c' :=
  let hk := csym_regs_keep hr hav
  ⟨hq.trans h.hq, (hk regFp (by decide)).trans h.hFp, (hk regHp (by decide)).trans h.hHp,
    (hk xW (by decide)).trans h.hW, (hk xMask (by decide)).trans h.hM⟩

private theorem ProBase.k11 {fp hp0 q0 : Nat} {c c' : RAMCfg numRegs}
    (h : ProBase w fp hp0 q0 c) (hq : c'.queries = c.queries)
    (hk : ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → i ≠ xF → c'.data.regs i = c.data.regs i) : ProBase w fp hp0 q0 c' :=
  ⟨hq.trans h.hq, (hk regFp (by decide) (by decide) (by decide)).trans h.hFp,
    (hk regHp (by decide) (by decide) (by decide)).trans h.hHp,
    (hk xW (by decide) (by decide) (by decide)).trans h.hW,
    (hk xMask (by decide) (by decide) (by decide)).trans h.hM⟩

private structure ProCtx (w B0 : Nat) where
  dst : Nat
  fp : Nat
  hp0 : Nat
  hb0 : Nat
  q0 : Nat
  m0 : Nat → Nat
  regA : Nat
  regB : Nat
  bobR : Nat
  spkU : Nat
  pqspkU : Nat
  opkOpt : Option Nat
  ek : List (BitVec 8)
  kem : List (BitVec 8)
  g : GhostState Bytes
  hw : 64 ≤ w
  hL : RecordLayout w fp hp0 hb0 dst m0 regA regB bobR spkU pqspkU opkOpt ek kem g
  hfh : Fits w (hp0 + 20)
  hB : hp0 + 16 ≤ B0

private abbrev ProCtx.a_g (P : ProCtx w B0) : Nat := rGhost P.m0 P.fp P.dst + 1
private abbrev ProCtx.isB (P : ProCtx w B0) : Bool := partyToBool P.g.party
private abbrev ProCtx.remR (P : ProCtx w B0) : Nat := if P.isB then P.bobR else P.regB
private abbrev ProCtx.locR (P : ProCtx w B0) : Nat := if P.isB then P.regB else P.regA
private abbrev ProCtx.K (P : ProCtx w B0) : ScanCtx :=
  ⟨P.fp, P.hp0, P.m0, P.q0, P.a_g, P.isB, rEk P.m0 P.fp P.dst, rKem P.m0 P.fp P.dst,
    P.remR, P.locR, P.spkU, P.opkOpt, P.pqspkU⟩
private abbrev ProCtx.base (P : ProCtx w B0) : RAMCfg numRegs → Prop := ProBase w P.fp P.hp0 P.q0
private def ProCtx.m4 (P : ProCtx w B0) : Nat → Nat :=
  Function.update (Function.update (Function.update (Function.update P.m0
    (P.hp0 + 1) P.a_g) (P.hp0 + 2) P.isB.toNat) (P.hp0 + 9) P.remR) (P.hp0 + 10) P.locR
private def ProCtx.m8 (P : ProCtx w B0) : Nat → Nat :=
  Function.update (Function.update (Function.update (Function.update P.m4
    (P.hp0 + 4) (rEk P.m0 P.fp P.dst)) (P.hp0 + 11) P.spkU)
    (P.hp0 + 12) (if P.opkOpt.isSome then 1 else 0)) (P.hp0 + 13) (P.opkOpt.getD 0)

private theorem maskLoad32E_det (o : Nat) (hb : BlockAt p o maskLoad32E) (hp0 ptr : Nat) (m0 : Nat → Nat)
    (hw : 64 ≤ w) (hfh : Fits w (hp0 + 20)) (hptr : ptr + 2 ≤ hp0) (hB : hp0 + 16 ≤ B0 := by pm_omega) :
    DetB (spec := spec) w M p o 10 (fun c => c.data.regs u1 = ptr ∧ ∀ x < hp0, c.data.mem x = m0 x)
      (execs maskLoad32E)
      (fun c c' => (c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧ c'.data.regs xA = m0 (ptr + 1) % 2 ^ 32 ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c'.data.regs i = c.data.regs i) ∧ TouchedBelow B0 c c') 10 := by
  have hfit1 : Fits w (ptr + 1) := fits_mono hfh (by pm_omega)
  exact detT_csym_ns_mk hb (by dsimp only [maskLoad32E, const32]; csym_run)
    (fun _ ⟨hu1, hlo⟩ => by have hm := hlo (ptr + 1) (by pm_omega); pm_csym_safe [hu1, hm, mask32_const_eq, and_4294967295])
    (fun _ ⟨hu1, _⟩ => by pm_csym_touch [hu1])
    fun _ ⟨hu1, hlo⟩ _ hq hr hm => by
      have hm1 := hlo (ptr + 1) (by pm_omega)
      exact ⟨hq, hm, by csym_reg hr [hu1, hm1, mask32_const_eq, and_4294967295], csym_keep11_ne hr xA⟩

private theorem chaseMask32_det (o : Nat)
    (hb : BlockAt p o (([.const u5 1, .bin .add xF xF u5, .load xF xF, .load u1 xF] : RIs) ++ maskLoad32E))
    (hp0 cur : Nat) (m0 : Nat → Nat) (hw : 64 ≤ w) (hfh : Fits w (hp0 + 20))
    (hcur : cur + 2 ≤ hp0) (hnxt : m0 (cur + 1) + 2 ≤ hp0) (hptr : m0 (m0 (cur + 1)) + 2 ≤ hp0)
    (hB : hp0 + 16 ≤ B0 := by pm_omega) :
    EDet o 14 (fun c => c.data.regs xF = cur ∧ ∀ x < hp0, c.data.mem x = m0 x)
      (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧ c'.data.regs xF = m0 (cur + 1) ∧
        c'.data.regs xA = m0 (m0 (m0 (cur + 1)) + 1) % 2 ^ 32 ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → i ≠ xF → c'.data.regs i = c.data.regs i) 14 := by
  det_split hb => [hb0, hbM]; refine detTAt_intro fun c0 ⟨hxF0, hlo0⟩ => ?_
  have hm1 := hlo0 (cur + 1) (by pm_omega); have hm2 := hlo0 (m0 (cur + 1)) (by pm_omega)
  have hfit1 : Fits w (cur + 1) := fits_mono hfh (by pm_omega)
  pm_csym_step_ns 4 hb0 [hxF0, hm1, hm2] => c1 hq1 hr1 hm1'
  have hxF1 : c1.data.regs xF = m0 (cur + 1) := by csym_reg hr1 [hxF0, hm1]
  have hu1_1 : c1.data.regs u1 = m0 (m0 (cur + 1)) := by csym_reg hr1 [hxF0, hm1, hm2]
  esr_dstep0_end maskLoad32E_det (o + 4) hbM hp0 (m0 (m0 (cur + 1))) m0 hw hfh hptr => ⟨hqM, hmM, hxAM, hKM⟩
  · intro x hx; rw [hm1']; exact hlo0 x hx
  exact ⟨hqM.trans hq1, hmM.trans hm1', (hKM xF (by decide) (by decide)).trans hxF1, hxAM,
    fun i hi hA hF => (hKM i hi hA).trans ((csym_keep11_ne hr1 xF) i hi hF)⟩

private theorem pro1b_det (o : Nat) (P : ProCtx w B0) (hb : BlockAt p o pro1bCode) :
    ∀ c : RAMCfg numRegs, P.base c → c.data.regs xF = rL1 P.m0 P.fp P.dst →
      c.data.regs xB = P.isB.toNat → c.data.regs xE = P.regA → c.data.regs xD = P.regB →
      (∀ x < P.hp0, c.data.mem x = P.m0 x) →
      DetTAt (spec := spec) w M p o 28 c
        (fun c' => P.base c' ∧ c'.data.regs xF = rL2 P.m0 P.fp P.dst ∧
          c'.data.mem = Function.update (Function.update c.data.mem (P.hp0 + 9) P.remR) (P.hp0 + 10) P.locR) 28 B0 := by
  intro c hP hxF hxB hxE hxD hlo
  have hB := P.hB; have hw := P.hw; have hfh := P.hfh
  have hregA_lt : P.regA < 2 ^ 32 := P.hL.vRegA ▸ Nat.mod_lt _ (by decide)
  have hregB_lt : P.regB < 2 ^ 32 := P.hL.vRegB ▸ Nat.mod_lt _ (by decide)
  have hbob_lt : P.bobR < 2 ^ 32 := P.hL.vBobR ▸ Nat.mod_lt _ (by decide)
  let c1b2 : RIs := ([.const u2 1, .bin .sub u2 u2 xB, .bin .mul u3 xB xA, .bin .mul u4 u2 xD,
    .bin .add u3 u3 u4] : RIs) ++ stScr 9 u3 ++ ([.bin .mul u3 xB xD, .bin .mul u4 u2 xE, .bin .add u3 u3 u4] : RIs) ++ stScr 10 u3
  have hb' : BlockAt p o ((([.const u5 1, .bin .add xF xF u5, .load xF xF, .load u1 xF] : RIs) ++ maskLoad32E) ++ c1b2) := by
    unfold pro1bCode at hb; simpa only [c1b2, List.append_assoc] using hb
  det_split! hb' => [hb1, hb2]
  esr_dstep chaseMask32_det o hb1 P.hp0 (rL1 P.m0 P.fp P.dst) P.m0 hw hfh P.hL.hl1 P.hL.hl2 P.hL.pBobR | c1 => ⟨hq1, hm1, hxF1, hxA1, hK1⟩
  have hP1 : P.base c1 := hP.k11 hq1 hK1
  have hxB1 : c1.data.regs xB = P.isB.toNat := (hK1 xB (by decide) (by decide) (by decide)).trans hxB
  have hxE1 : c1.data.regs xE = P.regA := (hK1 xE (by decide) (by decide) (by decide)).trans hxE
  have hxD1 : c1.data.regs xD = P.regB := (hK1 xD (by decide) (by decide) (by decide)).trans hxD
  have hxA1' : c1.data.regs xA = P.bobR := hxA1.trans P.hL.vBobR.symm
  have hfb {a b : Nat} (ha : a < 2 ^ 32) (hb' : b < 2 ^ 32) :
      Fits w (P.isB.toNat * a) ∧ Fits w ((1 - P.isB.toNat) * b) ∧ Fits w (P.isB.toNat * a + (1 - P.isB.toNat) * b) := by
    cases P.isB <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.zero_mul, Nat.one_mul, Nat.sub_zero, Nat.sub_self, Nat.zero_add, Nat.add_zero] <;>
      exact ⟨fits_64 hw (by pm_omega), fits_64 hw (by pm_omega), fits_64 hw (by pm_omega)⟩
  obtain ⟨_, _, _⟩ := hfb hbob_lt hregB_lt; obtain ⟨_, _, _⟩ := hfb hregB_lt hregA_lt
  pm_csym_end hb2 [c1b2, stScr] [hP1.hHp, hxB1, hxA1', hxD1, hxE1] => c2 hq2 hr2 hm2
  refine ⟨hP1.csym hq2 hr2, (csym_reg_keep hr2 xF).trans hxF1, ?_⟩
  rw [hm2]; csym_eval [hP1.hHp, hxB1, hxA1', hxD1, hxE1, hm1]
  cases h : P.isB <;> simp [ProCtx.remR, ProCtx.locR, h]

private theorem pro4_det (o : Nat) (P : ProCtx w B0) (hb : BlockAt p o pro4Code) :
    ∀ c8 : RAMCfg numRegs, P.base c8 → c8.data.regs xF = rH3 P.m0 P.fp P.dst → c8.data.mem = P.m8 →
      DetTAt (spec := spec) w M p o 41 c8 (fun c' => SSt w P.K 1 0 (P.hp0 + 16) 0 c') 41 B0 := by
  intro c8 hP8 hxF8 hm8
  have hw := P.hw; have hfh := P.hfh; have hB := P.hB; have hh4 := P.hL.hh4
  let c4b : RIs := stScr 14 xA ++ ([.const u5 1, .bin .add u1 xF u5, .load u1 u1] : RIs) ++ stScr 5 u1 ++
    ([.const u1 0] : RIs) ++ stScr 3 u1 ++ stScr 15 u1
  let c4c : RIs := ([.const u1 8, .const u5 8, .bin .add u1 u1 u5, .bin .add u1 regHp u1] : RIs) ++ stScr 6 u1 ++ ldScr 1 xA ++ ([.const xS 1] : RIs)
  have hb' : BlockAt p o ((([.const u5 1, .bin .add xF xF u5, .load xF xF, .load u1 xF] : RIs) ++ maskLoad32E) ++ (c4b ++ c4c)) := by
    unfold pro4Code at hb; simpa only [c4b, c4c, List.append_assoc] using hb
  det_split! hb' => [hb4a, hb4b, hb4c]
  have hlo8 : ∀ x < P.hp0, c8.data.mem x = P.m0 x := fun x hx => by rw [hm8, ProCtx.m8, ProCtx.m4]; simp only [upd_lt_ne hx]
  esr_dstep chaseMask32_det o hb4a P.hp0 (rH3 P.m0 P.fp P.dst) P.m0 hw hfh P.hL.hh3 P.hL.hh4 P.hL.pPqspk | c9 => ⟨hq9, hm9, hxF9, hxA9, hK9⟩
  have hP9 : P.base c9 := hP8.k11 hq9 hK9
  have hxF9' : c9.data.regs xF = rH4 P.m0 P.fp P.dst := hxF9
  have hxA9' : c9.data.regs xA = P.pqspkU := hxA9.trans P.hL.vPqspk.symm
  have hm_kem : c9.data.mem (rH4 P.m0 P.fp P.dst + 1) = rKem P.m0 P.fp P.dst := by rw [hm9]; exact hlo8 _ (by pm_omega)
  have hne14 : rH4 P.m0 P.fp P.dst + 1 ≠ P.hp0 + 14 := by pm_omega
  pm_csym_step 16 hb4b [c4b, stScr] [hP9.hHp, hxF9', hxA9', Function.update_of_ne hne14, hm_kem] => c10 hq10 hr10 hm10
  have hm10' : c10.data.mem = Function.update (Function.update (Function.update (Function.update
      c8.data.mem (P.hp0 + 14) P.pqspkU) (P.hp0 + 5) (rKem P.m0 P.fp P.dst)) (P.hp0 + 3) 0) (P.hp0 + 15) 0 := by
    rw [hm10]; csym_eval [hP9.hHp, hxF9', hxA9', Function.update_of_ne hne14, hm_kem]; rw [hm9]
  have hP10 : P.base c10 := hP9.csym hq10 hr10
  have hs1_10 : c10.data.mem (P.hp0 + 1) = P.a_g := by rw [hm10', hm8, ProCtx.m8, ProCtx.m4]; pm_upd_fast
  pm_csym_end hb4c [c4c, stScr, ldScr] [hP10.hHp, hs1_10] => c11 hq11 hr11 hm11
  have hm_all : c11.data.mem = Function.update (Function.update (Function.update (Function.update (Function.update
      c8.data.mem (P.hp0 + 14) P.pqspkU) (P.hp0 + 5) (rKem P.m0 P.fp P.dst)) (P.hp0 + 3) 0) (P.hp0 + 15) 0) (P.hp0 + 6) (P.hp0 + 16) := by
    rw [hm11]; csym_eval [hP10.hHp, hm10']
  have hP11 : P.base c11 := hP10.csym hq11 hr11
  refine ⟨⟨hP11.hq, hP11.hFp, hP11.hHp, hP11.hW, hP11.hM, by csym_reg hr11 []⟩,
    by csym_reg hr11 [hP10.hHp, hs1_10],
    ⟨fun x hx => by dsimp only at hx; rw [hm_all]; simp only [upd_lt_ne hx]; exact hlo8 x hx,
     ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals (rw [hm_all, hm8, ProCtx.m8, ProCtx.m4]; pm_upd_fast)

private theorem proHead_det (o : Nat) (P : ProCtx w B0)
    (hb : BlockAt p o (pro0Code w P.dst ++ (pro1aCode ++ pro1bCode))) (f0 : Nat) (hdst_fit : Fits w P.dst) :
    EDet o 88 (ProPre P.fp P.hp0 P.m0 P.q0 f0)
      (fun _ c' => P.base c' ∧ c'.data.regs xF = rL2 P.m0 P.fp P.dst ∧ c'.data.mem = P.m4) 92 := by
  have hw := P.hw; have hfh := P.hfh; have hB := P.hB; have hL := P.hL
  have hw0 : 0 < w := by pm_omega
  have hw1 : 1 ≤ w := by pm_omega
  have hsh := shift_one_lt (w := w) (r := w - 1) (by pm_omega); have hfp : Fits w P.hp0 := fits_mono hfh (by pm_omega)
  have hsl_party : SliceAt w P.m0 P.a_g P.hp0 0 [P.isB] := by
    have hg := SliceAt.of_blob hw0 hL.bGhost hL.fGhost; rw [encode_ghostState_eq] at hg; exact hg.left
  have hpGhost_lt : rGhost P.m0 P.fp P.dst < P.hp0 := by have := hL.bGhost.2.2.1; pm_omega
  let cP0a : RIs := [.const u1 1, .const xW w, .bin .sub xMask xW u1, .bin .shiftLeft u2 u1 xMask, .bin .sub xMask u2 u1, .bin .add xMask u2 xMask]
  let cP0b : RIs := ldArgX P.dst ++ ([.const u5 1, .bin .add u1 xF u5, .load xA u1, .bin .add xA xA u5] : RIs) ++ stScr 1 xA ++ ([.const xS 0] : RIs)
  let cP0c : RIs := stScr 2 u3 ++ ([.copy xB u3, .load xF xF, .load u1 xF] : RIs)
  have hb' : BlockAt p o (cP0a ++ (cP0b ++ (rdBitCode ++ (cP0c ++ (maskLoad32E ++ (([.copy xE xA] : RIs) ++
      ((([.const u5 1, .bin .add xF xF u5, .load xF xF, .load u1 xF] : RIs) ++ maskLoad32E) ++ (([.copy xD xA] : RIs) ++ pro1bCode)))))))) := by
    unfold pro0Code pro1aCode at hb; simpa only [cP0a, cP0b, cP0c, List.append_assoc, List.cons_append, List.nil_append] using hb
  det_split! hb' => [hbP0a, hbP0b, hbRd, hbP0c, hbM1, hbCpE, hbCh2, hbCpD, hb1b]
  have hhd := hL.hdst; have hhb := hL.hhb; have htop := hL.htop; have hleft := hL.hleft
  refine detTAt_intro fun c0 ⟨hq0, hFp0, hHp0, hm0, _⟩ => ?_
  have hfw : Fits w w := Nat.lt_two_pow_self; have hfw1 : Fits w (w - 1) := fits_mono hfw (Nat.sub_le _ _)
  have hsh_sub : Fits w (1 <<< (w - 1) - 1) := fits_mono hsh (Nat.sub_le _ _)
  have hsh_full : Fits w (1 <<< (w - 1) + (1 <<< (w - 1) - 1)) := shift_mask_full_lt hw1
  pm_csym_step_ns 6 hbP0a [cP0a] [] => s0a hq0a hr0a hm0a
  have hP0a : P.base s0a := ⟨hq0a.trans hq0, (csym_reg_keep hr0a regFp).trans hFp0, (csym_reg_keep hr0a regHp).trans hHp0,
    by csym_reg hr0a [], by csym_reg hr0a []; exact shift_mask_full hw1⟩
  have hm0a' : s0a.data.mem = P.m0 := hm0a.trans hm0
  have htop' : P.m0 (P.fp + (P.dst + 1)) + 2 ≤ P.hp0 := htop; have hgh' : P.m0 (P.m0 (P.fp + (P.dst + 1)) + 1) < P.hp0 := hpGhost_lt
  pm_csym_step 13 hbP0b [cP0b, ldArgX, stScr] [hP0a.hFp, hP0a.hHp, hm0a', rTop, rGhost] => s0b hq0b hr0b hm0b
  have hP0b : P.base s0b := hP0a.csym hq0b hr0b
  have hm0b' : s0b.data.mem = Function.update P.m0 (P.hp0 + 1) P.a_g := by rw [hm0b]; csym_eval [hP0a.hFp, hP0a.hHp, hm0a', ProCtx.a_g, rGhost, rTop]
  have hlo0b : ∀ x < P.hp0, s0b.data.mem x = P.m0 x := fun x hx => by rw [hm0b', Function.update_of_ne (by pm_omega)]
  have hxF0b : s0b.data.regs xF = rTop P.m0 P.fp P.dst := by csym_reg hr0b [hP0a.hFp, hm0a', rTop]
  have hxA0b : s0b.data.regs xA = P.a_g := by csym_reg hr0b [hP0a.hFp, hm0a', ProCtx.a_g, rGhost, rTop]
  have hxS0b : s0b.data.regs xS = 0 := by csym_reg hr0b []
  esr_dstep0 rdBit_detT (o + 19) hbRd P.a_g 0 hw (hsl_party.fits_addr0 (by simp) hfp)
      (fits_64 hw (by decide)) (lt_of_lt_of_le (hsl_party.2.1 0 (by simp)) (by pm_omega)) | c1 => ⟨hq1, hm1, hK1, hu3_1, _⟩
  · exact hP0b.hW
  · exact hP0b.hM
  have hP1 : P.base c1 := hP0b.k11 hq1 fun i hi _ _ => hK1 i hi
  have hxF1 : c1.data.regs xF = rTop P.m0 P.fp P.dst := (hK1 xF (by decide)).trans hxF0b
  have hu3_1' : c1.data.regs u3 = P.isB.toNat := hu3_1.trans (rdBit_of_slice (hsl_party.ext_mem hlo0b))
  have hm_top : c1.data.mem (rTop P.m0 P.fp P.dst) = rLeft P.m0 P.fp P.dst := (congrFun hm1 _).trans (hlo0b _ (by pm_omega))
  have hm_left : c1.data.mem (rLeft P.m0 P.fp P.dst) = rRegA P.m0 P.fp P.dst := (congrFun hm1 _).trans (hlo0b _ (by pm_omega))
  have hne_t2 : rTop P.m0 P.fp P.dst ≠ P.hp0 + 2 := by pm_omega
  have hne_l2 : rLeft P.m0 P.fp P.dst ≠ P.hp0 + 2 := by pm_omega
  pm_csym_step 6 hbP0c [cP0c, stScr] [hP1.hHp, hu3_1', hxF1, Function.update_of_ne hne_t2, Function.update_of_ne hne_l2, hm_top, hm_left] => s0c hq0c hr0c hm0c
  have hP0c : P.base s0c := hP1.csym hq0c hr0c
  have hm0c' : s0c.data.mem = Function.update (Function.update P.m0 (P.hp0 + 1) P.a_g) (P.hp0 + 2) P.isB.toNat := by
    rw [hm0c]; csym_eval [hP1.hHp, hu3_1', hm1, hm0b']
  have hlo0c : ∀ x < P.hp0, s0c.data.mem x = P.m0 x := fun x hx => by rw [hm0c']; simp only [upd_lt_ne hx]
  have hxF0c : s0c.data.regs xF = rLeft P.m0 P.fp P.dst := by csym_reg hr0c [hP1.hHp, hxF1, Function.update_of_ne hne_t2, hm_top]
  have hxB0c : s0c.data.regs xB = P.isB.toNat := by csym_reg hr0c [hu3_1']
  have hu1_0c : s0c.data.regs u1 = rRegA P.m0 P.fp P.dst := by csym_reg hr0c [hP1.hHp, hxF1, Function.update_of_ne hne_t2, Function.update_of_ne hne_l2, hm_top, hm_left]
  esr_dstep0 maskLoad32E_det (o + 34) hbM1 P.hp0 (rRegA P.m0 P.fp P.dst) P.m0 hw hfh hL.pRegA | c2 => ⟨hq2, hm2, hxA2, hK2⟩
  have hP2 : P.base c2 := hP0c.k11 hq2 fun i hi hA _ => hK2 i hi hA
  have hxF2 : c2.data.regs xF = rLeft P.m0 P.fp P.dst := (hK2 xF (by decide) (by decide)).trans hxF0c
  have hxB2 : c2.data.regs xB = P.isB.toNat := (hK2 xB (by decide) (by decide)).trans hxB0c
  pm_csym_step_ns 1 hbCpE [] => c2e hqE hrE hmE
  have hxE3 : c2e.data.regs xE = P.regA := by csym_reg hrE [hxA2, hL.vRegA.symm]
  esr_dstep chaseMask32_det (o + 45) hbCh2 P.hp0 (rLeft P.m0 P.fp P.dst) P.m0 hw hfh hL.hleft hL.hl1 hL.pRegB | c3 => ⟨hq3, hm3, hxF3, hxA3, hK3⟩
  · exact (csym_reg_keep hrE xF).trans hxF2
  · intro x hx; rw [hmE, hm2]; exact hlo0c x hx
  have hP3 : P.base c3 := (hP2.csym hqE hrE).k11 hq3 hK3
  have hxB3 : c3.data.regs xB = P.isB.toNat := (hK3 xB (by decide) (by decide) (by decide)).trans ((csym_reg_keep hrE xB).trans hxB2)
  have hxE3' : c3.data.regs xE = P.regA := (hK3 xE (by decide) (by decide) (by decide)).trans hxE3
  pm_csym_step_ns 1 hbCpD [] => c3d hqD hrD hmD
  have hmD' : c3d.data.mem = s0c.data.mem := hmD.trans (hm3.trans (hmE.trans hm2))
  exact detTAt_mono (pro1b_det (spec := spec) (M := M) (o + 60) P hb1b c3d (hP3.csym hqD hrD)
      ((csym_reg_keep hrD xF).trans hxF3) ((csym_reg_keep hrD xB).trans hxB3) ((csym_reg_keep hrD xE).trans hxE3')
      (by csym_reg hrD [hxA3]; exact hL.vRegB.symm) (fun x hx => by rw [hmD']; exact hlo0c x hx))
    (fun _ h => by simpa only [hmD', hm0c', ProCtx.m4] using h) (by pm_omega) (by pm_omega) le_rfl

private theorem proTail_det (o : Nat) (P : ProCtx w B0)
    (hb : BlockAt p (o + 88) (pro2Code ++ (pro3Code (o + 119) ++ pro4Code))) :
    EDet (o + 88) 99 (fun c => P.base c ∧ c.data.regs xF = rL2 P.m0 P.fp P.dst ∧ c.data.mem = P.m4)
      (fun _ c' => SSt w P.K 1 0 (P.hp0 + 16) 0 c') 110 := by
  have hw := P.hw; have hfh := P.hfh; have hB := P.hB; have hL := P.hL
  let c2a : RIs := ([.const u5 1, .bin .add xF xF u5, .load xF xF, .bin .add xF xF u5, .load xF xF, .load u1 xF] : RIs) ++ stScr 4 u1
  let c2c : RIs := stScr 11 xA ++ ([.const u5 1, .bin .add xF xF u5, .load xF xF, .load u1 xF, .const u4 0] : RIs)
  let armE3 : RIs := ([.load u1 u1] : RIs) ++ maskLoad32E ++ ([.const u2 1] : RIs) ++ stScr 12 u2 ++ stScr 13 xA
  let armT3 : RIs := ([.const u2 0] : RIs) ++ stScr 12 u2 ++ stScr 13 u2
  have hb' : BlockAt p (o + 88) (c2a ++ (((([.const u5 1, .bin .add xF xF u5, .load xF xF, .load u1 xF] : RIs) ++ maskLoad32E) ++
      (c2c ++ (iteCode (.eq u1 u4) armE3 armT3 (o + 119) ++ pro4Code))))) := by
    unfold pro2Code pro3Code at hb; simpa only [c2a, c2c, armE3, armT3, List.append_assoc, List.cons_append, List.nil_append] using hb
  det_split! hb' => [hb2a, hb2b, hb2c, hbI3, hb4]
  have hl2 := hL.hl2; have hh0 := hL.hh0; have hh1 := hL.hh1; have hh2 := hL.hh2; have hh3 := hL.hh3
  refine detTAt_intro fun s1b ⟨hP1b, hxF1b, hm1b'⟩ => ?_
  have hlo1b : ∀ x < P.hp0, s1b.data.mem x = P.m0 x := fun x hx => by rw [hm1b', ProCtx.m4]; simp only [upd_lt_ne hx]
  have hm_h0 : s1b.data.mem (rL2 P.m0 P.fp P.dst + 1) = rH0 P.m0 P.fp P.dst := hlo1b _ (by pm_omega)
  have hm_h1 : s1b.data.mem (rH0 P.m0 P.fp P.dst + 1) = rH1 P.m0 P.fp P.dst := hlo1b _ (by pm_omega)
  have hm_ek : s1b.data.mem (rH1 P.m0 P.fp P.dst) = rEk P.m0 P.fp P.dst := hlo1b _ (by pm_omega)
  pm_csym_step 9 hb2a [c2a, stScr] [hP1b.hHp, hxF1b, hm_h0, hm_h1, hm_ek] => s2a hq2a hr2a hm2a
  have hm2a' : s2a.data.mem = Function.update s1b.data.mem (P.hp0 + 4) (rEk P.m0 P.fp P.dst) := by
    rw [hm2a]; csym_eval [hP1b.hHp, hxF1b, hm_h0, hm_h1, hm_ek]
  have hlo2a : ∀ x < P.hp0, s2a.data.mem x = P.m0 x := fun x hx => by rw [hm2a', Function.update_of_ne (by pm_omega)]; exact hlo1b x hx
  have hxF2a : s2a.data.regs xF = rH1 P.m0 P.fp P.dst := by csym_reg hr2a [hxF1b, hm_h0, hm_h1]
  esr_dstep chaseMask32_det (o + 97) hb2b P.hp0 (rH1 P.m0 P.fp P.dst) P.m0 hw hfh hh1 hh2 hL.pSpk | s2b => ⟨hq2b, hm2b, hxF2b, hxA2b, hK2b⟩
  have hP2b : P.base s2b := (hP1b.csym hq2a hr2a).k11 hq2b hK2b
  have hxF2b' : s2b.data.regs xF = rH2 P.m0 P.fp P.dst := hxF2b
  have hxA2b' : s2b.data.regs xA = P.spkU := hxA2b.trans hL.vSpk.symm
  have hm_h3 : s2b.data.mem (rH2 P.m0 P.fp P.dst + 1) = rH3 P.m0 P.fp P.dst := (congrFun hm2b _).trans (hlo2a _ (by pm_omega))
  have hm_opk : s2b.data.mem (rH3 P.m0 P.fp P.dst) = rOpkOpt P.m0 P.fp P.dst := (congrFun hm2b _).trans (hlo2a _ (by pm_omega))
  have hne_h3 : rH2 P.m0 P.fp P.dst + 1 ≠ P.hp0 + 11 := by pm_omega
  have hne_opk : rH3 P.m0 P.fp P.dst ≠ P.hp0 + 11 := by pm_omega
  pm_csym_step 8 hb2c [c2c, stScr] [hP2b.hHp, hxF2b', hxA2b', Function.update_of_ne hne_h3, Function.update_of_ne hne_opk, hm_h3, hm_opk] => s2c hq2c hr2c hm2c
  have hP2c : P.base s2c := hP2b.csym hq2c hr2c
  have hmem6 : s2c.data.mem = Function.update (Function.update P.m4 (P.hp0 + 4) (rEk P.m0 P.fp P.dst)) (P.hp0 + 11) P.spkU := by
    rw [hm2c]; csym_eval [hP2b.hHp, hxA2b', hm2b, hm2a', hm1b']
  have hlo2c : ∀ x < P.hp0, s2c.data.mem x = P.m0 x := fun x hx => by rw [hmem6, ProCtx.m4]; simp only [upd_lt_ne hx]
  have hxF2c : s2c.data.regs xF = rH3 P.m0 P.fp P.dst := by csym_reg hr2c [hP2b.hHp, hxF2b', Function.update_of_ne hne_h3, hm_h3]
  have hu1_2c : s2c.data.regs u1 = rOpkOpt P.m0 P.fp P.dst := by csym_reg hr2c [hP2b.hHp, hxF2b', Function.update_of_ne hne_h3, Function.update_of_ne hne_opk, hm_h3, hm_opk]
  have hu4_2c : s2c.data.regs u4 = 0 := by csym_reg hr2c []
  have hTail4 := pro4_det (spec := spec) (M := M) (o + 146) P hb4
  have harmE3 : armE3.length = 18 := by simp [armE3]
  have harmT3 : armT3.length = 7 := by simp [armT3]
  cases hOpt : P.opkOpt with
  | none =>
    refine detTAt_ite_true_seq (lIte := 27) (tT := 7) hbI3 (by simp [condHolds, hu1_2c, hu4_2c, hL.opkNone hOpt]) (fun hbT => ?_)
      (by pm_omega) (by simp [harmE3, harmT3]) (by pm_omega) (by pm_omega)
    rw [harmE3] at hbT ⊢; rw [harmT3]
    pm_csym_end hbT [armT3, stScr] [hP2c.hHp] => cT hqT hrT hmT
    exact detTAt_mono (hTail4 cT (hP2c.csym hqT hrT) ((csym_reg_keep hrT xF).trans hxF2c)
      (by rw [hmT, ProCtx.m8]; csym_eval [hP2c.hHp, hOpt, hmem6, Option.isSome, Option.getD, Bool.false_eq_true]))
      (fun _ h => h) (by pm_omega) (by pm_omega) le_rfl
  | some u =>
    obtain ⟨hc_pos, hc_hp, hp_hp, hu_eq⟩ := hL.opkSome u hOpt; have hm_cOpt := hlo2c (rOpkOpt P.m0 P.fp P.dst) (by pm_omega)
    refine detTAt_ite_false_seq (lIte := 27) (tE := 18) hbI3 (by simp [condHolds, hu1_2c, hu4_2c, show rOpkOpt P.m0 P.fp P.dst ≠ 0 by pm_omega])
      (fun hbE => ?_) (by pm_omega) (by simp [harmE3, harmT3]) (by pm_omega) (by pm_omega)
    rw [harmE3]; let cE3t : RIs := ([.const u2 1] : RIs) ++ stScr 12 u2 ++ stScr 13 xA
    have hbE' : BlockAt p (o + 119 + 1) (([.load u1 u1] : RIs) ++ (maskLoad32E ++ cE3t)) := by simpa only [armE3, cE3t, List.append_assoc] using hbE
    det_split! hbE' => [hbLd, hbM, hbSt]
    pm_csym_step_ns 1 hbLd [hu1_2c, hm_cOpt] => cLd hqLd hrLd hmLd
    esr_dstep0 maskLoad32E_det (o + 121) hbM P.hp0 (P.m0 (rOpkOpt P.m0 P.fp P.dst)) P.m0 hw hfh hp_hp | cM => ⟨hqM, hmM, hxAM, hKM⟩
    · csym_reg hrLd [hu1_2c, hm_cOpt]
    · intro x hx; rw [hmLd]; exact hlo2c x hx
    have hPM : P.base cM := (hP2c.csym hqLd hrLd).k11 hqM fun i hi hA _ => hKM i hi hA
    have hxFM : cM.data.regs xF = rH3 P.m0 P.fp P.dst := (hKM xF (by decide) (by decide)).trans ((csym_reg_keep hrLd xF).trans hxF2c)
    have hxAM' : cM.data.regs xA = u := hxAM.trans hu_eq.symm
    pm_csym_end hbSt [cE3t, stScr] [hPM.hHp, hxAM'] => cSt hqSt hrSt hmSt
    exact detTAt_mono (hTail4 (goto cSt _) (hPM.csym hqSt hrSt) ((csym_reg_keep hrSt xF).trans hxFM)
      (by change cSt.data.mem = _; rw [hmSt, ProCtx.m8]; csym_eval [hPM.hHp, hxAM', hmM, hmLd]; rw [hmem6, hOpt]; rfl))
      (fun _ h => h) (by pm_omega) (by pm_omega) le_rfl

private theorem prologue_det_sst (o : Nat) (P : ProCtx w B0) (hb : BlockAt p o (prologueCode w P.dst o))
    (f0 : Nat) (hdst_fit : Fits w P.dst) :
    EDet o 187 (ProPre P.fp P.hp0 P.m0 P.q0 f0) (fun _ c' => SSt w P.K 1 0 (P.hp0 + 16) 0 c') 220 := by
  have hb' : BlockAt p o ((pro0Code w P.dst ++ (pro1aCode ++ pro1bCode)) ++ (pro2Code ++ (pro3Code (o + 119) ++ pro4Code))) := by
    unfold prologueCode at hb; simpa only [List.append_assoc] using hb
  det_split! hb' => [hbH, hbT]; refine detTAt_intro fun c0 hPre => ?_
  esr_dstep proHead_det o P hbH f0 hdst_fit => hMid
  esr_dstep_end proTail_det o P hbT => hRes
  exact hRes

/-! ### Stage (a) sub-block proofs -/

private theorem segA1_det (o : Nat) (hb : BlockAt p o (segA1Code o)) (K : ScanCtx) (g : GhostState Bytes) (tail : List Bool)
    (hw : 64 ≤ w) (hfh : Fits w (K.hp0 + 20))
    (hsl : SliceAt w K.m0 K.a_g K.hp0 1 (BitCodec.encode g.session.sessionVersion ++
      (BitCodec.encode g.session.localIdentity ++ (BitCodec.encode g.session.remoteIdentity ++
        (BitCodec.encode g.session.rootKey ++ (BitCodec.encode g.session.previousCounter ++ tail))))))
    (hB : K.hp0 + 16 ≤ B0 := by pm_omega) :
    let st := g.session
    let remBits := match st.remoteIdentity with | none => 1 | some _ => 257
    let remWire := match st.remoteIdentity with | none => 0 | some _ => 35
    let tot1 := u32FldLen st.sessionVersion.toNat + 35 + remWire + 34 + u32FldLen st.previousCounter.toNat
    EDet o 170 (SSt w K 1 0 (K.hp0 + 16) 0) (fun _ c' => SSt w K (1 + 288 + remBits + 288) tot1 (K.hp0 + 16) 0 c') 300 := by
  let st := g.session
  let remBits := match st.remoteIdentity with | none => 1 | some _ => 257
  let remWire := match st.remoteIdentity with | none => 0 | some _ => 35
  have hsl2 : SliceAt w K.m0 K.a_g K.hp0 33 (BitCodec.encode st.localIdentity ++
      (BitCodec.encode st.remoteIdentity ++ (BitCodec.encode st.rootKey ++ (BitCodec.encode st.previousCounter ++ tail)))) := by
    simpa [encode_bv_length] using hsl.right
  have hsl3 : SliceAt w K.m0 K.a_g K.hp0 289 (BitCodec.encode st.remoteIdentity ++
      (BitCodec.encode st.rootKey ++ (BitCodec.encode st.previousCounter ++ tail))) := by simpa [encode_idKey_len] using hsl2.right
  have hrem_enc : (BitCodec.encode st.remoteIdentity).length = remBits := by
    dsimp only [remBits, st]; cases g.session.remoteIdentity <;> simp [encode_opt_none, encode_opt_some, encode_idKey_len]
  have hsl3' : SliceAt w K.m0 K.a_g K.hp0 (289 + remBits) (BitCodec.encode st.rootKey ++ (BitCodec.encode st.previousCounter ++ tail)) := by
    simpa [hrem_enc] using hsl3.right
  have hsl_prev : SliceAt w K.m0 K.a_g K.hp0 (289 + remBits + 256) (BitCodec.encode st.previousCounter) :=
    (by simpa [encode_bv_length, Nat.add_assoc] using hsl3'.right :
      SliceAt w K.m0 K.a_g K.hp0 (289 + remBits + 256) (BitCodec.encode st.previousCounter ++ tail)).left
  have hu32_v := u32FldLen_le_6 st.sessionVersion.isLt; have hu32_p := u32FldLen_le_6 st.previousCounter.isLt
  have hrb_eq : 256 * st.remoteIdentity.isSome.toNat + 1 = remBits := by dsimp only [remBits, st]; cases g.session.remoteIdentity <;> rfl
  have hrw_eq : 35 * st.remoteIdentity.isSome.toNat = remWire := by dsimp only [remWire, st]; cases g.session.remoteIdentity <;> rfl
  have hrb_le : remBits ≤ 257 := by dsimp only [remBits, st]; cases g.session.remoteIdentity <;> simp
  have hrw_le : remWire ≤ 35 := by dsimp only [remWire, st]; cases g.session.remoteIdentity <;> simp
  have his_le : st.remoteIdentity.isSome.toNat ≤ 1 := by cases st.remoteIdentity <;> simp
  let aAdd : RIs := constByte u2 35#8 ++ ([.bin .add u3 u3 u2] : RIs) ++ addTot u3 ++ ldScr 1 xA
  let aAdv : RIs := const32 u4 ++ const256 u5 ++ ([.bin .add u4 u4 u5, .bin .add xS xS u4] : RIs)
  let bAll : RIs := const256 u5 ++ ([.bin .mul u5 u5 u3, .const u4 1, .bin .add u5 u5 u4, .bin .add xS xS u5] : RIs) ++
    constByte u2 35#8 ++ ([.bin .mul u2 u2 u3] : RIs) ++ addTot u2 ++ const256 u5 ++ ([.bin .add xS xS u5] : RIs)
  have hb' : BlockAt p o (rdKCode 4 8 ++ (([.copy xA u3] : RIs) ++ (u32FldLenCode (o + 28) ++
      (aAdd ++ (aAdv ++ (rdBitCode ++ (bAll ++ segA1cCode (o + 105)))))))) := by
    unfold segA1Code segA1aCode segA1bCode at hb; simpa only [aAdd, aAdv, bAll, List.append_assoc] using hb
  det_split! hb' => [hbRd, hbCp, hbU, hbAdd, hbAdv, hbRB, hbB, hb1c]
  refine detTAt_intro fun c0 hS => ?_
  esr_dstep0 scan_rd32_det o hbRd K 1 0 (K.hp0 + 16) 0 st.sessionVersion hw (fits_mono hfh (by pm_omega)) hsl.left | c1 => ⟨hS1', hm1, hu3_v, _⟩
  pm_csym_step_ns 1 hbCp [] => c1c hq1c hr1c hm1c
  esr_dstep u32FldLen_detT (o + 28) hbU st.sessionVersion.toNat c1.data.mem c1c.data.regs K.q0 hw st.sessionVersion.isLt | c2 => ⟨hq2, hm2, hu3_2, hK2⟩
  · exact hq1c.trans hS1'.core.hq
  · csym_reg hr1c [hu3_v]
  esr_dstep0 scan_addByteTot_det (o + 44) 35#8 hbAdd K 1 0 (K.hp0 + 16) 0 (u32FldLen st.sessionVersion.toNat) hw hfh (by pm_omega) (fits_64 hw (by pm_omega)) | c3 => ⟨hS3, _⟩
  · exact (hS1'.core.csymS hq1c hr1c).k11 hq2 ((hK2 xS (by decide) (by decide)).trans ((csym_reg_keep hr1c xS).trans hS1'.core.hxS)) (fun i hi hA _ _ _ => hK2 i hi hA)
  · exact (hm2.trans hm1).symm ▸ hS.mem
  have hS3' : SSt w K 1 (u32FldLen st.sessionVersion.toNat + 35) (K.hp0 + 16) 0 c3 := by simpa using hS3
  pm_csym_step_ns 10 hbAdv [aAdv, const32, const256] [hS3'.core.hxS] => c4 hq4 hr4 hm4
  have hS4 : SSt w K 289 (u32FldLen st.sessionVersion.toNat + 35) (K.hp0 + 16) 0 c4 := hS3'.csym hq4 hr4 hm4 (by csym_reg hr4 [hS3'.core.hxS])
  esr_dstep0 scan_rdBit_det (o + 70) hbRB K 289 (u32FldLen st.sessionVersion.toNat + 35) (K.hp0 + 16) 0
    st.remoteIdentity.isSome hw (fits_mono hfh (by pm_omega)) (fits_64 hw (by decide)) (slice_opt_tag hsl3) | c5 => ⟨hS5, _, hu3_5, _, _⟩
  have h35_fit : Fits w (35 * st.remoteIdentity.isSome.toNat) := by cases st.remoteIdentity <;> exact fits_64 hw (by simp)
  have htot35_fit : Fits w (u32FldLen st.sessionVersion.toNat + 35 + 35 * st.remoteIdentity.isSome.toNat) := by
    cases st.remoteIdentity <;> exact fits_64 hw (by simp; pm_omega)
  pm_csym_step 26 hbB [bAll, const256, constByte, addTot, ldScr, stScr] [hS5.core.hHp, hS5.core.hxS, hS5.mem.s3, hu3_5] => c7 hq7 hr7 hm7
  have hmem7 : c7.data.mem = Function.update c5.data.mem (K.hp0 + 3) (u32FldLen st.sessionVersion.toNat + 35 + 35 * st.remoteIdentity.isSome.toNat) := by
    rw [hm7]; csym_eval [hS5.core.hHp, hS5.mem.s3, hu3_5]; congr 1
  have hS7 : SSt w K (289 + remBits + 256) (u32FldLen st.sessionVersion.toNat + 35 + remWire) (K.hp0 + 16) 0 c7 := by
    rw [← hrb_eq, ← hrw_eq]
    exact ⟨hS5.core.csym hq7 hr7 (by csym_reg hr7 [hS5.core.hxS, hu3_5]), (csym_reg_keep hr7 xA).trans hS5.hxA, hS5.mem.upd3 hmem7⟩
  esr_dstep_end scan_rd32_addByteTot_det (o + 105) 34#8 hb1c K (289 + remBits + 256)
    (u32FldLen st.sessionVersion.toNat + 35 + remWire) (K.hp0 + 16) 0 st.previousCounter hw hfh
    (fits_64 hw (by pm_omega)) (fits_64 hw (by pm_omega)) hsl_prev => hS8
  rwa [show 289 + remBits + 256 + 32 = 1 + 288 + remBits + 288 by pm_omega,
    show u32FldLen st.sessionVersion.toNat + 35 + remWire + (u32FldLen st.previousCounter.toNat + (34#8 : BitVec 8).toNat) =
      u32FldLen st.sessionVersion.toNat + 35 + remWire + 34 + u32FldLen st.previousCounter.toNat by simp only [BitVec.toNat_ofNat]; pm_omega] at hS8

private def scWireLen : Option SenderChain → Nat | none => 0 | some sc => 107 + u32FldLen sc.chainKey.index.toNat

private theorem segA2_det (o : Nat) (hb : BlockAt p o (segA2Code o)) (K : ScanCtx) (S tot : Nat) (sc? : Option SenderChain) (tail : List Bool)
    (hw : 64 ≤ w) (hfh : Fits w (K.hp0 + 20)) (hsl : SliceAt w K.m0 K.a_g K.hp0 S (BitCodec.encode sc? ++ tail))
    (htot_fit : Fits w (tot + 120)) (hB : K.hp0 + 16 ≤ B0 := by pm_omega) :
    EDet o 85 (SSt w K S tot (K.hp0 + 16) 0) (fun _ c' => SSt w K (S + (BitCodec.encode sc?).length) (tot + scWireLen sc?) (K.hp0 + 16) 0 c') 160 := by
  have hb' : BlockAt p o ((rdBitCode ++ ([.const u5 1, .bin .add xS xS u5] : RIs)) ++ iteCode (.eq u3 u4) (scSomeArm (o + 12)) [] (o + 11)) := by
    unfold segA2Code at hb; simpa only [List.append_assoc] using hb
  det_split! hb' => [hbPre, hbI]; refine detTAt_intro fun c0 hS => ?_
  esr_dstep scan_rdBitInc_det o hbPre K S tot (K.hp0 + 16) 0 sc?.isSome hw (fits_mono hfh (by pm_omega))
    (fits_mono hsl.1 (by cases sc? <;> simp [encode_opt_none, encode_opt_some])) (slice_opt_tag hsl) | c1 => ⟨hS, _, hu3, hu4⟩
  cases sc? with
  | none =>
    exact detTAt_ite_true1 hbI (by simp [condHolds, hu3, hu4])
      (fun _ => detTAt_done (by simpa [encode_opt_none, scWireLen] using hS.goto)) (by pm_omega) (by simp) (by pm_omega)
  | some sc =>
    have hsc_len : (BitCodec.encode (some sc)).length = 801 := by
      rw [encode_opt_some, List.length_append, List.length_singleton, encode_senderChain_eq,
        List.length_append, List.length_append, List.length_append, encode_pk_len, encode_privKey_len, encode_bv_length, encode_bv_length]
    have hsl_idx : SliceAt w K.m0 K.a_g K.hp0 (S + 769) (BitCodec.encode sc.chainKey.index) := by
      rw [encode_opt_some, encode_senderChain_eq] at hsl; have h1 := hsl.left.right
      simp only [List.length_singleton] at h1; simpa [encode_pk_len, encode_privKey_len, encode_bv_length, Nat.add_assoc] using h1.right.right.right
    have hf801 : Fits w (S + 801) := fits_mono hsl.1 (by rw [List.length_append, hsc_len]; pm_omega)
    have := u32FldLen_le_6 sc.chainKey.index.isLt; have hscArm : (scSomeArm (o + 12)).length = 72 := by simp [scSomeArm]
    refine detTAt_ite_false hbI (by simp [condHolds, hu3, hu4]) (fun hbE => ?_) (by simp [hscArm]) (by pm_omega)
    rw [hscArm]; let ePre : RIs := const256 u5 ++ ([.const u2 3, .bin .mul u5 u5 u2, .bin .add xS xS u5] : RIs)
    have hbE' : BlockAt p (o + 12) (ePre ++ (rdKCode 4 8 ++ const32 u5 ++ ([.bin .add xS xS u5, .copy xA u3] : RIs) ++
        u32FldLenCode (o + 52) ++ constByte u2 107#8 ++ ([.bin .add u3 u3 u2] : RIs) ++ addTot u3 ++ ldScr 1 xA)) := by
      unfold scSomeArm at hbE; simpa only [ePre, List.append_assoc] using hbE
    det_split! hbE' => [hbE0, hbER]
    pm_csym_step_ns 7 hbE0 [ePre, const256] [hS.core.hxS] => c2 hq2 hr2 hm2
    have hS1 : SSt w K (S + 769) tot (K.hp0 + 16) 0 c2 := hS.csym hq2 hr2 hm2 (by csym_reg hr2 [hS.core.hxS])
    esr_dstep_end scan_rd32_addByteTot_det (o + 19) 107#8 hbER K (S + 769) tot (K.hp0 + 16) 0 sc.chainKey.index hw hfh
      (by simpa only [show S + 769 + 32 = S + 801 by pm_omega] using hf801)
      (fits_mono htot_fit (by simp only [BitVec.toNat_ofNat]; pm_omega)) hsl_idx => hS2
    rw [show S + 769 + 32 = S + (BitCodec.encode (some sc)).length by rw [hsc_len],
      show tot + (u32FldLen sc.chainKey.index.toNat + (107#8 : BitVec 8).toNat) = tot + scWireLen (some sc) by
        simp only [scWireLen, BitVec.toNat_ofNat]; pm_omega] at hS2
    exact hS2.goto

private def mkScanTime : List MessageKeyGenerator → Nat | [] => 1 | mk :: mks => (15 * mk.seed.length + 340) + mkScanTime mks

private theorem mkScanLoop_det (oM : Nat) (hbM : BlockAt p oM (mkScanLoop oM)) (K : ScanCtx)
    (hp1 tot p_rc rcCnt : Nat) (hw : 64 ≤ w) (hfh1 : Fits w (hp1 + 20)) (hB : hp1 ≤ B0) :
    ∀ (mks : List MessageKeyGenerator) (S p_mk rcAcc : Nat) (tail : List Bool) (m_above : Nat → Nat),
      K.hp0 + 16 ≤ p_rc → p_rc + 3 ≤ p_mk → p_mk + 2 * mks.length ≤ hp1 →
      Fits w (rcAcc + (mks.map fun mk => lenFld 0x22#8 (mkWireBody mk)).flatten.length) →
      SliceAt w K.m0 K.a_g K.hp0 S (BitCodec.encode mks ++ tail) →
      EDet oM 162
        (fun c => SSt w K S tot p_mk rcCnt c ∧ c.data.mem (K.hp0 + 0) = rcAcc ∧ c.data.mem (K.hp0 + 7) = p_rc ∧
          c.data.regs u3 = (if mks.isEmpty then 0 else 1) ∧ c.data.regs u4 = 0 ∧
          (∀ x, K.hp0 + 16 ≤ x → x < p_mk → c.data.mem x = m_above x))
        (fun _ c' => SSt w K (S + (BitCodec.encode mks).length - 1) tot (p_mk + 2 * mks.length) rcCnt c' ∧
          c'.data.mem (K.hp0 + 0) = rcAcc + (mks.map fun mk => lenFld 0x22#8 (mkWireBody mk)).flatten.length ∧
          c'.data.mem (K.hp0 + 7) = p_rc ∧ MkTableAt c'.data.mem p_mk mks ∧
          (∀ x, K.hp0 + 16 ≤ x → x < p_mk → c'.data.mem x = m_above x)) (mkScanTime mks)
  | [], S, p_mk, rcAcc, _, m_above, _, _, _, _, _ => by
    obtain ⟨hbr, _, _⟩ := loopParts 160 hbM; refine detTAt_intro fun c0 ⟨hS, hm0', hm7, hu3, hu4, hab⟩ => ?_
    exact detTAt_loop_done hbr (by simp [condHolds, hu3, hu4])
      ⟨by simpa [encode_list_nil] using hS.goto, by simpa using hm0', hm7, trivial, hab⟩ rfl (by simp [mkScanTime])
  | mk :: mks, S, p_mk, rcAcc, tail, m_above, hp_rc, hrc_mk, hmk_hp1, hrc_fit, hsl => by
    have hfp_fit : Fits w K.hp0 := fits_mono hfh1 (by pm_omega); obtain ⟨hbr, hbB, hj⟩ := loopParts 160 hbM
    let oB := oM + 1; let S_seed := S + 1; let S_ctr := S_seed + 9 * mk.seed.length + 1; let S_next := S_ctr + 32
    have hmk_enc_len : (BitCodec.encode mk).length = 9 * mk.seed.length + 33 := by
      rw [encode_messageKey_eq, List.length_append, List.length_append, fl_length, List.length_singleton, encode_bv_length]
    have hS_next_eq : S_next = S + 1 + (BitCodec.encode mk).length := by rw [hmk_enc_len]; dsimp only [S_next, S_ctr, S_seed]; pm_omega
    have hsl_cons : SliceAt w K.m0 K.a_g K.hp0 (S + 1) (BitCodec.encode mk ++ (BitCodec.encode mks ++ tail)) := by
      rw [encode_list_cons, List.append_assoc, List.append_assoc] at hsl; simpa using hsl.right
    have hsl_seed : SliceAt w K.m0 K.a_g K.hp0 S_seed (fl mk.seed ++ [false]) := by
      rw [encode_messageKey_eq, List.append_assoc] at hsl_cons; exact hsl_cons.left
    have hsl_ctr : SliceAt w K.m0 K.a_g K.hp0 S_ctr (BitCodec.encode mk.counter) := by
      rw [encode_messageKey_eq, List.append_assoc] at hsl_cons; have h1 := hsl_cons.right
      simp only [List.length_append, fl_length, List.length_singleton] at h1; exact h1.left
    have hsl_mks : SliceAt w K.m0 K.a_g K.hp0 S_next (BitCodec.encode mks ++ tail) := by have h1 := hsl_cons.right; rwa [← hS_next_eq] at h1
    have hsl_next_tag := slice_list_tag hsl_mks
    have hseed_fit20 : Fits w (mk.seed.length + 20) := by
      have hf := hsl_seed.1; simp only [List.length_append, fl_length, List.length_singleton] at hf
      have : (2 : Nat) ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
      have : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
      unfold Fits at hf ⊢; pm_omega
    let mkBodyL := (mkWireBody mk).length; let mkFldL := (lenFld 0x22#8 (mkWireBody mk)).length
    have hmkFldL_eq : mkFldL = 1 + lebLen (mkBodyL % 2 ^ 64) + mkBodyL := lenFld_length _ _
    have := lebLen_mod64 mkBodyL
    have hmkFld_fit : Fits w (rcAcc + mkFldL) := fits_mono hrc_fit (by simp only [List.map_cons, List.flatten_cons, List.length_append]; pm_omega)
    let m_above' := Function.update (Function.update m_above p_mk mkBodyL) (p_mk + 1) mk.seed.length
    let cSt0 : RIs := ldScr 6 u1 ++ ([.store u1 xF, .const u4 1, .bin .add u2 u1 u4, .store u2 xE, .const u4 2, .bin .add u1 u1 u4] : RIs) ++ stScr 6 u1 ++ ([.copy xA xF] : RIs)
    let cEnd : RIs := ([.const u4 1, .bin .add u3 u3 u4, .bin .add u3 u3 xF] : RIs) ++ ldScr 0 u1 ++ ([.bin .add u1 u1 u3] : RIs) ++ stScr 0 u1 ++ ldScr 1 xA
    have hbB' : BlockAt p oB (([.const u5 1, .bin .add xS xS u5] : RIs) ++ (scan1BytesCode (oB + 2) ++ (rdKCode 4 8 ++
        ((const32 u5 ++ ([.bin .add xS xS u5] : RIs)) ++ (mkBodyLenCode (oB + 61) ++ (cSt0 ++ ((maskMod64XACode ++ lebLenCode (oB + 128)) ++ (cEnd ++ rdBitCode)))))))) := by
      unfold mkScanBody at hbB; simpa only [oB, cSt0, cEnd, List.append_assoc] using hbB
    det_split! hbB' => [hb0, hbScan, hbRd, hbAdv32, hbMkL, hbSt0, hbMLeb, hbEnd, hbPrb]
    have hb_ite : (!mks.isEmpty).toNat = (if mks.isEmpty then 0 else 1) := by cases mks <;> rfl
    have hpos_mks : 1 ≤ (BitCodec.encode mks).length := by cases mks <;> simp [encode_list_nil, encode_list_cons]
    simp only [List.length_cons] at hmk_hp1; refine detTAt_intro fun c0 ⟨hS0, hm0_0, hm7_0, hu3_0, hu4_0, hab_0⟩ => ?_
    refine detTAt_loop_step (tB := 15 * mk.seed.length + 338) hbr hj (by simp [condHolds, hu3_0, hu4_0]) ?_ rfl (by simp only [mkScanTime]; pm_omega)
    have hfit_s1 : Fits w (S + 1) := fits_mono hsl_seed.1 (by pm_omega)
    pm_csym_step_ns 2 hb0 [hS0.core.hxS] => c1 hq1 hr1 hm1
    have hS1 : SSt w K S_seed tot p_mk rcCnt c1 := hS0.csym hq1 hr1 hm1 (by csym_reg hr1 [hS0.core.hxS, S_seed])
    esr_dstep scan_scan1_det (oB + 2) hbScan K S_seed tot p_mk rcCnt mk.seed hw hfp_fit hsl_seed | c2 => ⟨hS2, hm2, hxE2⟩
    esr_dstep0 scan_rd32_det (oB + 29) hbRd K S_ctr tot p_mk rcCnt mk.counter hw hfp_fit hsl_ctr | c3 => ⟨hS3, hm3, hu3_c, hK3⟩
    have hxE3 : c3.data.regs xE = mk.seed.length := (hK3 xE (by decide)).trans hxE2
    have hf_next : Fits w (S_ctr + 32) := by simpa [encode_bv_length] using hsl_ctr.1
    pm_csym_step_ns 5 hbAdv32 [const32] [hS3.core.hxS] => c4 hq4 hr4 hm4
    have hS4 : SSt w K S_next tot p_mk rcCnt c4 := hS3.csym hq4 hr4 hm4 (by csym_reg hr4 [hS3.core.hxS, S_next, S_ctr])
    have hm4_0 : c4.data.mem = c0.data.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    esr_dstep mkBodyLen_detT (oB + 61) hbMkL mk hw hseed_fit20 | c5 => ⟨hq5, hm5, hxF5, hxE5, hK5⟩
    · exact (csym_reg_keep hr4 u3).trans hu3_c
    · exact (csym_reg_keep hr4 xE).trans hxE3
    have hm5_0 : c5.data.mem = c0.data.mem := hm5.trans hm4_0
    have hC5 : SCore w K S_next c5 := hS4.core.k11 (hq5.trans hS4.core.hq) ((hK5 xS (by decide) (by decide) (by decide)).trans hS4.core.hxS) (fun i hi hA _ _ hF => hK5 i hi hA hF)
    pm_csym_step 13 hbSt0 [cSt0, ldScr, stScr] [hm5_0, hC5.hHp, hS0.mem.s6, hxF5] => c6 hq6 hr6 hm6'
    let mem_st := Function.update (Function.update (Function.update c0.data.mem p_mk mkBodyL) (p_mk + 1) mk.seed.length) (K.hp0 + 6) (p_mk + 2)
    have hm6 : c6.data.mem = mem_st := by rw [hm6']; csym_eval [hm5_0, hC5.hHp, hS0.mem.s6, hxF5, hxE5]; rfl
    have hm_st_scr (k : Nat) (h16 : k < 16 := by decide) (h6 : k ≠ 6 := by decide) : mem_st (K.hp0 + k) = c0.data.mem (K.hp0 + k) := by
      simp only [mem_st, Function.update_apply, show K.hp0 + k ≠ K.hp0 + 6 by pm_omega, show K.hp0 + k ≠ p_mk + 1 by pm_omega, show K.hp0 + k ≠ p_mk by pm_omega, ↓reduceIte]
    have hm0_st : mem_st K.hp0 = rcAcc := by simpa using (hm_st_scr 0).trans hm0_0
    have hm1_st : mem_st (K.hp0 + 1) = K.a_g := (hm_st_scr 1).trans hS0.mem.s1
    have hC6 : SCore w K S_next c6 := hC5.csymS hq6 hr6
    have hxA_st0 : c6.data.regs xA = mkBodyL := by csym_reg hr6 [hxF5]; rfl
    esr_dstep scan_maskLeb_det (oB + 119) hbMLeb K S_next mkBodyL hw | c7 => ⟨hC7, hm7, hu3_7, hK7⟩
    have hm7_st : c7.data.mem = mem_st := hm7.trans hm6
    have hxF7 : c7.data.regs xF = mkBodyL := (hK7 xF (by decide) (by decide)).trans ((csym_reg_keep hr6 xF).trans hxF5)
    pm_csym_step 13 hbEnd [cEnd, ldScr, stScr] [hm7_st, hu3_7, hC7.hHp, hxF7, hm0_st, Nat.add_zero] => c8 hq8 hr8 hm8'
    have hm8 : c8.data.mem = Function.update mem_st K.hp0 (rcAcc + mkFldL) := by
      rw [hm8']; csym_eval [hm7_st, hu3_7, hC7.hHp, hxF7, hm0_st, Nat.add_zero]; congr 1; rw [hmkFldL_eq]; pm_omega
    have hS8 : SSt w K S_next tot (p_mk + 2) rcCnt c8 :=
      ⟨hC7.csymS hq8 hr8, by csym_reg hr8 [hm7_st, hC7.hHp, Nat.add_zero, show K.hp0 + 1 ≠ K.hp0 by pm_omega, hm1_st],
       hS0.mem.upd (fun z _ h0 _ h6 _ _ _ => by rw [hm8, Function.update_of_ne h0]; simp only [mem_st, Function.update_apply, h6, show z ≠ p_mk + 1 by pm_omega, show z ≠ p_mk by pm_omega, ↓reduceIte])
         (by rw [hm8]; pm_upd_fast; exact (hm_st_scr 3).trans hS0.mem.s3) (by rw [hm8]; pm_upd_fast; simp [mem_st]) (by rw [hm8]; pm_upd_fast; exact (hm_st_scr 15).trans hS0.mem.s15)⟩
    esr_dstep0_end scan_rdBit_det (oB + 151) hbPrb K S_next tot (p_mk + 2) rcCnt (!mks.isEmpty) hw hfp_fit (fits_mono hsl_next_tag.1 (by pm_omega)) hsl_next_tag => ⟨hS9, hm9, hu3_9, hu4_9, _⟩
    refine sTBe (mkScanLoop_det oM hbM K hp1 tot p_rc rcCnt hw hfh1 hB mks S_next (p_mk + 2) (rcAcc + mkFldL) tail m_above'
      hp_rc (by pm_omega) (by pm_omega) (by simpa only [List.map_cons, List.flatten_cons, List.length_append, Nat.add_assoc] using hrc_fit) hsl_mks)
      ⟨hS9.goto, (congrFun hm9 _).trans (by rw [hm8]; simp),
        (congrFun hm9 _).trans (by rw [hm8]; pm_upd_fast; exact (hm_st_scr 7).trans hm7_0), hu3_9.trans hb_ite, hu4_9,
        fun x hx1 hx2 => by
          change _cStep.data.mem x = m_above' x; rw [congrFun hm9 x, hm8, Function.update_of_ne (by pm_omega)]
          simp only [mem_st, m_above', Function.update_apply, show x ≠ K.hp0 + 6 by pm_omega, ↓reduceIte]; split_ifs <;> first | rfl | exact hab_0 x hx1 (by pm_omega)⟩
      (fun _ ⟨hS', hm0', hm7', hmk_rest, hab'⟩ => ?_) (by pm_omega) (by pm_omega) (by simp only [mkScanTime]; pm_omega)
    rw [show S_next + (BitCodec.encode mks).length - 1 = S + (BitCodec.encode (mk :: mks)).length - 1 by
        rw [hS_next_eq, encode_list_cons, List.length_append, List.length_append, List.length_singleton]; pm_omega,
      show p_mk + 2 + 2 * mks.length = p_mk + 2 * (mk :: mks).length by simp only [List.length_cons]; pm_omega] at hS'
    exact ⟨hS', by simpa only [List.map_cons, List.flatten_cons, List.length_append, ← Nat.add_assoc] using hm0', hm7',
      ⟨by simpa [m_above', Function.update_apply, show p_mk ≠ p_mk + 1 by pm_omega] using hab' p_mk (by pm_omega) (by pm_omega),
       by simpa [m_above'] using hab' (p_mk + 1) (by pm_omega) (by pm_omega), hmk_rest⟩,
      fun x hx1 hx2 => by simpa [m_above', Function.update_apply, show x ≠ p_mk + 1 by pm_omega, show x ≠ p_mk by pm_omega] using hab' x hx1 (by pm_omega)⟩

private def writeMkTbl (m : Nat → Nat) : Nat → List MessageKeyGenerator → (Nat → Nat)
  | _, [] => m | p, mk :: mks => writeMkTbl (Function.update (Function.update m p (mkWireBody mk).length) (p + 1) mk.seed.length) (p + 2) mks

private theorem writeMkTbl_lt (m : Nat → Nat) : ∀ (p : Nat) (mks : List MessageKeyGenerator) (x : Nat), x < p → writeMkTbl m p mks x = m x
  | _, [], _, _ => rfl | p, _ :: mks, x, hx => by rw [writeMkTbl, writeMkTbl_lt _ (p + 2) mks x (by pm_omega)]; simp [show x ≠ p + 1 by pm_omega, show x ≠ p by pm_omega]

private theorem writeMkTbl_mkTableAt (p : Nat) (mks : List MessageKeyGenerator) (m : Nat → Nat) : MkTableAt (writeMkTbl m p mks) p mks := by
  induction mks generalizing p m with
  | nil => trivial
  | cons mk mks ih => exact ⟨by rw [writeMkTbl, writeMkTbl_lt _ (p + 2) mks p (by pm_omega)]; simp, by rw [writeMkTbl, writeMkTbl_lt _ (p + 2) mks (p + 1) (by pm_omega)]; simp, ih (p + 2) _⟩

private theorem mkScan_mem_eq : ∀ (p_mk : Nat) (mks : List MessageKeyGenerator) (m m_above : Nat → Nat),
    MkTableAt m p_mk mks → ∀ x, p_mk ≤ x → x < p_mk + 2 * mks.length → m x = writeMkTbl m_above p_mk mks x
  | _, [], _, _, _, _, hx1, hx2 => by simp at hx2; pm_omega
  | p_mk, _ :: mks, m, _, ⟨hm0, hm1, hrest⟩, x, hx1, hx2 => by
    simp only [writeMkTbl]; by_cases hx_lt : x < p_mk + 2
    · rw [writeMkTbl_lt _ (p_mk + 2) mks x hx_lt]; by_cases hx1' : x = p_mk + 1; · simp [hx1', hm1]
      · simp [show x = p_mk by pm_omega, hm0]
    · exact mkScan_mem_eq (p_mk + 2) mks m _ hrest x (by pm_omega) (by simp only [List.length_cons] at hx2; pm_omega)

private def rcScanTime : List ReceiverChain → Nat | [] => 1 | rc :: rcs => (400 + mkScanTime rc.messageKeys) + rcScanTime rcs
private def ckWireLen : Option ChainKey → Nat | none => 0 | some ck => 36 + u32FldLen ck.index.toNat

private theorem ckSomeArm_det (oC : Nat) (hbE : BlockAt p oC (ckSomeArm oC)) (K : ScanCtx)
    (S tot rcPos rcCnt : Nat) (ck : ChainKey) (hw : 64 ≤ w) (hfh : Fits w (K.hp0 + 20))
    (hf546 : Fits w (S + 546)) (hsl_ck_idx : SliceAt w K.m0 K.a_g K.hp0 (S + 514) (BitCodec.encode ck.index))
    (hB : K.hp0 + 16 ≤ B0 := by pm_omega) :
    EDet oC 70 (fun c => SSt w K (S + 258) tot rcPos rcCnt c ∧ c.data.mem (K.hp0 + 0) = 35)
      (fun c c' => SSt w K (S + 546) tot rcPos rcCnt c' ∧
        c'.data.mem = Function.update c.data.mem K.hp0 (35 + (36 + u32FldLen ck.index.toNat))) 135 := by
  have := u32FldLen_le_6 ck.index.isLt
  let cCT : RIs := constByte u2 36#8 ++ ([.bin .add u2 u2 u3] : RIs) ++ ldScr 0 u1 ++ ([.bin .add u1 u1 u2] : RIs) ++ stScr 0 u1 ++ ldScr 1 xA
  have hbE' : BlockAt p oC ((const256 u5 ++ ([.bin .add xS xS u5] : RIs)) ++
      ((rdKCode 4 8 ++ const32 u5 ++ ([.bin .add xS xS u5, .copy xA u3] : RIs) ++ u32FldLenCode (oC + 38)) ++ cCT)) := by
    unfold ckSomeArm at hbE; simpa only [cCT, List.append_assoc] using hbE
  det_split! hbE' => [hbC0, hbCR, hbCT]; refine detTAt_intro fun c3 ⟨hS3, hm0_3⟩ => ?_
  pm_csym_step_ns 5 hbC0 [const256] [hS3.core.hxS] => c3a hq3a hr3a hm3a
  have hS3a : SSt w K (S + 514) tot rcPos rcCnt c3a := hS3.csym hq3a hr3a hm3a (by csym_reg hr3a [hS3.core.hxS])
  esr_dstep scan_rd32_u32Len_det (oC + 5) hbCR K.a_g (S + 514) K.hp0 K.q0 K.m0 ck.index hw (fits_mono hfh (by pm_omega))
    (by simpa [Nat.add_assoc] using hf546) hsl_ck_idx | c3b => ⟨hq3b, hm3b, hu3_3b, hxS3b, hK3b⟩
  · exact hS3a.core.hq
  · exact hS3a.core.hW
  · exact hS3a.core.hM
  · exact hS3a.hxA
  · exact hS3a.core.hxS
  · exact hS3a.mem.lo
  have hC3b : SCore w K (S + 546) c3b := hS3a.core.k11 hq3b (by simpa [Nat.add_assoc] using hxS3b) (fun i hi hA hS' _ _ => hK3b i hi hA hS')
  have hm3b' : c3b.data.mem = c3.data.mem := hm3b.trans hm3a
  have hm0_3b : c3b.data.mem K.hp0 = 35 := by simpa using (congrFun hm3b' (K.hp0 + 0)).trans hm0_3
  have hm1_3b : c3b.data.mem (K.hp0 + 1) = K.a_g := (congrFun hm3b _).trans hS3a.mem.s1
  pm_csym_end hbCT [cCT, constByte, ldScr, stScr] [hC3b.hHp, hu3_3b, hm0_3b, Nat.add_zero] => c4 hq4 hr4 hm4
  have hm_ct : c4.data.mem = Function.update c3.data.mem K.hp0 (35 + (36 + u32FldLen ck.index.toNat)) := by
    rw [hm4]; csym_eval [hC3b.hHp, hu3_3b, hm0_3b, hm3b', Nat.add_zero]; congr 1
  exact ⟨⟨hC3b.csymS hq4 hr4, by csym_reg hr4 [hC3b.hHp, Nat.add_zero, show K.hp0 + 1 ≠ K.hp0 by pm_omega, hm1_3b], hS3.mem.upd0 hm_ct⟩, hm_ct⟩

private theorem ckIte_det (oR : Nat)
    (hbCkI : BlockAt p (oR + 49) (iteCode (.eq u3 u4) (ckSomeArm (oR + 50)) [] (oR + 49)))
    (K : ScanCtx) (S p_rc tot rcCnt : Nat) (ck? : Option ChainKey) (tail : List Bool) (m_pre_mk : Nat → Nat)
    (hw : 64 ≤ w) (hfh : Fits w (K.hp0 + 20)) (_hp_rc : K.hp0 + 16 ≤ p_rc)
    (hsl_ck : SliceAt w K.m0 K.a_g K.hp0 (S + 257) (BitCodec.encode ck? ++ tail)) (hB : K.hp0 + 16 ≤ B0 := by pm_omega) :
    EDet (oR + 49) 72
      (fun c => SSt w K (S + 258) tot (p_rc + 3) (rcCnt + 1) c ∧ c.data.mem (K.hp0 + 0) = 35 ∧
        c.data.mem (K.hp0 + 7) = p_rc ∧ c.data.regs u3 = ck?.isSome.toNat ∧ c.data.regs u4 = 0 ∧
        ∀ x, K.hp0 + 16 ≤ x → x < p_rc + 3 → x ≠ p_rc → x ≠ p_rc + 2 → c.data.mem x = m_pre_mk x)
      (fun _ c' => SSt w K (S + 257 + (BitCodec.encode ck?).length) tot (p_rc + 3) (rcCnt + 1) c' ∧
        c'.data.mem (K.hp0 + 0) = 35 + ckWireLen ck? ∧ c'.data.mem (K.hp0 + 7) = p_rc ∧
        ∀ x, K.hp0 + 16 ≤ x → x < p_rc + 3 → x ≠ p_rc → x ≠ p_rc + 2 → c'.data.mem x = m_pre_mk x) 140 := by
  refine detTAt_intro fun c3 ⟨hS3, hm0_3, hm7_3, hu3_3, hu4_3, hab_3⟩ => ?_
  cases ck? with
  | none =>
    exact detTAt_ite_true1 hbCkI (by simp [condHolds, hu3_3, hu4_3])
      (fun _ => detTAt_done ⟨by simpa [encode_opt_none, Nat.add_assoc] using hS3.goto, by simpa [ckWireLen] using hm0_3, hm7_3, hab_3⟩)
      (by pm_omega) (by simp only [ckSomeArm_length, List.length_nil]) (by pm_omega)
  | some ck =>
    have hck_enc : (BitCodec.encode (some ck)).length = 289 := by
      rw [encode_opt_some, encode_chainKey_eq, List.length_append, List.length_append, List.length_singleton, encode_bv_length, encode_bv_length]
    have hsl_ck_idx : SliceAt w K.m0 K.a_g K.hp0 (S + 514) (BitCodec.encode ck.index) := by
      have h1 := hsl_ck.left; rw [encode_opt_some, encode_chainKey_eq] at h1
      have h2 := h1.right; simp only [List.length_singleton] at h2; simpa [encode_bv_length, Nat.add_assoc] using h2.right
    have hf546 : Fits w (S + 546) := fits_mono hsl_ck.right.1 (by rw [hck_enc]; pm_omega)
    refine detTAt_ite_false hbCkI (by simp [condHolds, hu3_3, hu4_3]) (fun hbE => ?_) (by simp only [ckSomeArm_length, List.length_nil]) (by pm_omega)
    rw [ckSomeArm_length]
    esr_dstep_end ckSomeArm_det (oR + 50) hbE K S tot (p_rc + 3) (rcCnt + 1) ck hw hfh hf546 hsl_ck_idx => ⟨hS4, hm_ct⟩
    · simpa [Nat.add_assoc] using hS3.goto
    exact ⟨by rw [hck_enc, show S + 257 + 289 = S + 546 by pm_omega]; exact hS4.goto,
      by dsimp only [goto]; rw [hm_ct]; simp [ckWireLen],
      by dsimp only [goto]; rw [hm_ct]; pm_upd_fast; exact hm7_3,
      fun x h1 h2 h3 h4 => by dsimp only [goto]; rw [hm_ct, Function.update_of_ne (by pm_omega)]; exact hab_3 x h1 h2 h3 h4⟩

private theorem rcScanMkAndTail_det (oR : Nat) (hb : BlockAt p (oR + 121) (rdBitCode ++ mkScanLoop (oR + 130) ++ rcTailCode (oR + 292)))
    (K : ScanCtx) (hp1 S p_rc tot rcCnt : Nat) (rc : ReceiverChain) (rcs : List ReceiverChain) (tail : List Bool) (m_above : Nat → Nat)
    (hw : 64 ≤ w) (hfh1 : Fits w (hp1 + 20)) (hp_rc : K.hp0 + 16 ≤ p_rc) (hp_next_le : p_rc + 3 + 2 * rc.messageKeys.length ≤ hp1)
    (hrcFld_fit : Fits w (tot + (lenFld 0x3a#8 (rcWireBody rc)).length))
    (hsl_mks : SliceAt w K.m0 K.a_g K.hp0 (S + 257 + (BitCodec.encode rc.chainKey).length) (BitCodec.encode rc.messageKeys ++ (BitCodec.encode rcs ++ tail)))
    (hsl_rc_next_tag : SliceAt w K.m0 K.a_g K.hp0 (S + 1 + (BitCodec.encode rc).length) [!rcs.isEmpty])
    (hB : hp1 ≤ B0 := by pm_omega) :
    let S_mks := S + 257 + (BitCodec.encode rc.chainKey).length
    let S_next := S + 1 + (BitCodec.encode rc).length
    let p_next := p_rc + 3 + 2 * rc.messageKeys.length
    let m_pre_mk := Function.update m_above (p_rc + 1) (S + 1)
    let m_post_rc := Function.update (Function.update (writeMkTbl m_pre_mk (p_rc + 3) rc.messageKeys) p_rc (rcWireBody rc).length) (p_rc + 2) p_next
    EDet (oR + 121) 228
      (fun c => SSt w K S_mks tot (p_rc + 3) (rcCnt + 1) c ∧ c.data.mem (K.hp0 + 0) = 35 + ckWireLen rc.chainKey ∧
        c.data.mem (K.hp0 + 7) = p_rc ∧ ∀ x, K.hp0 + 16 ≤ x → x < p_rc + 3 → x ≠ p_rc → x ≠ p_rc + 2 → c.data.mem x = m_pre_mk x)
      (fun _ c' => SSt w K S_next (tot + (lenFld 0x3a#8 (rcWireBody rc)).length) p_next (rcCnt + 1) c' ∧
        c'.data.regs u3 = (if rcs.isEmpty then 0 else 1) ∧ c'.data.regs u4 = 0 ∧
        ∀ x, K.hp0 + 16 ≤ x → x < p_next → c'.data.mem x = m_post_rc x) (190 + mkScanTime rc.messageKeys) := by
  have hfp_fit : Fits w K.hp0 := fits_mono hfh1 (by pm_omega)
  let S_mks := S + 257 + (BitCodec.encode rc.chainKey).length; let S_next := S + 1 + (BitCodec.encode rc).length
  let p_next := p_rc + 3 + 2 * rc.messageKeys.length; let rcLen := (rcWireBody rc).length
  let m_pre_mk := Function.update m_above (p_rc + 1) (S + 1)
  let m_post_rc := Function.update (Function.update (writeMkTbl m_pre_mk (p_rc + 3) rc.messageKeys) p_rc rcLen) (p_rc + 2) p_next
  have hsl_mk0_tag := slice_list_tag hsl_mks
  have hS_next_eq : S_mks + (BitCodec.encode rc.messageKeys).length = S_next := by
    dsimp only [S_mks, S_next]; rw [encode_receiverChain_eq, List.length_append, List.length_append, encode_pk_len]; pm_omega
  have hrcBody_eq : (rcWireBody rc).length = 35 + ckWireLen rc.chainKey + (rc.messageKeys.map fun mk => lenFld 0x22#8 (mkWireBody mk)).flatten.length := by
    unfold rcWireBody ckWireLen; cases rc.chainKey with
    | none => simp only [List.length_append, List.length_cons, List.length_nil, List.Vector.toList_length]
    | some ck => simp only [List.length_append, List.length_cons, List.length_nil, List.Vector.toList_length, u32Fld_length, keyToBytes32_length]; pm_omega
  have hmks_pos : 1 ≤ (BitCodec.encode rc.messageKeys).length := by cases rc.messageKeys <;> simp [encode_list_nil, encode_list_cons]
  have hb_mk_ite : (!rc.messageKeys.isEmpty).toNat = (if rc.messageKeys.isEmpty then 0 else 1) := by cases rc.messageKeys <;> rfl
  have hb_rc_ite : (!rcs.isEmpty).toNat = (if rcs.isEmpty then 0 else 1) := by cases rcs <;> rfl
  have := lebLen_mod64 rcLen
  let cTa : RIs := ([.const u5 1, .bin .add xS xS u5] : RIs) ++ ldScr 0 xF ++ ldScr 7 u1 ++ ldScr 6 u2 ++ ([.store u1 xF, .const u4 2, .bin .add u1 u1 u4, .store u1 u2, .copy xA xF] : RIs)
  let cTE : RIs := ([.const u4 1, .bin .add u3 u3 u4, .bin .add u3 u3 xF] : RIs) ++ addTot u3 ++ ldScr 1 xA
  have hb' : BlockAt p (oR + 121) (rdBitCode ++ (mkScanLoop (oR + 130) ++ (cTa ++ ((maskMod64XACode ++ lebLenCode (oR + 317)) ++ (cTE ++ rdBitCode))))) := by
    unfold rcTailCode at hb; simpa only [cTa, cTE, List.append_assoc] using hb
  det_split! hb' => [hbMkP, hbMkL, hbTa, hbTLeb, hbTE, hbTPrb]; refine detTAt_intro fun c4 ⟨hS4, hm0_4, hm7_4, hab_4⟩ => ?_
  esr_dstep0 scan_rdBit_det (oR + 121) hbMkP K S_mks tot (p_rc + 3) (rcCnt + 1) (!rc.messageKeys.isEmpty) hw hfp_fit (fits_mono hsl_mk0_tag.1 (by pm_omega)) hsl_mk0_tag
    | c4p => ⟨hS4p, hm4p, hu3_4p, hu4_4p, _⟩
  let m_ab_mk := Function.update (Function.update m_pre_mk p_rc (c4p.data.mem p_rc)) (p_rc + 2) (c4p.data.mem (p_rc + 2))
  esr_dstep mkScanLoop_det (oR + 130) hbMkL K hp1 tot p_rc (rcCnt + 1) hw hfh1 hB rc.messageKeys S_mks (p_rc + 3)
    (35 + ckWireLen rc.chainKey) (BitCodec.encode rcs ++ tail) m_ab_mk hp_rc le_rfl hp_next_le
    (fits_mono hrcFld_fit (by rw [lenFld_length, hrcBody_eq]; pm_omega)) hsl_mks | c5 => ⟨hS5, hm0_5, hm7_5, hmk_5, hab_5⟩
  · rw [hm4p]; exact hm0_4
  · rw [hm4p]; exact hm7_4
  · rw [hu3_4p, hb_mk_ite]
  · intro x hx1 hx2; simp only [m_ab_mk, Function.update_apply]; split_ifs with h2 h0; · subst h2; rfl
    · subst h0; rfl
    · exact (congrFun hm4p x).trans (hab_4 x hx1 hx2 h0 h2)
  have hm0_5' : c5.data.mem K.hp0 = rcLen := by simpa [rcLen] using hm0_5.trans hrcBody_eq.symm
  have hfit_rc_next : Fits w (S_mks + (BitCodec.encode rc.messageKeys).length - 1 + 1) := fits_mono hsl_rc_next_tag.1 (by pm_omega)
  pm_csym_step 16 hbTa [cTa, ldScr] [hS5.core.hHp, hS5.core.hxS, hm0_5', hm7_5, hS5.mem.s6, Nat.add_zero, show K.hp0 + 6 ≠ p_rc by pm_omega] => c5a hqTa hrTa hmTa
  let mem_t := Function.update (Function.update c5.data.mem p_rc rcLen) (p_rc + 2) p_next
  have hm_ta : c5a.data.mem = mem_t := by rw [hmTa]; csym_eval [hS5.core.hHp, hm0_5', hm7_5, hS5.mem.s6, Nat.add_zero, show K.hp0 + 6 ≠ p_rc by pm_omega]; rfl
  have hmt_scr (k : Nat) (h16 : k < 16 := by decide) : mem_t (K.hp0 + k) = c5.data.mem (K.hp0 + k) := by
    simp only [mem_t, Function.update_apply, show K.hp0 + k ≠ p_rc + 2 by pm_omega, show K.hp0 + k ≠ p_rc by pm_omega, ↓reduceIte]
  have hC5a : SCore w K S_next c5a := hS5.core.csym hqTa hrTa (by csym_reg hrTa [hS5.core.hxS]; rw [← hS_next_eq]; pm_omega)
  esr_dstep scan_maskLeb_det (oR + 308) hbTLeb K S_next rcLen hw | c6 => ⟨hC6, hm6, hu3_6, hK6⟩
  · csym_reg hrTa [hS5.core.hHp, hm0_5', Nat.add_zero]
  have hm6_t : c6.data.mem = mem_t := hm6.trans hm_ta
  have hxF6 : c6.data.regs xF = rcLen := (hK6 xF (by decide) (by decide)).trans (by csym_reg hrTa [hS5.core.hHp, hm0_5', Nat.add_zero])
  have hm1_t : mem_t (K.hp0 + 1) = K.a_g := (hmt_scr 1).trans hS5.mem.s1
  have hm3_t : mem_t (K.hp0 + 3) = tot := (hmt_scr 3).trans hS5.mem.s3
  dsimp only [rcLen] at hu3_6 hxF6
  have hfit_rc_tot : Fits w (tot + (lebLen ((rcWireBody rc).length % 2 ^ 64) + 1 + (rcWireBody rc).length)) :=
    fits_mono hrcFld_fit (by rw [lenFld_length]; pm_omega)
  pm_csym_step 13 hbTE [cTE, addTot, ldScr, stScr] [hm6_t, hu3_6, hC6.hHp, hxF6, hm3_t] => c7 hqTE hrTE hmTE
  have hm7 : c7.data.mem = Function.update mem_t (K.hp0 + 3) (tot + (lenFld 0x3a#8 (rcWireBody rc)).length) := by
    rw [hmTE]; csym_eval [hm6_t, hu3_6, hC6.hHp, hxF6, hm3_t]; congr 1; rw [lenFld_length]; pm_omega
  have hS7 : SSt w K S_next (tot + (lenFld 0x3a#8 (rcWireBody rc)).length) p_next (rcCnt + 1) c7 :=
    ⟨hC6.csymS hqTE hrTE, by csym_reg hrTE [hm6_t, hC6.hHp, hm1_t],
     hS5.mem.upd (fun z _ _ h3 _ _ _ _ => by rw [hm7, Function.update_of_ne h3]; simp only [mem_t, Function.update_apply, show z ≠ p_rc + 2 by pm_omega, show z ≠ p_rc by pm_omega, ↓reduceIte])
       (by rw [hm7]; pm_upd_fast) (by rw [hm7]; pm_upd_fast; exact (hmt_scr 6).trans hS5.mem.s6) (by rw [hm7]; pm_upd_fast; exact (hmt_scr 15).trans hS5.mem.s15)⟩
  have hab7 : ∀ x, K.hp0 + 16 ≤ x → x < p_next → c7.data.mem x = m_post_rc x := fun x hx1 hx2 => by
    rw [hm7, Function.update_of_ne (by pm_omega)]; simp only [mem_t, m_post_rc, Function.update_apply]
    by_cases hx_p2 : x = p_rc + 2; · simp [hx_p2]
    · by_cases hx_p0 : x = p_rc; · simp [hx_p0, rcLen]
      · simp only [hx_p2, hx_p0, ↓reduceIte]
        by_cases hx_lt3 : x < p_rc + 3
        · rw [writeMkTbl_lt _ (p_rc + 3) rc.messageKeys x hx_lt3]; simpa [m_ab_mk, Function.update_apply, hx_p2, hx_p0] using hab_5 x hx1 hx_lt3
        · exact mkScan_mem_eq (p_rc + 3) rc.messageKeys c5.data.mem m_pre_mk hmk_5 x (by pm_omega) hx2
  esr_dstep0_end scan_rdBit_det (oR + 340) hbTPrb K S_next (tot + (lenFld 0x3a#8 (rcWireBody rc)).length) p_next (rcCnt + 1)
    (!rcs.isEmpty) hw hfp_fit (fits_mono hsl_rc_next_tag.1 (by pm_omega)) hsl_rc_next_tag => ⟨hS8, hm8, hu3_8, hu4_8, _⟩
  exact ⟨hS8, hu3_8.trans hb_rc_ite, hu4_8, fun x hx1 hx2 => (congrFun hm8 x).trans (hab7 x hx1 hx2)⟩

private theorem rcScanLoop_det (oL : Nat) (hbL : BlockAt p oL (rcScanLoop oL)) (K : ScanCtx)
    (hp1 : Nat) (hw : 64 ≤ w) (hfh1 : Fits w (hp1 + 20)) (hB : hp1 ≤ B0) :
    ∀ (rcs : List ReceiverChain) (S p_rc tot rcCnt : Nat) (tail : List Bool) (m_above : Nat → Nat),
      K.hp0 + 16 ≤ p_rc → p_rc + tblSize rcs ≤ hp1 → Fits w (rcCnt + rcs.length) →
      Fits w (tot + (rcs.map fun rc => lenFld 0x3a#8 (rcWireBody rc)).flatten.length) →
      SliceAt w K.m0 K.a_g K.hp0 S (BitCodec.encode rcs ++ tail) →
      EDet oL 351
        (fun c => SSt w K S tot p_rc rcCnt c ∧ c.data.regs u3 = (if rcs.isEmpty then 0 else 1) ∧
          c.data.regs u4 = 0 ∧ (∀ x, K.hp0 + 16 ≤ x → x < p_rc → c.data.mem x = m_above x))
        (fun _ c' => SSt w K (S + (BitCodec.encode rcs).length - 1)
            (tot + (rcs.map fun rc => lenFld 0x3a#8 (rcWireBody rc)).flatten.length)
            (p_rc + tblSize rcs) (rcCnt + rcs.length) c' ∧
          RcTableAt c'.data.mem p_rc S rcs ∧ (∀ x, K.hp0 + 16 ≤ x → x < p_rc → c'.data.mem x = m_above x)) (rcScanTime rcs)
  | [], S, p_rc, tot, rcCnt, _, m_above, _, _, _, _, _ => by
    obtain ⟨hbr, _, _⟩ := loopParts 349 hbL; refine detTAt_intro fun c0 ⟨hS, hu3, hu4, hab⟩ => ?_
    exact detTAt_loop_done hbr (by simp [condHolds, hu3, hu4]) ⟨by simpa [encode_list_nil, tblSize] using hS.goto, trivial, hab⟩ rfl (by simp [rcScanTime])
  | rc :: rcs, S, p_rc, tot, rcCnt, tail, m_above, hp_rc, hrc_hp1, hcnt_fit, htot_fit, hsl => by
    have hfp_fit : Fits w K.hp0 := fits_mono hfh1 (by pm_omega); obtain ⟨hbr, hbB, hj⟩ := loopParts 349 hbL; let oR := oL + 1
    let cHa : RIs := ldScr 6 u1 ++ stScr 7 u1 ++ ([.const u4 1, .bin .add u2 xS u4, .bin .add u3 u1 u4, .store u3 u2, .const u4 3, .bin .add u1 u1 u4] : RIs) ++ stScr 6 u1
    let cHb : RIs := ldScr 15 u1 ++ ([.const u4 1, .bin .add u1 u1 u4] : RIs) ++ stScr 15 u1 ++ constByte u1 35#8 ++ stScr 0 u1 ++ const256 u5 ++ ([.const u4 1, .bin .add u5 u5 u4, .bin .add xS xS u5] : RIs)
    have hbB' : BlockAt p oR (cHa ++ (cHb ++ ((rdBitCode ++ ([.const u5 1, .bin .add xS xS u5] : RIs)) ++
        (iteCode (.eq u3 u4) (ckSomeArm (oR + 50)) [] (oR + 49) ++ (rdBitCode ++ mkScanLoop (oR + 130) ++ rcTailCode (oR + 292)))))) := by
      unfold rcScanBody rcHeadCode at hbB; simpa only [oR, cHa, cHb, List.append_assoc] using hbB
    det_split! hbB' => [hbHa, hbHb, hbHR, hbCkI, hbTail]
    have hsl_cons : SliceAt w K.m0 K.a_g K.hp0 (S + 1) (BitCodec.encode rc ++ (BitCodec.encode rcs ++ tail)) := by
      rw [encode_list_cons, List.append_assoc, List.append_assoc] at hsl; simpa using hsl.right
    have hsl_rc_body : SliceAt w K.m0 K.a_g K.hp0 (S + 257)
        (BitCodec.encode rc.chainKey ++ (BitCodec.encode rc.messageKeys ++ (BitCodec.encode rcs ++ tail))) := by
      rw [encode_receiverChain_eq, List.append_assoc, List.append_assoc] at hsl_cons; simpa [encode_pk_len, Nat.add_assoc] using hsl_cons.right
    have hsl_ck_tag := slice_opt_tag hsl_rc_body
    let S_mks := S + 257 + (BitCodec.encode rc.chainKey).length; let S_next := S + 1 + (BitCodec.encode rc).length
    have hsl_mks := hsl_rc_body.right
    have hS_next_eq : S_mks + (BitCodec.encode rc.messageKeys).length = S_next := by
      dsimp only [S_mks, S_next]; rw [encode_receiverChain_eq, List.length_append, List.length_append, encode_pk_len]; pm_omega
    have hsl_rcs : SliceAt w K.m0 K.a_g K.hp0 S_next (BitCodec.encode rcs ++ tail) := by have := hsl_mks.right; rwa [hS_next_eq] at this
    have hsl_rc_next_tag := slice_list_tag hsl_rcs
    have hrcFld_fit : Fits w (tot + (lenFld 0x3a#8 (rcWireBody rc)).length) :=
      fits_mono htot_fit (by simp only [List.map_cons, List.flatten_cons, List.length_append]; pm_omega)
    let p_next := p_rc + 3 + 2 * rc.messageKeys.length
    have hp_next_le : p_next ≤ hp1 := by simp only [tblSize] at hrc_hp1; dsimp only [p_next]; pm_omega
    have hcnt1_fit : Fits w (rcCnt + 1) := fits_mono hcnt_fit (by simp only [List.length_cons]; pm_omega)
    have hpos_rcs : 1 ≤ (BitCodec.encode rcs).length := by cases rcs <;> simp [encode_list_nil, encode_list_cons]
    let m_pre_mk := Function.update m_above (p_rc + 1) (S + 1)
    let m_post_rc := Function.update (Function.update (writeMkTbl m_pre_mk (p_rc + 3) rc.messageKeys) p_rc (rcWireBody rc).length) (p_rc + 2) p_next
    refine detTAt_intro fun c0 ⟨hS0, hu3_0, hu4_0, hab_0⟩ => ?_
    refine detTAt_loop_step (tB := 398 + mkScanTime rc.messageKeys) hbr hj (by simp [condHolds, hu3_0, hu4_0]) ?_ rfl (by simp only [rcScanTime]; pm_omega)
    have hfit_s1 : Fits w (S + 1) := fits_mono hsl_ck_tag.1 (by pm_omega)
    pm_csym_step 15 hbHa [cHa, ldScr, stScr] [hS0.core.hHp, hS0.core.hxS, hS0.mem.s6] => s1 hqHa hrHa hmHa
    have hm1 : s1.data.mem = Function.update (Function.update (Function.update c0.data.mem (K.hp0 + 7) p_rc) (p_rc + 1) (S + 1)) (K.hp0 + 6) (p_rc + 3) := by
      rw [hmHa]; csym_eval [hS0.core.hHp, hS0.core.hxS, hS0.mem.s6]
    have hS1 : SSt w K S tot (p_rc + 3) rcCnt s1 :=
      hS0.csym_upd hqHa hrHa ((csym_reg_keep hrHa xS).trans hS0.core.hxS)
        (fun z _ _ _ h6 h7 _ _ => by rw [hm1]; simp only [Function.update_apply]; split_ifs <;> first | rfl | pm_omega)
        (by rw [hm1]; pm_upd_fast; exact hS0.mem.s3) (by rw [hm1]; pm_upd_fast) (by rw [hm1]; pm_upd_fast; exact hS0.mem.s15)
    have hm7_1 : s1.data.mem (K.hp0 + 7) = p_rc := by rw [hm1]; pm_upd_fast
    have hab_1 : ∀ x, K.hp0 + 16 ≤ x → x < p_rc + 3 → x ≠ p_rc → x ≠ p_rc + 2 → s1.data.mem x = m_pre_mk x := fun x hx1 hx2 _ _ => by
      rw [hm1]; simp only [m_pre_mk, Function.update_apply]; split_ifs <;> first | pm_omega | rfl | exact hab_0 x hx1 (by pm_omega)
    have hfit_s257 : Fits w (S + 257) := fits_mono hsl_ck_tag.1 (by simp)
    pm_csym_step 23 hbHb [cHb, ldScr, stScr, constByte, const256] [hS1.core.hHp, hS1.core.hxS, hS1.mem.s15] => s2 hqHb hrHb hmHb
    have hm2 : s2.data.mem = Function.update (Function.update s1.data.mem (K.hp0 + 15) (rcCnt + 1)) K.hp0 35 := by
      rw [hmHb]; csym_eval [hS1.core.hHp, hS1.mem.s15, Nat.add_zero]; rfl
    have hS2 : SSt w K (S + 257) tot (p_rc + 3) (rcCnt + 1) s2 :=
      hS1.csym_upd hqHb hrHb (by csym_reg hrHb [hS1.core.hxS])
        (fun _ _ h0 _ _ _ _ h15 => by rw [hm2, Function.update_of_ne h0, Function.update_of_ne h15])
        (by rw [hm2]; pm_upd_fast; exact hS1.mem.s3) (by rw [hm2]; pm_upd_fast; exact hS1.mem.s6) (by rw [hm2]; pm_upd_fast)
    esr_dstep scan_rdBitInc_det (oR + 38) hbHR K (S + 257) tot (p_rc + 3) (rcCnt + 1) rc.chainKey.isSome hw hfp_fit
      (by simpa [Nat.add_assoc] using hsl_ck_tag.1) hsl_ck_tag | c3 => ⟨hS3, hm3, hu3_3, hu4_3⟩
    have hm0_3 : c3.data.mem (K.hp0 + 0) = 35 := (congrFun hm3 _).trans (by rw [hm2]; simp)
    have hm7_3 : c3.data.mem (K.hp0 + 7) = p_rc := (congrFun hm3 _).trans (by rw [hm2]; pm_upd_fast; exact hm7_1)
    have hab_3 : ∀ x, K.hp0 + 16 ≤ x → x < p_rc + 3 → x ≠ p_rc → x ≠ p_rc + 2 → c3.data.mem x = m_pre_mk x := fun x h1 h2 h3 h4 =>
      (congrFun hm3 x).trans (by rw [hm2]; pm_upd_fast; exact hab_1 x h1 h2 h3 h4)
    esr_dstep ckIte_det oR hbCkI K S p_rc tot rcCnt rc.chainKey _ m_pre_mk hw (fits_mono hfh1 (by pm_omega)) hp_rc hsl_rc_body | c4 => ⟨hS4, hm0_4, hm7_4, hab_4⟩
    esr_dstep_end rcScanMkAndTail_det oR hbTail K hp1 S p_rc tot rcCnt rc rcs tail m_above hw hfh1 hp_rc hp_next_le hrcFld_fit hsl_mks hsl_rc_next_tag => ⟨hS8, hu3_8, hu4_8, hab8⟩
    refine sTBe (rcScanLoop_det oL hbL K hp1 hw hfh1 hB rcs S_next p_next
      (tot + (lenFld 0x3a#8 (rcWireBody rc)).length) (rcCnt + 1) tail m_post_rc
      (by dsimp only [p_next]; pm_omega) (by simp only [tblSize] at hrc_hp1; dsimp only [p_next]; pm_omega)
      (by simp only [List.length_cons] at hcnt_fit; exact fits_mono hcnt_fit (by pm_omega))
      (by simpa only [List.map_cons, List.flatten_cons, List.length_append, Nat.add_assoc] using htot_fit) hsl_rcs)
      ⟨hS8.goto, hu3_8, hu4_8, hab8⟩ (fun _ ⟨hS', hrc_rest, hab'⟩ => ?_) (by pm_omega) (by pm_omega) (by simp only [rcScanTime]; pm_omega)
    rw [show S_next + (BitCodec.encode rcs).length - 1 = S + (BitCodec.encode (rc :: rcs)).length - 1 by
        dsimp only [S_next]; rw [encode_list_cons, List.length_append, List.length_append, List.length_singleton]; pm_omega,
      show p_next + tblSize rcs = p_rc + tblSize (rc :: rcs) by simp only [tblSize, p_next]; pm_omega,
      show rcCnt + 1 + rcs.length = rcCnt + (rc :: rcs).length by simp only [List.length_cons]; pm_omega,
      show tot + (lenFld 0x3a#8 (rcWireBody rc)).length + (rcs.map fun r => lenFld 0x3a#8 (rcWireBody r)).flatten.length =
        tot + ((rc :: rcs).map fun r => lenFld 0x3a#8 (rcWireBody r)).flatten.length by
        simp only [List.map_cons, List.flatten_cons, List.length_append, Nat.add_assoc]] at hS'
    refine ⟨hS', ⟨by rw [hab' p_rc hp_rc (by dsimp only [p_next]; pm_omega)]; simp [m_post_rc],
      by rw [hab' (p_rc + 1) (by pm_omega) (by dsimp only [p_next]; pm_omega)]; dsimp only [m_post_rc]
         rw [Function.update_of_ne (by pm_omega), Function.update_of_ne (by pm_omega), writeMkTbl_lt _ (p_rc + 3) rc.messageKeys (p_rc + 1) (by pm_omega)]; simp [m_pre_mk],
      by rw [hab' (p_rc + 2) (by pm_omega) (by dsimp only [p_next]; pm_omega)]; simp [m_post_rc, p_next],
      (writeMkTbl_mkTableAt (p_rc + 3) rc.messageKeys m_pre_mk).ext (p_rc + 3) rc.messageKeys (fun x hx1 hx2 => by
        rw [hab' x (by pm_omega) (by dsimp only [p_next]; pm_omega)]
        simp [m_post_rc, Function.update_of_ne (show x ≠ p_rc + 2 by pm_omega), Function.update_of_ne (show x ≠ p_rc by pm_omega)]),
      hrc_rest⟩,
      fun x hx1 hx2 => by
        rw [hab' x hx1 (by dsimp only [p_next]; pm_omega)]; dsimp only [m_post_rc]
        rw [Function.update_of_ne (by pm_omega), Function.update_of_ne (by pm_omega), writeMkTbl_lt _ (p_rc + 3) rc.messageKeys x (by pm_omega)]
        simp [m_pre_mk, Function.update_of_ne (show x ≠ p_rc + 1 by pm_omega)]⟩

private theorem segA3_det (o : Nat) (hb : BlockAt p o (segA3Code o)) (K : ScanCtx) (hp1 S tot : Nat) (rcs : List ReceiverChain) (tail : List Bool)
    (hw : 64 ≤ w) (hfh1 : Fits w (hp1 + 20)) (hhp1 : hp1 = K.hp0 + 16 + tblSize rcs)
    (htot_fit : Fits w (tot + (rcs.map fun rc => lenFld 0x3a#8 (rcWireBody rc)).flatten.length))
    (hsl : SliceAt w K.m0 K.a_g K.hp0 S (BitCodec.encode rcs ++ tail)) (hB : hp1 ≤ B0 := by pm_omega) :
    EDet o 362 (SSt w K S tot (K.hp0 + 16) 0)
      (fun _ c' => SSt w K (S + (BitCodec.encode rcs).length) (tot + (rcs.map fun rc => lenFld 0x3a#8 (rcWireBody rc)).flatten.length) hp1 rcs.length c' ∧
        RcTableAt c'.data.mem (K.hp0 + 16) S rcs) (rcScanTime rcs + 15) := by
  have hsl_tag := slice_list_tag hsl
  have hcnt_fit : Fits w (0 + rcs.length) := fits_mono hfh1 (by
    have : rcs.length ≤ tblSize rcs := by clear * -; induction rcs with | nil => simp [tblSize] | cons _ _ ih => simp only [List.length_cons, tblSize]; pm_omega
    pm_omega)
  have hpos : 1 ≤ (BitCodec.encode rcs).length := by cases rcs <;> simp [encode_list_nil, encode_list_cons]
  have hb_ite : (!rcs.isEmpty).toNat = (if rcs.isEmpty then 0 else 1) := by cases rcs <;> rfl
  have hb' : BlockAt p o (rdBitCode ++ (rcScanLoop (o + 9) ++ ([.const u5 1, .bin .add xS xS u5] : RIs))) := by
    unfold segA3Code at hb; simpa only [List.append_assoc] using hb
  det_split! hb' => [hbRd, hbLoop, hbInc]; refine detTAt_intro fun c0 hS => ?_
  esr_dstep0 scan_rdBit_det o hbRd K S tot (K.hp0 + 16) 0 (!rcs.isEmpty) hw (fits_mono hfh1 (by pm_omega)) (fits_mono hsl_tag.1 (by pm_omega)) hsl_tag => ⟨hS, _, hu3, hu4, _⟩
  esr_dstep rcScanLoop_det (o + 9) hbLoop K hp1 hw hfh1 hB rcs S (K.hp0 + 16) tot 0 tail K.m0 le_rfl (by pm_omega) hcnt_fit htot_fit hsl => ⟨hS, hrc, _⟩
  · rw [hu3, hb_ite]
  have hfit_inc : Fits w (S + (BitCodec.encode rcs).length - 1 + 1) := fits_mono hsl.1 (by rw [List.length_append]; pm_omega)
  pm_csym_end_ns hbInc [hS.core.hxS] => cEnd hqE hrE hmE
  rw [← hhp1, Nat.zero_add] at hS
  exact ⟨hS.csym hqE hrE hmE (by csym_reg hrE [hS.core.hxS]; pm_omega), hmE.symm ▸ hrc⟩

private def opkWireBytes : Option Nat → List (BitVec 8) | none => [] | some u => 0x08#8 :: leb u

private def pendWireLen (isB pend : Bool) (spkU pqspkU : Nat) (opkOpt : Option Nat) (ek32 kem1568 : List (BitVec 8)) : Nat :=
  (if pend then
     let opkB := if isB then [] else match opkOpt with | none => [] | some u => 0x08#8 :: leb u
     let spkB := if isB then [] else i32Fld 0x18#8 spkU
     [0x4a#8, BitVec.ofNat 8 (35 + opkB.length + spkB.length)] ++ opkB ++ ([0x12#8, 0x21#8, 0x05#8] ++ ek32) ++ spkB
   else []).length +
  (if pend && !isB then lenFld 0x72#8 (u32Fld 0x08#8 pqspkU ++ ([0x12#8, 0xa1#8, 0x0c#8, 0x08#8] ++ kem1568)) else []).length

private theorem pendAliceTail_det (oA : Nat)
    (hb : BlockAt p (oA + 26) (ldScr 11 xA ++ i32FldLenCode (oA + 29) ++ ([.bin .add xF xF u3] : RIs) ++ ldScr 14 xA ++ u32FldLenCode (oA + 60) ++
      (constByte u2 100#8 ++ ([.const u5 4, .bin .shiftLeft u2 u2 u5, .const u5 12, .bin .add u2 u2 u5, .bin .add u2 u2 xF, .bin .add u2 u2 u3] : RIs) ++ addTot u2 ++ ldScr 1 xA)))
    (K : ScanCtx) (hp1 S tot rcCnt opkLen : Nat) (rcs : List ReceiverChain) (S_rcs : Nat)
    (hw : 64 ≤ w) (hfh1 : Fits w (hp1 + 20)) (hhp1 : K.hp0 + 16 ≤ hp1)
    (hspk : K.spkU < 2 ^ 32) (hpqspk : K.pqspkU < 2 ^ 32) (hopkLen : opkLen ≤ 6)
    (htot_fit : Fits w (tot + 1640)) (hB : K.hp0 + 16 ≤ B0 := by pm_omega) :
    let aliceAdd := 1612 + (opkLen + i32FldLen K.spkU) + u32FldLen K.pqspkU
    EDet (oA + 26) 71 (fun c => SCore w K (S + 1) c ∧ c.data.regs xF = opkLen ∧ SMem8 K tot hp1 2 rcCnt rcs S_rcs c.data.mem)
      (fun _ c' => SSt w K (S + 1) (tot + aliceAdd) hp1 rcCnt c' ∧ SMem8 K (tot + aliceAdd) hp1 2 rcCnt rcs S_rcs c'.data.mem) 210 := by
  have := i32FldLen_le_11 hspk; have := u32FldLen_le_6 hpqspk
  let aliceAdd := 1612 + (opkLen + i32FldLen K.spkU) + u32FldLen K.pqspkU
  let cAE : RIs := constByte u2 100#8 ++ ([.const u5 4, .bin .shiftLeft u2 u2 u5, .const u5 12, .bin .add u2 u2 u5, .bin .add u2 u2 xF, .bin .add u2 u2 u3] : RIs) ++ addTot u2 ++ ldScr 1 xA
  have hb' : BlockAt p (oA + 26) ((ldScr 11 xA ++ i32FldLenCode (oA + 29)) ++
      (([.bin .add xF xF u3] : RIs) ++ ((ldScr 14 xA ++ u32FldLenCode (oA + 60)) ++ cAE))) := by simpa only [cAE, List.append_assoc] using hb
  det_split! hb' => [hbI, hbAddF, hbU, hbAE]; refine detTAt_intro fun c2 ⟨hC2, hxF2, hMem0⟩ => ?_
  esr_dstep scLdPure_det (oA + 26) 11 K (S + 1) K.spkU hbI hw (fits_mono hfh1 (by pm_omega))
    (fun mc rs => i32FldLen_detT (oA + 29) B0 hbI.right K.spkU mc rs K.q0 hw hspk) | c4 => ⟨hC4, hm4, hu3_4, hK4⟩
  · exact hMem0.mem.s11
  have hxF4 : c4.data.regs xF = opkLen := (hK4 xF (by decide) (by decide)).trans hxF2
  pm_csym_step_ns 1 hbAddF [hxF4, hu3_4] => c5 hq5 hr5 hm5
  have hC5 : SCore w K (S + 1) c5 := hC4.csymS hq5 hr5
  esr_dstep scLdPure_det (oA + 57) 14 K (S + 1) K.pqspkU hbU hw (fits_mono hfh1 (by pm_omega))
    (fun mc rs => u32FldLen_detT (oA + 60) B0 hbU.right K.pqspkU mc rs K.q0 hw hpqspk) | c6 => ⟨hC6, hm6, hu3_6, hK6⟩
  · exact (congrFun (hm5.trans hm4) _).trans hMem0.mem.s14
  have hm6' : c6.data.mem = c2.data.mem := hm6.trans (hm5.trans hm4)
  have hxF6 : c6.data.regs xF = opkLen + i32FldLen K.spkU := (hK6 xF (by decide) (by decide)).trans (by csym_reg hr5 [hxF4, hu3_4])
  pm_csym_end hbAE [cAE, constByte, addTot, ldScr, stScr] [hm6', hu3_6, hC6.hHp, hxF6, hMem0.mem.s3] => c7 hq7 hr7 hm7
  have hmem_fin : c7.data.mem = Function.update c2.data.mem (K.hp0 + 3) (tot + aliceAdd) := by
    rw [hm7]; csym_eval [hm6', hu3_6, hC6.hHp, hxF6, hMem0.mem.s3]; congr 1
  have hM' := hMem0.upd3 hmem_fin
  exact ⟨⟨hC6.csymS hq7 hr7, by csym_reg hr7 [hm6', hC6.hHp, hMem0.mem.s1], hM'.mem⟩, hM'⟩

private theorem segA4_det (o : Nat) (hb : BlockAt p o (segA4Code o)) (K : ScanCtx) (hp1 S tot rcCnt : Nat) (pend : Bool)
    (kem1568 ek32 : List (BitVec 8)) (rcs : List ReceiverChain) (S_rcs : Nat) (tail : List Bool)
    (hw : 64 ≤ w) (hfh1 : Fits w (hp1 + 20)) (hhp1 : K.hp0 + 16 ≤ hp1)
    (hspk : K.spkU < 2 ^ 32) (hpqspk : K.pqspkU < 2 ^ 32) (hopk : ∀ u, K.opkOpt = some u → u < 2 ^ 32)
    (hek : ek32.length = 32) (hkem : kem1568.length = 1568) (htot_fit : Fits w (tot + 1640))
    (hsl : SliceAt w K.m0 K.a_g K.hp0 S ([pend] ++ tail)) (hB : K.hp0 + 16 ≤ B0 := by pm_omega) :
    let pendBytes := pendWireLen K.isB pend K.spkU K.pqspkU K.opkOpt ek32 kem1568
    let mode := if !pend then 0 else if K.isB then 1 else 2
    EDet o 136 (fun c => SSt w K S tot hp1 rcCnt c ∧ RcTableAt c.data.mem (K.hp0 + 16) S_rcs rcs)
      (fun _ c' => SSt w K (S + 1) (tot + pendBytes) hp1 rcCnt c' ∧ SMem8 K (tot + pendBytes) hp1 mode rcCnt rcs S_rcs c'.data.mem) 350 := by
  have hb' : BlockAt p o ((rdBitCode ++ ([.const u5 1, .bin .add xS xS u5] : RIs)) ++
      iteCode (.eq u3 u4) (pendTrueArm (o + 12)) (([.const u1 0] : RIs) ++ stScr 8 u1) (o + 11)) := by
    unfold segA4Code at hb; simpa only [List.append_assoc] using hb
  det_split! hb' => [hbPre, hbI]; refine detTAt_intro fun c0 ⟨hS0, hrc0⟩ => ?_
  esr_dstep scan_rdBitInc_det o hbPre K S tot hp1 rcCnt pend hw (fits_mono hfh1 (by pm_omega)) (fits_mono hsl.1 (by simp)) hsl.left | c1 => ⟨hS1, hm1, hu3, hu4⟩
  have hrc1 : RcTableAt c1.data.mem (K.hp0 + 16) S_rcs rcs := hm1.symm ▸ hrc0
  have hpt : (pendTrueArm (o + 12)).length = 119 := by simp [pendTrueArm]
  cases pend with
  | false =>
    refine detTAt_ite_true1 hbI (by simp [condHolds, hu3, hu4]) (fun hbT => ?_) (by pm_omega) (by simp [hpt]) (by pm_omega)
    rw [hpt] at hbT ⊢; rw [show (([.const u1 0] : RIs) ++ stScr 8 u1).length = 4 from rfl]
    pm_csym_end hbT [stScr] [hS1.core.hHp] => cT hqT hrT hmT
    simpa [pendWireLen] using hS1.csym_upd8 (v8 := 0) hrc1 hqT hrT (by rw [hmT]; csym_eval [hS1.core.hHp])
  | true =>
    refine detTAt_ite_false hbI (by simp [condHolds, hu3, hu4]) (fun hbP => ?_) (by simp [hpt]) (by pm_omega)
    rw [hpt]; let p0 : RIs := ldScr 2 u2 ++ ([.const u4 0] : RIs)
    have hbP' : BlockAt p (o + 12) (p0 ++ iteCode (.eq u2 u4) pendBobArm (pendAliceArm (o + 34)) (o + 16)) := by
      unfold pendTrueArm at hbP; simpa only [p0, List.append_assoc] using hbP
    det_split! hbP' => [hbP0, hbPI]
    pm_csym_step_ns 4 hbP0 [p0, ldScr] [hS1.core.hHp] => s2 hqP0 hrP0 hmP0
    have hS2 : SSt w K (S + 1) tot hp1 rcCnt s2 := hS1.csym hqP0 hrP0 hmP0 ((csym_reg_keep hrP0 xS).trans hS1.core.hxS)
    have hrc_s2 : RcTableAt s2.data.mem (K.hp0 + 16) S_rcs rcs := hmP0.symm ▸ hrc1
    have hu2_2 : s2.data.regs u2 = K.isB.toNat := by csym_reg hrP0 [hS1.core.hHp, hS1.mem.s2]
    have hu4_2 : s2.data.regs u4 = 0 := by csym_reg hrP0 []
    cases hB : K.isB with
    | true =>
      refine detTAt_ite_false hbPI (by simp [condHolds, hu2_2, hu4_2, hB]) (fun hbBob => ?_) (by simp) (by pm_omega)
      rw [pendBobArm_length]
      have hne38 : K.hp0 + 3 ≠ K.hp0 + 8 := by pm_omega
      pm_csym_end hbBob [pendBobArm, stScr, constByte, addTot, ldScr] [hS2.core.hHp, Function.update_of_ne hne38, hS2.mem.s3] => cBob hqBob hrBob hmBob
      have hmem : cBob.data.mem = Function.update (Function.update s2.data.mem (K.hp0 + 8) 1) (K.hp0 + 3) (tot + 37) := by
        rw [hmBob]; csym_eval [hS2.core.hHp, Function.update_of_ne hne38, hS2.mem.s3]; congr 1
      have hSb : SSt w K (S + 1) (tot + 37) hp1 rcCnt cBob :=
        hS2.csym_upd hqBob hrBob ((csym_reg_keep hrBob xS).trans hS2.core.hxS)
          (fun _ _ _ h3 _ _ h8 _ => by rw [hmem, Function.update_of_ne h3, Function.update_of_ne h8])
          (by rw [hmem]; pm_upd_fast) (by rw [hmem]; pm_upd_fast; exact hS2.mem.s6) (by rw [hmem]; pm_upd_fast; exact hS2.mem.s15)
      have hpb : pendWireLen true true K.spkU K.pqspkU K.opkOpt ek32 kem1568 = 37 := by simp [pendWireLen, hek]
      exact ⟨by simpa [hB, hpb] using hSb.goto.goto, ⟨by simpa [hB, hpb] using hSb.mem,
        by change cBob.data.mem (K.hp0 + 8) = _; rw [hmem]; pm_upd_fast; simp,
        hrc_s2.ext (K.hp0 + 16) S_rcs rcs fun _ _ _ => by change cBob.data.mem _ = _; rw [hmem, Function.update_of_ne (by pm_omega), Function.update_of_ne (by pm_omega)]⟩⟩
    | false =>
      let opkB := opkWireBytes K.opkOpt; let aliceAdd := 1612 + (opkB.length + i32FldLen K.spkU) + u32FldLen K.pqspkU
      have hopkB_le : opkB.length ≤ 6 := by
        dsimp only [opkB]; cases ho : K.opkOpt with
        | none => simp [opkWireBytes]
        | some u => simp only [opkWireBytes, List.length_cons]; have := lebLen_u32 (hopk u ho); unfold lebLen at this; pm_omega
      have hspk_le := i32FldLen_le_11 hspk; have hpq_le := u32FldLen_le_6 hpqspk
      have hpB_eq : pendWireLen false true K.spkU K.pqspkU K.opkOpt ek32 kem1568 = aliceAdd := by
        have h1 : (u32Fld 0x08#8 K.pqspkU ++ ([0x12#8, 0xa1#8, 0x0c#8, 0x08#8] ++ kem1568)).length = 1572 + u32FldLen K.pqspkU := by
          simp only [List.length_append, List.length_cons, List.length_nil, u32Fld_length, hkem]; pm_omega
        cases hO : K.opkOpt <;>
          (simp only [pendWireLen, aliceAdd, opkB, opkWireBytes, hO, ite_true, ite_false, Bool.false_eq_true, Bool.not_false,
            Bool.and_true, lenFld_length, h1, lebLen_1572_add hpq_le, List.length_append, List.length_cons, List.length_nil, hek, i32Fld_length]; pm_omega)
      refine detTAt_ite_true1 hbPI (by simp [condHolds, hu2_2, hu4_2, hB]) (fun hbA => ?_) (by pm_omega) (by simp) (by pm_omega)
      rw [pendBobArm_length] at hbA ⊢; rw [pendAliceArm_length]
      let oA := o + 34; let cA0 : RIs := ([.const u1 2] : RIs) ++ stScr 8 u1 ++ ldScr 12 u2 ++ ([.const u4 0] : RIs)
      let armEO : RIs := ldScr 13 xA ++ lebLenCode (oA + 12) ++ ([.const u4 1, .bin .add xF u3 u4] : RIs)
      let cTail : RIs := ldScr 11 xA ++ i32FldLenCode (oA + 29) ++ ([.bin .add xF xF u3] : RIs) ++ ldScr 14 xA ++ u32FldLenCode (oA + 60) ++
        (constByte u2 100#8 ++ ([.const u5 4, .bin .shiftLeft u2 u2 u5, .const u5 12, .bin .add u2 u2 u5, .bin .add u2 u2 xF, .bin .add u2 u2 u3] : RIs) ++ addTot u2 ++ ldScr 1 xA)
      have hbA' : BlockAt p oA (cA0 ++ (iteCode (.eq u2 u4) armEO ([.const xF 0] : RIs) (oA + 8) ++ cTail)) := by
        rw [show o + 16 + 16 + 2 = oA by pm_omega] at hbA; unfold pendAliceArm at hbA; simpa only [oA, cA0, armEO, cTail, List.append_assoc] using hbA
      det_split! hbA' => [hbA0, hbAOpk, hbTail]
      pm_csym_step 8 hbA0 [cA0, stScr, ldScr] [hS2.core.hHp] => sA0 hqA0 hrA0 hmA0
      have ⟨hSa0, hMem0⟩ := hS2.csym_upd8 (v8 := 2) hrc_s2 hqA0 hrA0 (by rw [hmA0]; csym_eval [hS2.core.hHp])
      have hu2_a0 : sA0.data.regs u2 = (if K.opkOpt.isSome then 1 else 0) := by csym_reg hrA0 [hS2.core.hHp, hS2.mem.s12]
      have hu4_a0 : sA0.data.regs u4 = 0 := by csym_reg hrA0 []
      have hTailDet := pendAliceTail_det (spec := spec) (M := M) (B0 := B0) oA hbTail K hp1 S tot rcCnt opkB.length rcs S_rcs hw hfh1 hhp1 hspk hpqspk hopkB_le htot_fit
      have harmEO : armEO.length = 15 := by simp [armEO]
      cases hOpt : K.opkOpt with
      | none =>
        refine detTAt_ite_true_seq (lIte := 18) (tT := 1) hbAOpk (by simp [condHolds, hu2_a0, hu4_a0, hOpt]) (fun hbTO => ?_) (by pm_omega) (by simp [harmEO]) (by pm_omega) (by pm_omega)
        rw [harmEO] at hbTO ⊢; simp only [List.length_singleton]
        pm_csym_end_ns hbTO [] => cTO hqTO hrTO hmTO
        exact sTBe hTailDet ⟨hSa0.core.csymS hqTO hrTO, by csym_reg hrTO [opkB, opkWireBytes, hOpt]; rfl, hmTO.symm ▸ hMem0⟩
          (fun _ ⟨hS', hM'⟩ => by have hE := hpB_eq; rw [hOpt] at hE; exact ⟨by simpa [hB, hE] using hS'.goto, by dsimp only [goto]; simpa [hB, hE] using hM'⟩)
          (by pm_omega) (by pm_omega) (by pm_omega)
      | some u =>
        have hu_lt := hopk u hOpt; have := lebLen_u32 hu_lt
        refine detTAt_ite_false_seq (lIte := 18) (tE := 75) hbAOpk (by simp [condHolds, hu2_a0, hu4_a0, hOpt]) (fun hbEO => ?_) (by pm_omega) (by simp [harmEO]) (by pm_omega) (by pm_omega)
        rw [harmEO]; have hbEO' : BlockAt p (oA + 9) ((ldScr 13 xA ++ lebLenCode (oA + 12)) ++ ([.const u4 1, .bin .add xF u3 u4] : RIs)) := by
          simpa only [armEO, List.append_assoc] using hbEO
        det_split! hbEO' => [hbL, hbIncF]
        esr_dstep scLdPure_det (oA + 9) 13 K (S + 1) u hbL hw (fits_mono hfh1 (by pm_omega))
          (fun mc rs => lebLen_detT (oA + 12) B0 hbL.right u mc rs K.q0 hw (by pm_omega)) | cLeb => ⟨hCL, hmL, hu3L, _⟩
        · exact hSa0.goto.core
        · simpa [hOpt] using hSa0.mem.s13
        pm_csym_end_ns hbIncF [hu3L] => cIF hqIF hrIF hmIF
        exact sTBe hTailDet ⟨hCL.csymS hqIF hrIF, by csym_reg hrIF [hu3L, opkB, opkWireBytes, hOpt, lebLen]; simp, (hmIF.trans hmL).symm ▸ hMem0⟩
          (fun _ ⟨hS', hM'⟩ => by have hE := hpB_eq; rw [hOpt] at hE; exact ⟨by simpa [hB, hE] using hS'.goto, by dsimp only [goto]; simpa [hB, hE] using hM'⟩)
          (by pm_omega) (by pm_omega) (by pm_omega)

private theorem segA5_det (o : Nat) (hb : BlockAt p o (segA5Code o)) (K : ScanCtx) (hp1 S tot rcCnt mode : Nat)
    (rcs : List ReceiverChain) (S_rcs : Nat) (hw : 64 ≤ w) (hfh1 : Fits w (hp1 + 20)) (hhp1 : K.hp0 + 16 ≤ hp1)
    (hremR : K.remReg < 2 ^ 32) (hlocR : K.locReg < 2 ^ 32) (htot_fit : Fits w (tot + u32FldLen K.remReg + u32FldLen K.locReg + 35))
    (hB : K.hp0 + 16 ≤ B0 := by pm_omega) :
    EDet o 61 (fun c => SSt w K S tot hp1 rcCnt c ∧ SMem8 K tot hp1 mode rcCnt rcs S_rcs c.data.mem)
      (fun _ c' => SSt w K S (tot + u32FldLen K.remReg + u32FldLen K.locReg + 35) hp1 rcCnt c' ∧
        SMem8 K (tot + u32FldLen K.remReg + u32FldLen K.locReg + 35) hp1 mode rcCnt rcs S_rcs c'.data.mem) 180 := by
  let cE : RIs := constByte u2 35#8 ++ ([.bin .add u3 u3 u2] : RIs) ++ addTot u3 ++ ldScr 1 xA
  have hb' : BlockAt p o ((ldScr 9 xA ++ u32FldLenCode (o + 3)) ++ (addTot u3 ++ ((ldScr 10 xA ++ u32FldLenCode (o + 29)) ++ cE))) := by
    unfold segA5Code at hb; simpa only [cE, List.append_assoc] using hb
  det_split! hb' => [hbU1, hbM, hbU2, hbE]; have := u32FldLen_le_6 hremR; have := u32FldLen_le_6 hlocR
  refine detTAt_intro fun c0 ⟨hS0, hMem0⟩ => ?_
  esr_dstep scLdPure_det o 9 K S K.remReg hbU1 hw (fits_mono hfh1 (by pm_omega))
    (fun mc rs => u32FldLen_detT (o + 3) B0 hbU1.right K.remReg mc rs K.q0 hw hremR) | c2 => ⟨hC2, hm2, hu3_2, _⟩
  · exact hS0.core
  · exact hS0.mem.s9
  pm_csym_step 7 hbM [addTot, ldScr, stScr] [hC2.hHp, hu3_2, hm2, hS0.mem.s3] => c3 hqM hrM hmM
  have hm3 : c3.data.mem = Function.update c0.data.mem (K.hp0 + 3) (tot + u32FldLen K.remReg) := by
    rw [hmM]; csym_eval [hC2.hHp, hu3_2, hm2, hS0.mem.s3]
  have hC3 : SCore w K S c3 := hC2.csymS hqM hrM
  esr_dstep scLdPure_det (o + 26) 10 K S K.locReg hbU2 hw (fits_mono hfh1 (by pm_omega))
    (fun mc rs => u32FldLen_detT (o + 29) B0 hbU2.right K.locReg mc rs K.q0 hw hlocR) | c4 => ⟨hC4, hm4, hu3_4, _⟩
  · rw [hm3]; pm_upd_fast; exact hS0.mem.s10
  have hM4 : SMem8 K (tot + u32FldLen K.remReg) hp1 mode rcCnt rcs S_rcs c4.data.mem := hMem0.upd3 (hm4.trans hm3)
  esr_dstep0_end scan_addByteTot_det (o + 45) 35#8 hbE K S (tot + u32FldLen K.remReg) hp1 rcCnt (u32FldLen K.locReg)
    hw (fits_mono hfh1 (by pm_omega)) (by pm_omega) (by simpa [Nat.add_assoc] using htot_fit) => ⟨hS', hm'⟩
  · exact hM4.mem
  exact ⟨by simpa [Nat.add_assoc] using hS', by simpa [Nat.add_assoc] using hM4.upd3 hm'⟩

private theorem segA6_det (o : Nat) (hb : BlockAt p o (segA6Code o)) (K : ScanCtx) (hp1 S tot rcCnt mode : Nat) (pq : List (BitVec 8))
    (rcs : List ReceiverChain) (S_rcs : Nat) (tail : List Bool) (hw : 64 ≤ w) (hfh1 : Fits w (hp1 + 20)) (hhp1 : K.hp0 + 16 ≤ hp1)
    (htot_fit : Fits w (tot + (bytesFld 0x7a#8 pq).length)) (hsl : SliceAt w K.m0 K.a_g K.hp0 S ((fl pq ++ [false]) ++ tail))
    (hB : K.hp0 + 16 ≤ B0 := by pm_omega) :
    EDet o 60 (fun c => SSt w K S tot hp1 rcCnt c ∧ SMem8 K tot hp1 mode rcCnt rcs S_rcs c.data.mem)
      (fun _ c' => c'.queries = K.q0 ∧ c'.data.regs regFp = K.fp ∧ c'.data.regs regHp = K.hp0 ∧
        SMem8 K (tot + (bytesFld 0x7a#8 pq).length) hp1 mode rcCnt rcs S_rcs c'.data.mem) (15 * pq.length + 120) := by
  let armE : RIs := ([.copy xA xE] : RIs) ++ (maskMod64XACode ++ lebLenCode (o + 39)) ++ ([.const u4 1, .bin .add u3 u3 u4, .bin .add u3 u3 xE] : RIs) ++ addTot u3
  have hb' : BlockAt p o (scan1BytesCode o ++ (([.const u1 0] : RIs) ++ iteCode (.eq xE u1) armE [] (o + 28))) := by
    unfold segA6Code at hb; simpa only [armE, List.append_assoc] using hb
  det_split! hb' => [hbSc, hbZ, hbI]; refine detTAt_intro fun c0 ⟨hS0, hMem0⟩ => ?_
  esr_dstep scan_scan1_det o hbSc K S tot hp1 rcCnt pq hw (fits_mono hfh1 (by pm_omega)) hsl.left | c1 => ⟨hS1, hm1, hxE1⟩
  pm_csym_step_ns 1 hbZ [] => c1z hqZ hrZ hmZ
  have harmE : armE.length = 30 := by simp [armE]
  have hC1' : SCore w K (S + 9 * pq.length + 1) c1z := hS1.core.csymS hqZ hrZ
  have hxE1z : c1z.data.regs xE = pq.length := (csym_reg_keep hrZ xE).trans hxE1
  have hu1z : c1z.data.regs u1 = 0 := by csym_reg hrZ []
  rcases pq with _ | ⟨b0, pq_rest⟩
  · exact detTAt_ite_true1 hbI (by simp [condHolds, hxE1z, hu1z])
      (fun _ => detTAt_done ⟨hC1'.hq, hC1'.hFp, hC1'.hHp, by dsimp only [goto]; rw [hmZ, hm1]; simpa [bytesFld] using hMem0⟩)
      (by pm_omega) (by simp [harmE]) (by pm_omega)
  · let L := (b0 :: pq_rest).length; have := lebLen_mod64 L
    have hbf_len : (bytesFld 0x7a#8 (b0 :: pq_rest)).length = 1 + lebLen (L % 2 ^ 64) + L := by simp [bytesFld, lenFld_length, L]
    refine detTAt_ite_false hbI (by simp [condHolds, hxE1z, hu1z]) (fun hbE => ?_) (by simp [harmE]) (by pm_omega)
    rw [harmE]; let cET : RIs := ([.const u4 1, .bin .add u3 u3 u4, .bin .add u3 u3 xE] : RIs) ++ addTot u3
    have hbE' : BlockAt p (o + 29) (([.copy xA xE] : RIs) ++ ((maskMod64XACode ++ lebLenCode (o + 39)) ++ cET)) := by
      simpa only [armE, cET, List.append_assoc] using hbE
    det_split! hbE' => [hbCp, hbMLeb, hbET]
    pm_csym_step_ns 1 hbCp [] => c2 hqCp hrCp hmCp
    have hC2 : SCore w K (S + 9 * L + 1) c2 := hC1'.csymS hqCp hrCp
    have hxA_cp : c2.data.regs xA = L := by csym_reg hrCp [hxE1z]; rfl
    esr_dstep scan_maskLeb_det (o + 30) hbMLeb K (S + 9 * L + 1) L hw | c3 => ⟨hC3, hm3, hu3_3, hK3⟩
    have hm3' : c3.data.mem = c0.data.mem := hm3.trans (hmCp.trans (hmZ.trans hm1))
    have hxE3 : c3.data.regs xE = L := (hK3 xE (by decide) (by decide)).trans ((csym_reg_keep hrCp xE).trans hxE1z)
    pm_csym_end hbET [cET, addTot, ldScr, stScr] [hm3', hu3_3, hxE3, hC3.hHp, hS0.mem.s3] => c4 hqET hrET hmET
    have hmem : c4.data.mem = Function.update c0.data.mem (K.hp0 + 3) (tot + (bytesFld 0x7a#8 (b0 :: pq_rest)).length) := by
      rw [hmET]; csym_eval [hm3', hu3_3, hxE3, hC3.hHp, hS0.mem.s3]; congr 1; rw [hbf_len]; pm_omega
    have hC4 := hC3.csymS hqET hrET
    exact ⟨hC4.hq, hC4.hFp, hC4.hHp, hMem0.upd3 hmem⟩

private theorem segA7_det (o : Nat) (hb : BlockAt p o (segA7Code w o)) (K : ScanCtx)
    (hp1 totLen mode : Nat) (rcs : List ReceiverChain) (S_rcs : Nat) (hw : 64 ≤ w)
    (hhp1 : hp1 = K.hp0 + 16 + tblSize rcs) (hfh1 : Fits w (hp1 + 20)) (hB : hp1 + 20 ≤ B0 := by pm_omega) :
    EDet o 74
      (fun c => c.queries = K.q0 ∧ c.data.regs regFp = K.fp ∧ c.data.regs regHp = K.hp0 ∧ SMem8 K totLen hp1 mode rcs.length rcs S_rcs c.data.mem)
      (fun _ c' => Nonempty (Stage0APost w K.fp K.hp0 hp1 K.m0 K.q0 K.a_g totLen K.isB
        K.pEk K.pKem mode K.remReg K.locReg K.spkU K.opkOpt K.pqspkU rcs S_rcs c')) 220 := by
  let cPre : RIs := ldScr 6 xE ++ ([.const xF 1, .const u4 8, .const u5 8, .bin .add u4 u4 u5] : RIs)
  let cSet : RIs := [.const u4 8, .const u5 8, .bin .add u4 u4 u5, .bin .add u4 regHp u4, .const u5 6, .bin .add u1 xE u5,
    .store u1 u4, .const u5 7, .bin .add u1 xE u5, .store u1 u4, .copy regHp xE]
  let cEnd : RIs := const768000 u1 ++ ([.store regHp u1] : RIs) ++ ldScr 1 xA ++ ([.const xS 1] : RIs)
  have hb' : BlockAt p o (cPre ++ (copyScrLoop (o + 7) ++ (cSet ++ (append17SetupCode w ++ (ldScr 2 u3 ++ (emitField17Code 1 ++ cEnd)))))) := by
    unfold segA7Code at hb; simpa only [cPre, cSet, cEnd, List.append_assoc] using hb
  det_split! hb' => [hb0, hbCL, hbSet, hbApp, hbLd2, hbEm1, hbEnd]; obtain ⟨hbr, hbCB, hj⟩ := loopParts 6 hbCL
  refine detTAt_intro fun c0 ⟨hq0, hFp0, hHp0, hM0, hm8_w, hrc_w⟩ => ?_
  pm_csym_step_ns 7 hb0 [cPre, ldScr] [hHp0] => c0' hq0' hr0' hm0'
  let CLInv (k : Nat) (c : RAMCfg numRegs) : Prop :=
    k ≤ 15 ∧ c.queries = K.q0 ∧ c.data.regs regFp = K.fp ∧ c.data.regs regHp = K.hp0 ∧
    c.data.regs xE = hp1 ∧ c.data.regs xF = 16 - k ∧ c.data.regs u4 = 16 ∧
    (∀ x, x < hp1 + 1 → c.data.mem x = c0.data.mem x) ∧
    (∀ s, 1 ≤ s → s < 16 - k → c.data.mem (hp1 + s) = c0.data.mem (K.hp0 + s))
  have hLoop := esr_for_det (spec := spec) (M := M) (w := w) (tB := 6) B0 hbr hj CLInv (fun _ _ _ h => h)
    (fun _ ⟨_, _, _, _, _, hxF, hu4, _, _⟩ => by simp [condHolds, hxF, hu4])
    (fun _ _ ⟨hk, _, _, _, _, hxF, hu4, _, _⟩ => by simp [condHolds, hxF, hu4]; pm_omega)
    fun k c ⟨hk, hq, hFp, hHp, hxE, hxF, hu4, hbel, hcop⟩ => by
      pm_csym_end hbCB [copyScrBody] [hHp, hxE, hxF] => cB hqB hrB hmB
      have hsrc := hbel (K.hp0 + (16 - (k + 1))) (by pm_omega)
      exact ⟨by pm_omega, hqB.trans hq, (csym_reg_keep hrB regFp).trans hFp, (csym_reg_keep hrB regHp).trans hHp,
        (csym_reg_keep hrB xE).trans hxE, by csym_reg hrB [hxF]; pm_omega, (csym_reg_keep hrB u4).trans hu4,
        fun x hx => by rw [hmB]; csym_eval [hHp, hxE, hxF]; rw [Function.update_of_ne (by pm_omega)]; exact hbel x hx,
        fun s hs1 hs2 => by
          rw [hmB]; csym_eval [hHp, hxE, hxF, hsrc]; simp only [Function.update_apply]
          split_ifs with h
          · rw [show s = 16 - (k + 1) by pm_omega]
          · exact hcop s hs1 (by pm_omega)⟩
  refine detTAt_seq (la := 8) (tA := 121) ?_ (by pm_omega) (by pm_omega)
  refine detTAt_mono (hLoop 15 c0' ⟨le_rfl, hq0'.trans hq0, (csym_reg_keep hr0' regFp).trans hFp0, (csym_reg_keep hr0' regHp).trans hHp0,
    by csym_reg hr0' [hHp0, hM0.s6], by csym_reg hr0' [], by csym_reg hr0' [], fun _ _ => congrFun hm0' _, fun _ h1 h2 => by pm_omega⟩)
    (fun cL ⟨_, hqL, hFpL, hHpL, hxEL, _, _, hbel, hcop⟩ => ?_) rfl le_rfl le_rfl
  pm_csym_step 11 hbSet [cSet] [hHpL, hxEL] => c1 hqSet hrSet hmSet
  let m1 := Function.update (Function.update cL.data.mem (hp1 + 6) (K.hp0 + 16)) (hp1 + 7) (K.hp0 + 16)
  have hm1_eq : c1.data.mem = m1 := by rw [hmSet]; csym_eval [hHpL, hxEL]; rfl
  have hm1_below : ∀ x, x < hp1 → m1 x = c0.data.mem x := fun x hx => by
    simp only [m1, Function.update_apply, show x ≠ hp1 + 7 by pm_omega, show x ≠ hp1 + 6 by pm_omega, ↓reduceIte]; exact hbel x (by pm_omega)
  have hm1_scr (s : Nat) (h1 : 1 ≤ s := by decide) (h16 : s < 16 := by decide) (h6 : s ≠ 6 := by decide) (h7 : s ≠ 7 := by decide) :
      m1 (hp1 + s) = c0.data.mem (K.hp0 + s) := by dsimp only [m1]; pm_upd_fast; exact hcop s h1 h16
  have hFp_set : c1.data.regs regFp = K.fp := (csym_reg_keep hrSet regFp).trans hFpL
  have hHp_set : c1.data.regs regHp = hp1 := by csym_reg hrSet [hxEL]
  esr_dstep0 append17Setup_detT (o + 26) hbApp K.fp hp1 m1 K.q0 hw (fits_mono hfh1 (by pm_omega)) (by pm_omega) | c2 => ⟨hA2, hscr2⟩
  · exact hqSet.trans hqL
  pm_csym_step_ns 3 hbLd2 [ldScr] [hA2.2.2.1] => c3 hqLd2 hrLd2 hmLd2
  have hm2 : c2.data.mem (hp1 + 2) = K.isB.toNat := (hscr2 2 (by decide)).trans ((hm1_scr 2).trans hM0.s2)
  have hA3 : AppendSt17 w K.fp hp1 m1 K.q0 [] c3 := appendSt17_csym hA2 hqLd2 hrLd2 hmLd2
  esr_dstep emitField17_detT (o + 44) 1 hbEm1 K.fp hp1 K.isB.toNat m1 K.q0 [] [K.isB] hw le_rfl (by decide)
    (by cases K.isB <;> decide) rfl (fun t ht => by match t, ht with | 0, _ => cases K.isB <;> rfl | n + 1, h => pm_omega)
    (fits_64 hw (by decide)) (by simp only [List.length_nil, Nat.zero_div]; exact fits_mono hfh1 (by pm_omega))
    (by simp only [List.length_nil, Nat.zero_div]; pm_omega) | c4 => ⟨hA4, hbelow17, _⟩
  · csym_reg hrLd2 [hA2.2.2.1, hm2]
  have hscr4 (k : Nat) (hk : k < 16 := by decide) : c4.data.mem (hp1 + k) = m1 (hp1 + k) := (hbelow17 (hp1 + k) (by pm_omega)).trans ((congrFun hmLd2 _).trans (hscr2 k hk))
  pm_csym_end hbEnd [cEnd, const768000, ldScr] [hA4.2.2.1] => c5 hqEnd hrEnd hmEnd
  have hmem : c5.data.mem = Function.update c4.data.mem hp1 768000 := by rw [hmEnd]; csym_eval [hA4.2.2.1]; rfl
  have hsc (s : Nat) (h1 : 1 ≤ s := by decide) (h16 : s < 16 := by decide) (h6 : s ≠ 6 := by decide) (h7 : s ≠ 7 := by decide) :
      c5.data.mem (hp1 + s) = c0.data.mem (K.hp0 + s) := by rw [hmem]; pm_upd_fast; exact (hscr4 s h16).trans (hm1_scr s h1 h16 h6 h7)
  have hscr1 : c4.data.mem (hp1 + 1) = K.a_g := (hscr4 1).trans ((hm1_scr 1).trans hM0.s1)
  have hApp5 : AppendSt17 w K.fp hp1 m1 K.q0 (K.isB :: fl (List.take recCapBytes ([] : List (BitVec 8)))) c5 := by
    have hA4' : AppendSt17 w K.fp hp1 m1 K.q0 (K.isB :: fl (List.take recCapBytes ([] : List (BitVec 8)))) c4 := by
      simpa only [List.take_nil, List.nil_append, fl_nil] using hA4
    exact appendSt17_tr_mem hA4' hqEnd (fun _ hx => by rw [hmem, Function.update_of_ne (by pm_omega)])
      (fun _ hx => by rw [hmem, Function.update_of_ne (by pm_omega)]) (csym_regs_keep hrEnd)
  exact ⟨⟨m1, ⟨hApp5, by rw [hmem]; simp [recCapBytes, sRem]⟩,
    by csym_reg hrEnd [hA4.2.2.1, hscr1], by csym_reg hrEnd [],
    fun x hx => (hm1_below x (by pm_omega)).trans (hM0.lo x hx), hrc_w.ext (K.hp0 + 16) S_rcs rcs (fun x _ _ => hm1_below x (by pm_omega)),
    (hsc 1).trans hM0.s1, (hsc 2).trans hM0.s2, (hsc 3).trans hM0.s3, (hsc 4).trans hM0.s4, (hsc 5).trans hM0.s5,
    by rw [hmem]; pm_upd_fast; rw [hscr4 6]; dsimp only [m1]; pm_upd_fast,
    by rw [hmem]; pm_upd_fast; rw [hscr4 7]; dsimp only [m1]; pm_upd_fast,
    (hsc 8).trans hm8_w, (hsc 9).trans hM0.s9, (hsc 10).trans hM0.s10, (hsc 11).trans hM0.s11, (hsc 12).trans hM0.s12,
    (hsc 13).trans hM0.s13, (hsc 14).trans hM0.s14, (hsc 15).trans hM0.s15⟩⟩

private theorem mkScanTime_le_io : ∀ mks : List MessageKeyGenerator, mkScanTime mks ≤ 1 + 500 * (mks.map fun mk => (mk.seed.length + 31) / 32 + 2).sum
  | [] => by simp [mkScanTime]
  | _ :: mks => by simp only [mkScanTime, List.map_cons, List.sum_cons]; have := mkScanTime_le_io mks; pm_omega

private theorem rcScanTime_le_io : ∀ rcs : List ReceiverChain, rcScanTime rcs ≤ 1 + 500 * (rcs.map fun rc => 8 + (rc.messageKeys.map fun mk => (mk.seed.length + 31) / 32 + 2).sum).sum
  | [] => by simp [rcScanTime]
  | rc :: rcs => by simp only [rcScanTime, List.map_cons, List.sum_cons]; have := mkScanTime_le_io rc.messageKeys; have := rcScanTime_le_io rcs; pm_omega

private theorem sessWireBody_tot_eq (regA regB bobR spkU pqspkU : Nat) (opkOpt : Option Nat) (ek32 kem1568 : List (BitVec 8)) (g : GhostState Bytes) (hek_len : ek32.length = 32) :
    let isB := partyToBool g.party
    let remWire := match g.session.remoteIdentity with | none => 0 | some _ => 35
    let tot1 := u32FldLen g.session.sessionVersion.toNat + 35 + remWire + 34 + u32FldLen g.session.previousCounter.toNat
    let tot3 := tot1 + scWireLen g.session.senderChain + (g.session.receiverChains.map fun rc => lenFld 0x3a#8 (rcWireBody rc)).flatten.length
    let tot5 := tot3 + pendWireLen isB g.session.pendingPreKey spkU pqspkU opkOpt ek32 kem1568 + u32FldLen (if isB then bobR else regB) + u32FldLen (if isB then regB else regA) + 35
    tot5 + (bytesFld 0x7a#8 g.session.pqRatchetState).length = (sessWireBody regA regB bobR spkU pqspkU opkOpt ek32 kem1568 g).length := by
  unfold sessWireBody scWireLen pendWireLen; dsimp only
  cases g.session.remoteIdentity <;> cases g.session.senderChain <;> cases opkOpt <;>
    simp only [List.length_append, List.length_cons, List.length_nil, List.Vector.toList_length, u32Fld_length, keyToBytes32_length, hek_len] <;> pm_omega

private theorem sessWireBody_tot3_fit {w : Nat} (hw : 64 ≤ w) (regA regB bobR spkU pqspkU : Nat) (opkOpt : Option Nat) (ek32 kem1568 : List (BitVec 8)) (g : GhostState Bytes)
    (hregA_lt : regA < 2 ^ 32) (hregB_lt : regB < 2 ^ 32) (hbobR_lt : bobR < 2 ^ 32) (hspk_lt : spkU < 2 ^ 32) (hpqspk_lt : pqspkU < 2 ^ 32)
    (hopk_lt : ∀ u, opkOpt = some u → u < 2 ^ 32) (hek_len : ek32.length = 32) (hkem_len : kem1568.length = 1568) (hfG : Fits w (BitCodec.encode g).length) :
    let remWire := match g.session.remoteIdentity with | none => 0 | some _ => 35
    let tot1 := u32FldLen g.session.sessionVersion.toNat + 35 + remWire + 34 + u32FldLen g.session.previousCounter.toNat
    Fits w (tot1 + scWireLen g.session.senderChain + (g.session.receiverChains.map fun rc => lenFld 0x3a#8 (rcWireBody rc)).flatten.length + 1640) := by
  let gA : GhostState Bytes := { g with party := .A, session := { g.session with pendingPreKey := true } }
  have hgA_len : (BitCodec.encode gA).length = (BitCodec.encode g).length := by
    rw [encode_ghostState_eq gA, encode_ghostState_eq g]; dsimp only [gA]; simp only [List.length_append, List.length_singleton]
  have htot_gA := sessWireBody_length_lt hw regA regB bobR spkU pqspkU opkOpt ek32 kem1568 gA hregA_lt hregB_lt hbobR_lt hspk_lt hpqspk_lt hopk_lt hek_len hkem_len (hgA_len.symm ▸ hfG)
  have heqA := sessWireBody_tot_eq regA regB bobR spkU pqspkU opkOpt ek32 kem1568 gA hek_len
  dsimp only [gA, partyToBool] at heqA
  have hpend_ge : 1612 ≤ pendWireLen false true spkU pqspkU opkOpt ek32 kem1568 := by
    have h1 : (u32Fld 0x08#8 pqspkU ++ ([0x12#8, 0xa1#8, 0x0c#8, 0x08#8] ++ kem1568)).length = 1572 + u32FldLen pqspkU := by
      simp only [List.length_append, List.length_cons, List.length_nil, u32Fld_length, hkem_len]; pm_omega
    unfold pendWireLen; cases opkOpt <;>
      (simp +decide only [ite_true, ite_false, lenFld_length, h1, lebLen_1572_add (u32FldLen_le_6 hpqspk_lt), List.length_append, List.length_cons, List.length_nil, hek_len]; pm_omega)
  refine fits_mono htot_gA ?_; rw [← heqA]; cases g.session.remoteIdentity <;> pm_omega

end Helpers

/-- Complete Stage 0 + Stage (a) touched-deterministic spec (`1135` instructions, `≤ 500 * ghostStIo g` steps). -/
theorem stage0A_detT (dst o B0 : Nat) (hb : BlockAt p o (stage0ACode w dst o))
    (fp hp0 hb0 f0 q0 : Nat) (m0 : Nat → Nat) (regA regB bobR spkU pqspkU : Nat) (opkOpt : Option Nat)
    (ek kem : List (BitVec 8)) (g : GhostState Bytes) (hw : 64 ≤ w) (hdst_fit : Fits w dst)
    (hL : RecordLayout w fp hp0 hb0 dst m0 regA regB bobR spkU pqspkU opkOpt ek kem g)
    (hfh1 : Fits w (hp0 + 16 + tblSize g.session.receiverChains + 20))
    (hB : hp0 + 16 + tblSize g.session.receiverChains + 20 ≤ B0) :
    let hp1 := hp0 + 16 + tblSize g.session.receiverChains
    let ek32 := ek.take 32 ++ List.replicate (32 - ek.length) 0#8
    let kem1568 := kem.take 1568 ++ List.replicate (1568 - kem.length) 0#8
    let totLen := (sessWireBody regA regB bobR spkU pqspkU opkOpt ek32 kem1568 g).length
    let isB := partyToBool g.party
    let mode := if !g.session.pendingPreKey then 0 else if isB then 1 else 2
    let remBits := match g.session.remoteIdentity with | none => 1 | some _ => 257
    let S_rcs := 1 + 288 + remBits + 288 + (BitCodec.encode g.session.senderChain).length
    ∃ g0A, DetB (spec := spec) w M p o 1135 (ProPre fp hp0 m0 q0 f0) g0A
      (fun c c' => Nonempty (Stage0APost w fp hp0 hp1 m0 q0 (rGhost m0 fp dst + 1) totLen isB
        (rEk m0 fp dst) (rKem m0 fp dst) mode
        (if isB then bobR else regB) (if isB then regB else regA) spkU opkOpt pqspkU
        g.session.receiverChains S_rcs c') ∧ TouchedBelow B0 c c')
      (500 * ghostStIo g) := by
  have hw0 : 0 < w := by pm_omega
  let hp1 := hp0 + 16 + tblSize g.session.receiverChains; let a_g := rGhost m0 fp dst + 1; let isB := partyToBool g.party
  let ek32 := ek.take 32 ++ List.replicate (32 - ek.length) 0#8
  let kem1568 := kem.take 1568 ++ List.replicate (1568 - kem.length) 0#8
  let P : ProCtx w B0 := ⟨dst, fp, hp0, hb0, q0, m0, regA, regB, bobR, spkU, pqspkU, opkOpt, ek, kem, g, hw, hL,
    fits_mono hfh1 (by pm_omega), by pm_omega⟩
  let K : ScanCtx := P.K
  have hek_len : ek32.length = 32 := by simp only [ek32, List.length_append, List.length_take, List.length_replicate]; pm_omega
  have hkem_len : kem1568.length = 1568 := by simp only [kem1568, List.length_append, List.length_take, List.length_replicate]; pm_omega
  have hregA_lt : regA < 2 ^ 32 := hL.vRegA ▸ Nat.mod_lt _ (by norm_num)
  have hregB_lt : regB < 2 ^ 32 := hL.vRegB ▸ Nat.mod_lt _ (by norm_num)
  have hbobR_lt : bobR < 2 ^ 32 := hL.vBobR ▸ Nat.mod_lt _ (by norm_num)
  have hspk_lt : spkU < 2 ^ 32 := hL.vSpk ▸ Nat.mod_lt _ (by norm_num)
  have hpqspk_lt : pqspkU < 2 ^ 32 := hL.vPqspk ▸ Nat.mod_lt _ (by norm_num)
  have hopk_lt : ∀ u, opkOpt = some u → u < 2 ^ 32 := fun u hu => by obtain ⟨_, _, _, heq⟩ := hL.opkSome u hu; rw [heq]; exact Nat.mod_lt _ (by norm_num)
  have hremR_lt : K.remReg < 2 ^ 32 := by dsimp only [K, P, ProCtx.K, ProCtx.remR]; split_ifs <;> assumption
  have hlocR_lt : K.locReg < 2 ^ 32 := by dsimp only [K, P, ProCtx.K, ProCtx.locR]; split_ifs <;> assumption
  have htot_lt := sessWireBody_length_lt hw regA regB bobR spkU pqspkU opkOpt ek32 kem1568 g hregA_lt hregB_lt hbobR_lt hspk_lt hpqspk_lt hopk_lt hek_len hkem_len hL.fGhost
  have hsl0 : SliceAt w m0 a_g hp0 0 (BitCodec.encode g) := SliceAt.of_blob hw0 hL.bGhost hL.fGhost
  rw [encode_ghostState_eq] at hsl0; have hsl1 := hsl0.right; simp only [List.length_singleton, Nat.zero_add] at hsl1
  let remBits := match g.session.remoteIdentity with | none => 1 | some _ => 257
  have hrem_enc : (BitCodec.encode g.session.remoteIdentity).length = remBits := by
    dsimp only [remBits]; cases g.session.remoteIdentity <;> simp [encode_opt_none, encode_opt_some, encode_idKey_len]
  have hsl2 : SliceAt w m0 a_g hp0 (1 + 288 + remBits + 288) (BitCodec.encode g.session.senderChain ++ (BitCodec.encode g.session.receiverChains ++
      ([g.session.pendingPreKey] ++ ((fl g.session.pqRatchetState ++ [false]) ++ (BitCodec.encode g.epoch ++ BitCodec.encode g.chainEpochs))))) := by
    simpa [encode_bv_length, encode_idKey_len, hrem_enc, Nat.add_assoc] using hsl1.right.right.right.right.right
  let S_sc := 1 + 288 + remBits + 288; let S_rcs := S_sc + (BitCodec.encode g.session.senderChain).length
  have hsl3 := hsl2.right; let S_pend := S_rcs + (BitCodec.encode g.session.receiverChains).length
  have hsl4 := hsl3.right; let S_pq := S_pend + 1
  have hsl6 : SliceAt w m0 a_g hp0 S_pq ((fl g.session.pqRatchetState ++ [false]) ++ (BitCodec.encode g.epoch ++ BitCodec.encode g.chainEpochs)) := by
    simpa [List.length_singleton] using hsl4.right
  let remWire := match g.session.remoteIdentity with | none => 0 | some _ => 35
  let tot1 := u32FldLen g.session.sessionVersion.toNat + 35 + remWire + 34 + u32FldLen g.session.previousCounter.toNat
  let tot2 := tot1 + scWireLen g.session.senderChain
  let tot3 := tot2 + (g.session.receiverChains.map fun rc => lenFld 0x3a#8 (rcWireBody rc)).flatten.length
  let tot4 := tot3 + pendWireLen isB g.session.pendingPreKey spkU pqspkU opkOpt ek32 kem1568
  let tot5 := tot4 + u32FldLen K.remReg + u32FldLen K.locReg + 35
  let tot6 := tot5 + (bytesFld 0x7a#8 g.session.pqRatchetState).length
  have htot6_eq : tot6 = (sessWireBody regA regB bobR spkU pqspkU opkOpt ek32 kem1568 g).length :=
    sessWireBody_tot_eq regA regB bobR spkU pqspkU opkOpt ek32 kem1568 g hek_len
  have htot3_1700 := sessWireBody_tot3_fit hw regA regB bobR spkU pqspkU opkOpt ek32 kem1568 g hregA_lt hregB_lt hbobR_lt hspk_lt hpqspk_lt hopk_lt hek_len hkem_len hL.fGhost
  have htot1_le : tot1 ≤ 120 := by
    have := u32FldLen_le_6 g.session.sessionVersion.isLt; have := u32FldLen_le_6 g.session.previousCounter.isLt
    have : remWire ≤ 35 := by dsimp only [remWire]; cases g.session.remoteIdentity <;> simp
    dsimp only [tot1]; pm_omega
  have htime : rcScanTime g.session.receiverChains + 15 * g.session.pqRatchetState.length + 1800 ≤ 500 * ghostStIo g := by
    unfold ghostStIo; have := rcScanTime_le_io g.session.receiverChains; pm_omega
  let oS := o + 187
  have hb' : BlockAt p o (prologueCode w dst o ++ (segA1Code oS ++ (segA2Code (oS + 170) ++
      (segA3Code (oS + 255) ++ (segA4Code (oS + 617) ++ (segA5Code (oS + 753) ++
      (segA6Code (oS + 814) ++ segA7Code w (oS + 874)))))))) := by
    unfold stage0ACode stageACode at hb; simpa only [oS, List.append_assoc] using hb
  det_split! hb' => [hbPro, hbA1, hbA2, hbA3, hbA4, hbA5, hbA6, hbA7]
  have hKhp1 : K.hp0 + 16 ≤ hp1 := by dsimp only [K, P, ProCtx.K, hp1]; pm_omega
  let mode := if !g.session.pendingPreKey then 0 else if isB then 1 else 2; refine detTAt_intro fun c0 hPro0 => ?_
  have hKhp0_B0 : K.hp0 + 16 ≤ B0 := by dsimp only [K, P, ProCtx.K]; pm_omega
  have hhp1_B0 : hp1 ≤ B0 := by dsimp only [hp1]; pm_omega
  esr_dstep prologue_det_sst o P hbPro f0 hdst_fit => hS0
  esr_dstep segA1_det oS hbA1 K g _ hw (fits_mono hfh1 (by dsimp only [K, P, ProCtx.K]; pm_omega)) hsl1 hKhp0_B0 => hS1
  esr_dstep segA2_det (oS + 170) hbA2 K S_sc tot1 g.session.senderChain _ hw (fits_mono hfh1 (by dsimp only [K, P, ProCtx.K]; pm_omega)) hsl2 (fits_64 hw (by pm_omega)) hKhp0_B0 => hS2
  esr_dstep segA3_det (oS + 255) hbA3 K hp1 S_rcs tot2 g.session.receiverChains _ hw hfh1 rfl (fits_mono htot3_1700 (by pm_omega)) hsl3 hhp1_B0 => ⟨hS3, hrc3⟩
  esr_dstep segA4_det (oS + 617) hbA4 K hp1 S_pend tot3 g.session.receiverChains.length g.session.pendingPreKey kem1568 ek32 g.session.receiverChains S_rcs _ hw hfh1 hKhp1 hspk_lt hpqspk_lt hopk_lt hek_len hkem_len htot3_1700 hsl4 hKhp0_B0 => ⟨hS4, hMem4⟩
  esr_dstep segA5_det (oS + 753) hbA5 K hp1 S_pq tot4 g.session.receiverChains.length mode g.session.receiverChains S_rcs hw hfh1 hKhp1 hremR_lt hlocR_lt (fits_mono htot_lt (by rw [← htot6_eq]; dsimp only [tot6, tot5]; pm_omega)) hKhp0_B0 => ⟨hS5, hMem5⟩
  esr_dstep segA6_det (oS + 814) hbA6 K hp1 S_pq tot5 g.session.receiverChains.length mode g.session.pqRatchetState g.session.receiverChains S_rcs _ hw hfh1 hKhp1 (by dsimp only [tot6] at htot6_eq; rw [htot6_eq]; exact htot_lt) hsl6 hKhp0_B0 => ⟨hq6, hFp6, hHp6, hMem6⟩
  esr_dstep_end segA7_det (oS + 874) hbA7 K hp1 tot6 mode g.session.receiverChains S_rcs hw rfl hfh1 => hPost
  rwa [htot6_eq] at hPost

end Stage0AProofs

end Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecordStageA
