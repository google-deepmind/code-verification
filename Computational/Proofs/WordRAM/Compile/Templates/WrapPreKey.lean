/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.BytesOps -- proof-setup: allow-public-import
meta import Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble
import Computational.Proofs.WordRAM.Compile.AutoCodec.Micro
meta import Lean

/-!
# Macro-free `wrapPreKeyWire` finisher (`wrapPreKeyFin`, lane L1c), RAM level

Untrusted. Stream-builder combinators on `OutSt w fp hp m0 q0 bs` and the 8-field
`PreKeySignalMessage` wire assembler `wrapPreKeyFin w C dst o` (`64 ≤ w`), verified
in one `DetTB` pass (`wrapPreKey_detTB`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.WrapPreKey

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
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp RAMCond
  Fits wordsFor unpackWords)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (execs execs_queries)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (and_two_pow_sub_one
  and_two_pow_sub_one_lt shift_one_lt)
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (sb memW memW_other sb_memW_lt
  sb_memW_field memW_inv unpackWords_eq_iff_sb testBit_false_of_lt_pow)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF
  u1 u2 u3 u4 u5 wrCode stepCode copyLoop wrCode_length copyLoop_length)
open Computational.Proofs.WordRAM.Compile.Templates.BlobCopy (fl fl_nil fl_cons fl_append
  fl_length fl_take encode_eq_fl enc8_length wordsFor_eq setupCode finCode SegSt
  setupCode_length finCode_length)
open Computational.Proofs.WordRAM.Compile.Templates.BytesFin (ldArg ProPre TailPost)
open Computational.Proofs.WordRAM.Compile.Templates.BytesOps (enc_len enc_gD_fl enc_gD_last
  sb_blob_fl cons_lit gD_app_l gD_app_r gD_take blob_facts)
open Computational.Proofs.WordRAM.Compile.Templates.Varint (vbyte div_pow_succ wrCode_detBT4)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (iteCode iteCode_length
  fits_64 shl_32 DetTAt DetTB detTAt_intro detTAt_done detTAt_reidx detTAt_step_detBT4
  detTAt_step_detBT4_end detTAt_step_detBT4Ex detTAt_step_detBT4Ex_end detTAt_ite_true
  detTAt_ite_false detTAt_loop_done detTAt_loop_step setupCode_detBT4 finCode_detBT4
  seg_loop_detBT4 csym_reg_keep detTAt_csym detTAt_csym_end detTAt_csym_ns
  detTAt_csym_ns_end blkSplitAt sTB sTBe upd_add_ne upd_add_ne0)
open Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec (SymRegs SymExpr SymMem SymState
  SafeAllObls TouchAllObls)
open Computational.Proofs.WordRAM.Compile.AutoCodec.Micro (loopParts)

/-! ## 1. Stream-builder code blocks & segments -/

@[expose] def openOut (w : Nat) : List (RAMInstr numRegs) := [.const u3 0] ++ setupCode w
@[expose] def step0 : List (RAMInstr numRegs) := [.load u1 u1]
@[expose] def step1 : List (RAMInstr numRegs) := [.const u5 1, .bin .add u1 u1 u5, .load u1 u1]
@[expose] def maskLoad32 : List (RAMInstr numRegs) :=
  [.const u5 1, .bin .add u1 u1 u5, .load xA u1, .const u3 32, .bin .shiftLeft u3 u5 u3,
   .bin .sub u3 u3 u5, .bin .and xA xA u3]
@[expose] def lenBlob : List (RAMInstr numRegs) :=
  [.load u2 u1, .const u4 1, .bin .sub u2 u2 u4, .const u5 9, .bin .div xA u2 u5]
@[expose] def emit1Pre (b : BitVec 8) : List (RAMInstr numRegs) :=
  [.const u3 (b.toNat % 64), .const u5 (b.toNat / 64), .const u4 6, .bin .shiftLeft u5 u5 u4,
   .bin .add u3 u3 u5, .bin .add u3 u3 u3, .const u5 1, .bin .add u3 u3 u5]
@[expose] def emit1 (b : BitVec 8) : List (RAMInstr numRegs) :=
  emit1Pre b ++ wrCode ++ [.const u5 9, .bin .add xP xP u5]
@[expose] def emit2 (b1 b2 : BitVec 8) : List (RAMInstr numRegs) := emit1 b1 ++ emit1 b2
@[expose] def emit3 (b1 b2 b3 : BitVec 8) : List (RAMInstr numRegs) := emit1 b1 ++ emit2 b2 b3
@[expose] def emit4 (b1 b2 b3 b4 : BitVec 8) : List (RAMInstr numRegs) := emit2 b1 b2 ++ emit2 b3 b4
@[expose] def varCalc : List (RAMInstr numRegs) :=
  [.const u1 64, .bin .add u1 u1 u1, .bin .mod u3 xA u1, .bin .div xA xA u1, .const u5 1,
   .bin .sub u2 u5 xA, .bin .sub u2 u5 u2, .bin .mul u2 u2 u1, .bin .add u3 u3 u2,
   .bin .add u3 u3 u3, .bin .add u3 u3 u5]
@[expose] def varAdv : List (RAMInstr numRegs) := [.const u5 9, .bin .add xP xP u5, .copy xS xA]
@[expose] def varBody : List (RAMInstr numRegs) := varCalc ++ wrCode ++ varAdv
@[expose] def varLoop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq xS xE) (oL + 28 + 2) :: (varBody ++ [.jump oL])
@[expose] def emitVar (oV : Nat) : List (RAMInstr numRegs) := [.const xS 1, .const xE 0] ++ varLoop (oV + 2)
@[expose] def prepAll : List (RAMInstr numRegs) :=
  [.load u2 u1, .const u4 1, .bin .sub xE u2 u4, .const xS 0, .bin .add xA u1 u4, .const xF 0]
@[expose] def copyAll (oC : Nat) : List (RAMInstr numRegs) := prepAll ++ copyLoop (oC + 6)
@[expose] def prepClamp (k1 k2 : Nat) : List (RAMInstr numRegs) :=
  [.load u2 u1, .const u4 1, .bin .sub u2 u2 u4, .const u5 9, .bin .div u3 u2 u5, .const xS k1,
   .const u2 k2, .bin .mul xS xS u2, .bin .sub u2 xS u3, .bin .sub xS xS u2, .bin .mul xE xS u5,
   .copy xF xE, .const xS 0, .bin .add xA u1 u4]
@[expose] def prepZero (k1 k2 : Nat) : List (RAMInstr numRegs) :=
  [.copy xS xF, .const xE k1, .const u2 k2, .bin .mul xE xE u2, .const u5 9, .bin .mul xE xE u5]
@[expose] def zeroBody : List (RAMInstr numRegs) := [.const u3 1] ++ wrCode ++ stepCode
@[expose] def zeroLoop (oZ : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq xS xE) (oZ + 18 + 2) :: (zeroBody ++ [.jump oZ])
@[expose] def copyPad (k1 k2 oC : Nat) : List (RAMInstr numRegs) :=
  prepClamp k1 k2 ++ copyLoop (oC + 14) ++ prepZero k1 k2 ++ zeroLoop (oC + 58)
@[expose] def clampClear (C : Nat) : List (RAMInstr numRegs) :=
  [.const u5 9, .bin .div u3 xP u5, .const u2 C, .bin .sub u4 u2 u3, .bin .sub u2 u2 u4,
   .bin .mul xP u2 u5, .bin .div u1 xP xW, .bin .mod u2 xP xW, .bin .add u1 xD u1, .const u4 1,
   .bin .shiftLeft u3 u4 u2, .bin .sub u3 u3 u4, .load u5 u1, .bin .and u5 u5 u3, .store u1 u5,
   .bin .add u3 xP u4, .store regHp u3]
@[expose] def closeClamp (C dst : Nat) : List (RAMInstr numRegs) := clampClear C ++ finCode dst
@[expose] def emptyPreKey (dst : Nat) : List (RAMInstr numRegs) :=
  [.const u5 1, .store regHp u5, .bin .add xD regHp u5, .const u4 0, .store xD u4, .const u3 dst,
   .bin .add u3 regFp u3, .store u3 regHp, .bin .add regHp xD u5]
@[expose] def guardPre (dst : Nat) : List (RAMInstr numRegs) :=
  ldArg dst ++ step1 ++ step1 ++ [.load u2 u1, .const u5 1]
@[expose] def walkOpkOpt (dst : Nat) : List (RAMInstr numRegs) :=
  ldArg dst ++ step1 ++ step0 ++ step1 ++ step1 ++ step1 ++ step0 ++ [.const u4 0]
@[expose] def someOpkArm (oS : Nat) : List (RAMInstr numRegs) :=
  (step0 ++ maskLoad32 ++ emit1 0x08#8) ++ emitVar (oS + 32)
@[expose] def segOpk (dst o1 : Nat) : List (RAMInstr numRegs) :=
  walkOpkOpt dst ++ iteCode (.eq u1 u4) (someOpkArm (o1 + 19)) [] (o1 + 18)
@[expose] def walkEk (dst : Nat) : List (RAMInstr numRegs) :=
  ldArg dst ++ step1 ++ step0 ++ step1 ++ step0
@[expose] def segEk (dst o2 : Nat) : List (RAMInstr numRegs) :=
  emit3 0x12#8 0x21#8 0x05#8 ++ walkEk dst ++ copyPad 32 1 (o2 + 83)
@[expose] def walkIk (dst : Nat) : List (RAMInstr numRegs) := ldArg dst ++ step1 ++ step0 ++ step0
@[expose] def segIk (dst o3 : Nat) : List (RAMInstr numRegs) :=
  emit3 0x1a#8 0x21#8 0x05#8 ++ walkIk dst ++ copyPad 32 1 (o3 + 80)
@[expose] def walkInner (dst : Nat) : List (RAMInstr numRegs) := ldArg dst ++ step1 ++ step1
@[expose] def segInner (dst o4 : Nat) : List (RAMInstr numRegs) :=
  emit1 0x22#8 ++ (walkInner dst ++ lenBlob) ++ emitVar (o4 + 38) ++ walkInner dst ++ copyAll (o4 + 79)
@[expose] def walkRegId (dst : Nat) : List (RAMInstr numRegs) := ldArg dst ++ step0 ++ maskLoad32
@[expose] def segRegId (dst o5 : Nat) : List (RAMInstr numRegs) :=
  emit1 0x28#8 ++ walkRegId dst ++ emitVar (o5 + 35)
@[expose] def walkSpk (dst : Nat) : List (RAMInstr numRegs) :=
  ldArg dst ++ step1 ++ step0 ++ step1 ++ step1 ++ step0 ++ maskLoad32
@[expose] def segSpk (dst o6 : Nat) : List (RAMInstr numRegs) :=
  emit1 0x30#8 ++ walkSpk dst ++ emitVar (o6 + 45)
@[expose] def walkPqspk (dst : Nat) : List (RAMInstr numRegs) :=
  ldArg dst ++ step1 ++ step0 ++ step1 ++ step1 ++ step1 ++ step1 ++ step0 ++ maskLoad32
@[expose] def segPqspk (dst o7 : Nat) : List (RAMInstr numRegs) :=
  emit1 0x38#8 ++ walkPqspk dst ++ emitVar (o7 + 51)
@[expose] def walkKemCt (dst : Nat) : List (RAMInstr numRegs) :=
  ldArg dst ++ step1 ++ step0 ++ step1 ++ step1 ++ step1 ++ step1 ++ step1
@[expose] def segKemCt (dst o8 : Nat) : List (RAMInstr numRegs) :=
  emit4 0x42#8 0xa1#8 0x0c#8 0x08#8 ++ walkKemCt dst ++ copyPad 49 32 (o8 + 118)
@[expose] def nonEmptyPreKey (w C dst oN : Nat) : List (RAMInstr numRegs) :=
  openOut w ++ emit2 3#8 0x44#8 ++ segOpk dst (oN + 62) ++ segEk dst (oN + 146) ++ segIk dst (oN + 307) ++
  segInner dst (oN + 465) ++ segRegId dst (oN + 588) ++ segSpk dst (oN + 655) ++ segPqspk dst (oN + 732) ++
  segKemCt dst (oN + 815) ++ closeClamp C dst
@[expose] def wrapPreKeyFin (w C dst o : Nat) : List (RAMInstr numRegs) :=
  guardPre dst ++ iteCode (.eq u2 u5) (nonEmptyPreKey w C dst (o + 12)) (emptyPreKey dst) (o + 11)
@[expose] def wrapPreKeyExtra (n : Nat) : Nat := 38 * n + 32 * (n / 128) + 66000

@[simp] theorem openOut_length (w : Nat) : (openOut w).length = 14 := rfl
@[simp] theorem step0_length : step0.length = 1 := rfl
@[simp] theorem step1_length : step1.length = 3 := rfl
@[simp] theorem maskLoad32_length : maskLoad32.length = 7 := rfl
@[simp] theorem lenBlob_length : lenBlob.length = 5 := rfl
@[simp] theorem emit1Pre_length (b : BitVec 8) : (emit1Pre b).length = 8 := rfl
@[simp] theorem emit1_length (b : BitVec 8) : (emit1 b).length = 24 := rfl
@[simp] theorem emit2_length (b1 b2 : BitVec 8) : (emit2 b1 b2).length = 48 := rfl
@[simp] theorem emit3_length (b1 b2 b3 : BitVec 8) : (emit3 b1 b2 b3).length = 72 := rfl
@[simp] theorem emit4_length (b1 b2 b3 b4 : BitVec 8) : (emit4 b1 b2 b3 b4).length = 96 := rfl
@[simp] theorem varCalc_length : varCalc.length = 11 := rfl
@[simp] theorem varAdv_length : varAdv.length = 3 := rfl
@[simp] theorem varBody_length : varBody.length = 28 := rfl
@[simp] theorem varLoop_length (oL : Nat) : (varLoop oL).length = 30 := rfl
@[simp] theorem emitVar_length (oV : Nat) : (emitVar oV).length = 32 := rfl
@[simp] theorem prepAll_length : prepAll.length = 6 := rfl
@[simp] theorem copyAll_length (oC : Nat) : (copyAll oC).length = 44 := rfl
@[simp] theorem prepClamp_length (k1 k2 : Nat) : (prepClamp k1 k2).length = 14 := rfl
@[simp] theorem prepZero_length (k1 k2 : Nat) : (prepZero k1 k2).length = 6 := rfl
@[simp] theorem zeroBody_length : zeroBody.length = 18 := rfl
@[simp] theorem zeroLoop_length (oZ : Nat) : (zeroLoop oZ).length = 20 := rfl
@[simp] theorem copyPad_length (k1 k2 oC : Nat) : (copyPad k1 k2 oC).length = 78 := rfl
@[simp] theorem clampClear_length (C : Nat) : (clampClear C).length = 17 := rfl
@[simp] theorem closeClamp_length (C dst : Nat) : (closeClamp C dst).length = 27 := rfl
@[simp] theorem emptyPreKey_length (dst : Nat) : (emptyPreKey dst).length = 9 := rfl
@[simp] theorem guardPre_length (dst : Nat) : (guardPre dst).length = 11 := rfl
@[simp] theorem walkOpkOpt_length (dst : Nat) : (walkOpkOpt dst).length = 18 := rfl
@[simp] theorem someOpkArm_length (oS : Nat) : (someOpkArm oS).length = 64 := rfl
@[simp] theorem segOpk_length (dst o1 : Nat) : (segOpk dst o1).length = 84 := rfl
@[simp] theorem walkEk_length (dst : Nat) : (walkEk dst).length = 11 := rfl
@[simp] theorem segEk_length (dst o2 : Nat) : (segEk dst o2).length = 161 := by
  simp only [segEk, List.length_append, emit3_length, walkEk_length, copyPad_length]
@[simp] theorem walkIk_length (dst : Nat) : (walkIk dst).length = 8 := rfl
@[simp] theorem segIk_length (dst o3 : Nat) : (segIk dst o3).length = 158 := by
  simp only [segIk, List.length_append, emit3_length, walkIk_length, copyPad_length]
@[simp] theorem walkInner_length (dst : Nat) : (walkInner dst).length = 9 := rfl
@[simp] theorem segInner_length (dst o4 : Nat) : (segInner dst o4).length = 123 := by
  simp only [segInner, List.length_append, emit1_length, walkInner_length, lenBlob_length,
    emitVar_length, copyAll_length]
@[simp] theorem walkRegId_length (dst : Nat) : (walkRegId dst).length = 11 := rfl
@[simp] theorem segRegId_length (dst o5 : Nat) : (segRegId dst o5).length = 67 := rfl
@[simp] theorem walkSpk_length (dst : Nat) : (walkSpk dst).length = 21 := rfl
@[simp] theorem segSpk_length (dst o6 : Nat) : (segSpk dst o6).length = 77 := rfl
@[simp] theorem walkPqspk_length (dst : Nat) : (walkPqspk dst).length = 27 := rfl
@[simp] theorem segPqspk_length (dst o7 : Nat) : (segPqspk dst o7).length = 83 := rfl
@[simp] theorem walkKemCt_length (dst : Nat) : (walkKemCt dst).length = 22 := rfl
@[simp] theorem segKemCt_length (dst o8 : Nat) : (segKemCt dst o8).length = 196 := by
  simp only [segKemCt, List.length_append, emit4_length, walkKemCt_length, copyPad_length]
@[simp] theorem nonEmptyPreKey_length (w C dst oN : Nat) :
    (nonEmptyPreKey w C dst oN).length = 1038 := by
  simp only [nonEmptyPreKey, List.length_append, openOut_length, emit2_length, segOpk_length,
    segEk_length, segIk_length, segInner_length, segRegId_length, segSpk_length, segPqspk_length,
    segKemCt_length, closeClamp_length]
@[simp] theorem wrapPreKeyFin_length (w C dst o : Nat) :
    (wrapPreKeyFin w C dst o).length = 1060 := by
  simp only [wrapPreKeyFin, List.length_append, guardPre_length, iteCode_length,
    nonEmptyPreKey_length, emptyPreKey_length]

/-! ## 2. Stream-builder proofs -/

section Combinators

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

@[expose] def OutSt (w fp hp : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs : List (BitVec 8))
    (c : RAMCfg numRegs) : Prop :=
  SegSt w fp hp 0 m0 q0 (fun i => (fl bs).getD i false) (9 * bs.length) c

theorem outSt_goto {fp hp : Nat} {m0 : Nat → Nat} {q0 : Nat} {bs : List (BitVec 8)}
    (c : RAMCfg numRegs) (pc' : Nat) (h : OutSt w fp hp m0 q0 bs c) :
    OutSt w fp hp m0 q0 bs (goto c pc') := by
  simpa [OutSt, SegSt] using h

theorem segSt_congr {fp hp L : Nat} {m0 : Nat → Nat} {q0 : Nat} {c1 c2 : Nat → Bool} {P : Nat}
    {c : RAMCfg numRegs} (h : SegSt w fp hp L m0 q0 c1 P c)
    (heq : ∀ i, i < P → c1 i = c2 i) : SegSt w fp hp L m0 q0 c2 P c := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, fun i hi => by rw [h11 i hi, heq i hi], h12⟩

private abbrev outCoreRegs : List (Fin numRegs) := [regFp, regHp, xW, xMask, xB, xD, xP]

private theorem outSt_csym {fp hp q0 : Nat} {m0 : Nat → Nat} {regs : SymRegs numRegs}
    {bs : List (BitVec 8)} {c c1 : RAMCfg numRegs} (h : OutSt w fp hp m0 q0 bs c)
    (hq : c1.queries = c.queries) (hr : c1.data.regs = SymRegs.eval regs c.data)
    (hm : c1.data.mem = c.data.mem)
    (hk : outCoreRegs.all (fun r => !SymRegs.hasReg regs r) = true := by rfl) :
    OutSt w fp hp m0 q0 bs c1 := by
  have kr (r : Fin numRegs) (hm' : r ∈ outCoreRegs := by decide) :
      c1.data.regs r = c.data.regs r :=
    csym_reg_keep hr r (by simpa using List.all_eq_true.mp hk r hm')
  obtain ⟨h0, hF, hH, hW, hMk, hB, hD, hP, hlow, hhd, hcp, hinv⟩ := h
  exact ⟨hq.trans h0, (kr regFp).trans hF, (kr regHp).trans hH, (kr xW).trans hW,
    (kr xMask).trans hMk, (kr xB).trans hB, (kr xD).trans hD, (kr xP).trans hP,
    hm ▸ hlow, hm ▸ hhd, hm ▸ hcp, hm ▸ hinv⟩

theorem openOut_detTB (o : Nat) (hb : BlockAt p o (openOut w))
    (fp hp B : Nat) (m0 : Nat → Nat) (q0 f0 : Nat) (hw : 64 ≤ w)
    (hfh : Fits w (hp + 1)) (hB : hp + 1 < B) :
    DetTB (spec := spec) w M p o 14 (ProPre fp hp m0 q0 f0)
      (fun _ c' => OutSt w fp hp m0 q0 [] c') 14 (fun _ => B) :=
  detTAt_intro fun c ⟨hq, hF, hH, hm, hFf⟩ => by
    pm_csym_step_ns 1 hb.left [] [] => c1 hq1 hr1 hm1
    exact detTAt_step_detBT4_end
      (setupCode_detBT4 (spec := spec) (M := M) (N := max w 9) hb.right fp hp 0 (c.data.regs xA)
        (c.data.regs xS) (c.data.regs xE) f0 B m0 q0
        (fun i => (fl ([] : List (BitVec 8))).getD i false) (by pm_omega) hfh hB le_rfl)
      ⟨hq1.trans hq, (csym_reg_keep hr1 regFp).trans hF, (csym_reg_keep hr1 regHp).trans hH,
       hm1.trans hm, by csym_reg hr1 [], csym_reg_keep hr1 xA, csym_reg_keep hr1 xS,
       csym_reg_keep hr1 xE, (csym_reg_keep hr1 xF).trans hFf⟩
      le_rfl (fun _ h => h.1) rfl (setupCode_length w) le_rfl

private def walkSeq : List Bool → List (RAMInstr numRegs)
  | [] => []
  | false :: ds => step0 ++ walkSeq ds
  | true :: ds => step1 ++ walkSeq ds
private def walkEval (m0 : Nat → Nat) : List Bool → Nat → Nat
  | [], x => x
  | false :: ds, x => walkEval m0 ds (m0 x)
  | true :: ds, x => walkEval m0 ds (m0 (x + 1))
private def WalkOk (m0 : Nat → Nat) (hp : Nat) : List Bool → Nat → Prop
  | [], _ => True
  | false :: ds, x => x < hp ∧ WalkOk m0 hp ds (m0 x)
  | true :: ds, x => x + 1 < hp ∧ WalkOk m0 hp ds (m0 (x + 1))

private theorem dt_walkSeq : ∀ (ds : List Bool) {o o1 lW L T B fp hp ptr q0 : Nat}
    {m0 : Nat → Nat} {bs : List (BitVec 8)} {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (_hb : BlockAt p o1 (walkSeq ds)) (_hlW : (walkSeq ds).length = lW)
    (_hc : OutSt w fp hp m0 q0 bs c) (_hu1 : c.data.regs u1 = ptr) (_hw : 64 ≤ w)
    (_hfp : Fits w hp) (_hB : hp ≤ B) (_hok : WalkOk m0 hp ds ptr)
    (_hCont : ∀ c1, OutSt w fp hp m0 q0 bs c1 → c1.data.regs u1 = walkEval m0 ds ptr →
      DetTAt (spec := spec) w M p (o1 + lW) (L - lW) c1 Post (T - lW) B)
    (_ho : o1 = o := by pm_omega) (_hL : lW ≤ L := by pm_omega) (_hT : lW ≤ T := by pm_omega),
    DetTAt (spec := spec) w M p o L c Post T B
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlW, hc, hu1, _, _, _, _, hCont, ho, _, _ =>
      detTAt_reidx (hCont _ hc hu1) (by simp [walkSeq] at hlW; pm_omega)
        (by simp [walkSeq] at hlW; pm_omega) (by simp [walkSeq] at hlW; pm_omega)
  | false :: ds, _, o1, lW, _, _, _, _, _, _, _, _, _, _, _, hb, hlW, hc, hu1, hw, hfp, hB,
      ⟨hptr, hok⟩, hCont, ho, hL, hT => by
      obtain ⟨hb0, hbR⟩ := blkSplitAt (oB := o1 + 1) hb (by rw [step0_length])
      have hlen : (walkSeq ds).length + 1 = lW := by simp [walkSeq] at hlW; pm_omega
      pm_csym_step_ns 1 hb0 [step0] [hu1] => c1 hq1 hr1 hm1
      exact dt_walkSeq ds hbR rfl (outSt_csym hc hq1 hr1 hm1)
        (by csym_reg hr1 [hu1, hc.2.2.2.2.2.2.2.2.1 _ hptr]) hw hfp hB hok
        (fun c2 hc2 hu => detTAt_reidx (hCont c2 hc2 hu) (by pm_omega) (by pm_omega) (by pm_omega))
        rfl (by pm_omega) (by pm_omega)
  | true :: ds, _, o1, lW, _, _, _, _, _, _, _, _, _, _, _, hb, hlW, hc, hu1, hw, hfp, hB,
      ⟨hptr, hok⟩, hCont, ho, hL, hT => by
      obtain ⟨hb1, hbR⟩ := blkSplitAt (oB := o1 + 3) hb (by rw [step1_length])
      have hlen : (walkSeq ds).length + 3 = lW := by simp [walkSeq] at hlW; pm_omega
      pm_csym_step_ns 3 hb1 [step1] [hu1] => c1 hq1 hr1 hm1
      exact dt_walkSeq ds hbR rfl (outSt_csym hc hq1 hr1 hm1)
        (by csym_reg hr1 [hu1, hc.2.2.2.2.2.2.2.2.1 _ hptr]) hw hfp hB hok
        (fun c2 hc2 hu => detTAt_reidx (hCont c2 hc2 hu) (by pm_omega) (by pm_omega) (by pm_omega))
        rfl (by pm_omega) (by pm_omega)

private theorem dt_ldWalk (ds : List Bool) {dst o o1 lW L T B fp hp q0 : Nat} {m0 : Nat → Nat}
    {bs : List (BitVec 8)} {code : List (RAMInstr numRegs)} {c : RAMCfg numRegs}
    {Post : RAMCfg numRegs → Prop} (hb : BlockAt p o1 code)
    (heq : code = ldArg dst ++ walkSeq ds) (hlW : 3 + (walkSeq ds).length = lW)
    (hc : OutSt w fp hp m0 q0 bs c) (hw : 64 ≤ w) (hd1 : fp + (dst + 1) < hp) (hfp : Fits w hp)
    (hB : hp ≤ B) (hok : WalkOk m0 hp ds (m0 (fp + (dst + 1))))
    (hCont : ∀ c1, OutSt w fp hp m0 q0 bs c1 →
      c1.data.regs u1 = walkEval m0 ds (m0 (fp + (dst + 1))) →
      DetTAt (spec := spec) w M p (o1 + lW) (L - lW) c1 Post (T - lW) B)
    (ho : o1 = o := by pm_omega) (hL : lW ≤ L := by pm_omega) (hT : lW ≤ T := by pm_omega) :
    DetTAt (spec := spec) w M p o L c Post T B := by
  rw [heq] at hb; obtain ⟨hb0, hbS⟩ := blkSplitAt (oB := o1 + 3) hb rfl
  pm_csym_step_ns 3 hb0 [ldArg] [hc.2.1] => c1 hq1 hr1 hm1
  exact dt_walkSeq ds hbS rfl (outSt_csym hc hq1 hr1 hm1)
    (by csym_reg hr1 [hc.2.1, hc.2.2.2.2.2.2.2.2.1 _ hd1]) hw hfp hB hok
    (fun c2 hc2 hu => detTAt_reidx (hCont c2 hc2 hu) (by pm_omega) (by pm_omega) (by pm_omega))
    rfl (by pm_omega) (by pm_omega)

private theorem dt_mask32 {o o1 L T B fp hp ptr n q0 : Nat} {m0 : Nat → Nat} {bs : List (BitVec 8)}
    {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop} (hb : BlockAt p o1 maskLoad32)
    (hc : OutSt w fp hp m0 q0 bs c) (hu1 : c.data.regs u1 = ptr) (hw : 64 ≤ w)
    (hptr : ptr + 1 < hp) (hn : n = m0 (ptr + 1) % 2 ^ 32) (hfp : Fits w hp) (hB : hp ≤ B)
    (hCont : ∀ c1, OutSt w fp hp m0 q0 bs c1 → c1.data.regs xA = n →
      DetTAt (spec := spec) w M p (o1 + 7) (L - 7) c1 Post (T - 7) B)
    (ho : o1 = o := by pm_omega) (hL : 7 ≤ L := by pm_omega) (hT : 7 ≤ T := by pm_omega) :
    DetTAt (spec := spec) w M p o L c Post T B := by
  have hm32 : m0 (ptr + 1) &&& (2 ^ 32 - 1) = n := by rw [and_two_pow_sub_one, hn]
  have hn_lt : n < 2 ^ 32 := by rw [hn]; exact Nat.mod_lt _ (by decide)
  pm_csym_step_ns 7 hb [maskLoad32] [hu1, hc.2.2.2.2.2.2.2.2.1 _ hptr, shl_32, hm32] => c1 hq1 hr1 hm1
  exact hCont c1 (outSt_csym hc hq1 hr1 hm1)
    (by csym_reg hr1 [hu1, hc.2.2.2.2.2.2.2.2.1 _ hptr, shl_32, hm32])

private theorem dt_lenBlob {o o1 L T B fp hp ptr n q0 : Nat} {m0 : Nat → Nat}
    {bs : List (BitVec 8)} {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o1 lenBlob) (hc : OutSt w fp hp m0 q0 bs c) (hu1 : c.data.regs u1 = ptr)
    (hw : 64 ≤ w) (hptr : ptr < hp) (hLv : m0 ptr = 9 * n + 1) (hfL : Fits w (9 * n + 1)) (hB : hp ≤ B)
    (hCont : ∀ c1, OutSt w fp hp m0 q0 bs c1 → c1.data.regs xA = n →
      DetTAt (spec := spec) w M p (o1 + 5) (L - 5) c1 Post (T - 5) B)
    (ho : o1 = o := by pm_omega) (hL : 5 ≤ L := by pm_omega) (hT : 5 ≤ T := by pm_omega) :
    DetTAt (spec := spec) w M p o L c Post T B := by
  have hdiv : (9 * n + 1 - 1) / 9 = n := by pm_omega
  pm_csym_step_ns 5 hb [lenBlob] [hu1, (hc.2.2.2.2.2.2.2.2.1 _ hptr).trans hLv, hdiv] => c1 hq1 hr1 hm1
  exact hCont c1 (outSt_csym hc hq1 hr1 hm1)
    (by csym_reg hr1 [hu1, (hc.2.2.2.2.2.2.2.2.1 _ hptr).trans hLv, hdiv])

theorem wrStep9_detTB (o : Nat) (hb : BlockAt p o (wrCode ++ [.const u5 9, .bin .add xP xP u5]))
    (fp hp B : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs : List (BitVec 8)) (b : BitVec 8)
    (hw : 64 ≤ w) (hfP : Fits w (9 * (bs.length + 1)))
    (hfd : Fits w (hp + 1 + 9 * bs.length / w + 1)) (hB : hp + 1 + 9 * bs.length / w + 1 < B) :
    DetTB (spec := spec) w M p o 16
      (fun c => OutSt w fp hp m0 q0 bs c ∧ c.data.regs u3 = 1 + 2 * b.toNat)
      (fun c c' => OutSt w fp hp m0 q0 (bs ++ [b]) c' ∧
        c'.data.regs xA = c.data.regs xA ∧ c'.data.regs xS = c.data.regs xS ∧
        c'.data.regs xE = c.data.regs xE ∧ c'.data.regs u5 = 9) 16 (fun _ => B) := by
  have hw0 : 0 < w := by pm_omega
  have hg : 1 + 2 * b.toNat < 2 ^ 9 := by have := b.isLt; pm_omega
  obtain ⟨hbW, hbA⟩ := blkSplitAt (oB := o + 14) hb (by rw [wrCode_length])
  refine detTAt_intro fun c ⟨⟨hq0, hF0, hH0, hW0, hMk0, hB0, hD0, hP0, hlow0, hhd0, hcp0, hinv0⟩, hu3⟩ =>
    detTAt_step_detBT4
      (wrCode_detBT4 (spec := spec) (M := M) (N := 1) hbW (hp + 1) (9 * bs.length) (1 + 2 * b.toNat)
        B (by pm_omega) hg hfd (fits_mono hfP (by pm_omega)) hB le_rfl)
      ⟨hW0, hD0, hP0, hu3, hinv0⟩ le_rfl (fun c1 ⟨hq1, hm1, hk1⟩ => ?_) rfl (by rw [wrCode_length]; pm_omega) (by pm_omega)
  have hP1 : c1.data.regs xP = 9 * bs.length := (hk1 xP (by decide)).trans hP0
  have hzd := Nat.zero_le (9 * bs.length / w)
  have hrl : wrCode.length = 14 := wrCode_length
  refine detTAt_csym_ns_end hbA (by csym_run) (by pm_csym_safe [hP1]) (by pm_csym_touch [])
    (fun c2 hq2 hr2 hm2 => ?_) (by rw [wrCode_length]) (by rw [wrCode_length]) (by rw [wrCode_length])
  have hm : c2.data.mem = memW w c.data.mem (hp + 1) (9 * bs.length) (1 + 2 * b.toNat) := hm2.trans hm1
  refine ⟨?_, (csym_reg_keep hr2 xA).trans (hk1 xA (by decide)),
    (csym_reg_keep hr2 xS).trans (hk1 xS (by decide)),
    (csym_reg_keep hr2 xE).trans (hk1 xE (by decide)), by csym_reg hr2 []⟩
  show SegSt w fp hp 0 m0 q0 (fun i => (fl (bs ++ [b])).getD i false) (9 * (bs ++ [b]).length) c2
  rw [List.length_append, List.length_singleton]
  refine ⟨hq2.trans (hq1.trans hq0),
    (csym_reg_keep hr2 regFp).trans ((hk1 regFp (by decide)).trans hF0),
    (csym_reg_keep hr2 regHp).trans ((hk1 regHp (by decide)).trans hH0),
    (csym_reg_keep hr2 xW).trans ((hk1 xW (by decide)).trans hW0),
    (csym_reg_keep hr2 xMask).trans ((hk1 xMask (by decide)).trans hMk0),
    (csym_reg_keep hr2 xB).trans ((hk1 xB (by decide)).trans hB0),
    (csym_reg_keep hr2 xD).trans ((hk1 xD (by decide)).trans hD0),
    by csym_reg hr2 [hP1]; pm_omega,
    fun x hx => by
      rw [hm, memW_other (w := w) _ (hp + 1) (9 * bs.length) _ x (by pm_omega) (by pm_omega)]
      exact hlow0 x hx,
    by rw [hm, memW_other (w := w) _ (hp + 1) (9 * bs.length) _ hp (by pm_omega) (by pm_omega)]; exact hhd0,
    fun i hi => by
      dsimp only; rw [hm, fl_append, fl_cons, fl_nil, List.append_nil]
      by_cases hiP : i < 9 * bs.length
      · rw [sb_memW_lt hw0 _ _ _ _ _ hiP, gD_app_l (by rw [fl_length]; exact hiP)]; exact hcp0 i hiP
      · obtain ⟨t, rfl⟩ : ∃ t, i = 9 * bs.length + t := ⟨i - 9 * bs.length, by pm_omega⟩
        have hc := cons_lit b [] t (by pm_omega)
        rw [encode_eq_fl, fl_cons, fl_nil, List.append_nil,
          gD_app_l (by rw [List.length_cons, enc8_length]; pm_omega)] at hc
        rw [sb_memW_field hw0 _ _ _ _ _ (by pm_omega) hinv0, gD_app_r (by rw [fl_length]; pm_omega),
          fl_length, show 9 * bs.length + t - 9 * bs.length = t by pm_omega]; exact hc,
    by rw [hm, show 9 * (bs.length + 1) = 9 * bs.length + 9 by pm_omega]
       exact memW_inv hw0 _ (hp + 1) (9 * bs.length) (1 + 2 * b.toNat) 9 (by pm_omega) hg hinv0⟩

theorem emit1_detTB (b : BitVec 8) (o : Nat) (hb : BlockAt p o (emit1 b))
    (fp hp B : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs : List (BitVec 8))
    (hw : 64 ≤ w) (hfP : Fits w (9 * (bs.length + 1)))
    (hfd : Fits w (hp + 1 + 9 * bs.length / w + 1)) (hB : hp + 1 + 9 * bs.length / w + 1 < B) :
    DetTB (spec := spec) w M p o 24 (OutSt w fp hp m0 q0 bs)
      (fun c c' => OutSt w fp hp m0 q0 (bs ++ [b]) c' ∧ c'.data.regs xA = c.data.regs xA)
      24 (fun _ => B) := by
  obtain ⟨hb1, hb2⟩ := blkSplitAt (oB := o + 8) (by simpa [emit1, List.append_assoc] using hb :
    BlockAt p o (emit1Pre b ++ (wrCode ++ [.const u5 9, .bin .add xP xP u5]))) rfl
  have hblt := b.isLt
  have hb_eq : (b.toNat % 64 + ((b.toNat / 64) <<< 6)) +
      (b.toNat % 64 + ((b.toNat / 64) <<< 6)) + 1 = 1 + 2 * b.toNat := by
    rw [Nat.shiftLeft_eq]; pm_omega
  refine detTAt_intro fun c hc => ?_
  pm_csym_step_ns 8 hb1 [emit1Pre] [Nat.shiftLeft_eq] => c1 hq1 hr1 hm1
  exact sTBe (wrStep9_detTB (spec := spec) (M := M) (o + 8) hb2 fp hp B m0 q0 bs b hw hfP hfd hB)
    ⟨outSt_csym hc hq1 hr1 hm1, by csym_reg hr1 [hb_eq]⟩
    (fun _ ⟨ho, hxA, _⟩ => ⟨ho, hxA.trans (csym_reg_keep hr1 xA)⟩)

private def emitSeq : List (BitVec 8) → List (RAMInstr numRegs)
  | [] => []
  | b :: bs => emit1 b ++ emitSeq bs

private theorem emitSeq_length (ks : List (BitVec 8)) : (emitSeq ks).length = 24 * ks.length := by
  induction ks with | nil => rfl | cons _ _ ih => simp [emitSeq, ih]; pm_omega

private theorem dt_emitSeq : ∀ (ks : List (BitVec 8)) {o o1 L T B fp hp q0 : Nat}
    {m0 : Nat → Nat} {bs : List (BitVec 8)} {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (_hb : BlockAt p o1 (emitSeq ks)) (_hc : OutSt w fp hp m0 q0 bs c) (_hw : 64 ≤ w)
    (_hfP : Fits w (9 * (bs.length + ks.length)))
    (_hfd : Fits w (hp + 1 + 9 * (bs.length + ks.length) / w + 1))
    (_hB : hp + 1 + 9 * (bs.length + ks.length) / w + 1 < B)
    (_hCont : ∀ c1, OutSt w fp hp m0 q0 (bs ++ ks) c1 →
      DetTAt (spec := spec) w M p (o1 + 24 * ks.length) (L - 24 * ks.length) c1 Post (T - 24 * ks.length) B)
    (_ho : o1 = o := by pm_omega) (_hL : 24 * ks.length ≤ L := by pm_omega) (_hT : 24 * ks.length ≤ T := by pm_omega),
    DetTAt (spec := spec) w M p o L c Post T B
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, hc, _, _, _, _, hCont, ho, _, _ =>
      detTAt_reidx (hCont _ (by simpa using hc)) (by simp; pm_omega) (by simp) (by simp)
  | b :: ks, _, o1, _, _, B, fp, hp, q0, m0, bs, _, _, hb, hc, hw, hfP, hfd, hB, hCont, ho, hL, hT => by
      obtain ⟨hb1, hbR⟩ := blkSplitAt (oB := o1 + 24) hb (by rw [emit1_length])
      have hd0 : 9 * bs.length / w ≤ 9 * (bs.length + (b :: ks).length) / w :=
        Nat.div_le_div_right (by simp)
      exact sTB (emit1_detTB (spec := spec) (M := M) b o1 hb1 fp hp B m0 q0 bs hw
          (fits_mono hfP (by simp)) (fits_mono hfd (by pm_omega)) (by pm_omega)) hc
        (fun c1 ⟨hc1, _⟩ => dt_emitSeq ks hbR hc1 hw
          (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hfP)
          (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hfd)
          (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hB)
          (fun c2 hc2 => detTAt_reidx (hCont c2 (by simpa [List.append_assoc] using hc2))
            (by simp; pm_omega) (by simp; pm_omega) (by simp; pm_omega))
          rfl (by simp at hL ⊢; pm_omega) (by simp at hT ⊢; pm_omega))
        ho (by simp at hL; pm_omega) (by simp at hT; pm_omega)

theorem emitVar_detTB (oV : Nat) (hb : BlockAt p oV (emitVar oV))
    (fp hp n B : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs vs : List (BitVec 8))
    (hw : 64 ≤ w) (hfn : Fits w n) (hN1 : 1 ≤ vs.length)
    (hv_bytes : ∀ j (hj : j < vs.length), (vs[j]'hj).toNat = vbyte n j)
    (hv_last : n / 128 ^ (vs.length - 1) < 128)
    (hv_cont : ∀ i, i + 1 < vs.length → 128 ≤ n / 128 ^ i)
    (hfP : Fits w (9 * (bs.length + vs.length)))
    (hfd : Fits w (hp + 1 + 9 * (bs.length + vs.length) / w + 1))
    (hB : hp + 1 + 9 * (bs.length + vs.length) / w + 1 < B) :
    DetTB (spec := spec) w M p oV 32 (fun c => OutSt w fp hp m0 q0 bs c ∧ c.data.regs xA = n)
      (fun _ c' => OutSt w fp hp m0 q0 (bs ++ vs) c') (30 * vs.length + 3) (fun _ => B) := by
  obtain ⟨hbI, hbL⟩ := blkSplitAt (oB := oV + 2) hb rfl
  obtain ⟨hbr, hbody, hj⟩ := loopParts 28 hbL
  obtain ⟨hb1, hb23⟩ := blkSplitAt (oB := oV + 2 + 1 + 11)
    (by simpa [varBody, varAdv, List.append_assoc] using hbody :
      BlockAt p (oV + 2 + 1) (varCalc ++ ((wrCode ++ [.const u5 9, .bin .add xP xP u5]) ++ [.copy xS xA]))) rfl
  obtain ⟨hb2, hb3⟩ := blkSplitAt (oB := oV + 2 + 1 + 27) hb23 rfl
  have hLoop : ∀ k (hk : k ≤ vs.length) (c : RAMCfg numRegs),
      OutSt w fp hp m0 q0 (bs ++ vs.take (vs.length - k)) c →
      c.data.regs xA = n / 128 ^ (vs.length - k) → c.data.regs xE = 0 →
      (c.data.regs xS = 0 ↔ k = 0) →
      DetTAt (spec := spec) w M p (oV + 2) 30 c (OutSt w fp hp m0 q0 (bs ++ vs)) (30 * k + 1) B := by
    intro k; induction k with
    | zero =>
      intro _ c hout _ hE hS
      exact detTAt_loop_done (lb := 28) (cnd := .eq xS xE) hbr (by simp [condHolds, hE, hS.mpr rfl])
        (by simpa [List.take_length] using outSt_goto c _ hout) rfl (by pm_omega)
    | succ k ih =>
      intro hk c hout hA hE hS
      let d := vs.length - (k + 1); have hd_lt : d < vs.length := by pm_omega
      have hd1 : d + 1 = vs.length - k := by pm_omega
      let b : BitVec 8 := vs[d]'hd_lt
      have hcur_len : (bs ++ vs.take d).length = bs.length + d := by
        rw [List.length_append, List.length_take, Nat.min_eq_left (by pm_omega)]
      have htk_succ : bs ++ vs.take (vs.length - k) = (bs ++ vs.take d) ++ [b] := by
        rw [← hd1, List.take_add_one, List.getElem?_eq_getElem hd_lt, Option.toList_some,
          List.append_assoc]
      have hd_div : 9 * (bs ++ vs.take d).length / w ≤ 9 * (bs.length + vs.length) / w :=
        Nat.div_le_div_right (by rw [hcur_len]; pm_omega)
      have hvb_eq : (n / 128 ^ d % 128 + (1 - (1 - n / 128 ^ d / 128)) * 128) +
          (n / 128 ^ d % 128 + (1 - (1 - n / 128 ^ d / 128)) * 128) + 1 = 1 + 2 * b.toNat := by
        rw [hv_bytes d hd_lt]; unfold vbyte; rw [div_pow_succ]; pm_omega
      have hzero_iff : n / 128 ^ (d + 1) = 0 ↔ k = 0 := by
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · simp only [iff_true]; rw [div_pow_succ]; exact Nat.div_eq_of_lt hv_last
        · simp only [show k ≠ 0 by pm_omega, iff_false]
          have := hv_cont d (by pm_omega); rw [div_pow_succ]; pm_omega
      have hdiv_fit : Fits w (n / 128 ^ d / 128) :=
        fits_mono hfn (le_trans (Nat.div_le_self _ _) (Nat.div_le_self _ _))
      have hmod_lt : n / 128 ^ d % 128 < 128 := Nat.mod_lt _ (by decide)
      refine detTAt_loop_step (lb := 28) (tB := 28) (cnd := .eq xS xE) hbr hj
        (by have hne : c.data.regs xS ≠ 0 := fun h0 => by have := hS.mp h0; pm_omega
            simp [condHolds, hne, hE]) ?_ rfl (by pm_omega)
      pm_csym_step_ns 11 hb1 [varCalc] [hA] => c1 hq1 hr1 hm1
      refine sTB (wrStep9_detTB (spec := spec) (M := M) (oV + 2 + 1 + 11) hb2 fp hp B m0 q0
          (bs ++ vs.take d) b hw (by rw [hcur_len]; exact fits_mono hfP (by pm_omega))
          (fits_mono hfd (by pm_omega)) (by pm_omega))
        ⟨outSt_csym (outSt_goto c _ hout) hq1 hr1 hm1, by csym_reg hr1 [hA]; simpa only [d] using hvb_eq⟩
        (fun c2 ⟨ho2, hA2, _, hE2, _⟩ => ?_)
      have hA2' : c2.data.regs xA = n / 128 ^ (d + 1) :=
        hA2.trans (by csym_reg hr1 [hA]; rw [div_pow_succ])
      have hE2' : c2.data.regs xE = 0 := hE2.trans ((csym_reg_keep hr1 xE).trans hE)
      pm_csym_end_ns hb3 [] [] => c3 hq3 hr3 hm3
      have hS3 : c3.data.regs xS = n / 128 ^ (d + 1) := by csym_reg hr3 [hA2']
      exact detTAt_reidx (ih (by pm_omega) _
        (outSt_goto _ _ (htk_succ.symm ▸ outSt_csym ho2 hq3 hr3 hm3))
        ((csym_reg_keep hr3 xA).trans (hd1 ▸ hA2')) ((csym_reg_keep hr3 xE).trans hE2')
        (by change c3.data.regs xS = 0 ↔ k = 0; rw [hS3]; exact hzero_iff)) rfl rfl (by pm_omega)
  refine detTAt_intro fun c ⟨hout, hA⟩ => ?_
  pm_csym_step_ns 2 hbI [] [] => c0 hq0 hr0 hm0
  have hS0 : c0.data.regs xS = 1 := by csym_reg hr0 []
  exact detTAt_reidx (hLoop vs.length le_rfl c0 (by simpa using outSt_csym hout hq0 hr0 hm0)
    (by simp only [Nat.sub_self, pow_zero, Nat.div_one]; exact (csym_reg_keep hr0 xA).trans hA)
    (by csym_reg hr0 []) (by rw [hS0]; simp [show vs.length ≠ 0 by pm_omega]))
    (by pm_omega) (by pm_omega) (by pm_omega)

private theorem segSt_append_take {fp hp hb0 pSrc n : Nat} {m0 : Nat → Nat} {q0 : Nat}
    {bs src : List (BitVec 8)} {c : RAMCfg numRegs} (hw0 : 0 < w)
    (hblob : BlobAt w m0 hb0 hp pSrc (BitCodec.encode src)) (hn : n ≤ src.length)
    (hseg : SegSt w fp hp 0 m0 q0
      (fun i => if i < 9 * bs.length then (fl bs).getD i false
        else sb w m0 (pSrc + 1) (0 + (i - 9 * bs.length)))
      (9 * bs.length + 9 * n) c) : OutSt w fp hp m0 q0 (bs ++ src.take n) c := by
  have htk : (src.take n).length = n := by rw [List.length_take]; pm_omega
  rw [show 9 * bs.length + 9 * n = 9 * (bs ++ src.take n).length by rw [List.length_append, htk]; pm_omega] at hseg
  refine segSt_congr (c2 := fun i => (fl (bs ++ src.take n)).getD i false) hseg fun i hi => ?_
  rw [List.length_append, htk] at hi; rw [fl_append]; split
  · rw [gD_app_l (by rw [fl_length]; pm_omega)]
  · rw [Nat.zero_add, sb_blob_fl hw0 hblob (i - 9 * bs.length) (by pm_omega),
      gD_app_r (by rw [fl_length]; pm_omega), fl_length, fl_take, gD_take (by pm_omega)]

theorem copyAll_detTB (oC : Nat) (hb : BlockAt p oC (copyAll oC))
    (fp hp hb0 pSrc B : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs src : List (BitVec 8))
    (hw : 64 ≤ w) (hblob : BlobAt w m0 hb0 hp pSrc (BitCodec.encode src))
    (hfS : Fits w (9 * src.length + 1)) (hfP : Fits w (9 * (bs.length + src.length)))
    (hfd : Fits w (hp + 1 + 9 * (bs.length + src.length) / w + 1))
    (hB : hp + 1 + 9 * (bs.length + src.length) / w + 1 < B) :
    DetTB (spec := spec) w M p oC 44 (fun c => OutSt w fp hp m0 q0 bs c ∧ c.data.regs u1 = pSrc)
      (fun _ c' => OutSt w fp hp m0 q0 (bs ++ src) c') (38 * src.length + 7) (fun _ => B) := by
  have hw0 : 0 < w := by pm_omega
  obtain ⟨hLv, _, hsh⟩ := blob_facts hw0 hblob
  have hzS := Nat.zero_le (9 * src.length / w)
  have hzD := Nat.zero_le (9 * (bs.length + src.length) / w)
  have hfp : Fits w hp := fits_mono hfd (by pm_omega)
  obtain ⟨hbP, hbL⟩ := blkSplitAt (oB := oC + 6) hb (by rw [prepAll_length])
  refine detTAt_intro fun c ⟨hc, hu1⟩ => ?_
  have hmLv : c.data.mem pSrc = 9 * src.length + 1 := (hc.2.2.2.2.2.2.2.2.1 _ (by pm_omega)).trans hLv
  pm_csym_step_ns 6 hbP [prepAll] [hu1, hmLv] => c1 hq1 hr1 hm1
  exact detTAt_step_detBT4Ex_end
    (seg_loop_detBT4 (spec := spec) (M := M) (Nbound := oC + 6 + 38) hbL fp hp 0 B m0 q0
      (fun i => (fl bs).getD i false) (9 * bs.length) (pSrc + 1) 0 src.length 0 (by pm_omega)
      (by rw [Nat.zero_add]; exact fits_mono hfS (by pm_omega))
      (by rw [Nat.zero_add]; exact fits_mono hfp (by pm_omega))
      (by rwa [show 9 * bs.length + 9 * src.length = 9 * (bs.length + src.length) by pm_omega])
      (by rwa [show 9 * bs.length + 9 * src.length = 9 * (bs.length + src.length) by pm_omega])
      (fun i hi => by have : i / w ≤ 9 * src.length / w := Nat.div_le_div_right (by pm_omega); pm_omega)
      (by rwa [show 9 * bs.length + 9 * src.length = 9 * (bs.length + src.length) by pm_omega]) le_rfl)
    ⟨outSt_csym hc hq1 hr1 hm1, by csym_reg hr1 [hu1], by csym_reg hr1 [],
     by csym_reg hr1 [hu1, hmLv]; pm_omega, by csym_reg hr1 []⟩ le_rfl
    (fun _ ⟨hseg, _⟩ => by simpa [List.take_length] using segSt_append_take hw0 hblob le_rfl hseg)
    rfl (copyLoop_length (oC + 6)) (by pm_omega)

private theorem copyPad_detTB (k1 k2 oC : Nat) (hb : BlockAt p oC (copyPad k1 k2 oC))
    (fp hp hb0 pSrc B : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs src : List (BitVec 8))
    (hw : 64 ≤ w) (hk1 : k1 < 64) (hk2 : k2 < 64)
    (hblob : BlobAt w m0 hb0 hp pSrc (BitCodec.encode src))
    (hfS : Fits w (9 * src.length + 1)) (hfP : Fits w (9 * (bs.length + k1 * k2)))
    (hfd : Fits w (hp + 1 + 9 * (bs.length + k1 * k2) / w + 1))
    (hB : hp + 1 + 9 * (bs.length + k1 * k2) / w + 1 < B) :
    let K := k1 * k2
    DetTB (spec := spec) w M p oC 78 (fun c => OutSt w fp hp m0 q0 bs c ∧ c.data.regs u1 = pSrc)
      (fun _ c' => OutSt w fp hp m0 q0
        (bs ++ (src.take K ++ List.replicate (K - src.length) 0#8)) c')
      (38 * K + 22) (fun _ => B) := by
  intro K
  have hK_lt : 9 * K < 2 ^ 64 := by have := Nat.mul_lt_mul'' hk1 hk2; dsimp only [K]; pm_omega
  have hw0 : 0 < w := by pm_omega
  obtain ⟨hLv, _, hsh⟩ := blob_facts hw0 hblob
  have hzS := Nat.zero_le (9 * src.length / w)
  have hzD := Nat.zero_le (9 * (bs.length + k1 * k2) / w)
  have hfp : Fits w hp := fits_mono hfd (by pm_omega)
  let n₁ := K - (K - src.length); let pad := K - n₁; let bs1 := bs ++ src.take K
  have hpad_eq : pad = K - src.length := by pm_omega
  have htk_len : (src.take K).length = n₁ := by rw [List.length_take]; dsimp only [n₁]; pm_omega
  have hcur_len : bs1.length + pad = bs.length + K := by rw [List.length_append, htk_len]; pm_omega
  have hd_n1 : 9 * (bs.length + n₁) / w ≤ 9 * (bs.length + k1 * k2) / w :=
    Nat.div_le_div_right (by pm_omega)
  obtain ⟨hbPLZ, hbZL⟩ := blkSplitAt (oB := oC + 58) (hb : BlockAt p oC _)
    (by simp [prepClamp_length, copyLoop_length, prepZero_length])
  obtain ⟨hbPL, hbZ0⟩ := blkSplitAt (oB := oC + 52) hbPLZ (by simp [prepClamp_length, copyLoop_length])
  obtain ⟨hbP, hbL⟩ := blkSplitAt (oB := oC + 14) hbPL (by simp [prepClamp_length])
  obtain ⟨hbr, hbody, hj⟩ := loopParts 18 hbZL
  obtain ⟨hb1, hb23⟩ := blkSplitAt (oB := oC + 60)
    (by simpa [zeroBody, stepCode, List.append_assoc] using hbody :
      BlockAt p (oC + 58 + 1)
        ([RAMInstr.const u3 1] ++ ((wrCode ++ [.const u5 9, .bin .add xP xP u5]) ++ [.bin .add xS xS u5])))
    (by simp)
  obtain ⟨hb2, hb3⟩ := blkSplitAt (oB := oC + 76) hb23 (by simp)
  have hZLoop : ∀ k (hk : k ≤ pad) (c : RAMCfg numRegs),
      OutSt w fp hp m0 q0 (bs1 ++ List.replicate (pad - k) 0#8) c →
      c.data.regs xS = 9 * n₁ + 9 * (pad - k) → c.data.regs xE = 9 * n₁ + 9 * pad →
      DetTAt (spec := spec) w M p (oC + 58) 20 c
        (OutSt w fp hp m0 q0 (bs ++ (src.take K ++ List.replicate (K - src.length) 0#8)))
        (20 * k + 1) B := by
    intro k; induction k with
    | zero =>
      intro _ c hout hS hE
      exact detTAt_loop_done (lb := 18) (cnd := .eq xS xE) hbr (by simp [condHolds, hS, hE])
        (by simpa [bs1, List.append_assoc, hpad_eq] using outSt_goto c _ hout) rfl (by pm_omega)
    | succ k ih =>
      intro hk c hout hS hE; let d := pad - (k + 1)
      have hrep_len : (bs1 ++ List.replicate d 0#8).length = bs1.length + d := by
        rw [List.length_append, List.length_replicate]
      have hrep_succ : bs1 ++ List.replicate (pad - k) 0#8 = (bs1 ++ List.replicate d 0#8) ++ [0#8] := by
        simp only [bs1, show pad - k = d + 1 by pm_omega, List.replicate_succ', List.append_assoc]
      have hd_div : 9 * (bs1 ++ List.replicate d 0#8).length / w ≤ 9 * (bs.length + k1 * k2) / w :=
        Nat.div_le_div_right (by rw [hrep_len]; pm_omega)
      refine detTAt_loop_step (lb := 18) (tB := 18) (cnd := .eq xS xE) hbr hj
        (by have hne : c.data.regs xS ≠ c.data.regs xE := by rw [hS, hE]; pm_omega
            simp [condHolds, hne]) ?_ rfl (by pm_omega)
      pm_csym_step_ns 1 hb1 [] [] => c1 hq1 hr1 hm1
      refine sTB (wrStep9_detTB (spec := spec) (M := M) (oC + 60) hb2 fp hp B m0 q0
          (bs1 ++ List.replicate d 0#8) 0#8 hw
          (by rw [hrep_len]; exact fits_mono hfP (by pm_omega)) (fits_mono hfd (by pm_omega)) (by pm_omega))
        ⟨outSt_csym (outSt_goto c _ hout) hq1 hr1 hm1, by csym_reg hr1 []⟩
        (fun c2 ⟨ho2, _, hS2, hE2, hu5⟩ => ?_)
      have hS2' : c2.data.regs xS = 9 * n₁ + 9 * d := hS2.trans ((csym_reg_keep hr1 xS).trans hS)
      have hE2' : c2.data.regs xE = 9 * n₁ + 9 * pad := hE2.trans ((csym_reg_keep hr1 xE).trans hE)
      pm_csym_end_ns hb3 [] [hS2', hu5] => c3 hq3 hr3 hm3
      exact detTAt_reidx (ih (by pm_omega) _
        (outSt_goto _ _ (hrep_succ.symm ▸ outSt_csym ho2 hq3 hr3 hm3))
        (by csym_reg hr3 [hS2', hu5]; pm_omega) ((csym_reg_keep hr3 xE).trans hE2')) rfl rfl (by pm_omega)
  have hdiv9 : (9 * src.length + 1 - 1) / 9 = src.length := by pm_omega
  refine detTAt_intro fun c ⟨hc, hu1⟩ => ?_
  have hmLv : c.data.mem pSrc = 9 * src.length + 1 := (hc.2.2.2.2.2.2.2.2.1 _ (by pm_omega)).trans hLv
  pm_csym_step_ns 14 hbP [prepClamp] [hu1, hmLv, hdiv9] => c1 hq1 hr1 hm1
  refine detTAt_step_detBT4Ex
    (seg_loop_detBT4 (spec := spec) (M := M) (Nbound := oC + 14 + 38) hbL fp hp 0 B m0 q0
      (fun i => (fl bs).getD i false) (9 * bs.length) (pSrc + 1) 0 n₁ (9 * n₁) (by pm_omega)
      (by rw [Nat.zero_add]; exact fits_64 hw (by dsimp only [n₁, K]; pm_omega))
      (by rw [Nat.zero_add]
          have : 9 * n₁ / w ≤ 9 * src.length / w := Nat.div_le_div_right (by pm_omega)
          exact fits_mono hfp (by pm_omega))
      (fits_mono hfP (by dsimp only [n₁, K]; pm_omega))
      (by rw [show 9 * bs.length + 9 * n₁ = 9 * (bs.length + n₁) by pm_omega]; exact fits_mono hfd (by pm_omega))
      (fun i hi => by have : i / w ≤ 9 * src.length / w := Nat.div_le_div_right (by pm_omega); pm_omega)
      (by rw [show 9 * bs.length + 9 * n₁ = 9 * (bs.length + n₁) by pm_omega]; pm_omega) le_rfl)
    ⟨outSt_csym hc hq1 hr1 hm1, by csym_reg hr1 [hu1], by csym_reg hr1 [],
     by csym_reg hr1 [hu1, hmLv, hdiv9]; dsimp only [n₁, K]; pm_omega,
     by csym_reg hr1 [hu1, hmLv, hdiv9]; dsimp only [n₁, K]; pm_omega⟩ le_rfl
    (fun c2 ⟨hseg, hFf⟩ => ?_) rfl (by rw [copyLoop_length]; pm_omega) (by pm_omega)
  have hOut1 : OutSt w fp hp m0 q0 bs1 c2 := by
    have htk_eq : src.take n₁ = src.take K := by
      by_cases hle : src.length ≤ K
      · rw [show n₁ = src.length by pm_omega, List.take_length, List.take_of_length_le hle]
      · rw [show n₁ = K by pm_omega]
    dsimp only [bs1]; rw [← htk_eq]; exact segSt_append_take hw0 hblob (by pm_omega) hseg
  have hcl : (copyLoop (oC + 14)).length = 38 := copyLoop_length _
  pm_csym_step_ns 6 hbZ0 [prepZero] [] => c3 hq3 hr3 hm3
  exact detTAt_reidx (hZLoop pad le_rfl c3 (by simpa using outSt_csym hOut1 hq3 hr3 hm3)
    (by csym_reg hr3 [hFf]; pm_omega) (by csym_reg hr3 []; dsimp only [pad, n₁, K]; pm_omega))
    (by pm_omega) (by pm_omega) (by pm_omega)

theorem closeClamp_detTB (C dst o : Nat) (hb : BlockAt p o (closeClamp C dst))
    (fp hp hb0 B : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs : List (BitVec 8))
    (hw : 64 ≤ w) (hdst : fp + dst < hb0) (hhb : hb0 ≤ hp) (hfC : Fits w C)
    (hfL : Fits w (9 * bs.length + 1)) (hfh : Fits w (hp + 9 * bs.length / w + 2))
    (hB : hp + 1 + 9 * bs.length / w < B) :
    DetTB (spec := spec) w M p o 27 (OutSt w fp hp m0 q0 bs)
      (fun _ c' => TailPost w fp hp hb0 dst m0 q0 (9 * (bs.take C).length + 1)
        (BitCodec.encode (bs.take C)) c') 27 (fun _ => B) := by
  have hw0 : 0 < w := by pm_omega
  let n' := C - (C - bs.length); let P' := 9 * n'; let L' := P' + 1
  have htk_len : (bs.take C).length = n' := by rw [List.length_take]; dsimp only [n']; pm_omega
  have hdiv_le : P' / w ≤ 9 * bs.length / w := Nat.div_le_div_right (by dsimp only [P', n']; pm_omega)
  have hzP := Nat.zero_le (P' / w); have hzB := Nat.zero_le (9 * bs.length / w)
  have hfp : Fits w (fp + dst) := fits_mono hfh (by pm_omega)
  have hpdiv9 : (9 * bs.length) / 9 = bs.length := by pm_omega
  have hmul9 : (C - (C - bs.length)) * 9 = P' := by dsimp only [P', n']; pm_omega
  have hshl : 1 <<< (P' % w) = 2 ^ (P' % w) := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hfP' : Fits w L' := fits_mono hfL (by dsimp only [L', P', n']; pm_omega)
  have hfMod : Fits w (P' % w) := lt_trans (Nat.mod_lt P' hw0) Nat.lt_two_pow_self
  have hfSh : Fits w (2 ^ (P' % w)) := hshl ▸ shift_one_lt (Nat.mod_lt P' hw0)
  have hfAnd : ∀ v, Fits w (v &&& (2 ^ (P' % w) - 1)) :=
    fun _ => and_two_pow_sub_one_lt (le_of_lt (Nat.mod_lt P' hw0))
  obtain ⟨hbC, hbF⟩ := blkSplitAt (oB := o + 17) hb (by rw [clampClear_length])
  rw [htk_len]
  refine detTAt_intro fun c ⟨hq, hF, hH, hW, _, _, hD, hP, hlow, _, hbits, _⟩ => ?_
  dsimp only at hbits
  refine detTAt_csym 17 hbC (by dsimp only [clampClear]; csym_run)
    (by
      csym_eval [hW, hD, hP, hpdiv9, hmul9, hshl, hfAnd]
      repeat' with_reducible refine And.intro ?_ ?_
      all_goals first
        | exact True.intro | exact hfMod | exact hfP' | exact hfSh | exact hfAnd _
        | exact fits_mono hfSh (Nat.sub_le _ _)
        | (apply fits_64 hw; decide)
        | (apply fits_mono hfh; pm_omega)
        | (apply fits_mono hfC; pm_omega)
        | (apply fits_mono hfL; pm_omega))
    (by pm_csym_touch [hH, hW, hD, hP, hpdiv9, hmul9]) (fun c1 hq1 hr1 hm1 => ?_)
  have hm1' : c1.data.mem =
      Function.update (Function.update c.data.mem (hp + 1 + P' / w)
        (c.data.mem (hp + 1 + P' / w) &&& (2 ^ (P' % w) - 1))) hp L' := by
    rw [hm1]; csym_eval [hH, hW, hD, hP, hpdiv9, hmul9, hshl]; rfl
  refine detTAt_step_detBT4_end
    (finCode_detBT4 (spec := spec) (M := M) (N := max dst 2) dst hbF fp hp L' B (by pm_omega)
      (by dsimp only [L']; pm_omega) hfP' hfp
      (fits_mono hfh (by have hLP : L' - 1 = P' := rfl; rw [hLP]; pm_omega)) (by pm_omega) (by pm_omega) le_rfl)
    ⟨(csym_reg_keep hr1 regFp).trans hF, (csym_reg_keep hr1 regHp).trans hH,
     (csym_reg_keep hr1 xW).trans hW, by rw [hm1']; exact Function.update_self ..⟩ le_rfl
    (fun c' ⟨hq', hF', hH', hm'⟩ => by
      have hL_enc : (BitCodec.encode (bs.take C)).length = L' := by rw [enc_len, htk_len]
      have hinv : c1.data.mem (hp + 1 + P' / w) < 2 ^ (P' % w) := by
        rw [hm1', Function.update_of_ne (by pm_omega), Function.update_self, and_two_pow_sub_one]
        exact Nat.mod_lt _ (Nat.two_pow_pos _)
      refine ⟨hq'.trans (hq1.trans hq), hF', hH',
        fun x hx hne => by rw [hm', hm1']; pm_upd_fast; exact hlow x hx,
        by rw [hm', Function.update_self],
        ⟨by rw [hm', hm1', hL_enc]; pm_upd_fast, hhb, by rw [hL_enc], by
          rw [unpackWords_eq_iff_sb hw0]; intro i hi; have hzi := Nat.zero_le (i / w)
          have hsbm : sb w c'.data.mem (hp + 1) i = sb w c1.data.mem (hp + 1) i := by
            rw [hm']; unfold sb; rw [Function.update_of_ne (by pm_omega)]
          rw [hsbm, show (BitCodec.encode (bs.take C))[i] = (BitCodec.encode (bs.take C)).getD i false by
            simp [List.getD, List.getElem?_eq_getElem hi]]
          rw [hL_enc] at hi
          by_cases hiP : i < P'
          · rw [enc_gD_fl (bs.take C) (by rw [htk_len]; exact hiP), hm1', fl_take,
              gD_take (by dsimp only [P', n'] at hiP; pm_omega), ← hbits i (by dsimp only [P', n'] at hiP; pm_omega)]
            unfold sb; rw [Function.update_of_ne (by pm_omega)]
            by_cases hq_eq : i / w = P' / w
            · have hr_lt : i % w < P' % w := by
                have := Nat.div_add_mod i w; have := Nat.div_add_mod P' w; rw [hq_eq] at *; pm_omega
              rw [hq_eq, Function.update_self, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
                decide_eq_true hr_lt, Bool.and_true]
            · rw [Function.update_of_ne (by pm_omega)]
          · obtain rfl : i = P' := by dsimp only [L'] at hi; pm_omega
            have hlast := enc_gD_last (bs.take C); rw [htk_len] at hlast
            rw [show P' = 9 * n' from rfl, hlast]; exact testBit_false_of_lt_pow hinv le_rfl⟩⟩)
    rfl (finCode_length dst) le_rfl

end Combinators

/-! ## 3. `PreKeyLayout`, `VSpec`, and `wrapPreKey_detTB` -/

section Segments

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

abbrev ptrV (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (fp + (dst + 1))
abbrev ptrReg (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (ptrV m0 fp dst)
abbrev ptrQ (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (ptrV m0 fp dst + 1)
abbrev ptrH0 (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (ptrQ m0 fp dst)
abbrev ptrInner (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (ptrQ m0 fp dst + 1)
abbrev ptrIk (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (ptrH0 m0 fp dst)
abbrev ptrH1 (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (ptrH0 m0 fp dst + 1)
abbrev ptrEk (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (ptrH1 m0 fp dst)
abbrev ptrH2 (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (ptrH1 m0 fp dst + 1)
abbrev ptrSpk (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (ptrH2 m0 fp dst)
abbrev ptrH3 (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (ptrH2 m0 fp dst + 1)
abbrev ptrOpkOpt (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (ptrH3 m0 fp dst)
abbrev ptrH4 (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (ptrH3 m0 fp dst + 1)
abbrev ptrPqspk (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (ptrH4 m0 fp dst)
abbrev ptrKem (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (ptrH4 m0 fp dst + 1)

structure PreKeyLayout (w fp hp hb0 dst : Nat) (m0 : Nat → Nat)
    (regId spkId pqspkId : Nat) (opkId? : Option Nat) (ik ek kem inner : List (BitVec 8)) : Prop where
  hdst : fp + (dst + 1) < hb0
  hhb : hb0 ≤ hp
  hv : ptrV m0 fp dst + 2 ≤ hp
  hq : ptrQ m0 fp dst + 2 ≤ hp
  hh0 : ptrH0 m0 fp dst + 2 ≤ hp
  hh1 : ptrH1 m0 fp dst + 2 ≤ hp
  hh2 : ptrH2 m0 fp dst + 2 ≤ hp
  hh3 : ptrH3 m0 fp dst + 2 ≤ hp
  hh4 : ptrH4 m0 fp dst + 2 ≤ hp
  pReg : ptrReg m0 fp dst + 2 ≤ hp
  vReg : regId = m0 (ptrReg m0 fp dst + 1) % 2 ^ 32
  pSpk : ptrSpk m0 fp dst + 2 ≤ hp
  vSpk : spkId = m0 (ptrSpk m0 fp dst + 1) % 2 ^ 32
  pPqspk : ptrPqspk m0 fp dst + 2 ≤ hp
  vPqspk : pqspkId = m0 (ptrPqspk m0 fp dst + 1) % 2 ^ 32
  opkNone : opkId? = none → ptrOpkOpt m0 fp dst = 0
  opkSome : ∀ u, opkId? = some u →
    let cOpt := ptrOpkOpt m0 fp dst
    0 < cOpt ∧ cOpt + 1 ≤ hp ∧ m0 cOpt + 2 ≤ hp ∧ u = m0 (m0 cOpt + 1) % 2 ^ 32
  bIk : BlobAt w m0 hb0 hp (ptrIk m0 fp dst) (BitCodec.encode ik)
  fIk : Fits w (9 * ik.length + 1)
  bEk : BlobAt w m0 hb0 hp (ptrEk m0 fp dst) (BitCodec.encode ek)
  fEk : Fits w (9 * ek.length + 1)
  bKem : BlobAt w m0 hb0 hp (ptrKem m0 fp dst) (BitCodec.encode kem)
  fKem : Fits w (9 * kem.length + 1)
  bInner : BlobAt w m0 hb0 hp (ptrInner m0 fp dst) (BitCodec.encode inner)
  fInner : Fits w (9 * inner.length + 1)

structure VSpec (n : Nat) (vs : List (BitVec 8)) : Prop where
  len_pos : 1 ≤ vs.length
  bytes : ∀ j (hj : j < vs.length), (vs[j]'hj).toNat = vbyte n j
  last_lt : n / 128 ^ (vs.length - 1) < 128
  cont_ge : ∀ i, i + 1 < vs.length → 128 ≤ n / 128 ^ i

private theorem lt2 {a b : Nat} (h : a + 2 ≤ b) : a < b := by pm_omega

private theorem segPad_detTB (pfx : List (BitVec 8)) (ds : List Bool)
    {dst o lW k1 k2 lTot tTot fp hp hb0 q0 B : Nat}
    {emitC walkC : List (RAMInstr numRegs)} {bs src : List (BitVec 8)} {m0 : Nat → Nat}
    (hb : BlockAt p o (emitC ++ walkC ++ copyPad k1 k2 (o + (24 * pfx.length + lW))))
    (hEeq : emitC = emitSeq pfx) (hWeq : walkC = ldArg dst ++ walkSeq ds)
    (hlW : 3 + (walkSeq ds).length = lW) (hlT : 24 * pfx.length + lW + 78 = lTot)
    (htT : 24 * pfx.length + lW + (38 * (k1 * k2) + 22) = tTot)
    (hw : 64 ≤ w) (hd1 : fp + (dst + 1) < hp) (hfp : Fits w hp)
    (hok : WalkOk m0 hp ds (m0 (fp + (dst + 1)))) (hk1 : k1 < 64) (hk2 : k2 < 64)
    (hblob : BlobAt w m0 hb0 hp (walkEval m0 ds (m0 (fp + (dst + 1)))) (BitCodec.encode src))
    (hfS : Fits w (9 * src.length + 1)) (hfP : Fits w (9 * (bs.length + (pfx.length + k1 * k2))))
    (hfd : Fits w (hp + 1 + 9 * (bs.length + (pfx.length + k1 * k2)) / w + 1))
    (hB : hp + 1 + 9 * (bs.length + (pfx.length + k1 * k2)) / w + 1 < B) :
    DetTB (spec := spec) w M p o lTot (OutSt w fp hp m0 q0 bs)
      (fun _ c' => OutSt w fp hp m0 q0
        (bs ++ (pfx ++ (src.take (k1 * k2) ++ List.replicate (k1 * k2 - src.length) 0#8))) c')
      tTot (fun _ => B) := by
  subst hlT htT
  have hlenE : emitC.length = 24 * pfx.length := hEeq ▸ emitSeq_length pfx
  have hlenW : walkC.length = lW := by rw [hWeq, List.length_append]; exact hlW
  obtain ⟨hbEW, hbP⟩ := blkSplitAt (oB := o + (24 * pfx.length + lW)) hb (by simp [hlenE, hlenW])
  obtain ⟨hbE, hbW⟩ := blkSplitAt (oB := o + 24 * pfx.length) hbEW (by rw [hlenE])
  have hdE : 9 * (bs.length + pfx.length) / w ≤ 9 * (bs.length + (pfx.length + k1 * k2)) / w :=
    Nat.div_le_div_right (by pm_omega)
  have hzD := Nat.zero_le (9 * (bs.length + (pfx.length + k1 * k2)) / w)
  exact detTAt_intro fun c hc => dt_emitSeq pfx (hEeq ▸ hbE) hc hw (fits_mono hfP (by pm_omega))
    (fits_mono hfd (by pm_omega)) (by pm_omega)
    (fun c1 hc1 => dt_ldWalk ds hbW hWeq hlW hc1 hw hd1 hfp (by pm_omega) hok (fun c2 hc2 hu1 =>
      sTBe (copyPad_detTB (spec := spec) (M := M) k1 k2 (o + (24 * pfx.length + lW)) hbP fp hp hb0
          _ B m0 q0 (bs ++ pfx) src hw hk1 hk2 hblob hfS
          (by simpa [List.length_append, Nat.add_assoc] using hfP)
          (by simpa [List.length_append, Nat.add_assoc] using hfd)
          (by simpa [List.length_append, Nat.add_assoc] using hB))
        ⟨hc2, hu1⟩ (fun _ hc3 => by simpa only [List.append_assoc] using hc3)))

private theorem segVar_detTB (tag : BitVec 8) (ds : List Bool)
    {dst o lW lTot tTot oV fp hp n q0 B : Nat}
    {walk : List (RAMInstr numRegs)} {bs vs : List (BitVec 8)} {m0 : Nat → Nat}
    (hb : BlockAt p o (emit1 tag ++ walk ++ emitVar oV)) (hoV : oV = o + (24 + (lW + 7)))
    (hWeq : walk = (ldArg dst ++ walkSeq ds) ++ maskLoad32) (hlW : 3 + (walkSeq ds).length = lW)
    (hlT : 24 + (lW + 7) + 32 = lTot) (htT : lW + 187 = tTot)
    (hw : 64 ≤ w) (hd1 : fp + (dst + 1) < hp) (hfp : Fits w hp)
    (hok : WalkOk m0 hp ds (m0 (fp + (dst + 1))))
    (hptr : walkEval m0 ds (m0 (fp + (dst + 1))) + 1 < hp)
    (hn : n = m0 (walkEval m0 ds (m0 (fp + (dst + 1))) + 1) % 2 ^ 32)
    (hvS : VSpec n vs) (hvLen : vs.length ≤ 5) (hfP : Fits w (9 * (bs.length + 6)))
    (hfd : Fits w (hp + 1 + 9 * (bs.length + 6) / w + 1))
    (hB : hp + 1 + 9 * (bs.length + 6) / w + 1 < B) :
    DetTB (spec := spec) w M p o lTot (OutSt w fp hp m0 q0 bs)
      (fun _ c' => OutSt w fp hp m0 q0 (bs ++ (tag :: vs)) c') tTot (fun _ => B) := by
  subst hoV hlT htT
  have hlenW : walk.length = lW + 7 := by
    rw [hWeq, List.length_append, List.length_append, maskLoad32_length]
    exact congrArg (· + 7) hlW
  obtain ⟨hbEW, hbV⟩ := blkSplitAt (oB := o + (24 + (lW + 7))) hb (by simp [hlenW])
  obtain ⟨hbE, hbW⟩ := blkSplitAt (oB := o + 24) hbEW (by rw [emit1_length])
  obtain ⟨hbWp, hbM⟩ := blkSplitAt (oB := o + 24 + lW) (hWeq ▸ hbW)
    (by rw [List.length_append]; simp [ldArg]; pm_omega)
  have hd0 : 9 * bs.length / w ≤ 9 * (bs.length + 6) / w := Nat.div_le_div_right (by pm_omega)
  have hd1' : 9 * ((bs ++ [tag]).length + vs.length) / w ≤ 9 * (bs.length + 6) / w :=
    Nat.div_le_div_right (by simp; pm_omega)
  have hzD := Nat.zero_le (9 * (bs.length + 6) / w)
  have hn_lt : n < 2 ^ 32 := by rw [hn]; exact Nat.mod_lt _ (by decide)
  exact detTAt_intro fun c hc => sTB
    (emit1_detTB (spec := spec) (M := M) tag o hbE fp hp B m0 q0 bs hw
      (fits_mono hfP (by pm_omega)) (fits_mono hfd (by pm_omega)) (by pm_omega)) hc
    (fun c1 ⟨hc1, _⟩ => dt_ldWalk ds hbWp rfl hlW hc1 hw hd1 hfp (by pm_omega) hok
      (fun c2 hc2 hu1 => dt_mask32 hbM hc2 hu1 hw hptr hn hfp (by pm_omega) (fun c3 hc3 hxA =>
        sTBe (emitVar_detTB (spec := spec) (M := M) (o + (24 + (lW + 7))) hbV fp hp n B m0 q0
            (bs ++ [tag]) vs hw (fits_64 hw (by pm_omega)) hvS.len_pos hvS.bytes hvS.last_lt hvS.cont_ge
            (by simp; exact fits_mono hfP (by pm_omega)) (fits_mono hfd (by pm_omega)) (by pm_omega))
          ⟨hc3, hxA⟩ (fun _ hc4 => by simpa only [List.append_assoc, List.singleton_append] using hc4))))

private theorem segOpk_detTB (dst o1 : Nat) (hb : BlockAt p o1 (segOpk dst o1))
    (fp hp hb0 q0 B : Nat) (m0 : Nat → Nat) (bs : List (BitVec 8))
    {r s pq : Nat} {op : Option Nat} {ik ek kem inner : List (BitVec 8)}
    (L : PreKeyLayout w fp hp hb0 dst m0 r s pq op ik ek kem inner) (vOpk : Nat → List (BitVec 8))
    (hvOpk : ∀ u, op = some u → VSpec u (vOpk u) ∧ (vOpk u).length ≤ 5) (hw : 64 ≤ w)
    (hfp : Fits w hp) (hfP : Fits w (9 * (bs.length + 6)))
    (hfd : Fits w (hp + 1 + 9 * (bs.length + 6) / w + 1))
    (hB : hp + 1 + 9 * (bs.length + 6) / w + 1 < B) :
    DetTB (spec := spec) w M p o1 84 (OutSt w fp hp m0 q0 bs)
      (fun _ c' => OutSt w fp hp m0 q0 (bs ++ op.elim [] (fun u => 0x08#8 :: vOpk u)) c')
      218 (fun _ => B) := by
  have hd1 : fp + (dst + 1) < hp := by have := L.hdst; have := L.hhb; pm_omega
  have hzD := Nat.zero_le (9 * (bs.length + 6) / w)
  obtain ⟨hbW, hbI⟩ := blkSplitAt (oB := o1 + 18) hb (by rw [walkOpkOpt_length])
  obtain ⟨hbWp, hbC⟩ := blkSplitAt (oB := o1 + 17)
    (by simpa [walkOpkOpt, walkSeq, List.append_assoc] using hbW :
      BlockAt p o1 ((ldArg dst ++ walkSeq [true, false, true, true, true, false]) ++ [.const u4 0]))
    (by simp [ldArg, walkSeq])
  refine detTAt_intro fun c hc => dt_ldWalk [true, false, true, true, true, false] (lW := 17) hbWp rfl
    (by simp [walkSeq]) hc hw hd1 hfp (by pm_omega) ⟨L.hv, lt2 L.hq, L.hh0, L.hh1, L.hh2, lt2 L.hh3, trivial⟩
    (fun c1 hc1 hu => ?_)
  pm_csym_step_ns 1 hbC [] [] => c2 hq2 hr2 hm2
  have hc2 : OutSt w fp hp m0 q0 bs c2 := outSt_csym hc1 hq2 hr2 hm2
  have hu1 : c2.data.regs u1 = ptrOpkOpt m0 fp dst := (csym_reg_keep hr2 u1).trans hu
  have hu4 : c2.data.regs u4 = 0 := by csym_reg hr2 []
  cases hOp : op with
  | none =>
    exact detTAt_ite_true hbI (by simp [condHolds, hu1, hu4, L.opkNone hOp])
      (fun _ => detTAt_done (by simpa using outSt_goto c2 _ hc2)) (by simp) (by pm_omega)
  | some u =>
    obtain ⟨hc_pos, hc_hp, hpOpk, hvU⟩ := L.opkSome u hOp; obtain ⟨hvS, hvLen⟩ := hvOpk u hOp
    have hu_lt : u < 2 ^ 32 := by rw [hvU]; exact Nat.mod_lt _ (by decide)
    have hd0 : 9 * bs.length / w ≤ 9 * (bs.length + 6) / w := Nat.div_le_div_right (by pm_omega)
    have hd1' : 9 * ((bs ++ [0x08#8]).length + (vOpk u).length) / w ≤ 9 * (bs.length + 6) / w :=
      Nat.div_le_div_right (by simp; pm_omega)
    refine detTAt_ite_false hbI (by simp [condHolds, hu1, hu4, show ptrOpkOpt m0 fp dst ≠ 0 by pm_omega])
      (fun hbS => ?_) (by simp) (by pm_omega)
    obtain ⟨hs012, hs3⟩ := blkSplitAt (oB := o1 + 51) (hbS : BlockAt p (o1 + 19) _)
      (by simp [step0_length, maskLoad32_length, emit1_length])
    obtain ⟨hs01, hs2⟩ := blkSplitAt (oB := o1 + 27) hs012
      (by simp [step0_length, maskLoad32_length])
    obtain ⟨hs0, hs1⟩ := blkSplitAt (oB := o1 + 20) hs01 (by simp [step0_length])
    exact detTAt_reidx (o' := o1 + 19) (L' := 64) (T' := 196)
      (dt_walkSeq [false] (lW := 1) (by simpa [walkSeq] using hs0) rfl (outSt_goto c2 _ hc2) hu1
        hw hfp (by pm_omega) ⟨by pm_omega, trivial⟩
        (fun cS1 hcS1 huS1 => dt_mask32 hs1 hcS1 huS1 hw hpOpk hvU hfp (by pm_omega) (fun cS2 hcS2 hxA =>
          sTB (emit1_detTB (spec := spec) (M := M) 0x08#8 (o1 + 27) hs2 fp hp B m0 q0 bs hw
              (fits_mono hfP (by pm_omega)) (fits_mono hfd (by pm_omega)) (by pm_omega)) hcS2
            (fun cS3 ⟨hcS3, hxA3⟩ => sTBe
              (emitVar_detTB (spec := spec) (M := M) (o1 + 51) hs3 fp hp u B m0 q0 (bs ++ [0x08#8])
                (vOpk u) hw (fits_64 hw (by pm_omega)) hvS.len_pos hvS.bytes hvS.last_lt hvS.cont_ge
                (by simp; exact fits_mono hfP (by pm_omega)) (fits_mono hfd (by pm_omega)) (by pm_omega))
              ⟨hcS3, hxA3.trans hxA⟩
              (fun cS4 hcS4 => by simpa [List.append_assoc] using outSt_goto cS4 _ hcS4)))))
      (by pm_omega) (by simp) (by pm_omega)

private theorem segInner_detTB (dst o4 : Nat) (hb : BlockAt p o4 (segInner dst o4))
    (fp hp hb0 q0 B : Nat) (m0 : Nat → Nat) (bs vInner : List (BitVec 8))
    {r s pq : Nat} {op : Option Nat} {ik ek kem inner : List (BitVec 8)}
    (L : PreKeyLayout w fp hp hb0 dst m0 r s pq op ik ek kem inner)
    (hvInner : VSpec inner.length vInner ∧ vInner.length ≤ inner.length / 128 + 2)
    (hw : 64 ≤ w) (hfp : Fits w hp)
    (hfP : Fits w (9 * (bs.length + 1 + vInner.length + inner.length)))
    (hfd : Fits w (hp + 1 + 9 * (bs.length + 1 + vInner.length + inner.length) / w + 1))
    (hB : hp + 1 + 9 * (bs.length + 1 + vInner.length + inner.length) / w + 1 < B) :
    DetTB (spec := spec) w M p o4 123 (OutSt w fp hp m0 q0 bs)
      (fun _ c' => OutSt w fp hp m0 q0 (bs ++ ((0x22#8 :: vInner) ++ inner)) c')
      (38 * inner.length + 30 * (inner.length / 128) + 120) (fun _ => B) := by
  obtain ⟨hLinner, _, hIn_end⟩ := blob_facts (by pm_omega : 0 < w) L.bInner
  have hd1 : fp + (dst + 1) < hp := by have := L.hdst; have := L.hhb; pm_omega
  have hpIn_lt : ptrInner m0 fp dst < hp := by have := Nat.zero_le (9 * inner.length / w); pm_omega
  have hzD := Nat.zero_le (9 * (bs.length + 1 + vInner.length + inner.length) / w)
  have hd0 : 9 * bs.length / w ≤ 9 * (bs.length + 1 + vInner.length + inner.length) / w :=
    Nat.div_le_div_right (by pm_omega)
  have hd1' : 9 * ((bs ++ [0x22#8]).length + vInner.length) / w ≤
      9 * (bs.length + 1 + vInner.length + inner.length) / w := Nat.div_le_div_right (by simp)
  have hv2 := hvInner.2
  obtain ⟨hb0123, b4⟩ := blkSplitAt (oB := o4 + 79) (hb : BlockAt p o4 _)
    (by simp [emit1_length, walkInner_length, lenBlob_length, emitVar_length])
  obtain ⟨hb012, bw2⟩ := blkSplitAt (oB := o4 + 70) hb0123
    (by simp [emit1_length, walkInner_length, lenBlob_length, emitVar_length])
  obtain ⟨hb01, b2⟩ := blkSplitAt (oB := o4 + 38) hb012
    (by simp [emit1_length, walkInner_length, lenBlob_length])
  obtain ⟨b0, hbWL⟩ := blkSplitAt (oB := o4 + 24) hb01 (by rw [emit1_length])
  obtain ⟨bw1, blen⟩ := blkSplitAt (oB := o4 + 33) hbWL (by rw [walkInner_length])
  exact detTAt_intro fun c hc => sTB
    (emit1_detTB (spec := spec) (M := M) 0x22#8 o4 b0 fp hp B m0 q0 bs hw
      (fits_mono hfP (by pm_omega)) (fits_mono hfd (by pm_omega)) (by pm_omega)) hc (fun c1 ⟨hc1, _⟩ =>
      dt_ldWalk [true, true] (lW := 9) bw1 (by simp [walkInner, walkSeq, List.append_assoc])
        (by simp [walkSeq]) hc1 hw hd1 hfp (by pm_omega) ⟨L.hv, L.hq, trivial⟩ (fun c2 hc2 hu =>
        dt_lenBlob blen hc2 hu hw hpIn_lt hLinner L.fInner (by pm_omega) (fun c3 hc3 hxA =>
          sTB (emitVar_detTB (spec := spec) (M := M) (o4 + 38) b2 fp hp inner.length B m0 q0
              (bs ++ [0x22#8]) vInner hw (fits_mono L.fInner (by pm_omega)) hvInner.1.len_pos
              hvInner.1.bytes hvInner.1.last_lt hvInner.1.cont_ge
              (by simp; exact fits_mono hfP (by pm_omega)) (fits_mono hfd (by pm_omega)) (by pm_omega))
            ⟨hc3, hxA⟩ (fun c4 hc4 =>
              dt_ldWalk [true, true] (lW := 9) bw2 (by simp [walkInner, walkSeq, List.append_assoc])
                (by simp [walkSeq]) hc4 hw hd1 hfp (by pm_omega) ⟨L.hv, L.hq, trivial⟩ (fun c5 hc5 hu2 =>
                sTBe (copyAll_detTB (spec := spec) (M := M) (o4 + 79) b4 fp hp hb0 (ptrInner m0 fp dst) B
                    m0 q0 ((bs ++ [0x22#8]) ++ vInner) inner hw L.bInner L.fInner
                    (by simpa [List.length_append, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hfP)
                    (by simpa [List.length_append, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hfd)
                    (by simpa [List.length_append, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hB))
                  ⟨hc5, hu2⟩ (fun _ hc6 => by simpa only [List.append_assoc, List.singleton_append] using hc6))))))

private theorem nonEmptyPreKey_detTB (C dst oN : Nat) (hb : BlockAt p oN (nonEmptyPreKey w C dst oN))
    (fp hp hb0 : Nat) (m0 : Nat → Nat) (q0 f0 regId spkId pqspkId : Nat) (opkId? : Option Nat)
    (ik ek kem inner : List (BitVec 8)) (vOpk : Nat → List (BitVec 8))
    (vInner vReg vSpk vPqspk : List (BitVec 8)) (hw : 64 ≤ w)
    (L : PreKeyLayout w fp hp hb0 dst m0 regId spkId pqspkId opkId? ik ek kem inner)
    (hfC : Fits w C) (hfit : Fits w (hp + wrapPreKeyExtra inner.length))
    (hvOpk : ∀ u, opkId? = some u → VSpec u (vOpk u) ∧ (vOpk u).length ≤ 5)
    (hvInner : VSpec inner.length vInner ∧ vInner.length ≤ inner.length / 128 + 2)
    (hvReg : VSpec regId vReg ∧ vReg.length ≤ 5) (hvSpk : VSpec spkId vSpk ∧ vSpk.length ≤ 5)
    (hvPqspk : VSpec pqspkId vPqspk ∧ vPqspk.length ≤ 5) :
    let full :=
      [3#8, 0x44#8] ++ opkId?.elim [] (fun u => 0x08#8 :: vOpk u) ++
      ([0x12#8, 0x21#8, 0x05#8] ++ (ek.take 32 ++ List.replicate (32 - ek.length) 0#8)) ++
      ([0x1a#8, 0x21#8, 0x05#8] ++ (ik.take 32 ++ List.replicate (32 - ik.length) 0#8)) ++
      (0x22#8 :: vInner ++ inner) ++ (0x28#8 :: vReg) ++ (0x30#8 :: vSpk) ++ (0x38#8 :: vPqspk) ++
      ([0x42#8, 0xa1#8, 0x0c#8, 0x08#8] ++ (kem.take 1568 ++ List.replicate (1568 - kem.length) 0#8))
    DetTB (spec := spec) w M p oN 1038 (ProPre fp hp m0 q0 f0)
      (fun _ c' => TailPost w fp hp hb0 dst m0 q0 (9 * (full.take C).length + 1)
        (BitCodec.encode (full.take C)) c')
      (wrapPreKeyExtra inner.length - 13) (fun _ => hp + wrapPreKeyExtra inner.length) := by
  intro full; let B := hp + wrapPreKeyExtra inner.length
  have hEx : 66000 + 38 * inner.length + 32 * (inner.length / 128) = wrapPreKeyExtra inner.length := by
    unfold wrapPreKeyExtra; omega
  have hfp : Fits w hp := fits_mono hfit (by omega)
  have hd1 : fp + (dst + 1) < hp := by have := L.hdst; have := L.hhb; omega
  let fOpk := opkId?.elim ([] : List (BitVec 8)) (fun u => 0x08#8 :: vOpk u)
  let fEk := [0x12#8, 0x21#8, 0x05#8] ++ (ek.take 32 ++ List.replicate (32 - ek.length) 0#8)
  let fIk := [0x1a#8, 0x21#8, 0x05#8] ++ (ik.take 32 ++ List.replicate (32 - ik.length) 0#8)
  let fIn := (0x22#8 :: vInner) ++ inner
  let fReg := 0x28#8 :: vReg; let fSpk := 0x30#8 :: vSpk; let fPq := 0x38#8 :: vPqspk
  let fKem := [0x42#8, 0xa1#8, 0x0c#8, 0x08#8] ++ (kem.take 1568 ++ List.replicate (1568 - kem.length) 0#8)
  have hfOpk_len : fOpk.length ≤ 6 := by
    dsimp only [fOpk]; cases hOp : opkId? with
    | none => simp
    | some u => simp only [Option.elim, List.length_cons]; have := (hvOpk u hOp).2; omega
  have hfIn_len : fIn.length = 1 + vInner.length + inner.length := by simp [fIn]; omega
  let Mmax := inner.length + inner.length / 128 + 1680
  have hM_fit : Fits w (9 * Mmax + 1) := fits_mono hfit (by dsimp only [Mmax]; omega)
  have hM_hd : Fits w (hp + 1 + 9 * Mmax / w + 1) := fits_mono hfit
    (by have := Nat.div_le_self (9 * Mmax) w; dsimp only [Mmax] at *; omega)
  have hM_B : hp + 1 + 9 * Mmax / w + 1 < B := by
    have := Nat.div_le_self (9 * Mmax) w; dsimp only [B, Mmax] at *; omega
  have fitP : ∀ m, m ≤ Mmax → Fits w (9 * m) := fun m hm => fits_mono hM_fit (by omega)
  have fitD : ∀ m, m ≤ Mmax → Fits w (hp + 1 + 9 * m / w + 1) := fun m hm =>
    fits_mono hM_hd (by have := Nat.div_le_div_right (c := w) (show 9 * m ≤ 9 * Mmax by omega); omega)
  have fitB : ∀ m, m ≤ Mmax → hp + 1 + 9 * m / w + 1 < B := fun m hm => by
    have := Nat.div_le_div_right (c := w) (show 9 * m ≤ 9 * Mmax by omega); omega
  obtain ⟨hb09, hb10⟩ := blkSplitAt (oB := oN + 1011) (hb : BlockAt p oN _)
    (by simp [openOut_length, emit2_length, segOpk_length, segEk_length, segIk_length,
      segInner_length, segRegId_length, segSpk_length, segPqspk_length, segKemCt_length])
  obtain ⟨hb08, hb9⟩ := blkSplitAt (oB := oN + 815) hb09
    (by simp [openOut_length, emit2_length, segOpk_length, segEk_length, segIk_length,
      segInner_length, segRegId_length, segSpk_length, segPqspk_length])
  obtain ⟨hb07, hb8⟩ := blkSplitAt (oB := oN + 732) hb08
    (by simp [openOut_length, emit2_length, segOpk_length, segEk_length, segIk_length,
      segInner_length, segRegId_length, segSpk_length])
  obtain ⟨hb06, hb7⟩ := blkSplitAt (oB := oN + 655) hb07
    (by simp [openOut_length, emit2_length, segOpk_length, segEk_length, segIk_length,
      segInner_length, segRegId_length])
  obtain ⟨hb05, hb6⟩ := blkSplitAt (oB := oN + 588) hb06
    (by simp [openOut_length, emit2_length, segOpk_length, segEk_length, segIk_length, segInner_length])
  obtain ⟨hb04, hb5⟩ := blkSplitAt (oB := oN + 465) hb05
    (by simp [openOut_length, emit2_length, segOpk_length, segEk_length, segIk_length])
  obtain ⟨hb03, hb4⟩ := blkSplitAt (oB := oN + 307) hb04
    (by simp [openOut_length, emit2_length, segOpk_length, segEk_length])
  obtain ⟨hb02, hb3⟩ := blkSplitAt (oB := oN + 146) hb03
    (by simp [openOut_length, emit2_length, segOpk_length])
  obtain ⟨hb01, hb2⟩ := blkSplitAt (oB := oN + 62) hb02 (by simp [openOut_length, emit2_length])
  obtain ⟨hb0', hb1⟩ := blkSplitAt (oB := oN + 14) hb01 (by rw [openOut_length])
  let acc1 : List (BitVec 8) := [3#8, 0x44#8]
  let acc2 := acc1 ++ fOpk; have hacc2 : acc2.length ≤ 8 := by simp [acc2, acc1]; omega
  let acc3 := acc2 ++ fEk; have hacc3 : acc3.length ≤ 43 := by simp [acc3, fEk]; omega
  let acc4 := acc3 ++ fIk; have hacc4 : acc4.length ≤ 78 := by simp [acc4, fIk]; omega
  let acc5 := acc4 ++ fIn
  have hacc5 : acc5.length ≤ 81 + inner.length / 128 + inner.length := by
    simp [acc5, hfIn_len]; have := hvInner.2; omega
  let acc6 := acc5 ++ fReg
  have hacc6 : acc6.length ≤ 87 + inner.length / 128 + inner.length := by
    simp [acc6, fReg]; have := hvReg.2; omega
  let acc7 := acc6 ++ fSpk
  have hacc7 : acc7.length ≤ 93 + inner.length / 128 + inner.length := by
    simp [acc7, fSpk]; have := hvSpk.2; omega
  let acc8 := acc7 ++ fPq
  have hacc8 : acc8.length ≤ 99 + inner.length / 128 + inner.length := by
    simp [acc8, fPq]; have := hvPqspk.2; omega
  have hfull_eq : acc8 ++ fKem = full := by
    simp only [acc8, acc7, acc6, acc5, acc4, acc3, acc2, acc1, fOpk, fEk, fIk, fIn, fReg, fSpk,
      fPq, fKem, full, List.append_assoc, List.cons_append, List.nil_append]
  have hfull_len : full.length ≤ Mmax := by
    rw [← hfull_eq, List.length_append]
    simp only [fKem, List.length_append, List.length_cons, List.length_nil, List.length_take,
      List.length_replicate, Mmax]; omega
  have mkPad (pfx : List (BitVec 8)) (ds : List Bool) {o lW k1 k2 lTot tTot : Nat}
      {eC wC : List (RAMInstr numRegs)} {bs src : List (BitVec 8)}
      (hbS : BlockAt p o (eC ++ wC ++ copyPad k1 k2 (o + (24 * pfx.length + lW))))
      (hE : eC = emitSeq pfx) (hW : wC = ldArg dst ++ walkSeq ds)
      (hlW : 3 + (walkSeq ds).length = lW) (hlT : 24 * pfx.length + lW + 78 = lTot)
      (htT : 24 * pfx.length + lW + (38 * (k1 * k2) + 22) = tTot)
      (hok : WalkOk m0 hp ds (m0 (fp + (dst + 1)))) (hk1 : k1 < 64) (hk2 : k2 < 64)
      (hbl : BlobAt w m0 hb0 hp (walkEval m0 ds (m0 (fp + (dst + 1)))) (BitCodec.encode src))
      (hfS : Fits w (9 * src.length + 1)) (hm : bs.length + (pfx.length + k1 * k2) ≤ Mmax) :=
    segPad_detTB (spec := spec) (M := M) (q0 := q0) pfx ds hbS hE hW hlW hlT htT hw hd1 hfp hok
      hk1 hk2 hbl hfS (fitP _ hm) (fitD _ hm) (fitB _ hm)
  have mkVar (tag : BitVec 8) (ds : List Bool) {o lW lTot tTot oV n : Nat}
      {walk : List (RAMInstr numRegs)} {bs vs : List (BitVec 8)}
      (hbS : BlockAt p o (emit1 tag ++ walk ++ emitVar oV)) (hoV : oV = o + (24 + (lW + 7)))
      (hW : walk = (ldArg dst ++ walkSeq ds) ++ maskLoad32) (hlW : 3 + (walkSeq ds).length = lW)
      (hlT : 24 + (lW + 7) + 32 = lTot) (htT : lW + 187 = tTot)
      (hok : WalkOk m0 hp ds (m0 (fp + (dst + 1))))
      (hptr : walkEval m0 ds (m0 (fp + (dst + 1))) + 1 < hp)
      (hn : n = m0 (walkEval m0 ds (m0 (fp + (dst + 1))) + 1) % 2 ^ 32)
      (hvS : VSpec n vs ∧ vs.length ≤ 5) (hm : bs.length + 6 ≤ Mmax) :=
    segVar_detTB (spec := spec) (M := M) (q0 := q0) tag ds hbS hoV hW hlW hlT htT hw hd1 hfp hok
      hptr hn hvS.1 hvS.2 (fitP _ hm) (fitD _ hm) (fitB _ hm)
  have h0 := openOut_detTB (spec := spec) (M := M) oN hb0' fp hp B m0 q0 f0 hw
    (fits_mono hfit (by omega)) (by dsimp only [B]; omega)
  have h2 := segOpk_detTB (spec := spec) (M := M) dst (oN + 62) hb2 fp hp hb0 q0 B m0 acc1 L vOpk
    hvOpk hw hfp (fitP (acc1.length + 6) (by simp [acc1, Mmax]))
    (fitD (acc1.length + 6) (by simp [acc1, Mmax])) (fitB (acc1.length + 6) (by simp [acc1, Mmax]))
  have h3 := mkPad [0x12#8, 0x21#8, 0x05#8] [true, false, true, false] (lW := 11) (k1 := 32)
    (k2 := 1) (lTot := 161) (tTot := 1321) (bs := acc2) hb3 (by simp [emit3, emit2, emitSeq])
    (by simp [walkEk, walkSeq, List.append_assoc]) rfl rfl rfl
    ⟨L.hv, lt2 L.hq, L.hh0, lt2 L.hh1, trivial⟩ (by decide) (by decide) L.bEk L.fEk (by simp [Mmax]; omega)
  have h4 := mkPad [0x1a#8, 0x21#8, 0x05#8] [true, false, false] (lW := 8) (k1 := 32) (k2 := 1)
    (lTot := 158) (tTot := 1318) (bs := acc3) hb4 (by simp [emit3, emit2, emitSeq])
    (by simp [walkIk, walkSeq, List.append_assoc]) rfl rfl rfl
    ⟨L.hv, lt2 L.hq, lt2 L.hh0, trivial⟩ (by decide) (by decide) L.bIk L.fIk (by simp [Mmax]; omega)
  have h5 := segInner_detTB (spec := spec) (M := M) dst (oN + 465) hb5 fp hp hb0 q0 B m0 acc4
    vInner L hvInner hw hfp
    (fitP _ (by have := hvInner.2; dsimp only [Mmax]; omega))
    (fitD _ (by have := hvInner.2; dsimp only [Mmax]; omega))
    (fitB _ (by have := hvInner.2; dsimp only [Mmax]; omega))
  have h6 := mkVar 0x28#8 [false] (lW := 4) (lTot := 67) (tTot := 191) (bs := acc5) hb6 (by omega)
    (by simp [walkRegId, walkSeq, List.append_assoc]) rfl rfl rfl ⟨lt2 L.hv, trivial⟩ L.pReg L.vReg
    hvReg (by dsimp only [Mmax]; omega)
  have h7 := mkVar 0x30#8 [true, false, true, true, false] (lW := 14) (lTot := 77) (tTot := 201)
    (bs := acc6) hb7 (by omega) (by simp [walkSpk, walkSeq, List.append_assoc]) rfl rfl rfl
    ⟨L.hv, lt2 L.hq, L.hh0, L.hh1, lt2 L.hh2, trivial⟩ L.pSpk L.vSpk hvSpk (by dsimp only [Mmax]; omega)
  have h8 := mkVar 0x38#8 [true, false, true, true, true, true, false] (lW := 20) (lTot := 83)
    (tTot := 207) (bs := acc7) hb8 (by omega) (by simp [walkPqspk, walkSeq, List.append_assoc])
    rfl rfl rfl ⟨L.hv, lt2 L.hq, L.hh0, L.hh1, L.hh2, L.hh3, lt2 L.hh4, trivial⟩ L.pPqspk L.vPqspk
    hvPqspk (by dsimp only [Mmax]; omega)
  have h9 := mkPad [0x42#8, 0xa1#8, 0x0c#8, 0x08#8] [true, false, true, true, true, true, true]
    (lW := 22) (k1 := 49) (k2 := 32) (lTot := 196) (tTot := 59724) (bs := acc8) hb9
    (by simp [emit4, emit2, emitSeq, List.append_assoc])
    (by simp [walkKemCt, walkSeq, List.append_assoc]) rfl rfl rfl
    ⟨L.hv, lt2 L.hq, L.hh0, L.hh1, L.hh2, L.hh3, L.hh4, trivial⟩ (by decide) (by decide) L.bKem L.fKem
    (by simp [Mmax]; omega)
  have h10 := closeClamp_detTB (spec := spec) (M := M) C dst (oN + 1011) hb10 fp hp hb0 B m0 q0
    full hw (by have := L.hdst; omega) L.hhb hfC (fits_mono hM_fit (by omega))
    (fits_mono hM_hd (by have := Nat.div_le_div_right (c := w) (show 9 * full.length ≤ 9 * Mmax by omega); omega))
    (by have := Nat.div_le_div_right (c := w) (show 9 * full.length ≤ 9 * Mmax by omega); omega)
  refine detTAt_intro fun c hPro => sTB h0 hPro (fun c0 hc0 =>
    dt_emitSeq [3#8, 0x44#8] (by simpa [emit2, emitSeq, List.append_assoc] using hb1) hc0 hw
      (fitP 2 (by dsimp only [Mmax]; omega)) (fitD 2 (by dsimp only [Mmax]; omega))
      (fitB 2 (by dsimp only [Mmax]; omega)) (fun c1 hc1 => by
        rw [List.nil_append] at hc1
        refine detTAt_reidx (o' := oN + 62) (L' := 976) (T' := wrapPreKeyExtra inner.length - 75)
          ?_ (by simp) (by simp) (by simp; omega)
        exact sTB h2 hc1 (fun _ hc2 => sTB h3 hc2 (fun _ hc3 => sTB h4 hc3 (fun _ hc4 =>
          sTB h5 hc4 (fun _ hc5 => sTB h6 hc5 (fun _ hc6 => sTB h7 hc6 (fun _ hc7 =>
            sTB h8 hc7 (fun _ hc8 => sTB h9 hc8 (fun _ hc9 =>
              sTBe h10 (hfull_eq ▸ hc9) (fun _ h => h))))))))))
      rfl (by simp) (by simp; omega))

/-- Unified `DetTB` for `wrapPreKeyFin`: yields both `DetB` and `BlockExitsTouched` in one pass. -/
theorem wrapPreKey_detTB (C dst o : Nat) (hb : BlockAt p o (wrapPreKeyFin w C dst o))
    (fp hp hb0 : Nat) (m0 : Nat → Nat) (q0 f0 : Nat)
    (regId spkId pqspkId : Nat) (opkId? : Option Nat) (ik ek kem inner : List (BitVec 8))
    (vOpk : Nat → List (BitVec 8)) (vInner vReg vSpk vPqspk : List (BitVec 8))
    (hw : 64 ≤ w) (L : PreKeyLayout w fp hp hb0 dst m0 regId spkId pqspkId opkId? ik ek kem inner)
    (hfC : Fits w C) (hfit : Fits w (hp + wrapPreKeyExtra inner.length))
    (hvOpk : ∀ u, opkId? = some u → VSpec u (vOpk u) ∧ (vOpk u).length ≤ 5)
    (hvInner : VSpec inner.length vInner ∧ vInner.length ≤ inner.length / 128 + 2)
    (hvReg : VSpec regId vReg ∧ vReg.length ≤ 5)
    (hvSpk : VSpec spkId vSpk ∧ vSpk.length ≤ 5)
    (hvPqspk : VSpec pqspkId vPqspk ∧ vPqspk.length ≤ 5) :
    let full :=
      [3#8, 0x44#8] ++ opkId?.elim [] (fun u => 0x08#8 :: vOpk u) ++
      ([0x12#8, 0x21#8, 0x05#8] ++ (ek.take 32 ++ List.replicate (32 - ek.length) 0#8)) ++
      ([0x1a#8, 0x21#8, 0x05#8] ++ (ik.take 32 ++ List.replicate (32 - ik.length) 0#8)) ++
      (0x22#8 :: vInner ++ inner) ++ (0x28#8 :: vReg) ++ (0x30#8 :: vSpk) ++ (0x38#8 :: vPqspk) ++
      ([0x42#8, 0xa1#8, 0x0c#8, 0x08#8] ++ (kem.take 1568 ++ List.replicate (1568 - kem.length) 0#8))
    let out := if inner.isEmpty then [] else full.take C
    DetTB (spec := spec) w M p o 1060 (ProPre fp hp m0 q0 f0)
      (fun _ c' => TailPost w fp hp hb0 dst m0 q0 (9 * out.length + 1) (BitCodec.encode out) c')
      (wrapPreKeyExtra inner.length) (fun _ => hp + wrapPreKeyExtra inner.length) := by
  intro full out; have hw0 : 0 < w := by pm_omega
  obtain ⟨hLinner, _, hIn_end⟩ := blob_facts hw0 L.bInner
  have hEx : 66000 ≤ wrapPreKeyExtra inner.length := by unfold wrapPreKeyExtra; pm_omega
  have hfp : Fits w hp := fits_mono hfit (by pm_omega)
  have hd1 : fp + (dst + 1) < hp := by have := L.hdst; have := L.hhb; pm_omega
  have hpIn_lt : ptrInner m0 fp dst < hp := by have := Nat.zero_le (9 * inner.length / w); pm_omega
  have hLv := L.hv; have hLq := L.hq; simp only [ptrV, ptrQ, ptrInner] at hLv hLq hpIn_lt
  obtain ⟨hbG, hbI⟩ := blkSplitAt (oB := o + 11) (by simpa only [wrapPreKeyFin] using hb)
    (by rw [guardPre_length])
  have hLinner' : m0 (m0 (m0 (m0 (fp + (dst + 1)) + 1) + 1)) = 9 * inner.length + 1 := hLinner
  have hIteLen : (nonEmptyPreKey w C dst (o + 12)).length + 2 + (emptyPreKey dst).length = 1049 := by
    rw [nonEmptyPreKey_length, emptyPreKey_length]
  have hbNE : BlockAt p (o + 12) (nonEmptyPreKey w C dst (o + 12)) := by
    have hbI' : BlockAt p (o + 11)
        ([RAMInstr.branch (.eq u2 u5) (o + 11 + (nonEmptyPreKey w C dst (o + 12)).length + 2)] ++
          (nonEmptyPreKey w C dst (o + 12) ++ _)) := hbI
    exact hbI'.right.left
  have hNE := nonEmptyPreKey_detTB (spec := spec) (M := M) C dst (o + 12) hbNE fp hp hb0 m0 q0 f0
    regId spkId pqspkId opkId? ik ek kem inner vOpk vInner vReg vSpk vPqspk hw L hfC hfit hvOpk
    hvInner hvReg hvSpk hvPqspk
  refine detTAt_intro fun c ⟨hq, hF, hH, hm, hFf⟩ => ?_
  pm_csym_step_ns 11 hbG [guardPre, ldArg, step1] [hF, hm] => cG hqG hrG hmG
  have hProG : ProPre fp hp m0 q0 f0 cG :=
    ⟨hqG.trans hq, (csym_reg_keep hrG regFp).trans hF, (csym_reg_keep hrG regHp).trans hH,
     hmG.trans hm, (csym_reg_keep hrG xF).trans hFf⟩
  have hu2G : cG.data.regs u2 = 9 * inner.length + 1 := by csym_reg hrG [hF, hm, hLinner']
  have hu5G : cG.data.regs u5 = 1 := by csym_reg hrG []
  cases hIn : inner with
  | nil =>
    have hEx0 : 66000 ≤ wrapPreKeyExtra [].length := hIn ▸ hEx
    rw [show out = [] by simp [out, hIn]]
    refine detTAt_ite_true hbI (by simp [condHolds, hu2G, hu5G, hIn]) (fun hbE => ?_) hIteLen (by pm_omega)
    have hfh2 : Fits w (hp + 2) := fits_mono hfit (by pm_omega)
    have hfpD : Fits w (fp + dst) := fits_mono hfh2 (by pm_omega)
    obtain ⟨hqG', hFG, hHG, hmG', _⟩ := hProG
    have hwf1 : wordsFor w 1 = 1 := by rw [wordsFor_eq hw0 (by pm_omega), Nat.sub_self, Nat.zero_div]
    have henc0 : BitCodec.encode ([] : List (BitVec 8)) = [false] := by
      rw [encode_eq_fl, fl_nil, List.nil_append]
    refine detTAt_csym_end hbE (by dsimp only [emptyPreKey]; csym_run)
      (by pm_csym_safe [hFG, hHG]) (by pm_csym_touch [hFG, hHG]) (fun c' hq' hr' hm' => ?_)
      (by rw [emptyPreKey_length]) rfl (by rw [emptyPreKey_length]; pm_omega)
    have hm'' : c'.data.mem =
        Function.update (Function.update (Function.update m0 hp 1) (hp + 1) 0) (fp + dst) hp := by
      rw [hm']; csym_eval [hFG, hHG, hmG']
    refine ⟨hq'.trans hqG', (csym_reg_keep hr' regFp).trans hFG,
      by simp only [List.length_nil]; csym_reg hr' [hHG, hwf1],
      fun x hx hne => by rw [hm'']; pm_upd_fast,
      by rw [hm'', Function.update_self], by
        rw [henc0]; refine ⟨by rw [hm'']; pm_upd_fast; rfl, L.hhb, by simp [hwf1], by
          rw [unpackWords_eq_iff_sb hw0]; intro i hi; simp only [List.length_singleton] at hi
          obtain rfl : i = 0 := by pm_omega
          rw [hm'']; unfold sb; rw [Nat.zero_div, Nat.add_zero, Nat.zero_mod]; pm_upd_fast; rfl⟩⟩
  | cons _ _ =>
    rw [← hIn, show out = full.take C by simp [out, hIn]]
    refine detTAt_ite_false hbI (by simp [condHolds, hu2G, hu5G, hIn]) (fun _ => ?_) hIteLen (by pm_omega)
    exact sTBe hNE (by simpa [ProPre] using hProG) (fun _ h => h)
      (by pm_omega) (by rw [nonEmptyPreKey_length]) (by pm_omega)

end Segments

end Computational.Proofs.WordRAM.Compile.Templates.WrapPreKey
