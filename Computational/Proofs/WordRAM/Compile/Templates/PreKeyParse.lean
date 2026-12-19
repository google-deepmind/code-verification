/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineSplitWhisperOps -- proof-setup: allow-public-import
meta import Computational.Proofs.WordRAM.Compile.AutoCodec.Tactic
meta import Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble
meta import Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline
import Computational.Proofs.WordRAM.Compile.AutoCodec.Micro
import Computational.Proofs.WordRAM.Compile.AutoCodec.Tactic
import Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline
meta import Lean

/-!
# In-place `PreKeySignalMessage` parser template (`PreKeyParse`, lane L1b)

Untrusted. Shared pure characterization and macro-free Word-RAM parser template (`64 ≤ w`) for
`e2eDecodePreKeyMsg` (`wireInnerBytes`, `parsePreKeyWire`, `partneredInnerBytes`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.PreKeyParse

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
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond Fits)
open _root_.ReductionDsl (e2eReadProstVarint e2eParseOptPreKeyId e2eParseUint32Field e2eParseDjbKeyField e2eParseInnerMsgField e2eParseKyberCtField e2eDecodePreKeyRaw e2eDecodePreKeyMsg)
open CryptoVerification.E2E (PreKeyMessageFields wirePrekey djbKey kyberKey)
open CryptoGames.LibsignalSession (versionByte currentVersion)
open CryptoGames.LibsignalSessionApi (ProtoPreKeySignalMessage)
open CryptoGames.LibsignalSessionApi.Prost (varint key uint32Field bytesField)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideSum)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (shift_one_lt shift_mask_full shift_mask_full_lt)
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (sb rdVal rdVal_lt rdVal_sb testBit_false_of_lt_pow)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2 u3 u4 u5 rdCode rdCode_length)
open Computational.Proofs.WordRAM.Compile.Templates.BlobCopy (fl_drop)
open Computational.Proofs.WordRAM.Compile.Templates.BytesOps (enc_gD_fl sb_blob_fl cons_lit gD_drop blob_facts)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (iteCode iteCode_length
  fits_64 DetTAt DetTB detTAt_intro detTB_toDetB detTAt_mono detTAt_reidx detTAt_step
  detTAt_step_detBT4 detTAt_ite_cases detTAt_const_ite_cases detTAt_loop_done
  detTAt_loop_step rdCode_detBT4 csym_reg_keep detTAt_csym detTAt_csym_end detTAt_csym_ns
  detTAt_csym_ns_end blkSplitAt)
open Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec (SymRegs)
open Computational.Proofs.WordRAM.Compile.AutoCodec.Micro (loopParts)

/-! ## 1. `Prost.varint` round-trip and `e2eDecodePreKeyMsg` on `wirePrekey :: m.bytes` -/

theorem prost_varint_lt {n : Nat} (h : n < 128) : varint n = [BitVec.ofNat 8 n] := by rw [varint]; simp [h]

theorem prost_varint_ge {n : Nat} (h : 128 ≤ n) :
    varint n = BitVec.ofNat 8 (n % 128 + 128) :: varint (n / 128) := by rw [varint]; simp [show ¬ n < 128 by pm_omega]

theorem e2eReadProstVarint_varint (n : Nat) (rest : List (BitVec 8)) :
    e2eReadProstVarint (varint n ++ rest) = some (n, rest) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 128
    · rw [prost_varint_lt h, List.singleton_append, e2eReadProstVarint]; simp [Nat.mod_eq_of_lt (show n < 256 by pm_omega), h]
    · rw [prost_varint_ge (by pm_omega), List.cons_append, e2eReadProstVarint]
      have htn : (BitVec.ofNat 8 (n % 128 + 128)).toNat = n % 128 + 128 := Nat.mod_eq_of_lt (by pm_omega)
      simp only [htn, show ¬ (n % 128 + 128 < 128) by pm_omega, ↓reduceIte, ih (n / 128) (by pm_omega), Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]; pm_omega

theorem u32_ofNat_toBitVec (v : BitVec 32) : (UInt32.ofNat v.toNat).toBitVec = v := BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt v.isLt)

theorem m_bytes_expand (m : PreKeyMessageFields) :
    wirePrekey :: m.bytes =
      3#8 :: 0x44#8 ::
        (uint32Field 1 m.opkId ++ (0x12#8 :: 0x21#8 :: 0x05#8 :: m.baseKey.toList) ++
         (0x1a#8 :: 0x21#8 :: 0x05#8 :: m.idPub.toList) ++ (0x22#8 :: (varint m.inner.length ++ m.inner)) ++
         (0x28#8 :: varint m.regId.toNat) ++ (0x30#8 :: varint m.spkId.toNat) ++
         (0x38#8 :: varint m.kpkId.toNat) ++ (0x42#8 :: 0xa1#8 :: 0x0c#8 :: 0x08#8 :: m.kyberCt.toList)) := by
  have hk (f w : Nat) (h : 8 * f + w < 128) : key f w = [BitVec.ofNat 8 (8 * f + w)] := by rw [key, prost_varint_lt h]
  have hv33 : varint 33 = [0x21#8] := prost_varint_lt (by decide)
  have hv1569 : varint 1569 = [0xa1#8, 0x0c#8] := by rw [prost_varint_ge (by decide), prost_varint_lt (by decide)]
  rw [show wirePrekey = 3#8 from rfl, PreKeyMessageFields.bytes, show versionByte currentVersion = 0x44#8 by decide, ProtoPreKeySignalMessage.encode]
  simp only [bytesField, uint32Field, show (djbKey m.baseKey).length = 33 by simp [djbKey],
    show (djbKey m.idPub).length = 33 by simp [djbKey], show (kyberKey m.kyberCt).length = 1569 by simp [kyberKey],
    hv33, hv1569, hk 2 2 (by decide), hk 3 2 (by decide), hk 4 2 (by decide), hk 5 0 (by decide), hk 6 0 (by decide), hk 7 0 (by decide), hk 8 2 (by decide)]
  simp only [djbKey, kyberKey, List.cons_append, List.nil_append, List.append_assoc]

theorem e2eDecodePreKeyRaw_bytes (m : PreKeyMessageFields) :
    e2eDecodePreKeyRaw (wirePrekey :: m.bytes) = some m := by
  rw [m_bytes_expand]; simp only [List.cons_append, List.append_assoc]; unfold e2eDecodePreKeyRaw; dsimp only
  rw [show (3#8 == wirePrekey && 0x44#8 == versionByte currentVersion) = true by decide, ite_eq_left rfl]
  let t8 := 0x42#8 :: 0xa1#8 :: 0x0c#8 :: 0x08#8 :: m.kyberCt.toList
  let t7 := 0x38#8 :: (varint m.kpkId.toNat ++ t8); let t6 := 0x30#8 :: (varint m.spkId.toNat ++ t7)
  let t5 := 0x28#8 :: (varint m.regId.toNat ++ t6); let t4 := 0x22#8 :: (varint m.inner.length ++ (m.inner ++ t5))
  let t3 := 0x1a#8 :: 0x21#8 :: 0x05#8 :: (m.idPub.toList ++ t4); let t2 := 0x12#8 :: 0x21#8 :: 0x05#8 :: (m.baseKey.toList ++ t3)
  have hopt : e2eParseOptPreKeyId (uint32Field 1 m.opkId ++ t2) = some (m.opkId.map CryptoVerification.E2E.u32, t2) := by
    cases ho : m.opkId with
    | none => simp [uint32Field, e2eParseOptPreKeyId, t2]
    | some v =>
      have hk1 : key 1 0 = [0x08#8] := by rw [key, prost_varint_lt (by decide)]
      simp only [uint32Field, hk1, List.nil_append, List.cons_append, e2eParseOptPreKeyId, beq_self_eq_true, ↓reduceIte, e2eReadProstVarint_varint, Option.map_some]
      exact congrArg some (Prod.ext (congrArg some (UInt32.eq_of_toBitVec_eq (u32_ofNat_toBitVec v))) rfl)
  have hbk_len : m.baseKey.toList.length = 32 := m.baseKey.2
  have hid_len : m.idPub.toList.length = 32 := m.idPub.2
  have hct_len : m.kyberCt.toList.length = 1568 := m.kyberCt.2
  have hdjb (tag : BitVec 8) (k rest : List (BitVec 8)) (hk : k.length = 32) :
      e2eParseDjbKeyField tag (tag :: 0x21#8 :: 0x05#8 :: (k ++ rest)) = some (k, rest) := by
    unfold e2eParseDjbKeyField
    simp only [beq_self_eq_true, Bool.true_and, List.length_append, hk, Nat.le_add_right, decide_true, ↓reduceIte]
    rw [List.take_left' hk, List.drop_left' hk]
  have hf4 : e2eParseInnerMsgField t4 = some (m.inner, t5) := by
    unfold e2eParseInnerMsgField; simp only [t4, e2eReadProstVarint_varint, Option.bind_some, List.length_append, Nat.le_add_right, decide_true, ↓reduceIte, List.take_left, List.drop_left]
  rw [hopt]; simp only [Option.bind_some]
  rw [hdjb _ _ _ hbk_len, Option.bind_some, hdjb _ _ _ hid_len, Option.bind_some, hf4, Option.bind_some]
  simp only [t5, t6, t7, t8, e2eParseUint32Field, beq_self_eq_true, ↓reduceIte, e2eReadProstVarint_varint, Option.map_some, Option.bind_some,
    e2eParseKyberCtField, hct_len, le_refl, decide_true, List.take_of_length_le (show m.kyberCt.toList.length ≤ 1568 by pm_omega), hbk_len, hid_len, ↓reduceDIte, Option.some.injEq]
  cases m; simp only [u32_ofNat_toBitVec]; cases ‹Option (BitVec 32)› <;> rfl

theorem e2eDecodePreKeyMsg_bytes (m : PreKeyMessageFields) : e2eDecodePreKeyMsg (wirePrekey :: m.bytes) = some m := by
  unfold e2eDecodePreKeyMsg; rw [e2eDecodePreKeyRaw_bytes m]; simp

theorem eq_bytes_of_e2eDecodePreKeyMsg {bs : List (BitVec 8)} {m : PreKeyMessageFields} (h : e2eDecodePreKeyMsg bs = some m) :
    bs = wirePrekey :: m.bytes := by
  unfold e2eDecodePreKeyMsg at h; cases hr : e2eDecodePreKeyRaw bs with
  | none => simp [hr] at h
  | some m' => simp only [hr] at h; split_ifs at h with heq; cases h; exact beq_iff_eq.mp heq

theorem inner_len_lt_bytes (m : PreKeyMessageFields) : m.inner.length < (wirePrekey :: m.bytes).length := by
  rw [m_bytes_expand]; simp only [List.length_cons, List.length_append]; pm_omega

/-! ## 2. Pure byte-step parser (`Core4`, `PkSt`, `pkStep`, `runFrom`) -/

@[expose] def expLo  : Nat := 0x1a05211200084403
@[expose] def expMid : Nat := 0x0030002800220521
@[expose] def expHi  : Nat := 0x0000080ca1420038
@[expose] def pkExpByte (st : Nat) : Nat :=
  ((if st < 8 then expLo else if st < 16 then expMid else expHi) >>> ((st &&& 7) <<< 3)) &&& 255
@[expose] def pkIsVar (st : Nat) : Bool := ((174088 >>> st) &&& 1) == 1
@[expose] def pkIs69 (st : Nat) : Bool := ((576 >>> st) &&& 1) == 1

/-- Control-flow registers `(xD = st, xS = 9 * pos, xP = acc, xF = vp)` of the parser loop. -/
structure Core4 where
  st : Nat
  pos : Nat
  acc : Nat
  vp : Nat
  deriving DecidableEq

/-- Full pure state of the parser loop (`core` + 10 scratch output slots `hp + 0 .. hp + 9`). -/
structure PkSt where
  core : Core4
  slots : Nat → Nat

@[expose] def init4 : Core4 := ⟨0, 0, 0, 1⟩
@[expose] def PkSt.init (m0 : Nat → Nat) (hp : Nat) : PkSt :=
  { core := init4, slots := Function.update (Function.update (fun j => m0 (hp + j)) 0 0) 1 0 }

/-- Single-iteration transition on `PkSt`. -/
@[expose] def pkStep (N_c : Nat) (bs : List (BitVec 8)) (s : PkSt) : PkSt :=
  let q := s.core
  if _hpos : q.pos < N_c then
    if hbs : q.pos < bs.length then
      let b := (bs[q.pos]'hbs).toNat
      if pkIsVar q.st then
        let d := b % 128; let cont := b / 128; let cap := if q.st = 11 then N_c else 4294967295
        if (cap - q.acc) / q.vp < d then { s with core := { q with st := 23 } }
        else
          let acc1 := q.acc + d * q.vp; let pos1 := q.pos + 1
          if cont = 1 then
            if (cap - acc1) / 128 < q.vp then ⟨⟨23, pos1, acc1, q.vp⟩, s.slots⟩
            else ⟨⟨q.st, pos1, acc1, q.vp * 128⟩, s.slots⟩
          else if 1 < q.vp ∧ d = 0 then ⟨⟨23, pos1, acc1, q.vp⟩, s.slots⟩
          else
            let sl1 := Function.update s.slots (q.st / 2) acc1
            if q.st = 11 then
              if N_c - pos1 < acc1 then ⟨⟨23, pos1, acc1, q.vp⟩, sl1⟩
              else ⟨⟨12, pos1 + acc1, 0, 1⟩, Function.update sl1 4 (9 * pos1)⟩
            else ⟨⟨q.st + 1, pos1, 0, 1⟩, sl1⟩
      else if q.st = 2 then
        if b = 8 then ⟨{ q with st := 3, pos := q.pos + 1 }, Function.update s.slots 0 1⟩
        else { s with core := { q with st := 4 } }
      else if b = pkExpByte q.st then
        let pos1 := q.pos + 1; let rem1 := N_c - pos1
        if pkIs69 q.st then
          if rem1 < 32 then ⟨{ q with st := 23, pos := pos1 }, s.slots⟩
          else ⟨{ q with st := q.st + 1, pos := pos1 + 32 }, Function.update s.slots (q.st / 3) (9 * pos1)⟩
        else if q.st = 21 then
          if rem1 = 1568 then ⟨{ q with st := 22, pos := N_c }, Function.update s.slots 9 (9 * pos1)⟩
          else ⟨{ q with st := 23, pos := pos1 }, s.slots⟩
        else ⟨{ q with st := q.st + 1, pos := pos1 }, s.slots⟩
      else { s with core := { q with st := 23 } }
    else { s with core := { q with st := 23 } }
  else { s with core := { q with st := 23 } }

/-- Fuel-bounded execution of `pkStep` until `21 < s.core.st`. -/
@[expose] def runFrom : Nat → Nat → List (BitVec 8) → PkSt → PkSt
  | 0, _, _, s => s
  | F + 1, N_c, bs, s => if 21 < s.core.st then s else runFrom F N_c bs (pkStep N_c bs s)

/-! ## 3. Well-formedness, potential bound (`≤ 43 + N_c / 128`), and `runFrom` -/

private def Core4.wf (N_c : Nat) (q : Core4) : Prop :=
  q.st ≤ 23 ∧ q.pos ≤ N_c ∧ 1 ≤ q.vp ∧ q.acc ≤ max 4294967295 N_c ∧ q.vp ≤ max 4294967295 N_c ∧
  (pkIsVar q.st = true ∧ 1 < q.vp → q.vp ≤ if q.st = 11 then N_c else 4294967295) ∧
  (pkIsVar q.st = true → q.acc < q.vp) ∧ (pkIsVar q.st = false ∧ q.st ≤ 21 → q.acc = 0 ∧ q.vp = 1)

private theorem wf_mk {N_c st pos acc vp : Nat}
    (h1 : st ≤ 23) (h2 : pos ≤ N_c) (h3 : 1 ≤ vp) (h4 : acc ≤ max 4294967295 N_c) (h5 : vp ≤ max 4294967295 N_c)
    (h6 : pkIsVar st = true ∧ 1 < vp → vp ≤ if st = 11 then N_c else 4294967295)
    (h7 : pkIsVar st = true → acc < vp) (h8 : pkIsVar st = false ∧ st ≤ 21 → acc = 0 ∧ vp = 1) :
    (Core4.mk st pos acc vp).wf N_c := ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

private theorem wf_fail {N_c pos acc vp : Nat} (hp : pos ≤ N_c) (hv1 : 1 ≤ vp)
    (ha : acc ≤ max 4294967295 N_c) (hv : vp ≤ max 4294967295 N_c) : (Core4.mk 23 pos acc vp).wf N_c :=
  wf_mk le_rfl hp hv1 ha hv (by rintro ⟨h, -⟩; simp [pkIsVar] at h) (by intro h; simp [pkIsVar] at h) (by rintro ⟨-, h⟩; pm_omega)

private theorem wf_idle (N_c st pos : Nat) (hst : st ≤ 21) (hnv : pkIsVar st = false) (hpos : pos ≤ N_c) :
    (Core4.mk st pos 0 1).wf N_c :=
  wf_mk (by pm_omega) hpos le_rfl (Nat.zero_le _) (le_trans (by decide : 1 ≤ 4294967295) (Nat.le_max_left _ _))
    (by rintro ⟨-, h⟩; pm_omega) (by intro h; rw [hnv] at h; cases h) (fun _ => ⟨rfl, rfl⟩)

private theorem wf_var0 (N_c st pos : Nat) (hst : st ≤ 21) (hv : pkIsVar st = true) (hpos : pos ≤ N_c) :
    (Core4.mk st pos 0 1).wf N_c :=
  wf_mk (by pm_omega) hpos le_rfl (Nat.zero_le _) (le_trans (by decide : 1 ≤ 4294967295) (Nat.le_max_left _ _))
    (by rintro ⟨-, h⟩; pm_omega) (fun _ => by decide) (by rintro ⟨h, -⟩; rw [hv] at h; cases h)

private def u32Rem (vp : Nat) : Nat :=
  if vp ≤ 1 then 5 else if vp ≤ 128 then 4 else if vp ≤ 16384 then 3 else if vp ≤ 2097152 then 2 else if vp ≤ 33554431 then 1 else 0

private def pkPot4 (N_c : Nat) (q : Core4) : Nat :=
  if 21 < q.st then 0
  else (22 - q.st) + (if q.st ≤ 3 then 5 else 0) + (if q.st ≤ 11 then N_c / 128 + 1 else 0) +
    (if q.st ≤ 13 then 5 else 0) + (if q.st ≤ 15 then 5 else 0) + (if q.st ≤ 17 then 5 else 0) -
    (if q.st = 3 ∨ q.st = 13 ∨ q.st = 15 ∨ q.st = 17 then 5 - u32Rem q.vp
     else if q.st = 11 then min (N_c / 128 + 1) (if q.vp ≤ 1 then 0 else q.vp / 128 + 1) else 0)

private theorem u32Rem_le (vp : Nat) : u32Rem vp ≤ 5 := by unfold u32Rem; split_ifs <;> pm_omega
private theorem u32Rem_mul128 {vp : Nat} (_h1 : 1 ≤ vp) (hcap : vp * 128 ≤ 4294967295) : u32Rem (vp * 128) < u32Rem vp := by unfold u32Rem; split_ifs <;> pm_omega
private theorem pkPot4_init (N_c : Nat) : pkPot4 N_c init4 = 43 + N_c / 128 := by unfold pkPot4 init4 u32Rem; simp; pm_omega
private theorem pkPot4_le_init (N_c st pos acc : Nat) : pkPot4 N_c ⟨st, pos, acc, 1⟩ ≤ 43 + N_c / 128 := by unfold pkPot4; dsimp only; split_ifs <;> pm_omega
private theorem pkPot4_pos {N_c : Nat} {q : Core4} (hst : q.st ≤ 21) : 1 ≤ pkPot4 N_c q := by
  unfold pkPot4; have := u32Rem_le q.vp; have := Nat.min_le_left (N_c / 128 + 1) (if q.vp ≤ 1 then 0 else q.vp / 128 + 1); rw [ite_eq_right (by pm_omega)]; split_ifs <;> pm_omega
private theorem isVar_iff_cases {st : Nat} (hst : st ≤ 21) : pkIsVar st = true ↔ st = 3 ∨ st = 11 ∨ st = 13 ∨ st = 15 ∨ st = 17 := by
  have hlt : st < 22 := by pm_omega
  clear hst; revert hlt; decide +revert
private theorem is69_iff_cases {st : Nat} (hst : st ≤ 21) : pkIs69 st = true ↔ st = 6 ∨ st = 9 := by
  have hlt : st < 22 := by pm_omega
  clear hst; revert hlt; decide +revert

private theorem pkStep_wf_and_pot {N_c : Nat} (bs : List (BitVec 8)) (hN : bs.length = N_c)
    {s : PkSt} (hst : s.core.st ≤ 21) (hwf : s.core.wf N_c) :
    (pkStep N_c bs s).core.wf N_c ∧ pkPot4 N_c (pkStep N_c bs s).core < pkPot4 N_c s.core := by
  rcases s with ⟨⟨st, pos, acc, vp⟩, slots⟩
  obtain ⟨-, hpos_le, hvp1, hacc_m, hvp_m, -, hvar_lt, hnvar⟩ := hwf; dsimp only at hst hpos_le hvp1 hacc_m hvp_m hvar_lt hnvar ⊢
  have hpot_pos := pkPot4_pos (N_c := N_c) (q := ⟨st, pos, acc, vp⟩) hst
  have hfail : ∀ p a v, p ≤ N_c → 1 ≤ v → a ≤ max 4294967295 N_c → v ≤ max 4294967295 N_c →
      (Core4.mk 23 p a v).wf N_c ∧ pkPot4 N_c ⟨23, p, a, v⟩ < pkPot4 N_c ⟨st, pos, acc, vp⟩ :=
    fun p a v hp hv1 ha hv => ⟨wf_fail hp hv1 ha hv, by rw [show pkPot4 N_c ⟨23, p, a, v⟩ = 0 from rfl]; pm_omega⟩
  unfold pkStep; dsimp only; by_cases hpos : pos < N_c
  · have hbs : pos < bs.length := hN ▸ hpos; simp only [hpos, hbs, ↓reduceDIte]
    by_cases hv : pkIsVar st = true
    · rw [ite_eq_left hv]; have hv_cases := (isVar_iff_cases hst).mp hv; have hacc_vp := hvar_lt hv
      have hd128 : (bs[pos]'hbs).toNat % 128 < 128 := Nat.mod_lt _ (by norm_num)
      set d := (bs[pos]'hbs).toNat % 128; set cap := if st = 11 then N_c else 4294967295
      have hcap_m : cap ≤ max 4294967295 N_c := by dsimp only [cap]; split_ifs <;> [exact Nat.le_max_right _ _; exact Nat.le_max_left _ _]
      split_ifs with hq1 hc1 hq2 hcan h11 hrem
      · exact hfail pos acc vp hpos_le hvp1 hacc_m hvp_m
      all_goals
        have hmul1 : d * vp ≤ cap - acc := (Nat.le_div_iff_mul_le hvp1).mp (by pm_omega)
        have hacc1_m : acc + d * vp ≤ max 4294967295 N_c := by
          by_cases hle : acc ≤ cap
          · exact le_trans (by pm_omega) hcap_m
          · have hd0 : d = 0 := by rw [show cap - acc = 0 by pm_omega, Nat.zero_div] at hq1; pm_omega
            simpa [hd0] using hacc_m
      · exact hfail (pos + 1) _ vp (by pm_omega) hvp1 hacc1_m hvp_m
      · have hacc1_lt : acc + d * vp < vp * 128 := by nlinarith
        have hvp128_cap : vp * 128 ≤ cap := le_trans ((Nat.le_div_iff_mul_le (by norm_num)).mp (by pm_omega)) (Nat.sub_le cap (acc + d * vp))
        refine ⟨wf_mk (by pm_omega) (by pm_omega) (by pm_omega) hacc1_m (le_trans hvp128_cap hcap_m) (fun _ => hvp128_cap) (fun _ => hacc1_lt) (by rintro ⟨h, -⟩; rw [hv] at h; cases h), ?_⟩
        rcases hv_cases with rfl | rfl | rfl | rfl | rfl
        case inr.inl =>
          dsimp only [cap] at hvp128_cap; rw [ite_eq_left rfl] at hvp128_cap
          unfold pkPot4; simp [Nat.mul_div_cancel vp (by norm_num : 0 < 128)]; split_ifs <;> pm_omega
        all_goals
          dsimp only [cap] at hvp128_cap; rw [ite_eq_right (by decide)] at hvp128_cap
          have := u32Rem_mul128 hvp1 hvp128_cap; have := u32Rem_le vp; unfold pkPot4; simp; pm_omega
      · exact hfail (pos + 1) _ vp (by pm_omega) hvp1 hacc1_m hvp_m
      · exact hfail (pos + 1) _ vp (by pm_omega) hvp1 hacc1_m hvp_m
      · have := Nat.min_le_left (N_c / 128 + 1) (if vp ≤ 1 then 0 else vp / 128 + 1)
        exact ⟨wf_idle N_c 12 _ (by decide) (by decide) (by pm_omega), by unfold pkPot4; simp [h11]; split_ifs <;> pm_omega⟩
      · have := u32Rem_le vp
        rcases hv_cases with rfl | h | rfl | rfl | rfl
        case inr.inl => exact (h11 h).elim
        all_goals exact ⟨wf_idle N_c _ (pos + 1) (by decide) (by decide) (by pm_omega), by unfold pkPot4; simp; pm_omega⟩
    · rw [ite_eq_right hv]; obtain ⟨rfl, rfl⟩ := hnvar ⟨Bool.eq_false_iff.mpr hv, hst⟩
      split_ifs with hst2 hb8 hexp h69 hr32 h21 hr1568
      · exact ⟨wf_var0 N_c 3 (pos + 1) (by decide) (by decide) (by pm_omega), by unfold pkPot4 u32Rem; simp [hst2]⟩
      · exact ⟨wf_idle N_c 4 pos (by decide) (by decide) hpos_le, by unfold pkPot4; simp [hst2]⟩
      · exact hfail (pos + 1) 0 1 (by pm_omega) hvp1 hacc_m hvp_m
      · rcases (is69_iff_cases hst).mp h69 with rfl | rfl <;> exact ⟨wf_idle N_c _ _ (by decide) (by decide) (by pm_omega), by unfold pkPot4; simp⟩
      · exact ⟨wf_mk (by decide) le_rfl hvp1 hacc_m hvp_m (by rintro ⟨h, -⟩; simp [pkIsVar] at h) (by intro h; simp [pkIsVar] at h) (by rintro ⟨-, h⟩; pm_omega), hpot_pos⟩
      · exact hfail (pos + 1) 0 1 (by pm_omega) hvp1 hacc_m hvp_m
      · refine ⟨wf_mk (by pm_omega) (by pm_omega) hvp1 hacc_m hvp_m (by rintro ⟨-, h⟩; pm_omega) (fun _ => by pm_omega) (fun _ => ⟨rfl, rfl⟩), ?_⟩
        have hst21 : st < 21 := by pm_omega
        unfold pkPot4 u32Rem; interval_cases st <;> simp; pm_omega
      · exact hfail pos 0 1 hpos_le hvp1 hacc_m hvp_m
  · simp only [hpos, ↓reduceDIte]; exact hfail pos acc vp hpos_le hvp1 hacc_m hvp_m

private theorem runFrom_irrel {N_c : Nat} (bs : List (BitVec 8)) (hN : bs.length = N_c) :
    ∀ (F1 F2 : Nat) (s : PkSt), s.core.wf N_c → pkPot4 N_c s.core ≤ F1 → pkPot4 N_c s.core ≤ F2 →
      runFrom F1 N_c bs s = runFrom F2 N_c bs s
  | 0, F2, s, _, h1, _ => by
    by_cases hgt : 21 < s.core.st
    · cases F2 <;> simp [runFrom, hgt]
    · have := pkPot4_pos (N_c := N_c) (by pm_omega : s.core.st ≤ 21); pm_omega
  | F1 + 1, 0, s, _, _, h2 => by
    by_cases hgt : 21 < s.core.st
    · simp [runFrom, hgt]
    · have := pkPot4_pos (N_c := N_c) (by pm_omega : s.core.st ≤ 21); pm_omega
  | F1 + 1, F2 + 1, s, hwf, h1, h2 => by
    simp only [runFrom]; split_ifs with hgt
    · rfl
    · obtain ⟨hwf', hlt⟩ := pkStep_wf_and_pot bs hN (by pm_omega) hwf; exact runFrom_irrel bs hN F1 F2 _ hwf' (by pm_omega) (by pm_omega)

private theorem runFrom_step {F N_c : Nat} {bs : List (BitVec 8)} (hN : bs.length = N_c)
    {s : PkSt} (hst : s.core.st ≤ 21) (hwf : s.core.wf N_c) (hF : pkPot4 N_c s.core ≤ F) :
    runFrom F N_c bs s = runFrom F N_c bs (pkStep N_c bs s) := by
  obtain ⟨hwf', hlt⟩ := pkStep_wf_and_pot bs hN hst hwf; cases F with
  | zero => have := pkPot4_pos (N_c := N_c) hst; pm_omega
  | succ F => rw [runFrom, ite_eq_right (by pm_omega)]; exact runFrom_irrel bs hN F (F + 1) _ hwf' (by pm_omega) (by pm_omega)

private theorem runFrom_halt {F N_c : Nat} {bs : List (BitVec 8)} {s : PkSt} (hgt : 21 < s.core.st) :
    runFrom F N_c bs s = s := by cases F <;> simp [runFrom, hgt]

private theorem runFrom_iter_spec {N_c : Nat} (bs : List (BitVec 8)) (hN : bs.length = N_c) :
    ∀ (F : Nat) (s : PkSt), s.core.wf N_c → pkPot4 N_c s.core ≤ F →
      ∃ K ≤ F, runFrom F N_c bs s = (pkStep N_c bs)^[K] s ∧
        (∀ j, j < K → (((pkStep N_c bs)^[j] s).core.st ≤ 21 ∧ ((pkStep N_c bs)^[j] s).core.wf N_c)) ∧
        21 < ((pkStep N_c bs)^[K] s).core.st ∧ ((pkStep N_c bs)^[K] s).core.wf N_c
  | 0, s, hwf, hF => ⟨0, le_rfl, rfl, fun _ hj => by pm_omega,
      by simp only [Function.iterate_zero_apply]; by_contra hle; have := pkPot4_pos (N_c := N_c) (by pm_omega : s.core.st ≤ 21); pm_omega, hwf⟩
  | F + 1, s, hwf, hF => by
    by_cases hgt : 21 < s.core.st
    · exact ⟨0, Nat.zero_le _, by simp [runFrom, hgt], fun _ hj => by pm_omega, hgt, hwf⟩
    · obtain ⟨hwf', hlt⟩ := pkStep_wf_and_pot bs hN (by pm_omega) hwf
      obtain ⟨K, hKle, hrun, hmid, hend, hwf_end⟩ := runFrom_iter_spec bs hN F (pkStep N_c bs s) hwf' (by pm_omega)
      refine ⟨K + 1, by pm_omega, by rw [Function.iterate_succ_apply, runFrom, ite_eq_right hgt, hrun], fun j hj => ?_,
        by rw [Function.iterate_succ_apply]; exact hend, by rw [Function.iterate_succ_apply]; exact hwf_end⟩
      rcases j with _ | j
      · simp only [Function.iterate_zero_apply]; exact ⟨by pm_omega, hwf⟩
      · simpa [Function.iterate_succ_apply] using hmid j (by pm_omega)

/-! ## 4. Exact correspondence between `runFrom` and `e2eDecodePreKeyMsg` -/

private theorem drop_eq_cons_iff {α : Type} (l : List α) (pos : Nat) (x : α) (tail : List α) :
    l.drop pos = x :: tail ↔ ∃ h : pos < l.length, l[pos]'h = x ∧ l.drop (pos + 1) = tail := by
  constructor
  · intro hd
    have hlt : pos < l.length := by by_contra hge; rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt hge)] at hd; cases hd
    have := List.drop_eq_getElem_cons hlt; rw [hd] at this; exact ⟨hlt, (List.cons.inj this).1.symm, (List.cons.inj this).2.symm⟩
  · rintro ⟨hlt, rfl, rfl⟩; exact List.drop_eq_getElem_cons hlt

private theorem drop_take_of_drop_append {α : Type} {l a b : List α} {pos : Nat}
    (hpos : pos ≤ l.length) (h : l.drop pos = a ++ b) :
    pos + a.length ≤ l.length ∧ (l.drop pos).take a.length = a ∧ l.drop (pos + a.length) = b := by
  have hlen : (l.drop pos).length = a.length + b.length := by rw [h, List.length_append]
  rw [List.length_drop] at hlen; exact ⟨by pm_omega, by rw [h, List.take_left], by rw [← List.drop_drop, h, List.drop_left]⟩

private theorem halt23 {F N_c : Nat} {bs : List (BitVec 8)} {s : PkSt}
    (h23 : s.core.st = 23) (hok : (runFrom F N_c bs s).core.st = 22) : False := by
  rw [runFrom_halt (by pm_omega), h23] at hok; pm_omega

private theorem runFrom_varint_fwd {F N_c : Nat} {bs : List (BitVec 8)} (hN : bs.length = N_c)
    {st : Nat} (hst : st = 3 ∨ st = 11 ∨ st = 13 ∨ st = 15 ∨ st = 17) (hi : Nat) :
    ∀ (pos acc vp : Nat) (slots : Nat → Nat) (rest : List (BitVec 8)),
      bs.drop pos = varint hi ++ rest → 1 ≤ vp → acc < vp →
      acc + hi * vp ≤ (if st = 11 then N_c else 4294967295) → (1 < vp → 0 < hi) →
      (1 < vp → vp ≤ (if st = 11 then N_c else 4294967295)) →
      (st = 11 → pos + (varint hi).length + (acc + hi * vp) ≤ N_c) → pkPot4 N_c ⟨st, pos, acc, vp⟩ ≤ F →
      runFrom F N_c bs ⟨⟨st, pos, acc, vp⟩, slots⟩ =
        runFrom F N_c bs (let v := acc + hi * vp; let p' := pos + (varint hi).length; let sl1 := Function.update slots (st / 2) v
          if st = 11 then ⟨⟨12, p' + v, 0, 1⟩, Function.update sl1 4 (9 * p')⟩ else ⟨⟨st + 1, p', 0, 1⟩, sl1⟩) := by
  induction hi using Nat.strongRecOn with
  | ind hi ih =>
    intro pos acc vp slots rest hdrop hvp1 hacc_lt hcap hpos_hi hvpCap hrem11 hF
    have hv : pkIsVar st = true := by rcases hst with rfl | rfl | rfl | rfl | rfl <;> decide
    have hst_le : st ≤ 21 := by rcases hst with rfl | rfl | rfl | rfl | rfl <;> pm_omega
    let cap := if st = 11 then N_c else 4294967295
    have hcap_m : cap ≤ max 4294967295 N_c := by dsimp only [cap]; split_ifs <;> [exact Nat.le_max_right _ _; exact Nat.le_max_left _ _]
    have hvp_m : vp ≤ max 4294967295 N_c := by
      by_cases h1 : 1 < vp
      · exact le_trans (hvpCap h1) hcap_m
      · exact le_trans (by pm_omega : vp ≤ 4294967295) (Nat.le_max_left _ _)
    have mkWf : ∀ hpos : pos < bs.length, (Core4.mk st pos acc vp).wf N_c := fun hpos =>
      wf_mk (by pm_omega) (by pm_omega) hvp1 (le_trans (by pm_omega) hcap_m) hvp_m (fun ⟨_, h1⟩ => hvpCap h1) (fun _ => hacc_lt) (by rintro ⟨h, -⟩; rw [hv] at h; cases h)
    by_cases hlt : hi < 128
    · rw [prost_varint_lt hlt, List.singleton_append] at hdrop
      obtain ⟨hpos_lt, hb_eq, _⟩ := (drop_eq_cons_iff bs pos _ rest).mp hdrop
      rw [runFrom_step hN hst_le (mkWf hpos_lt) hF]
      have htn : (bs[pos]'hpos_lt).toNat = hi := by rw [hb_eq]; exact Nat.mod_eq_of_lt (by pm_omega)
      have hq1 : ¬ ((cap - acc) / vp < hi) := not_lt.mpr ((Nat.le_div_iff_mul_le hvp1).mpr (by pm_omega))
      have hcan : ¬ (1 < vp ∧ hi = 0) := fun ⟨h1, h0⟩ => by have := hpos_hi h1; pm_omega
      congr 1; unfold pkStep; dsimp only [cap] at hq1 ⊢
      simp only [show pos < N_c by pm_omega, hpos_lt, ↓reduceDIte, hv, ↓reduceIte, htn, Nat.mod_eq_of_lt hlt, hq1,
        show hi / 128 ≠ 1 by pm_omega, hcan, prost_varint_lt hlt, List.length_singleton]
      by_cases h11 : st = 11
      · have hrem_ok : ¬ (N_c - (pos + 1) < acc + hi * vp) := by have := hrem11 h11; rw [prost_varint_lt hlt, List.length_singleton] at this; pm_omega
        simp only [h11, ↓reduceIte, hrem_ok]
      · simp only [h11, ↓reduceIte]
    · have hge : 128 ≤ hi := by pm_omega
      rw [prost_varint_ge hge, List.cons_append] at hdrop
      obtain ⟨hpos_lt, hb_eq, hdrop'⟩ := (drop_eq_cons_iff bs pos _ _).mp hdrop
      have harith : acc + hi % 128 * vp + hi / 128 * (vp * 128) = acc + hi * vp := by
        have hdm := Nat.div_add_mod hi 128
        calc acc + hi % 128 * vp + hi / 128 * (vp * 128) = acc + (128 * (hi / 128) + hi % 128) * vp := by ring
          _ = acc + hi * vp := by rw [hdm]
      have hmul_pos : vp * 128 ≤ hi / 128 * (vp * 128) := by simpa using Nat.mul_le_mul_right (vp * 128) (show 1 ≤ hi / 128 by pm_omega)
      have hwf := mkWf hpos_lt; have hpot' := (pkStep_wf_and_pot bs hN (s := ⟨⟨st, pos, acc, vp⟩, slots⟩) hst_le hwf).2
      rw [runFrom_step hN hst_le hwf hF]
      have htn : (bs[pos]'hpos_lt).toNat = hi % 128 + 128 := by rw [hb_eq]; exact Nat.mod_eq_of_lt (by pm_omega)
      have hq1 : ¬ ((cap - acc) / vp < hi % 128) := not_lt.mpr ((Nat.le_div_iff_mul_le hvp1).mpr (by pm_omega))
      have hq2 : ¬ ((cap - (acc + hi % 128 * vp)) / 128 < vp) := not_lt.mpr ((Nat.le_div_iff_mul_le (by norm_num)).mpr (by pm_omega))
      have hstep : pkStep N_c bs ⟨⟨st, pos, acc, vp⟩, slots⟩ = ⟨⟨st, pos + 1, acc + hi % 128 * vp, vp * 128⟩, slots⟩ := by
        unfold pkStep; dsimp only [cap] at hq1 hq2
        simp only [show pos < N_c by pm_omega, hpos_lt, ↓reduceDIte, hv, ↓reduceIte, htn, show (hi % 128 + 128) % 128 = hi % 128 by pm_omega,
          show (hi % 128 + 128) / 128 = 1 by pm_omega, hq1, hq2]
      rw [hstep] at hpot' ⊢; dsimp only at hpot'
      have hlen_eq : pos + 1 + (varint (hi / 128)).length = pos + (varint hi).length := by rw [prost_varint_ge hge, List.length_cons]; pm_omega
      rw [ih (hi / 128) (by pm_omega) (pos + 1) (acc + hi % 128 * vp) (vp * 128) slots rest hdrop' (by pm_omega)
        (by have := Nat.mod_lt hi (by norm_num : 0 < 128); nlinarith) (by pm_omega) (fun _ => by pm_omega)
        (fun _ => by dsimp only [cap] at *; pm_omega) (fun h11 => by rw [hlen_eq, harith]; exact hrem11 h11) (by pm_omega)]
      simp only [harith, hlen_eq]

private theorem runFrom_varint_inv {F N_c : Nat} {bs : List (BitVec 8)} (hN : bs.length = N_c)
    {st : Nat} (hst : st = 3 ∨ st = 11 ∨ st = 13 ∨ st = 15 ∨ st = 17) :
    ∀ (rem pos acc vp : Nat) (slots : Nat → Nat),
      N_c - pos = rem → (Core4.mk st pos acc vp).wf N_c → pkPot4 N_c ⟨st, pos, acc, vp⟩ ≤ F →
      (runFrom F N_c bs ⟨⟨st, pos, acc, vp⟩, slots⟩).core.st = 22 →
      ∃ (hi : Nat), let n := acc + hi * vp; let cap := if st = 11 then N_c else 4294967295
        n ≤ cap ∧ (1 < vp → 0 < hi) ∧ bs.drop pos = varint hi ++ bs.drop (pos + (varint hi).length) ∧
        if st = 11 then pos + (varint hi).length + n ≤ N_c ∧
          runFrom F N_c bs ⟨⟨st, pos, acc, vp⟩, slots⟩ = runFrom F N_c bs ⟨⟨12, pos + (varint hi).length + n, 0, 1⟩, Function.update (Function.update slots 5 n) 4 (9 * (pos + (varint hi).length))⟩
        else runFrom F N_c bs ⟨⟨st, pos, acc, vp⟩, slots⟩ = runFrom F N_c bs ⟨⟨st + 1, pos + (varint hi).length, 0, 1⟩, Function.update slots (st / 2) n⟩ := by
  intro rem; induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro pos acc vp slots hrem hwf hF hok
    have hv : pkIsVar st = true := by rcases hst with rfl | rfl | rfl | rfl | rfl <;> decide
    have hst_le : st ≤ 21 := by rcases hst with rfl | rfl | rfl | rfl | rfl <;> pm_omega
    obtain ⟨hwf', hpot'⟩ := pkStep_wf_and_pot bs hN (s := ⟨⟨st, pos, acc, vp⟩, slots⟩) hst_le hwf
    rw [runFrom_step hN hst_le hwf hF] at hok ⊢
    by_cases hpos : pos < N_c
    · have hbs : pos < bs.length := hN ▸ hpos; let b := bs[pos]'hbs; have hb256 : b.toNat < 256 := b.isLt
      let d := b.toNat % 128; let cap := if st = 11 then N_c else 4294967295
      obtain ⟨-, hpos_le, hvp1, -, -, hvp_cap, hacc_lt, -⟩ := hwf; dsimp only at hpos_le hvp1 hvp_cap hacc_lt
      by_cases hq1 : (cap - acc) / vp < d
      · exact (halt23 (by unfold pkStep; dsimp only [b, d, cap] at hq1; simp [hpos, hbs, hv, hq1]) hok).elim
      · have hmul1 : d * vp ≤ cap - acc := (Nat.le_div_iff_mul_le hvp1).mp (by pm_omega)
        have hacc_le : acc ≤ cap := by
          have := hacc_lt hv
          by_cases h1 : 1 < vp
          · have := hvp_cap ⟨hv, h1⟩; dsimp only [cap]; pm_omega
          · dsimp only [cap]; pm_omega
        by_cases hc1 : b.toNat / 128 = 1
        · by_cases hq2 : (cap - (acc + d * vp)) / 128 < vp
          · exact (halt23 (by unfold pkStep; dsimp only [b, d, cap] at hq1 hc1 hq2; simp [hpos, hbs, hv, hq1, hc1, hq2]) hok).elim
          · have hstep_eq : pkStep N_c bs ⟨⟨st, pos, acc, vp⟩, slots⟩ = ⟨⟨st, pos + 1, acc + d * vp, vp * 128⟩, slots⟩ := by
              unfold pkStep; dsimp only [b, d, cap] at hq1 hc1 hq2 ⊢; simp [hpos, hbs, hv, hq1, hc1, hq2]
            rw [hstep_eq] at hok hwf' hpot' ⊢; dsimp only at hpot'
            obtain ⟨hi', hn_le, hpos_hi', hdrop', hrest⟩ := ih (N_c - (pos + 1)) (by pm_omega) (pos + 1) (acc + d * vp) (vp * 128) slots rfl hwf' (by pm_omega) hok
            have hhi'_pos : 0 < hi' := hpos_hi' (by pm_omega); have hd128 : d < 128 := Nat.mod_lt _ (by norm_num)
            have hge : 128 ≤ d + 128 * hi' := by pm_omega
            have hdiv : (d + 128 * hi') / 128 = hi' := by pm_omega
            have hn_eq : acc + (d + 128 * hi') * vp = acc + d * vp + hi' * (vp * 128) := by ring
            have hl_eq : pos + (varint (d + 128 * hi')).length = pos + 1 + (varint hi').length := by rw [prost_varint_ge hge, hdiv, List.length_cons]; pm_omega
            refine ⟨d + 128 * hi', by change acc + _ ≤ cap; rw [hn_eq]; exact hn_le, fun _ => by pm_omega, ?_, ?_⟩
            · have hbv : BitVec.ofNat 8 ((d + 128 * hi') % 128 + 128) = b := BitVec.eq_of_toNat_eq (by rw [show (d + 128 * hi') % 128 = d by pm_omega, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by pm_omega)]; dsimp only [d]; pm_omega)
              rw [List.drop_eq_getElem_cons hbs, prost_varint_ge hge, hbv, hdiv, List.cons_append, List.length_cons, show pos + ((varint hi').length + 1) = pos + 1 + (varint hi').length by pm_omega]
              exact congrArg (b :: ·) hdrop'
            · rw [hl_eq, hn_eq]; exact hrest
        · have hblt : b.toNat < 128 := by pm_omega
          have hd_b : d = b.toNat := Nat.mod_eq_of_lt hblt
          by_cases hcan : 1 < vp ∧ d = 0
          · exact (halt23 (by unfold pkStep; dsimp only [b, d, cap] at hq1 hc1 hcan; simp [hpos, hbs, hv, hc1, hcan]) hok).elim
          · have hbv : BitVec.ofNat 8 d = b := BitVec.eq_of_toNat_eq (by rw [hd_b, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb256])
            have hdrop_d : bs.drop pos = varint d ++ bs.drop (pos + (varint d).length) := by
              rw [prost_varint_lt (hd_b ▸ hblt), hbv, List.length_singleton, List.singleton_append]; exact List.drop_eq_getElem_cons hbs
            refine ⟨d, by pm_omega, fun h1 => by by_contra h0; exact hcan ⟨h1, by pm_omega⟩, hdrop_d, ?_⟩
            by_cases h11 : st = 11
            · rw [ite_eq_left h11]; by_cases hrem1 : N_c - (pos + 1) < acc + d * vp
              · exact (halt23 (by unfold pkStep; dsimp only [b, d, cap] at hq1 hc1 hcan hrem1; rw [h11] at hv hq1; simp only [↓reduceIte] at hq1; simp [hpos, hbs, hv, hq1, hc1, hcan, h11, hrem1]) hok).elim
              · rw [prost_varint_lt (hd_b ▸ hblt), List.length_singleton]; refine ⟨by pm_omega, congrArg (runFrom F N_c bs) ?_⟩
                unfold pkStep; dsimp only [b, d, cap] at hq1 hc1 hcan hrem1 ⊢; rw [h11] at hv hq1; simp only [↓reduceIte] at hq1; simp [hpos, hbs, hv, hq1, hc1, hcan, h11, hrem1]
            · rw [ite_eq_right h11, prost_varint_lt (hd_b ▸ hblt), List.length_singleton]; refine congrArg (runFrom F N_c bs) ?_
              unfold pkStep; dsimp only [b, d, cap] at hq1 hc1 hcan ⊢; rw [ite_eq_right h11] at hq1; simp [hpos, hbs, hv, hq1, hc1, hcan, h11]
    · exact (halt23 (by unfold pkStep; simp [hpos]) hok).elim

private theorem runFrom_exp_step {F N_c : Nat} {bs : List (BitVec 8)} (hN : bs.length = N_c)
    (st : Nat) {pos : Nat} {slots : Nat → Nat} {b : BitVec 8} {rest : List (BitVec 8)}
    (hdrop : bs.drop pos = b :: rest) (hF : 43 + N_c / 128 ≤ F)
    (hb : b = BitVec.ofNat 8 (pkExpByte st) := by decide) (hst : st ≤ 20 := by decide)
    (hnv : pkIsVar st = false := by decide) (hne2 : st ≠ 2 := by decide)
    (hn69 : pkIs69 st = false := by decide) (helt : pkExpByte st < 256 := by decide) :
    runFrom F N_c bs ⟨⟨st, pos, 0, 1⟩, slots⟩ = runFrom F N_c bs ⟨⟨st + 1, pos + 1, 0, 1⟩, slots⟩ := by
  subst hb; obtain ⟨hpos_lt, hb_eq, -⟩ := (drop_eq_cons_iff bs pos _ rest).mp hdrop
  rw [runFrom_step hN (by dsimp only; pm_omega) (wf_idle N_c st pos (by pm_omega) hnv (by pm_omega)) (le_trans (pkPot4_le_init N_c st pos 0) hF)]
  have htn : (bs[pos]'hpos_lt).toNat = pkExpByte st := by rw [hb_eq]; exact Nat.mod_eq_of_lt helt
  unfold pkStep; simp [show pos < N_c by pm_omega, hpos_lt, hnv, hne2, htn, hn69, show st ≠ 21 by pm_omega]

private theorem runFrom_exp_inv {F N_c : Nat} {bs : List (BitVec 8)} (hN : bs.length = N_c)
    (st : Nat) (b : BitVec 8) {pos : Nat} {slots : Nat → Nat} (hpos_le : pos ≤ N_c) (hF : 43 + N_c / 128 ≤ F)
    (hok : (runFrom F N_c bs ⟨⟨st, pos, 0, 1⟩, slots⟩).core.st = 22)
    (hb : BitVec.ofNat 8 (pkExpByte st) = b := by decide) (hst : st ≤ 20 := by decide)
    (hnv : pkIsVar st = false := by decide) (hne2 : st ≠ 2 := by decide)
    (hn69 : pkIs69 st = false := by decide) (helt : pkExpByte st < 256 := by decide) :
    pos < N_c ∧ bs.drop pos = b :: bs.drop (pos + 1) ∧
    (runFrom F N_c bs ⟨⟨st + 1, pos + 1, 0, 1⟩, slots⟩).core.st = 22 := by
  subst hb
  rw [runFrom_step hN (by dsimp only; pm_omega) (wf_idle N_c st pos (by pm_omega) hnv hpos_le) (le_trans (pkPot4_le_init N_c st pos 0) hF)] at hok
  by_cases hpos : pos < N_c
  · have hbs : pos < bs.length := hN ▸ hpos
    by_cases hexp : (bs[pos]'hbs).toNat = pkExpByte st
    · have hbv : bs[pos]'hbs = BitVec.ofNat 8 (pkExpByte st) :=
        BitVec.eq_of_toNat_eq (by rw [hexp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt helt])
      have hstep : pkStep N_c bs ⟨⟨st, pos, 0, 1⟩, slots⟩ = ⟨⟨st + 1, pos + 1, 0, 1⟩, slots⟩ := by
        unfold pkStep; simp [hpos, hbs, hnv, hne2, hexp, hn69, show st ≠ 21 by pm_omega]
      rw [hstep] at hok; exact ⟨hpos, hbv ▸ List.drop_eq_getElem_cons hbs, hok⟩
    · exact (halt23 (by unfold pkStep; simp [hpos, hbs, hnv, hne2, hexp]) hok).elim
  · exact (halt23 (by unfold pkStep; simp [hpos]) hok).elim

private theorem runFrom_djb_step {F N_c : Nat} {bs : List (BitVec 8)} (hN : bs.length = N_c)
    (st : Nat) {pos : Nat} {slots : Nat → Nat} {tag : BitVec 8} {key rest : List (BitVec 8)}
    (hklen : key.length = 32) (hdrop : bs.drop pos = tag :: 0x21#8 :: 0x05#8 :: (key ++ rest))
    (hF : 43 + N_c / 128 ≤ F) (hst : st = 4 ∨ st = 7) (htag : tag = BitVec.ofNat 8 (pkExpByte st) := by decide) :
    pos + 35 ≤ bs.length ∧ (bs.drop (pos + 3)).take 32 = key ∧ bs.drop (pos + 35) = rest ∧
    runFrom F N_c bs ⟨⟨st, pos, 0, 1⟩, slots⟩ =
      runFrom F N_c bs ⟨⟨st + 3, pos + 35, 0, 1⟩, Function.update slots ((st + 2) / 3) (9 * (pos + 3))⟩ := by
  have hd1 := ((drop_eq_cons_iff bs pos _ _).mp hdrop).2.2
  have hd2 := ((drop_eq_cons_iff bs (pos + 1) _ _).mp hd1).2.2
  obtain ⟨hp2, hb2, hd3⟩ := (drop_eq_cons_iff bs (pos + 1 + 1) _ _).mp hd2
  obtain ⟨hkb, htk, hdr⟩ := drop_take_of_drop_append (by pm_omega) hd3; rw [hklen] at hkb htk hdr
  refine ⟨by pm_omega, by simpa [show pos + 1 + 1 + 1 = pos + 3 by pm_omega] using htk,
    by simpa [show pos + 1 + 1 + 1 + 32 = pos + 35 by pm_omega] using hdr, ?_⟩
  rcases hst with rfl | rfl <;> (
    rw [runFrom_exp_step hN _ hdrop hF htag, runFrom_exp_step hN _ hd1 hF,
      runFrom_step hN (by dsimp only; decide) (wf_idle N_c _ _ (by decide) (by decide) (by pm_omega)) (le_trans (pkPot4_le_init N_c _ _ 0) hF)]
    congr 1; unfold pkStep
    simp [show pos + 1 + 1 < N_c by pm_omega, hp2, hb2, pkIsVar, pkExpByte, expLo, expMid, pkIs69,
      show ¬ (N_c - (pos + 1 + 1 + 1) < 32) by pm_omega, show pos + 1 + 1 + 1 = pos + 3 by pm_omega,
      show pos + 3 + 32 = pos + 35 by pm_omega])

private theorem runFrom_djb_inv {F N_c : Nat} {bs : List (BitVec 8)} (hN : bs.length = N_c)
    (st : Nat) (tag : BitVec 8) {pos : Nat} {slots : Nat → Nat} (hpos_le : pos ≤ N_c)
    (hF : 43 + N_c / 128 ≤ F) (hok : (runFrom F N_c bs ⟨⟨st, pos, 0, 1⟩, slots⟩).core.st = 22)
    (hst : st = 4 ∨ st = 7) (htag : BitVec.ofNat 8 (pkExpByte st) = tag := by decide) :
    pos + 35 ≤ N_c ∧ ((bs.drop (pos + 3)).take 32).length = 32 ∧
    bs.drop pos = tag :: 0x21#8 :: 0x05#8 :: ((bs.drop (pos + 3)).take 32 ++ bs.drop (pos + 35)) ∧
    (runFrom F N_c bs ⟨⟨st + 3, pos + 35, 0, 1⟩, Function.update slots ((st + 2) / 3) (9 * (pos + 3))⟩).core.st = 22 := by
  have h1 : st + 1 ≤ 20 ∧ pkIsVar (st + 1) = false ∧ st + 1 ≠ 2 ∧ pkIs69 (st + 1) = false ∧
      BitVec.ofNat 8 (pkExpByte (st + 1)) = 0x21#8 ∧ pkExpByte (st + 1) < 256 := by rcases hst with rfl | rfl <;> decide
  have h0 : st ≤ 20 ∧ pkIsVar st = false ∧ st ≠ 2 ∧ pkIs69 st = false ∧ pkExpByte st < 256 := by rcases hst with rfl | rfl <;> decide
  have h2 : st + 2 ≤ 21 ∧ pkIsVar (st + 2) = false ∧ st ≠ 0 ∧ pkExpByte (st + 2) = 5 ∧ pkIs69 (st + 2) = true := by rcases hst with rfl | rfl <;> decide
  obtain ⟨_, hd0, hok⟩ := runFrom_exp_inv hN st tag hpos_le hF hok htag h0.1 h0.2.1 h0.2.2.1 h0.2.2.2.1 h0.2.2.2.2
  obtain ⟨_, hd1, hok⟩ := runFrom_exp_inv hN (st + 1) 0x21#8 (by pm_omega) hF hok h1.2.2.2.2.1 h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.2
  rw [show st + 1 + 1 = st + 2 by pm_omega] at hok
  rw [runFrom_step hN (by dsimp only; pm_omega) (wf_idle N_c (st + 2) _ h2.1 h2.2.1 (by pm_omega)) (le_trans (pkPot4_le_init N_c _ _ 0) hF)] at hok
  by_cases hp2 : pos + 1 + 1 < N_c
  · have hbs : pos + 1 + 1 < bs.length := hN ▸ hp2
    by_cases hb5 : (bs[pos + 1 + 1]'hbs).toNat = 5
    · by_cases hr32 : N_c - (pos + 1 + 1 + 1) < 32
      · exact (halt23 (by unfold pkStep; simp [hp2, hbs, hb5, hr32, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2]) hok).elim
      · have hstep : pkStep N_c bs ⟨⟨st + 2, pos + 1 + 1, 0, 1⟩, slots⟩ = ⟨⟨st + 3, pos + 35, 0, 1⟩, Function.update slots ((st + 2) / 3) (9 * (pos + 3))⟩ := by
          unfold pkStep; simp [hp2, hbs, hb5, hr32, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2,
            show pos + 1 + 1 + 1 = pos + 3 by pm_omega, show pos + 3 + 32 = pos + 35 by pm_omega, show st + 2 + 1 = st + 3 by pm_omega]
        rw [hstep] at hok; have hbv : bs[pos + 1 + 1]'hbs = 0x05#8 := BitVec.eq_of_toNat_eq (by rw [hb5]; rfl)
        have hsp := List.take_append_drop 32 (bs.drop (pos + 3)); rw [List.drop_drop, show pos + 3 + 32 = pos + 35 by pm_omega] at hsp
        refine ⟨by pm_omega, by simp [List.length_drop, hN]; pm_omega, ?_, hok⟩
        rw [hd0, hd1, List.drop_eq_getElem_cons hbs, hbv, show pos + 1 + 1 + 1 = pos + 3 by pm_omega, hsp]
    · exact (halt23 (by unfold pkStep; simp [hp2, hbs, hb5, h2.2.1, h2.2.2.1, h2.2.2.2.1]) hok).elim
  · exact (halt23 (by unfold pkStep; simp [hp2]) hok).elim

private theorem runFrom_tag_u32_step {F N_c : Nat} {bs : List (BitVec 8)} (hN : bs.length = N_c)
    (st : Nat) (v : BitVec 32) {pos : Nat} {slots : Nat → Nat} {tag : BitVec 8} {rest : List (BitVec 8)}
    (hdrop : bs.drop pos = tag :: (varint v.toNat ++ rest)) (hF : 43 + N_c / 128 ≤ F)
    (htag : tag = BitVec.ofNat 8 (pkExpByte st) := by decide) (hst : st ≤ 20 := by decide)
    (hnv : pkIsVar st = false := by decide) (hne2 : st ≠ 2 := by decide) (hn69 : pkIs69 st = false := by decide)
    (helt : pkExpByte st < 256 := by decide) (hv1 : st + 1 = 3 ∨ st + 1 = 11 ∨ st + 1 = 13 ∨ st + 1 = 15 ∨ st + 1 = 17 := by decide)
    (hne11 : st + 1 ≠ 11 := by decide) :
    bs.drop (pos + 1 + (varint v.toNat).length) = rest ∧
    runFrom F N_c bs ⟨⟨st, pos, 0, 1⟩, slots⟩ =
      runFrom F N_c bs ⟨⟨st + 2, pos + 1 + (varint v.toNat).length, 0, 1⟩, Function.update slots ((st + 1) / 2) v.toNat⟩ := by
  obtain ⟨hp, -, hd1⟩ := (drop_eq_cons_iff bs pos _ _).mp hdrop
  refine ⟨(drop_take_of_drop_append (by pm_omega) hd1).2.2, ?_⟩
  rw [runFrom_exp_step hN st hdrop hF htag hst hnv hne2 hn69 helt]
  simpa [hne11] using runFrom_varint_fwd hN hv1 v.toNat (pos + 1) 0 1 slots rest hd1 le_rfl (by pm_omega)
    (by have := v.isLt; simp [hne11]; pm_omega) (by pm_omega) (by pm_omega) (fun h => (hne11 h).elim)
    (le_trans (pkPot4_le_init N_c (st + 1) (pos + 1) 0) hF)

private theorem runFrom_tag_u32_inv {F N_c : Nat} {bs : List (BitVec 8)} (hN : bs.length = N_c)
    (st : Nat) (tag : BitVec 8) {pos : Nat} {slots : Nat → Nat} (hpos : pos ≤ N_c) (hF : 43 + N_c / 128 ≤ F)
    (hok : (runFrom F N_c bs ⟨⟨st, pos, 0, 1⟩, slots⟩).core.st = 22)
    (htag : BitVec.ofNat 8 (pkExpByte st) = tag := by decide) (hst : st ≤ 20 := by decide)
    (hnv : pkIsVar st = false := by decide) (hne2 : st ≠ 2 := by decide) (hn69 : pkIs69 st = false := by decide)
    (helt : pkExpByte st < 256 := by decide) (hv1 : st + 1 = 3 ∨ st + 1 = 11 ∨ st + 1 = 13 ∨ st + 1 = 15 ∨ st + 1 = 17 := by decide)
    (hne11 : st + 1 ≠ 11 := by decide) (hvv : pkIsVar (st + 1) = true := by decide) :
    ∃ v : Nat, v ≤ 4294967295 ∧ pos + 1 + (varint v).length ≤ N_c ∧
      bs.drop pos = tag :: (varint v ++ bs.drop (pos + 1 + (varint v).length)) ∧
      (runFrom F N_c bs ⟨⟨st + 2, pos + 1 + (varint v).length, 0, 1⟩, Function.update slots ((st + 1) / 2) v⟩).core.st = 22 := by
  obtain ⟨hp, hd0, hok⟩ := runFrom_exp_inv hN st tag hpos hF hok htag hst hnv hne2 hn69 helt
  obtain ⟨v, hv_le, -, hd1, hrest⟩ := runFrom_varint_inv hN hv1 (N_c - (pos + 1)) (pos + 1) 0 1 slots rfl
    (wf_var0 N_c (st + 1) (pos + 1) (by pm_omega) hvv (by pm_omega)) (le_trans (pkPot4_le_init N_c (st + 1) (pos + 1) 0) hF) hok
  simp only [hne11, ↓reduceIte, Nat.zero_add, Nat.mul_one] at hv_le hrest; rw [hrest] at hok
  exact ⟨v, hv_le, by have := (drop_take_of_drop_append (by pm_omega) hd1).1; pm_omega, by rw [hd0, hd1], hok⟩

/-- Full scratch-slot specification at successful completion (`st = 22`). -/
@[expose] def PkParsedSlots (bs : List (BitVec 8)) (m : PreKeyMessageFields)
    (m0 : Nat → Nat) (hp : Nat) (sl : Nat → Nat) : Prop :=
  sl 0 = (match m.opkId with | none => 0 | some _ => 1) ∧
  sl 1 = (match m.opkId with | none => 0 | some v => v.toNat) ∧
  (∃ bkPos, sl 2 = 9 * bkPos ∧ bkPos + 32 ≤ bs.length ∧ (bs.drop bkPos).take 32 = m.baseKey.toList) ∧
  (∃ ikPos, sl 3 = 9 * ikPos ∧ ikPos + 32 ≤ bs.length ∧ (bs.drop ikPos).take 32 = m.idPub.toList) ∧
  (∃ innerPos, sl 4 = 9 * innerPos ∧ innerPos + m.inner.length ≤ bs.length ∧ (bs.drop innerPos).take m.inner.length = m.inner) ∧
  sl 5 = m.inner.length ∧ sl 6 = m.regId.toNat ∧ sl 7 = m.spkId.toNat ∧ sl 8 = m.kpkId.toNat ∧
  (∃ kyberPos, sl 9 = 9 * kyberPos ∧ kyberPos + 1568 = bs.length ∧ (bs.drop kyberPos).take 1568 = m.kyberCt.toList) ∧
  (∀ j, 10 ≤ j → sl j = m0 (hp + j))

private theorem runFrom_pk_bytes {F N_c : Nat} {bs : List (BitVec 8)} (hN : bs.length = N_c)
    (m : PreKeyMessageFields) (hbs_eq : bs = wirePrekey :: m.bytes) (m0 : Nat → Nat) (hp : Nat) (hF : 43 + N_c / 128 ≤ F) :
    let sf := runFrom F N_c bs (PkSt.init m0 hp); sf.core = ⟨22, N_c, 0, 1⟩ ∧ PkParsedSlots bs m m0 hp sf.slots := by
  let t18 := 0x42#8 :: 0xa1#8 :: 0x0c#8 :: 0x08#8 :: m.kyberCt.toList
  let t16 := 0x38#8 :: (varint m.kpkId.toNat ++ t18); let t14 := 0x30#8 :: (varint m.spkId.toNat ++ t16)
  let t12 := 0x28#8 :: (varint m.regId.toNat ++ t14); let t10 := 0x22#8 :: (varint m.inner.length ++ (m.inner ++ t12))
  let t7 := 0x1a#8 :: 0x21#8 :: 0x05#8 :: (m.idPub.toList ++ t10); let t4 := 0x12#8 :: 0x21#8 :: 0x05#8 :: (m.baseKey.toList ++ t7)
  have hd0 : bs.drop 0 = 3#8 :: 0x44#8 :: (uint32Field 1 m.opkId ++ t4) := by
    rw [List.drop_zero, hbs_eq, m_bytes_expand]; simp only [t4, t7, t10, t12, t14, t16, t18, List.cons_append, List.append_assoc]
  have hd1 := ((drop_eq_cons_iff bs 0 _ _).mp hd0).2.2; have hd2 := ((drop_eq_cons_iff bs 1 _ _).mp hd1).2.2
  have hs0 : runFrom F N_c bs (PkSt.init m0 hp) = runFrom F N_c bs ⟨⟨2, 2, 0, 1⟩, (PkSt.init m0 hp).slots⟩ := by
    unfold PkSt.init init4; rw [runFrom_exp_step hN 0 hd0 hF, runFrom_exp_step hN 1 hd1 hF]
  have hopk : ∃ (p4 : Nat) (sl4 : Nat → Nat), bs.drop p4 = t4 ∧
      sl4 0 = (match m.opkId with | none => 0 | some _ => 1) ∧ sl4 1 = (match m.opkId with | none => 0 | some v => v.toNat) ∧
      (∀ j, 2 ≤ j → sl4 j = m0 (hp + j)) ∧ runFrom F N_c bs ⟨⟨2, 2, 0, 1⟩, (PkSt.init m0 hp).slots⟩ = runFrom F N_c bs ⟨⟨4, p4, 0, 1⟩, sl4⟩ := by
    cases ho : m.opkId with
    | none =>
      have hd2' : bs.drop 2 = t4 := by simpa [ho, uint32Field] using hd2
      obtain ⟨h2lt, hb2, -⟩ := (drop_eq_cons_iff bs 2 _ _).mp hd2'
      refine ⟨2, (PkSt.init m0 hp).slots, hd2', by simp [PkSt.init], by simp [PkSt.init],
        fun j hj => by simp only [PkSt.init, Function.update_apply]; rw [ite_eq_right (by pm_omega), ite_eq_right (by pm_omega)], ?_⟩
      rw [runFrom_step hN (by dsimp only; decide) (wf_idle N_c 2 2 (by decide) (by decide) (by pm_omega)) (le_trans (pkPot4_le_init N_c 2 2 0) hF)]
      unfold pkStep; simp [hN ▸ h2lt, h2lt, pkIsVar, hb2]
    | some v =>
      have hk1 : key 1 0 = [0x08#8] := by rw [key, prost_varint_lt (by decide)]
      have hd2' : bs.drop 2 = 0x08#8 :: (varint v.toNat ++ t4) := by simpa [ho, uint32Field, hk1, List.singleton_append, List.cons_append] using hd2
      obtain ⟨h2lt, hb2, hd3⟩ := (drop_eq_cons_iff bs 2 _ _).mp hd2'
      refine ⟨3 + (varint v.toNat).length, Function.update (Function.update (PkSt.init m0 hp).slots 0 1) 1 v.toNat,
        (drop_take_of_drop_append (by pm_omega) hd3).2.2, by simp [Function.update], by simp [Function.update],
        fun j hj => by simp only [PkSt.init, Function.update_apply]; repeat (rw [ite_eq_right (by pm_omega)]), ?_⟩
      rw [runFrom_step hN (by dsimp only; decide) (wf_idle N_c 2 2 (by decide) (by decide) (by pm_omega)) (le_trans (pkPot4_le_init N_c 2 2 0) hF),
        show pkStep N_c bs ⟨⟨2, 2, 0, 1⟩, (PkSt.init m0 hp).slots⟩ = ⟨⟨3, 3, 0, 1⟩, Function.update (PkSt.init m0 hp).slots 0 1⟩ by unfold pkStep; simp [hN ▸ h2lt, h2lt, pkIsVar, hb2]]
      simpa using runFrom_varint_fwd hN (Or.inl rfl) v.toNat 3 0 1 _ t4 hd3 le_rfl (by pm_omega)
        (by have := v.isLt; simp; pm_omega) (by pm_omega) (by pm_omega) (by intro h; cases h) (le_trans (pkPot4_le_init N_c 3 3 0) hF)
  obtain ⟨p4, sl4, hd4, hsl0, hsl1, hsl_hi, hrun4⟩ := hopk
  obtain ⟨hbk_b, hbk_tk, hd7, hrun7⟩ := runFrom_djb_step hN 4 m.baseKey.2 hd4 hF (Or.inl rfl)
  obtain ⟨hik_b, hik_tk, hd10, hrun10⟩ := runFrom_djb_step hN 7 m.idPub.2 hd7 hF (Or.inr rfl)
  obtain ⟨hp10, -, hd11⟩ := (drop_eq_cons_iff bs (p4 + 35 + 35) _ _).mp hd10
  have hvin_sub := drop_take_of_drop_append (by pm_omega) hd11; have hin_sub := drop_take_of_drop_append hvin_sub.1 hvin_sub.2.2
  set p12 := p4 + 35 + 35 + 1 + (varint m.inner.length).length + m.inner.length
  set sl12 := Function.update (Function.update (Function.update (Function.update sl4 2 (9 * (p4 + 3))) 3 (9 * (p4 + 35 + 3))) 5 m.inner.length) 4 (9 * (p4 + 35 + 35 + 1 + (varint m.inner.length).length))
  have hd12 : bs.drop p12 = t12 := by simpa [p12, Nat.add_assoc] using hin_sub.2.2
  obtain ⟨hd14, hrun14⟩ := runFrom_tag_u32_step hN 12 m.regId hd12 hF (slots := sl12)
  obtain ⟨hd16, hrun16⟩ := runFrom_tag_u32_step hN 14 m.spkId hd14 hF (slots := Function.update sl12 6 m.regId.toNat)
  obtain ⟨hd18, hrun18⟩ := runFrom_tag_u32_step hN 16 m.kpkId hd16 hF (slots := Function.update (Function.update sl12 6 m.regId.toNat) 7 m.spkId.toNat)
  set sl18 := Function.update (Function.update (Function.update sl12 6 m.regId.toNat) 7 m.spkId.toNat) 8 m.kpkId.toNat
  set p18 := p12 + 1 + (varint m.regId.toNat).length + 1 + (varint m.spkId.toNat).length + 1 + (varint m.kpkId.toNat).length
  have hd19 := ((drop_eq_cons_iff bs p18 _ _).mp hd18).2.2; have hd20 := ((drop_eq_cons_iff bs (p18 + 1) _ _).mp hd19).2.2
  have hd21 := ((drop_eq_cons_iff bs (p18 + 1 + 1) _ _).mp hd20).2.2; obtain ⟨hp21, hb21, hd21_b⟩ := (drop_eq_cons_iff bs (p18 + 1 + 1 + 1) _ _).mp hd21
  have hct_len : m.kyberCt.toList.length = 1568 := m.kyberCt.2
  have hlen_end : (bs.drop (p18 + 4)).length = 1568 := by simpa [show p18 + 1 + 1 + 1 + 1 = p18 + 4 by pm_omega, hct_len] using congrArg List.length hd21_b
  rw [List.length_drop] at hlen_end
  have hchain : runFrom F N_c bs (PkSt.init m0 hp) = ⟨⟨22, N_c, 0, 1⟩, Function.update sl18 9 (9 * (p18 + 4))⟩ := by
    rw [hs0, hrun4, hrun7, hrun10, runFrom_exp_step hN 10 hd10 hF,
      runFrom_varint_fwd hN (Or.inr (Or.inl rfl)) m.inner.length (p4 + 35 + 35 + 1) 0 1 _ (m.inner ++ t12) hd11
        le_rfl (by pm_omega) (by have := hin_sub.1; simp; pm_omega) (by pm_omega) (by pm_omega) (fun _ => by have := hin_sub.1; pm_omega) (le_trans (pkPot4_le_init N_c 11 _ 0) hF)]
    simp only [Nat.zero_add, Nat.mul_one, ↓reduceIte, show p4 + 35 + 35 + 1 + (varint m.inner.length).length + m.inner.length = p12 by rfl]
    change runFrom F N_c bs ⟨⟨12, p12, 0, 1⟩, sl12⟩ = _
    rw [hrun14, hrun16, hrun18]; change runFrom F N_c bs ⟨⟨18, p18, 0, 1⟩, sl18⟩ = _
    rw [runFrom_exp_step hN 18 hd18 hF, runFrom_exp_step hN 19 hd19 hF, runFrom_exp_step hN 20 hd20 hF,
      runFrom_step hN le_rfl (wf_idle N_c 21 _ le_rfl (by decide) (by pm_omega)) (le_trans (pkPot4_le_init N_c 21 _ 0) hF),
      show pkStep N_c bs ⟨⟨21, p18 + 1 + 1 + 1, 0, 1⟩, sl18⟩ = ⟨⟨22, N_c, 0, 1⟩, Function.update sl18 9 (9 * (p18 + 4))⟩ by
        unfold pkStep; simp [show p18 + 1 + 1 + 1 < N_c by pm_omega, hp21, hb21, pkIsVar, pkExpByte, expHi, pkIs69, show N_c - (p18 + 1 + 1 + 1 + 1) = 1568 by pm_omega, show p18 + 1 + 1 + 1 + 1 = p18 + 4 by pm_omega],
      runFrom_halt (by dsimp only; decide)]
  dsimp only; rw [hchain]; refine ⟨rfl, ?_⟩; unfold PkParsedSlots
  exact ⟨by simp [sl18, sl12, Function.update, hsl0], by simp [sl18, sl12, Function.update, hsl1],
    ⟨p4 + 3, by simp [sl18, sl12, Function.update], by pm_omega, hbk_tk⟩, ⟨p4 + 35 + 3, by simp [sl18, sl12, Function.update], by pm_omega, hik_tk⟩,
    ⟨p4 + 35 + 35 + 1 + (varint m.inner.length).length, by simp [sl18, sl12, Function.update], hin_sub.1, hin_sub.2.1⟩,
    by simp [sl18, sl12, Function.update], by simp [sl18, sl12, Function.update], by simp [sl18, sl12, Function.update], by simp [sl18, sl12, Function.update],
    ⟨p18 + 4, by simp [Function.update], by pm_omega, by rw [show bs.drop (p18 + 4) = m.kyberCt.toList by simpa [show p18 + 1 + 1 + 1 + 1 = p18 + 4 by pm_omega] using hd21_b, List.take_of_length_le (by pm_omega)]⟩,
    fun j hj => by simp only [sl18, sl12, Function.update_apply]; split_ifs <;> first | pm_omega | exact hsl_hi j (by pm_omega)⟩

private theorem runFrom_pk_sound {F N_c : Nat} {bs : List (BitVec 8)} (hN : bs.length = N_c)
    {m0 : Nat → Nat} {hp : Nat} (hF : 43 + N_c / 128 ≤ F) (hok : (runFrom F N_c bs (PkSt.init m0 hp)).core.st = 22) :
    ∃ m : PreKeyMessageFields, bs = wirePrekey :: m.bytes := by
  set sl0 := (PkSt.init m0 hp).slots; change (runFrom F N_c bs ⟨⟨0, 0, 0, 1⟩, sl0⟩).core.st = 22 at hok
  obtain ⟨_, hd0, hok⟩ := runFrom_exp_inv hN 0 3#8 (Nat.zero_le _) hF hok
  obtain ⟨_, hd1, hok⟩ := runFrom_exp_inv hN 1 0x44#8 (by pm_omega) hF hok
  have hopk : ∃ (opkId : Option (BitVec 32)) (p4 : Nat) (sl4 : Nat → Nat),
      p4 ≤ N_c ∧ bs.drop 2 = uint32Field 1 opkId ++ bs.drop p4 ∧ (runFrom F N_c bs ⟨⟨4, p4, 0, 1⟩, sl4⟩).core.st = 22 := by
    rw [runFrom_step hN (by dsimp only; decide) (wf_idle N_c 2 2 (by decide) (by decide) (by pm_omega)) (le_trans (pkPot4_le_init N_c 2 2 0) hF)] at hok
    by_cases h2 : 2 < N_c
    · have hbs2 : 2 < bs.length := hN ▸ h2
      by_cases hb8 : (bs[2]'hbs2).toNat = 8
      · rw [show pkStep N_c bs ⟨⟨2, 2, 0, 1⟩, sl0⟩ = ⟨⟨3, 3, 0, 1⟩, Function.update sl0 0 1⟩ by unfold pkStep; simp [h2, hbs2, pkIsVar, hb8]] at hok
        obtain ⟨v0, hv0_le, -, hd3, hrest3⟩ := runFrom_varint_inv hN (Or.inl rfl) (N_c - 3) 3 0 1 _ rfl (wf_var0 N_c 3 3 (by decide) (by decide) (by pm_omega)) (le_trans (pkPot4_le_init N_c 3 3 0) hF) hok
        simp only [show ¬ (3 = 11) by decide, ↓reduceIte, Nat.zero_add, Nat.mul_one] at hv0_le hrest3; rw [hrest3] at hok
        have hk1 : key 1 0 = [0x08#8] := by rw [key, prost_varint_lt (by decide)]
        refine ⟨some (BitVec.ofNat 32 v0), 3 + (varint v0).length, _, by have := (drop_take_of_drop_append (by pm_omega) hd3).1; pm_omega, ?_, hok⟩
        rw [List.drop_eq_getElem_cons hbs2, BitVec.eq_of_toNat_eq (show (bs[2]'hbs2).toNat = (0x08#8).toNat by rw [hb8]; rfl),
          uint32Field, hk1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by pm_omega), List.singleton_append, List.cons_append]
        exact congrArg (0x08#8 :: ·) (by simpa using hd3)
      · rw [show pkStep N_c bs ⟨⟨2, 2, 0, 1⟩, sl0⟩ = ⟨⟨4, 2, 0, 1⟩, sl0⟩ by unfold pkStep; simp [h2, hbs2, pkIsVar, hb8]] at hok
        exact ⟨none, 2, sl0, by pm_omega, by simp [uint32Field], hok⟩
    · exact (halt23 (by unfold pkStep; simp [h2]) hok).elim
  obtain ⟨opkId, p4, sl4, hp4_le, hd2, hok⟩ := hopk
  obtain ⟨hp7, hbk_len, hd4, hok⟩ := runFrom_djb_inv hN 4 0x12#8 hp4_le hF hok (Or.inl rfl)
  obtain ⟨hp10, hik_len, hd7, hok⟩ := runFrom_djb_inv hN 7 0x1a#8 hp7 hF hok (Or.inr rfl)
  obtain ⟨_, hd10, hok⟩ := runFrom_exp_inv hN 10 0x22#8 hp10 hF hok
  set q11 := p4 + 35 + 35 + 1
  obtain ⟨nin, hnin_le, -, hd11, hp12_le, hrun11⟩ := runFrom_varint_inv hN (Or.inr (Or.inl rfl)) (N_c - q11) q11 0 1 _ rfl (wf_var0 N_c 11 q11 (by decide) (by decide) (by pm_omega)) (le_trans (pkPot4_le_init N_c 11 q11 0) hF) hok
  simp only [↓reduceIte, Nat.zero_add, Nat.mul_one] at hnin_le hp12_le hrun11; rw [hrun11] at hok
  obtain ⟨regNat, hreg_le, hp14_le, hd12, hok⟩ := runFrom_tag_u32_inv hN 12 0x28#8 hp12_le hF hok
  obtain ⟨spkNat, hspk_le, hp16_le, hd14, hok⟩ := runFrom_tag_u32_inv hN 14 0x30#8 hp14_le hF hok
  obtain ⟨kpkNat, hkpk_le, hp18_le, hd16, hok⟩ := runFrom_tag_u32_inv hN 16 0x38#8 hp16_le hF hok
  set p18 := q11 + (varint nin).length + nin + 1 + (varint regNat).length + 1 + (varint spkNat).length + 1 + (varint kpkNat).length
  obtain ⟨_, hd18, hok⟩ := runFrom_exp_inv hN 18 0x42#8 hp18_le hF hok; obtain ⟨_, hd19, hok⟩ := runFrom_exp_inv hN 19 0xa1#8 (by pm_omega) hF hok
  obtain ⟨hp20, hd20, hok⟩ := runFrom_exp_inv hN 20 0x0c#8 (by pm_omega) hF hok
  set q21 := p18 + 1 + 1 + 1
  rw [runFrom_step hN le_rfl (wf_idle N_c 21 q21 le_rfl (by decide) (by pm_omega)) (le_trans (pkPot4_le_init N_c 21 q21 0) hF)] at hok
  have ⟨hct_len, hd21⟩ : (bs.drop (q21 + 1)).length = 1568 ∧ bs.drop q21 = 0x08#8 :: bs.drop (q21 + 1) := by
    by_cases hpos : q21 < N_c
    · have hbs : q21 < bs.length := hN ▸ hpos
      by_cases hb8 : (bs[q21]'hbs).toNat = 8
      · by_cases hr : N_c - (q21 + 1) = 1568
        · exact ⟨by simp [List.length_drop, hN]; pm_omega, (BitVec.eq_of_toNat_eq (by rw [hb8]; rfl) : bs[q21]'hbs = 0x08#8) ▸ List.drop_eq_getElem_cons hbs⟩
        · exact (halt23 (by unfold pkStep; simp [hpos, hbs, hb8, hr, pkIsVar, pkExpByte, expHi, pkIs69]) hok).elim
      · exact (halt23 (by unfold pkStep; simp [hpos, hbs, hb8, pkIsVar, pkExpByte, expHi]) hok).elim
    · exact (halt23 (by unfold pkStep; simp [hpos]) hok).elim
  set innerPos := q11 + (varint nin).length; set inner := (bs.drop innerPos).take nin
  have hinner_len : inner.length = nin := by simp only [inner, List.length_take, List.length_drop, hN]; pm_omega
  have hinner_split : bs.drop innerPos = inner ++ bs.drop (innerPos + nin) := by have hsp := List.take_append_drop nin (bs.drop innerPos); rw [List.drop_drop] at hsp; exact hsp.symm
  refine ⟨⟨BitVec.ofNat 32 regNat, opkId, BitVec.ofNat 32 spkNat, BitVec.ofNat 32 kpkNat, ⟨_, hct_len⟩, ⟨_, hbk_len⟩, ⟨_, hik_len⟩, inner⟩, ?_⟩
  rw [m_bytes_expand]; dsimp only
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show regNat < 2 ^ 32 by pm_omega),
    Nat.mod_eq_of_lt (show spkNat < 2 ^ 32 by pm_omega), Nat.mod_eq_of_lt (show kpkNat < 2 ^ 32 by pm_omega), hinner_len]
  calc bs = bs.drop 0 := rfl
    _ = _ := by rw [hd0, hd1, hd2, hd4, hd7, hd10, hd11, hinner_split, hd12, hd14, hd16, hd18, hd19, hd20, hd21]; simp only [List.Vector.toList_mk, List.cons_append, List.append_assoc]

/-- Master pure equivalence for `runFrom`: `some` case. -/
theorem runFrom_pk_decode_some {F N_c : Nat} {bs : List (BitVec 8)} (hN : bs.length = N_c)
    {m : PreKeyMessageFields} (hdec : e2eDecodePreKeyMsg bs = some m)
    (m0 : Nat → Nat) (hp : Nat) (hF : 43 + N_c / 128 ≤ F) :
    let sf := runFrom F N_c bs (PkSt.init m0 hp)
    sf.core = ⟨22, N_c, 0, 1⟩ ∧ PkParsedSlots bs m m0 hp sf.slots :=
  runFrom_pk_bytes hN m (eq_bytes_of_e2eDecodePreKeyMsg hdec) m0 hp hF

/-- Master pure equivalence for `runFrom`: `none` case. -/
theorem runFrom_pk_decode_none {F N_c : Nat} {bs : List (BitVec 8)} (hN : bs.length = N_c)
    (hdec : e2eDecodePreKeyMsg bs = none) (m0 : Nat → Nat) (hp : Nat) (hF : 43 + N_c / 128 ≤ F) :
    (runFrom F N_c bs (PkSt.init m0 hp)).core.st = 23 := by
  obtain ⟨K, -, hrun, -, hend_gt, hend_wf⟩ := runFrom_iter_spec bs hN F (PkSt.init m0 hp)
    (wf_idle N_c 0 0 (by decide) (by decide) (Nat.zero_le _))
    (by rw [show (PkSt.init m0 hp).core = init4 from rfl, pkPot4_init]; exact hF)
  have hle23 : (runFrom F N_c bs (PkSt.init m0 hp)).core.st ≤ 23 := hrun ▸ hend_wf.1
  have hgt21 : 21 < (runFrom F N_c bs (PkSt.init m0 hp)).core.st := hrun ▸ hend_gt
  by_contra hne23
  have h22 : (runFrom F N_c bs (PkSt.init m0 hp)).core.st = 22 := by pm_omega
  obtain ⟨m, rfl⟩ := runFrom_pk_sound hN hF h22
  have := e2eDecodePreKeyMsg_bytes m; rw [hdec] at this; cases this

/-! ## 5. Macro-free Word-RAM parser template (`pkParse`, `pkParse_det`, `wideSum_pkParse`) -/

/-- `rdVal` at 9-bit boundary `9 * pos` (`pos < bs.length`) reads `1 + 2 * bs[pos].toNat`. -/
theorem rdVal_byte {w hbase hp x pos : Nat} (hw : 16 ≤ w) {m0 mem : Nat → Nat} {bs : List (BitVec 8)}
    (hBlob : BlobAt w m0 hbase hp x (BitCodec.encode bs)) (hmem : ∀ z, z < hp → mem z = m0 z)
    (hbs : pos < bs.length) :
    rdVal w (mem (x + 1 + (9 * pos) / w)) (mem (x + 1 + (9 * pos) / w + 1)) ((9 * pos) % w) 9 =
      1 + 2 * (bs[pos]'hbs).toNat := by
  have hw0 : 0 < w := by pm_omega
  obtain ⟨-, -, hxh⟩ := blob_facts hw0 hBlob
  apply Nat.eq_of_testBit_eq; intro t
  by_cases ht : t < 9
  · rw [rdVal_sb hw0 mem (x + 1) (9 * pos) 9 t (by pm_omega) ht]
    have hdiv_le : (9 * pos + t) / w ≤ (9 * bs.length) / w := Nat.div_le_div_right (by pm_omega)
    have hsb_eq : sb w mem (x + 1) (9 * pos + t) = sb w m0 (x + 1) (9 * pos + t) := by unfold sb; rw [hmem _ (by pm_omega)]
    rw [hsb_eq, sb_blob_fl hw0 hBlob (9 * pos + t) (by pm_omega), ← gD_drop, ← fl_drop,
      List.drop_eq_getElem_cons hbs, ← enc_gD_fl ((bs[pos]'hbs) :: bs.drop (pos + 1)) (by simp; pm_omega),
      ← cons_lit (bs[pos]'hbs) (bs.drop (pos + 1)) t ht]
  · rw [testBit_false_of_lt_pow (rdVal_lt _ _ _ 9 (by pm_omega)) (by pm_omega)]
    have hb256 : (bs[pos]'hbs).toNat < 256 := (bs[pos]'hbs).isLt
    exact (testBit_false_of_lt_pow (R := 9) (by pm_omega) (by pm_omega)).symm

/-! ### 5.1 Code blocks (`pkParse` = 171 instructions) -/

@[expose] def pkInit (w : Nat) : List (RAMInstr numRegs) :=
  [.const u5 1, .load xE xA, .bin .sub xE xE u5, .bin .add xA xA u5, .const xS 0, .const xD 0,
   .const xP 0, .copy xF u5, .store regHp xD, .bin .add u1 regHp u5, .store u1 xD, .const xW w,
   .bin .sub xMask xW u5, .bin .shiftLeft u2 u5 xMask, .bin .sub xMask u2 u5, .bin .add xMask u2 xMask,
   .const xB 511, .const u4 21]
@[expose] def pkFail : List (RAMInstr numRegs) := [.const xD 23]
@[expose] def pkReadTail : List (RAMInstr numRegs) :=
  [.const u5 1, .bin .shiftRight u3 u3 u5, .const u2 174088, .bin .shiftRight u2 u2 xD, .bin .and u2 u2 u5]
@[expose] def pkReadPre : List (RAMInstr numRegs) := rdCode ++ pkReadTail
@[expose] def pkCapCode (o : Nat) : List (RAMInstr numRegs) :=
  [.const u4 11] ++ iteCode (.eq xD u4) [.const u4 4294967295] [.const u4 9, .bin .div u4 xE u4] (o + 1)
@[expose] def pkVarDiv1 : List (RAMInstr numRegs) :=
  [.const u5 128, .bin .mod u1 u3 u5, .bin .div u2 u3 u5, .bin .sub u3 u4 xP, .bin .div u3 u3 xF]
@[expose] def pkVarUpd : List (RAMInstr numRegs) :=
  [.bin .mul u3 u1 xF, .bin .add xP xP u3, .const u5 9, .bin .add xS xS u5, .const u5 1]
@[expose] def pkVarCont (o : Nat) : List (RAMInstr numRegs) :=
  [.const u5 128, .bin .sub u3 u4 xP, .bin .div u3 u3 u5] ++ iteCode (.lt u3 xF) [.bin .mul xF xF u5] pkFail (o + 3)
@[expose] def pkVar11Ok : List (RAMInstr numRegs) :=
  [.const u2 4, .bin .add u2 regHp u2, .store u2 xS, .bin .mul u3 xP u4, .bin .add xS xS u3, .const xD 12, .const xP 0, .copy xF u5]
@[expose] def pkVar11 (o : Nat) : List (RAMInstr numRegs) :=
  [.const u4 9, .bin .sub u3 xE xS, .bin .div u3 u3 u4] ++ iteCode (.lt u3 xP) pkVar11Ok pkFail (o + 3)
@[expose] def pkVarNext : List (RAMInstr numRegs) := [.bin .add xD xD u5, .const xP 0, .copy xF u5]
@[expose] def pkVarStore (o : Nat) : List (RAMInstr numRegs) :=
  [.bin .shiftRight u1 xD u5, .bin .add u1 regHp u1, .store u1 xP, .const u4 11] ++ iteCode (.eq xD u4) pkVarNext (pkVar11 (o + 9)) (o + 4)
@[expose] def pkVarEnd (o : Nat) : List (RAMInstr numRegs) :=
  [.bin .sub u3 xF u5, .bin .sub u1 u5 u1, .bin .mul u3 u3 u1, .const u4 0] ++ iteCode (.lt u4 u3) (pkVarStore (o + 5)) pkFail (o + 4)
@[expose] def pkVarOk (o : Nat) : List (RAMInstr numRegs) :=
  pkVarUpd ++ iteCode (.eq u2 u5) (pkVarEnd (o + 6)) (pkVarCont (o + 37)) (o + 5)
@[expose] def pkVar (o : Nat) : List (RAMInstr numRegs) :=
  pkCapCode o ++ pkVarDiv1 ++ iteCode (.lt u3 u1) (pkVarOk (o + 12)) pkFail (o + 11)
@[expose] def pkSt2Then : List (RAMInstr numRegs) := [.store regHp u5, .const u4 9, .bin .add xS xS u4, .const xD 3]
@[expose] def pkSt2 (o : Nat) : List (RAMInstr numRegs) := [.const u4 8] ++ iteCode (.eq u3 u4) [.const xD 4] pkSt2Then (o + 1)
@[expose] def pkExpTbl (o : Nat) : List (RAMInstr numRegs) :=
  [.const u4 8] ++ iteCode (.lt xD u4) ([.const u4 16] ++ iteCode (.lt xD u4) [.const u2 expHi] [.const u2 expMid] (o + 3)) [.const u2 expLo] (o + 1)
@[expose] def pkExpPost : List (RAMInstr numRegs) :=
  [.const u4 7, .bin .and u1 xD u4, .const u4 3, .bin .shiftLeft u1 u1 u4, .bin .shiftRight u2 u2 u1, .const u4 255, .bin .and u2 u2 u4]
@[expose] def pk69Ok : List (RAMInstr numRegs) :=
  [.const u4 3, .bin .div u1 xD u4, .bin .add u1 regHp u1, .store u1 xS, .const u4 288, .bin .add xS xS u4, .bin .add xD xD u5]
@[expose] def pk69 (o : Nat) : List (RAMInstr numRegs) := [.const u4 32] ++ iteCode (.lt u3 u4) pk69Ok pkFail (o + 1)
@[expose] def pk21Ok : List (RAMInstr numRegs) := [.const u1 9, .bin .add u1 regHp u1, .store u1 xS, .copy xS xE, .const xD 22]
@[expose] def pk21 (o : Nat) : List (RAMInstr numRegs) := [.const u4 1568] ++ iteCode (.eq u3 u4) pkFail pk21Ok (o + 1)
@[expose] def pkNot69 (o : Nat) : List (RAMInstr numRegs) := [.const u4 21] ++ iteCode (.eq xD u4) [.bin .add xD xD u5] (pk21 (o + 4)) (o + 1)
@[expose] def pkTagPre : List (RAMInstr numRegs) :=
  [.const u4 9, .bin .add xS xS u4, .bin .sub u3 xE xS, .bin .div u3 u3 u4, .const u2 576, .bin .shiftRight u2 u2 xD, .bin .and u2 u2 u5]
@[expose] def pkTagMatch (o : Nat) : List (RAMInstr numRegs) := pkTagPre ++ iteCode (.eq u2 u5) (pkNot69 (o + 8)) (pk69 (o + 22)) (o + 7)
@[expose] def pkExpTag (o : Nat) : List (RAMInstr numRegs) := pkExpTbl o ++ pkExpPost ++ iteCode (.eq u3 u2) pkFail (pkTagMatch (o + 19)) (o + 16)
@[expose] def pkNonVar (o : Nat) : List (RAMInstr numRegs) := [.const u4 2] ++ iteCode (.eq xD u4) (pkExpTag (o + 2)) (pkSt2 (o + 55)) (o + 1)
@[expose] def pkInBounds (o : Nat) : List (RAMInstr numRegs) := pkReadPre ++ iteCode (.eq u2 u5) (pkNonVar (o + 25)) (pkVar (o + 89)) (o + 24)
@[expose] def pkBodyCore (o : Nat) : List (RAMInstr numRegs) := iteCode (.lt xS xE) pkFail (pkInBounds (o + 3)) o
@[expose] def pkBody (oB : Nat) : List (RAMInstr numRegs) := pkBodyCore oB ++ [.const u4 21]
@[expose] def pkLoop (oL : Nat) : List (RAMInstr numRegs) := .branch (.lt u4 xD) (oL + 151 + 2) :: (pkBody (oL + 1) ++ [.jump oL])
@[expose] def pkParse (w o : Nat) : List (RAMInstr numRegs) := pkInit w ++ pkLoop (o + 18)
@[expose] def pkParseExtra (N_c : Nat) : Nat := N_c + 3201

@[simp] theorem pkInit_length (w : Nat) : (pkInit w).length = 18 := rfl
@[simp] theorem pkFail_length : pkFail.length = 1 := rfl
@[simp] theorem pkReadTail_length : pkReadTail.length = 5 := rfl
@[simp] theorem pkReadPre_length : pkReadPre.length = 24 := rfl
@[simp] theorem pkCapCode_length (o : Nat) : (pkCapCode o).length = 6 := rfl
@[simp] theorem pkVarDiv1_length : pkVarDiv1.length = 5 := rfl
@[simp] theorem pkVarUpd_length : pkVarUpd.length = 5 := rfl
@[simp] theorem pkVarCont_length (o : Nat) : (pkVarCont o).length = 7 := rfl
@[simp] theorem pkVar11Ok_length : pkVar11Ok.length = 8 := rfl
@[simp] theorem pkVar11_length (o : Nat) : (pkVar11 o).length = 14 := rfl
@[simp] theorem pkVarNext_length : pkVarNext.length = 3 := rfl
@[simp] theorem pkVarStore_length (o : Nat) : (pkVarStore o).length = 23 := rfl
@[simp] theorem pkVarEnd_length (o : Nat) : (pkVarEnd o).length = 30 := rfl
@[simp] theorem pkVarOk_length (o : Nat) : (pkVarOk o).length = 44 := rfl
@[simp] theorem pkVar_length (o : Nat) : (pkVar o).length = 58 := rfl
@[simp] theorem pkSt2Then_length : pkSt2Then.length = 4 := rfl
@[simp] theorem pkSt2_length (o : Nat) : (pkSt2 o).length = 8 := rfl
@[simp] theorem pkExpTbl_length (o : Nat) : (pkExpTbl o).length = 9 := rfl
@[simp] theorem pkExpPost_length : pkExpPost.length = 7 := rfl
@[simp] theorem pk69Ok_length : pk69Ok.length = 7 := rfl
@[simp] theorem pk69_length (o : Nat) : (pk69 o).length = 11 := rfl
@[simp] theorem pk21Ok_length : pk21Ok.length = 5 := rfl
@[simp] theorem pk21_length (o : Nat) : (pk21 o).length = 9 := rfl
@[simp] theorem pkNot69_length (o : Nat) : (pkNot69 o).length = 13 := rfl
@[simp] theorem pkTagPre_length : pkTagPre.length = 7 := rfl
@[simp] theorem pkTagMatch_length (o : Nat) : (pkTagMatch o).length = 33 := rfl
@[simp] theorem pkExpTag_length (o : Nat) : (pkExpTag o).length = 52 := rfl
@[simp] theorem pkNonVar_length (o : Nat) : (pkNonVar o).length = 63 := rfl
@[simp] theorem pkInBounds_length (o : Nat) : (pkInBounds o).length = 147 := by simp [pkInBounds]
@[simp] theorem pkBodyCore_length (o : Nat) : (pkBodyCore o).length = 150 := by simp [pkBodyCore]
@[simp] theorem pkBody_length (oB : Nat) : (pkBody oB).length = 151 := by simp [pkBody]
@[simp] theorem pkLoop_length (oL : Nat) : (pkLoop oL).length = 153 := by simp [pkLoop]
@[simp] theorem pkParse_length (w o : Nat) : (pkParse w o).length = 171 := by simp [pkParse]

/-! ### 5.2 Unified deterministic + touched-bound semantics (`pkParse_detTB`, `pkParse_det`) -/

section Det

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

/-- State predicate before the final `.const u4 21` of `pkBody`. -/
@[expose] def PkPreEnd (w fp hp x N_c : Nat) (m0 : Nat → Nat) (q0 : Nat) (s : PkSt) (c : RAMCfg numRegs) : Prop :=
  c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.regs xW = w ∧
  c.data.regs xMask = 2 ^ w - 1 ∧ c.data.regs xB = 511 ∧ c.data.regs xA = x + 1 ∧
  c.data.regs xE = 9 * N_c ∧ c.data.regs xD = s.core.st ∧ c.data.regs xS = 9 * s.core.pos ∧
  c.data.regs xP = s.core.acc ∧ c.data.regs xF = s.core.vp ∧
  (∀ z, z < hp → c.data.mem z = m0 z) ∧ (∀ j, c.data.mem (hp + j) = s.slots j)

/-- Full loop invariant for a pure `PkSt` state `s`. -/
@[expose] def PkRealizes (w fp hp x N_c : Nat) (m0 : Nat → Nat) (q0 : Nat) (s : PkSt) (c : RAMCfg numRegs) : Prop :=
  PkPreEnd w fp hp x N_c m0 q0 s c ∧ c.data.regs u4 = 21

private structure PkEnv (w : Nat) where
  hbase : Nat
  fp : Nat
  hp : Nat
  x : Nat
  N_c : Nat
  q0 : Nat
  B : Nat
  bs : List (BitVec 8)
  m0 : Nat → Nat
  hN : bs.length = N_c
  hw : 64 ≤ w
  hBlob : BlobAt w m0 hbase hp x (BitCodec.encode bs)
  hfh : Fits w (hp + 10)
  hfLx : Fits w (9 * N_c + 1)
  hB : hp + 10 ≤ B

private abbrev PkPre (E : PkEnv w) (s : PkSt) (c : RAMCfg numRegs) : Prop :=
  PkPreEnd w E.fp E.hp E.x E.N_c E.m0 E.q0 s c

private theorem PkPreEnd.hp {fp hp x N_c q0 : Nat} {m0 : Nat → Nat} {s : PkSt} {c : RAMCfg numRegs}
    (h : PkPreEnd w fp hp x N_c m0 q0 s c) : c.data.regs regHp = hp := h.2.2.1
private theorem PkPreEnd.rE {fp hp x N_c q0 : Nat} {m0 : Nat → Nat} {s : PkSt} {c : RAMCfg numRegs}
    (h : PkPreEnd w fp hp x N_c m0 q0 s c) : c.data.regs xE = 9 * N_c := h.2.2.2.2.2.2.2.1
private theorem PkPreEnd.rD {fp hp x N_c q0 : Nat} {m0 : Nat → Nat} {s : PkSt} {c : RAMCfg numRegs}
    (h : PkPreEnd w fp hp x N_c m0 q0 s c) : c.data.regs xD = s.core.st := h.2.2.2.2.2.2.2.2.1
private theorem PkPreEnd.rS {fp hp x N_c q0 : Nat} {m0 : Nat → Nat} {s : PkSt} {c : RAMCfg numRegs}
    (h : PkPreEnd w fp hp x N_c m0 q0 s c) : c.data.regs xS = 9 * s.core.pos := h.2.2.2.2.2.2.2.2.2.1
private theorem PkPreEnd.rP {fp hp x N_c q0 : Nat} {m0 : Nat → Nat} {s : PkSt} {c : RAMCfg numRegs}
    (h : PkPreEnd w fp hp x N_c m0 q0 s c) : c.data.regs xP = s.core.acc := h.2.2.2.2.2.2.2.2.2.2.1
private theorem PkPreEnd.rF {fp hp x N_c q0 : Nat} {m0 : Nat → Nat} {s : PkSt} {c : RAMCfg numRegs}
    (h : PkPreEnd w fp hp x N_c m0 q0 s c) : c.data.regs xF = s.core.vp := h.2.2.2.2.2.2.2.2.2.2.2.1

private theorem pkPre_goto {E : PkEnv w} {s : PkSt} (c : RAMCfg numRegs) (pc' : Nat) (h : PkPre E s c) :
    PkPre E s (goto c pc') := by simpa [PkPre, PkPreEnd] using h

private theorem pkPre_upd {E : PkEnv w} {s : PkSt} {st' pos' acc' vp' : Nat}
    {regs : SymRegs numRegs} {c c1 : RAMCfg numRegs} (hc : PkPre E s c)
    (hq : c1.queries = c.queries) (hr : c1.data.regs = SymRegs.eval regs c.data)
    (hm : c1.data.mem = c.data.mem)
    (hD : c1.data.regs xD = st') (hS : c1.data.regs xS = 9 * pos')
    (hP : c1.data.regs xP = acc') (hF : c1.data.regs xF = vp')
    (k0 : SymRegs.hasReg regs regFp = false := by rfl) (k1 : SymRegs.hasReg regs regHp = false := by rfl)
    (k2 : SymRegs.hasReg regs xW = false := by rfl) (k3 : SymRegs.hasReg regs xMask = false := by rfl)
    (k4 : SymRegs.hasReg regs xB = false := by rfl) (k5 : SymRegs.hasReg regs xA = false := by rfl)
    (k6 : SymRegs.hasReg regs xE = false := by rfl) :
    PkPre E ⟨⟨st', pos', acc', vp'⟩, s.slots⟩ c1 :=
  ⟨hq.trans hc.1, (csym_reg_keep hr regFp k0).trans hc.2.1, (csym_reg_keep hr regHp k1).trans hc.2.2.1,
   (csym_reg_keep hr xW k2).trans hc.2.2.2.1, (csym_reg_keep hr xMask k3).trans hc.2.2.2.2.1,
   (csym_reg_keep hr xB k4).trans hc.2.2.2.2.2.1, (csym_reg_keep hr xA k5).trans hc.2.2.2.2.2.2.1,
   (csym_reg_keep hr xE k6).trans hc.2.2.2.2.2.2.2.1, hD, hS, hP, hF,
   hm.symm ▸ hc.2.2.2.2.2.2.2.2.2.2.2.2.1, hm.symm ▸ hc.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem pkPre_keep {E : PkEnv w} {s : PkSt} {regs : SymRegs numRegs} {c c1 : RAMCfg numRegs}
    (hc : PkPre E s c) (hq : c1.queries = c.queries) (hr : c1.data.regs = SymRegs.eval regs c.data)
    (hm : c1.data.mem = c.data.mem)
    (k0 : SymRegs.hasReg regs regFp = false := by rfl) (k1 : SymRegs.hasReg regs regHp = false := by rfl)
    (k2 : SymRegs.hasReg regs xW = false := by rfl) (k3 : SymRegs.hasReg regs xMask = false := by rfl)
    (k4 : SymRegs.hasReg regs xB = false := by rfl) (k5 : SymRegs.hasReg regs xA = false := by rfl)
    (k6 : SymRegs.hasReg regs xE = false := by rfl) (k7 : SymRegs.hasReg regs xD = false := by rfl)
    (k8 : SymRegs.hasReg regs xS = false := by rfl) (k9 : SymRegs.hasReg regs xP = false := by rfl)
    (k10 : SymRegs.hasReg regs xF = false := by rfl) : PkPre E s c1 :=
  pkPre_upd hc hq hr hm ((csym_reg_keep hr xD k7).trans hc.rD) ((csym_reg_keep hr xS k8).trans hc.rS)
    ((csym_reg_keep hr xP k9).trans hc.rP) ((csym_reg_keep hr xF k10).trans hc.rF) k0 k1 k2 k3 k4 k5 k6

private theorem pkPre_slot {E : PkEnv w} {s : PkSt} {idx val st' pos' acc' vp' : Nat}
    {regs : SymRegs numRegs} {c c1 : RAMCfg numRegs} (hc : PkPre E s c)
    (hq : c1.queries = c.queries) (hr : c1.data.regs = SymRegs.eval regs c.data)
    (hm : c1.data.mem = Function.update c.data.mem (E.hp + idx) val)
    (hD : c1.data.regs xD = st') (hS : c1.data.regs xS = 9 * pos')
    (hP : c1.data.regs xP = acc') (hF : c1.data.regs xF = vp')
    (k0 : SymRegs.hasReg regs regFp = false := by rfl) (k1 : SymRegs.hasReg regs regHp = false := by rfl)
    (k2 : SymRegs.hasReg regs xW = false := by rfl) (k3 : SymRegs.hasReg regs xMask = false := by rfl)
    (k4 : SymRegs.hasReg regs xB = false := by rfl) (k5 : SymRegs.hasReg regs xA = false := by rfl)
    (k6 : SymRegs.hasReg regs xE = false := by rfl) :
    PkPre E ⟨⟨st', pos', acc', vp'⟩, Function.update s.slots idx val⟩ c1 :=
  ⟨hq.trans hc.1, (csym_reg_keep hr regFp k0).trans hc.2.1, (csym_reg_keep hr regHp k1).trans hc.2.2.1,
   (csym_reg_keep hr xW k2).trans hc.2.2.2.1, (csym_reg_keep hr xMask k3).trans hc.2.2.2.2.1,
   (csym_reg_keep hr xB k4).trans hc.2.2.2.2.2.1, (csym_reg_keep hr xA k5).trans hc.2.2.2.2.2.2.1,
   (csym_reg_keep hr xE k6).trans hc.2.2.2.2.2.2.2.1, hD, hS, hP, hF,
   fun z hz => by rw [hm, Function.update_of_ne (by pm_omega)]; exact hc.2.2.2.2.2.2.2.2.2.2.2.2.1 z hz,
   fun j => by
     dsimp only; rw [hm]
     by_cases hj : j = idx
     · subst hj; simp
     · rw [Function.update_of_ne (by pm_omega), Function.update_of_ne hj]; exact hc.2.2.2.2.2.2.2.2.2.2.2.2.2 j⟩

private theorem pkFail_da {E : PkEnv w} {o T : Nat} {s sOut : PkSt} {c : RAMCfg numRegs}
    (hb : BlockAt p o pkFail) (hc : PkPre E s c)
    (hsOut : sOut = ⟨⟨23, s.core.pos, s.core.acc, s.core.vp⟩, s.slots⟩) (hT : 1 ≤ T := by pm_omega) :
    DetTAt (spec := spec) w M p o 1 c (PkPre E sOut) T E.B := by
  have hw := E.hw
  pm_csym_end_ns hb [pkFail] [] => c1 hq1 hr1 hm1
  exact hsOut ▸ pkPre_upd hc hq1 hr1 hm1 (by csym_reg hr1 [])
    ((csym_reg_keep hr1 xS).trans hc.rS) ((csym_reg_keep hr1 xP).trans hc.rP) ((csym_reg_keep hr1 xF).trans hc.rF)

private theorem pkIte (P : Prop) [Decidable P] (le lt : Nat) {E : PkEnv w} {cnd : RAMCond numRegs}
    {e t : List (RAMInstr numRegs)} {o o1 L T : Nat} {s sOut : PkSt} {c : RAMCfg numRegs}
    (hb : BlockAt p o1 (iteCode cnd e t o1)) (hc : PkPre E s c) (hCnd : condHolds c cnd = true ↔ P)
    (hT : P → BlockAt p (o1 + le + 2) t → ∀ c1, PkPre E s c1 → (∀ r, c1.data.regs r = c.data.regs r) →
      DetTAt (spec := spec) w M p (o1 + le + 2) lt c1 (PkPre E sOut) (T - 1) E.B)
    (hE : ¬ P → BlockAt p (o1 + 1) e → ∀ c1, PkPre E s c1 → (∀ r, c1.data.regs r = c.data.regs r) →
      DetTAt (spec := spec) w M p (o1 + 1) le c1 (PkPre E sOut) (T - 2) E.B)
    (hle : e.length = le := by first | rfl | simp) (hlt : t.length = lt := by first | rfl | simp)
    (ho : o1 = o := by pm_omega) (hL : le + 2 + lt = L := by pm_omega) (hT2 : 2 ≤ T := by pm_omega) :
    DetTAt (spec := spec) w M p o L c (PkPre E sOut) T E.B :=
  detTAt_ite_cases P hb hCnd
    (fun hP hbT => hle ▸ hlt ▸ hT hP (hle ▸ hbT) _ (pkPre_goto c _ hc) (fun _ => rfl))
    (fun hP hbE => hle ▸ detTAt_mono (hE hP hbE _ (pkPre_goto c _ hc) (fun _ => rfl))
      (fun c1 h1 => pkPre_goto c1 _ h1) rfl le_rfl le_rfl)
    ho (by rw [hle, hlt]; exact hL) hT2

private theorem pkConstIte (P : Prop) [Decidable P] (v le lt : Nat) {E : PkEnv w} {cnd : RAMCond numRegs}
    {e t : List (RAMInstr numRegs)} {o o1 L T : Nat} {s sOut : PkSt} {c : RAMCfg numRegs}
    (hb : BlockAt p o1 (.const u4 v :: iteCode cnd e t (o1 + 1))) (hc : PkPre E s c)
    (hfv : Fits w v) (hCnd : condHolds (exec (.const u4 v) c) cnd = true ↔ P)
    (hT : P → BlockAt p (o1 + 1 + le + 2) t → ∀ c1, PkPre E s c1 → (∀ r, r ≠ u4 → c1.data.regs r = c.data.regs r) →
      DetTAt (spec := spec) w M p (o1 + 1 + le + 2) lt c1 (PkPre E sOut) (T - 2) E.B)
    (hE : ¬ P → BlockAt p (o1 + 2) e → ∀ c1, PkPre E s c1 → (∀ r, r ≠ u4 → c1.data.regs r = c.data.regs r) →
      DetTAt (spec := spec) w M p (o1 + 2) le c1 (PkPre E sOut) (T - 3) E.B)
    (hle : e.length = le := by first | rfl | simp) (hlt : t.length = lt := by first | rfl | simp)
    (ho : o1 = o := by pm_omega) (hL : 1 + (le + 2 + lt) = L := by pm_omega) (hT3 : 3 ≤ T := by pm_omega) :
    DetTAt (spec := spec) w M p o L c (PkPre E sOut) T E.B := by
  subst ho
  have hc' : PkPre E s (exec (.const u4 v) c) := by
    obtain ⟨hq, hfp, hhp, hW, hM, hB', hA, hE, hD, hS, hP, hF, hlo, hsl⟩ := hc
    exact ⟨hq, hfp, hhp, hW, hM, hB', hA, hE, hD, hS, hP, hF, hlo, hsl⟩
  have hr : ∀ pc' (r : Fin numRegs), r ≠ u4 → (goto (exec (.const u4 v) c) pc').data.regs r = c.data.regs r :=
    fun _ r hne => by simp only [goto, exec, set_regs, Function.update_of_ne hne]
  exact detTAt_const_ite_cases P u4 v hb hfv hCnd
    (fun hP hbT => hle ▸ hlt ▸ hT hP (hle ▸ hbT) _ (pkPre_goto _ _ hc') (hr _))
    (fun hP hbE => hle ▸ detTAt_mono (hE hP hbE _ (pkPre_goto _ _ hc') (hr _))
      (fun c1 h1 => pkPre_goto c1 _ h1) rfl le_rfl le_rfl)
    (by rw [hle, hlt]; exact hL) hT3

private theorem pkInit_da (E : PkEnv w) (o : Nat) (hb : BlockAt p o (pkInit w)) {c : RAMCfg numRegs}
    (hc : c.queries = E.q0 ∧ c.data.regs regFp = E.fp ∧ c.data.regs regHp = E.hp ∧ c.data.regs xA = E.x ∧ c.data.mem = E.m0) :
    DetTAt (spec := spec) w M p o 18 c (PkRealizes w E.fp E.hp E.x E.N_c E.m0 E.q0 (PkSt.init E.m0 E.hp)) 18 E.B := by
  have hw := E.hw; have hw0 : 0 < w := (by pm_omega); have hw1 : 1 ≤ w := (by pm_omega)
  obtain ⟨hLx, -, hxh⟩ := blob_facts hw0 E.hBlob
  have hz_src := Nat.zero_le (9 * E.bs.length / w)
  rw [E.hN] at hLx hxh hz_src
  have hxh_hp : E.x + 1 ≤ E.hp := by pm_omega
  have hfh := E.hfh; have hfLx := E.hfLx; have hB := E.hB
  have hwfit : Fits w w := Nat.lt_two_pow_self
  have hsh1 : 1 <<< (w - 1) < 2 ^ w := shift_one_lt (by pm_omega)
  have hshf : (1 <<< (w - 1)) + ((1 <<< (w - 1)) - 1) < 2 ^ w := shift_mask_full_lt hw1
  obtain ⟨hq, hfp, hhp, hxA, hm⟩ := hc
  refine detTAt_csym_end hb (by csym_run_d pkInit)
    (by pm_csym_safe [hhp, hxA, hm, hLx]
        all_goals first
          | exact hsh1
          | exact fits_mono hsh1 (Nat.sub_le _ _) | exact hshf)
    (by pm_csym_touch [hhp, hxA]) (fun c1 hq1 hr1 hm1 => ?_)
  csym_eval [hhp, hxA, hm] at hm1
  refine ⟨⟨hq1.trans hq, (csym_reg_keep hr1 regFp).trans hfp, (csym_reg_keep hr1 regHp).trans hhp,
    by csym_reg hr1 [], by csym_reg hr1 []; exact shift_mask_full hw1, by csym_reg hr1 [],
    by csym_reg hr1 [hxA], by csym_reg hr1 [hxA, hm, hLx]; pm_omega,
    by csym_reg hr1 [PkSt.init, init4], by csym_reg hr1 [PkSt.init, init4],
    by csym_reg hr1 [PkSt.init, init4], by csym_reg hr1 [PkSt.init, init4],
    fun z hz => by rw [hm1]; pm_upd_fast,
    fun j => by
      dsimp only [PkSt.init]; rw [hm1]
      by_cases hj1 : j = 1
      · subst hj1; pm_upd_fast
      · by_cases hj0 : j = 0
        · subst hj0; simp only [Nat.add_zero]; pm_upd_fast
        · pm_upd_fast⟩, by csym_reg hr1 []⟩

private theorem pkReadPre_da (E : PkEnv w) (o : Nat) (hb : BlockAt p o pkReadPre)
    {s : PkSt} {c : RAMCfg numRegs} (hpos : s.core.pos < E.N_c) (hc : PkPre E s c) :
    let hbs : s.core.pos < E.bs.length := E.hN ▸ hpos
    DetTAt (spec := spec) w M p o 24 c (fun c' => PkPre E s c' ∧
      c'.data.regs u3 = (E.bs[s.core.pos]'hbs).toNat ∧ c'.data.regs u2 = (if pkIsVar s.core.st then 1 else 0) ∧
      c'.data.regs u5 = 1) 24 E.B := by
  intro hbs; have hw := E.hw; have hw16 : 16 ≤ w := by pm_omega
  obtain ⟨-, -, hxh⟩ := blob_facts (by pm_omega : 0 < w) E.hBlob
  have hdiv_le : (9 * s.core.pos) / w ≤ (9 * E.bs.length) / w := Nat.div_le_div_right (by pm_omega)
  have hb256 : (E.bs[s.core.pos]'hbs).toNat < 256 := (E.bs[s.core.pos]'hbs).isLt
  have hfh := E.hfh; have hfLx := E.hfLx; have hB := E.hB
  obtain ⟨hbR, hbT⟩ := blkSplitAt (oB := o + 19) (hb : BlockAt p o (rdCode ++ pkReadTail)) (by rw [rdCode_length])
  refine detTAt_step_detBT4 (rdCode_detBT4 hbR (E.x + 1) (9 * s.core.pos) E.B hw16
      (fits_mono hfh (by pm_omega)) (fits_mono hfLx (by pm_omega)) (by pm_omega) (le_rfl : 9 ≤ 9))
    ⟨hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.2.1, hc.rS, hc.2.2.2.2.2.1⟩ le_rfl
    (fun c1 ⟨hq1, hm1, hk1, hu3⟩ => ?_) rfl (by rw [rdCode_length]; pm_omega) (by pm_omega)
  obtain ⟨hq, hfp, hhp, hW, hM, hB', hA, hE, hD, hS, hP, hF, hlow, hsl⟩ := hc
  rw [rdVal_byte hw16 E.hBlob hlow hbs] at hu3
  have hc1 : PkPre E s c1 :=
    ⟨hq1.trans hq, (hk1 regFp (by decide)).trans hfp, (hk1 regHp (by decide)).trans hhp,
     (hk1 xW (by decide)).trans hW, (hk1 xMask (by decide)).trans hM, (hk1 xB (by decide)).trans hB',
     (hk1 xA (by decide)).trans hA, (hk1 xE (by decide)).trans hE, (hk1 xD (by decide)).trans hD,
     (hk1 xS (by decide)).trans hS, (hk1 xP (by decide)).trans hP, (hk1 xF (by decide)).trans hF, hm1.symm ▸ hlow, hm1.symm ▸ hsl⟩
  have hsh : 174088 >>> s.core.st ≤ 174088 := Nat.shiftRight_le _ _
  have hand : (174088 >>> s.core.st) &&& 1 ≤ 1 := Nat.and_le_right
  have hu3s : (1 + 2 * (E.bs[s.core.pos]'hbs).toNat) >>> 1 = (E.bs[s.core.pos]'hbs).toNat := by
    rw [Nat.shiftRight_eq_div_pow]; pm_omega
  refine detTAt_csym_ns_end hbT (by csym_run_d pkReadTail)
    (by pm_csym_safe [hu3, hc1.rD, hu3s]) (by exact True.intro)
    (fun c2 hq2 hr2 hm2 => ⟨pkPre_keep hc1 hq2 hr2 hm2, by csym_reg hr2 [hu3, hu3s],
      by csym_reg hr2 [hc1.rD, pkIsVar]
         rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hand with h | h <;> simp [h],
      by csym_reg hr2 []⟩) rfl (by rw [rdCode_length]) (by simp [rdCode_length])

private theorem pkVar_da (E : PkEnv w) (o : Nat) (hb : BlockAt p o (pkVar o))
    {b : Nat} {s : PkSt} {c : RAMCfg numRegs} (hst : s.core.st ≤ 21) (hwf : s.core.wf E.N_c)
    (hpos : s.core.pos < E.N_c) (hv : pkIsVar s.core.st = true) (hb_eq : (E.bs[s.core.pos]'(E.hN ▸ hpos)).toNat = b)
    (hp0 : PkPre E s c) (hu3 : c.data.regs u3 = b) :
    DetTAt (spec := spec) w M p o 58 c (PkPre E (pkStep E.N_c E.bs s)) 45 E.B := by
  have hw := E.hw; have hfh := E.hfh; have hfLx := E.hfLx; have hB := E.hB
  have hbs : s.core.pos < E.bs.length := E.hN ▸ hpos; have hb256 : b < 256 := hb_eq ▸ (E.bs[s.core.pos]'hbs).isLt
  have hvp1 : 1 ≤ s.core.vp := hwf.2.2.1; have hfN : Fits w E.N_c := fits_mono hfLx (by pm_omega)
  have hfU32 : Fits w 4294967295 := fits_64 hw (by decide)
  let cap := if s.core.st = 11 then E.N_c else 4294967295
  have hfCap : Fits w cap := by dsimp only [cap]; split_ifs <;> assumption
  have hfVp : Fits w s.core.vp := by
    have hm := hwf.2.2.2.2.1; rcases max_choice 4294967295 E.N_c with h | h <;> (rw [h] at hm; exact fits_mono (by assumption) hm)
  let d := b % 128; let cont := b / 128; let q1 := (cap - s.core.acc) / s.core.vp
  det_split hb [pkVar] => [hbCap, hbDiv1, hbQ1]
  have hCap : DetTAt (spec := spec) w M p o 6 c (fun c2 => PkPre E s c2 ∧ c2.data.regs u3 = b ∧ c2.data.regs u4 = cap) 5 E.B :=
    detTAt_const_ite_cases (s.core.st = 11) u4 11 hbCap (fits_64 hw (by decide))
      (by simp [condHolds, exec, set_regs, hp0.rD])
      (fun h11 hbT => by
        have hP : PkPre E s (goto (exec (.const u4 11) c) (o + 1 + 1 + 2)) := by
          obtain ⟨hq, hfp, hhp, hW, hM, hB', hA, hE, hD, hS, hP, hF, hlo, hsl⟩ := hp0
          exact ⟨hq, hfp, hhp, hW, hM, hB', hA, hE, hD, hS, hP, hF, hlo, hsl⟩
        have h3' : (goto (exec (.const u4 11) c) (o + 1 + 1 + 2)).data.regs u3 = b := by simp [goto, exec, set_regs, hu3]
        generalize goto (exec (.const u4 11) c) (o + 1 + 1 + 2) = c1 at hP h3' ⊢
        refine detTAt_csym_ns_end hbT (by csym_run)
          (by pm_csym_safe [hP.rE, Nat.mul_div_right _ (by decide : 0 < 9)]) (by exact True.intro)
          (fun c2 hq2 hr2 hm2 => ⟨pkPre_keep hP hq2 hr2 hm2, (csym_reg_keep hr2 u3).trans h3',
            by dsimp only [cap]; rw [ite_eq_left h11]; csym_reg hr2 [hP.rE, Nat.mul_div_right _ (by decide : 0 < 9)]⟩)
          rfl rfl (by simp))
      (fun h11 hbE => by
        have hP : PkPre E s (goto (exec (.const u4 11) c) (o + 2)) := by
          obtain ⟨hq, hfp, hhp, hW, hM, hB', hA, hE, hD, hS, hP, hF, hlo, hsl⟩ := hp0
          exact ⟨hq, hfp, hhp, hW, hM, hB', hA, hE, hD, hS, hP, hF, hlo, hsl⟩
        have h3' : (goto (exec (.const u4 11) c) (o + 2)).data.regs u3 = b := by simp [goto, exec, set_regs, hu3]
        generalize goto (exec (.const u4 11) c) (o + 2) = c1 at hP h3' ⊢
        refine detTAt_csym_ns_end hbE (by csym_run) (by pm_csym_safe []) (by exact True.intro)
          (fun c2 hq2 hr2 hm2 => ⟨pkPre_goto _ _ (pkPre_keep hP hq2 hr2 hm2), (csym_reg_keep hr2 u3).trans h3',
            by dsimp only [goto, cap]; rw [ite_eq_right h11]; csym_reg hr2 []⟩)
          rfl rfl (by simp)) rfl (by pm_omega)
  refine detTAt_step hCap rfl (fun c2 ⟨hP2, h32, h42⟩ => ?_) (by pm_omega) (by pm_omega)
  have hfSub : Fits w (cap - s.core.acc) := fits_mono hfCap (Nat.sub_le _ _)
  have hfQ1 : Fits w ((cap - s.core.acc) / s.core.vp) := fits_mono hfSub (Nat.div_le_self _ _)
  pm_csym_step_ns 5 hbDiv1 [pkVarDiv1] [h32, h42, hP2.rP, hP2.rF] => c3 hq3 hr3 hm3
  have hP3 := pkPre_keep hP2 hq3 hr3 hm3
  have h13 : c3.data.regs u1 = d := by csym_reg hr3 [h32]; rfl
  have h23 : c3.data.regs u2 = cont := by csym_reg hr3 [h32]; rfl
  have h33 : c3.data.regs u3 = q1 := by csym_reg hr3 [h42, hP2.rP, hP2.rF]; rfl
  have h43 : c3.data.regs u4 = cap := (csym_reg_keep hr3 u4).trans h42
  refine pkIte (q1 < d) 44 1 hbQ1 hP3 (by simp [condHolds, h33, h13])
    (fun hq1 hbF _ hP _ => pkFail_da hbF hP (by unfold pkStep; dsimp only [q1, d, cap] at hq1; simp [hpos, hbs, hv, hb_eq, hq1]))
    (fun hq1 hbOk c3g hP3g hr3' => by
      have hmul1 : d * s.core.vp ≤ cap - s.core.acc := (Nat.le_div_iff_mul_le hvp1).mp (by pm_omega)
      have hacc_le : s.core.acc ≤ cap := by
        have := hwf.2.2.2.2.2.2.1 hv; by_cases h1 : 1 < s.core.vp
        · have := hwf.2.2.2.2.2.1 ⟨hv, h1⟩; dsimp only [cap]; pm_omega
        · pm_omega
      let acc1 := s.core.acc + d * s.core.vp; let pos1 := s.core.pos + 1
      let s1 : PkSt := ⟨⟨s.core.st, pos1, acc1, s.core.vp⟩, s.slots⟩
      have hfMul1 : Fits w (d * s.core.vp) := fits_mono hfCap (le_trans hmul1 (Nat.sub_le _ _))
      have hfAcc1 : Fits w acc1 := fits_mono hfCap (by dsimp only [acc1]; pm_omega)
      have h13' := (hr3' u1).trans h13; have h23' := (hr3' u2).trans h23; have h43' := (hr3' u4).trans h43
      obtain ⟨hbUpd, hbCIte⟩ := blkSplitAt (oB := o + 17) (hbOk : BlockAt p (o + 12) (pkVarUpd ++ _)) (by rw [pkVarUpd_length])
      pm_csym_step_ns 5 hbUpd [pkVarUpd] [h13', hP3g.rS, hP3g.rP, hP3g.rF] => c4 hq4 hr4 hm4
      have hP4 : PkPre E s1 c4 := pkPre_upd hP3g hq4 hr4 hm4 ((csym_reg_keep hr4 xD).trans hP3g.rD)
        (by csym_reg hr4 [hP3g.rS, pos1]; pm_omega) (by csym_reg hr4 [h13', hP3g.rP, hP3g.rF, acc1])
        ((csym_reg_keep hr4 xF).trans hP3g.rF)
      have h14 : c4.data.regs u1 = d := (csym_reg_keep hr4 u1).trans h13'
      have h24 : c4.data.regs u2 = cont := (csym_reg_keep hr4 u2).trans h23'
      have h44 : c4.data.regs u4 = cap := (csym_reg_keep hr4 u4).trans h43'
      have h54 : c4.data.regs u5 = 1 := by csym_reg hr4 []
      refine pkIte (cont = 1) 30 7 hbCIte hP4 (by simp [condHolds, h24, h54])
        (fun hc1 hbCont c4g hP4g hr4' => by
          let q2 := (cap - acc1) / 128; have h44' := (hr4' u4).trans h44
          have hfSub2 : Fits w (cap - acc1) := fits_mono hfCap (Nat.sub_le _ _)
          have hfQ2 : Fits w ((cap - acc1) / 128) := fits_mono hfSub2 (Nat.div_le_self _ _)
          obtain ⟨hbC1, hbC2⟩ := blkSplitAt (oB := o + 52) (hbCont : BlockAt p (o + 49) ([.const u5 128, .bin .sub u3 u4 xP, .bin .div u3 u3 u5] ++ _)) rfl
          pm_csym_step_ns 3 hbC1 [] [s1, h44', hP4g.rP] => c5 hq5 hr5 hm5
          have hP5 := pkPre_keep hP4g hq5 hr5 hm5
          have h35 : c5.data.regs u3 = q2 := by csym_reg hr5 [s1, h44', hP4g.rP]; rfl
          have h55 : c5.data.regs u5 = 128 := by csym_reg hr5 []
          refine pkIte (q2 < s.core.vp) 1 1 hbC2 hP5 (by simp [s1, condHolds, h35, hP5.rF])
            (fun hq2 hbF _ hP _ => pkFail_da hbF hP (by unfold pkStep; dsimp only [s1, q1, q2, acc1, pos1, d, cont, cap] at hq1 hc1 hq2 ⊢; simp [hpos, hbs, hv, hb_eq, hq1, hc1, hq2]))
            (fun hq2 hbMul _ hP5g hr5' => by
              have hvp128 : s.core.vp * 128 ≤ cap - acc1 := (Nat.le_div_iff_mul_le (by norm_num)).mp (by pm_omega)
              have hfVp128 : Fits w (s.core.vp * 128) := fits_mono hfCap (le_trans hvp128 (Nat.sub_le _ _))
              have h55' := (hr5' u5).trans h55
              pm_csym_end_ns hbMul [] [s1, hP5g.rF, h55'] => c6 hq6 hr6 hm6
              have hsOut : pkStep E.N_c E.bs s = ⟨⟨s.core.st, pos1, acc1, s.core.vp * 128⟩, s.slots⟩ := by
                unfold pkStep; dsimp only [s1, q1, q2, acc1, pos1, d, cont, cap] at hq1 hc1 hq2 ⊢; simp [hpos, hbs, hv, hb_eq, hq1, hc1, hq2]
              exact hsOut ▸ pkPre_upd (s := s1) hP5g hq6 hr6 hm6 ((csym_reg_keep hr6 xD).trans hP5g.rD)
                ((csym_reg_keep hr6 xS).trans hP5g.rS) ((csym_reg_keep hr6 xP).trans hP5g.rP)
                (by csym_reg hr6 [s1, hP5g.rF, h55'])))
        (fun hc1 hbEnd c4g hP4g hr4' => by
          let canVal := (s.core.vp - 1) * (1 - d)
          have hmul_le : canVal ≤ s.core.vp := le_trans (Nat.mul_le_mul_left _ (Nat.sub_le 1 d)) (by pm_omega)
          have hfCan : Fits w ((s.core.vp - 1) * (1 - d)) := fits_mono hfVp hmul_le
          have hcan_iff : 0 < canVal ↔ (1 < s.core.vp ∧ d = 0) := by
            dsimp only [canVal]; by_cases hd0 : d = 0 <;> simp [hd0, show d ≠ 0 → 1 - d = 0 by pm_omega]
          have h14' := (hr4' u1).trans h14; have h54' := (hr4' u5).trans h54
          obtain ⟨hbCan, hbCI⟩ := blkSplitAt (oB := o + 22) (hbEnd : BlockAt p (o + 18) ([.bin .sub u3 xF u5, .bin .sub u1 u5 u1, .bin .mul u3 u3 u1, .const u4 0] ++ _)) rfl
          pm_csym_step_ns 4 hbCan [] [s1, hP4g.rF, h14', h54'] => c5 hq5 hr5 hm5
          have hP5 := pkPre_keep hP4g hq5 hr5 hm5
          have h35 : c5.data.regs u3 = canVal := by csym_reg hr5 [s1, hP4g.rF, h14', h54']; rfl
          have h45 : c5.data.regs u4 = 0 := by csym_reg hr5 []
          have h55 : c5.data.regs u5 = 1 := (csym_reg_keep hr5 u5).trans h54'
          refine pkIte (1 < s.core.vp ∧ d = 0) 23 1 hbCI hP5 (by simp [condHolds, h45, h35, hcan_iff])
            (fun hcan hbF _ hP _ => pkFail_da hbF hP (by unfold pkStep; dsimp only [s1, q1, acc1, pos1, d, cont, cap] at hq1 hc1 hcan ⊢; simp [hpos, hbs, hv, hb_eq, hc1, hcan]))
            (fun hcan hbSt c5g hP5g hr5' => by
              let sl1 := Function.update s.slots (s.core.st / 2) acc1; let s2 : PkSt := ⟨⟨s.core.st, pos1, acc1, s.core.vp⟩, sl1⟩
              have h55' := (hr5' u5).trans h55; have hshr : s.core.st >>> 1 = s.core.st / 2 := Nat.shiftRight_eq_div_pow _ 1
              have hst_div : s.core.st / 2 ≤ 8 := by have := (isVar_iff_cases hst).mp hv; pm_omega
              obtain ⟨hbStP, hbStI⟩ := blkSplitAt (oB := o + 27) (hbSt : BlockAt p (o + 23) ([.bin .shiftRight u1 xD u5, .bin .add u1 regHp u1, .store u1 xP, .const u4 11] ++ _)) rfl
              pm_csym_step 4 hbStP [] [s1, hP5g.hp, hP5g.rD, h55', hshr] => c6 hq6 hr6 hm6
              csym_eval [s1, hP5g.hp, hP5g.rD, hP5g.rP, h55', hshr] at hm6
              have hP6 : PkPre E s2 c6 := pkPre_slot (s := s1) hP5g hq6 hr6 hm6 ((csym_reg_keep hr6 xD).trans hP5g.rD)
                ((csym_reg_keep hr6 xS).trans hP5g.rS) ((csym_reg_keep hr6 xP).trans hP5g.rP) ((csym_reg_keep hr6 xF).trans hP5g.rF)
              have h46 : c6.data.regs u4 = 11 := by csym_reg hr6 []
              have h56 : c6.data.regs u5 = 1 := (csym_reg_keep hr6 u5).trans h55'
              refine pkIte (s.core.st = 11) 3 14 hbStI hP6 (by simp [s2, condHolds, hP6.rD, h46])
                (fun h11 hb11 c6g hP6g hr6' => by
                  let rem1 := E.N_c - pos1; have h56' := (hr6' u5).trans h56
                  obtain ⟨hb11P, hb11I⟩ := blkSplitAt (oB := o + 35) (hb11 : BlockAt p (o + 32) ([.const u4 9, .bin .sub u3 xE xS, .bin .div u3 u3 u4] ++ _)) rfl
                  have hrem_div : (9 * E.N_c - 9 * pos1) / 9 = rem1 := by dsimp only [rem1, pos1]; pm_omega
                  pm_csym_step_ns 3 hb11P [] [s2, hP6g.rE, hP6g.rS, hrem_div, rem1, pos1] => c7 hq7 hr7 hm7
                  have hP7 := pkPre_keep hP6g hq7 hr7 hm7
                  have h37 : c7.data.regs u3 = rem1 := by csym_reg hr7 [s2, hP6g.rE, hP6g.rS, hrem_div]
                  have h47 : c7.data.regs u4 = 9 := by csym_reg hr7 []
                  have h57 : c7.data.regs u5 = 1 := (csym_reg_keep hr7 u5).trans h56'
                  refine pkIte (rem1 < acc1) 8 1 hb11I hP7 (by simp [s2, condHolds, h37, hP7.rP])
                    (fun hrem hbF _ hP _ => pkFail_da hbF hP (by unfold pkStep; dsimp only [s2, q1, acc1, pos1, rem1, sl1, d, cont, cap] at hq1 hc1 hcan hrem ⊢; rw [h11] at hv hq1 ⊢; simp only [↓reduceIte] at hq1; simp [hpos, hbs, hv, hb_eq, hq1, hc1, hcan, hrem]))
                    (fun hrem hbOk11 _ hP7g hr7' => by
                      have h47' := (hr7' u4).trans h47; have h57' := (hr7' u5).trans h57
                      have hacc_pos : 9 * pos1 + acc1 * 9 ≤ 9 * E.N_c + 1 := by dsimp only [rem1, pos1] at hrem ⊢; pm_omega
                      have hfAcc9 : Fits w (acc1 * 9) := fits_mono hfLx (by pm_omega)
                      have hfPos9 : Fits w (9 * pos1 + acc1 * 9) := fits_mono hfLx hacc_pos
                      pm_csym_end hbOk11 [pkVar11Ok] [s2, hP7g.hp, hP7g.rS, hP7g.rP, h47', h57'] => c8 hq8 hr8 hm8
                      csym_eval [s2, hP7g.hp, hP7g.rS] at hm8
                      have hsOut : pkStep E.N_c E.bs s = ⟨⟨12, pos1 + acc1, 0, 1⟩, Function.update sl1 4 (9 * pos1)⟩ := by
                        unfold pkStep; dsimp only [s2, q1, acc1, pos1, rem1, sl1, d, cont, cap] at hq1 hc1 hcan hrem ⊢; rw [h11] at hv hq1 ⊢; simp only [↓reduceIte] at hq1; simp [hpos, hbs, hv, hb_eq, hq1, hc1, hcan, hrem]
                      exact hsOut ▸ pkPre_slot hP7g hq8 hr8 hm8 (by csym_reg hr8 [])
                        (by csym_reg hr8 [s2, hP7g.rS, hP7g.rP, h47']; ring) (by csym_reg hr8 []) (by csym_reg hr8 [h57'])))
                (fun h11 hbNxt _ hP6g hr6' => by
                  have h56' := (hr6' u5).trans h56
                  pm_csym_end_ns hbNxt [pkVarNext] [s2, hP6g.rD, h56'] => c7 hq7 hr7 hm7
                  have hsOut : pkStep E.N_c E.bs s = ⟨⟨s.core.st + 1, pos1, 0, 1⟩, sl1⟩ := by
                    unfold pkStep; dsimp only [s2, q1, acc1, pos1, sl1, d, cont, cap] at hq1 hc1 hcan ⊢; rw [ite_eq_right h11] at hq1; simp [hpos, hbs, hv, hb_eq, hq1, hc1, hcan, h11]
                  exact hsOut ▸ pkPre_upd hP6g hq7 hr7 hm7 (by csym_reg hr7 [s2, hP6g.rD, h56'])
                    ((csym_reg_keep hr7 xS).trans hP6g.rS) (by csym_reg hr7 []) (by csym_reg hr7 [h56'])))))

private theorem pkNonVar_da (E : PkEnv w) (o : Nat) (hb : BlockAt p o (pkNonVar o))
    {b : Nat} {s : PkSt} {c : RAMCfg numRegs} (hst : s.core.st ≤ 21)
    (hpos : s.core.pos < E.N_c) (hnv : pkIsVar s.core.st = false) (hb_eq : (E.bs[s.core.pos]'(E.hN ▸ hpos)).toNat = b)
    (hp0 : PkPre E s c) (hu3 : c.data.regs u3 = b) (hu5 : c.data.regs u5 = 1) :
    DetTAt (spec := spec) w M p o 63 c (PkPre E (pkStep E.N_c E.bs s)) 40 E.B := by
  have hw := E.hw; have hfh := E.hfh; have hfLx := E.hfLx; have hB := E.hB
  have hbs : s.core.pos < E.bs.length := E.hN ▸ hpos
  exact pkConstIte (s.core.st = 2) 2 52 8 hb hp0 (fits_64 hw (by decide)) (by simp [condHolds, exec, set_regs, hp0.rD])
    (fun hst2 hb2 _ hP1 hr1 => by
      have h31 := (hr1 u3 (by decide)).trans hu3; have h51 := (hr1 u5 (by decide)).trans hu5
      refine pkConstIte (b = 8) 8 1 4 (hb2 : BlockAt p _ (.const u4 8 :: _)) hP1 (fits_64 hw (by decide)) (by simp [condHolds, exec, set_regs, h31])
        (fun hb8 hbT _ hP2 hr2 => by
          have h52 := (hr2 u5 (by decide)).trans h51
          pm_csym_end hbT [pkSt2Then] [hP2.hp, hP2.rS] => c3 hq3 hr3 hm3
          csym_eval [hP2.hp, h52] at hm3
          have hsOut : pkStep E.N_c E.bs s = ⟨⟨3, s.core.pos + 1, s.core.acc, s.core.vp⟩, Function.update s.slots 0 1⟩ := by
            unfold pkStep; rw [hst2] at hnv; simp [hpos, hbs, hnv, hst2, hb_eq, hb8]
          exact hsOut ▸ pkPre_slot (idx := 0) hP2 hq3 hr3 (by simpa using hm3) (by csym_reg hr3 [])
            (by csym_reg hr3 [hP2.rS]; pm_omega) ((csym_reg_keep hr3 xP).trans hP2.rP) ((csym_reg_keep hr3 xF).trans hP2.rF))
        (fun hb8 hbE _ hP2 _ => by
          pm_csym_end_ns hbE [] [] => c3 hq3 hr3 hm3
          have hsOut : pkStep E.N_c E.bs s = ⟨⟨4, s.core.pos, s.core.acc, s.core.vp⟩, s.slots⟩ := by
            unfold pkStep; rw [hst2] at hnv; simp [hpos, hbs, hnv, hst2, hb_eq, hb8]
          exact hsOut ▸ pkPre_upd hP2 hq3 hr3 hm3 (by csym_reg hr3 [])
            ((csym_reg_keep hr3 xS).trans hP2.rS) ((csym_reg_keep hr3 xP).trans hP2.rP) ((csym_reg_keep hr3 xF).trans hP2.rF)))
    (fun hst2 hbET c1 hP1 hr1 => by
      let tbl := if s.core.st < 8 then expLo else if s.core.st < 16 then expMid else expHi
      have hfTbl : Fits w tbl := by dsimp only [tbl]; split_ifs <;> exact fits_64 hw (by decide)
      have h31 := (hr1 u3 (by decide)).trans hu3; have h51 := (hr1 u5 (by decide)).trans hu5
      det_split hbET [pkExpTag] => [hbTbl, hbExpP, hbTagI]
      have hTblDet : DetTAt (spec := spec) w M p (o + 2) 9 c1 (fun c3 => PkPre E s c3 ∧ c3.data.regs u2 = tbl ∧ c3.data.regs u3 = b ∧ c3.data.regs u5 = 1) 7 E.B :=
        detTAt_const_ite_cases (s.core.st < 8) u4 8 hbTbl (fits_64 hw (by decide)) (by simp [condHolds, exec, set_regs, hP1.rD])
          (fun hlt8 hbL => by
            have hP : PkPre E s (goto (exec (.const u4 8) c1) (o + 2 + 1 + 6 + 2)) := by
              obtain ⟨hq, hfp, hhp, hW, hM, hB', hA, hE, hD, hS, hP, hF, hlo, hsl⟩ := hP1
              exact ⟨hq, hfp, hhp, hW, hM, hB', hA, hE, hD, hS, hP, hF, hlo, hsl⟩
            refine detTAt_csym_ns_end hbL (by csym_run) (by pm_csym_safe []) (by exact True.intro)
              (fun c3 hq3 hr3 hm3 => ⟨pkPre_keep hP hq3 hr3 hm3,
                by dsimp only [tbl]; rw [ite_eq_left hlt8]; csym_reg hr3 []; rfl,
                (csym_reg_keep hr3 u3).trans (by simp [goto, exec, set_regs, h31]),
                (csym_reg_keep hr3 u5).trans (by simp [goto, exec, set_regs, h51])⟩) rfl rfl (by simp))
          (fun hlt8 hbMH => by
            have hP' : PkPre E s (goto (exec (.const u4 8) c1) (o + 2 + 2)) := by
              obtain ⟨hq, hfp, hhp, hW, hM, hB', hA, hE, hD, hS, hP, hF, hlo, hsl⟩ := hP1
              exact ⟨hq, hfp, hhp, hW, hM, hB', hA, hE, hD, hS, hP, hF, hlo, hsl⟩
            have h3' : (goto (exec (.const u4 8) c1) (o + 2 + 2)).data.regs u3 = b := by simp [goto, exec, set_regs, h31]
            have h5' : (goto (exec (.const u4 8) c1) (o + 2 + 2)).data.regs u5 = 1 := by simp [goto, exec, set_regs, h51]
            generalize goto (exec (.const u4 8) c1) (o + 2 + 2) = c1b at hP' h3' h5' ⊢
            exact detTAt_const_ite_cases (s.core.st < 16) u4 16 hbMH (fits_64 hw (by decide)) (by simp [condHolds, exec, set_regs, hP'.rD])
              (fun hlt16 hbM => by
                have hP'' : ∀ pc', PkPre E s (goto (exec (.const u4 16) c1b) pc') := fun _ => by
                  obtain ⟨hq, hfp, hhp, hW, hM, hB', hA, hE, hD, hS, hP, hF, hlo, hsl⟩ := hP'
                  exact ⟨hq, hfp, hhp, hW, hM, hB', hA, hE, hD, hS, hP, hF, hlo, hsl⟩
                refine detTAt_csym_ns_end hbM (by csym_run) (by pm_csym_safe []) (by exact True.intro)
                  (fun c3 hq3 hr3 hm3 => ⟨pkPre_goto _ _ (pkPre_keep (hP'' _) hq3 hr3 hm3),
                    by dsimp only [goto, tbl]; rw [ite_eq_right hlt8, ite_eq_left hlt16]; csym_reg hr3 []; rfl,
                    (csym_reg_keep hr3 u3).trans (by simp [goto, exec, set_regs, h3']),
                    (csym_reg_keep hr3 u5).trans (by simp [goto, exec, set_regs, h5'])⟩) rfl rfl (by simp))
              (fun hlt16 hbH => by
                have hP'' : ∀ pc', PkPre E s (goto (exec (.const u4 16) c1b) pc') := fun _ => by
                  obtain ⟨hq, hfp, hhp, hW, hM, hB', hA, hE, hD, hS, hP, hF, hlo, hsl⟩ := hP'
                  exact ⟨hq, hfp, hhp, hW, hM, hB', hA, hE, hD, hS, hP, hF, hlo, hsl⟩
                refine detTAt_csym_ns_end hbH (by csym_run) (by pm_csym_safe []) (by exact True.intro)
                  (fun c3 hq3 hr3 hm3 => ⟨pkPre_goto _ _ (pkPre_goto _ _ (pkPre_keep (hP'' _) hq3 hr3 hm3)),
                    by dsimp only [goto, tbl]; rw [ite_eq_right hlt8, ite_eq_right hlt16]; csym_reg hr3 []; rfl,
                    (csym_reg_keep hr3 u3).trans (by simp [goto, exec, set_regs, h3']),
                    (csym_reg_keep hr3 u5).trans (by simp [goto, exec, set_regs, h5'])⟩) rfl rfl (by simp))
              rfl (by pm_omega)) rfl (by pm_omega)
      refine detTAt_step hTblDet rfl (fun c3 ⟨hP3, h23, h33, h53⟩ => ?_) (by pm_omega) (by pm_omega)
      have hand7 : s.core.st &&& 7 ≤ 7 := Nat.and_le_right
      have hsh : (s.core.st &&& 7) <<< 3 < 64 := by rw [Nat.shiftLeft_eq]; pm_omega
      have hshr_le : tbl >>> ((s.core.st &&& 7) <<< 3) ≤ tbl := Nat.shiftRight_le _ _
      have hfShr : Fits w (tbl >>> ((s.core.st &&& 7) <<< 3)) := fits_mono hfTbl hshr_le
      have hand255 : (tbl >>> ((s.core.st &&& 7) <<< 3)) &&& 255 ≤ 255 := Nat.and_le_right
      pm_csym_step_ns 7 hbExpP [pkExpPost] [hP3.rD, h23] => c4 hq4 hr4 hm4
      have hP4 := pkPre_keep hP3 hq4 hr4 hm4
      have h24 : c4.data.regs u2 = pkExpByte s.core.st := by csym_reg hr4 [hP3.rD, h23, pkExpByte, tbl]
      have h34 : c4.data.regs u3 = b := (csym_reg_keep hr4 u3).trans h33
      have h54 : c4.data.regs u5 = 1 := (csym_reg_keep hr4 u5).trans h53
      refine pkIte (b = pkExpByte s.core.st) 1 33 hbTagI hP4 (by simp [condHolds, h34, h24])
        (fun hexp hbTM c4g hP4g hr4' => by
          let pos1 := s.core.pos + 1; let rem1 := E.N_c - pos1; let s1 : PkSt := ⟨⟨s.core.st, pos1, s.core.acc, s.core.vp⟩, s.slots⟩
          have h54' := (hr4' u5).trans h54
          have hdiv_rem : (9 * E.N_c - (9 * s.core.pos + 9)) / 9 = rem1 := by dsimp only [rem1, pos1]; pm_omega
          have hshr576 : 576 >>> s.core.st ≤ 576 := Nat.shiftRight_le _ _
          have hand576 : (576 >>> s.core.st) &&& 1 ≤ 1 := Nat.and_le_right
          obtain ⟨hbTP, hbTI⟩ := blkSplitAt (oB := o + 28) (by simpa only [pkTagMatch, Nat.add_assoc] using hbTM : BlockAt p (o + 21) (pkTagPre ++ _)) (by rw [pkTagPre_length])
          pm_csym_step_ns 7 hbTP [pkTagPre] [hP4g.rE, hP4g.rS, hP4g.rD, h54', hdiv_rem, rem1, pos1] => c5 hq5 hr5 hm5
          have hP5 : PkPre E s1 c5 := pkPre_upd hP4g hq5 hr5 hm5 ((csym_reg_keep hr5 xD).trans hP4g.rD)
            (by csym_reg hr5 [hP4g.rS, pos1]; pm_omega) ((csym_reg_keep hr5 xP).trans hP4g.rP) ((csym_reg_keep hr5 xF).trans hP4g.rF)
          have h25 : c5.data.regs u2 = (if pkIs69 s.core.st then 1 else 0) := by
            csym_reg hr5 [hP4g.rD, h54', pkIs69]
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hand576 with h | h <;> simp [h]
          have h35 : c5.data.regs u3 = rem1 := by csym_reg hr5 [hP4g.rE, hP4g.rS, hdiv_rem]
          have h55 : c5.data.regs u5 = 1 := (csym_reg_keep hr5 u5).trans h54'
          refine pkIte (pkIs69 s.core.st = true) 13 11 hbTI hP5 (by simp [condHolds, h25, h55])
            (fun h69 hb69 _ hP5g hr5' => by
              have h35' := (hr5' u3).trans h35; have h55' := (hr5' u5).trans h55
              refine pkConstIte (rem1 < 32) 32 7 1 (hb69 : BlockAt p _ (.const u4 32 :: _)) hP5g (fits_64 hw (by decide)) (by simp [condHolds, exec, set_regs, h35'])
                (fun hr32 hbF _ hP _ => pkFail_da hbF hP (by unfold pkStep; dsimp only [s1, pos1, rem1] at hr32 ⊢; simp [hpos, hbs, hnv, hst2, hb_eq, hexp, h69, hr32]))
                (fun hr32 hbOk69 _ hP6 hr6 => by
                  have h56 := (hr6 u5 (by decide)).trans h55'
                  have hpos32 : 9 * pos1 + 288 ≤ 9 * E.N_c + 1 := by dsimp only [rem1, pos1] at hr32 ⊢; pm_omega
                  pm_csym_end hbOk69 [pk69Ok] [s1, hP6.hp, hP6.rD, hP6.rS, h56, pos1] => c7 hq7 hr7 hm7
                  csym_eval [s1, hP6.hp, hP6.rD, hP6.rS] at hm7
                  have hsOut : pkStep E.N_c E.bs s = ⟨⟨s.core.st + 1, pos1 + 32, s.core.acc, s.core.vp⟩, Function.update s.slots (s.core.st / 3) (9 * pos1)⟩ := by
                    unfold pkStep; dsimp only [s1, pos1, rem1] at hr32 ⊢; simp [hpos, hbs, hnv, hst2, hb_eq, hexp, h69, hr32]
                  exact hsOut ▸ pkPre_slot (s := s1) hP6 hq7 hr7 hm7 (by csym_reg hr7 [s1, hP6.rD, h56])
                    (by csym_reg hr7 [s1, hP6.rS]; pm_omega) ((csym_reg_keep hr7 xP).trans hP6.rP) ((csym_reg_keep hr7 xF).trans hP6.rF)))
            (fun h69 hbN69 _ hP5g hr5' => by
              have h35' := (hr5' u3).trans h35; have h55' := (hr5' u5).trans h55
              refine pkConstIte (s.core.st = 21) 21 1 9 (hbN69 : BlockAt p _ (.const u4 21 :: _)) hP5g (fits_64 hw (by decide)) (by simp [s1, condHolds, exec, set_regs, hP5g.rD])
                (fun h21 hb21 _ hP6 hr6 => by
                  have h36 := (hr6 u3 (by decide)).trans h35'
                  refine pkConstIte (rem1 = 1568) 1568 1 5 (hb21 : BlockAt p _ (.const u4 1568 :: _)) hP6 (fits_64 hw (by decide)) (by simp [condHolds, exec, set_regs, h36])
                    (fun hr1568 hbOk21 _ hP7 _ => by
                      pm_csym_end hbOk21 [pk21Ok] [s1, hP7.hp] => c8 hq8 hr8 hm8
                      csym_eval [s1, hP7.hp, hP7.rS] at hm8
                      have hsOut : pkStep E.N_c E.bs s = ⟨⟨22, E.N_c, s.core.acc, s.core.vp⟩, Function.update s.slots 9 (9 * pos1)⟩ := by
                        unfold pkStep; dsimp only [s1, pos1, rem1] at hr1568 ⊢; rw [h21] at hnv h69; simp [hpos, hbs, hnv, hb_eq, hexp, h69, h21, hr1568]
                      exact hsOut ▸ pkPre_slot (s := s1) hP7 hq8 hr8 hm8 (by csym_reg hr8 [])
                        (by csym_reg hr8 [hP7.rE]) ((csym_reg_keep hr8 xP).trans hP7.rP) ((csym_reg_keep hr8 xF).trans hP7.rF))
                    (fun hr1568 hbF _ hP7 _ => pkFail_da hbF hP7 (by unfold pkStep; dsimp only [s1, pos1, rem1] at hr1568 ⊢; rw [h21] at hnv h69; simp [hpos, hbs, hnv, hb_eq, hexp, h69, h21, hr1568])))
                (fun h21 hbInc _ hP6 hr6 => by
                  have h56 := (hr6 u5 (by decide)).trans h55'
                  pm_csym_end_ns hbInc [] [s1, hP6.rD, h56] => c7 hq7 hr7 hm7
                  have hsOut : pkStep E.N_c E.bs s = ⟨⟨s.core.st + 1, pos1, s.core.acc, s.core.vp⟩, s.slots⟩ := by
                    unfold pkStep; dsimp only [s1, pos1]; simp [hpos, hbs, hnv, hst2, hb_eq, hexp, h69, h21]
                  exact hsOut ▸ pkPre_upd (s := s1) hP6 hq7 hr7 hm7 (by csym_reg hr7 [s1, hP6.rD, h56])
                    ((csym_reg_keep hr7 xS).trans hP6.rS) ((csym_reg_keep hr7 xP).trans hP6.rP) ((csym_reg_keep hr7 xF).trans hP6.rF))))
        (fun hexp hbF _ hP _ => pkFail_da hbF hP (by unfold pkStep; simp [hpos, hbs, hnv, hst2, hb_eq, hexp])))

private theorem pkBody_da (E : PkEnv w) (oB : Nat) (hb : BlockAt p oB (pkBody oB))
    {s : PkSt} {c : RAMCfg numRegs} (hst : s.core.st ≤ 21) (hwf : s.core.wf E.N_c)
    (hc : PkRealizes w E.fp E.hp E.x E.N_c E.m0 E.q0 s c) :
    DetTAt (spec := spec) w M p oB 151 c (PkRealizes w E.fp E.hp E.x E.N_c E.m0 E.q0 (pkStep E.N_c E.bs s)) 74 E.B := by
  have hw := E.hw
  obtain ⟨hbCore, hb21⟩ := blkSplitAt (oB := oB + 150) (hb : BlockAt p oB (pkBodyCore oB ++ [.const u4 21])) (by rw [pkBodyCore_length])
  have hCore : DetTAt (spec := spec) w M p oB 150 c (PkPre E (pkStep E.N_c E.bs s)) 73 E.B :=
    pkIte (s.core.pos < E.N_c) 1 147 hbCore hc.1 (by simp [condHolds, hc.1.rS, hc.1.rE])
      (fun hpos hbIn _ hp0g _ => by
        obtain ⟨hbRd, hbBr⟩ := blkSplitAt (oB := oB + 27) (hbIn : BlockAt p (oB + 3) (pkReadPre ++ _)) (by rw [pkReadPre_length])
        refine detTAt_step (pkReadPre_da E (oB + 3) hbRd hpos hp0g) rfl (fun c1 ⟨hp1, hu3, hu2, hu5⟩ => ?_) (by pm_omega) (by pm_omega)
        exact pkIte (pkIsVar s.core.st = true) 63 58 hbBr hp1 (by simp [condHolds, hu2, hu5])
          (fun hv hbV _ hp1g hr1 => detTAt_reidx (pkVar_da E (oB + 92) hbV hst hwf hpos hv rfl hp1g ((hr1 u3).trans hu3)) rfl rfl (by pm_omega))
          (fun hv hbNV _ hp1g hr1 => detTAt_reidx (pkNonVar_da E (oB + 28) hbNV hst hpos (Bool.eq_false_iff.mpr hv) rfl hp1g ((hr1 u3).trans hu3) ((hr1 u5).trans hu5)) rfl rfl (by pm_omega)))
      (fun hpos hbF _ hp0g _ => pkFail_da hbF hp0g (by unfold pkStep; simp [hpos]))
  refine detTAt_step hCore rfl (fun c1 hp1 => ?_) (by pm_omega) (by pm_omega)
  pm_csym_end_ns hb21 [] [] => c2 hq2 hr2 hm2
  exact ⟨pkPre_keep hp1 hq2 hr2 hm2, by csym_reg hr2 []⟩

/-- Unified `DetTB` theorem for `pkParse w o` (171 instructions, `≤ N_c + 3350` steps, touching `< B`). -/
theorem pkParse_detTB (o : Nat) (hb : BlockAt p o (pkParse w o))
    (hbase fp hp x q0 : Nat) (bs : List (BitVec 8)) (m0 : Nat → Nat) (B : Nat) (hw : 64 ≤ w)
    (hBlob : BlobAt w m0 hbase hp x (BitCodec.encode bs)) (hfh : Fits w (hp + 10))
    (hfLx : Fits w (9 * bs.length + 1)) (hB : hp + 10 ≤ B) :
    let N_c := bs.length; let F := 43 + N_c / 128
    DetTB (spec := spec) w M p o 171
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.regs xA = x ∧ c.data.mem = m0)
      (fun _ c' => PkRealizes w fp hp x N_c m0 q0 (runFrom F N_c bs (PkSt.init m0 hp)) c')
      (N_c + 3350) (fun _ => B) := by
  intro N_c F
  let E : PkEnv w := ⟨hbase, fp, hp, x, N_c, q0, B, bs, m0, rfl, hw, hBlob, hfh, hfLx, hB⟩
  obtain ⟨hbInit, hbLoop⟩ := blkSplitAt (oB := o + 18) (hb : BlockAt p o (pkInit w ++ pkLoop (o + 18))) (by rw [pkInit_length])
  obtain ⟨hBr, hBody, hJmp⟩ := loopParts 151 hbLoop (pkBody_length _)
  set s0 := PkSt.init m0 hp
  obtain ⟨K, hKle, hrun, hmid, hend, -⟩ := runFrom_iter_spec bs rfl F s0
    (wf_idle N_c 0 0 (by decide) (by decide) (Nat.zero_le _)) (by rw [show s0.core = init4 from rfl, pkPot4_init])
  have hLoop : ∀ k (hk : k ≤ K) (c : RAMCfg numRegs),
      PkRealizes w fp hp x N_c m0 q0 ((pkStep N_c bs)^[K - k] s0) c →
      DetTAt (spec := spec) w M p (o + 18) 153 c (PkRealizes w fp hp x N_c m0 q0 (runFrom F N_c bs s0)) (76 * k + 1) B := by
    intro k; induction k with
    | zero =>
      intro _ c ⟨hp0, hu4⟩
      exact detTAt_loop_done (lb := 151) hBr (by simp [condHolds, hu4, hp0.rD]; exact hend)
        (by rw [hrun]; exact ⟨by simpa [Nat.sub_zero] using pkPre_goto (E := E) c _ hp0, hu4⟩) (by pm_omega) (by pm_omega)
    | succ k ih =>
      intro hk c ⟨hp0, hu4⟩
      obtain ⟨hst_j, hwf_j⟩ := hmid (K - (k + 1)) (by pm_omega)
      have hit_eq : pkStep N_c bs ((pkStep N_c bs)^[K - (k + 1)] s0) = (pkStep N_c bs)^[K - k] s0 := by
        rw [← Function.iterate_succ_apply' (f := pkStep N_c bs), show (K - (k + 1)).succ = K - k by pm_omega]
      refine detTAt_loop_step (lb := 151) (tB := 74) hBr hJmp (by simp [condHolds, hu4, hp0.rD]; pm_omega) ?_ (by pm_omega) (by pm_omega)
      exact detTAt_mono (pkBody_da E (o + 18 + 1) hBody hst_j hwf_j ⟨pkPre_goto (E := E) c _ hp0, hu4⟩)
        (fun c1 hc1 => detTAt_reidx (ih (by pm_omega) (goto c1 (o + 18)) ⟨pkPre_goto (E := E) c1 _ (hit_eq ▸ hc1.1), hc1.2⟩) rfl rfl (by pm_omega))
        rfl le_rfl le_rfl
  exact detTAt_intro fun c hc => detTAt_step (pkInit_da E o hbInit hc) rfl
    (fun c1 hc1 => detTAt_reidx (hLoop K le_rfl c1 (by simpa [Nat.sub_self] using hc1)) rfl (by pm_omega) (by dsimp only [F] at hKle; pm_omega))
    (by pm_omega) (by pm_omega)

/-- Master deterministic block theorem for `pkParse w o` (171 instructions, `≤ N_c + 3350` steps). -/
theorem pkParse_det (o : Nat) (hb : BlockAt p o (pkParse w o))
    (hbase fp hp x q0 : Nat) (bs : List (BitVec 8)) (m0 : Nat → Nat) (hw : 64 ≤ w)
    (hBlob : BlobAt w m0 hbase hp x (BitCodec.encode bs)) (hfh : Fits w (hp + 10)) (hfLx : Fits w (9 * bs.length + 1)) :
    let N_c := bs.length; let F := 43 + N_c / 128
    ∃ g, DetB (spec := spec) w M p o 171
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.regs xA = x ∧ c.data.mem = m0)
      g (fun _ c' => PkRealizes w fp hp x N_c m0 q0 (runFrom F N_c bs (PkSt.init m0 hp)) c') (N_c + 3350) :=
  detTB_toDetB (pkParse_detTB o hb hbase fp hp x q0 bs m0 (hp + 10) hw hBlob hfh hfLx le_rfl)

end Det

/-! ### 5.3 Wide-field accounting (`wideSum_pkParse ≤ 770`) -/

set_option linter.unusedSimpArgs false in
theorem wideSum_pkParse {N w o : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) (ho : o + 171 ≤ N) :
    wideSum N (pkParse w o) ≤ 770 := by
  widesum_auto

end Computational.Proofs.WordRAM.Compile.Templates.PreKeyParse
