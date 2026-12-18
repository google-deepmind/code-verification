/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineWireInner  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineWordOps2  -- proof-setup: allow-public-import
meta import Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline
meta import Lean

/-!
# Inline `parsePreKeyWire` (`B 32 → .opt (.prod U32 (.prod hdrT (B 32)))`, lane L1b)

Untrusted. Macro-free Word-RAM entry for `AtomicPureOp.parsePreKeyWire` (`cost = 96`), `64 ≤ w`.
Unified `DetTB` proof yields both `OK` and `OKT`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineParsePreKey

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
  if (← Lean.Meta.withConfig (fun c => { c with zetaDelta := false }) <| Lean.Meta.withReducible do
      let saved ← Lean.saveState
      try g.assumption; return true
      catch _ => Lean.restoreState saved; return false) then
    return
  if (← Lean.Meta.withConfig (fun c => { c with zetaDelta := false }) <| Lean.Meta.withReducible do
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
      let ty ← if decl.type.hasExprMVar then Lean.instantiateMVars decl.type else pure decl.type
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


open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond Fits wordsFor unpackWords)
open _root_.ReductionDsl (Sig Ty Env Ops Expr AtomicPureOp AtomicSort atomicSig atomicPureOps
  PB PU32 B U32 hdrT hdrV e2eDecodePreKeyMsg e2eHdrOfPreKeyMsg)
open _root_.CryptoVerification.E2E (PreKeyMessageFields u32 vecU8)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec AgreeOn Repr_transfer)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK codeUn)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideSum)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (GenW genW_un)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.MacroExt (ExprOK.unaryDet opReq)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (BlockExitsTouched GenOKT genTouched_un InlineOp.OKT InlineTbl.OKT)
open Computational.Proofs.WordRAM.Compile.InlineWordOps (encode_toU8)
open Computational.Proofs.WordRAM.Compile.InlineWordOps2 (fits_of_le64 wordBlob_repr)
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (sb unpackWords_eq_iff_sb testBit_false_of_lt_pow)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2 u3 u4 u5 copyLoop copyLoop_length fits_two_pow_le)
open Computational.Proofs.WordRAM.Compile.Templates.BlobCopy (wordsFor_eq SegSt)
open Computational.Proofs.WordRAM.Compile.Templates.BytesOps (enc_len enc_gD_last blob_facts)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (iteCode iteCode_length
  fits_64 DetTAt DetTB detTAt_intro detTB_toDetB detTB_toBlockExitsTouched detTAt_reidx
  detTAt_step detTAt_step_detBT4 detTAt_step_detBT4Ex detTAt_const_ite_cases seg_loop_detBT4
  csym_reg_keep detTAt_csym detTAt_csym_end detTAt_csym_ns detTAt_csym_ns_end sTB sTBe)
open Computational.Proofs.WordRAM.Compile.Templates.PreKeyParse (eq_bytes_of_e2eDecodePreKeyMsg
  inner_len_lt_bytes PkSt runFrom runFrom_pk_decode_some runFrom_pk_decode_none PkPreEnd PkRealizes
  pkParse pkParse_length pkParse_detTB wideSum_pkParse)
open Computational.Proofs.WordRAM.Compile.InlineWireInner (sb_slice_eq wireInnerLd wireInnerLd_length wireInnerLd_detBT4)
open Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline (blk_r blk_cast singleTbl_OK singleTbl_bnd)

/-! ## 1. Pure `parsePreKeyWire` characterization & representation helpers -/

private theorem parsePreKeyWire_eval_some (ℓ : Nat) (Pt : Type) (bs : List (BitVec 8))
    (m : PreKeyMessageFields) (h : e2eDecodePreKeyMsg bs = some m) :
    (atomicPureOps ℓ Pt).eval .parsePreKeyWire bs = some (m.regId, (hdrV (e2eHdrOfPreKeyMsg m), m.inner)) := by
  have hlt : m.inner.length < bs.length := eq_bytes_of_e2eDecodePreKeyMsg h ▸ inner_len_lt_bytes m
  change (e2eDecodePreKeyMsg bs).map (fun m => (m.regId, (hdrV (e2eHdrOfPreKeyMsg m), m.inner.take bs.length))) = _
  simp [h, List.take_of_length_le (Nat.le_of_lt hlt)]

private theorem u32_repr {ℓ : Nat} {Pt : Type} [BitCodec Pt] {w hbase hp p : Nat} {mem : Nat → Nat}
    (hw : 64 ≤ w) (v : BitVec 32) (hp0 : 0 < p) (hbp : hbase ≤ p) (hp2 : p + 2 ≤ hp)
    (hm0 : mem p = 32) (hm1 : mem (p + 1) = v.toNat) :
    Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase hp mem U32 v p :=
  wordBlob_repr (by show BitCodec.encode v = BitCodec.encode (BitVec.ofNat 32 v.toNat); simp)
    (by norm_num) (by pm_omega) (fits_of_le64 hw (by norm_num)) hp0 hbp hp2 hm0 hm1

private theorem pu32_repr {ℓ : Nat} {Pt : Type} [BitCodec Pt] {w hbase hp p : Nat} {mem : Nat → Nat}
    (hw : 64 ≤ w) (v : BitVec 32) (hp0 : 0 < p) (hbp : hbase ≤ p) (hp2 : p + 2 ≤ hp)
    (hm0 : mem p = 32) (hm1 : mem (p + 1) = v.toNat) :
    Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase hp mem PU32 (u32 v) p :=
  wordBlob_repr (by show BitCodec.encode v = BitCodec.encode (BitVec.ofNat 32 v.toNat); simp)
    (by norm_num) (by pm_omega) (fits_of_le64 hw (by norm_num)) hp0 hbp hp2 hm0 hm1

private theorem pbytes_vec_repr {ℓ : Nat} {Pt : Type} [BitCodec Pt] {w hbase hp p : Nat} {mem : Nat → Nat}
    (n : ℕ+) (v : List.Vector (BitVec 8) n) (hp0 : 0 < p) (hfL : Fits w (9 * (n : Nat) + 1))
    (hBlob : BlobAt w mem hbase hp p (BitCodec.encode v.toList)) :
    Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase hp mem (PB n) (vecU8 v) p := by
  have henc : @sEnc (atomicSig ℓ Pt) _ (.pbytes n) (vecU8 v) = BitCodec.encode v.toList := encode_toU8 v.toList
  simp only [Computational.Proofs.WordRAM.Compile.Interface.Repr, henc, enc_len, v.toList_length]; exact ⟨hp0, hfL, hBlob⟩

private theorem repr_prod_mk {S : Sig} {w hb hp p x1 x2 : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {mem : Nat → Nat} {t u : Ty S} {a : t.denote} {b : u.denote}
    (h1 : Repr w enc hb hp mem t a x1) (h2 : Repr w enc hb hp mem u b x2)
    (hm1 : mem p = x1) (hm2 : mem (p + 1) = x2) (hp0 : 0 < p) (hbp : hb ≤ p) (hp2 : p + 2 ≤ hp) :
    Repr w enc hb hp mem (.prod t u) (a, b) p := ⟨hp0, hbp, hp2, hm1 ▸ h1, hm2 ▸ h2⟩

/-! ## 2. Code blocks -/

@[expose] def parsePreKeyX (n : Nat) : Nat := 40 * n + 66000
@[expose] def parsePreKeyNone (dst : Nat) : List (RAMInstr numRegs) :=
  [.const u4 0, .const u1 dst, .bin .add u1 regFp u1, .store u1 u4]
@[expose] def pkAllocInit : List (RAMInstr numRegs) :=
  [.copy xF regHp, .const u1 10, .bin .add u1 xF u1, .store u1 xA, .const u1 11, .bin .add regHp regHp u1]
@[expose] def allocSlicePre (slotIdx : Nat) : List (RAMInstr numRegs) :=
  [.const u1 10, .bin .add u1 xF u1, .load xA u1, .const u1 slotIdx, .bin .add u1 xF u1, .load xS u1,
   .const u4 9, .bin .mul u2 u2 u4, .bin .add xE xS u2, .const u5 1, .bin .add u3 u2 u5,
   .store regHp u3, .bin .add xD regHp u5, .const xP 0, .store xD xP]
@[expose] def allocSlicePost : List (RAMInstr numRegs) :=
  [.load u1 regHp, .const u2 1, .bin .sub u1 u1 u2, .bin .div u1 u1 xW,
   .bin .add regHp regHp u1, .bin .add regHp regHp u2, .bin .add regHp regHp u2]
@[expose] def allocSlice (slotIdx oA : Nat) : List (RAMInstr numRegs) :=
  allocSlicePre slotIdx ++ (copyLoop (oA + 15) ++ allocSlicePost)
@[expose] def pkPass1 (o1 : Nat) : List (RAMInstr numRegs) := [.const u2 32] ++ allocSlice 3 (o1 + 1)
@[expose] def pkPass2 (o2 : Nat) : List (RAMInstr numRegs) := [.const u2 32] ++ allocSlice 2 (o2 + 1)
@[expose] def pkPass3 (o3 : Nat) : List (RAMInstr numRegs) := [.const u2 1568] ++ allocSlice 9 (o3 + 1)
@[expose] def ldSlotF (r : Fin numRegs) (j : Nat) : List (RAMInstr numRegs) := [.const u1 j, .bin .add u1 xF u1, .load r u1]
@[expose] def pkPass4 (o4 : Nat) : List (RAMInstr numRegs) := ldSlotF u2 5 ++ allocSlice 4 (o4 + 3)
@[expose] def mkU32InPlace (r : Fin numRegs) : List (RAMInstr numRegs) :=
  [.copy u1 regHp, .store regHp u4, .bin .add regHp regHp u5, .store regHp r, .bin .add regHp regHp u5, .copy r u1]
@[expose] def mkPairD (fstR sndR : Fin numRegs) : List (RAMInstr numRegs) :=
  [.copy u1 regHp, .store regHp fstR, .bin .add regHp regHp u5, .store regHp sndR, .bin .add regHp regHp u5, .copy xD u1]
@[expose] def pkBuildScalars : List (RAMInstr numRegs) :=
  [.const u5 1, .const u4 32] ++ ldSlotF xP 6 ++ ldSlotF xMask 7 ++ ldSlotF xB 8 ++ ldSlotF xA 1 ++ ldSlotF xS 0 ++
  mkU32InPlace xP ++ mkU32InPlace xMask ++ mkU32InPlace xB ++ mkU32InPlace xA ++
  [.store regHp xA, .bin .mul xA xS regHp, .bin .add regHp regHp u5]
@[expose] def pkBuildHdr : List (RAMInstr numRegs) :=
  [.const u5 1, .const u4 2, .const u1 11, .bin .add xE xF u1, .const u3 288, .bin .div u3 u3 xW,
   .bin .add u3 u3 u4, .bin .add xS xE u3, .bin .add u2 xS u3, .const u3 14112, .bin .div u3 u3 xW,
   .bin .add u3 u3 u4, .bin .add u3 u2 u3] ++
  mkPairD xB u2 ++ mkPairD xA xD ++ mkPairD xMask xD ++ mkPairD xS xD ++ mkPairD xE xD
@[expose] def pkBuildOuter (dst : Nat) : List (RAMInstr numRegs) :=
  mkPairD xD u3 ++ mkPairD xP xD ++
  [.store regHp xD, .const u1 dst, .bin .add u1 regFp u1, .store u1 regHp, .bin .add regHp regHp u5]
@[expose] def parsePreKeySome (dst oS : Nat) : List (RAMInstr numRegs) :=
  pkAllocInit ++ (pkPass1 (oS + 6) ++ (pkPass2 (oS + 67) ++ (pkPass3 (oS + 128) ++
    (pkPass4 (oS + 189) ++ (pkBuildScalars ++ (pkBuildHdr ++ pkBuildOuter dst))))))
@[expose] def parsePreKeyOut (dst o : Nat) : List (RAMInstr numRegs) :=
  [.const u2 22] ++ iteCode (.eq xD u2) (parsePreKeyNone dst) (parsePreKeySome dst (o + 7)) (o + 1)
@[expose] def parsePreKeyFin (w dst oF : Nat) : List (RAMInstr numRegs) :=
  (wireInnerLd dst ++ pkParse w (oF + 5)) ++ parsePreKeyOut dst (oF + 176)

@[simp] theorem parsePreKeyNone_length (dst : Nat) : (parsePreKeyNone dst).length = 4 := rfl
@[simp] theorem allocSlice_length (s oA : Nat) : (allocSlice s oA).length = 60 := by simp [allocSlice, allocSlicePre, allocSlicePost]
@[simp] theorem parsePreKeySome_length (dst oS : Nat) : (parsePreKeySome dst oS).length = 356 := by
  simp [parsePreKeySome, pkAllocInit, pkPass1, pkPass2, pkPass3, pkPass4, ldSlotF, pkBuildScalars, pkBuildHdr, pkBuildOuter, mkU32InPlace, mkPairD]
@[simp] theorem parsePreKeyOut_length (dst o : Nat) : (parsePreKeyOut dst o).length = 363 := by simp [parsePreKeyOut, iteCode_length]
@[simp] theorem parsePreKeyFin_length (w dst oF : Nat) : (parsePreKeyFin w dst oF).length = 539 := by simp [parsePreKeyFin]

/-! ## 3. Unified deterministic + touched-bound block proofs -/

section Det

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

@[expose] def ParsePreKeyPost {ℓ : Nat} {Pt : Type} (w : Nat)
    (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
    (hb fp hp dst : Nat) (bs : List (BitVec 8)) (m0 : Nat → Nat) (q0 : Nat) (c' : RAMCfg numRegs) : Prop :=
  c'.queries = q0 ∧ c'.data.regs regFp = fp ∧ hp ≤ c'.data.regs regHp ∧ c'.data.regs regHp ≤ hp + parsePreKeyX bs.length ∧
  (∀ a, a < hp → a ≠ fp + dst → c'.data.mem a = m0 a) ∧
  Repr (S := atomicSig ℓ Pt) w enc hb (c'.data.regs regHp) c'.data.mem
    (.opt (.prod U32 (.prod hdrT (B 32)))) ((atomicPureOps ℓ Pt).eval .parsePreKeyWire bs) (c'.data.mem (fp + dst))

@[expose] def PkSliceSt (w fp hp0 hpCur x q0 : Nat) (m0 : Nat → Nat) (sf : PkSt) (c : RAMCfg numRegs) : Prop :=
  c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hpCur ∧ c.data.regs xW = w ∧
  c.data.regs xMask = 2 ^ w - 1 ∧ c.data.regs xB = 511 ∧ c.data.regs xF = hp0 ∧
  (∀ z, z < hp0 → c.data.mem z = m0 z) ∧ (∀ j, j < 10 → c.data.mem (hp0 + j) = sf.slots j) ∧
  c.data.mem (hp0 + 10) = x + 1

private structure PkOutEnv (w : Nat) where
  bs : List (BitVec 8)
  m : PreKeyMessageFields
  hdec : e2eDecodePreKeyMsg bs = some m
  hbase : Nat
  dst : Nat
  fp : Nat
  hp0 : Nat
  x : Nat
  q0 : Nat
  B : Nat
  m0 : Nat → Nat
  sf : PkSt
  hw : 64 ≤ w
  hdst : fp + dst < hbase
  hhb : hbase ≤ hp0
  hfit : Fits w (hp0 + (40 * bs.length + 66000))
  hB : hp0 + (40 * bs.length + 66000) ≤ B
  hBlob : BlobAt w m0 hbase hp0 x (BitCodec.encode bs)

private def PkOutEnv.hp1 (E : PkOutEnv w) : Nat := E.hp0 + 11
private def PkOutEnv.hp2 (E : PkOutEnv w) : Nat := E.hp1 + (288 / w + 2)
private def PkOutEnv.hp3 (E : PkOutEnv w) : Nat := E.hp2 + (288 / w + 2)
private def PkOutEnv.hp4 (E : PkOutEnv w) : Nat := E.hp3 + (14112 / w + 2)
private def PkOutEnv.hp5 (E : PkOutEnv w) : Nat := E.hp4 + ((9 * E.m.inner.length) / w + 2)

private theorem PkOutEnv.hp_bounds (E : PkOutEnv w) :
    E.hp0 + 11 ≤ E.hp1 ∧ E.hp1 ≤ E.hp2 ∧ E.hp2 ≤ E.hp3 ∧ E.hp3 ≤ E.hp4 ∧ E.hp4 ≤ E.hp5 ∧
    E.hp5 + 24 ≤ E.hp0 + (40 * E.bs.length + 66000) := by
  have h1 : 0 ≤ 288 / w := Nat.zero_le _
  have h2 : 0 ≤ 14112 / w := Nat.zero_le _
  have h3 : 0 ≤ (9 * E.m.inner.length) / w := Nat.zero_le _
  have h4 := Nat.div_le_self 288 w; have h5 := Nat.div_le_self 14112 w
  have h6 := Nat.div_le_self (9 * E.m.inner.length) w
  have hin := inner_len_lt_bytes E.m; rw [← eq_bytes_of_e2eDecodePreKeyMsg E.hdec] at hin
  simp only [PkOutEnv.hp5, PkOutEnv.hp4, PkOutEnv.hp3, PkOutEnv.hp2, PkOutEnv.hp1]; pm_omega

private theorem allocSlice_detTB (E : PkOutEnv w) (slotIdx oA : Nat) (hb : BlockAt p oA (allocSlice slotIdx oA))
    (slice : List (BitVec 8)) (hpCur pos : Nat) (hhp0 : E.hp0 + 11 ≤ hpCur) (hsIdx : slotIdx < 10)
    (hslot : E.sf.slots slotIdx = 9 * pos) (hle : pos + slice.length ≤ E.bs.length)
    (hslice : (E.bs.drop pos).take slice.length = slice)
    (hfh : Fits w (hpCur + (9 * slice.length) / w + 2)) (hB' : hpCur + (9 * slice.length) / w + 2 < E.B) :
    let hpNext := hpCur + (9 * slice.length) / w + 2
    DetTB (spec := spec) w M p oA 60
      (fun c => PkSliceSt w E.fp E.hp0 hpCur E.x E.q0 E.m0 E.sf c ∧ c.data.regs u2 = slice.length)
      (fun c c' => PkSliceSt w E.fp E.hp0 hpNext E.x E.q0 E.m0 E.sf c' ∧ AgreeOn E.hbase hpCur c.data.mem c'.data.mem ∧
        BlobAt w c'.data.mem E.hbase hpNext hpCur (BitCodec.encode slice)) (38 * slice.length + 23) (fun _ => E.B) := by
  intro hpNext; have hw := E.hw; have hw0 : 0 < w := (by pm_omega); have hw16 : 16 ≤ w := (by pm_omega)
  obtain ⟨_, _, hxh⟩ := blob_facts hw0 E.hBlob
  have hz_src := Nat.zero_le (9 * E.bs.length / w); have hz_dst := Nat.zero_le (9 * slice.length / w)
  have hfPos : Fits w (9 * E.bs.length + 1) := fits_mono E.hfit (by pm_omega)
  let Lb := 9 * slice.length + 1
  have hbL : BlockAt p (oA + 15) (copyLoop (oA + 15)) := by simpa [allocSlicePre] using hb.right.left
  have hbQ : BlockAt p (oA + 15 + 38) allocSlicePost := by simpa [allocSlicePre, copyLoop_length] using hb.right.right
  refine detTAt_intro fun c ⟨hc, hu2⟩ => ?_
  obtain ⟨hq, hfp, hhp, hW, hM, hB0, hxF, hlow_in, hsl0, hm10_0⟩ := hc
  let m_in := c.data.mem
  have hms : c.data.mem (E.hp0 + slotIdx) = 9 * pos := (hsl0 slotIdx hsIdx).trans hslot
  have hsrc0 : ∀ i, i < 9 * pos + 9 * slice.length → E.x + 1 + i / w < E.hp0 := fun i hi => by
    have := Nat.div_le_div_right (c := w) (show i ≤ 9 * E.bs.length by pm_omega); pm_omega
  csym_step 15 hb.left [allocSlicePre] [hhp, hxF, hu2, hm10_0, hms] => c1 hq1 hr1 hm1
  csym_eval [hhp, hxF, hu2, hm10_0, hms] at hm1
  have hseg : SegSt w E.fp hpCur Lb m_in E.q0 (fun _ => false) 0 c1 :=
    ⟨hq1.trans hq, (csym_reg_keep hr1 regFp).trans hfp, (csym_reg_keep hr1 regHp).trans hhp,
     (csym_reg_keep hr1 xW).trans hW, (csym_reg_keep hr1 xMask).trans hM, (csym_reg_keep hr1 xB).trans hB0,
     by csym_reg hr1 [hhp], by csym_reg hr1 [],
     fun z hz => by rw [hm1]; pm_upd_fast; rfl, by rw [hm1]; pm_upd_fast; dsimp only [Lb]; pm_omega, fun _ hi => by pm_omega,
     by rw [hm1, show hpCur + 1 + 0 / w = hpCur + 1 by simp, Function.update_self]; simp⟩
  refine detTAt_step_detBT4Ex (seg_loop_detBT4 (spec := spec) (M := M) (oL := oA + 15) (Nbound := oA + 15 + 38)
      hbL E.fp hpCur Lb E.B m_in E.q0 (fun _ => false) 0 (E.x + 1) (9 * pos) slice.length E.hp0 hw16
      (fits_mono hfPos (by pm_omega))
      (fits_mono hfh (by have := Nat.div_le_div_right (c := w) (show 9 * pos + 9 * slice.length ≤ 9 * E.bs.length by pm_omega); pm_omega))
      (fits_mono hfPos (by pm_omega)) (fits_mono hfh (by rw [Nat.zero_add]; pm_omega))
      (fun i hi => lt_of_lt_of_le (hsrc0 i hi) (by pm_omega)) (by rw [Nat.zero_add]; pm_omega) le_rfl)
    ⟨hseg, by csym_reg hr1 [hxF, hm10_0], by csym_reg hr1 [hxF, hms],
     by csym_reg hr1 [hxF, hu2, hms]; pm_omega, (csym_reg_keep hr1 xF).trans hxF⟩
    le_rfl (fun c2 ⟨⟨hq2, hF2, hH2, hW2, hM2, hB2, _, _, hlow1, hhd1, hbits1, hinv1⟩, hxF2⟩ => ?_)
    rfl (by simp [copyLoop_length]) (by pm_omega)
  have hd_sub : (Lb - 1) / w ≤ Lb := le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)
  refine detTAt_csym_ns_end hbQ (by csym_run_d allocSlicePost)
    (by pm_csym_safe [hH2, hW2, hhd1, Lb, Nat.add_sub_cancel]) (by pm_csym_touch [hH2])
    (fun c3 hq3 hr3 hm3 => ?_) (by simp [copyLoop_length]) (by simp [copyLoop_length]) (by simp only [copyLoop_length]; pm_omega)
  have hH3 : c3.data.regs regHp = hpNext := by csym_reg hr3 [hH2, hW2, hhd1, Lb, Nat.add_sub_cancel]; dsimp only [hpNext]
  have hlow_cur : ∀ z, z < hpCur → c3.data.mem z = m_in z := fun z hz => by rw [hm3]; exact hlow1 z hz
  refine ⟨⟨hq3.trans hq2, (csym_reg_keep hr3 regFp).trans hF2, hH3, (csym_reg_keep hr3 xW).trans hW2,
    (csym_reg_keep hr3 xMask).trans hM2, (csym_reg_keep hr3 xB).trans hB2, (csym_reg_keep hr3 xF).trans hxF2,
    fun z hz => by rw [hlow_cur z (by pm_omega)]; exact hlow_in z hz,
    fun j hj => by rw [hlow_cur (E.hp0 + j) (by pm_omega)]; exact hsl0 j hj, by rw [hlow_cur (E.hp0 + 10) (by pm_omega)]; exact hm10_0⟩,
    fun z _ hz => hlow_cur z hz, ?_⟩
  have hLb_enc : (BitCodec.encode slice).length = Lb := enc_len slice
  have hwf : wordsFor w (BitCodec.encode slice).length = (9 * slice.length) / w + 1 := by
    rw [hLb_enc, wordsFor_eq hw0 (by dsimp only [Lb]; pm_omega)]; simp only [Lb, Nat.add_sub_cancel]
  refine ⟨by rw [hm3, hhd1, hLb_enc], by have := E.hhb; pm_omega, by rw [hwf]; dsimp only [hpNext]; pm_omega, ?_⟩
  rw [unpackWords_eq_iff_sb hw0]; intro i hi; rw [hLb_enc] at hi
  rw [hm3, show (BitCodec.encode slice)[i]'(by rw [hLb_enc]; exact hi) = (BitCodec.encode slice).getD i false by
    simp [List.getD, List.getElem?_eq_getElem (by rw [hLb_enc]; exact hi)]]
  by_cases hi9 : i < 9 * slice.length
  · have hb1 := hbits1 i (by pm_omega); beta_reduce at hb1; rw [hb1, ite_eq_right (Nat.not_lt_zero i), Nat.sub_zero]
    rw [show sb w m_in (E.x + 1) (9 * pos + i) = sb w E.m0 (E.x + 1) (9 * pos + i) by unfold sb; dsimp only [m_in]; rw [hlow_in _ (hsrc0 (9 * pos + i) (by pm_omega))],
      sb_slice_eq hw0 E.hBlob hle hslice hi9]
  · obtain rfl : i = 9 * slice.length := by dsimp only [Lb] at hi; pm_omega
    rw [enc_gD_last slice]; unfold sb; rw [Nat.zero_add] at hinv1; exact testBit_false_of_lt_pow hinv1 le_rfl

private def pkScLd : List (RAMInstr numRegs) :=
  [.const u5 1, .const u4 32] ++ ldSlotF xP 6 ++ ldSlotF xMask 7 ++ ldSlotF xB 8 ++ ldSlotF xA 1 ++ ldSlotF xS 0
private def pkScSt : List (RAMInstr numRegs) :=
  mkU32InPlace xP ++ mkU32InPlace xMask ++ mkU32InPlace xB ++ mkU32InPlace xA ++
  [.store regHp xA, .bin .mul xA xS regHp, .bin .add regHp regHp u5]
private def pkBuildHdrA : List (RAMInstr numRegs) :=
  [.const u5 1, .const u4 2, .const u1 11, .bin .add xE xF u1, .const u3 288, .bin .div u3 u3 xW,
   .bin .add u3 u3 u4, .bin .add xS xE u3, .bin .add u2 xS u3, .const u3 14112, .bin .div u3 u3 xW,
   .bin .add u3 u3 u4, .bin .add u3 u2 u3]
private def pkBuildHdrB : List (RAMInstr numRegs) :=
  mkPairD xB u2 ++ mkPairD xA xD ++ mkPairD xMask xD ++ mkPairD xS xD ++ mkPairD xE xD

private theorem pkBuildScalars_detTAt (ℓ : Nat) (Pt : Type) [BitCodec Pt] (E : PkOutEnv w)
    (oT : Nat) (c5 : RAMCfg numRegs) (hbSc : BlockAt p oT pkBuildScalars)
    (hhp5_hi : E.hp5 + 24 ≤ E.hp0 + (40 * E.bs.length + 66000))
    (hs0 : E.sf.slots 0 = match E.m.opkId with | none => 0 | some _ => 1)
    (hs1 : E.sf.slots 1 = match E.m.opkId with | none => 0 | some v => v.toNat)
    (hs6 : E.sf.slots 6 = E.m.regId.toNat) (hs7 : E.sf.slots 7 = E.m.spkId.toNat) (hs8 : E.sf.slots 8 = E.m.kpkId.toNat)
    (hst5 : PkSliceSt w E.fp E.hp0 E.hp5 E.x E.q0 E.m0 E.sf c5) :
    DetTAt (spec := spec) w M p oT 44 c5 (fun c6 =>
      c6.queries = E.q0 ∧ c6.data.regs regFp = E.fp ∧ c6.data.regs regHp = E.hp5 + 9 ∧
      c6.data.regs xW = w ∧ c6.data.regs xF = E.hp0 ∧ c6.data.regs xP = E.hp5 ∧
      c6.data.regs xMask = E.hp5 + 2 ∧ c6.data.regs xB = E.hp5 + 4 ∧
      AgreeOn E.hbase E.hp5 c5.data.mem c6.data.mem ∧ (∀ a, a < E.hp0 → c6.data.mem a = E.m0 a) ∧
      Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) E.hbase (E.hp5 + 9) c6.data.mem U32 E.m.regId E.hp5 ∧
      Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) E.hbase (E.hp5 + 9) c6.data.mem PU32 (u32 E.m.spkId) (E.hp5 + 2) ∧
      Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) E.hbase (E.hp5 + 9) c6.data.mem PU32 (u32 E.m.kpkId) (E.hp5 + 4) ∧
      Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) E.hbase (E.hp5 + 9) c6.data.mem (.opt PU32) (E.m.opkId.map u32) (c6.data.regs xA)) 44 E.B := by
  have hw := E.hw; have hhb := E.hhb; have hfit := E.hfit; have hB := E.hB
  have ⟨h01, h12, h23, h34, h45, _⟩ := E.hp_bounds
  have h05 : E.hp0 + 11 ≤ E.hp5 := by pm_omega
  obtain ⟨hq5, hfp5, hhp5, hW5, _, _, hxF5, hlow5, hsl5, _⟩ := hst5
  have hm0_5 : c5.data.mem (E.hp0 + 0) = match E.m.opkId with | none => 0 | some _ => 1 := (hsl5 0 (by decide)).trans hs0
  have hm1_5 : c5.data.mem (E.hp0 + 1) = match E.m.opkId with | none => 0 | some v => v.toNat := (hsl5 1 (by decide)).trans hs1
  have hm6_5 : c5.data.mem (E.hp0 + 6) = E.m.regId.toNat := (hsl5 6 (by decide)).trans hs6
  have hm7_5 : c5.data.mem (E.hp0 + 7) = E.m.spkId.toNat := (hsl5 7 (by decide)).trans hs7
  have hm8_5 : c5.data.mem (E.hp0 + 8) = E.m.kpkId.toNat := (hsl5 8 (by decide)).trans hs8
  have hmul_opk : (match E.m.opkId with | none => 0 | some _ => 1) * (E.hp5 + 8) ≤ E.hp5 + 8 := by cases E.m.opkId <;> simp
  have hbEq : BlockAt p oT (pkScLd ++ pkScSt) := by simpa only [pkBuildScalars, pkScLd, pkScSt, List.append_assoc] using hbSc
  have hbSt : BlockAt p (oT + 17) pkScSt := by have := hbEq.right; rwa [show pkScLd.length = 17 from rfl] at this
  csym_step_ns 17 hbEq.left [pkScLd, ldSlotF, List.cons_append, List.nil_append] [hxF5, Nat.add_assoc, Nat.reduceAdd] => c5b hq5b hr5b hm5b
  have hfp5b : c5b.data.regs regFp = E.fp := (csym_reg_keep hr5b regFp).trans hfp5
  have hhp5b : c5b.data.regs regHp = E.hp5 := (csym_reg_keep hr5b regHp).trans hhp5
  have hW5b : c5b.data.regs xW = w := (csym_reg_keep hr5b xW).trans hW5
  have hxF5b : c5b.data.regs xF = E.hp0 := (csym_reg_keep hr5b xF).trans hxF5
  have hu5_5b : c5b.data.regs u5 = 1 := by csym_reg hr5b []
  have hu4_5b : c5b.data.regs u4 = 32 := by csym_reg hr5b []
  have hxP5b : c5b.data.regs xP = E.m.regId.toNat := by csym_reg hr5b [hxF5, hm6_5]
  have hxM5b : c5b.data.regs xMask = E.m.spkId.toNat := by csym_reg hr5b [hxF5, hm7_5]
  have hxB5b : c5b.data.regs xB = E.m.kpkId.toNat := by csym_reg hr5b [hxF5, hm8_5]
  have hxA5b : c5b.data.regs xA = match E.m.opkId with | none => 0 | some v => v.toNat := by csym_reg hr5b [hxF5, hm1_5]
  have hxS5b : c5b.data.regs xS = match E.m.opkId with | none => 0 | some _ => 1 := by csym_reg hr5b [hxF5, hm0_5]
  clear hr5b
  csym_end hbSt [pkScSt, mkU32InPlace, List.cons_append, List.nil_append] [hhp5b, hu5_5b, hxS5b, Nat.add_assoc, Nat.reduceAdd] => c6 hq6 hr6 hm6
  csym_eval [hhp5b, hu5_5b, hu4_5b, hxP5b, hxM5b, hxB5b, hxA5b, Nat.add_assoc, Nat.reduceAdd] at hm6
  have hRopk6 : Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) E.hbase (E.hp5 + 9) c6.data.mem (.opt PU32) (E.m.opkId.map u32) (c6.data.regs xA) := by
    have hxA6 : c6.data.regs xA = (match E.m.opkId with | none => 0 | some _ => 1) * (E.hp5 + 8) := by
      csym_reg hr6 [hhp5b, hu5_5b, hxS5b, Nat.add_assoc, Nat.reduceAdd]
    rw [hxA6]; cases hopk : E.m.opkId with
    | none => simp [Computational.Proofs.WordRAM.Compile.Interface.Repr]
    | some v =>
      simp only [Option.map_some, Nat.one_mul, Computational.Proofs.WordRAM.Compile.Interface.Repr]
      refine ⟨by pm_omega, by pm_omega, by pm_omega, ?_⟩
      rw [show c6.data.mem (E.hp5 + 8) = E.hp5 + 6 by rw [hm6]; pm_upd_fast]
      exact pu32_repr (p := E.hp5 + 6) hw v (by pm_omega) (by pm_omega) (by pm_omega) (by rw [hm6]; pm_upd_fast) (by rw [hm6]; pm_upd_fast; simp [hopk])
  refine ⟨hq6.trans (hq5b.trans hq5), (csym_reg_keep hr6 regFp).trans hfp5b,
    by csym_reg hr6 [hhp5b, hu5_5b, Nat.add_assoc, Nat.reduceAdd],
    (csym_reg_keep hr6 xW).trans hW5b, (csym_reg_keep hr6 xF).trans hxF5b,
    by csym_reg hr6 [hhp5b], by csym_reg hr6 [hhp5b, hu5_5b, Nat.add_assoc, Nat.reduceAdd],
    by csym_reg hr6 [hhp5b, hu5_5b, Nat.add_assoc, Nat.reduceAdd],
    fun z _ hz => by rw [hm6]; pm_upd_fast; exact congrFun hm5b z,
    fun a ha => by rw [hm6]; pm_upd_fast; rw [hm5b]; exact hlow5 a ha,
    u32_repr (p := E.hp5) hw E.m.regId (by pm_omega) (by pm_omega) (by pm_omega) (by rw [hm6]; pm_upd_fast) (by rw [hm6]; pm_upd_fast),
    pu32_repr (p := E.hp5 + 2) hw E.m.spkId (by pm_omega) (by pm_omega) (by pm_omega) (by rw [hm6]; pm_upd_fast) (by rw [hm6]; pm_upd_fast),
    pu32_repr (p := E.hp5 + 4) hw E.m.kpkId (by pm_omega) (by pm_omega) (by pm_omega) (by rw [hm6]; pm_upd_fast) (by rw [hm6]; pm_upd_fast),
    hRopk6⟩

private theorem pkBuildHdr_detTAt (ℓ : Nat) (Pt : Type) [BitCodec Pt] (E : PkOutEnv w)
    (oH : Nat) (c6 : RAMCfg numRegs) (hbH : BlockAt p oH pkBuildHdr)
    (hhp5_hi : E.hp5 + 24 ≤ E.hp0 + (40 * E.bs.length + 66000))
    (hq6 : c6.queries = E.q0) (hfp6 : c6.data.regs regFp = E.fp) (hhp6 : c6.data.regs regHp = E.hp5 + 9)
    (hW6 : c6.data.regs xW = w) (hxF6 : c6.data.regs xF = E.hp0)
    (hxP6 : c6.data.regs xP = E.hp5) (hxM6 : c6.data.regs xMask = E.hp5 + 2) (hxB6 : c6.data.regs xB = E.hp5 + 4)
    (hRik6 : Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) E.hbase (E.hp5 + 9) c6.data.mem (PB 32) (vecU8 E.m.idPub) E.hp1)
    (hRek6 : Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) E.hbase (E.hp5 + 9) c6.data.mem (PB 32) (vecU8 E.m.baseKey) E.hp2)
    (hRkem6 : Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) E.hbase (E.hp5 + 9) c6.data.mem (PB 1568) (vecU8 E.m.kyberCt) E.hp3)
    (hRspk6 : Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) E.hbase (E.hp5 + 9) c6.data.mem PU32 (u32 E.m.spkId) (E.hp5 + 2))
    (hRkpk6 : Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) E.hbase (E.hp5 + 9) c6.data.mem PU32 (u32 E.m.kpkId) (E.hp5 + 4))
    (hRopk6 : Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) E.hbase (E.hp5 + 9) c6.data.mem (.opt PU32) (E.m.opkId.map u32) (c6.data.regs xA)) :
    DetTAt (spec := spec) w M p oH 43 c6 (fun c7 =>
      c7.queries = E.q0 ∧ c7.data.regs regFp = E.fp ∧ c7.data.regs regHp = E.hp5 + 19 ∧
      c7.data.regs xD = E.hp5 + 17 ∧ c7.data.regs u3 = E.hp4 ∧ c7.data.regs xP = E.hp5 ∧ c7.data.regs u5 = 1 ∧
      AgreeOn E.hbase (E.hp5 + 9) c6.data.mem c7.data.mem ∧ (∀ a, a < E.hp0 → c7.data.mem a = c6.data.mem a) ∧
      Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) E.hbase (E.hp5 + 19) c7.data.mem hdrT (hdrV (e2eHdrOfPreKeyMsg E.m)) (E.hp5 + 17)) 43 E.B := by
  have hw := E.hw; have hhb := E.hhb; have hfit := E.hfit; have hB := E.hB
  have ⟨h01, h12, h23, h34, h45, _⟩ := E.hp_bounds
  have h05 : E.hp0 + 11 ≤ E.hp5 := by pm_omega
  have hf1 : Fits w E.hp1 := fits_mono hfit (by pm_omega)
  have hf2 : Fits w E.hp2 := fits_mono hfit (by pm_omega)
  have hf3 : Fits w E.hp3 := fits_mono hfit (by pm_omega)
  have hf4 : Fits w E.hp4 := fits_mono hfit (by pm_omega)
  have hf288 : Fits w (288 / w) := fits_64 hw (lt_of_le_of_lt (Nat.div_le_self 288 w) (by decide))
  have hf288p : Fits w (288 / w + 2) := fits_64 hw (lt_of_le_of_lt (Nat.add_le_add_right (Nat.div_le_self 288 w) 2) (by decide))
  have hf14112 : Fits w (14112 / w) := fits_64 hw (lt_of_le_of_lt (Nat.div_le_self 14112 w) (by decide))
  have hf14112p : Fits w (14112 / w + 2) := fits_64 hw (lt_of_le_of_lt (Nat.add_le_add_right (Nat.div_le_self 14112 w) 2) (by decide))
  have hbEq : BlockAt p oH (pkBuildHdrA ++ pkBuildHdrB) := by simpa only [pkBuildHdr, pkBuildHdrA, pkBuildHdrB, List.append_assoc] using hbH
  have hbB : BlockAt p (oH + 13) pkBuildHdrB := by have := hbEq.right; rwa [show pkBuildHdrA.length = 13 from rfl] at this
  refine detTAt_csym_ns 13 hbEq.left (by dsimp only [pkBuildHdrA]; csym_run)
    (by csym_eval [hW6, hxF6]
        (try repeat' with_reducible refine And.intro ?_ ?_)
        all_goals first
          | exact True.intro | exact fits_64 hw (by decide)
          | exact hf1 | exact hf2 | exact hf3 | exact hf4
          | exact hf288 | exact hf288p | exact hf14112 | exact hf14112p)
    (by exact True.intro) (fun c0 hq0 hr0 hm0 => ?_) rfl rfl (by pm_omega) (by pm_omega)
  have hfp0 : c0.data.regs regFp = E.fp := (csym_reg_keep hr0 regFp).trans hfp6
  have hhp0 : c0.data.regs regHp = E.hp5 + 9 := (csym_reg_keep hr0 regHp).trans hhp6
  have hxA0 : c0.data.regs xA = c6.data.regs xA := csym_reg_keep hr0 xA
  have hxP0 : c0.data.regs xP = E.hp5 := (csym_reg_keep hr0 xP).trans hxP6
  have hxM0 : c0.data.regs xMask = E.hp5 + 2 := (csym_reg_keep hr0 xMask).trans hxM6
  have hxB0 : c0.data.regs xB = E.hp5 + 4 := (csym_reg_keep hr0 xB).trans hxB6
  have hxE0 : c0.data.regs xE = E.hp1 := by csym_reg hr0 [hxF6]; rfl
  have hxS0 : c0.data.regs xS = E.hp2 := by csym_reg hr0 [hW6, hxF6]; rfl
  have hu2_0 : c0.data.regs u2 = E.hp3 := by csym_reg hr0 [hW6, hxF6]; rfl
  have hu3_0 : c0.data.regs u3 = E.hp4 := by csym_reg hr0 [hW6, hxF6]; rfl
  have hu5_0 : c0.data.regs u5 = 1 := by csym_reg hr0 []
  clear hr0
  csym_end hbB [pkBuildHdrB, mkPairD, List.cons_append, List.nil_append] [hhp0, hu5_0, Nat.add_assoc, Nat.reduceAdd] => c7 hq7 hr7 hm7
  csym_eval [hhp0, hu5_0, hxB0, hu2_0, hxA0, hxM0, hxS0, hxE0, Nat.add_assoc, Nat.reduceAdd] at hm7
  have hlow7 : ∀ z, z < E.hp5 + 9 → c7.data.mem z = c6.data.mem z := fun z hz => by rw [hm7]; pm_upd_fast; exact congrFun hm0 z
  have hag : AgreeOn E.hbase (E.hp5 + 9) c6.data.mem c7.data.mem := fun z _ hz => hlow7 z hz
  have hle : E.hp5 + 9 ≤ E.hp5 + 19 := by pm_omega
  have h5 := repr_prod_mk (p := E.hp5 + 9) (Repr_transfer w _ hag hle _ _ _ hRkpk6) (Repr_transfer w _ hag hle _ _ _ hRkem6) (by rw [hm7]; pm_upd_fast) (by rw [hm7]; pm_upd_fast) (by pm_omega) (by pm_omega) (by pm_omega)
  have h4 := repr_prod_mk (p := E.hp5 + 11) (Repr_transfer w _ hag hle _ _ _ hRopk6) h5 (by rw [hm7]; pm_upd_fast) (by rw [hm7]; pm_upd_fast) (by pm_omega) (by pm_omega) (by pm_omega)
  have h3 := repr_prod_mk (p := E.hp5 + 13) (Repr_transfer w _ hag hle _ _ _ hRspk6) h4 (by rw [hm7]; pm_upd_fast) (by rw [hm7]; pm_upd_fast) (by pm_omega) (by pm_omega) (by pm_omega)
  have h2 := repr_prod_mk (p := E.hp5 + 15) (Repr_transfer w _ hag hle _ _ _ hRek6) h3 (by rw [hm7]; pm_upd_fast) (by rw [hm7]; pm_upd_fast) (by pm_omega) (by pm_omega) (by pm_omega)
  have h1 := repr_prod_mk (p := E.hp5 + 17) (Repr_transfer w _ hag hle _ _ _ hRik6) h2 (by rw [hm7]; pm_upd_fast) (by rw [hm7]; pm_upd_fast) (by pm_omega) (by pm_omega) (by pm_omega)
  exact ⟨hq7.trans (hq0.trans hq6), (csym_reg_keep hr7 regFp).trans hfp0,
    by csym_reg hr7 [hhp0, hu5_0, Nat.add_assoc, Nat.reduceAdd],
    by csym_reg hr7 [hhp0, hu5_0, Nat.add_assoc, Nat.reduceAdd],
    (csym_reg_keep hr7 u3).trans hu3_0, (csym_reg_keep hr7 xP).trans hxP0, (csym_reg_keep hr7 u5).trans hu5_0,
    hag, fun a ha => hlow7 a (by pm_omega), by simp only [hdrT, hdrV, e2eHdrOfPreKeyMsg]; exact h1⟩

private theorem pkBuildTail_detTAt (ℓ : Nat) (Pt : Type) [BitCodec Pt] (E : PkOutEnv w)
    (oT : Nat) (c5 : RAMCfg numRegs) (hb5 : BlockAt p oT (pkBuildScalars ++ (pkBuildHdr ++ pkBuildOuter E.dst)))
    (hhp5_hi : E.hp5 + 24 ≤ E.hp0 + (40 * E.bs.length + 66000))
    (hs0 : E.sf.slots 0 = match E.m.opkId with | none => 0 | some _ => 1)
    (hs1 : E.sf.slots 1 = match E.m.opkId with | none => 0 | some v => v.toNat)
    (hs6 : E.sf.slots 6 = E.m.regId.toNat) (hs7 : E.sf.slots 7 = E.m.spkId.toNat) (hs8 : E.sf.slots 8 = E.m.kpkId.toNat)
    (hst5 : PkSliceSt w E.fp E.hp0 E.hp5 E.x E.q0 E.m0 E.sf c5)
    (hRik5 : Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) E.hbase E.hp5 c5.data.mem (PB 32) (vecU8 E.m.idPub) E.hp1)
    (hRek5 : Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) E.hbase E.hp5 c5.data.mem (PB 32) (vecU8 E.m.baseKey) E.hp2)
    (hRkem5 : Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) E.hbase E.hp5 c5.data.mem (PB 1568) (vecU8 E.m.kyberCt) E.hp3)
    (hRin5 : Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) E.hbase E.hp5 c5.data.mem (_root_.ReductionDsl.B 32) E.m.inner E.hp4) :
    DetTAt (spec := spec) w M p oT 104 c5
      (ParsePreKeyPost (ℓ := ℓ) (Pt := Pt) w (@sEnc (atomicSig ℓ Pt) _) E.hbase E.fp E.hp0 E.dst E.bs E.m0 E.q0) 104 E.B := by
  have hw := E.hw; have hdst := E.hdst; have hhb := E.hhb; have hfit := E.hfit; have hB := E.hB
  have ⟨h01, h12, h23, h34, h45, _⟩ := E.hp_bounds
  have h05 : E.hp0 + 11 ≤ E.hp5 := by pm_omega
  have hb6 : BlockAt p (oT + 44) (pkBuildHdr ++ pkBuildOuter E.dst) := by have := hb5.right; rwa [show pkBuildScalars.length = 44 from rfl] at this
  have hb7 : BlockAt p (oT + 87) (pkBuildOuter E.dst) := by have := hb6.right; rwa [show pkBuildHdr.length = 43 from rfl, show oT + 44 + 43 = oT + 87 by pm_omega] at this
  refine detTAt_step (pkBuildScalars_detTAt ℓ Pt E oT c5 hb5.left hhp5_hi hs0 hs1 hs6 hs7 hs8 hst5) rfl
    (fun c6 ⟨hq6, hfp6, hhp6, hW6, hxF6, hxP6, hxM6, hxB6, hag6, hlow6, hRreg6, hRspk6, hRkpk6, hRopk6⟩ => ?_)
  have hle56 : E.hp5 ≤ E.hp5 + 9 := by pm_omega
  refine detTAt_step (pkBuildHdr_detTAt ℓ Pt E (oT + 44) c6 hb6.left hhp5_hi hq6 hfp6 hhp6 hW6 hxF6 hxP6 hxM6 hxB6
      (Repr_transfer w _ hag6 hle56 _ _ _ hRik5) (Repr_transfer w _ hag6 hle56 _ _ _ hRek5)
      (Repr_transfer w _ hag6 hle56 _ _ _ hRkem5) hRspk6 hRkpk6 hRopk6) (by pm_omega)
    (fun c7 ⟨hq7, hfp7, hhp7, hxD7, hu3_7, hxP7, hu5_7, hag7, hlow7, hRhdr⟩ => ?_)
  have hle67 : E.hp5 + 9 ≤ E.hp5 + 19 := by pm_omega
  csym_end hb7 [pkBuildOuter, mkPairD, List.cons_append, List.nil_append] [hfp7, hhp7, hu5_7, Nat.add_assoc, Nat.reduceAdd] => c8 hq8 hr8 hm8
  csym_eval [hfp7, hhp7, hxD7, hu3_7, hxP7, hu5_7, Nat.add_assoc, Nat.reduceAdd] at hm8
  have hag8 : AgreeOn E.hbase (E.hp5 + 19) c7.data.mem c8.data.mem := fun z hz1 hz2 => by rw [hm8]; pm_upd_fast
  have hle78 : E.hp5 + 19 ≤ E.hp5 + 24 := by pm_omega
  have hhp8 : c8.data.regs regHp = E.hp5 + 24 := by csym_reg hr8 [hhp7, hu5_7, Nat.add_assoc, Nat.reduceAdd]
  have hRreg7 := Repr_transfer w _ hag7 hle67 _ _ _ hRreg6
  have hRin7 := Repr_transfer w _ hag7 hle67 _ _ _ (Repr_transfer w _ hag6 hle56 _ _ _ hRin5)
  refine ⟨hq8.trans hq7, (csym_reg_keep hr8 regFp).trans hfp7, by rw [hhp8]; pm_omega,
    by rw [hhp8]; unfold parsePreKeyX; pm_omega,
    fun a ha hne => by rw [hm8]; pm_upd_fast; exact (hlow7 a ha).trans (hlow6 a ha), ?_⟩
  rw [hhp8, parsePreKeyWire_eval_some ℓ Pt E.bs E.m E.hdec, show c8.data.mem (E.fp + E.dst) = E.hp5 + 23 by rw [hm8]; pm_upd_fast]
  have hhi := repr_prod_mk (p := E.hp5 + 19) (Repr_transfer w _ hag8 hle78 _ _ _ hRhdr) (Repr_transfer w _ hag8 hle78 _ _ _ hRin7)
    (by rw [hm8]; pm_upd_fast) (by rw [hm8]; pm_upd_fast) (by pm_omega) (by pm_omega) (by pm_omega)
  have htop := repr_prod_mk (p := E.hp5 + 21) (Repr_transfer w _ hag8 hle78 _ _ _ hRreg7) hhi
    (by rw [hm8]; pm_upd_fast) (by rw [hm8]; pm_upd_fast) (by pm_omega) (by pm_omega) (by pm_omega)
  exact ⟨by pm_omega, by pm_omega, by pm_omega, by rw [show c8.data.mem (E.hp5 + 23) = E.hp5 + 21 by rw [hm8]; pm_upd_fast]; exact htop⟩

private theorem parsePreKeySome_detTB (ℓ : Nat) (Pt : Type) [BitCodec Pt] (E : PkOutEnv w)
    (oS : Nat) (hb : BlockAt p oS (parsePreKeySome E.dst oS))
    (hsf : E.sf = runFrom (43 + E.bs.length / 128) E.bs.length E.bs (PkSt.init E.m0 E.hp0)) :
    DetTB (spec := spec) w M p oS 356 (PkPreEnd w E.fp E.hp0 E.x E.bs.length E.m0 E.q0 E.sf)
      (fun _ c' => ParsePreKeyPost (ℓ := ℓ) (Pt := Pt) w (@sEnc (atomicSig ℓ Pt) _) E.hbase E.fp E.hp0 E.dst E.bs E.m0 E.q0 c')
      (38 * E.m.inner.length + 62224) (fun _ => E.B) := by
  have hw := E.hw; have hhb := E.hhb; have hfit := E.hfit; have hB := E.hB
  obtain ⟨_, hs0, hs1, ⟨bkPos, hs2, hbk_le, hbk_sl⟩, ⟨ikPos, hs3, hik_le, hik_sl⟩,
    ⟨inPos, hs4, hin_le, hin_sl⟩, hs5, hs6, hs7, hs8, ⟨kyPos, hs9, hky_eq, hky_sl⟩, _⟩ :=
    runFrom_pk_decode_some (F := 43 + E.bs.length / 128) rfl E.hdec E.m0 E.hp0 le_rfl
  rw [← hsf] at hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9
  have hik_len := E.m.idPub.toList_length; have hbk_len := E.m.baseKey.toList_length; have hky_len := E.m.kyberCt.toList_length
  have ⟨h01, h12, h23, h34, h45, h5hi⟩ := E.hp_bounds
  have hbR1 := blk_r 6 hb (show pkAllocInit.length = 6 from rfl)
  have hbR2 := blk_cast (blk_r 61 hbR1 (by simp [pkPass1])) (by pm_omega : oS + 6 + 61 = oS + 67)
  have hbR3 := blk_cast (blk_r 61 hbR2 (by simp [pkPass2])) (by pm_omega : oS + 67 + 61 = oS + 128)
  have hbR4 := blk_cast (blk_r 61 hbR3 (by simp [pkPass3])) (by pm_omega : oS + 128 + 61 = oS + 189)
  have hbR5 := blk_cast (blk_r 63 hbR4 (by simp [pkPass4, ldSlotF])) (by pm_omega : oS + 189 + 63 = oS + 252)
  have constPass : ∀ (sIdx oA hpCur pos : Nat) (sl : List (BitVec 8)),
      BlockAt p oA ([.const u2 sl.length] ++ allocSlice sIdx (oA + 1)) →
      E.hp0 + 11 ≤ hpCur → sIdx < 10 → E.sf.slots sIdx = 9 * pos → pos + sl.length ≤ E.bs.length → (E.bs.drop pos).take sl.length = sl →
      Fits w (hpCur + (9 * sl.length) / w + 2) → hpCur + (9 * sl.length) / w + 2 < E.B →
      DetTB (spec := spec) w M p oA 61 (PkSliceSt w E.fp E.hp0 hpCur E.x E.q0 E.m0 E.sf)
        (fun c c' => PkSliceSt w E.fp E.hp0 (hpCur + (9 * sl.length) / w + 2) E.x E.q0 E.m0 E.sf c' ∧
          AgreeOn E.hbase hpCur c.data.mem c'.data.mem ∧ BlobAt w c'.data.mem E.hbase (hpCur + (9 * sl.length) / w + 2) hpCur (BitCodec.encode sl))
        (38 * sl.length + 24) (fun _ => E.B) := fun sIdx oA hpCur pos sl hbP hhpC hsI hsl hle htr hfh hB' =>
    detTAt_intro fun c hc => detTAt_csym_ns 1 hbP.left (by csym_run) (by pm_csym_safe []) (by trivial) (fun c' hq' hr' hm' =>
      sTBe (allocSlice_detTB E sIdx (oA + 1) hbP.right sl hpCur pos hhpC hsI hsl hle htr hfh hB')
        ⟨⟨hq'.trans hc.1, (csym_reg_keep hr' regFp).trans hc.2.1, (csym_reg_keep hr' regHp).trans hc.2.2.1,
          (csym_reg_keep hr' xW).trans hc.2.2.2.1, (csym_reg_keep hr' xMask).trans hc.2.2.2.2.1,
          (csym_reg_keep hr' xB).trans hc.2.2.2.2.2.1, (csym_reg_keep hr' xF).trans hc.2.2.2.2.2.2.1,
          fun z hz => by rw [hm']; exact hc.2.2.2.2.2.2.2.1 z hz, fun j hj => by rw [hm']; exact hc.2.2.2.2.2.2.2.2.1 j hj,
          by rw [hm']; exact hc.2.2.2.2.2.2.2.2.2⟩, by csym_reg hr' []⟩
        (fun _ ⟨hst, hag, hbl⟩ => ⟨hst, hm' ▸ hag, hbl⟩) rfl rfl le_rfl) rfl (by pm_omega) (by pm_omega)
  refine detTAt_intro fun c ⟨hq0, hfp0, hhp0, hW0, hM0, hB0, hA0, _, _, _, _, _, hlow0, hsl0⟩ => ?_
  csym_step 6 hb.left [pkAllocInit] [hhp0] => c1 hq1 hr1 hm1
  csym_eval [hhp0, hA0] at hm1
  have hst1 : PkSliceSt w E.fp E.hp0 E.hp1 E.x E.q0 E.m0 E.sf c1 :=
    ⟨hq1.trans hq0, (csym_reg_keep hr1 regFp).trans hfp0, by csym_reg hr1 [hhp0]; rfl, (csym_reg_keep hr1 xW).trans hW0,
     (csym_reg_keep hr1 xMask).trans hM0, (csym_reg_keep hr1 xB).trans hB0, by csym_reg hr1 [hhp0],
     fun z hz => by rw [hm1]; pm_upd_fast; exact hlow0 z hz, fun j hj => by rw [hm1]; pm_upd_fast; exact hsl0 j, by rw [hm1]; pm_upd_fast⟩
  have heq2 : E.hp1 + (9 * E.m.idPub.toList.length) / w + 2 = E.hp2 := by rw [hik_len]; rfl
  refine sTB (constPass 3 (oS + 6) E.hp1 ikPos E.m.idPub.toList (by rw [hik_len]; exact hbR1.left)
      h01 (by decide) hs3 (by rw [hik_len]; exact hik_le) (by rw [hik_len]; exact hik_sl)
      (heq2 ▸ fits_mono hfit (by pm_omega)) (heq2 ▸ by pm_omega))
    hst1 (fun c2 ⟨hst2, _, hbl2⟩ => ?_) rfl (by pm_omega) (by rw [hik_len]; clear * -; pm_omega)
  rw [heq2] at hst2 hbl2
  have hR1 : Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) E.hbase E.hp2 c2.data.mem (PB 32) (vecU8 E.m.idPub) E.hp1 :=
    pbytes_vec_repr 32 E.m.idPub (by pm_omega) (fits_64 hw (by decide)) hbl2
  have heq3 : E.hp2 + (9 * E.m.baseKey.toList.length) / w + 2 = E.hp3 := by rw [hbk_len]; rfl
  refine sTB (constPass 2 (oS + 67) E.hp2 bkPos E.m.baseKey.toList (by rw [hbk_len]; exact hbR2.left)
      (by pm_omega) (by decide) hs2 (by rw [hbk_len]; exact hbk_le) (by rw [hbk_len]; exact hbk_sl)
      (heq3 ▸ fits_mono hfit (by pm_omega)) (heq3 ▸ by pm_omega))
    hst2 (fun c3 ⟨hst3, hag3, hbl3⟩ => ?_) (by pm_omega) (by pm_omega) (by rw [hik_len, hbk_len]; clear * -; pm_omega)
  rw [heq3] at hst3 hbl3
  have hR1' := Repr_transfer w _ hag3 h23 _ _ _ hR1
  have hR2 : Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) E.hbase E.hp3 c3.data.mem (PB 32) (vecU8 E.m.baseKey) E.hp2 :=
    pbytes_vec_repr 32 E.m.baseKey (by pm_omega) (fits_64 hw (by decide)) hbl3
  have heq4 : E.hp3 + (9 * E.m.kyberCt.toList.length) / w + 2 = E.hp4 := by rw [hky_len]; rfl
  refine sTB (constPass 9 (oS + 128) E.hp3 kyPos E.m.kyberCt.toList (by rw [hky_len]; exact hbR3.left)
      (by pm_omega) (by decide) hs9 (by rw [hky_len, hky_eq]) (by rw [hky_len]; exact hky_sl)
      (heq4 ▸ fits_mono hfit (by pm_omega)) (heq4 ▸ by pm_omega))
    hst3 (fun c4 ⟨hst4, hag4, hbl4⟩ => ?_) (by pm_omega) (by pm_omega) (by rw [hik_len, hbk_len, hky_len]; clear * -; pm_omega)
  rw [heq4] at hst4 hbl4
  have hR1'' := Repr_transfer w _ hag4 h34 _ _ _ hR1'; have hR2'' := Repr_transfer w _ hag4 h34 _ _ _ hR2
  have hR3 : Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) E.hbase E.hp4 c4.data.mem (PB 1568) (vecU8 E.m.kyberCt) E.hp3 :=
    pbytes_vec_repr 1568 E.m.kyberCt (by pm_omega) (fits_64 hw (by decide)) hbl4
  refine detTAt_csym_ns 3 hbR4.left.left (by csym_run_d ldSlotF) (by pm_csym_safe [hst4.2.2.2.2.2.2.1])
    (by pm_csym_touch [hst4.2.2.2.2.2.2.1]) (fun c4a hq4a hr4a hm4a => ?_) (hT := by rw [hik_len, hbk_len, hky_len]; clear * -; pm_omega)
  have hm5_4 : c4.data.mem (E.hp0 + 5) = E.m.inner.length := (hst4.2.2.2.2.2.2.2.2.1 5 (by decide)).trans hs5
  have heq5 : E.hp4 + (9 * E.m.inner.length) / w + 2 = E.hp5 := rfl
  refine sTB (allocSlice_detTB E 4 (oS + 192) (by simpa [ldSlotF] using hbR4.left.right) E.m.inner E.hp4 inPos
      (by pm_omega) (by decide) hs4 hin_le hin_sl (heq5 ▸ fits_mono hfit (by pm_omega)) (heq5 ▸ by pm_omega))
    ⟨⟨hq4a.trans hst4.1, (csym_reg_keep hr4a regFp).trans hst4.2.1, (csym_reg_keep hr4a regHp).trans hst4.2.2.1,
      (csym_reg_keep hr4a xW).trans hst4.2.2.2.1, (csym_reg_keep hr4a xMask).trans hst4.2.2.2.2.1,
      (csym_reg_keep hr4a xB).trans hst4.2.2.2.2.2.1, (csym_reg_keep hr4a xF).trans hst4.2.2.2.2.2.2.1,
      fun z hz => by rw [hm4a]; exact hst4.2.2.2.2.2.2.2.1 z hz, fun j hj => by rw [hm4a]; exact hst4.2.2.2.2.2.2.2.2.1 j hj,
      by rw [hm4a]; exact hst4.2.2.2.2.2.2.2.2.2⟩, by csym_reg hr4a [hst4.2.2.2.2.2.2.1, hm5_4]⟩
    (fun c5 ⟨hst5, hag5', hbl5⟩ => ?_) (by pm_omega) (by pm_omega) (by rw [hik_len, hbk_len, hky_len]; clear * -; pm_omega)
  have hag5 : AgreeOn E.hbase E.hp4 c4.data.mem c5.data.mem := hm4a ▸ hag5'
  exact detTAt_reidx (pkBuildTail_detTAt ℓ Pt E (oS + 252) c5 hbR5 h5hi
      hs0 hs1 hs6 hs7 hs8 hst5 (Repr_transfer w _ hag5 h45 _ _ _ hR1'') (Repr_transfer w _ hag5 h45 _ _ _ hR2'')
      (Repr_transfer w _ hag5 h45 _ _ _ hR3)
      ⟨by pm_omega, by show Fits w (BitCodec.encode E.m.inner).length; rw [enc_len]; exact fits_mono hfit (by pm_omega), hbl5⟩)
    (by pm_omega) (by pm_omega) (by rw [hik_len, hbk_len, hky_len]; clear * -; pm_omega)

/-- Unified `DetTB` for `parsePreKeyFin`: yields both `DetB` (`GenOK`) and `BlockExitsTouched` (`GenOKT`). -/
theorem parsePreKeyFin_detTB (ℓ : Nat) (Pt : Type) [BitCodec Pt] (bs : List (BitVec 8))
    (hbase dst room oF : Nat) (hroom : 2 ≤ room) (hw : 64 ≤ w) (hblk : BlockAt p oF (parsePreKeyFin w dst oF)) :
    DetTB (spec := spec) w M p oF 539
      (fun c => (c.data.regs regFp + dst + room ≤ hbase ∧ 0 < hbase ∧ hbase ≤ c.data.regs regHp ∧
          Fits w (c.data.regs regHp + parsePreKeyX bs.length)) ∧
        BlobAt w c.data.mem hbase (c.data.regs regHp) (c.data.mem (c.data.regs regFp + (dst + 1))) (BitCodec.encode bs))
      (fun c c' => ParsePreKeyPost (ℓ := ℓ) (Pt := Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase
        (c.data.regs regFp) (c.data.regs regHp) dst bs c.data.mem c.queries c')
      (parsePreKeyX bs.length) (fun c => c.data.regs regHp + parsePreKeyX bs.length) := by
  have hw0 : 0 < w := (by pm_omega); have hw16 : 16 ≤ w := (by pm_omega)
  have hbOut : BlockAt p (oF + 176) (parsePreKeyOut dst (oF + 176)) := by
    simpa only [List.length_append, wireInnerLd_length, pkParse_length] using hblk.right
  refine detTAt_intro fun c ⟨⟨hdr, _, hbh, hfit⟩, hBlob⟩ => ?_
  set q0 := c.queries; set fp := c.data.regs regFp; set hp := c.data.regs regHp
  set m0 := c.data.mem; set x := m0 (fp + (dst + 1)); let B := hp + parsePreKeyX bs.length
  obtain ⟨_, _, hxh⟩ := blob_facts hw0 hBlob; have hz_src := Nat.zero_le (9 * bs.length / w)
  have hfit' := hfit; unfold parsePreKeyX at hfit'
  refine detTAt_step_detBT4 (wireInnerLd_detBT4 dst oF hblk.left.left q0 fp hp x (parsePreKeyX bs.length) B m0 hw16 hfit (by pm_omega) (by dsimp only [B]; pm_omega))
    ⟨rfl, rfl, rfl, rfl, rfl⟩ le_rfl (fun c1 hc1 => ?_) rfl (by simp only [wireInnerLd_length]; pm_omega) (by unfold parsePreKeyX; pm_omega)
  refine sTB (pkParse_detTB (oF + 5) hblk.left.right hbase fp hp x q0 bs m0 B hw hBlob
      (fits_mono hfit' (by pm_omega)) (fits_mono hfit' (by pm_omega)) (by dsimp only [B]; unfold parsePreKeyX; pm_omega))
    hc1 (fun c2 hc2 => ?_) (by simp only [wireInnerLd_length]) (by simp only [wireInnerLd_length]; pm_omega) (by unfold parsePreKeyX; pm_omega)
  let F := 43 + bs.length / 128; let sf := runFrom F bs.length bs (PkSt.init m0 hp)
  change PkRealizes w fp hp x bs.length m0 q0 sf c2 at hc2
  have hc2_u2 : ∀ pc', PkPreEnd w fp hp x bs.length m0 q0 sf (goto (exec (.const u2 22) c2) pc') := fun _ => by
    obtain ⟨hq, hfp, hhp, hW, hM, hB', hA, hE, hD, hS, hP, hF, hlo, hsl⟩ := hc2.1
    exact ⟨hq, hfp, hhp, hW, hM, hB', hA, hE, hD, hS, hP, hF, hlo, hsl⟩
  refine detTAt_reidx (o' := oF + 176) (L' := 363) (T' := parsePreKeyX bs.length - 5 - (bs.length + 3350)) ?_
    (by pm_omega) (by simp only [wireInnerLd_length]) le_rfl
  cases hdec : e2eDecodePreKeyMsg bs with
  | some m =>
    obtain ⟨hcore, hslots⟩ := runFrom_pk_decode_some (F := F) rfl hdec m0 hp le_rfl
    obtain ⟨_, _, hin_le, _⟩ := hslots.2.2.2.2.1
    let E : PkOutEnv w := ⟨bs, m, hdec, hbase, dst, fp, hp, x, q0, B, m0, sf, hw, by pm_omega, hbh, hfit', le_rfl, hBlob⟩
    exact detTAt_const_ite_cases True u2 22 hbOut (fits_two_pow_le hw16 (by norm_num))
      (by simp [condHolds, exec, set_regs, hc2.1.2.2.2.2.2.2.2.2.1, show sf.core.st = 22 by rw [hcore]])
      (fun _ hbS => detTAt_reidx
        (sTBe (parsePreKeySome_detTB ℓ Pt E (oF + 183)
            (by simpa only [parsePreKeyNone_length, show oF + 176 + 1 + 4 + 2 = oF + 183 by pm_omega] using hbS) rfl)
          (hc2_u2 _) (fun _ h => h) rfl rfl le_rfl)
        (by rw [parsePreKeyNone_length]) (by rw [parsePreKeySome_length]) (by dsimp only [E]; unfold parsePreKeyX; pm_omega))
      (fun h => (h trivial).elim) (by simp) (by unfold parsePreKeyX; pm_omega)
  | none =>
    have hst23 : sf.core.st = 23 := runFrom_pk_decode_none (F := F) rfl hdec m0 hp le_rfl
    exact detTAt_const_ite_cases False u2 22 hbOut (fits_two_pow_le hw16 (by norm_num))
      (by simp [condHolds, exec, set_regs, hc2.1.2.2.2.2.2.2.2.2.1, hst23]) (fun h => h.elim)
      (fun _ hbN => by
        have hc0 := hc2_u2 (oF + 176 + 2)
        generalize goto (exec (.const u2 22) c2) (oF + 176 + 2) = c0 at hc0 ⊢
        obtain ⟨hq2, hfp2, hhp2, _, _, _, _, _, _, _, _, _, hlo2, _⟩ := hc0
        refine detTAt_csym_end hbN (by csym_run_d parsePreKeyNone)
          (by pm_csym_safe [hfp2]) (by pm_csym_touch [hfp2])
          (fun c3 hq3 hr3 hm3 => by
            csym_eval [hfp2] at hm3
            have hhp3 : c3.data.regs regHp = hp := (csym_reg_keep hr3 regHp).trans hhp2
            refine ⟨hq3.trans hq2, (csym_reg_keep hr3 regFp).trans hfp2,
              by dsimp only [goto]; rw [hhp3], by dsimp only [goto]; rw [hhp3]; pm_omega,
              fun a ha hne => by dsimp only [goto]; rw [hm3, Function.update_of_ne hne]; exact hlo2 a ha, ?_⟩
            have heval : AtomicPureOp.eval ℓ Pt .parsePreKeyWire bs = none := by simp [AtomicPureOp.eval, hdec]
            dsimp only [goto]; rw [heval, hm3, Function.update_self]; rfl)
          rfl (by pm_omega) (by rw [parsePreKeyNone_length]; unfold parsePreKeyX; pm_omega))
      (by simp) (by unfold parsePreKeyX; pm_omega)

theorem parsePreKeyFin_det (ℓ : Nat) (Pt : Type) [BitCodec Pt] (bs : List (BitVec 8))
    (hbase dst room oF : Nat) (hroom : 2 ≤ room) (hw : 64 ≤ w) (hblk : BlockAt p oF (parsePreKeyFin w dst oF)) :
    ∃ g, DetB (spec := spec) w M p oF 539
      (fun c => (c.data.regs regFp + dst + room ≤ hbase ∧ 0 < hbase ∧ hbase ≤ c.data.regs regHp ∧
          Fits w (c.data.regs regHp + parsePreKeyX bs.length)) ∧
        BlobAt w c.data.mem hbase (c.data.regs regHp) (c.data.mem (c.data.regs regFp + (dst + 1))) (BitCodec.encode bs)) g
      (fun c c' => ParsePreKeyPost (ℓ := ℓ) (Pt := Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase
        (c.data.regs regFp) (c.data.regs regHp) dst bs c.data.mem c.queries c') (parsePreKeyX bs.length) :=
  detTB_toDetB (parsePreKeyFin_detTB ℓ Pt bs hbase dst room oF hroom hw hblk)

theorem parsePreKeyFin_exitsTouched (bs : List (BitVec 8))
    (hbase dst room oF : Nat) (hroom : 2 ≤ room) (hw : 64 ≤ w) (hblk : BlockAt p oF (parsePreKeyFin w dst oF)) :
    BlockExitsTouched (spec := spec) w M p oF 539
      (fun c => (c.data.regs regFp + dst + room ≤ hbase ∧ 0 < hbase ∧ hbase ≤ c.data.regs regHp ∧
          Fits w (c.data.regs regHp + parsePreKeyX bs.length)) ∧
        BlobAt w c.data.mem hbase (c.data.regs regHp) (c.data.mem (c.data.regs regFp + (dst + 1))) (BitCodec.encode bs))
      (fun c => c.data.regs regHp + parsePreKeyX bs.length) :=
  detTB_toBlockExitsTouched (parsePreKeyFin_detTB 0 Unit bs hbase dst room oF hroom hw hblk)

end Det

/-! ## 4. Wide-field accounting, `GenOK`, `GenOKT`, and table -/

section Table

set_option linter.unusedSimpArgs false in
private theorem wideSum_parsePreKeySome {N dst oS : Nat} (hN : 15 ≤ N) (hd : dst ≤ N) (ho : oS + 356 ≤ N) :
    wideSum N (parsePreKeySome dst oS) ≤ 124 := by widesum_auto

set_option linter.unusedSimpArgs false in
private theorem wideSum_parsePreKeyFin {N w dst oF : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) (hd : dst ≤ N) (ho : oF + 539 ≤ N) :
    wideSum N (parsePreKeyFin w dst oF) ≤ 1000 := by widesum_auto [wideSum_pkParse, wideSum_parsePreKeySome]

variable (ℓ : Nat) (Pt : Type)

@[expose] def codeParsePreKey (w : Nat) (ga : Gen) (la : Nat) : Gen :=
  codeUn ga la (fun _ dst oF => parsePreKeyFin w dst oF)

theorem gen_parsePreKey [BitCodec Pt] {w B : Nat} {M : RAMMacros} {Γ : List (Ty (atomicSig ℓ Pt))} (hw : 64 ≤ w)
    (a : Expr (atomicPureOps ℓ Pt) Γ ((atomicPureOps ℓ Pt).dom AtomicPureOp.parsePreKeyWire))
    (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat)
    (hA : GenOK w M (@sEnc (atomicSig ℓ Pt) _) B ga la ra Xa a) :
    GenOK w M (@sEnc (atomicSig ℓ Pt) _) B (codeParsePreKey w ga la) (la + 539) (opReq ra)
      (fun ρ => Xa ρ + parsePreKeyX (a.eval ρ).length)
      (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.parsePreKeyWire a) := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  refine ⟨fun offs dst oP => by simp only [codeParsePreKey, codeUn, List.length_append, hlA, parsePreKeyFin_length],
    fun ρ => tA ρ + parsePreKeyX (a.eval ρ).length, fun ρ => by have := hbA ρ; simp only [Expr.cost, Nat.mul_add]; pm_omega,
    fun p offs dst room oP hroom hblk => ?_⟩
  simp only [opReq] at hroom; simp only [codeParsePreKey, codeUn] at hblk
  refine ExprOK.unaryDet (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.parsePreKeyWire a) a
    offs dst room oP la 539 tA (fun ρ => parsePreKeyX (a.eval ρ).length) (by pm_omega)
    (okA p offs (dst + 1) (room - 1) oP (by pm_omega) hblk.left) (fun _ h => h.1) fun ρ hb_base {ι} {spec} _ _ => ?_
  obtain ⟨g, hg⟩ := parsePreKeyFin_det (spec := spec) (w := w) (M := M) (p := p)
    ℓ Pt (a.eval ρ) hb_base dst room (oP + la) (by pm_omega) hw (blk_r la hblk (hlA offs (dst + 1) oP))
  exact ⟨g, hg.mono' (fun _ ⟨⟨_, _, hb0, hw', hbh, hfit, _⟩, _, hR⟩ => ⟨⟨hw', hb0, hbh, hfit⟩, hR.2.2⟩)
    (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩) le_rfl⟩

@[expose] def parsePreKeyWireOp (w : Nat) : InlineOp (atomicPureOps ℓ Pt) .parsePreKeyWire where
  code := codeParsePreKey w; len := (· + 539); req := opReq; x v := parsePreKeyX v.length

@[expose] def atomicParsePreKeyTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .parsePreKeyWire => some (parsePreKeyWireOp ℓ Pt w)
  | _ => none

private theorem atomicParsePreKeyTbl_supp (w : Nat) :
    ∀ o io, atomicParsePreKeyTbl ℓ Pt w o = some io → ∃ h : o = .parsePreKeyWire, h ▸ io = parsePreKeyWireOp ℓ Pt w := by
  intro o io h; cases o with | parsePreKeyWire => cases h; exact ⟨rfl, rfl⟩ | _ => cases h

theorem atomicParsePreKeyTbl_OK [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    (atomicParsePreKeyTbl ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B :=
  singleTbl_OK (atomicParsePreKeyTbl_supp ℓ Pt w) fun _ _ a ga la ra Xa hA => gen_parsePreKey ℓ Pt hw a ga la ra Xa hA

theorem atomicParsePreKeyTbl_covers_parsePreKeyWire (w : Nat) :
    (atomicParsePreKeyTbl ℓ Pt w).Covers AtomicPureOp.parsePreKeyWire := Option.some_ne_none _

theorem atomicParsePreKeyTbl_bnd (w : Nat) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat)
    (hs : ∀ v, (atomicPureOps ℓ Pt).ioW .parsePreKeyWire v ≤ s .parsePreKeyWire v) :
    TblBnd (atomicParsePreKeyTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 539 N (fun _ => 1000) :=
  singleTbl_bnd (atomicParsePreKeyTbl_supp ℓ Pt w)
    (fun v => by
      have hcost : (atomicPureOps ℓ Pt).cost .parsePreKeyWire = 96 := rfl
      have hio : v.length / 32 + 1 ≤ (atomicPureOps ℓ Pt).ioW .parsePreKeyWire v := by
        show v.length / 32 + 1 ≤ ((v.length + 31) / 32 + 1) + _; pm_omega
      have := hs v; rw [hcost]; unfold parsePreKeyWireOp parsePreKeyX; dsimp only; pm_omega)
    (fun ra => by show max 2 (ra + 1) ≤ ra + 7; pm_omega) (fun _ => le_rfl)
    (fun _ _ _ _ hA => by rw [Nat.add_comm]; exact genW_un hA (fun _ _ _ hd ho => ⟨parsePreKeyFin_length .., wideSum_parsePreKeyFin hN hwN (by pm_omega) ho⟩) le_rfl)

theorem gen_parsePreKey_OKT [BitCodec Pt] {w B : Nat} {M : RAMMacros} {Γ : List (Ty (atomicSig ℓ Pt))} (hw : 64 ≤ w)
    (a : Expr (atomicPureOps ℓ Pt) Γ ((atomicPureOps ℓ Pt).dom AtomicPureOp.parsePreKeyWire))
    (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat)
    (hA : GenOKT w M (@sEnc (atomicSig ℓ Pt) _) B ga la ra Xa a) :
    GenOKT w M (@sEnc (atomicSig ℓ Pt) _) B (codeParsePreKey w ga la) (la + 539) (opReq ra)
      (fun ρ => Xa ρ + parsePreKeyX (a.eval ρ).length)
      (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.parsePreKeyWire a) := by
  refine GenOKT.of_genOK (gen_parsePreKey ℓ Pt hw a ga la ra Xa hA.toGenOK) ?_
  refine genTouched_un (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.parsePreKeyWire a) a
    (fun _ dst oF => parsePreKeyFin w dst oF) 539 (fun ρ => parsePreKeyX (a.eval ρ).length) hA le_rfl
    (fun _ => by simp only [Expr.cost, Nat.mul_add]; pm_omega) (fun _ h => h.1) ?_
  intro p _ dst room oP hrf hblk ρ hb ι spec _ _ T c c' hpc ⟨⟨_, _, hb0, hdr, hbh, hfit, _⟩, _, hR⟩ hc'
  exact parsePreKeyFin_exitsTouched (spec := spec) (a.eval ρ) hb dst room (oP + la) hrf hw hblk T c c' hpc ⟨⟨hdr, hb0, hbh, hfit⟩, hR.2.2⟩ hc'

theorem parsePreKeyWireOp_OKT [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    InlineOp.OKT w (@sEnc (atomicSig ℓ Pt) _) B (parsePreKeyWireOp ℓ Pt w) :=
  fun _ _ a ga la ra Xa hA => gen_parsePreKey_OKT ℓ Pt hw a ga la ra Xa hA

theorem atomicParsePreKeyTbl_OKT [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (atomicParsePreKeyTbl ℓ Pt w) := by
  intro o io h; cases o with | parsePreKeyWire => cases h; exact parsePreKeyWireOp_OKT ℓ Pt w B hw | _ => cases h

end Table

end Computational.Proofs.WordRAM.Compile.InlineParsePreKey
