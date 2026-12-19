/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineWireInner  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineScalarOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4  -- proof-setup: allow-public-import
meta import Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec
meta import Computational.Proofs.WordRAM.Compile.AutoCodec.Tactic
meta import Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble
import Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec
import Computational.Proofs.WordRAM.Compile.AutoCodec.Tactic
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline
import Computational.Proofs.WordRAM.Compile.InlineGhostState
meta import Lean

/-!
# Inline `partneredInnerBytes` (`.prod .bool (.prod U32 (.prod hdrT (B 32))) → .opt (B 32)`, lane L1b)

Untrusted. Macro-free Word-RAM entry for `AtomicPureOp.partneredInnerBytes` (`cost = 128`, `64 ≤ w`).
Proved via `RamSymExec` (`DetBT4`, `ram_symexec`, `ram_symexec_simp`), simultaneously delivering
functional `DetB` and `BlockExitsTouched` (`partneredInnerFin_det`, `partSel_*_detBT4`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlinePartneredInner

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


open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond
  Fits wordsFor unpackWords)
open _root_.ReductionDsl (Sig Ty Env Ops Expr AtomicPureOp AtomicSort atomicSig atomicPureOps
  hdrT hdrOfV e2eDecodePreKeyMsg e2eHdrOfPreKeyMsg e2eExpectedPreKeyMsg e2ePartneredInnerBytes)
open _root_.CryptoVerification.E2E (PreKeyMessageFields wirePrekey wireWhisper ofU8 toU8
  u8Vec vecU8 u32)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs execs_cons execs_nil execs_queries)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK codeUn)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideSum)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (genW_un)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.MacroExt (ExprOK.unaryDet opReq)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd)
open Computational.Proofs.WordRAM.Compile.InlineWordOps (encode_ofU8 encode_pbytes_length)
open Computational.Proofs.WordRAM.Compile.InlineScalarOps (blob_word)
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (sb rdVal unpackWords_eq_iff_sb
  testBit_false_of_lt_pow)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2
  u3 u4 u5 Keep rdCode rd_det fits_two_pow_le)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (wordsFor_le_self)
open Computational.Proofs.WordRAM.Compile.Templates.BlobCopy (fl_take fl_drop)
open Computational.Proofs.WordRAM.Compile.Templates.BytesOps (enc_len enc_gD_fl enc_gD_last
  sb_blob_fl gD_take gD_drop blob_facts)
open Computational.Proofs.WordRAM.Compile.MacroWord.LoopV (loopT loopT_succ)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (iteCode iteCode_length
  DetTB DetTAt detTAt_intro detTB_toDetB detTB_toBlockExitsTouched detTAt_reidx
  detTAt_straight detTAt_straight_end detTAt_ite_true_seq detTAt_ite_false_seq
  detTAt_rawIte_true detTAt_rawIte_false detT_loopInd detTAt_step_detBT4 detTAt_step_detTB
  detTAt_step_detTB_end symExecC csym_reg_keep detTAt_csym detTAt_csym_end detTAt_csym_ns
  detTAt_csym_ns_end upd_add_ne upd_add_ne0)
open Computational.Proofs.WordRAM.Compile.InlineSplitWhisperOps (whisper_flag_zero_iff)
open Computational.Proofs.WordRAM.Compile.Templates.PreKeyParse (e2eDecodePreKeyMsg_bytes
  eq_bytes_of_e2eDecodePreKeyMsg inner_len_lt_bytes rdVal_byte PkSt runFrom PkParsedSlots
  runFrom_pk_decode_some runFrom_pk_decode_none PkPreEnd PkRealizes pkParse pkParse_length
  pkParse_detTB wideSum_pkParse)
open Computational.Proofs.WordRAM.Compile.InlineWireInner (wireInnerWhisperChk wireInnerOut
  WireSelSt sp_wireInnerOut wireInnerOut_some_raw_detTB wireInnerOut_none_raw_detTB)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (InstrTouchedBelow InstrsTouchedBelow
  execs_touchedBelow BlockExitsTouched GenOKT genTouched_un InlineOp.OKT InlineTbl.OKT)
open Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4 (DetBT4 iteBlk whileBlk
  blockAt_iteBlk_parts blockAt_whileBlk_parts detBT4_of_detB_touched)
open Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec (SymRegs)
open Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline (blk_r singleTbl_OK singleTbl_bnd)
open Computational.Proofs.WordRAM.Compile.InlineGhostState (gs_loopT_const csym_reg_of_all csym_keep)

/-! ## 1. Pure characterization of `e2ePartneredInnerBytes` & input layout -/

private theorem nat_or_eq_zero_iff {a b : Nat} : a ||| b = 0 ↔ a = 0 ∧ b = 0 :=
  ⟨fun h => ⟨Nat.eq_of_testBit_eq fun i => by have := congrArg (·.testBit i) h; simp [Nat.testBit_or] at this; simp [this.1],
      Nat.eq_of_testBit_eq fun i => by have := congrArg (·.testBit i) h; simp [Nat.testBit_or] at this; simp [this.2]⟩,
    by rintro ⟨rfl, rfl⟩; rfl⟩

private theorem nat_xor_eq_zero_iff {a b : Nat} : a ^^^ b = 0 ↔ a = b :=
  ⟨fun h => Nat.eq_of_testBit_eq fun i => by simpa [Nat.testBit_xor] using congrArg (·.testBit i) h,
    by rintro rfl; exact Nat.eq_of_testBit_eq fun i => by simp⟩

@[expose] def expByte (xs : List UInt8) (idx : Nat) : Nat :=
  if h : idx < xs.length then (xs[idx]'h).toNat else 0

private theorem expByte_lt_256 (xs : List UInt8) (idx : Nat) : expByte xs idx < 256 := by
  unfold expByte; split_ifs with h; exact (xs[idx]'h).toBitVec.isLt; decide

private theorem u8Vec_getElem_toNat (N : Nat) (xs : List UInt8) {k : Nat} (hk : k < N) :
    ((u8Vec N xs).toList[k]'(by rw [(u8Vec N xs).toList_length]; exact hk)).toNat = expByte xs k := by
  change (((ofU8 xs ++ List.replicate N 0#8).take N)[k]'(by simp [hk])).toNat = _
  rw [List.getElem_take]; unfold expByte; split_ifs with h
  · simp [h, ofU8]
  · rw [List.getElem_append_right (by simp [ofU8]; pm_omega)]; simp

private theorem u8Vec_eq_iff {N : Nat} (v : List.Vector (BitVec 8) N) (xs : List UInt8) :
    v = u8Vec N xs ↔ ∀ k (hk : k < N), (v.toList[k]'(by rw [v.toList_length]; exact hk)).toNat = expByte xs k :=
  ⟨by rintro rfl k hk; exact u8Vec_getElem_toNat N xs hk, fun hall => List.Vector.eq _ _ <|
    List.ext_getElem (by rw [v.toList_length, (u8Vec N xs).toList_length]) fun k hk1 _ =>
      BitVec.eq_of_toNat_eq ((hall k (v.toList_length ▸ hk1)).trans (u8Vec_getElem_toNat N xs (v.toList_length ▸ hk1)).symm)⟩

private theorem ofU8_toU8_id : ∀ bs : List (BitVec 8), ofU8 (toU8 bs) = bs
  | [] => rfl | b :: rest => congrArg (b :: ·) (ofU8_toU8_id rest)

private theorem toU8_ofU8_id : ∀ xs : List UInt8, toU8 (ofU8 xs) = xs
  | [] => rfl | x :: rest => congrArg (x :: ·) (toU8_ofU8_id rest)

private theorem vecU8_eq_iff {N : Nat} (v : List.Vector (BitVec 8) N) (xs : List UInt8) :
    vecU8 v = xs ↔ xs.length = N ∧ v = u8Vec N xs := by
  constructor
  · rintro rfl; refine ⟨by simp [vecU8, toU8, v.toList_length], List.Vector.eq _ _ ?_⟩
    show v.toList = (ofU8 (toU8 v.toList) ++ List.replicate N 0#8).take N
    rw [ofU8_toU8_id, List.take_append_of_le_length (by rw [v.toList_length]), List.take_of_length_le (by rw [v.toList_length])]
  · rintro ⟨hlen, rfl⟩; have hlen' : (ofU8 xs).length = N := by simpa [ofU8] using hlen
    show toU8 ((ofU8 xs ++ List.replicate N 0#8).take N) = xs
    rw [List.take_append_of_le_length (by pm_omega), List.take_of_length_le (by pm_omega), toU8_ofU8_id]

@[expose] def cmpStepAcc (bs : List (BitVec 8)) (pos : Nat) (xs : List UInt8) (idx acc : Nat) : Nat :=
  if h : pos + idx < bs.length then
    acc ||| ((1 + 2 * (bs[pos + idx]'h).toNat) ^^^ (1 + 2 * expByte xs idx))
  else acc

@[expose] def cmpPrefixAcc (bs : List (BitVec 8)) (pos : Nat) (xs : List UInt8) : Nat → Nat → Nat
  | 0, acc0 => acc0
  | idx + 1, acc0 => cmpStepAcc bs pos xs idx (cmpPrefixAcc bs pos xs idx acc0)

theorem cmpPrefixAcc_lt {w : Nat} (hw : 16 ≤ w) (bs : List (BitVec 8)) (pos : Nat) (xs : List UInt8) :
    ∀ n {acc0 : Nat}, acc0 < 2 ^ w → cmpPrefixAcc bs pos xs n acc0 < 2 ^ w
  | 0, _, hacc => hacc
  | idx + 1, _, hacc => by
    unfold cmpPrefixAcc cmpStepAcc; split_ifs with h
    · have := (bs[pos + idx]'h).isLt; have := expByte_lt_256 xs idx
      exact Nat.or_lt_two_pow (cmpPrefixAcc_lt hw bs pos xs idx hacc)
        (Nat.xor_lt_two_pow (fits_two_pow_le hw (by pm_omega)) (fits_two_pow_le hw (by pm_omega)))
    · exact cmpPrefixAcc_lt hw bs pos xs idx hacc

private theorem cmpPrefixAcc_eq_zero_iff (bs : List (BitVec 8)) (pos : Nat) (xs : List UInt8) :
    ∀ n (hle : pos + n ≤ bs.length) (acc0 : Nat),
      (cmpPrefixAcc bs pos xs n acc0 = 0 ↔ acc0 = 0 ∧ ∀ j (hj : j < n), (bs[pos + j]'(by pm_omega)).toNat = expByte xs j)
  | 0, _, acc0 => by simp [cmpPrefixAcc]
  | idx + 1, hle, acc0 => by
    have hpi : pos + idx < bs.length := by pm_omega
    simp only [cmpPrefixAcc, cmpStepAcc, hpi, ↓reduceDIte, nat_or_eq_zero_iff,
      cmpPrefixAcc_eq_zero_iff bs pos xs idx (by pm_omega) acc0, nat_xor_eq_zero_iff]
    exact ⟨fun ⟨⟨h0, hall⟩, hlast⟩ => ⟨h0, fun j hj => by by_cases hji : j < idx; exact hall j hji; obtain rfl : j = idx := (by pm_omega); pm_omega⟩,
      fun ⟨h0, hall⟩ => ⟨⟨h0, fun j hj => hall j (by pm_omega)⟩, by have := hall idx (by pm_omega); pm_omega⟩⟩

private theorem cmpPrefixAcc_vec_eq_zero_iff {N : Nat} (bs : List (BitVec 8)) (pos : Nat)
    (v : List.Vector (BitVec 8) N) (xs : List UInt8) (hle : pos + N ≤ bs.length)
    (hslice : (bs.drop pos).take N = v.toList) (acc0 : Nat) :
    cmpPrefixAcc bs pos xs N acc0 = 0 ↔ acc0 = 0 ∧ v = u8Vec N xs := by
  have hget : ∀ k (hk : k < N), v.toList[k]'(by rw [v.toList_length]; exact hk) = bs[pos + k]'(by pm_omega) := fun k hk => by
    have h1 : ((bs.drop pos).take N)[k]'(by simp [List.length_drop]; pm_omega) = v.toList[k]'(by rw [v.toList_length]; exact hk) := by simp [hslice]
    rw [← h1, List.getElem_take, List.getElem_drop]
  rw [cmpPrefixAcc_eq_zero_iff bs pos xs N hle acc0, u8Vec_eq_iff]
  exact and_congr_right' ⟨fun h k hk => (hget k hk) ▸ h k hk, fun h k hk => (hget k hk).symm ▸ h k hk⟩

@[expose] def opkHasOpt {α : Type} : Option α → Nat | none => 0 | some _ => 1
@[expose] def opkValBv : Option (BitVec 32) → Nat | none => 0 | some v => v.toNat
@[expose] def opkValU32 : Option UInt32 → Nat | none => 0 | some u => u.toNat

private theorem opkHasOpt_lt {α : Type} (o : Option α) : opkHasOpt o < 2 ^ 32 := by cases o <;> simp [opkHasOpt]
private theorem opkValBv_lt (o : Option (BitVec 32)) : opkValBv o < 2 ^ 32 := by cases o with | none => decide | some v => exact v.isLt
private theorem opkValU32_lt (o : Option UInt32) : opkValU32 o < 2 ^ 32 := by cases o with | none => decide | some u => exact u.toBitVec.isLt

@[expose] def partneredInitAcc (bobAcc : Bool) (regIdA : BitVec 32)
    (ikAPk ekAPk : List UInt8) (spkId : UInt32) (opkId? : Option UInt32)
    (pqspkId : UInt32) (kemCt : List UInt8) (m : PreKeyMessageFields) : Nat :=
  let bWord := if bobAcc then 1 else 0
  let regTerm := (1 - bWord) * (m.regId.toNat ^^^ regIdA.toNat)
  let spkDiff := m.spkId.toNat ^^^ spkId.toNat
  let opkHasDiff := opkHasOpt m.opkId ^^^ opkHasOpt opkId?
  let opkValDiff := opkValBv m.opkId ^^^ opkValU32 opkId?
  let pqspkDiff := m.kpkId.toNat ^^^ pqspkId.toNat
  let lenTerm := bWord * ((((9 * ikAPk.length + 1) ^^^ 289) |||
    ((9 * ekAPk.length + 1) ^^^ 289)) ||| ((9 * kemCt.length + 1) ^^^ 14113))
  (((((regTerm ||| spkDiff) ||| opkHasDiff) ||| opkValDiff) ||| pqspkDiff) ||| lenTerm)

@[expose] def partneredFinalAcc (bs : List (BitVec 8)) (ikPos bkPos kyberPos : Nat)
    (bobAcc : Bool) (regIdA : BitVec 32) (ikAPk ekAPk : List UInt8) (spkId : UInt32)
    (opkId? : Option UInt32) (pqspkId : UInt32) (kemCt : List UInt8) (m : PreKeyMessageFields) : Nat :=
  let acc0 := partneredInitAcc bobAcc regIdA ikAPk ekAPk spkId opkId? pqspkId kemCt m
  let acc1 := cmpPrefixAcc bs ikPos ikAPk 32 acc0
  let acc2 := cmpPrefixAcc bs bkPos ekAPk 32 acc1
  cmpPrefixAcc bs kyberPos kemCt 1568 acc2

private theorem lt_two_pow_of_lt32 {w x : Nat} (hw : 64 ≤ w) (hx : x < 2 ^ 32) : x < 2 ^ w :=
  lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by pm_omega))

private theorem fits_xor32 {w a b : Nat} (hw : 64 ≤ w) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    Fits w (a ^^^ b) := lt_two_pow_of_lt32 hw (Nat.xor_lt_two_pow ha hb)

private theorem partInitAcc_fits {w : Nat} (hw : 64 ≤ w) (bobAcc : Bool) (regIdA : BitVec 32)
    (ikAPk ekAPk : List UInt8) (spkId : UInt32) (opkId? : Option UInt32)
    (pqspkId : UInt32) (kemCt : List UInt8) (m : PreKeyMessageFields)
    (hLik : Fits w (9 * ikAPk.length + 1)) (hLek : Fits w (9 * ekAPk.length + 1))
    (hLkem : Fits w (9 * kemCt.length + 1)) :
    let bWord := if bobAcc then 1 else 0
    let regTerm := (1 - bWord) * (m.regId.toNat ^^^ regIdA.toNat)
    let acc1 := regTerm ||| (m.spkId.toNat ^^^ spkId.toNat)
    let acc2 := (acc1 ||| (opkHasOpt m.opkId ^^^ opkHasOpt opkId?)) ||| (opkValBv m.opkId ^^^ opkValU32 opkId?)
    let acc3 := acc2 ||| (m.kpkId.toNat ^^^ pqspkId.toNat)
    let lenM := (((9 * ikAPk.length + 1) ^^^ 289) ||| ((9 * ekAPk.length + 1) ^^^ 289)) ||| ((9 * kemCt.length + 1) ^^^ 14113)
    Fits w regTerm ∧ Fits w acc1 ∧ Fits w (acc1 ||| (opkHasOpt m.opkId ^^^ opkHasOpt opkId?)) ∧
      Fits w acc2 ∧ Fits w acc3 ∧ Fits w (bWord * lenM) ∧ Fits w (acc3 ||| (bWord * lenM)) := by
  intro bWord regTerm acc1 acc2 acc3 lenM; have hw16 : 16 ≤ w := by pm_omega
  have hrt : Fits w regTerm := by
    have h := fits_xor32 hw m.regId.isLt regIdA.isLt; dsimp only [regTerm, bWord]; cases bobAcc <;> [simpa [Fits] using h; simp [Fits]]
  have ha1 := Nat.or_lt_two_pow hrt (fits_xor32 hw m.spkId.isLt spkId.toBitVec.isLt)
  have ha1h := Nat.or_lt_two_pow ha1 (fits_xor32 hw (opkHasOpt_lt m.opkId) (opkHasOpt_lt opkId?))
  have ha2 := Nat.or_lt_two_pow ha1h (fits_xor32 hw (opkValBv_lt m.opkId) (opkValU32_lt opkId?))
  have ha3 := Nat.or_lt_two_pow ha2 (fits_xor32 hw m.kpkId.isLt pqspkId.toBitVec.isLt)
  have hlm : Fits w lenM := Nat.or_lt_two_pow
    (Nat.or_lt_two_pow (Nat.xor_lt_two_pow hLik (fits_two_pow_le hw16 (by decide : 289 < 2 ^ 16)))
      (Nat.xor_lt_two_pow hLek (fits_two_pow_le hw16 (by decide : 289 < 2 ^ 16))))
    (Nat.xor_lt_two_pow hLkem (fits_two_pow_le hw16 (by decide : 14113 < 2 ^ 16)))
  have hlen : Fits w (bWord * lenM) := by dsimp only [bWord]; cases bobAcc <;> [simp [Fits]; simpa [Fits] using hlm]
  exact ⟨hrt, ha1, ha1h, ha2, ha3, hlen, Nat.or_lt_two_pow ha3 hlen⟩

theorem partneredInitAcc_lt {w : Nat} (hw : 64 ≤ w) (bobAcc : Bool) (regIdA : BitVec 32)
    (ikAPk ekAPk : List UInt8) (spkId : UInt32) (opkId? : Option UInt32)
    (pqspkId : UInt32) (kemCt : List UInt8) (m : PreKeyMessageFields)
    (hLik : Fits w (9 * ikAPk.length + 1)) (hLek : Fits w (9 * ekAPk.length + 1))
    (hLkem : Fits w (9 * kemCt.length + 1)) :
    partneredInitAcc bobAcc regIdA ikAPk ekAPk spkId opkId? pqspkId kemCt m < 2 ^ w :=
  (partInitAcc_fits hw bobAcc regIdA ikAPk ekAPk spkId opkId? pqspkId kemCt m hLik hLek hLkem).2.2.2.2.2.2

private theorem opk_exp_eq_iff (opkM : Option (BitVec 32)) (opkH : Option UInt32) :
    opkM = opkH.map (fun id => BitVec.ofNat 32 id.toNat) ↔
      opkHasOpt opkM = opkHasOpt opkH ∧ opkValBv opkM = opkValU32 opkH := by
  cases opkM <;> cases opkH <;> simp [opkHasOpt, opkValBv, opkValU32]
  exact ⟨fun h => by subst h; rfl, BitVec.eq_of_toNat_eq⟩

private theorem opk_u32_eq_iff (opkM : Option (BitVec 32)) (opkH : Option UInt32) :
    opkM.map u32 = opkH ↔ opkHasOpt opkM = opkHasOpt opkH ∧ opkValBv opkM = opkValU32 opkH := by
  cases opkM <;> cases opkH <;> simp [opkHasOpt, opkValBv, opkValU32]
  exact ⟨by rintro rfl; rfl, fun h => UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)⟩

private theorem partneredFinalAcc_zero_iff (bs : List (BitVec 8)) (ikPos bkPos kyberPos : Nat)
    (bobAcc : Bool) (regIdA : BitVec 32) (ikAPk ekAPk : List UInt8) (spkId : UInt32)
    (opkId? : Option UInt32) (pqspkId : UInt32) (kemCt : List UInt8)
    (m : PreKeyMessageFields) (hdec : e2eDecodePreKeyMsg bs = some m)
    (hik_le : ikPos + 32 ≤ bs.length) (hik_sl : (bs.drop ikPos).take 32 = m.idPub.toList)
    (hbk_le : bkPos + 32 ≤ bs.length) (hbk_sl : (bs.drop bkPos).take 32 = m.baseKey.toList)
    (hct_le : kyberPos + 1568 ≤ bs.length) (hct_sl : (bs.drop kyberPos).take 1568 = m.kyberCt.toList) :
    let sh : SignalPqxdh.HandshakeHdr := ⟨ikAPk, ekAPk, spkId, opkId?, pqspkId, kemCt⟩
    (partneredFinalAcc bs ikPos bkPos kyberPos bobAcc regIdA ikAPk ekAPk spkId opkId? pqspkId kemCt m = 0 ↔
      if !bobAcc then (bs == wirePrekey :: (e2eExpectedPreKeyMsg regIdA sh m.inner).bytes) = true
      else (e2eHdrOfPreKeyMsg m == sh) = true) := by
  intro sh
  unfold partneredFinalAcc partneredInitAcc; dsimp only
  rw [cmpPrefixAcc_vec_eq_zero_iff bs kyberPos m.kyberCt kemCt hct_le hct_sl,
    cmpPrefixAcc_vec_eq_zero_iff bs bkPos m.baseKey ekAPk hbk_le hbk_sl,
    cmpPrefixAcc_vec_eq_zero_iff bs ikPos m.idPub ikAPk hik_le hik_sl]
  have hbs := eq_bytes_of_e2eDecodePreKeyMsg hdec
  cases bobAcc with
  | false =>
    simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero, Nat.one_mul,
      Nat.zero_mul, Nat.or_zero, nat_or_eq_zero_iff, nat_xor_eq_zero_iff, beq_iff_eq]
    have hbytes_iff : bs = wirePrekey :: (e2eExpectedPreKeyMsg regIdA sh m.inner).bytes ↔
        m = e2eExpectedPreKeyMsg regIdA sh m.inner :=
      ⟨fun h => Option.some.inj (by have h1 := e2eDecodePreKeyMsg_bytes (e2eExpectedPreKeyMsg regIdA sh m.inner); rw [← h, hdec] at h1; exact h1),
       fun h => by rw [← h, hbs]⟩
    rw [hbytes_iff]
    cases m; simp only [e2eExpectedPreKeyMsg, sh, PreKeyMessageFields.mk.injEq, opk_exp_eq_iff,
      BitVec.toNat_eq, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show spkId.toNat < 2 ^ 32 from spkId.toBitVec.isLt),
      Nat.mod_eq_of_lt (show pqspkId.toNat < 2 ^ 32 from pqspkId.toBitVec.isLt)]
    tauto
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.sub_self, Nat.zero_mul,
      Nat.zero_or, Nat.one_mul, nat_or_eq_zero_iff, nat_xor_eq_zero_iff, beq_iff_eq]
    have u32_eq : ∀ a b : UInt32, a = b ↔ a.toNat = b.toNat := fun a b =>
      ⟨congrArg UInt32.toNat, fun h => by cases a; cases b; congr; exact BitVec.eq_of_toNat_eq h⟩
    simp only [e2eHdrOfPreKeyMsg, sh, SignalPqxdh.HandshakeHdr.mk.injEq, vecU8_eq_iff, opk_u32_eq_iff,
      u32_eq, u32]
    refine ⟨fun ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ⟨h5, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ =>
        ⟨⟨by pm_omega, h8⟩, ⟨by pm_omega, h9⟩, h1, ⟨h2, h3⟩, h4, ⟨by pm_omega, h10⟩⟩,
      fun ⟨⟨h5, h8⟩, ⟨h6, h9⟩, h1, ⟨h2, h3⟩, h4, ⟨h7, h10⟩⟩ =>
        ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ⟨by pm_omega, by pm_omega⟩, by pm_omega⟩, h8⟩, h9⟩, h10⟩⟩

private theorem partnered_prekey_eval {ℓ : Nat} {Pt : Type} {bobAcc : Bool} {regIdA : BitVec 32}
    {hdr : (hdrT (ℓ := ℓ) (Pt := Pt)).denote} {bs : List (BitVec 8)} {m : PreKeyMessageFields}
    {ikPos bkPos kyberPos : Nat} (hdec : e2eDecodePreKeyMsg bs = some m)
    (hik_le : ikPos + 32 ≤ bs.length) (hik_sl : (bs.drop ikPos).take 32 = m.idPub.toList)
    (hbk_le : bkPos + 32 ≤ bs.length) (hbk_sl : (bs.drop bkPos).take 32 = m.baseKey.toList)
    (hct_le : kyberPos + 1568 ≤ bs.length) (hct_sl : (bs.drop kyberPos).take 1568 = m.kyberCt.toList) :
    (atomicPureOps ℓ Pt).eval .partneredInnerBytes (bobAcc, (regIdA, (hdr, bs))) =
      if partneredFinalAcc bs ikPos bkPos kyberPos bobAcc regIdA hdr.1 hdr.2.1 hdr.2.2.1
          hdr.2.2.2.1 hdr.2.2.2.2.1 hdr.2.2.2.2.2 m = 0 then some m.inner else none := by
  obtain ⟨ikAPk, ekAPk, spkId, opkId?, pqspkId, kemCt⟩ := hdr
  have htake : m.inner.take bs.length = m.inner :=
    List.take_of_length_le (Nat.le_of_lt (eq_bytes_of_e2eDecodePreKeyMsg hdec ▸ inner_len_lt_bytes m))
  have hiff := partneredFinalAcc_zero_iff bs ikPos bkPos kyberPos bobAcc regIdA ikAPk ekAPk
    spkId opkId? pqspkId kemCt m hdec hik_le hik_sl hbk_le hbk_sl hct_le hct_sl
  change e2ePartneredInnerBytes bobAcc regIdA (hdrOfV _) bs = _
  unfold e2ePartneredInnerBytes hdrOfV
  by_cases ha : partneredFinalAcc bs ikPos bkPos kyberPos bobAcc regIdA ikAPk ekAPk
      spkId opkId? pqspkId kemCt m = 0 <;>
    cases bobAcc <;>
    (simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hiff ⊢;
     try simp [hdec, ha, hiff.mp ha, htake];
     try simp [hdec, ha, Bool.eq_false_iff.mpr fun ht => ha (hiff.mpr ht)])

private theorem partnered_nonprekey_eval_some {ℓ : Nat} {Pt : Type}
    (regIdA : BitVec 32) (hdr : (hdrT (ℓ := ℓ) (Pt := Pt)).denote) (body : List (BitVec 8))
    (hdec : e2eDecodePreKeyMsg (wireWhisper :: body) = none) :
    (atomicPureOps ℓ Pt).eval .partneredInnerBytes (true, (regIdA, (hdr, wireWhisper :: body))) =
      some body := by
  change e2ePartneredInnerBytes true regIdA (hdrOfV hdr) (wireWhisper :: body) = some body
  simp [e2ePartneredInnerBytes, hdec]

private theorem partnered_nonprekey_eval_none {ℓ : Nat} {Pt : Type}
    (bobAcc : Bool) (regIdA : BitVec 32)
    (hdr : (hdrT (ℓ := ℓ) (Pt := Pt)).denote) (bs : List (BitVec 8))
    (hdec : e2eDecodePreKeyMsg bs = none)
    (hno : ¬ (bobAcc = true ∧ ∃ body, bs = wireWhisper :: body)) :
    (atomicPureOps ℓ Pt).eval .partneredInnerBytes (bobAcc, (regIdA, (hdr, bs))) = none := by
  change e2ePartneredInnerBytes bobAcc regIdA (hdrOfV hdr) bs = none
  unfold e2ePartneredInnerBytes
  cases bobAcc with
  | false => simp [hdec]
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdec]
    cases bs with | nil => rfl | cons t body =>
      by_cases ht : t = wireWhisper
      · exact (hno ⟨rfl, body, congrArg (· :: body) ht⟩).elim
      · simp [ht]

/-- Pointer-chain accessors on `m0` starting at `root = m0 (fp + (dst + 1))`. -/
@[expose] def partP1   (m0 : Nat → Nat) (root : Nat) : Nat := m0 (root + 1)
@[expose] def partPReg (m0 : Nat → Nat) (root : Nat) : Nat := m0 (partP1 m0 root)
@[expose] def partP2   (m0 : Nat → Nat) (root : Nat) : Nat := m0 (partP1 m0 root + 1)
@[expose] def partPHdr (m0 : Nat → Nat) (root : Nat) : Nat := m0 (partP2 m0 root)
@[expose] def partXC   (m0 : Nat → Nat) (root : Nat) : Nat := m0 (partP2 m0 root + 1)
@[expose] def partPIk  (m0 : Nat → Nat) (root : Nat) : Nat := m0 (partPHdr m0 root)
@[expose] def partH1   (m0 : Nat → Nat) (root : Nat) : Nat := m0 (partPHdr m0 root + 1)
@[expose] def partPEk  (m0 : Nat → Nat) (root : Nat) : Nat := m0 (partH1 m0 root)
@[expose] def partH2   (m0 : Nat → Nat) (root : Nat) : Nat := m0 (partH1 m0 root + 1)
@[expose] def partPSpk (m0 : Nat → Nat) (root : Nat) : Nat := m0 (partH2 m0 root)
@[expose] def partH3   (m0 : Nat → Nat) (root : Nat) : Nat := m0 (partH2 m0 root + 1)
@[expose] def partPOpk (m0 : Nat → Nat) (root : Nat) : Nat := m0 (partH3 m0 root)
@[expose] def partH4   (m0 : Nat → Nat) (root : Nat) : Nat := m0 (partH3 m0 root + 1)
@[expose] def partPPq  (m0 : Nat → Nat) (root : Nat) : Nat := m0 (partH4 m0 root)
@[expose] def partPKem (m0 : Nat → Nat) (root : Nat) : Nat := m0 (partH4 m0 root + 1)

private structure PBytesAt (w hbase hp ptr : Nat) (m0 : Nat → Nat) (xs : List UInt8) : Prop where
  le : ptr + 1 ≤ hp
  hdr : m0 ptr = 9 * xs.length + 1
  fit : Fits w (9 * xs.length + 1)
  blob : BlobAt w m0 hbase hp ptr (BitCodec.encode (ofU8 xs))

private structure PartDomLayout (w hbase hp root : Nat) (m0 : Nat → Nat) (bobAcc : Bool)
    (regIdA : BitVec 32) (ikAPk ekAPk : List UInt8) (spkId : UInt32) (opkId? : Option UInt32)
    (pqspkId : UInt32) (kemCt : List UInt8) (bs : List (BitVec 8)) : Prop where
  root_le  : root + 2 ≤ hp
  b_eq     : m0 root = if bobAcc then 1 else 0
  p1_le    : partP1 m0 root + 2 ≤ hp
  preg_le  : partPReg m0 root + 2 ≤ hp
  reg_val  : m0 (partPReg m0 root + 1) &&& 4294967295 = regIdA.toNat
  p2_le    : partP2 m0 root + 2 ≤ hp
  phdr_le  : partPHdr m0 root + 2 ≤ hp
  fit_bs   : Fits w (9 * bs.length + 1)
  blob_bs  : BlobAt w m0 hbase hp (partXC m0 root) (BitCodec.encode bs)
  ik       : PBytesAt w hbase hp (partPIk m0 root) m0 ikAPk
  h1_le    : partH1 m0 root + 2 ≤ hp
  ek       : PBytesAt w hbase hp (partPEk m0 root) m0 ekAPk
  h2_le    : partH2 m0 root + 2 ≤ hp
  pspk_le  : partPSpk m0 root + 2 ≤ hp
  spk_val  : m0 (partPSpk m0 root + 1) &&& 4294967295 = spkId.toNat
  h3_le    : partH3 m0 root + 2 ≤ hp
  opk_none : opkId? = none → partPOpk m0 root = 0
  opk_some : ∀ u, opkId? = some u →
               0 < partPOpk m0 root ∧ partPOpk m0 root + 1 ≤ hp ∧
               m0 (partPOpk m0 root) + 2 ≤ hp ∧ m0 (m0 (partPOpk m0 root) + 1) &&& 4294967295 = u.toNat
  h4_le    : partH4 m0 root + 2 ≤ hp
  ppq_le   : partPPq m0 root + 2 ≤ hp
  pq_val   : m0 (partPPq m0 root + 1) &&& 4294967295 = pqspkId.toNat
  kem      : PBytesAt w hbase hp (partPKem m0 root) m0 kemCt

private theorem unpack_pbytes {ℓ : Nat} {Pt : Type} [BitCodec Pt] {w hbase hp ptr : Nat}
    {m0 : Nat → Nat} {n : ℕ+} {xs : List UInt8}
    (hR : Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase hp m0 (.base (.pbytes n)) xs ptr) :
    PBytesAt w hbase hp ptr m0 xs := by
  obtain ⟨_, hfit, hblob⟩ := hR
  have henc : @sEnc (atomicSig ℓ Pt) _ (.pbytes n) xs = BitCodec.encode (ofU8 xs) := (encode_ofU8 xs).symm
  have hlen : (@sEnc (atomicSig ℓ Pt) _ (.pbytes n) xs).length = 9 * xs.length + 1 := encode_pbytes_length xs
  exact ⟨by have := hblob.2.2.1; pm_omega, hblob.1.trans hlen, hlen ▸ hfit, henc ▸ hblob⟩

private theorem unpack_partnered_dom {ℓ : Nat} {Pt : Type} [BitCodec Pt] {w hbase hp root : Nat}
    {m0 : Nat → Nat} (hw : 64 ≤ w) {bobAcc : Bool} {regIdA : BitVec 32}
    {hdr : (hdrT (ℓ := ℓ) (Pt := Pt)).denote} {bs : List (BitVec 8)}
    (hR : Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase hp m0
      ((atomicPureOps ℓ Pt).dom .partneredInnerBytes) (bobAcc, (regIdA, (hdr, bs))) root) :
    PartDomLayout w hbase hp root m0 bobAcc regIdA hdr.1 hdr.2.1 hdr.2.2.1 hdr.2.2.2.1
      hdr.2.2.2.2.1 hdr.2.2.2.2.2 bs := by
  have hw32 : 32 ≤ w := by pm_omega
  have hand32 : ∀ x : Nat, x &&& 4294967295 = x % 2 ^ 32 := fun x => Nat.and_two_pow_sub_one_eq_mod x 32
  obtain ⟨_, _, hroot_le, hbR, _, _, hp1_le, hregR, _, _, hp2_le,
    ⟨_, _, hphdr_le, hikR, _, _, hh1_le, hekR, _, _, hh2_le, hspkR, _, _, hh3_le, hopkR,
     _, _, hh4_le, hpqR, hkemR⟩, ⟨_, hfit_bs0, hblob_bs⟩⟩ := hR
  obtain ⟨hpreg_le, hreg_mod⟩ := blob_word (L := 32) (bv := regIdA) (by decide) hw32 rfl hregR
  obtain ⟨hpspk_le, hspk_mod⟩ := blob_word (L := 32) (bv := hdr.2.2.1.toBitVec) (by decide) hw32 rfl hspkR
  obtain ⟨hppq_le, hpq_mod⟩ := blob_word (L := 32) (bv := hdr.2.2.2.2.1.toBitVec) (by decide) hw32 rfl hpqR
  exact ⟨hroot_le, hbR, hp1_le, hpreg_le, (hand32 _).trans hreg_mod.symm, hp2_le, hphdr_le,
    (enc_len bs) ▸ hfit_bs0, hblob_bs, unpack_pbytes hikR, hh1_le, unpack_pbytes hekR, hh2_le,
    hpspk_le, (hand32 _).trans hspk_mod.symm, hh3_le,
    fun h => by rw [h] at hopkR; exact hopkR,
    fun u h => by
      rw [h] at hopkR; obtain ⟨hp0, _, hp1, huR⟩ := hopkR
      obtain ⟨hpu_le, hu_mod⟩ := blob_word (L := 32) (bv := u.toBitVec) (by decide) hw32 rfl huR
      exact ⟨hp0, hp1, hpu_le, (hand32 _).trans hu_mod.symm⟩,
    hh4_le, hppq_le, (hand32 _).trans hpq_mod.symm, unpack_pbytes hkemR⟩

private theorem sb_slice_eq {w : Nat} (hw0 : 0 < w) {m0 : Nat → Nat} {hb hp x pos : Nat}
    {bs slice : List (BitVec 8)} (hBlob : BlobAt w m0 hb hp x (BitCodec.encode bs))
    (hle : pos + slice.length ≤ bs.length) (hslice : (bs.drop pos).take slice.length = slice)
    {i : Nat} (hi : i < 9 * slice.length) :
    sb w m0 (x + 1) (9 * pos + i) = (BitCodec.encode slice).getD i false := by
  rw [sb_blob_fl hw0 hBlob (9 * pos + i) (by pm_omega), ← gD_drop, ← fl_drop,
    ← gD_take (n := 9 * slice.length) hi, ← fl_take, hslice, ← enc_gD_fl slice hi]

private theorem whisper_and_lt (a : Nat) : a &&& 511 < 512 :=
  lt_of_le_of_lt Nat.and_le_right (by norm_num)

private theorem whisper_xor_lt (a : Nat) : (a &&& 511) ^^^ 5 < 512 :=
  Nat.xor_lt_two_pow (n := 9) (whisper_and_lt a) (by norm_num)

/-! ## 2. Code blocks -/

local notation "RIs" => List (RAMInstr numRegs)

local syntax "clen " term:max " [" term,* "]" : tactic
local macro_rules
  | `(tactic| clen $d [$ls,*]) => do
    let all ← RamSymExec.SymExec.mkSimpArgs (#[d] ++ ls.getElems) #[
      ``List.length_append, ``List.length_cons, ``List.length_nil]
    `(tactic| simp only [$all,*])

@[expose] def partX (n : Nat) : Nat := 40 * n + 120000

@[expose] def partLdX (dst : Nat) : RIs :=
  [.const u5 1, .const u1 dst, .bin .add u1 regFp u1, .bin .add u1 u1 u5, .load u1 u1,
   .bin .add u1 u1 u5, .load u1 u1, .bin .add u1 u1 u5, .load u1 u1, .bin .add u1 u1 u5, .load xA u1]

@[expose] def partWhisperBob (dst : Nat) : RIs :=
  [.const u5 1, .const u1 dst, .bin .add u1 regFp u1, .bin .add u1 u1 u5, .load u1 u1,
   .load u1 u1, .bin .sub u1 u5 u1, .bin .add u3 u3 u1]

@[expose] def partNonPrekey (dst : Nat) : RIs := wireInnerWhisperChk ++ partWhisperBob dst

@[expose] def partUnpackA (dst : Nat) : RIs :=
  [.const u5 1, .const u1 10, .bin .add u1 regHp u1, .store u1 xA,
   .const u1 dst, .bin .add u1 regFp u1, .bin .add u1 u1 u5, .load u1 u1, .load xS u1,
   .bin .add u1 u1 u5, .load u1 u1, .load u3 u1, .bin .add u3 u3 u5, .load u3 u3,
   .bin .add u1 u1 u5, .load u1 u1, .load xD u1, .const xP 4294967295, .bin .and u3 u3 xP,
   .const u2 6, .bin .add u2 regHp u2, .load u2 u2, .bin .xor u2 u2 u3,
   .bin .sub u3 u5 xS, .bin .mul xF u3 u2]

@[expose] def partUnpackIkEk : RIs :=
  [.const u4 3, .bin .add u4 regHp u4, .load u1 u4, .load u2 xD, .const u3 288,
   .const u4 14, .bin .add u4 regHp u4, .store u4 u1, .bin .add u4 u4 u5, .store u4 u2,
   .bin .add u4 u4 u5, .store u4 u3, .bin .add xD xD u5, .load xD xD,
   .const u1 2, .bin .add u1 regHp u1, .load u1 u1, .load u2 xD,
   .bin .add u4 u4 u5, .store u4 u1, .bin .add u4 u4 u5, .store u4 u2,
   .bin .add u4 u4 u5, .store u4 u3, .bin .add xD xD u5, .load xD xD]

@[expose] def partUnpackSpk : RIs :=
  [.load u1 xD, .bin .add u1 u1 u5, .load u1 u1, .bin .and u1 u1 xP,
   .const u2 7, .bin .add u2 regHp u2, .load u2 u2, .bin .xor u2 u2 u1, .bin .or xF xF u2,
   .bin .add xD xD u5, .load xD xD]

@[expose] def partUnpackOpkPre : RIs := [.load u4 xD, .bin .add xD xD u5, .load xD xD, .const u2 0]

@[expose] def partOpkSome : RIs :=
  [.const u1 1, .load u3 u4, .bin .add u3 u3 u5, .load u3 u3, .bin .and u3 u3 xP]

@[expose] def partOpkNone : RIs := [.const u1 0, .const u3 0]

@[expose] def partUnpackOpkPost : RIs :=
  [.load u2 regHp, .bin .xor u1 u2 u1, .bin .or xF xF u1,
   .bin .add u2 regHp u5, .load u2 u2, .bin .xor u3 u2 u3, .bin .or xF xF u3]

@[expose] def partUnpackOpk (o : Nat) : RIs :=
  partUnpackOpkPre ++ iteCode (.eq u4 u2) partOpkSome partOpkNone (o + 4) ++ partUnpackOpkPost

@[expose] def partUnpackKem : RIs :=
  [.load u1 xD, .bin .add u1 u1 u5, .load u1 u1, .bin .and u1 u1 xP,
   .const u2 8, .bin .add u2 regHp u2, .load u2 u2, .bin .xor u2 u2 u1, .bin .or xF xF u2,
   .bin .add xD xD u5, .load xE xD, .const u1 9, .bin .add u1 regHp u1, .load u1 u1,
   .const u3 14112, .const u4 20, .bin .add u4 regHp u4, .store u4 u1,
   .bin .add u4 u4 u5, .store u4 xE, .bin .add u4 u4 u5, .store u4 u3]

@[expose] def partLenAndInit : RIs :=
  [.const u4 289, .const u1 15, .bin .add u1 regHp u1, .load u2 u1, .load u2 u2, .bin .xor u2 u2 u4,
   .const u3 3, .bin .add u1 u1 u3, .load u3 u1, .load u3 u3, .bin .xor u3 u3 u4, .bin .or u2 u2 u3,
   .load u3 xE, .const u4 14113, .bin .xor u3 u3 u4, .bin .or u2 u2 u3, .bin .mul u2 xS u2,
   .bin .or xF xF u2, .const u1 11, .bin .add u1 regHp u1, .store u1 xF,
   .const u1 0, .const u3 13, .bin .add u3 regHp u3, .store u3 u1, .const u2 9]

@[expose] def partScalars (dst o : Nat) : RIs :=
  partUnpackA dst ++ partUnpackIkEk ++ partUnpackSpk ++ partUnpackOpk (o + 62) ++
    partUnpackKem ++ partLenAndInit

@[expose] def cmpSaveU3 : RIs := [.const u1 12, .bin .add u1 regHp u1, .store u1 u3]
@[expose] def cmpSwap : RIs := [.copy u1 xA, .copy xA xD, .copy xD u1, .copy u1 xS, .copy xS xP, .copy xP u1]
@[expose] def cmpReadHdr : RIs := cmpSwap ++ rdCode ++ cmpSwap
@[expose] def cmpTail : RIs :=
  [.const u1 12, .bin .add u1 regHp u1, .load u1 u1, .bin .xor u3 u1 u3,
   .const u2 11, .bin .add u2 regHp u2, .load u4 u2, .bin .or u4 u4 u3, .store u2 u4,
   .const u5 9, .bin .add xP xP u5, .bin .add xS xS u5]

@[expose] def cmpBody (oB : Nat) : RIs :=
  rdCode ++ cmpSaveU3 ++ iteCode (.lt xP xF) ([.const u3 1] : RIs) cmpReadHdr (oB + 22) ++ cmpTail

@[expose] def cmpLoop (oL : Nat) : RIs := .branch (.eq xS xE) (oL + 68 + 2) :: (cmpBody (oL + 1) ++ ([.jump oL] : RIs))

@[expose] def cmpOuterPre : RIs :=
  [.const u5 1, .const u3 10, .bin .add u3 regHp u3, .load xA u3,
   .const u3 14, .bin .add u3 regHp u3, .bin .add u3 u3 u1, .load xS u3,
   .bin .add u3 u3 u5, .load u4 u3, .bin .add u3 u3 u5, .load u3 u3, .bin .add xE xS u3,
   .load xF u4, .bin .sub xF xF u5, .bin .add xD u4 u5, .const xP 0]

@[expose] def cmpOuterStep : RIs :=
  [.const u3 13, .bin .add u3 regHp u3, .load u1 u3, .const u4 3, .bin .add u1 u1 u4,
   .store u3 u1, .const u2 9]

@[expose] def cmpOuterBody (oOB : Nat) : RIs := cmpOuterPre ++ cmpLoop (oOB + 17) ++ cmpOuterStep
@[expose] def cmpOuterLoop (oO : Nat) : RIs := .branch (.eq u1 u2) (oO + 94 + 2) :: (cmpOuterBody (oO + 1) ++ ([.jump oO] : RIs))

@[expose] def partPrekeyFinish : RIs :=
  [.const u1 10, .bin .add u1 regHp u1, .load xA u1, .const u1 4, .bin .add u1 regHp u1, .load xS u1,
   .const u1 5, .bin .add u1 regHp u1, .load u2 u1, .const u4 9, .bin .mul u2 u2 u4,
   .bin .add xE xS u2, .const u1 11, .bin .add u1 regHp u1, .load u3 u1]

@[expose] def partPrekey (dst oT : Nat) : RIs :=
  partScalars dst oT ++ cmpOuterLoop (oT + 130) ++ partPrekeyFinish

@[expose] def partSel (dst o : Nat) : RIs :=
  ([.const u2 22] : RIs) ++ iteCode (.eq xD u2) (partNonPrekey dst) (partPrekey dst (o + 18)) (o + 1)

@[expose] def partneredInnerFin (w dst oF : Nat) : RIs :=
  partLdX dst ++ pkParse w (oF + 11) ++ partSel dst (oF + 182) ++ wireInnerOut dst (oF + 441)

@[simp] theorem partLdX_length (dst : Nat) : (partLdX dst).length = 11 := rfl
@[simp] theorem partNonPrekey_length (dst : Nat) : (partNonPrekey dst).length = 15 := rfl
@[simp] theorem partUnpackA_length (dst : Nat) : (partUnpackA dst).length = 25 := rfl
@[simp] theorem partUnpackIkEk_length : partUnpackIkEk.length = 26 := rfl
@[simp] theorem partUnpackSpk_length : partUnpackSpk.length = 11 := rfl
@[simp] theorem partUnpackOpkPre_length : partUnpackOpkPre.length = 4 := rfl
@[simp] theorem partUnpackOpk_length (o : Nat) : (partUnpackOpk o).length = 20 := rfl
@[simp] theorem partUnpackKem_length : partUnpackKem.length = 22 := rfl
@[simp] theorem partLenAndInit_length : partLenAndInit.length = 26 := rfl
@[simp] theorem partScalars_length (dst o : Nat) : (partScalars dst o).length = 130 := by
  clen partScalars [partUnpackA_length, partUnpackIkEk_length, partUnpackSpk_length, partUnpackOpk_length, partUnpackKem_length, partLenAndInit_length]
@[simp] theorem cmpSaveU3_length : cmpSaveU3.length = 3 := rfl
@[simp] theorem cmpSwap_length : cmpSwap.length = 6 := rfl
@[simp] theorem cmpReadHdr_length : cmpReadHdr.length = 31 := rfl
@[simp] theorem cmpTail_length : cmpTail.length = 12 := rfl
@[simp] theorem cmpBody_length (oB : Nat) : (cmpBody oB).length = 68 := by
  clen cmpBody [show rdCode.length = 19 from rfl, cmpSaveU3_length, iteCode_length, cmpReadHdr_length, cmpTail_length]
@[simp] theorem cmpLoop_length (oL : Nat) : (cmpLoop oL).length = 70 := by clen cmpLoop [cmpBody_length]
@[simp] theorem cmpOuterPre_length : cmpOuterPre.length = 17 := rfl
@[simp] theorem cmpOuterStep_length : cmpOuterStep.length = 7 := rfl
@[simp] theorem cmpOuterBody_length (oOB : Nat) : (cmpOuterBody oOB).length = 94 := by
  clen cmpOuterBody [cmpOuterPre_length, cmpLoop_length, cmpOuterStep_length]
@[simp] theorem cmpOuterLoop_length (oO : Nat) : (cmpOuterLoop oO).length = 96 := by clen cmpOuterLoop [cmpOuterBody_length]
@[simp] theorem partPrekeyFinish_length : partPrekeyFinish.length = 15 := rfl
@[simp] theorem partPrekey_length (dst oT : Nat) : (partPrekey dst oT).length = 241 := by
  clen partPrekey [partScalars_length, cmpOuterLoop_length, partPrekeyFinish_length]
@[simp] theorem partSel_length (dst o : Nat) : (partSel dst o).length = 259 := by
  clen partSel [iteCode_length, partNonPrekey_length, partPrekey_length]
@[simp] theorem partneredInnerFin_length (w dst oF : Nat) : (partneredInnerFin w dst oF).length = 505 := by
  clen partneredInnerFin [partLdX_length, pkParse_length, partSel_length, show (wireInnerOut dst (oF + 441)).length = 64 from rfl]

/-! ## 3. Unified `RamSymExec.DetBT4` & `DetB` execution specs -/

section Det

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

local macro "PDet " o:term:max L:term:max Pre:term:max Post:term:max T:term:max B:term:max : term =>
  `(DetTB (spec := spec) w M p $o $L $Pre $Post $T (fun _ => $B))

/-- Unified post-condition of `partneredInnerFin`. -/
@[expose] def PartPost {ℓ : Nat} {Pt : Type} (w : Nat)
    (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
    (hb fp hp dst : Nat)
    (inp : ((atomicPureOps ℓ Pt).dom .partneredInnerBytes).denote)
    (m0 : Nat → Nat) (q0 : Nat) (c' : RAMCfg numRegs) : Prop :=
  c'.queries = q0 ∧ c'.data.regs regFp = fp ∧
  hp ≤ c'.data.regs regHp ∧ c'.data.regs regHp ≤ hp + partX inp.2.2.2.length ∧
  (∀ a, a < hp → a ≠ fp + dst → c'.data.mem a = m0 a) ∧
  Repr (S := atomicSig ℓ Pt) w enc hb (c'.data.regs regHp) c'.data.mem (.opt (.base (.bytes 32)))
    ((atomicPureOps ℓ Pt).eval .partneredInnerBytes inp) (c'.data.mem (fp + dst))

/-- Shared base invariant preserved throughout `partScalars` and `cmpOuterLoop`. -/
@[expose] def PartBaseInv (w fp hp : Nat) (m0 : Nat → Nat) (q0 : Nat) (sf : PkSt)
    (c : RAMCfg numRegs) : Prop :=
  c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
  c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧ c.data.regs xB = 511 ∧
  (∀ z, z < hp → c.data.mem z = m0 z) ∧
  (∀ j, j < 10 → c.data.mem (hp + j) = sf.slots j)

/-- Descriptor table state `mem[hp + 14 .. hp + 22]` preserved across `cmpOuterLoop`. -/
@[expose] def PartDescTable (hp x pIk pEk pKem : Nat) (sf : PkSt) (mem : Nat → Nat) : Prop :=
  mem (hp + 10) = x + 1 ∧
  mem (hp + 14) = sf.slots 3 ∧ mem (hp + 15) = pIk ∧ mem (hp + 16) = 288 ∧
  mem (hp + 17) = sf.slots 2 ∧ mem (hp + 18) = pEk ∧ mem (hp + 19) = 288 ∧
  mem (hp + 20) = sf.slots 9 ∧ mem (hp + 21) = pKem ∧ mem (hp + 22) = 14112

private abbrev loopT_const := gs_loopT_const
private abbrev baseRegs : List (Fin numRegs) := [regFp, regHp, xW, xMask, xB]

local macro "ps_safe" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (pm_csym_safe [$ls,*]; all_goals try first
    | assumption
    | exact fits_two_pow_le (by assumption) (by decide)
    | exact fits_two_pow_le (by assumption) (by pm_omega)))
local macro "ps_step" la:term:max hb:term:max "[" ds:Lean.Parser.Tactic.simpLemma,* "]" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" " => " s:ident hq:ident hr:ident hm:ident : tactic =>
  `(tactic| refine detTAt_csym $la $hb (by (try dsimp only [$ds,*]); csym_run) (by ps_safe [$ls,*]) (by pm_csym_touch [$ls,*]) (fun $s $hq $hr $hm => ?_))
local macro "ps_step_ns" la:term:max hb:term:max "[" ds:Lean.Parser.Tactic.simpLemma,* "]" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" " => " s:ident hq:ident hr:ident hm:ident : tactic =>
  `(tactic| refine detTAt_csym_ns $la $hb (by (try dsimp only [$ds,*]); csym_run) (by ps_safe [$ls,*]) (by pm_csym_touch [$ls,*]) (fun $s $hq $hr $hm => ?_))
local macro "ps_end" hb:term:max "[" ds:Lean.Parser.Tactic.simpLemma,* "]" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" " => " s:ident hq:ident hr:ident hm:ident : tactic =>
  `(tactic| refine detTAt_csym_end $hb (by (try dsimp only [$ds,*]); csym_run) (by ps_safe [$ls,*]) (by pm_csym_touch [$ls,*]) (fun $s $hq $hr $hm => ?_))
local macro "ps_end_ns" hb:term:max "[" ds:Lean.Parser.Tactic.simpLemma,* "]" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" " => " s:ident hq:ident hr:ident hm:ident : tactic =>
  `(tactic| refine detTAt_csym_ns_end $hb (by (try dsimp only [$ds,*]); csym_run) (by ps_safe [$ls,*]) (by pm_csym_touch [$ls,*]) (fun $s $hq $hr $hm => ?_))

private theorem partBaseInv_of_frame {w fp hp q0 : Nat} {m0 : Nat → Nat} {sf : PkSt}
    {c c' : RAMCfg numRegs} (h : PartBaseInv w fp hp m0 q0 sf c)
    (hq : c'.queries = c.queries) (hfp : c'.data.regs regFp = c.data.regs regFp)
    (hhp : c'.data.regs regHp = c.data.regs regHp) (hW : c'.data.regs xW = c.data.regs xW)
    (hM : c'.data.regs xMask = c.data.regs xMask) (hB : c'.data.regs xB = c.data.regs xB)
    (hmem : ∀ a, a < hp + 10 → c'.data.mem a = c.data.mem a) :
    PartBaseInv w fp hp m0 q0 sf c' :=
  ⟨hq.trans h.1, hfp.trans h.2.1, hhp.trans h.2.2.1, hW.trans h.2.2.2.1, hM.trans h.2.2.2.2.1,
   hB.trans h.2.2.2.2.2.1, fun z hz => (hmem z (by pm_omega)).trans (h.2.2.2.2.2.2.1 z hz),
   fun j hj => (hmem (hp + j) (by pm_omega)).trans (h.2.2.2.2.2.2.2 j hj)⟩

private theorem partBaseInv_sym {w fp hp q0 : Nat} {m0 : Nat → Nat} {sf : PkSt}
    {c c' : RAMCfg numRegs} {regs : SymRegs numRegs} (h : PartBaseInv w fp hp m0 q0 sf c)
    (hq : c'.queries = c.queries) (hr : c'.data.regs = SymRegs.eval regs c.data)
    (hmem : ∀ a, a < hp + 10 → c'.data.mem a = c.data.mem a)
    (hk : baseRegs.all (fun r => !SymRegs.hasReg regs r) = true := by rfl) :
    PartBaseInv w fp hp m0 q0 sf c' :=
  partBaseInv_of_frame h hq (csym_reg_of_all hr hk (by decide)) (csym_reg_of_all hr hk (by decide))
    (csym_reg_of_all hr hk (by decide)) (csym_reg_of_all hr hk (by decide))
    (csym_reg_of_all hr hk (by decide)) hmem

private theorem partBaseInv_sym_ns {w fp hp q0 : Nat} {m0 : Nat → Nat} {sf : PkSt}
    {c c' : RAMCfg numRegs} {regs : SymRegs numRegs} (h : PartBaseInv w fp hp m0 q0 sf c)
    (hq : c'.queries = c.queries) (hr : c'.data.regs = SymRegs.eval regs c.data)
    (hm : c'.data.mem = c.data.mem) (hk : baseRegs.all (fun r => !SymRegs.hasReg regs r) = true := by rfl) :
    PartBaseInv w fp hp m0 q0 sf c' :=
  partBaseInv_sym h hq hr (fun a _ => congrFun hm a) hk

private theorem partBaseInv_of_keep {w fp hp q0 : Nat} {m0 : Nat → Nat} {sf : PkSt}
    {c c' : RAMCfg numRegs} (h : PartBaseInv w fp hp m0 q0 sf c)
    (hq : c'.queries = c.queries) (hm : c'.data.mem = c.data.mem) (hk : Keep c c') :
    PartBaseInv w fp hp m0 q0 sf c' :=
  partBaseInv_of_frame h hq (hk regFp (by decide)) (hk regHp (by decide))
    (hk xW (by decide)) (hk xMask (by decide)) (hk xB (by decide)) (fun a _ => congrFun hm a)

private theorem partDescTable_upd {hp x pIk pEk pKem addr val : Nat} {sf : PkSt} {mem : Nat → Nat}
    (h : PartDescTable hp x pIk pEk pKem sf mem)
    (h10 : addr ≠ hp + 10) (hlo : addr < hp + 14 ∨ hp + 22 < addr) :
    PartDescTable hp x pIk pEk pKem sf (Function.update mem addr val) := by
  obtain ⟨a, b, c, d, e, f, g, i, j, k⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rwa [Function.update_of_ne (by pm_omega)]

private theorem rdCode_detBT4 (o N : Nat) (hb : BlockAt p o rdCode) (a s B0 : Nat)
    (hw : 16 ≤ w) (hN : 15 ≤ N) (hfa : Fits w (a + s / w + 1)) (hfs : Fits w (s + 9))
    (hB : a + s / w + 1 < B0) :
    DetBT4 (spec := spec) w M p o rdCode N
      (fun c => c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧
        c.data.regs xA = a ∧ c.data.regs xS = s ∧ c.data.regs xB = 511)
      (execs rdCode)
      (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧ Keep c c' ∧
        c'.data.regs u3 = rdVal w (c.data.mem (a + s / w)) (c.data.mem (a + s / w + 1)) (s % w) 9)
      19 (fun _ => B0) :=
  Templates.SpqrAssemble.rdCode_detBT4 hb a s B0 hw hfa (fits_mono hfs (by pm_omega)) hB (by pm_omega)

private theorem partLdX_detTB (dst oF : Nat) (hb : BlockAt p oF (partLdX dst))
    (q0 fp hp root extra : Nat) (m0 : Nat → Nat) (_hw : 16 ≤ w)
    (hfit : Fits w (hp + extra)) (hdst : fp + dst + 2 ≤ hp)
    (hroot : root + 2 ≤ hp) (hp1 : m0 (root + 1) + 2 ≤ hp)
    (hp2 : m0 (m0 (root + 1) + 1) + 2 ≤ hp) :
    let x := m0 (m0 (m0 (root + 1) + 1) + 1)
    DetTB (spec := spec) w M p oF 11
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.mem = m0 ∧ m0 (fp + (dst + 1)) = root)
      (fun _ c' => c'.queries = q0 ∧ c'.data.regs regFp = fp ∧ c'.data.regs regHp = hp ∧
        c'.data.regs xA = x ∧ c'.data.mem = m0) 11 (fun _ => hp) := by
  intro x; refine detTAt_intro fun c ⟨hq, hfp, hhp, hmem, hrt⟩ => ?_
  ps_end_ns hb [partLdX] [hfp, hmem, hrt] => s hq' hr hm
  exact ⟨hq'.trans hq, (csym_reg_keep hr regFp).trans hfp, (csym_reg_keep hr regHp).trans hhp,
    by csym_reg hr [hfp, hmem, hrt, x], hm.trans hmem⟩

private theorem partNonPrekey_detTB (dst oE : Nat) (hb : BlockAt p oE (partNonPrekey dst))
    (fp hp root x N_c q0 : Nat) (bobAcc : Bool) (m0 : Nat → Nat) (sf : PkSt) (hw : 16 ≤ w)
    (hdst : fp + dst + 2 ≤ hp) (hroot_eq : m0 (fp + (dst + 1)) = root)
    (hroot : root + 2 ≤ hp) (hb_eq : m0 root = if bobAcc then 1 else 0)
    (hx : x + 2 ≤ hp) (hfh : Fits w hp) :
    let flag := ((9 - 9 * N_c) + ((m0 (x + 1) &&& 511) ^^^ 5)) + (1 - if bobAcc then 1 else 0)
    DetTB (spec := spec) w M p oE 15 (PkPreEnd w fp hp x N_c m0 q0 sf)
      (fun _ c' => WireSelSt w fp hp x 9 (9 * N_c) flag m0 q0 c') 15 (fun _ => hp) := by
  intro flag; have hand := whisper_and_lt (m0 (x + 1)); have hxor := whisper_xor_lt (m0 (x + 1))
  have hb_le : (if bobAcc then 1 else 0) ≤ 1 := by cases bobAcc <;> decide
  refine detTAt_intro fun c ⟨hq, hfp, hhp, hW, hM, hB, hxA, hxE, _, _, _, _, hlow, _⟩ => ?_
  have hm1 : c.data.mem (x + 1) = m0 (x + 1) := hlow _ (by pm_omega)
  have hmr0 : c.data.mem (fp + (dst + 1)) = root := (hlow _ (by pm_omega)).trans hroot_eq
  have hmr1 : c.data.mem root = if bobAcc then 1 else 0 := (hlow _ (by pm_omega)).trans hb_eq
  ps_end_ns hb [partNonPrekey, wireInnerWhisperChk, partWhisperBob] [hfp, hB, hxA, hxE, hm1, hmr0, hmr1] => c2 hq2 hr2 hm2
  exact ⟨hq2.trans hq, (csym_reg_keep hr2 regFp).trans hfp, (csym_reg_keep hr2 regHp).trans hhp,
    (csym_reg_keep hr2 xW).trans hW, (csym_reg_keep hr2 xMask).trans hM, (csym_reg_keep hr2 xB).trans hB,
    (csym_reg_keep hr2 xA).trans hxA, by csym_reg hr2 [], (csym_reg_keep hr2 xE).trans hxE,
    by csym_reg hr2 [hfp, hB, hxA, hxE, hm1, hmr0, hmr1, flag], fun z hz => by rw [hm2]; exact hlow z hz⟩

private def partIk1 : List (RAMInstr numRegs) :=
  [.const u4 3, .bin .add u4 regHp u4, .load u1 u4, .load u2 xD, .const u3 288,
   .const u4 14, .bin .add u4 regHp u4, .store u4 u1, .bin .add u4 u4 u5, .store u4 u2,
   .bin .add u4 u4 u5, .store u4 u3, .bin .add xD xD u5, .load xD xD]

private def partIk2 : List (RAMInstr numRegs) :=
  [.const u1 2, .bin .add u1 regHp u1, .load u1 u1, .load u2 xD,
   .bin .add u4 u4 u5, .store u4 u1, .bin .add u4 u4 u5, .store u4 u2,
   .bin .add u4 u4 u5, .store u4 u3, .bin .add xD xD u5, .load xD xD]

/-- Bundled prekey execution context shared across `partScalars`, `cmpOuterLoop`, `partPrekey`,
and `partSel_prekey`. -/
private structure PartPreCtx (w : Nat) where
  (hbase fp hp root ikPos bkPos innerPos kyberPos q0 : Nat)
  bobAcc : Bool
  regIdA : BitVec 32
  (ikAPk ekAPk kemCt : List UInt8)
  (spkId pqspkId : UInt32)
  opkId? : Option UInt32
  bs : List (BitVec 8)
  m : PreKeyMessageFields
  m0 : Nat → Nat
  sf : PkSt
  hw : 64 ≤ w
  hfh : Fits w (hp + 23)
  hL : PartDomLayout w hbase hp root m0 bobAcc regIdA ikAPk ekAPk spkId opkId? pqspkId kemCt bs
  hslots : PkParsedSlots bs m m0 hp sf.slots
  hs3 : sf.slots 3 = 9 * ikPos
  hik_le : ikPos + 32 ≤ bs.length
  hs2 : sf.slots 2 = 9 * bkPos
  hbk_le : bkPos + 32 ≤ bs.length
  hs4 : sf.slots 4 = 9 * innerPos
  hin_le : innerPos + m.inner.length ≤ bs.length
  hs9 : sf.slots 9 = 9 * kyberPos
  hct_le : kyberPos + 1568 ≤ bs.length

private def PartPreCtx.x {w : Nat} (K : PartPreCtx w) : Nat := partXC K.m0 K.root
private def PartPreCtx.pIk {w : Nat} (K : PartPreCtx w) : Nat := partPIk K.m0 K.root
private def PartPreCtx.pEk {w : Nat} (K : PartPreCtx w) : Nat := partPEk K.m0 K.root
private def PartPreCtx.pKem {w : Nat} (K : PartPreCtx w) : Nat := partPKem K.m0 K.root
private def PartPreCtx.initAcc {w : Nat} (K : PartPreCtx w) : Nat :=
  partneredInitAcc K.bobAcc K.regIdA K.ikAPk K.ekAPk K.spkId K.opkId? K.pqspkId K.kemCt K.m
private def PartPreCtx.finalAcc {w : Nat} (K : PartPreCtx w) : Nat :=
  partneredFinalAcc K.bs K.ikPos K.bkPos K.kyberPos K.bobAcc K.regIdA K.ikAPk K.ekAPk
    K.spkId K.opkId? K.pqspkId K.kemCt K.m
private abbrev PartPreCtx.base {w : Nat} (K : PartPreCtx w) (c : RAMCfg numRegs) : Prop :=
  PartBaseInv w K.fp K.hp K.m0 K.q0 K.sf c
private abbrev PartPreCtx.desc {w : Nat} (K : PartPreCtx w) (m : Nat → Nat) : Prop :=
  PartDescTable K.hp K.x K.pIk K.pEk K.pKem K.sf m
private theorem PartPreCtx.hw16 {w : Nat} (K : PartPreCtx w) : 16 ≤ w := by have := K.hw; pm_omega

private abbrev ScalSt {w : Nat} (K : PartPreCtx w) (d acc : Nat) (c : RAMCfg numRegs) : Prop :=
  K.base c ∧ c.data.regs xS = (if K.bobAcc then 1 else 0) ∧
  c.data.regs xD = d ∧ c.data.regs xP = 4294967295 ∧ c.data.regs u5 = 1 ∧ c.data.regs xF = acc

private theorem partScalars_detBT4_ik {o L T acc : Nat} (K : PartPreCtx w) {c : RAMCfg numRegs}
    {Post : RAMCfg numRegs → Prop} (hb : BlockAt p o partUnpackIkEk)
    (hS : ScalSt K (partPHdr K.m0 K.root) acc c)
    (hCont : ∀ sIk : RAMCfg numRegs, ScalSt K (partH2 K.m0 K.root) acc sIk →
      sIk.data.mem = Function.update (Function.update (Function.update (Function.update
        (Function.update (Function.update c.data.mem (K.hp + 14) (K.sf.slots 3)) (K.hp + 15) K.pIk)
        (K.hp + 16) 288) (K.hp + 17) (K.sf.slots 2)) (K.hp + 18) K.pEk) (K.hp + 19) 288 →
      DetTAt (spec := spec) w M p (o + 26) (L - 26) sIk Post (T - 26) (K.hp + 23))
    (hL : 26 ≤ L) (hT : 26 ≤ T) : DetTAt (spec := spec) w M p o L c Post T (K.hp + 23) := by
  have hw16 := K.hw16; have hfh := K.hfh; have hphdr_le := K.hL.phdr_le; have hh1_le := K.hL.h1_le
  obtain ⟨hBA, hxS, hxD, hxP, hu5, hxF⟩ := hS
  have hhp := hBA.2.2.1; have hlow := hBA.2.2.2.2.2.2.1
  have hm_ik : c.data.mem (partPHdr K.m0 K.root) = K.pIk := hlow _ (by pm_omega)
  have hm_h1 : c.data.mem (partPHdr K.m0 K.root + 1) = partH1 K.m0 K.root := hlow _ (by pm_omega)
  have hm_s3 : c.data.mem (K.hp + 3) = K.sf.slots 3 := hBA.2.2.2.2.2.2.2 3 (by decide)
  have hb' : BlockAt p o (partIk1 ++ partIk2) := hb
  ps_step 14 hb'.left [partIk1] [hhp, hxD, hu5, hm_h1] => s1 hq1 hr1 hm1
  csym_eval [hhp, hxD, hu5, hm_s3, hm_ik] at hm1
  have hB1 : K.base s1 := partBaseInv_sym hBA hq1 hr1 (fun _ ha => by rw [hm1]; pm_upd_fast)
  have hxD1 : s1.data.regs xD = partH1 K.m0 K.root := by csym_reg hr1 [hhp, hxD, hu5]; pm_upd_fast; exact hm_h1
  have hu31 : s1.data.regs u3 = 288 := by csym_reg hr1 []
  have hu41 : s1.data.regs u4 = K.hp + 16 := by csym_reg hr1 [hhp, hu5]
  have hu51 : s1.data.regs u5 = 1 := (csym_reg_keep hr1 u5).trans hu5
  have hhp1 := hB1.2.2.1; have hlow1 := hB1.2.2.2.2.2.2.1
  have hm1_ek : s1.data.mem (partH1 K.m0 K.root) = K.pEk := hlow1 _ (by pm_omega)
  have hm1_h2 : s1.data.mem (partH1 K.m0 K.root + 1) = partH2 K.m0 K.root := hlow1 _ (by pm_omega)
  have hm1_s2 : s1.data.mem (K.hp + 2) = K.sf.slots 2 := hB1.2.2.2.2.2.2.2 2 (by decide)
  ps_step 12 (by simpa only [show partIk1.length = 14 from rfl] using hb'.right) [partIk2] [hhp1, hxD1, hu31, hu41, hu51, hm1_h2] => s2 hq2 hr2 hm2
  csym_eval [hhp1, hxD1, hu31, hu41, hu51, hm1_s2, hm1_ek,
    show K.hp + 16 + 1 = K.hp + 17 by pm_omega, show K.hp + 16 + 1 + 1 = K.hp + 18 by pm_omega,
    show K.hp + 16 + 1 + 1 + 1 = K.hp + 19 by pm_omega] at hm2
  exact detTAt_reidx (hCont s2 ⟨partBaseInv_sym hB1 hq2 hr2 (fun _ ha => by rw [hm2]; pm_upd_fast),
      (csym_reg_keep hr2 xS).trans ((csym_reg_keep hr1 xS).trans hxS),
      by csym_reg hr2 [hhp1, hxD1, hu41, hu51]; pm_upd_fast; exact hm1_h2,
      (csym_reg_keep hr2 xP).trans ((csym_reg_keep hr1 xP).trans hxP),
      (csym_reg_keep hr2 u5).trans hu51, (csym_reg_keep hr2 xF).trans ((csym_reg_keep hr1 xF).trans hxF)⟩
    (hm2.trans (by rw [hm1]))) (by pm_omega) (by pm_omega) (by pm_omega)

private theorem partScalars_tail {o : Nat} (K : PartPreCtx w) {mA : Nat → Nat} {c2 : RAMCfg numRegs}
    (hbOPo : BlockAt p (o + 75) partUnpackOpkPost) (hbKem : BlockAt p (o + 82) partUnpackKem)
    (hbLen : BlockAt p (o + 104) partLenAndInit)
    (hs0 : K.sf.slots 0 = opkHasOpt K.m.opkId) (hs1 : K.sf.slots 1 = opkValBv K.m.opkId) (hmA10 : mA (K.hp + 10) = K.x + 1)
    (hS2 : ScalSt K (partH4 K.m0 K.root)
      (((1 - if K.bobAcc then 1 else 0) * (K.m.regId.toNat ^^^ K.regIdA.toNat)) ||| (K.m.spkId.toNat ^^^ K.spkId.toNat)) c2)
    (hm2 : c2.data.mem = Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update mA (K.hp + 14) (K.sf.slots 3)) (K.hp + 15) K.pIk)
      (K.hp + 16) 288) (K.hp + 17) (K.sf.slots 2)) (K.hp + 18) K.pEk) (K.hp + 19) 288)
    (hu12 : c2.data.regs u1 = opkHasOpt K.opkId?) (hu32 : c2.data.regs u3 = opkValU32 K.opkId?) :
    DetTAt (spec := spec) w M p (o + 75) 55 c2
      (fun c' => K.base c' ∧ K.desc c'.data.mem ∧ c'.data.mem (K.hp + 11) = K.initAcc ∧
        c'.data.mem (K.hp + 13) = 0 ∧ c'.data.regs u1 = 0 ∧ c'.data.regs u2 = 9) 55 (K.hp + 23) := by
  have hw := K.hw; have hw16 := K.hw16; have hfh := K.hfh; have hL := K.hL
  have hh4_le := hL.h4_le; have hppq_le := hL.ppq_le; have hpq_v := hL.pq_val
  have hpik_le : K.pIk + 1 ≤ K.hp := hL.ik.le; have hpek_le : K.pEk + 1 ≤ K.hp := hL.ek.le; have hpkem_le : K.pKem + 1 ≤ K.hp := hL.kem.le
  have hs8 := K.hslots.2.2.2.2.2.2.2.2.1
  let bWord := if K.bobAcc then 1 else 0
  let regTerm := (1 - bWord) * (K.m.regId.toNat ^^^ K.regIdA.toNat)
  let acc1 := regTerm ||| (K.m.spkId.toNat ^^^ K.spkId.toNat)
  let acc2 := (acc1 ||| (opkHasOpt K.m.opkId ^^^ opkHasOpt K.opkId?)) ||| (opkValBv K.m.opkId ^^^ opkValU32 K.opkId?)
  let acc3 := acc2 ||| (K.m.kpkId.toNat ^^^ K.pqspkId.toNat)
  have hpq_lt := lt_two_pow_of_lt32 hw K.pqspkId.toBitVec.isLt
  have hxh := fits_xor32 hw (opkHasOpt_lt K.m.opkId) (opkHasOpt_lt K.opkId?)
  have hxv := fits_xor32 hw (opkValBv_lt K.m.opkId) (opkValU32_lt K.opkId?)
  have hxp := fits_xor32 hw K.m.kpkId.isLt K.pqspkId.toBitVec.isLt
  have hxik := Nat.xor_lt_two_pow hL.ik.fit (fits_two_pow_le hw16 (by decide : 289 < 2 ^ 16))
  have hxek := Nat.xor_lt_two_pow hL.ek.fit (fits_two_pow_le hw16 (by decide : 289 < 2 ^ 16))
  have hxkem := Nat.xor_lt_two_pow hL.kem.fit (fits_two_pow_le hw16 (by decide : 14113 < 2 ^ 16))
  have ho12 := Nat.or_lt_two_pow hxik hxek; have ho123 := Nat.or_lt_two_pow ho12 hxkem
  obtain ⟨_, _, ha1h_f, ha2_f, ha3_f, hlen_f, hinit_f⟩ :=
    partInitAcc_fits hw K.bobAcc K.regIdA K.ikAPk K.ekAPk K.spkId K.opkId? K.pqspkId K.kemCt K.m hL.ik.fit hL.ek.fit hL.kem.fit
  obtain ⟨hB2, hxS2, hxD2, hxP2, hu52, hxF2⟩ := hS2
  have hhp2 := hB2.2.2.1; have hsl2 := hB2.2.2.2.2.2.2.2
  have hm2_0 : c2.data.mem K.hp = opkHasOpt K.m.opkId := by simpa using (hsl2 0 (by decide)).trans hs0
  have hm2_1 : c2.data.mem (K.hp + 1) = opkValBv K.m.opkId := (hsl2 1 (by decide)).trans hs1
  ps_step_ns 7 hbOPo [partUnpackOpkPost] [hhp2, hu52, hxF2, hu12, hu32, hm2_0, hm2_1] => sPo hqPo hrPo hmPo
  have hBPo : K.base sPo := partBaseInv_sym_ns hB2 hqPo hrPo hmPo
  have ⟨_, _, hhpPo, _, _, _, hlowPo, hslPo⟩ := hBPo
  have hxSPo : sPo.data.regs xS = bWord := (csym_reg_keep hrPo xS).trans hxS2
  have hxDPo : sPo.data.regs xD = partH4 K.m0 K.root := (csym_reg_keep hrPo xD).trans hxD2
  have hxPPo : sPo.data.regs xP = 4294967295 := (csym_reg_keep hrPo xP).trans hxP2
  have hu5Po : sPo.data.regs u5 = 1 := (csym_reg_keep hrPo u5).trans hu52
  have hxFPo : sPo.data.regs xF = acc2 := by csym_reg hrPo [hhp2, hu52, hxF2, hu12, hu32, hm2_0, hm2_1, acc2, acc1, regTerm, bWord]
  have hmPo_h4 : sPo.data.mem (partH4 K.m0 K.root) = partPPq K.m0 K.root := hlowPo _ (by pm_omega)
  have hmPo_pq : sPo.data.mem (partPPq K.m0 K.root + 1) = K.m0 (partPPq K.m0 K.root + 1) := hlowPo _ (by pm_omega)
  have hmPo_kem : sPo.data.mem (partH4 K.m0 K.root + 1) = K.pKem := hlowPo _ (by pm_omega)
  have hmPo_s8 : sPo.data.mem (K.hp + 8) = K.m.kpkId.toNat := (hslPo 8 (by decide)).trans hs8
  have hmPo_s9 : sPo.data.mem (K.hp + 9) = K.sf.slots 9 := hslPo 9 (by decide)
  ps_step 22 hbKem [partUnpackKem] [hhpPo, hxDPo, hxPPo, hu5Po, hxFPo, hmPo_h4, hmPo_pq, hpq_v, hmPo_s8] => sKm hqKm hrKm hmKm
  csym_eval [hhpPo, hxDPo, hu5Po, hmPo_s9, hmPo_kem, hmPo] at hmKm
  have hBKm : K.base sKm := partBaseInv_sym hBPo hqKm hrKm (fun _ ha => by rw [hmKm, ← hmPo]; pm_upd_fast)
  have hdtKm : K.desc sKm.data.mem := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (rw [hmKm, hm2]; pm_upd_fast; try exact hmA10)
  have hhpKm := hBKm.2.2.1; have hlowKm := hBKm.2.2.2.2.2.2.1
  have hxSKm : sKm.data.regs xS = bWord := (csym_reg_keep hrKm xS).trans hxSPo
  have hxEKm : sKm.data.regs xE = K.pKem := by csym_reg hrKm [hxDPo, hu5Po, hmPo_kem]
  have hxFKm : sKm.data.regs xF = acc3 := by csym_reg hrKm [hhpPo, hxDPo, hxPPo, hu5Po, hxFPo, hmPo_h4, hmPo_pq, hpq_v, hmPo_s8, acc3]
  have hmik : sKm.data.mem K.pIk = 9 * K.ikAPk.length + 1 := (hlowKm _ (by pm_omega)).trans hL.ik.hdr
  have hmek : sKm.data.mem K.pEk = 9 * K.ekAPk.length + 1 := (hlowKm _ (by pm_omega)).trans hL.ek.hdr
  have hmkem : sKm.data.mem K.pKem = 9 * K.kemCt.length + 1 := (hlowKm _ (by pm_omega)).trans hL.kem.hdr
  ps_end hbLen [partLenAndInit] [hhpKm, hdtKm.2.2.1, hdtKm.2.2.2.2.2.1, hxSKm, hxEKm, hxFKm, hmik, hmek, hmkem] => sLn hqLn hrLn hmLn
  csym_eval [hhpKm, hdtKm.2.2.1, hdtKm.2.2.2.2.2.1, hxSKm, hxEKm, hxFKm, hmik, hmek, hmkem,
    PartPreCtx.initAcc, partneredInitAcc, acc3, acc2, acc1, regTerm, bWord] at hmLn
  exact ⟨partBaseInv_sym hBKm hqLn hrLn (fun _ ha => by rw [hmLn]; pm_upd_fast),
    hmLn ▸ partDescTable_upd (partDescTable_upd hdtKm (by pm_omega) (Or.inl (by pm_omega))) (by pm_omega) (Or.inl (by pm_omega)),
    by rw [hmLn]; pm_upd_fast; rfl, by rw [hmLn]; pm_upd_fast, by csym_reg hrLn [], by csym_reg hrLn []⟩

private theorem partScalars_detTB (dst o : Nat) (hb : BlockAt p o (partScalars dst o))
    (K : PartPreCtx w) (hdst : K.fp + dst + 2 ≤ K.hp) (hroot_eq : K.m0 (K.fp + (dst + 1)) = K.root) :
    PDet o 130 (PkPreEnd w K.fp K.hp K.x K.bs.length K.m0 K.q0 K.sf)
      (fun _ c' => K.base c' ∧ K.desc c'.data.mem ∧ c'.data.mem (K.hp + 11) = K.initAcc ∧
        c'.data.mem (K.hp + 13) = 0 ∧ c'.data.regs u1 = 0 ∧ c'.data.regs u2 = 9) 128 (K.hp + 23) := by
  have hw := K.hw; have hw16 := K.hw16; have hfh := K.hfh; have hL := K.hL
  have hs0 : K.sf.slots 0 = opkHasOpt K.m.opkId := by have h0 := K.hslots.1; cases ho : K.m.opkId <;> simp [opkHasOpt, ho] at h0 ⊢ <;> exact h0
  have hs1 : K.sf.slots 1 = opkValBv K.m.opkId := by have h1 := K.hslots.2.1; cases ho : K.m.opkId <;> simp [opkValBv, ho] at h1 ⊢ <;> exact h1
  have hs6 := K.hslots.2.2.2.2.2.2.1; have hs7 := K.hslots.2.2.2.2.2.2.2.1
  have hrt_le := hL.root_le; have hp1_le := hL.p1_le; have hpreg_le := hL.preg_le
  have hp2_le := hL.p2_le; have hh2_le := hL.h2_le; have hh3_le := hL.h3_le; have hpspk_le := hL.pspk_le
  have hreg_v := hL.reg_val; have hspk_v := hL.spk_val
  let bWord := if K.bobAcc then 1 else 0
  let regTerm := (1 - bWord) * (K.m.regId.toNat ^^^ K.regIdA.toNat)
  let acc1 := regTerm ||| (K.m.spkId.toNat ^^^ K.spkId.toNat)
  have hfU32 := lt_two_pow_of_lt32 hw (by decide : 4294967295 < 2 ^ 32)
  have hreg_lt := lt_two_pow_of_lt32 hw K.regIdA.isLt; have hspk_lt := lt_two_pow_of_lt32 hw K.spkId.toBitVec.isLt
  have hxr := fits_xor32 hw K.m.regId.isLt K.regIdA.isLt; have hxs := fits_xor32 hw K.m.spkId.isLt K.spkId.toBitVec.isLt
  obtain ⟨hrt_f, ha1_f, _⟩ :=
    partInitAcc_fits hw K.bobAcc K.regIdA K.ikAPk K.ekAPk K.spkId K.opkId? K.pqspkId K.kemCt K.m hL.ik.fit hL.ek.fit hL.kem.fit
  have hb_le : bWord ≤ 1 := by dsimp only [bWord]; cases K.bobAcc <;> decide
  det_split hb [partScalars] => [hbA, hbIk, hbSpk, hbOpk, hbKem, hbLen]
  det_split hbOpk [partUnpackOpk] => [hbOPre, hbOI, hbOPo]
  refine detTAt_intro fun c0 ⟨hq0, hfp0, hhp0, hW0, hM0, hB0, hxA0, _, _, _, _, _, hlow0, hsl0⟩ => ?_
  have hbA' : BlockAt p o (([.const u5 1, .const u1 10, .bin .add u1 regHp u1, .store u1 xA] : RIs) ++
      ([.const u1 dst, .bin .add u1 regFp u1, .bin .add u1 u1 u5, .load u1 u1, .load xS u1,
        .bin .add u1 u1 u5, .load u1 u1, .load u3 u1, .bin .add u3 u3 u5, .load u3 u3,
        .bin .add u1 u1 u5, .load u1 u1, .load xD u1, .const xP 4294967295, .bin .and u3 u3 xP,
        .const u2 6, .bin .add u2 regHp u2, .load u2 u2, .bin .xor u2 u2 u3,
        .bin .sub u3 u5 xS, .bin .mul xF u3 u2] : RIs)) := hbA
  ps_step 4 hbA'.left [] [hhp0, hxA0] => sA0 hqA0 hrA0 hmA0
  csym_eval [hhp0, hxA0] at hmA0
  have hBA0 : K.base sA0 := partBaseInv_sym ⟨hq0, hfp0, hhp0, hW0, hM0, hB0, hlow0, fun j _ => hsl0 j⟩
    hqA0 hrA0 (fun _ ha => by rw [hmA0]; pm_upd_fast)
  have hfpA0 := hBA0.2.1; have hhpA0 := hBA0.2.2.1; have hlowA0 := hBA0.2.2.2.2.2.2.1
  have hu5A0 : sA0.data.regs u5 = 1 := by csym_reg hrA0 []
  have hm0_fd : sA0.data.mem (K.fp + dst + 1) = K.root :=
    (hlowA0 _ (by pm_omega)).trans (by rw [Nat.add_assoc]; exact hroot_eq)
  have hm0_rt : sA0.data.mem K.root = bWord := (hlowA0 _ (by pm_omega)).trans hL.b_eq
  have hm0_rt1 : sA0.data.mem (K.root + 1) = partP1 K.m0 K.root := hlowA0 _ (by pm_omega)
  have hm0_p1 : sA0.data.mem (partP1 K.m0 K.root) = partPReg K.m0 K.root := hlowA0 _ (by pm_omega)
  have hm0_pr1 : sA0.data.mem (partPReg K.m0 K.root + 1) = K.m0 (partPReg K.m0 K.root + 1) := hlowA0 _ (by pm_omega)
  have hm0_p11 : sA0.data.mem (partP1 K.m0 K.root + 1) = partP2 K.m0 K.root := hlowA0 _ (by pm_omega)
  have hm0_p2 : sA0.data.mem (partP2 K.m0 K.root) = partPHdr K.m0 K.root := hlowA0 _ (by pm_omega)
  have hm0_s6 : sA0.data.mem (K.hp + 6) = K.m.regId.toNat := (hBA0.2.2.2.2.2.2.2 6 (by decide)).trans hs6
  ps_step_ns 21 (by simpa only [List.length_cons, List.length_nil, Nat.reduceAdd] using hbA'.right) []
    [hfpA0, hhpA0, hu5A0, hm0_fd, hm0_rt, hm0_rt1, hm0_p1, hm0_pr1, hm0_p11, hm0_p2, hm0_s6, hreg_v] => sA hqA hrA hmA
  have hSA : ScalSt K (partPHdr K.m0 K.root) regTerm sA :=
    ⟨partBaseInv_sym_ns hBA0 hqA hrA hmA,
     by csym_reg hrA [hfpA0, hu5A0, hm0_fd, hm0_rt, bWord],
     by csym_reg hrA [hfpA0, hu5A0, hm0_fd, hm0_rt1, hm0_p11, hm0_p2],
     by csym_reg hrA [], (csym_reg_keep hrA u5).trans hu5A0,
     by csym_reg hrA [hfpA0, hhpA0, hu5A0, hm0_fd, hm0_rt, hm0_rt1, hm0_p1, hm0_pr1, hm0_s6, hreg_v, regTerm, bWord]⟩
  have hmA10 : sA.data.mem (K.hp + 10) = K.x + 1 := by rw [hmA, hmA0, Function.update_self]
  refine partScalars_detBT4_ik K hbIk hSA (fun sIk ⟨hBIk, hxSIk, hxDIk, hxPIk, hu5Ik, hxFIk⟩ hmIk_eq => ?_) (by pm_omega) (by pm_omega)
  have hhpIk := hBIk.2.2.1; have hlowIk := hBIk.2.2.2.2.2.2.1
  have hmIk_h2 : sIk.data.mem (partH2 K.m0 K.root) = partPSpk K.m0 K.root := hlowIk _ (by pm_omega)
  have hmIk_spk : sIk.data.mem (partPSpk K.m0 K.root + 1) = K.m0 (partPSpk K.m0 K.root + 1) := hlowIk _ (by pm_omega)
  have hmIk_h3 : sIk.data.mem (partH2 K.m0 K.root + 1) = partH3 K.m0 K.root := hlowIk _ (by pm_omega)
  have hmIk_s7 : sIk.data.mem (K.hp + 7) = K.m.spkId.toNat := (hBIk.2.2.2.2.2.2.2 7 (by decide)).trans hs7
  ps_step_ns 11 hbSpk [partUnpackSpk] [hhpIk, hxDIk, hxPIk, hu5Ik, hxFIk, hmIk_h2, hmIk_spk, hspk_v, hmIk_s7] => sSp hqSp hrSp hmSp
  have hBSp : K.base sSp := partBaseInv_sym_ns hBIk hqSp hrSp hmSp
  have hxDSp : sSp.data.regs xD = partH3 K.m0 K.root := by csym_reg hrSp [hxDIk, hu5Ik, hmIk_h3]
  have hu5Sp : sSp.data.regs u5 = 1 := (csym_reg_keep hrSp u5).trans hu5Ik
  have hmSp_h3 : sSp.data.mem (partH3 K.m0 K.root) = partPOpk K.m0 K.root := hBSp.2.2.2.2.2.2.1 _ (by pm_omega)
  have hmSp_h4 : sSp.data.mem (partH3 K.m0 K.root + 1) = partH4 K.m0 K.root := hBSp.2.2.2.2.2.2.1 _ (by pm_omega)
  ps_step_ns 4 hbOPre [partUnpackOpkPre] [hxDSp, hu5Sp] => sOP hqOP hrOP hmOP
  have hmOP_eq : sOP.data.mem = sIk.data.mem := hmOP.trans hmSp
  have hSOP : ScalSt K (partH4 K.m0 K.root) acc1 sOP :=
    ⟨partBaseInv_sym_ns hBSp hqOP hrOP hmOP,
     (csym_reg_keep hrOP xS).trans ((csym_reg_keep hrSp xS).trans hxSIk),
     by csym_reg hrOP [hxDSp, hu5Sp, hmSp_h4],
     (csym_reg_keep hrOP xP).trans ((csym_reg_keep hrSp xP).trans hxPIk), (csym_reg_keep hrOP u5).trans hu5Sp,
     (csym_reg_keep hrOP xF).trans (by csym_reg hrSp [hhpIk, hxDIk, hxPIk, hu5Ik, hxFIk, hmIk_h2, hmIk_spk, hspk_v, hmIk_s7, acc1])⟩
  have hu4OP : sOP.data.regs u4 = partPOpk K.m0 K.root := by csym_reg hrOP [hxDSp, hmSp_h3]
  have hu2OP : sOP.data.regs u2 = 0 := by csym_reg hrOP []
  have _ : partOpkNone.length = 2 := rfl; have _ : partOpkSome.length = 5 := rfl
  have closeOpk : ∀ {c' : RAMCfg numRegs} {T' : Nat}, ScalSt K (partH4 K.m0 K.root) acc1 c' →
      c'.data.mem = sOP.data.mem → c'.data.regs u1 = opkHasOpt K.opkId? → c'.data.regs u3 = opkValU32 K.opkId? →
      55 ≤ T' → DetTAt (spec := spec) w M p (o + 66 + 9) (64 - 9) c'
        (fun c' => K.base c' ∧ K.desc c'.data.mem ∧ c'.data.mem (K.hp + 11) = K.initAcc ∧
          c'.data.mem (K.hp + 13) = 0 ∧ c'.data.regs u1 = 0 ∧ c'.data.regs u2 = 9) T' (K.hp + 23) :=
    fun hSc hm' h1 h3 hT => detTAt_reidx (partScalars_tail K hbOPo hbKem hbLen hs0 hs1 hmA10 hSc
      ((hm'.trans hmOP_eq).trans hmIk_eq) h1 h3) (by pm_omega) (by pm_omega) (by pm_omega)
  cases ho : K.opkId? with
  | none =>
    refine detTAt_ite_true_seq (lIte := 9) (tT := 2) hbOI (by simp [condHolds, hu4OP, hu2OP, hL.opk_none ho])
      (fun hbT => ?_) (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega)
    ps_end_ns hbT [partOpkNone] [] => sN hqN hrN hmN
    exact closeOpk ⟨partBaseInv_sym_ns hSOP.1 hqN hrN hmN, (csym_reg_keep hrN xS).trans hSOP.2.1,
      (csym_reg_keep hrN xD).trans hSOP.2.2.1, (csym_reg_keep hrN xP).trans hSOP.2.2.2.1,
      (csym_reg_keep hrN u5).trans hSOP.2.2.2.2.1, (csym_reg_keep hrN xF).trans hSOP.2.2.2.2.2⟩
      hmN (by csym_reg hrN []; simp [opkHasOpt, ho]) (by csym_reg hrN []; simp [opkValU32, ho]) (by pm_omega)
  | some u =>
    obtain ⟨hp_pos, hp_le, hpu_le, hu_val⟩ := hL.opk_some u ho
    have hu_lt := lt_two_pow_of_lt32 hw u.toBitVec.isLt
    have hmOP_opt : sOP.data.mem (partPOpk K.m0 K.root) = K.m0 (partPOpk K.m0 K.root) := hSOP.1.2.2.2.2.2.2.1 _ (by pm_omega)
    have hmOP_u : sOP.data.mem (K.m0 (partPOpk K.m0 K.root) + 1) = K.m0 (K.m0 (partPOpk K.m0 K.root) + 1) := hSOP.1.2.2.2.2.2.2.1 _ (by pm_omega)
    refine detTAt_ite_false_seq (lIte := 9) (tE := 5) hbOI (by simp [condHolds, hu4OP, hu2OP]; pm_omega)
      (fun hbE => ?_) (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega)
    ps_end_ns hbE [partOpkSome] [hu4OP, hSOP.2.2.2.2.1, hSOP.2.2.2.1, hmOP_opt, hmOP_u, hu_val] => sS hqS hrS hmS
    exact closeOpk (c' := goto sS (o + 66 + 9)) ⟨partBaseInv_sym_ns hSOP.1 hqS hrS hmS,
      (csym_reg_keep hrS xS).trans hSOP.2.1, (csym_reg_keep hrS xD).trans hSOP.2.2.1,
      (csym_reg_keep hrS xP).trans hSOP.2.2.2.1, (csym_reg_keep hrS u5).trans hSOP.2.2.2.2.1,
      (csym_reg_keep hrS xF).trans hSOP.2.2.2.2.2⟩ hmS
      (by change sS.data.regs u1 = _; csym_reg hrS []; simp [opkHasOpt, ho])
      (by change sS.data.regs u3 = _; csym_reg hrS [hu4OP, hSOP.2.2.2.2.1, hSOP.2.2.2.1, hmOP_opt, hmOP_u, hu_val, opkValU32, ho]) (by pm_omega)

/-- Inner `cmpLoop` invariant at `k` remaining iterations (`idx = N - k`). -/
@[expose] def CmpLoopInv (w fp hp x pos pXs N acc0 cur : Nat) (bs : List (BitVec 8))
    (xs : List UInt8) (pIk pEk pKem : Nat) (m0 : Nat → Nat) (q0 : Nat) (sf : PkSt) (k : Nat)
    (c : RAMCfg numRegs) : Prop :=
  k ≤ N ∧ PartBaseInv w fp hp m0 q0 sf c ∧ PartDescTable hp x pIk pEk pKem sf c.data.mem ∧
  c.data.mem (hp + 13) = cur ∧ c.data.mem (hp + 11) = cmpPrefixAcc bs pos xs (N - k) acc0 ∧
  c.data.regs xA = x + 1 ∧ c.data.regs xS = 9 * (pos + (N - k)) ∧
  c.data.regs xE = 9 * (pos + N) ∧ c.data.regs xD = pXs + 1 ∧
  c.data.regs xP = 9 * (N - k) ∧ c.data.regs xF = 9 * xs.length

/-- Bundled comparison-pass context shared across `cmpReadHdr`, `cmpBody`, `cmpLoop`, `cmpSinglePass`. -/
private structure CmpCtx (w : Nat) where
  (hbase fp hp x pos pXs N acc0 cur pIk pEk pKem q0 : Nat)
  bs : List (BitVec 8)
  xs : List UInt8
  m0 : Nat → Nat
  sf : PkSt
  hw : 16 ≤ w
  hfh : Fits w (hp + 23)
  hfBs : Fits w (9 * bs.length + 1)
  hBlobBs : BlobAt w m0 hbase hp x (BitCodec.encode bs)
  hpos_le : pos + N ≤ bs.length
  hfitXs : Fits w (9 * xs.length + 1)
  hBlobXs : BlobAt w m0 hbase hp pXs (BitCodec.encode (ofU8 xs))
  hacc0 : acc0 < 2 ^ w

private abbrev CmpCtx.base {w : Nat} (C : CmpCtx w) (c : RAMCfg numRegs) : Prop :=
  PartBaseInv w C.fp C.hp C.m0 C.q0 C.sf c
private abbrev CmpCtx.desc {w : Nat} (C : CmpCtx w) (m : Nat → Nat) : Prop :=
  PartDescTable C.hp C.x C.pIk C.pEk C.pKem C.sf m
private def CmpCtx.inv {w : Nat} (C : CmpCtx w) : Nat → RAMCfg numRegs → Prop :=
  CmpLoopInv w C.fp C.hp C.x C.pos C.pXs C.N C.acc0 C.cur C.bs C.xs C.pIk C.pEk C.pKem C.m0 C.q0 C.sf

private abbrev CmpRegs {w : Nat} (C : CmpCtx w) (idx : Nat) (c : RAMCfg numRegs) : Prop :=
  c.data.regs xA = C.x + 1 ∧ c.data.regs xS = 9 * (C.pos + idx) ∧ c.data.regs xE = 9 * (C.pos + C.N) ∧
  c.data.regs xD = C.pXs + 1 ∧ c.data.regs xP = 9 * idx ∧ c.data.regs xF = 9 * C.xs.length

private theorem CmpRegs.of_keep {C : CmpCtx w} {idx : Nat} {c c' : RAMCfg numRegs}
    (h : CmpRegs C idx c) (hk : Keep c c') : CmpRegs C idx c' :=
  ⟨(hk xA (by decide)).trans h.1, (hk xS (by decide)).trans h.2.1, (hk xE (by decide)).trans h.2.2.1,
   (hk xD (by decide)).trans h.2.2.2.1, (hk xP (by decide)).trans h.2.2.2.2.1, (hk xF (by decide)).trans h.2.2.2.2.2⟩

private theorem cmpReadHdr_detTB (o : Nat) (hb : BlockAt p o cmpReadHdr) (C : CmpCtx w) (idx : Nat)
    {MemInv : (Nat → Nat) → Prop} (hidx : idx < C.xs.length) :
    PDet o 31 (fun c => C.base c ∧ MemInv c.data.mem ∧ CmpRegs C idx c)
      (fun _ c' => C.base c' ∧ MemInv c'.data.mem ∧ CmpRegs C idx c' ∧
        c'.data.regs u3 = 1 + 2 * expByte C.xs idx) 31 (C.hp + 23) := by
  have hw := C.hw; have hfh := C.hfh; have hw0 : 0 < w := by pm_omega
  obtain ⟨_, _, hpXs_end⟩ := blob_facts hw0 C.hBlobXs
  have hof_len : (ofU8 C.xs).length = C.xs.length := by simp [ofU8]
  rw [hof_len] at hpXs_end
  have hdiv_le : (9 * idx) / w ≤ (9 * C.xs.length) / w := Nat.div_le_div_right (by pm_omega)
  have _ : rdCode.length = 19 := rfl
  refine detTAt_intro fun c ⟨hB0, hmi, hA, hS, hE, hD, hP, hF⟩ => ?_
  ps_step_ns 6 hb.left.left [cmpSwap] [hA, hS, hD, hP] => s1 hq1 hr1 hm1
  have hB1 : C.base s1 := partBaseInv_sym_ns hB0 hq1 hr1 hm1
  refine detTAt_step_detBT4 (rdCode_detBT4 (o + 6) 15 (by simpa [cmpSwap_length] using hb.left.right)
      (C.pXs + 1) (9 * idx) (C.hp + 23) hw le_rfl (fits_mono hfh (by pm_omega))
      (fits_mono C.hfitXs (by pm_omega)) (by pm_omega))
    ⟨hB1.2.2.2.1, hB1.2.2.2.2.1, by csym_reg hr1 [hD], by csym_reg hr1 [hP], hB1.2.2.2.2.2.1⟩
    le_rfl (fun s2 ⟨hq2, hm2, hk2, hu3⟩ => ?_) (by pm_omega) (by pm_omega) (by pm_omega)
  have hu3' : s2.data.regs u3 = 1 + 2 * expByte C.xs idx := by
    rw [hu3, rdVal_byte hw C.hBlobXs hB1.2.2.2.2.2.2.1 (hof_len.symm ▸ hidx)]; simp [expByte, hidx, ofU8]
  have hA2 : s2.data.regs xA = C.pXs + 1 := (hk2 xA (by decide)).trans (by csym_reg hr1 [hD])
  have hS2 : s2.data.regs xS = 9 * idx := (hk2 xS (by decide)).trans (by csym_reg hr1 [hP])
  have hD2 : s2.data.regs xD = C.x + 1 := (hk2 xD (by decide)).trans (by csym_reg hr1 [hA])
  have hP2 : s2.data.regs xP = 9 * (C.pos + idx) := (hk2 xP (by decide)).trans (by csym_reg hr1 [hS])
  ps_end_ns (by simpa [cmpSwap_length] using hb.right : BlockAt p (o + 25) cmpSwap) [cmpSwap] [hA2, hS2, hD2, hP2] => s3 hq3 hr3 hm3
  exact ⟨partBaseInv_sym_ns (partBaseInv_of_keep hB1 hq2 hm2 hk2) hq3 hr3 hm3, (hm3.trans (hm2.trans hm1)) ▸ hmi,
    ⟨by csym_reg hr3 [hD2], by csym_reg hr3 [hP2],
     (csym_reg_keep hr3 xE).trans ((hk2 xE (by decide)).trans ((csym_reg_keep hr1 xE).trans hE)),
     by csym_reg hr3 [hA2], by csym_reg hr3 [hS2],
     (csym_reg_keep hr3 xF).trans ((hk2 xF (by decide)).trans ((csym_reg_keep hr1 xF).trans hF))⟩,
    (csym_reg_keep hr3 u3).trans hu3'⟩

private theorem cmpBody_detTB (oB : Nat) (hb : BlockAt p oB (cmpBody oB)) (C : CmpCtx w) (k : Nat) (hk : k + 1 ≤ C.N) :
    PDet oB 68 (C.inv (k + 1)) (fun _ c' => C.inv k c') 67 (C.hp + 23) := by
  have hw := C.hw; have hfh := C.hfh; have hw0 : 0 < w := by pm_omega
  let idx := C.N - (k + 1); have hpos_idx : C.pos + idx < C.bs.length := by have := C.hpos_le; dsimp only [idx]; pm_omega
  obtain ⟨-, -, hxh⟩ := blob_facts hw0 C.hBlobBs
  have hdiv_bs : (9 * (C.pos + idx)) / w ≤ (9 * C.bs.length) / w := Nat.div_le_div_right (by pm_omega)
  let accCur := cmpPrefixAcc C.bs C.pos C.xs idx C.acc0
  let msgVal := 1 + 2 * (C.bs[C.pos + idx]'hpos_idx).toNat; let expVal := 1 + 2 * expByte C.xs idx
  have hxor_lt : Fits w (msgVal ^^^ expVal) := Nat.xor_lt_two_pow
    (fits_two_pow_le hw (by have := (C.bs[C.pos + idx]'hpos_idx).isLt; dsimp only [msgVal]; pm_omega))
    (fits_two_pow_le hw (by have := expByte_lt_256 C.xs idx; dsimp only [expVal]; pm_omega))
  have hor_lt := Nat.or_lt_two_pow (cmpPrefixAcc_lt hw C.bs C.pos C.xs idx C.hacc0) hxor_lt
  have hfP9 : Fits w (9 * idx + 9) := fits_mono C.hfBs (by have := C.hpos_le; dsimp only [idx]; pm_omega)
  have hfS9 : Fits w (9 * (C.pos + idx) + 9) := fits_mono C.hfBs (by have := C.hpos_le; dsimp only [idx]; pm_omega)
  let MemInv1 (mem : Nat → Nat) : Prop :=
    C.desc mem ∧ mem (C.hp + 13) = C.cur ∧ mem (C.hp + 11) = accCur ∧ mem (C.hp + 12) = msgVal
  det_split hb [cmpBody] => [hbRd, hbSave, hbIte, hb4]
  have _ : rdCode.length = 19 := rfl; have _ : cmpReadHdr.length = 31 := rfl
  have _ : ([.const u3 1] : List (RAMInstr numRegs)).length = 1 := rfl
  refine detTAt_intro fun c ⟨_, hB0, hdt0, hm13, hm11, hA0, hS0, hE0, hD0, hP0, hF0⟩ => ?_
  refine detTAt_step_detBT4 (rdCode_detBT4 oB 15 hbRd (C.x + 1) (9 * (C.pos + idx)) (C.hp + 23) hw
      le_rfl (fits_mono hfh (by pm_omega)) (fits_mono C.hfBs (by pm_omega)) (by pm_omega))
    ⟨hB0.2.2.2.1, hB0.2.2.2.2.1, hA0, hS0, hB0.2.2.2.2.2.1⟩ le_rfl (fun s1 ⟨hq1, hm1, hk1, hu3⟩ => ?_) rfl (by pm_omega) (by pm_omega)
  have hu3_1 : s1.data.regs u3 = msgVal := by rw [hu3, rdVal_byte hw C.hBlobBs hB0.2.2.2.2.2.2.1 hpos_idx]
  have hB1 := partBaseInv_of_keep hB0 hq1 hm1 hk1; have hhp1 := hB1.2.2.1
  ps_step 3 hbSave [cmpSaveU3] [hhp1, hu3_1] => s2 hq2 hr2 hm2
  csym_eval [hhp1, hu3_1] at hm2
  have hB2 : C.base s2 := partBaseInv_sym hB1 hq2 hr2 (fun _ ha => by rw [hm2]; pm_upd_fast)
  have hMI2 : MemInv1 s2.data.mem :=
    ⟨hm2 ▸ partDescTable_upd (hm1 ▸ hdt0) (by pm_omega) (Or.inl (by pm_omega)),
     by rw [hm2]; pm_upd_fast; rw [hm1]; exact hm13,
     by rw [hm2]; pm_upd_fast; rw [hm1]; exact hm11, by rw [hm2, Function.update_self]⟩
  have hCR2 : CmpRegs C idx s2 := (CmpRegs.of_keep ⟨hA0, hS0, hE0, hD0, hP0, hF0⟩ hk1).of_keep (csym_keep hr2)
  have closeTail : ∀ s3 : RAMCfg numRegs, C.base s3 → MemInv1 s3.data.mem → CmpRegs C idx s3 → s3.data.regs u3 = expVal →
      DetTAt (spec := spec) w M p (oB + 56) 12 s3 (C.inv k) 12 (C.hp + 23) :=
    fun s3 hB3 ⟨hdt3, h13, h11, h12⟩ ⟨hA3, hS3, hE3, hD3, hP3, hF3⟩ hu3_3 => by
      have hhp3 := hB3.2.2.1
      ps_end hb4 [cmpTail] [hhp3, hu3_3, hP3, hS3, h12, h11] => s4 hq4 hr4 hm4
      csym_eval [hhp3, hu3_3, h12, h11] at hm4
      have haccN : cmpPrefixAcc C.bs C.pos C.xs (C.N - k) C.acc0 = accCur ||| (msgVal ^^^ expVal) := by
        rw [show C.N - k = idx + 1 by dsimp only [idx]; pm_omega, cmpPrefixAcc, cmpStepAcc]; simp [hpos_idx, accCur, msgVal, expVal]
      exact ⟨by pm_omega, partBaseInv_sym hB3 hq4 hr4 (fun _ ha => by rw [hm4]; pm_upd_fast),
        hm4 ▸ partDescTable_upd hdt3 (by pm_omega) (Or.inl (by pm_omega)),
        by rw [hm4]; pm_upd_fast; exact h13, by rw [hm4, Function.update_self, haccN],
        (csym_reg_keep hr4 xA).trans hA3, by csym_reg hr4 [hS3]; pm_omega, (csym_reg_keep hr4 xE).trans hE3,
        (csym_reg_keep hr4 xD).trans hD3, by csym_reg hr4 [hP3]; pm_omega, (csym_reg_keep hr4 xF).trans hF3⟩
  by_cases hidx : idx < C.xs.length
  · refine detTAt_ite_true_seq (lIte := 34) (tT := 31) hbIte (by simp [condHolds, hCR2.2.2.2.2.1, hCR2.2.2.2.2.2]; pm_omega)
      (fun hbT => detTAt_step_detTB_end (cmpReadHdr_detTB (oB + 25) (by simpa [Nat.add_assoc] using hbT) C idx hidx)
        ⟨hB2, hMI2, hCR2⟩ le_rfl (fun s3 ⟨hB3, hMI3, hCR3, hu3_3⟩ =>
          detTAt_reidx (closeTail s3 hB3 hMI3 hCR3 hu3_3) (by pm_omega) (by pm_omega) (by pm_omega))
        (by pm_omega) (by pm_omega) (by pm_omega)) (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega)
  · have hexp1 : expVal = 1 := by dsimp only [expVal]; unfold expByte; simp [hidx]
    refine detTAt_ite_false_seq (lIte := 34) (tE := 1) hbIte (by simp [condHolds, hCR2.2.2.2.2.1, hCR2.2.2.2.2.2]; pm_omega)
      (fun hbE => detTAt_straight_end hbE ⟨fits_two_pow_le hw (by decide), trivial⟩ ⟨trivial, trivial⟩
        (detTAt_reidx (closeTail _ (partBaseInv_of_frame hB2 (execs_queries _ _) rfl rfl rfl rfl rfl (fun _ _ => rfl))
          hMI2 hCR2 (by simp [execs_cons, execs_nil, exec, set_regs, hexp1]))
          (by pm_omega) (by pm_omega) (by pm_omega)) rfl rfl le_rfl) (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega)

private theorem cmpLoop_detTB (oL : Nat) (hb : BlockAt p oL (cmpLoop oL)) (C : CmpCtx w) :
    PDet oL 70 (C.inv C.N) (fun _ c' => C.inv 0 c') (69 * C.N + 1) (C.hp + 23) := by
  have hbW : BlockAt p oL (whileBlk (.eq xS xE) (cmpBody (oL + 1)) oL) := hb
  have ⟨hbr, hbB, hj⟩ := blockAt_whileBlk_parts hbW
  have hL := detT_loopInd (spec := spec) (M := M) (fun _ => 67) (.eq xS xE) C.inv
    (by simpa [cmpBody_length] using hbr) (by simpa [cmpBody_length] using hj)
    (fun _ _ _ h => h) (fun _ _ h => by simp [condHolds, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1])
    (fun _ _ _ h => by have := h.1; simp [condHolds, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1]; pm_omega)
    (fun k => detTAt_intro fun c hc => detTAt_step_detTB_end (cmpBody_detTB (oL + 1) hbB C k hc.1)
      hc le_rfl (fun _ h => h) rfl rfl le_rfl) C.N
  rw [loopT_const] at hL; simpa [Nat.mul_comm] using hL

private theorem cmpSinglePass_detTB (oOB : Nat) (hb : BlockAt p oOB (cmpOuterBody oOB)) (C : CmpCtx w)
    (hcur : C.cur ≤ 6) (hpXs : C.pXs + 1 ≤ C.hp) (hpXs_hdr : C.m0 C.pXs = 9 * C.xs.length + 1) :
    PDet oOB 94
      (fun c => C.base c ∧ C.desc c.data.mem ∧ c.data.mem (C.hp + 13) = C.cur ∧ c.data.mem (C.hp + 11) = C.acc0 ∧
        c.data.mem (C.hp + 14 + C.cur) = 9 * C.pos ∧ c.data.mem (C.hp + 14 + C.cur + 1) = C.pXs ∧
        c.data.mem (C.hp + 14 + C.cur + 2) = 9 * C.N ∧ c.data.regs u1 = C.cur)
      (fun _ c' => C.base c' ∧ C.desc c'.data.mem ∧ c'.data.mem (C.hp + 13) = C.cur + 3 ∧
        c'.data.mem (C.hp + 11) = cmpPrefixAcc C.bs C.pos C.xs C.N C.acc0 ∧
        c'.data.regs u1 = C.cur + 3 ∧ c'.data.regs u2 = 9) (25 + 69 * C.N) (C.hp + 23) := by
  have hw := C.hw; have hfh := C.hfh
  det_split hb [cmpOuterBody] => [hb1, hb2, hb3]
  have hfE : Fits w (9 * C.pos + 9 * C.N) := fits_mono C.hfBs (by have := C.hpos_le; pm_omega)
  have hfXs0 : Fits w (9 * C.xs.length) := fits_mono C.hfitXs (by pm_omega)
  refine detTAt_intro fun c ⟨hB0, hdt0, h13, h11, h14, h15, h16, hu1⟩ => ?_
  have hhp0 := hB0.2.2.1; have h10 := hdt0.1
  have hpx : c.data.mem C.pXs = 9 * C.xs.length + 1 := (hB0.2.2.2.2.2.2.1 _ (by pm_omega)).trans hpXs_hdr
  ps_step_ns 17 hb1 [cmpOuterPre] [hhp0, hu1, h10, h14, h15, h16, hpx] => s1 hq1 hr1 hm1
  have hB1 : C.base s1 := partBaseInv_sym_ns hB0 hq1 hr1 hm1
  have hInvN : C.inv C.N s1 :=
    ⟨le_rfl, hB1, hm1 ▸ hdt0, hm1 ▸ h13, by rw [hm1, Nat.sub_self, cmpPrefixAcc]; exact h11,
     by csym_reg hr1 [hhp0, h10], by csym_reg hr1 [hhp0, hu1, h14]; pm_omega,
     by csym_reg hr1 [hhp0, hu1, h14, h16]; pm_omega, by csym_reg hr1 [hhp0, hu1, h15],
     by csym_reg hr1 []; pm_omega, by csym_reg hr1 [hhp0, hu1, h15, hpx]; pm_omega⟩
  tb_step (cmpLoop_detTB (oOB + 17) hb2 C) hInvN => s2 ⟨_, hB2, hdt2, h13_2, h11_2, _⟩
  have hhp2 := hB2.2.2.1
  ps_end hb3 [cmpOuterStep] [hhp2, h13_2] => s3 hq3 hr3 hm3
  csym_eval [hhp2, h13_2] at hm3
  exact ⟨partBaseInv_sym hB2 hq3 hr3 (fun _ ha => by rw [hm3]; pm_upd_fast),
    hm3 ▸ partDescTable_upd hdt2 (by pm_omega) (Or.inl (by pm_omega)),
    by rw [hm3, Function.update_self],
    by rw [hm3]; pm_upd_fast; simpa only [Nat.sub_zero] using h11_2,
    by csym_reg hr3 [hhp2, h13_2], by csym_reg hr3 []⟩

@[expose] def outerPassAcc (bs : List (BitVec 8)) (ikPos bkPos kyberPos : Nat)
    (ikAPk ekAPk kemCt : List UInt8) (initAcc : Nat) : Nat → Nat
  | 0 => initAcc
  | 1 => cmpPrefixAcc bs ikPos ikAPk 32 initAcc
  | 2 => cmpPrefixAcc bs bkPos ekAPk 32 (cmpPrefixAcc bs ikPos ikAPk 32 initAcc)
  | _ => cmpPrefixAcc bs kyberPos kemCt 1568
      (cmpPrefixAcc bs bkPos ekAPk 32 (cmpPrefixAcc bs ikPos ikAPk 32 initAcc))

@[expose] def outerT : Nat → Nat | 0 => 25 + 69 * 1568 | _ => 25 + 69 * 32

private theorem cmpOuterLoop_detTB (oO : Nat) (hb : BlockAt p oO (cmpOuterLoop oO)) (K : PartPreCtx w) :
    PDet oO 96
      (fun c => K.base c ∧ K.desc c.data.mem ∧ c.data.mem (K.hp + 11) = K.initAcc ∧
        c.data.mem (K.hp + 13) = 0 ∧ c.data.regs u1 = 0 ∧ c.data.regs u2 = 9)
      (fun _ c' => K.base c' ∧ K.desc c'.data.mem ∧
        c'.data.mem (K.hp + 11) = outerPassAcc K.bs K.ikPos K.bkPos K.kyberPos K.ikAPk K.ekAPk K.kemCt K.initAcc 3)
      112690 (K.hp + 23) := by
  have hw16 := K.hw16; have hL := K.hL
  have hbW : BlockAt p oO (whileBlk (.eq u1 u2) (cmpOuterBody (oO + 1)) oO) := hb
  have ⟨hbr, hbB, hj⟩ := blockAt_whileBlk_parts hbW
  let passAcc := outerPassAcc K.bs K.ikPos K.bkPos K.kyberPos K.ikAPk K.ekAPk K.kemCt K.initAcc
  let Inv (k : Nat) (c : RAMCfg numRegs) : Prop :=
    k ≤ 3 ∧ K.base c ∧ K.desc c.data.mem ∧ c.data.mem (K.hp + 11) = passAcc (3 - k) ∧
    c.data.mem (K.hp + 13) = 3 * (3 - k) ∧ c.data.regs u1 = 3 * (3 - k) ∧ c.data.regs u2 = 9
  have hinit : K.initAcc < 2 ^ w :=
    partneredInitAcc_lt K.hw K.bobAcc K.regIdA K.ikAPk K.ekAPk K.spkId K.opkId? K.pqspkId K.kemCt K.m hL.ik.fit hL.ek.fit hL.kem.fit
  have hacc1 := cmpPrefixAcc_lt hw16 K.bs K.ikPos K.ikAPk 32 hinit
  have hacc2 := cmpPrefixAcc_lt hw16 K.bs K.bkPos K.ekAPk 32 hacc1
  have runPass : ∀ {k pos pXs N cur : Nat} {xs : List UInt8} {c : RAMCfg numRegs},
      Inv (k + 1) c → k ≤ 2 → cur = 3 * (2 - k) → pos + N ≤ K.bs.length →
      PBytesAt w K.hbase K.hp pXs K.m0 xs → passAcc (2 - k) < 2 ^ w →
      c.data.mem (K.hp + 14 + cur) = 9 * pos → c.data.mem (K.hp + 14 + cur + 1) = pXs →
      c.data.mem (K.hp + 14 + cur + 2) = 9 * N →
      cmpPrefixAcc K.bs pos xs N (passAcc (2 - k)) = passAcc (3 - k) → 25 + 69 * N ≤ outerT k →
      DetTAt (spec := spec) w M p (oO + 1) 94 c (Inv k) (outerT k) (K.hp + 23) :=
    fun {k pos pXs N cur xs c} ⟨_, hB0, hd, h11, h13, hu1, _⟩ hk hcur hpos hP hacc h14 h15 h16 hnext hT =>
      detTAt_step_detTB_end (cmpSinglePass_detTB (oO + 1) hbB
          ⟨K.hbase, K.fp, K.hp, K.x, pos, pXs, N, passAcc (2 - k), cur, K.pIk, K.pEk, K.pKem, K.q0,
           K.bs, xs, K.m0, K.sf, hw16, K.hfh, hL.fit_bs, hL.blob_bs, hpos, hP.fit, hP.blob, hacc⟩
          (by dsimp only; pm_omega) hP.le hP.hdr)
        ⟨hB0, hd, h13.trans (by dsimp only; pm_omega), h11.trans (by dsimp only; congr 1; pm_omega), h14, h15, h16, hu1.trans (by dsimp only; pm_omega)⟩ le_rfl
        (fun _ ⟨hb', hd', h13', h11', hu1', hu2'⟩ => by
          dsimp only at h13' h11' hu1' hu2'
          exact ⟨by pm_omega, hb', hd', h11'.trans hnext, h13'.trans (by pm_omega), hu1'.trans (by pm_omega), hu2'⟩) rfl rfl hT
  have hLoop := detT_loopInd (spec := spec) (M := M) outerT (.eq u1 u2) Inv
    (by simpa [cmpOuterBody_length] using hbr) (by simpa [cmpOuterBody_length] using hj)
    (fun _ _ _ h => h) (fun _ _ h => by simp [condHolds, h.2.2.2.2.2.1, h.2.2.2.2.2.2])
    (fun _ _ _ h => by have := h.1; simp [condHolds, h.2.2.2.2.2.1, h.2.2.2.2.2.2]; pm_omega)
    (fun k => detTAt_intro fun c hc => by
      have hd := hc.2.2.1
      rcases (by have := hc.1; pm_omega : k = 2 ∨ k = 1 ∨ k = 0) with rfl | rfl | rfl
      · exact runPass hc (by decide) rfl K.hik_le hL.ik hinit
          (by simpa [K.hs3] using hd.2.1) (by simpa [PartPreCtx.pIk] using hd.2.2.1) (by simpa using hd.2.2.2.1) rfl le_rfl
      · exact runPass hc (by decide) rfl K.hbk_le hL.ek hacc1
          (by rw [show K.hp + 14 + 3 = K.hp + 17 by pm_omega, hd.2.2.2.2.1, K.hs2])
          (by rw [show K.hp + 14 + 3 + 1 = K.hp + 18 by pm_omega]; exact hd.2.2.2.2.2.1)
          (by rw [show K.hp + 14 + 3 + 2 = K.hp + 19 by pm_omega]; exact hd.2.2.2.2.2.2.1) rfl le_rfl
      · exact runPass hc (by decide) rfl K.hct_le hL.kem hacc2
          (by rw [show K.hp + 14 + 6 = K.hp + 20 by pm_omega, hd.2.2.2.2.2.2.2.1, K.hs9])
          (by rw [show K.hp + 14 + 6 + 1 = K.hp + 21 by pm_omega]; exact hd.2.2.2.2.2.2.2.2.1)
          (by rw [show K.hp + 14 + 6 + 2 = K.hp + 22 by pm_omega]; exact hd.2.2.2.2.2.2.2.2.2) rfl le_rfl) 3
  exact detTAt_intro fun c hc => detTAt_step_detTB_end hLoop ⟨le_rfl, hc⟩ le_rfl
    (fun _ ⟨_, hb0, hdesc, hm11, _⟩ => ⟨hb0, hdesc, hm11⟩) rfl rfl (by simp [loopT, outerT]; decide)

private theorem partPrekey_detTB (dst oT : Nat) (hb : BlockAt p oT (partPrekey dst oT))
    (K : PartPreCtx w) (hdst : K.fp + dst + 2 ≤ K.hp) (hroot_eq : K.m0 (K.fp + (dst + 1)) = K.root) :
    DetTB (spec := spec) w M p oT 241 (PkPreEnd w K.fp K.hp K.x K.bs.length K.m0 K.q0 K.sf)
      (fun _ c' => WireSelSt w K.fp K.hp K.x (9 * K.innerPos) (9 * K.innerPos + 9 * K.m.inner.length)
        K.finalAcc K.m0 K.q0 c') 112833 (fun _ => K.hp + 23) := by
  have hw16 := K.hw16; have hfh := K.hfh
  det_split hb [partPrekey] => [hb1, hb2, hb3]
  have hf9m : Fits w (K.m.inner.length * 9) := fits_mono K.hL.fit_bs (by have := K.hin_le; pm_omega)
  have hfE : Fits w (9 * K.innerPos + K.m.inner.length * 9) := fits_mono K.hL.fit_bs (by have := K.hin_le; pm_omega)
  refine detTAt_intro fun c hc => ?_
  tb_step (partScalars_detTB dst oT hb1 K hdst hroot_eq) hc => c1 hc1
  tb_step (cmpOuterLoop_detTB (oT + 130) hb2 K) hc1 => c2 ⟨⟨hq2, hfp2, hhp2, hW2, hM2, hB2', hlow2, hsl2⟩, hdt2, hm11⟩
  have hm10 := hdt2.1; have hm4 : c2.data.mem (K.hp + 4) = 9 * K.innerPos := (hsl2 4 (by decide)).trans K.hs4
  have hm5 : c2.data.mem (K.hp + 5) = K.m.inner.length := (hsl2 5 (by decide)).trans K.hslots.2.2.2.2.2.1
  ps_end_ns hb3 [partPrekeyFinish] [hhp2, hm10, hm4, hm5, hm11] => c3 hq3 hr3 hm3
  exact ⟨hq3.trans hq2, (csym_reg_keep hr3 regFp).trans hfp2, (csym_reg_keep hr3 regHp).trans hhp2,
    (csym_reg_keep hr3 xW).trans hW2, (csym_reg_keep hr3 xMask).trans hM2, (csym_reg_keep hr3 xB).trans hB2',
    by csym_reg hr3 [hhp2, hm10], by csym_reg hr3 [hhp2, hm4],
    by csym_reg hr3 [hhp2, hm4, hm5]; pm_omega,
    by csym_reg hr3 [hhp2, hm11, PartPreCtx.finalAcc, PartPreCtx.initAcc, partneredFinalAcc, outerPassAcc],
    fun z hz => by rw [hm3]; exact hlow2 z hz⟩

private theorem partSel_prekey_detTB (dst o : Nat) (hb : BlockAt p o (partSel dst o))
    (K : PartPreCtx w) (hst22 : K.sf.core.st = 22)
    (hdst : K.fp + dst + 2 ≤ K.hp) (hroot_eq : K.m0 (K.fp + (dst + 1)) = K.root) :
    DetTB (spec := spec) w M p o 259 (PkRealizes w K.fp K.hp K.x K.bs.length K.m0 K.q0 K.sf)
      (fun _ c' => WireSelSt w K.fp K.hp K.x (9 * K.innerPos) (9 * K.innerPos + 9 * K.m.inner.length)
        K.finalAcc K.m0 K.q0 c') 112836 (fun _ => K.hp + 23) := by
  have _ : ([.const u2 22] : List (RAMInstr numRegs)).length = 1 := rfl
  have ⟨hbr, _, hj, hbT⟩ := blockAt_iteBlk_parts (hb.right : BlockAt p (o + 1) (iteBlk (.eq xD u2) (partNonPrekey dst) (partPrekey dst (o + 18)) (o + 1)))
  refine detTAt_intro fun c hc => detTAt_straight hb.left ⟨fits_two_pow_le K.hw16 (by decide), trivial⟩ ⟨trivial, trivial⟩
    (detTAt_rawIte_true hbr hj (by simp [condHolds, execs_cons, execs_nil, exec, set_regs, hc.1.2.2.2.2.2.2.2.2.1, hst22])
      (detTAt_step_detTB_end (partPrekey_detTB dst (o + 18) (by simpa [partNonPrekey_length] using hbT) K hdst hroot_eq)
        hc.1 le_rfl (fun _ h => h) (by simp [partNonPrekey_length]) (by simp [partPrekey_length]) (by pm_omega))
      (by simp [partNonPrekey_length, partPrekey_length]) (by pm_omega)) rfl rfl (by pm_omega) (by pm_omega)

private theorem partSel_nonprekey_detTB (dst o : Nat) (hb : BlockAt p o (partSel dst o))
    (fp hp root x N_c q0 : Nat) (bobAcc : Bool) (m0 : Nat → Nat) (sf : PkSt) (hw : 16 ≤ w)
    (hst23 : sf.core.st = 23) (hdst : fp + dst + 2 ≤ hp) (hroot_eq : m0 (fp + (dst + 1)) = root)
    (hroot : root + 2 ≤ hp) (hb_eq : m0 root = if bobAcc then 1 else 0)
    (hx : x + 2 ≤ hp) (hfh : Fits w hp) :
    let flag := ((9 - 9 * N_c) + ((m0 (x + 1) &&& 511) ^^^ 5)) + (1 - if bobAcc then 1 else 0)
    DetTB (spec := spec) w M p o 259 (PkRealizes w fp hp x N_c m0 q0 sf)
      (fun _ c' => WireSelSt w fp hp x 9 (9 * N_c) flag m0 q0 c') 18 (fun _ => hp + 23) := by
  intro flag
  have _ : ([.const u2 22] : List (RAMInstr numRegs)).length = 1 := rfl
  have ⟨hbr, hbE, hj, _⟩ := blockAt_iteBlk_parts (hb.right : BlockAt p (o + 1) (iteBlk (.eq xD u2) (partNonPrekey dst) (partPrekey dst (o + 18)) (o + 1)))
  refine detTAt_intro fun c hc => detTAt_straight hb.left ⟨fits_two_pow_le hw (by decide), trivial⟩ ⟨trivial, trivial⟩
    (detTAt_rawIte_false hbr hj (by simp [condHolds, execs_cons, execs_nil, exec, set_regs, hc.1.2.2.2.2.2.2.2.2.1, hst23])
      (detTAt_step_detTB_end (partNonPrekey_detTB dst (o + 2) hbE fp hp root x N_c q0 bobAcc m0 sf hw
          hdst hroot_eq hroot hb_eq hx hfh)
        hc.1 (by pm_omega) (fun _ h => h) (by simp) (by simp [partNonPrekey_length]) (by pm_omega))
      (by simp [partNonPrekey_length, partPrekey_length]) (by pm_omega)) rfl rfl (by pm_omega) (by pm_omega)

private theorem partSome_post (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (inp : ((atomicPureOps ℓ Pt).dom .partneredInnerBytes).denote) (slice : List (BitVec 8))
    (heval : (atomicPureOps ℓ Pt).eval .partneredInnerBytes inp = some slice)
    {hbase dst fp hp x pos q0 : Nat} {m0 m1 : Nat → Nat} {c' : RAMCfg numRegs}
    (hw : 16 ≤ w) (hdst : fp + dst < hbase) (hhb : hbase ≤ hp)
    (hfit : Fits w (hp + partX inp.2.2.2.length))
    (hBlob : BlobAt w m0 hbase hp x (BitCodec.encode inp.2.2.2))
    (hle : pos + slice.length ≤ inp.2.2.2.length)
    (hslice : (inp.2.2.2.drop pos).take slice.length = slice)
    (hsrc : ∀ i, i < 9 * pos + 9 * slice.length → x + 1 + i / w < hp)
    (hq : c'.queries = q0) (hF : c'.data.regs regFp = fp)
    (hH : c'.data.regs regHp = (hp + 1) + 1 + wordsFor w (9 * slice.length + 1))
    (hm : c'.data.mem = Function.update m1 (fp + dst) hp)
    (hlow1 : ∀ z, z < hp + 1 → m1 z = Function.update m0 hp (hp + 1) z)
    (hhd1 : m1 (hp + 1) = 9 * slice.length + 1)
    (hbits1 : ∀ i, i < 0 + 9 * slice.length →
      sb w m1 ((hp + 1) + 1) i =
        if i < 0 then false else sb w (Function.update m0 hp (hp + 1)) (x + 1) (9 * pos + (i - 0)))
    (hinv1 : m1 ((hp + 1) + 1 + (0 + 9 * slice.length) / w) < 2 ^ ((0 + 9 * slice.length) % w)) :
    PartPost (ℓ := ℓ) (Pt := Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase fp hp dst inp m0 q0 c' := by
  have hw0 : 0 < w := by pm_omega
  have hWl := wordsFor_le_self (w := w) (L := 9 * slice.length + 1) hw0
  have hLb := enc_len slice; have hfit' : Fits w (hp + (40 * inp.2.2.2.length + 120000)) := hfit
  refine ⟨hq, hF, by rw [hH]; pm_omega,
    by rw [hH]; show (hp + 1) + 1 + wordsFor w (9 * slice.length + 1) ≤ hp + (40 * inp.2.2.2.length + 120000); pm_omega,
    fun a ha hne => by rw [hm, Function.update_of_ne hne, hlow1 a (by pm_omega), Function.update_of_ne (by pm_omega)], ?_⟩
  rw [heval]; simp only [Computational.Proofs.WordRAM.Compile.Interface.Repr, sEnc]
  rw [hH, hm, Function.update_self, Function.update_of_ne (by pm_omega), hlow1 hp (by pm_omega), Function.update_self]
  refine ⟨by pm_omega, hhb, by pm_omega, by pm_omega, hLb ▸ fits_mono hfit' (by pm_omega),
    by rw [Function.update_of_ne (by pm_omega), hhd1, hLb], by pm_omega, by rw [hLb], ?_⟩
  rw [unpackWords_eq_iff_sb hw0]; intro i hi; rw [hLb] at hi
  have hsbm : sb w (Function.update m1 (fp + dst) hp) ((hp + 1) + 1) i = sb w m1 ((hp + 1) + 1) i := by
    unfold sb; rw [Function.update_of_ne (by generalize i / w = q; pm_omega)]
  rw [hsbm, show (BitCodec.encode slice)[i]'(hLb.symm ▸ hi) = (BitCodec.encode slice).getD i false by
    simp [List.getD, List.getElem?_eq_getElem (hLb.symm ▸ hi)]]
  by_cases hi9 : i < 9 * slice.length
  · have hb1 := hbits1 i (by pm_omega); beta_reduce at hb1
    rw [hb1, ite_eq_right (Nat.not_lt_zero i), Nat.sub_zero]
    have hsbm1 : sb w (Function.update m0 hp (hp + 1)) (x + 1) (9 * pos + i) = sb w m0 (x + 1) (9 * pos + i) := by
      unfold sb; rw [Function.update_of_ne (Nat.ne_of_lt (hsrc (9 * pos + i) (by pm_omega)))]
    rw [hsbm1, sb_slice_eq hw0 hBlob hle hslice hi9]
  · obtain rfl : i = 9 * slice.length := by pm_omega
    rw [enc_gD_last slice]; unfold sb; rw [Nat.zero_add] at hinv1; exact testBit_false_of_lt_pow hinv1 le_rfl

private theorem partneredInnerFin_detTB (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (inp : ((atomicPureOps ℓ Pt).dom .partneredInnerBytes).denote)
    (hbase dst room oF : Nat) (hroom : 2 ≤ room) (hw : 64 ≤ w)
    (hblk : BlockAt p oF (partneredInnerFin w dst oF)) :
    DetTB (spec := spec) w M p oF 505
      (fun c =>
        (c.data.regs regFp + dst + room ≤ hbase ∧ 0 < hbase ∧
          hbase ≤ c.data.regs regHp ∧ Fits w (c.data.regs regHp + partX inp.2.2.2.length)) ∧
        PartDomLayout w hbase (c.data.regs regHp) (c.data.mem (c.data.regs regFp + (dst + 1)))
          c.data.mem inp.1 inp.2.1 inp.2.2.1.1 inp.2.2.1.2.1 inp.2.2.1.2.2.1 inp.2.2.1.2.2.2.1
          inp.2.2.1.2.2.2.2.1 inp.2.2.1.2.2.2.2.2 inp.2.2.2)
      (fun c c' => PartPost (ℓ := ℓ) (Pt := Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase
        (c.data.regs regFp) (c.data.regs regHp) dst inp c.data.mem c.queries c')
      (partX inp.2.2.2.length) (fun c => c.data.regs regHp + partX inp.2.2.2.length) := by
  obtain ⟨bobAcc, regIdA, ⟨ikAPk, ekAPk, spkId, opkId?, pqspkId, kemCt⟩, bs⟩ := inp
  let hdr : (hdrT (ℓ := ℓ) (Pt := Pt)).denote := (ikAPk, (ekAPk, (spkId, (opkId?, (pqspkId, kemCt)))))
  have hw0 : 0 < w := by pm_omega
  have hw16 : 16 ≤ w := by pm_omega
  det_split hblk [partneredInnerFin] => [hbLd, hbPk, hbSel, hbOut]
  refine detTAt_intro fun c ⟨⟨hdr_rm, _, hbh, hfit⟩, hL⟩ => ?_
  set q0 := c.queries; set fp := c.data.regs regFp; set hp := c.data.regs regHp
  set m0 := c.data.mem; set root := m0 (fp + (dst + 1)); let x := partXC m0 root
  let B := hp + partX bs.length
  dsimp only at hL hfit
  change PartDomLayout w hbase hp root m0 bobAcc regIdA ikAPk ekAPk spkId opkId? pqspkId kemCt bs at hL
  obtain ⟨_, _, hxh⟩ := blob_facts hw0 hL.blob_bs
  have hz_src := Nat.zero_le (9 * bs.length / w); have hd_src := Nat.div_le_self (9 * bs.length) w
  have hfit' : Fits w (hp + (40 * bs.length + 120000)) := hfit
  have hB_ge : hp + (40 * bs.length + 120000) = B := rfl
  refine detTAt_step_detTB (partLdX_detTB dst oF hbLd q0 fp hp root (partX bs.length) m0 hw16 hfit (by pm_omega)
      hL.root_le hL.p1_le hL.p2_le) ⟨rfl, rfl, rfl, rfl, rfl⟩ (by dsimp only [B, partX]; pm_omega)
    (fun c1 hc1 => ?_) rfl (by pm_omega) (by dsimp only [partX]; pm_omega)
  refine detTAt_step_detTB (pkParse_detTB (oF + 11) hbPk hbase fp hp x q0 bs m0 B hw hL.blob_bs
      (fits_mono hfit' (by pm_omega)) hL.fit_bs (by pm_omega))
    hc1 le_rfl (fun c2 hc2 => ?_) (by pm_omega) (by pm_omega) (by dsimp only [partX]; pm_omega)
  let F := 43 + bs.length / 128; let sf := runFrom F bs.length bs (PkSt.init m0 hp)
  change PkRealizes w fp hp x bs.length m0 q0 sf c2 at hc2
  have closeSome : ∀ (slice : List (BitVec 8)) (pos : Nat),
      (atomicPureOps ℓ Pt).eval .partneredInnerBytes (bobAcc, (regIdA, (hdr, bs))) = some slice →
      pos + slice.length ≤ bs.length → (bs.drop pos).take slice.length = slice →
      ∀ c3, WireSelSt w fp hp x (9 * pos) (9 * pos + 9 * slice.length) 0 m0 q0 c3 →
      DetTAt (spec := spec) w M p (oF + 441) 64 c3
        (PartPost (ℓ := ℓ) (Pt := Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase fp hp dst
          (bobAcc, (regIdA, (hdr, bs))) m0 q0) (38 * slice.length + 24) B :=
    fun slice pos hev hle hsl c3 hc3 => by
      have hd_sl := Nat.div_le_self (9 * slice.length) w
      have hsrc : ∀ i, i < 9 * pos + 9 * slice.length → x + 1 + i / w < hp := fun i hi => by
        have := Nat.div_le_div_right (c := w) (show i ≤ 9 * bs.length by pm_omega); pm_omega
      exact detTAt_step_detTB_end (wireInnerOut_some_raw_detTB dst (oF + 441) hbOut fp hp x pos
          slice.length q0 B m0 hw16 (by pm_omega) hsrc (fits_mono hfit' (by pm_omega))
          (fits_mono hfit' (by have := Nat.div_le_div_right (c := w) (show 9 * pos + 9 * slice.length ≤ 9 * bs.length by pm_omega); pm_omega))
          (fits_mono hfit' (by pm_omega)) (fits_mono hfit' (by pm_omega)) (by pm_omega))
        hc3 le_rfl (fun c' ⟨m1, hq, hF, hH, hm, hlow1, hhd1, hbits1, hinv1⟩ =>
          partSome_post ℓ Pt (bobAcc, (regIdA, (hdr, bs))) slice hev hw16 (by pm_omega) hbh hfit
            hL.blob_bs hle hsl hsrc hq hF hH hm hlow1 hhd1 hbits1 hinv1) rfl rfl le_rfl
  have closeNone : ∀ (S E flag : Nat),
      (atomicPureOps ℓ Pt).eval .partneredInnerBytes (bobAcc, (regIdA, (hdr, bs))) = none →
      flag ≠ 0 → ∀ c3, WireSelSt w fp hp x S E flag m0 q0 c3 →
      DetTAt (spec := spec) w M p (oF + 441) 64 c3
        (PartPost (ℓ := ℓ) (Pt := Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase fp hp dst
          (bobAcc, (regIdA, (hdr, bs))) m0 q0) 6 B :=
    fun S E flag hev hnz c3 hc3 =>
      detTAt_step_detTB_end (wireInnerOut_none_raw_detTB dst (oF + 441) hbOut fp hp x S E flag q0 B
          m0 hw16 hnz (by pm_omega) (fits_mono hfit' (by pm_omega)) (by pm_omega))
        hc3 le_rfl (fun c' ⟨hq, hF, hH, hm0, hlow⟩ =>
          ⟨hq, hF, by pm_omega, by pm_omega, hlow, by rw [hev, hm0]; rfl⟩) rfl rfl le_rfl
  cases hdec : e2eDecodePreKeyMsg bs with
  | some m =>
    obtain ⟨hcore, hslots⟩ := runFrom_pk_decode_some (F := F) rfl hdec m0 hp le_rfl
    obtain ⟨bkPos, hs2, hbk_le, hbk_sl⟩ := hslots.2.2.1
    obtain ⟨ikPos, hs3, hik_le, hik_sl⟩ := hslots.2.2.2.1
    obtain ⟨inPos, hs4, hin_le, hin_sl⟩ := hslots.2.2.2.2.1
    obtain ⟨kyPos, hs9, hct_eq, hct_sl⟩ := hslots.2.2.2.2.2.2.2.2.2.1
    have hct_le : kyPos + 1568 ≤ bs.length := le_of_eq hct_eq
    let K : PartPreCtx w := ⟨hbase, fp, hp, root, ikPos, bkPos, inPos, kyPos, q0,
      bobAcc, regIdA, ikAPk, ekAPk, kemCt, spkId, pqspkId, opkId?, bs, m, m0, sf, hw,
      fits_mono hfit' (by pm_omega), hL, hslots, hs3, hik_le, hs2, hbk_le, hs4, hin_le, hs9, hct_le⟩
    refine detTAt_step_detTB (partSel_prekey_detTB (spec := spec) (M := M) dst (oF + 182)
        hbSel K (by show (runFrom F bs.length bs (PkSt.init m0 hp)).core.st = 22; rw [hcore])
        (by dsimp only [K]; pm_omega) rfl)
      hc2 (by dsimp only [K, B, partX]; pm_omega) (fun c3 hc3 => ?_) (by pm_omega) (by pm_omega)
      (by dsimp only [partX]; pm_omega)
    let acc := partneredFinalAcc bs ikPos bkPos kyPos bobAcc regIdA ikAPk ekAPk spkId opkId? pqspkId kemCt m
    have hev_pk := partnered_prekey_eval (ℓ := ℓ) (Pt := Pt) (bobAcc := bobAcc) (regIdA := regIdA) (hdr := hdr)
      hdec hik_le hik_sl hbk_le hbk_sl hct_le hct_sl
    by_cases ha : acc = 0
    · exact detTAt_reidx (closeSome m.inner inPos (by rw [hev_pk]; simp [hdr, acc, ha]) hin_le hin_sl c3 (ha ▸ hc3))
        (by clear * -; pm_omega) (by clear * -; pm_omega) (by dsimp only [partX]; pm_omega)
    · exact detTAt_reidx (closeNone _ _ acc (by rw [hev_pk]; simp [hdr, acc, ha]) ha c3 hc3)
        (by clear * -; pm_omega) (by clear * -; pm_omega) (by dsimp only [partX]; pm_omega)
  | none =>
    refine detTAt_step_detTB (partSel_nonprekey_detTB (spec := spec) (M := M) dst (oF + 182)
        hbSel fp hp root x bs.length q0 bobAcc m0 sf hw16
        (runFrom_pk_decode_none (F := F) rfl hdec m0 hp le_rfl) (by pm_omega) rfl hL.root_le
        hL.b_eq (by pm_omega) (fits_mono hfit' (by pm_omega)))
      hc2 (by dsimp only [B, partX]; pm_omega) (fun c3 hc3 => ?_) (by pm_omega) (by pm_omega)
      (by dsimp only [partX]; pm_omega)
    have hflag_eq : (9 - 9 * bs.length) + ((m0 (x + 1) &&& 511) ^^^ 5) =
        (10 - (BitCodec.encode bs).length) + ((m0 (x + 1) &&& 511) ^^^ 5) := by rw [enc_len]; pm_omega
    let flag := ((9 - 9 * bs.length) + ((m0 (x + 1) &&& 511) ^^^ 5)) + (1 - if bobAcc then 1 else 0)
    by_cases hWh : bobAcc = true ∧ ∃ body, bs = wireWhisper :: body
    · obtain ⟨rfl, body, hbe⟩ := hWh
      have hflag0 : flag = 0 := by
        simp only [flag, ↓reduceIte, Nat.sub_self, Nat.add_zero, hflag_eq]
        exact (whisper_flag_zero_iff hw16 m0 (x + 1) bs hL.blob_bs.2.2.2).mpr ⟨body, hbe⟩
      have hc3' : WireSelSt w fp hp x (9 * 1) (9 * 1 + 9 * body.length) 0 m0 q0 c3 := by
        rw [show ((9 - 9 * bs.length) + ((m0 (x + 1) &&& 511) ^^^ 5)) + (1 - if true then 1 else 0) = 0 from hflag0,
          show 9 * bs.length = 9 * 1 + 9 * body.length by rw [hbe]; simp [List.length_cons]; pm_omega] at hc3
        exact hc3
      exact detTAt_reidx (closeSome body 1
          (by subst hbe; exact partnered_nonprekey_eval_some regIdA hdr body hdec)
          (by rw [hbe]; simp [List.length_cons]; pm_omega) (by rw [hbe]; simp) c3 hc3')
        (by clear * -; pm_omega) (by clear * -; pm_omega) (by rw [hbe]; dsimp only [partX]; simp [List.length_cons]; pm_omega)
    · have hflag_nz : flag ≠ 0 := fun hz => by
        dsimp only [flag] at hz; cases bobAcc
        · simp at hz
        · simp only [↓reduceIte, Nat.sub_self, Nat.add_zero, hflag_eq] at hz
          exact hWh ⟨rfl, (whisper_flag_zero_iff hw16 m0 (x + 1) bs hL.blob_bs.2.2.2).mp hz⟩
      exact detTAt_reidx (closeNone _ _ flag (partnered_nonprekey_eval_none bobAcc regIdA hdr bs hdec hWh) hflag_nz c3 hc3)
        (by clear * -; pm_omega) (by clear * -; pm_omega) (by dsimp only [partX]; pm_omega)

end Det

/-! ## 4. Wide-field accounting (`wideSum_partneredInnerFin ≤ 1000`) -/

section Wide

private theorem wideSum_partSel_le {N dst o : Nat} (hN : 15 ≤ N) (hd : dst ≤ N) (ho : o + 259 ≤ N) :
    wideSum N (partSel dst o) ≤ 210 := by widesum_auto

private theorem wideSum_partneredInnerFin {N w dst oF : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (hd : dst ≤ N) (ho : oF + 505 ≤ N) : wideSum N (partneredInnerFin w dst oF) ≤ 1000 := by
  widesum_auto [wideSum_pkParse, wideSum_partSel_le, sp_wireInnerOut]

end Wide

/-! ## 5. `GenOK`, `OKT`, and `atomicPartneredInnerTbl` -/

section Table

variable (ℓ : Nat) (Pt : Type)

@[expose] def codePartneredInner (w : Nat) (ga : Gen) (la : Nat) : Gen :=
  codeUn ga la (fun _ dst oF => partneredInnerFin w dst oF)

private theorem gen_partneredInner [BitCodec Pt] {w B : Nat} {M : RAMMacros}
    {Γ : List (Ty (atomicSig ℓ Pt))} (hw : 64 ≤ w)
    (a : Expr (atomicPureOps ℓ Pt) Γ ((atomicPureOps ℓ Pt).dom AtomicPureOp.partneredInnerBytes))
    (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat)
    (hA : GenOK w M (@sEnc (atomicSig ℓ Pt) _) B ga la ra Xa a) :
    GenOK w M (@sEnc (atomicSig ℓ Pt) _) B (codePartneredInner w ga la) (la + 505) (opReq ra)
      (fun ρ => Xa ρ + partX (a.eval ρ).2.2.2.length)
      (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.partneredInnerBytes a) := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  refine ⟨fun offs dst oP => by simp only [codePartneredInner, codeUn, List.length_append, hlA, partneredInnerFin_length],
    fun ρ => tA ρ + partX (a.eval ρ).2.2.2.length,
    fun ρ => by have := hbA ρ; simp only [Expr.cost, Nat.mul_add]; pm_omega,
    fun p offs dst room oP hroom hblk => ?_⟩
  simp only [opReq] at hroom; simp only [codePartneredInner, codeUn] at hblk
  refine ExprOK.unaryDet (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.partneredInnerBytes a) a
    offs dst room oP la 505 tA (fun ρ => partX (a.eval ρ).2.2.2.length)
    (by pm_omega) (okA p offs (dst + 1) (room - 1) oP (by pm_omega) hblk.left) (fun _ h => h.1)
    fun ρ hb_base {ι} {spec} _ _ => ?_
  obtain ⟨g, hg⟩ := detTB_toDetB (partneredInnerFin_detTB (spec := spec) (w := w) (M := M) (p := p)
    ℓ Pt (a.eval ρ) hb_base dst room (oP + la) (by pm_omega) hw (blk_r la hblk (hlA offs (dst + 1) oP)))
  exact ⟨g, hg.mono' (fun _ ⟨⟨_, _, hb0, hw', hbh, hfit, _⟩, _, hR⟩ =>
      ⟨⟨hw', hb0, hbh, hfit⟩, unpack_partnered_dom hw hR⟩)
    (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩) le_rfl⟩

@[expose] def partneredInnerBytesOp (w : Nat) :
    InlineOp (atomicPureOps ℓ Pt) .partneredInnerBytes where
  code := codePartneredInner w; len := fun la => la + 505
  req := opReq; x := fun v => partX v.2.2.2.length

@[expose] def atomicPartneredInnerTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .partneredInnerBytes => some (partneredInnerBytesOp ℓ Pt w)
  | _ => none

private theorem atomicPartneredInnerTbl_supp (w : Nat) (o : AtomicPureOp)
    (io : InlineOp (atomicPureOps ℓ Pt) o) (h : atomicPartneredInnerTbl ℓ Pt w o = some io) :
    ∃ heq : o = .partneredInnerBytes, heq ▸ io = partneredInnerBytesOp ℓ Pt w := by
  cases o with | partneredInnerBytes => cases h; exact ⟨rfl, rfl⟩ | _ => cases h

theorem atomicPartneredInnerTbl_OK [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    (atomicPartneredInnerTbl ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B :=
  singleTbl_OK (atomicPartneredInnerTbl_supp ℓ Pt w)
    fun _ _ a ga la ra Xa hA => gen_partneredInner ℓ Pt hw a ga la ra Xa hA

theorem atomicPartneredInnerTbl_covers_partneredInnerBytes (w : Nat) :
    (atomicPartneredInnerTbl ℓ Pt w).Covers AtomicPureOp.partneredInnerBytes := Option.some_ne_none _

theorem atomicPartneredInnerTbl_bnd (w : Nat) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat)
    (hs : ∀ v, (atomicPureOps ℓ Pt).ioW .partneredInnerBytes v ≤ s .partneredInnerBytes v) :
    TblBnd (atomicPartneredInnerTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 505 N (fun _ => 1000) :=
  singleTbl_bnd (atomicPartneredInnerTbl_supp ℓ Pt w)
    (fun ⟨bobAcc, regIdA, hdr, bs⟩ => by
      have hs' := hs (bobAcc, regIdA, hdr, bs)
      have hdom : bs.length / 32 + 1 ≤
          ((atomicPureOps ℓ Pt).dom .partneredInnerBytes).io (bobAcc, regIdA, hdr, bs) := by
        show bs.length / 32 + 1 ≤ 1 + 1 + (1 + 1 + (1 + (hdrT (ℓ := ℓ) (Pt := Pt)).io hdr + ((bs.length + 31) / 32 + 1)))
        pm_omega
      have hio : bs.length / 32 + 1 ≤ (atomicPureOps ℓ Pt).ioW .partneredInnerBytes (bobAcc, regIdA, hdr, bs) :=
        le_trans hdom (Nat.le_add_right _ _)
      have hcost : (atomicPureOps ℓ Pt).cost .partneredInnerBytes = 128 := rfl
      show partX bs.length ≤ 1377 * (atomicPureOps ℓ Pt).cost .partneredInnerBytes + 1377 * s .partneredInnerBytes (bobAcc, regIdA, hdr, bs)
      unfold partX; rw [hcost]; pm_omega)
    (fun ra => by show max 2 (ra + 1) ≤ ra + 7; pm_omega) (fun _ => le_rfl)
    (fun ga la ra La hA => by
      rw [Nat.add_comm]
      exact genW_un (rf := 2) hA
        (fun _ dst oF hd ho => ⟨partneredInnerFin_length w dst oF, wideSum_partneredInnerFin hN hwN (by pm_omega) ho⟩) le_rfl)

theorem atomicPartneredInnerTbl_OKT [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (atomicPartneredInnerTbl ℓ Pt w) := by
  intro o io h; obtain ⟨rfl, rfl⟩ := atomicPartneredInnerTbl_supp ℓ Pt w o io h
  refine InlineOp.OKT.of_OK (atomicPartneredInnerTbl_OK ℓ Pt w B hw .partneredInnerBytes _ rfl) ?_
  intro M Γ a ga la ra Xa hA
  refine genTouched_un (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.partneredInnerBytes a) a
    (fun _ dst oF => partneredInnerFin w dst oF) 505 (fun ρ => partX (a.eval ρ).2.2.2.length) hA le_rfl
    (fun _ => by simp only [Expr.cost, partneredInnerBytesOp, Nat.mul_add]; pm_omega) (fun _ h => h.1) ?_
  intro p _ dst room oP hrf hblk ρ hb ι spec _ _ T c c' hpc ⟨⟨_, _, hb0, hdr, hbh, hfit, _⟩, _, hR⟩ hc'
  exact detTB_toBlockExitsTouched (partneredInnerFin_detTB (spec := spec) ℓ Pt (a.eval ρ) hb dst room (oP + la) hrf hw hblk)
    T c c' hpc ⟨⟨hdr, hb0, hbh, hfit⟩, unpack_partnered_dom hw hR⟩ hc'

end Table

end Computational.Proofs.WordRAM.Compile.InlinePartneredInner
