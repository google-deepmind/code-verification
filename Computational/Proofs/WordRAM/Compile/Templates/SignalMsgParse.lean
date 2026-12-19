/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.BytesOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.LoopV  -- proof-setup: allow-public-import
meta import Computational.Proofs.WordRAM.Compile.AutoCodec.Tactic
meta import Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble
meta import Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline
import Computational.Proofs.WordRAM.Compile.AutoCodec.Micro
import Computational.Proofs.WordRAM.Compile.AutoCodec.Ite
import Computational.Proofs.WordRAM.Compile.AutoCodec.Tactic
import Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec
meta import Lean

/-!
# Macro-free `SignalMessage` `prost` Wire Parser (`SignalMsgParse`, lane L1d), Pure & RAM Core

Untrusted. Tail-recursive byte-cursor + 100-depth group-tag stack state machine `smStep` / `smRun`
equivalent to `SignalMessage.tryFrom protoSignalCodec` (`LibsignalSignalMessage.lean:185–422`),
together with its potential-bounded step budget and macro-free Word-RAM parser block.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.SignalMsgParse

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


open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond Fits)
open _root_.CryptoGames.LibsignalSession (PublicKey djbType ProtoSignalMessage SignalMessage
  SignalMessageProtoCodec currentVersion preKyberVersion macLength)
open _root_.CryptoVerification.LibsignalProtoCodec (WireType decodeVarintAux decodeVarint decodeKey
  skipBytes skipScalar skipField skipGroup recursionLimit mergeBytes mergeUint32 mergeField
  decodeLoop emptyProtoSignalMessage decode protoSignalCodec)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (and_two_pow_sub_one shift_one_lt
  shift_mask_full shift_mask_full_lt)
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (sb divmod_of_eq
  testBit_false_of_lt_pow)
open Computational.Proofs.WordRAM.Compile.Templates.BlobCopy (fl fl_drop)
open Computational.Proofs.WordRAM.Compile.Templates.BytesOps (enc_gD_fl sb_blob_fl cons_lit
  gD_drop blob_facts)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (iteCode iteCode_length
  DetTB DetTAt detTAt_intro detTAt_done detTAt_mono detTAt_reidx detTAt_seq detTAt_const
  detTAt_ite_true1 detTAt_ite_false detTAt_loop_done detTAt_loop_step symExecC csym_reg_keep
  detTAt_csym detTAt_csym_end detTAt_csym_ns detTAt_csym_ns_end sTB sTBe)
open Computational.Proofs.WordRAM.Compile.AutoCodec.Micro (loopParts fits64)

/-! ## 1. Fuel-irrelevance and slice lemmas for `LibsignalProtoCodec` -/

section CodecFacts

theorem decodeVarintAux_length_lt :
    ∀ (i : Nat) (acc : BitVec 64) (bs : List (BitVec 8)) (v : BitVec 64) (rest : List (BitVec 8)),
      decodeVarintAux i acc bs = some (v, rest) → rest.length < bs.length
  | _, _, [], _, _, h => by simp [decodeVarintAux] at h
  | i, acc, b :: tl, v, rest, h => by
    simp only [decodeVarintAux] at h; split_ifs at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; simp
    · exact Nat.lt_succ_of_lt (decodeVarintAux_length_lt (i + 1) _ tl v rest h)

theorem decodeVarint_length_lt {bs : List (BitVec 8)} {v : BitVec 64} {rest : List (BitVec 8)} (h : decodeVarint bs = some (v, rest)) : rest.length < bs.length :=
  decodeVarintAux_length_lt 0 0 bs v rest h

theorem decodeKey_length_lt {bs : List (BitVec 8)} {kw : Nat × WireType} {rest : List (BitVec 8)} (h : decodeKey bs = some (kw, rest)) : rest.length < bs.length := by
  unfold decodeKey at h; rcases hdv : decodeVarint bs with _ | ⟨key, rest0⟩
  · simp [hdv] at h
  · rw [hdv] at h; dsimp only at h
    by_cases h1 : 2 ^ 32 ≤ key.toNat
    · rw [ite_eq_left h1] at h; cases h
    · rw [ite_eq_right h1] at h; rcases hwt : WireType.ofNat? (key.toNat % 8) with _ | wt
      · simp [hwt] at h
      · rw [hwt] at h; dsimp only at h; split_ifs at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact decodeVarint_length_lt hdv

theorem skipBytes_length_le {n : Nat} {bs rest : List (BitVec 8)} (h : skipBytes n bs = some rest) : rest.length ≤ bs.length := by
  unfold skipBytes at h; split_ifs at h; simp only [Option.some.injEq] at h; subst h; simp

theorem skipScalar_length_le {wt : WireType} {bs rest : List (BitVec 8)} (h : skipScalar wt bs = some rest) : rest.length ≤ bs.length := by
  cases wt with
  | varint => simp only [skipScalar] at h; rcases hdv : decodeVarint bs with _ | ⟨v, r⟩ <;> simp [hdv] at h; subst h; exact Nat.le_of_lt (decodeVarint_length_lt hdv)
  | sixtyFourBit | thirtyTwoBit => simp only [skipScalar] at h; exact skipBytes_length_le h
  | lengthDelimited => simp only [skipScalar] at h; rcases hdv : decodeVarint bs with _ | ⟨len, r⟩ <;> simp [hdv] at h; exact le_trans (skipBytes_length_le h) (Nat.le_of_lt (decodeVarint_length_lt hdv))
  | startGroup | endGroup => simp [skipScalar] at h

theorem skip_fuel_irrel :
    ∀ (n : Nat),
      (∀ (bs : List (BitVec 8)), bs.length ≤ n → ∀ (d tag f1 f2 : Nat), 2 * bs.length + 1 ≤ f1 → 2 * bs.length + 1 ≤ f2 →
        skipGroup f1 d tag bs = skipGroup f2 d tag bs ∧ (∀ rest, skipGroup f1 d tag bs = some rest → rest.length ≤ bs.length)) ∧
      (∀ (bs : List (BitVec 8)), bs.length ≤ n → ∀ (d tag : Nat) (wt : WireType) (f1 f2 : Nat), 2 * bs.length + 2 ≤ f1 → 2 * bs.length + 2 ≤ f2 →
        skipField f1 d tag wt bs = skipField f2 d tag wt bs ∧ (∀ rest, skipField f1 d tag wt bs = some rest → rest.length ≤ bs.length)) := by
  have mkF : ∀ {n} (hg : ∀ (bs : List (BitVec 8)), bs.length ≤ n → ∀ d tag f1 f2, 2 * bs.length + 1 ≤ f1 → 2 * bs.length + 1 ≤ f2 →
      skipGroup f1 d tag bs = skipGroup f2 d tag bs ∧ (∀ rest, skipGroup f1 d tag bs = some rest → rest.length ≤ bs.length)),
      ∀ (bs : List (BitVec 8)), bs.length ≤ n → ∀ d tag wt f1 f2, 2 * bs.length + 2 ≤ f1 → 2 * bs.length + 2 ≤ f2 →
        skipField f1 d tag wt bs = skipField f2 d tag wt bs ∧ (∀ rest, skipField f1 d tag wt bs = some rest → rest.length ≤ bs.length) := by
    intro n hg bs hbs d tag wt f1 f2 hf1 hf2
    obtain ⟨f1', rfl⟩ : ∃ k, f1 = k + 1 := ⟨f1 - 1, by pm_omega⟩; obtain ⟨f2', rfl⟩ : ∃ k, f2 = k + 1 := ⟨f2 - 1, by pm_omega⟩
    simp only [skipField]; split_ifs
    · simp
    · cases wt with
      | endGroup => simp
      | startGroup => exact hg bs hbs d tag f1' f2' (by pm_omega) (by pm_omega)
      | _ => exact ⟨rfl, fun _ hr => skipScalar_length_le hr⟩
  intro n; induction n with
  | zero =>
    have hg : ∀ (bs : List (BitVec 8)), bs.length ≤ 0 → ∀ d tag f1 f2, 2 * bs.length + 1 ≤ f1 → 2 * bs.length + 1 ≤ f2 →
        skipGroup f1 d tag bs = skipGroup f2 d tag bs ∧ (∀ rest, skipGroup f1 d tag bs = some rest → rest.length ≤ bs.length) := by
      intro bs hbs d tag f1 f2 hf1 hf2; obtain rfl : bs = [] := List.eq_nil_of_length_eq_zero (by pm_omega)
      obtain ⟨f1', rfl⟩ : ∃ k, f1 = k + 1 := ⟨f1 - 1, by pm_omega⟩; obtain ⟨f2', rfl⟩ : ∃ k, f2 = k + 1 := ⟨f2 - 1, by pm_omega⟩
      simp [skipGroup, decodeKey, decodeVarint, decodeVarintAux]
    exact ⟨hg, mkF hg⟩
  | succ n ih =>
    obtain ⟨ihG, ihF⟩ := ih
    have hg : ∀ (bs : List (BitVec 8)), bs.length ≤ n + 1 → ∀ d tag f1 f2, 2 * bs.length + 1 ≤ f1 → 2 * bs.length + 1 ≤ f2 →
        skipGroup f1 d tag bs = skipGroup f2 d tag bs ∧ (∀ rest, skipGroup f1 d tag bs = some rest → rest.length ≤ bs.length) := by
      intro bs hbs d tag f1 f2 hf1 hf2
      obtain ⟨f1', rfl⟩ : ∃ k, f1 = k + 1 := ⟨f1 - 1, by pm_omega⟩; obtain ⟨f2', rfl⟩ : ∃ k, f2 = k + 1 := ⟨f2 - 1, by pm_omega⟩
      simp only [skipGroup]; cases hdk : decodeKey bs with
      | none => simp
      | some p =>
        rcases p with ⟨⟨itag, iwt⟩, rest⟩; have hr := decodeKey_length_lt hdk
        cases iwt with
        | endGroup => dsimp only; refine ⟨rfl, fun r h => ?_⟩; split_ifs at h; simp only [Option.some.injEq] at h; subst h; pm_omega
        | _ =>
          dsimp only; obtain ⟨hfeq, hfle⟩ := ihF rest (by pm_omega) (d - 1) itag _ f1' f2' (by pm_omega) (by pm_omega); rw [← hfeq]
          cases hsf : skipField f1' (d - 1) itag _ rest with
          | none => simp
          | some rest' => dsimp only; have hr' := hfle rest' hsf; obtain ⟨hgeq, hgle⟩ := ihG rest' (by pm_omega) d tag f1' f2' (by pm_omega) (by pm_omega); exact ⟨hgeq, fun r h => le_trans (hgle r h) (by pm_omega)⟩
    exact ⟨hg, mkF hg⟩

@[expose] def skipFieldC (d tag : Nat) (wt : WireType) (bs : List (BitVec 8)) : Option (List (BitVec 8)) := skipField (2 * bs.length + 2) d tag wt bs
@[expose] def skipGroupC (d tag : Nat) (bs : List (BitVec 8)) : Option (List (BitVec 8)) := skipGroup (2 * bs.length + 1) d tag bs
theorem skipField_eq_C {f d tag : Nat} {wt : WireType} {bs : List (BitVec 8)} (hf : 2 * bs.length + 2 ≤ f) : skipField f d tag wt bs = skipFieldC d tag wt bs := ((skip_fuel_irrel bs.length).2 bs le_rfl d tag wt f _ hf le_rfl).1
theorem skipGroup_eq_C {f d tag : Nat} {bs : List (BitVec 8)} (hf : 2 * bs.length + 1 ≤ f) : skipGroup f d tag bs = skipGroupC d tag bs := ((skip_fuel_irrel bs.length).1 bs le_rfl d tag f _ hf le_rfl).1
theorem skipFieldC_length_le {d tag : Nat} {wt : WireType} {bs rest : List (BitVec 8)} (h : skipFieldC d tag wt bs = some rest) : rest.length ≤ bs.length := ((skip_fuel_irrel bs.length).2 bs le_rfl d tag wt _ _ le_rfl le_rfl).2 rest h

theorem skipFieldC_eq (d tag : Nat) (wt : WireType) (bs : List (BitVec 8)) :
    skipFieldC d tag wt bs = if d = 0 then none else match wt with | .endGroup => none | .startGroup => skipGroupC d tag bs | wt => skipScalar wt bs := by
  unfold skipFieldC skipGroupC; rw [show 2 * bs.length + 2 = (2 * bs.length + 1) + 1 by pm_omega]; cases d <;> cases wt <;> rfl

theorem skipGroupC_eq (d tag : Nat) (bs : List (BitVec 8)) :
    skipGroupC d tag bs = match decodeKey bs with
      | none => none | some ((itag, .endGroup), rest) => if itag = tag then some rest else none
      | some ((itag, iwt), rest) => match skipFieldC (d - 1) itag iwt rest with | none => none | some rest' => skipGroupC d tag rest' := by
  unfold skipGroupC; rw [show 2 * bs.length + 1 = (2 * bs.length) + 1 by pm_omega, skipGroup]
  cases hdk : decodeKey bs with
  | none => rfl
  | some p =>
    rcases p with ⟨⟨itag, iwt⟩, rest⟩; have hr := decodeKey_length_lt hdk
    cases iwt with
    | endGroup => rfl
    | _ => dsimp only; rw [skipField_eq_C (by pm_omega)]; cases hsf : skipFieldC (d - 1) itag _ rest with | none => rfl | some rest' => dsimp only; have := skipFieldC_length_le hsf; exact skipGroup_eq_C (by pm_omega)

theorem mergeField_length_le {m m' : ProtoSignalMessage} {tag : Nat} {wt : WireType} {bs rest : List (BitVec 8)} (h : mergeField m tag wt bs = some (m', rest)) : rest.length ≤ bs.length := by
  have hmb : ∀ r, mergeBytes wt bs = some r → r.2.length ≤ bs.length := fun r hm => by
    unfold mergeBytes at hm; split_ifs at hm; rcases hdv : decodeVarint bs with _ | ⟨len, rest0⟩ <;> simp [hdv] at hm; rcases hm with ⟨_, _, rfl⟩; have := decodeVarint_length_lt hdv; simp; pm_omega
  have hmu : ∀ r, mergeUint32 wt bs = some r → r.2.length ≤ bs.length := fun r hm => by
    unfold mergeUint32 at hm; split_ifs at hm; rcases hdv : decodeVarint bs with _ | ⟨v, rest0⟩ <;> simp [hdv] at hm; rcases hm with ⟨_, rfl⟩; exact Nat.le_of_lt (decodeVarint_length_lt hdv)
  unfold mergeField at h
  match tag with
  | 1 | 4 | 5 | 6 => rcases hm : mergeBytes wt bs with _ | ⟨v, r⟩ <;> simp [hm] at h; rcases h with ⟨_, rfl⟩; exact hmb _ hm
  | 2 | 3 => rcases hm : mergeUint32 wt bs with _ | ⟨v, r⟩ <;> simp [hm] at h; rcases h with ⟨_, rfl⟩; exact hmu _ hm
  | 0 | _ + 7 => simp only [Option.map_eq_some_iff] at h; obtain ⟨r, hsf, _, rfl⟩ := h; exact skipFieldC_length_le hsf

theorem decodeLoop_fuel_irrel :
    ∀ (n : Nat) (bs : List (BitVec 8)), bs.length ≤ n → ∀ (m : ProtoSignalMessage) (f1 f2 : Nat), bs.length ≤ f1 → bs.length ≤ f2 → decodeLoop f1 m bs = decodeLoop f2 m bs
  | 0, bs, hbs, _, f1, f2, _, _ => by obtain rfl : bs = [] := List.eq_nil_of_length_eq_zero (by pm_omega); cases f1 <;> cases f2 <;> rfl
  | _ + 1, [], _, _, f1, f2, _, _ => by cases f1 <;> cases f2 <;> rfl
  | n + 1, b :: tl, hbs, m, f1, f2, hf1, hf2 => by
    obtain ⟨f1', rfl⟩ : ∃ k, f1 = k + 1 := ⟨f1 - 1, by simp at hf1; pm_omega⟩; obtain ⟨f2', rfl⟩ : ∃ k, f2 = k + 1 := ⟨f2 - 1, by simp at hf2; pm_omega⟩
    simp only [decodeLoop]; cases hdk : decodeKey (b :: tl) with
    | none => rfl
    | some p =>
      rcases p with ⟨⟨tag, wt⟩, rest⟩; dsimp only; have hr := decodeKey_length_lt hdk
      cases hmf : mergeField m tag wt rest with
      | none => rfl
      | some p' => rcases p' with ⟨m', rest'⟩; dsimp only; have hr' := mergeField_length_le hmf; exact decodeLoop_fuel_irrel n rest' (by simp at hbs hr; pm_omega) m' f1' f2' (by simp at hf1 hr; pm_omega) (by simp at hf2 hr; pm_omega)

@[expose] def decodeLoopC (m : ProtoSignalMessage) (bs : List (BitVec 8)) : Option ProtoSignalMessage := decodeLoop bs.length m bs
theorem decodeLoopC_nil (m : ProtoSignalMessage) : decodeLoopC m [] = some m := rfl

theorem decodeLoopC_cons (m : ProtoSignalMessage) (b : BitVec 8) (tl : List (BitVec 8)) :
    decodeLoopC m (b :: tl) = match decodeKey (b :: tl) with
      | none => none | some ((tag, wt), rest) => match mergeField m tag wt rest with | none => none | some (m', rest') => decodeLoopC m' rest' := by
  unfold decodeLoopC; simp only [List.length_cons, decodeLoop]; cases hdk : decodeKey (b :: tl) with
  | none => rfl
  | some p =>
    rcases p with ⟨⟨tag, wt⟩, rest⟩; dsimp only; have hr := decodeKey_length_lt hdk
    cases hmf : mergeField m tag wt rest with
    | none => rfl
    | some p' => rcases p' with ⟨m', rest'⟩; dsimp only; have hr' := mergeField_length_le hmf; exact decodeLoop_fuel_irrel tl.length rest' (by simp at hr; pm_omega) m' tl.length rest'.length (by simp at hr; pm_omega) le_rfl

end CodecFacts

/-! ## 2. Tail-recursive byte-cursor state machine `smStep` / `smRun` -/

structure SmState where
  (pos depth mode acc shift err : Nat)
  stk : List Nat
  (rkOk rkPos rkLen ctOk ctPos ctLen pqPos pqLen addrOk addrPos addrLen ctrOk ctrVal prevVal : Nat)

@[expose] def smInit : SmState :=
  { pos := 1, depth := 0, mode := 0, acc := 0, shift := 0, err := 0, stk := [],
    rkOk := 0, rkPos := 1, rkLen := 0, ctOk := 0, ctPos := 1, ctLen := 0,
    pqPos := 1, pqLen := 0, addrOk := 0, addrPos := 1, addrLen := 0, ctrOk := 0, ctrVal := 0, prevVal := 0 }

@[expose] def smFail (endPos : Nat) (s : SmState) : SmState :=
  { s with pos := endPos, acc := 0, shift := 0, mode := 0, err := 1 }

@[expose] def smFinishVal (endPos p1 val : Nat) (s : SmState) : SmState :=
  let s0 := { s with pos := p1, acc := 0, shift := 0, mode := 0 }
  if s.mode < 4 then
    if s.mode = 1 then s0 else if s.mode = 2 then { s0 with ctrOk := 1, ctrVal := val % 2 ^ 32 } else { s0 with prevVal := val % 2 ^ 32 }
  else if endPos - p1 < val then smFail endPos s0
  else
    let s1 := { s0 with pos := p1 + val }
    if s.mode = 4 then s1 else if s.mode = 5 then { s1 with rkOk := 1, rkPos := p1, rkLen := val }
    else if s.mode = 6 then { s1 with ctOk := 1, ctPos := p1, ctLen := val }
    else if s.mode = 7 then { s1 with pqPos := p1, pqLen := val } else { s1 with addrOk := 1, addrPos := p1, addrLen := val }

@[expose] def smSkipNonEnd (endPos p1 tag wt : Nat) (s0 : SmState) : SmState :=
  if wt = 0 then { s0 with mode := 1 } else if wt = 2 then { s0 with mode := 4 }
  else if wt = 3 then { s0 with depth := s0.depth + 1, stk := tag :: s0.stk }
  else if wt = 5 then if endPos - p1 < 4 then smFail endPos s0 else { s0 with pos := p1 + 4 }
  else if endPos - p1 < 8 then smFail endPos s0 else { s0 with pos := p1 + 8 }

@[expose] def smFinishKey (endPos p1 key : Nat) (s : SmState) : SmState :=
  let s0 := { s with pos := p1, acc := 0, shift := 0, mode := 0 }
  if key < 8 then smFail endPos s0 else if 0 < (key >>> 32) then smFail endPos s0
  else
    let wt := key &&& 7; let tag := key >>> 3
    if 5 < wt then smFail endPos s0
    else if s0.depth = 0 then
      if 6 < tag then if wt = 4 then smFail endPos s0 else smSkipNonEnd endPos p1 tag wt s0
      else if tag = 2 ∨ tag = 3 then if wt = 0 then { s0 with mode := tag } else smFail endPos s0
      else if wt = 2 then { s0 with mode := tag + 2 + 2 * (2 - tag) } else smFail endPos s0
    else if wt = 4 then if tag = s0.stk.headD 0 then { s0 with depth := s0.depth - 1, stk := s0.stk.tail } else smFail endPos s0
    else if s0.depth = 100 then smFail endPos s0 else smSkipNonEnd endPos p1 tag wt s0

@[expose] def smStep (body : List (BitVec 8)) (endPos : Nat) (s : SmState) : SmState :=
  let b := (body.getD s.pos 0#8).toNat; let p1 := s.pos + 1
  if b < 128 then
    if s.shift = 0 then if s.mode = 0 then smFinishKey endPos p1 b s else smFinishVal endPos p1 b s
    else if s.shift = 63 ∧ 1 < b then smFail endPos s
    else let val := s.acc ||| (b <<< s.shift); if s.mode = 0 then smFinishKey endPos p1 val s else smFinishVal endPos p1 val s
  else if s.shift = 63 then smFail endPos s
  else { s with pos := p1, acc := s.acc ||| ((b &&& 127) <<< s.shift), shift := s.shift + 7 }

private theorem smFinishVal_pos {endPos p1 val : Nat} {s : SmState} (h1 : s.pos < p1) (h2 : p1 ≤ endPos) :
    s.pos < (smFinishVal endPos p1 val s).pos ∧ (smFinishVal endPos p1 val s).pos ≤ endPos := by
  unfold smFinishVal smFail; dsimp only; split_ifs <;> dsimp only <;> pm_omega

private theorem smSkipNonEnd_pos {endPos p1 tag wt : Nat} {s0 : SmState} (h1 : s0.pos = p1) (h2 : p1 ≤ endPos) :
    p1 ≤ (smSkipNonEnd endPos p1 tag wt s0).pos ∧ (smSkipNonEnd endPos p1 tag wt s0).pos ≤ endPos := by
  unfold smSkipNonEnd smFail; split_ifs <;> dsimp only <;> pm_omega

private theorem smFinishKey_pos {endPos p1 key : Nat} {s : SmState} (h1 : s.pos < p1) (h2 : p1 ≤ endPos) :
    s.pos < (smFinishKey endPos p1 key s).pos ∧ (smFinishKey endPos p1 key s).pos ≤ endPos := by
  unfold smFinishKey smFail; dsimp only
  split_ifs <;> first
    | (dsimp only; pm_omega)
    | (have := smSkipNonEnd_pos (endPos := endPos) (p1 := p1) (tag := key >>> 3) (wt := key &&& 7) (s0 := { s with pos := p1, acc := 0, shift := 0, mode := 0 }) rfl h2; pm_omega)

theorem smStep_pos_bounds (body : List (BitVec 8)) {endPos : Nat} {s : SmState} (hpos : s.pos < endPos) :
    s.pos < (smStep body endPos s).pos ∧ (smStep body endPos s).pos ≤ endPos := by
  dsimp only [smStep]
  split_ifs <;> first | exact smFinishKey_pos (by pm_omega) (by pm_omega) | exact smFinishVal_pos (by pm_omega) (by pm_omega) | (dsimp only [smFail]; pm_omega)

@[expose] def smRun (body : List (BitVec 8)) (endPos : Nat) (s : SmState) : SmState :=
  if h : s.pos < endPos then
    have _ := (smStep_pos_bounds body h).1; have _ := (smStep_pos_bounds body h).2
    smRun body endPos (smStep body endPos s)
  else s
termination_by endPos - s.pos
decreasing_by omega

theorem smRun_done (body : List (BitVec 8)) {endPos : Nat} {s : SmState} (h : ¬ s.pos < endPos) : smRun body endPos s = s := by rw [smRun]; simp [h]
theorem smRun_step (body : List (BitVec 8)) {endPos : Nat} {s : SmState} (h : s.pos < endPos) :
    smRun body endPos s = smRun body endPos (smStep body endPos s) := by conv_lhs => rw [smRun]; simp [h]

/-! ## 3. Equivalence between `smRun` and `SignalMessage.tryFrom protoSignalCodec` -/

section Equivalence

@[expose] def runWithStack : List Nat → ProtoSignalMessage → List (BitVec 8) → Option ProtoSignalMessage
  | [], m, bs => decodeLoopC m bs
  | g :: stk, m, bs => match skipGroupC (100 - stk.length) g bs with | none => none | some rest => runWithStack stk m rest

@[expose] def dispatchKey (stk : List Nat) (m : ProtoSignalMessage) (tag : Nat) (wt : WireType) (rest : List (BitVec 8)) : Option ProtoSignalMessage :=
  match stk with
  | [] => match mergeField m tag wt rest with | none => none | some (m', rest') => decodeLoopC m' rest'
  | g :: stk' => match wt with
    | .endGroup => if tag = g then runWithStack stk' m rest else none
    | _ => match skipFieldC (99 - stk'.length) tag wt rest with | none => none | some rest' => runWithStack (g :: stk') m rest'

@[expose] def decodeKeyFrom (vi : Nat) (vacc : BitVec 64) (bs : List (BitVec 8)) : Option ((Nat × WireType) × List (BitVec 8)) :=
  match decodeVarintAux vi vacc bs with
  | none => none
  | some (key, rest) =>
    if 2 ^ 32 ≤ key.toNat then none
    else match WireType.ofNat? (key.toNat % 8) with
      | none => none | some wt => let tag := key.toNat / 8; if tag < 1 then none else some ((tag, wt), rest)

@[expose] def dispatchVal (stk : List Nat) (m : ProtoSignalMessage) (mode : Nat) (val : BitVec 64) (rest : List (BitVec 8)) : Option ProtoSignalMessage :=
  match mode with
  | 1 => runWithStack stk m rest
  | 2 => decodeLoopC { m with counter := some (val.setWidth 32) } rest
  | 3 => decodeLoopC { m with previousCounter := some (val.setWidth 32) } rest
  | 4 => match skipBytes val.toNat rest with | none => none | some rest' => runWithStack stk m rest'
  | 5 => if rest.length < val.toNat then none else decodeLoopC { m with ratchetKey := some (rest.take val.toNat) } (rest.drop val.toNat)
  | 6 => if rest.length < val.toNat then none else decodeLoopC { m with ciphertext := some (rest.take val.toNat) } (rest.drop val.toNat)
  | 7 => if rest.length < val.toNat then none else decodeLoopC { m with pqRatchet := some (rest.take val.toNat) } (rest.drop val.toNat)
  | _ => if rest.length < val.toNat then none else decodeLoopC { m with addresses := some (rest.take val.toNat) } (rest.drop val.toNat)

@[expose] def evalSmState (m : ProtoSignalMessage) (s : SmState) (bs : List (BitVec 8)) : Option ProtoSignalMessage :=
  if s.err ≠ 0 then none
  else if s.mode = 0 then
    if s.shift = 0 then runWithStack s.stk m bs
    else match decodeKeyFrom (s.shift / 7) (BitVec.ofNat 64 s.acc) bs with | none => none | some ((tag, wt), rest) => dispatchKey s.stk m tag wt rest
  else match decodeVarintAux (s.shift / 7) (BitVec.ofNat 64 s.acc) bs with | none => none | some (val, rest) => dispatchVal s.stk m s.mode val rest

structure SmInv (body : List (BitVec 8)) (endPos : Nat) (m : ProtoSignalMessage) (s : SmState) : Prop where
  pos_le : 1 ≤ s.pos ∧ s.pos ≤ endPos
  depth_le : s.depth ≤ 100 ∧ s.stk.length = s.depth
  mode_le : s.mode ≤ 8 ∧ (s.mode ≠ 0 → s.mode ≠ 1 → s.mode ≠ 4 → s.depth = 0)
  shift_wf : ∃ vi, vi ≤ 9 ∧ s.shift = 7 * vi ∧ (vi = 0 → s.acc = 0)
  acc_lt : s.acc < 2 ^ 64
  err_le : s.err ≤ 1 ∧ (s.err ≠ 0 → s.pos = endPos)
  rk_rel : m.ratchetKey = (if s.rkOk = 1 then some ((body.drop s.rkPos).take s.rkLen) else none) ∧ s.rkOk ≤ 1 ∧ 1 ≤ s.rkPos ∧ s.rkPos + s.rkLen ≤ endPos
  ct_rel : m.ciphertext = (if s.ctOk = 1 then some ((body.drop s.ctPos).take s.ctLen) else none) ∧ s.ctOk ≤ 1 ∧ 1 ≤ s.ctPos ∧ s.ctPos + s.ctLen ≤ endPos
  pq_rel : m.pqRatchet.getD [] = (body.drop s.pqPos).take s.pqLen ∧ 1 ≤ s.pqPos ∧ s.pqPos + s.pqLen ≤ endPos
  ad_rel : m.addresses = (if s.addrOk = 1 then some ((body.drop s.addrPos).take s.addrLen) else none) ∧ s.addrOk ≤ 1 ∧ 1 ≤ s.addrPos ∧ s.addrPos + s.addrLen ≤ endPos
  ctr_rel : m.counter = (if s.ctrOk = 1 then some (BitVec.ofNat 32 s.ctrVal) else none) ∧ s.ctrOk ≤ 1 ∧ s.ctrVal < 2 ^ 32
  prev_rel : m.previousCounter.getD 0 = BitVec.ofNat 32 s.prevVal ∧ s.prevVal < 2 ^ 32

private theorem bv64_or_chunk {acc b vi : Nat} (hacc : acc < 2 ^ 64)
    (hvi : vi ≤ 9) (hb : vi = 9 → b ≤ 1) :
    (BitVec.ofNat 64 acc ||| (((BitVec.ofNat 8 b &&& (0x7F : BitVec 8)).zeroExtend 64) <<< (7 * vi))) =
      BitVec.ofNat 64 (acc ||| ((b &&& 127) <<< (7 * vi))) ∧
    acc ||| ((b &&& 127) <<< (7 * vi)) < 2 ^ 64 := by
  have hsh_lt : (b &&& 127) <<< (7 * vi) < 2 ^ 64 := by
    rw [Nat.shiftLeft_eq]
    by_cases h9 : vi = 9
    · subst h9; have hb1 := hb rfl
      have hba : b &&& 127 ≤ 1 := by rcases (show b = 0 ∨ b = 1 by pm_omega) with rfl | rfl <;> decide
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hba) (by norm_num)
    · exact lt_of_le_of_lt
        (Nat.mul_le_mul Nat.and_le_right (Nat.pow_le_pow_right (by norm_num) (by pm_omega : 7 * vi ≤ 56)))
        (by norm_num)
  have hor_lt := Nat.or_lt_two_pow hacc hsh_lt
  refine ⟨BitVec.eq_of_toNat_eq ?_, hor_lt⟩
  have h127 : (0x7F : BitVec 8) = 127#8 := rfl
  have hmod8 : (b % 2 ^ 8) &&& 127 = b &&& 127 := by
    rw [show (127 : Nat) = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.and_two_pow_sub_one_eq_mod, ← Nat.mod_mod_of_dvd b (show 2 ^ 7 ∣ 2 ^ 8 by decide)]
  rw [h127, BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hacc, BitVec.toNat_shiftLeft,
    BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  change (acc ||| ((((b % 256) &&& 127) % 2 ^ 64) <<< (7 * vi)) % 2 ^ 64) =
    (acc ||| ((b &&& 127) <<< (7 * vi))) % 2 ^ 64
  have hlt127 : b &&& 127 < 2 ^ 64 := by
    have := Nat.and_le_right (n := b) (m := 127); pm_omega
  rw [show (256 : Nat) = 2 ^ 8 from rfl, hmod8, Nat.mod_eq_of_lt hlt127,
    Nat.mod_eq_of_lt hsh_lt, Nat.mod_eq_of_lt hor_lt]

private theorem slice_cons {body : List (BitVec 8)} {endPos pos : Nat} (hend : endPos ≤ body.length) (hpos : pos < endPos) :
    (body.take endPos).drop pos = body.getD pos 0#8 :: (body.take endPos).drop (pos + 1) := by
  rw [List.drop_eq_getElem_cons (by rw [List.length_take]; pm_omega : pos < (body.take endPos).length)]
  congr 1; rw [List.getElem_take, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by pm_omega), Option.getD_some]

private theorem slice_length {body : List (BitVec 8)} {endPos p1 : Nat} (hend : endPos ≤ body.length) (_hp1 : p1 ≤ endPos) :
    ((body.take endPos).drop p1).length = endPos - p1 := by rw [List.length_drop, List.length_take, Nat.min_eq_left hend]

private theorem slice_take_eq {body : List (BitVec 8)} {endPos p1 len : Nat} (_hend : endPos ≤ body.length) (hle : p1 + len ≤ endPos) :
    ((body.take endPos).drop p1).take len = (body.drop p1).take len := by rw [List.drop_take, List.take_take, Nat.min_eq_left (by pm_omega)]

private theorem runWithStack_start_eq (m : ProtoSignalMessage) (stk : List Nat) (b : BitVec 8) (tl : List (BitVec 8)) (hd : stk.length ≤ 100) :
    runWithStack stk m (b :: tl) = match decodeKeyFrom 0 0#64 (b :: tl) with | none => none | some ((tag, wt), rest) => dispatchKey stk m tag wt rest := by
  change _ = match decodeKey (b :: tl) with | none => none | some ((tag, wt), rest) => dispatchKey stk m tag wt rest
  cases stk with
  | nil => rw [runWithStack, decodeLoopC_cons]; cases decodeKey (b :: tl) <;> rfl
  | cons g stk' =>
    rw [runWithStack, skipGroupC_eq]
    cases hdk : decodeKey (b :: tl) with
    | none => rfl
    | some p =>
      rcases p with ⟨⟨itag, iwt⟩, rest⟩
      have hsub : 100 - stk'.length - 1 = 99 - stk'.length := by simp at hd; pm_omega
      cases iwt with
      | endGroup => dsimp only [dispatchKey]; split_ifs <;> rfl
      | _ => dsimp only [dispatchKey]; rw [hsub]; cases skipFieldC (99 - stk'.length) itag _ rest <;> rfl

private theorem decodeKey_tail_eq (k : BitVec 64) (rest : List (BitVec 8)) (stk : List Nat) (m : ProtoSignalMessage) :
    (match (if 2 ^ 32 ≤ k.toNat then none else match WireType.ofNat? (k.toNat % 8) with | none => none | some wt => let tag := k.toNat / 8; if tag < 1 then none else some ((tag, wt), rest)) with
     | none => none | some ((tag, wt), r) => dispatchKey stk m tag wt r) =
    (if 2 ^ 32 ≤ k.toNat then none else match WireType.ofNat? (k.toNat % 8) with | none => none | some wt => let tag := k.toNat / 8; if tag < 1 then none else dispatchKey stk m tag wt rest) := by
  split_ifs
  · rfl
  · cases WireType.ofNat? (k.toNat % 8) with | none => rfl | some _ => dsimp only; split_ifs <;> rfl

private theorem smInv_fail {body : List (BitVec 8)} {endPos : Nat} {m : ProtoSignalMessage} {s : SmState}
    (h1 : 1 ≤ endPos) (hinv : SmInv body endPos m s) :
    SmInv body endPos m (smFail endPos s) ∧ evalSmState m (smFail endPos s) ((body.take endPos).drop (smFail endPos s).pos) = none :=
  ⟨⟨⟨h1, le_rfl⟩, hinv.depth_le, ⟨by simp [smFail], fun h => absurd rfl h⟩, ⟨0, by decide, rfl, fun _ => rfl⟩,
    by simp [smFail], ⟨by simp [smFail], fun _ => rfl⟩, hinv.rk_rel, hinv.ct_rel, hinv.pq_rel, hinv.ad_rel, hinv.ctr_rel, hinv.prev_rel⟩,
   by simp [evalSmState, smFail]⟩

private theorem smInv_reset {body : List (BitVec 8)} {endPos p d md : Nat} {stk : List Nat} {m : ProtoSignalMessage} {s : SmState}
    (hinv : SmInv body endPos m s) (herr0 : s.err = 0) (hp : 1 ≤ p ∧ p ≤ endPos) (hd : d ≤ 100 ∧ stk.length = d)
    (hmd : md ≤ 8 ∧ (md ≠ 0 → md ≠ 1 → md ≠ 4 → d = 0)) :
    SmInv body endPos m { s with pos := p, depth := d, mode := md, acc := 0, shift := 0, stk := stk } :=
  ⟨hp, hd, hmd, ⟨0, by decide, rfl, fun _ => rfl⟩, by norm_num, ⟨by simp [herr0], fun h => absurd herr0 h⟩,
   hinv.rk_rel, hinv.ct_rel, hinv.pq_rel, hinv.ad_rel, hinv.ctr_rel, hinv.prev_rel⟩

private theorem finishKey_step {body : List (BitVec 8)} {endPos p1 key : Nat} {m : ProtoSignalMessage} {s : SmState}
    (hend : endPos ≤ body.length) (hp1_pos : 1 ≤ p1) (hp1 : p1 ≤ endPos) (hkey64 : key < 2 ^ 64)
    (hinv : SmInv body endPos m s) (herr0 : s.err = 0) :
    let rest := (body.take endPos).drop p1
    let lhs := if 2 ^ 32 ≤ (BitVec.ofNat 64 key).toNat then none
      else match WireType.ofNat? ((BitVec.ofNat 64 key).toNat % 8) with
        | none => none | some wt => let tag := (BitVec.ofNat 64 key).toNat / 8; if tag < 1 then none else dispatchKey s.stk m tag wt rest
    ∃ m', SmInv body endPos m' (smFinishKey endPos p1 key s) ∧
      evalSmState m' (smFinishKey endPos p1 key s) ((body.take endPos).drop (smFinishKey endPos p1 key s).pos) = lhs := by
  have hk_nat : (BitVec.ofNat 64 key).toNat = key := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkey64]
  dsimp only; rw [hk_nat]
  let s0 : SmState := { s with pos := p1, acc := 0, shift := 0, mode := 0 }
  have hinv0 : SmInv body endPos m s0 := smInv_reset hinv herr0 ⟨hp1_pos, hp1⟩ hinv.depth_le ⟨by decide, fun h => absurd rfl h⟩
  have hfail := smInv_fail (by pm_omega) hinv0
  unfold smFinishKey; dsimp only
  have hsh32 : 0 < key >>> 32 ↔ 2 ^ 32 ≤ key := by rw [Nat.shiftRight_eq_div_pow]; pm_omega
  have hwt_mod : key &&& 7 = key % 8 := by rw [show (7 : Nat) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have htag_div : key >>> 3 = key / 8 := by rw [Nat.shiftRight_eq_div_pow]
  by_cases hk8 : key < 8
  · rw [ite_eq_left hk8]; refine ⟨m, hfail.1, ?_⟩; rw [hfail.2]; have : key / 8 < 1 := by pm_omega
    split_ifs <;> try rfl
    cases WireType.ofNat? (key % 8) <;> rfl
  · rw [ite_eq_right hk8]
    by_cases hk32 : 0 < key >>> 32
    · rw [ite_eq_left hk32, ite_eq_left (hsh32.mp hk32)]; exact ⟨m, hfail⟩
    · rw [ite_eq_right hk32, ite_eq_right (mt hsh32.mpr hk32)]
      set wtN := key &&& 7; set tag := key >>> 3; have htag1 : ¬ tag < 1 := by pm_omega
      by_cases hwt5 : 5 < wtN
      · rw [ite_eq_left hwt5]
        have hnone : WireType.ofNat? (key % 8) = none := by rw [← hwt_mod]; rcases (show wtN = 6 ∨ wtN = 7 by rw [hwt_mod] at *; pm_omega) with h | h <;> simp [h, WireType.ofNat?]
        rw [hnone]; exact ⟨m, hfail⟩
      · rw [ite_eq_right hwt5]
        have hwt_cases : wtN = 0 ∨ wtN = 1 ∨ wtN = 2 ∨ wtN = 3 ∨ wtN = 4 ∨ wtN = 5 := by pm_omega
        have hskip : ∀ (skipD : Nat), 0 < skipD → skipD = 100 - s.depth → wtN ≠ 4 → ∀ wt, WireType.ofNat? wtN = some wt →
            SmInv body endPos m (smSkipNonEnd endPos p1 tag wtN s0) ∧
            evalSmState m (smSkipNonEnd endPos p1 tag wtN s0) ((body.take endPos).drop (smSkipNonEnd endPos p1 tag wtN s0).pos) =
              match skipFieldC skipD tag wt ((body.take endPos).drop p1) with | none => none | some rest' => runWithStack s.stk m rest' := by
          intro skipD hsd_pos hsd_eq hne4 wt hwt_some; have hsd0 : skipD ≠ 0 := by pm_omega
          rcases hwt_cases with h | h | h | h | h | h
          · simp only [h, WireType.ofNat?, Option.some.injEq] at hwt_some; subst hwt_some; simp only [h, smSkipNonEnd, ↓reduceIte]
            refine ⟨smInv_reset (s := s0) hinv0 herr0 ⟨hp1_pos, hp1⟩ hinv0.depth_le ⟨by decide, fun _ h => absurd rfl h⟩, ?_⟩
            simp only [skipFieldC_eq, hsd0, skipScalar, decodeVarint, s0, evalSmState, herr0, ne_eq, not_true_eq_false, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, Nat.zero_div, BitVec.ofNat_eq_ofNat, dispatchVal]
            cases decodeVarintAux 0 0#64 ((body.take endPos).drop p1) with | none => rfl | some p => rcases p with ⟨_, _⟩; rfl
          · simp only [h, WireType.ofNat?, Option.some.injEq] at hwt_some; subst hwt_some
            simp only [h, Nat.reduceEqDiff, smSkipNonEnd, ↓reduceIte, skipFieldC_eq, hsd0, skipScalar, skipBytes, slice_length hend hp1]; split_ifs
            · exact hfail
            · exact ⟨smInv_reset (s := s0) (md := 0) hinv0 herr0 ⟨by pm_omega, by pm_omega⟩ hinv0.depth_le ⟨by decide, fun h => absurd rfl h⟩, by simp [s0, evalSmState, herr0]⟩
          · simp only [h, WireType.ofNat?, Option.some.injEq] at hwt_some; subst hwt_some; simp only [h, Nat.reduceEqDiff, smSkipNonEnd, ↓reduceIte]
            refine ⟨smInv_reset (s := s0) hinv0 herr0 ⟨hp1_pos, hp1⟩ hinv0.depth_le ⟨by decide, fun _ _ h => absurd rfl h⟩, ?_⟩
            simp only [skipFieldC_eq, hsd0, skipScalar, decodeVarint, s0, evalSmState, herr0, ne_eq, not_true_eq_false, show (4 : Nat) ≠ 0 by decide, ↓reduceIte, Nat.zero_div, BitVec.ofNat_eq_ofNat, dispatchVal]
            cases decodeVarintAux 0 0#64 ((body.take endPos).drop p1) with | none => rfl | some p => rcases p with ⟨_, _⟩; rfl
          · simp only [h, WireType.ofNat?, Option.some.injEq] at hwt_some; subst hwt_some; simp only [h, Nat.reduceEqDiff, smSkipNonEnd, ↓reduceIte, skipFieldC_eq, hsd0]
            exact ⟨smInv_reset (s := s0) (md := 0) hinv0 herr0 ⟨hp1_pos, hp1⟩ ⟨by dsimp [s0]; pm_omega, by simp [s0, hinv.depth_le.2]⟩ ⟨by decide, fun h => absurd rfl h⟩, by simp only [s0, evalSmState, herr0, ne_eq, not_true_eq_false, ↓reduceIte, runWithStack, hinv.depth_le.2, ← hsd_eq]⟩
          · exact absurd h hne4
          · simp only [h, WireType.ofNat?, Option.some.injEq] at hwt_some; subst hwt_some
            simp only [h, Nat.reduceEqDiff, smSkipNonEnd, ↓reduceIte, skipFieldC_eq, hsd0, skipScalar, skipBytes, slice_length hend hp1]; split_ifs
            · exact hfail
            · exact ⟨smInv_reset (s := s0) (md := 0) hinv0 herr0 ⟨by pm_omega, by pm_omega⟩ hinv0.depth_le ⟨by decide, fun h => absurd rfl h⟩, by simp [s0, evalSmState, herr0]⟩
        rw [← hwt_mod, ← htag_div]
        by_cases hd0 : s.depth = 0
        · have hstk_nil : s.stk = [] := List.eq_nil_of_length_eq_zero (by rw [hinv.depth_le.2, hd0])
          dsimp only [s0] at hfail hskip; simp only [hd0, hstk_nil] at hfail hskip; simp only [hd0, ↓reduceIte, hstk_nil, dispatchKey]
          by_cases htag6 : 6 < tag
          · rw [ite_eq_left htag6]
            have hmf_unk : ∀ wt, mergeField m tag wt ((body.take endPos).drop p1) = (skipFieldC 100 tag wt ((body.take endPos).drop p1)).map fun r => (m, r) := fun wt => by
              obtain ⟨k, htk⟩ : ∃ k, tag = k + 7 := ⟨tag - 7, by pm_omega⟩; rw [htk]; simp [mergeField, recursionLimit, skipFieldC]
            by_cases hwt4 : wtN = 4
            · rw [ite_eq_left hwt4, hwt4]; simp only [WireType.ofNat?, htag1, ↓reduceIte, hmf_unk, skipFieldC_eq]; exact ⟨m, hfail⟩
            · rw [ite_eq_right hwt4]; rcases hwt_cases with h | h | h | h | h | h
              case inr.inr.inr.inr.inl => exact absurd h hwt4
              all_goals
                obtain ⟨wt, hwt⟩ : ∃ wt, WireType.ofNat? wtN = some wt := by rw [h]; exact ⟨_, rfl⟩
                obtain ⟨hi, he⟩ := hskip 100 (by decide) (by pm_omega) hwt4 wt hwt
                refine ⟨m, hi, ?_⟩; simp only [hwt, htag1, ↓reduceIte, hmf_unk]; rw [he]; cases skipFieldC 100 tag wt ((body.take endPos).drop p1) <;> rfl
          · rw [ite_eq_right htag6]
            by_cases htag23 : tag = 2 ∨ tag = 3
            · rw [ite_eq_left htag23]
              by_cases hwt0 : wtN = 0
              · rw [ite_eq_left hwt0, hwt0]; simp only [WireType.ofNat?, htag1, ↓reduceIte]
                rcases htag23 with htag | htag <;> rw [htag] <;> (refine ⟨m, smInv_reset hinv herr0 ⟨hp1_pos, hp1⟩ ⟨by decide, rfl⟩ ⟨by decide, fun _ _ _ => rfl⟩, ?_⟩; simp only [evalSmState, herr0, ne_eq, not_true_eq_false, ↓reduceIte, Nat.reduceEqDiff, Nat.zero_div, BitVec.ofNat_eq_ofNat, dispatchVal, mergeField, mergeUint32, decodeVarint]; cases decodeVarintAux 0 0#64 ((body.take endPos).drop p1) with | none => rfl | some p => rcases p with ⟨_, _⟩; rfl)
              · rw [ite_eq_right hwt0]; refine ⟨m, hfail.1, ?_⟩; rw [hfail.2]; rcases hwt_cases with h | h | h | h | h | h
                · exact absurd h hwt0
                all_goals (rcases htag23 with htag | htag <;> (rw [htag]; simp [h, WireType.ofNat?, mergeField, mergeUint32]))
            · rw [ite_eq_right htag23]; have htag1456 : tag = 1 ∨ tag = 4 ∨ tag = 5 ∨ tag = 6 := by pm_omega
              by_cases hwt2 : wtN = 2
              · rw [ite_eq_left hwt2, hwt2]; simp only [WireType.ofNat?, htag1, ↓reduceIte]
                rcases htag1456 with htag | htag | htag | htag <;> rw [htag] <;> (refine ⟨m, smInv_reset hinv herr0 ⟨hp1_pos, hp1⟩ ⟨by decide, rfl⟩ ⟨by decide, fun _ _ _ => rfl⟩, ?_⟩; dsimp only [s0, evalSmState]; simp only [herr0, ne_eq, not_true_eq_false, ↓reduceIte, show (5 : Nat) ≠ 0 by decide, show (6 : Nat) ≠ 0 by decide, show (7 : Nat) ≠ 0 by decide, show (8 : Nat) ≠ 0 by decide, Nat.zero_div, BitVec.ofNat_eq_ofNat, dispatchVal, mergeField, mergeBytes, decodeVarint]; cases decodeVarintAux 0 0#64 ((body.take endPos).drop p1) with | none => rfl | some p => rcases p with ⟨_, _⟩; dsimp only; split_ifs <;> rfl)
              · rw [ite_eq_right hwt2]; refine ⟨m, hfail.1, ?_⟩; rw [hfail.2]; rcases hwt_cases with h | h | h | h | h | h
                case inr.inr.inl => exact absurd h hwt2
                all_goals (rcases htag1456 with htag | htag | htag | htag <;> (rw [htag]; simp [h, WireType.ofNat?, mergeField, mergeBytes]))
        · rw [ite_eq_right hd0]
          obtain ⟨g, stk', hstk_cons⟩ : ∃ g stk', s.stk = g :: stk' := by cases hst : s.stk with | nil => have := hinv.depth_le.2; simp [hst] at this; pm_omega | cons g stk' => exact ⟨g, stk', rfl⟩
          have hstk_len : stk'.length + 1 = s.depth := by have := hinv.depth_le.2; simp [hstk_cons] at this; pm_omega
          by_cases hwt4 : wtN = 4
          · rw [ite_eq_left hwt4, hwt4]; simp only [WireType.ofNat?, htag1, ↓reduceIte, hstk_cons, List.headD_cons, List.tail_cons, dispatchKey]; split_ifs
            · exact ⟨m, smInv_reset hinv herr0 ⟨hp1_pos, hp1⟩ ⟨by have := hinv.depth_le.1; pm_omega, by pm_omega⟩ ⟨by decide, fun h => absurd rfl h⟩, by simp [evalSmState, herr0]⟩
            · dsimp only [s0] at hfail; simp only [hstk_cons] at hfail; exact ⟨m, hfail⟩
          · rw [ite_eq_right hwt4]
            by_cases hd100 : s.depth = 100
            · rw [ite_eq_left hd100]; refine ⟨m, hfail.1, ?_⟩; rw [hfail.2]; have h99 : 99 - stk'.length = 0 := by pm_omega
              rcases hwt_cases with h | h | h | h | h | h
              case inr.inr.inr.inr.inl => exact absurd h hwt4
              all_goals simp [h, WireType.ofNat?, htag1, hstk_cons, dispatchKey, h99, skipFieldC_eq]
            · rw [ite_eq_right hd100]; have hd_lt100 : s.depth < 100 := by have := hinv.depth_le.1; pm_omega
              have h99 : 99 - stk'.length = 100 - s.depth := by pm_omega
              rcases hwt_cases with h | h | h | h | h | h
              case inr.inr.inr.inr.inl => exact absurd h hwt4
              all_goals
                obtain ⟨wt, hwt, hne⟩ : ∃ wt, WireType.ofNat? wtN = some wt ∧ wt ≠ .endGroup := by rw [h]; exact ⟨_, rfl, by decide⟩
                obtain ⟨hi, he⟩ := hskip (100 - s.depth) (by pm_omega) rfl hwt4 wt hwt
                refine ⟨m, hi, ?_⟩; simp only [hwt, htag1, ↓reduceIte, hstk_cons, dispatchKey, h99]; cases wt with | endGroup => exact absurd rfl hne | _ => rw [← hstk_cons]; exact he

private theorem finishVal_step {body : List (BitVec 8)} {endPos p1 val : Nat} {m : ProtoSignalMessage} {s : SmState}
    (hend : endPos ≤ body.length) (hp1_pos : 1 ≤ p1) (hp1 : p1 ≤ endPos) (hval64 : val < 2 ^ 64)
    (hinv : SmInv body endPos m s) (herr0 : s.err = 0) (hmode0 : s.mode ≠ 0) :
    ∃ m', SmInv body endPos m' (smFinishVal endPos p1 val s) ∧
      evalSmState m' (smFinishVal endPos p1 val s) ((body.take endPos).drop (smFinishVal endPos p1 val s).pos) =
        dispatchVal s.stk m s.mode (BitVec.ofNat 64 val) ((body.take endPos).drop p1) := by
  have hv_nat : (BitVec.ofNat 64 val).toNat = val := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hval64]
  have hv32 : (BitVec.ofNat 64 val).setWidth 32 = BitVec.ofNat 32 (val % 2 ^ 32) :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, hv_nat, BitVec.toNat_ofNat, Nat.mod_mod])
  let s0 : SmState := { s with pos := p1, acc := 0, shift := 0, mode := 0 }
  have hinv0 : SmInv body endPos m s0 := smInv_reset hinv herr0 ⟨hp1_pos, hp1⟩ hinv.depth_le ⟨by decide, fun h => absurd rfl h⟩
  have hfail0 := smInv_fail (by pm_omega) hinv0
  have hstk0_of : s.mode ≠ 1 → s.mode ≠ 4 → s.stk = [] := fun h1 h4 => List.eq_nil_of_length_eq_zero (by rw [hinv.depth_le.2, hinv.mode_le.2 hmode0 h1 h4])
  have hbase : ∀ p, 1 ≤ p → p ≤ endPos → SmInv body endPos m { s0 with pos := p } := fun p h1 h2 =>
    smInv_reset (s := s0) (md := 0) hinv0 herr0 ⟨h1, h2⟩ hinv0.depth_le ⟨by decide, fun h => absurd rfl h⟩
  have hmode_cases : s.mode = 1 ∨ s.mode = 2 ∨ s.mode = 3 ∨ s.mode = 4 ∨ s.mode = 5 ∨ s.mode = 6 ∨ s.mode = 7 ∨ s.mode = 8 := by have := hinv.mode_le.1; pm_omega
  unfold smFinishVal; dsimp only
  rcases hmode_cases with hm | hm | hm | hm | hm | hm | hm | hm
  · simp only [hm, show (1 : Nat) < 4 by decide, ↓reduceIte]; exact ⟨m, hbase p1 hp1_pos hp1, by simp [evalSmState, herr0, dispatchVal]⟩
  · have hstk0 := hstk0_of (by pm_omega) (by pm_omega); have hb := hbase p1 hp1_pos hp1
    simp only [hm, Nat.reduceLT, Nat.reduceEqDiff, ↓reduceIte]
    exact ⟨{ m with counter := some (BitVec.ofNat 32 (val % 2 ^ 32)) }, ⟨hb.pos_le, hb.depth_le, hb.mode_le, hb.shift_wf, hb.acc_lt, hb.err_le, hb.rk_rel, hb.ct_rel, hb.pq_rel, hb.ad_rel, ⟨rfl, le_rfl, Nat.mod_lt _ (by norm_num)⟩, hb.prev_rel⟩, by simp [evalSmState, herr0, dispatchVal, hv32, hstk0, runWithStack]⟩
  · have hstk0 := hstk0_of (by pm_omega) (by pm_omega); have hb := hbase p1 hp1_pos hp1
    simp only [hm, Nat.reduceLT, Nat.reduceEqDiff, ↓reduceIte]
    exact ⟨{ m with previousCounter := some (BitVec.ofNat 32 (val % 2 ^ 32)) }, ⟨hb.pos_le, hb.depth_le, hb.mode_le, hb.shift_wf, hb.acc_lt, hb.err_le, hb.rk_rel, hb.ct_rel, hb.pq_rel, hb.ad_rel, hb.ctr_rel, ⟨rfl, Nat.mod_lt _ (by norm_num)⟩⟩, by simp [evalSmState, herr0, dispatchVal, hv32, hstk0, runWithStack]⟩
  · simp only [hm, Nat.reduceLT, ↓reduceIte, dispatchVal, skipBytes, hv_nat, slice_length hend hp1]; split_ifs
    · exact ⟨m, hfail0⟩
    · exact ⟨m, hbase (p1 + val) (by pm_omega) (by pm_omega), by simp [evalSmState, herr0]⟩
  all_goals
    have hstk0 := hstk0_of (by pm_omega) (by pm_omega)
    simp only [hm, Nat.reduceLT, Nat.reduceEqDiff, ↓reduceIte, dispatchVal, hv_nat, slice_length hend hp1]; split_ifs with hlt
    · exact ⟨m, hfail0⟩
    · have hle : p1 + val ≤ endPos := by pm_omega
      have hb := hbase (p1 + val) (by pm_omega) hle
      first
      | exact ⟨{ m with ratchetKey := some ((body.drop p1).take val) }, ⟨hb.pos_le, hb.depth_le, hb.mode_le, hb.shift_wf, hb.acc_lt, hb.err_le, ⟨rfl, le_rfl, hp1_pos, hle⟩, hb.ct_rel, hb.pq_rel, hb.ad_rel, hb.ctr_rel, hb.prev_rel⟩, by rw [slice_take_eq hend hle, List.drop_drop]; simp [evalSmState, herr0, hstk0, runWithStack]⟩
      | exact ⟨{ m with ciphertext := some ((body.drop p1).take val) }, ⟨hb.pos_le, hb.depth_le, hb.mode_le, hb.shift_wf, hb.acc_lt, hb.err_le, hb.rk_rel, ⟨rfl, le_rfl, hp1_pos, hle⟩, hb.pq_rel, hb.ad_rel, hb.ctr_rel, hb.prev_rel⟩, by rw [slice_take_eq hend hle, List.drop_drop]; simp [evalSmState, herr0, hstk0, runWithStack]⟩
      | exact ⟨{ m with pqRatchet := some ((body.drop p1).take val) }, ⟨hb.pos_le, hb.depth_le, hb.mode_le, hb.shift_wf, hb.acc_lt, hb.err_le, hb.rk_rel, hb.ct_rel, ⟨rfl, hp1_pos, hle⟩, hb.ad_rel, hb.ctr_rel, hb.prev_rel⟩, by rw [slice_take_eq hend hle, List.drop_drop]; simp [evalSmState, herr0, hstk0, runWithStack]⟩
      | exact ⟨{ m with addresses := some ((body.drop p1).take val) }, ⟨hb.pos_le, hb.depth_le, hb.mode_le, hb.shift_wf, hb.acc_lt, hb.err_le, hb.rk_rel, hb.ct_rel, hb.pq_rel, ⟨rfl, le_rfl, hp1_pos, hle⟩, hb.ctr_rel, hb.prev_rel⟩, by rw [slice_take_eq hend hle, List.drop_drop]; simp [evalSmState, herr0, hstk0, runWithStack]⟩

theorem smStep_preserves {body : List (BitVec 8)} {endPos : Nat} {m : ProtoSignalMessage} {s : SmState}
    (hend : endPos ≤ body.length) (hpos : s.pos < endPos) (hinv : SmInv body endPos m s) (herr0 : s.err = 0) :
    ∃ m', SmInv body endPos m' (smStep body endPos s) ∧
      evalSmState m' (smStep body endPos s) ((body.take endPos).drop (smStep body endPos s).pos) = evalSmState m s ((body.take endPos).drop s.pos) := by
  obtain ⟨vi, hvi9, hsh_vi, hvi0_acc⟩ := hinv.shift_wf; have hdiv7 : s.shift / 7 = vi := by rw [hsh_vi]; pm_omega
  rw [slice_cons hend hpos]; dsimp only [smStep]; set b8 := body.getD s.pos 0#8
  have hb8_eq : BitVec.ofNat 8 b8.toNat = b8 := by simp
  have hp1_pos : 1 ≤ s.pos + 1 := (by pm_omega); have hp1 : s.pos + 1 ≤ endPos := by pm_omega
  have hfail_cur := smInv_fail (by pm_omega) hinv
  have heval_rhs : evalSmState m s (b8 :: (body.take endPos).drop (s.pos + 1)) =
      if s.mode = 0 then match decodeKeyFrom vi (BitVec.ofNat 64 s.acc) (b8 :: (body.take endPos).drop (s.pos + 1)) with | none => none | some ((tag, wt), rest) => dispatchKey s.stk m tag wt rest
      else match decodeVarintAux vi (BitVec.ofNat 64 s.acc) (b8 :: (body.take endPos).drop (s.pos + 1)) with | none => none | some (val, rest) => dispatchVal s.stk m s.mode val rest := by
    unfold evalSmState; simp only [herr0, ne_eq, not_true_eq_false, ↓reduceIte, hdiv7]
    split_ifs with hm0 hs0
    · have hv0 : vi = 0 := by pm_omega
      subst hv0; rw [hvi0_acc rfl]; exact runWithStack_start_eq m s.stk b8 _ (by rw [hinv.depth_le.2]; exact hinv.depth_le.1)
    · rfl
    · rfl
  rw [heval_rhs]
  have hfin_disp : ∀ (val : Nat), val < 2 ^ 64 →
      decodeVarintAux vi (BitVec.ofNat 64 s.acc) (b8 :: (body.take endPos).drop (s.pos + 1)) = some (BitVec.ofNat 64 val, (body.take endPos).drop (s.pos + 1)) →
      ∃ m', SmInv body endPos m' (if s.mode = 0 then smFinishKey endPos (s.pos + 1) val s else smFinishVal endPos (s.pos + 1) val s) ∧
        evalSmState m' (if s.mode = 0 then smFinishKey endPos (s.pos + 1) val s else smFinishVal endPos (s.pos + 1) val s)
          ((body.take endPos).drop (if s.mode = 0 then smFinishKey endPos (s.pos + 1) val s else smFinishVal endPos (s.pos + 1) val s).pos) =
        if s.mode = 0 then match decodeKeyFrom vi (BitVec.ofNat 64 s.acc) (b8 :: (body.take endPos).drop (s.pos + 1)) with | none => none | some ((tag, wt), rest) => dispatchKey s.stk m tag wt rest
        else match decodeVarintAux vi (BitVec.ofNat 64 s.acc) (b8 :: (body.take endPos).drop (s.pos + 1)) with | none => none | some (val, rest) => dispatchVal s.stk m s.mode val rest := fun val hlt hdv => by
    by_cases hm0 : s.mode = 0
    · simp only [hm0, ↓reduceIte]; dsimp only [decodeKeyFrom]; rw [hdv]; dsimp only; rw [decodeKey_tail_eq]; exact finishKey_step hend hp1_pos hp1 hlt hinv herr0
    · simp only [hm0, ↓reduceIte, hdv]; exact finishVal_step hend hp1_pos hp1 hlt hinv herr0 hm0
  by_cases hb128 : b8.toNat < 128
  · have hb7f : b8.toNat ≤ 0x7F := by pm_omega
    rw [ite_eq_left hb128]
    by_cases hs0 : s.shift = 0
    · rw [ite_eq_left hs0]; have hvi0 : vi = 0 := by pm_omega
      subst hvi0; have hacc0 := hvi0_acc rfl
      obtain ⟨hbv_eq, hbv_lt⟩ := bv64_or_chunk (acc := 0) (b := b8.toNat) (vi := 0) (by norm_num) (by decide) (by pm_omega)
      have hval_b : (0 ||| ((b8.toNat &&& 127) <<< 0)) = b8.toNat := by
        rw [Nat.shiftLeft_zero, Nat.zero_or, show (127 : Nat) = 2 ^ 7 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hb128]
      rw [hb8_eq, hval_b] at hbv_eq; rw [hval_b] at hbv_lt
      exact hfin_disp b8.toNat hbv_lt (by
        dsimp only [decodeVarintAux]
        rw [hacc0, ite_eq_left hb7f, ite_eq_right (by simp), hbv_eq])
    · rw [ite_eq_right hs0]
      by_cases hs63b : s.shift = 63 ∧ 1 < b8.toNat
      · rw [ite_eq_left hs63b]; have : vi = 9 := by pm_omega
        subst this; refine ⟨m, hfail_cur.1, ?_⟩; rw [hfail_cur.2]
        have hb2 : 0x02 ≤ b8.toNat := hs63b.2
        split_ifs <;> simp [decodeKeyFrom, decodeVarintAux, hb7f, hb2]
      · rw [ite_eq_right hs63b]
        obtain ⟨hbv_eq, hbv_lt⟩ := bv64_or_chunk (b := b8.toNat) (vi := vi) hinv.acc_lt hvi9 (by pm_omega)
        have h7f_eq : b8.toNat &&& 127 = b8.toNat := by
          rw [show (127 : Nat) = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hb128]
        rw [hb8_eq, h7f_eq] at hbv_eq; rw [h7f_eq] at hbv_lt; rw [hsh_vi]
        exact hfin_disp _ hbv_lt (by
          dsimp only [decodeVarintAux]
          rw [ite_eq_left hb7f, ite_eq_right (show ¬ (vi = 9 ∧ 0x02 ≤ b8.toNat) by pm_omega), hbv_eq])
  · have hb7f_false : ¬ b8.toNat ≤ 0x7F := by pm_omega
    rw [ite_eq_right hb128]
    by_cases hs63 : s.shift = 63
    · rw [ite_eq_left hs63]; have : vi = 9 := by pm_omega
      subst this; refine ⟨m, hfail_cur.1, ?_⟩; rw [hfail_cur.2]
      split_ifs <;> simp [decodeKeyFrom, decodeVarintAux, hb7f_false]
    · rw [ite_eq_right hs63]
      obtain ⟨hbv_eq, hbv_lt⟩ := bv64_or_chunk (b := b8.toNat) (vi := vi) hinv.acc_lt hvi9 (by pm_omega)
      rw [hb8_eq] at hbv_eq
      refine ⟨m, ⟨⟨by dsimp only; pm_omega, hp1⟩, hinv.depth_le, hinv.mode_le, ⟨vi + 1, by pm_omega, by dsimp only; pm_omega, fun _ => by pm_omega⟩,
        by dsimp only; rwa [hsh_vi], ⟨by dsimp only; simp [herr0], fun h => absurd herr0 h⟩,
        hinv.rk_rel, hinv.ct_rel, hinv.pq_rel, hinv.ad_rel, hinv.ctr_rel, hinv.prev_rel⟩, ?_⟩
      unfold evalSmState; simp only [herr0, ne_eq, not_true_eq_false, ↓reduceIte, show s.shift + 7 ≠ 0 by pm_omega, show (s.shift + 7) / 7 = vi + 1 by pm_omega]; rw [hsh_vi]
      by_cases hm0 : s.mode = 0
      · rw [ite_eq_left hm0, ite_eq_left hm0]; dsimp only [decodeKeyFrom, decodeVarintAux]; rw [ite_eq_right hb7f_false, ite_eq_right (show ¬ vi = 9 by pm_omega), hbv_eq]
      · rw [ite_eq_right hm0, ite_eq_right hm0]; dsimp only [decodeVarintAux]; rw [ite_eq_right hb7f_false, ite_eq_right (show ¬ vi = 9 by pm_omega), hbv_eq]

theorem smRun_spec {body : List (BitVec 8)} {endPos : Nat} (hend : endPos ≤ body.length) :
    ∀ (s : SmState) (m : ProtoSignalMessage), SmInv body endPos m s →
      ∃ m', SmInv body endPos m' (smRun body endPos s) ∧ evalSmState m' (smRun body endPos s) [] = evalSmState m s ((body.take endPos).drop s.pos) := by
  intro s; induction hrem : endPos - s.pos using Nat.strongRecOn generalizing s with
  | ind rem ih =>
    intro m hinv; by_cases hpos : s.pos < endPos
    · have herr0 : s.err = 0 := Classical.byContradiction fun hne => absurd (hinv.err_le.2 hne) (by pm_omega)
      rw [smRun_step body hpos]; obtain ⟨m1, hinv1, heval1⟩ := smStep_preserves hend hpos hinv herr0
      have hbnd := smStep_pos_bounds body hpos; obtain ⟨m2, hinv2, heval2⟩ := ih _ (by pm_omega) _ rfl m1 hinv1; exact ⟨m2, hinv2, heval2.trans heval1⟩
    · have heq : s.pos = endPos := by have := hinv.pos_le.2; pm_omega
      rw [smRun_done body hpos, show (body.take endPos).drop s.pos = [] by rw [heq, List.drop_eq_nil_iff, List.length_take]; pm_omega]; exact ⟨m, hinv, rfl⟩

theorem smInit_inv (body : List (BitVec 8)) {endPos : Nat} (h1 : 1 ≤ endPos) : SmInv body endPos emptyProtoSignalMessage smInit :=
  ⟨⟨le_rfl, h1⟩, ⟨by decide, rfl⟩, ⟨by decide, fun h => absurd rfl h⟩, ⟨0, by decide, rfl, fun _ => rfl⟩, by decide, ⟨by decide, fun h => absurd rfl h⟩,
   ⟨rfl, by decide, le_rfl, by simp [smInit]; pm_omega⟩, ⟨rfl, by decide, le_rfl, by simp [smInit]; pm_omega⟩, ⟨rfl, le_rfl, by simp [smInit]; pm_omega⟩,
   ⟨rfl, by decide, le_rfl, by simp [smInit]; pm_omega⟩, ⟨rfl, by decide, by decide⟩, ⟨rfl, by decide⟩⟩

theorem evalSmState_nil_eq (m : ProtoSignalMessage) (s : SmState) (hstk : s.stk.length = s.depth) :
    evalSmState m s [] = if s.err + s.mode + s.shift + s.depth = 0 then some m else none := by
  unfold evalSmState; by_cases hz : s.err + s.mode + s.shift + s.depth = 0
  · rw [ite_eq_left hz]; have hst : s.stk = [] := List.eq_nil_of_length_eq_zero (by pm_omega)
    simp [show s.err = 0 by pm_omega, show s.mode = 0 by pm_omega, show s.shift = 0 by pm_omega, hst, runWithStack, decodeLoopC_nil]
  · rw [ite_eq_right hz]; split_ifs with he hm hs
    · rfl
    · cases hst : s.stk with | nil => simp [hst] at hstk; pm_omega | cons g stk' => simp [runWithStack, skipGroupC_eq, decodeKey, decodeVarint, decodeVarintAux]
    · simp [decodeKeyFrom, decodeVarintAux]
    · simp [decodeVarintAux]

@[expose] def smValidAfterLoop (body : List (BitVec 8)) (sf : SmState) : Bool :=
  decide (sf.err + sf.mode + sf.shift + sf.depth = 0) && decide (sf.rkOk = 1) && decide (33 ≤ sf.rkLen) &&
  decide ((body.getD sf.rkPos 0#8).toNat = 5) && decide (sf.ctrOk = 1) && decide (sf.ctOk = 1)

private theorem pk_deser_slice_ok {body : List (BitVec 8)} {rkPos rkLen : Nat}
    (hle : rkPos + rkLen ≤ body.length) (hrk33 : 33 ≤ rkLen) (hrk5 : (body.getD rkPos 0#8).toNat = 5) :
    PublicKey.deserialize ((body.drop rkPos).take rkLen) =
      .ok ⟨(⟨(body.drop (rkPos + 1)).take 32, by rw [List.length_take, List.length_drop]; pm_omega⟩ : List.Vector (BitVec 8) 32)⟩ := by
  have hp : rkPos < body.length := by pm_omega
  obtain ⟨k, hk⟩ : ∃ k, rkLen = k + 1 := ⟨rkLen - 1, by pm_omega⟩
  have hb : body[rkPos] = djbType := BitVec.eq_of_toNat_eq (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some] at hrk5; exact hrk5)
  have h32 : 32 ≤ ((body.drop (rkPos + 1)).take k).length := by rw [List.length_take, List.length_drop]; pm_omega
  conv_lhs => rw [List.drop_eq_getElem_cons hp, hk, List.take_succ_cons, hb]
  simp only [PublicKey.deserialize, h32, ne_eq, not_true_eq_false, ↓reduceIte, ↓reduceDIte]; congr 2; apply Subtype.ext; dsimp only; rw [List.take_take, Nat.min_eq_left (by pm_omega)]

theorem tryFrom_eq_smRun (body : List (BitVec 8)) :
    (match SignalMessage.tryFrom protoSignalCodec body with
     | .ok m => some ((m.messageVersion, (m.senderRatchetKey, (m.counter, m.previousCounter))), (m.ciphertext, (m.pqRatchet, m.addresses)))
     | .error _ => none) =
    if hlen : 9 ≤ body.length then
      let v := (body.headD 0) >>> 4
      if (3 - v.toNat) + (v.toNat - 4) = 0 then
        let sf := smRun body (body.length - 8) smInit
        if hval : smValidAfterLoop body sf = true then
          have hrk32 : ((body.drop (sf.rkPos + 1)).take 32).length = 32 := by
            obtain ⟨_, hinv, _⟩ := smRun_spec (body := body) (endPos := body.length - 8) (by pm_omega) smInit emptyProtoSignalMessage (smInit_inv body (by pm_omega))
            dsimp only [sf] at hval ⊢; simp only [smValidAfterLoop, Bool.and_eq_true, decide_eq_true_eq] at hval; have := hinv.rk_rel.2.2.2; rw [List.length_take, List.length_drop]; pm_omega
          let pk : PublicKey := ⟨(⟨(body.drop (sf.rkPos + 1)).take 32, hrk32⟩ : List.Vector (BitVec 8) 32)⟩
          some ((v, (pk, (BitVec.ofNat 32 sf.ctrVal, BitVec.ofNat 32 sf.prevVal))),
                ((body.drop sf.ctPos).take sf.ctLen, ((body.drop sf.pqPos).take sf.pqLen, if sf.addrOk = 1 then some ((body.drop sf.addrPos).take sf.addrLen) else none)))
        else none
      else none
    else none := by
  unfold SignalMessage.tryFrom
  by_cases hlen : 9 ≤ body.length
  · rw [dite_eq_left hlen, ite_eq_right (by simp [macLength]; pm_omega : ¬ body.length < macLength + 1)]
    dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]; set v := (body.headD 0) >>> 4
    have hv_cond : ((3 - v.toNat) + (v.toNat - 4) = 0) ↔ (¬ v < preKyberVersion ∧ ¬ currentVersion < v) := by
      simp only [preKyberVersion, currentVersion, BitVec.lt_def]; change ((3 - v.toNat) + (v.toNat - 4) = 0) ↔ (¬ v.toNat < 3 ∧ ¬ 4 < v.toNat); pm_omega
    by_cases hv_ok : (3 - v.toNat) + (v.toNat - 4) = 0
    · rw [ite_eq_left hv_ok]; obtain ⟨hv1, hv2⟩ := hv_cond.mp hv_ok; rw [ite_eq_right hv1, ite_eq_right hv2]; dsimp only [macLength]
      obtain ⟨m', hinv, heval⟩ := smRun_spec (body := body) (endPos := body.length - 8) (by pm_omega) smInit emptyProtoSignalMessage (smInit_inv body (by pm_omega))
      set sf := smRun body (body.length - 8) smInit; have hrk_le := hinv.rk_rel.2.2.2
      have hdec_eq : protoSignalCodec.decode ((body.take (body.length - 8)).drop 1) = evalSmState emptyProtoSignalMessage smInit ((body.take (body.length - 8)).drop 1) := by simp [protoSignalCodec, decode, decodeLoopC, evalSmState, smInit, runWithStack]
      change evalSmState m' sf [] = evalSmState emptyProtoSignalMessage smInit ((body.take (body.length - 8)).drop 1) at heval; rw [hdec_eq, ← heval, evalSmState_nil_eq m' sf hinv.depth_le.2]
      by_cases hval : smValidAfterLoop body sf = true
      · rw [dite_eq_left hval]; simp only [smValidAfterLoop, Bool.and_eq_true, decide_eq_true_eq] at hval; obtain ⟨⟨⟨⟨⟨hz, hrk1⟩, hrk33⟩, hrk5⟩, hctr1⟩, hct1⟩ := hval
        rw [ite_eq_left hz]; dsimp only; rw [show m'.ratchetKey = some ((body.drop sf.rkPos).take sf.rkLen) by rw [hinv.rk_rel.1, ite_eq_left hrk1]]; dsimp only
        rw [pk_deser_slice_ok (by pm_omega) hrk33 hrk5]; dsimp only; rw [show m'.counter = some (BitVec.ofNat 32 sf.ctrVal) by rw [hinv.ctr_rel.1, ite_eq_left hctr1]]; dsimp only
        rw [show m'.ciphertext = some ((body.drop sf.ctPos).take sf.ctLen) by rw [hinv.ct_rel.1, ite_eq_left hct1]]; dsimp only; rw [hinv.prev_rel.1, hinv.pq_rel.1, hinv.ad_rel.1]
      · rw [dite_eq_right hval]
        by_cases hz : sf.err + sf.mode + sf.shift + sf.depth = 0
        · rw [ite_eq_left hz]; dsimp only
          by_cases hrk1 : sf.rkOk = 1
          · rw [show m'.ratchetKey = some ((body.drop sf.rkPos).take sf.rkLen) by rw [hinv.rk_rel.1, ite_eq_left hrk1]]; dsimp only
            by_cases hrk_valid : 33 ≤ sf.rkLen ∧ (body.getD sf.rkPos 0#8).toNat = 5
            · rw [pk_deser_slice_ok (by pm_omega) hrk_valid.1 hrk_valid.2]; dsimp only
              by_cases hctr1 : sf.ctrOk = 1
              · have hct0 : sf.ctOk ≠ 1 := fun hct1 => hval (by simp only [smValidAfterLoop, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨⟨⟨⟨hz, hrk1⟩, hrk_valid.1⟩, hrk_valid.2⟩, hctr1⟩, hct1⟩)
                rw [show m'.counter = some (BitVec.ofNat 32 sf.ctrVal) by rw [hinv.ctr_rel.1, ite_eq_left hctr1]]; dsimp only; rw [show m'.ciphertext = none by rw [hinv.ct_rel.1, ite_eq_right hct0]]; rfl
              · rw [show m'.counter = none by rw [hinv.ctr_rel.1, ite_eq_right hctr1]]; rfl
            · have ⟨_, he⟩ : ∃ e, PublicKey.deserialize ((body.drop sf.rkPos).take sf.rkLen) = .error e := by
                cases hls : (body.drop sf.rkPos).take sf.rkLen with
                | nil => exact ⟨_, rfl⟩
                | cons t restRk =>
                  by_cases ht : t = djbType
                  · subst ht; by_cases h32 : 32 ≤ restRk.length
                    · exfalso; have hlen_rk : ((body.drop sf.rkPos).take sf.rkLen).length = restRk.length + 1 := by rw [hls]; simp
                      have hrk33 : 33 ≤ sf.rkLen := by rw [List.length_take] at hlen_rk; pm_omega
                      have hp : sf.rkPos < body.length := by rw [List.length_take, List.length_drop] at hlen_rk; pm_omega
                      obtain ⟨k, hk⟩ : ∃ k, sf.rkLen = k + 1 := ⟨sf.rkLen - 1, by pm_omega⟩
                      rw [List.drop_eq_getElem_cons hp, hk, List.take_succ_cons] at hls; injection hls with hhd _
                      exact hrk_valid ⟨hrk33, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some, hhd]; rfl⟩
                    · exact ⟨.badKeyLength (restRk.length + 1), by simp [PublicKey.deserialize, h32]⟩
                  · exact ⟨.badKeyType t, by simp [PublicKey.deserialize, ht]⟩
              rw [he]
          · rw [show m'.ratchetKey = none by rw [hinv.rk_rel.1, ite_eq_right hrk1]]; rfl
        · rw [ite_eq_right hz]; rfl
    · rw [ite_eq_right hv_ok]
      by_cases hv1 : v < preKyberVersion
      · rw [ite_eq_left hv1]; rfl
      · rw [ite_eq_right hv1, ite_eq_left (Classical.byContradiction fun h2 => hv_ok (hv_cond.mpr ⟨hv1, h2⟩))]; rfl
  · rw [dite_eq_right hlen, ite_eq_left (by simp [macLength]; pm_omega : body.length < macLength + 1)]; rfl

theorem tryFrom_subslice_bounds {body : List (BitVec 8)} {m : SignalMessage} (h : SignalMessage.tryFrom protoSignalCodec body = .ok m) :
    m.ciphertext.length ≤ body.length ∧ m.pqRatchet.length ≤ body.length ∧ (∀ ad, m.addresses = some ad → ad.length ≤ body.length) := by
  have heq := tryFrom_eq_smRun body; rw [h] at heq; dsimp only at heq; split_ifs at heq <;> try cases heq
  · simp only [Option.some.injEq, Prod.mk.injEq] at heq; obtain ⟨_, hct, hpq, had⟩ := heq
    refine ⟨by rw [hct, List.length_take, List.length_drop]; pm_omega, by rw [hpq, List.length_take, List.length_drop]; pm_omega, fun ad h1 => ?_⟩
    rw [h1] at had; cases had; rw [List.length_take, List.length_drop]; pm_omega
  · simp only [Option.some.injEq, Prod.mk.injEq] at heq; obtain ⟨_, hct, hpq, had⟩ := heq
    exact ⟨by rw [hct, List.length_take, List.length_drop]; pm_omega, by rw [hpq, List.length_take, List.length_drop]; pm_omega, fun ad h1 => by rw [h1] at had; cases had⟩

end Equivalence

/-! ## 4. Potential function, iteration indexing, and Word-RAM parser code -/

section RamParser

@[expose] def smPot (w endPos : Nat) (s : SmState) : Nat :=
  41 * (endPos - s.pos) + 10 * ((9 * endPos) / w - (9 * s.pos) / w) + 15 * (if s.shift = 0 then 0 else 1) +
  4 * (if s.mode = 0 then 1 else 0) + 3 * (100 - s.depth) + 80 * (1 - s.err)

theorem smPot_init_le {w : Nat} (hw : 64 ≤ w) (body : List (BitVec 8)) : smPot w (body.length - 8) smInit ≤ 43 * body.length + 385 := by
  unfold smPot smInit; simp only [↓reduceIte]; set m := body.length - 8
  have hc : (9 * m) / w - (9 * 1) / w ≤ (9 * m) / 64 := le_trans (Nat.sub_le _ _) (Nat.div_le_div_left hw (by decide))
  have hq64 := Nat.mul_div_le (9 * m) 64; pm_omega

@[expose] def smRemSteps (body : List (BitVec 8)) (endPos : Nat) (s : SmState) : Nat :=
  if h : s.pos < endPos then
    have _ := (smStep_pos_bounds body h).1; have _ := (smStep_pos_bounds body h).2
    smRemSteps body endPos (smStep body endPos s) + 1
  else 0
termination_by endPos - s.pos
decreasing_by omega

theorem smRemSteps_done (body : List (BitVec 8)) {endPos : Nat} {s : SmState} (h : ¬ s.pos < endPos) : smRemSteps body endPos s = 0 := by rw [smRemSteps]; simp [h]
theorem smRemSteps_step (body : List (BitVec 8)) {endPos : Nat} {s : SmState} (h : s.pos < endPos) :
    smRemSteps body endPos s = smRemSteps body endPos (smStep body endPos s) + 1 := by conv_lhs => rw [smRemSteps]; simp [h]

@[expose] def smIter (body : List (BitVec 8)) (endPos : Nat) : Nat → SmState → SmState | 0, s => s | n + 1, s => smIter body endPos n (smStep body endPos s)
theorem smIter_succ_right (body : List (BitVec 8)) (endPos : Nat) :
    ∀ (n : Nat) (s : SmState), smIter body endPos (n + 1) s = smStep body endPos (smIter body endPos n s)
  | 0, _ => rfl | n + 1, s => smIter_succ_right body endPos n (smStep body endPos s)

theorem smIter_lt_of_lt_rem (body : List (BitVec 8)) (endPos : Nat) :
    ∀ (n : Nat) (s : SmState), n < smRemSteps body endPos s →
      (smIter body endPos n s).pos < endPos ∧ smRemSteps body endPos (smIter body endPos n s) = smRemSteps body endPos s - n
  | 0, s, hn => by by_cases hp : s.pos < endPos <;> [exact ⟨hp, by simp [smIter]⟩; (rw [smRemSteps_done body hp] at hn; pm_omega)]
  | n + 1, s, hn => by
    by_cases hp : s.pos < endPos
    · rw [smRemSteps_step body hp] at hn; obtain ⟨hlt, hrem⟩ := smIter_lt_of_lt_rem body endPos n (smStep body endPos s) (by pm_omega); exact ⟨hlt, by rw [smIter, hrem, smRemSteps_step body hp]; pm_omega⟩
    · rw [smRemSteps_done body hp] at hn; pm_omega

theorem smIter_rem_eq_run (body : List (BitVec 8)) (endPos : Nat) :
    ∀ (k : Nat) (s : SmState), smRemSteps body endPos s = k → smIter body endPos k s = smRun body endPos s
  | 0, s, hk => by by_cases hp : s.pos < endPos <;> [(rw [smRemSteps_step body hp] at hk; pm_omega); rw [smIter, smRun_done body hp]]
  | k + 1, s, hk => by
    by_cases hp : s.pos < endPos
    · rw [smRemSteps_step body hp] at hk; rw [smIter, smRun_step body hp]; exact smIter_rem_eq_run body endPos k _ (by pm_omega)
    · rw [smRemSteps_done body hp] at hk; pm_omega

@[expose] def encMode : Nat → Nat | 0 => 0 | 1 => 1 | 2 => 102 | 3 => 104 | 4 => 114 | 5 => 108 | 6 => 117 | 7 => 120 | _ => 123
@[expose] def decMode : Nat → Nat | 0 => 0 | 1 => 1 | 102 => 2 | 104 => 3 | 114 => 4 | 108 => 5 | 117 => 6 | 120 => 7 | _ => 8
theorem decMode_encMode {m : Nat} (hm : m ≤ 8) : decMode (encMode m) = m := by have h : m < 9 := (by pm_omega); clear hm; revert h; decide +revert
theorem encMode_eq_zero_iff {m : Nat} (hm : m ≤ 8) : encMode m = 0 ↔ m = 0 := by have h : m < 9 := (by pm_omega); clear hm; revert h; decide +revert

/-! ### Registers and macro-free parser code blocks (`W = 0`) -/

abbrev rW     : Fin numRegs := ⟨2, by decide⟩
abbrev rMask  : Fin numRegs := ⟨3, by decide⟩
abbrev rPtr   : Fin numRegs := ⟨4, by decide⟩
abbrev rBuf   : Fin numRegs := ⟨5, by decide⟩
abbrev rRem   : Fin numRegs := ⟨6, by decide⟩
abbrev rEnd   : Fin numRegs := ⟨7, by decide⟩
abbrev rPos   : Fin numRegs := ⟨8, by decide⟩
abbrev rDepth : Fin numRegs := ⟨9, by decide⟩
abbrev rMode  : Fin numRegs := ⟨10, by decide⟩
abbrev rAcc   : Fin numRegs := ⟨11, by decide⟩
abbrev rShift : Fin numRegs := ⟨12, by decide⟩
abbrev t1     : Fin numRegs := ⟨13, by decide⟩
abbrev t2     : Fin numRegs := ⟨14, by decide⟩
abbrev t3     : Fin numRegs := ⟨15, by decide⟩

@[expose] def smFailCode : List (RAMInstr numRegs) :=
  [.const t2 1, .store regHp t2, .copy rPos rEnd, .const rAcc 0, .const rShift 0, .const rMode 0]
@[expose] def smSyncCode : List (RAMInstr numRegs) :=
  [.const t1 9, .bin .mul t1 t1 rPos, .bin .div t2 t1 rW, .bin .mod t1 t1 rW, .bin .sub rRem rW t1,
   .const t3 63, .bin .add rPtr t3 t3, .bin .add rPtr regHp rPtr, .load rPtr rPtr, .bin .add rPtr rPtr t2,
   .load rBuf rPtr, .bin .and rBuf rBuf rMask, .bin .shiftRight rBuf rBuf t1, .const t3 1, .bin .add rPtr rPtr t3]
@[expose] def fastReadCode : List (RAMInstr numRegs) :=
  [.bin .shiftRight t1 rBuf t3, .bin .shiftRight rBuf rBuf t2, .const t3 8, .bin .shiftLeft t3 rBuf t3, .bin .sub t1 t1 t3, .bin .sub rRem rRem t2]
@[expose] def slowReadCode : List (RAMInstr numRegs) :=
  [.load t1 rPtr, .bin .and t1 t1 rMask, .bin .add rPtr rPtr t3, .bin .sub t3 t2 rRem, .bin .shiftRight t2 t1 t3,
   .bin .shiftLeft t3 t2 t3, .bin .sub t1 t1 t3, .bin .shiftLeft t1 t1 rRem, .bin .or t1 rBuf t1, .copy rBuf t2,
   .const t2 9, .bin .add rRem rW rRem, .bin .sub rRem rRem t2, .const t3 1, .bin .shiftRight t1 t1 t3]
@[expose] def readByteBlock (o : Nat) : List (RAMInstr numRegs) :=
  [.const t3 1, .bin .add rPos rPos t3, .const t2 9] ++ iteCode (.lt t2 rRem) slowReadCode fastReadCode (o + 3)
@[expose] def contOkCode : List (RAMInstr numRegs) :=
  [.const t2 1, .const t3 7, .bin .shiftLeft t2 t2 t3, .bin .sub t1 t1 t2, .bin .shiftLeft t1 t1 rShift, .bin .or rAcc rAcc t1, .bin .add rShift rShift t3]
@[expose] def contArm (o : Nat) : List (RAMInstr numRegs) := .const t2 63 :: iteCode (.lt rShift t2) smFailCode contOkCode (o + 1)
@[expose] def mergeOvfPre : List (RAMInstr numRegs) :=
  [.const t2 63, .bin .sub t2 t2 rShift, .const t3 1, .bin .sub t2 t3 t2, .bin .sub t3 t1 t3, .bin .mul t2 t2 t3, .const t3 0]
@[expose] def mergeOvfFail : List (RAMInstr numRegs) := [.const t1 0, .const rMode 0, .const rAcc 0, .const rShift 0]
@[expose] def mergeOkCode : List (RAMInstr numRegs) := [.bin .shiftLeft t1 t1 rShift, .bin .or t1 rAcc t1, .const rAcc 0, .const rShift 0]
@[expose] def mergeShiftBlock (o : Nat) : List (RAMInstr numRegs) := mergeOvfPre ++ iteCode (.eq t2 t3) mergeOvfFail mergeOkCode (o + 7)
@[expose] def pushGroupCode : List (RAMInstr numRegs) := [.const t2 1, .bin .add rDepth rDepth t2, .bin .add t2 regHp rDepth, .store t2 t1]
@[expose] def skipFixedBy (o : Nat) : List (RAMInstr numRegs) := .bin .sub t3 rEnd rPos :: iteCode (.lt t3 t2) ([.bin .add rPos rPos t2] ++ smSyncCode) smFailCode (o + 1)
@[expose] def skipFixedDisp (o : Nat) : List (RAMInstr numRegs) :=
  [.const t2 5] ++ iteCode (.eq t3 t2) ([.const t2 8] ++ skipFixedBy (o + 3)) ([.const t2 4] ++ skipFixedBy (o + 30)) (o + 1)
@[expose] def skipScalarDisp (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.eq t3 rAcc) ([.const t2 2] ++ iteCode (.eq t3 t2) (skipFixedDisp (o + 3)) [.const t2 57, .bin .add rMode t2 t2] (o + 2)) [.const rMode 1] o
@[expose] def skipNonEndDisp (o : Nat) : List (RAMInstr numRegs) := .const t2 3 :: iteCode (.eq t3 t2) (skipScalarDisp (o + 2)) pushGroupCode (o + 1)
@[expose] def endGroupArm (o : Nat) : List (RAMInstr numRegs) :=
  [.bin .add t2 regHp rDepth, .load t2 t2] ++ iteCode (.eq t1 t2) smFailCode [.const t2 1, .bin .sub rDepth rDepth t2] (o + 2)
@[expose] def innerKeyDisp (o : Nat) : List (RAMInstr numRegs) :=
  .const t2 4 :: iteCode (.eq t3 t2) ([.const t2 50, .bin .add t2 t2 t2] ++ iteCode (.lt rDepth t2) smFailCode (skipNonEndDisp (o + 12)) (o + 4)) (endGroupArm (o + 83)) (o + 1)
@[expose] def knownUint32Arm (o : Nat) : List (RAMInstr numRegs) :=
  .copy rShift rAcc :: iteCode (.eq t3 rAcc) smFailCode [.const t2 49, .bin .add rMode t1 t2, .bin .add rMode rMode rMode] (o + 1)
@[expose] def knownBytesArm (o : Nat) : List (RAMInstr numRegs) :=
  [.copy rShift rAcc, .const t2 2] ++ iteCode (.eq t3 t2) smFailCode [.const t2 35, .bin .add t3 t1 t2, .const t2 3, .bin .mul rMode t3 t2] (o + 2)
@[expose] def knownTagDisp (o : Nat) : List (RAMInstr numRegs) :=
  [.const t2 1, .bin .shiftRight rShift t1 t2] ++ iteCode (.eq rShift t2) (knownBytesArm (o + 3)) (knownUint32Arm (o + 18)) (o + 2)
@[expose] def topKeyDisp (o : Nat) : List (RAMInstr numRegs) :=
  .const t2 6 :: iteCode (.lt t2 t1) (knownTagDisp (o + 2)) ([.const t2 4] ++ iteCode (.eq t3 t2) (skipNonEndDisp (o + 35)) smFailCode (o + 34)) (o + 1)
@[expose] def keyDisp (o : Nat) : List (RAMInstr numRegs) :=
  .const t2 7 :: iteCode (.lt t2 t1) smFailCode ([.const t2 32, .bin .shiftRight t2 t1 t2] ++
    iteCode (.eq t2 t3) smFailCode ([.const t2 7, .bin .and t3 t1 t2, .const t2 3, .bin .shiftRight t1 t1 t2, .const t2 6] ++
      iteCode (.lt t3 t2) smFailCode (iteCode (.lt rAcc rDepth) (topKeyDisp (o + 33)) (innerKeyDisp (o + 146)) (o + 32)) (o + 24)) (o + 11)) (o + 1)
@[expose] def valU32Code : List (RAMInstr numRegs) :=
  [.const t3 32, .bin .shiftLeft t3 t2 t3, .bin .sub t3 t3 t2, .bin .and t1 t1 t3, .bin .add t3 regHp rMode,
   .store t3 t2, .bin .add t3 t3 t2, .store t3 t1, .const rMode 0]
@[expose] def valScalarDisp (o : Nat) : List (RAMInstr numRegs) := .const t2 1 :: iteCode (.eq rMode t2) valU32Code [.const rMode 0] (o + 1)
@[expose] def valStoreSlice : List (RAMInstr numRegs) :=
  [.bin .add t3 regHp rMode, .const t2 1, .store t3 t2, .bin .add t3 t3 t2, .store t3 rPos, .bin .add t3 t3 t2, .store t3 t1, .const rMode 0]
@[expose] def valLenDisp (o : Nat) : List (RAMInstr numRegs) :=
  .bin .sub t3 rEnd rPos :: iteCode (.lt t3 t1) (valStoreSlice ++ iteCode (.eq t1 rMode) ([.bin .add rPos rPos t1] ++ smSyncCode) [] (o + 10)) smFailCode (o + 1)
@[expose] def valDisp (o : Nat) : List (RAMInstr numRegs) :=
  [.const t2 52, .bin .add t2 t2 t2] ++ iteCode (.lt t2 rMode) (valScalarDisp (o + 3)) (valLenDisp (o + 17)) (o + 2)
@[expose] def dispBlock (o : Nat) : List (RAMInstr numRegs) := iteCode (.eq rMode t3) (valDisp (o + 1)) (keyDisp (o + 54)) o
@[expose] def termArm (o : Nat) : List (RAMInstr numRegs) := iteCode (.eq rShift t3) (mergeShiftBlock (o + 1)) [] o ++ dispBlock (o + 19)
@[expose] def smBody (oB : Nat) : List (RAMInstr numRegs) :=
  readByteBlock oB ++ ([.const t2 7, .bin .shiftRight t2 t1 t2, .const t3 0] ++ iteCode (.eq t2 t3) (contArm (oB + 30)) (termArm (oB + 47)) (oB + 29))
@[expose] def smLoop (oL : Nat) : List (RAMInstr numRegs) := .branch (.eq rPos rEnd) (oL + 361 + 2) :: (smBody (oL + 1) ++ [.jump oL])
@[expose] def smValidInit : List (RAMInstr numRegs) :=
  [.const rPos 0, .store regHp rPos, .const rDepth 1, .const t2 50, .bin .add t2 t2 t2, .bin .add t2 t2 rDepth, .bin .add t2 regHp t2, .store t2 t3,
   .bin .add t2 t2 rDepth, .store t2 rPos, .bin .add t2 t2 rDepth, .store t2 rPos, .const t3 2, .bin .add t2 t2 t3, .store t2 rPos,
   .const t3 3, .bin .add t2 t2 t3, .store t2 rPos, .bin .add t2 t2 rDepth, .store t2 rDepth, .bin .add t2 t2 rDepth, .store t2 rPos,
   .const t3 7, .bin .add t2 t2 t3, .store t2 rPos, .bin .add t2 t2 rDepth, .store t2 rDepth, .bin .add t2 t2 rDepth, .store t2 rPos,
   .const t3 2, .bin .add t2 t2 t3, .store t2 rDepth, .bin .add t2 t2 rDepth, .store t2 rPos, .bin .add t2 t2 rDepth, .store t2 rPos,
   .bin .add t2 t2 rDepth, .store t2 rDepth, .bin .add t2 t2 rDepth, .store t2 rPos, .bin .add t2 t2 rDepth, .store t2 t1,
   .bin .sub rEnd rEnd rDepth, .const t3 9, .bin .div rEnd rEnd t3, .const t3 8, .bin .sub rEnd rEnd t3,
   .const rPos 1, .const rDepth 0, .const rMode 0, .const rAcc 0, .const rShift 0] ++ smSyncCode
@[expose] def smPostCheck (oP : Nat) : List (RAMInstr numRegs) :=
  [.load t1 regHp, .bin .add t1 t1 rMode, .bin .add t1 t1 rShift, .bin .add t1 t1 rDepth,
   .const t2 54, .bin .add t2 t2 t2, .bin .add t2 regHp t2, .load t3 t2, .const rShift 1, .bin .sub t3 rShift t3, .bin .add t1 t1 t3,
   .bin .add t2 t2 rShift, .load rPos t2, .bin .add t2 t2 rShift, .load t3 t2, .const t2 33, .bin .sub t2 t2 t3, .bin .add t1 t1 t2,
   .const t2 51, .bin .add t2 t2 t2, .bin .add t2 regHp t2, .load t3 t2, .bin .sub t3 rShift t3, .bin .add t1 t1 t3,
   .const t3 15, .bin .add t2 t2 t3, .load t3 t2, .bin .sub t3 rShift t3, .bin .add t1 t1 t3, .const t3 0] ++
  iteCode (.eq t1 t3) [.const rAcc 0] (smSyncCode ++ readByteBlock (oP + 48) ++ [.const t2 5, .bin .xor t1 t1 t2, .const t2 1, .bin .sub rAcc t2 t1]) (oP + 30)
@[expose] def smParseBlock (w dst o : Nat) : List (RAMInstr numRegs) :=
  [.const t1 1, .const t2 dst, .bin .add t2 regFp t2, .bin .add t2 t2 t1, .load t1 t2, .load rEnd t1, .const t2 1, .bin .add t1 t1 t2,
   .const rW w, .bin .sub rMask rW t2, .bin .shiftLeft t3 t2 rMask, .bin .sub rMask t3 t2, .bin .add rMask t3 rMask,
   .const t2 41, .bin .add t2 t2 t2, .bin .sub t2 t2 rEnd, .const t3 0] ++
  iteCode (.eq t2 t3) [.const rAcc 0]
    ([.load t3 t1, .bin .and t3 t3 rMask, .const t2 5, .bin .shiftRight t3 t3 t2, .const t2 15, .bin .and t3 t3 t2,
      .const t2 3, .bin .sub rPos t2 t3, .const t2 4, .bin .sub t2 t3 t2, .bin .add rPos rPos t2, .const t2 0] ++
      iteCode (.eq rPos t2) [.const rAcc 0] (smValidInit ++ smLoop (o + 102) ++ smPostCheck (o + 465)) (o + 32)) (o + 17)

@[simp] theorem smFailCode_length : smFailCode.length = 6 := rfl
@[simp] theorem smSyncCode_length : smSyncCode.length = 15 := rfl
@[simp] theorem fastReadCode_length : fastReadCode.length = 6 := rfl
@[simp] theorem slowReadCode_length : slowReadCode.length = 15 := rfl
@[simp] theorem readByteBlock_length (o : Nat) : (readByteBlock o).length = 26 := by simp [readByteBlock]
@[simp] theorem contOkCode_length : contOkCode.length = 7 := rfl
@[simp] theorem contArm_length (o : Nat) : (contArm o).length = 16 := by simp [contArm]
@[simp] theorem mergeOvfPre_length : mergeOvfPre.length = 7 := rfl
@[simp] theorem mergeOvfFail_length : mergeOvfFail.length = 4 := rfl
@[simp] theorem mergeOkCode_length : mergeOkCode.length = 4 := rfl
@[simp] theorem mergeShiftBlock_length (o : Nat) : (mergeShiftBlock o).length = 17 := by simp [mergeShiftBlock]
@[simp] theorem pushGroupCode_length : pushGroupCode.length = 4 := rfl
@[simp] theorem skipFixedBy_length (o : Nat) : (skipFixedBy o).length = 25 := by simp [skipFixedBy]
@[simp] theorem skipFixedDisp_length (o : Nat) : (skipFixedDisp o).length = 55 := by simp [skipFixedDisp]
@[simp] theorem skipScalarDisp_length (o : Nat) : (skipScalarDisp o).length = 63 := by simp [skipScalarDisp]
@[simp] theorem skipNonEndDisp_length (o : Nat) : (skipNonEndDisp o).length = 70 := by simp [skipNonEndDisp]
@[simp] theorem endGroupArm_length (o : Nat) : (endGroupArm o).length = 12 := by simp [endGroupArm]
@[simp] theorem innerKeyDisp_length (o : Nat) : (innerKeyDisp o).length = 95 := by simp [innerKeyDisp]
@[simp] theorem knownUint32Arm_length (o : Nat) : (knownUint32Arm o).length = 12 := by simp [knownUint32Arm]
@[simp] theorem knownBytesArm_length (o : Nat) : (knownBytesArm o).length = 14 := by simp [knownBytesArm]
@[simp] theorem knownTagDisp_length (o : Nat) : (knownTagDisp o).length = 30 := by simp [knownTagDisp]
@[simp] theorem topKeyDisp_length (o : Nat) : (topKeyDisp o).length = 112 := by simp [topKeyDisp]
@[simp] theorem keyDisp_length (o : Nat) : (keyDisp o).length = 241 := by simp [keyDisp]
@[simp] theorem valU32Code_length : valU32Code.length = 9 := rfl
@[simp] theorem valScalarDisp_length (o : Nat) : (valScalarDisp o).length = 13 := by simp [valScalarDisp]
@[simp] theorem valStoreSlice_length : valStoreSlice.length = 8 := rfl
@[simp] theorem valLenDisp_length (o : Nat) : (valLenDisp o).length = 35 := by simp [valLenDisp]
@[simp] theorem valDisp_length (o : Nat) : (valDisp o).length = 52 := by simp [valDisp]
@[simp] theorem dispBlock_length (o : Nat) : (dispBlock o).length = 295 := by simp [dispBlock]
@[simp] theorem termArm_length (o : Nat) : (termArm o).length = 314 := by simp [termArm]
@[simp] theorem smBody_length (oB : Nat) : (smBody oB).length = 361 := by simp [smBody]
@[simp] theorem smLoop_length (oL : Nat) : (smLoop oL).length = 363 := by simp [smLoop]
@[simp] theorem smValidInit_length : smValidInit.length = 67 := by simp [smValidInit]
@[simp] theorem smPostCheck_length (oP : Nat) : (smPostCheck oP).length = 78 := by simp [smPostCheck]
@[simp] theorem smParseBlock_length (w dst o : Nat) : (smParseBlock w dst o).length = 543 := by simp [smParseBlock]

/-! ### Zero wide bits (`SmallP N`) for `smParseBlock` -/

theorem smallP_iteCode {N : Nat} (cnd : RAMCond numRegs) (e t : List (RAMInstr numRegs)) (o : Nat)
    (he : SmallP N e) (ht : SmallP N t) (ho : o + (e.length + 2 + t.length) ≤ N) : SmallP N (iteCode cnd e t o) :=
  AutoCodec.Ite.smallP_iteCode cnd e t o he ht ho

theorem sp_smBody {N oB : Nat} (hN : 64 ≤ N) (ho : oB + 361 ≤ N) : SmallP N (smBody oB) := by smallp_auto
theorem sp_smParseBlock {N w dst o : Nat} (hN : 64 ≤ N) (hwN : w ≤ N) (hd : dst ≤ N) (ho : o + 543 ≤ N) : SmallP N (smParseBlock w dst o) := by
  smallp_auto
/-! ### State invariants, byte-reader, and dispatch proofs -/

section RamProofs

open Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec (SymRegs SymMem SymExpr SymState
  SafeAllObls TouchAllObls)

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

local macro "sm_ctx" c:ident : tactic =>
  `(tactic| (have _hw := ($c).hw; have _hfit := ($c).hfit; have _hB := ($c).hB; have _hend := ($c).hend))

@[expose] def SmBufSync (w x : Nat) (m0 : Nat → Nat) (pos : Nat) (c : RAMCfg numRegs) : Prop :=
  c.data.regs rPtr = x + 1 + (9 * pos) / w + 1 ∧
  c.data.regs rBuf = (m0 (x + 1 + (9 * pos) / w) &&& (2 ^ w - 1)) >>> ((9 * pos) % w) ∧
  c.data.regs rRem = w - (9 * pos) % w

@[expose] def SmRegKeep (c c' : RAMCfg numRegs) : Prop :=
  c'.data.regs regHp = c.data.regs regHp ∧ c'.data.regs regFp = c.data.regs regFp ∧
  c'.data.regs rW = c.data.regs rW ∧ c'.data.regs rMask = c.data.regs rMask ∧
  c'.data.regs rEnd = c.data.regs rEnd ∧ c'.data.regs rDepth = c.data.regs rDepth ∧
  c'.data.regs rMode = c.data.regs rMode ∧ c'.data.regs rAcc = c.data.regs rAcc ∧
  c'.data.regs rShift = c.data.regs rShift

theorem smBufSync_of_eq {w x pos : Nat} {m0 : Nat → Nat} {c c' : RAMCfg numRegs}
    (hb : SmBufSync w x m0 pos c) (h1 : c'.data.regs rPtr = c.data.regs rPtr)
    (h2 : c'.data.regs rBuf = c.data.regs rBuf) (h3 : c'.data.regs rRem = c.data.regs rRem) :
    SmBufSync w x m0 pos c' :=
  ⟨by rw [h1]; exact hb.1, by rw [h2]; exact hb.2.1, by rw [h3]; exact hb.2.2⟩

structure SmCtx (w : Nat) where
  hb0 : Nat
  fp : Nat
  hp : Nat
  x : Nat
  endPos : Nat
  ver : Nat
  q0 : Nat
  B : Nat
  m0 : Nat → Nat
  body : List (BitVec 8)
  hw : 64 ≤ w
  hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode body)
  hfit : Fits w (hp + 9 * body.length + 200)
  hB : hp + 127 ≤ B
  hend : endPos < body.length

def smSlotVal (ver x : Nat) (s : SmState) : Nat → Option Nat
  | 101 => some ver | 102 => some s.ctrOk | 103 => some s.ctrVal | 105 => some s.prevVal
  | 108 => some s.rkOk | 109 => some s.rkPos | 110 => some s.rkLen
  | 117 => some s.ctOk | 118 => some s.ctPos | 119 => some s.ctLen
  | 121 => some s.pqPos | 122 => some s.pqLen
  | 123 => some s.addrOk | 124 => some s.addrPos | 125 => some s.addrLen
  | 126 => some (x + 1) | _ => none

private theorem smSlotVal_ge {ver x k v : Nat} {s : SmState} (h : smSlotVal ver x s k = some v) :
    101 ≤ k ∧ k ≤ 126 := by unfold smSlotVal at h; split at h <;> simp_all

structure Core (C : SmCtx w) (s : SmState) (c : RAMCfg numRegs) : Prop where
  hq : c.queries = C.q0
  rHp : c.data.regs regHp = C.hp
  rFp : c.data.regs regFp = C.fp
  rW : c.data.regs rW = w
  rMask : c.data.regs rMask = 2 ^ w - 1
  rEnd : c.data.regs rEnd = C.endPos
  rPos : c.data.regs rPos = s.pos
  rDepth : c.data.regs rDepth = s.depth
  rMode : c.data.regs rMode = encMode s.mode
  rAcc : c.data.regs rAcc = s.acc
  rShift : c.data.regs rShift = s.shift
  hlow : ∀ a, a < C.hp → c.data.mem a = C.m0 a
  mErr : c.data.mem C.hp = s.err
  hslot : ∀ k v, smSlotVal C.ver C.x s k = some v → c.data.mem (C.hp + k) = v
  mStk : ∀ j, 1 ≤ j → j ≤ s.depth → c.data.mem (C.hp + j) = s.stk.getD (s.depth - j) 0

def Inv (C : SmCtx w) (s : SmState) (c : RAMCfg numRegs) : Prop :=
  Core C s c ∧ (s.pos < C.endPos → SmBufSync w C.x C.m0 s.pos c)

section InvHelpers
variable {C : SmCtx w} {s s' : SmState} {c c1 c' : RAMCfg numRegs}

private theorem smBuf_sym {x pos : Nat} {m0 : Nat → Nat} {regs : SymRegs numRegs}
    (hb : SmBufSync w x m0 pos c) (hr : c1.data.regs = SymRegs.eval regs c.data)
    (h1 : SymRegs.hasReg regs rPtr = false := by rfl)
    (h2 : SymRegs.hasReg regs rBuf = false := by rfl)
    (h3 : SymRegs.hasReg regs rRem = false := by rfl) : SmBufSync w x m0 pos c1 :=
  smBufSync_of_eq hb (csym_reg_keep hr rPtr h1) (csym_reg_keep hr rBuf h2) (csym_reg_keep hr rRem h3)

private theorem smRegKeep_sym {regs : SymRegs numRegs} {c0 : RAMCfg numRegs}
    (hk : SmRegKeep c0 c) (hr : c1.data.regs = SymRegs.eval regs c.data)
    (h1 : SymRegs.hasReg regs regHp = false := by rfl) (h2 : SymRegs.hasReg regs regFp = false := by rfl)
    (h3 : SymRegs.hasReg regs rW = false := by rfl) (h4 : SymRegs.hasReg regs rMask = false := by rfl)
    (h5 : SymRegs.hasReg regs rEnd = false := by rfl) (h6 : SymRegs.hasReg regs rDepth = false := by rfl)
    (h7 : SymRegs.hasReg regs rMode = false := by rfl) (h8 : SymRegs.hasReg regs rAcc = false := by rfl)
    (h9 : SymRegs.hasReg regs rShift = false := by rfl) : SmRegKeep c0 c1 :=
  ⟨(csym_reg_keep hr regHp h1).trans hk.1, (csym_reg_keep hr regFp h2).trans hk.2.1,
   (csym_reg_keep hr rW h3).trans hk.2.2.1, (csym_reg_keep hr rMask h4).trans hk.2.2.2.1,
   (csym_reg_keep hr rEnd h5).trans hk.2.2.2.2.1, (csym_reg_keep hr rDepth h6).trans hk.2.2.2.2.2.1,
   (csym_reg_keep hr rMode h7).trans hk.2.2.2.2.2.2.1, (csym_reg_keep hr rAcc h8).trans hk.2.2.2.2.2.2.2.1,
   (csym_reg_keep hr rShift h9).trans hk.2.2.2.2.2.2.2.2⟩

private theorem core_sym_upd {regs : SymRegs numRegs} (hc : Core C s c)
    (hq : c1.queries = c.queries) (hr : c1.data.regs = SymRegs.eval regs c.data)
    (hlow : ∀ a, a < C.hp → c1.data.mem a = C.m0 a) (herr : c1.data.mem C.hp = s'.err)
    (hslot : ∀ k v, smSlotVal C.ver C.x s' k = some v → c1.data.mem (C.hp + k) = v)
    (hstk : ∀ j, 1 ≤ j → j ≤ s'.depth → c1.data.mem (C.hp + j) = s'.stk.getD (s'.depth - j) 0)
    (hP : c1.data.regs rPos = s'.pos := by exact (csym_reg_keep (by assumption) rPos (by rfl)).trans (by rw [Core.rPos (by first | assumption | exact core_goto (by assumption) | exact core_goto (core_goto (by assumption)))]; try rfl))
    (hD : c1.data.regs rDepth = s'.depth := by exact (csym_reg_keep (by assumption) rDepth (by rfl)).trans (by rw [Core.rDepth (by first | assumption | exact core_goto (by assumption) | exact core_goto (core_goto (by assumption)))]; try rfl))
    (hMo : c1.data.regs rMode = encMode s'.mode := by exact (csym_reg_keep (by assumption) rMode (by rfl)).trans (by rw [Core.rMode (by first | assumption | exact core_goto (by assumption) | exact core_goto (core_goto (by assumption)))]; try rfl))
    (hA : c1.data.regs rAcc = s'.acc := by exact (csym_reg_keep (by assumption) rAcc (by rfl)).trans (by rw [Core.rAcc (by first | assumption | exact core_goto (by assumption) | exact core_goto (core_goto (by assumption)))]; try rfl))
    (hSh : c1.data.regs rShift = s'.shift := by exact (csym_reg_keep (by assumption) rShift (by rfl)).trans (by rw [Core.rShift (by first | assumption | exact core_goto (by assumption) | exact core_goto (core_goto (by assumption)))]; try rfl))
    (h1 : SymRegs.hasReg regs regHp = false := by rfl) (h2 : SymRegs.hasReg regs regFp = false := by rfl)
    (h3 : SymRegs.hasReg regs rW = false := by rfl) (h4 : SymRegs.hasReg regs rMask = false := by rfl)
    (h5 : SymRegs.hasReg regs rEnd = false := by rfl) : Core C s' c1 :=
  ⟨hq.trans hc.hq, (csym_reg_keep hr regHp h1).trans hc.rHp, (csym_reg_keep hr regFp h2).trans hc.rFp,
   (csym_reg_keep hr rW h3).trans hc.rW, (csym_reg_keep hr rMask h4).trans hc.rMask,
   (csym_reg_keep hr rEnd h5).trans hc.rEnd, hP, hD, hMo, hA, hSh, hlow, herr, hslot, hstk⟩

private theorem core_sym_reg {regs : SymRegs numRegs} (hc : Core C s c)
    (hq : c1.queries = c.queries) (hr : c1.data.regs = SymRegs.eval regs c.data)
    (hm : c1.data.mem = c.data.mem)
    (hP : c1.data.regs rPos = s'.pos := by exact (csym_reg_keep (by assumption) rPos (by rfl)).trans (by rw [Core.rPos (by first | assumption | exact core_goto (by assumption) | exact core_goto (core_goto (by assumption)))]; try rfl))
    (hD : c1.data.regs rDepth = s'.depth := by exact (csym_reg_keep (by assumption) rDepth (by rfl)).trans (by rw [Core.rDepth (by first | assumption | exact core_goto (by assumption) | exact core_goto (core_goto (by assumption)))]; try rfl))
    (hMo : c1.data.regs rMode = encMode s'.mode := by exact (csym_reg_keep (by assumption) rMode (by rfl)).trans (by rw [Core.rMode (by first | assumption | exact core_goto (by assumption) | exact core_goto (core_goto (by assumption)))]; try rfl))
    (hA : c1.data.regs rAcc = s'.acc := by exact (csym_reg_keep (by assumption) rAcc (by rfl)).trans (by rw [Core.rAcc (by first | assumption | exact core_goto (by assumption) | exact core_goto (core_goto (by assumption)))]; try rfl))
    (hSh : c1.data.regs rShift = s'.shift := by exact (csym_reg_keep (by assumption) rShift (by rfl)).trans (by rw [Core.rShift (by first | assumption | exact core_goto (by assumption) | exact core_goto (core_goto (by assumption)))]; try rfl))
    (herr : s'.err = s.err := by rfl)
    (hslotEq : smSlotVal C.ver C.x s' = smSlotVal C.ver C.x s := by rfl)
    (hstk : s'.depth = s.depth ∧ s'.stk = s.stk := by exact ⟨rfl, rfl⟩)
    (h1 : SymRegs.hasReg regs regHp = false := by rfl) (h2 : SymRegs.hasReg regs regFp = false := by rfl)
    (h3 : SymRegs.hasReg regs rW = false := by rfl) (h4 : SymRegs.hasReg regs rMask = false := by rfl)
    (h5 : SymRegs.hasReg regs rEnd = false := by rfl) : Core C s' c1 :=
  core_sym_upd hc hq hr
    (fun a ha => by rw [hm]; exact hc.hlow a ha) (by rw [hm, herr]; exact hc.mErr)
    (fun k v hv => by rw [hm]; exact hc.hslot k v (by rwa [← hslotEq]))
    (fun j hj1 hj2 => by rw [hm, hstk.1, hstk.2]; exact hc.mStk j hj1 (by rwa [← hstk.1]))
    hP hD hMo hA hSh h1 h2 h3 h4 h5

private theorem core_sym_ns {regs : SymRegs numRegs} (hc : Core C s c)
    (hq : c1.queries = c.queries) (hr : c1.data.regs = SymRegs.eval regs c.data)
    (hm : c1.data.mem = c.data.mem)
    (h1 : SymRegs.hasReg regs regHp = false := by rfl) (h2 : SymRegs.hasReg regs regFp = false := by rfl)
    (h3 : SymRegs.hasReg regs rW = false := by rfl) (h4 : SymRegs.hasReg regs rMask = false := by rfl)
    (h5 : SymRegs.hasReg regs rEnd = false := by rfl) (h6 : SymRegs.hasReg regs rPos = false := by rfl)
    (h7 : SymRegs.hasReg regs rDepth = false := by rfl) (h8 : SymRegs.hasReg regs rMode = false := by rfl)
    (h9 : SymRegs.hasReg regs rAcc = false := by rfl) (h10 : SymRegs.hasReg regs rShift = false := by rfl) :
    Core C s c1 :=
  core_sym_reg hc hq hr hm
    ((csym_reg_keep hr rPos h6).trans hc.rPos) ((csym_reg_keep hr rDepth h7).trans hc.rDepth)
    ((csym_reg_keep hr rMode h8).trans hc.rMode) ((csym_reg_keep hr rAcc h9).trans hc.rAcc)
    ((csym_reg_keep hr rShift h10).trans hc.rShift) rfl rfl ⟨rfl, rfl⟩ h1 h2 h3 h4 h5

private theorem core_goto {pc' : Nat} (h : Core C s c) : Core C s (goto c pc') :=
  ⟨h.hq, h.rHp, h.rFp, h.rW, h.rMask, h.rEnd, h.rPos, h.rDepth, h.rMode, h.rAcc, h.rShift, h.hlow, h.mErr, h.hslot, h.mStk⟩

private theorem buf_goto {x pos pc' : Nat} {m0 : Nat → Nat} (h : SmBufSync w x m0 pos c) : SmBufSync w x m0 pos (goto c pc') :=
  smBufSync_of_eq h rfl rfl rfl

private theorem inv_goto {pc' : Nat} (h : Inv C s c) : Inv C s (goto c pc') :=
  ⟨core_goto h.1, fun hlt => buf_goto (h.2 hlt)⟩

private theorem core_of_keep {pos' : Nat} (hc : Core C s c) (hq : c'.queries = c.queries)
    (hm : c'.data.mem = c.data.mem) (hpos : c'.data.regs rPos = pos') (hk : SmRegKeep c c') :
    Core C { s with pos := pos' } c' :=
  ⟨hq.trans hc.hq, hk.1.trans hc.rHp, hk.2.1.trans hc.rFp, hk.2.2.1.trans hc.rW, hk.2.2.2.1.trans hc.rMask,
   hk.2.2.2.2.1.trans hc.rEnd, hpos, hk.2.2.2.2.2.1.trans hc.rDepth, hk.2.2.2.2.2.2.1.trans hc.rMode,
   hk.2.2.2.2.2.2.2.1.trans hc.rAcc, hk.2.2.2.2.2.2.2.2.trans hc.rShift,
   fun a ha => by rw [hm]; exact hc.hlow a ha, by rw [hm]; exact hc.mErr,
   fun k v hv => by rw [hm]; exact hc.hslot k v hv, fun j hj1 hj2 => by rw [hm]; exact hc.mStk j hj1 hj2⟩

private theorem blk_at {b : List (RAMInstr numRegs)} {o1 o2 : Nat} (h : BlockAt p o1 b)
    (ho : o1 = o2 := by simp [List.length_cons, List.length_nil]; try pm_omega) : BlockAt p o2 b := ho ▸ h

private theorem da_ite (P : Prop) [Decidable P] (le lt : Nat) {cnd : RAMCond numRegs}
    {e t : List (RAMInstr numRegs)} {o o1 L T B : Nat} {Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o1 (iteCode cnd e t o1)) (hCnd : condHolds c cnd = true ↔ P)
    (hT : P → BlockAt p (o1 + le + 2) t → DetTAt (spec := spec) w M p (o1 + le + 2) lt (goto c (o1 + le + 2)) Post (T - 1) B)
    (hE : ¬ P → BlockAt p (o1 + 1) e → DetTAt (spec := spec) w M p (o1 + 1) le (goto c (o1 + 1)) Post (T - 2) B)
    (hPost : ∀ c1 pc', Post c1 → Post (goto c1 pc') := by
      intro _ _ h
      first
        | exact inv_goto h
        | exact ⟨core_goto h.1, buf_goto h.2.1, h.2.2.1, h.2.2.2⟩
        | exact h
        | exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
        | exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩)
    (hle : e.length = le := by simp) (hlt : t.length = lt := by simp)
    (ho : o1 = o := by simp [List.length_cons, List.length_nil, List.length_append]; try pm_omega)
    (hL : le + 2 + lt = L := by pm_omega) (hT1 : P → 1 ≤ T := by intro _; pm_omega) (hT2 : ¬ P → 2 ≤ T := by intro _; pm_omega) :
    DetTAt (spec := spec) w M p o L c Post T B := by
  by_cases hP : P
  · exact detTAt_ite_true1 hb (hCnd.mpr hP) (fun hbT => hle ▸ hlt ▸ hT hP (hle ▸ hbT)) ho (by rw [hle, hlt]; exact hL) (hT1 hP)
  · subst ho; exact detTAt_ite_false hb (Bool.eq_false_iff.mpr fun h => hP (hCnd.mp h))
      (fun hbE => hle ▸ detTAt_mono (hE hP hbE) (fun c1 h1 => hPost c1 _ h1) rfl le_rfl le_rfl) (by rw [hle, hlt]; exact hL) (hT2 hP)

private theorem da_sm_const_ite (P : Prop) [Decidable P] (v le lt : Nat) {cnd : RAMCond numRegs}
    {e t : List (RAMInstr numRegs)} {o o1 L T v1 v3 : Nat} {Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o1 (.const t2 v :: iteCode cnd e t (o1 + 1))) (hv : v < 64)
    (hc : Core C s c) (hBuf : SmBufSync w C.x C.m0 s.pos c) (ht1 : c.data.regs t1 = v1) (ht3 : c.data.regs t3 = v3)
    (hCnd : condHolds (exec (.const t2 v) c) cnd = true ↔ P)
    (hT : P → BlockAt p (o1 + 1 + le + 2) t → ∀ c1, Core C s c1 → SmBufSync w C.x C.m0 s.pos c1 →
      c1.data.regs t1 = v1 → c1.data.regs t2 = v → c1.data.regs t3 = v3 → DetTAt (spec := spec) w M p (o1 + 1 + le + 2) lt c1 Post (T - 2) C.B)
    (hE : ¬ P → BlockAt p (o1 + 2) e → ∀ c1, Core C s c1 → SmBufSync w C.x C.m0 s.pos c1 →
      c1.data.regs t1 = v1 → c1.data.regs t2 = v → c1.data.regs t3 = v3 → DetTAt (spec := spec) w M p (o1 + 2) le c1 Post (T - 3) C.B)
    (hPost : ∀ c1 pc', Post c1 → Post (goto c1 pc') := by
      intro _ _ h
      first
        | exact inv_goto h
        | exact ⟨core_goto h.1, buf_goto h.2.1, h.2.2.1, h.2.2.2⟩
        | exact h
        | exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
        | exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩)
    (hle : e.length = le := by simp) (hlt : t.length = lt := by simp) (ho : o1 = o := by pm_omega)
    (hL : 1 + (le + 2 + lt) = L := by pm_omega) (hT2 : P → 2 ≤ T := by intro _; pm_omega) (hT3 : ¬ P → 3 ≤ T := by intro _; pm_omega) :
    DetTAt (spec := spec) w M p o L c Post T C.B := by
  subst ho; have hb' : BlockAt p o1 ([.const t2 v] ++ iteCode cnd e t (o1 + 1)) := hb
  have hr : ∀ pc' (r : Fin numRegs), r ≠ t2 → (goto (exec (.const t2 v) c) pc').data.regs r = c.data.regs r :=
    fun _ _ hne => by simp only [goto, exec, set_regs, Function.update_of_ne hne]
  have ht2 : ∀ pc', (goto (exec (.const t2 v) c) pc').data.regs t2 = v := fun _ => by simp only [goto, exec, set_regs, Function.update_self]
  have hc' : ∀ pc', Core C s (goto (exec (.const t2 v) c) pc') := fun pc' =>
    ⟨hc.hq, (hr pc' regHp (by decide)).trans hc.rHp, (hr pc' regFp (by decide)).trans hc.rFp,
     (hr pc' rW (by decide)).trans hc.rW, (hr pc' rMask (by decide)).trans hc.rMask,
     (hr pc' rEnd (by decide)).trans hc.rEnd, (hr pc' rPos (by decide)).trans hc.rPos,
     (hr pc' rDepth (by decide)).trans hc.rDepth, (hr pc' rMode (by decide)).trans hc.rMode,
     (hr pc' rAcc (by decide)).trans hc.rAcc, (hr pc' rShift (by decide)).trans hc.rShift, hc.hlow, hc.mErr, hc.hslot, hc.mStk⟩
  have hB' : ∀ pc', SmBufSync w C.x C.m0 s.pos (goto (exec (.const t2 v) c) pc') :=
    fun pc' => smBufSync_of_eq hBuf (hr pc' rPtr (by decide)) (hr pc' rBuf (by decide)) (hr pc' rRem (by decide))
  have h1T : 1 ≤ T := by by_cases hP : P <;> [exact le_trans (by decide) (hT2 hP); exact le_trans (by decide) (hT3 hP)]
  refine detTAt_const t2 v hb'.left (fits64 C.hw (lt_trans hv (by decide))) ?_ (by pm_omega) h1T
  exact da_ite P le lt hb'.right hCnd
    (fun hP hbT => detTAt_reidx (hT hP hbT _ (hc' _) (hB' _) ((hr _ t1 (by decide)).trans ht1) (ht2 _) ((hr _ t3 (by decide)).trans ht3)) rfl rfl (by pm_omega))
    (fun hP hbE => detTAt_reidx (hE hP (by simpa only [List.length_singleton, Nat.add_assoc] using hbE) _ (hc' _) (hB' _) ((hr _ t1 (by decide)).trans ht1) (ht2 _) ((hr _ t3 (by decide)).trans ht3)) (by simp) rfl (by pm_omega))
    hPost hle hlt rfl (by pm_omega) (fun hP => by have := hT2 hP; pm_omega) (fun hP => by have := hT3 hP; pm_omega)

private theorem da_seq {o o1 la L tA T B : Nat} {Q Post : RAMCfg numRegs → Prop}
    (hA : DetTAt (spec := spec) w M p o1 la c Q tA B)
    (hB : ∀ c1, Q c1 → DetTAt (spec := spec) w M p (o1 + la) (L - la) c1 Post (T - tA) B)
    (ho : o1 = o := by pm_omega) (hla : la ≤ L := by pm_omega) (htA : tA ≤ T := by pm_omega) :
    DetTAt (spec := spec) w M p o L c Post T B := by
  subst ho; exact detTAt_seq (detTAt_mono hA hB rfl le_rfl le_rfl) hla htA

private theorem da_sm_setMode {o o1 L T md : Nat} {code : List (RAMInstr numRegs)}
    {regs : SymRegs numRegs} {sObl tObl : List (SymExpr numRegs)} {steps : Nat}
    (hb : BlockAt p o1 code) (hc : Core C s c) (hBuf : SmBufSync w C.x C.m0 s.pos c)
    (hrun : symExecC code (SymState.init numRegs) = some ⟨regs, .init, sObl, tObl, steps⟩)
    (hsafe : SafeAllObls w c.data sObl) (htch : TouchAllObls C.B c.data tObl)
    (hMo : ∀ (c1 : RAMCfg numRegs), c1.data.regs = SymRegs.eval regs c.data → c1.data.regs rMode = encMode md)
    (h1 : SymRegs.hasReg regs regHp = false := by rfl) (h2 : SymRegs.hasReg regs regFp = false := by rfl)
    (h3 : SymRegs.hasReg regs rW = false := by rfl) (h4 : SymRegs.hasReg regs rMask = false := by rfl)
    (h5 : SymRegs.hasReg regs rEnd = false := by rfl) (h6 : SymRegs.hasReg regs rPos = false := by rfl)
    (h7 : SymRegs.hasReg regs rDepth = false := by rfl) (h8 : SymRegs.hasReg regs rAcc = false := by rfl)
    (h9 : SymRegs.hasReg regs rShift = false := by rfl) (h10 : SymRegs.hasReg regs rPtr = false := by rfl)
    (h11 : SymRegs.hasReg regs rBuf = false := by rfl) (h12 : SymRegs.hasReg regs rRem = false := by rfl)
    (hL : steps = L := by rfl) (ho : o1 = o := by pm_omega) (hT : L ≤ T := by pm_omega) :
    DetTAt (spec := spec) w M p o L c (Inv C { s with mode := md }) T C.B :=
  detTAt_csym_ns_end hb hrun hsafe htch
    (fun _ hq hr hm => ⟨core_sym_reg hc hq hr hm
      ((csym_reg_keep hr rPos h6).trans hc.rPos) ((csym_reg_keep hr rDepth h7).trans hc.rDepth)
      (hMo _ hr) ((csym_reg_keep hr rAcc h8).trans hc.rAcc)
      ((csym_reg_keep hr rShift h9).trans hc.rShift) rfl rfl ⟨rfl, rfl⟩ h1 h2 h3 h4 h5,
      fun _ => smBuf_sym hBuf hr h10 h11 h12⟩) hL ho hT

private theorem da_sm_fail {o o1 T : Nat} {sRes : SmState} (hb : BlockAt p o1 smFailCode)
    (hc : Core C s c) (heq : smFail C.endPos s = sRes) (ho : o1 = o := by pm_omega) (hT : 6 ≤ T := by pm_omega) :
    DetTAt (spec := spec) w M p o 6 c (Inv C sRes) T C.B := by
  subst heq; sm_ctx C
  refine detTAt_csym_end hb (by csym_run_d smFailCode) (by pm_csym_safe []) (by pm_csym_touch [hc.rHp])
    (fun c1 hq1 hr1 hm1 => ?_) rfl ho hT
  csym_eval [hc.rHp] at hm1
  refine ⟨core_sym_upd hc hq1 hr1
    (fun a ha => by rw [hm1]; pm_upd_fast; exact hc.hlow a ha) (by rw [hm1, Function.update_self]; rfl)
    (fun k v hv => by have := smSlotVal_ge hv; rw [hm1]; pm_upd_fast; exact hc.hslot k v hv)
    (fun j hj1 hj2 => by rw [hm1]; pm_upd_fast; exact hc.mStk j hj1 hj2)
    (hP := by csym_reg hr1 [hc.rEnd, smFail]) (hMo := by csym_reg hr1 [smFail, encMode])
    (hA := by csym_reg hr1 [smFail]) (hSh := by csym_reg hr1 [smFail]),
    fun hlt => by simp [smFail] at hlt⟩

private theorem smSync_detTB (o : Nat) (hb : BlockAt p o smSyncCode) (hp x pos B : Nat)
    (m0 : Nat → Nat) (hw : 64 ≤ w) (hfh : Fits w (hp + 126)) (hfp : Fits w (9 * pos))
    (_hfptr : Fits w (x + 1 + (9 * pos) / w + 1)) (hsrc : x + 1 + (9 * pos) / w < hp) (hB : hp + 127 ≤ B) :
    DetTB (spec := spec) w M p o 15
      (fun c => c.data.regs regHp = hp ∧ c.data.regs rW = w ∧ c.data.regs rMask = 2 ^ w - 1 ∧
        c.data.regs rPos = pos ∧ c.data.mem (hp + 126) = x + 1 ∧ (∀ addr, addr < hp → c.data.mem addr = m0 addr))
      (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧ c'.data.regs rPos = pos ∧
        SmRegKeep c c' ∧ SmBufSync w x m0 pos c') 15 (fun _ => B) := by
  have hmod_lt : (9 * pos) % w < w := Nat.mod_lt _ (by pm_omega)
  refine detTAt_intro fun c ⟨hH, hW, hM, hP, hm126, hm⟩ => ?_
  have hmw : Fits w (c.data.mem (x + 1 + (9 * pos) / w) &&& (2 ^ w - 1)) := by
    rw [Fits, and_two_pow_sub_one]; exact Nat.mod_lt _ (Nat.two_pow_pos w)
  have hmem_src := hm _ hsrc; have h63 : (63 + 63 : Nat) = 126 := rfl
  have hdiv : (9 * pos) / w ≤ 9 * pos := Nat.div_le_self _ _
  have hw_f : Fits w w := Nat.lt_two_pow_self
  refine detTAt_csym_ns_end hb (by csym_run_d smSyncCode)
    (by pm_csym_safe [hH, hW, hM, hP, h63, hm126]; exact fits_mono hmw (Nat.shiftRight_le _ _))
    (by pm_csym_touch [hH, hW, hP, h63, hm126])
    (fun c1 hq1 hr1 hm1 => ⟨hq1, hm1, (csym_reg_keep hr1 rPos).trans hP,
      smRegKeep_sym ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hr1,
      ⟨by csym_reg hr1 [hH, hW, hP, h63, hm126],
       by csym_reg hr1 [hH, hW, hM, hP, h63, hm126, hmem_src],
       by csym_reg hr1 [hW, hP]⟩⟩)

private theorem da_sm_sync {o o1 T : Nat} (hb : BlockAt p o1 smSyncCode)
    (hpos : s.pos < C.body.length) (hc : Core C s c) (ho : o1 = o := by pm_omega) (hT : 15 ≤ T := by pm_omega) :
    DetTAt (spec := spec) w M p o 15 c (Inv C s) T C.B := by
  subst ho; have hw := C.hw; obtain ⟨_, _, hxh⟩ := blob_facts (by pm_omega : 0 < w) C.hBlob
  have hle_div : (9 * s.pos) / w ≤ (9 * C.body.length) / w := Nat.div_le_div_right (by pm_omega)
  exact sTBe (smSync_detTB o1 hb C.hp C.x s.pos C.B C.m0 hw (fits_mono C.hfit (by pm_omega))
      (fits_mono C.hfit (by pm_omega)) (fits_mono C.hfit (by pm_omega)) (by pm_omega) C.hB)
    ⟨hc.rHp, hc.rW, hc.rMask, hc.rPos, hc.hslot 126 _ rfl, hc.hlow⟩
    (fun _ ⟨hq, hm, hP, hk, hB'⟩ => ⟨core_of_keep hc hq hm hP hk, fun _ => hB'⟩) rfl rfl hT

private theorem da_sm_add_sync {o o1 T k : Nat} (r : Fin numRegs)
    (hb : BlockAt p o1 ([.bin .add rPos rPos r] ++ smSyncCode)) (hk : s.pos + k < C.body.length)
    (hc : Core C s c) (hrk : c.data.regs r = k) (ho : o1 = o := by pm_omega) (hT : 16 ≤ T := by pm_omega) :
    DetTAt (spec := spec) w M p o 16 c (Inv C { s with pos := s.pos + k }) T C.B := by
  subst ho; sm_ctx C
  refine detTAt_csym_ns 1 hb.left (by csym_run) (by pm_csym_safe [hc.rPos, hrk]) (by csym_eval [])
    (fun c1 hq1 hr1 hm1 => da_sm_sync hb.right hk
      (core_of_keep (pos' := s.pos + k) hc hq1 hm1 (by csym_reg hr1 [hc.rPos, hrk])
        (smRegKeep_sym ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hr1)) (by simp) (by pm_omega))

end InvHelpers

/-! ### Byte extraction & `readByte_detTB` -/

private theorem sb_byte_at {w hb hp x pos : Nat} {m0 : Nat → Nat} {body : List (BitVec 8)}
    (hw0 : 0 < w) (hBlob : BlobAt w m0 hb hp x (BitCodec.encode body))
    (hpos : pos < body.length) {t : Nat} (ht : t < 9) :
    sb w m0 (x + 1) (9 * pos + t) = (1 + 2 * (body.getD pos 0#8).toNat).testBit t := by
  have hgd : body.getD pos 0#8 = body[pos] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos, Option.getD_some]
  rw [sb_blob_fl hw0 hBlob _ (by pm_omega), ← gD_drop, ← fl_drop, List.drop_eq_getElem_cons hpos,
    ← enc_gD_fl (body[pos] :: body.drop (pos + 1)) (by simp; pm_omega), hgd, ← cons_lit (body[pos]) (body.drop (pos + 1)) t ht]

private theorem fast_extract_byte {w : Nat} (hw : 64 ≤ w) {m0 : Nat → Nat} {hb hp x pos : Nat}
    {body : List (BitVec 8)} (hBlob : BlobAt w m0 hb hp x (BitCodec.encode body))
    (hpos : pos < body.length) (hfast : 9 < w - (9 * pos) % w) :
    let buf := (m0 (x + 1 + (9 * pos) / w) &&& (2 ^ w - 1)) >>> ((9 * pos) % w)
    (buf >>> 1) - ((buf >>> 9) <<< 8) = (body.getD pos 0#8).toNat ∧ ((buf >>> 9) <<< 8) ≤ (buf >>> 1) := by
  have hw0 : 0 < w := by pm_omega
  set q := (9 * pos) / w; set r := (9 * pos) % w; set buf := (m0 (x + 1 + q) &&& (2 ^ w - 1)) >>> r
  have hsh : buf >>> 9 = (buf >>> 1) >>> 8 := by simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  refine ⟨?_, by rw [hsh, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; exact Nat.div_mul_le_self _ _⟩
  rw [show (buf >>> 1) - ((buf >>> 9) <<< 8) = (buf >>> 1) % 2 ^ 8 by
    rw [hsh, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.mod_eq_sub_mul_div, Nat.mul_comm]]
  apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_mod_two_pow]; by_cases hk8 : k < 8
  · have hrk : r + (1 + k) < w := by pm_omega
    have hdiv : q * w + r = 9 * pos := by rw [Nat.mul_comm]; exact Nat.div_add_mod (9 * pos) w
    obtain ⟨hd1, hd2⟩ := divmod_of_eq (n := 9 * pos + (1 + k)) (q := q) (r := r + (1 + k)) hw0 hrk (by pm_omega)
    simp only [hk8, decide_true, Bool.true_and, buf, Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_two_pow_sub_one, hrk, Bool.and_true]
    rw [show (m0 (x + 1 + q)).testBit (r + (1 + k)) = sb w m0 (x + 1) (9 * pos + (1 + k)) by unfold sb; rw [hd1, hd2],
      sb_byte_at hw0 hBlob hpos (by pm_omega), show 1 + k = k + 1 by pm_omega, Nat.testBit_succ,
      show (1 + 2 * (body.getD pos 0#8).toNat) / 2 = (body.getD pos 0#8).toNat by pm_omega]
  · simp only [hk8, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (body.getD pos 0#8).isLt (Nat.pow_le_pow_right (by norm_num) (by pm_omega)))).symm

private theorem slow_extract_byte {w : Nat} (hw : 64 ≤ w) {m0 : Nat → Nat} {hb hp x pos : Nat}
    {body : List (BitVec 8)} (hBlob : BlobAt w m0 hb hp x (BitCodec.encode body))
    (hpos : pos < body.length) (hslow : w - (9 * pos) % w ≤ 9) :
    let q := (9 * pos) / w; let r := (9 * pos) % w; let rem := w - r; let k := 9 - rem
    let buf := (m0 (x + 1 + q) &&& (2 ^ w - 1)) >>> r; let m1 := m0 (x + 1 + q + 1) &&& (2 ^ w - 1)
    let lo := m1 - ((m1 >>> k) <<< k); let field := buf ||| (lo <<< rem)
    (field >>> 1) = (body.getD pos 0#8).toNat ∧ field < 512 ∧ lo <<< rem < 512 ∧ ((m1 >>> k) <<< k) ≤ m1 := by
  have hw0 : 0 < w := by pm_omega
  have hr_lt : (9 * pos) % w < w := Nat.mod_lt _ hw0
  set q := (9 * pos) / w; set r := (9 * pos) % w; set rem := w - r; set k := 9 - rem
  set buf := (m0 (x + 1 + q) &&& (2 ^ w - 1)) >>> r; set m1 := m0 (x + 1 + q + 1) &&& (2 ^ w - 1)
  set lo := m1 - ((m1 >>> k) <<< k); set field := buf ||| (lo <<< rem)
  have hle_m1 : ((m1 >>> k) <<< k) ≤ m1 := by rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; exact Nat.div_mul_le_self _ _
  have hlo_eq : lo = m1 % 2 ^ k := by dsimp only [lo]; rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mod_eq_sub_mul_div, Nat.mul_comm]
  have hlo_sh : lo <<< rem < 512 := by
    rw [Nat.shiftLeft_eq]
    calc lo * 2 ^ rem < 2 ^ k * 2 ^ rem := Nat.mul_lt_mul_of_pos_right (by rw [hlo_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
      _ = 2 ^ 9 := by rw [← Nat.pow_add]; congr 1; pm_omega
      _ = 512 := by norm_num
  have hbuf_lt : buf < 2 ^ rem := by
    dsimp only [buf]; rw [Nat.shiftRight_eq_div_pow]; apply Nat.div_lt_of_lt_mul
    rw [← Nat.pow_add, show r + rem = w by pm_omega, and_two_pow_sub_one]; exact Nat.mod_lt _ (Nat.two_pow_pos w)
  have hfield_lt : field < 512 :=
    Nat.or_lt_two_pow (n := 9) (lt_of_lt_of_le hbuf_lt (le_trans (Nat.pow_le_pow_right (by norm_num) (by pm_omega)) (by norm_num))) hlo_sh
  have hfield_eq : field = 1 + 2 * (body.getD pos 0#8).toNat := by
    apply Nat.eq_of_testBit_eq; intro t; by_cases ht9 : t < 9
    · rw [← sb_byte_at hw0 hBlob hpos ht9]; dsimp only [field]; rw [Nat.testBit_or, Nat.testBit_shiftLeft]
      have hdiv : q * w + r = 9 * pos := by rw [Nat.mul_comm]; exact Nat.div_add_mod (9 * pos) w
      by_cases htr : t < rem
      · simp only [show ¬ (t ≥ rem) by pm_omega, decide_false, Bool.false_and, Bool.or_false, buf,
          Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true (show r + t < w by pm_omega), Bool.and_true]
        obtain ⟨hd1, hd2⟩ := divmod_of_eq (n := 9 * pos + t) (q := q) (r := r + t) hw0 (by pm_omega) (by pm_omega)
        unfold sb; rw [hd1, hd2]
      · have hge : t ≥ rem := by pm_omega
        rw [testBit_false_of_lt_pow hbuf_lt hge, Bool.false_or, decide_eq_true hge, Bool.true_and,
          hlo_eq, Nat.testBit_mod_two_pow, decide_eq_true (show t - rem < k by pm_omega), Bool.true_and]
        simp only [m1, Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true (show t - rem < w by pm_omega), Bool.and_true]
        obtain ⟨hd1, hd2⟩ := divmod_of_eq (n := 9 * pos + t) (q := q + 1) (r := t - rem) hw0 (by pm_omega) (by rw [Nat.add_mul]; pm_omega)
        unfold sb; rw [hd1, hd2, ← Nat.add_assoc]
    · have hb_lt : 1 + 2 * (body.getD pos 0#8).toNat < 512 := by have := (body.getD pos 0#8).isLt; pm_omega
      have hpow : 512 ≤ 2 ^ t := le_trans (by norm_num : 512 ≤ 2 ^ 9) (Nat.pow_le_pow_right (by norm_num) (by pm_omega))
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hfield_lt hpow), Nat.testBit_lt_two_pow (lt_of_lt_of_le hb_lt hpow)]
  exact ⟨by change field >>> 1 = _; rw [hfield_eq, Nat.shiftRight_eq_div_pow]; pm_omega, hfield_lt, hlo_sh, hle_m1⟩

private theorem w_add_9_fits {w : Nat} (hw : 64 ≤ w) {rem : Nat} (hrem : rem ≤ 9) : Fits w (w + rem) := by
  unfold Fits; have h1 : w - 1 < 2 ^ (w - 1) := Nat.lt_two_pow_self
  have h2 : 10 < 2 ^ (w - 1) := lt_of_lt_of_le (by decide : 10 < 2 ^ 63) (Nat.pow_le_pow_right (by norm_num) (by pm_omega))
  have h3 : 2 ^ w = 2 ^ (w - 1) + 2 ^ (w - 1) := by (conv_lhs => rw [show w = (w - 1) + 1 by pm_omega, Nat.pow_succ]); pm_omega
  pm_omega

private theorem shiftRight_add_eq (a m n : Nat) : (a >>> m) >>> n = a >>> (m + n) := by
  simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add]

theorem readByte_detTB (o : Nat) (hb : BlockAt p o (readByteBlock o))
    {hb0 hp x pos B : Nat} {m0 : Nat → Nat} {body : List (BitVec 8)}
    (hw : 64 ≤ w) (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode body))
    (hpos : pos < body.length) (hfit : Fits w (hp + 9 * body.length + 200)) (hB : hp ≤ B) :
    DetTB (spec := spec) w M p o 26
      (fun c => c.data.regs rW = w ∧ c.data.regs rMask = 2 ^ w - 1 ∧ c.data.regs rPos = pos ∧
        SmBufSync w x m0 pos c ∧ (∀ addr, addr < hp → c.data.mem addr = m0 addr))
      (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧ c'.data.regs rPos = pos + 1 ∧
        c'.data.regs t1 = (body.getD pos 0#8).toNat ∧ SmRegKeep c c' ∧ SmBufSync w x m0 (pos + 1) c')
      (if 9 < w - (9 * pos) % w then 10 else 20) (fun _ => B) := by
  have hw0 : 0 < w := by pm_omega
  obtain ⟨_, _, hxh⟩ := blob_facts hw0 hBlob
  have hr_lt : (9 * pos) % w < w := Nat.mod_lt _ hw0
  have hdiv_pos := Nat.div_add_mod (9 * pos) w
  refine detTAt_intro fun c ⟨hW, hM, hP, hB0, hlow⟩ => ?_
  refine detTAt_csym_ns 3 hb.left (by csym_run) (by pm_csym_safe [hP]) (by csym_eval [])
    (fun c1 hq1 hr1 hm1 => ?_) rfl rfl (by pm_omega) (by split_ifs <;> pm_omega)
  have hK1 := smRegKeep_sym ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hr1
  have hB1 := smBuf_sym hB0 hr1
  have hP1 : c1.data.regs rPos = pos + 1 := by csym_reg hr1 [hP]
  have ht2 : c1.data.regs t2 = 9 := by csym_reg hr1 []
  have ht3 : c1.data.regs t3 = 1 := by csym_reg hr1 []
  refine da_ite (9 < w - (9 * pos) % w) 15 6 hb.right (by simp [condHolds, ht2, hB1.2.2])
    (fun hfast hbF => by
      obtain ⟨hb_eq, hsub_le⟩ := fast_extract_byte hw hBlob hpos hfast
      obtain ⟨hdq, hdr⟩ := divmod_of_eq (n := 9 * (pos + 1)) (q := (9 * pos) / w) (r := (9 * pos) % w + 9) hw0 (by pm_omega) (by rw [Nat.mul_comm] at hdiv_pos ⊢; pm_omega)
      have hbuf_lt : ((m0 (x + 1 + (9 * pos) / w) &&& (2 ^ w - 1)) >>> ((9 * pos) % w)) < 2 ^ w := by
        rw [Nat.shiftRight_eq_div_pow]; refine lt_of_le_of_lt (Nat.div_le_self _ _) ?_; rw [and_two_pow_sub_one]; exact Nat.mod_lt _ (Nat.two_pow_pos w)
      refine detTAt_csym_ns_end hbF (by csym_run_d fastReadCode)
        (by csym_eval [ht2, ht3, hB1.2.1, hB1.2.2]
            and_intros; all_goals first
              | exact fits64 hw (by pm_omega) | exact fits_mono hbuf_lt (Nat.shiftRight_le _ _)
              | exact fits_mono hbuf_lt (le_trans hsub_le (Nat.shiftRight_le _ _)) | exact fits_mono Nat.lt_two_pow_self (by pm_omega))
        (by csym_eval []) (fun c2 hq2 hr2 hm2 =>
          ⟨hq2.trans hq1, hm2.trans hm1, (csym_reg_keep hr2 rPos).trans hP1,
           by csym_reg hr2 [ht2, ht3, hB1.2.1]; exact hb_eq, smRegKeep_sym hK1 hr2,
           ⟨by rw [hdq]; exact (csym_reg_keep hr2 rPtr).trans hB1.1,
            by csym_reg hr2 [ht2, hB1.2.1]; rw [hdq, hdr, shiftRight_add_eq],
            by csym_reg hr2 [ht2, hB1.2.2]; rw [hdr]; pm_omega⟩⟩) rfl rfl (by simp [hfast]))
    (fun hfast hbS => by
      have hslow : w - (9 * pos) % w ≤ 9 := by pm_omega
      obtain ⟨hb_eq, hfield_lt, _, hle_m1⟩ := slow_extract_byte hw hBlob hpos hslow
      have hdiv_comm : (9 * pos) / w * w + (9 * pos) % w = 9 * pos := by rw [Nat.mul_comm]; exact hdiv_pos
      obtain ⟨hdq, hdr⟩ := divmod_of_eq (n := 9 * (pos + 1)) (q := (9 * pos) / w + 1) (r := 9 - (w - (9 * pos) % w)) hw0 (by pm_omega) (by rw [Nat.add_mul]; pm_omega)
      have hptr_hp : x + 1 + (9 * pos) / w + 1 < hp := by
        have : (9 * (pos + 1)) / w ≤ (9 * body.length) / w := Nat.div_le_div_right (by pm_omega); rw [hdq] at this; pm_omega
      have hm1_eq : c1.data.mem (x + 1 + (9 * pos) / w + 1) = m0 (x + 1 + (9 * pos) / w + 1) := by rw [hm1]; exact hlow _ hptr_hp
      have hm1_lt : (m0 (x + 1 + (9 * pos) / w + 1) &&& (2 ^ w - 1)) < 2 ^ w := by rw [and_two_pow_sub_one]; exact Nat.mod_lt _ (Nat.two_pow_pos w)
      have hf_field := fits64 hw (lt_trans hfield_lt (by decide : 512 < 2 ^ 64))
      have hW1 := hK1.2.2.1.trans hW; have hM1 := hK1.2.2.2.1.trans hM
      refine detTAt_csym_ns_end hbS (by csym_run_d slowReadCode)
        (by csym_eval [hW1, hM1, ht2, ht3, hB1.1, hB1.2.1, hB1.2.2, hm1_eq]
            and_intros; all_goals first
              | exact fits64 hw (by pm_omega) | exact hm1_lt | exact hf_field
              | exact fits_mono hm1_lt (Nat.shiftRight_le _ _) | exact fits_mono hm1_lt hle_m1
              | exact fits_mono hm1_lt (Nat.sub_le _ _) | exact w_add_9_fits hw hslow
              | exact fits_mono Nat.lt_two_pow_self (by pm_omega) | exact fits_mono hfit (by pm_omega))
        (by pm_csym_touch [hB1.1])
        (fun c2 hq2 hr2 hm2 =>
          ⟨hq2.trans hq1, hm2.trans hm1, (csym_reg_keep hr2 rPos).trans hP1,
           by csym_reg hr2 [hM1, ht2, ht3, hB1.1, hB1.2.1, hB1.2.2, hm1_eq]; exact hb_eq, smRegKeep_sym hK1 hr2,
           ⟨by csym_reg hr2 [ht3, hB1.1]; pm_omega,
            by csym_reg hr2 [hM1, ht2, hB1.1, hB1.2.2, hm1_eq]; rw [hdq, hdr, ← Nat.add_assoc],
            by csym_reg hr2 [hW1, hB1.2.2]; pm_omega⟩⟩) rfl rfl (by simp [hfast]))
    (hle := slowReadCode_length) (hlt := fastReadCode_length) (hT1 := fun h => by simp [h]) (hT2 := fun h => by simp [h])

/-! ### Dispatch proofs (`skipFixedBy`, `skipNonEnd`, `valDisp`, `keyDisp`, `dispBlock`) -/

section Dispatch
variable {C : SmCtx w} {s s0 : SmState} {c : RAMCfg numRegs}

private theorem skipFixedBy_da (o : Nat) (hb : BlockAt p o (skipFixedBy o)) {k : Nat}
    (hs0 : s0.pos ≤ C.endPos) (hc : Core C s0 c) (ht2 : c.data.regs t2 = k) :
    DetTAt (spec := spec) w M p o 25 c
      (Inv C (if C.endPos - s0.pos < k then smFail C.endPos s0 else { s0 with pos := s0.pos + k }))
      (if C.endPos - s0.pos < k then 8 else 19) C.B := by
  have hb' : BlockAt p o ([.bin .sub t3 rEnd rPos] ++ iteCode (.lt t3 t2) ([.bin .add rPos rPos t2] ++ smSyncCode) smFailCode (o + 1)) := hb
  sm_ctx C
  refine detTAt_csym_ns 1 hb'.left (by csym_run) (by pm_csym_safe [hc.rEnd, hc.rPos]) (by csym_eval [])
    (fun c1 hq1 hr1 hm1 => ?_) rfl rfl (by pm_omega) (by split_ifs <;> pm_omega)
  have hc1 := core_sym_ns hc hq1 hr1 hm1
  have ht2' : c1.data.regs t2 = k := (csym_reg_keep hr1 t2).trans ht2
  have ht3' : c1.data.regs t3 = C.endPos - s0.pos := by csym_reg hr1 [hc.rEnd, hc.rPos]
  exact da_ite (C.endPos - s0.pos < k) 16 6 hb'.right (by simp [condHolds, ht3', ht2'])
    (fun hlt hbF => da_sm_fail hbF (core_goto hc1) (by rw [ite_eq_left hlt]) rfl (by simp [hlt]))
    (fun hlt hbA => by rw [ite_eq_right hlt]; exact da_sm_add_sync t2 hbA (by pm_omega) (core_goto hc1) ht2' rfl (by simp [hlt]))
    (hlt := smFailCode_length) (hT1 := fun h => by simp [h]) (hT2 := fun h => by simp [h])

private def skipNonEndTime (endPos p1 wt : Nat) : Nat :=
  if wt = 0 then 5 else if wt = 2 then 9 else if wt = 3 then 6
  else if wt = 5 then (if endPos - p1 < 4 then 19 else 30)
  else (if endPos - p1 < 8 then 20 else 31)

private theorem skipNonEnd_da (o : Nat) (hb : BlockAt p o (skipNonEndDisp o)) {tag wt : Nat}
    (hs0_pos : s0.pos ≤ C.endPos) (hs0_acc : s0.acc = 0) (hs0_depth : s0.depth < 100)
    (hwt : wt = 0 ∨ wt = 1 ∨ wt = 2 ∨ wt = 3 ∨ wt = 5)
    (hc : Core C s0 c) (hBuf : SmBufSync w C.x C.m0 s0.pos c) (ht1 : c.data.regs t1 = tag) (ht3 : c.data.regs t3 = wt) :
    DetTAt (spec := spec) w M p o 70 c (Inv C (smSkipNonEnd C.endPos s0.pos tag wt s0)) (skipNonEndTime C.endPos s0.pos wt) C.B := by
  have hTge : 5 ≤ skipNonEndTime C.endPos s0.pos wt := by unfold skipNonEndTime; split_ifs <;> pm_omega
  sm_ctx C
  refine da_sm_const_ite (wt = 3) 3 63 4 hb (by decide) hc hBuf ht1 ht3 (by simp [condHolds, exec, set_regs, ht3])
    (fun h3 hbP c1 hc1 hB1 ht1' _ _ => by
      subst h3
      refine detTAt_csym_end hbP (by csym_run_d pushGroupCode) (by pm_csym_safe [hc1.rHp, hc1.rDepth])
        (by pm_csym_touch [hc1.rHp, hc1.rDepth]) (fun c2 hq2 hr2 hm2 => ?_) rfl rfl (by simp [skipNonEndTime])
      csym_eval [hc1.rHp, hc1.rDepth, ht1'] at hm2
      refine ⟨core_sym_upd hc1 hq2 hr2
        (fun a ha => by rw [hm2]; pm_upd_fast; exact hc1.hlow a ha) (by rw [hm2]; pm_upd_fast; exact hc1.mErr)
        (fun k v hv => by have := smSlotVal_ge hv; rw [hm2]; pm_upd_fast; exact hc1.hslot k v hv)
        (fun j hj1 hj2 => by
          simp [smSkipNonEnd] at hj2 ⊢; rw [hm2]
          by_cases hjeq : j = s0.depth + 1
          · subst hjeq; simp [Function.update_self]
          · rw [Function.update_of_ne (by pm_omega), hc1.mStk j hj1 (by pm_omega),
              show s0.depth + 1 - j = (s0.depth - j) + 1 by pm_omega]; simp [List.getD])
        (hD := by csym_reg hr2 [hc1.rDepth, smSkipNonEnd, Nat.reduceEqDiff]),
        fun _ => smBuf_sym hB1 hr2⟩)
    (fun h3 hbSc c1 hc1 hB1 ht1' _ ht3' =>
      da_ite (wt = 0) 60 1 (hbSc : BlockAt p (o + 2) (skipScalarDisp (o + 2))) (by simp [condHolds, ht3', hc1.rAcc, hs0_acc])
        (fun h0 hbM1 => by
          subst h0; rw [show smSkipNonEnd C.endPos s0.pos tag 0 s0 = { s0 with mode := 1 } from rfl]
          exact da_sm_setMode (md := 1) hbM1 (core_goto hc1) (buf_goto hB1) (by csym_run)
            (by pm_csym_safe []) (by csym_eval []) (fun _ hr => by csym_reg hr [encMode]) (hT := by simp [skipNonEndTime]))
        (fun h0 hbE0 =>
          da_sm_const_ite (wt = 2) 2 55 2 (hbE0 : BlockAt p (o + 3) (.const t2 2 :: _))
            (by decide) (core_goto hc1) (buf_goto hB1) ht1' ht3' (by simp [condHolds, exec, set_regs, ht3'])
            (fun h2 hbM4 _ hc2 hB2 _ _ _ => by
              subst h2; rw [show smSkipNonEnd C.endPos s0.pos tag 2 s0 = { s0 with mode := 4 } from rfl]
              exact da_sm_setMode (md := 4) hbM4 hc2 hB2 (by csym_run)
                (by pm_csym_safe []) (by csym_eval []) (fun _ hr => by csym_reg hr [encMode]) (hT := by simp [skipNonEndTime]))
            (fun h2 hbFix _ hc2 hB2 ht1'' _ ht3'' => by
              have mkSkip : ∀ {oA T'} (k : Nat) (hk : k < 64) (hA : BlockAt p oA ([.const t2 k] ++ skipFixedBy (oA + 1)))
                  (heq : smSkipNonEnd C.endPos s0.pos tag wt s0 = if C.endPos - s0.pos < k then smFail C.endPos s0 else { s0 with pos := s0.pos + k })
                  (hTk : 1 + (if C.endPos - s0.pos < k then 8 else 19) ≤ T') {c3 : RAMCfg numRegs}, Core C s0 c3 →
                  DetTAt (spec := spec) w M p oA 26 c3 (Inv C (smSkipNonEnd C.endPos s0.pos tag wt s0)) T' C.B :=
                fun {_ _} k hk hA heq hTk {_} hc3 =>
                  detTAt_csym_ns 1 hA.left (by csym_run) (by pm_csym_safe []) (by csym_eval [])
                    (fun c4 hq4 hr4 hm4 => by
                      rw [heq]; exact detTAt_reidx (skipFixedBy_da _ hA.right hs0_pos (core_sym_ns hc3 hq4 hr4 hm4) (by csym_reg hr4 [])) (by simp) rfl (by pm_omega))
                    rfl rfl (by decide) (by split_ifs at hTk <;> pm_omega)
              refine da_sm_const_ite (wt = 5) 5 26 26 (hbFix : BlockAt p (o + 5) (skipFixedDisp (o + 5)))
                (by decide) hc2 hB2 ht1'' ht3'' (by simp [condHolds, exec, set_regs, ht3''])
                (fun h5 hb5 _ hc3 _ _ _ _ => mkSkip 4 (by decide) (by simpa only [Nat.add_assoc] using hb5) (by subst h5; rfl) (by simp [skipNonEndTime, h5]; split_ifs <;> pm_omega) hc3)
                (fun h5 hb1 _ hc3 _ _ _ _ => by have h1 : wt = 1 := (by pm_omega); exact mkSkip 8 (by decide) (by simpa only [Nat.add_assoc] using hb1) (by subst h1; rfl) (by simp [skipNonEndTime, h1]; split_ifs <;> pm_omega) hc3)
                (hT2 := fun h => by simp [skipNonEndTime, h]; split_ifs <;> pm_omega)
                (hT3 := fun h => by simp [skipNonEndTime, h0, h2, h3, h]; split_ifs <;> pm_omega))
            (hT2 := fun h => by simp [skipNonEndTime, h]) (hT3 := fun h => by simp [skipNonEndTime, h0, h, h3]; split_ifs <;> pm_omega))
        (hT1 := fun h => by simp [skipNonEndTime, h]) (hT2 := fun h => by simp [skipNonEndTime, h, h3]; split_ifs <;> pm_omega))
    (hlt := pushGroupCode_length)

private def valDispTime (endPos p1 val mode : Nat) : Nat :=
  if mode < 4 then (if mode = 1 then 7 else 16)
  else if endPos - p1 < val then 11 else if val = 0 then 15 else 32

private theorem smSlot_upd_slice {ver x p1 val hp k v : Nat} {s : SmState} {m : Nat → Nat}
    (hm48 : s.mode = 4 ∨ s.mode = 5 ∨ s.mode = 6 ∨ s.mode = 7 ∨ s.mode = 8)
    (hslot : ∀ k' v', smSlotVal ver x s k' = some v' → m (hp + k') = v') :
    let s0 := { s with pos := p1, acc := 0, shift := 0, mode := 0 }
    let sStored := if s.mode = 4 then s0 else if s.mode = 5 then { s0 with rkOk := 1, rkPos := p1, rkLen := val }
      else if s.mode = 6 then { s0 with ctOk := 1, ctPos := p1, ctLen := val }
      else if s.mode = 7 then { s0 with pqPos := p1, pqLen := val }
      else { s0 with addrOk := 1, addrPos := p1, addrLen := val }
    smSlotVal ver x sStored k = some v →
    Function.update (Function.update (Function.update m (hp + encMode s.mode) 1)
      (hp + (encMode s.mode + 1)) p1) (hp + (encMode s.mode + 2)) val (hp + k) = v := by
  intro s0 sStored hv
  rcases hm48 with hm | hm | hm | hm | hm <;>
    (simp only [sStored, s0, hm, encMode, Nat.reduceEqDiff, Nat.reduceAdd, ↓reduceIte] at hv ⊢
     unfold smSlotVal at hv; split at hv <;> cases hv <;> (pm_upd_fast; try exact hslot _ _ rfl))

private theorem smSlot_upd_u32 {ver x p1 val hp k v endPos : Nat} {s : SmState} {m : Nat → Nat}
    (hm23 : s.mode = 2 ∨ s.mode = 3)
    (hslot : ∀ k' v', smSlotVal ver x s k' = some v' → m (hp + k') = v')
    (hv : smSlotVal ver x (smFinishVal endPos p1 val s) k = some v) :
    Function.update (Function.update m (hp + encMode s.mode) 1)
      (hp + (encMode s.mode + 1)) (val % 2 ^ 32) (hp + k) = v := by
  rcases hm23 with hm | hm <;>
    (simp only [smFinishVal, hm, encMode, show (2 : Nat) < 4 by decide, show (3 : Nat) < 4 by decide,
      Nat.reduceEqDiff, Nat.reduceAdd, ↓reduceIte] at hv ⊢
     unfold smSlotVal at hv; split at hv <;> cases hv <;> (pm_upd_fast; try exact hslot _ _ rfl))

private theorem valDisp_da (o : Nat) (hb : BlockAt p o (valDisp o)) {p1 val : Nat}
    (hp1 : p1 ≤ C.endPos) (hdepth : s.depth ≤ 100) (hval : val < 2 ^ 64) (hmode1 : 1 ≤ s.mode) (hmode8 : s.mode ≤ 8)
    (hc : Core C { s with pos := p1, acc := 0, shift := 0 } c) (hBuf : SmBufSync w C.x C.m0 p1 c) (ht1 : c.data.regs t1 = val) :
    DetTAt (spec := spec) w M p o 52 c (Inv C (smFinishVal C.endPos p1 val s)) (valDispTime C.endPos p1 val s.mode) C.B := by
  let s1 := { s with pos := p1, acc := 0, shift := 0 }
  have hTge : 7 ≤ valDispTime C.endPos p1 val s.mode := by unfold valDispTime; split_ifs <;> pm_omega
  sm_ctx C
  refine detTAt_csym_ns 2 hb.left (by csym_run) (by pm_csym_safe []) (by csym_eval []) (fun c1 hq1 hr1 hm1 => ?_)
  have hc1 := core_sym_ns hc hq1 hr1 hm1; have hB1 := smBuf_sym hBuf hr1
  have ht1' : c1.data.regs t1 = val := (csym_reg_keep hr1 t1).trans ht1
  have ht2' : c1.data.regs t2 = 104 := by csym_reg hr1 []
  have hcond : condHolds c1 (.lt t2 rMode) = true ↔ ¬ s.mode < 4 := by
    simp only [condHolds, decide_eq_true_eq, ht2', hc1.rMode]
    rcases (show s.mode = 1 ∨ s.mode = 2 ∨ s.mode = 3 ∨ s.mode = 4 ∨ s.mode = 5 ∨ s.mode = 6 ∨ s.mode = 7 ∨ s.mode = 8 by pm_omega) with h | h | h | h | h | h | h | h <;> simp [h, encMode]
  refine da_ite (¬ s.mode < 4) 13 35 (blk_at hb.right (by simp)) hcond
    (fun hm4 hbLen => by
      have hm48 : s.mode = 4 ∨ s.mode = 5 ∨ s.mode = 6 ∨ s.mode = 7 ∨ s.mode = 8 := by pm_omega
      have henc_b : 108 ≤ encMode s.mode ∧ encMode s.mode ≤ 123 := by rcases hm48 with h | h | h | h | h <;> simp [h, encMode]
      have hbL : BlockAt p (o + 17) ([.bin .sub t3 rEnd rPos] ++
          iteCode (.lt t3 t1) (valStoreSlice ++ iteCode (.eq t1 rMode) ([.bin .add rPos rPos t1] ++ smSyncCode) [] (o + 17 + 10)) smFailCode (o + 17 + 1)) := blk_at hbLen (by pm_omega)
      refine detTAt_csym_ns 1 hbL.left (by csym_run) (by pm_csym_safe [hc1.rEnd, hc1.rPos]) (by csym_eval [])
        (fun c2 hq2 hr2 hm2 => ?_) rfl (by pm_omega) (by pm_omega) (by simp [valDispTime, hm4]; split_ifs <;> pm_omega)
      have hc2 := core_sym_ns hc1 hq2 hr2 hm2; have hB2 := smBuf_sym hB1 hr2
      have ht1'' : c2.data.regs t1 = val := (csym_reg_keep hr2 t1).trans ht1'
      have ht3'' : c2.data.regs t3 = C.endPos - p1 := by csym_reg hr2 [hc1.rEnd, hc1.rPos]
      refine da_ite (C.endPos - p1 < val) 26 6 hbL.right (by simp [condHolds, ht3'', ht1''])
        (fun hlt hbF => da_sm_fail hbF (core_goto hc2) (by unfold smFinishVal; dsimp only; rw [ite_eq_right hm4, ite_eq_left hlt]; cases s; rfl) rfl (by simp [valDispTime, hm4, hlt]))
        (fun hlt hbSt => by
          let sStored : SmState := let s0 := { s with pos := p1, acc := 0, shift := 0, mode := 0 }
            if s.mode = 4 then s0 else if s.mode = 5 then { s0 with rkOk := 1, rkPos := p1, rkLen := val }
            else if s.mode = 6 then { s0 with ctOk := 1, ctPos := p1, ctLen := val }
            else if s.mode = 7 then { s0 with pqPos := p1, pqLen := val } else { s0 with addrOk := 1, addrPos := p1, addrLen := val }
          have hFinEq : smFinishVal C.endPos p1 val s = { sStored with pos := p1 + val } := by
            rcases hm48 with hm | hm | hm | hm | hm <;> simp [smFinishVal, sStored, hm, hlt]
          have hSf : sStored.pos = p1 ∧ sStored.mode = 0 ∧ sStored.depth = s.depth ∧ sStored.acc = 0 ∧ sStored.shift = 0 ∧
              sStored.err = s.err ∧ sStored.stk = s.stk := by rcases hm48 with hm | hm | hm | hm | hm <;> simp [sStored, hm]
          refine detTAt_csym 8 hbSt.left (by csym_run_d valStoreSlice) (by pm_csym_safe [hc2.rHp, hc2.rMode])
            (by pm_csym_touch [hc2.rHp, hc2.rMode]) (fun c3 hq3 hr3 hm3 => ?_) rfl rfl (by pm_omega) (by simp [valDispTime, hm4, hlt]; split_ifs <;> pm_omega)
          csym_eval [hc2.rHp, hc2.rMode, hc2.rPos, ht1'', Nat.add_assoc, Nat.reduceAdd] at hm3
          have hB3 := smBuf_sym hB2 hr3; have ht1_3 : c3.data.regs t1 = val := (csym_reg_keep hr3 t1).trans ht1''
          have hc3 : Core C sStored c3 := core_sym_upd hc2 hq3 hr3
            (fun a ha => by rw [hm3]; pm_upd_fast; exact hc2.hlow a ha)
            (by rw [hSf.2.2.2.2.2.1, hm3]; pm_upd_fast; exact hc2.mErr)
            (fun k v hv => by rw [hm3]; exact smSlot_upd_slice hm48 hc2.hslot hv)
            (fun j hj1 hj2 => by rw [hSf.2.2.1] at hj2; rw [hSf.2.2.1, hSf.2.2.2.2.2.2, hm3]; pm_upd_fast; exact hc2.mStk j hj1 hj2)
            (hP := by rw [hSf.1]; exact (csym_reg_keep hr3 rPos).trans hc2.rPos)
            (hD := by rw [hSf.2.2.1]; exact (csym_reg_keep hr3 rDepth).trans hc2.rDepth)
            (hMo := by rw [hSf.2.1]; csym_reg hr3 [encMode])
            (hA := by rw [hSf.2.2.2.1]; exact (csym_reg_keep hr3 rAcc).trans hc2.rAcc)
            (hSh := by rw [hSf.2.2.2.2.1]; exact (csym_reg_keep hr3 rShift).trans hc2.rShift)
          refine da_ite (val = 0) 16 0 (blk_at hbSt.right (by simp)) (by simp [condHolds, ht1_3, hc3.rMode, hSf.2.1, encMode])
            (fun hv0 _ => detTAt_done (by
              subst hv0; rw [hFinEq, Nat.add_zero, show { sStored with pos := p1 } = sStored by rcases hm48 with hm | hm | hm | hm | hm <;> simp [sStored, hm]]
              exact inv_goto ⟨hc3, fun _ => by rw [hSf.1]; exact hB3⟩))
            (fun hv0 hbAS => detTAt_mono (da_sm_add_sync t1 hbAS (by rw [hSf.1]; pm_omega) (core_goto hc3) ht1_3 rfl (by simp [valDispTime, hm4, hlt, hv0]))
              (fun _ h => by rwa [hFinEq, ← hSf.1]) rfl le_rfl le_rfl)
            (hlt := rfl) (ho := by simp) (hT1 := fun h => by simp [valDispTime, hm4, h]) (hT2 := fun h => by simp [valDispTime, hm4, hlt, h]))
        (hlt := smFailCode_length) (hT1 := fun h => by simp [valDispTime, hm4, h]) (hT2 := fun h => by simp [valDispTime, hm4, h]; split_ifs <;> pm_omega))
    (fun hm4 hbSc => by
      have hm123 : s.mode = 1 ∨ s.mode = 2 ∨ s.mode = 3 := by pm_omega
      have hcond1 : condHolds (exec (.const t2 1) (goto c1 (o + 2 + 1))) (.eq rMode t2) = true ↔ s.mode = 1 := by
        simp only [condHolds, exec, set_regs, goto, Function.update_self, Function.update_of_ne (by decide : rMode ≠ t2), hc1.rMode, decide_eq_true_eq]
        rcases hm123 with h | h | h <;> simp [h, encMode]
      refine da_sm_const_ite (s := s1) (s.mode = 1) 1 9 1 (hbSc : BlockAt p (o + 3) (valScalarDisp (o + 3))) (by decide) (core_goto hc1) (buf_goto hB1) ht1' rfl hcond1
        (fun hm1 hbM0 _ hc2 hB2 _ _ _ => by
          rw [show smFinishVal C.endPos p1 val s = { s1 with mode := 0 } by simp [smFinishVal, hm1, s1]]
          exact da_sm_setMode (md := 0) hbM0 hc2 hB2 (by csym_run) (by pm_csym_safe []) (by csym_eval [])
            (fun _ hr => by csym_reg hr [encMode]) (hT := by simp [valDispTime, hm1]))
        (fun hm1 hbU32 c2 hc2 hB2 ht1_2 ht2_2 _ => by
          have hm23 : s.mode = 2 ∨ s.mode = 3 := by pm_omega
          have hsh32 : (1 : Nat) <<< 32 = 2 ^ 32 := Nat.one_shiftLeft 32
          have hand_mod : val &&& (2 ^ 32 - 1) = val % 2 ^ 32 := and_two_pow_sub_one val 32
          have hrm_b : 102 ≤ encMode s.mode ∧ encMode s.mode ≤ 104 := by rcases hm23 with h | h <;> simp [h, encMode]
          have hand_le : val &&& (2 ^ 32 - 1) < 2 ^ 64 := by rw [hand_mod]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
          refine detTAt_csym_end hbU32 (by csym_run_d valU32Code)
            (by pm_csym_safe [hc2.rHp, hc2.rMode, ht1_2, ht2_2, hsh32, s1]) (by pm_csym_touch [hc2.rHp, hc2.rMode, ht2_2, s1])
            (fun c3 hq3 hr3 hm3 => ?_) rfl rfl (by simp [valDispTime, show s.mode < 4 by pm_omega, hm1])
          csym_eval [hc2.rHp, hc2.rMode, ht1_2, ht2_2, hsh32, hand_mod, s1, Nat.add_assoc] at hm3
          have hOut : (smFinishVal C.endPos p1 val s).pos = p1 ∧ (smFinishVal C.endPos p1 val s).depth = s.depth ∧
              (smFinishVal C.endPos p1 val s).mode = 0 ∧ (smFinishVal C.endPos p1 val s).acc = 0 ∧ (smFinishVal C.endPos p1 val s).shift = 0 ∧
              (smFinishVal C.endPos p1 val s).err = s.err ∧ (smFinishVal C.endPos p1 val s).stk = s.stk := by rcases hm23 with h | h <;> simp [smFinishVal, h]
          refine ⟨core_sym_upd hc2 hq3 hr3
            (fun a ha => by rw [hm3]; pm_upd_fast; exact hc2.hlow a ha) (by rw [hOut.2.2.2.2.2.1, hm3]; pm_upd_fast; exact hc2.mErr)
            (fun k v hv => by rw [hm3]; exact smSlot_upd_u32 hm23 hc2.hslot hv)
            (fun j hj1 hj2 => by rw [hOut.2.1] at hj2; rw [hOut.2.1, hOut.2.2.2.2.2.2, hm3]; pm_upd_fast; exact hc2.mStk j hj1 hj2)
            (hP := by rw [hOut.1]; exact (csym_reg_keep hr3 rPos).trans hc2.rPos)
            (hD := by rw [hOut.2.1]; exact (csym_reg_keep hr3 rDepth).trans hc2.rDepth)
            (hMo := by rw [hOut.2.2.1]; csym_reg hr3 [encMode])
            (hA := by rw [hOut.2.2.2.1]; exact (csym_reg_keep hr3 rAcc).trans hc2.rAcc)
            (hSh := by rw [hOut.2.2.2.2.1]; exact (csym_reg_keep hr3 rShift).trans hc2.rShift),
            fun _ => by rw [hOut.1]; exact smBuf_sym hB2 hr3⟩)
        (hle := valU32Code_length) (hlt := rfl) (hT2 := fun h => by simp [valDispTime, h]) (hT3 := fun h => by simp [valDispTime, show s.mode < 4 by pm_omega, h]))
    (hle := valScalarDisp_length _) (hlt := valLenDisp_length _)

private def keyDispTime (endPos p1 key : Nat) (s0 : SmState) : Nat :=
  if key < 8 then 9 else if 0 < (key >>> 32) then 12
  else let wt := key &&& 7; let tag := key >>> 3
    if 5 < wt then 18
    else if s0.depth = 0 then
      if 6 < tag then (if wt = 4 then 23 else 18 + skipNonEndTime endPos p1 wt)
      else if tag = 2 ∨ tag = 3 then (if wt = 0 then 24 else 28) else (if wt = 2 then 27 else 30)
    else if wt = 4 then (if tag = s0.stk.headD 0 then 19 else 24)
    else if s0.depth = 100 then 25 else 18 + skipNonEndTime endPos p1 wt

private theorem wt_non4 {wt : Nat} (h6 : wt < 6) (h4 : wt ≠ 4) : wt = 0 ∨ wt = 1 ∨ wt = 2 ∨ wt = 3 ∨ wt = 5 := by interval_cases wt <;> simp_all

private theorem topKeyDisp_da (o : Nat) (hb : BlockAt p o (topKeyDisp o)) {tag wt : Nat}
    (hs0_pos : s0.pos ≤ C.endPos) (hs0_acc : s0.acc = 0) (hs0_sh : s0.shift = 0) (hs0_depth : s0.depth = 0)
    (htag1 : 1 ≤ tag) (htag_lt : tag < 2 ^ 32) (hwt6 : wt < 6)
    (hc : Core C s0 c) (hBuf : SmBufSync w C.x C.m0 s0.pos c) (ht1 : c.data.regs t1 = tag) (ht3 : c.data.regs t3 = wt) :
    DetTAt (spec := spec) w M p o 112 c
      (Inv C (if 6 < tag then if wt = 4 then smFail C.endPos s0 else smSkipNonEnd C.endPos s0.pos tag wt s0
         else if tag = 2 ∨ tag = 3 then if wt = 0 then { s0 with mode := tag } else smFail C.endPos s0
         else if wt = 2 then { s0 with mode := tag + 2 + 2 * (2 - tag) } else smFail C.endPos s0))
      (if 6 < tag then if wt = 4 then 10 else 5 + skipNonEndTime C.endPos s0.pos wt
       else if tag = 2 ∨ tag = 3 then if wt = 0 then 11 else 15 else if wt = 2 then 14 else 17) C.B := by
  have hs0_id : { s0 with shift := s0.acc } = s0 := by cases s0; dsimp only at hs0_acc hs0_sh ⊢; rw [hs0_acc, hs0_sh]
  sm_ctx C
  refine da_sm_const_ite (6 < tag) 6 30 79 hb (by decide) hc hBuf ht1 ht3 (by simp [condHolds, exec, set_regs, ht1])
    (fun h6 hbU _ hc1 hB1 ht1' _ ht3' =>
      da_sm_const_ite (wt = 4) 4 70 6 (hbU : BlockAt p _ (.const t2 4 :: _)) (by decide) hc1 hB1 ht1' ht3' (by simp [condHolds, exec, set_regs, ht3'])
        (fun h4 hbF _ hc2 _ _ _ _ => da_sm_fail hbF hc2 (by simp [h6, h4]) rfl (by simp [h6, h4]))
        (fun h4 hbS _ hc2 hB2 ht1'' _ ht3'' => by
          rw [ite_eq_left h6, ite_eq_right h4]
          exact detTAt_reidx (skipNonEnd_da _ hbS hs0_pos hs0_acc (by pm_omega) (wt_non4 hwt6 h4) hc2 hB2 ht1'' ht3'') rfl rfl (by simp [h6, h4]; pm_omega))
        (hle := skipNonEndDisp_length _) (hlt := smFailCode_length)
        (hT2 := fun h => by simp [h6, h]) (hT3 := fun h => by have : 5 ≤ skipNonEndTime C.endPos s0.pos wt := (by unfold skipNonEndTime; split_ifs <;> pm_omega); simp [h6, h]; pm_omega))
    (fun h6 hbKT c1 hc1 hB1 ht1' _ ht3' => by
      have hsr : tag >>> 1 < 2 ^ 64 := lt_of_le_of_lt (Nat.shiftRight_le _ _) (by pm_omega)
      refine detTAt_csym_ns 2 hbKT.left (by csym_run) (by pm_csym_safe [ht1']) (by csym_eval [])
        (fun c2 hq2 hr2 hm2 => ?_) rfl rfl (by pm_omega) (by simp [h6]; split_ifs <;> pm_omega)
      have hc2 : Core C { s0 with shift := tag >>> 1 } c2 := core_sym_reg hc1 hq2 hr2 hm2 (hSh := by csym_reg hr2 [ht1'])
      have hB2 := smBuf_sym hB1 hr2; have ht1_2 : c2.data.regs t1 = tag := (csym_reg_keep hr2 t1).trans ht1'
      have ht2_2 : c2.data.regs t2 = 1 := by csym_reg hr2 []
      have ht3_2 : c2.data.regs t3 = wt := (csym_reg_keep hr2 t3).trans ht3'
      have hcond23 : condHolds c2 (.eq rShift t2) = true ↔ tag = 2 ∨ tag = 3 := by
        simp only [condHolds, decide_eq_true_eq, hc2.rShift, ht2_2]
        rcases (show tag = 1 ∨ tag = 2 ∨ tag = 3 ∨ tag = 4 ∨ tag = 5 ∨ tag = 6 by pm_omega) with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      refine da_ite (tag = 2 ∨ tag = 3) 14 12 (blk_at hbKT.right (by simp)) hcond23
        (fun ht23 hbU32 => by
          have hbU : BlockAt p (o + 20) ([.copy rShift rAcc] ++ iteCode (.eq t3 rAcc) smFailCode [.const t2 49, .bin .add rMode t1 t2, .bin .add rMode rMode rMode] (o + 20 + 1)) := blk_at hbU32 (by pm_omega)
          refine detTAt_csym_ns 1 hbU.left (by csym_run) (by csym_eval []) (by csym_eval [])
            (fun c3 hq3 hr3 hm3 => ?_) rfl (by pm_omega) (by pm_omega) (by simp [h6, ht23]; split_ifs <;> pm_omega)
          have hc3 : Core C s0 c3 := hs0_id ▸ core_sym_reg hc2 hq3 hr3 hm3 (hSh := by csym_reg hr3 [hc2.rAcc])
          have hB3 := smBuf_sym hB2 hr3; have ht1_3 : c3.data.regs t1 = tag := (csym_reg_keep hr3 t1).trans ht1_2
          have ht3_3 : c3.data.regs t3 = wt := (csym_reg_keep hr3 t3).trans ht3_2
          refine da_ite (wt = 0) 6 3 hbU.right (by simp [condHolds, ht3_3, hc3.rAcc, hs0_acc])
            (fun h0 hbM => by
              simp only [h6, ht23, h0, ↓reduceIte]
              exact da_sm_setMode (md := tag) hbM (core_goto hc3) (buf_goto hB3) (by csym_run)
                (by pm_csym_safe [ht1_3]) (by csym_eval []) (fun _ hr => by csym_reg hr [ht1_3]; rcases ht23 with rfl | rfl <;> decide) (hT := by simp))
            (fun h0 hbF => da_sm_fail hbF (core_goto hc3) (by simp [h6, ht23, h0]) rfl (by simp [h6, ht23, h0]))
            (hle := smFailCode_length) (hlt := rfl) (hT1 := fun h => by simp [h6, ht23, h]) (hT2 := fun h => by simp [h6, ht23, h]))
        (fun ht23 hbBytes => by
          have htag1456 : tag = 1 ∨ tag = 4 ∨ tag = 5 ∨ tag = 6 := by pm_omega
          have hbB : BlockAt p (o + 5) ([.copy rShift rAcc, .const t2 2] ++ iteCode (.eq t3 t2) smFailCode [.const t2 35, .bin .add t3 t1 t2, .const t2 3, .bin .mul rMode t3 t2] (o + 5 + 2)) := blk_at hbBytes (by pm_omega)
          refine detTAt_csym_ns 2 hbB.left (by csym_run) (by pm_csym_safe []) (by csym_eval [])
            (fun c3 hq3 hr3 hm3 => ?_) rfl (by pm_omega) (by pm_omega) (by simp [h6, ht23]; split_ifs <;> pm_omega)
          have hc3 : Core C s0 c3 := hs0_id ▸ core_sym_reg hc2 hq3 hr3 hm3 (hSh := by csym_reg hr3 [hc2.rAcc])
          have hB3 := smBuf_sym hB2 hr3; have ht1_3 : c3.data.regs t1 = tag := (csym_reg_keep hr3 t1).trans ht1_2
          have ht2_3 : c3.data.regs t2 = 2 := by csym_reg hr3 []
          have ht3_3 : c3.data.regs t3 = wt := (csym_reg_keep hr3 t3).trans ht3_2
          refine da_ite (wt = 2) 6 4 hbB.right (by simp [condHolds, ht3_3, ht2_3])
            (fun h2 hbM => by
              simp only [h6, ht23, h2, ↓reduceIte]
              exact da_sm_setMode (md := tag + 2 + 2 * (2 - tag)) hbM (core_goto hc3) (buf_goto hB3) (by csym_run)
                (by pm_csym_safe [ht1_3]) (by csym_eval []) (fun _ hr => by csym_reg hr [ht1_3]; rcases htag1456 with rfl | rfl | rfl | rfl <;> decide) (hT := by simp))
            (fun h2 hbF => da_sm_fail hbF (core_goto hc3) (by simp [h6, ht23, h2]) rfl (by simp [h6, ht23, h2]))
            (hle := smFailCode_length) (hlt := rfl) (hT1 := fun h => by simp [h6, ht23, h]) (hT2 := fun h => by simp [h6, ht23, h]))
        (hle := knownBytesArm_length _) (hlt := knownUint32Arm_length _)
        (hT1 := fun h => by simp [h6, h]; split_ifs <;> pm_omega) (hT2 := fun h => by simp [h6, h]; split_ifs <;> pm_omega))
    (hle := knownTagDisp_length _) (hT2 := fun h => by simp [h]; split_ifs <;> pm_omega) (hT3 := fun h => by simp [h]; split_ifs <;> pm_omega)

private theorem innerKeyDisp_da (o : Nat) (hb : BlockAt p o (innerKeyDisp o)) {tag wt : Nat}
    (hs0_pos : s0.pos ≤ C.endPos) (hs0_acc : s0.acc = 0) (hs0_dpos : 0 < s0.depth) (hs0_dle : s0.depth ≤ 100)
    (hs0_stk : s0.stk.length = s0.depth) (hwt6 : wt < 6)
    (hc : Core C s0 c) (hBuf : SmBufSync w C.x C.m0 s0.pos c) (ht1 : c.data.regs t1 = tag) (ht3 : c.data.regs t3 = wt) :
    DetTAt (spec := spec) w M p o 95 c
      (Inv C (if wt = 4 then if tag = s0.stk.headD 0 then { s0 with depth := s0.depth - 1, stk := s0.stk.tail } else smFail C.endPos s0
         else if s0.depth = 100 then smFail C.endPos s0 else smSkipNonEnd C.endPos s0.pos tag wt s0))
      (if wt = 4 then if tag = s0.stk.headD 0 then 7 else 12
       else if s0.depth = 100 then 13 else 6 + skipNonEndTime C.endPos s0.pos wt) C.B := by
  sm_ctx C
  refine da_sm_const_ite (wt = 4) 4 80 12 hb (by decide) hc hBuf ht1 ht3 (by simp [condHolds, exec, set_regs, ht3])
    (fun h4 hbEG c1 hc1 hB1 ht1' _ _ => by
      have hbE : BlockAt p (o + 83) ([.bin .add t2 regHp rDepth, .load t2 t2] ++ iteCode (.eq t1 t2) smFailCode [.const t2 1, .bin .sub rDepth rDepth t2] (o + 83 + 2)) := by
        simpa only [endGroupArm, Nat.add_assoc] using hbEG
      have htop : c1.data.mem (C.hp + s0.depth) = s0.stk.headD 0 := by
        rw [hc1.mStk s0.depth hs0_dpos le_rfl, Nat.sub_self]; cases hs : s0.stk with | nil => simp [hs] at hs0_stk; pm_omega | cons _ _ => rfl
      refine detTAt_csym_ns 2 hbE.left (by csym_run) (by pm_csym_safe [hc1.rHp, hc1.rDepth])
        (by pm_csym_touch [hc1.rHp, hc1.rDepth]) (fun c2 hq2 hr2 hm2 => ?_) rfl (by pm_omega) (by pm_omega) (by simp [h4]; split_ifs <;> pm_omega)
      have hc2 := core_sym_ns hc1 hq2 hr2 hm2; have hB2 := smBuf_sym hB1 hr2
      have ht1_2 : c2.data.regs t1 = tag := (csym_reg_keep hr2 t1).trans ht1'
      have ht2_2 : c2.data.regs t2 = s0.stk.headD 0 := by csym_reg hr2 [hc1.rHp, hc1.rDepth, htop]
      refine da_ite (tag = s0.stk.headD 0) 6 2 hbE.right (by simp [condHolds, ht1_2, ht2_2])
        (fun hm_eq hbPop =>
          detTAt_csym_ns_end hbPop (by csym_run) (by pm_csym_safe [hc2.rDepth]) (by csym_eval [])
            (fun c3 hq3 hr3 hm3 => by
              simp only [h4, hm_eq, ↓reduceIte]
              exact ⟨core_sym_upd hc2 hq3 hr3
                (fun a ha => by rw [hm3]; exact hc2.hlow a ha) (by rw [hm3]; exact hc2.mErr)
                (fun k v hv => by rw [hm3]; exact hc2.hslot k v hv)
                (fun j hj1 hj2 => by
                  dsimp only at hj2 ⊢; rw [hm3, goto, hc2.mStk j hj1 (by pm_omega)]
                  cases hs : s0.stk with | nil => simp [hs] at hs0_stk; pm_omega | cons _ _ => simp only [List.tail_cons, show s0.depth - j = (s0.depth - 1 - j) + 1 by pm_omega, List.getD_cons_succ])
                (hD := by csym_reg hr3 [hc2.rDepth]),
                fun _ => smBuf_sym hB2 hr3⟩) rfl rfl (by simp [h4, hm_eq]))
        (fun hm_eq hbF => da_sm_fail hbF (core_goto hc2) (by simp only [h4, hm_eq, ↓reduceIte]) rfl (by simp only [h4, hm_eq, ↓reduceIte]; pm_omega))
        (hle := smFailCode_length) (hlt := rfl) (hT1 := fun h => by simp only [h4, h, ↓reduceIte]; pm_omega) (hT2 := fun h => by simp only [h4, h, ↓reduceIte]; pm_omega))
    (fun h4 hbN4 _ hc1 hB1 ht1' _ ht3' => by
      refine detTAt_csym_ns 2 hbN4.left (by csym_run) (by pm_csym_safe []) (by csym_eval [])
        (fun c2 hq2 hr2 hm2 => ?_) rfl rfl (by pm_omega) (by simp [h4]; split_ifs <;> pm_omega)
      have hc2 := core_sym_ns hc1 hq2 hr2 hm2; have hB2 := smBuf_sym hB1 hr2
      have ht1_2 : c2.data.regs t1 = tag := (csym_reg_keep hr2 t1).trans ht1'
      have ht2_2 : c2.data.regs t2 = 100 := by csym_reg hr2 []
      have ht3_2 : c2.data.regs t3 = wt := (csym_reg_keep hr2 t3).trans ht3'
      refine da_ite (s0.depth ≠ 100) 6 70 hbN4.right (by simp only [condHolds, decide_eq_true_eq, hc2.rDepth, ht2_2]; pm_omega)
        (fun hd hbS => by
          rw [ite_eq_right h4, ite_eq_right hd]
          exact detTAt_reidx (skipNonEnd_da (o + 12) (blk_at hbS (by simp)) hs0_pos hs0_acc (by pm_omega) (wt_non4 hwt6 h4) (core_goto hc2) (buf_goto hB2) ht1_2 ht3_2) (by simp) rfl (by simp [h4, hd]; pm_omega))
        (fun hd hbF => by have hd' : s0.depth = 100 := (by pm_omega); exact da_sm_fail hbF (core_goto hc2) (by simp [h4, hd']) rfl (by simp [h4, hd']))
        (hle := smFailCode_length) (hlt := skipNonEndDisp_length _)
        (hT1 := fun h => by simp [h4, h]; have : 5 ≤ skipNonEndTime C.endPos s0.pos wt := (by unfold skipNonEndTime; split_ifs <;> pm_omega); pm_omega)
        (hT2 := fun h => by have hd' : s0.depth = 100 := (by pm_omega); simp [h4, hd']))
    (hlt := endGroupArm_length _) (hT2 := fun h => by simp [h]; split_ifs <;> pm_omega) (hT3 := fun h => by simp [h]; split_ifs <;> pm_omega)

private theorem keyDisp_da (o : Nat) (hb : BlockAt p o (keyDisp o)) {p1 key : Nat}
    (hp1 : p1 ≤ C.endPos) (hdepth : s.depth ≤ 100) (hstk : s.stk.length = s.depth) (hkey : key < 2 ^ 64)
    (hc : Core C { s with pos := p1, acc := 0, shift := 0, mode := 0 } c)
    (hBuf : SmBufSync w C.x C.m0 p1 c) (ht1 : c.data.regs t1 = key) (ht3 : c.data.regs t3 = 0) :
    let s0 := { s with pos := p1, acc := 0, shift := 0, mode := 0 }
    DetTAt (spec := spec) w M p o 241 c (Inv C (smFinishKey C.endPos p1 key s)) (keyDispTime C.endPos p1 key s0) C.B := by
  intro s0; have hTge : 9 ≤ keyDispTime C.endPos p1 key s0 := by simp only [keyDispTime]; split_ifs <;> pm_omega
  sm_ctx C
  refine da_sm_const_ite (¬ key < 8) 7 6 232 hb (by decide) hc hBuf ht1 ht3
    (by simp only [condHolds, exec, set_regs, Function.update_self, Function.update_of_ne (by decide : t1 ≠ t2), ht1, decide_eq_true_eq]; pm_omega)
    (fun hk8 hb32 _ hc1 hB1 ht1' _ ht3' => by
      have hsr32 : key >>> 32 < 2 ^ 64 := lt_of_le_of_lt (Nat.shiftRight_le _ _) hkey
      refine detTAt_csym_ns 2 hb32.left (by csym_run) (by pm_csym_safe [ht1']) (by csym_eval []) (fun c2 hq2 hr2 hm2 => ?_)
      have hc2 := core_sym_ns hc1 hq2 hr2 hm2; have hB2 := smBuf_sym hB1 hr2
      have ht1_2 : c2.data.regs t1 = key := (csym_reg_keep hr2 t1).trans ht1'
      have ht2_2 : c2.data.regs t2 = key >>> 32 := by csym_reg hr2 [ht1']
      have ht3_2 : c2.data.regs t3 = 0 := (csym_reg_keep hr2 t3).trans ht3'
      refine da_ite (¬ 0 < key >>> 32) 6 222 (blk_at hb32.right (by simp)) (by simp only [condHolds, decide_eq_true_eq, ht2_2, ht3_2]; pm_omega)
        (fun hk32 hbSp => by
          have hk_lt32 : key < 2 ^ 32 := Nat.lt_of_div_eq_zero (by decide) (by rw [← Nat.shiftRight_eq_div_pow]; pm_omega)
          have htag1 : 1 ≤ key >>> 3 := by rw [Nat.shiftRight_eq_div_pow]; pm_omega
          have htag_lt : key >>> 3 < 2 ^ 32 := lt_of_le_of_lt (Nat.shiftRight_le _ _) hk_lt32
          have hand7 : key &&& 7 < 8 := by rw [show (7 : Nat) = 2 ^ 3 - 1 by decide, and_two_pow_sub_one]; exact Nat.mod_lt _ (by decide)
          refine detTAt_csym_ns 5 hbSp.left (by csym_run) (by pm_csym_safe [ht1_2]) (by csym_eval [])
            (fun c3 hq3 hr3 hm3 => ?_) rfl rfl (by pm_omega) (by simp only [keyDispTime, hk8, hk32, ↓reduceIte]; split_ifs <;> pm_omega)
          have hc3 := core_sym_ns hc2 hq3 hr3 hm3; have hB3 := smBuf_sym hB2 hr3
          have ht1_3 : c3.data.regs t1 = key >>> 3 := by csym_reg hr3 [ht1_2]
          have ht2_3 : c3.data.regs t2 = 6 := by csym_reg hr3 []
          have ht3_3 : c3.data.regs t3 = key &&& 7 := by csym_reg hr3 [ht1_2]
          refine da_ite (¬ 5 < key &&& 7) 6 209 (blk_at hbSp.right (by simp)) (by simp only [condHolds, decide_eq_true_eq, ht3_3, ht2_3]; pm_omega)
            (fun hwt5 hbD =>
              da_ite (s0.depth ≠ 0) 112 95 (blk_at hbD (by pm_omega) : BlockAt p (o + 32) (iteCode (.lt rAcc rDepth) (topKeyDisp (o + 33)) (innerKeyDisp (o + 146)) (o + 32)))
                (by simp only [condHolds, goto, decide_eq_true_eq, hc3.rAcc, hc3.rDepth]; dsimp only [s0]; pm_omega)
                (fun hd0 hbIn => by
                  dsimp only [smFinishKey]; rw [ite_eq_right hk8, ite_eq_right hk32, ite_eq_right hwt5, ite_eq_right hd0]
                  exact detTAt_reidx (innerKeyDisp_da (s0 := s0) (o + 146) (blk_at hbIn (by pm_omega)) hp1 rfl (by dsimp only [s0] at hd0 ⊢; pm_omega) hdepth hstk (by pm_omega) (core_goto (core_goto hc3)) (buf_goto (buf_goto hB3)) ht1_3 ht3_3)
                    (by pm_omega) rfl (by simp only [keyDispTime, s0, hk8, hk32, hwt5, hd0, ↓reduceIte]; split_ifs <;> pm_omega))
                (fun hd0 hbTop => by
                  have hd0' : s.depth = 0 := by dsimp only [s0] at hd0; pm_omega
                  dsimp only [smFinishKey]; rw [ite_eq_right hk8, ite_eq_right hk32, ite_eq_right hwt5, ite_eq_left hd0']
                  exact detTAt_reidx (topKeyDisp_da (o + 33) (blk_at hbTop (by pm_omega)) hp1 rfl rfl hd0' htag1 htag_lt (by pm_omega) (core_goto (core_goto hc3)) (buf_goto (buf_goto hB3)) ht1_3 ht3_3)
                    (by pm_omega) rfl (by simp only [keyDispTime, s0, hk8, hk32, hwt5, hd0', ↓reduceIte]; split_ifs <;> pm_omega))
                (hle := topKeyDisp_length _) (hlt := innerKeyDisp_length _)
                (hT1 := fun _ => by simp only [keyDispTime, s0, hk8, hk32, hwt5, ↓reduceIte]; split_ifs <;> pm_omega)
                (hT2 := fun _ => by simp only [keyDispTime, s0, hk8, hk32, hwt5, ↓reduceIte]; split_ifs <;> pm_omega))
            (fun hwt5 hbF => by have h5 : 5 < key &&& 7 := (by pm_omega); exact da_sm_fail hbF (core_goto hc3) (by simp [smFinishKey, hk8, hk32, h5]) rfl (by simp [keyDispTime, hk8, hk32, h5]))
            (hle := smFailCode_length) (hT1 := fun _ => by simp only [keyDispTime, hk8, hk32, ↓reduceIte]; split_ifs <;> pm_omega)
            (hT2 := fun h => by have h5 : 5 < key &&& 7 := (by pm_omega); simp [keyDispTime, hk8, hk32, h5]))
        (fun hk32 hbF => by have h32 : 0 < key >>> 32 := (by pm_omega); exact da_sm_fail hbF (core_goto hc2) (by simp [smFinishKey, hk8, h32]) rfl (by simp [keyDispTime, hk8, h32]))
        (hle := smFailCode_length) (hT1 := fun _ => by simp only [keyDispTime, hk8, ↓reduceIte]; split_ifs <;> pm_omega)
        (hT2 := fun h => by have h32 : 0 < key >>> 32 := (by pm_omega); simp [keyDispTime, hk8, h32]))
    (fun hk8 hbF _ hc1 _ _ _ _ => by have h8 : key < 8 := (by pm_omega); exact da_sm_fail hbF hc1 (by simp [smFinishKey, h8]) rfl (by simp [keyDispTime, h8]))
    (hle := smFailCode_length)

private theorem dispBlock_da (o : Nat) (hb : BlockAt p o (dispBlock o)) {p1 val : Nat}
    (hp1 : p1 ≤ C.endPos) (hdepth : s.depth ≤ 100) (hstk : s.stk.length = s.depth) (hmode8 : s.mode ≤ 8) (hval : val < 2 ^ 64)
    (hc : Core C { s with pos := p1, acc := 0, shift := 0 } c) (hBuf : SmBufSync w C.x C.m0 p1 c)
    (ht1 : c.data.regs t1 = val) (ht3 : c.data.regs t3 = 0) :
    let s1 := { s with pos := p1, acc := 0, shift := 0 }
    DetTAt (spec := spec) w M p o 295 c (Inv C (if s.mode = 0 then smFinishKey C.endPos p1 val s else smFinishVal C.endPos p1 val s))
      (if s.mode = 0 then 1 + keyDispTime C.endPos p1 val { s1 with mode := 0 } else 2 + valDispTime C.endPos p1 val s.mode) C.B := by
  intro s1
  refine da_ite (c := c) (s.mode = 0) 52 241 hb (by simp only [condHolds, decide_eq_true_eq, hc.rMode, ht3]; exact encMode_eq_zero_iff hmode8)
    (fun hm0 hbK => by
      have hs1_eq : { s with pos := p1, acc := 0, shift := 0, mode := 0 } = s1 := by cases s; dsimp only [s1] at hm0 ⊢; subst hm0; rfl
      rw [ite_eq_left hm0]
      exact detTAt_reidx (keyDisp_da (o + 54) (blk_at hbK (by pm_omega)) hp1 hdepth hstk hval (core_goto (hs1_eq.symm ▸ hc)) (buf_goto hBuf) ht1 ht3) (by pm_omega) rfl (by simp [hm0, s1]))
    (fun hm0 hbV => by
      rw [ite_eq_right hm0]; exact detTAt_reidx (valDisp_da (o + 1) hbV hp1 hdepth hval (by pm_omega) hmode8 (core_goto hc) (buf_goto hBuf) ht1) rfl rfl (by simp [hm0]))
    (hle := valDisp_length _) (hlt := keyDisp_length _) (hT1 := fun h => by simp [h]) (hT2 := fun h => by simp [h])

end Dispatch

/-! ### Potential-amortized body & loop (`smBody_da`, `smLoop_da`) -/

private def smRawBodyTime (w endPos : Nat) (body : List (BitVec 8)) (s : SmState) : Nat :=
  let b := (body.getD s.pos 0#8).toNat; let p1 := s.pos + 1; let tRead := if 9 < w - (9 * s.pos) % w then 10 else 20
  let s0 := { s with pos := p1, acc := 0, shift := 0, mode := 0 }
  if b < 128 then
    if s.shift = 0 then if s.mode = 0 then tRead + 6 + keyDispTime endPos p1 b s0 else tRead + 7 + valDispTime endPos p1 b s.mode
    else if s.shift = 63 ∧ 1 < b then tRead + 29
    else let val := s.acc ||| (b <<< s.shift); if s.mode = 0 then tRead + 19 + keyDispTime endPos p1 val s0 else tRead + 20 + valDispTime endPos p1 val s.mode
  else tRead + 14

private theorem read_word_pot {w pos p' endPos : Nat} (hw : 64 ≤ w) (hp1 : pos + 1 ≤ p') (hp' : p' ≤ endPos) :
    (if 9 < w - (9 * pos) % w then 10 else 20) ≤
      10 + 10 * (((9 * endPos) / w - (9 * pos) / w) - ((9 * endPos) / w - (9 * p') / w)) := by
  have hw0 : 0 < w := by pm_omega
  have hle1 : (9 * pos) / w ≤ (9 * (pos + 1)) / w := Nat.div_le_div_right (by pm_omega)
  have hle2 : (9 * (pos + 1)) / w ≤ (9 * p') / w := Nat.div_le_div_right (by pm_omega)
  have hle3 : (9 * p') / w ≤ (9 * endPos) / w := Nat.div_le_div_right (by pm_omega)
  by_cases hfast : 9 < w - (9 * pos) % w
  · rw [ite_eq_left hfast]; pm_omega
  · rw [ite_eq_right hfast]
    have hr_lt : (9 * pos) % w < w := Nat.mod_lt _ hw0
    have hdiv : (9 * pos) / w * w + (9 * pos) % w = 9 * pos := by rw [Nat.mul_comm]; exact Nat.div_add_mod (9 * pos) w
    obtain ⟨hdq, _⟩ := divmod_of_eq (n := 9 * (pos + 1)) (q := (9 * pos) / w + 1) (r := 9 - (w - (9 * pos) % w)) hw0 (by pm_omega) (by rw [Nat.add_mul]; pm_omega)
    pm_omega

private def smPotTail (endPos : Nat) (s : SmState) : Nat :=
  41 * (endPos - s.pos) + 4 * (if s.mode = 0 then 1 else 0) + 3 * (100 - s.depth) + 80 * (1 - s.err)

private theorem smPot_eq_tail (w endPos : Nat) (s : SmState) :
    smPot w endPos s = 10 * ((9 * endPos) / w - (9 * s.pos) / w) + 15 * (if s.shift = 0 then 0 else 1) + smPotTail endPos s := by
  unfold smPot smPotTail; pm_omega

private theorem smFinishVal_shift (endPos p1 val : Nat) (s : SmState) : (smFinishVal endPos p1 val s).shift = 0 := by unfold smFinishVal smFail; dsimp only; split_ifs <;> rfl
private theorem smSkipNonEnd_shift (endPos p1 tag wt : Nat) (s : SmState) (hs : s.shift = 0) : (smSkipNonEnd endPos p1 tag wt s).shift = 0 := by unfold smSkipNonEnd smFail; split_ifs <;> first | rfl | exact hs
private theorem smFinishKey_shift (endPos p1 key : Nat) (s : SmState) : (smFinishKey endPos p1 key s).shift = 0 := by unfold smFinishKey; dsimp only; split_ifs <;> first | rfl | exact smSkipNonEnd_shift _ _ _ _ _ rfl

private theorem finishVal_pot {endPos p1 val : Nat} {s : SmState} (tBase : Nat) (hp1 : p1 = s.pos + 1) (hle : p1 ≤ endPos)
    (herr : s.err = 0) (hmode1 : 1 ≤ s.mode) (hmode8 : s.mode ≤ 8) (htBase : tBase ≤ 17) :
    tBase + valDispTime endPos p1 val s.mode + 2 + smPotTail endPos (smFinishVal endPos p1 val s) ≤ smPotTail endPos s := by
  unfold smPotTail valDispTime smFinishVal smFail; dsimp only; split_ifs <;> dsimp only at * <;> pm_omega

private theorem skipNonEnd_pot {endPos p1 tag wt : Nat} {s : SmState} (tPre : Nat) (hp1 : p1 = s.pos + 1) (hle : p1 ≤ endPos)
    (herr : s.err = 0) (hmode0 : s.mode = 0) (hdepth : s.depth < 100) (htPre : tPre ≤ 34) (hwt : wt = 0 ∨ wt = 1 ∨ wt = 2 ∨ wt = 3 ∨ wt = 5) :
    tPre + skipNonEndTime endPos p1 wt + 2 + smPotTail endPos (smSkipNonEnd endPos p1 tag wt { s with pos := p1, acc := 0, shift := 0, mode := 0 }) ≤ smPotTail endPos s := by
  rcases hwt with rfl | rfl | rfl | rfl | rfl <;>
    (unfold smPotTail skipNonEndTime smSkipNonEnd smFail; simp only [hmode0, herr, ↓reduceIte]; split_ifs <;> (try dsimp only at *) <;> pm_omega)

private theorem finishKey_pot {endPos p1 key : Nat} {s : SmState} (tBase : Nat) (hp1 : p1 = s.pos + 1) (hle : p1 ≤ endPos)
    (herr : s.err = 0) (hmode0 : s.mode = 0) (hdepth : s.depth ≤ 100) (htBase : tBase ≤ 16) :
    tBase + keyDispTime endPos p1 key { s with pos := p1, acc := 0, shift := 0, mode := 0 } + 2 + smPotTail endPos (smFinishKey endPos p1 key s) ≤ smPotTail endPos s := by
  unfold keyDispTime smFinishKey; dsimp only
  split_ifs
  all_goals first
    | (have := skipNonEnd_pot (endPos := endPos) (p1 := p1) (tag := key >>> 3) (wt := key &&& 7) (s := s)
        (tBase + 18) hp1 hle herr hmode0 (by pm_omega) (by pm_omega) (wt_non4 (by pm_omega) (by assumption)); pm_omega)
    | (simp only [smPotTail, smFail]; split_ifs <;> pm_omega)

private theorem smRawBodyTime_le_pot {w endPos : Nat} (hw : 64 ≤ w) (body : List (BitVec 8))
    {s : SmState} (hpos : s.pos < endPos) (herr : s.err = 0) (hdepth : s.depth ≤ 100) (hmode8 : s.mode ≤ 8) :
    smRawBodyTime w endPos body s + 2 + smPot w endPos (smStep body endPos s) ≤ smPot w endPos s ∧
    smPot w endPos (smStep body endPos s) + 2 ≤ smPot w endPos s := by
  set s' := smStep body endPos s with hs'_def; obtain ⟨hbnd1, hbnd2⟩ := smStep_pos_bounds body hpos
  change s.pos < s'.pos at hbnd1; change s'.pos ≤ endPos at hbnd2
  set tRead := if 9 < w - (9 * s.pos) % w then 10 else 20
  have hread := read_word_pot hw (by pm_omega : s.pos + 1 ≤ s'.pos) hbnd2
  have hq1 : (9 * s.pos) / w ≤ (9 * s'.pos) / w := Nat.div_le_div_right (by pm_omega)
  have hq2 : (9 * s'.pos) / w ≤ (9 * endPos) / w := Nat.div_le_div_right (by pm_omega)
  have hword : tRead + 10 * ((9 * endPos) / w - (9 * s'.pos) / w) ≤ 10 + 10 * ((9 * endPos) / w - (9 * s.pos) / w) := by
    generalize (9 * s.pos) / w = qp at hread hq1 ⊢; generalize (9 * s'.pos) / w = qp' at hread hq1 hq2 ⊢; generalize (9 * endPos) / w = qe at hread hq2 ⊢; pm_omega
  suffices h : smRawBodyTime w endPos body s + 2 + smPot w endPos s' ≤ smPot w endPos s from ⟨h, by pm_omega⟩
  rw [smPot_eq_tail w endPos s', smPot_eq_tail w endPos s]
  suffices htail : ∀ q' q, tRead + q' ≤ 10 + q →
      smRawBodyTime w endPos body s + 2 + (q' + 15 * (if s'.shift = 0 then 0 else 1) + smPotTail endPos s') ≤
      q + 15 * (if s.shift = 0 then 0 else 1) + smPotTail endPos s from htail _ _ hword
  intro q' q hqq; dsimp only [smRawBodyTime]; set b := (body.getD s.pos 0#8).toNat; set p1 := s.pos + 1
  have hs'_eq : s' = (if b < 128 then if s.shift = 0 then if s.mode = 0 then smFinishKey endPos p1 b s else smFinishVal endPos p1 b s
      else if s.shift = 63 ∧ 1 < b then smFail endPos s else let val := s.acc ||| (b <<< s.shift); if s.mode = 0 then smFinishKey endPos p1 val s else smFinishVal endPos p1 val s
    else if s.shift = 63 then smFail endPos s else { s with pos := p1, acc := s.acc ||| ((b &&& 127) <<< s.shift), shift := s.shift + 7 }) := hs'_def
  rw [hs'_eq]; by_cases hb128 : b < 128
  · rw [ite_eq_left hb128, ite_eq_left hb128]; by_cases hsh0 : s.shift = 0
    · rw [ite_eq_left hsh0, ite_eq_left hsh0, ite_eq_left hsh0]; by_cases hm0 : s.mode = 0
      · rw [ite_eq_left hm0, ite_eq_left hm0, smFinishKey_shift, ite_eq_left rfl]; have := finishKey_pot (endPos := endPos) (p1 := p1) (key := b) (s := s) 16 rfl (by pm_omega) herr hm0 hdepth le_rfl; pm_omega
      · rw [ite_eq_right hm0, ite_eq_right hm0, smFinishVal_shift, ite_eq_left rfl]; have := finishVal_pot (endPos := endPos) (p1 := p1) (val := b) (s := s) 17 rfl (by pm_omega) herr (by pm_omega) hmode8 le_rfl; pm_omega
    · rw [ite_eq_right hsh0, ite_eq_right hsh0, ite_eq_right hsh0]; by_cases hovf : s.shift = 63 ∧ 1 < b
      · rw [ite_eq_left hovf, ite_eq_left hovf]; unfold smPotTail smFail; split_ifs <;> dsimp only at * <;> pm_omega
      · rw [ite_eq_right hovf, ite_eq_right hovf]; dsimp only; by_cases hm0 : s.mode = 0
        · rw [ite_eq_left hm0, ite_eq_left hm0, smFinishKey_shift, ite_eq_left rfl]; have := finishKey_pot (endPos := endPos) (p1 := p1) (key := s.acc ||| (b <<< s.shift)) (s := s) 14 rfl (by pm_omega) herr hm0 hdepth (by decide); pm_omega
        · rw [ite_eq_right hm0, ite_eq_right hm0, smFinishVal_shift, ite_eq_left rfl]; have := finishVal_pot (endPos := endPos) (p1 := p1) (val := s.acc ||| (b <<< s.shift)) (s := s) 15 rfl (by pm_omega) herr (by pm_omega) hmode8 (by decide); pm_omega
  · rw [ite_eq_right hb128, ite_eq_right hb128]; by_cases hsh63 : s.shift = 63
    · rw [ite_eq_left hsh63, ite_eq_right (show s.shift ≠ 0 by pm_omega)]; unfold smPotTail smFail; split_ifs <;> (try dsimp only at *) <;> pm_omega
    · rw [ite_eq_right hsh63]; dsimp only [p1, tRead] at hqq ⊢; unfold smPotTail; split_ifs at hqq ⊢ <;> (try dsimp only at *) <;> pm_omega

private theorem sub_128_eq_and_127 {b : Nat} (hge : 128 ≤ b) (hlt : b < 256) : b - 128 = b &&& 127 := by
  rw [show (127 : Nat) = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; pm_omega

private theorem smBody_da (oB : Nat) (hb : BlockAt p oB (smBody oB)) {C : SmCtx w} {s : SmState} {c : RAMCfg numRegs}
    (hpos : s.pos < C.endPos) (hinv_ex : ∃ m', SmInv C.body C.endPos m' s) (hSt : Inv C s c) :
    DetTAt (spec := spec) w M p oB 361 c (Inv C (smStep C.body C.endPos s))
      (smPot w C.endPos s - smPot w C.endPos (smStep C.body C.endPos s) - 2) C.B := by
  obtain ⟨_, hinv⟩ := hinv_ex; obtain ⟨vi, hvi9, hsh_vi, hvi0_acc⟩ := hinv.shift_wf
  have herr0 : s.err = 0 := by have := hinv.err_le; pm_omega
  have hdepth := hinv.depth_le.1; have hstk := hinv.depth_le.2
  have hmode8 := hinv.mode_le.1; have hacc64 := hinv.acc_lt
  have hw := C.hw; have hB := C.hB; have hend := C.hend; have hfit := C.hfit
  set b := (C.body.getD s.pos 0#8).toNat; set p1 := s.pos + 1; have hb256 : b < 256 := (C.body.getD s.pos 0#8).isLt
  have ⟨hpot1, _⟩ := smRawBodyTime_le_pot hw C.body hpos herr0 hdepth hmode8
  set T := smPot w C.endPos s - smPot w C.endPos (smStep C.body C.endPos s) - 2
  set tRead := if 9 < w - (9 * s.pos) % w then 10 else 20
  have hRawLe : smRawBodyTime w C.endPos C.body s ≤ T := by pm_omega
  have htRead_le : tRead + 14 ≤ T := by
    have hkd : ∀ k st, 9 ≤ keyDispTime C.endPos p1 k st := fun k st => by simp only [keyDispTime]; split_ifs <;> pm_omega
    have hvd : ∀ v m, 7 ≤ valDispTime C.endPos p1 v m := fun v m => by unfold valDispTime; split_ifs <;> pm_omega
    have _ := hkd b { s with pos := p1, acc := 0, shift := 0, mode := 0 }
    have _ := hkd (s.acc ||| (b <<< s.shift)) { s with pos := p1, acc := 0, shift := 0, mode := 0 }
    have _ := hvd b s.mode; have _ := hvd (s.acc ||| (b <<< s.shift)) s.mode
    dsimp only [smRawBodyTime, tRead, b, p1] at *; split_ifs at hRawLe ⊢ <;> pm_omega
  det_split hb [smBody] => [hbR, hbSh7, hbIte]
  refine sTB (readByte_detTB oB hbR (pos := s.pos) (B := C.B) hw C.hBlob (by pm_omega) hfit (by pm_omega))
    ⟨hSt.1.rW, hSt.1.rMask, hSt.1.rPos, hSt.2 hpos, hSt.1.hlow⟩
    (fun c1 ⟨hq1, hm1, hP1, ht1_1, hk1, hB1⟩ => ?_) rfl (by pm_omega) (by pm_omega)
  have hc1 := core_of_keep hSt.1 hq1 hm1 hP1 hk1
  have hsr7 : b >>> 7 < 2 ^ 64 := lt_of_le_of_lt (Nat.shiftRight_le _ _) (by pm_omega)
  refine detTAt_csym_ns 3 hbSh7 (by csym_run) (by pm_csym_safe [ht1_1]) (by csym_eval []) (fun c2 hq2 hr2 hm2 => ?_)
  have hc2 := core_sym_ns hc1 hq2 hr2 hm2; have hB2 := smBuf_sym hB1 hr2
  have ht1_2 : c2.data.regs t1 = b := (csym_reg_keep hr2 t1).trans ht1_1
  have ht2_2 : c2.data.regs t2 = b >>> 7 := by csym_reg hr2 [ht1_1, b]
  have ht3_2 : c2.data.regs t3 = 0 := by csym_reg hr2 []
  refine da_ite (b < 128) 16 314 hbIte (by simp only [condHolds, decide_eq_true_eq, ht2_2, ht3_2, Nat.shiftRight_eq_div_pow]; pm_omega)
    (fun hb128 hbTerm => by
      have hbTerm' : BlockAt p (oB + 47) (termArm (oB + 47)) := blk_at hbTerm (by pm_omega)
      det_split hbTerm' [termArm] => [hbSh, hbDisp]
      set sOut : SmState := if s.shift = 0 then { s with pos := p1, acc := 0, shift := 0 }
        else if s.shift = 63 ∧ 1 < b then { s with pos := p1, acc := 0, shift := 0, mode := 0 } else { s with pos := p1, acc := 0, shift := 0 }
      set vOut : Nat := if s.shift = 0 then b else if s.shift = 63 ∧ 1 < b then 0 else s.acc ||| (b <<< s.shift)
      set tSh : Nat := if s.shift = 0 then 1 else if s.shift = 63 ∧ 1 < b then 15 else 14
      have hsh_lt_of : ¬ (s.shift = 63 ∧ 1 < b) → b <<< s.shift < 2 ^ 64 := fun hovf => by
        rw [Nat.shiftLeft_eq]; by_cases hvi9' : vi = 9
        · rw [show s.shift = 63 by pm_omega]; exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by pm_omega : b ≤ 1)) (by norm_num)
        · exact lt_of_le_of_lt (Nat.mul_le_mul (by pm_omega : b ≤ 127) (Nat.pow_le_pow_right (by norm_num) (by pm_omega : s.shift ≤ 56))) (by norm_num)
      have hvOut_lt : vOut < 2 ^ 64 := by
        dsimp only [vOut]; split_ifs with h0 hovf
        · pm_omega
        · exact Nat.two_pow_pos 64
        · exact Nat.or_lt_two_pow hacc64 (hsh_lt_of hovf)
      let DispPre (c3 : RAMCfg numRegs) : Prop :=
        Core C { sOut with pos := p1, acc := 0, shift := 0 } c3 ∧ SmBufSync w C.x C.m0 p1 c3 ∧ c3.data.regs t1 = vOut ∧ c3.data.regs t3 = 0
      have hShDA : DetTAt (spec := spec) w M p (oB + 47) 19 (goto c2 (oB + 29 + 16 + 2)) DispPre tSh C.B :=
        da_ite (s.shift = 0) 17 0 hbSh (by simp [condHolds, hc2.rShift, ht3_2])
          (fun hsh0 _ => detTAt_done (by
            have hacc0 : s.acc = 0 := hvi0_acc (by pm_omega)
            have hs_eq : { sOut with pos := p1, acc := 0, shift := 0 } = { s with pos := p1 } := by
              dsimp only [sOut]; rw [ite_eq_left hsh0]; cases s; dsimp only at hacc0 hsh0 ⊢; subst hacc0 hsh0; rfl
            exact ⟨by rw [hs_eq]; exact core_goto (core_goto hc2), buf_goto (buf_goto hB2), by dsimp only [vOut]; rw [ite_eq_left hsh0]; exact ht1_2, ht3_2⟩))
          (fun hsh0 hbMSB => by
            det_split hbMSB [mergeShiftBlock] => [hbOvfPre, hbIteOvf]
            have hmul_le := Nat.mul_le_mul (show 1 - (63 - s.shift) ≤ 1 by pm_omega) (show b - 1 ≤ 127 by pm_omega)
            refine detTAt_csym_ns 7 hbOvfPre (by csym_run_d mergeOvfPre) (by pm_csym_safe [hc2.rShift, ht1_2]) (by csym_eval [])
              (fun c3 hq3 hr3 hm3 => ?_) rfl rfl (by pm_omega) (by dsimp only [tSh]; split_ifs <;> pm_omega)
            have hc3 := core_sym_ns hc2 hq3 hr3 hm3; have hB3 := smBuf_sym hB2 hr3
            have ht1_3 : c3.data.regs t1 = b := (csym_reg_keep hr3 t1).trans ht1_2
            have ht2_3 : c3.data.regs t2 = (1 - (63 - s.shift)) * (b - 1) := by csym_reg hr3 [hc2.rShift, ht1_2]
            have ht3_3 : c3.data.regs t3 = 0 := by csym_reg hr3 []
            refine da_ite (¬ (s.shift = 63 ∧ 1 < b)) 4 4 (blk_at hbIteOvf (by pm_omega)) (by simp only [condHolds, decide_eq_true_eq, ht2_3, ht3_3, Nat.mul_eq_zero]; pm_omega)
              (fun hovf hbOk => by
                have hv_lt : s.acc ||| (b <<< s.shift) < 2 ^ 64 := by dsimp only [vOut] at hvOut_lt; rwa [ite_eq_right hsh0, ite_eq_right hovf] at hvOut_lt
                have hsh_lt := hsh_lt_of hovf
                refine detTAt_csym_ns_end hbOk (by csym_run_d mergeOkCode) (by pm_csym_safe [hc3.rAcc, hc3.rShift, ht1_3]) (by csym_eval [])
                  (fun c4 hq4 hr4 hm4 => ?_) rfl rfl (by dsimp only [tSh]; simp [hsh0, hovf])
                simp only [DispPre, sOut, vOut, hsh0, hovf, ↓reduceIte]
                exact ⟨core_sym_reg hc3 hq4 hr4 hm4 (hA := by csym_reg hr4 []) (hSh := by csym_reg hr4 []),
                  smBuf_sym hB3 hr4, by csym_reg hr4 [hc3.rAcc, hc3.rShift, ht1_3], (csym_reg_keep hr4 t3).trans ht3_3⟩)
              (fun hovf hbFl => by
                have hovf' : s.shift = 63 ∧ 1 < b := Classical.byContradiction hovf
                refine detTAt_csym_ns_end hbFl (by csym_run_d mergeOvfFail) (by pm_csym_safe []) (by csym_eval [])
                  (fun c4 hq4 hr4 hm4 => ?_) rfl rfl (by dsimp only [tSh]; simp [hovf'])
                dsimp only [DispPre, sOut, vOut]; simp only [ite_eq_right hsh0, ite_eq_left hovf']
                exact ⟨core_sym_reg hc3 hq4 hr4 hm4 (hMo := by csym_reg hr4 [encMode]) (hA := by csym_reg hr4 []) (hSh := by csym_reg hr4 []),
                  smBuf_sym hB3 hr4, by csym_reg hr4 [], (csym_reg_keep hr4 t3).trans ht3_3⟩)
              (hle := mergeOvfFail_length) (hlt := mergeOkCode_length) (hT1 := fun h => by dsimp only [tSh]; simp [hsh0, h])
              (hT2 := fun h => by have h' : s.shift = 63 ∧ 1 < b := Classical.byContradiction h; dsimp only [tSh]; simp [h']))
          (hle := mergeShiftBlock_length _) (hlt := rfl) (hT1 := fun h => by dsimp only [tSh]; simp [h]) (hT2 := fun h => by dsimp only [tSh]; split_ifs <;> pm_omega)
      have hShLe : tSh ≤ T - tRead - 3 - 1 := by dsimp only [tSh, smRawBodyTime, tRead, b, p1] at hRawLe ⊢; rw [ite_eq_left hb128] at hRawLe; split_ifs at hRawLe ⊢ <;> pm_omega
      refine da_seq hShDA (fun c3 ⟨hc3, hB3, ht1_3, ht3_3⟩ => ?_) (by pm_omega) (by pm_omega) hShLe
      have hDisp := dispBlock_da (spec := spec) (M := M) (oB + 47 + 19) (blk_at hbDisp (by pm_omega)) (p1 := p1) (s := sOut) (by pm_omega)
        (by dsimp only [sOut]; split_ifs <;> exact hdepth) (by dsimp only [sOut]; split_ifs <;> exact hstk)
        (by dsimp only [sOut]; split_ifs <;> first | exact hmode8 | exact Nat.zero_le _) hvOut_lt hc3 hB3 ht1_3 ht3_3
      refine detTAt_reidx (detTAt_mono hDisp (fun c' h => ?_) rfl le_rfl le_rfl) (by pm_omega) (by pm_omega) ?_
      · dsimp only [smStep, sOut, vOut, b, p1] at h ⊢; rw [ite_eq_left hb128]
        have hFk (v : Nat) : smFinishKey C.endPos (s.pos + 1) v { s with pos := s.pos + 1, acc := 0, shift := 0 } = smFinishKey C.endPos (s.pos + 1) v s := by cases s; rfl
        have hFv (v : Nat) : smFinishVal C.endPos (s.pos + 1) v { s with pos := s.pos + 1, acc := 0, shift := 0 } = smFinishVal C.endPos (s.pos + 1) v s := by cases s; rfl
        have hFf : smFinishKey C.endPos (s.pos + 1) 0 { s with pos := s.pos + 1, acc := 0, shift := 0, mode := 0 } = smFail C.endPos s := by cases s; rfl
        by_cases hsh0 : s.shift = 0
        · simp only [ite_eq_left hsh0] at h ⊢; rwa [hFk, hFv] at h
        · simp only [ite_eq_right hsh0] at h ⊢; by_cases hovf : s.shift = 63 ∧ 1 < (C.body.getD s.pos 0#8).toNat
          · simp only [ite_eq_left hovf, ↓reduceIte] at h ⊢; rwa [hFf] at h
          · simp only [ite_eq_right hovf] at h ⊢; rwa [hFk, hFv] at h
      · have hk0 (st : SmState) : keyDispTime C.endPos (s.pos + 1) 0 st = 9 := rfl
        dsimp only [smRawBodyTime, sOut, vOut, tSh, b, p1] at hRawLe ⊢; rw [ite_eq_left hb128] at hRawLe
        by_cases hsh0 : s.shift = 0
        · simp only [ite_eq_left hsh0] at hRawLe ⊢; split_ifs at hRawLe ⊢ <;> pm_omega
        · simp only [ite_eq_right hsh0] at hRawLe ⊢; by_cases hovf : s.shift = 63 ∧ 1 < (C.body.getD s.pos 0#8).toNat
          · simp only [ite_eq_left hovf, ↓reduceIte, hk0] at hRawLe ⊢; split_ifs at hRawLe ⊢ <;> pm_omega
          · simp only [ite_eq_right hovf] at hRawLe ⊢; split_ifs at hRawLe ⊢ <;> pm_omega)
    (fun hb128 hbCont =>
      da_sm_const_ite (s.shift ≠ 63) 63 6 7 hbCont (by decide) (core_goto hc2) (buf_goto hB2) ht1_2 ht3_2
        (by simp only [condHolds, exec, set_regs, goto, Function.update_self, Function.update_of_ne (by decide : rShift ≠ t2), hc2.rShift, decide_eq_true_eq]; pm_omega)
        (fun hsh63 hbOk _ hc3 hB3 ht1_3 _ _ => by
          have hsub128 := sub_128_eq_and_127 (by pm_omega) hb256
          have hor64 : s.acc ||| ((b &&& 127) <<< s.shift) < 2 ^ 64 := hsh_vi ▸ (bv64_or_chunk (b := b) hacc64 hvi9 (by pm_omega)).2
          have hsh_lt64 : (b &&& 127) <<< s.shift < 2 ^ 64 := by
            rw [hsh_vi, Nat.shiftLeft_eq]; exact lt_of_le_of_lt (Nat.mul_le_mul Nat.and_le_right (Nat.pow_le_pow_right (by norm_num) (by pm_omega : 7 * vi ≤ 56))) (by norm_num)
          have h128 : (1 : Nat) <<< 7 = 128 := rfl; have hand127 : b &&& 127 ≤ 127 := Nat.and_le_right
          refine detTAt_csym_ns_end hbOk (by csym_run_d contOkCode)
            (by pm_csym_safe [hc3.rAcc, hc3.rShift, ht1_3, h128, hsub128])
            (by csym_eval []) (fun c4 hq4 hr4 hm4 => ?_) rfl rfl (by pm_omega)
          dsimp only [smStep]; rw [ite_eq_right hb128, ite_eq_right hsh63]
          exact ⟨core_sym_reg hc3 hq4 hr4 hm4
            (hA := by csym_reg hr4 [hc3.rAcc, hc3.rShift, ht1_3, h128, hsub128]; rfl)
            (hSh := by csym_reg hr4 [hc3.rShift]), fun _ => smBuf_sym hB3 hr4⟩)
        (fun hsh63 hbF _ hc3 _ _ _ _ => by have h63 : s.shift = 63 := (by pm_omega); exact da_sm_fail hbF hc3 (by dsimp only [smStep]; rw [ite_eq_right hb128, ite_eq_left h63]; cases s; rfl) rfl (by pm_omega))
        (hle := smFailCode_length) (hlt := contOkCode_length))
    (hle := contArm_length _) (hlt := termArm_length _)

private theorem smIter_inv (body : List (BitVec 8)) (hlen : 9 ≤ body.length) :
    ∀ n, n ≤ smRemSteps body (body.length - 8) smInit → ∃ m', SmInv body (body.length - 8) m' (smIter body (body.length - 8) n smInit)
  | 0, _ => ⟨emptyProtoSignalMessage, smInit_inv body (by pm_omega)⟩
  | n + 1, hn => by
    obtain ⟨m', hm'⟩ := smIter_inv body hlen n (by pm_omega)
    obtain ⟨hlt, _⟩ := smIter_lt_of_lt_rem body (body.length - 8) n smInit (by pm_omega)
    obtain ⟨m'', hm'', _⟩ := smStep_preserves (body := body) (endPos := body.length - 8) (by pm_omega) hlt hm' (by have := hm'.err_le; pm_omega)
    rw [smIter_succ_right]; exact ⟨m'', hm''⟩

private theorem smRun_pos_not_lt (body : List (BitVec 8)) (endPos : Nat) : ∀ s : SmState, ¬ (smRun body endPos s).pos < endPos := by
  intro s; induction hrem : endPos - s.pos using Nat.strongRecOn generalizing s with
  | ind rem ih => by_cases hp : s.pos < endPos <;> [(have := smStep_pos_bounds body hp; rw [smRun_step body hp]; exact ih _ (by pm_omega) _ rfl); (rw [smRun_done body hp]; exact hp)]

private theorem smLoop_da (oL : Nat) (hb : BlockAt p oL (smLoop oL)) {C : SmCtx w} {c : RAMCfg numRegs}
    (hlen : 9 ≤ C.body.length) (he : C.endPos = C.body.length - 8) (hSt0 : Inv C smInit c) :
    DetTAt (spec := spec) w M p oL 363 c (Inv C (smRun C.body C.endPos smInit)) (43 * C.body.length + 386) C.B := by
  obtain ⟨hbr, hBodyB, hjmp⟩ := loopParts (oL := oL) (lb := 361) hb (smBody_length _)
  set K := smRemSteps C.body C.endPos smInit; let P (d : Nat) : Nat := smPot w C.endPos (smIter C.body C.endPos d smInit)
  have hP_step : ∀ d, d < K → P (d + 1) + 2 ≤ P d := fun d hd => by
    obtain ⟨m', hm'⟩ := smIter_inv C.body hlen d (by rw [← he]; pm_omega)
    rw [← he] at hm'
    obtain ⟨hlt, _⟩ := smIter_lt_of_lt_rem C.body C.endPos d smInit hd
    have ⟨_, hp2⟩ := smRawBodyTime_le_pot C.hw C.body hlt (by have herr := hm'.err_le.2; by_contra hne; have := herr hne; pm_omega) hm'.depth_le.1 hm'.mode_le.1
    dsimp only [P]; rwa [smIter_succ_right]
  have hP_mono : ∀ a b, a ≤ b → b ≤ K → P b ≤ P a := fun a b hab hbK => by
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl | succ j _ ih => exact le_trans (by have := hP_step j (by pm_omega); pm_omega) (ih (by pm_omega))
  have hRec : ∀ k, k ≤ K → ∀ c1, Inv C (smIter C.body C.endPos (K - k) smInit) c1 →
      DetTAt (spec := spec) w M p oL 363 c1 (Inv C (smRun C.body C.endPos smInit)) (P (K - k) - P K + 1) C.B := by
    intro k; induction k with
    | zero =>
      intro _ c1 h1; have hrun := smIter_rem_eq_run C.body C.endPos K smInit rfl
      obtain ⟨m', hm', _⟩ := smRun_spec (body := C.body) (endPos := C.endPos) (by pm_omega) smInit emptyProtoSignalMessage (smInit_inv C.body (by pm_omega))
      have hpeq : (smIter C.body C.endPos K smInit).pos = C.endPos := by have := smRun_pos_not_lt C.body C.endPos smInit; have := hm'.pos_le.2; rw [hrun]; pm_omega
      rw [Nat.sub_zero] at h1 ⊢
      exact detTAt_loop_done hbr (by simp [condHolds, h1.1.rPos, h1.1.rEnd, hpeq]) (inv_goto (by rw [hrun] at h1; exact h1)) (by pm_omega) (by pm_omega)
    | succ k ih =>
      intro hk c1 h1; set d := K - (k + 1); obtain ⟨hlt, _⟩ := smIter_lt_of_lt_rem C.body C.endPos d smInit (by pm_omega)
      have hd1 : K - k = d + 1 := by pm_omega
      have hPd := hP_step d (by pm_omega)
      have hPK := hP_mono (d + 1) K (by pm_omega) le_rfl
      have hBody := smBody_da (spec := spec) (M := M) (oL + 1) hBodyB hlt (he ▸ smIter_inv C.body hlen d (by rw [← he]; pm_omega)) (c := goto c1 (oL + 1)) (inv_goto h1)
      refine detTAt_loop_step (tB := P d - P (d + 1) - 2) hbr hjmp (by simp only [condHolds, decide_eq_false_iff_not, h1.1.rPos, h1.1.rEnd]; pm_omega)
        (detTAt_mono hBody (fun c2 h2 => detTAt_reidx (ih (by pm_omega) (goto c2 oL) (inv_goto (by rw [hd1, smIter_succ_right]; exact h2))) rfl rfl (by rw [hd1]; pm_omega))
          rfl (by dsimp only [P]; rw [smIter_succ_right]) le_rfl) (by pm_omega) (by pm_omega)
  exact detTAt_reidx (hRec K le_rfl c (by rw [Nat.sub_self]; exact hSt0)) rfl rfl
    (by have := smPot_init_le C.hw C.body; dsimp only [P] at this ⊢; rw [Nat.sub_self, he]; dsimp only [smIter]; pm_omega)

/-! ### `smValidInit_da`, `smPostCheck_da`, `SmParsePost`, and `smParseBlock_detTB` -/

private structure SmHdrSt (w fp hp q0 : Nat) (m0 : Nat → Nat) (c : RAMCfg numRegs) : Prop where
  hq : c.queries = q0
  rFp : c.data.regs regFp = fp
  rHp : c.data.regs regHp = hp
  rW : c.data.regs rW = w
  rMask : c.data.regs rMask = 2 ^ w - 1
  hlow : ∀ a, a < hp → c.data.mem a = m0 a

private theorem smHdrSt_sym {fp hp q0 : Nat} {m0 : Nat → Nat} {regs : SymRegs numRegs} {c c1 : RAMCfg numRegs}
    (hs : SmHdrSt w fp hp q0 m0 c) (hq : c1.queries = c.queries)
    (hr : c1.data.regs = SymRegs.eval regs c.data) (hm : c1.data.mem = c.data.mem)
    (h1 : SymRegs.hasReg regs regFp = false := by rfl) (h2 : SymRegs.hasReg regs regHp = false := by rfl)
    (h3 : SymRegs.hasReg regs rW = false := by rfl) (h4 : SymRegs.hasReg regs rMask = false := by rfl) :
    SmHdrSt w fp hp q0 m0 c1 :=
  ⟨hq.trans hs.hq, (csym_reg_keep hr regFp h1).trans hs.rFp, (csym_reg_keep hr regHp h2).trans hs.rHp,
   (csym_reg_keep hr rW h3).trans hs.rW, (csym_reg_keep hr rMask h4).trans hs.rMask,
   fun a ha => hm ▸ hs.hlow a ha⟩

private theorem smHdrSt_keep {fp hp q0 : Nat} {m0 : Nat → Nat} {c c1 : RAMCfg numRegs}
    (hs : SmHdrSt w fp hp q0 m0 c) (hq : c1.queries = c.queries)
    (hm : c1.data.mem = c.data.mem) (hk : SmRegKeep c c1) : SmHdrSt w fp hp q0 m0 c1 :=
  ⟨hq.trans hs.hq, hk.2.1.trans hs.rFp, hk.1.trans hs.rHp, hk.2.2.1.trans hs.rW,
   hk.2.2.2.1.trans hs.rMask, fun a ha => hm ▸ hs.hlow a ha⟩

private theorem smHdrSt_goto {fp hp q0 pc' : Nat} {m0 : Nat → Nat} {c : RAMCfg numRegs}
    (hs : SmHdrSt w fp hp q0 m0 c) : SmHdrSt w fp hp q0 m0 (goto c pc') :=
  ⟨hs.hq, hs.rFp, hs.rHp, hs.rW, hs.rMask, hs.hlow⟩

private theorem smValidInit_da (o : Nat) (hb : BlockAt p o smValidInit) {C : SmCtx w} {c : RAMCfg numRegs}
    (hlen : 9 ≤ C.body.length) (he : C.endPos = C.body.length - 8)
    (hs : SmHdrSt w C.fp C.hp C.q0 C.m0 c) (hE : c.data.regs rEnd = 9 * C.body.length + 1)
    (ht1 : c.data.regs t1 = C.x + 1) (ht3 : c.data.regs t3 = C.ver) :
    DetTAt (spec := spec) w M p o 67 c (Inv C smInit) 67 C.B := by
  unfold smValidInit at hb; sm_ctx C
  refine detTAt_csym 52 hb.left (by csym_run) (by pm_csym_safe [hs.rHp, hE, Nat.add_assoc, Nat.reduceAdd])
    (by pm_csym_touch [hs.rHp, Nat.add_assoc, Nat.reduceAdd]) (fun c1 hq1 hr1 hm1 => ?_)
  csym_eval [hs.rHp, ht1, ht3, smInit, Nat.add_assoc, Nat.reduceAdd] at hm1
  have hc1 : Core C smInit c1 :=
    ⟨hq1.trans hs.hq, (csym_reg_keep hr1 regHp).trans hs.rHp, (csym_reg_keep hr1 regFp).trans hs.rFp,
     (csym_reg_keep hr1 rW).trans hs.rW, (csym_reg_keep hr1 rMask).trans hs.rMask, by csym_reg hr1 [hE]; pm_omega,
     by csym_reg hr1 [smInit], by csym_reg hr1 [smInit], by csym_reg hr1 [smInit, encMode],
     by csym_reg hr1 [smInit], by csym_reg hr1 [smInit],
     fun a ha => by rw [hm1]; pm_upd_fast; exact hs.hlow a ha, by rw [hm1]; pm_upd_fast; rfl,
     fun k v hv => by
       unfold smSlotVal at hv; split at hv <;> cases hv <;>
         (rw [hm1]; simp only [Function.update_apply, Nat.add_left_cancel_iff, Nat.reduceEqDiff, ↓reduceIte, smInit]),
     fun j hj1 hj2 => by simp [smInit] at hj2; pm_omega⟩
  exact da_sm_sync hb.right (by simp [smInit]; pm_omega) hc1 (by simp) (by pm_omega)

private theorem one_sub_xor_five {b : Nat} (hb : b < 256) : b ^^^ 5 < 256 ∧ (1 - (b ^^^ 5) = if b = 5 then 1 else 0) := by
  refine ⟨Nat.xor_lt_two_pow (n := 8) hb (by decide), ?_⟩
  by_cases h5 : b = 5
  · subst h5; decide
  · rw [ite_eq_right h5]
    have hne : b ^^^ 5 ≠ 0 := fun hz => h5 <| Nat.eq_of_testBit_eq fun i => by
      have hi : (b ^^^ 5).testBit i = false := by rw [hz, Nat.zero_testBit]
      rw [Nat.testBit_xor] at hi; cases hbi : b.testBit i <;> cases h5i : (5 : Nat).testBit i <;> simp_all
    pm_omega

private structure ScratchPost (C : SmCtx w) (sf : SmState) (valid : Bool) (c' : RAMCfg numRegs) : Prop where
  hdr : SmHdrSt w C.fp C.hp C.q0 C.m0 c'
  rAcc : c'.data.regs rAcc = if valid then 1 else 0
  hslot : ∀ k v, smSlotVal C.ver C.x sf k = some v → c'.data.mem (C.hp + k) = v

private theorem smPostCheck_da (oP : Nat) (hb : BlockAt p oP (smPostCheck oP)) {C : SmCtx w}
    {m' : ProtoSignalMessage} {sf : SmState} {c : RAMCfg numRegs}
    (_hlen : 9 ≤ C.body.length) (he : C.endPos = C.body.length - 8)
    (hinv : SmInv C.body C.endPos m' sf) (hSt : Inv C sf c) :
    DetTAt (spec := spec) w M p oP 78 c (ScratchPost C sf (smValidAfterLoop C.body sf)) 70 C.B := by
  unfold smPostCheck at hb; sm_ctx C; have hw := C.hw; have hfit := C.hfit
  have herr_le := hinv.err_le.1; have hm8 := hinv.mode_le.1; have hd_le := hinv.depth_le.1
  have hrkOk_le := hinv.rk_rel.2.1; have hctrOk_le := hinv.ctr_rel.2.1; have hctOk_le := hinv.ct_rel.2.1
  obtain ⟨vi, hvi9, hsh_vi, _⟩ := hinv.shift_wf
  have henc_le : encMode sf.mode ≤ 123 := by
    rcases (show sf.mode = 0 ∨ sf.mode = 1 ∨ sf.mode = 2 ∨ sf.mode = 3 ∨ sf.mode = 4 ∨ sf.mode = 5 ∨ sf.mode = 6 ∨ sf.mode = 7 ∨ sf.mode = 8 by pm_omega)
      with h | h | h | h | h | h | h | h | h <;> simp [h, encMode]
  set flag := sf.err + encMode sf.mode + sf.shift + sf.depth + (1 - sf.rkOk) + (33 - sf.rkLen) + (1 - sf.ctrOk) + (1 - sf.ctOk)
  have hc := hSt.1; have hs0 : SmHdrSt w C.fp C.hp C.q0 C.m0 c := ⟨hc.hq, hc.rFp, hc.rHp, hc.rW, hc.rMask, hc.hlow⟩
  have h102 := hc.hslot 102 _ rfl; have h108 := hc.hslot 108 _ rfl; have h109 := hc.hslot 109 _ rfl
  have h110 := hc.hslot 110 _ rfl; have h117 := hc.hslot 117 _ rfl; have h126 := hc.hslot 126 _ rfl
  refine detTAt_csym_ns 30 hb.left (by csym_run)
    (by pm_csym_safe [hc.rHp, hc.rDepth, hc.rMode, hc.rShift, hc.mErr, h102, h108, h109, h110, h117, Nat.add_assoc, Nat.reduceAdd])
    (by pm_csym_touch [hc.rHp, Nat.add_assoc, Nat.reduceAdd]) (fun c1 hq1 hr1 hmem1 => ?_)
  have hs1 := smHdrSt_sym hs0 hq1 hr1 hmem1
  have hP1 : c1.data.regs rPos = sf.rkPos := by csym_reg hr1 [hc.rHp, Nat.add_assoc, Nat.reduceAdd, h109]
  have ht1_1 : c1.data.regs t1 = flag := by csym_reg hr1 [hc.rHp, hc.rDepth, hc.rMode, hc.rShift, hc.mErr, h102, h108, h110, h117, flag, Nat.add_assoc, Nat.reduceAdd]
  have ht3_1 : c1.data.regs t3 = 0 := by csym_reg hr1 []
  refine da_ite (flag = 0) 1 45 (blk_at hb.right) (by simp [condHolds, ht1_1, ht3_1])
    (fun hf0 hbThen => by
      have hmode0 : sf.mode = 0 := (encMode_eq_zero_iff hm8).mp (by dsimp only [flag] at hf0; pm_omega)
      have hz : sf.err + sf.mode + sf.shift + sf.depth = 0 := by dsimp only [flag] at hf0; pm_omega
      have hrk1 : sf.rkOk = 1 := by dsimp only [flag] at hf0; pm_omega
      have hrk33 : 33 ≤ sf.rkLen := by dsimp only [flag] at hf0; pm_omega
      have hctr1 : sf.ctrOk = 1 := by dsimp only [flag] at hf0; pm_omega
      have hct1 : sf.ctOk = 1 := by dsimp only [flag] at hf0; pm_omega
      have hrk_pos_lt : sf.rkPos < C.body.length := by have := hinv.rk_rel.2.2.2; pm_omega
      have hval_iff : smValidAfterLoop C.body sf = decide ((C.body.getD sf.rkPos 0#8).toNat = 5) := by simp [smValidAfterLoop, hz, hrk1, hrk33, hctr1, hct1]
      obtain ⟨_, _, hxh⟩ := blob_facts (by pm_omega : 0 < w) C.hBlob
      have hdiv_le : (9 * sf.rkPos) / w ≤ (9 * C.body.length) / w := Nat.div_le_div_right (by pm_omega)
      det_split hbThen => [hbSy, hbRd, hbXor]
      refine sTB (smSync_detTB _ hbSy C.hp C.x sf.rkPos C.B C.m0 hw (fits_mono hfit (by pm_omega))
          (fits_mono hfit (by pm_omega)) (fits_mono hfit (by pm_omega)) (by pm_omega) C.hB)
        ⟨hs1.rHp, hs1.rW, hs1.rMask, hP1, hmem1 ▸ h126, hs1.hlow⟩ (fun c2 ⟨hq2, hm2, hP2, hk2, hB2⟩ => ?_) (by pm_omega) (by pm_omega) (by pm_omega)
      have hs2 := smHdrSt_keep hs1 hq2 hm2 hk2
      refine sTB (readByte_detTB _ hbRd (pos := sf.rkPos) (B := C.B) hw C.hBlob hrk_pos_lt hfit (by pm_omega))
        ⟨hs2.rW, hs2.rMask, hP2, hB2, hs2.hlow⟩ (fun c3 ⟨hq3, hm3, _, ht1_3, hk3, _⟩ => ?_) (by pm_omega) (by pm_omega) (by split_ifs <;> pm_omega)
      have hs3 := smHdrSt_keep hs2 hq3 hm3 hk3
      obtain ⟨hxor_lt, hxor_sub⟩ := one_sub_xor_five (C.body.getD sf.rkPos 0#8).isLt
      refine detTAt_csym_ns_end hbXor (by csym_run) (by pm_csym_safe [ht1_3]) (by csym_eval [])
        (fun c4 hq4 hr4 hm4 => ?_) rfl (by pm_omega) (by split_ifs <;> pm_omega)
      have hm4' := hm4.trans (hm3.trans (hm2.trans hmem1))
      refine ⟨smHdrSt_sym hs3 hq4 hr4 hm4, ?_, fun k v hv => hm4' ▸ hc.hslot k v hv⟩
      csym_reg hr4 [ht1_3]; rw [hxor_sub, hval_iff]; simp [decide_eq_true_eq])
    (fun hf0 hbElse => by
      have hval_f : smValidAfterLoop C.body sf = false := Bool.eq_false_iff.mpr fun hv => by
        simp only [smValidAfterLoop, Bool.and_eq_true, decide_eq_true_eq] at hv; obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, _⟩, h5⟩, h6⟩ := hv
        have henc0 : encMode sf.mode = 0 := by rw [show sf.mode = 0 by pm_omega]; rfl
        exact hf0 (by dsimp only [flag]; pm_omega)
      exact detTAt_csym_ns_end hbElse (by csym_run) (by pm_csym_safe []) (by csym_eval [])
        (fun c4 hq4 hr4 hm4 => ⟨smHdrSt_sym hs1 hq4 hr4 hm4,
          by rw [hval_f]; simp only [Bool.false_eq_true, ↓reduceIte]; csym_reg hr4 [],
          fun k v hv => (hm4.trans hmem1) ▸ hc.hslot k v hv⟩))
    (hPost := fun _ _ h => ⟨⟨h.hdr.hq, h.hdr.rFp, h.hdr.rHp, h.hdr.rW, h.hdr.rMask, h.hdr.hlow⟩, h.rAcc, h.hslot⟩) (hle := rfl)

private theorem word0_ver_eq {w hb0 hp x : Nat} {m0 : Nat → Nat} {body : List (BitVec 8)}
    (hw : 64 ≤ w) (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode body)) (hlen : 9 ≤ body.length) :
    (((m0 (x + 1) &&& (2 ^ w - 1)) >>> 5) &&& 15) = ((body.headD 0) >>> 4).toNat := by
  have hw0 : 0 < w := by pm_omega
  have hhd : body.getD 0 0#8 = body.headD 0 := by cases body with | nil => simp at hlen | cons _ _ => rfl
  rw [show ((body.headD 0) >>> 4).toNat = (body.getD 0 0#8).toNat >>> 4 by rw [hhd]; exact BitVec.toNat_ushiftRight _ 4]
  apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and, show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.testBit_two_pow_sub_one]
  by_cases hk4 : k < 4
  · simp only [hk4, decide_true, Bool.and_true]; rw [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true (show 5 + k < w by pm_omega), Bool.and_true]
    obtain ⟨hd1, hd2⟩ := divmod_of_eq (n := 9 * 0 + (5 + k)) (q := 0) (r := 5 + k) hw0 (by pm_omega) (by pm_omega)
    have hsb : (m0 (x + 1)).testBit (5 + k) = sb w m0 (x + 1) (9 * 0 + (5 + k)) := by unfold sb; rw [hd1, hd2, Nat.add_zero]
    rw [hsb, sb_byte_at hw0 hBlob (by pm_omega) (by pm_omega), show 5 + k = (4 + k) + 1 by pm_omega, Nat.testBit_succ, show (1 + 2 * (body.getD 0 0#8).toNat) / 2 = (body.getD 0 0#8).toNat by pm_omega, Nat.testBit_shiftRight]
  · simp only [decide_eq_false hk4, Bool.and_false]; symm; apply Nat.testBit_lt_two_pow
    have : (body.getD 0 0#8).toNat >>> 4 < 16 := by have := (body.getD 0 0#8).isLt; rw [Nat.shiftRight_eq_div_pow]; pm_omega
    exact lt_of_lt_of_le this (le_trans (by norm_num : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by norm_num) (by pm_omega)))

/-- Postcondition of `smParseBlock`: leaves `regFp = fp`, `regHp = hp`, `rW = w`, `rMask = 2^w - 1`, preserves all memory `< hp`, sets `rAcc = 1` iff `SignalMessage.tryFrom protoSignalCodec body` succeeds (`0` otherwise), and on `.ok m` populates the parsed `SignalMessage` metadata and slice descriptors in `mem[hp + 101 .. hp + 126]`. -/
@[expose] def SmParsePost (w fp hp x q0 : Nat) (m0 : Nat → Nat) (body : List (BitVec 8)) (c' : RAMCfg numRegs) : Prop :=
  c'.queries = q0 ∧ c'.data.regs regFp = fp ∧ c'.data.regs regHp = hp ∧ c'.data.regs rW = w ∧ c'.data.regs rMask = 2 ^ w - 1 ∧
  (∀ addr, addr < hp → c'.data.mem addr = m0 addr) ∧
  match SignalMessage.tryFrom protoSignalCodec body with
  | .error _ => c'.data.regs rAcc = 0
  | .ok m =>
    9 ≤ body.length ∧ c'.data.regs rAcc = 1 ∧ c'.data.mem (hp + 101) = m.messageVersion.toNat ∧
    c'.data.mem (hp + 102) = 1 ∧ c'.data.mem (hp + 103) = m.counter.toNat ∧ c'.data.mem (hp + 105) = m.previousCounter.toNat ∧ c'.data.mem (hp + 108) = 1 ∧
    (∃ rkPos rkLen, c'.data.mem (hp + 109) = rkPos ∧ c'.data.mem (hp + 110) = rkLen ∧ 33 ≤ rkLen ∧ rkPos + rkLen ≤ body.length - 8 ∧ rkPos + 33 ≤ body.length ∧
      ∃ hrk : ((body.drop (rkPos + 1)).take 32).length = 32, m.senderRatchetKey = ⟨(⟨(body.drop (rkPos + 1)).take 32, hrk⟩ : List.Vector (BitVec 8) 32)⟩) ∧
    c'.data.mem (hp + 117) = 1 ∧
    (∃ ctPos ctLen, c'.data.mem (hp + 118) = ctPos ∧ c'.data.mem (hp + 119) = ctLen ∧ ctPos + ctLen ≤ body.length - 8 ∧ ctPos + ctLen ≤ body.length ∧ m.ciphertext = (body.drop ctPos).take ctLen) ∧
    (∃ pqPos pqLen, c'.data.mem (hp + 121) = pqPos ∧ c'.data.mem (hp + 122) = pqLen ∧ pqPos + pqLen ≤ body.length - 8 ∧ pqPos + pqLen ≤ body.length ∧ m.pqRatchet = (body.drop pqPos).take pqLen) ∧
    (∃ addrOk addrPos addrLen, c'.data.mem (hp + 123) = addrOk ∧ c'.data.mem (hp + 124) = addrPos ∧ c'.data.mem (hp + 125) = addrLen ∧ addrOk ≤ 1 ∧ addrPos + addrLen ≤ body.length - 8 ∧ addrPos + addrLen ≤ body.length ∧ m.addresses = (if addrOk = 1 then some ((body.drop addrPos).take addrLen) else none)) ∧
    c'.data.mem (hp + 126) = x + 1

theorem smParseBlock_detTB (dst o : Nat) (hb : BlockAt p o (smParseBlock w dst o))
    {hb0 fp hp x q0 B : Nat} {m0 : Nat → Nat} {body : List (BitVec 8)}
    (hw : 64 ≤ w) (hfp : fp + dst + 1 < hp)
    (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode body))
    (hfit : Fits w (hp + 9 * body.length + 200)) (hB : hp + 127 ≤ B) :
    DetTB (spec := spec) w M p o 543
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.mem (fp + dst + 1) = x ∧ ∀ addr, addr < hp → c.data.mem addr = m0 addr)
      (fun _ c' => SmParsePost w fp hp x q0 m0 body c')
      (43 * body.length + 600) (fun _ => B) := by
  have hw0 : 0 < w := by pm_omega
  have hw1 : 1 ≤ w := by pm_omega
  obtain ⟨hmx_len, _, hxh⟩ := blob_facts hw0 hBlob
  have hx1_lt_hp : x + 1 < hp := by generalize (9 * body.length) / w = qd at hxh; pm_omega
  unfold smParseBlock at hb; refine detTAt_intro fun c ⟨hq0, hF, hH, hm_arg, hlow⟩ => ?_
  have hmx_eq : c.data.mem x = 9 * body.length + 1 := by rw [hlow x (by pm_omega), hmx_len]
  have hsh_lt : Fits w (1 <<< (w - 1)) := shift_one_lt (by pm_omega)
  have hsh_sub_lt : Fits w ((1 <<< (w - 1)) - 1) := lt_of_le_of_lt (Nat.sub_le _ 1) hsh_lt
  have hsh_full_lt : Fits w ((1 <<< (w - 1)) + ((1 <<< (w - 1)) - 1)) := shift_mask_full_lt hw1
  have hw_f : Fits w w := Nat.lt_two_pow_self
  have hm_arg' : c.data.mem (fp + (dst + 1)) = x := by rw [← Nat.add_assoc]; exact hm_arg
  refine detTAt_csym_ns 17 hb.left (by csym_run)
    (by pm_csym_safe [hF, hm_arg', hmx_eq]) (by pm_csym_touch [hF, hm_arg']) (fun c1 hq1 hr1 hm1 => ?_)
  have hs1 : SmHdrSt w fp hp q0 m0 c1 :=
    ⟨hq1.trans hq0, (csym_reg_keep hr1 regFp).trans hF, (csym_reg_keep hr1 regHp).trans hH,
     by csym_reg hr1 [], by csym_reg hr1 []; exact shift_mask_full hw1, fun a ha => hm1 ▸ hlow a ha⟩
  have hE1 : c1.data.regs rEnd = 9 * body.length + 1 := by csym_reg hr1 [hF, hm_arg', hmx_eq]
  have ht1_1 : c1.data.regs t1 = x + 1 := by csym_reg hr1 [hF, hm_arg']
  have ht2_1 : c1.data.regs t2 = 82 - (9 * body.length + 1) := by csym_reg hr1 [hF, hm_arg', hmx_eq]
  have ht3_1 : c1.data.regs t3 = 0 := by csym_reg hr1 []
  have da_err : ∀ {o0 T'} (hB0 : BlockAt p o0 [.const rAcc 0]) {cE : RAMCfg numRegs},
      SmHdrSt w fp hp q0 m0 cE →
      (match SignalMessage.tryFrom protoSignalCodec body with | .ok _ => false | .error _ => true) = true → 1 ≤ T' →
      DetTAt (spec := spec) w M p o0 1 cE (SmParsePost w fp hp x q0 m0 body) T' B := fun {o0 T'} hB0 {cE} hsE herr hT' =>
    detTAt_csym_ns_end hB0 (by csym_run) (by pm_csym_safe []) (by csym_eval [])
      (fun cF hqF hrF hmF =>
        have hsF := smHdrSt_sym hsE hqF hrF hmF
        ⟨hsF.hq, hsF.rFp, hsF.rHp, hsF.rW, hsF.rMask, hsF.hlow, by
          cases htry : SignalMessage.tryFrom protoSignalCodec body with
          | error _ => show cF.data.regs rAcc = 0; csym_reg hrF []
          | ok _ => rw [htry] at herr; cases herr⟩) rfl rfl hT'
  refine da_ite (9 ≤ body.length) 1 523 (blk_at hb.right) (by simp only [condHolds, decide_eq_true_eq, ht2_1, ht3_1]; pm_omega)
    (fun hlen hbVerOut => by
      set v := (body.headD 0) >>> 4
      have hv_lt16 : v.toNat < 16 := by have := (body.headD 0).isLt; change ((body.headD 0).toNat >>> 4) < 16; rw [Nat.shiftRight_eq_div_pow]; pm_omega
      have hw0_ver := word0_ver_eq hw hBlob hlen
      have hmx1 : c1.data.mem (x + 1) = m0 (x + 1) := hs1.hlow _ hx1_lt_hp
      have hmw : Fits w (m0 (x + 1) &&& (2 ^ w - 1)) := by rw [Fits, and_two_pow_sub_one]; exact Nat.mod_lt _ (Nat.two_pow_pos w)
      have hmw_sr : Fits w ((m0 (x + 1) &&& (2 ^ w - 1)) >>> 5) := fits_mono hmw (Nat.shiftRight_le _ _)
      refine detTAt_csym_ns 12 hbVerOut.left (by csym_run)
        (by pm_csym_safe [hs1.rMask, ht1_1, hmx1, hw0_ver]) (by pm_csym_touch [ht1_1]) (fun c2 hq2 hr2 hm2 => ?_)
      have hs2 := smHdrSt_sym hs1 hq2 hr2 hm2
      have hE2 : c2.data.regs rEnd = 9 * body.length + 1 := (csym_reg_keep hr2 rEnd).trans hE1
      have ht1_2 : c2.data.regs t1 = x + 1 := (csym_reg_keep hr2 t1).trans ht1_1
      have ht3_2 : c2.data.regs t3 = v.toNat := by csym_reg hr2 [hs1.rMask, ht1_1, hmx1, hw0_ver, v]
      have hP2 : c2.data.regs rPos = (3 - v.toNat) + (v.toNat - 4) := by csym_reg hr2 [hs1.rMask, ht1_1, hmx1, hw0_ver, v]
      have ht2_2 : c2.data.regs t2 = 0 := by csym_reg hr2 []
      refine da_ite ((3 - v.toNat) + (v.toNat - 4) = 0) 1 508 (blk_at hbVerOut.right) (by simp [condHolds, hP2, ht2_2])
        (fun hv_ok hbCore => by
          det_split hbCore => [hbInit, hbLoop, hbPost]
          let C : SmCtx w := ⟨hb0, fp, hp, x, body.length - 8, v.toNat, q0, B, m0, body, hw, hBlob, hfit, hB, by pm_omega⟩
          set sf := smRun body (body.length - 8) smInit
          obtain ⟨m_proto, hinv_f, _⟩ := smRun_spec (body := body) (endPos := body.length - 8) (by pm_omega) smInit emptyProtoSignalMessage (smInit_inv body (by pm_omega))
          change SmInv body (body.length - 8) m_proto sf at hinv_f
          refine da_seq (smValidInit_da (C := C) _ hbInit hlen rfl (smHdrSt_goto hs2) hE2 ht1_2 ht3_2) (fun c3 h3 => ?_) (by pm_omega) (by pm_omega) (by pm_omega)
          refine da_seq (smLoop_da (C := C) (o + 102) (blk_at hbLoop (by pm_omega)) hlen rfl h3) (fun c4 h4 => ?_) (by pm_omega) (by pm_omega) (by dsimp only [C]; pm_omega)
          refine detTAt_reidx (detTAt_mono (smPostCheck_da (C := C) (o + 465) (blk_at hbPost (by pm_omega)) hlen rfl hinv_f h4) (fun c5 hSP => ?_) rfl le_rfl le_rfl) (by pm_omega) (by pm_omega) (by dsimp only [C]; pm_omega)
          have heq := tryFrom_eq_smRun body; rw [dite_eq_left hlen] at heq; dsimp only at heq; rw [ite_eq_left hv_ok] at heq
          refine ⟨hSP.hdr.hq, hSP.hdr.rFp, hSP.hdr.rHp, hSP.hdr.rW, hSP.hdr.rMask, hSP.hdr.hlow, ?_⟩
          by_cases hval : smValidAfterLoop body sf = true
          · rw [dite_eq_left hval] at heq
            rcases htry : SignalMessage.tryFrom protoSignalCodec body with _ | m
            · rw [htry] at heq; cases heq
            · rw [htry] at heq; simp only [Option.some.injEq, Prod.mk.injEq] at heq
              obtain ⟨⟨hm_ver, hm_pk, hm_ctr, hm_prev⟩, hm_ct, hm_pq, hm_ad⟩ := heq
              simp only [smValidAfterLoop, Bool.and_eq_true, decide_eq_true_eq] at hval; obtain ⟨⟨⟨⟨⟨_, hrk1⟩, hrk33⟩, _⟩, hctr1⟩, hct1⟩ := hval
              refine ⟨hlen, by rw [hSP.rAcc, ite_eq_left hval], by rw [hm_ver]; exact hSP.hslot 101 _ rfl, by rw [hSP.hslot 102 _ rfl, hctr1],
                by rw [hSP.hslot 103 _ rfl, hm_ctr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hinv_f.ctr_rel.2.2],
                by rw [hSP.hslot 105 _ rfl, hm_prev, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hinv_f.prev_rel.2], by rw [hSP.hslot 108 _ rfl, hrk1],
                ⟨sf.rkPos, sf.rkLen, hSP.hslot 109 _ rfl, hSP.hslot 110 _ rfl, hrk33, hinv_f.rk_rel.2.2.2, by have := hinv_f.rk_rel.2.2.2; pm_omega,
                  by have := hinv_f.rk_rel.2.2.2; rw [List.length_take, List.length_drop]; pm_omega, hm_pk⟩,
                by rw [hSP.hslot 117 _ rfl, hct1], ⟨sf.ctPos, sf.ctLen, hSP.hslot 118 _ rfl, hSP.hslot 119 _ rfl, hinv_f.ct_rel.2.2.2, by have := hinv_f.ct_rel.2.2.2; pm_omega, hm_ct⟩,
                ⟨sf.pqPos, sf.pqLen, hSP.hslot 121 _ rfl, hSP.hslot 122 _ rfl, hinv_f.pq_rel.2.2, by have := hinv_f.pq_rel.2.2; pm_omega, hm_pq⟩,
                ⟨sf.addrOk, sf.addrPos, sf.addrLen, hSP.hslot 123 _ rfl, hSP.hslot 124 _ rfl, hSP.hslot 125 _ rfl, hinv_f.ad_rel.2.1, hinv_f.ad_rel.2.2.2, by have := hinv_f.ad_rel.2.2.2; pm_omega, hm_ad⟩,
                hSP.hslot 126 _ rfl⟩
          · rw [dite_eq_right hval] at heq
            cases htry : SignalMessage.tryFrom protoSignalCodec body with
            | error _ => rw [hSP.rAcc, ite_eq_right hval]
            | ok _ => rw [htry] at heq; cases heq)
        (fun hv_ok hbErr => da_err hbErr (smHdrSt_goto hs2) (by
          have heq := tryFrom_eq_smRun body; rw [dite_eq_left hlen] at heq; dsimp only at heq; rw [ite_eq_right hv_ok] at heq
          cases htry : SignalMessage.tryFrom protoSignalCodec body with | error _ => rfl | ok _ => rw [htry] at heq; cases heq) (by pm_omega))
        (hle := rfl) (hlt := by simp only [List.length_append, smValidInit_length, smLoop_length, smPostCheck_length]))
    (fun hlen hbErr => da_err hbErr (smHdrSt_goto hs1) (by
      have heq := tryFrom_eq_smRun body; rw [dite_eq_right hlen] at heq
      cases htry : SignalMessage.tryFrom protoSignalCodec body with | error _ => rfl | ok _ => rw [htry] at heq; cases heq) (by pm_omega))
    (hle := rfl) (hlt := by simp only [List.length_append, iteCode_length, List.length_cons, List.length_nil, smValidInit_length, smLoop_length, smPostCheck_length])

end RamProofs

end RamParser

end Computational.Proofs.WordRAM.Compile.Templates.SignalMsgParse
