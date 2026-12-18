/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParse -- proof-setup: allow-public-import
meta import Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble
import Computational.Proofs.WordRAM.Compile.AutoCodec.Ite
import Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec
meta import Lean

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParseValDet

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
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMCond Fits)
open CryptoVerification.E2E (Bytes)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (and_two_pow_sub_one)
open Computational.Proofs.WordRAM.Compile.Templates.BytesOps (blob_facts)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (iteCode fits_64 DetTAt
  DetTB detTAt_intro detTAt_done detTAt_mono detTAt_reidx detTAt_noMem detTAt_step_detTB
  detTAt_step_detTB_end detTAt_ite_true1 detTAt_ite_false detTAt_ite_true_seq
  detTAt_ite_false_seq detTAt_ite_false_nil_seq csym_reg_keep detTAt_csym detTAt_csym_end
  detTAt_csym_ns detTAt_csym_ns_end)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrSplitTypes (SliceRef setSlot
  clearRange SpqrMState spqrMFail spqrEnterSub spqrFinishVal spqrMStep SliceChain)
open Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec (SymRegs)
open Computational.Proofs.WordRAM.Compile.Templates.SignalMsgParse (rW rMask rPtr rBuf rRem
  rEnd rPos rDepth rMode rAcc rShift t1 t2 t3 SmBufSync)
open Computational.Proofs.WordRAM.Compile.AutoCodec.Ite (iteElseBlk)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParse (MsgStkMem
  MsgStkMem_of_agree MsgStkMem_vt_irrel SliceChain_mono_hi SliceChain_of_agree
  SpqrCoreInv SpqrCoreOrErr spqrCoreOrErr_of_core SpqrMInv SpqrV1MemRel SpqrV1MemRel_of_agree
  ValidMsgTiers ValidParent c0_rMode c1_t1 c350_t3 c361_t2 c399_t2 ctxTier ctxTier_le_four
  encCtx encMT encMTMode3 enterKind1 enterKind1Init enterKind1Pre enterKind2 enterKind2Init
  enterKind2Pre enterKind3 enterKind8 enterKind8Ge enterKind8Lt enterKind8Pre enterKindDir
  enterKindLt7 enterKindNot3 enterKindTree enterOneFlag enterRowLoadMeta enterRowOk
  enterRowPushCode enterRowSub enterSub10Ok enterSub10Push enterSub10Tail enterSub5Ok
  enterSub5Push enterSub5Tail enterSub7Disp enterSub7FlipCode enterSub7FlipIte enterSub7Ok
  enterSub7Push enterSub7VtPre isV1ScalarSlot mode8Disp mode8OkBlock mode8WriteCode rowFlagSlot
  rowMeta126 rowOf rowOf_le_twenty rowOf_lt_seven skipBytesAdvSync skipBytesTail spqrFailCode
  spqrFailCode_length spqrFusedInv spqrMInv_curEnd_le spqrMInv_msgDepth_le spqrMStep_preserves
  spqrPopAll subPosPre valBoolCode valBoolStore valDisp valGe232Ok valGe250Ok valSliceDirect
  valSliceDirectPre valSliceLinkCode valSliceStampIte valSliceStampTail valSliceWrite valU32Code
  valU32DirectPre valU32LinkCode valU32MaskPre valU32StampIte valU32StampTail valU64Disp
  valU64_12 valU64_15 valU64_83 validMsgTiers_len smBufSync_avoid spqrCore_regOnly
  spqrCore_sameMem spqrCore_updMem spqrNeModeRegL spqrPushRegL KeepReg keepReg_csym
  keepReg_trans keepReg_upd_ne keepReg_buf smBufSync_sym spqrCore_sym_ns spqrFailCode_sym
  spqr_split spqr_iteT spqr_iteF valLt400_length valLt232_length valGe232_length
  val103to231_length val103to218_length val233to361Ok_length enterSub5Ok_length
  enterRowSub_length enterSub7Disp_length enterSub10Ok_length mode8Disp_length
  valGe250Ok_length valU32Direct_length valSliceDirect_length valSliceWrite_length
  valU32Code_length valU64Disp_length valBoolCode_length enterKind8_length enterKind1_length
  enterKind2_length enterKindLt7_length)

/-! ## 1. Step bound `valDispStepBound`, RAM post-state `spqrValRamOut`, and pure bridges -/

/-- Exact worst-case step bound of `valDisp` on `(val, s)`. -/
@[expose] def valDispStepBound (val : Nat) (s : SpqrMState) : Nat :=
  let p1 := s.pos + 1
  if s.mode = 1 then 20
  else if s.mode = 2 then
    if s.curEnd - p1 < val then 22 else if val = 0 then 18 else 34
  else if s.mode = 3 then
    if s.curEnd - p1 < val then 26
    else if s.target = 5 then (if val = 0 then 21 else 28)
    else if s.target = 6 then
      if s.slots 19 < 4 then (if val = 0 then 34 else 40) else (if val = 0 then 31 else 37)
    else if s.target = 7 then (if val = 0 then 28 else 37)
    else if s.target = 10 then (if val = 0 then 21 else 34)
    else if s.target = 11 then (if val = 0 then 33 else 39)
    else if s.target = 12 then (if val = 0 then 32 else 38)
    else if s.target = 13 then (if val = 0 then 21 else 27)
    else (if val = 0 then 24 else 30)
  else if s.mode = 4 then 32
  else if s.mode = 5 then 34
  else if s.mode = 6 then 26
  else if s.mode = 7 then
    if s.curEnd - p1 < val then 22 else if val = 0 then 36 else 52
  else
    if s.curEnd - p1 < val then 23 else if val = 0 then 22 else 38

/-- Post-state of `valDisp`: coincides with `spqrFinishVal` except when entering a 0-byte
submessage, where `valDisp` elides pushing and immediately popping the empty `[p1, p1)` frame. -/
@[expose] def spqrValRamOut (topEnd p1 val : Nat) (s : SpqrMState) : SpqrMState :=
  let s1 := spqrFinishVal topEnd p1 val s
  if s.mode = 3 ∧ ¬ (s.curEnd - p1 < val) ∧ val = 0 then
    { s1 with ctx := s.ctx, curEnd := s.curEnd, msgDepth := s.msgDepth, msgStk := s.msgStk }
  else s1

theorem spqrValRamOut_eq_finishVal {topEnd p1 val : Nat} {s : SpqrMState}
    (h : ¬ (s.mode = 3 ∧ ¬ (s.curEnd - p1 < val) ∧ val = 0)) :
    spqrValRamOut topEnd p1 val s = spqrFinishVal topEnd p1 val s := by
  unfold spqrValRamOut; dsimp only; exact ite_eq_right h

private theorem ite_apply {P : Prop} [Decidable P] {α : Type} (Q : α → Prop) {a b : α}
    (ha : Q a) (hb : Q b) : Q (if P then a else b) := by split <;> assumption

private theorem spqrEnterSub_fields {p1 val : Nat} {s0 : SpqrMState} :
    let s1 := spqrEnterSub p1 val s0
    s1.pos = p1 ∧ s1.curEnd = p1 + val ∧ s1.mode = s0.mode ∧ s1.shift = s0.shift ∧
      s1.grpDepth = s0.grpDepth ∧ s1.msgDepth = s0.msgDepth + 1 ∧
      s1.msgStk = (s0.ctx, s0.curEnd) :: s0.msgStk := by
  let Q (s1 : SpqrMState) := s1.pos = p1 ∧ s1.curEnd = p1 + val ∧ s1.mode = s0.mode ∧
    s1.shift = s0.shift ∧ s1.grpDepth = s0.grpDepth ∧ s1.msgDepth = s0.msgDepth + 1 ∧
    s1.msgStk = (s0.ctx, s0.curEnd) :: s0.msgStk
  change Q (spqrEnterSub p1 val s0); unfold spqrEnterSub; dsimp only
  repeat first | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | apply ite_apply Q

theorem spqrValRamOut_mode_zero {topEnd p1 val : Nat} {s : SpqrMState} :
    (spqrValRamOut topEnd p1 val s).mode = 0 := by
  have hm1 : (spqrFinishVal topEnd p1 val s).mode = 0 := by
    unfold spqrFinishVal; dsimp only; repeat (first | rfl | exact spqrEnterSub_fields.2.2.1 | split)
  unfold spqrValRamOut; dsimp only; split <;> exact hm1

theorem spqrValRamOut_fusedInv {topEnd p1 val : Nat} {s : SpqrMState} :
    spqrFusedInv (spqrValRamOut topEnd p1 val s) :=
  fun _ hm => absurd spqrValRamOut_mode_zero hm

theorem spqrValRamOut_eq_step (bs : Bytes) {p1 val : Nat} {s : SpqrMState}
    (hInv : SpqrMInv bs.length s) (hm3 : s.mode = 3 ∧ ¬ (s.curEnd - p1 < val) ∧ val = 0) :
    spqrValRamOut bs.length p1 val s = spqrMStep bs bs.length (spqrFinishVal bs.length p1 val s) := by
  rcases hm3 with ⟨hm, hrem, rfl⟩
  have hce := spqrMInv_curEnd_le hInv
  have hgd : s.grpDepth = 0 := hInv.mt_ok.2.1 (by pm_omega)
  unfold spqrValRamOut
  rw [ite_eq_left ⟨hm, hrem, rfl⟩,
    show spqrFinishVal bs.length p1 0 s = spqrEnterSub p1 0 { s with pos := p1, acc := 0, shift := 0, mode := 0 } by
      simp [spqrFinishVal, hm]]
  obtain ⟨hp1, hce1, hmd1, hsh1, hgd1, hdep1, hstk1⟩ :=
    spqrEnterSub_fields (p1 := p1) (val := 0) (s0 := { s with pos := p1, acc := 0, shift := 0, mode := 0 })
  unfold spqrMStep
  rw [ite_eq_right (by rw [hp1, hce1]; pm_omega), ite_eq_left (by rw [hsh1, hmd1, hgd1]; exact ⟨rfl, rfl, hgd⟩),
    hstk1, hdep1]
  dsimp only [List.headD_cons, List.tail_cons]; rw [ite_eq_left hce]; rfl

private theorem spqrPopAll_idle (bs : Bytes) (topEnd : Nat) :
    ∀ (k : Nat) (s : SpqrMState), ¬ (¬ s.pos < s.curEnd ∧ 0 < s.msgDepth) → spqrPopAll bs topEnd k s = s
  | 0, _, _ => rfl
  | _ + 1, _, hp => by unfold spqrPopAll; exact ite_eq_right hp

private theorem spqrPopAll_stabilize (bs : Bytes) (topEnd : Nat) :
    ∀ (k : Nat) (s : SpqrMState), s.msgDepth ≤ k → spqrPopAll bs topEnd (k + 1) s = spqrPopAll bs topEnd k s
  | 0, s, hd => by simp [spqrPopAll, show s.msgDepth = 0 by pm_omega]
  | k + 1, s, hd => by
    by_cases hp : ¬ s.pos < s.curEnd ∧ 0 < s.msgDepth
    · simp only [spqrPopAll, hp]
      exact spqrPopAll_stabilize bs topEnd k _ (by
        unfold spqrMStep; rw [ite_eq_right hp.1]; split <;> (try split) <;> dsimp only [spqrMFail] <;> pm_omega)
    · rw [spqrPopAll_idle bs topEnd (k + 2) s hp, spqrPopAll_idle bs topEnd (k + 1) s hp]

theorem spqrPopAll_valRamOut_eq (bs : Bytes) {p1 val : Nat} {s : SpqrMState}
    (hInv : SpqrMInv bs.length s) (herr : s.err = 0) :
    spqrPopAll bs bs.length 4 (spqrValRamOut bs.length p1 val s) =
      spqrPopAll bs bs.length 4 (spqrFinishVal bs.length p1 val s) := by
  by_cases hm3 : s.mode = 3 ∧ ¬ (s.curEnd - p1 < val) ∧ val = 0
  · rcases hm3 with ⟨hm, hrem, rfl⟩
    have hd3 : s.msgDepth ≤ 3 := by
      have := (hInv.mt_ok.2.2.1 hm).2.2.1.1; have := ctxTier_le_four s.target; have := (hInv.ctx_ok herr).2; pm_omega
    have hs1_eq : spqrFinishVal bs.length p1 0 s =
        spqrEnterSub p1 0 { s with pos := p1, acc := 0, shift := 0, mode := 0 } := by simp [spqrFinishVal, hm]
    obtain ⟨hp1, hce1, _, _, _, hdep1, _⟩ :=
      spqrEnterSub_fields (p1 := p1) (val := 0) (s0 := { s with pos := p1, acc := 0, shift := 0, mode := 0 })
    have hp1_act : ¬ (spqrFinishVal bs.length p1 0 s).pos < (spqrFinishVal bs.length p1 0 s).curEnd ∧
        0 < (spqrFinishVal bs.length p1 0 s).msgDepth := by rw [hs1_eq, hp1, hce1, hdep1]; dsimp only; pm_omega
    rw [show spqrPopAll bs bs.length 4 (spqrFinishVal bs.length p1 0 s) =
        spqrPopAll bs bs.length 3 (spqrMStep bs bs.length (spqrFinishVal bs.length p1 0 s)) by
          simp only [spqrPopAll, ite_eq_left hp1_act], ← spqrValRamOut_eq_step bs hInv ⟨hm, hrem, rfl⟩]
    exact spqrPopAll_stabilize bs bs.length 3 _ (by unfold spqrValRamOut; rw [ite_eq_left ⟨hm, hrem, rfl⟩]; exact hd3)
  · rw [spqrValRamOut_eq_finishVal hm3]

theorem spqrValRamOut_all_invs (bs : Bytes) {p1 val : Nat} {s : SpqrMState}
    (hInv : SpqrMInv bs.length s)
    (hF_inv : SpqrMInv bs.length (spqrFinishVal bs.length p1 val s)) :
    let sOut := spqrValRamOut bs.length p1 val s
    SpqrMInv bs.length sOut ∧ spqrFusedInv sOut := by
  dsimp only
  refine ⟨?_, spqrValRamOut_fusedInv⟩
  by_cases hm3 : s.mode = 3 ∧ ¬ (s.curEnd - p1 < val) ∧ val = 0
  · have hact : 0 < (spqrFinishVal bs.length p1 val s).msgDepth := by
      rcases hm3 with ⟨hm, _, rfl⟩
      rw [show spqrFinishVal bs.length p1 0 s = spqrEnterSub p1 0 { s with pos := p1, acc := 0, shift := 0, mode := 0 } by
        simp [spqrFinishVal, hm], spqrEnterSub_fields.2.2.2.2.2.1]
      dsimp only; pm_omega
    rw [spqrValRamOut_eq_step bs hInv hm3]
    exact (spqrMStep_preserves bs hF_inv (Or.inr hact)).1
  · rwa [spqrValRamOut_eq_finishVal hm3]

/-! ## 2. Compact `csym` helpers, branching combinators, and `SpqrCoreInv` updaters -/

section Helpers

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs} {fp hp x q0 : Nat} {m0 : Nat → Nat}

local notation "VDT" => DetTAt (spec := spec) w M p
local notation "VTB" => DetTB (spec := spec) w M p

local macro "vfits" hw:term:max hfit:term:max : tactic =>
  `(tactic| ((try repeat' with_reducible refine And.intro ?_ ?_); all_goals first
    | exact True.intro | (apply fits_mono $hfit; pm_omega) | (apply fits_64 $hw; first | decide | pm_omega) | with_reducible assumption))

local macro "upd_ne" : tactic => `(tactic| pm_upd_fast)

local macro "upd_ne_at" h:ident : tactic => `(tactic| pm_upd_fast at $h:ident)

private abbrev ValPre (w fp hp x q0 : Nat) (m0 : Nat → Nat) (topEnd : Nat)
    (sPre : SpqrMState) (p1 val : Nat) (c : RAMCfg numRegs) : Prop :=
  SpqrCoreInv w fp hp x topEnd q0 m0 { sPre with pos := p1 } c.queries c.data.regs c.data.mem ∧
  c.data.regs regFp ≤ hp + 256 + 3 * sPre.pos ∧ c.data.mem hp ≤ 1 + sPre.pos ∧
  c.data.regs t1 = val ∧ (p1 < topEnd → SmBufSync w x m0 p1 c)

private abbrev ValPost (w fp hp x q0 : Nat) (m0 : Nat → Nat) (topEnd : Nat)
    (sOut : SpqrMState) (c : RAMCfg numRegs) : Prop :=
  SpqrCoreOrErr w fp hp x topEnd q0 m0 sOut c.queries c.data.regs c.data.mem ∧
  (sOut.pos < topEnd → SmBufSync w x m0 sOut.pos c)

private abbrev CoreSync (w fp hp x q0 : Nat) (m0 : Nat → Nat) (topEnd : Nat)
    (s : SpqrMState) (p1 : Nat) (c : RAMCfg numRegs) : Prop :=
  SpqrCoreInv w fp hp x topEnd q0 m0 s c.queries c.data.regs c.data.mem ∧
  (p1 < topEnd → SmBufSync w x m0 p1 c)

private abbrev CoreInv' (w fp hp x q0 : Nat) (m0 : Nat → Nat) (topEnd : Nat) := SpqrCoreInv w fp hp x topEnd q0 m0

local macro "VB" n:term:max : term => `((hp + 9 * $n + 3200))
local macro "AT" n:term:max : term => `((hp + 400 + 3 * $n))
local notation "CI" => CoreInv' w fp hp x q0 m0
local notation "VP" => ValPre w fp hp x q0 m0
local notation "VO" => ValPost w fp hp x q0 m0
local notation "CS" => CoreSync w fp hp x q0 m0

private theorem vo_of_core {topEnd : Nat} {s : SpqrMState} {c : RAMCfg numRegs}
    (hc : CI topEnd s c.queries c.data.regs c.data.mem) (hs : s.pos < topEnd → SmBufSync w x m0 s.pos c) :
    VO topEnd s c := ⟨spqrCoreOrErr_of_core hc, hs⟩

private theorem encMT_with_pos (auxBase p1 : Nat) (s : SpqrMState) :
    encMT auxBase { s with pos := p1 } = encMT auxBase s := rfl

private theorem valPre_const_t2 {topEnd p1 val v : Nat} {sPre : SpqrMState} {c : RAMCfg numRegs}
    (h : VP topEnd sPre p1 val c) : VP topEnd sPre p1 val (execs [.const t2 v] c) :=
  ⟨spqrCore_regOnly h.1 (by rfl),
   by simp only [execs, exec, set_regs, Function.update_of_ne (by decide : regFp ≠ t2)]; exact h.2.1,
   h.2.2.1,
   by simp only [execs, exec, set_regs, Function.update_of_ne (by decide : t1 ≠ t2)]; exact h.2.2.2.1,
   fun hp1 => smBufSync_avoid (h.2.2.2.2 hp1) (by rfl)⟩

private theorem cond_const_t2_rM {K v : Nat} {c : RAMCfg numRegs} (h : c.data.regs rMode = v) :
    (condHolds (execs [.const t2 K] c) (.lt t2 rMode) = decide (K < v)) ∧
    (condHolds (execs [.const t2 K] c) (.lt rMode t2) = decide (v < K)) ∧
    (condHolds (execs [.const t2 K] c) (.eq rMode t2) = decide (v = K)) := by
  simp [condHolds, execs, exec, set_regs, h]

private theorem cond_const_t3_t2 {K v : Nat} {c : RAMCfg numRegs} (h : c.data.regs t2 = v) :
    (condHolds (execs [.const t3 K] c) (.lt t3 t2) = decide (K < v)) ∧
    (condHolds (execs [.const t3 K] c) (.lt t2 t3) = decide (v < K)) ∧
    (condHolds (execs [.const t3 K] c) (.eq t2 t3) = decide (v = K)) := by
  simp [condHolds, execs, exec, set_regs, h]

private theorem vp_iteT {K o L T B topEnd p1 val : Nat} {cnd : RAMCond numRegs}
    {e t : List (RAMInstr numRegs)} {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop} {sPre : SpqrMState}
    (hb : BlockAt p o ([RAMInstr.const t2 K] ++ iteCode cnd e t (o + 1))) (hw : 64 ≤ w)
    (hv : VP topEnd sPre p1 val c) (hcnd : condHolds (execs [.const t2 K] c) cnd = true)
    (hT : ∀ c', BlockAt p (o + 1 + e.length + 2) t → VP topEnd sPre p1 val c' → c'.data.regs t2 = K →
      VDT (o + 1 + e.length + 2) t.length c' Post (T - 2) B)
    (hK : K < 2 ^ 64 := by pm_omega) (hL : 1 + (e.length + 2 + t.length) = L := by rfl)
    (hT2 : 2 ≤ T := by pm_omega) : VDT o L c Post T B :=
  detTAt_noMem (la := 1) hb.left (by simp [SafeAll, Safe, fits_64 hw hK])
    (detTAt_ite_true1 hb.right hcnd
      (fun hbT => detTAt_reidx (hT _ hbT (valPre_const_t2 hv) (by simp [execs, exec, set_regs])) rfl rfl (by pm_omega))
      rfl (by pm_omega) (by pm_omega)) rfl rfl rfl (by pm_omega) (by pm_omega)

private theorem vp_iteF {K o L T B topEnd p1 val : Nat} {cnd : RAMCond numRegs}
    {e t : List (RAMInstr numRegs)} {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop} {sPre : SpqrMState}
    (hb : BlockAt p o ([RAMInstr.const t2 K] ++ iteCode cnd e t (o + 1))) (hw : 64 ≤ w)
    (hv : VP topEnd sPre p1 val c) (hcnd : condHolds (execs [.const t2 K] c) cnd = false)
    (hE : ∀ c', BlockAt p (o + 2) e → VP topEnd sPre p1 val c' → c'.data.regs t2 = K →
      VDT (o + 2) e.length c' Post (T - 3) B)
    (hK : K < 2 ^ 64 := by pm_omega) (hL : 1 + (e.length + 2 + t.length) = L := by rfl)
    (hT3 : 3 ≤ T := by pm_omega) (hGoto : ∀ c1 pc, Post c1 → Post (goto c1 pc) := by intro _ _ h; exact h) :
    VDT o L c Post T B :=
  detTAt_noMem (la := 1) hb.left (by simp [SafeAll, Safe, fits_64 hw hK])
    (detTAt_ite_false hb.right hcnd
      (fun hbE => detTAt_mono (hE _ hbE (valPre_const_t2 hv) (by simp [execs, exec, set_regs]))
        (fun c1 h1 => hGoto c1 _ h1) rfl (by pm_omega) le_rfl)
      (by pm_omega) (by pm_omega)) rfl rfl rfl (by pm_omega) (by pm_omega)

private theorem cs_iteT {K v2 o L T B topEnd p1 : Nat} {cnd : RAMCond numRegs}
    {e t : List (RAMInstr numRegs)} {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop} {sF : SpqrMState}
    (hb : BlockAt p o ([RAMInstr.const t3 K] ++ iteCode cnd e t (o + 1))) (hw : 64 ≤ w)
    (hcs : CS topEnd sF p1 c) (ht2 : c.data.regs t2 = v2) (hcnd : condHolds (execs [.const t3 K] c) cnd = true)
    (hT : ∀ c', BlockAt p (o + 1 + e.length + 2) t → CS topEnd sF p1 c' → c'.data.regs t2 = v2 →
      VDT (o + 1 + e.length + 2) t.length c' Post (T - 2) B)
    (hK : K < 2 ^ 64 := by pm_omega) (hL : 1 + (e.length + 2 + t.length) = L := by rfl)
    (hT2 : 2 ≤ T := by pm_omega) : VDT o L c Post T B :=
  detTAt_noMem (la := 1) hb.left (by simp [SafeAll, Safe, fits_64 hw hK])
    (detTAt_ite_true1 hb.right hcnd
      (fun hbT => detTAt_reidx (hT _ hbT
        ⟨spqrCore_regOnly hcs.1 (by rfl), fun h => smBufSync_avoid (hcs.2 h) (by rfl)⟩
        (by simp [execs, exec, set_regs, ht2])) rfl rfl (by pm_omega))
      rfl (by pm_omega) (by pm_omega)) rfl rfl rfl (by pm_omega) (by pm_omega)

private theorem cs_iteF {K v2 o L T B topEnd p1 : Nat} {cnd : RAMCond numRegs}
    {e t : List (RAMInstr numRegs)} {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop} {sF : SpqrMState}
    (hb : BlockAt p o ([RAMInstr.const t3 K] ++ iteCode cnd e t (o + 1))) (hw : 64 ≤ w)
    (hcs : CS topEnd sF p1 c) (ht2 : c.data.regs t2 = v2) (hcnd : condHolds (execs [.const t3 K] c) cnd = false)
    (hE : ∀ c', BlockAt p (o + 2) e → CS topEnd sF p1 c' → c'.data.regs t2 = v2 →
      VDT (o + 2) e.length c' Post (T - 3) B)
    (hK : K < 2 ^ 64 := by pm_omega) (hL : 1 + (e.length + 2 + t.length) = L := by rfl)
    (hT3 : 3 ≤ T := by pm_omega) (hGoto : ∀ c1 pc, Post c1 → Post (goto c1 pc) := by intro _ _ h; exact h) :
    VDT o L c Post T B :=
  detTAt_noMem (la := 1) hb.left (by simp [SafeAll, Safe, fits_64 hw hK])
    (detTAt_ite_false hb.right hcnd
      (fun hbE => detTAt_mono (hE _ hbE
        ⟨spqrCore_regOnly hcs.1 (by rfl), fun h => smBufSync_avoid (hcs.2 h) (by rfl)⟩
        (by simp [execs, exec, set_regs, ht2]))
        (fun c1 h1 => hGoto c1 _ h1) rfl (by pm_omega) le_rfl)
      (by pm_omega) (by pm_omega)) rfl rfl rfl (by pm_omega) (by pm_omega)

private theorem vp_call {o o' L L' T T' B : Nat} {P Q : RAMCfg numRegs → Prop} {c : RAMCfg numRegs}
    (h : VTB o' L' P (fun _ => Q) T' (fun _ => B)) (hc : P c)
    (ho : o' = o := by pm_omega) (hL : L' = L := by rfl) (hT : T' ≤ T := by pm_omega) :
    VDT o L c Q T B :=
  detTAt_step_detTB_end h hc le_rfl (fun _ hx => hx) ho hL hT

private theorem core_set_q {topEnd q1 q2 : Nat} {s : SpqrMState} {regs : Fin numRegs → Nat} {mem : Nat → Nat}
    (hc : CI topEnd s q1 regs mem) (hq2 : q2 = q0) : CI topEnd s q2 regs mem :=
  spqrCore_sameMem hc (hq2.trans hc.queries_eq.symm) rfl rfl rfl rfl rfl hc.reg_end hc.reg_pos
    hc.reg_depth hc.reg_mode hc.reg_acc hc.reg_shift

private theorem core_reset_ash {topEnd q1 q2 : Nat} {s : SpqrMState} {regs : Fin numRegs → Nat} {mem : Nat → Nat}
    (hc : CI topEnd s q1 regs mem) (hq2 : q2 = q0) (hsh0 : s.shift = 0) (ha0 : s.acc = 0) :
    CI topEnd { s with acc := 0, shift := 0 } q2 regs mem :=
  spqrCore_sameMem hc (hq2.trans hc.queries_eq.symm) rfl rfl rfl rfl rfl hc.reg_end hc.reg_pos
    hc.reg_depth hc.reg_mode hc.reg_acc (hc.reg_shift.trans hsh0) (hAccV := ha0.symm)

private theorem core_clr_mode_raw {topEnd q1 q2 : Nat} {s : SpqrMState}
    {regs regs' : Fin numRegs → Nat} {mem : Nat → Nat}
    (hc : CI topEnd s q1 regs mem) (hq2 : q2 = q0) (hk : KeepReg spqrNeModeRegL regs' regs) (hrM0 : regs' rMode = 0) :
    CI topEnd { s with mode := 0 } q2 regs' mem :=
  spqrCore_sameMem hc (hq2.trans hc.queries_eq.symm) rfl (hk.get regHp) (hk.get regFp) (hk.get rW)
    (hk.get rMask) ((hk.get rEnd).trans hc.reg_end) ((hk.get rPos).trans hc.reg_pos)
    ((hk.get rDepth).trans hc.reg_depth) (by simp [encMT, hrM0])
    ((hk.get rAcc).trans hc.reg_acc) ((hk.get rShift).trans hc.reg_shift)

private theorem csym_clr_mode {o T B topEnd p1 : Nat} {s : SpqrMState} {c0 c : RAMCfg numRegs}
    (hb : BlockAt p o c0_rMode) (hw : 64 ≤ w)
    (hc : CI topEnd s c0.queries c0.data.regs c.data.mem) (hq : c.queries = c0.queries)
    (hk0 : KeepReg spqrNeModeRegL c.data.regs c0.data.regs) (hsync : p1 < topEnd → SmBufSync w x m0 p1 c0)
    (hs_pos : s.pos = p1) (hT : 1 ≤ T := by pm_omega) :
    VDT o 1 c (VO topEnd { s with mode := 0 }) T B :=
  detTAt_csym_ns_end hb (by csym_run_d c0_rMode) (by csym_eval []; exact fits_64 hw (by pm_omega)) (by csym_eval [])
    (fun _ hq1 hr1 hm1 =>
      let hk := keepReg_trans (keepReg_csym (rs := spqrNeModeRegL) hr1) hk0
      vo_of_core (hm1.symm ▸ core_clr_mode_raw hc ((hq1.trans hq).trans hc.queries_eq) hk (by csym_reg hr1 []))
        fun h => by dsimp only at h ⊢; rw [hs_pos] at h ⊢; exact keepReg_buf (hsync h) hk)
    rfl rfl hT

private abbrev V1EncRel (mem : Nat → Nat) (hp hpDyn : Nat) (s : SpqrMState) : Prop :=
  mem (hp + 95) ≤ mem hp ∧
  (s.slots 95 = 1 → mem (hp + 95) = mem hp ∧
    SliceChain mem (hp + 256) hpDyn (mem (hp + 97)) s.encPtsRev ∧
    SliceChain mem (hp + 256) hpDyn (mem (hp + 98)) s.encPolysRev) ∧
  (s.slots 95 = 0 → mem (hp + 95) < mem hp ∧
    (mem hp = 1 → mem (hp + 95) = 0 ∧
      SliceChain mem (hp + 256) hpDyn (mem (hp + 97)) [] ∧
      SliceChain mem (hp + 256) hpDyn (mem (hp + 98)) []))

private abbrev V1DecRel (mem : Nat → Nat) (hp hpDyn : Nat) (s : SpqrMState) : Prop :=
  mem (hp + 99) ≤ mem hp ∧
  (s.slots 99 = 1 → mem (hp + 99) = mem hp ∧ SliceChain mem (hp + 256) hpDyn (mem (hp + 102)) s.decPtsRev) ∧
  (s.slots 99 = 0 → mem (hp + 99) < mem hp ∧
    (mem hp = 1 → mem (hp + 99) = 0 ∧ SliceChain mem (hp + 256) hpDyn (mem (hp + 102)) []))

private theorem v1_enc_pres {mem mem' : Nat → Nat} {hpDyn hpDyn' : Nat} {s s' : SpqrMState}
    (hv1 : SpqrV1MemRel mem hp hpDyn s) (hdyn : hpDyn ≤ hpDyn')
    (hheap : ∀ a, hp + 256 ≤ a → a < hpDyn → mem' a = mem a) (hhp : mem' hp = mem hp)
    (h95 : mem' (hp + 95) = mem (hp + 95)) (h97 : mem' (hp + 97) = mem (hp + 97))
    (h98 : mem' (hp + 98) = mem (hp + 98)) (hs95 : s'.slots 95 = s.slots 95)
    (hep : s'.encPtsRev = s.encPtsRev) (hepo : s'.encPolysRev = s.encPolysRev) :
    V1EncRel mem' hp hpDyn' s' := by
  have hsc : ∀ {ptr xs}, SliceChain mem (hp + 256) hpDyn ptr xs → SliceChain mem' (hp + 256) hpDyn' ptr xs :=
    fun h => SliceChain_mono_hi hdyn (SliceChain_of_agree hheap h)
  rw [V1EncRel, hhp, h95, h97, h98, hs95, hep, hepo]
  exact ⟨hv1.enc_le, fun h1 => let ⟨h, c1, c2⟩ := hv1.enc_on h1; ⟨h, hsc c1, hsc c2⟩,
    fun h0 => let ⟨hlt, h1⟩ := hv1.enc_off h0; ⟨hlt, fun hg => let ⟨z, c1, c2⟩ := h1 hg; ⟨z, hsc c1, hsc c2⟩⟩⟩

private theorem v1_dec_pres {mem mem' : Nat → Nat} {hpDyn hpDyn' : Nat} {s s' : SpqrMState}
    (hv1 : SpqrV1MemRel mem hp hpDyn s) (hdyn : hpDyn ≤ hpDyn')
    (hheap : ∀ a, hp + 256 ≤ a → a < hpDyn → mem' a = mem a) (hhp : mem' hp = mem hp)
    (h99 : mem' (hp + 99) = mem (hp + 99)) (h102 : mem' (hp + 102) = mem (hp + 102))
    (hs99 : s'.slots 99 = s.slots 99) (hdp : s'.decPtsRev = s.decPtsRev) :
    V1DecRel mem' hp hpDyn' s' := by
  have hsc : ∀ {ptr xs}, SliceChain mem (hp + 256) hpDyn ptr xs → SliceChain mem' (hp + 256) hpDyn' ptr xs :=
    fun h => SliceChain_mono_hi hdyn (SliceChain_of_agree hheap h)
  rw [V1DecRel, hhp, h99, h102, hs99, hdp]
  exact ⟨hv1.dec_le, fun h1 => let ⟨h, c3⟩ := hv1.dec_on h1; ⟨h, hsc c3⟩,
    fun h0 => let ⟨hlt, h1⟩ := hv1.dec_off h0; ⟨hlt, fun hg => let ⟨z, c3⟩ := h1 hg; ⟨z, hsc c3⟩⟩⟩

private theorem v1_upd_encDec {mem mem' : Nat → Nat} {hpDyn hpDyn' : Nat} {s s' : SpqrMState}
    (hv1 : SpqrV1MemRel mem hp hpDyn s) (hpos : s.pos ≤ s'.pos)
    (hhp : mem' hp = mem hp) (h80 : mem' (hp + 80) = s'.slots 80) (h81 : mem' (hp + 81) = s'.slots 81)
    (hst : ∀ k, 82 ≤ k → k ≤ 103 → mem' (hp + 49 + k) = mem (hp + 49 + k))
    (hsc : ∀ k, isV1ScalarSlot k → mem' (hp + k) = mem (hp + k) ∧ s'.slots k = s.slots k)
    (henc : V1EncRel mem' hp hpDyn' s') (hdec : V1DecRel mem' hp hpDyn' s') :
    SpqrV1MemRel mem' hp hpDyn' s' :=
  { gen_pos := by rw [hhp]; exact ⟨hv1.gen_pos.1, le_trans hv1.gen_pos.2 (by pm_omega)⟩
    slot80 := h80, slot81 := h81
    stamps_le := fun k h1 h2 => by rw [hst k h1 h2, hhp]; exact hv1.stamps_le k h1 h2
    scalars := fun k hk => by
      have : 82 ≤ k ∧ k ≤ 103 := by unfold isV1ScalarSlot at hk; pm_omega
      obtain ⟨hm, hs⟩ := hsc k hk; rw [hst k this.1 this.2, hhp, hm, hs]; exact hv1.scalars k hk
    enc_le := henc.1, enc_on := henc.2.1, enc_off := henc.2.2
    dec_le := hdec.1, dec_on := hdec.2.1, dec_off := hdec.2.2 }

private theorem SpqrV1MemRel_setScalar {mem : Nat → Nat} {hpDyn k v : Nat} {s : SpqrMState}
    (hv1 : SpqrV1MemRel mem hp hpDyn s) (hk : isV1ScalarSlot k) :
    SpqrV1MemRel (Function.update (Function.update mem (hp + k) v) (hp + 49 + k) (mem hp)) hp hpDyn
      { s with slots := setSlot s.slots k v } := by
  have hkr : 82 ≤ k ∧ k ≤ 103 ∧ k ≠ 95 ∧ k ≠ 97 ∧ k ≠ 98 ∧ k ≠ 99 ∧ k ≠ 102 := by unfold isV1ScalarSlot at hk; pm_omega
  set m2 := Function.update (Function.update mem (hp + k) v) (hp + 49 + k) (mem hp)
  have hout : ∀ a, a ≠ hp + k ∧ a ≠ hp + 49 + k → m2 a = mem a := fun _ h => by simp [m2, h.1, h.2]
  have hhp : m2 hp = mem hp := hout hp (by pm_omega)
  have henc := v1_enc_pres hv1 le_rfl (fun _ _ _ => hout _ (by pm_omega)) hhp (hout _ (by pm_omega))
    (hout _ (by pm_omega)) (hout _ (by pm_omega)) (s' := { s with slots := setSlot s.slots k v })
    (by simp [setSlot, show (95 : Nat) ≠ k by pm_omega]) rfl rfl
  have hdec := v1_dec_pres hv1 le_rfl (fun _ _ _ => hout _ (by pm_omega)) hhp (hout _ (by pm_omega))
    (hout _ (by pm_omega)) (s' := { s with slots := setSlot s.slots k v })
    (by simp [setSlot, show (99 : Nat) ≠ k by pm_omega]) rfl
  exact { gen_pos := hhp ▸ hv1.gen_pos
          slot80 := by rw [hout _ (by pm_omega)]; simp [setSlot, show (80 : Nat) ≠ k by pm_omega, hv1.slot80]
          slot81 := by rw [hout _ (by pm_omega)]; simp [setSlot, show (81 : Nat) ≠ k by pm_omega, hv1.slot81]
          stamps_le := fun j hj1 hj2 => by
            rw [hhp]; by_cases hjk : j = k <;> [subst hjk; (rw [hout _ (by pm_omega)]; exact hv1.stamps_le j hj1 hj2)]
            simp [m2]
          scalars := fun j hj => by
            have : 82 ≤ j ∧ j ≤ 103 := by unfold isV1ScalarSlot at hj; pm_omega
            rw [hhp]; by_cases hjk : j = k
            · subst hjk; exact ⟨fun _ => by simp [m2, setSlot], fun hlt => by simp [m2] at hlt⟩
            · rw [hout _ (by pm_omega), hout _ (by pm_omega)]; simp [setSlot, hjk]; exact hv1.scalars j hj
          enc_le := henc.1, enc_on := henc.2.1, enc_off := henc.2.2
          dec_le := hdec.1, dec_on := hdec.2.1, dec_off := hdec.2.2 }

private theorem spqrCore_updMode0 {topEnd idx' : Nat} {s : SpqrMState} {sl' : Nat → Nat}
    {q q' : Nat} {regs regs' : Fin numRegs → Nat} {mem mem' : Nat → Nat}
    (hc : CI topEnd s q regs mem) (Dirty : Nat → Prop) (hag : ∀ a, ¬ Dirty a → mem' a = mem a)
    (hD : ∀ a, Dirty a → hp ≤ a ∧ a ≠ hp + 9 ∧ ¬ (hp + 104 ≤ a ∧ a ≤ hp + 115) ∧
      ¬ (hp + 117 ≤ a ∧ a ≤ hp + 130) ∧ a ≤ hp + 152)
    (hD_msg : ∀ a, hp + 104 ≤ a → a < hp + 104 + 2 * s.msgStk.length → ¬ Dirty a)
    (hq : q' = q) (hk : KeepReg spqrNeModeRegL regs' regs) (hr_mode : regs' rMode = 0)
    (h81 : sl' 81 = s.slots 81)
    (hvn : ∀ j, 1 ≤ j → j ≤ 8 → mem' (hp + j) = sl' j) (hch : ∀ j, 10 ≤ j → j ≤ 67 → mem' (hp + j) = sl' j)
    (hlnk : mem' (hp + 116) = hp + 12 * idx')
    (hv1 : SpqrV1MemRel mem' hp (regs regFp) { s with mode := 0, curLinkIdx := idx', slots := sl' }) :
    CI topEnd { s with mode := 0, curLinkIdx := idx', slots := sl' } q' regs' mem' :=
  have hfp := hk.get regFp
  spqrCore_updMem hc Dirty hag (fun a ha => (hD a ha).1) (fun a ha => by have := hD a ha; pm_omega)
    (fun a ha => by have := hD a ha; pm_omega) hq ((hk.get regHp).trans hc.reg_hp)
    (hfp ▸ hc.hp_dyn_lo) (hfp ▸ hc.hp_dyn_hi) ((hk.get rW).trans hc.reg_w) ((hk.get rMask).trans hc.reg_mask)
    ((hk.get rEnd).trans hc.reg_end) ((hk.get rPos).trans hc.reg_pos)
    ((hk.get rDepth).trans hc.reg_depth) (by simp [encMT, hr_mode])
    (by rw [hk.get rAcc]; simpa [encCtx, h81] using hc.reg_acc) ((hk.get rShift).trans hc.reg_shift)
    hvn hch ((hag _ (fun h => by have := hD _ h; pm_omega)).trans hc.acc_slot)
    ((hag _ (fun h => by have := hD _ h; pm_omega)).trans hc.err_slot)
    (fun hgd => by rw [hag _ (fun h => by have := hD _ h; pm_omega)]; simpa [h81] using hc.saved_ctx hgd) hlnk
    (by dsimp only; rw [h81]; exact MsgStkMem_of_agree hc.msg_stk (fun a h1 h2 => hag a (hD_msg a h1 h2)))
    (fun j h1 h2 => (hag _ (fun h => by have := hD _ h; pm_omega)).trans (hc.grp_stk j h1 h2)) (hfp ▸ hv1)

private theorem core_upd_low_slot {topEnd k v q : Nat} {s : SpqrMState}
    {regs regs' : Fin numRegs → Nat} {mem : Nat → Nat}
    (hc : CI topEnd s q regs mem) (hk : (1 ≤ k ∧ k ≤ 8) ∨ (10 ≤ k ∧ k ≤ 79))
    (hrk : KeepReg spqrNeModeRegL regs' regs) (hr_mode : regs' rMode = 0) :
    CI topEnd { s with mode := 0, slots := setSlot s.slots k v } q regs' (Function.update mem (hp + k) v) :=
  have h81 : setSlot s.slots k v 81 = s.slots 81 := by simp [setSlot, show (81 : Nat) ≠ k by pm_omega]
  spqrCore_updMode0 hc (· = hp + k) (fun _ h => Function.update_of_ne h _ _) (fun _ h => by pm_omega)
    (fun _ _ _ h => by pm_omega) rfl hrk hr_mode h81
    (fun j h1 h2 => by by_cases h : j = k <;> [subst h; simp [setSlot, h, hc.vn_slots j h1 h2]]; simp [setSlot])
    (fun j h1 h2 => by by_cases h : j = k <;> [subst h; simp [setSlot, h, hc.ch_slots j h1 h2]]; simp [setSlot])
    (by rw [Function.update_of_ne (by pm_omega)]; exact hc.link_slot)
    (SpqrV1MemRel_of_agree hc.v1_rel
      (fun a ha => Function.update_of_ne (by rcases ha with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> pm_omega) _ _)
      le_rfl (by simp [setSlot, show (80 : Nat) ≠ k by pm_omega]) h81
      (fun j hj => by unfold isV1ScalarSlot at hj; simp [setSlot, show j ≠ k by pm_omega])
      (by simp [setSlot, show (95 : Nat) ≠ k by pm_omega]) (by simp [setSlot, show (99 : Nat) ≠ k by pm_omega]))

private theorem core_upd_two_low {topEnd k v1 v2 q : Nat} {s : SpqrMState}
    {regs regs' : Fin numRegs → Nat} {mem : Nat → Nat}
    (hc : CI topEnd s q regs mem)
    (hk1 : (1 ≤ k ∧ k ≤ 8) ∨ (10 ≤ k ∧ k ≤ 79)) (hk2 : (1 ≤ k + 1 ∧ k + 1 ≤ 8) ∨ (10 ≤ k + 1 ∧ k + 1 ≤ 79))
    (hrk : KeepReg spqrNeModeRegL regs' regs) (hr_mode : regs' rMode = 0) :
    CI topEnd { s with mode := 0, slots := setSlot (setSlot s.slots k v1) (k + 1) v2 }
      q regs' (Function.update (Function.update mem (hp + k) v1) (hp + (k + 1)) v2) :=
  core_upd_low_slot (core_upd_low_slot hc hk1 (keepReg_upd_ne (r := rMode) (v := 0)) (by simp))
    hk2 (fun u hu => (hrk u hu).trans ((keepReg_upd_ne (r := rMode) (v := 0) (regs := regs) (by decide) u hu).symm)) hr_mode

private theorem core_upd_v1_scalar {topEnd k v q : Nat} {s : SpqrMState}
    {regs regs' : Fin numRegs → Nat} {mem : Nat → Nat}
    (hc : CI topEnd s q regs mem) (hk : isV1ScalarSlot k) (hstk4 : s.msgStk.length ≤ 4)
    (hrk : KeepReg spqrNeModeRegL regs' regs) (hr_mode : regs' rMode = 0) :
    CI topEnd { s with mode := 0, slots := setSlot s.slots k v } q regs'
      (Function.update (Function.update mem (hp + k) v) (hp + 49 + k) (mem hp)) :=
  have hk_rng : 82 ≤ k ∧ k ≤ 103 := by unfold isV1ScalarSlot at hk; pm_omega
  have hag : ∀ a, ¬(a = hp + k ∨ a = hp + 49 + k) →
      Function.update (Function.update mem (hp + k) v) (hp + 49 + k) (mem hp) a = mem a :=
    fun _ _ => by rw [Function.update_of_ne (by pm_omega), Function.update_of_ne (by pm_omega)]
  spqrCore_updMode0 hc (fun a => a = hp + k ∨ a = hp + 49 + k) hag (fun _ h => by pm_omega) (fun _ _ _ h => by pm_omega)
    rfl hrk hr_mode (by simp [setSlot, show (81 : Nat) ≠ k by pm_omega])
    (fun j h1 h2 => by rw [hag _ (by pm_omega)]; simp [setSlot, show j ≠ k by pm_omega, hc.vn_slots j h1 h2])
    (fun j h1 h2 => by rw [hag _ (by pm_omega)]; simp [setSlot, show j ≠ k by pm_omega, hc.ch_slots j h1 h2])
    ((hag _ (by pm_omega)).trans hc.link_slot)
    (SpqrV1MemRel_of_agree (SpqrV1MemRel_setScalar hc.v1_rel hk) (fun _ _ => rfl) le_rfl rfl rfl (fun _ _ => rfl) rfl rfl rfl rfl rfl)

private theorem core_upd_two_v1 {topEnd k v1 v2 q : Nat} {s : SpqrMState}
    {regs regs' : Fin numRegs → Nat} {mem : Nat → Nat}
    (hc : CI topEnd s q regs mem) (hk1 : isV1ScalarSlot k) (hk2 : isV1ScalarSlot (k + 1))
    (hstk4 : s.msgStk.length ≤ 4) (hrk : KeepReg spqrNeModeRegL regs' regs) (hr_mode : regs' rMode = 0) :
    CI topEnd { s with mode := 0, slots := setSlot (setSlot s.slots k v1) (k + 1) v2 } q regs'
      (Function.update (Function.update (Function.update (Function.update mem (hp + k) v1)
        (hp + (k + 1)) v2) (hp + k + 49) (mem hp)) (hp + k + 50) (mem hp)) := by
  have hk_rng : 82 ≤ k ∧ k ≤ 102 := by unfold isV1ScalarSlot at hk1 hk2; pm_omega
  have hcA := core_upd_v1_scalar (v := v1) hc hk1 hstk4 (keepReg_upd_ne (r := rMode) (v := 0)) (by simp)
  have hcB := core_upd_v1_scalar (v := v2) hcA hk2 hstk4
    (fun u hu => (hrk u hu).trans ((keepReg_upd_ne (r := rMode) (v := 0) (regs := regs) (by decide) u hu).symm)) hr_mode
  have hmem : Function.update (Function.update (Function.update (Function.update mem (hp + k) v1)
      (hp + 49 + k) (mem hp)) (hp + (k + 1)) v2) (hp + 49 + (k + 1))
      (Function.update (Function.update mem (hp + k) v1) (hp + 49 + k) (mem hp) hp) =
      Function.update (Function.update (Function.update (Function.update mem (hp + k) v1)
        (hp + (k + 1)) v2) (hp + k + 49) (mem hp)) (hp + k + 50) (mem hp) := by
    ext a; simp only [Function.update_apply]; split_ifs <;> pm_omega
  exact hmem ▸ hcB

private theorem core_upd_slot80 {topEnd q : Nat} {s : SpqrMState}
    {regs regs' : Fin numRegs → Nat} {mem : Nat → Nat}
    (hc : CI topEnd s q regs mem) (hrk : KeepReg spqrNeModeRegL regs' regs) (hr_mode : regs' rMode = 0) :
    CI topEnd { s with mode := 0, slots := setSlot s.slots 80 1 } q regs' (Function.update mem (hp + 80) 1) := by
  have hout : ∀ a, a ≠ hp + 80 → Function.update mem (hp + 80) 1 a = mem a := fun _ h => Function.update_of_ne h _ _
  have hv1 := hc.v1_rel
  exact spqrCore_updMode0 hc (· = hp + 80) hout (fun _ h => by pm_omega) (fun _ _ _ h => by pm_omega) rfl hrk hr_mode
    (by simp [setSlot]) (fun j h1 h2 => by rw [hout _ (by pm_omega)]; simp [setSlot, show j ≠ 80 by pm_omega, hc.vn_slots j h1 h2])
    (fun j h1 h2 => by rw [hout _ (by pm_omega)]; simp [setSlot, show j ≠ 80 by pm_omega, hc.ch_slots j h1 h2])
    ((hout _ (by pm_omega)).trans hc.link_slot)
    (v1_upd_encDec hv1 le_rfl (hout _ (by pm_omega)) (by simp [setSlot])
      (by rw [hout _ (by pm_omega)]; simpa [setSlot] using hv1.slot81) (fun _ _ _ => hout _ (by pm_omega))
      (fun j hj => by have : 82 ≤ j := by unfold isV1ScalarSlot at hj; pm_omega
                      exact ⟨hout _ (by pm_omega), by simp [setSlot, show j ≠ 80 by pm_omega]⟩)
      (v1_enc_pres hv1 le_rfl (fun _ _ _ => hout _ (by pm_omega)) (hout _ (by pm_omega)) (hout _ (by pm_omega))
        (hout _ (by pm_omega)) (hout _ (by pm_omega)) (s' := { s with mode := 0, slots := setSlot s.slots 80 1 }) (by simp [setSlot]) rfl rfl)
      (v1_dec_pres hv1 le_rfl (fun _ _ _ => hout _ (by pm_omega)) (hout _ (by pm_omega)) (hout _ (by pm_omega))
        (hout _ (by pm_omega)) (s' := { s with mode := 0, slots := setSlot s.slots 80 1 }) (by simp [setSlot]) rfl))

private theorem csym_core_low {topEnd k v p1 : Nat} {s : SpqrMState} {regs : SymRegs numRegs} {c c1 : RAMCfg numRegs}
    (hc : CI topEnd s c.queries c.data.regs c.data.mem) (hsync : p1 < topEnd → SmBufSync w x m0 p1 c)
    (hs_pos : s.pos = p1) (hk : (1 ≤ k ∧ k ≤ 8) ∨ (10 ≤ k ∧ k ≤ 79)) (hq : c1.queries = c.queries)
    (hr : c1.data.regs = SymRegs.eval regs c.data) (hm : c1.data.mem = Function.update c.data.mem (hp + k) v)
    (hrM : c1.data.regs rMode = 0) (hK : spqrNeModeRegL.all (fun u => !SymRegs.hasReg regs u) = true := by rfl) :
    VO topEnd { s with mode := 0, slots := setSlot s.slots k v } c1 :=
  let hkeep := keepReg_csym (rs := spqrNeModeRegL) hr hK
  vo_of_core (hm ▸ core_upd_low_slot (core_set_q hc (hq.trans hc.queries_eq)) hk hkeep hrM)
    fun hp_lt => by dsimp only at hp_lt ⊢; rw [hs_pos] at hp_lt ⊢; exact keepReg_buf (hsync hp_lt) hkeep

private theorem csym_core_v1 {topEnd k v p1 : Nat} {s : SpqrMState} {regs : SymRegs numRegs} {c c1 : RAMCfg numRegs}
    (hc : CI topEnd s c.queries c.data.regs c.data.mem) (hsync : p1 < topEnd → SmBufSync w x m0 p1 c)
    (hs_pos : s.pos = p1) (hk : isV1ScalarSlot k) (hstk4 : s.msgStk.length ≤ 4) (hq : c1.queries = c.queries)
    (hr : c1.data.regs = SymRegs.eval regs c.data)
    (hm : c1.data.mem = Function.update (Function.update c.data.mem (hp + k) v) (hp + 49 + k) (c.data.mem hp))
    (hrM : c1.data.regs rMode = 0) (hK : spqrNeModeRegL.all (fun u => !SymRegs.hasReg regs u) = true := by rfl) :
    VO topEnd { s with mode := 0, slots := setSlot s.slots k v } c1 :=
  let hkeep := keepReg_csym (rs := spqrNeModeRegL) hr hK
  vo_of_core (hm ▸ core_upd_v1_scalar (core_set_q hc (hq.trans hc.queries_eq)) hk hstk4 hkeep hrM)
    fun hp_lt => by dsimp only at hp_lt ⊢; rw [hs_pos] at hp_lt ⊢; exact keepReg_buf (hsync hp_lt) hkeep

private theorem vFailAt {o L T topEnd p1 : Nat} {sPre sOut : SpqrMState} {c : RAMCfg numRegs}
    (hb : BlockAt p o spqrFailCode) (hw : 64 ≤ w) (hfit : Fits w (VB topEnd)) (hp1_le : p1 ≤ topEnd)
    (hsOut : sOut = spqrMFail topEnd { sPre with pos := p1, acc := 0, shift := 0, mode := 0 })
    (hc : CI topEnd { sPre with pos := p1 } c.queries c.data.regs c.data.mem)
    (hL : 14 = L := by pm_omega) (hT : 14 ≤ T := by pm_omega) :
    VDT o L c (VO topEnd sOut) T (VB topEnd) :=
  spqrFailCode_sym hb hw hfit (by dsimp; exact hp1_le) hc (fun _ _ => rfl)
    (fun _ hce _ _ _ _ => by rw [hsOut]; exact ⟨hce, fun hlt => by simp [spqrMFail] at hlt⟩) hL hT

/-! ## 3. Shared fail/skip combinators and scalar/slice/`mode8` leaf proofs -/

private theorem skipBytesTail_detTB (o : Nat) (hb : BlockAt p o (skipBytesTail o))
    {hb0 p1 val : Nat} {bs : Bytes} {sMid : SpqrMState}
    (hw : 64 ≤ w) (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs))
    (hfit : Fits w (VB bs.length)) (hs_pos : sMid.pos = p1) (hs_mode : sMid.mode = 0) (hval_le : p1 + val ≤ bs.length) :
    VTB o 17 (fun c => CS bs.length sMid p1 c ∧ c.data.regs t1 = val)
      (fun _ c' => VO bs.length { sMid with pos := p1 + val } c')
      (if val = 0 then 1 else 17) (fun _ => VB bs.length) := by
  refine detTAt_intro fun c0 ⟨⟨hc0, hsync0⟩, ht1_0⟩ => ?_
  by_cases hv0 : val = 0
  · subst hv0; simp only [↓reduceIte]
    have hs_eq : { sMid with pos := p1 + 0 } = sMid := by cases sMid; dsimp only at hs_pos ⊢; congr; pm_omega
    exact spqr_iteT hb (by simp only [condHolds, decide_eq_true_eq]; rw [ht1_0, hc0.reg_mode, encMT, ite_eq_left hs_mode])
      (fun _ => detTAt_done (by rw [hs_eq]; exact vo_of_core hc0 fun h => by rw [hs_pos] at h ⊢; exact hsync0 h))
  · simp only [hv0, ↓reduceIte]
    have hw0 : 0 < w := by pm_omega
    obtain ⟨_, _, hxh⟩ := blob_facts hw0 hBlob
    have hdiv_le : (9 * (p1 + val)) / w ≤ 9 * bs.length := le_trans (Nat.div_le_self _ _) (by pm_omega)
    have hx_le : x + 1 + (9 * (p1 + val)) / w < hp := by
      have := Nat.div_le_div_right (c := w) (show 9 * (p1 + val) ≤ 9 * bs.length by pm_omega); pm_omega
    have hP : c0.data.regs rPos = p1 := hc0.reg_pos.trans hs_pos
    have hmod_lt : (9 * (p1 + val)) % w < w := Nat.mod_lt _ hw0
    have hmw : (c0.data.mem (x + 1 + (9 * (p1 + val)) / w) &&& (2 ^ w - 1)) < 2 ^ w := by
      rw [and_two_pow_sub_one]; exact Nat.mod_lt _ (Nat.two_pow_pos w)
    refine spqr_iteF hb
      (by simp only [condHolds, decide_eq_false_iff_not]; rw [ht1_0, hc0.reg_mode, encMT, ite_eq_left hs_mode]; exact hv0)
      (fun hbAdv => detTAt_csym_ns_end hbAdv (by csym_run_d skipBytesAdvSync)
        (by csym_eval [hc0.reg_hp, hc0.reg_w, hc0.reg_mask, hP, ht1_0, hc0.x1_slot]
            (try repeat' with_reducible refine And.intro ?_ ?_); all_goals first
              | exact True.intro | (apply fits_mono hfit; pm_omega) | exact hmw
              | exact fits_mono hmw (Nat.shiftRight_le _ _)
              | exact fits_mono Nat.lt_two_pow_self (le_of_lt hmod_lt)
              | exact fits_mono Nat.lt_two_pow_self (Nat.sub_le _ _))
        (by csym_eval [hc0.reg_hp, hc0.reg_w, hP, ht1_0, hc0.x1_slot]; pm_omega)
        (fun c1 hq1 hr1 hm1 =>
          vo_of_core (spqrCore_sameMem hc0 hq1 hm1 (csym_reg_keep hr1 regHp) (csym_reg_keep hr1 regFp)
              (csym_reg_keep hr1 rW) (csym_reg_keep hr1 rMask) ((csym_reg_keep hr1 rEnd).trans hc0.reg_end)
              (by csym_reg hr1 [hP, ht1_0]) ((csym_reg_keep hr1 rDepth).trans hc0.reg_depth)
              ((csym_reg_keep hr1 rMode).trans hc0.reg_mode) ((csym_reg_keep hr1 rAcc).trans hc0.reg_acc)
              ((csym_reg_keep hr1 rShift).trans hc0.reg_shift)
              (hPosLe := by dsimp only; rw [hs_pos]; pm_omega) (hSaved := hc0.saved_ctx)
              (hMsg := hc0.msg_stk) (hGrp := hc0.grp_stk))
            fun _ => by
              have hm_src := hc0.mem_low _ hx_le
              exact ⟨by csym_reg hr1 [hc0.reg_hp, hc0.reg_w, hP, ht1_0, hc0.x1_slot],
                by csym_reg hr1 [hc0.reg_hp, hc0.reg_w, hc0.reg_mask, hP, ht1_0, hc0.x1_slot, hm_src],
                by csym_reg hr1 [hc0.reg_w, hP, ht1_0]⟩)
        rfl rfl (by decide))

private theorem subPos_ite_detTB (okArm : List (RAMInstr numRegs)) (o len le tOk tBound : Nat)
    (hb : BlockAt p o (subPosPre ++ iteCode (.lt t3 t1) okArm spqrFailCode (o + 1)))
    {topEnd p1 val : Nat} {sPre sOut : SpqrMState}
    (hw : 64 ≤ w) (hfit : Fits w (VB topEnd)) (hce : sPre.curEnd ≤ topEnd) (hp1_ce : p1 ≤ sPre.curEnd)
    (hFail_eq : sPre.curEnd - p1 < val → sOut = spqrMFail topEnd { sPre with pos := p1, acc := 0, shift := 0, mode := 0 })
    (hFail_t : sPre.curEnd - p1 < val → 16 ≤ tBound)
    (hOk : ¬ (sPre.curEnd - p1 < val) → BlockAt p (o + 2) okArm →
      VTB (o + 2) le (VP topEnd sPre p1 val) (fun _ c' => VO topEnd sOut c') tOk (fun _ => VB topEnd) ∧
      tOk + 3 ≤ tBound)
    (hle : okArm.length = le := by rfl) (hlen : 1 + (le + 2 + 14) = len := by pm_omega) :
    VTB o len (VP topEnd sPre p1 val) (fun _ c' => VO topEnd sOut c') tBound (fun _ => VB topEnd) := by
  have hbOk : BlockAt p (o + 2) okArm := by
    simpa only [show subPosPre.length = 1 from rfl, Nat.add_assoc] using iteElseBlk hb.right
  refine detTAt_intro fun c0 ⟨hc0, hfp0, hmhp0, ht1_0, hsync0⟩ => ?_
  have hTge : 3 ≤ tBound := by by_cases h : sPre.curEnd - p1 < val <;> [have := hFail_t h; have := (hOk h hbOk).2] <;> pm_omega
  refine detTAt_csym_ns 1 hb.left (by csym_run_d subPosPre)
    (by csym_eval [hc0.reg_depth, hc0.reg_pos]; exact fits_mono hfit (by pm_omega)) (by csym_eval [])
    (fun c1 hq1 hr1 hm1 => ?_) rfl rfl (by pm_omega) (by pm_omega)
  have hv1 : VP topEnd sPre p1 val c1 :=
    ⟨spqrCore_sym_ns hc0 hq1 hr1 hm1, (csym_reg_keep hr1 regFp).trans_le hfp0, hm1.symm ▸ hmhp0,
     (csym_reg_keep hr1 t1).trans ht1_0, fun h => smBufSync_sym (hsync0 h) hr1⟩
  have ht3_1 : c1.data.regs t3 = sPre.curEnd - p1 := by csym_reg hr1 [hc0.reg_depth, hc0.reg_pos]
  by_cases hrem : sPre.curEnd - p1 < val
  · have ht16 := hFail_t hrem
    exact spqr_iteT hb.right (by simp only [condHolds, decide_eq_true_eq, ht3_1, hv1.2.2.2.1]; exact hrem)
      (fun hbF => vFailAt hbF hw hfit (le_trans hp1_ce hce) (hFail_eq hrem) hv1.1 rfl (by pm_omega))
      rfl (by simp only [hle, spqrFailCode_length]; pm_omega) (by pm_omega)
  · obtain ⟨hOkD, htOk⟩ := hOk hrem hbOk
    exact spqr_iteF hb.right (by simp only [condHolds, decide_eq_false_iff_not, ht3_1, hv1.2.2.2.1]; exact hrem)
      (fun _ => vp_call hOkD hv1 (by change o + 2 = o + 1 + 1; pm_omega) hle.symm (by pm_omega))
      rfl (by simp only [hle, spqrFailCode_length]; pm_omega) (by pm_omega)

private theorem mode1_c0_detTB (o : Nat) (hb : BlockAt p o c0_rMode)
    {topEnd p1 val : Nat} {sPre : SpqrMState}
    (hw : 64 ≤ w) (hm1 : sPre.mode = 1) (hsh0 : sPre.shift = 0) (ha0 : sPre.acc = 0) :
    VTB o 1 (VP topEnd sPre p1 val) (fun _ c' => VO topEnd (spqrValRamOut topEnd p1 val sPre) c') 1 (fun _ => VB topEnd) := by
  rw [show spqrValRamOut topEnd p1 val sPre = { sPre with pos := p1, acc := 0, shift := 0, mode := 0 } by
    simp [spqrValRamOut, spqrFinishVal, hm1]]
  exact detTAt_intro fun c0 ⟨hc0, _, _, _, hsync0⟩ =>
    csym_clr_mode hb hw (core_reset_ash hc0 hc0.queries_eq hsh0 ha0) rfl (fun _ _ => rfl) hsync0 rfl

private theorem mode6_detTB (o : Nat) (hb : BlockAt p o (valBoolCode o))
    {topEnd p1 val : Nat} {sPre : SpqrMState}
    (hw : 64 ≤ w) (hfit : Fits w (VB topEnd)) (hInv : SpqrMInv topEnd sPre)
    (hm6 : sPre.mode = 6) (hsh0 : sPre.shift = 0) (ha0 : sPre.acc = 0) :
    VTB o 11 (VP topEnd sPre p1 val) (fun _ c' => VO topEnd (spqrValRamOut topEnd p1 val sPre) c') 10 (fun _ => VB topEnd) := by
  have htgt : sPre.target = 103 := (hInv.mt_ok.2.2.2.2.2.1 hm6).1
  have hstk4 : sPre.msgStk.length ≤ 4 := by rw [validMsgTiers_len hInv.tiers_ok]; exact spqrMInv_msgDepth_le hInv
  set bv := if val = 0 then 0 else 1
  rw [show spqrValRamOut topEnd p1 val sPre =
      { sPre with pos := p1, acc := 0, shift := 0, mode := 0, slots := setSlot sPre.slots 103 bv } by
    simp [spqrValRamOut, spqrFinishVal, hm6, htgt, bv]]
  obtain ⟨hbCl, hbSt⟩ := spqr_split (oB := o + 3) (la := 3) hb
  have hStAt : ∀ c1, CS topEnd { sPre with pos := p1 } p1 c1 → c1.data.regs t1 = bv →
      VDT (o + 3) 8 c1 (VO topEnd { sPre with pos := p1, acc := 0, shift := 0, mode := 0, slots := setSlot sPre.slots 103 bv }) 8 (VB topEnd) :=
    fun c1 ⟨hc1, hsync1⟩ ht1 => detTAt_csym_end hbSt (by csym_run_d valBoolStore)
      (by csym_eval [hc1.reg_hp]; vfits hw hfit) (by csym_eval [hc1.reg_hp]; pm_omega)
      (fun _ hq2 hr2 hm2 => csym_core_v1 (core_reset_ash hc1 hc1.queries_eq hsh0 ha0) hsync1 rfl
        (by unfold isV1ScalarSlot; pm_omega) hstk4 hq2 hr2
        (by csym_eval [hc1.reg_hp, ht1, show hp + (103 + 49) = hp + 49 + 103 by pm_omega] at hm2; exact hm2)
        (by csym_reg hr2 []))
  refine detTAt_intro fun c0 ⟨hc0, _, _, ht1_0, hsync0⟩ => ?_
  by_cases hv0 : val = 0
  · exact detTAt_ite_false_nil_seq (lIte := 3) hbCl
      (by simp only [condHolds, decide_eq_false_iff_not]; rw [hc0.reg_shift, hsh0, ht1_0, hv0]; pm_omega)
      (hStAt _ ⟨hc0, hsync0⟩ (by simpa [bv, hv0] using ht1_0)) rfl rfl (by pm_omega) (by pm_omega)
  · exact detTAt_ite_true_seq (lIte := 3) (tT := 1) hbCl
      (by simp only [condHolds, decide_eq_true_eq]; rw [hc0.reg_shift, hsh0, ht1_0]; pm_omega)
      (fun hb1 => detTAt_csym_ns_end hb1 (by csym_run_d c1_t1) (by csym_eval []; exact fits_64 hw (by pm_omega)) (by csym_eval [])
        (fun c1 hq1 hr1 hm1 => detTAt_reidx (hStAt c1 ⟨spqrCore_sym_ns hc0 hq1 hr1 hm1, fun h => smBufSync_sym (hsync0 h) hr1⟩
          (by csym_reg hr1 [bv, hv0])) rfl rfl (by pm_omega)) rfl rfl (by decide)) rfl rfl (by pm_omega) (by pm_omega)

private theorem mode5_detTB (o : Nat) (hb : BlockAt p o (valU64Disp o))
    {topEnd p1 val : Nat} {sPre : SpqrMState}
    (hw : 64 ≤ w) (hfit : Fits w (VB topEnd)) (hInv : SpqrMInv topEnd sPre)
    (hm5 : sPre.mode = 5) (hsh0 : sPre.shift = 0) (ha0 : sPre.acc = 0) :
    VTB o 22 (VP topEnd sPre p1 val) (fun _ c' => VO topEnd (spqrValRamOut topEnd p1 val sPre) c') 14 (fun _ => VB topEnd) := by
  have hstk4 : sPre.msgStk.length ≤ 4 := by rw [validMsgTiers_len hInv.tiers_ok]; exact spqrMInv_msgDepth_le hInv
  rw [show spqrValRamOut topEnd p1 val sPre =
      { sPre with pos := p1, acc := 0, shift := 0, mode := 0, slots := setSlot sPre.slots sPre.target val } by
    simp [spqrValRamOut, spqrFinishVal, hm5]]
  refine detTAt_intro fun c0 hv0 => ?_
  rcases hInv.mt_ok.2.2.2.2.1 hm5 with ht12 | ht15 | ⟨ht83, _⟩
  · exact vp_iteT hb hw hv0 (by rw [(cond_const_t2_rM hv0.1.reg_mode).2.2]; simp [encMT, hm5, ht12])
      (fun _ hb12 hv1 _ => detTAt_csym_end hb12 (by csym_run_d valU64_12)
        (by csym_eval [hv1.1.reg_hp]; vfits hw hfit) (by csym_eval [hv1.1.reg_hp]; pm_omega)
        (fun _ hq2 hr2 hm2 => csym_core_low (core_reset_ash hv1.1 hv1.1.queries_eq hsh0 ha0) hv1.2.2.2.2 rfl
          (Or.inr ⟨by pm_omega, by pm_omega⟩) hq2 hr2 (by rw [ht12]; csym_eval [hv1.1.reg_hp, hv1.2.2.2.1] at hm2; exact hm2)
          (by csym_reg hr2 [])) rfl rfl (by decide))
  · exact vp_iteF hb hw hv0 (by rw [(cond_const_t2_rM hv0.1.reg_mode).2.2]; simp [encMT, hm5, ht15])
      (fun _ hbHi hv1 _ => vp_iteT hbHi hw hv1 (by rw [(cond_const_t2_rM hv1.1.reg_mode).2.2]; simp [encMT, hm5, ht15])
        (fun _ hb15 hv2 _ => detTAt_csym_end hb15 (by csym_run_d valU64_15)
          (by csym_eval [hv2.1.reg_hp]; vfits hw hfit) (by csym_eval [hv2.1.reg_hp]; pm_omega)
          (fun _ hq3 hr3 hm3 => csym_core_low (core_reset_ash hv2.1 hv2.1.queries_eq hsh0 ha0) hv2.2.2.2.2 rfl
            (Or.inr ⟨by pm_omega, by pm_omega⟩) hq3 hr3 (by rw [ht15]; csym_eval [hv2.1.reg_hp, hv2.2.2.2.1] at hm3; exact hm3)
            (by csym_reg hr3 [])) rfl rfl (by decide)))
  · exact vp_iteF hb hw hv0 (by rw [(cond_const_t2_rM hv0.1.reg_mode).2.2]; simp [encMT, hm5, ht83])
      (fun _ hbHi hv1 _ => vp_iteF hbHi hw hv1 (by rw [(cond_const_t2_rM hv1.1.reg_mode).2.2]; simp [encMT, hm5, ht83])
        (fun _ hb83 hv2 _ => detTAt_csym_end hb83 (by csym_run_d valU64_83)
          (by csym_eval [hv2.1.reg_hp]; vfits hw hfit) (by csym_eval [hv2.1.reg_hp]; pm_omega)
          (fun _ hq3 hr3 hm3 => csym_core_v1 (core_reset_ash hv2.1 hv2.1.queries_eq hsh0 ha0) hv2.2.2.2.2 rfl
            (by unfold isV1ScalarSlot; pm_omega) hstk4 hq3 hr3
            (by rw [ht83]; csym_eval [hv2.1.reg_hp, hv2.2.2.2.1, show hp + (83 + 49) = hp + 49 + 83 by pm_omega] at hm3; exact hm3)
            (by csym_reg hr3 [])) rfl rfl (by decide)))

private theorem mode4_detTB (o : Nat) (hb : BlockAt p o (valU32Code o))
    {topEnd p1 val : Nat} {sPre : SpqrMState}
    (hw : 64 ≤ w) (hfit : Fits w (VB topEnd)) (hInv : SpqrMInv topEnd sPre)
    (hm4 : sPre.mode = 4) (hsh0 : sPre.shift = 0) (ha0 : sPre.acc = 0) :
    VTB o 29 (VP topEnd sPre p1 val) (fun _ c' => VO topEnd (spqrValRamOut topEnd p1 val sPre) c') 19 (fun _ => VB topEnd) := by
  have hstk4 : sPre.msgStk.length ≤ 4 := by rw [validMsgTiers_len hInv.tiers_ok]; exact spqrMInv_msgDepth_le hInv
  have h19 := hInv.link_cnt.1; have hidx4 := hInv.link_cnt.2.1; set v32 := val % 2 ^ 32
  rw [show spqrValRamOut topEnd p1 val sPre =
      { sPre with pos := p1, acc := 0, shift := 0, mode := 0, slots := setSlot sPre.slots sPre.target v32 } by
    simp [spqrValRamOut, spqrFinishVal, hm4, v32]]
  obtain ⟨hbPre, hbIte⟩ := spqr_split (oB := o + 6) (la := 6) hb
  refine detTAt_intro fun c0 ⟨hc0, _, _, ht1_0, hsync0⟩ => ?_
  have hmask32 : (1 <<< 32) - 1 = 2 ^ 32 - 1 := by decide
  have hv32_fit : Fits w (val &&& ((1 <<< 32) - 1)) := by
    rw [hmask32, and_two_pow_sub_one]
    exact fits_64 hw (lt_trans (Nat.mod_lt _ (Nat.two_pow_pos 32)) (Nat.pow_lt_pow_right (by decide) (by decide)))
  refine detTAt_csym_ns 6 hbPre (by csym_run_d valU32MaskPre) (by csym_eval [ht1_0]; vfits hw hfit) (by csym_eval [])
    (fun c1 hq1 hr1 hm1 => ?_)
  have hc1 := spqrCore_sym_ns hc0 hq1 hr1 hm1
  have ht1_1 : c1.data.regs t1 = v32 := by csym_reg hr1 [ht1_0, hmask32, and_two_pow_sub_one, v32]
  have ht3_1 : c1.data.regs t3 = 211 := by csym_reg hr1 []
  have hsync1 : p1 < topEnd → SmBufSync w x m0 p1 c1 := fun h => smBufSync_sym (hsync0 h) hr1
  by_cases hlink : 20 ≤ sPre.target ∧ sPre.target < 80
  · have htc4 := (hInv.mt_ok.2.2.2.1 hm4).2 hlink.1 hlink.2
    have hrM_rng : 211 < encMT (AT topEnd) { sPre with pos := p1 } ∧ encMT (AT topEnd) { sPre with pos := p1 } ≤ 218 := by
      rw [encMT_with_pos]; simp only [encMT, hm4, hlink, and_self, Nat.reduceEqDiff, ↓reduceIte]; split_ifs <;> decide
    have hoff_eq : 12 * sPre.curLinkIdx + (encMT (AT topEnd) { sPre with pos := p1 } - 191) = sPre.target := by
      rw [encMT_with_pos]; have : sPre.curLinkIdx < 5 := by pm_omega
      interval_cases sPre.curLinkIdx <;> rcases htc4 with ht | ht <;> simp [encMT, hm4, ht]
    exact spqr_iteT hbIte (by simp only [condHolds, decide_eq_true_eq, ht3_1, hc1.reg_mode]; exact hrM_rng.1)
      (fun hbLk => detTAt_csym_end hbLk (by csym_run_d valU32LinkCode)
        (by csym_eval [hc1.reg_hp, hc1.link_slot, hc1.reg_mode]; vfits hw hfit)
        (by csym_eval [hc1.reg_hp, hc1.link_slot, hc1.reg_mode]; pm_omega)
        (fun _ hq2 hr2 hm2 => csym_core_low (core_reset_ash hc1 hc1.queries_eq hsh0 ha0) hsync1 rfl
          (Or.inr ⟨by pm_omega, by pm_omega⟩) hq2 hr2
          (by csym_eval [hc1.reg_hp, hc1.link_slot, hc1.reg_mode, ht1_1,
                show (hp + 12 * sPre.curLinkIdx) + (encMT (AT topEnd) { sPre with pos := p1 } - 191) = hp + sPre.target by pm_omega] at hm2
              exact hm2)
          (by csym_reg hr2 [])) rfl rfl (by decide))
  · have hm4_cases := (hInv.mt_ok.2.2.2.1 hm4).1
    have hrm1 : c1.data.regs rMode = 110 + sPre.target := hc1.reg_mode.trans (by simp [encMT, hm4, hlink])
    refine spqr_iteF hbIte (by simp only [condHolds, decide_eq_false_iff_not, ht3_1, hrm1]; pm_omega) (fun hbDir => ?_)
    obtain ⟨hbDP, hbDS⟩ := spqr_split (oB := o + 12) (la := 5)
      (show BlockAt p (o + 7) (valU32DirectPre ++ valU32StampIte (o + 12)) from hbDir)
    refine detTAt_reidx (o' := o + 7) (L' := 13) (T' := 11) ?_ rfl (valU32Direct_length (o + 6 + 1)).symm le_rfl
    refine detTAt_csym 5 hbDP (by csym_run_d valU32DirectPre)
      (by csym_eval [hc1.reg_hp, hrm1]; vfits hw hfit) (by csym_eval [hc1.reg_hp, hrm1]; pm_omega) (fun c2 hq2 hr2 hm2 => ?_)
    have hkeep2 : KeepReg spqrNeModeRegL c2.data.regs c1.data.regs := keepReg_csym hr2
    have hq2' := hq2.trans hc1.queries_eq; have hH2 : c2.data.regs regHp = hp := (hkeep2.get regHp).trans hc1.reg_hp
    have ht2_2 : c2.data.regs t2 = hp + sPre.target := by csym_reg hr2 [hc1.reg_hp, hrm1]; pm_omega
    have ht3_2 : c2.data.regs t3 = 205 := by csym_reg hr2 []
    have hrM2 : c2.data.regs rMode = 110 + sPre.target := (csym_reg_keep hr2 rMode).trans hrm1
    csym_eval [hc1.reg_hp, hrm1, ht1_1, show 110 + sPre.target - 110 = sPre.target by pm_omega] at hm2
    rcases (show ((1 ≤ sPre.target ∧ sPre.target ≤ 8) ∨ (10 ≤ sPre.target ∧ sPre.target ≤ 18)) ∨
        (sPre.target = 96 ∨ sPre.target = 100 ∨ sPre.target = 101) by pm_omega) with hlow | hv1_t
    · exact spqr_iteF hbDS (by simp only [condHolds, decide_eq_false_iff_not, ht3_2, hrM2]; pm_omega)
        (fun hb0 => detTAt_csym_ns_end hb0 (by csym_run_d c0_rMode) (by csym_eval []; exact fits_64 hw (by pm_omega)) (by csym_eval [])
          (fun _ hq3 hr3 hm3 =>
            let hk' := keepReg_trans (keepReg_csym (rs := spqrNeModeRegL) hr3) hkeep2
            vo_of_core ((hm3.trans hm2) ▸ core_upd_low_slot (core_reset_ash hc1 (hq3.trans hq2') hsh0 ha0) (by pm_omega) hk' (by csym_reg hr3 []))
              fun h => keepReg_buf (hsync1 h) hk') rfl rfl (by decide))
    · exact spqr_iteT hbDS (by simp only [condHolds, decide_eq_true_eq, ht3_2, hrM2]; pm_omega)
        (fun hbSt => detTAt_csym_end hbSt (by csym_run_d valU32StampTail)
          (by csym_eval [hH2, ht2_2]; vfits hw hfit) (by csym_eval [hH2, ht2_2]; pm_omega)
          (fun c3 hq3 hr3 hm3 =>
            let hk' := keepReg_trans (keepReg_csym (rs := spqrNeModeRegL) hr3) hkeep2
            have hm3' : c3.data.mem = Function.update (Function.update c1.data.mem (hp + sPre.target) v32)
                (hp + 49 + sPre.target) (c1.data.mem hp) := by
              csym_eval [hH2, ht2_2, hm2, show hp + sPre.target + 49 = hp + 49 + sPre.target by pm_omega] at hm3
              rw [hm3]; upd_ne
            vo_of_core (hm3' ▸ core_upd_v1_scalar (core_reset_ash hc1 (hq3.trans hq2') hsh0 ha0)
              (by unfold isV1ScalarSlot; pm_omega) hstk4 hk' (by csym_reg hr3 []))
              fun h => keepReg_buf (hsync1 h) hk') rfl rfl (by decide))

private theorem mode8_detTB (o : Nat) (hb : BlockAt p o (mode8Disp o))
    {hb0 p1 val : Nat} {bs : Bytes} {sPre : SpqrMState}
    (hw : 64 ≤ w) (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs))
    (hfit : Fits w (VB bs.length)) (hInv : SpqrMInv bs.length sPre) (hm8 : sPre.mode = 8)
    (hsh0 : sPre.shift = 0) (ha0 : sPre.acc = 0) (hp1_eq : p1 = sPre.pos + 1) (hlt_ce : sPre.pos < sPre.curEnd) :
    let tB := if sPre.curEnd - p1 < val then 16 else if val = 0 then 15 else 31
    VTB o 45 (VP bs.length sPre p1 val) (fun _ c' => VO bs.length (spqrValRamOut bs.length p1 val sPre) c') tB (fun _ => VB bs.length) := by
  dsimp only; have hce := spqrMInv_curEnd_le hInv
  refine subPos_ite_detTB (mode8OkBlock (o + 2)) o 45 28 (if val = 0 then 12 else 28) _ hb hw hfit hce
    (by pm_omega) (fun hrem => by simp [spqrValRamOut, spqrFinishVal, hm8, hrem]) (fun hrem => by simp [hrem])
    (fun hrem hbOk => ⟨?_, by simp only [hrem, ↓reduceIte]; split_ifs <;> pm_omega⟩)
  have hval_le : p1 + val ≤ bs.length := by pm_omega
  obtain ⟨hbWr, hbSk⟩ := spqr_split (oB := o + 13) (la := 11) hbOk
  set sl : SliceRef := ⟨p1, val⟩
  let sMid : SpqrMState := let s0 := { sPre with pos := p1, acc := 0, shift := 0, mode := 0 }
    if sPre.target = 0 then { s0 with encPtsRev := sl :: sPre.encPtsRev }
    else if sPre.target = 1 then { s0 with encPolysRev := sl :: sPre.encPolysRev }
    else { s0 with decPtsRev := sl :: sPre.decPtsRev }
  have hsOut_eq : { sMid with pos := p1 + val } = spqrValRamOut bs.length p1 val sPre := by
    simp only [spqrValRamOut, spqrFinishVal, hm8, Nat.reduceEqDiff, hrem, ↓reduceIte, sMid, sl]; split_ifs <;> rfl
  have hm8_tgt := hInv.mt_ok.2.2.2.2.2.2.2 hm8
  set headOff := if sPre.target = 0 then 97 else if sPre.target = 1 then 98 else 102
  have hrM_eq : encMT (AT bs.length) { sPre with pos := p1 } = headOff := by rw [encMT_with_pos]; simp [encMT, hm8, headOff]
  have hhead_b : 97 ≤ headOff ∧ headOff ≤ 102 := by dsimp only [headOff]; split_ifs <;> pm_omega
  have hhead_c : headOff = 97 ∨ headOff = 98 ∨ headOff = 102 := by dsimp only [headOff]; split_ifs <;> pm_omega
  have hgd0 : sPre.grpDepth = 0 := hInv.mt_ok.2.1 (by pm_omega)
  have hfields : sMid.pos = p1 ∧ sMid.mode = 0 ∧ (∀ k, sMid.slots k = sPre.slots k) ∧ sMid.ctx = sPre.ctx ∧
      sMid.grpDepth = 0 ∧ sMid.msgDepth = sPre.msgDepth ∧ sMid.curEnd = sPre.curEnd ∧ sMid.msgStk = sPre.msgStk ∧
      sMid.shift = 0 ∧ sMid.acc = 0 ∧ sMid.err = sPre.err ∧ sMid.curLinkIdx = sPre.curLinkIdx := by
    dsimp only [sMid]; split_ifs <;> exact ⟨rfl, rfl, fun _ => rfl, rfl, hgd0, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hsMid_pos, hsMid_mode, hsl_eq, hsMid_ctx, hsMid_gd, hsMid_md, hsMid_ce, hsMid_stk, hsMid_sh, hsMid_acc, hsMid_err, hsMid_idx⟩ := hfields
  refine detTAt_intro fun c ⟨hc, hfp_b, _, ht1, hsync⟩ => ?_
  have hrm : c.data.regs rMode = headOff := hc.reg_mode.trans hrM_eq
  set fp0 := c.data.regs regFp with hfp0_def; have hfp0_lo : hp + 256 ≤ fp0 := hc.hp_dyn_lo
  have hfp3_hi : fp0 + 3 ≤ hp + 256 + 3 * p1 := by pm_omega
  refine detTAt_csym 11 hbWr (by csym_run_d mode8WriteCode)
    (by csym_eval [hc.reg_hp, hrm]; vfits hw hfit) (by csym_eval [hc.reg_hp, hrm]; pm_omega)
    (fun c1 hq1 hr1 hm1 => ?_) rfl rfl (by pm_omega) (by split_ifs <;> pm_omega)
  csym_eval [hc.reg_hp, hrm, hc.reg_pos, ht1, ← hfp0_def, Nat.add_assoc, Nat.reduceAdd] at hm1
  have hfp1 : c1.data.regs regFp = fp0 + 3 := by csym_reg hr1 [← hfp0_def, Nat.add_assoc, Nat.reduceAdd]
  have hupd : ∀ a, a ≠ hp + headOff ∧ a ≠ fp0 ∧ a ≠ fp0 + 1 ∧ a ≠ fp0 + 2 → c1.data.mem a = c.data.mem a :=
    fun a h => by rw [hm1, Function.update_of_ne h.2.2.2, Function.update_of_ne h.2.2.1, Function.update_of_ne h.2.1, Function.update_of_ne h.1]
  have hv1 := hc.v1_rel; have hhp := hupd hp (by pm_omega)
  have hheap : ∀ a, hp + 256 ≤ a → a < fp0 → c1.data.mem a = c.data.mem a := fun a _ _ => hupd a (by pm_omega)
  have hsc_pres : ∀ {ptr xs}, SliceChain c.data.mem (hp + 256) fp0 ptr xs → SliceChain c1.data.mem (hp + 256) (fp0 + 3) ptr xs :=
    fun hch => SliceChain_mono_hi (by pm_omega) (SliceChain_of_agree hheap hch)
  have hstk4 : sPre.msgStk.length ≤ 4 := by rw [validMsgTiers_len hInv.tiers_ok]; exact spqrMInv_msgDepth_le hInv
  have hcons_chain : ∀ {xs}, SliceChain c.data.mem (hp + 256) fp0 (c.data.mem (hp + headOff)) xs →
      SliceChain c1.data.mem (hp + 256) (fp0 + 3) (c1.data.mem (hp + headOff)) (sl :: xs) := fun hch => by
    rw [show c1.data.mem (hp + headOff) = fp0 by rw [hm1]; upd_ne]
    exact ⟨hfp0_lo, le_rfl, by rw [hm1]; upd_ne; rfl, by rw [hm1]; upd_ne; rfl,
      by rw [show c1.data.mem (fp0 + 2) = c.data.mem (hp + headOff) by rw [hm1, Function.update_self]]; exact hsc_pres hch⟩
  have hcMid : CI bs.length sMid c1.queries c1.data.regs c1.data.mem :=
    spqrCore_updMem hc (fun a => a = hp + headOff ∨ a = fp0 ∨ a = fp0 + 1 ∨ a = fp0 + 2)
      (fun a ha => hupd a (by tauto)) (fun _ ha => by rcases ha with h | h | h | h <;> pm_omega)
      (fun _ ha => by rcases ha with h | h | h | h <;> pm_omega) (fun _ ha => by rcases ha with h | h | h | h <;> pm_omega)
      hq1 ((csym_reg_keep hr1 regHp).trans hc.reg_hp) (by rw [hfp1]; pm_omega) (by rw [hfp1, hsMid_pos]; exact hfp3_hi)
      ((csym_reg_keep hr1 rW).trans hc.reg_w) ((csym_reg_keep hr1 rMask).trans hc.reg_mask)
      (by rw [csym_reg_keep hr1 rEnd, hsMid_md]; exact hc.reg_end) (by rw [csym_reg_keep hr1 rPos, hsMid_pos]; exact hc.reg_pos)
      (by rw [csym_reg_keep hr1 rDepth, hsMid_ce]; exact hc.reg_depth) (by rw [encMT, ite_eq_left hsMid_mode]; csym_reg hr1 [])
      (by rw [csym_reg_keep hr1 rAcc]; simpa [encCtx, hsMid_gd, hsMid_ctx, hsl_eq, hgd0] using hc.reg_acc)
      (by rw [csym_reg_keep hr1 rShift, hsMid_sh]; exact hc.reg_shift.trans hsh0)
      (fun k h1 h2 => by rw [hsl_eq, hupd _ (by pm_omega)]; exact hc.vn_slots k h1 h2)
      (fun k h1 h2 => by rw [hsl_eq, hupd _ (by pm_omega)]; exact hc.ch_slots k h1 h2)
      (by rw [hsMid_acc, hupd _ (by pm_omega)]; exact hc.acc_slot.trans ha0)
      (by rw [hsMid_err, hupd _ (by pm_omega)]; exact hc.err_slot) (fun h => absurd hsMid_gd h)
      (by rw [hsMid_idx, hupd _ (by pm_omega)]; exact hc.link_slot)
      (by rw [hsl_eq, hsMid_stk]; exact MsgStkMem_of_agree hc.msg_stk (fun a ha1 ha2 => hupd a (by pm_omega)))
      (fun _ _ h2 => by rw [hsMid_gd] at h2; pm_omega)
      (by rw [hfp1]; refine v1_upd_encDec hv1 (by rw [hsMid_pos]) hhp
            (by rw [hupd _ (by pm_omega), hsl_eq]; exact hv1.slot80) (by rw [hupd _ (by pm_omega), hsl_eq]; exact hv1.slot81)
            (fun _ _ _ => hupd _ (by pm_omega))
            (fun k hk => by have : 82 ≤ k ∧ k ≤ 103 ∧ k ≠ 97 ∧ k ≠ 98 ∧ k ≠ 102 := by unfold isV1ScalarSlot at hk; pm_omega
                            exact ⟨hupd _ (by pm_omega), hsl_eq k⟩) ?_ ?_
          · rcases hm8_tgt with ⟨ht01, h95⟩ | ⟨ht2, _⟩
            · refine ⟨by rw [hupd _ (by pm_omega), hhp]; exact hv1.enc_le, fun _ => ?_, fun h0 => by rw [hsl_eq] at h0; pm_omega⟩
              obtain ⟨he, hc97, hc98⟩ := hv1.enc_on h95; rw [hupd (hp + 95) (by pm_omega), hhp]
              rcases (show sPre.target = 0 ∨ sPre.target = 1 by pm_omega) with ht | ht
              · have hho : headOff = 97 := by simp [headOff, ht]
                rw [show sMid.encPtsRev = sl :: sPre.encPtsRev by simp [sMid, ht],
                  show sMid.encPolysRev = sPre.encPolysRev by simp [sMid, ht], hupd (hp + 98) (by pm_omega)]
                exact ⟨he, hho ▸ hcons_chain (hho.symm ▸ hc97), hsc_pres hc98⟩
              · have hho : headOff = 98 := by simp [headOff, ht]
                rw [show sMid.encPtsRev = sPre.encPtsRev by simp [sMid, ht],
                  show sMid.encPolysRev = sl :: sPre.encPolysRev by simp [sMid, ht], hupd (hp + 97) (by pm_omega)]
                exact ⟨he, hsc_pres hc97, hho ▸ hcons_chain (hho.symm ▸ hc98)⟩
            · have hho : headOff = 102 := by simp [headOff, ht2]
              exact v1_enc_pres hv1 (by pm_omega) hheap hhp (hupd _ (by pm_omega)) (hupd _ (by pm_omega)) (hupd _ (by pm_omega))
                (hsl_eq 95) (by simp [sMid, ht2]) (by simp [sMid, ht2])
          · rcases hm8_tgt with ⟨_, _⟩ | ⟨ht2, h99⟩
            · have hho_ne : headOff ≠ 102 := by dsimp only [headOff]; split_ifs <;> pm_omega
              exact v1_dec_pres hv1 (by pm_omega) hheap hhp (hupd _ (by pm_omega)) (hupd _ (by pm_omega))
                (hsl_eq 99) (by dsimp only [sMid]; split_ifs <;> first | rfl | pm_omega)
            · have hho : headOff = 102 := by simp [headOff, ht2]
              refine ⟨by rw [hupd _ (by pm_omega), hhp]; exact hv1.dec_le, fun _ => ?_, fun h0 => by rw [hsl_eq] at h0; pm_omega⟩
              obtain ⟨hd, hc102⟩ := hv1.dec_on h99
              rw [hupd (hp + 99) (by pm_omega), hhp, show sMid.decPtsRev = sl :: sPre.decPtsRev by simp [sMid, ht2]]
              exact ⟨hd, hho ▸ hcons_chain (hho.symm ▸ hc102)⟩)
  exact detTAt_step_detTB_end (skipBytesTail_detTB (o + 13) hbSk hw hBlob hfit hsMid_pos hsMid_mode hval_le)
    ⟨⟨hcMid, fun h => smBufSync_sym (hsync h) hr1⟩, (csym_reg_keep hr1 t1).trans ht1⟩
    le_rfl (fun _ h => by rwa [hsOut_eq] at h) rfl rfl (by split_ifs <;> pm_omega)

private theorem mode2_7_ok_detTB (o : Nat) (hb : BlockAt p o (valGe250Ok o))
    {hb0 p1 val : Nat} {bs : Bytes} {sPre : SpqrMState}
    (hw : 64 ≤ w) (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs))
    (hfit : Fits w (VB bs.length)) (hInv : SpqrMInv bs.length sPre)
    (hm27 : sPre.mode = 2 ∨ sPre.mode = 7) (hrem : ¬ (sPre.curEnd - p1 < val)) (hval_le : p1 + val ≤ bs.length)
    (hsh0 : sPre.shift = 0) (ha0 : sPre.acc = 0) :
    let tB := if sPre.mode = 2 then (if val = 0 then 5 else 21) else (if val = 0 then 23 else 39)
    VTB o 54 (VP bs.length sPre p1 val) (fun _ c' => VO bs.length (spqrValRamOut bs.length p1 val sPre) c') tB (fun _ => VB bs.length) := by
  dsimp only
  have hstk4 : sPre.msgStk.length ≤ 4 := by rw [validMsgTiers_len hInv.tiers_ok]; exact spqrMInv_msgDepth_le hInv
  obtain ⟨hbPre, hbSk⟩ := spqr_split (oB := o + 37) (la := 37) hb
  obtain ⟨hb361, hbCh⟩ := spqr_split (oB := o + 1) (la := 1) hbPre
  refine detTAt_intro fun c0 hv0 => ?_
  have hT1 : 1 ≤ (if sPre.mode = 2 then (if val = 0 then 5 else 21) else (if val = 0 then 23 else 39)) := by split_ifs <;> pm_omega
  refine detTAt_csym_ns 1 hb361 (by csym_run_d c361_t2) (by csym_eval []; exact fits_64 hw (by pm_omega))
    (by csym_eval []) (fun c1 hq1 hr1 hm1 => ?_) rfl rfl (by pm_omega) hT1
  have hc1 := spqrCore_sym_ns hv0.1 hq1 hr1 hm1
  have ht1_1 : c1.data.regs t1 = val := (csym_reg_keep hr1 t1).trans hv0.2.2.2.1
  have ht2_1 : c1.data.regs t2 = 361 := by csym_reg hr1 []
  have hsync1 : p1 < bs.length → SmBufSync w x m0 p1 c1 := fun h => smBufSync_sym (hv0.2.2.2.2 h) hr1
  rcases hm27 with hm2 | hm7
  · let sMid : SpqrMState := { sPre with pos := p1, acc := 0, shift := 0, mode := 0 }
    have hsOut_eq : { sMid with pos := p1 + val } = spqrValRamOut bs.length p1 val sPre := by simp [spqrValRamOut, spqrFinishVal, hm2, hrem, sMid]
    simp only [hm2, ↓reduceIte]
    refine detTAt_ite_false_seq (lIte := 36) (tE := 1) hbCh
      (by simp only [condHolds, decide_eq_false_iff_not]; rw [hc1.reg_mode, encMT_with_pos, ht2_1]; simp [encMT, hm2])
      (fun hb0 => detTAt_csym_ns_end hb0 (by csym_run_d c0_rMode) (by csym_eval []; exact fits_64 hw (by pm_omega)) (by csym_eval [])
        (fun _ hq2 hr2 hm2' => detTAt_step_detTB_end (skipBytesTail_detTB (sMid := sMid) (o + 37) hbSk hw hBlob hfit rfl rfl hval_le)
          ⟨⟨hm2'.symm ▸ core_clr_mode_raw (core_reset_ash hc1 (hq2.trans hc1.queries_eq) hsh0 ha0) (hq2.trans hc1.queries_eq)
              (keepReg_csym hr2) (by csym_reg hr2 []), fun h => smBufSync_sym (hsync1 h) hr2⟩, (csym_reg_keep hr2 t1).trans ht1_1⟩
          le_rfl (fun _ h => by rwa [hsOut_eq] at h) (by pm_omega) rfl (by split_ifs <;> pm_omega))
        rfl rfl (by decide)) rfl rfl (by pm_omega) (by split_ifs <;> pm_omega)
  · let sMid : SpqrMState := { sPre with pos := p1, acc := 0, shift := 0, mode := 0, slots := setSlot (setSlot sPre.slots sPre.target p1) (sPre.target + 1) val }
    have hsOut_eq : { sMid with pos := p1 + val } = spqrValRamOut bs.length p1 val sPre := by simp [spqrValRamOut, spqrFinishVal, hm7, hrem, sMid]
    have hm7_c := (hInv.mt_ok.2.2.2.2.2.2.1 hm7).1; have h19 := hInv.link_cnt.1; have hidx4 := hInv.link_cnt.2.1
    have hrM_lt361 : encMT (AT bs.length) { sPre with pos := p1 } < 361 := by
      by_cases hl : 20 ≤ sPre.target ∧ sPre.target < 80
      · have htc := (hInv.mt_ok.2.2.2.2.2.2.1 hm7).2.1 hl.1 hl.2; rw [encMT_with_pos]
        simp only [encMT, hm7, hl, and_self, Nat.reduceEqDiff, ↓reduceIte]; rcases htc with h | h | h | h <;> pm_omega
      · rw [encMT_with_pos]; simp only [encMT, hm7, hl, Nat.reduceEqDiff, ↓reduceIte]; pm_omega
    simp only [hm7, Nat.reduceEqDiff, ↓reduceIte]
    have hWr : BlockAt p (o + 4) (valSliceWrite (o + 4)) →
        VDT (o + 4) 33 (goto c1 (o + 4)) (fun c' => CS bs.length sMid p1 c' ∧ c'.data.regs t1 = val) 20 (VB bs.length) := by
      intro hbWr
      obtain ⟨hb350, hbSW⟩ := spqr_split (oB := o + 5) (la := 1)
        (by unfold valSliceWrite SpqrStateParse.valSliceKindIte at hbWr; simpa [Nat.add_assoc] using hbWr :
          BlockAt p (o + 4) (c350_t3 ++ iteCode (.lt t3 rMode) (valSliceDirect (o + 6)) valSliceLinkCode (o + 5)))
      refine detTAt_csym_ns 1 hb350 (by csym_run_d c350_t3) (by csym_eval []; exact fits_64 hw (by pm_omega)) (by csym_eval [])
        (fun c2 hq2 hr2 hm2 => ?_)
      have hc2 := spqrCore_sym_ns (c := goto c1 (o + 4)) hc1 hq2 hr2 hm2
      have ht1_2 : c2.data.regs t1 = val := (csym_reg_keep hr2 t1).trans ht1_1
      have ht3_2 : c2.data.regs t3 = 350 := by csym_reg hr2 []
      have hsync2 : p1 < bs.length → SmBufSync w x m0 p1 c2 := fun h => smBufSync_sym (hsync1 h) hr2
      by_cases hlink : 20 ≤ sPre.target ∧ sPre.target < 80
      · have htc7 := (hInv.mt_ok.2.2.2.2.2.2.1 hm7).2.1 hlink.1 hlink.2
        have hrM_gt350 : 350 < encMT (AT bs.length) { sPre with pos := p1 } := by
          rw [encMT_with_pos]; simp only [encMT, hm7, hlink, and_self, Nat.reduceEqDiff, ↓reduceIte]; rcases htc7 with ht | ht | ht | ht <;> pm_omega
        have hoff_eq : 12 * sPre.curLinkIdx + (encMT (AT bs.length) { sPre with pos := p1 } - 330) = sPre.target := by
          rw [encMT_with_pos]; simp only [encMT, hm7, hlink, and_self, Nat.reduceEqDiff, ↓reduceIte]; rcases htc7 with ht | ht | ht | ht <;> pm_omega
        have ht_hi : sPre.target ≤ 78 := by rcases htc7 with ht | ht | ht | ht <;> pm_omega
        exact spqr_iteT hbSW (by simp only [condHolds, decide_eq_true_eq, ht3_2, hc2.reg_mode]; exact hrM_gt350)
          (fun hbLk => detTAt_csym_end hbLk (by csym_run_d valSliceLinkCode)
            (by csym_eval [hc2.reg_hp, hc2.link_slot, hc2.reg_mode]; vfits hw hfit)
            (by csym_eval [hc2.reg_hp, hc2.link_slot, hc2.reg_mode]; pm_omega)
            (fun _ hq3 hr3 hm3 => by
              csym_eval [hc2.reg_hp, hc2.link_slot, hc2.reg_mode, hc2.reg_pos, ht1_2,
                show (hp + 12 * sPre.curLinkIdx) + (encMT (AT bs.length) { sPre with pos := p1 } - 330) = hp + sPre.target by pm_omega,
                show (hp + sPre.target) + 1 = hp + (sPre.target + 1) by pm_omega] at hm3
              exact ⟨⟨hm3.symm ▸ core_upd_two_low (core_reset_ash hc2 (hq3.trans hc2.queries_eq) hsh0 ha0)
                  (Or.inr ⟨by pm_omega, by pm_omega⟩) (Or.inr ⟨by pm_omega, by pm_omega⟩) (keepReg_csym hr3) (by csym_reg hr3 []),
                fun h => smBufSync_sym (hsync2 h) hr3⟩, (csym_reg_keep hr3 t1).trans ht1_2⟩) rfl rfl (by decide))
      · have ht_cases : (sPre.target = 2 ∨ sPre.target = 13) ∨
            (sPre.target = 85 ∨ sPre.target = 87 ∨ sPre.target = 89 ∨ sPre.target = 91 ∨ sPre.target = 93) := by clear * - hm7_c hlink h19; pm_omega
        have hrm2 : c2.data.regs rMode = 250 + sPre.target := hc2.reg_mode.trans (by simp [encMT, hm7, hlink])
        refine spqr_iteF hbSW (by simp only [condHolds, decide_eq_false_iff_not, ht3_2, hrm2]; pm_omega) (fun hbDir => ?_)
        obtain ⟨hbDP, hbDS⟩ := spqr_split (oB := o + 14) (la := 8)
          (show BlockAt p (o + 6) (valSliceDirectPre ++ valSliceStampIte (o + 14)) from hbDir)
        refine detTAt_reidx (o' := o + 6) (L' := 19) (T' := 17) ?_ rfl (valSliceDirect_length (o + 6)).symm le_rfl
        refine detTAt_csym 8 hbDP (by csym_run_d valSliceDirectPre)
          (by csym_eval [hc2.reg_hp, hrm2]; vfits hw hfit) (by csym_eval [hc2.reg_hp, hrm2]; pm_omega) (fun c3 hq3 hr3 hm3 => ?_)
        have hkeep3 : KeepReg spqrNeModeRegL c3.data.regs c2.data.regs := keepReg_csym hr3
        have hq3' := hq3.trans hc2.queries_eq; have hH3 : c3.data.regs regHp = hp := (hkeep3.get regHp).trans hc2.reg_hp
        have ht1_3 : c3.data.regs t1 = val := (csym_reg_keep hr3 t1).trans ht1_2
        have ht2_3 : c3.data.regs t2 = hp + sPre.target := by csym_reg hr3 [hc2.reg_hp, hrm2]; pm_omega
        have ht3_3 : c3.data.regs t3 = 334 := by csym_reg hr3 []
        have hrM3 : c3.data.regs rMode = 250 + sPre.target := (csym_reg_keep hr3 rMode).trans hrm2
        csym_eval [hc2.reg_hp, hrm2, hc2.reg_pos, ht1_2, show 250 + sPre.target - 250 = sPre.target by pm_omega,
          show (hp + sPre.target) + 1 = hp + (sPre.target + 1) by pm_omega] at hm3
        rcases ht_cases with hlow | hv1_t
        · exact spqr_iteF hbDS (by simp only [condHolds, decide_eq_false_iff_not, ht3_3, hrM3]; pm_omega)
            (fun hb0 => detTAt_csym_ns_end hb0 (by csym_run_d c0_rMode) (by csym_eval []; exact fits_64 hw (by pm_omega)) (by csym_eval [])
              (fun _ hq4 hr4 hm4 =>
                let hk' := keepReg_trans (keepReg_csym (rs := spqrNeModeRegL) hr4) hkeep3
                ⟨⟨(hm4.trans hm3) ▸ core_upd_two_low (core_reset_ash hc2 (hq4.trans hq3') hsh0 ha0)
                    (by pm_omega) (by pm_omega) hk' (by csym_reg hr4 []),
                  fun h => keepReg_buf (hsync2 h) hk'⟩, (csym_reg_keep hr4 t1).trans ht1_3⟩) rfl rfl (by decide))
        · exact spqr_iteT hbDS (by simp only [condHolds, decide_eq_true_eq, ht3_3, hrM3]; pm_omega)
            (fun hbSt => detTAt_csym_end hbSt (by csym_run_d valSliceStampTail)
              (by csym_eval [hH3, ht2_3]; vfits hw hfit) (by csym_eval [hH3, ht2_3]; pm_omega)
              (fun _ hq4 hr4 hm4 => by
                let hk' := keepReg_trans (keepReg_csym (rs := spqrNeModeRegL) hr4) hkeep3
                csym_eval [hH3, ht2_3, hm3, Nat.reduceAdd] at hm4; upd_ne_at hm4
                exact ⟨⟨hm4.symm ▸ core_upd_two_v1 (core_reset_ash hc2 (hq4.trans hq3') hsh0 ha0)
                    (by unfold isV1ScalarSlot; pm_omega) (by unfold isV1ScalarSlot; pm_omega) hstk4 hk' (by csym_reg hr4 []),
                  fun h => keepReg_buf (hsync2 h) hk'⟩, (csym_reg_keep hr4 t1).trans ht1_3⟩) rfl rfl (by decide))
    exact detTAt_ite_true_seq (lIte := 36) (tT := 20) hbCh
      (by simp only [condHolds, decide_eq_true_eq, hc1.reg_mode, ht2_1]; exact hrM_lt361)
      (fun hbWr => by
        rw [show o + 1 + 1 + 2 = o + 4 by pm_omega] at hbWr ⊢
        simp only [valSliceWrite_length]
        exact detTAt_mono (hWr hbWr) (fun c' ⟨hcs', ht1'⟩ =>
          detTAt_step_detTB_end (skipBytesTail_detTB (sMid := sMid) (o + 37) hbSk hw hBlob hfit rfl rfl hval_le)
            ⟨hcs', ht1'⟩ le_rfl (fun _ h => by rwa [hsOut_eq] at h) (by pm_omega) rfl (by split_ifs <;> pm_omega)))
      rfl rfl (by pm_omega) (by split_ifs <;> pm_omega)

/-! ## 4. `mode = 3` submessage entry proofs (`enterSub7`, `enterSub10`, `enterSub5`, `enterRowSub`) -/

private def frameAfterPush (p1 val nextCtx : Nat) (sPre : SpqrMState) : SpqrMState :=
  let s0 := { sPre with pos := p1, acc := 0, shift := 0 }
  if val = 0 then s0
  else { s0 with curEnd := p1 + val, ctx := nextCtx, msgDepth := sPre.msgDepth + 1, msgStk := (sPre.ctx, sPre.curEnd) :: sPre.msgStk }

private theorem frameAfterPush_props {p1 val nextCtx : Nat} {sPre : SpqrMState} :
    let sF := frameAfterPush p1 val nextCtx sPre
    sF.pos = p1 ∧ sF.mode = sPre.mode ∧ sF.target = sPre.target ∧ sF.nextVarTag = sPre.nextVarTag ∧
    sF.curLinkIdx = sPre.curLinkIdx ∧ sF.grpDepth = sPre.grpDepth ∧ sF.grpStk = sPre.grpStk ∧
    sF.err = sPre.err ∧ sF.acc = 0 ∧ sF.shift = 0 ∧ sF.slots = sPre.slots ∧
    sF.encPtsRev = sPre.encPtsRev ∧ sF.encPolysRev = sPre.encPolysRev ∧ sF.decPtsRev = sPre.decPtsRev := by
  dsimp only [frameAfterPush]; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem msgStk_ctx_le_six :
    ∀ {d c : Nat} {stk : List (Nat × Nat)}, ValidMsgTiers d c stk → d ≤ 2 → ∀ pCtx pEnd, (pCtx, pEnd) ∈ stk → pCtx ≤ 6
  | 0, _, [], _, _, _, _, hm => nomatch hm
  | _ + 1, _, [], h, _, _, _, _ => nomatch h
  | 0, _, _ :: _, h, _, _, _, _ => h.elim
  | d + 1, _, (pCtx, pEnd) :: rest, ⟨hct, _, hrest⟩, hd2, qC, qE, hm => by
    rcases List.mem_cons.mp hm with heq | htl
    · cases heq
      have hd1 : d ≤ 1 := by pm_omega
      rw [← hct] at hd1; unfold ctxTier at hd1; split_ifs at hd1 <;> pm_omega
    · exact msgStk_ctx_le_six hrest (by pm_omega) qC qE htl

private theorem core_push_frame {topEnd p1 val nextCtx q : Nat} {sPre : SpqrMState}
    {regs regs' : Fin numRegs → Nat} {mem : Nat → Nat}
    (hc : CI topEnd { sPre with pos := p1 } q regs mem)
    (hgd : sPre.grpDepth = 0) (hsh0 : sPre.shift = 0) (ha0 : sPre.acc = 0)
    (hlen : sPre.msgStk.length = sPre.msgDepth) (hd3 : sPre.msgDepth ≤ 3) (hk : KeepReg spqrPushRegL regs' regs)
    (hr_end : regs' rEnd = hp + 104 + 2 * (sPre.msgDepth + 1)) (hr_dep : regs' rDepth = p1 + val)
    (hr_acc : regs' rAcc = AT topEnd + 128 * rowOf nextCtx (sPre.slots 81)) :
    let mPush := Function.update (Function.update mem (hp + 104 + 2 * sPre.msgDepth) (regs rAcc))
      (hp + 104 + 2 * sPre.msgDepth + 1) sPre.curEnd
    CI topEnd { sPre with pos := p1, acc := 0, shift := 0, curEnd := p1 + val, ctx := nextCtx,
                          msgDepth := sPre.msgDepth + 1, msgStk := (sPre.ctx, sPre.curEnd) :: sPre.msgStk } q regs' mPush := by
  dsimp only; set a0 := hp + 104 + 2 * sPre.msgDepth; set a1 := hp + 104 + 2 * sPre.msgDepth + 1
  set mPush := Function.update (Function.update mem a0 (regs rAcc)) a1 sPre.curEnd
  have hout : ∀ a, a ≠ a0 ∧ a ≠ a1 → mPush a = mem a := fun a h => by dsimp only [mPush]; rw [Function.update_of_ne h.2, Function.update_of_ne h.1]
  have hfp := hk.get regFp
  exact spqrCore_updMem hc (fun a => a = a0 ∨ a = a1) (fun a h => hout a (by tauto))
    (fun _ h => by rcases h with h | h <;> pm_omega) (fun _ h => by rcases h with h | h <;> pm_omega)
    (fun _ h => by rcases h with h | h <;> pm_omega) rfl
    ((hk.get regHp).trans hc.reg_hp) (hfp ▸ hc.hp_dyn_lo) (hfp ▸ hc.hp_dyn_hi)
    ((hk.get rW).trans hc.reg_w) ((hk.get rMask).trans hc.reg_mask)
    hr_end ((hk.get rPos).trans hc.reg_pos) hr_dep ((hk.get rMode).trans hc.reg_mode)
    (by simpa [encCtx, hgd] using hr_acc) (by rw [hk.get rShift]; exact hc.reg_shift.trans hsh0)
    (fun k h1 h2 => (hout _ (by pm_omega)).trans (hc.vn_slots k h1 h2))
    (fun k h1 h2 => (hout _ (by pm_omega)).trans (hc.ch_slots k h1 h2))
    ((hout _ (by pm_omega)).trans (hc.acc_slot.trans ha0)) ((hout _ (by pm_omega)).trans hc.err_slot)
    (fun h => absurd hgd h) ((hout _ (by pm_omega)).trans hc.link_slot)
    (by dsimp only [MsgStkMem]; rw [hlen]
        exact ⟨by dsimp only [mPush, a0, a1]; rw [Function.update_of_ne (by pm_omega), Function.update_self]; simpa [encCtx, hgd] using hc.reg_acc,
          by dsimp only [mPush, a1]; exact Function.update_self .., MsgStkMem_of_agree hc.msg_stk (fun a _ _ => hout a (by pm_omega))⟩)
    (fun _ _ h2 => by dsimp only at h2; pm_omega)
    (hfp ▸ SpqrV1MemRel_of_agree hc.v1_rel (fun a ha => hout a (by rcases ha with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> pm_omega)))

private theorem csym_push_step {topEnd p1 val nextCtx : Nat} {sPre : SpqrMState}
    {regs : SymRegs numRegs} {c c1 : RAMCfg numRegs}
    (hc : CI topEnd { sPre with pos := p1 } c.queries c.data.regs c.data.mem)
    (hsync : p1 < topEnd → SmBufSync w x m0 p1 c) (hv0 : val ≠ 0) (hgd : sPre.grpDepth = 0)
    (hsh0 : sPre.shift = 0) (ha0 : sPre.acc = 0) (hlen : sPre.msgStk.length = sPre.msgDepth) (hd3 : sPre.msgDepth ≤ 3)
    (hq : c1.queries = c.queries) (hr : c1.data.regs = SymRegs.eval regs c.data)
    (hm : c1.data.mem = Function.update (Function.update c.data.mem (hp + 104 + 2 * sPre.msgDepth) (c.data.regs rAcc))
      (hp + 104 + 2 * sPre.msgDepth + 1) sPre.curEnd)
    (hr_end : c1.data.regs rEnd = hp + 104 + 2 * (sPre.msgDepth + 1)) (hr_dep : c1.data.regs rDepth = p1 + val)
    (hr_acc : c1.data.regs rAcc = AT topEnd + 128 * rowOf nextCtx (sPre.slots 81))
    (hK : spqrPushRegL.all (fun u => !SymRegs.hasReg regs u) = true := by rfl) :
    CS topEnd (frameAfterPush p1 val nextCtx sPre) p1 c1 :=
  let hkeep := keepReg_csym (rs := spqrPushRegL) hr hK
  ⟨by simpa only [frameAfterPush, hv0, ↓reduceIte] using
      hm.symm ▸ core_set_q (q2 := c1.queries) (core_push_frame (val := val) (nextCtx := nextCtx) hc hgd hsh0 ha0 hlen hd3 hkeep hr_end hr_dep hr_acc)
        (hq.trans hc.queries_eq),
   fun h => keepReg_buf (hsync h) hkeep⟩

private theorem frame_push_ite_detTB (pushCode : List (RAMInstr numRegs)) (o len tPush : Nat)
    (hb : BlockAt p o (iteCode (.lt rShift t1) [] pushCode o))
    {topEnd p1 val nextCtx : Nat} {sPre : SpqrMState} (hsh0 : sPre.shift = 0) (ha0 : sPre.acc = 0)
    (hPush : val ≠ 0 → ∀ c, VP topEnd sPre p1 val c → BlockAt p (o + 2) pushCode →
      VDT (o + 2) tPush c (CS topEnd (frameAfterPush p1 val nextCtx sPre) p1) tPush (VB topEnd))
    (htP : pushCode.length = tPush := by rfl) (hlen : 2 + tPush = len := by pm_omega) :
    VTB o len (VP topEnd sPre p1 val) (fun _ c1 => CS topEnd (frameAfterPush p1 val nextCtx sPre) p1 c1)
      (if val = 0 then 2 else tPush + 1) (fun _ => VB topEnd) := by
  refine detTAt_intro fun c0 hv0 => ?_; have ⟨hc0, _, _, ht1_0, hsync0⟩ := hv0
  by_cases hv : val = 0
  · simp only [hv, ↓reduceIte]
    exact spqr_iteF hb (by simp only [condHolds, decide_eq_false_iff_not]; rw [hc0.reg_shift, hsh0, ht1_0, hv]; pm_omega)
      (fun _ => detTAt_done (by rw [show frameAfterPush p1 0 nextCtx sPre = { sPre with pos := p1, acc := 0, shift := 0 } by simp [frameAfterPush]]
                                exact ⟨core_reset_ash hc0 hc0.queries_eq hsh0 ha0, hsync0⟩))
      rfl (by simp only [List.length_nil, htP, hlen]; try pm_omega) (by pm_omega)
  · simp only [hv, ↓reduceIte]
    exact spqr_iteT hb (by simp only [condHolds, decide_eq_true_eq]; rw [hc0.reg_shift, hsh0, ht1_0]; pm_omega)
      (fun hbP => detTAt_reidx (hPush hv _ hv0 hbP) rfl htP (by pm_omega))
      rfl (by simp only [List.length_nil, htP, hlen]; try pm_omega) (by pm_omega)

private theorem enterSub7_detTB (o : Nat) (hb : BlockAt p o (enterSub7Disp o))
    {topEnd p1 val : Nat} {sPre : SpqrMState}
    (hw : 64 ≤ w) (hfit : Fits w (VB topEnd)) (hInv : SpqrMInv topEnd sPre)
    (herr : sPre.err = 0) (hm3 : sPre.mode = 3) (ht7 : sPre.target = 7)
    (hsh0 : sPre.shift = 0) (ha0 : sPre.acc = 0) (hp1_eq : p1 = sPre.pos + 1) (hlt_ce : sPre.pos < sPre.curEnd) :
    let tB := if sPre.curEnd - p1 < val then 16 else if val = 0 then 18 else 27
    VTB o 43 (VP topEnd sPre p1 val) (fun _ c' => VO topEnd (spqrValRamOut topEnd p1 val sPre) c') tB (fun _ => VB topEnd) := by
  dsimp only; have hce := spqrMInv_curEnd_le hInv; have hgd : sPre.grpDepth = 0 := hInv.mt_ok.2.1 (by pm_omega)
  have ht3_info := hInv.mt_ok.2.2.1 hm3; have hvt_rng := ht3_info.2.2.2.2.1 ht7
  have hct_ctx : ctxTier sPre.ctx = 1 := by
    have := (by simpa [ht7] using ht3_info.2.2.1 : ValidParent 7 sPre.ctx).1
    have : ctxTier 7 = 2 := by decide
    pm_omega
  have hctx_le3 : sPre.ctx ≤ 3 := by have := hct_ctx; unfold ctxTier at this; split_ifs at this <;> pm_omega
  have hd_eq : sPre.msgDepth = 1 := by have := (hInv.ctx_ok herr).2; pm_omega
  have hlen : sPre.msgStk.length = sPre.msgDepth := validMsgTiers_len hInv.tiers_ok
  refine subPos_ite_detTB (enterSub7Ok (o + 2)) o 43 26 (if val = 0 then 15 else 24) _ hb hw hfit hce (by pm_omega)
    (fun hrem => by simp [spqrValRamOut, spqrFinishVal, hm3, hrem]) (fun hrem => by simp [hrem])
    (fun hrem hbOk => ⟨?_, by simp only [hrem, ↓reduceIte]; split_ifs <;> pm_omega⟩)
  have hval_le : p1 + val ≤ topEnd := by pm_omega
  obtain ⟨hbPshVt, hbFlip⟩ := spqr_split (oB := o + 19) (la := 17) hbOk
  obtain ⟨hbPsh, hbVtPre⟩ := spqr_split (oB := o + 14) (la := 12) hbPshVt
  set vt := sPre.nextVarTag; set sF := frameAfterPush p1 val 7 sPre
  have hrM_eq : encMT (AT topEnd) { sPre with pos := p1 } = 220 + vt := by rw [encMT_with_pos]; simp [encMT, encMTMode3, hm3, ht7, vt]
  obtain ⟨hsF_pos, _, _, _, _, hsF_gd, _, _, _, _, hsF_sl, _, _, _⟩ := frameAfterPush_props (p1 := p1) (val := val) (nextCtx := 7) (sPre := sPre)
  have hsF_gd0 : sF.grpDepth = 0 := hsF_gd.trans hgd
  have hTail7 : ∀ c1 : RAMCfg numRegs,
      CI topEnd { sF with slots := sPre.slots } c1.queries
        (Function.update c1.data.regs rAcc (AT topEnd + 128 * rowOf sF.ctx (sPre.slots 81))) c1.data.mem →
      c1.data.mem hp ≤ 1 + sPre.pos → c1.data.regs rMode = 220 + vt →
      c1.data.regs rAcc = AT topEnd + 128 * rowOf sF.ctx vt →
      MsgStkMem c1.data.mem hp (AT topEnd) vt sF.msgStk → (p1 < topEnd → SmBufSync w x m0 p1 c1) →
      VDT (o + 14) 14 c1 (VO topEnd (spqrValRamOut topEnd p1 val sPre)) 13 (VB topEnd) := by
    intro c1 hc1 hmhp hrM1 hrA1 hms1 hsync
    have hH1 : c1.data.regs regHp = hp := by simpa [show regHp ≠ rAcc by decide] using hc1.reg_hp
    refine detTAt_csym_ns 5 hbVtPre (by csym_run_d enterSub7VtPre)
      (by csym_eval [hH1, hrM1]; vfits hw hfit) (by csym_eval [hH1, hrM1]; pm_omega) (fun c2 hq2 hr2 hm2 => ?_)
    have hq2' := hq2.trans hc1.queries_eq; have hkeepV : KeepReg spqrNeModeRegL c2.data.regs c1.data.regs := keepReg_csym hr2
    have hH2 : c2.data.regs regHp = hp := (hkeepV.get regHp).trans hH1
    have hrA2 : c2.data.regs rAcc = AT topEnd + 128 * rowOf sF.ctx vt := (hkeepV.get rAcc).trans hrA1
    have hrM2 : c2.data.regs rMode = vt := by csym_reg hr2 [hrM1]; pm_omega
    have ht2_2 : c2.data.regs t2 = sPre.slots 81 := by csym_reg hr2 [hH1, hc1.v1_rel.slot81]
    have ht3_2 : c2.data.regs t3 = hp + 81 := by csym_reg hr2 [hH1]
    have hsync2 : p1 < topEnd → SmBufSync w x m0 p1 c2 := fun h => smBufSync_sym (hsync h) hr2
    by_cases heq81 : sPre.slots 81 = vt
    · rw [show spqrValRamOut topEnd p1 val sPre = { sF with mode := 0 } by
        by_cases hv0 : val = 0 <;> simp [spqrValRamOut, spqrFinishVal, spqrEnterSub, hm3, hrem, ht7, heq81, sF, frameAfterPush, vt, hv0]]
      exact spqr_iteT hbFlip (by simp only [condHolds, decide_eq_true_eq, ht2_2, hrM2]; exact heq81)
        (fun hb0 => detTAt_csym_ns_end hb0 (by csym_run_d c0_rMode) (by csym_eval []; exact fits_64 hw (by pm_omega)) (by csym_eval [])
          (fun c3 hq3 hr3 hm3 =>
            let hkeep := keepReg_trans (keepReg_csym (rs := spqrNeModeRegL) hr3) hkeepV
            have hk : ∀ u ∈ spqrNeModeRegL, u ≠ rAcc → c3.data.regs u = Function.update c1.data.regs rAcc (AT topEnd + 128 * rowOf sF.ctx (sPre.slots 81)) u :=
              fun u hu hA => by rw [Function.update_of_ne hA]; exact hkeep u hu
            vo_of_core (spqrCore_sameMem hc1 ((hq3.trans hq2').trans hc1.queries_eq.symm) (hm3.trans hm2)
                (hk regHp (by decide) (by decide)) (hk regFp (by decide) (by decide))
                (hk rW (by decide) (by decide)) (hk rMask (by decide) (by decide))
                ((hk rEnd (by decide) (by decide)).trans hc1.reg_end) ((hk rPos (by decide) (by decide)).trans hc1.reg_pos)
                ((hk rDepth (by decide) (by decide)).trans hc1.reg_depth) (by csym_reg hr3 [encMT])
                (by dsimp only [encCtx]; rw [hsF_gd0, hsF_sl, heq81]; exact (csym_reg_keep hr3 rAcc).trans hrA2)
                ((hk rShift (by decide) (by decide)).trans hc1.reg_shift)
                (hSl := hsF_sl) (hSaved := by dsimp only; rw [hsF_sl]; exact hc1.saved_ctx)
                (hMsg := by dsimp only; rw [hsF_sl, heq81]; exact hms1) (hGrp := hc1.grp_stk))
              fun h => by dsimp only at h ⊢; rw [hsF_pos] at h ⊢; exact smBufSync_sym (hsync2 h) hr3) rfl rfl (by decide))
    · set sFlip : SpqrMState := { sF with mode := 0, slots := setSlot (clearRange sPre.slots 82 22) 81 vt, encPtsRev := [], encPolysRev := [], decPtsRev := [] }
      rw [show spqrValRamOut topEnd p1 val sPre = sFlip by
        by_cases hv0 : val = 0 <;> simp [spqrValRamOut, spqrFinishVal, spqrEnterSub, hm3, hrem, ht7, heq81, sFlip, sF, frameAfterPush, vt, hv0]]
      have hmhp2 : c2.data.mem hp ≤ 1 + sPre.pos := hm2.symm ▸ hmhp
      exact spqr_iteF hbFlip (by simp only [condHolds, decide_eq_false_iff_not, ht2_2, hrM2]; exact heq81)
        (fun hbFl => detTAt_csym_end hbFl (by csym_run_d enterSub7FlipCode)
          (by csym_eval [hH2, ht3_2]; upd_ne; vfits hw hfit) (by csym_eval [hH2, ht3_2]; pm_omega)
          (fun c3 hq3 hr3 hm3 => by
            csym_eval [hH2, ht3_2, hrM2, hm2] at hm3; upd_ne_at hm3
            let hkeep := keepReg_trans (keepReg_csym (rs := spqrNeModeRegL) hr3) hkeepV
            have hk : ∀ u ∈ spqrNeModeRegL, u ≠ rAcc → c3.data.regs u = Function.update c1.data.regs rAcc (AT topEnd + 128 * rowOf sF.ctx (sPre.slots 81)) u :=
              fun u hu hA => by rw [Function.update_of_ne hA]; exact hkeep u hu
            have hout : ∀ a, a ≠ hp ∧ a ≠ hp + 81 → c3.data.mem a = c1.data.mem a :=
              fun a h => by rw [hm3, Function.update_of_ne h.1, Function.update_of_ne h.2]
            have hv1 := hc1.v1_rel; have hmhp' : c3.data.mem hp = c1.data.mem hp + 1 := by rw [hm3, Function.update_self]
            have hfl_low : ∀ k, k < 81 → sFlip.slots k = sPre.slots k := fun k hk => by
              simp [sFlip, setSlot, clearRange, show k ≠ 81 by pm_omega, show ¬ (82 ≤ k ∧ k < 82 + 22) by pm_omega]
            have hfp := hk regFp (by decide) (by decide)
            exact vo_of_core (spqrCore_updMem hc1 (fun a => a = hp ∨ a = hp + 81) (fun a ha => hout a (by tauto))
                (fun _ h => by rcases h with h | h <;> pm_omega) (fun _ h => by rcases h with h | h <;> pm_omega)
                (fun _ h => by rcases h with h | h <;> pm_omega) ((hq3.trans hq2').trans hc1.queries_eq.symm)
                ((hk regHp (by decide) (by decide)).trans hc1.reg_hp) (hfp ▸ hc1.hp_dyn_lo) (hfp ▸ hc1.hp_dyn_hi)
                ((hk rW (by decide) (by decide)).trans hc1.reg_w) ((hk rMask (by decide) (by decide)).trans hc1.reg_mask)
                ((hk rEnd (by decide) (by decide)).trans hc1.reg_end) ((hk rPos (by decide) (by decide)).trans hc1.reg_pos)
                ((hk rDepth (by decide) (by decide)).trans hc1.reg_depth) (by csym_reg hr3 [encMT, sFlip])
                (by rw [hkeep.get rAcc]; simpa [encCtx, hsF_gd0, sFlip, setSlot] using hrA1)
                ((hk rShift (by decide) (by decide)).trans hc1.reg_shift)
                (fun k h1 h2 => by rw [hfl_low k (by pm_omega), hout _ (by pm_omega)]; exact hc1.vn_slots k h1 h2)
                (fun k h1 h2 => by rw [hfl_low k (by pm_omega), hout _ (by pm_omega)]; exact hc1.ch_slots k h1 h2)
                ((hout _ (by pm_omega)).trans hc1.acc_slot) ((hout _ (by pm_omega)).trans hc1.err_slot)
                (fun h => absurd hsF_gd0 h) ((hout _ (by pm_omega)).trans hc1.link_slot)
                (by dsimp only [sFlip]; simp only [setSlot, Function.update_self]
                    exact MsgStkMem_of_agree hms1 (fun a _ _ => hout a (by pm_omega)))
                (fun _ _ h2 => by dsimp only [sFlip] at h2; rw [hsF_gd0] at h2; pm_omega)
                { gen_pos := by rw [hmhp']; have := hv1.gen_pos.1; dsimp only [sFlip]; rw [hsF_pos]; pm_omega
                  slot80 := by rw [hout (hp + 80) (by pm_omega), hfl_low 80 (by decide)]; exact hv1.slot80
                  slot81 := by rw [hm3, Function.update_of_ne (by pm_omega), Function.update_self]; simp [sFlip, setSlot]
                  stamps_le := fun k hk1 hk2 => by rw [hout (hp + 49 + k) (by pm_omega), hmhp']; have := hv1.stamps_le k hk1 hk2; pm_omega
                  scalars := fun k hk => by
                    have hkr : 82 ≤ k ∧ k ≤ 103 := by unfold isV1ScalarSlot at hk; pm_omega
                    have hst_lt : c3.data.mem (hp + 49 + k) < c3.data.mem hp := by
                      rw [hout (hp + 49 + k) (by pm_omega), hmhp']; have := hv1.stamps_le k hkr.1 hkr.2; pm_omega
                    exact ⟨fun h => by pm_omega, fun _ => ⟨by simp [sFlip, setSlot, clearRange, show k ≠ 81 by pm_omega, show 82 ≤ k ∧ k < 82 + 22 by pm_omega],
                      fun h => by have := hv1.gen_pos.1; pm_omega⟩⟩
                  enc_le := by rw [hout (hp + 95) (by pm_omega), hmhp']; have := hv1.enc_le; pm_omega
                  enc_on := fun h95 => by simp [sFlip, setSlot, clearRange] at h95
                  enc_off := fun _ => by rw [hout (hp + 95) (by pm_omega), hmhp']; have := hv1.enc_le; have := hv1.gen_pos.1; exact ⟨by pm_omega, fun _ => by pm_omega⟩
                  dec_le := by rw [hout (hp + 99) (by pm_omega), hmhp']; have := hv1.dec_le; pm_omega
                  dec_on := fun h99 => by simp [sFlip, setSlot, clearRange] at h99
                  dec_off := fun _ => by rw [hout (hp + 99) (by pm_omega), hmhp']; have := hv1.dec_le; have := hv1.gen_pos.1; exact ⟨by pm_omega, fun _ => by pm_omega⟩ })
              fun h => by dsimp only [sFlip] at h ⊢; rw [hsF_pos] at h ⊢; exact smBufSync_sym (hsync2 h) hr3) rfl rfl (by decide))
  refine detTAt_intro fun c ⟨hc, _, hmhp, ht1, hsync⟩ => ?_
  by_cases hv0 : val = 0
  · rw [ite_eq_left hv0]
    have hsF0 : sF = { sPre with pos := p1, acc := 0, shift := 0 } := by simp [sF, frameAfterPush, hv0]
    have hrAcc0 : c.data.regs rAcc = AT topEnd + 128 * rowOf sPre.ctx (sPre.slots 81) := by simpa [encCtx, hgd] using hc.reg_acc
    have hupd_id : Function.update c.data.regs rAcc (AT topEnd + 128 * rowOf sF.ctx (sPre.slots 81)) = c.data.regs := by
      ext u; simp only [Function.update_apply]; split_ifs with h <;> [subst h; rfl]; rw [hsF0]; exact hrAcc0.symm
    exact detTAt_ite_false_nil_seq (lIte := 12) hbPsh
      (by simp only [condHolds, decide_eq_false_iff_not]; rw [hc.reg_shift, hsh0, ht1, hv0]; pm_omega)
      (detTAt_reidx (hTail7 (goto (goto c (o + 2 + 1)) (o + 2 + 12))
        (by dsimp only [goto]; rw [hupd_id, hsF0]; exact core_reset_ash (s := { sPre with pos := p1 }) hc hc.queries_eq hsh0 ha0)
        hmhp (hc.reg_mode.trans hrM_eq) (by dsimp only [goto]; rw [hsF0]; rwa [rowOf_lt_seven (by pm_omega) (vt2 := vt)] at hrAcc0)
        (by dsimp only [goto]; rw [hsF0]; exact MsgStkMem_vt_irrel hc.msg_stk (msgStk_ctx_le_six hInv.tiers_ok (by pm_omega))) hsync)
        (by pm_omega) (by pm_omega) (by pm_omega)) rfl rfl (by pm_omega) (by pm_omega)
  · rw [ite_eq_right hv0]; have hrm_c : c.data.regs rMode = 220 + vt := hc.reg_mode.trans hrM_eq
    exact detTAt_ite_true_seq (lIte := 12) (tT := 10) hbPsh
      (by simp only [condHolds, decide_eq_true_eq]; rw [hc.reg_shift, hsh0, ht1]; pm_omega)
      (fun hbP => detTAt_csym_end hbP (by csym_run_d enterSub7Push)
        (by csym_eval [hc.reg_hp, hc.reg_end, hc.reg_pos, hrm_c, ht1]; vfits hw hfit)
        (by csym_eval [hc.reg_hp, hc.reg_end, hrm_c]; pm_omega)
        (fun c1 hq1 hr1 hm1 => by
          have hsF1 : sF = { sPre with pos := p1, acc := 0, shift := 0, curEnd := p1 + val, ctx := 7,
                                       msgDepth := sPre.msgDepth + 1, msgStk := (sPre.ctx, sPre.curEnd) :: sPre.msgStk } := by
            simp [sF, frameAfterPush, hv0]
          csym_eval [hc.reg_end, hc.reg_depth] at hm1
          have hrAcc1 : c1.data.regs rAcc = AT topEnd + 128 * rowOf 7 vt := by
            csym_reg hr1 [hc.reg_hp, hc.reg_end, hrm_c, show hp + (220 + vt - 102) = hp + 118 + vt by pm_omega]
            upd_ne; exact hc.tbl_rel.chk_ptrs vt hvt_rng.1 hvt_rng.2
          have hc_pushed := hm1.symm ▸ core_push_frame (val := val) (nextCtx := 7) hc hgd hsh0 ha0 hlen (by pm_omega)
            (keepReg_trans (keepReg_upd_ne (r := rAcc) (v := AT topEnd + 128 * rowOf 7 (sPre.slots 81))) (keepReg_csym (rs := spqrPushRegL) hr1))
            (by rw [Function.update_of_ne (by decide)]; csym_reg hr1 [hc.reg_end]; pm_omega)
            (by rw [Function.update_of_ne (by decide)]; csym_reg hr1 [hc.reg_pos, ht1]) (by simp)
          exact detTAt_reidx (hTail7 c1 (by rw [hsF1]; exact core_set_q hc_pushed (hq1.trans hc.queries_eq))
            (by rw [hm1]; upd_ne; exact hmhp) ((csym_reg_keep hr1 rMode).trans hrm_c) (by rw [hsF1]; exact hrAcc1)
            (by rw [hsF1]; exact MsgStkMem_vt_irrel hc_pushed.msg_stk fun pC pE hm => by
                  rcases List.mem_cons.mp hm with heq | htl
                  · cases heq; pm_omega
                  · exact msgStk_ctx_le_six hInv.tiers_ok (by pm_omega) pC pE htl)
            (fun h => smBufSync_sym (hsync h) hr1)) (by pm_omega) (by pm_omega) (by pm_omega)) rfl rfl (by decide))
      rfl rfl (by pm_omega) (by pm_omega)

private theorem enterSub10_ok_detTB (o : Nat) (hb : BlockAt p o (enterSub10Ok o))
    {topEnd p1 val : Nat} {sPre : SpqrMState}
    (hw : 64 ≤ w) (hfit : Fits w (VB topEnd)) (hInv : SpqrMInv topEnd sPre)
    (herr : sPre.err = 0) (hm3 : sPre.mode = 3) (ht10 : sPre.target = 10)
    (hrem : ¬ (sPre.curEnd - p1 < val)) (hval_le : p1 + val ≤ topEnd) (hsh0 : sPre.shift = 0) (ha0 : sPre.acc = 0) :
    VTB o 25 (VP topEnd sPre p1 val) (fun _ c' => VO topEnd (spqrValRamOut topEnd p1 val sPre) c') (if val = 0 then 11 else 24) (fun _ => VB topEnd) := by
  have _ := hw; have hgd : sPre.grpDepth = 0 := hInv.mt_ok.2.1 (by pm_omega)
  have hd3 : sPre.msgDepth ≤ 3 := by
    have := (by simpa [ht10] using (hInv.mt_ok.2.2.1 hm3).2.2.1 : ValidParent 10 sPre.ctx).1
    have := (hInv.ctx_ok herr).2; have := ctxTier_le_four 10; pm_omega
  have hlen : sPre.msgStk.length = sPre.msgDepth := validMsgTiers_len hInv.tiers_ok; have h81_le := hInv.var_tag.1
  have hr10_20 := rowOf_le_twenty (vt := sPre.slots 81) (by decide : 10 ≤ 13)
  set sF := frameAfterPush p1 val 10 sPre
  have hsF_stk4 : sF.msgStk.length ≤ 4 := by dsimp only [sF, frameAfterPush]; split_ifs <;> simp [hlen] <;> pm_omega
  rw [show spqrValRamOut topEnd p1 val sPre = { sF with mode := 0, slots := setSlot sF.slots 82 1 } by
    by_cases hv0 : val = 0 <;> simp [spqrValRamOut, spqrFinishVal, spqrEnterSub, hm3, hrem, ht10, sF, frameAfterPush, hv0]]
  obtain ⟨hbPsh, hbTail⟩ := spqr_split (oB := o + 16) (la := 16) hb
  refine detTAt_intro fun c0 hv0 => detTAt_step_detTB
    (frame_push_ite_detTB (nextCtx := 10) enterSub10Push o 16 14 hbPsh hsh0 ha0
      fun hv c ⟨hc, _, _, ht1, hsync⟩ hbP => detTAt_csym_end hbP (by csym_run_d enterSub10Push)
        (by csym_eval [hc.reg_hp, hc.reg_end, hc.reg_pos, ht1]; upd_ne; rw [hc.v1_rel.slot81, hc.tbl_rel.uc_cached]; dsimp only; vfits hw hfit)
        (by csym_eval [hc.reg_hp, hc.reg_end]; upd_ne; rw [hc.v1_rel.slot81, hc.tbl_rel.uc_cached]; dsimp only; pm_omega)
        (fun _ hq1 hr1 hm1 => csym_push_step hc hsync hv hgd hsh0 ha0 hlen hd3 hq1 hr1
          (by csym_eval [hc.reg_end, hc.reg_depth] at hm1; exact hm1)
          (by csym_reg hr1 [hc.reg_end]; pm_omega) (by csym_reg hr1 [hc.reg_pos, ht1])
          (by csym_reg hr1 [hc.reg_hp, hc.reg_end]; upd_ne; rw [hc.v1_rel.slot81, hc.tbl_rel.uc_cached]; upd_ne; exact hc.tbl_rel.uc_ptrs (sPre.slots 81) h81_le)))
    hv0 le_rfl (fun _ ⟨hc1, hsync1⟩ => detTAt_csym_end hbTail (by csym_run_d enterSub10Tail)
      (by csym_eval [hc1.reg_hp]; vfits hw hfit) (by csym_eval [hc1.reg_hp]; pm_omega)
      (fun _ hq2 hr2 hm2 => csym_core_v1 hc1 hsync1 frameAfterPush_props.1 (by unfold isV1ScalarSlot; pm_omega) hsF_stk4 hq2 hr2
        (by csym_eval [hc1.reg_hp, show hp + (82 + 49) = hp + 49 + 82 by pm_omega] at hm2; exact hm2) (by csym_reg hr2 []))
      rfl rfl (by split_ifs <;> decide)) rfl (by pm_omega) (by split_ifs <;> pm_omega)

private theorem enterSub5_ok_detTB (o : Nat) (hb : BlockAt p o (enterSub5Ok o))
    {topEnd p1 val : Nat} {sPre : SpqrMState}
    (hw : 64 ≤ w) (hfit : Fits w (VB topEnd)) (hInv : SpqrMInv topEnd sPre)
    (herr : sPre.err = 0) (hm3 : sPre.mode = 3) (ht5 : sPre.target = 5)
    (hrem : ¬ (sPre.curEnd - p1 < val)) (hval_le : p1 + val ≤ topEnd) (hsh0 : sPre.shift = 0) (ha0 : sPre.acc = 0) :
    VTB o 15 (VP topEnd sPre p1 val) (fun _ c' => VO topEnd (spqrValRamOut topEnd p1 val sPre) c') (if val = 0 then 7 else 14) (fun _ => VB topEnd) := by
  have _ := hw; have hgd : sPre.grpDepth = 0 := hInv.mt_ok.2.1 (by pm_omega)
  have hctx2 : sPre.ctx = 2 := (hInv.mt_ok.2.2.1 hm3).2.2.2.1 ht5
  have hd3 : sPre.msgDepth ≤ 3 := by have := (hInv.ctx_ok herr).2; rw [hctx2] at this; simp [ctxTier] at this; pm_omega
  have hlen : sPre.msgStk.length = sPre.msgDepth := validMsgTiers_len hInv.tiers_ok; set sF := frameAfterPush p1 val 5 sPre
  rw [show spqrValRamOut topEnd p1 val sPre = { sF with mode := 0, slots := setSlot sF.slots 16 1 } by
    by_cases hv0 : val = 0 <;> simp [spqrValRamOut, spqrFinishVal, spqrEnterSub, hm3, hrem, ht5, sF, frameAfterPush, hv0]]
  obtain ⟨hbPsh, hbTail⟩ := spqr_split (oB := o + 10) (la := 10) hb
  refine detTAt_intro fun c0 hv0 => detTAt_step_detTB
    (frame_push_ite_detTB (nextCtx := 5) enterSub5Push o 10 8 hbPsh hsh0 ha0
      fun hv c ⟨hc, _, _, ht1, hsync⟩ hbP =>
        have hrAcc_val : c.data.regs rAcc = AT topEnd + 256 := by simpa [encCtx, hgd, hctx2, rowOf] using hc.reg_acc
        detTAt_csym_end hbP (by csym_run_d enterSub5Push)
          (by csym_eval [hc.reg_end, hc.reg_pos, hrAcc_val, ht1]; vfits hw hfit) (by csym_eval [hc.reg_end]; pm_omega)
          (fun _ hq1 hr1 hm1 => csym_push_step hc hsync hv hgd hsh0 ha0 hlen hd3 hq1 hr1
            (by csym_eval [hc.reg_end, hc.reg_depth] at hm1; exact hm1)
            (by csym_reg hr1 [hc.reg_end]; pm_omega) (by csym_reg hr1 [hc.reg_pos, ht1]) (by csym_reg hr1 [hrAcc_val]; simp [rowOf])))
    hv0 le_rfl (fun _ ⟨hc1, hsync1⟩ => detTAt_csym_end hbTail (by csym_run_d enterSub5Tail)
      (by csym_eval [hc1.reg_hp]; vfits hw hfit) (by csym_eval [hc1.reg_hp]; pm_omega)
      (fun _ hq2 hr2 hm2 => csym_core_low hc1 hsync1 frameAfterPush_props.1 (Or.inr ⟨by decide, by decide⟩) hq2 hr2
        (by csym_eval [hc1.reg_hp] at hm2; exact hm2) (by csym_reg hr2 []))
      rfl rfl (by split_ifs <;> decide)) rfl (by pm_omega) (by split_ifs <;> pm_omega)

/-! ### 4b. Row-driven `mode = 3` entry (`enterRowSub`) -/

private theorem enterKind8_detTB (o : Nat) (hb : BlockAt p o (enterKind8 o))
    {topEnd p1 : Nat} {sF : SpqrMState}
    (hw : 64 ≤ w) (hfit : Fits w (VB topEnd)) (hsF_pos : sF.pos = p1) (hsF_stk4 : sF.msgStk.length ≤ 4)
    (h19_le : sF.slots 19 ≤ 4) (h19_zero : ∀ k, 20 + 12 * sF.slots 19 ≤ k → k < 68 → sF.slots k = 0) :
    let cnt := sF.slots 19; let idx := if cnt < 4 then cnt else 4; let cnt' := if cnt < 4 then cnt + 1 else 4
    let sl1 := clearRange (setSlot sF.slots 19 cnt') (20 + 12 * idx) 12
    VTB o 22 (CS topEnd sF p1) (fun _ c' => VO topEnd { sF with mode := 0, curLinkIdx := idx, slots := sl1 } c')
      (if cnt < 4 then 15 else 12) (fun _ => VB topEnd) := by
  have _ := hw; dsimp only; set cnt := sF.slots 19; set idx := if cnt < 4 then cnt else 4
  set cnt' := if cnt < 4 then cnt + 1 else 4; set sl1 := clearRange (setSlot sF.slots 19 cnt') (20 + 12 * idx) 12
  obtain ⟨hbPre, hbIte⟩ := spqr_split (oB := o + 4) (la := 4) hb
  refine detTAt_intro fun c0 ⟨hc0, hsync0⟩ => ?_
  have hT5 : 5 ≤ (if cnt < 4 then 15 else 12) := by split_ifs <;> pm_omega
  refine detTAt_csym_ns 4 hbPre (by csym_run_d enterKind8Pre)
    (by csym_eval [hc0.reg_hp]; vfits hw hfit) (by csym_eval [hc0.reg_hp]; pm_omega) (fun c1 hq1 hr1 hm1 => ?_) rfl rfl (by pm_omega) (by pm_omega)
  have hc1 := spqrCore_sym_ns hc0 hq1 hr1 hm1
  have ht1_1 : c1.data.regs t1 = cnt := by csym_reg hr1 [hc0.reg_hp, hc0.ch_slots 19 (by decide) (by decide)]; rfl
  have ht2_1 : c1.data.regs t2 = 4 := by csym_reg hr1 []
  have ht3_1 : c1.data.regs t3 = hp + 19 := by csym_reg hr1 [hc0.reg_hp]
  have hsync1 : p1 < topEnd → SmBufSync w x m0 p1 c1 := fun h => smBufSync_sym (hsync0 h) hr1
  by_cases hlt4 : cnt < 4
  · simp only [hlt4, ↓reduceIte]
    have hsl1_eq : sl1 = setSlot sF.slots 19 (cnt + 1) := by
      ext k; simp only [sl1, idx, cnt', hlt4, ↓reduceIte, clearRange, setSlot, Function.update_apply]
      split_ifs with hk <;> first | pm_omega | exact (h19_zero k hk.1 (by pm_omega)).symm
    rw [hsl1_eq, show idx = cnt by simp [idx, hlt4]]
    exact spqr_iteT hbIte (by simp only [condHolds, decide_eq_true_eq, ht1_1, ht2_1]; exact hlt4)
      (fun hbLt => detTAt_csym_end hbLt (by csym_run_d enterKind8Lt)
        (by csym_eval [hc1.reg_hp, ht1_1, ht3_1]; vfits hw hfit) (by csym_eval [hc1.reg_hp, ht3_1]; pm_omega)
        (fun c2 hq2 hr2 hm2 => by
          csym_eval [hc1.reg_hp, ht1_1, ht3_1, Nat.mul_comm cnt 12] at hm2
          have hout : ∀ a, ¬(a = hp + 19 ∨ a = hp + 116) → c2.data.mem a = c1.data.mem a :=
            fun a h => by rw [hm2, Function.update_of_ne (by pm_omega), Function.update_of_ne (by pm_omega)]
          exact vo_of_core (spqrCore_updMode0 hc1 (fun a => a = hp + 19 ∨ a = hp + 116) hout (fun _ h => by pm_omega)
              (fun _ _ _ h => by pm_omega) hq2 (keepReg_csym hr2) (by csym_reg hr2 []) (by simp [setSlot])
              (fun k h1 h2 => by rw [hout _ (by pm_omega)]; simp [setSlot, show k ≠ 19 by pm_omega, hc1.vn_slots k h1 h2])
              (fun k h1 h2 => by by_cases hk : k = 19; · subst hk; rw [hm2]; upd_ne; simp [setSlot]
                                 · rw [hout _ (by pm_omega)]; simp [setSlot, hk, hc1.ch_slots k h1 h2])
              (by rw [hm2, Function.update_self])
              (SpqrV1MemRel_of_agree hc1.v1_rel (fun a ha => hout a (by rcases ha with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> pm_omega))
                le_rfl (by simp [setSlot]) (by simp [setSlot]) (fun j hj => by unfold isV1ScalarSlot at hj; simp [setSlot, show j ≠ 19 by pm_omega])
                (by simp [setSlot]) (by simp [setSlot])))
            fun h => by dsimp only at h ⊢; rw [hsF_pos] at h ⊢; exact smBufSync_sym (hsync1 h) hr2) rfl rfl (by decide))
  · simp only [hlt4, ↓reduceIte]
    have hsl1_out : ∀ k, (k < 68 ∨ 80 ≤ k) → sl1 k = sF.slots k := fun k hk => by
      simp only [sl1, idx, cnt', hlt4, ↓reduceIte, clearRange, setSlot, Function.update_apply]
      rw [ite_eq_right (by pm_omega)]; split_ifs with h19 <;> [subst h19; rfl]; pm_omega
    rw [show idx = 4 by simp [idx, hlt4]]
    exact spqr_iteF hbIte (by simp only [condHolds, decide_eq_false_iff_not, ht1_1, ht2_1]; exact hlt4)
      (fun hbGe => detTAt_csym_end hbGe (by csym_run_d enterKind8Ge)
        (by csym_eval [hc1.reg_hp]; vfits hw hfit) (by csym_eval [hc1.reg_hp]; pm_omega)
        (fun c2 hq2 hr2 hm2 => by
          csym_eval [hc1.reg_hp] at hm2
          have hout : ∀ a, a ≠ hp + 116 → c2.data.mem a = c1.data.mem a := fun a h => by rw [hm2, Function.update_of_ne h]
          exact vo_of_core (spqrCore_updMode0 hc1 (· = hp + 116) hout (fun _ h => by pm_omega) (fun _ _ _ h => by pm_omega)
              hq2 (keepReg_csym hr2) (by csym_reg hr2 []) (hsl1_out 81 (Or.inr (by decide)))
              (fun k h1 h2 => by rw [hsl1_out k (Or.inl (by pm_omega)), hout _ (by pm_omega)]; exact hc1.vn_slots k h1 h2)
              (fun k h1 h2 => by rw [hsl1_out k (Or.inl (by pm_omega)), hout _ (by pm_omega)]; exact hc1.ch_slots k h1 h2)
              (by rw [hm2, Function.update_self])
              (SpqrV1MemRel_of_agree hc1.v1_rel (fun a ha => hout a (by rcases ha with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> pm_omega))
                le_rfl (hsl1_out 80 (Or.inr (by decide))) (hsl1_out 81 (Or.inr (by decide)))
                (fun k hk => hsl1_out k (Or.inr (by unfold isV1ScalarSlot at hk; pm_omega)))
                (hsl1_out 95 (Or.inr (by decide))) (hsl1_out 99 (Or.inr (by decide)))))
            fun h => by dsimp only at h ⊢; rw [hsF_pos] at h ⊢; exact smBufSync_sym (hsync1 h) hr2) rfl rfl (by decide))

private theorem enterKind1_detTB (o : Nat) (hb : BlockAt p o (enterKind1 o))
    {topEnd p1 : Nat} {sF : SpqrMState}
    (hw : 64 ≤ w) (hfit : Fits w (VB topEnd)) (hsF_pos : sF.pos = p1)
    (h95_le : sF.slots 95 ≤ 1) (h95_zero : sF.slots 95 = 0 → sF.encPtsRev = [] ∧ sF.encPolysRev = []) :
    VTB o 14 (fun c => CS topEnd sF p1 c ∧ c.data.regs t2 = 1)
      (fun _ c' => VO topEnd { sF with mode := 0, slots := setSlot sF.slots 95 1 } c') 13 (fun _ => VB topEnd) := by
  obtain ⟨hbPre, hbIte⟩ := spqr_split (oB := o + 4) (la := 4) hb
  refine detTAt_intro fun c0 ⟨⟨hc0, hsync0⟩, ht2_0⟩ => ?_
  refine detTAt_csym_ns 4 hbPre (by csym_run_d enterKind1Pre)
    (by csym_eval [hc0.reg_hp]; vfits hw hfit) (by csym_eval [hc0.reg_hp]; pm_omega) (fun c1 hq1 hr1 hm1 => ?_)
  have hkeep1 : KeepReg spqrNeModeRegL c1.data.regs c0.data.regs := keepReg_csym hr1
  have ht1_1 : c1.data.regs t1 = c0.data.mem hp := by csym_reg hr1 [hc0.reg_hp]
  have ht2_1 : c1.data.regs t2 = 1 := (csym_reg_keep hr1 t2).trans ht2_0
  have ht3_1 : c1.data.regs t3 = hp + 95 := by csym_reg hr1 [hc0.reg_hp]
  have hrM1 : c1.data.regs rMode = c0.data.mem (hp + 95) := by csym_reg hr1 [hc0.reg_hp]
  by_cases h95 : sF.slots 95 = 1
  · rw [show setSlot sF.slots 95 1 = sF.slots by ext k; simp only [setSlot, Function.update_apply]; split_ifs with hk <;> [subst hk; rfl]; exact h95.symm]
    exact spqr_iteT hbIte (by simp only [condHolds, decide_eq_true_eq, hrM1, ht1_1]; exact (hc0.v1_rel.enc_on h95).1)
      (fun hb0 => csym_clr_mode hb0 hw (hm1.symm ▸ hc0) hq1 hkeep1 hsync0 hsF_pos (by pm_omega))
  · obtain ⟨hep0, hepo0⟩ := h95_zero (by pm_omega)
    exact spqr_iteF hbIte (by simp only [condHolds, decide_eq_false_iff_not, hrM1, ht1_1]; have := (hc0.v1_rel.enc_off (by pm_omega)).1; pm_omega)
      (fun hbIn => detTAt_csym_end hbIn (by csym_run_d enterKind1Init)
        (by csym_eval [ht2_1, ht3_1]; vfits hw hfit) (by csym_eval [ht2_1, ht3_1]; pm_omega)
        (fun c2 hq2 hr2 hm2 => by
          csym_eval [ht1_1, ht2_1, ht3_1, hm1, Nat.add_assoc, Nat.reduceAdd] at hm2
          let hk' := keepReg_trans (keepReg_csym (rs := spqrNeModeRegL) hr2) hkeep1
          have hout : ∀ a, ¬(a = hp + 95 ∨ a = hp + 97 ∨ a = hp + 98) → c2.data.mem a = c0.data.mem a :=
            fun a h => by rw [hm2, Function.update_of_ne (by pm_omega), Function.update_of_ne (by pm_omega), Function.update_of_ne (by pm_omega)]
          exact vo_of_core (spqrCore_updMode0 hc0 (fun a => a = hp + 95 ∨ a = hp + 97 ∨ a = hp + 98) hout
              (fun _ h => by pm_omega) (fun _ _ _ h => by pm_omega) (hq2.trans hq1) hk' (by csym_reg hr2 []) (by simp [setSlot])
              (fun k h1 h2 => by rw [hout _ (by pm_omega)]; simp [setSlot, show k ≠ 95 by pm_omega, hc0.vn_slots k h1 h2])
              (fun k h1 h2 => by rw [hout _ (by pm_omega)]; simp [setSlot, show k ≠ 95 by pm_omega, hc0.ch_slots k h1 h2])
              ((hout _ (by pm_omega)).trans hc0.link_slot)
              (v1_upd_encDec hc0.v1_rel le_rfl (hout hp (by pm_omega))
                (by rw [hout _ (by pm_omega)]; simpa [setSlot] using hc0.v1_rel.slot80)
                (by rw [hout _ (by pm_omega)]; simpa [setSlot] using hc0.v1_rel.slot81) (fun _ _ _ => hout _ (by pm_omega))
                (fun k hk => by have : 82 ≤ k ∧ k ≤ 103 ∧ k ≠ 95 ∧ k ≠ 97 ∧ k ≠ 98 := by unfold isV1ScalarSlot at hk; pm_omega
                                exact ⟨hout _ (by pm_omega), by simp [setSlot, this.2.2.1]⟩)
                ⟨by rw [hout hp (by pm_omega), hm2]; upd_ne; exact le_rfl,
                 fun _ => by dsimp only; rw [hep0, hepo0, hout hp (by pm_omega), hm2]; upd_ne; exact ⟨trivial, rfl, rfl⟩,
                 fun h => by simp [setSlot] at h⟩
                (v1_dec_pres hc0.v1_rel le_rfl (fun a _ _ => hout a (by pm_omega)) (hout hp (by pm_omega))
                  (hout _ (by pm_omega)) (hout _ (by pm_omega)) (s' := { sF with mode := 0, slots := setSlot sF.slots 95 1 })
                  (by simp [setSlot]) rfl)))
            fun h => by dsimp only at h ⊢; rw [hsF_pos] at h ⊢; exact keepReg_buf (hsync0 h) hk') rfl rfl (by decide))

private theorem enterKind2_detTB (o : Nat) (hb : BlockAt p o (enterKind2 o))
    {topEnd p1 : Nat} {sF : SpqrMState}
    (hw : 64 ≤ w) (hfit : Fits w (VB topEnd)) (hsF_pos : sF.pos = p1)
    (h99_le : sF.slots 99 ≤ 1) (h99_zero : sF.slots 99 = 0 → sF.decPtsRev = []) :
    VTB o 12 (CS topEnd sF p1) (fun _ c' => VO topEnd { sF with mode := 0, slots := setSlot sF.slots 99 1 } c') 11 (fun _ => VB topEnd) := by
  obtain ⟨hbPre, hbIte⟩ := spqr_split (oB := o + 4) (la := 4) hb
  refine detTAt_intro fun c0 ⟨hc0, hsync0⟩ => ?_
  refine detTAt_csym_ns 4 hbPre (by csym_run_d enterKind2Pre)
    (by csym_eval [hc0.reg_hp]; vfits hw hfit) (by csym_eval [hc0.reg_hp]; pm_omega) (fun c1 hq1 hr1 hm1 => ?_)
  have hkeep1 : KeepReg spqrNeModeRegL c1.data.regs c0.data.regs := keepReg_csym hr1
  have ht1_1 : c1.data.regs t1 = c0.data.mem hp := by csym_reg hr1 [hc0.reg_hp]
  have ht2_1 : c1.data.regs t2 = c0.data.mem (hp + 99) := by csym_reg hr1 [hc0.reg_hp]
  have ht3_1 : c1.data.regs t3 = hp + 99 := by csym_reg hr1 [hc0.reg_hp]
  by_cases h99 : sF.slots 99 = 1
  · rw [show setSlot sF.slots 99 1 = sF.slots by ext k; simp only [setSlot, Function.update_apply]; split_ifs with hk <;> [subst hk; rfl]; exact h99.symm]
    exact spqr_iteT hbIte (by simp only [condHolds, decide_eq_true_eq, ht2_1, ht1_1]; exact (hc0.v1_rel.dec_on h99).1)
      (fun hb0 => csym_clr_mode hb0 hw (hm1.symm ▸ hc0) hq1 hkeep1 hsync0 hsF_pos (by pm_omega))
  · have hdp0 := h99_zero (by pm_omega)
    exact spqr_iteF hbIte (by simp only [condHolds, decide_eq_false_iff_not, ht2_1, ht1_1]; have := (hc0.v1_rel.dec_off (by pm_omega)).1; pm_omega)
      (fun hbIn => detTAt_csym_end hbIn (by csym_run_d enterKind2Init)
        (by csym_eval [ht3_1]; vfits hw hfit) (by csym_eval [ht3_1]; pm_omega)
        (fun c2 hq2 hr2 hm2 => by
          csym_eval [ht1_1, ht3_1, hm1, Nat.add_assoc, Nat.reduceAdd] at hm2
          let hk' := keepReg_trans (keepReg_csym (rs := spqrNeModeRegL) hr2) hkeep1
          have hout : ∀ a, ¬(a = hp + 99 ∨ a = hp + 102) → c2.data.mem a = c0.data.mem a :=
            fun a h => by rw [hm2, Function.update_of_ne (by pm_omega), Function.update_of_ne (by pm_omega)]
          exact vo_of_core (spqrCore_updMode0 hc0 (fun a => a = hp + 99 ∨ a = hp + 102) hout
              (fun _ h => by pm_omega) (fun _ _ _ h => by pm_omega) (hq2.trans hq1) hk' (by csym_reg hr2 []) (by simp [setSlot])
              (fun k h1 h2 => by rw [hout _ (by pm_omega)]; simp [setSlot, show k ≠ 99 by pm_omega, hc0.vn_slots k h1 h2])
              (fun k h1 h2 => by rw [hout _ (by pm_omega)]; simp [setSlot, show k ≠ 99 by pm_omega, hc0.ch_slots k h1 h2])
              ((hout _ (by pm_omega)).trans hc0.link_slot)
              (v1_upd_encDec hc0.v1_rel le_rfl (hout hp (by pm_omega))
                (by rw [hout _ (by pm_omega)]; simpa [setSlot] using hc0.v1_rel.slot80)
                (by rw [hout _ (by pm_omega)]; simpa [setSlot] using hc0.v1_rel.slot81) (fun _ _ _ => hout _ (by pm_omega))
                (fun k hk => by have : 82 ≤ k ∧ k ≤ 103 ∧ k ≠ 99 ∧ k ≠ 102 := by unfold isV1ScalarSlot at hk; pm_omega
                                exact ⟨hout _ (by pm_omega), by simp [setSlot, this.2.2.1]⟩)
                (v1_enc_pres hc0.v1_rel le_rfl (fun a _ _ => hout a (by pm_omega)) (hout hp (by pm_omega))
                  (hout _ (by pm_omega)) (hout _ (by pm_omega)) (hout _ (by pm_omega))
                  (s' := { sF with mode := 0, slots := setSlot sF.slots 99 1 }) (by simp [setSlot]) rfl rfl)
                ⟨by rw [hout hp (by pm_omega), hm2]; upd_ne; exact le_rfl,
                 fun _ => by dsimp only; rw [hdp0, hout hp (by pm_omega), hm2]; upd_ne; exact ⟨trivial, rfl⟩,
                 fun h => by simp [setSlot] at h⟩))
            fun h => by dsimp only at h ⊢; rw [hsF_pos] at h ⊢; exact keepReg_buf (hsync0 h) hk') rfl rfl (by decide))

private theorem enterKindLt7_detTB (o : Nat) (hb : BlockAt p o (enterKindLt7 o))
    {topEnd p1 val : Nat} {sPre sF : SpqrMState}
    (hw : 64 ≤ w) (hfit : Fits w (VB topEnd)) (hInv : SpqrMInv topEnd sPre)
    (hm3 : sPre.mode = 3) (hrem : ¬ (sPre.curEnd - p1 < val))
    (hsF_def : sF = frameAfterPush p1 val sPre.target sPre) (hsF_stk4 : sF.msgStk.length ≤ 4)
    (ht611 : sPre.target = 6 ∨ sPre.target = 11 ∨ sPre.target = 12) :
    let r := rowOf sPre.target (sPre.slots 81)
    let tLt := if sPre.target = 6 then (if sPre.slots 19 < 4 then 18 else 15) else if sPre.target = 11 then 17 else 16
    VTB o 54 (fun c => CS topEnd sF p1 c ∧ c.data.regs t2 = rowMeta126 r)
      (fun _ c' => VO topEnd (spqrValRamOut topEnd p1 val sPre) c') tLt (fun _ => VB topEnd) := by
  dsimp only; set r := rowOf sPre.target (sPre.slots 81)
  obtain ⟨hsF_pos, _, _, _, _, _, _, _, _, _, hsF_sl, hsF_ep, hsF_epo, hsF_dp⟩ :=
    frameAfterPush_props (p1 := p1) (val := val) (nextCtx := sPre.target) (sPre := sPre)
  rw [← hsF_def] at hsF_pos hsF_sl hsF_ep hsF_epo hsF_dp
  refine detTAt_intro fun c4 ⟨hcs4, ht2_4⟩ => ?_
  rcases ht611 with ht6 | ht11 | ht12
  · have hmv : rowMeta126 r = 4 := by simp [r, rowOf, rowMeta126, ht6]
    let cnt := sF.slots 19; let idx := if cnt < 4 then cnt else 4; let cnt' := if cnt < 4 then cnt + 1 else 4
    let sl1 := clearRange (setSlot sF.slots 19 cnt') (20 + 12 * idx) 12; simp only [ht6, ↓reduceIte]
    rw [show spqrValRamOut topEnd p1 val sPre = { sF with mode := 0, curLinkIdx := idx, slots := sl1 } by
      have hcnt_eq : cnt = sPre.slots 19 := by simp [cnt, hsF_sl]
      by_cases hv0 : val = 0 <;> simp [spqrValRamOut, spqrFinishVal, spqrEnterSub, hm3, hrem, ht6, sl1, idx, cnt', hcnt_eq, hsF_def, frameAfterPush, hv0]]
    exact cs_iteF hb hw hcs4 ht2_4 (by rw [(cond_const_t3_t2 ht2_4).2.1, hmv]; decide)
      (fun _ hbK8 hcs5 _ => vp_call (enterKind8_detTB _ hbK8 hw hfit hsF_pos hsF_stk4
        (by rw [hsF_sl]; exact hInv.link_cnt.1) (by rw [hsF_sl]; exact hInv.link_cnt.2.2.2)) hcs5 rfl (by rw [enterKind8_length]) (by rw [hsF_sl]; split_ifs <;> decide))
      (hT3 := by split_ifs <;> decide)
  · have hmv : rowMeta126 r = 1 := by simp [r, rowOf, rowMeta126, ht11]
    simp only [ht11, Nat.reduceEqDiff, ↓reduceIte]
    rw [show spqrValRamOut topEnd p1 val sPre = { sF with mode := 0, slots := setSlot sF.slots 95 1 } by
      by_cases hv0 : val = 0 <;> simp [spqrValRamOut, spqrFinishVal, spqrEnterSub, hm3, hrem, ht11, hsF_def, frameAfterPush, hv0]]
    exact cs_iteT hb hw hcs4 ht2_4 (by rw [(cond_const_t3_t2 ht2_4).2.1, hmv]; decide)
      (fun _ hb12 hcs5 ht2_5 => cs_iteT hb12 hw hcs5 ht2_5 (by rw [(cond_const_t3_t2 ht2_5).2.2, hmv]; decide)
        (fun _ hbK1 hcs6 ht2_6 => vp_call (enterKind1_detTB _ hbK1 hw hfit hsF_pos (by rw [hsF_sl]; exact hInv.v1_flags.2.1)
          (fun h0 => by rw [hsF_sl] at h0; rw [hsF_ep, hsF_epo]; exact ⟨(hInv.enc_zero h0).2.1, (hInv.enc_zero h0).2.2⟩))
          ⟨hcs6, ht2_6.trans hmv⟩ rfl (by rw [enterKind1_length]) (by decide)) (hT2 := by decide)) (hT2 := by decide)
  · have hmv : rowMeta126 r = 2 := by simp [r, rowOf, rowMeta126, ht12]
    simp only [ht12, Nat.reduceEqDiff, ↓reduceIte]
    rw [show spqrValRamOut topEnd p1 val sPre = { sF with mode := 0, slots := setSlot sF.slots 99 1 } by
      by_cases hv0 : val = 0 <;> simp [spqrValRamOut, spqrFinishVal, spqrEnterSub, hm3, hrem, ht12, hsF_def, frameAfterPush, hv0]]
    exact cs_iteT hb hw hcs4 ht2_4 (by rw [(cond_const_t3_t2 ht2_4).2.1, hmv]; decide)
      (fun _ hb12 hcs5 ht2_5 => cs_iteF hb12 hw hcs5 ht2_5 (by rw [(cond_const_t3_t2 ht2_5).2.2, hmv]; decide)
        (fun _ hbK2 hcs6 _ => vp_call (enterKind2_detTB _ hbK2 hw hfit hsF_pos (by rw [hsF_sl]; exact hInv.v1_flags.2.2.1)
          (fun h0 => by rw [hsF_sl] at h0; rw [hsF_dp]; exact (hInv.dec_zero h0).2)) hcs6 rfl (by rw [enterKind2_length]) (by decide))
        (hT3 := by decide)) (hT2 := by decide)

private theorem enterKindTree_detTB (o : Nat) (hbTree : BlockAt p o (enterKindTree o))
    {topEnd p1 val : Nat} {sPre sF : SpqrMState}
    (hw : 64 ≤ w) (hfit : Fits w (VB topEnd)) (hInv : SpqrMInv topEnd sPre)
    (hm3 : sPre.mode = 3) (ht_rng : 1 ≤ sPre.target ∧ sPre.target ≤ 13)
    (ht_not : sPre.target ≠ 5 ∧ sPre.target ≠ 7 ∧ sPre.target ≠ 10)
    (hrem : ¬sPre.curEnd - p1 < val) (hsF_def : sF = frameAfterPush p1 val sPre.target sPre)
    (hsF_stk4 : sF.msgStk.length ≤ 4) (hrM_sF : encMT (AT topEnd) sF = AT topEnd + 128 * rowOf sPre.target (sPre.slots 81)) :
    let r := rowOf sPre.target (sPre.slots 81)
    let tTree := if sPre.target = 6 then (if sPre.slots 19 < 4 then 24 else 21)
      else if sPre.target = 11 then 23 else if sPre.target = 12 then 22 else if sPre.target = 13 then 11 else 14
    VTB o 85 (fun c => CS topEnd sF p1 c ∧ c.data.regs t2 = rowMeta126 r)
      (fun _ c' => VO topEnd (spqrValRamOut topEnd p1 val sPre) c') tTree (fun _ => VB topEnd) := by
  dsimp only; set r := rowOf sPre.target (sPre.slots 81)
  set tTree := if sPre.target = 6 then (if sPre.slots 19 < 4 then 24 else 21)
    else if sPre.target = 11 then 23 else if sPre.target = 12 then 22 else if sPre.target = 13 then 11 else 14
  obtain ⟨hsF_pos, _, _, _, hsF_idx, _, _, _, _, _, _, _, _, _⟩ := frameAfterPush_props (p1 := p1) (val := val) (nextCtx := sPre.target) (sPre := sPre)
  rw [← hsF_def] at hsF_pos hsF_idx
  refine detTAt_intro fun c2 ⟨hcs2, ht2_2⟩ => ?_
  rcases (show sPre.target = 13 ∨ (1 ≤ sPre.target ∧ sPre.target ≤ 4) ∨ (sPre.target = 8 ∨ sPre.target = 9) ∨
      (sPre.target = 6 ∨ sPre.target = 11 ∨ sPre.target = 12) by pm_omega) with ht13 | ht14 | ht89 | ht611
  · have hmv : rowMeta126 r = 3 := by simp [r, rowOf, ht13, rowMeta126]
    rw [show tTree = 11 by dsimp only [tTree]; simp [ht13],
      show spqrValRamOut topEnd p1 val sPre = { sF with mode := 0, slots := setSlot sF.slots 84 1 } by
        by_cases hv0 : val = 0 <;> simp [spqrValRamOut, spqrFinishVal, spqrEnterSub, hm3, hrem, ht13, hsF_def, frameAfterPush, hv0]]
    exact cs_iteT hbTree hw hcs2 ht2_2 (by rw [(cond_const_t3_t2 ht2_2).2.2, hmv]; decide)
      (fun _ hb3 ⟨hc3, hsync3⟩ _ => detTAt_csym_end hb3 (by csym_run_d enterKind3)
        (by csym_eval [hc3.reg_hp]; vfits hw hfit) (by csym_eval [hc3.reg_hp]; pm_omega)
        (fun _ hq4 hr4 hm4 => csym_core_v1 hc3 hsync3 hsF_pos (by unfold isV1ScalarSlot; pm_omega) hsF_stk4 hq4 hr4
          (by csym_eval [hc3.reg_hp, show hp + (84 + 49) = hp + 49 + 84 by pm_omega] at hm4; exact hm4) (by csym_reg hr4 []))
        rfl rfl (by decide)) (hT2 := by decide)
  · have hr_eq : r = sPre.target := by simp [r, rowOf, show sPre.target ≤ 6 by pm_omega]
    have hmv : rowMeta126 r = 8 := by rw [hr_eq]; unfold rowMeta126; split_ifs <;> pm_omega
    have hrfs_le : rowFlagSlot r ≤ 80 := by unfold rowFlagSlot; split_ifs <;> pm_omega
    rw [show tTree = 14 by dsimp only [tTree]; split_ifs <;> pm_omega,
      show spqrValRamOut topEnd p1 val sPre = { sF with mode := 0, slots := setSlot sF.slots (rowFlagSlot r) 1 } by
        rcases (show sPre.target = 1 ∨ sPre.target = 2 ∨ sPre.target = 3 ∨ sPre.target = 4 by pm_omega) with ht | ht | ht | ht <;>
          (by_cases hv0 : val = 0 <;> simp [spqrValRamOut, spqrFinishVal, spqrEnterSub, hm3, hrem, hr_eq, ht, rowFlagSlot, hsF_def, frameAfterPush, hv0])]
    exact cs_iteF hbTree hw hcs2 ht2_2 (by rw [(cond_const_t3_t2 ht2_2).2.2, hmv]; decide)
      (fun _ hbN3 hcs3 ht2_3 => cs_iteT hbN3 hw hcs3 ht2_3 (by rw [(cond_const_t3_t2 ht2_3).1, hmv]; decide)
        (fun _ hbGe8 hcs4 ht2_4 => cs_iteF hbGe8 hw hcs4 ht2_4 (by rw [(cond_const_t3_t2 ht2_4).1, hmv]; decide)
          (fun _ hb1F ⟨hc5, hsync5⟩ _ => by
            have hrm5 : _ = AT topEnd + 128 * r := hc5.reg_mode.trans hrM_sF
            refine detTAt_csym_end hb1F (by csym_run_d enterOneFlag)
              (by csym_eval [hrm5]; vfits hw hfit) (by csym_eval [hrm5, hc5.tbl_rel.flag_cells r (by pm_omega) (by pm_omega)]; pm_omega)
              (fun _ hq6 hr6 hm6 => by
                csym_eval [hrm5, hc5.tbl_rel.flag_cells r (by pm_omega) (by pm_omega)] at hm6
                by_cases hr3 : r = 3
                · rw [show rowFlagSlot r = 80 by simp [rowFlagSlot, hr3]] at hm6 ⊢
                  exact vo_of_core (hm6.symm ▸ core_upd_slot80 (core_set_q hc5 (hq6.trans hc5.queries_eq)) (keepReg_csym hr6) (by csym_reg hr6 []))
                    fun h => by dsimp only at h ⊢; rw [hsF_pos] at h ⊢; exact smBufSync_sym (hsync5 h) hr6
                · exact csym_core_low hc5 hsync5 hsF_pos
                    (by rcases (show r = 1 ∨ r = 2 ∨ r = 4 by pm_omega) with h | h | h <;> simp [rowFlagSlot, h])
                    hq6 hr6 hm6 (by csym_reg hr6 [])) rfl rfl (by decide))
          (hT3 := by decide)) (hT2 := by decide)) (hT3 := by decide)
  · have hmv_or : rowMeta126 r = 20 ∨ rowMeta126 r = 26 := by rcases ht89 with ht | ht <;> [left; right] <;> simp [r, rowOf, rowMeta126, ht]
    have hmv_le : rowMeta126 r ≤ 26 := by rcases hmv_or with h | h <;> pm_omega
    have hidx4 : sF.curLinkIdx ≤ 4 := hsF_idx ▸ hInv.link_cnt.2.1
    rw [show tTree = 14 by dsimp only [tTree]; split_ifs <;> pm_omega,
      show spqrValRamOut topEnd p1 val sPre = { sF with mode := 0, slots := setSlot sF.slots (rowMeta126 r + 12 * sF.curLinkIdx) 1 } by
        rcases ht89 with ht | ht <;> (
          have hmv : rowMeta126 r = if sPre.target = 8 then 20 else 26 := by simp [r, rowOf, rowMeta126, ht]
          by_cases hv0 : val = 0 <;> simp [spqrValRamOut, spqrFinishVal, spqrEnterSub, hm3, hrem, ht, hmv, hsF_def, frameAfterPush, hv0])]
    exact cs_iteF hbTree hw hcs2 ht2_2 (by rw [(cond_const_t3_t2 ht2_2).2.2, decide_eq_false_iff_not]; pm_omega)
      (fun _ hbN3 hcs3 ht2_3 => cs_iteT hbN3 hw hcs3 ht2_3 (by rw [(cond_const_t3_t2 ht2_3).1, decide_eq_true_eq]; pm_omega)
        (fun _ hbGe8 hcs4 ht2_4 => cs_iteT hbGe8 hw hcs4 ht2_4 (by rw [(cond_const_t3_t2 ht2_4).1, decide_eq_true_eq]; pm_omega)
          (fun _ hbDir ⟨hc5, hsync5⟩ ht2_5 => detTAt_csym_end hbDir (by csym_run_d enterKindDir)
            (by csym_eval [hc5.reg_hp, hc5.link_slot, ht2_5]; vfits hw hfit) (by csym_eval [hc5.reg_hp, hc5.link_slot, ht2_5]; pm_omega)
            (fun _ hq6 hr6 hm6 => csym_core_low hc5 hsync5 hsF_pos (Or.inr ⟨by pm_omega, by pm_omega⟩) hq6 hr6
              (by csym_eval [hc5.reg_hp, hc5.link_slot, ht2_5, show (hp + 12 * sF.curLinkIdx) + rowMeta126 r = hp + (rowMeta126 r + 12 * sF.curLinkIdx) by pm_omega] at hm6; exact hm6)
              (by csym_reg hr6 [])) rfl rfl (by decide))
          (hT2 := by decide)) (hT2 := by decide)) (hT3 := by decide)
  · have hmv_lt7 : rowMeta126 r = 4 ∨ rowMeta126 r = 1 ∨ rowMeta126 r = 2 := by rcases ht611 with ht | ht | ht <;> simp [r, rowOf, rowMeta126, ht]
    have hT6 : (if sPre.target = 6 then if sPre.slots 19 < 4 then 18 else 15 else if sPre.target = 11 then 17 else 16) + 6 ≤ tTree := by
      dsimp only [tTree]; rcases ht611 with ht | ht | ht <;> (simp only [ht, Nat.reduceEqDiff, ↓reduceIte]; (try split_ifs) <;> pm_omega)
    exact cs_iteF hbTree hw hcs2 ht2_2 (by rw [(cond_const_t3_t2 ht2_2).2.2, decide_eq_false_iff_not]; pm_omega)
      (fun _ hbN3 hcs3 ht2_3 => cs_iteF hbN3 hw hcs3 ht2_3 (by rw [(cond_const_t3_t2 ht2_3).1, decide_eq_false_iff_not]; pm_omega)
        (fun _ hbLt7 hcs4 ht2_4 => vp_call (enterKindLt7_detTB _ hbLt7 hw hfit hInv hm3 hrem hsF_def hsF_stk4 ht611)
          ⟨hcs4, ht2_4⟩ rfl (by rw [enterKindLt7_length]) (by pm_omega)) (hT3 := by pm_omega)) (hT3 := by pm_omega)

private theorem enterRowSub_detTB (o : Nat) (hb : BlockAt p o (enterRowSub o))
    {topEnd p1 val : Nat} {sPre : SpqrMState}
    (hw : 64 ≤ w) (hfit : Fits w (VB topEnd)) (hInv : SpqrMInv topEnd sPre)
    (herr : sPre.err = 0) (hm3 : sPre.mode = 3) (ht_not : sPre.target ≠ 5 ∧ sPre.target ≠ 7 ∧ sPre.target ≠ 10)
    (hsh0 : sPre.shift = 0) (ha0 : sPre.acc = 0) (hp1_eq : p1 = sPre.pos + 1) (hlt_ce : sPre.pos < sPre.curEnd) :
    let tRow := if sPre.curEnd - p1 < val then 16
      else if sPre.target = 6 then if sPre.slots 19 < 4 then (if val = 0 then 32 else 38) else (if val = 0 then 29 else 35)
      else if sPre.target = 11 then (if val = 0 then 31 else 37) else if sPre.target = 12 then (if val = 0 then 30 else 36)
      else if sPre.target = 13 then (if val = 0 then 19 else 25) else (if val = 0 then 22 else 28)
    VTB o 114 (VP topEnd sPre p1 val) (fun _ c' => VO topEnd (spqrValRamOut topEnd p1 val sPre) c') tRow (fun _ => VB topEnd) := by
  dsimp only; have hce := spqrMInv_curEnd_le hInv; have hgd : sPre.grpDepth = 0 := hInv.mt_ok.2.1 (by pm_omega)
  have ht_rng : 1 ≤ sPre.target ∧ sPre.target ≤ 13 := ⟨(hInv.mt_ok.2.2.1 hm3).1, (hInv.mt_ok.2.2.1 hm3).2.1⟩
  have hd3 : sPre.msgDepth ≤ 3 := by
    have := (hInv.mt_ok.2.2.1 hm3).2.2.1.1; have := (hInv.ctx_ok herr).2; have := ctxTier_le_four sPre.target; pm_omega
  have hlen : sPre.msgStk.length = sPre.msgDepth := validMsgTiers_len hInv.tiers_ok
  set tTree := if sPre.target = 6 then (if sPre.slots 19 < 4 then 24 else 21)
    else if sPre.target = 11 then 23 else if sPre.target = 12 then 22 else if sPre.target = 13 then 11 else 14
  refine subPos_ite_detTB (enterRowOk (o + 2)) o 114 97 ((if val = 0 then 5 else 11) + tTree) _ hb hw hfit hce (by pm_omega)
    (fun hrem => by simp [spqrValRamOut, spqrFinishVal, hm3, hrem]) (fun hrem => by simp [hrem])
    (fun hrem hbOk => ⟨?_, by simp only [hrem, ↓reduceIte, tTree]; split_ifs <;> pm_omega⟩)
  obtain ⟨hbPM, hbTree⟩ := spqr_split (oB := o + 14) (la := 12) hbOk
  obtain ⟨hbPsh, hbMeta⟩ := spqr_split (oB := o + 11) (la := 9) hbPM
  set r := rowOf sPre.target (sPre.slots 81); have hr20 : r ≤ 20 := rowOf_le_twenty ht_rng.2
  have hrM_row : encMT (AT topEnd) { sPre with pos := p1 } = AT topEnd + 128 * r := by
    rcases (show sPre.target = 1 ∨ sPre.target = 2 ∨ sPre.target = 3 ∨ sPre.target = 4 ∨ sPre.target = 6 ∨
        sPre.target = 8 ∨ sPre.target = 9 ∨ sPre.target = 11 ∨ sPre.target = 12 ∨ sPre.target = 13 by pm_omega) with
      ht | ht | ht | ht | ht | ht | ht | ht | ht | ht <;> (rw [encMT_with_pos]; simp [encMT, encMTMode3, hm3, r, rowOf, ht])
  set sF := frameAfterPush p1 val sPre.target sPre with hsF_def
  obtain ⟨_, hsF_mode, hsF_tgt, hsF_vt, _, _, _, _, _, _, _, _, _, _⟩ := frameAfterPush_props (p1 := p1) (val := val) (nextCtx := sPre.target) (sPre := sPre)
  rw [← hsF_def] at hsF_mode hsF_tgt hsF_vt
  have hsF_stk4 : sF.msgStk.length ≤ 4 := by dsimp only [sF, frameAfterPush]; split_ifs <;> simp [hlen] <;> pm_omega
  have hrM_sF : encMT (AT topEnd) sF = AT topEnd + 128 * r := by rw [← hrM_row, encMT_with_pos]; unfold encMT; rw [hsF_mode, hsF_tgt, hsF_vt]
  refine detTAt_intro fun c0 hv0 => detTAt_step_detTB
    (frame_push_ite_detTB (nextCtx := sPre.target) enterRowPushCode (o + 2) 9 7 hbPsh hsh0 ha0
      fun hv c ⟨hc, _, _, ht1, hsync⟩ hbP => detTAt_csym_end hbP (by csym_run_d enterRowPushCode)
        (by csym_eval [hc.reg_end, hc.reg_pos, ht1]; vfits hw hfit) (by csym_eval [hc.reg_end]; pm_omega)
        (fun _ hq1 hr1 hm1 => csym_push_step hc hsync hv hgd hsh0 ha0 hlen hd3 hq1 hr1
          (by csym_eval [hc.reg_end, hc.reg_depth] at hm1; exact hm1)
          (by csym_reg hr1 [hc.reg_end]; pm_omega) (by csym_reg hr1 [hc.reg_pos, ht1]) (by csym_reg hr1 [hc.reg_mode, hrM_row, r])))
    hv0 le_rfl (fun c1 ⟨hc1, hsync1⟩ => ?_) rfl (by pm_omega) (by dsimp only [tTree]; split_ifs <;> pm_omega)
  have hT3 : 3 ≤ (if val = 0 then 5 else 11) + tTree - (if val = 0 then 2 else 8) := by dsimp only [tTree]; split_ifs <;> pm_omega
  have hrm1 : c1.data.regs rMode = AT topEnd + 128 * r := hc1.reg_mode.trans hrM_sF
  refine detTAt_csym_ns 3 hbMeta (by csym_run_d enterRowLoadMeta)
    (by csym_eval [hrm1]; vfits hw hfit) (by csym_eval [hrm1]; pm_omega) (fun _ hq2 hr2 hm2 => ?_) rfl rfl (by pm_omega) (by pm_omega)
  exact vp_call (enterKindTree_detTB (o + 14) hbTree hw hfit hInv hm3 ht_rng ht_not hrem hsF_def hsF_stk4 hrM_sF)
    ⟨⟨spqrCore_sym_ns hc1 hq2 hr2 hm2, fun h => smBufSync_sym (hsync1 h) hr2⟩, by csym_reg hr2 [hrm1, hc1.tbl_rel.meta_cells r hr20]; rfl⟩
    rfl (by pm_omega) (by dsimp only [tTree]; split_ifs <;> pm_omega)

/-! ## 5. Top-level `valDisp` dispatch assembly (`valDisp_detTB`) -/

private theorem valDispStepBound_ge18 (val : Nat) (s : SpqrMState) : 18 ≤ valDispStepBound val s := by
  unfold valDispStepBound; dsimp only; repeat first | decide | apply ite_apply (18 ≤ ·)

private theorem encMT_range_lt232 {topEnd tbl : Nat} {sPre : SpqrMState} (hInv : SpqrMInv topEnd sPre)
    (hm : (sPre.mode = 1 ∨ sPre.mode = 5 ∨ sPre.mode = 6) ∨ sPre.mode = 4 ∨ (sPre.mode = 3 ∧ sPre.target = 7)) :
    103 ≤ encMT tbl sPre ∧ encMT tbl sPre < 232 := by
  rcases hm with (h | h | h) | h | ⟨hm3, ht7⟩
  · simp [encMT, h]
  · simp only [encMT, h, Nat.reduceEqDiff, ↓reduceIte]; split_ifs <;> decide
  · simp [encMT, h]
  · have := (hInv.mt_ok.2.2.2.1 h).1; have := hInv.link_cnt.1; simp only [encMT, h, Nat.reduceEqDiff, ↓reduceIte]; split_ifs <;> pm_omega
  · have := (hInv.mt_ok.2.2.1 hm3).2.2.2.2.1 ht7; simp [encMT, encMTMode3, hm3, ht7]; pm_omega

private theorem encMT_range_ge232 {topEnd tbl : Nat} {sPre : SpqrMState} (hInv : SpqrMInv topEnd sPre)
    (hm : (sPre.mode = 3 ∧ sPre.target = 10) ∨ (sPre.mode = 3 ∧ sPre.target = 5) ∨ (sPre.mode = 2 ∨ sPre.mode = 7)) :
    232 ≤ encMT tbl sPre ∧ encMT tbl sPre ≤ 399 := by
  rcases hm with ⟨hm3, ht10⟩ | ⟨hm3, ht5⟩ | hm2 | hm7
  · simp [encMT, encMTMode3, hm3, ht10]
  · simp [encMT, encMTMode3, hm3, ht5]
  · simp [encMT, hm2]
  · have := (hInv.mt_ok.2.2.2.2.2.2.1 hm7).1; have := hInv.link_cnt.1; simp only [encMT, hm7, Nat.reduceEqDiff, ↓reduceIte]; split_ifs <;> pm_omega

/-- Main value/submessage dispatcher theorem `DetTB` for `valDisp oV` (`402` instructions). -/
theorem valDisp_detTB (oV : Nat) (hb : BlockAt p oV (valDisp oV)) {hb0 : Nat} {bs : Bytes}
    (sPre : SpqrMState) (p1 val : Nat) (hw : 64 ≤ w) (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs))
    (hfit : Fits w (VB bs.length)) (hInv : SpqrMInv bs.length sPre)
    (herr : sPre.err = 0) (hm_ne0 : sPre.mode ≠ 0) (hsh0 : sPre.shift = 0) (ha0 : sPre.acc = 0)
    (hp1_eq : p1 = sPre.pos + 1) (hlt_ce : sPre.pos < sPre.curEnd) :
    VTB oV 402
      (fun c => SpqrCoreInv w fp hp x bs.length q0 m0 { sPre with pos := p1 } c.queries c.data.regs c.data.mem ∧
        c.data.regs regFp ≤ hp + 256 + 3 * sPre.pos ∧ c.data.mem hp ≤ 1 + sPre.pos ∧
        c.data.regs t1 = val ∧ (p1 < bs.length → SmBufSync w x m0 p1 c))
      (fun _ c' => let sOut := spqrValRamOut bs.length p1 val sPre
        SpqrCoreOrErr w fp hp x bs.length q0 m0 sOut c'.queries c'.data.regs c'.data.mem ∧
        (sOut.pos < bs.length → SmBufSync w x m0 sOut.pos c'))
      (valDispStepBound val sPre) (fun _ => VB bs.length) := by
  change VTB oV 402 (VP bs.length sPre p1 val) (fun _ c' => VO bs.length (spqrValRamOut bs.length p1 val sPre) c')
    (valDispStepBound val sPre) (fun _ => VB bs.length)
  have hm_le8 := hInv.mt_ok.1; have hge18 := valDispStepBound_ge18 val sPre; have hce := spqrMInv_curEnd_le hInv
  refine detTAt_intro fun c0 hv0 => ?_
  by_cases hrow : sPre.mode = 3 ∧ sPre.target ≠ 5 ∧ sPre.target ≠ 7 ∧ sPre.target ≠ 10
  · rcases hrow with ⟨hm3, ht_not⟩
    have ht_rng : 1 ≤ sPre.target ∧ sPre.target ≤ 13 := ⟨(hInv.mt_ok.2.2.1 hm3).1, (hInv.mt_ok.2.2.1 hm3).2.1⟩
    have hrM_gt399 : 399 < encMT (AT bs.length) { sPre with pos := p1 } := by
      rw [encMT_with_pos]; simp only [encMT, encMTMode3, hm3, Nat.reduceEqDiff, ↓reduceIte]; split_ifs <;> pm_omega
    exact vp_iteT hb hw hv0 (by rw [(cond_const_t2_rM hv0.1.reg_mode).1, decide_eq_true_eq]; exact hrM_gt399)
      (fun _ hbR hv1 _ => vp_call (enterRowSub_detTB (oV + 288)
        (by simpa only [valLt400_length, Nat.add_assoc] using hbR)
        hw hfit hInv herr hm3 ht_not hsh0 ha0 hp1_eq hlt_ce) hv1 (by simp only [valLt400_length]) (enterRowSub_length _).symm
        (by simp only [valDispStepBound, hm3, ← hp1_eq, Nat.reduceEqDiff, ↓reduceIte]
            by_cases hr_lt : sPre.curEnd - p1 < val
            · simp [hr_lt]
            · simp only [hr_lt, ↓reduceIte, ht_not.1, ht_not.2.1, ht_not.2.2]; split_ifs <;> pm_omega))
      (hL := by simp only [valLt400_length, enterRowSub_length])
  · have hm_split : (sPre.mode = 8 ∨ (sPre.mode = 1 ∨ sPre.mode = 5 ∨ sPre.mode = 6) ∨ sPre.mode = 4 ∨
        (sPre.mode = 3 ∧ sPre.target = 7)) ∨
        ((sPre.mode = 3 ∧ sPre.target = 10) ∨ (sPre.mode = 3 ∧ sPre.target = 5) ∨ (sPre.mode = 2 ∨ sPre.mode = 7)) := by
      by_cases hm3 : sPre.mode = 3 <;> pm_omega
    have hrM_le399 : encMT (AT bs.length) { sPre with pos := p1 } ≤ 399 := by
      rw [encMT_with_pos]; rcases hm_split with (hm8 | hm103) | hm_ge
      · simp only [encMT, hm8, Nat.reduceEqDiff, ↓reduceIte]; split_ifs <;> decide
      · exact le_of_lt (lt_trans (encMT_range_lt232 hInv hm103).2 (by decide))
      · exact (encMT_range_ge232 hInv hm_ge).2
    refine vp_iteF hb hw hv0 (by rw [(cond_const_t2_rM hv0.1.reg_mode).1, decide_eq_false_iff_not]; pm_omega)
      (fun _ hb400 hv1 _ => ?_) (hL := by simp only [valLt400_length, enterRowSub_length])
    rcases hm_split with hm_lt | hm_ge
    · have hrM_lt232 : encMT (AT bs.length) { sPre with pos := p1 } < 232 := by
        rw [encMT_with_pos]; rcases hm_lt with hm8 | hm103
        · simp only [encMT, hm8, Nat.reduceEqDiff, ↓reduceIte]; split_ifs <;> decide
        · exact (encMT_range_lt232 hInv hm103).2
      refine vp_iteT hb400 hw hv1 (by rw [(cond_const_t2_rM hv1.1.reg_mode).2.1, decide_eq_true_eq]; exact hrM_lt232)
        (fun _ hbLt hv2 _ => ?_) (hL := by simp only [valLt400_length, valGe232_length, valLt232_length])
      rcases hm_lt with hm8 | hm103
      · exact vp_iteT hbLt hw hv2
          (by rw [(cond_const_t2_rM hv2.1.reg_mode).2.1, encMT_with_pos, decide_eq_true_eq]; simp only [encMT, hm8, Nat.reduceEqDiff, ↓reduceIte]; split_ifs <;> decide)
          (fun _ hb8 hv3 _ => vp_call (mode8_detTB (oV + 242)
            (by simpa only [valGe232_length, val103to231_length, Nat.add_assoc] using hb8)
            hw hBlob hfit hInv hm8 hsh0 ha0 hp1_eq hlt_ce) hv3 (by simp only [valGe232_length, val103to231_length]) (mode8Disp_length _).symm
            (by simp only [valDispStepBound, hm8, ← hp1_eq, Nat.reduceEqDiff, ↓reduceIte]; split_ifs <;> pm_omega))
          (hL := by simp only [valLt232_length, val103to231_length, mode8Disp_length])
      · have hrM_ge103 : 103 ≤ encMT (AT bs.length) { sPre with pos := p1 } := by rw [encMT_with_pos]; exact (encMT_range_lt232 hInv hm103).1
        refine vp_iteF hbLt hw hv2 (by rw [(cond_const_t2_rM hv2.1.reg_mode).2.1, decide_eq_false_iff_not]; pm_omega)
          (fun _ hb103 hv3 _ => ?_) (hL := by simp only [valLt232_length, val103to231_length, mode8Disp_length])
        rcases hm103 with hm156 | hm4 | ⟨hm3, ht7⟩
        · have hrM_le107 : encMT (AT bs.length) { sPre with pos := p1 } ≤ 107 := by
            rw [encMT_with_pos]; rcases hm156 with h | h | h <;> (simp only [encMT, h, Nat.reduceEqDiff, ↓reduceIte]; try split_ifs) <;> pm_omega
          exact vp_iteF hb103 hw hv3 (by rw [(cond_const_t2_rM hv3.1.reg_mode).1, decide_eq_false_iff_not]; pm_omega)
            (fun _ hb218 hv4 _ => vp_iteF hb218 hw hv4 (by rw [(cond_const_t2_rM hv4.1.reg_mode).1, decide_eq_false_iff_not]; pm_omega)
              (fun _ hb107 hv5 _ => by
                rcases hm156 with hm1 | hm5 | hm6
                · exact vp_iteF hb107 hw hv5 (by rw [(cond_const_t2_rM hv5.1.reg_mode).2.2]; simp [encMT, hm1])
                    (fun _ hbOr hv6 _ => vp_iteT hbOr hw hv6 (by rw [(cond_const_t2_rM hv6.1.reg_mode).2.2]; simp [encMT, hm1])
                      (fun _ hb1 hv7 _ => vp_call (mode1_c0_detTB _ hb1 hw hm1 hsh0 ha0) hv7 rfl rfl (by simp [valDispStepBound, hm1]))
                      (hT2 := by simp [valDispStepBound, hm1])) (hT3 := by simp [valDispStepBound, hm1])
                · exact vp_iteF hb107 hw hv5
                    (by rw [(cond_const_t2_rM hv5.1.reg_mode).2.2, encMT_with_pos, decide_eq_false_iff_not]; simp only [encMT, hm5, Nat.reduceEqDiff, ↓reduceIte]; split_ifs <;> decide)
                    (fun _ hbOr hv6 _ => vp_iteF hbOr hw hv6
                      (by rw [(cond_const_t2_rM hv6.1.reg_mode).2.2, encMT_with_pos, decide_eq_false_iff_not]; simp only [encMT, hm5, Nat.reduceEqDiff, ↓reduceIte]; split_ifs <;> decide)
                      (fun _ hb5 hv7 _ => vp_call (mode5_detTB _ hb5 hw hfit hInv hm5 hsh0 ha0) hv7 rfl (valU64Disp_length _).symm (by simp [valDispStepBound, hm5]))
                      (hT3 := by simp [valDispStepBound, hm5])) (hT3 := by simp [valDispStepBound, hm5])
                · exact vp_iteT hb107 hw hv5 (by rw [(cond_const_t2_rM hv5.1.reg_mode).2.2]; simp [encMT, hm6])
                    (fun _ hb6 hv6 _ => vp_call (mode6_detTB _ hb6 hw hfit hInv hm6 hsh0 ha0) hv6 rfl (valBoolCode_length _).symm (by simp [valDispStepBound, hm6]))
                    (hT2 := by simp [valDispStepBound, hm6])))
        · have hm4_t := (hInv.mt_ok.2.2.2.1 hm4).1; have h19 := hInv.link_cnt.1
          have hrM_4 : 114 ≤ encMT (AT bs.length) { sPre with pos := p1 } ∧ encMT (AT bs.length) { sPre with pos := p1 } ≤ 218 := by
            rw [encMT_with_pos]; simp only [encMT, hm4, Nat.reduceEqDiff, ↓reduceIte]; split_ifs <;> pm_omega
          exact vp_iteF hb103 hw hv3 (by rw [(cond_const_t2_rM hv3.1.reg_mode).1, decide_eq_false_iff_not]; pm_omega)
            (fun _ hb218 hv4 _ => vp_iteT hb218 hw hv4 (by rw [(cond_const_t2_rM hv4.1.reg_mode).1, decide_eq_true_eq]; pm_omega)
              (fun _ hb4 hv5 _ => vp_call (mode4_detTB _ hb4 hw hfit hInv hm4 hsh0 ha0) hv5 rfl (valU32Code_length _).symm (by simp [valDispStepBound, hm4]))
              (hT2 := by simp [valDispStepBound, hm4]))
        · have hvt := (hInv.mt_ok.2.2.1 hm3).2.2.2.2.1 ht7
          have hrM_7 : 221 ≤ encMT (AT bs.length) { sPre with pos := p1 } := by rw [encMT_with_pos]; simp [encMT, encMTMode3, hm3, ht7]; pm_omega
          exact vp_iteT hb103 hw hv3 (by rw [(cond_const_t2_rM hv3.1.reg_mode).1, decide_eq_true_eq]; pm_omega)
            (fun _ hb7 hv4 _ => vp_call (enterSub7_detTB (oV + 198)
              (by simpa only [valGe232_length, val103to218_length, Nat.add_assoc] using hb7)
              hw hfit hInv herr hm3 ht7 hsh0 ha0 hp1_eq hlt_ce) hv4 (by simp only [valGe232_length, val103to218_length]) (enterSub7Disp_length _).symm
              (by simp only [valDispStepBound, hm3, ht7, ← hp1_eq, Nat.reduceEqDiff, ↓reduceIte]; split_ifs <;> pm_omega))
    · have hrM_ge232 : 232 ≤ encMT (AT bs.length) { sPre with pos := p1 } := by rw [encMT_with_pos]; exact (encMT_range_ge232 hInv hm_ge).1
      refine vp_iteF hb400 hw hv1 (by rw [(cond_const_t2_rM hv1.1.reg_mode).2.1, decide_eq_false_iff_not]; pm_omega)
        (fun _ hbGe hv2 ht2_2 => ?_) (hL := by simp only [valLt400_length, valGe232_length, valLt232_length])
      obtain ⟨hbSubP, hbSubI⟩ := spqr_split (oB := oV + 5) (la := 1)
        (show BlockAt p (oV + 4) (subPosPre ++ iteCode (.lt t3 t1) (valGe232Ok (oV + 6)) spqrFailCode (oV + 5)) from hbGe)
      have ⟨hc2, hfp2, hmhp2, ht1_2, hsync2⟩ := hv2
      refine detTAt_reidx (o' := oV + 4) (L' := 116) (T' := _) ?_ rfl (valGe232_length (oV + 4)).symm le_rfl
      refine detTAt_csym_ns 1 hbSubP (by csym_run_d subPosPre)
        (by csym_eval [hc2.reg_depth, hc2.reg_pos]; exact fits_mono hfit (by pm_omega)) (by csym_eval [])
        (fun c3 hq3 hr3 hm3 => ?_) rfl rfl (by pm_omega) (by pm_omega)
      have hv3 : VP bs.length sPre p1 val c3 :=
        ⟨spqrCore_sym_ns hc2 hq3 hr3 hm3, (csym_reg_keep hr3 regFp).trans_le hfp2, hm3.symm ▸ hmhp2,
          (csym_reg_keep hr3 t1).trans ht1_2, fun h => smBufSync_sym (hsync2 h) hr3⟩
      have ht2_3 : c3.data.regs t2 = 232 := (csym_reg_keep hr3 t2).trans ht2_2
      have ht3_3 : c3.data.regs t3 = sPre.curEnd - p1 := by csym_reg hr3 [hc2.reg_depth, hc2.reg_pos]
      by_cases hrem : sPre.curEnd - p1 < val
      · have hFail_eq : spqrValRamOut bs.length p1 val sPre = spqrMFail bs.length { sPre with pos := p1, acc := 0, shift := 0, mode := 0 } := by
          rcases hm_ge with ⟨hm, _⟩ | ⟨hm, _⟩ | hm | hm <;> simp [spqrValRamOut, spqrFinishVal, hm, hrem]
        have ht22 : 22 ≤ valDispStepBound val sPre := by rcases hm_ge with ⟨hm, _⟩ | ⟨hm, _⟩ | hm | hm <;> simp [valDispStepBound, hm, ← hp1_eq, hrem]
        exact spqr_iteT hbSubI (by simp only [condHolds, decide_eq_true_eq, ht3_3, hv3.2.2.2.1]; exact hrem)
          (fun hbF => vFailAt hbF hw hfit (by pm_omega) hFail_eq hv3.1 rfl (by pm_omega))
      · have hval_le : p1 + val ≤ bs.length := by pm_omega
        refine spqr_iteF hbSubI (by simp only [condHolds, decide_eq_false_iff_not, ht3_3, hv3.2.2.2.1]; exact hrem) (fun hbOk => ?_)
        rcases hm_ge with ⟨hm3, ht10⟩ | h233
        · exact spqr_iteT hbOk
            (by simp only [condHolds, decide_eq_true_eq, goto, hv3.1.reg_mode, ht2_3, encMT_with_pos]; simp [encMT, encMTMode3, hm3, ht10])
            (fun hb10 => vp_call (enterSub10_ok_detTB (oV + 80)
              (by simpa only [val233to361Ok_length, Nat.add_assoc] using hb10)
              hw hfit hInv herr hm3 ht10 hrem hval_le hsh0 ha0) hv3 (by simp only [val233to361Ok_length]) (enterSub10Ok_length _).symm
              (by simp only [valDispStepBound, hm3, ht10, ← hp1_eq, hrem, Nat.reduceEqDiff, ↓reduceIte]; split_ifs <;> pm_omega))
        · have hrM_gt232 : 232 < encMT (AT bs.length) { sPre with pos := p1 } := by
            rw [encMT_with_pos]; rcases h233 with ⟨hm3, ht5⟩ | hm2 | hm7
            · simp [encMT, encMTMode3, hm3, ht5]
            · simp [encMT, hm2]
            · have := (hInv.mt_ok.2.2.2.2.2.2.1 hm7).1; have := hInv.link_cnt.1; simp only [encMT, hm7, Nat.reduceEqDiff, ↓reduceIte]; split_ifs <;> pm_omega
          refine spqr_iteF hbOk (by simp only [condHolds, decide_eq_false_iff_not, goto, hv3.1.reg_mode, ht2_3]; pm_omega) (fun hb233 => ?_)
          rcases h233 with ⟨hm3, ht5⟩ | hm27
          · exact vp_iteF hb233 hw hv3 (by rw [(cond_const_t2_rM (c := _) (by simpa [goto] using hv3.1.reg_mode)).1]; simp [encMT, encMTMode3, hm3, ht5])
              (fun _ hb5 hv4 _ => vp_call (enterSub5_ok_detTB (oV + 9) hb5 hw hfit hInv herr hm3 ht5 hrem hval_le hsh0 ha0)
                hv4 (by pm_omega) (enterSub5Ok_length _).symm
                (by simp only [valDispStepBound, hm3, ht5, ← hp1_eq, hrem, Nat.reduceEqDiff, ↓reduceIte]; split_ifs <;> pm_omega))
          · have hrM_gt233 : 233 < encMT (AT bs.length) { sPre with pos := p1 } := by
              rw [encMT_with_pos]; rcases hm27 with hm2 | hm7
              · simp [encMT, hm2]
              · have := (hInv.mt_ok.2.2.2.2.2.2.1 hm7).1; have := hInv.link_cnt.1; simp only [encMT, hm7, Nat.reduceEqDiff, ↓reduceIte]; split_ifs <;> pm_omega
            exact vp_iteT hb233 hw hv3 (by rw [(cond_const_t2_rM (c := _) (by simpa [goto] using hv3.1.reg_mode)).1, decide_eq_true_eq]; exact hrM_gt233)
              (fun _ hb27 hv4 _ => vp_call (mode2_7_ok_detTB (oV + 25)
                (by simpa only [enterSub5Ok_length, Nat.add_assoc] using hb27)
                hw hBlob hfit hInv hm27 hrem hval_le hsh0 ha0) hv4 (by simp only [enterSub5Ok_length]) (valGe250Ok_length _).symm
                (by rcases hm27 with hm | hm <;> (simp only [valDispStepBound, hm, ← hp1_eq, hrem, Nat.reduceEqDiff, ↓reduceIte]; split_ifs <;> pm_omega)))

end Helpers

end Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParseValDet
