/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParse -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParsePrologue -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParseKeyDet -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParseValDet -- proof-setup: allow-public-import
meta import Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble
import Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec
import Computational.Proofs.WordRAM.Compile.AutoCodec.Micro
import Computational.Proofs.WordRAM.Compile.AutoCodec.Ite
meta import Lean

/-!
# Touched `DetTB` Proofs for `spqrPostCheck`, `spqrBody`, `spqrLoop`, and `spqrParseBlock` (`SpqrStateParseLoopDet`)

Untrusted. Proves deterministic Word-RAM execution + touched-address bounds (`DetTB`) for
`spqrPostCheck`, `spqrBody`, `spqrLoop`, and the complete `1,573`-instruction `spqrParseBlock`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParseLoopDet

private meta def isNatLikeType (ty : Lean.Expr) : Bool :=
  let h := ty.cleanupAnnotations.getAppFn
  h.isConstOf ``Nat || h.isConstOf ``Int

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


open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp Fits)
open CryptoVerification.E2E (Bytes)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp BlobAt)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.MacroWord.LoopV (loopT loopT_zero loopT_succ)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (and_two_pow_sub_one)
open Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec (SymRegs)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (iteCode_length fits_64
  DetTAt DetTB detTAt_intro detTAt_done detTAt_mono detTAt_reidx detTAt_step detTAt_step_end
  detTAt_step_detTB detTAt_step_detTB_end detTAt_loop_done detTAt_loop_step detTAt_ite_true1
  detTAt_ite_false detTAt_ite_true_seq detTAt_ite_false_seq detTAt_ite_true_nil_seq
  detTAt_ite_false_nil_seq detT_loopInd csym_reg_keep detTAt_csym detTAt_csym_end
  detTAt_csym_ns detTAt_csym_ns_end)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrSplitTypes (SliceRef setSlot
  clearRange v1MaxBytesTag v1EncTag v1DecTag readDirAt readLinkAt slotsToFlat SpqrMState
  spqrMInit spqrMFail spqrSkipNonEnd spqrEnterSub spqrDispatchSchema spqrFinishKey
  spqrFinishVal spqrMStep spqrMMeasure spqrMRunAux spqrMDecode SliceChain SpqrParseMPost)
open Computational.Proofs.WordRAM.Compile.Templates.SignalMsgParse (rW rMask rPtr rBuf rRem rEnd
  rPos rDepth rMode rAcc rShift t1 t2 t3 SmBufSync readByte_detTB readByteBlock_length)
open Computational.Proofs.WordRAM.Compile.AutoCodec.Micro (blkSplit loopParts)
open Computational.Proofs.WordRAM.Compile.AutoCodec.Ite (iteThenBlk)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParse (rHpBase spqrV1ListCost
  spqrStateListCost spqrV1ListCost_slotsToFlat OrderedEnds validMsgTiers_len SpqrMInv
  spqrMInv_curEnd_le spqrMInv_msgDepth_le spqrMInit_inv spqrMFail_inv spqrMStep_preserves
  spqrPopAll spqrMacroStep spqrMacroStep_preserves spqrMacroRem spqrMacroRem_step spqrMacroIter
  spqrMacroIter_succ_right spqrMacroIter_spec spqrMacroIter_full_eq spqrMRunAux_fuel_irrel
  spqrFusedInv spqrMInit_fusedInv spqrMacroStep_fusedInv spqrMacroIter_fusedInv
  word_cross_step word_cross_mono c128_t2 c0_t3 termMergeIte termKeyIte termValIte
  spqrTermArm spqrByteIte spqrPopTail spqrBody spqrLoop spqrPrologue spqrPostCheck spqrParseBlock
  spqrPrologue_length spqrLoop_length spqrBody_length encMT encMT_eq_zero_iff encMT_pos_of_ne_zero
  encCtx isV1ScalarSlot SpqrCoreInv SpqrErrInv SpqrCoreOrErr spqrCoreOrErr_of_core spqrErrInv_of_err
  spqrCore_of_advPos spqrCore_sym_ns smBufSync_sym SpqrStateInv SliceChain_upd_out
  SliceChain_of_agree postChk postErr postNorm95Pre postNorm95Clr postNormSet1 postNorm95Ite
  postNorm95 postNorm99Pre postNorm99Clr postNorm99Ite postNorm99 postProtect postLoop82Init
  postLoop82Pre postLoop82Clr postLoop82Ite postLoop82Adv postLoop82Body postLoop82Lp postLoop82
  postGenGt1 postGenGt1_length postOkPre postFinOk postOkBody postNorm95Clr_length
  postNormSet1_length postNorm99Clr_length spqr_split spqrTermArm_length spqrContArm_length)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParsePrologue (spqrPrologue_detTB)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParseKeyDet (spqrContArm_detTB
  spqrMergeShiftBlock_detTB popRemSteps popTailStepBound spqrPopTail_detTB KeyDispPost
  keyDispStepBound keyDisp_detTB keyDisp_err_zero_detTB)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParseValDet (valDispStepBound
  spqrValRamOut spqrValRamOut_eq_finishVal spqrValRamOut_mode_zero spqrPopAll_valRamOut_eq
  spqrValRamOut_all_invs valDisp_detTB)

local macro "upd_ne" : tactic => `(tactic| pm_upd_fast)

local macro "lp_fits" hw:term:max hf:term:max : tactic =>
  `(tactic| ((try repeat' with_reducible refine And.intro ?_ ?_); all_goals first
    | exact True.intro | with_reducible assumption
    | (apply fits_mono $hf; pm_omega) | (apply fits_64 $hw; first | decide | pm_omega)))

/-! ## 1. Post-loop validity check & V1 generation normalization (`spqrPostCheck_detTB`) -/

section PostCheck

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

local notation "LDT" => DetTAt (spec := spec) w M p
local notation "LTB" => DetTB (spec := spec) w M p

private theorem or_pos_left {a b : Nat} (ha : 0 < a) : 0 < a ||| b :=
  Nat.pos_of_ne_zero fun h => by rw [Nat.or_eq_zero_iff] at h; pm_omega

private theorem encMT_le_bound {topEnd auxBase : Nat} {s : SpqrMState}
    (hinv : SpqrMInv topEnd s) (haux : 400 ≤ auxBase) : encMT auxBase s ≤ auxBase + 2600 := by
  have hm3 : SpqrStateParse.encMTMode3 auxBase s.target s.nextVarTag ≤ auxBase + 2600 := by
    have := hinv.var_tag.2; unfold SpqrStateParse.encMTMode3; split_ifs <;> pm_omega
  have ht := hinv.mt_ok; have := hinv.link_cnt.1
  have : s.mode = 4 → s.target ≤ 101 := fun h => by have := (ht.2.2.2.1 h).1; pm_omega
  have : s.mode = 7 → s.target ≤ 93 := fun h => by have := (ht.2.2.2.2.2.2.1 h).1; pm_omega
  unfold encMT; split_ifs <;> first | exact hm3 | pm_omega

private theorem slotsToFlat_ext {s1 s2 : Nat → Nat} {ep epo dp : List SliceRef}
    (hvn : ∀ k, 1 ≤ k → k ≤ 8 → s1 k = s2 k) (hch : ∀ k, 10 ≤ k → k ≤ 67 → s1 k = s2 k)
    (h80 : s1 80 = s2 80) (h81 : s1 81 = s2 81)
    (hscal : ∀ k, isV1ScalarSlot k → s1 k = s2 k) (h95 : s1 95 = s2 95) (h99 : s1 99 = s2 99) :
    slotsToFlat s1 ep epo dp = slotsToFlat s2 ep epo dp := by
  have hd : ∀ b, 20 ≤ b → b + 5 ≤ 67 → readDirAt s1 b = readDirAt s2 b :=
    fun _ _ _ => by simp (discharger := pm_omega) only [readDirAt, hch]
  have hl : ∀ b, 20 ≤ b → b + 11 ≤ 67 → readLinkAt s1 b = readLinkAt s2 b :=
    fun _ _ _ => by simp (discharger := pm_omega) only [readLinkAt, hd]
  have hsc : ∀ k, 82 ≤ k ∧ k ≤ 94 ∨ k = 96 ∨ k = 100 ∨ k = 101 ∨ k = 103 → s1 k = s2 k := hscal
  simp (discharger := decide) only [slotsToFlat, hvn, hch, hl, h80, h81, hsc, h95, h99]

private abbrev PostNormInv (fp hp hpDyn x q0 : Nat) (m0 : Nat → Nat) (bs : Bytes)
    (s : SpqrMState) (q : Nat) (regs : Fin numRegs → Nat) (mem : Nat → Nat) : Prop :=
  q = q0 ∧ regs regHp = hp ∧ regs regFp = hpDyn ∧ hp + 256 ≤ hpDyn ∧
  hpDyn ≤ hp + 256 + 3 * bs.length ∧ (∀ a, a < hp → mem a = m0 a) ∧
  mem (hp + 115) = fp ∧ mem (hp + 117) = x + 1 ∧
  (∀ k, 1 ≤ k → k ≤ 8 → mem (hp + k) = s.slots k) ∧
  (∀ k, 10 ≤ k → k ≤ 67 → mem (hp + k) = s.slots k) ∧
  mem (hp + 80) = s.slots 80 ∧ mem (hp + 81) = s.slots 81 ∧
  (∀ k, isV1ScalarSlot k → mem (hp + k) = s.slots k) ∧
  mem (hp + 95) = s.slots 95 ∧ mem (hp + 99) = s.slots 99 ∧
  SliceChain mem (hp + 256) hpDyn (mem (hp + 97)) s.encPtsRev ∧
  SliceChain mem (hp + 256) hpDyn (mem (hp + 98)) s.encPolysRev ∧
  SliceChain mem (hp + 256) hpDyn (mem (hp + 102)) s.decPtsRev

private abbrev PostRegs (hp rfp gen q_in : Nat) (c : RAMCfg numRegs) : Prop :=
  c.queries = q_in ∧ c.data.regs regHp = hp ∧ c.data.regs regFp = rfp ∧
  c.data.regs t1 = gen ∧ c.data.regs t3 = 0

private def postRegL : List (Fin numRegs) := [regHp, regFp, t1, t3]

private theorem postRegs_sym {hp rfp gen q_in : Nat} {regs : SymRegs numRegs} {c c1 : RAMCfg numRegs}
    (h : PostRegs hp rfp gen q_in c) (hq : c1.queries = c.queries)
    (hr : c1.data.regs = SymRegs.eval regs c.data)
    (hk : postRegL.all (fun r => !SymRegs.hasReg regs r) = true := by rfl) : PostRegs hp rfp gen q_in c1 :=
  let kp r hm := csym_reg_keep hr r (by simpa using List.all_eq_true.mp hk r hm)
  ⟨hq.trans h.1, (kp regHp (by decide)).trans h.2.1, (kp regFp (by decide)).trans h.2.2.1,
   (kp t1 (by decide)).trans h.2.2.2.1, (kp t3 (by decide)).trans h.2.2.2.2⟩

private theorem postNormInv_gen1 {fp hp x q0 : Nat} {m0 : Nat → Nat} {bs : Bytes}
    {s : SpqrMState} {queries : Nat} {regs : Fin numRegs → Nat} {mem : Nat → Nat}
    (hinv : SpqrMInv bs.length s) (hc : SpqrCoreInv w fp hp x bs.length q0 m0 s queries regs mem)
    (hpos : s.pos = bs.length) (hgen1 : mem hp = 1) :
    PostNormInv fp hp (regs regFp) x q0 m0 bs s queries regs mem := by
  have h95 : mem (hp + 95) = s.slots 95 ∧ SliceChain mem (hp + 256) (regs regFp) (mem (hp + 97)) s.encPtsRev ∧
      SliceChain mem (hp + 256) (regs regFp) (mem (hp + 98)) s.encPolysRev := by
    rcases (show s.slots 95 = 1 ∨ s.slots 95 = 0 by have := hinv.v1_flags.2.1; pm_omega) with h1 | h0
    · obtain ⟨h, c1, c2⟩ := hc.v1_rel.enc_on h1; exact ⟨by rw [h, hgen1, h1], c1, c2⟩
    · obtain ⟨h, c1, c2⟩ := (hc.v1_rel.enc_off h0).2 hgen1; obtain ⟨_, z1, z2⟩ := hinv.enc_zero h0
      exact ⟨by rw [h, h0], z1.symm ▸ c1, z2.symm ▸ c2⟩
  have h99 : mem (hp + 99) = s.slots 99 ∧ SliceChain mem (hp + 256) (regs regFp) (mem (hp + 102)) s.decPtsRev := by
    rcases (show s.slots 99 = 1 ∨ s.slots 99 = 0 by have := hinv.v1_flags.2.2.1; pm_omega) with h1 | h0
    · obtain ⟨h, c3⟩ := hc.v1_rel.dec_on h1; exact ⟨by rw [h, hgen1, h1], c3⟩
    · obtain ⟨h, c3⟩ := (hc.v1_rel.dec_off h0).2 hgen1; obtain ⟨_, z3⟩ := hinv.dec_zero h0
      exact ⟨by rw [h, h0], z3.symm ▸ c3⟩
  refine ⟨hc.queries_eq, hc.reg_hp, rfl, hc.hp_dyn_lo, hpos ▸ hc.hp_dyn_hi, hc.mem_low,
    hc.fp_slot, hc.x1_slot, hc.vn_slots, hc.ch_slots, hc.v1_rel.slot80, hc.v1_rel.slot81,
    fun k hk => ?_, h95.1, h99.1, h95.2.1, h95.2.2, h99.2⟩
  have hkr : 82 ≤ k ∧ k ≤ 103 := by unfold isV1ScalarSlot at hk; pm_omega
  have := hc.v1_rel.stamps_le k hkr.1 hkr.2; obtain ⟨heq, hlt⟩ := hc.v1_rel.scalars k hk
  by_cases hst : mem (hp + 49 + k) = mem hp
  · exact heq hst
  · obtain ⟨hs0, hm0⟩ := hlt (by pm_omega); rw [hm0 hgen1, hs0]

private theorem postGenGt1_detTB (o : Nat) (hb : BlockAt p o (postGenGt1 o))
    (fp hp hpDyn x q0 gen : Nat) (m0 : Nat → Nat) (bs : Bytes) (s : SpqrMState)
    (_hw : 64 ≤ w) (hfit : Fits w (hp + 9 * bs.length + 3200)) (hinv : SpqrMInv bs.length s)
    (hpos : s.pos = bs.length) :
    LTB o 53
      (fun c => SpqrCoreInv w fp hp x bs.length q0 m0 s c.queries c.data.regs c.data.mem ∧
        c.data.regs regFp = hpDyn ∧ c.data.mem hp = gen ∧ c.data.regs t1 = gen ∧ c.data.regs t3 = 0)
      (fun _ c' => PostNormInv fp hp hpDyn x q0 m0 bs s c'.queries c'.data.regs c'.data.mem)
      265 (fun _ => hp + 9 * bs.length + 3200) := by
  set B := hp + 9 * bs.length + 3200
  obtain ⟨hb012, hbLp⟩ := spqr_split (oB := o + 39) (la := 39) hb
  obtain ⟨hb01, hbPr⟩ := spqr_split (oB := o + 25) (la := 25) hb012
  obtain ⟨hb95, hb99⟩ := spqr_split (oB := o + 14) (la := 14) hb01
  obtain ⟨hb95Pre, hb95Ite⟩ := spqr_split (oB := o + 3) (la := 3) hb95
  obtain ⟨hb99Pre, hb99Ite⟩ := spqr_split (oB := o + 17) (la := 3) hb99
  obtain ⟨hbLpInit, hbLpW⟩ := spqr_split (oB := o + 43) (la := 4) hbLp
  obtain ⟨hbr, hbLpB, hjmp⟩ := loopParts 8 hbLpW (by rfl)
  obtain ⟨hbBP0, hbBAdv⟩ := spqr_split (oB := o + 49) (la := 5) hbLpB
  obtain ⟨hbBPre, hbBIte⟩ := spqr_split (oB := o + 46) (la := 2) hbBP0
  refine detTAt_intro fun c0 ⟨hc0, hF0, hg0, ht10, ht30⟩ => ?_
  set m_in := c0.data.mem; have hPR0 : PostRegs hp hpDyn gen q0 c0 := ⟨hc0.queries_eq, hc0.reg_hp, hF0, ht10, ht30⟩
  have hStep95 : LDT o 14 c0 (fun c1 => PostRegs hp hpDyn gen q0 c1 ∧ c1.data.mem (hp + 95) = s.slots 95 ∧
      SliceChain c1.data.mem (hp + 256) hpDyn (c1.data.mem (hp + 97)) s.encPtsRev ∧
      SliceChain c1.data.mem (hp + 256) hpDyn (c1.data.mem (hp + 98)) s.encPolysRev ∧
      (∀ a, a ≠ hp + 95 → a ≠ hp + 97 → a ≠ hp + 98 → c1.data.mem a = m_in a)) 12 B := by
    refine detTAt_csym_ns 3 hb95Pre (by csym_run_d postNorm95Pre) (by csym_eval [hc0.reg_hp]; lp_fits hw hfit)
      (by csym_eval [hc0.reg_hp]; pm_omega) (fun cA hqA hrA hmA => ?_)
    have hPRA := postRegs_sym hPR0 hqA hrA
    have ht2A : cA.data.regs t2 = hp + 95 := by csym_reg hrA [hc0.reg_hp]
    have hshA : cA.data.regs rShift = m_in (hp + 95) := by csym_reg hrA [hc0.reg_hp]; rfl
    rcases (show s.slots 95 = 1 ∨ s.slots 95 = 0 by have := hinv.v1_flags.2.1; pm_omega) with hs95 | hs0
    · obtain ⟨h95m, hsc1, hsc2⟩ := hF0 ▸ hc0.v1_rel.enc_on hs95
      refine detTAt_ite_true1 hb95Ite (by simp [condHolds, hshA, hPRA.2.2.2.1, h95m, hg0])
        (fun hbT => ?_) (by pm_omega) (by simp) (by pm_omega)
      rw [postNormSet1_length]
      refine detTAt_csym_end hbT (by csym_run_d postNormSet1)
        (by csym_eval [ht2A]; lp_fits hw hfit) (by csym_eval [ht2A]; pm_omega)
        (fun cB hqB hrB hmB => ?_)
      csym_eval [ht2A] at hmB; rw [hmA] at hmB
      exact ⟨postRegs_sym hPRA hqB hrB, by rw [hmB, Function.update_self, hs95],
        by rw [hmB, Function.update_of_ne (by pm_omega)]; exact SliceChain_upd_out (.inl (by pm_omega)) hsc1,
        by rw [hmB, Function.update_of_ne (by pm_omega)]; exact SliceChain_upd_out (.inl (by pm_omega)) hsc2,
        fun a ha _ _ => by rw [hmB, Function.update_of_ne ha]⟩
    · have h95lt : m_in (hp + 95) < gen := hg0 ▸ (hc0.v1_rel.enc_off hs0).1
      obtain ⟨_, he1, he2⟩ := hinv.enc_zero hs0
      refine detTAt_ite_false hb95Ite (by simp [condHolds, hshA, hPRA.2.2.2.1, ne_of_lt h95lt])
        (fun hbE => ?_) (by simp) (by pm_omega)
      rw [postNorm95Clr_length]
      refine detTAt_csym_end hbE (by csym_run_d postNorm95Clr)
        (by csym_eval [ht2A]; lp_fits hw hfit) (by csym_eval [ht2A]; pm_omega)
        (fun cB hqB hrB hmB => ?_)
      csym_eval [ht2A, hPRA.2.2.2.2] at hmB; rw [hmA] at hmB
      exact ⟨postRegs_sym hPRA hqB hrB,
        by dsimp only [goto]; rw [hmB, hs0]; upd_ne,
        by dsimp only [goto]; rw [he1, hmB]; simp only [SliceChain]; upd_ne,
        by dsimp only [goto]; rw [he2, hmB]; simp only [SliceChain]; upd_ne,
        fun a h1 h2 h3 => by dsimp only [goto]; rw [hmB]; upd_ne; rfl⟩
  refine detTAt_step hStep95 rfl (fun c1 ⟨hPR1, hm95, hsc97, hsc98, hkeep1⟩ => ?_) (by pm_omega) (by pm_omega)
  have hStep99 : LDT (o + 14) 11 c1 (fun c2 => PostRegs hp hpDyn gen q0 c2 ∧ c2.data.mem (hp + 99) = s.slots 99 ∧
      SliceChain c2.data.mem (hp + 256) hpDyn (c2.data.mem (hp + 102)) s.decPtsRev ∧
      (∀ a, a ≠ hp + 99 → a ≠ hp + 102 → c2.data.mem a = c1.data.mem a)) 9 B := by
    refine detTAt_csym_ns 3 hb99Pre (by csym_run_d postNorm99Pre)
      (by csym_eval [hPR1.2.1]; lp_fits hw hfit) (by csym_eval [hPR1.2.1]; pm_omega)
      (fun cA hqA hrA hmA => ?_)
    have hPRA := postRegs_sym hPR1 hqA hrA
    have ht2A : cA.data.regs t2 = hp + 99 := by csym_reg hrA [hPR1.2.1]
    have hshA : cA.data.regs rShift = c1.data.mem (hp + 99) := by csym_reg hrA [hPR1.2.1]
    rcases (show s.slots 99 = 1 ∨ s.slots 99 = 0 by have := hinv.v1_flags.2.2.1; pm_omega) with hs99 | hs0
    · obtain ⟨h99m, hsc3⟩ := hF0 ▸ hc0.v1_rel.dec_on hs99
      have h99c1 : c1.data.mem (hp + 99) = gen :=
        (hkeep1 _ (by pm_omega) (by pm_omega) (by pm_omega)).trans (hg0 ▸ h99m)
      have hsc3' : SliceChain c1.data.mem (hp + 256) hpDyn (c1.data.mem (hp + 102)) s.decPtsRev := by
        rw [hkeep1 _ (by pm_omega) (by pm_omega) (by pm_omega)]
        exact SliceChain_of_agree (fun z _ _ => hkeep1 z (by pm_omega) (by pm_omega) (by pm_omega)) hsc3
      refine detTAt_ite_true1 hb99Ite (by simp [condHolds, hshA, hPRA.2.2.2.1, h99c1])
        (fun hbT => ?_) (by pm_omega) (by simp) (by pm_omega)
      rw [postNormSet1_length]
      refine detTAt_csym_end hbT (by csym_run_d postNormSet1)
        (by csym_eval [ht2A]; lp_fits hw hfit) (by csym_eval [ht2A]; pm_omega)
        (fun cB hqB hrB hmB => ?_)
      csym_eval [ht2A] at hmB; rw [hmA] at hmB
      exact ⟨postRegs_sym hPRA hqB hrB, by rw [hmB, Function.update_self, hs99],
        by rw [hmB, Function.update_of_ne (by pm_omega)]; exact SliceChain_upd_out (.inl (by pm_omega)) hsc3',
        fun a ha _ => by rw [hmB, Function.update_of_ne ha]⟩
    · have h99lt : c1.data.mem (hp + 99) < gen := by
        rw [hkeep1 _ (by pm_omega) (by pm_omega) (by pm_omega)]; exact hg0 ▸ (hc0.v1_rel.dec_off hs0).1
      obtain ⟨_, hd1⟩ := hinv.dec_zero hs0
      refine detTAt_ite_false hb99Ite (by simp [condHolds, hshA, hPRA.2.2.2.1, ne_of_lt h99lt])
        (fun hbE => ?_) (by simp) (by pm_omega)
      rw [postNorm99Clr_length]
      refine detTAt_csym_end hbE (by csym_run_d postNorm99Clr)
        (by csym_eval [ht2A]; lp_fits hw hfit) (by csym_eval [ht2A]; pm_omega)
        (fun cB hqB hrB hmB => ?_)
      csym_eval [ht2A, hPRA.2.2.2.2] at hmB; rw [hmA] at hmB
      exact ⟨postRegs_sym hPRA hqB hrB,
        by dsimp only [goto]; rw [hmB, hs0]; upd_ne,
        by dsimp only [goto]; rw [hd1, hmB]; simp only [SliceChain]; upd_ne,
        fun a h1 h2 => by dsimp only [goto]; rw [hmB]; upd_ne⟩
  refine detTAt_step hStep99 rfl (fun c2 ⟨hPR2, hm99, hsc102, hkeep2⟩ => ?_) (by pm_omega) (by pm_omega)
  refine detTAt_csym 14 hbPr (by csym_run_d postProtect) (by csym_eval [hPR2.2.1]; lp_fits hw hfit)
    (by csym_eval [hPR2.2.1]; pm_omega) (fun c3 hq3 hr3 hm3 => ?_)
  csym_eval [hPR2.2.1, hPR2.2.2.2.1] at hm3
  have hPR3 := postRegs_sym hPR2 hq3 hr3; set m_p := c3.data.mem
  refine detTAt_csym_ns 4 hbLpInit (by csym_run_d postLoop82Init) (by csym_eval [hPR3.2.1]; lp_fits hw hfit)
    (by exact True.intro) (fun c4 hq4 hr4 hm4 => ?_)
  let LoopMem (cur : Nat) (m : Nat → Nat) : Prop :=
    (∀ j, 82 ≤ j → j < cur → m (hp + j) = if m_p (hp + 49 + j) = gen then m_p (hp + j) else 0) ∧
    (∀ j, cur ≤ j → j ≤ 103 → m (hp + j) = m_p (hp + j)) ∧ (∀ a, (a < hp + 82 ∨ hp + 103 < a) → m a = m_p a)
  let LoopPost (c' : RAMCfg numRegs) : Prop :=
    c'.queries = q0 ∧ c'.data.regs regHp = hp ∧ c'.data.regs regFp = hpDyn ∧
    (∀ j, 82 ≤ j → j ≤ 103 → c'.data.mem (hp + j) = if m_p (hp + 49 + j) = gen then m_p (hp + j) else 0) ∧
    (∀ a, (a < hp + 82 ∨ hp + 103 < a) → c'.data.mem a = m_p a)
  have hLoop : ∀ k, k ≤ 22 → ∀ c, PostRegs hp hpDyn gen q0 c →
      c.data.regs rPtr = hp + (82 + (22 - k)) → c.data.regs rRem = k → c.data.regs rBuf = 49 →
      LoopMem (82 + (22 - k)) c.data.mem → LDT (o + 43) 10 c LoopPost (10 * k + 1) B := by
    intro k; induction k with
    | zero =>
      intro _ c hPR _ hrR _ ⟨hd1, _, hd3⟩
      exact detTAt_loop_done hbr (by simp [condHolds, hrR, hPR.2.2.2.2]) ⟨hPR.1, hPR.2.1, hPR.2.2.1, fun j h1 h2 => hd1 j h1 (by pm_omega), hd3⟩ rfl (by pm_omega)
    | succ k ih =>
      intro hk c hPR hrP hrR hrB ⟨hd1, hd2, hd3⟩; set cur := 82 + (22 - (k + 1))
      refine detTAt_loop_step (tB := 8) hbr hjmp (by simp [condHolds, hrR, hPR.2.2.2.2]) ?_ rfl (by pm_omega)
      refine detTAt_csym_ns 2 hbBPre (by csym_run_d postLoop82Pre) (by csym_eval [hrP, hrB]; lp_fits hw hfit)
        (by csym_eval [hrP, hrB]; pm_omega) (fun cA hqA hrA hmA => ?_)
      have hPRA := postRegs_sym hPR hqA hrA; have hrPA := (csym_reg_keep hrA rPtr).trans hrP
      have hrRA := (csym_reg_keep hrA rRem).trans hrR; have hrBA := (csym_reg_keep hrA rBuf).trans hrB
      have hshA : cA.data.regs rShift = m_p (hp + 49 + cur) := by
        csym_reg hrA [hrP, hrB]; rw [show hp + cur + 49 = hp + 49 + cur by pm_omega]; exact hd3 _ (.inr (by pm_omega))
      have hMid (cB : RAMCfg numRegs) (hRB : PostRegs hp hpDyn gen q0 cB) (hrPB : cB.data.regs rPtr = hp + cur)
          (hrRB : cB.data.regs rRem = k + 1) (hrBB : cB.data.regs rBuf = 49) (hM : LoopMem (cur + 1) cB.data.mem) :
          LDT (o + 49) 3 cB (fun c1 => LDT (o + 43) 10 (goto c1 (o + 43)) LoopPost (10 * k + 1) B) 3 B :=
        detTAt_csym_ns_end hbBAdv (by csym_run_d postLoop82Adv) (by csym_eval [hrPB, hrRB]; lp_fits hw hfit) (by exact True.intro)
          (fun _ hqC hrC hmC => ih (by pm_omega) _ (postRegs_sym hRB hqC hrC) (by csym_reg hrC [hrPB, cur]; pm_omega)
            (by csym_reg hrC [hrRB]; pm_omega) ((csym_reg_keep hrC rBuf).trans hrBB)
            ⟨fun j h1 h2 => hmC.symm ▸ hM.1 j h1 (by pm_omega), fun j h1 h2 => hmC.symm ▸ hM.2.1 j (by pm_omega) h2,
             fun a ha => hmC.symm ▸ hM.2.2 a ha⟩)
      by_cases hst : m_p (hp + 49 + cur) = gen
      · exact detTAt_ite_true_nil_seq (lIte := 3) hbBIte (by simp [condHolds, hshA, hPRA.2.2.2.1, hst])
          (detTAt_reidx (hMid _ hPRA hrPA hrRA hrBA
            ⟨fun j h1 h2 =>
              if h : j < cur then hmA.symm ▸ hd1 j h1 h
              else by
                obtain rfl : j = cur := by pm_omega
                simp only [hst, ↓reduceIte]
                exact hmA.symm ▸ hd2 cur (by pm_omega) (by pm_omega),
             fun j h1 h2 => hmA.symm ▸ hd2 j (by pm_omega) h2,
             fun a ha => hmA.symm ▸ hd3 a ha⟩) (by simp) (by pm_omega) (by pm_omega))
          (by pm_omega) (by simp) (by simp) (by pm_omega)
      · refine detTAt_ite_false_seq (lIte := 3) (tE := 1) hbBIte (by simp [condHolds, hshA, hPRA.2.2.2.1, hst])
          (fun hbE => ?_) (by pm_omega) (by simp) (by pm_omega) (by pm_omega)
        change LDT _ 1 _ _ _ _
        refine detTAt_csym_end hbE (by csym_run_d postLoop82Clr) (by exact True.intro)
          (by csym_eval [hrPA]; pm_omega) (fun cB hqB hrB hmB => ?_)
        csym_eval [hrPA, hPRA.2.2.2.2] at hmB; rw [hmA] at hmB
        exact detTAt_reidx (hMid _ (postRegs_sym hPRA hqB hrB) ((csym_reg_keep hrB rPtr).trans hrPA)
          ((csym_reg_keep hrB rRem).trans hrRA) ((csym_reg_keep hrB rBuf).trans hrBA)
          ⟨fun j h1 h2 => by
             dsimp only [goto]; rw [hmB]
             by_cases h : j < cur
             · rw [Function.update_of_ne (by pm_omega)]; exact hd1 j h1 h
             · obtain rfl : j = cur := by pm_omega
               rw [Function.update_self, ite_eq_right hst],
           fun j h1 h2 => by
             dsimp only [goto]; rw [hmB, Function.update_of_ne (by pm_omega)]; exact hd2 j (by pm_omega) h2,
           fun a ha => by
             dsimp only [goto]; rw [hmB, Function.update_of_ne (by pm_omega)]; exact hd3 a ha⟩)
          (by simp) (by pm_omega) (by pm_omega)
  refine detTAt_step_end (hLoop 22 le_rfl c4 (postRegs_sym hPR3 hq4 hr4)
      (by csym_reg hr4 [hPR3.2.1]) (by csym_reg hr4 []) (by csym_reg hr4 [])
      ⟨fun _ h1 h2 => by pm_omega, fun j _ _ => congrFun hm4 (hp + j), fun a _ => congrFun hm4 a⟩) rfl
    (fun c' ⟨hq, hH, hF, h82, hout⟩ => by
      have hmp_low : ∀ z, z < hp + 144 ∨ hp + 151 < z → m_p z = c2.data.mem z := fun _ _ => by rw [hm3]; simp (discharger := pm_omega) only [Function.update_of_ne]
      have hag_hi := fun z hz _ => (hout z (.inr (by pm_omega))).trans (hmp_low z (.inr (by pm_omega)))
      have hprot : ∀ k, k ∈ [95, 97, 98, 99, 102] → c'.data.mem (hp + k) = c2.data.mem (hp + k) := fun k hk => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl <;>
          (rw [h82 _ (by decide) (by decide), ite_eq_left (by rw [hm3]; simp (discharger := pm_omega) only [Function.update_of_ne, Function.update_self]), hmp_low _ (.inl (by pm_omega))])
      have hnon82 : ∀ z, z < hp + 82 ∨ (hp + 103 < z ∧ z < hp + 144) → c'.data.mem z = m_in z := fun z hz =>
        (hout z (by pm_omega)).trans ((hmp_low z (by pm_omega)).trans ((hkeep2 z (by pm_omega) (by pm_omega)).trans (hkeep1 z (by pm_omega) (by pm_omega) (by pm_omega))))
      have hag2 : ∀ z, hp + 256 ≤ z → z < hpDyn → c2.data.mem z = c1.data.mem z := fun z _ _ => hkeep2 z (by pm_omega) (by pm_omega)
      refine ⟨hq, hH, hF, hF0 ▸ hc0.hp_dyn_lo, hpos ▸ hF0 ▸ hc0.hp_dyn_hi,
        fun a ha => (hnon82 a (.inl (by pm_omega))).trans (hc0.mem_low a ha),
        (hnon82 (hp + 115) (.inr ⟨by pm_omega, by pm_omega⟩)).trans hc0.fp_slot,
        (hnon82 (hp + 117) (.inr ⟨by pm_omega, by pm_omega⟩)).trans hc0.x1_slot,
        fun k h1 h2 => (hnon82 (hp + k) (.inl (by pm_omega))).trans (hc0.vn_slots k h1 h2),
        fun k h1 h2 => (hnon82 (hp + k) (.inl (by pm_omega))).trans (hc0.ch_slots k h1 h2),
        (hnon82 (hp + 80) (.inl (by pm_omega))).trans hc0.v1_rel.slot80,
        (hnon82 (hp + 81) (.inl (by pm_omega))).trans hc0.v1_rel.slot81, fun k hk => ?_,
        by rw [hprot 95 (by decide), hkeep2 (hp + 95) (by pm_omega) (by pm_omega), hm95],
        by rw [hprot 99 (by decide), hm99],
        by rw [hprot 97 (by decide), hkeep2 (hp + 97) (by pm_omega) (by pm_omega)]; exact SliceChain_of_agree (fun a _ _ => hag_hi a (by pm_omega) (by pm_omega)) (SliceChain_of_agree hag2 hsc97),
        by rw [hprot 98 (by decide), hkeep2 (hp + 98) (by pm_omega) (by pm_omega)]; exact SliceChain_of_agree (fun a _ _ => hag_hi a (by pm_omega) (by pm_omega)) (SliceChain_of_agree hag2 hsc98),
        by rw [hprot 102 (by decide)]; exact SliceChain_of_agree (fun a _ _ => hag_hi a (by pm_omega) (by pm_omega)) hsc102⟩
      have hr : 82 ≤ k ∧ k ≤ 103 ∧ k ≠ 95 ∧ k ≠ 97 ∧ k ≠ 98 ∧ k ≠ 99 ∧ k ≠ 102 := by unfold isV1ScalarSlot at hk; pm_omega
      have hst_m : m_p (hp + 49 + k) = m_in (hp + 49 + k) := by
        rw [hm3]; simp (discharger := pm_omega) only [Function.update_of_ne]
        exact (hkeep2 _ (by pm_omega) (by pm_omega)).trans (hkeep1 _ (by pm_omega) (by pm_omega) (by pm_omega))
      rw [h82 k hr.1 hr.2.1, hst_m, hmp_low (hp + k) (.inl (by pm_omega)), hkeep2 _ (by pm_omega) (by pm_omega), hkeep1 _ (by pm_omega) (by pm_omega) (by pm_omega)]
      have := hg0 ▸ hc0.v1_rel.stamps_le k hr.1 hr.2.1; obtain ⟨heq, hlt⟩ := hc0.v1_rel.scalars k hk
      by_cases hst : m_in (hp + 49 + k) = gen
      · rw [ite_eq_left hst]; exact heq (hg0.symm ▸ hst)
      · rw [ite_eq_right hst]; exact (hlt (by pm_omega)).1.symm) (by pm_omega)

private theorem spqrPostCheck_detTB (o : Nat) (hb : BlockAt p o (spqrPostCheck o))
    (fp hp x q0 : Nat) (m0 : Nat → Nat) (bs : Bytes) (s : SpqrMState)
    (hs_eq : s = spqrMRunAux bs bs.length (6 * bs.length) (spqrMInit bs.length))
    (hinv : SpqrMInv bs.length s) (hpos : s.pos = bs.length) (hd0 : s.msgDepth = 0)
    (hw : 64 ≤ w) (hfit : Fits w (hp + 9 * bs.length + 3200)) :
    LTB o 96 (fun c => SpqrCoreOrErr w fp hp x bs.length q0 m0 s c.queries c.data.regs c.data.mem)
      (fun _ c' => c'.data.regs rHpBase = hp ∧ SpqrParseMPost fp hp x q0 m0 bs c')
      305 (fun _ => hp + 9 * bs.length + 3200) := by
  set B := hp + 9 * bs.length + 3200; obtain ⟨hbChk, hbTopIte⟩ := spqr_split (oB := o + 18) (la := 18) hb
  have runErr {c : RAMCfg numRegs} (hbE : BlockAt p (o + 19) postErr) (hnone : spqrMDecode bs = none)
      (hq : c.queries = q0) (hH : c.data.regs regHp = hp) (hlo : hp + 256 ≤ c.data.regs regFp)
      (hhi : c.data.regs regFp ≤ hp + 256 + 3 * bs.length) (hmem : ∀ a, a < hp → c.data.mem a = m0 a)
      (h115 : c.data.mem (hp + 115) = fp) : LDT (o + 19) 7 c (fun c' => c'.data.regs rHpBase = hp ∧ SpqrParseMPost fp hp x q0 m0 bs c') 7 B :=
    detTAt_csym_ns_end hbE (by csym_run_d postErr) (by csym_eval [hH]; lp_fits hw hfit) (by csym_eval [hH]; pm_omega)
      (fun c' hq' hr' hm' => by
        have hhp' : c'.data.regs regHp = c.data.regs regFp := by csym_reg hr' []
        refine ⟨by csym_reg hr' [hH], hq'.trans hq, by csym_reg hr' [hH, h115], by rw [hm']; exact hmem,
          by rw [hhp']; exact hlo, by rw [hhp']; exact hhi, by rw [hnone]; csym_reg hr' []⟩)
  refine detTAt_intro fun c0 hce => ?_; have hs_sym := hs_eq.symm; clear hs_eq
  by_cases herr : s.err = 0
  · have hc : SpqrCoreInv w fp hp x bs.length q0 m0 s c0.queries c0.data.regs c0.data.mem := by simpa [SpqrCoreOrErr, herr] using hce
    set auxBase := hp + 400 + 3 * bs.length
    have hshift_le : s.shift ≤ 63 := by obtain ⟨_, _, hsh, _⟩ := hinv.shift_ok; pm_omega
    have hmt_le := encMT_le_bound (auxBase := auxBase) hinv (by pm_omega); have hgd_le : s.grpDepth ≤ 100 := by have := hinv.depth_le; pm_omega
    have h112 := hc.err_slot.trans herr; have hE : c0.data.regs rEnd = hp + 104 := by rw [hc.reg_end, hd0]
    have hP := hc.reg_pos.trans hpos
    have hf0 : Fits w (0 ||| s.shift) := Nat.or_lt_two_pow (fits_64 hw (by decide)) (fits_64 hw (by pm_omega))
    have hf1 : Fits w ((0 ||| s.shift) ||| encMT auxBase s) := Nat.or_lt_two_pow hf0 (fits_mono hfit (by dsimp only [auxBase] at hmt_le ⊢; pm_omega))
    have hf2 : Fits w (((0 ||| s.shift) ||| encMT auxBase s) ||| (254 - encCtx auxBase s)) := Nat.or_lt_two_pow hf1 (fits_64 hw (by pm_omega))
    refine detTAt_csym_ns 18 hbChk (by csym_run_d postChk)
      (by csym_eval [hc.reg_hp, h112, hc.reg_shift, hc.reg_mode, hc.reg_acc, hE, hP, hc.top_slot, Nat.xor_self, Nat.or_zero]; lp_fits hw hfit)
      (by csym_eval [hc.reg_hp]; pm_omega) (fun c1 hq1 hr1 hm1 => ?_)
    set chkVal : Nat := (((0 ||| s.shift) ||| encMT auxBase s) ||| (254 - encCtx auxBase s))
    have ht1 : c1.data.regs t1 = chkVal := by csym_reg hr1 [hc.reg_hp, h112, hc.reg_shift, hc.reg_mode, hc.reg_acc, hE, hP, hc.top_slot, Nat.xor_self, Nat.or_zero]; rfl
    have ht3 : c1.data.regs t3 = 0 := by csym_reg hr1 []
    have hchk_iff : chkVal = 0 ↔ s.shift = 0 ∧ s.mode = 0 ∧ s.grpDepth = 0 := by
      dsimp only [chkVal]; simp only [Nat.zero_or, Nat.or_eq_zero_iff, encMT_eq_zero_iff hinv.mt_ok.1]
      have : 254 - encCtx auxBase s = 0 ↔ s.grpDepth = 0 := by unfold encCtx; dsimp only [auxBase]; split_ifs <;> constructor <;> intro <;> pm_omega
      rw [this]; tauto
    have hc1 := spqrCore_sym_ns hc hq1 hr1 hm1
    by_cases hvalid : chkVal = 0
    · obtain ⟨hs0, hm0, hgd0⟩ := hchk_iff.mp hvalid
      have hsome : spqrMDecode bs = some (slotsToFlat s.slots s.encPtsRev s.encPolysRev s.decPtsRev) := by
        unfold spqrMDecode; rw [hs_sym, ite_eq_left ⟨herr, hs0, hm0, hgd0, hd0, hpos⟩]
      refine detTAt_ite_true1 hbTopIte (by simp [condHolds, ht1, ht3, hvalid]) (fun hbOk => ?_) (by pm_omega) (by simp) (by pm_omega)
      change LDT (o + 27) 69 (goto c1 (o + 27)) _ _ _
      obtain ⟨hbOk01, hbFinOk⟩ := spqr_split (oB := o + 85) (la := 58) (show BlockAt p (o + 27) (postOkBody (o + 27)) from by simpa only [show postErr.length = 7 from rfl] using hbOk)
      obtain ⟨hbOkPre, hbGenIte⟩ := spqr_split (oB := o + 30) (la := 3) hbOk01
      set hpDyn := c1.data.regs regFp; set gen := c1.data.mem hp
      refine detTAt_csym_ns 3 hbOkPre (by csym_run_d postOkPre) (by csym_eval []; lp_fits hw hfit) (by csym_eval [hc1.reg_hp]; pm_omega) (fun c2 hq2 hr2 hm2 => ?_)
      have hF2 : c2.data.regs regFp = hpDyn := csym_reg_keep hr2 regFp; have hg2 : c2.data.mem hp = gen := congrFun hm2 hp
      have ht1_2 : c2.data.regs t1 = gen := by csym_reg hr2 [hc1.reg_hp]; rfl
      have ht2_2 : c2.data.regs t2 = 1 := by csym_reg hr2 []
      have ht3_2 : c2.data.regs t3 = 0 := by csym_reg hr2 []
      have hc2 := spqrCore_sym_ns hc1 hq2 hr2 hm2
      have hAfterGen (c3 : RAMCfg numRegs) (hN : PostNormInv fp hp hpDyn x q0 m0 bs s c3.queries c3.data.regs c3.data.mem) :
          LDT (o + 85) 11 c3 (fun c' => c'.data.regs rHpBase = hp ∧ SpqrParseMPost fp hp x q0 m0 bs c') 11 B := by
        obtain ⟨hq, hH, hF, hlo, hhi, hmem, h115, h117, hvn, hch, h80, h81, hscal, h95, h99, hsc97, hsc98, hsc102⟩ := hN
        refine detTAt_csym_end hbFinOk (by csym_run_d postFinOk) (by csym_eval [hH]; lp_fits hw hfit) (by csym_eval [hH]; pm_omega) (fun c' hq' hr' hm' => ?_)
        csym_eval [hH, h117] at hm'
        have hu : ∀ k, 1 ≤ k → c'.data.mem (hp + k) = c3.data.mem (hp + k) := fun _ _ => by rw [hm', Function.update_of_ne (by pm_omega)]
        have hhp' : c'.data.regs regHp = hpDyn := by csym_reg hr' [hF]
        refine ⟨by csym_reg hr' [hH], hq'.trans hq, by csym_reg hr' [hH, h115],
          fun a ha => by rw [hm', Function.update_of_ne (by pm_omega)]; exact hmem a ha,
          by rw [hhp']; exact hlo, by rw [hhp']; exact hhi, ?_⟩
        rw [hsome]
        exact ⟨by csym_reg hr' [], by rw [hm', Function.update_self], s.encPtsRev, s.encPolysRev, s.decPtsRev,
          slotsToFlat_ext (fun k h1 h2 => (hu k h1).trans (hvn k h1 h2)) (fun k h1 h2 => (hu k (by pm_omega)).trans (hch k h1 h2))
            ((hu 80 (by decide)).trans h80) ((hu 81 (by decide)).trans h81)
            (fun k hk => (hu k (by unfold isV1ScalarSlot at hk; pm_omega)).trans (hscal k hk))
            ((hu 95 (by decide)).trans h95) ((hu 99 (by decide)).trans h99),
          by rw [hhp', hu 97 (by decide), hm']; exact SliceChain_upd_out (.inl (by pm_omega)) hsc97,
          by rw [hhp', hu 98 (by decide), hm']; exact SliceChain_upd_out (.inl (by pm_omega)) hsc98,
          by rw [hhp', hu 102 (by decide), hm']; exact SliceChain_upd_out (.inl (by pm_omega)) hsc102⟩
      by_cases hgt1 : 1 < gen
      · exact detTAt_ite_true_seq (lIte := 55) (tT := 265) hbGenIte (by simp [condHolds, ht1_2, ht2_2, hgt1])
          (fun hbT => detTAt_step_detTB_end (postGenGt1_detTB (spec := spec) (M := M) (o + 32)
            (by simpa [Nat.add_assoc] using hbT) fp hp hpDyn x q0 gen m0 bs s hw hfit hinv hpos)
            ⟨hc2, hF2, hg2, ht1_2, ht3_2⟩ le_rfl (fun c3 hN3 => detTAt_reidx (hAfterGen c3 hN3) (by pm_omega) (by pm_omega) (by pm_omega))
            (by simp) (by rw [postGenGt1_length]) (by pm_omega)) (by pm_omega) (by simp only [postGenGt1_length, List.length_nil]) (by pm_omega) (by pm_omega)
      · have hgen1 : c2.data.mem hp = 1 := by have := hc2.v1_rel.gen_pos.1; rw [hg2] at this ⊢; pm_omega
        exact detTAt_ite_false_nil_seq (lIte := 55) hbGenIte (by simp [condHolds, ht1_2, ht2_2, hgt1])
          (detTAt_reidx (hAfterGen _ (hF2 ▸ postNormInv_gen1 hinv hc2 hpos hgen1)) (by pm_omega) (by pm_omega) (by pm_omega))
          (by pm_omega) (by rw [postGenGt1_length]) (by pm_omega) (by pm_omega)
    · have hnone : spqrMDecode bs = none := by unfold spqrMDecode; rw [hs_sym, ite_eq_right]; rintro ⟨_, hs0, hm0, hgd0, _, _⟩; exact hvalid (hchk_iff.mpr ⟨hs0, hm0, hgd0⟩)
      exact detTAt_ite_false hbTopIte (by simp [condHolds, ht1, ht3, hvalid])
        (fun hbE => detTAt_reidx (runErr (by simpa using hbE) hnone hc1.queries_eq hc1.reg_hp hc1.hp_dyn_lo (hpos ▸ hc1.hp_dyn_hi) hc1.mem_low hc1.fp_slot)
          (by pm_omega) (by simp) (by pm_omega)) (by simp) (by pm_omega)
  · have he := spqrErrInv_of_err hinv herr hce
    have hnone : spqrMDecode bs = none := by unfold spqrMDecode; rw [hs_sym, ite_eq_right]; rintro ⟨he0, _⟩; exact herr he0
    have hf2 : Fits w (1 ||| (254 - c0.data.regs rAcc)) := Nat.or_lt_two_pow (fits_64 hw (by decide)) (fits_64 hw (by pm_omega))
    refine detTAt_csym_ns 18 hbChk (by csym_run_d postChk)
      (by csym_eval [he.reg_hp, he.err_slot, he.reg_shift, he.reg_mode, he.reg_end, he.reg_pos, he.top_slot, Nat.xor_self, Nat.or_zero]; lp_fits hw hfit)
      (by csym_eval [he.reg_hp]; pm_omega) (fun c1 hq1 hr1 hm1 => ?_)
    have ht1 : c1.data.regs t1 = 1 ||| (254 - c0.data.regs rAcc) := by csym_reg hr1 [he.reg_hp, he.err_slot, he.reg_shift, he.reg_mode, he.reg_end, he.reg_pos, he.top_slot, Nat.xor_self, Nat.or_zero]
    have ht1_pos : 0 < c1.data.regs t1 := by rw [ht1]; exact or_pos_left (by decide)
    have ht3 : c1.data.regs t3 = 0 := by csym_reg hr1 []
    exact detTAt_ite_false hbTopIte (by simp [condHolds, ht3, ne_of_gt ht1_pos])
      (fun hbE => detTAt_reidx (runErr (by simpa using hbE) hnone (hq1.trans he.queries_eq)
        ((csym_reg_keep hr1 regHp).trans he.reg_hp) ((csym_reg_keep hr1 regFp).symm ▸ he.hp_dyn_lo)
        ((csym_reg_keep hr1 regFp).symm ▸ he.hp_dyn_hi) (hm1.symm ▸ he.mem_low) (hm1.symm ▸ he.fp_slot)) (by pm_omega) (by simp) (by pm_omega)) (by simp) (by pm_omega)

end PostCheck

/-! ## 1. Exact shared body step bound and potential function -/

/-- Exact Word-RAM step bound of one iteration of `spqrLoopBody` on parser state `s`. -/
private def spqrBodyStepBound (w : Nat) (bs : Bytes) (s : SpqrMState) : Nat :=
  let b := (bs.getD s.pos 0#8).toNat
  let p1 := s.pos + 1
  let rb := if 9 < w - (9 * s.pos) % w then 10 else 20
  if 128 ≤ b then
    rb + 1 + (if s.shift = 63 then 18 else 15) +
      popTailStepBound bs bs.length (spqrMStep bs bs.length s)
  else if s.shift = 63 ∧ 1 < b then
    rb + 61
  else
    let mergeSteps := if s.shift = 0 then 1 else if s.shift = 63 then 15 else 11
    let val := s.acc ||| (b <<< s.shift)
    if s.mode = 0 then
      let s1 := spqrFinishKey bs.length p1 val s
      let b2 := (bs.getD p1 0#8).toNat
      if s1.err = 0 ∧ s1.mode ≠ 0 ∧ p1 < s1.curEnd ∧ b2 < 128 then
        rb + 5 + mergeSteps + keyDispStepBound w bs val s + valDispStepBound b2 s1 +
          popTailStepBound bs bs.length (spqrValRamOut bs.length (p1 + 1) b2 s1)
      else
        let sMid := if s1.err = 0 ∧ s1.mode ≠ 0 ∧ p1 < s1.curEnd then
                      spqrMStep bs bs.length s1
                    else s1
        rb + 6 + mergeSteps + keyDispStepBound w bs val s +
          popTailStepBound bs bs.length sMid
    else
      rb + 6 + mergeSteps + valDispStepBound val s +
        popTailStepBound bs bs.length (spqrValRamOut bs.length p1 val s)

private def varintPot (mode shift : Nat) : Nat :=
  if shift = 0 then 0
  else if mode = 0 then (if shift = 63 then 23 else 19)
  else if mode ≤ 2 then (if shift = 63 then 29 else 25)
  else (if shift = 63 then 52 else 48)

private def spqrPot (w topEnd : Nat) (s : SpqrMState) : Nat :=
  48 * (topEnd - s.pos) + 10 * ((9 * topEnd) / w - (9 * s.pos) / w) +
  varintPot s.mode s.shift + 16 * s.msgStk.length + 8 * (100 - s.grpDepth) +
  16 * (4 - s.slots 19) + 24 * (if s.pos < topEnd then 1 else 0) +
  200 * (1 - s.err) + spqrStateListCost s

private theorem spqrPot_init_le {w : Nat} (hw : 64 ≤ w) (n : Nat) :
    spqrPot w n (spqrMInit n) ≤ 50 * n + 1139 := by
  unfold spqrPot varintPot spqrStateListCost spqrMInit
  simp only [List.length_nil, List.map_nil, List.sum_nil, Nat.sub_zero, Nat.mul_zero, Nat.zero_div, ↓reduceIte]
  have := Nat.div_le_div_left (a := 9 * n) hw (by decide); have := Nat.mul_div_le (9 * n) 64
  split_ifs <;> pm_omega

private theorem ite_apply {P : Prop} [Decidable P] {α : Type} (Q : α → Prop) {a b : α}
    (ha : Q a) (hb : Q b) : Q (if P then a else b) := by split <;> assumption

private theorem spqrPot_fail_drop {w topEnd : Nat} {s s0 : SpqrMState}
    (herr : s.err = 0) (hpos : s.pos < topEnd) (hgd : s.grpDepth ≤ s0.grpDepth + 1)
    (h19 : s.slots 19 ≤ s0.slots 19) (hlc : spqrStateListCost s0 ≤ spqrStateListCost s) :
    spqrPot w topEnd (spqrMFail topEnd s0) + 216 + 48 * (topEnd - s.pos) +
      10 * ((9 * topEnd) / w - (9 * s.pos) / w) + varintPot s.mode s.shift + 16 * s.msgStk.length ≤
    spqrPot w topEnd s := by
  have hlc_f : spqrStateListCost (spqrMFail topEnd s0) = spqrStateListCost s0 := rfl
  unfold spqrPot; rw [hlc_f]; unfold spqrMFail
  simp only [varintPot, List.length_nil, Nat.sub_self, Nat.mul_zero, lt_self_iff_false, hpos, herr, ↓reduceIte]; pm_omega

private theorem spqrPopAll_fail (bs : Bytes) (topEnd k : Nat) (s0 : SpqrMState) :
    spqrPopAll bs topEnd k (spqrMFail topEnd s0) = spqrMFail topEnd s0 := by
  cases k <;> simp [spqrPopAll, spqrMFail]

private theorem spqrMacroStep_of_fail (bs : Bytes) {s s0 : SpqrMState}
    (hs1 : spqrMStep bs bs.length s = spqrMFail bs.length s0) :
    spqrMacroStep bs bs.length s = spqrMFail bs.length s0 := by
  unfold spqrMacroStep; dsimp only; rw [hs1, ite_eq_right (by simp [spqrMFail])]; exact spqrPopAll_fail bs bs.length 4 s0

private theorem sh_lk_le {shift val : Nat} (hlk : shift = 0 → val < 126) :
    (if shift = 0 then 1 else if shift = 63 then 15 else 11) + (if val < 126 then 0 else 12) ≤
      (if shift = 0 then 0 else if shift = 63 then 23 else 19) + 4 := by
  by_cases h0 : shift = 0
  · simp only [h0, hlk h0, ↓reduceIte]; decide
  · simp only [h0, ↓reduceIte]; split_ifs <;> decide

/-! ## 2. Submessage pop-tail potential bound (`popTail_pot_le`) -/

private theorem spqrMStep_pop_eq (bs : Bytes) {topEnd : Nat} {s : SpqrMState}
    (hinv : SpqrMInv topEnd s) (hnlt : ¬ s.pos < s.curEnd) (hmd : 0 < s.msgDepth)
    (hok : s.shift = 0 ∧ s.mode = 0 ∧ s.grpDepth = 0) :
    ∃ pCtx pEnd rest, s.msgStk = (pCtx, pEnd) :: rest ∧
      spqrMStep bs topEnd s = { s with ctx := pCtx, curEnd := if pEnd ≤ topEnd then pEnd else topEnd,
                                       msgDepth := s.msgDepth - 1, msgStk := rest } := by
  have hlen := validMsgTiers_len hinv.tiers_ok
  rcases hstk : s.msgStk with _ | ⟨⟨pCtx, pEnd⟩, rest⟩
  · rw [hstk] at hlen; simp at hlen; pm_omega
  exact ⟨pCtx, pEnd, rest, rfl, by unfold spqrMStep; rw [ite_eq_right hnlt, ite_eq_left hok, hstk]; rfl⟩

private theorem spqrPopAll_keep (bs : Bytes) {topEnd : Nat} :
    ∀ (k : Nat) {s : SpqrMState}, SpqrMInv topEnd s → s.err = 0 →
      (s.pos < s.curEnd ∨ s.msgDepth = 0 ∨ (s.shift = 0 ∧ s.mode = 0 ∧ s.grpDepth = 0)) →
      let sOut := spqrPopAll bs topEnd k s
      sOut.err = 0 ∧ sOut.pos = s.pos ∧ sOut.mode = s.mode ∧ sOut.shift = s.shift ∧
        sOut.grpDepth = s.grpDepth ∧ sOut.slots = s.slots ∧ spqrStateListCost sOut = spqrStateListCost s
  | 0, _, _, herr, _ => ⟨herr, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | k + 1, s, hinv, herr, hcond => by
    dsimp only [spqrPopAll]; by_cases hp : ¬ s.pos < s.curEnd ∧ 0 < s.msgDepth
    · rw [ite_eq_left hp]
      have hok : s.shift = 0 ∧ s.mode = 0 ∧ s.grpDepth = 0 := by rcases hcond with h | h | h; exact absurd h hp.1; pm_omega; exact h
      obtain ⟨_, _, _, _, hs1⟩ := spqrMStep_pop_eq bs hinv hp.1 hp.2 hok
      obtain ⟨he, hpo, hmo, hsh, hgd, hsl, hlc⟩ :=
        spqrPopAll_keep bs k (spqrMStep_preserves bs hinv (Or.inr hp.2)).1 (by rw [hs1]; exact herr) (Or.inr (Or.inr (by rw [hs1]; exact hok)))
      exact ⟨he, hpo.trans (by rw [hs1]), hmo.trans (by rw [hs1]), hsh.trans (by rw [hs1]),
        hgd.trans (by rw [hs1]), hsl.trans (by rw [hs1]), hlc.trans (by rw [hs1]; rfl)⟩
    · rw [ite_eq_right hp]; exact ⟨herr, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem msgDepth_zero_pos_eq_top {topEnd : Nat} {s : SpqrMState}
    (hinv : SpqrMInv topEnd s) (hnlt : ¬ s.pos < s.curEnd) (hmd0 : s.msgDepth = 0) : s.pos = topEnd := by
  have hord := hinv.ends_ord
  rw [List.eq_nil_of_length_eq_zero ((validMsgTiers_len hinv.tiers_ok).trans hmd0)] at hord
  dsimp only [OrderedEnds] at hord; have := hinv.pos_le; pm_omega

private theorem popRemSteps_pot_bound (bs : Bytes) {topEnd : Nat} :
    ∀ (k : Nat) {s : SpqrMState}, SpqrMInv topEnd s → s.err = 0 →
      ¬ s.pos < s.curEnd → 0 < s.msgDepth → s.msgDepth ≤ k + 1 → s.shift = 0 → s.mode = 0 → s.grpDepth = 0 →
      let sOut := spqrPopAll bs topEnd (k + 1) s
      popRemSteps bs topEnd k s + 16 * sOut.msgStk.length + 24 * (if sOut.pos < topEnd then 1 else 0) + 10 ≤
      16 * s.msgStk.length + (if s.pos < topEnd then 24 else 5)
  | 0, s, hinv, _, hnlt, hmd_pos, _, hsh, hmo, hgd => by
    obtain ⟨_, _, _, hstk, hs1⟩ := spqrMStep_pop_eq bs hinv hnlt hmd_pos ⟨hsh, hmo, hgd⟩
    simp only [spqrPopAll, hnlt, hmd_pos, not_false_eq_true, and_self, ↓reduceIte, popRemSteps, hs1, hstk, List.length_cons]
    split_ifs <;> pm_omega
  | k + 1, s, hinv, herr, hnlt, hmd_pos, hmd_le, hsh, hmo, hgd => by
    obtain ⟨_, _, _, hstk, hs1⟩ := spqrMStep_pop_eq bs hinv hnlt hmd_pos ⟨hsh, hmo, hgd⟩
    have hinv1 := (spqrMStep_preserves bs hinv (Or.inr hmd_pos)).1
    simp only [spqrPopAll, hnlt, hmd_pos, not_false_eq_true, and_self, ↓reduceIte, popRemSteps]
    set s1 := spqrMStep bs topEnd s
    have hlen1 : s1.msgStk.length + 1 = s.msgStk.length := by rw [hs1, hstk, List.length_cons]
    have hpos1 : s1.pos = s.pos := by rw [hs1]
    by_cases hlt1 : s1.pos < s1.curEnd
    · have := spqrMInv_curEnd_le hinv1
      rw [ite_eq_left hlt1, ite_eq_right (fun h => h.1 hlt1), hpos1, ite_eq_left (by pm_omega : s.pos < topEnd), ite_eq_left (by pm_omega : s.pos < topEnd)]; pm_omega
    · by_cases hmd1 : 0 < s1.msgDepth
      · have ih := popRemSteps_pot_bound bs k hinv1 (by rw [hs1]; exact herr) hlt1 hmd1 (by rw [hs1]; dsimp only; pm_omega)
          (by rw [hs1]; exact hsh) (by rw [hs1]; exact hmo) (by rw [hs1]; exact hgd)
        dsimp only at ih; rw [hpos1] at ih; simp only [spqrPopAll, hlt1, hmd1, not_false_eq_true, and_self, ↓reduceIte] at ih
        rw [ite_eq_right hlt1, ite_eq_left hmd1, ite_eq_left ⟨hlt1, hmd1⟩]; pm_omega
      · have htop := msgDepth_zero_pos_eq_top hinv1 hlt1 (by pm_omega)
        rw [ite_eq_right hlt1, ite_eq_right hmd1, ite_eq_right (fun h => hmd1 h.2), htop, ite_eq_right (by pm_omega : ¬ topEnd < topEnd), ite_eq_right (by pm_omega : ¬ s.pos < topEnd)]; pm_omega

private theorem popTail_pot_le (bs : Bytes) {w topEnd : Nat} {sMid : SpqrMState}
    (hinv : SpqrMInv topEnd sMid) (herr : sMid.err = 0) :
    popTailStepBound bs topEnd sMid + spqrPot w topEnd (spqrPopAll bs topEnd 4 sMid) ≤
    25 + 48 * (topEnd - sMid.pos) + 10 * ((9 * topEnd) / w - (9 * sMid.pos) / w) +
      varintPot sMid.mode sMid.shift + 16 * sMid.msgStk.length +
      8 * (100 - sMid.grpDepth) + 16 * (4 - sMid.slots 19) + 200 + spqrStateListCost sMid := by
  unfold popTailStepBound; rw [ite_eq_right (not_not.mpr herr)]
  by_cases hlt : sMid.pos < sMid.curEnd
  · simp only [hlt, spqrPopAll, not_true_eq_false, false_and, ↓reduceIte]; unfold spqrPot; rw [herr]; split_ifs <;> pm_omega
  · rw [ite_eq_right hlt]; by_cases hmd0 : sMid.msgDepth = 0
    · have hptop := msgDepth_zero_pos_eq_top hinv hlt hmd0
      simp only [hmd0, hlt, spqrPopAll, lt_self_iff_false, and_false, ↓reduceIte]
      unfold spqrPot; rw [herr, hptop]; simp only [lt_self_iff_false, ↓reduceIte, Nat.mul_zero]; pm_omega
    · rw [ite_eq_right hmd0]; have hmd_pos : 0 < sMid.msgDepth := by pm_omega
      by_cases hok : sMid.shift = 0 ∧ sMid.mode = 0 ∧ sMid.grpDepth = 0
      · rw [ite_eq_right (not_not.mpr hok)]
        have hrem := popRemSteps_pot_bound bs 3 hinv herr hlt hmd_pos (spqrMInv_msgDepth_le hinv) hok.1 hok.2.1 hok.2.2
        obtain ⟨he', hpo', hmo', hsh', hgd', hsl', hlc'⟩ := spqrPopAll_keep bs 4 hinv herr (Or.inr (Or.inr hok))
        dsimp only at hrem; rw [show (3 + 1 : Nat) = 4 from rfl, hpo'] at hrem
        unfold spqrPot; rw [he', hpo', hmo', hsh', hgd', hsl', hlc']; split_ifs at * <;> pm_omega
      · rw [ite_eq_left hok]
        have hpfail : spqrPopAll bs topEnd 4 sMid = spqrMFail topEnd sMid := by
          simp only [spqrPopAll, hlt, not_false_eq_true, hmd_pos, and_self, ↓reduceIte]
          rw [show spqrMStep bs topEnd sMid = spqrMFail topEnd sMid by unfold spqrMStep; rw [ite_eq_right hlt, ite_eq_right hok]]
          exact spqrPopAll_fail bs topEnd 3 sMid
        rw [hpfail]; unfold spqrPot; rw [show spqrStateListCost (spqrMFail topEnd sMid) = spqrStateListCost sMid from rfl]
        unfold spqrMFail; simp only [varintPot, List.length_nil, Nat.sub_self, Nat.mul_zero, lt_self_iff_false, ↓reduceIte]; pm_omega

/-! ## 3. Value-dispatch + pop-tail potential bound (`valDisp_and_pop_pot_le`) -/

private theorem spqrEnterSub_pot_props {p1 val : Nat} {s0 : SpqrMState} (h19_le : s0.slots 19 ≤ 4) :
    let s1 := spqrEnterSub p1 val s0
    s1.err = s0.err ∧ s1.pos = p1 ∧ s1.curEnd = p1 + val ∧ s1.shift = s0.shift ∧
    s1.grpDepth = s0.grpDepth ∧ s1.msgStk.length = s0.msgStk.length + 1 ∧
    spqrStateListCost s1 ≤ spqrStateListCost s0 ∧
    (if s0.target = 6 ∧ s0.slots 19 < 4 then 16 * (4 - s1.slots 19) + 16 = 16 * (4 - s0.slots 19)
     else s1.slots 19 = s0.slots 19) := by
  let Q (s1 : SpqrMState) :=
    s1.err = s0.err ∧ s1.pos = p1 ∧ s1.curEnd = p1 + val ∧ s1.shift = s0.shift ∧
    s1.grpDepth = s0.grpDepth ∧ s1.msgStk.length = s0.msgStk.length + 1 ∧
    spqrStateListCost s1 ≤ spqrStateListCost s0 ∧
    (if s0.target = 6 ∧ s0.slots 19 < 4 then 16 * (4 - s1.slots 19) + 16 = 16 * (4 - s0.slots 19)
     else s1.slots 19 = s0.slots 19)
  change Q (spqrEnterSub p1 val s0); unfold spqrEnterSub; dsimp only
  have hbase : ∀ (c li : Nat) (sl : Nat → Nat),
      (if s0.target = 6 ∧ s0.slots 19 < 4 then 16 * (4 - sl 19) + 16 = 16 * (4 - s0.slots 19) else sl 19 = s0.slots 19) →
      Q { s0 with
          ctx := c, pos := p1, curEnd := p1 + val, msgDepth := s0.msgDepth + 1,
          msgStk := (s0.ctx, s0.curEnd) :: s0.msgStk, curLinkIdx := li, slots := sl } :=
    fun _ _ _ h => ⟨rfl, rfl, rfl, rfl, rfl, rfl, le_rfl, h⟩
  have hslot (s : Nat) (hs : s ≠ 19) (ht6 : s0.target ≠ 6) :
      Q { s0 with
          ctx := s0.target, pos := p1, curEnd := p1 + val, msgDepth := s0.msgDepth + 1,
          msgStk := (s0.ctx, s0.curEnd) :: s0.msgStk, slots := setSlot s0.slots s 1 } :=
    hbase _ _ _ (by simp [ht6, setSlot, Function.update_of_ne hs.symm])
  have hite : ∀ {c : Prop} [Decidable c] {a b : SpqrMState}, (c → Q a) → (¬c → Q b) → Q (if c then a else b) :=
    fun ha hb => by split_ifs with h; exact ha h; exact hb h
  refine hite (fun h => hslot 1 (by decide) (by pm_omega)) fun _ =>
    hite (fun h => hslot 10 (by decide) (by pm_omega)) fun _ =>
    hite (fun h => hslot 80 (by decide) (by pm_omega)) fun _ =>
    hite (fun h => hslot 6 (by decide) (by pm_omega)) fun _ =>
    hite (fun h => hslot 16 (by decide) (by pm_omega)) fun _ =>
    hite (fun h6 => hbase _ _ _ (by
      simp only [h6, true_and, clearRange, setSlot, Function.update_apply]; split_ifs <;> pm_omega)) fun h6 =>
    hite (fun _ => hite (fun _ => hbase _ _ _ (by simp [h6]))
      (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp [spqrStateListCost],
        by simp [h6, setSlot, clearRange]⟩)) fun _ =>
    hite (fun _ => hslot (20 + 12 * s0.curLinkIdx) (by pm_omega) h6) fun _ =>
    hite (fun _ => hslot (26 + 12 * s0.curLinkIdx) (by pm_omega) h6) fun _ =>
    hite (fun _ => hslot 82 (by decide) h6) fun _ =>
    hite (fun _ => hslot 95 (by decide) h6) fun _ =>
    hite (fun _ => hslot 99 (by decide) h6) fun _ => hslot 84 (by decide) h6

private theorem valDisp_fail_le {w : Nat} (bs : Bytes) {sPre : SpqrMState} {val : Nat}
    (hvd : valDispStepBound val sPre ≤ 26)
    (hsV : spqrValRamOut bs.length (sPre.pos + 1) val sPre =
      spqrMFail bs.length { sPre with pos := sPre.pos + 1, acc := 0, shift := 0, mode := 0 }) :
    valDispStepBound val sPre + popTailStepBound bs bs.length (spqrValRamOut bs.length (sPre.pos + 1) val sPre) +
      spqrPot w bs.length (spqrPopAll bs bs.length 4 (spqrValRamOut bs.length (sPre.pos + 1) val sPre)) ≤
    (if sPre.mode ≤ 2 then 45 else 80) + 48 * (bs.length - (sPre.pos + 1)) +
      10 * ((9 * bs.length) / w - (9 * (sPre.pos + 1)) / w) + 16 * sPre.msgStk.length +
      8 * (100 - sPre.grpDepth) + 16 * (4 - sPre.slots 19) + 200 + spqrStateListCost sPre := by
  rw [hsV, spqrPopAll_fail, show popTailStepBound bs bs.length (spqrMFail bs.length _) = 6 by simp [popTailStepBound, spqrMFail]]
  unfold spqrPot; dsimp only [spqrMFail, spqrStateListCost]
  simp only [varintPot, List.length_nil, Nat.sub_self, Nat.mul_zero, lt_self_iff_false, ↓reduceIte]; split_ifs <;> pm_omega

private theorem valDisp_pop_close {w : Nat} (bs : Bytes) {sPre : SpqrMState} {val adv dl : Nat}
    (hInvV : SpqrMInv bs.length (spqrValRamOut bs.length (sPre.pos + 1) val sPre))
    (herrV : (spqrValRamOut bs.length (sPre.pos + 1) val sPre).err = 0)
    (hposV : (spqrValRamOut bs.length (sPre.pos + 1) val sPre).pos = sPre.pos + 1 + adv) (hadv : sPre.pos + 1 + adv ≤ bs.length)
    (hshV : (spqrValRamOut bs.length (sPre.pos + 1) val sPre).shift = 0)
    (hgdV : (spqrValRamOut bs.length (sPre.pos + 1) val sPre).grpDepth = sPre.grpDepth)
    (hstkV : (spqrValRamOut bs.length (sPre.pos + 1) val sPre).msgStk = sPre.msgStk)
    (hs19V : (spqrValRamOut bs.length (sPre.pos + 1) val sPre).slots 19 = sPre.slots 19)
    (hlcV : spqrStateListCost (spqrValRamOut bs.length (sPre.pos + 1) val sPre) ≤ spqrStateListCost sPre + dl)
    (hd : valDispStepBound val sPre + 25 + dl ≤ (if sPre.mode ≤ 2 then 45 else 80) + 48 * adv) :
    valDispStepBound val sPre + popTailStepBound bs bs.length (spqrValRamOut bs.length (sPre.pos + 1) val sPre) +
      spqrPot w bs.length (spqrPopAll bs bs.length 4 (spqrValRamOut bs.length (sPre.pos + 1) val sPre)) ≤
    (if sPre.mode ≤ 2 then 45 else 80) + 48 * (bs.length - (sPre.pos + 1)) +
      10 * ((9 * bs.length) / w - (9 * (sPre.pos + 1)) / w) + 16 * sPre.msgStk.length +
      8 * (100 - sPre.grpDepth) + 16 * (4 - sPre.slots 19) + 200 + spqrStateListCost sPre := by
  have hpop := popTail_pot_le bs (w := w) hInvV herrV
  rw [hposV, spqrValRamOut_mode_zero, hshV, hgdV, hstkV, hs19V] at hpop
  simp only [varintPot, ↓reduceIte] at hpop
  have := word_cross_mono (w := w) (topEnd := bs.length) (p1 := sPre.pos + 1) (p2 := sPre.pos + 1 + adv) (by pm_omega); pm_omega

private theorem valDisp_and_pop_pot_le (bs : Bytes) {w : Nat} {sPre : SpqrMState} (val : Nat)
    (hInv : SpqrMInv bs.length sPre) (hF_inv : SpqrMInv bs.length (spqrFinishVal bs.length (sPre.pos + 1) val sPre))
    (herr : sPre.err = 0) (hm_ne0 : sPre.mode ≠ 0) (hlt : sPre.pos < sPre.curEnd) :
    valDispStepBound val sPre + popTailStepBound bs bs.length (spqrValRamOut bs.length (sPre.pos + 1) val sPre) +
      spqrPot w bs.length (spqrPopAll bs bs.length 4 (spqrValRamOut bs.length (sPre.pos + 1) val sPre)) ≤
    (if sPre.mode ≤ 2 then 45 else 80) + 48 * (bs.length - (sPre.pos + 1)) +
      10 * ((9 * bs.length) / w - (9 * (sPre.pos + 1)) / w) + 16 * sPre.msgStk.length +
      8 * (100 - sPre.grpDepth) + 16 * (4 - sPre.slots 19) + 200 + spqrStateListCost sPre := by
  set p1 := sPre.pos + 1; set sV := spqrValRamOut bs.length p1 val sPre
  have hce := spqrMInv_curEnd_le hInv; have hmt := hInv.mt_ok; have hm_le8 := hmt.1
  have hInvV : SpqrMInv bs.length sV := (spqrValRamOut_all_invs bs hInv hF_inv).1
  have hClose (adv : Nat) (sl' : Nat → Nat) (hsV : sV = { sPre with pos := p1 + adv, acc := 0, shift := 0, mode := 0, slots := sl' })
      (hadv : p1 + adv ≤ bs.length) (h19 : sl' 19 = sPre.slots 19) (hd : valDispStepBound val sPre + 25 ≤ (if sPre.mode ≤ 2 then 45 else 80) + 48 * adv) :=
    valDisp_pop_close bs (w := w) (adv := adv) (dl := 0) hInvV (by dsimp only [sV, p1] at hsV; rw [hsV]; exact herr) (by dsimp only [sV, p1] at hsV; rw [hsV]) hadv
      (by dsimp only [sV, p1] at hsV; rw [hsV]) (by dsimp only [sV, p1] at hsV; rw [hsV]) (by dsimp only [sV, p1] at hsV; rw [hsV])
      (by dsimp only [sV, p1] at hsV; rw [hsV]; exact h19) (by dsimp only [sV, p1] at hsV; rw [hsV]; exact le_rfl) hd
  rcases (show sPre.mode = 1 ∨ sPre.mode = 2 ∨ sPre.mode = 3 ∨ sPre.mode = 4 ∨
      sPre.mode = 5 ∨ sPre.mode = 6 ∨ sPre.mode = 7 ∨ sPre.mode = 8 by pm_omega) with hm | hm | hm | hm | hm | hm | hm | hm
  · exact hClose 0 sPre.slots (by simp [sV, spqrValRamOut, spqrFinishVal, hm, p1]) (by pm_omega) rfl (by simp [valDispStepBound, hm])
  · by_cases hov : sPre.curEnd - p1 < val
    · exact valDisp_fail_le bs (by simp [valDispStepBound, hm, hov, p1]) (by simp [spqrValRamOut, spqrFinishVal, hm, hov, p1])
    · exact hClose val sPre.slots (by simp [sV, spqrValRamOut, spqrFinishVal, hm, hov, p1]) (by pm_omega) rfl (by simp [valDispStepBound, hm, hov, p1]; split_ifs <;> pm_omega)
  · by_cases hov : sPre.curEnd - p1 < val
    · exact valDisp_fail_le bs (by simp [valDispStepBound, hm, hov, p1]) (by simp [spqrValRamOut, spqrFinishVal, hm, hov, p1])
    · set s0 := { sPre with pos := p1, acc := 0, shift := 0, mode := 0 }
      obtain ⟨herr_e, hpos_e, hce_e, hsh_e, hgd_e, hstk_e, hlc_e, hs19_e⟩ := spqrEnterSub_pot_props (p1 := p1) (val := val) (s0 := s0) hInv.link_cnt.1
      have hfv3 : spqrFinishVal bs.length p1 val sPre = spqrEnterSub p1 val s0 := by simp [spqrFinishVal, hm, hov, s0]
      change spqrStateListCost (spqrEnterSub p1 val s0) ≤ spqrStateListCost sPre at hlc_e
      rw [show s0.slots 19 = sPre.slots 19 from rfl, show s0.target = sPre.target from rfl] at hs19_e
      by_cases hv0 : val = 0
      · have hsV : sV = { spqrEnterSub p1 val s0 with ctx := sPre.ctx, curEnd := sPre.curEnd, msgDepth := sPre.msgDepth, msgStk := sPre.msgStk } := by
          dsimp only [sV, spqrValRamOut]; rw [ite_eq_left ⟨hm, hov, hv0⟩, hfv3]
        have hpop := popTail_pot_le bs (w := w) hInvV (by rw [hsV]; exact herr_e.trans herr)
        rw [show sV.pos = p1 by rw [hsV]; exact hpos_e, spqrValRamOut_mode_zero, show sV.shift = 0 by rw [hsV]; exact hsh_e,
          show sV.grpDepth = sPre.grpDepth by rw [hsV]; exact hgd_e, show sV.msgStk = sPre.msgStk by rw [hsV],
          show sV.slots 19 = (spqrEnterSub p1 val s0).slots 19 by rw [hsV],
          show spqrStateListCost sV = spqrStateListCost (spqrEnterSub p1 val s0) by rw [hsV]; rfl] at hpop
        have hvd_le : valDispStepBound val sPre ≤ if sPre.target = 6 ∧ sPre.slots 19 < 4 then 34 else 33 := by
          simp [valDispStepBound, hm, hv0]; split_ifs <;> pm_omega
        simp only [varintPot, ↓reduceIte] at hpop; rw [hm]; simp only [Nat.reduceLeDiff, ↓reduceIte]; split_ifs at hs19_e hvd_le <;> pm_omega
      · have hsV : sV = spqrEnterSub p1 val s0 := by dsimp only [sV]; rw [spqrValRamOut_eq_finishVal (fun h => hv0 h.2.2), hfv3]
        have hltV : sV.pos < sV.curEnd := by rw [hsV, hpos_e, hce_e]; pm_omega
        have herrV : sV.err = 0 := by rw [hsV]; exact herr_e.trans herr
        rw [show spqrPopAll bs bs.length 4 sV = sV by simp [spqrPopAll, hltV],
          show popTailStepBound bs bs.length sV = 1 by unfold popTailStepBound; rw [ite_eq_right (not_not.mpr herrV), ite_eq_left hltV]]
        unfold spqrPot; rw [herrV, show sV.pos = p1 by rw [hsV]; exact hpos_e, spqrValRamOut_mode_zero, show sV.shift = 0 by rw [hsV]; exact hsh_e,
          show sV.grpDepth = sPre.grpDepth by rw [hsV]; exact hgd_e, show sV.msgStk.length = sPre.msgStk.length + 1 by rw [hsV]; exact hstk_e, hsV]
        have hvd_le : valDispStepBound val sPre ≤ if sPre.target = 6 ∧ sPre.slots 19 < 4 then 40 else 39 := by
          simp [valDispStepBound, hm]; split_ifs <;> pm_omega
        simp only [varintPot, ↓reduceIte]; rw [hm]; simp only [Nat.reduceLeDiff, ↓reduceIte]; split_ifs at hs19_e hvd_le ⊢ <;> pm_omega
  · have htne : sPre.target ≠ 19 := by have := (hmt.2.2.2.1 hm).1; pm_omega
    exact hClose 0 _ (by simp [sV, spqrValRamOut, spqrFinishVal, hm, p1]; rfl) (by pm_omega) (by simp [setSlot, Function.update_of_ne htne.symm]) (by simp [valDispStepBound, hm])
  · have htne : sPre.target ≠ 19 := by have := hmt.2.2.2.2.1 hm; pm_omega
    exact hClose 0 _ (by simp [sV, spqrValRamOut, spqrFinishVal, hm, p1]; rfl) (by pm_omega) (by simp [setSlot, Function.update_of_ne htne.symm]) (by simp [valDispStepBound, hm])
  · have htne : sPre.target ≠ 19 := by have := hmt.2.2.2.2.2.1 hm; pm_omega
    exact hClose 0 _ (by simp [sV, spqrValRamOut, spqrFinishVal, hm, p1]; rfl) (by pm_omega) (by simp [setSlot, Function.update_of_ne htne.symm]) (by simp [valDispStepBound, hm])
  · by_cases hov : sPre.curEnd - p1 < val
    · exact valDisp_fail_le bs (by simp [valDispStepBound, hm, hov, p1]) (by simp [spqrValRamOut, spqrFinishVal, hm, hov, p1])
    · have htne : sPre.target ≠ 19 ∧ sPre.target + 1 ≠ 19 := by have := (hmt.2.2.2.2.2.2.1 hm).1; pm_omega
      exact hClose val _ (by simp [sV, spqrValRamOut, spqrFinishVal, hm, hov, p1]; rfl) (by pm_omega)
        (by simp [setSlot, htne.1.symm, htne.2.symm]) (by simp [valDispStepBound, hm, hov, p1]; split_ifs <;> pm_omega)
  · by_cases hov : sPre.curEnd - p1 < val
    · exact valDisp_fail_le bs (by simp [valDispStepBound, hm, hov, p1]) (by simp [spqrValRamOut, spqrFinishVal, hm, hov, p1])
    · have hsV : spqrValRamOut bs.length (sPre.pos + 1) val sPre =
          let s0 := { sPre with pos := p1, acc := 0, shift := 0, mode := 0 }; let sl : SliceRef := ⟨p1, val⟩
          if sPre.target = 0 then { s0 with pos := p1 + val, encPtsRev := sl :: sPre.encPtsRev }
          else if sPre.target = 1 then { s0 with pos := p1 + val, encPolysRev := sl :: sPre.encPolysRev }
          else { s0 with pos := p1 + val, decPtsRev := sl :: sPre.decPtsRev } := by
        rw [spqrValRamOut_eq_finishVal (by pm_omega)]; simp [spqrFinishVal, hm, hov, p1]
      exact valDisp_pop_close bs (w := w) (adv := val) (dl := 17 + val) hInvV (by rw [hsV]; dsimp only; split_ifs <;> exact herr)
        (by rw [hsV]; dsimp only; split_ifs <;> rfl) (by pm_omega) (by rw [hsV]; dsimp only; split_ifs <;> rfl)
        (by rw [hsV]; dsimp only; split_ifs <;> rfl) (by rw [hsV]; dsimp only; split_ifs <;> rfl)
        (by rw [hsV]; dsimp only; split_ifs <;> rfl)
        (by rw [hsV]; dsimp only; split_ifs <;> (simp only [spqrStateListCost, List.length_cons, List.map_cons, List.sum_cons]; pm_omega))
        (by simp [valDispStepBound, hm, hov, p1]; split_ifs <;> pm_omega)

/-! ## 4. Key-dispatch structural facts -/

private theorem spqrFinishKey_cases {topEnd p1 key : Nat} {s : SpqrMState} :
    let s0 := { s with pos := p1, acc := 0, shift := 0, mode := 0 }; let s1 := spqrFinishKey topEnd p1 key s
    s1 = spqrMFail topEnd s0 ∨
    (s.grpDepth = 0 ∧ ∃ m tgt vt, s1 = { s0 with mode := m, target := tgt, nextVarTag := vt } ∧ 3 ≤ m ∧ key < 126) ∨
    (s.grpDepth ≠ 0 ∧ (key &&& 7) = 4 ∧ s1 = { s0 with grpDepth := s.grpDepth - 1, grpStk := s.grpStk.tail }) ∨
    ((key &&& 7) ≤ 5 ∧ (key &&& 7) ≠ 4 ∧ s1 = spqrSkipNonEnd topEnd p1 (key >>> 3) (key &&& 7) s0) := by
  dsimp only
  have hDisp : ∀ (tag wt : Nat) (s0 : SpqrMState),
      (∃ m tgt vt, spqrDispatchSchema topEnd p1 tag wt s0 = { s0 with mode := m, target := tgt, nextVarTag := vt } ∧ 3 ≤ m ∧ tag ≤ 11) ∨
      spqrDispatchSchema topEnd p1 tag wt s0 = spqrMFail topEnd s0 ∨
      (wt ≠ 4 ∧ spqrDispatchSchema topEnd p1 tag wt s0 = spqrSkipNonEnd topEnd p1 tag wt s0) := fun tag wt s0 => by
    have : v1EncTag (s0.slots 81) ≤ 2 := by unfold v1EncTag; split <;> decide
    have : v1DecTag (s0.slots 81) ≤ 3 := by unfold v1DecTag; split <;> decide
    have : v1MaxBytesTag (s0.slots 81) ≤ 11 := by unfold v1MaxBytesTag; split <;> decide
    let P (r : SpqrMState) := (∃ m tgt vt, r = { s0 with mode := m, target := tgt, nextVarTag := vt } ∧ 3 ≤ m ∧ tag ≤ 11) ∨
      r = spqrMFail topEnd s0 ∨ (wt ≠ 4 ∧ r = spqrSkipNonEnd topEnd p1 tag wt s0)
    have hskip : P (if wt = 4 then spqrMFail topEnd s0 else if s0.msgDepth + s0.grpDepth = 100 then spqrMFail topEnd s0 else spqrSkipNonEnd topEnd p1 tag wt s0) := by
      split_ifs with h4 _ <;> first | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr ⟨h4, rfl⟩)
    have hrv (m tgt : Nat) (hm : 3 ≤ m) (ht : tag ≤ 11) : P (if wt = 0 then { s0 with mode := m, target := tgt } else spqrMFail topEnd s0) := by
      split_ifs <;> [exact Or.inl ⟨m, tgt, s0.nextVarTag, rfl, hm, ht⟩; exact Or.inr (Or.inl rfl)]
    have hrl (m tgt : Nat) (hm : 3 ≤ m) (ht : tag ≤ 11) : P (if wt = 2 then { s0 with mode := m, target := tgt } else spqrMFail topEnd s0) := by
      split_ifs <;> [exact Or.inl ⟨m, tgt, s0.nextVarTag, rfl, hm, ht⟩; exact Or.inr (Or.inl rfl)]
    have hite : ∀ {c : Prop} [Decidable c] {a b : SpqrMState}, (c → P a) → (¬ c → P b) → P (if c then a else b) :=
      fun ha hb => by split_ifs with h; exact ha h; exact hb h
    change P (spqrDispatchSchema topEnd p1 tag wt s0); unfold spqrDispatchSchema; dsimp only
    repeat' first | exact hskip | exact hrv _ _ (by decide) (by pm_omega) | exact hrl _ _ (by decide) (by pm_omega) | exact Or.inl ⟨_, _, _, rfl, by decide, by pm_omega⟩ | exact Or.inr (Or.inl rfl) | (apply hite <;> intro _)
  unfold spqrFinishKey; dsimp only; split_ifs with _ _ hwt hgd hwt4 _ _
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · rcases hDisp (key >>> 3) (key &&& 7) { s with pos := p1, acc := 0, shift := 0, mode := 0 } with
      ⟨m, tgt, vt, hd, hm3, htag11⟩ | hd | ⟨hne4, hd⟩
    · have : key >>> 3 = key / 8 := by rw [Nat.shiftRight_eq_div_pow]
      have : key &&& 7 = key % 8 := by simpa using and_two_pow_sub_one key 3
      exact Or.inr (Or.inl ⟨hgd, m, tgt, vt, hd, hm3, by pm_omega⟩)
    · exact Or.inl hd
    · exact Or.inr (Or.inr (Or.inr ⟨by pm_omega, hne4, hd⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨hgd, hwt4, rfl⟩))
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inr ⟨by pm_omega, hwt4, rfl⟩))

private theorem spqrFinishKey_props {topEnd p1 key : Nat} {s : SpqrMState} (herr0 : s.err = 0) :
    let s1 := spqrFinishKey topEnd p1 key s; let wt := key &&& 7
    (3 ≤ s1.mode → key < 126) ∧
    (s.grpDepth ≠ 0 → s1.mode ≠ 0 → wt ≠ 4 ∧ wt ≠ 3) ∧
    (s1.err = 0 → s1.curEnd = s.curEnd ∧ s1.msgDepth = s.msgDepth ∧ s1.msgStk = s.msgStk ∧ s1.shift = 0 ∧ s1.slots = s.slots ∧ spqrStateListCost s1 = spqrStateListCost s) ∧
    (s1.mode ≠ 0 → s1.pos = p1 ∧ s1.grpDepth = s.grpDepth) ∧
    (s1.err ≠ 0 → s1 = spqrMFail topEnd { s with pos := p1, acc := 0, shift := 0, mode := 0 }) ∧
    (s1.err = 0 → s1.mode = 0 →
      (wt = 3 ∧ s1.pos = p1 ∧ s1.grpDepth = s.grpDepth + 1) ∨ (wt = 4 ∧ 0 < s.grpDepth ∧ s1.pos = p1 ∧ s1.grpDepth + 1 = s.grpDepth) ∨
      (wt = 5 ∧ p1 + 4 ≤ s.curEnd ∧ s1.pos = p1 + 4 ∧ s1.grpDepth = s.grpDepth) ∨ (wt = 1 ∧ p1 + 8 ≤ s.curEnd ∧ s1.pos = p1 + 8 ∧ s1.grpDepth = s.grpDepth)) := by
  dsimp only
  rcases spqrFinishKey_cases (topEnd := topEnd) (p1 := p1) (key := key) (s := s) with h | ⟨hgd, m, tgt, vt, h, hm3, hk⟩ | ⟨hgd, hwt4, h⟩ | ⟨_, hne4, h⟩
  · rw [h]; refine ⟨fun hm => by simp [spqrMFail] at hm, fun _ hm => by simp [spqrMFail] at hm, fun he => by simp [spqrMFail] at he,
      fun hm => by simp [spqrMFail] at hm, fun _ => rfl, fun he _ => by simp [spqrMFail] at he⟩
  · rw [h]; exact ⟨fun _ => hk, fun hne _ => absurd hgd hne, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
      fun _ => ⟨rfl, rfl⟩, fun he => absurd herr0 he, fun _ hm0 => by dsimp only at hm0; pm_omega⟩
  · rw [h]; exact ⟨fun hm => by simp at hm, fun _ hm => by simp at hm, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
      fun hm => by simp at hm, fun he => absurd herr0 he, fun _ _ => Or.inr (Or.inl ⟨hwt4, by pm_omega, rfl, by dsimp only; pm_omega⟩)⟩
  · rw [h]; unfold spqrSkipNonEnd
    refine ⟨fun hm => by split_ifs at hm <;> simp [spqrMFail] at hm,
      fun _ hm => ⟨hne4, fun h3 => by simp [h3] at hm⟩,
      fun he => by split_ifs at he ⊢ <;> first | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | (simp [spqrMFail] at he; done),
      fun hm => by split_ifs at hm ⊢ <;> first | exact ⟨rfl, rfl⟩ | (simp [spqrMFail] at hm; done),
      fun he => by split_ifs at he ⊢ <;> first | rfl | exact absurd herr0 he,
      fun he hm => by
        split_ifs at he hm ⊢ <;> dsimp only at *
        all_goals first
          | exact Or.inl ⟨by pm_omega, rfl, rfl⟩
          | exact Or.inr (Or.inr (Or.inl ⟨by pm_omega, by pm_omega, rfl, rfl⟩))
          | exact Or.inr (Or.inr (Or.inr ⟨by pm_omega, by pm_omega, rfl, rfl⟩))
          | (simp [spqrMFail] at he; done)⟩

private theorem spqrFinishKey_key_lt126_of_lt128 {topEnd p1 key : Nat} {s : SpqrMState}
    (hk128 : key < 128) (herr : (spqrFinishKey topEnd p1 key s).err = 0) : key < 126 := by
  by_contra hge; rcases (show key = 126 ∨ key = 127 by pm_omega) with rfl | rfl <;> simp [spqrFinishKey, spqrMFail] at herr

/-! ## 5. Main per-iteration theorem `spqrBodyStepBound_le_pot` -/

private theorem spqrBodyStepBound_key_unfused {w : Nat} (bs : Bytes) (s : SpqrMState) {val : Nat}
    (hInv : SpqrMInv bs.length s) (herr : s.err = 0) (hlt : s.pos < s.curEnd) (hm0 : s.mode = 0)
    (hs1_eq : spqrMStep bs bs.length s = spqrFinishKey bs.length (s.pos + 1) val s)
    (herr1 : (spqrFinishKey bs.length (s.pos + 1) val s).err = 0) (hlk_sh0 : s.shift = 0 → val < 126)
    (hf2 : ¬ ((spqrFinishKey bs.length (s.pos + 1) val s).err = 0 ∧ (spqrFinishKey bs.length (s.pos + 1) val s).mode ≠ 0 ∧
              s.pos + 1 < (spqrFinishKey bs.length (s.pos + 1) val s).curEnd)) (hw : 64 ≤ w) :
    (if 9 < w - (9 * s.pos) % w then 10 else 20) + 6 + (if s.shift = 0 then 1 else if s.shift = 63 then 15 else 11) +
      keyDispStepBound w bs val s + popTailStepBound bs bs.length (spqrFinishKey bs.length (s.pos + 1) val s) + 2 +
      spqrPot w bs.length (spqrMacroStep bs bs.length s) ≤ spqrPot w bs.length s := by
  have hce := spqrMInv_curEnd_le hInv; have hpos_top : s.pos < bs.length := lt_of_lt_of_le hlt hce
  set p1 := s.pos + 1; set s1 := spqrFinishKey bs.length p1 val s
  have hwc1 := word_cross_step (w := w) (topEnd := bs.length) (pos := s.pos) hw hpos_top
  have hInv1 : SpqrMInv bs.length s1 := hs1_eq ▸ (spqrMStep_preserves bs hInv (Or.inl hlt)).1
  obtain ⟨_, hne34P, hkeepP, hmneP, _, hm0P⟩ := spqrFinishKey_props (topEnd := bs.length) (p1 := p1) (key := val) herr
  obtain ⟨hce1_eq, _, hstk1_eq, hsh1_z, hsl1_eq, hlc1_eq⟩ := hkeepP herr1
  have hpop := popTail_pot_le bs (w := w) hInv1 herr1
  rw [hstk1_eq, hsl1_eq, hlc1_eq, hsh1_z] at hpop
  by_cases hm1_z : s1.mode = 0
  · rw [show spqrMacroStep bs bs.length s = spqrPopAll bs bs.length 4 s1 by unfold spqrMacroStep; rw [hs1_eq]; simp [hm1_z]]
    rw [hm1_z] at hpop; simp only [varintPot, ↓reduceIte] at hpop
    generalize spqrPot w bs.length (spqrPopAll bs bs.length 4 s1) = potOut at hpop ⊢
    generalize popTailStepBound bs bs.length s1 = ptOut at hpop ⊢
    have hkd_m0 : keyDispStepBound w bs val s =
        if s.grpDepth = 0 then (if (val &&& 7) = 3 then 20 else if (val &&& 7) = 5 then 37 else 38) + (if val < 126 then 0 else 12)
        else if (val &&& 7) = 4 then 12 else if (val &&& 7) = 3 then 27 else if (val &&& 7) = 5 then 57 else 58 := by
      unfold keyDispStepBound; dsimp only
      simp only [show spqrFinishKey bs.length (s.pos + 1) val s = s1 from rfl, herr1, hm1_z, ne_eq, not_true_eq_false, ↓reduceIte]; split_ifs <;> rfl
    rw [hkd_m0]; conv_rhs => unfold spqrPot varintPot
    rw [hm0, ite_eq_left hpos_top, herr]; simp only [↓reduceIte]
    have hsh_lk := sh_lk_le hlk_sh0
    have hsh_1 : (if s.shift = 0 then 1 else if s.shift = 63 then 15 else 11) ≤ (if s.shift = 0 then 0 else if s.shift = 63 then 23 else 19) + 1 := by split_ifs <;> decide
    generalize (if 9 < w - 9 * s.pos % w then 10 else 20) = c1 at hwc1 ⊢
    generalize (if s.shift = 0 then 1 else if s.shift = 63 then 15 else 11) = ms at hsh_lk hsh_1 ⊢
    generalize (if s.shift = 0 then 0 else if s.shift = 63 then 23 else 19) = vp at hsh_lk hsh_1 ⊢
    generalize (if val < 126 then 0 else 12) = lk at hsh_lk ⊢
    rcases hm0P herr1 hm1_z with ⟨hwt, hpos1, hgd1⟩ | ⟨hwt, hgd_pos, hpos1, hgd1⟩ | ⟨hwt, hp_le, hpos1, hgd1⟩ | ⟨hwt, hp_le, hpos1, hgd1⟩
    · have hgd_lt : s.grpDepth < 100 := by have := hInv1.depth_le; rw [show s1.grpDepth = s.grpDepth + 1 from hgd1] at this; pm_omega
      rw [show s1.pos = p1 from hpos1, show s1.grpDepth = s.grpDepth + 1 from hgd1] at hpop
      dsimp only [p1] at hpop; rw [hwt]; simp +decide only [↓reduceIte]; clear * - hpop hwc1 hpos_top hgd_lt hsh_lk hsh_1; split_ifs <;> pm_omega
    · have hgd_le : s.grpDepth ≤ 100 := by have := hInv.depth_le; pm_omega
      have hgd1' : s1.grpDepth + 1 = s.grpDepth := hgd1
      rw [show s1.pos = p1 from hpos1, show 100 - s1.grpDepth = 100 - s.grpDepth + 1 by pm_omega] at hpop
      dsimp only [p1] at hpop; rw [hwt]; simp +decide only [↓reduceIte]; clear * - hpop hwc1 hpos_top hgd_pos hgd_le hsh_lk hsh_1; split_ifs <;> pm_omega
    · have hmono := word_cross_mono (w := w) (topEnd := bs.length) (p1 := p1) (p2 := p1 + 4) (by pm_omega)
      rw [show s1.pos = p1 + 4 from hpos1, show s1.grpDepth = s.grpDepth from hgd1] at hpop
      dsimp only [p1] at hpop hmono; rw [hwt]; simp +decide only [↓reduceIte]; clear * - hpop hwc1 hmono hpos_top hp_le hce hsh_lk hsh_1; split_ifs <;> pm_omega
    · have hmono := word_cross_mono (w := w) (topEnd := bs.length) (p1 := p1) (p2 := p1 + 8) (by pm_omega)
      rw [show s1.pos = p1 + 8 from hpos1, show s1.grpDepth = s.grpDepth from hgd1] at hpop
      dsimp only [p1] at hpop hmono; rw [hwt]; simp +decide only [↓reduceIte]; clear * - hpop hwc1 hmono hpos_top hp_le hce hsh_lk hsh_1; split_ifs <;> pm_omega
  · have hnlt1 : ¬ p1 < s1.curEnd := fun hp => hf2 ⟨herr1, hm1_z, hp⟩
    obtain ⟨hs1_pos, hs1_gd⟩ := hmneP hm1_z
    have hnlt_s1 : ¬ s1.pos < s1.curEnd := by rw [hs1_pos]; exact hnlt1
    have hnlt_s : ¬ p1 < s.curEnd := by rw [← hce1_eq]; exact hnlt1
    rw [show spqrMacroStep bs bs.length s = spqrPopAll bs bs.length 4 s1 by unfold spqrMacroStep; rw [hs1_eq]; simp [hnlt_s1]]
    have hkd_end : keyDispStepBound w bs val s ≤ 34 := by
      unfold keyDispStepBound; dsimp only; rw [ite_eq_right (not_not.mpr herr1)]
      by_cases hgd0 : s.grpDepth = 0
      · rw [ite_eq_left hgd0, ite_eq_left hm1_z, ite_eq_left hnlt_s]; split_ifs <;> pm_omega
      · have hne34 := hne34P hgd0 hm1_z
        rw [ite_eq_right hgd0, ite_eq_right hne34.1, ite_eq_right hne34.2, ite_eq_left hm1_z, ite_eq_left hnlt_s]
    by_cases hmd1_z : s1.msgDepth = 0
    · have htop1 := msgDepth_zero_pos_eq_top hInv1 hnlt_s1 hmd1_z
      rw [show popTailStepBound bs bs.length s1 = 6 by unfold popTailStepBound; rw [ite_eq_right (not_not.mpr herr1), ite_eq_right hnlt_s1, ite_eq_left hmd1_z],
        show spqrPopAll bs bs.length 4 s1 = s1 by simp [spqrPopAll, hnlt_s1, hmd1_z]]
      unfold spqrPot; rw [hlc1_eq]; unfold varintPot
      rw [herr1, hsh1_z, hstk1_eq, hs1_gd, hsl1_eq, htop1, hm0, ite_eq_left hpos_top, herr]
      simp only [lt_self_iff_false, ↓reduceIte, Nat.sub_self, Nat.mul_zero]
      rw [show s.pos + 1 = bs.length from hs1_pos.symm.trans htop1, Nat.sub_self, Nat.mul_zero] at hwc1; split_ifs <;> pm_omega
    · have hnok1 : ¬ (s1.shift = 0 ∧ s1.mode = 0 ∧ s1.grpDepth = 0) := fun h => hm1_z h.2.1
      rw [show popTailStepBound bs bs.length s1 = 26 by unfold popTailStepBound; rw [ite_eq_right (not_not.mpr herr1), ite_eq_right hnlt_s1, ite_eq_right hmd1_z, ite_eq_left hnok1],
        show spqrPopAll bs bs.length 4 s1 = spqrMFail bs.length s1 by
          simp only [spqrPopAll, hnlt_s1, not_false_eq_true, show 0 < s1.msgDepth by pm_omega, and_self, ↓reduceIte]
          rw [show spqrMStep bs bs.length s1 = spqrMFail bs.length s1 by unfold spqrMStep; rw [ite_eq_right hnlt_s1, ite_eq_right hnok1]]
          exact spqrPopAll_fail bs bs.length 3 s1]
      have hfail := spqrPot_fail_drop (w := w) herr hpos_top (s0 := s1) (by rw [hs1_gd]; pm_omega) (by rw [hsl1_eq]) (by rw [hlc1_eq])
      unfold varintPot at hfail; rw [hm0] at hfail; split_ifs at hfail ⊢ <;> pm_omega

private theorem keyDisp_fused_eq {w : Nat} (bs : Bytes) {val : Nat} {s : SpqrMState}
    (herr0 : s.err = 0) (herr1 : (spqrFinishKey bs.length (s.pos + 1) val s).err = 0)
    (hm1_ne : (spqrFinishKey bs.length (s.pos + 1) val s).mode ≠ 0) (hp1_lt : s.pos + 1 < s.curEnd) :
    let rb2 := if 9 < w - (9 * (s.pos + 1)) % w then 10 else 20
    let b2 := (bs.getD (s.pos + 1) 0#8).toNat
    keyDispStepBound w bs val s =
      (if s.grpDepth = 0 then (if b2 < 128 then 11 else 18) + (if val < 126 then 0 else 12) + rb2
       else (if b2 < 128 then 34 else 41) + rb2) := by
  dsimp only; unfold keyDispStepBound; dsimp only; rw [ite_eq_right (not_not.mpr herr1)]
  by_cases hgd0 : s.grpDepth = 0
  · rw [ite_eq_left hgd0, ite_eq_left hgd0, ite_eq_left hm1_ne, ite_eq_right (not_not.mpr hp1_lt)]; split_ifs <;> pm_omega
  · have hne34 := (spqrFinishKey_props (topEnd := bs.length) (p1 := s.pos + 1) (key := val) herr0).2.1 hgd0 hm1_ne
    rw [ite_eq_right hgd0, ite_eq_right hgd0, ite_eq_right hne34.1, ite_eq_right hne34.2, ite_eq_left hm1_ne, ite_eq_right (not_not.mpr hp1_lt)]
    split_ifs <;> pm_omega

set_option maxHeartbeats 400000 in
private theorem spqrBodyStepBound_le_pot {w : Nat} (bs : Bytes) (s : SpqrMState)
    (hw : 64 ≤ w) (hInv : SpqrMInv bs.length s) (hFused : spqrFusedInv s)
    (hlt : s.pos < s.curEnd) :
    spqrBodyStepBound w bs s + 2 + spqrPot w bs.length (spqrMacroStep bs bs.length s) ≤ spqrPot w bs.length s := by
  have herr : s.err = 0 := by by_contra hne; have := hInv.fail_state (by have := hInv.err_le; pm_omega); pm_omega
  have hce := spqrMInv_curEnd_le hInv; have hpos_top : s.pos < bs.length := lt_of_lt_of_le hlt hce
  set b := (bs.getD s.pos 0#8).toNat; set p1 := s.pos + 1
  have hwc1 := word_cross_step (w := w) (topEnd := bs.length) (pos := s.pos) hw hpos_top
  obtain ⟨_, _, _, hacc_z⟩ := hInv.shift_ok
  unfold spqrBodyStepBound; dsimp only; change (if 128 ≤ b then _ else _) + 2 + _ ≤ _
  by_cases hb128 : 128 ≤ b
  · rw [ite_eq_left hb128]; have hb_nlt : ¬ b < 128 := by pm_omega
    by_cases hsh63 : s.shift = 63
    · rw [ite_eq_left hsh63]
      have hs1 : spqrMStep bs bs.length s = spqrMFail bs.length s := by unfold spqrMStep; rw [ite_eq_left hlt]; dsimp only; rw [ite_eq_right hb_nlt, ite_eq_left hsh63]
      rw [hs1, spqrMacroStep_of_fail bs hs1, show popTailStepBound bs bs.length (spqrMFail bs.length s) = 6 by simp [popTailStepBound, spqrMFail]]
      have := spqrPot_fail_drop (w := w) herr hpos_top (s0 := s) (by pm_omega) le_rfl le_rfl; split_ifs <;> pm_omega
    · rw [ite_eq_right hsh63]
      have hs1 : spqrMStep bs bs.length s = { s with pos := p1, acc := s.acc ||| ((b &&& 127) <<< s.shift), shift := s.shift + 7 } := by
        unfold spqrMStep; rw [ite_eq_left hlt]; dsimp only; rw [ite_eq_right hb_nlt, ite_eq_right hsh63]
      have hmac : spqrMacroStep bs bs.length s = spqrPopAll bs bs.length 4 (spqrMStep bs bs.length s) := by
        unfold spqrMacroStep; by_cases hm0 : s.mode = 0; simp [show (spqrMStep bs bs.length s).mode = 0 by rw [hs1]; exact hm0]; simp [hm0]
      have hpop := popTail_pot_le bs (w := w) (spqrMStep_preserves bs hInv (Or.inl hlt)).1 (by rw [hs1]; exact herr)
      rw [hmac]; conv at hpop => rhs; rw [show spqrStateListCost (spqrMStep bs bs.length s) = spqrStateListCost s by rw [hs1]; rfl, hs1]; dsimp only
      have hv_diff : varintPot s.mode (s.shift + 7) ≤ varintPot s.mode s.shift + 19 := by
        by_cases hm0 : s.mode = 0
        · unfold varintPot; rw [hm0]; split_ifs <;> pm_omega
        · have := hFused hlt hm0; unfold varintPot; split_ifs <;> pm_omega
      conv_rhs => unfold spqrPot
      dsimp only [p1] at hpop; rw [ite_eq_left hpos_top, herr]; split_ifs at hwc1 ⊢ <;> pm_omega
  · rw [ite_eq_right hb128]; have hb_lt128 : b < 128 := by pm_omega
    by_cases hovf : s.shift = 63 ∧ 1 < b
    · rw [ite_eq_left hovf]
      have hs1 : spqrMStep bs bs.length s = spqrMFail bs.length s := by
        unfold spqrMStep; rw [ite_eq_left hlt]; dsimp only; rw [ite_eq_left hb_lt128, ite_eq_right (by pm_omega : s.shift ≠ 0), ite_eq_left hovf]
      rw [spqrMacroStep_of_fail bs hs1]
      have := spqrPot_fail_drop (w := w) herr hpos_top (s0 := s) (by pm_omega) le_rfl le_rfl; split_ifs <;> pm_omega
    · rw [ite_eq_right hovf]; set val := s.acc ||| (b <<< s.shift)
      have hval_sh0 : s.shift = 0 → val = b := fun hsh0 => by simp [val, hacc_z (by pm_omega), hsh0]
      have hs1_step_eq : spqrMStep bs bs.length s = if s.mode = 0 then spqrFinishKey bs.length p1 val s else spqrFinishVal bs.length p1 val s := by
        unfold spqrMStep; rw [ite_eq_left hlt]; dsimp only; rw [ite_eq_left hb_lt128]
        by_cases hsh0 : s.shift = 0; rw [ite_eq_left hsh0, hval_sh0 hsh0]; rw [ite_eq_right hsh0, ite_eq_right hovf]
      by_cases hm0 : s.mode = 0
      · rw [ite_eq_left hm0]; set s1 := spqrFinishKey bs.length p1 val s; set b2 := (bs.getD p1 0#8).toNat
        have hs1_eq : spqrMStep bs bs.length s = s1 := by rw [hs1_step_eq, ite_eq_left hm0]
        have hInv1 : SpqrMInv bs.length s1 := hs1_eq ▸ (spqrMStep_preserves bs hInv (Or.inl hlt)).1
        obtain ⟨h126P, _, hkeepP, hmneP, hfailP, _⟩ := spqrFinishKey_props (topEnd := bs.length) (p1 := p1) (key := val) herr
        by_cases herr1 : s1.err = 0
        · obtain ⟨hce1_eq, _, hstk1_eq, hsh1_z, hsl1_eq, hlc1_eq⟩ := hkeepP herr1
          have hlk_sh0 : s.shift = 0 → val < 126 := fun hsh0 => by
            rw [hval_sh0 hsh0]; exact spqrFinishKey_key_lt126_of_lt128 hb_lt128 (by rw [← hval_sh0 hsh0]; exact herr1)
          have hFusedArith (extra lhs c2 m2Cap m3Cap d0Cap d1Cap : Nat)
              (hc2 : (if 9 < w - 9 * (s.pos + 1) % w then 10 else 20) = c2) (hm1_ne : s1.mode ≠ 0) (hp1_lt : p1 < s1.curEnd)
              (hs1_gd : s1.grpDepth = s.grpDepth)
              (hbound : lhs ≤ (if s1.mode ≤ 2 then m2Cap else m3Cap) + 48 * (bs.length - (p1 + 1)) +
                10 * ((9 * bs.length) / w - (9 * (p1 + 1)) / w) + 16 * s.msgStk.length +
                8 * (100 - s.grpDepth) + 16 * (4 - s.slots 19) + 200 + spqrStateListCost s)
              (hex : extra ≤ (if s.grpDepth = 0 then d0Cap + (if val < 126 then 0 else 12) + c2 else d1Cap + c2))
              (hcaps : m2Cap + d0Cap ≤ 93 ∧ m2Cap + d1Cap ≤ 97 ∧ m3Cap + d0Cap ≤ 97) :
              (if 9 < w - 9 * s.pos % w then 10 else 20) + (if s.shift = 0 then 1 else if s.shift = 63 then 15 else 11) +
                extra + 2 + lhs ≤ spqrPot w bs.length s := by
            have hp1_top : p1 < bs.length := by rw [hce1_eq] at hp1_lt; exact lt_of_lt_of_le hp1_lt hce
            have hwc2 := word_cross_step (w := w) (topEnd := bs.length) (pos := p1) hw hp1_top
            conv_rhs => unfold spqrPot varintPot
            rw [hm0, ite_eq_left hpos_top, herr]; simp only [↓reduceIte]; dsimp only [p1] at hp1_top hwc2 hbound; rw [hc2] at hwc2
            have hsh_lk := sh_lk_le hlk_sh0
            have hsh_1 : (if s.shift = 0 then 1 else if s.shift = 63 then 15 else 11) ≤ (if s.shift = 0 then 0 else if s.shift = 63 then 23 else 19) + 1 := by split_ifs <;> decide
            generalize (if 9 < w - 9 * s.pos % w then 10 else 20) = c1 at hwc1 ⊢
            generalize (if s.shift = 0 then 1 else if s.shift = 63 then 15 else 11) = ms at hsh_lk hsh_1 ⊢
            generalize (if s.shift = 0 then 0 else if s.shift = 63 then 23 else 19) = vp at hsh_lk hsh_1 ⊢
            by_cases hm_le2 : s1.mode ≤ 2
            · rw [ite_eq_left hm_le2] at hbound
              by_cases hgd0 : s.grpDepth = 0
              · rw [ite_eq_left hgd0] at hex; clear * - hwc1 hwc2 hbound hex hcaps hpos_top hp1_top hsh_lk; pm_omega
              · rw [ite_eq_right hgd0] at hex; clear * - hwc1 hwc2 hbound hex hcaps hpos_top hp1_top hsh_1; pm_omega
            · rw [ite_eq_right hm_le2] at hbound
              have hgd0 : s.grpDepth = 0 := hs1_gd ▸ hInv1.mt_ok.2.1 (by pm_omega)
              rw [ite_eq_left hgd0, ite_eq_left (h126P (by dsimp only [s1] at hm_le2; pm_omega))] at hex
              clear * - hwc1 hwc2 hbound hex hcaps hpos_top hp1_top hsh_1; pm_omega
          by_cases hfused1 : s1.err = 0 ∧ s1.mode ≠ 0 ∧ p1 < s1.curEnd ∧ b2 < 128
          · rw [ite_eq_left hfused1]; obtain ⟨_, hm1_ne, hp1_lt, hb2_lt⟩ := hfused1
            obtain ⟨hs1_pos, hs1_gd⟩ := hmneP hm1_ne; have hp1_lt_s1 : s1.pos < s1.curEnd := hs1_pos.symm ▸ hp1_lt
            have hs2_fv : spqrMStep bs bs.length s1 = spqrFinishVal bs.length (s1.pos + 1) b2 s1 := by
              unfold spqrMStep; rw [ite_eq_left hp1_lt_s1]; dsimp only
              rw [show (bs.getD s1.pos 0#8).toNat = b2 by rw [hs1_pos], ite_eq_left hb2_lt, ite_eq_left hsh1_z, ite_eq_right hm1_ne]
            rw [show spqrMacroStep bs bs.length s = spqrPopAll bs bs.length 4 (spqrValRamOut bs.length (p1 + 1) b2 s1) by
              dsimp only [spqrMacroStep]; rw [hs1_eq, ite_eq_left ⟨hm0, hm1_ne, hp1_lt_s1⟩, hs2_fv, show p1 + 1 = s1.pos + 1 by rw [hs1_pos]]
              exact (spqrPopAll_valRamOut_eq bs hInv1 herr1).symm]
            have hvp := valDisp_and_pop_pot_le bs (w := w) (sPre := s1) b2 hInv1
              (hs2_fv ▸ (spqrMStep_preserves bs hInv1 (Or.inl hp1_lt_s1)).1) herr1 hm1_ne hp1_lt_s1
            rw [show s1.pos + 1 = p1 + 1 by rw [hs1_pos], hstk1_eq, hs1_gd, hsl1_eq, hlc1_eq] at hvp
            have hkd := keyDisp_fused_eq (w := w) bs herr herr1 hm1_ne (by rw [← hce1_eq]; exact hp1_lt)
            dsimp only at hkd; rw [show (bs.getD (s.pos + 1) 0#8).toNat = b2 from rfl, ite_eq_left hb2_lt] at hkd
            have hFA := hFusedArith (5 + keyDispStepBound w bs val s) _ _ 45 80 16 39 rfl hm1_ne hp1_lt hs1_gd hvp (by clear * - hkd hb2_lt; rw [hkd]; split_ifs <;> omega) (by decide)
            dsimp only [p1] at hFA ⊢; pm_omega
          · rw [ite_eq_right hfused1]
            by_cases hf2 : s1.err = 0 ∧ s1.mode ≠ 0 ∧ p1 < s1.curEnd
            · rw [ite_eq_left hf2]; obtain ⟨_, hm1_ne, hp1_lt⟩ := hf2
              have hb2_nlt : ¬ b2 < 128 := fun h => hfused1 ⟨herr1, hm1_ne, hp1_lt, h⟩
              obtain ⟨hs1_pos, hs1_gd⟩ := hmneP hm1_ne; have hp1_lt_s1 : s1.pos < s1.curEnd := hs1_pos.symm ▸ hp1_lt
              set s2 := spqrMStep bs bs.length s1
              have hs2_eq : s2 = { s1 with pos := p1 + 1, acc := s1.acc ||| ((b2 &&& 127) <<< 0), shift := 7 } := by
                unfold s2 spqrMStep; rw [ite_eq_left hp1_lt_s1]; dsimp only; rw [hs1_pos, ite_eq_right hb2_nlt, hsh1_z]; rfl
              rw [show spqrMacroStep bs bs.length s = spqrPopAll bs bs.length 4 s2 by dsimp only [spqrMacroStep]; rw [hs1_eq, ite_eq_left ⟨hm0, hm1_ne, hp1_lt_s1⟩]]
              have hpop := popTail_pot_le bs (w := w) (sMid := s2) (spqrMStep_preserves bs hInv1 (Or.inl hp1_lt_s1)).1 (by rw [hs2_eq]; exact herr1)
              conv at hpop => rhs; rw [show spqrStateListCost s2 = spqrStateListCost s by rw [hs2_eq]; exact hlc1_eq, hs2_eq]; dsimp only; rw [hstk1_eq, hs1_gd, hsl1_eq]; unfold varintPot
              simp only [hm1_ne, Nat.reduceEqDiff, ↓reduceIte] at hpop
              have hkd := keyDisp_fused_eq (w := w) bs herr herr1 hm1_ne (by rw [← hce1_eq]; exact hp1_lt)
              dsimp only at hkd; rw [show (bs.getD (s.pos + 1) 0#8).toNat = b2 from rfl, ite_eq_right hb2_nlt] at hkd
              have hFA := hFusedArith (6 + keyDispStepBound w bs val s)
                (popTailStepBound bs bs.length s2 + spqrPot w bs.length (spqrPopAll bs bs.length 4 s2))
                _ 50 73 24 47 rfl hm1_ne hp1_lt hs1_gd (by clear * - hpop hp1_lt hce hce1_eq; split_ifs at hpop ⊢ <;> omega) (by clear * - hkd hb2_nlt; rw [hkd]; split_ifs <;> omega) (by decide)
              pm_omega
            · rw [ite_eq_right hf2]; exact spqrBodyStepBound_key_unfused bs s hInv herr hlt hm0 hs1_eq herr1 hlk_sh0 hf2 hw
        · simp only [herr1, false_and, ↓reduceIte]; have hs1_fail := hfailP herr1
          rw [show keyDispStepBound w bs val s = 54 by unfold keyDispStepBound; dsimp only; exact ite_eq_left herr1,
            spqrMacroStep_of_fail bs (hs1_eq.trans hs1_fail), show s1 = _ from hs1_fail,
            show popTailStepBound bs bs.length (spqrMFail bs.length _) = 6 by simp [popTailStepBound, spqrMFail]]
          have hfail := spqrPot_fail_drop (w := w) herr hpos_top (s0 := { s with pos := p1, acc := 0, shift := 0, mode := 0 }) (by dsimp only; pm_omega) le_rfl le_rfl
          unfold varintPot at hfail; rw [hm0] at hfail; split_ifs at hfail ⊢ <;> pm_omega
      · rw [ite_eq_right hm0]; have hsh_nz : s.shift ≠ 0 := hFused hlt hm0
        have hs1_fv : spqrMStep bs bs.length s = spqrFinishVal bs.length p1 val s := by rw [hs1_step_eq, ite_eq_right hm0]
        rw [show spqrMacroStep bs bs.length s = spqrPopAll bs bs.length 4 (spqrValRamOut bs.length p1 val s) by
          dsimp only [spqrMacroStep]; rw [ite_eq_right (fun h => hm0 h.1), hs1_fv]; exact (spqrPopAll_valRamOut_eq bs hInv herr).symm]
        have hvp := valDisp_and_pop_pot_le bs (w := w) (sPre := s) val hInv
          (hs1_fv ▸ (spqrMStep_preserves bs hInv (Or.inl hlt)).1) herr hm0 hlt
        conv_rhs => unfold spqrPot varintPot; rw [ite_eq_left hpos_top, herr]
        generalize spqrPot w bs.length (spqrPopAll bs bs.length 4 (spqrValRamOut bs.length p1 val s)) = potOut at hvp ⊢
        generalize popTailStepBound bs bs.length (spqrValRamOut bs.length p1 val s) = ptOut at hvp ⊢
        generalize valDispStepBound val s = vdOut at hvp ⊢
        split_ifs at hwc1 hvp ⊢ <;> pm_omega

/-! ## 6. Telescoped parser-loop + V1-list-materialization bound (`spqrLoop_steps_le`) -/

private theorem loopT_le_pot (f P : Nat → Nat) (K : Nat) (hstep : ∀ d, d < K → f d + 2 + P (d + 1) ≤ P d) :
    ∀ n, n ≤ K → loopT (fun k => f (K - (k + 1))) n + P K ≤ P (K - n) + 1
  | 0, _ => by simp [loopT_zero]; pm_omega
  | n + 1, hn => by
    have ih := loopT_le_pot f P K hstep n (by pm_omega); have := hstep (K - (n + 1)) (by pm_omega)
    rw [loopT_succ]; rw [show K - n = K - (n + 1) + 1 by pm_omega] at ih; pm_omega

/-- Complete telescoped step bound over all `K = spqrMacroRem bs bs.length s0` iterations of
`spqrLoopBody` plus downstream V1 list-reversal and payload-copy reservation `spqrV1ListCost`. -/
private theorem spqrLoop_steps_le {w : Nat} (bs : Bytes) (hw : 64 ≤ w) :
    let s0 := spqrMInit bs.length
    let K := spqrMacroRem bs bs.length s0
    loopT (fun k => spqrBodyStepBound w bs (spqrMacroIter bs bs.length (K - (k + 1)) s0)) K +
      (match spqrMDecode bs with | some st => spqrV1ListCost st | none => 0) ≤
    50 * bs.length + 1140 := by
  dsimp only; set s0 := spqrMInit bs.length; set K := spqrMacroRem bs bs.length s0
  let P (d : Nat) : Nat := spqrPot w bs.length (spqrMacroIter bs bs.length d s0)
  have hinv0 := spqrMInit_inv bs.length
  have htel := loopT_le_pot (fun d => spqrBodyStepBound w bs (spqrMacroIter bs bs.length d s0)) P K
    (fun d hd => by
      have hd_le := Nat.le_of_lt hd
      obtain ⟨hinvD, _, _, _, hltD⟩ := spqrMacroIter_spec bs d hinv0 (fun _ => rfl) hd_le
      dsimp only [P]; rw [spqrMacroIter_succ_right]
      exact spqrBodyStepBound_le_pot bs _ hw hinvD
        (spqrMacroIter_fusedInv bs d hinv0 (spqrMInit_fusedInv bs.length) hd_le) (hltD hd)) K le_rfl
  rw [Nat.sub_self] at htel; have := spqrPot_init_le hw bs.length
  have hlist_le : (match spqrMDecode bs with | some st => spqrV1ListCost st | none => 0) ≤ P K := by
    dsimp only [P]; rw [spqrMacroIter_full_eq bs]; unfold spqrMDecode; dsimp only; split_ifs
    · dsimp only; rw [spqrV1ListCost_slotsToFlat]; exact Nat.le_add_left _ _
    · exact Nat.zero_le _
  dsimp only [P, spqrMacroIter, s0] at htel hlist_le ⊢; pm_omega

/-! ## 2. Loop-head invariant, `spqrBody_detTB`, `spqrLoop_detTB`, and `spqrParseBlock_detTB` -/

section LoopDetProofs

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

local notation "LDT" => DetTAt (spec := spec) w M p
local notation "LTB" => DetTB (spec := spec) w M p

private abbrev SpqrLoopStateInv (w fp hp x topEnd q0 : Nat) (m0 : Nat → Nat) (s : SpqrMState) (c : RAMCfg numRegs) : Prop :=
  SpqrMInv topEnd s ∧ spqrFusedInv s ∧
  SpqrCoreOrErr w fp hp x topEnd q0 m0 s c.queries c.data.regs c.data.mem ∧ (s.pos < topEnd → SmBufSync w x m0 s.pos c)

private theorem spqrCoreOrErr_regs_pos_depth {fp hp x topEnd q0 : Nat} {m0 : Nat → Nat} {s : SpqrMState} {queries : Nat}
    {regs : Fin numRegs → Nat} {mem : Nat → Nat} (hc : SpqrCoreOrErr w fp hp x topEnd q0 m0 s queries regs mem) :
    regs rPos = s.pos ∧ regs rDepth = s.curEnd := by unfold SpqrCoreOrErr at hc; split_ifs at hc <;> exact ⟨hc.reg_pos, hc.reg_depth⟩

private theorem term_val_lt_64 {topEnd b : Nat} {s : SpqrMState} (hinv : SpqrMInv topEnd s)
    (hb : b < 128) (hno : ¬ (s.shift = 63 ∧ 1 < b)) : (s.acc ||| (b <<< s.shift)) < 2 ^ 64 := by
  obtain ⟨vi, hvi, hsh, _⟩ := hinv.shift_ok; rw [hsh] at hno; refine Nat.or_lt_two_pow hinv.acc_lt ?_
  rw [hsh, Nat.shiftLeft_eq]; have : vi < 10 := by pm_omega
  interval_cases vi <;> (simp only [Nat.reduceMul, Nat.reducePow, eq_self, true_and] at hno ⊢; pm_omega)

private theorem spqrMStep_term_eq (bs : Bytes) {topEnd : Nat} {s : SpqrMState}
    (hinv : SpqrMInv topEnd s) (hlt : s.pos < s.curEnd) (hb_lt : (bs.getD s.pos 0#8).toNat < 128)
    (hno : ¬ (s.shift = 63 ∧ 1 < (bs.getD s.pos 0#8).toNat)) :
    let val := s.acc ||| ((bs.getD s.pos 0#8).toNat <<< s.shift)
    spqrMStep bs topEnd s = if s.mode = 0 then spqrFinishKey topEnd (s.pos + 1) val s else spqrFinishVal topEnd (s.pos + 1) val s := by
  dsimp only; unfold spqrMStep; rw [ite_eq_left hlt]; dsimp only; rw [ite_eq_left hb_lt]
  by_cases hsh0 : s.shift = 0
  · obtain ⟨_, _, _, hacc0⟩ := hinv.shift_ok; rw [ite_eq_left hsh0, hacc0 (by pm_omega), hsh0]; simp
  · rw [ite_eq_right hsh0, ite_eq_right hno]

private theorem spqrFinishKey_mode_ne_zero {topEnd p1 key : Nat} {s : SpqrMState}
    (herr : s.err = 0) (hm_ne : (spqrFinishKey topEnd p1 key s).mode ≠ 0) :
    let s1 := spqrFinishKey topEnd p1 key s; s1.pos = p1 ∧ s1.acc = 0 ∧ s1.shift = 0 ∧ s1.err = 0 := by
  dsimp only; set s0 : SpqrMState := { s with pos := p1, acc := 0, shift := 0, mode := 0 }
  let K (d : SpqrMState) := d.mode = 0 ∨ (d.pos = s0.pos ∧ d.acc = s0.acc ∧ d.shift = s0.shift ∧ d.err = s0.err)
  have hSkip (tag wt : Nat) : K (spqrSkipNonEnd topEnd p1 tag wt s0) := by unfold spqrSkipNonEnd; split_ifs <;> first | exact .inl rfl | exact .inr ⟨rfl, rfl, rfl, rfl⟩
  have hDisp (tag wt : Nat) : K (spqrDispatchSchema topEnd p1 tag wt s0) := by
    unfold spqrDispatchSchema; dsimp only; repeat first | exact .inl rfl | exact .inr ⟨rfl, rfl, rfl, rfl⟩ | exact hSkip _ _ | apply ite_apply K
  have hKeep : K (spqrFinishKey topEnd p1 key s) := by
    unfold spqrFinishKey; dsimp only; repeat first | exact .inl rfl | exact hDisp _ _ | exact hSkip _ _ | apply ite_apply K
  rcases hKeep with hm_z | ⟨hp, ha, hsh, he⟩; exact absurd hm_z hm_ne; exact ⟨hp, ha, hsh, he.trans herr⟩

private theorem clearShiftAcc_inv {topEnd : Nat} {s : SpqrMState} (h : SpqrMInv topEnd s) :
    SpqrMInv topEnd { s with acc := 0, shift := 0 } :=
  { h with fail_state := fun he => let ⟨hp, hce, hmd, hms, hmo, _, _⟩ := h.fail_state he; ⟨hp, hce, hmd, hms, hmo, rfl, rfl⟩
           shift_ok := ⟨0, by decide, rfl, fun _ => rfl⟩, acc_lt := by simp }

private theorem spqrBody_detTB (o : Nat) (hb : BlockAt p o (spqrBody o))
    {hb0 fp hp x q0 : Nat} {m0 : Nat → Nat} (bs : Bytes) (s : SpqrMState)
    (hw : 64 ≤ w) (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs))
    (hfit : Fits w (hp + 9 * bs.length + 3200)) (hlt : s.pos < s.curEnd) :
    LTB o 869 (fun c => SpqrLoopStateInv w fp hp x bs.length q0 m0 s c)
      (fun _ c' => SpqrLoopStateInv w fp hp x bs.length q0 m0 (spqrMacroStep bs bs.length s) c')
      (spqrBodyStepBound w bs s) (fun _ => hp + 9 * bs.length + 3200) := by
  by_cases hPure : SpqrMInv bs.length s ∧ spqrFusedInv s
  swap; · exact detTAt_intro fun _ h => (hPure ⟨h.1, h.2.1⟩).elim
  rcases hPure with ⟨hinv, hfused⟩
  let B := hp + 9 * bs.length + 3200
  let C (t : SpqrMState) (c : RAMCfg numRegs) := SpqrCoreInv w fp hp x bs.length q0 m0 t c.queries c.data.regs c.data.mem
  let E (t : SpqrMState) (c : RAMCfg numRegs) := SpqrCoreOrErr w fp hp x bs.length q0 m0 t c.queries c.data.regs c.data.mem
  let S (t : SpqrMState) (c : RAMCfg numRegs) := t.pos < bs.length → SmBufSync w x m0 t.pos c
  let I := SpqrLoopStateInv w fp hp x bs.length q0 m0 (spqrMacroStep bs bs.length s)
  have hMacroInvs : let s' := spqrMacroStep bs bs.length s
      SpqrMInv bs.length s' ∧ spqrFusedInv s' :=
    ⟨(spqrMacroStep_preserves bs hinv hlt).1, spqrMacroStep_fusedInv bs hinv hlt⟩
  have hce := spqrMInv_curEnd_le hinv; have hpos_lt : s.pos < bs.length := lt_of_lt_of_le hlt hce
  have herr : s.err = 0 := by
    by_contra hne; have := (hinv.fail_state (by have := hinv.err_le; pm_omega)).1; pm_omega
  set b := (bs.getD s.pos 0#8).toNat; set p1 := s.pos + 1
  set rb := if 9 < w - (9 * s.pos) % w then 10 else 20
  have hbC128 : BlockAt p (o + 26) c128_t2 := by simpa only [readByteBlock_length] using hb.left.left.right
  have hbBIte : BlockAt p (o + 27) (spqrByteIte (o + 27)) := by
    simpa only [List.length_append, readByteBlock_length, show c128_t2.length = 1 from rfl] using hb.left.right
  have hbPop : BlockAt p (o + 814) (spqrPopTail (o + 814)) := by
    simpa only [List.length_append, readByteBlock_length, show c128_t2.length = 1 from rfl, spqrByteIte, iteCode_length, spqrContArm_length, spqrTermArm_length] using hb.right
  have hBndRB : rb + 1 ≤ spqrBodyStepBound w bs s := by
    unfold spqrBodyStepBound; dsimp only [rb]; split_ifs <;> pm_omega
  have popTailAt (sTail : SpqrMState) (c : RAMCfg numRegs) (T : Nat) (hinvT : SpqrMInv bs.length sTail)
      (hMacroEq : spqrMacroStep bs bs.length s = spqrPopAll bs bs.length 4 sTail)
      (hcT : E sTail c) (hbsT : S sTail c) (hT : popTailStepBound bs bs.length sTail ≤ T) :
      LDT (o + 814) 55 c I T B :=
    detTAt_step_detTB_end (spqrPopTail_detTB (spec := spec) (M := M) (o + 814) hbPop
        (fp := fp) (hp := hp) (x := x) (q0 := q0) (m0 := m0) bs sTail hw hfit hinvT)
      ⟨hcT, hbsT⟩ le_rfl (fun _ ⟨hcOut, hbsOut⟩ => by
        dsimp only [I]; rw [hMacroEq]; have hI := hMacroEq ▸ hMacroInvs
        exact ⟨hI.1, hI.2, hcOut, hbsOut⟩) rfl rfl hT
  refine detTAt_intro fun c0 hL0 => ?_
  have hc0 : C s c0 := by
    have hce0 := hL0.2.2.1; unfold SpqrCoreOrErr at hce0; rwa [ite_eq_left herr] at hce0
  refine detTAt_step_detTB (readByte_detTB (spec := spec) (M := M) (B := B) o hb.left.left.left
      hw hBlob hpos_lt (fits_mono hfit (by pm_omega)) (by pm_omega))
    ⟨hc0.reg_w, hc0.reg_mask, hc0.reg_pos, hL0.2.2.2 hpos_lt, hc0.mem_low⟩ le_rfl
    (fun c1 ⟨hq, hmem, hP, ht1, hk, hbs1⟩ => ?_) rfl (by pm_omega) (by pm_omega)
  have hc1 := spqrCore_of_advPos hc0 hq hmem hP (by pm_omega) hk
  have hfp1 : c1.data.regs regFp ≤ hp + 256 + 3 * s.pos := by rw [hk.2.1]; exact hc0.hp_dyn_hi
  have hgen1 : c1.data.mem hp ≤ 1 + s.pos := by rw [hmem]; exact hc0.v1_rel.gen_pos.2
  refine detTAt_csym_ns 1 hbC128 (by csym_run_d c128_t2)
    (by csym_eval []; exact fits_64 hw (by decide)) (by exact True.intro)
    (fun c2 hq2 hr2 hm2 => ?_)
  have hc2 := spqrCore_sym_ns hc1 hq2 hr2 hm2
  have hfp2 : c2.data.regs regFp ≤ hp + 256 + 3 * s.pos := (csym_reg_keep hr2 regFp).symm ▸ hfp1
  have hgen2 : c2.data.mem hp ≤ 1 + s.pos := hm2.symm ▸ hgen1
  have ht1_2 : c2.data.regs t1 = b := (csym_reg_keep hr2 t1).trans ht1
  have ht2_2 : c2.data.regs t2 = 128 := by csym_reg hr2 []
  have hbs2 : p1 < bs.length → SmBufSync w x m0 p1 c2 := fun _ => smBufSync_sym hbs1 hr2
  by_cases hb_ge : 128 ≤ b
  · have hb_not_lt : ¬ (b < 128) := by pm_omega
    let s1 := spqrMStep bs bs.length s
    have hinv1 : SpqrMInv bs.length s1 := (spqrMStep_preserves bs hinv (.inl hlt)).1
    have hMacroEq : spqrMacroStep bs bs.length s = spqrPopAll bs bs.length 4 s1 := by
      have hnf : ¬ (s.mode = 0 ∧ s1.mode ≠ 0 ∧ s1.pos < s1.curEnd) := by
        rintro ⟨hm0, hm1, _⟩; apply hm1; dsimp only [s1]; unfold spqrMStep
        rw [ite_eq_left hlt]; dsimp only; rw [ite_eq_right hb_not_lt]; split_ifs <;> simp [spqrMFail, hm0]
      dsimp only [spqrMacroStep]; rw [ite_eq_right hnf]
    have hBndC : spqrBodyStepBound w bs s =
        rb + 1 + (if s.shift = 63 then 18 else 15) + popTailStepBound bs bs.length s1 := by
      unfold spqrBodyStepBound; dsimp only [rb, s1]; rw [ite_eq_left hb_ge]
    refine detTAt_ite_false_seq (lIte := 787) (tE := if s.shift = 63 then 16 else 13) hbBIte
      (by simp only [condHolds, decide_eq_false_iff_not, ht1_2, ht2_2]; exact hb_not_lt)
      (fun hbCont => detTAt_step_detTB_end (spqrContArm_detTB (spec := spec) (M := M) (o + 28)
          (by simpa using hbCont) (fp := fp) (hp := hp) (x := x) (q0 := q0) (m0 := m0) bs s hw hfit hinv hlt hb_ge)
        ⟨hc2, ht1_2, hbs2⟩ le_rfl (fun c' ⟨hc', hbs'⟩ =>
          detTAt_reidx (popTailAt s1 _ _ hinv1 hMacroEq hc' hbs' (by rw [hBndC]; dsimp only [rb]; split_ifs <;> pm_omega))
            (by pm_omega) (by pm_omega) le_rfl) (by simp) (by simp) le_rfl)
      rfl (by simp) (by pm_omega) (by rw [hBndC]; dsimp only [rb]; split_ifs <;> pm_omega)
  · have hb_lt : b < 128 := by pm_omega
    have hbTerm : BlockAt p (o + 56) (((c0_t3 ++ termMergeIte (o + 57)) ++ termKeyIte (o + 93)) ++ termValIte (o + 410)) := by
      have h0 := iteThenBlk (o' := o + 56) hbBIte (by simp); unfold spqrTermArm at h0; simpa only [Nat.add_assoc] using h0
    have hbTermMerge : BlockAt p (o + 57) (termMergeIte (o + 57)) := by
      simpa only [c0_t3, List.length_cons, List.length_nil, Nat.add_assoc] using hbTerm.left.left.right
    have hbTermKey : BlockAt p (o + 93) (termKeyIte (o + 93)) := by
      simpa only [List.length_append, c0_t3, termMergeIte, iteCode_length, SpqrStateParse.spqrMergeShiftBlock_length, List.length_cons, List.length_nil, Nat.add_assoc] using hbTerm.left.right
    have hbTermVal : BlockAt p (o + 410) (termValIte (o + 410)) := by
      simpa only [List.length_append, c0_t3, termMergeIte, termKeyIte, iteCode_length, SpqrStateParse.spqrMergeShiftBlock_length, SpqrStateParse.keyDisp_length, List.length_cons, List.length_nil, Nat.add_assoc] using hbTerm.right
    have runTerm (sTail : SpqrMState) (tRest : Nat) (hinvT : SpqrMInv bs.length sTail)
        (hMacroEq : spqrMacroStep bs bs.length s = spqrPopAll bs bs.length 4 sTail)
        (hBnd : rb + 2 + (1 + tRest) + popTailStepBound bs bs.length sTail ≤ spqrBodyStepBound w bs s)
        (hD : ∀ c3, C { s with pos := p1 } c3 → c3.data.regs regFp ≤ hp + 256 + 3 * s.pos →
          c3.data.mem hp ≤ 1 + s.pos → c3.data.regs t1 = b → c3.data.regs t2 = 128 →
          c3.data.regs t3 = 0 → (p1 < bs.length → SmBufSync w x m0 p1 c3) →
          LDT (o + 57) 757 c3 (fun c => E sTail c ∧ S sTail c) tRest B) :
        LDT (o + 27) 842 c2 I (spqrBodyStepBound w bs s - rb - 1) B :=
      detTAt_ite_true_seq (lIte := 787) (tT := 1 + tRest) hbBIte
        (by simp only [condHolds, decide_eq_true_eq, ht1_2, ht2_2]; exact hb_lt)
        (fun _ => by
          simp only [SpqrStateParse.spqrContArm_length, SpqrStateParse.spqrTermArm_length]
          refine detTAt_csym_ns 1 hbTerm.left.left.left (by csym_run_d c0_t3)
            (by csym_eval []; exact fits_64 hw (by decide)) (by exact True.intro)
            (fun c3 hq3 hr3 hm3 => ?_) rfl (by pm_omega) (by pm_omega) (by pm_omega)
          exact detTAt_reidx (detTAt_mono (hD c3 (spqrCore_sym_ns hc2 hq3 hr3 hm3)
            ((csym_reg_keep hr3 regFp).symm ▸ hfp2) (hm3.symm ▸ hgen2)
            ((csym_reg_keep hr3 t1).trans ht1_2) ((csym_reg_keep hr3 t2).trans ht2_2)
            (by csym_reg hr3 []) (fun h => smBufSync_sym (hbs2 h) hr3))
            (fun c' ⟨hc', hbs'⟩ => detTAt_reidx (popTailAt sTail c' _ hinvT hMacroEq hc' hbs' (by pm_omega))
              (by pm_omega) (by pm_omega) le_rfl) rfl le_rfl) (by pm_omega) (by pm_omega) (by pm_omega))
        rfl (by simp) (by pm_omega) (by pm_omega)
    by_cases hovf : s.shift = 63 ∧ 1 < b
    · have hsh_ne0 : s.shift ≠ 0 := by pm_omega
      let sf := spqrMFail bs.length s
      have hMacroFail : spqrMacroStep bs bs.length s = spqrPopAll bs bs.length 4 sf := by
        have hs1 : spqrMStep bs bs.length s = sf := by
          unfold spqrMStep; rw [ite_eq_left hlt]; dsimp only
          rw [ite_eq_left hb_lt, ite_eq_right hsh_ne0, ite_eq_left hovf]
        dsimp only [spqrMacroStep]; rw [hs1, ite_eq_right (by simp [sf, spqrMFail])]
      refine runTerm sf 52 (spqrMFail_inv hinv) hMacroFail (by
        have hpf : popTailStepBound bs bs.length sf = 6 := by simp [popTailStepBound, sf, spqrMFail]
        unfold spqrBodyStepBound; dsimp only [rb]; rw [ite_eq_right hb_ge, ite_eq_left hovf, hpf])
        fun c3 hc3 hfp3 hgen3 ht1_3 _ ht3_3 hbs3 => ?_
      refine detTAt_ite_false_seq (lIte := 36) (tE := 20) hbTermMerge
        (by simp only [condHolds, decide_eq_false_iff_not]; rw [hc3.reg_shift, ht3_3]; exact hsh_ne0)
        (fun hbMSB => detTAt_step_detTB_end (spqrMergeShiftBlock_detTB (spec := spec) (M := M) (o + 58)
            (by simpa using hbMSB) (fp := fp) (hp := hp) (x := x) (q0 := q0) (b := b) (m0 := m0) bs s hw hfit hinv hlt hb_lt)
          ⟨hc3, hfp3, hgen3, ht1_3, hbs3⟩ le_rfl (fun c4 h4 => by
            rw [ite_eq_left hovf] at h4; rcases h4 with ⟨hc4, hm4, hsh4, ht1_4, _⟩
            refine detTAt_ite_true_seq (lIte := 317) (tT := 27) hbTermKey
              (by simp only [condHolds, decide_eq_true_eq, goto, hm4, hsh4])
              (fun hbKD => detTAt_step_detTB_end (keyDisp_err_zero_detTB (spec := spec) (M := M) (o + 95)
                  (by simpa using hbKD) (fp := fp) (hp := hp) (x := x) (q0 := q0) (m0 := m0) bs s hw hfit hinv herr)
                ⟨hc4, ht1_4⟩ le_rfl (fun c5 ⟨hc5, ht2_5⟩ =>
                  detTAt_ite_false_nil_seq (lIte := 404) hbTermVal (by simp [condHolds, ht2_5])
                    (detTAt_reidx (o' := o + 410 + 404) (L' := 0) (T' := 0)
                      (detTAt_done ⟨hc5, fun h => by simp [sf, spqrMFail] at h⟩) rfl (by simp) (by pm_omega))
                    (by simp) (by simp) (by simp) (by pm_omega)) (by simp) (by simp) le_rfl)
              (by simp) (by simp) (by simp) (by pm_omega))
          (by simp) (by simp) (by simp [hovf])) (by simp) (by simp) (by simp) (by pm_omega)
    · set val := s.acc ||| (b <<< s.shift)
      set mergeSteps := if s.shift = 0 then 1 else if s.shift = 63 then 15 else 11
      have hval_lt : val < 2 ^ 64 := term_val_lt_64 hinv hb_lt hovf
      have hStepEq := spqrMStep_term_eq bs hinv hlt hb_lt hovf
      have finishValAt (sBase : SpqrMState) (pN vN : Nat) (c : RAMCfg numRegs) (T : Nat)
          (hinvB : SpqrMInv bs.length sBase)
          (herrB : sBase.err = 0) (hmB : sBase.mode ≠ 0) (hshB : sBase.shift = 0) (haccB : sBase.acc = 0)
          (hpN : pN = sBase.pos + 1) (hltB : sBase.pos < sBase.curEnd)
          (hcB : C { sBase with pos := pN } c) (hfpB : c.data.regs regFp ≤ hp + 256 + 3 * sBase.pos)
          (hgenB : c.data.mem hp ≤ 1 + sBase.pos) (ht1B : c.data.regs t1 = vN) (ht2B : 0 < c.data.regs t2)
          (hbsB : pN < bs.length → SmBufSync w x m0 pN c) (hTV : valDispStepBound vN sBase + 1 ≤ T) :
          LDT (o + 410) 404 c (fun c' =>
            E (spqrValRamOut bs.length pN vN sBase) c' ∧ S (spqrValRamOut bs.length pN vN sBase) c') T B :=
        detTAt_ite_true1 hbTermVal
          (by simp only [condHolds, decide_eq_true_eq]; rw [hcB.reg_shift]; dsimp only; rw [hshB]; exact ht2B)
          (fun hbVD => detTAt_step_detTB_end (valDisp_detTB (spec := spec) (M := M) (o + 412)
              (by simpa using hbVD) (hb0 := hb0) (fp := fp) (hp := hp) (x := x) (q0 := q0)
              (m0 := m0) (bs := bs) sBase pN vN hw hBlob hfit hinvB herrB hmB hshB haccB hpN hltB)
            ⟨hcB, hfpB, hgenB, ht1B, hbsB⟩ le_rfl (fun _ h => h) (by simp) (by simp) (by pm_omega))
          rfl (by simp) (by pm_omega)
      have runAfterMerge (sTail : SpqrMState) (tAfter : Nat) (hinvT : SpqrMInv bs.length sTail)
          (hMacroEq : spqrMacroStep bs bs.length s = spqrPopAll bs bs.length 4 sTail)
          (hBnd : rb + 2 + (1 + mergeSteps + tAfter) + popTailStepBound bs bs.length sTail ≤ spqrBodyStepBound w bs s)
          (hCont : ∀ c4, C { s with pos := p1, acc := 0, shift := 0 } c4 →
            c4.data.regs regFp ≤ hp + 256 + 3 * s.pos → c4.data.mem hp ≤ 1 + s.pos →
            c4.data.regs t1 = val → 0 < c4.data.regs t2 → (p1 < bs.length → SmBufSync w x m0 p1 c4) →
            LDT (o + 93) 721 c4 (fun c => E sTail c ∧ S sTail c) tAfter B) :
          LDT (o + 27) 842 c2 I (spqrBodyStepBound w bs s - rb - 1) B := by
        refine runTerm sTail (mergeSteps + tAfter) hinvT hMacroEq (by pm_omega)
          fun c3 hc3 hfp3 hgen3 ht1_3 ht2_3 ht3_3 hbs3 => ?_
        by_cases hsh0 : s.shift = 0
        · obtain ⟨_, _, _, hacc0⟩ := hinv.shift_ok
          have ha0 : s.acc = 0 := hacc0 (by pm_omega); have hval_b : val = b := by simp [val, ha0, hsh0]
          have hs_upd : ({ s with pos := p1, acc := 0, shift := 0 } : SpqrMState) = { s with pos := p1 } := by
            cases s; dsimp only at ha0 hsh0 ⊢; subst ha0; subst hsh0; rfl
          exact detTAt_ite_true_nil_seq (lIte := 36) hbTermMerge
            (by simp only [condHolds, decide_eq_true_eq]; rw [hc3.reg_shift, ht3_3]; exact hsh0)
            (detTAt_reidx (hCont _ (hs_upd ▸ hc3) hfp3 hgen3 (hval_b ▸ ht1_3)
              (by simp only [goto, ht2_3]; pm_omega) hbs3) (by pm_omega) (by pm_omega) (by simp [mergeSteps, hsh0]))
            (by pm_omega) (by simp) (by pm_omega) (by simp [mergeSteps, hsh0])
        · refine detTAt_ite_false_seq (lIte := 36) (tE := if s.shift = 63 then 13 else 9) hbTermMerge
            (by simp only [condHolds, decide_eq_false_iff_not]; rw [hc3.reg_shift, ht3_3]; exact hsh0)
            (fun hbMSB => detTAt_step_detTB_end (spqrMergeShiftBlock_detTB (spec := spec) (M := M) (o + 58)
                (by simpa using hbMSB) (fp := fp) (hp := hp) (x := x) (q0 := q0) (b := b) (m0 := m0) bs s hw hfit hinv hlt hb_lt)
              ⟨hc3, hfp3, hgen3, ht1_3, hbs3⟩ le_rfl (fun c4 h4 => by
                rw [ite_eq_right hovf] at h4; rcases h4 with ⟨hc4, hfp4, hgen4, ht1_4, _, ht2_4, hbs4⟩
                exact detTAt_reidx (hCont _ hc4 hfp4 hgen4 ht1_4 (by simp only [goto]; pm_omega) hbs4)
                  (by pm_omega) (by pm_omega) (by simp only [mergeSteps, hsh0, ↓reduceIte]; split_ifs <;> pm_omega))
              (by simp) (by simp) (by simp [hovf]))
            (by pm_omega) (by simp) (by pm_omega) (by simp only [mergeSteps, hsh0, ↓reduceIte]; split_ifs <;> pm_omega)
      by_cases hm0 : s.mode = 0
      · let s1 := spqrFinishKey bs.length p1 val s
        have hs1_eq_step : spqrMStep bs bs.length s = s1 := by rw [hStepEq, ite_eq_left hm0]
        have hinv1 : SpqrMInv bs.length s1 := hs1_eq_step ▸ (spqrMStep_preserves bs hinv (Or.inl hlt)).1
        have hs0_eq : ({ s with pos := p1, acc := 0, shift := 0 } : SpqrMState) =
            { s with pos := p1, acc := 0, shift := 0, mode := 0 } := by
          cases s; dsimp only at hm0 ⊢; subst hm0; rfl
        have runKeyDisp (sTail : SpqrMState) (tVal : Nat) (hinvT : SpqrMInv bs.length sTail)
            (hMacroEq : spqrMacroStep bs bs.length s = spqrPopAll bs bs.length 4 sTail)
            (hBnd : rb + 2 + (1 + mergeSteps + (keyDispStepBound w bs val s + 1 + tVal)) +
              popTailStepBound bs bs.length sTail ≤ spqrBodyStepBound w bs s)
            (hPost : ∀ c5, KeyDispPost w fp hp x q0 m0 bs s1 c5 →
              LDT (o + 410) 404 c5 (fun c => E sTail c ∧ S sTail c) tVal B) :
            LDT (o + 27) 842 c2 I (spqrBodyStepBound w bs s - rb - 1) B :=
          runAfterMerge sTail (keyDispStepBound w bs val s + 1 + tVal) hinvT hMacroEq hBnd
            fun c4 hc4 _ _ ht1_4 _ hbs4 =>
              detTAt_ite_true_seq (lIte := 317) (tT := keyDispStepBound w bs val s) hbTermKey
                (by simp only [condHolds, decide_eq_true_eq]; rw [hc4.reg_mode, hc4.reg_shift]; simp [encMT, hm0])
                (fun hbKD => detTAt_step_detTB_end (keyDisp_detTB (spec := spec) (M := M) (o + 95)
                    (by simpa using hbKD) (hb0 := hb0) (fp := fp) (hp := hp) (x := x) (q0 := q0)
                    (key := val) (m0 := m0) bs s hw hBlob hfit hinv herr hlt hval_lt)
                  ⟨hs0_eq ▸ hc4, ht1_4, hbs4⟩ le_rfl
                  (fun c5 hkp => detTAt_reidx (hPost c5 hkp) (by pm_omega) (by pm_omega) (by pm_omega))
                  (by simp) (by simp) le_rfl) rfl (by simp) (by pm_omega) (by pm_omega)
        set b2 := (bs.getD p1 0#8).toNat
        by_cases hfuse : s1.err = 0 ∧ s1.mode ≠ 0 ∧ p1 < s1.curEnd ∧ b2 < 128
        · rcases hfuse with ⟨hs1_err0, hs1_mne0, hp1_lt_ce, hb2_lt⟩
          obtain ⟨hs1_pos, hs1_acc, hs1_sh, _⟩ := spqrFinishKey_mode_ne_zero herr hs1_mne0
          have hfuse_kd : s1.err = 0 ∧ s1.mode ≠ 0 ∧ s1.pos < s1.curEnd ∧ (bs.getD s1.pos 0#8).toNat < 128 := by
            rw [hs1_pos]; exact ⟨hs1_err0, hs1_mne0, hp1_lt_ce, hb2_lt⟩
          have hs2_step : spqrMStep bs bs.length s1 = spqrFinishVal bs.length (p1 + 1) b2 s1 := by
            have hstep1 := spqrMStep_term_eq bs hinv1 (by pm_omega) (by rw [hs1_pos]; exact hb2_lt) (by rw [hs1_sh]; simp)
            dsimp only at hstep1; rw [hs1_pos, hs1_acc, hs1_sh, ite_eq_right hs1_mne0] at hstep1
            simpa only [Nat.zero_or, Nat.shiftLeft_zero] using hstep1
          have hlt1 : s1.pos < s1.curEnd := hs1_pos.symm ▸ hp1_lt_ce
          have hsOut_inv : SpqrMInv bs.length (spqrValRamOut bs.length (p1 + 1) b2 s1) :=
            (spqrValRamOut_all_invs bs hinv1 (hs2_step ▸ (spqrMStep_preserves bs hinv1 (Or.inl hlt1)).1)).1
          have hMacroF : spqrMacroStep bs bs.length s =
              spqrPopAll bs bs.length 4 (spqrValRamOut bs.length (p1 + 1) b2 s1) := by
            dsimp only [spqrMacroStep]
            rw [hs1_eq_step, ite_eq_left ⟨hm0, hs1_mne0, by pm_omega⟩, hs2_step, ← spqrPopAll_valRamOut_eq bs hinv1 hs1_err0]
          refine runKeyDisp _ (valDispStepBound b2 s1 + 1) hsOut_inv hMacroF
            (by unfold spqrBodyStepBound; dsimp only
                rw [ite_eq_right hb_ge, ite_eq_right hovf, ite_eq_left hm0,
                  ite_eq_left ⟨hs1_err0, hs1_mne0, hp1_lt_ce, hb2_lt⟩]
                dsimp only [rb, p1, b, val, s1, b2, mergeSteps]; pm_omega)
            (fun c5 hkp => by
              unfold KeyDispPost at hkp; rw [ite_eq_left hfuse_kd] at hkp
              rcases hkp with ⟨hc5, hfp5, hgen5, ht1_5, ht2_5, hbs5⟩; rw [hs1_pos] at hc5 ht1_5 hbs5
              exact finishValAt s1 (p1 + 1) b2 c5 _ hinv1 hs1_err0 hs1_mne0 hs1_sh hs1_acc
                (congrArg (· + 1) hs1_pos.symm) hlt1 hc5 hfp5 hgen5 ht1_5 (by pm_omega) hbs5 (by pm_omega))
        · have hfuse_kd_not : ¬ (s1.err = 0 ∧ s1.mode ≠ 0 ∧ s1.pos < s1.curEnd ∧ (bs.getD s1.pos 0#8).toNat < 128) := by
            rintro ⟨he1, hm1, hp1_lt, hb2_k⟩
            obtain ⟨hs1_pos, _⟩ := spqrFinishKey_mode_ne_zero herr hm1
            rw [hs1_pos] at hp1_lt hb2_k; exact hfuse ⟨he1, hm1, hp1_lt, hb2_k⟩
          let sMid := if s1.err = 0 ∧ s1.mode ≠ 0 ∧ p1 < s1.curEnd then spqrMStep bs bs.length s1 else s1
          have hsMid_kd_eq : (if s1.err = 0 ∧ s1.mode ≠ 0 ∧ s1.pos < s1.curEnd then spqrMStep bs bs.length s1 else s1) = sMid := by
            dsimp only [sMid]; by_cases hm1 : s1.mode ≠ 0
            · rw [(spqrFinishKey_mode_ne_zero herr hm1).1]
            · simp [Classical.not_not.mp hm1]
          have hMacroNonFuse : spqrMacroStep bs bs.length s = spqrPopAll bs bs.length 4 sMid := by
            dsimp only [spqrMacroStep, sMid]; rw [hs1_eq_step]
            have hiff : (s.mode = 0 ∧ s1.mode ≠ 0 ∧ s1.pos < s1.curEnd) ↔ (s1.err = 0 ∧ s1.mode ≠ 0 ∧ p1 < s1.curEnd) :=
              ⟨fun ⟨_, hm1, hlt1⟩ => let ⟨hp, _, _, he⟩ := spqrFinishKey_mode_ne_zero herr hm1; ⟨he, hm1, hp ▸ hlt1⟩,
               fun ⟨_, hm1, hp1_lt⟩ => let ⟨hp, _⟩ := spqrFinishKey_mode_ne_zero herr hm1; ⟨hm0, hm1, hp.symm ▸ hp1_lt⟩⟩
            by_cases hc_mid : s1.err = 0 ∧ s1.mode ≠ 0 ∧ p1 < s1.curEnd
            · rw [ite_eq_left (hiff.mpr hc_mid), ite_eq_left hc_mid]
            · rw [ite_eq_right (mt hiff.mp hc_mid), ite_eq_right hc_mid]
          have hsMid_inv : SpqrMInv bs.length sMid := by
            dsimp only [sMid]; split_ifs with hc_mid
            · exact (spqrMStep_preserves bs hinv1 (Or.inl ((spqrFinishKey_mode_ne_zero herr hc_mid.2.1).1.symm ▸ hc_mid.2.2))).1
            · exact hinv1
          refine runKeyDisp sMid 2 hsMid_inv hMacroNonFuse
            (by unfold spqrBodyStepBound; dsimp only
                rw [ite_eq_right hb_ge, ite_eq_right hovf, ite_eq_left hm0, ite_eq_right hfuse]
                dsimp only [rb, p1, b, val, s1, sMid, mergeSteps]; pm_omega)
            (fun c5 hkp => by
              unfold KeyDispPost at hkp; rw [ite_eq_right hfuse_kd_not] at hkp
              dsimp only at hkp; rw [hsMid_kd_eq] at hkp
              exact detTAt_ite_false_nil_seq (lIte := 404) hbTermVal (by simp [condHolds, hkp.2.1])
                (detTAt_reidx (o' := o + 410 + 404) (L' := 0) (T' := 0) (detTAt_done ⟨hkp.1, hkp.2.2⟩) rfl (by pm_omega) (by pm_omega))
                (by pm_omega) (by simp) (by pm_omega) (by pm_omega))
      · let sZ : SpqrMState := { s with acc := 0, shift := 0 }
        have hvroZ : spqrValRamOut bs.length p1 val sZ = spqrValRamOut bs.length p1 val s := rfl
        have hvdZ : valDispStepBound val sZ = valDispStepBound val s := rfl
        have hs1_val : spqrMStep bs bs.length s = spqrFinishVal bs.length p1 val s := by rw [hStepEq, ite_eq_right hm0]
        have hsOut_inv : SpqrMInv bs.length (spqrValRamOut bs.length p1 val sZ) :=
          (spqrValRamOut_all_invs bs (clearShiftAcc_inv hinv) (hs1_val ▸ (spqrMStep_preserves bs hinv (Or.inl hlt)).1)).1
        have hMacroV : spqrMacroStep bs bs.length s = spqrPopAll bs bs.length 4 (spqrValRamOut bs.length p1 val sZ) := by
          dsimp only [spqrMacroStep]
          rw [ite_eq_right (fun h => hm0 h.1), hs1_val, ← spqrPopAll_valRamOut_eq bs hinv herr]; rfl
        refine runAfterMerge _ (2 + (valDispStepBound val s + 1)) hsOut_inv hMacroV
          (by unfold spqrBodyStepBound; dsimp only
              rw [ite_eq_right hb_ge, ite_eq_right hovf, ite_eq_right hm0, hvroZ]
              dsimp only [rb, p1, b, val, mergeSteps]; pm_omega)
          (fun c4 hc4 hfp4 hgen4 ht1_4 ht2_4 hbs4 => detTAt_ite_false_nil_seq (lIte := 317) hbTermKey
            (by simp only [condHolds, decide_eq_false_iff_not]; rw [hc4.reg_mode, hc4.reg_shift]
                have := encMT_pos_of_ne_zero (auxBase := hp + 400 + 3 * bs.length)
                  (s := { s with pos := p1, acc := 0, shift := 0 }) hm0
                dsimp only; pm_omega)
            (detTAt_reidx (finishValAt sZ p1 val _ _ (clearShiftAcc_inv hinv) herr hm0 rfl rfl rfl
              hlt hc4 hfp4 hgen4 ht1_4 ht2_4 hbs4 (by rw [hvdZ]; pm_omega)) (by pm_omega) (by pm_omega) le_rfl)
            rfl (by simp) (by pm_omega) (by pm_omega))

private theorem spqrLoop_detTB (o : Nat) (hb : BlockAt p o (spqrLoop o))
    {hb0 fp hp x q0 : Nat} {m0 : Nat → Nat} {bs : Bytes}
    (hw : 64 ≤ w) (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs))
    (hfit : Fits w (hp + 9 * bs.length + 3200)) :
    let s0 := spqrMInit bs.length; let K := spqrMacroRem bs bs.length s0
    let sf := spqrMRunAux bs bs.length (6 * bs.length) s0
    LTB o 871 (fun c => SpqrStateInv w fp hp x bs.length q0 m0 s0 c)
      (fun _ c' => SpqrLoopStateInv w fp hp x bs.length q0 m0 sf c' ∧ sf.pos = bs.length ∧ sf.msgDepth = 0)
      (loopT (fun k => spqrBodyStepBound w bs (spqrMacroIter bs bs.length (K - (k + 1)) s0)) K)
      (fun _ => hp + 9 * bs.length + 3200) := by
  dsimp only
  have hinv0 := spqrMInit_inv bs.length; have hnorm0 : (spqrMInit bs.length).pos = (spqrMInit bs.length).curEnd → (spqrMInit bs.length).msgDepth = 0 := fun _ => rfl
  have hsK_eq_sf : spqrMacroIter bs bs.length (spqrMacroRem bs bs.length (spqrMInit bs.length)) (spqrMInit bs.length) =
      spqrMRunAux bs bs.length (6 * bs.length) (spqrMInit bs.length) := spqrMacroIter_full_eq bs
  obtain ⟨hinvK, hnormK, _, hremK, _⟩ := spqrMacroIter_spec bs (spqrMacroRem bs bs.length (spqrMInit bs.length)) hinv0 hnorm0 le_rfl
  have hsf_eq_end : (spqrMacroIter bs bs.length (spqrMacroRem bs bs.length (spqrMInit bs.length)) (spqrMInit bs.length)).pos =
      (spqrMacroIter bs bs.length (spqrMacroRem bs bs.length (spqrMInit bs.length)) (spqrMInit bs.length)).curEnd := by
    have : ¬ (spqrMacroIter bs bs.length (spqrMacroRem bs bs.length (spqrMInit bs.length)) (spqrMInit bs.length)).pos <
        (spqrMacroIter bs bs.length (spqrMacroRem bs bs.length (spqrMInit bs.length)) (spqrMInit bs.length)).curEnd := fun hlt => by
      have := spqrMacroRem_step bs hinvK hlt; pm_omega
    have := hinvK.pos_le; pm_omega
  have hsf_md0 : (spqrMacroIter bs bs.length (spqrMacroRem bs bs.length (spqrMInit bs.length)) (spqrMInit bs.length)).msgDepth = 0 := hnormK hsf_eq_end
  have hsf_ce_top : (spqrMacroIter bs bs.length (spqrMacroRem bs bs.length (spqrMInit bs.length)) (spqrMInit bs.length)).curEnd = bs.length := by
    have heo := hinvK.ends_ord; rwa [List.eq_nil_of_length_eq_zero ((validMsgTiers_len hinvK.tiers_ok).trans hsf_md0)] at heo
  have hbL : BlockAt p o (.branch (.eq rPos rDepth) (o + 869 + 2) :: (spqrBody (o + 1) ++ [.jump o])) := by
    simpa only [spqrLoop, SpqrStateParse.loopCode, spqrBody_length] using hb
  obtain ⟨hbr, hbBody, hj⟩ := loopParts 869 hbL (spqrBody_length (o + 1))
  let Inv (k : Nat) (c : RAMCfg numRegs) : Prop :=
    k ≤ spqrMacroRem bs bs.length (spqrMInit bs.length) ∧
    SpqrLoopStateInv w fp hp x bs.length q0 m0 (spqrMacroIter bs bs.length (spqrMacroRem bs bs.length (spqrMInit bs.length) - k) (spqrMInit bs.length)) c
  have hLoop0 := detT_loopInd (spec := spec) (w := w) (M := M) (p := p) (o := o) (lb := 869) (B := hp + 9 * bs.length + 3200)
    (fun k => spqrBodyStepBound w bs (spqrMacroIter bs bs.length (spqrMacroRem bs bs.length (spqrMInit bs.length) - (k + 1)) (spqrMInit bs.length)))
    (.eq rPos rDepth) Inv hbr hj (fun _ _ _ h => h)
    (fun c _ ⟨_, hL⟩ => by simp only [Nat.sub_zero] at hL; obtain ⟨hrP, hrD⟩ := spqrCoreOrErr_regs_pos_depth hL.2.2.1; simp only [condHolds, decide_eq_true_eq, hrP, hrD]; exact hsf_eq_end)
    (fun k c _ ⟨hk, hL⟩ => by
      have := (spqrMacroIter_spec bs (spqrMacroRem bs bs.length (spqrMInit bs.length) - (k + 1)) hinv0 hnorm0 (Nat.sub_le _ _)).2.2.2.2 (by pm_omega)
      obtain ⟨hrP, hrD⟩ := spqrCoreOrErr_regs_pos_depth hL.2.2.1; simp only [condHolds, decide_eq_false_iff_not, hrP, hrD]; pm_omega)
    (fun k => by
      by_cases hk : k + 1 ≤ spqrMacroRem bs bs.length (spqrMInit bs.length)
      · set sk := spqrMacroIter bs bs.length (spqrMacroRem bs bs.length (spqrMInit bs.length) - (k + 1)) (spqrMInit bs.length)
        have hlt_k := (spqrMacroIter_spec bs (spqrMacroRem bs bs.length (spqrMInit bs.length) - (k + 1)) hinv0 hnorm0 (Nat.sub_le _ _)).2.2.2.2 (by pm_omega)
        have hiter : spqrMacroIter bs bs.length (spqrMacroRem bs bs.length (spqrMInit bs.length) - k) (spqrMInit bs.length) = spqrMacroStep bs bs.length sk := by
          rw [show spqrMacroRem bs bs.length (spqrMInit bs.length) - k = (spqrMacroRem bs bs.length (spqrMInit bs.length) - (k + 1)) + 1 by pm_omega, spqrMacroIter_succ_right]
        exact detTAt_intro fun c hc => detTAt_step_detTB_end (spqrBody_detTB (spec := spec) (M := M) (p := p) (o + 1) hbBody bs sk hw hBlob hfit hlt_k)
          hc.2 le_rfl (fun _ h => ⟨by pm_omega, hiter.symm ▸ h⟩) rfl rfl le_rfl
      · exact detTAt_intro fun _ h => (hk h.1).elim) (spqrMacroRem bs bs.length (spqrMInit bs.length))
  refine detTAt_intro fun c hS => detTAt_step_detTB_end hLoop0
    ⟨le_rfl, by simp only [Nat.sub_self, spqrMacroIter]; exact ⟨hS.1, hS.2.1, spqrCoreOrErr_of_core hS.2.2.1, hS.2.2.2⟩⟩
    le_rfl (fun _ ⟨_, hL⟩ => by
      simp only [Nat.sub_zero] at hL; rw [hsK_eq_sf] at hL
      exact ⟨hL, by rw [← hsK_eq_sf, hsf_eq_end, hsf_ce_top], by rw [← hsK_eq_sf]; exact hsf_md0⟩) rfl rfl le_rfl

/-! ## 3. Top-level `spqrParseBlock_detTB` (`1,573` instructions) -/

/-- Total step bound of `spqrParseBlock` on input `bs` (with `50 * bs.length` byte slope). -/
@[expose] def spqrParseTimeBound50 (bs : Bytes) : Nat :=
  50 * bs.length + 50000 - match spqrMDecode bs with | some st => spqrV1ListCost st | none => 0

/-- Complete touched `DetTB` specification of `spqrParseBlock w dst o` (`1,573` instructions,
`≤ spqrParseTimeBound50 bs` steps, touching `< hp + 9 * bs.length + 3200`). -/
theorem spqrParseBlock_detTB (dst o : Nat) (hb : BlockAt p o (spqrParseBlock w dst o))
    {hb0 fp hp x q0 : Nat} {m0 : Nat → Nat} {bs : Bytes}
    (hw : 64 ≤ w) (hfp : fp + dst + 1 < hp)
    (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs))
    (hfit : Fits w (hp + 9 * bs.length + 3200)) :
    DetTB (spec := spec) w M p o 1573
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.mem (fp + dst + 1) = x ∧ ∀ a, a < hp → c.data.mem a = m0 a)
      (fun _ c' => c'.data.regs rHpBase = hp ∧ SpqrParseMPost fp hp x q0 m0 bs c')
      (spqrParseTimeBound50 bs) (fun _ => hp + 9 * bs.length + 3200) := by
  obtain ⟨hbPL, hbPost⟩ := blkSplit (oB := o + 1477) (show BlockAt p o ((spqrPrologue w dst o ++ spqrLoop (o + 606)) ++ spqrPostCheck (o + 1477)) by simpa only [spqrParseBlock, List.append_assoc] using hb) (by simp [spqrPrologue_length, spqrLoop_length])
  obtain ⟨hbPro, hbLp⟩ := blkSplit (oB := o + 606) hbPL (by simp [spqrPrologue_length])
  have dPro := spqrPrologue_detTB (spec := spec) (M := M) (q0 := q0) dst o hbPro hw hfp hBlob hfit
  have dLp := spqrLoop_detTB (spec := spec) (M := M) (fp := fp) (q0 := q0) (o + 606) hbLp hw hBlob hfit
  dsimp only at dLp
  have ⟨_, hsf_inv, hsf_end⟩ := spqrMRunAux_fuel_irrel bs bs.length (6 * bs.length) (6 * bs.length) (spqrMInit bs.length) (spqrMInit_inv bs.length)
    (by simp [spqrMInit, spqrMMeasure]) (by simp [spqrMInit, spqrMMeasure])
  have hsf_md0 : (spqrMRunAux bs bs.length (6 * bs.length) (spqrMInit bs.length)).msgDepth = 0 := by pm_omega
  have hsf_ce : (spqrMRunAux bs bs.length (6 * bs.length) (spqrMInit bs.length)).curEnd = bs.length := by
    have hord := hsf_inv.ends_ord; rwa [List.eq_nil_of_length_eq_zero ((validMsgTiers_len hsf_inv.tiers_ok).trans hsf_md0)] at hord
  have hsf_pos : (spqrMRunAux bs bs.length (6 * bs.length) (spqrMInit bs.length)).pos = bs.length := by have := hsf_inv.pos_le; pm_omega
  have dPost := spqrPostCheck_detTB (spec := spec) (M := M) (o + 1477) hbPost fp hp x q0 m0 bs _ rfl hsf_inv hsf_pos hsf_md0 hw hfit
  have hsteps_lp := spqrLoop_steps_le (w := w) bs hw; dsimp only at hsteps_lp
  have htot : (8678 + loopT (fun k => spqrBodyStepBound w bs (spqrMacroIter bs bs.length (spqrMacroRem bs bs.length (spqrMInit bs.length) - (k + 1)) (spqrMInit bs.length))) (spqrMacroRem bs bs.length (spqrMInit bs.length))) + 305 ≤ spqrParseTimeBound50 bs := by
    unfold spqrParseTimeBound50
    set lc := match spqrMDecode bs with | some st => spqrV1ListCost st | none => 0
    change _ + lc ≤ _ at hsteps_lp
    change _ ≤ 50 * bs.length + 50000 - lc
    pm_omega
  exact detTAt_intro fun c0 h0 => detTAt_step_detTB dPro h0 le_rfl (fun c1 h1 =>
    detTAt_step_detTB dLp h1 le_rfl (fun c2 ⟨hL, _, _⟩ =>
      detTAt_step_detTB_end dPost (hL.2.2.1) le_rfl (fun _ h => h) rfl rfl (by pm_omega))
      rfl (by pm_omega) (by pm_omega)) rfl (by pm_omega) (by pm_omega)

end LoopDetProofs

end Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParseLoopDet
