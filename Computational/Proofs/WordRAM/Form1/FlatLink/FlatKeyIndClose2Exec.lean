/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkKiClose -- proof-setup: allow-public-import KiClosePresReg appears in public signature of ki2Phase_exec
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndClose2 -- proof-setup: allow-public-import ki2PreExitCode, ki2Boot2Code, ki2LoadFinCode, ki2RouterCode, ki2SrcCls, ki2SimSrc appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCloseCommon -- proof-setup: allow-public-import evalPhaseAbort, fastShiftLeft1Code, fastShiftRight1Code, kiBank0BakSlot, kiInSlot, regKi* appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCore -- proof-setup: allow-public-import CoupPureQB4, KiCfg, KiProg, KiReg appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly -- proof-setup: allow-public-import RAMPhaseHaltsAt appears in public signature
public import Computational.Proofs.WordRAM.Link.BankedChainExec -- proof-setup: allow-public-import BankGeom, GlobalStateInv, rChain, stageBank, hubBuf1Addr, hubBuf2Addr, sBit appear in public signatures
public import Computational.Proofs.WordRAM.Link.NativePhaseReloc -- proof-setup: allow-public-import linkRegs, CapMode, constBootHeader, queryDispatchCode appear in public signatures
public import Computational.Proofs.WordRAM.Link.NativeRelocCap -- proof-setup: allow-public-import ProgAt, ramExec appear in public signatures
public import Computational.Proofs.WordRAM.Link.RelocCallUnit2 -- proof-setup: allow-public-import relocCallUnit2, relocCallDispPC2 appear in public signatures
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep
import Computational.Proofs.WordRAM.Link.BankedChainLink
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.BankedChainStep
import Computational.Proofs.WordRAM.Link.PqxdhLink1Witness
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink2
import Mathlib.Tactic.Linarith
meta import Lean

/-!
# Flat Multi-Stage 2-Stage `KemShCr` KeyInd Closer — Gadget & Phase Execution (`FlatKeyIndClose2Exec`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Proves execution coupling for `ki2PreExitCode`, `ki2Boot2Code`, `ki2LoadFinCode`, and
`ki2Phase_exec` (via `AutoFlatlinkKiClose.{kiClosePhase_exec, kiClosePhase_primCall_resume}`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndClose2Exec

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


open scoped BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMBinOp RAMCfg RAMCond RAMData RAMInstr RAMMacros
  RAMProgram RAMSnapshot RAMStep ShortAnsAt bitsToNat decodeOrDefault packBits
  ramInstrPreCost ramLoad ramRunPhase ramStep ramStepWithin restrictAnsAt specAnsAt unpackWords
  wordsFor writeWords)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (RAMPhaseHaltsAt)
open _root_.SignalPqxdh (primSpec)
open _root_.SignalPqxdh.Security.Abstract (primAnsBudget ramWireMin)
open _root_.SessionPrim (sessPrimSpec)
open _root_.CryptoVerification.E2E.Abstract (MPrimGA mprimAnsBudget sessPrimAnsBudget)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt liftPred ramExec ramExec_step)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode RAMDataFits
  and_one_eq_zero_iff capReg clsPredTwoSum constBootHeader constBootHeader_exec
  constBootHeader_length copyWordsCode copyWordsCode_exec copyWordsCode_length copyWordsMem
  CopyWordsRegs fR leafBitTag linkRegs packBits_getElem packBits_length packBits_mem_lt
  queryDispatchCode queryDispatchLen regALen regAOut regAPtr regBank regCap0 regCap1 regCap2
  regCap3 regCur regOne regOutLen regOutPtr regPaused regRetIdx regSrcB regStage regTmp1 regTmp2
  regTmp3 regW regZero sysReg_ne unpackWords_congr unpackWords_getElem unpackWords_length
  wordsFor_ge wordsFor_gt_div_of_lt wordsFor_mono writeWords_cons writeWords_in writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advDispFuel advQuerySitesAux
  unpackWords_writeWords_packBits)
open Computational.Proofs.WordRAM.Link.BankedChainLink (decode_sum_inl_cons writeWords_packBits_lt)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom GlobalStateInv bankSz embStage
  hrChain hubBuf1Addr hubBuf2Addr rChain sBit slotBase stageBank)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (relocCallDispPC2 relocCallUnit2)
open Computational.Proofs.WordRAM.Link.TransducerCompose (shortAnsAt_sum_inl_iff)
open Computational.Proofs.WordRAM.Link.PqxdhLink1Witness (shortAnsNonemptyAt_primSpec)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep (DetNonQuery applyConsts
  applyConsts_getElem_of_nodup capDecFall_dnq capReg_val constInstrs constInstrs_dnq
  dnq_branch_eq_true dnq_branch_lt_true dnq_const dnq_jump fA_val fR_val instrNoMemOp instrNoStore
  instrStraightTag instrWrittenRegs reg_ne_of_val reg_not_mem_of_val reg_update_apply
  straightCfgRun straightCfgRun_dnq straightCfgRun_dnq_branch_eq straightCfgRun_dnq_jump
  straightCfgRun_mem straightCfgRun_pc straightCfgRun_queries straightCfgRun_reg_frame
  straightCfgRun_time straightCfgRun_touched straightCfgStep straightRunOK straightStepOK
  sysReg_val writtenRegs)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCore (CoupPureQB4 KiCfg KiProg KiReg
  KiSimOut)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCloseCommon
  (applyConsts_eq_of_not_mem_fst evalPhaseAbort fastShiftLeft1Code fastShiftLeft1Code_exec
  fastShiftLeft1Code_length fastShiftRight1Code kiBank0BakSlot kiInSlot ki_copyRegs_std
  ki_fits_of_lt_64 ki_nodup_of_val_map ki_stageBank_bounds mkGInv_frame_caps regKiFuel
  regKiFuel_val regKiMode regKiMode_val regKiPrimRem regKiPrimRem_val regKiRem0 regKiRem0_val
  regKiRem1 regKiRem1_val regKiSaveOut regKiSaveOut_val regKiSavePh regKiSavePh_val sBit_val
  shr1FromRegCode shr1FromRegCode_exec shr1FromRegCode_length)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkKiClose (KiClosePhaseInv
  KiClosePresReg kiClosePhase_exec kiClosePhase_primCall_resume)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndClose2 (ki2Boot2Code ki2LoadFinCode
  ki2PreExitCode ki2RouterCode ki2SimSrc ki2SrcCls)

local macro "ki2_reg_val" : tactic =>
  `(tactic| (
    simp only [List.map_cons, List.map_nil, List.map_append, List.map_map,
      List.getElem_cons_zero, List.getElem_cons_succ,
      Function.comp_def, writtenRegs, instrWrittenRegs, List.append_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_cons, List.nodup_nil, not_false_eq_true, and_true,
      sysReg_val, capReg_val, fR_val, fA_val, regKiFuel_val, regKiRem0_val, regKiRem1_val,
      regKiPrimRem_val, regKiSaveOut_val, regKiSavePh_val, regKiMode_val,
      sBit_val, embStage, rChain, Fin.val_mk]
    first | decide | ((repeat' apply And.intro) <;> pm_omega)))

local macro "ki2_ne" : tactic => `(tactic| exact reg_ne_of_val (by ki2_reg_val))
local macro "ki2_nm" : tactic => `(tactic| exact reg_not_mem_of_val (by ki2_reg_val))

local macro "ki2_simp_regs" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [straightCfgRun, straightCfgStep, straightRunOK, straightStepOK,
      RAMData.set, RAMBinOp.eval, reg_update_apply, sysReg_val, capReg_val, fR_val,
      regKiFuel_val, regKiRem0_val, regKiRem1_val, regKiPrimRem_val, regKiSaveOut_val,
      regKiSavePh_val, regKiMode_val, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte, $xs,*])

/-! ## §4. 2-Stage Gadget & Unified 3-Phase Execution Specs -/

section GadgetAndPhaseExec

private theorem ki2Router_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w maxTime abortPC basePC : ℕ} {p : KiProg r_A}
    (hProg : ProgAt p basePC (ki2RouterCode abortPC)) (c : KiCfg r_A)
    (hpc : c.pc = basePC) (hZero : c.data.regs regZero = 0) (hOne : c.data.regs regOne = 1)
    (hFitP : Fits w (c.data.regs regKiPrimRem)) (hTime : c.time + 2 ≤ maxTime) :
    if c.data.regs regKiPrimRem = 0 then
      ∃ c' : KiCfg r_A, ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
        c'.pc = abortPC ∧ c'.data = c.data ∧ c'.queries = c.queries ∧ c'.touched = c.touched ∧
        c'.time ≤ c.time + 1
    else
      ∃ c' : KiCfg r_A, ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
        c'.pc = basePC + 2 ∧ c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧
        c'.touched = c.touched ∧ c'.time ≤ c.time + 2 ∧
        c'.data.regs regKiPrimRem = c.data.regs regKiPrimRem - 1 ∧
        (∀ rg, rg ≠ regKiPrimRem → c'.data.regs rg = c.data.regs rg) := by
  have d := capDecFall_dnq (w := w) (maxTime := maxTime) regKiPrimRem regZero regOne c
    hProg hpc hZero hOne (by unfold Fits at hFitP ⊢; pm_omega) hTime
  split_ifs with hZ <;> simp only [hZ, ↓reduceIte] at d
  · exact ⟨_, d.ramExec_eq (spec := spec), rfl, rfl, rfl, rfl, le_rfl⟩
  · exact ⟨_, d.ramExec_eq (spec := spec), rfl, rfl, rfl, rfl, le_rfl,
      by simp [RAMData.set], fun rg hne => by simp [RAMData.set, Function.update_of_ne hne]⟩

private theorem ki2_constCopy_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w maxTime basePC src dst cnt : ℕ} {p : KiProg r_A} (rCnt : KiReg r_A)
    (hCRegs : CopyWordsRegs (r := linkRegs rChain r_A)
      regSrcB regOutPtr rCnt regOne regCur regTmp1 regTmp2)
    (pairs : List (KiReg r_A × ℕ)) (hProgP : ProgAt p basePC (constInstrs pairs))
    (hProgC : ProgAt p (basePC + pairs.length)
      (copyWordsCode regSrcB regOutPtr rCnt regOne regCur regTmp1 regTmp2 (basePC + pairs.length)))
    (hFitP : ∀ kv ∈ pairs, Fits w kv.2) (c : KiCfg r_A) (hpc : c.pc = basePC)
    (hSrc : applyConsts c.data.regs pairs regSrcB = src)
    (hDst : applyConsts c.data.regs pairs regOutPtr = dst)
    (hCnt : applyConsts c.data.regs pairs rCnt = cnt)
    (hOne : applyConsts c.data.regs pairs regOne = 1)
    (hDisj : src + cnt ≤ dst ∨ dst + cnt ≤ src)
    (hFitS : Fits w (src + cnt)) (hFitD : Fits w (dst + cnt))
    (hTime : c.time + pairs.length + 7 * cnt + 2 ≤ maxTime) :
    ∃ c' : KiCfg r_A,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + pairs.length + 8 ∧ c'.data.mem = copyWordsMem c.data.mem src dst cnt ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico src (src + cnt) ∪ Finset.Ico dst (dst + cnt) ∧
      c'.time ≤ c.time + pairs.length + 7 * cnt + 2 ∧
      (∀ rg, rg ∉ ([regCur, regTmp1, regTmp2] : List _) →
        c'.data.regs rg = applyConsts c.data.regs pairs rg) := by
  let cP : KiCfg r_A :=
    ⟨basePC + pairs.length, ⟨applyConsts c.data.regs pairs, c.data.mem⟩,
      c.time + pairs.length, c.queries, c.touched⟩
  have dP : DetNonQuery w p maxTime c cP := constInstrs_dnq pairs c hProgP hpc hFitP (by pm_omega)
  obtain ⟨c', hs, hpc', hMem, hq, hTc, ht, hFr⟩ :=
    copyWordsCode_exec (spec := spec) (w := w) (maxTime := maxTime) hCRegs hProgC cP rfl hOne
      (by dsimp only [cP]; rw [hSrc, hDst, hCnt]; exact hDisj)
      (by dsimp only [cP]; rw [hSrc, hCnt]; exact hFitS)
      (by dsimp only [cP]; rw [hDst, hCnt]; exact hFitD)
      (by dsimp only [cP]; rw [hCnt]; pm_omega)
  exact ⟨c', (dP.ramExec_eq (spec := spec)).trans hs, hpc',
    by rw [hMem]; dsimp only [cP]; rw [hSrc, hDst, hCnt],
    hq, fun a ha => by simpa [hSrc, hDst, hCnt, cP] using hTc ha,
    by dsimp only [cP] at ht; rw [hCnt] at ht; pm_omega,
    fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      exact hFr rg hrg.1 hrg.2.1 hrg.2.2⟩

private theorem ki2_shr1Post_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w maxTime basePC dst : ℕ} {p : KiProg r_A} (hw64 : 64 ≤ w)
    (hPShr : ProgAt p basePC (shr1FromRegCode basePC))
    (hPPost : ProgAt p (basePC + 28) [.const regAPtr dst, .copy regALen regOutLen])
    (c : KiCfg r_A) (hpc : c.pc = basePC)
    (hZ : c.data.regs regZero = 0) (hO : c.data.regs regOne = 1) (hW : c.data.regs regW = w)
    (hOP : c.data.regs regOutPtr = dst) {hd : Bool} {tl : List Bool}
    (hAL : c.data.regs regALen = (hd :: tl).length) (hFitLen : Fits w (hd :: tl).length)
    (hUnp : unpackWords w c.data.mem (c.data.regs regAPtr) (hd :: tl).length = hd :: tl)
    (hMemFits : ∀ k < wordsFor w (hd :: tl).length, c.data.mem (c.data.regs regAPtr + k) < 2 ^ w)
    (hDisj : c.data.regs regAPtr + wordsFor w (hd :: tl).length ≤ dst ∨
      dst + wordsFor w tl.length ≤ c.data.regs regAPtr)
    (hFitA : Fits w (c.data.regs regAPtr + wordsFor w (hd :: tl).length))
    (hFitD : Fits w (dst + wordsFor w tl.length))
    (hTime : c.time + 11 * wordsFor w tl.length + 20 ≤ maxTime) :
    ∃ c' : KiCfg r_A,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 30 ∧ c'.data.regs regAPtr = dst ∧ c'.data.regs regALen = tl.length ∧
      c'.data.mem = writeWords c.data.mem dst (packBits w tl) ∧ c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪
        Finset.Ico (c.data.regs regAPtr) (c.data.regs regAPtr + wordsFor w (hd :: tl).length) ∪
        Finset.Ico dst (dst + wordsFor w tl.length) ∧
      c'.time ≤ c.time + 11 * wordsFor w tl.length + 20 ∧
      (∀ rg, rg ∉ ([regAPtr, regALen, regSrcB, regOutPtr, regOutLen, regStage, regCur, regPaused,
        regTmp1, regTmp2, regTmp3] : List _) → c'.data.regs rg = c.data.regs rg) := by
  obtain ⟨c1, hs1, hpc1, hOL1, hMem1, hq1, hTc1, ht1, hFr1⟩ :=
    shr1FromRegCode_exec (spec := spec) (w := w) (maxTime := maxTime) hw64 hPShr c hpc hZ hO hW
      (by rw [hAL]; simp) (by rw [hAL]; exact hFitLen) (by rw [hAL]; exact hMemFits)
      (by rw [hAL, hOP]; simpa using hDisj) (by rw [hAL]; exact hFitA)
      (by rw [hAL, hOP]; simpa using hFitD) (by rw [hAL]; simp; pm_omega)
  have hOL1' : c1.data.regs regOutLen = tl.length := by rw [hOL1, hAL]; simp
  let post2 : KiProg r_A := [.const regAPtr dst, .copy regALen regOutLen]
  let c' := straightCfgRun post2 c1
  have ht1' : c1.time ≤ c.time + 11 * wordsFor w tl.length + 18 := by
    rw [hAL] at ht1; simp only [List.length_cons, Nat.add_sub_cancel] at ht1; exact ht1
  have dP := straightCfgRun_dnq (w := w) (maxTime := maxTime) post2 c1 hPPost hpc1
    (by simp [post2]; pm_omega) ⟨by simp [straightStepOK]; unfold Fits at hFitD ⊢; pm_omega, trivial, trivial⟩
  refine ⟨c', hs1.trans (dP.ramExec_eq (spec := spec)),
    by rw [straightCfgRun_pc post2 c1 (by simp [post2, instrStraightTag]), hpc1]; rfl,
    by ki2_simp_regs [c', post2], by ki2_simp_regs [c', post2, hOL1'],
    (straightCfgRun_mem post2 c1 (by simp [post2, instrNoStore])).trans
      (by rw [hMem1, hAL, hOP, hUnp]; rfl),
    (straightCfgRun_queries post2 c1).trans hq1,
    fun a ha => by
      have ha1 := hTc1 (by rwa [straightCfgRun_touched post2 c1 (by simp [post2, instrNoMemOp])] at ha)
      rw [hAL, hOP] at ha1; simpa only [List.length_cons, Nat.add_sub_cancel] using ha1,
    by rw [straightCfgRun_time post2 c1 (by simp [post2, instrStraightTag])]; dsimp [post2]; pm_omega,
    fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      exact (straightCfgRun_reg_frame post2 c1 rg
        (by simp [post2, writtenRegs, instrWrittenRegs, hrg])).trans (hFr1 rg (by simp [hrg]))⟩

private theorem ki2_touched_union2 {s : Finset ℕ} {a₁ b₁ a₂ b₂ B : ℕ}
    (hs : ∀ x ∈ s, x < B) (h1 : b₁ ≤ B) (h2 : b₂ ≤ B) :
    ∀ x ∈ s ∪ Finset.Ico a₁ b₁ ∪ Finset.Ico a₂ b₂, x < B := fun x hx => by
  simp only [Finset.mem_union, Finset.mem_Ico] at hx
  rcases hx with (h | ⟨_, _⟩) | ⟨_, _⟩
  · exact hs x h
  · pm_omega
  · pm_omega

set_option maxHeartbeats 600000 in
/-- Execute `ki2PreExitCode` (`83` instrs) on `outBits`. -/
theorem ki2PreExit_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w slotWords n maxTime abortPC subQRetPC basePC : ℕ}
    (G_geom : BankGeom w slotWords) (j : Fin 8) {p : KiProg r_A}
    (hProg : ProgAt p basePC (ki2PreExitCode w slotWords n abortPC subQRetPC basePC))
    (hInBank : 1 + wordsFor w ramWireMin ≤ bankSz w)
    (hSlotIn : 1 + wordsFor w ramWireMin ≤ slotWords) (hSlotN : wordsFor w n ≤ slotWords)
    (hFitN : Fits w n) (c : KiCfg r_A) (hG : GlobalStateInv w c) (hpc : c.pc = basePC)
    {outBits : List Bool} (hFitLen : Fits w outBits.length)
    (hAL : c.data.regs regALen = outBits.length) (hAPGe : stageBank w j ≤ c.data.regs regAPtr)
    (hAPEnd : c.data.regs regAPtr + wordsFor w outBits.length ≤ stageBank w j + bankSz w)
    (hUnp : unpackWords w c.data.mem (c.data.regs regAPtr) outBits.length = outBits)
    (hTime : match outBits with
      | [] => c.time + 1 ≤ maxTime
      | true :: chBits =>
          c.time + 7 * wordsFor w ramWireMin + 12 * wordsFor w chBits.length + 40 ≤ maxTime
      | false :: respBits =>
          if n < respBits.length then c.time + 7 ≤ maxTime
          else c.time + 11 * wordsFor w respBits.length + 30 ≤ maxTime) :
    match outBits with
    | [] =>
        ∃ c' : KiCfg r_A, ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
          GlobalStateInv w c' ∧ c'.pc = abortPC ∧ c'.time ≤ c.time + 1 ∧ c'.queries = c.queries ∧
          c'.data.regs regKiMode = c.data.regs regKiMode
    | true :: chBits =>
        ∃ cEnd : KiCfg r_A, ramExec (spec := spec) w p maxTime c = pure (some (chBits, cEnd)) ∧
          cEnd.data.regs regKiMode = 1 ∧
          (∀ a < 1 + wordsFor w ramWireMin,
            cEnd.data.mem (kiBank0BakSlot w slotWords + a) = c.data.mem a) ∧
          (∀ a, (a < kiBank0BakSlot w slotWords ∨
              kiBank0BakSlot w slotWords + (1 + wordsFor w ramWireMin) ≤ a) →
            (a < hubBuf1Addr w ∨ hubBuf1Addr w + wordsFor w chBits.length ≤ a) →
            cEnd.data.mem a = c.data.mem a) ∧
          (∀ a, cEnd.data.mem a < 2 ^ w) ∧ (∀ a ∈ cEnd.touched, a < 15 * bankSz w) ∧
          cEnd.queries = c.queries ∧
          (∀ rg, rg ∉ ([regKiMode, regAPtr, regALen, regSrcB, regOutPtr, regOutLen, regStage,
            regCur, regPaused, regTmp1, regTmp2, regTmp3] : List _) →
            cEnd.data.regs rg = c.data.regs rg)
    | false :: respBits =>
        if n < respBits.length then
          ∃ c' : KiCfg r_A, ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
            GlobalStateInv w c' ∧ c'.pc = abortPC ∧ c'.time ≤ c.time + 7 ∧ c'.queries = c.queries ∧
            c'.data.regs regKiMode = c.data.regs regKiMode
        else
          ∃ c' : KiCfg r_A, ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
            GlobalStateInv w c' ∧ c'.pc = subQRetPC ∧
            c'.data.regs regAPtr = kiInSlot w slotWords ∧ c'.data.regs regALen = respBits.length ∧
            unpackWords w c'.data.mem (kiInSlot w slotWords) respBits.length = respBits ∧
            (∀ a, (a < kiInSlot w slotWords ∨ kiInSlot w slotWords + wordsFor w respBits.length ≤ a) →
              c'.data.mem a = c.data.mem a) ∧
            c'.queries = c.queries ∧ c'.time ≤ c.time + 11 * wordsFor w respBits.length + 30 ∧
            (∀ rg, rg ∉ ([regAPtr, regALen, regSrcB, regOutPtr, regOutLen, regStage, regCur,
              regPaused, regTmp1, regTmp2, regTmp3] : List _) → c'.data.regs rg = c.data.regs rg) := by
  have hw64 := G_geom.hw_lo; have hw0 : 0 < w := by pm_omega
  have hPow := G_geom.pow_eq; have hSlotHi := G_geom.hSlot_fit
  obtain ⟨hBankGe4, hStageEnd⟩ := ki_stageBank_bounds (w := w) j
  let nW := 1 + wordsFor w ramWireMin
  have hBakGe : 14 * bankSz w ≤ kiBank0BakSlot w slotWords := by unfold kiBank0BakSlot slotBase; pm_omega
  have hBakEnd : kiBank0BakSlot w slotWords + nW ≤ 15 * bankSz w := by
    unfold kiBank0BakSlot slotBase; dsimp [nW]; pm_omega
  have hInGe : 14 * bankSz w ≤ kiInSlot w slotWords := by unfold kiInSlot slotBase; pm_omega
  have hInEnd : kiInSlot w slotWords + slotWords ≤ 15 * bankSz w := by unfold kiInSlot slotBase; pm_omega
  unfold ki2PreExitCode at hProg
  obtain ⟨hP7, hPFPost0⟩ := ProgAt.split_append hProg
  obtain ⟨hP6, hPFShr0⟩ := ProgAt.split_append hP7
  obtain ⟨hP5, hPFPre0⟩ := ProgAt.split_append hP6
  obtain ⟨hP4, hPTPost0⟩ := ProgAt.split_append hP5
  obtain ⟨hP3, hPTShr0⟩ := ProgAt.split_append hP4
  obtain ⟨hP2, hPTSetO0⟩ := ProgAt.split_append hP3
  obtain ⟨hP1, hPTCopy0⟩ := ProgAt.split_append hP2
  obtain ⟨hPHead, hPTPre0⟩ := ProgAt.split_append hP1
  cases outBits with
  | nil =>
      dsimp only at hAL hTime ⊢
      have d := dnq_branch_eq_true (w := w) (maxTime := maxTime) c
        (by rw [hpc]; simpa using hPHead 0 (by simp)) (by rw [hAL, hG.hZero]; rfl) hTime
      exact ⟨_, d.ramExec_eq (spec := spec),
        ⟨hG.hZero, hG.hOne, hG.hW, hG.hMemFits, hG.hTouched, hG.hCapsFit⟩, rfl, le_rfl, rfl, rfl⟩
  | cons hd tl =>
      have hWfPos : 1 ≤ wordsFor w (hd :: tl).length :=
        Nat.succ_le_of_lt (by simpa using wordsFor_gt_div_of_lt hw0 (by simp : 1 ≤ (hd :: tl).length))
      have hBit0 : (c.data.mem (c.data.regs regAPtr)).testBit 0 = hd := by
        have hget := unpackWords_getElem hw0 c.data.mem (c.data.regs regAPtr) (hd :: tl).length 0 (by simp)
        simp only [Nat.zero_div, Nat.zero_mod, Nat.add_zero] at hget
        have h0 : (unpackWords w c.data.mem (c.data.regs regAPtr) (hd :: tl).length)[0]? = some hd := by
          rw [hUnp]; rfl
        have h1 : (unpackWords w c.data.mem (c.data.regs regAPtr) (hd :: tl).length)[0]? =
            some ((unpackWords w c.data.mem (c.data.regs regAPtr) (hd :: tl).length)[0]'(by
              rw [unpackWords_length hw0]; simp)) := List.getElem?_eq_getElem _
        rw [← hget]; exact Option.some.inj (h1.symm.trans h0)
      have hFitAnd1 : Fits w (c.data.mem (c.data.regs regAPtr) &&& 1) :=
        Nat.lt_of_le_of_lt Nat.and_le_right (ki_fits_of_lt_64 hw64 (by decide))
      have hT4 : c.time + 4 ≤ maxTime := by
        cases hd <;> dsimp only at hTime <;> [split_ifs at hTime <;> pm_omega; pm_omega]
      let w0 := c.data.mem (c.data.regs regAPtr)
      let head3 : KiProg r_A :=
        [.branch (.eq regALen regZero) abortPC, .load regTmp1 regAPtr, .bin .and regTmp1 regTmp1 regOne]
      have hHead3OK : straightRunOK w head3 c := by
        ki2_simp_regs [head3, hAL, hG.hZero, hG.hOne]; exact ⟨by simp, trivial, hFitAnd1, trivial⟩
      let c3 := straightCfgRun head3 c
      have hC3_fr : ∀ rg, rg ≠ regTmp1 → c3.data.regs rg = c.data.regs rg := fun rg hne =>
        straightCfgRun_reg_frame head3 c rg (by simp [head3, writtenRegs, instrWrittenRegs, hne])
      have hT1_3 : c3.data.regs regTmp1 = w0 &&& 1 := by ki2_simp_regs [c3, head3, hG.hOne, w0]
      have hTcC3 : ∀ a ∈ c3.touched, a < 15 * bankSz w := fun a ha => by
        simp only [c3, head3, straightCfgRun, straightCfgStep, Finset.mem_insert] at ha
        rcases ha with rfl | haC; pm_omega; exact hG.hTouched a haC
      have hC3_m : c3.data.mem = c.data.mem := straightCfgRun_mem head3 c (by simp [head3, instrNoStore])
      have hC3_q : c3.queries = c.queries := straightCfgRun_queries head3 c
      have hC3_t : c3.time = c.time + 3 := straightCfgRun_time head3 c (by simp [head3, instrStraightTag])
      cases hd with
      | true =>
          dsimp only at hTime ⊢
          have hAnd1Ne : w0 &&& 1 ≠ 0 :=
            fun h => absurd ((and_one_eq_zero_iff w0).1 h) (by rw [hBit0]; decide)
          have dHead4 := straightCfgRun_dnq (w := w) (maxTime := maxTime)
            (head3 ++ [.branch (.eq regTmp1 regZero) (basePC + 48)]) c hPHead hpc
            (by simp [head3]; pm_omega)
            (by ki2_simp_regs [head3, List.cons_append, List.nil_append, hAL, hG.hZero, hG.hOne]
                exact ⟨by simp, trivial, hFitAnd1, hAnd1Ne, trivial⟩)
          let c4 := straightCfgRun (head3 ++ [.branch (.eq regTmp1 regZero) (basePC + 48)]) c
          have hc4_eq : c4 = ⟨basePC + 4, c3.data, c.time + 4, c.queries, c3.touched⟩ := by
            dsimp only [c4, c3, head3, List.cons_append, List.nil_append, straightCfgRun,
              straightCfgStep]; rw [hpc]
          let pT4 : List (KiReg r_A × ℕ) :=
            [(regKiMode, 1), (regSrcB, 0), (regOutPtr, kiBank0BakSlot w slotWords), (regTmp3, nW)]
          have hND4 : (pT4.map Prod.fst).Nodup := ki_nodup_of_val_map (by simp only [pT4]; ki2_reg_val)
          have hCRegs : CopyWordsRegs (r := linkRegs rChain r_A)
              regSrcB regOutPtr regTmp3 regOne regCur regTmp1 regTmp2 :=
            ⟨sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide),
             sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide),
             sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide),
             sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide)⟩
          obtain ⟨c9, hs9, hpc9, hMem9, hq9, hTc9, ht9, hFr9⟩ :=
            ki2_constCopy_exec (spec := spec) (maxTime := maxTime)
              (src := 0) (dst := kiBank0BakSlot w slotWords) (cnt := nW) regTmp3 hCRegs pT4
              (by simpa [pT4, constInstrs, nW] using hPTPre0) (by simpa [pT4, Nat.add_assoc] using hPTCopy0)
              (fun kv hkv => by
                simp only [pT4, List.mem_cons, List.not_mem_nil, or_false] at hkv
                rcases hkv with rfl | rfl | rfl | rfl
                · exact ki_fits_of_lt_64 hw64 (by dsimp; decide)
                · exact Nat.two_pow_pos w
                · unfold Fits; pm_omega
                · unfold Fits; dsimp [nW]; pm_omega)
              c4 (by rw [hc4_eq])
              (by simpa [pT4] using applyConsts_getElem_of_nodup c4.data.regs pT4 1 (by simp [pT4]) hND4)
              (by simpa [pT4] using applyConsts_getElem_of_nodup c4.data.regs pT4 2 (by simp [pT4]) hND4)
              (by simpa [pT4] using applyConsts_getElem_of_nodup c4.data.regs pT4 3 (by simp [pT4]) hND4)
              ((applyConsts_eq_of_not_mem_fst _ pT4 regOne (by simp only [pT4]; ki2_nm)).trans
                (by rw [hc4_eq]; exact (hC3_fr regOne (by ki2_ne)).trans hG.hOne))
              (Or.inl (by dsimp [nW]; pm_omega)) (by unfold Fits; dsimp [nW]; pm_omega)
              (by unfold Fits; pm_omega) (by rw [hc4_eq]; dsimp [pT4, nW]; pm_omega)
          let c10 : KiCfg r_A :=
            ⟨basePC + 17, c9.data.set regOutPtr (hubBuf1Addr w), c9.time + 1, c9.queries, c9.touched⟩
          have d10 : DetNonQuery w p maxTime c9 c10 := by
            simpa [c10, hpc9, pT4, Nat.add_assoc] using dnq_const (w := w) (maxTime := maxTime) c9
              (by rw [hpc9]; simpa [pT4, copyWordsCode_length, Nat.add_assoc] using hPTSetO0 0 (by simp))
              (by unfold Fits hubBuf1Addr; pm_omega)
              (by rw [hc4_eq] at ht9; dsimp [pT4, nW] at ht9; pm_omega)
          have hFrC10 : ∀ rg,
              rg ∉ ([regKiMode, regSrcB, regOutPtr, regCur, regTmp1, regTmp2, regTmp3] : List _) →
              c10.data.regs rg = c.data.regs rg := fun rg hrg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
            refine (by simp [c10, RAMData.set, Function.update_of_ne hrg.2.2.1] :
              c10.data.regs rg = c9.data.regs rg).trans
              ((hFr9 rg (by simp [hrg])).trans ((applyConsts_eq_of_not_mem_fst _ pT4 rg
                (by simp [pT4, hrg])).trans ?_))
            rw [hc4_eq]; exact hC3_fr rg hrg.2.2.2.2.1
          have hAP10 : c10.data.regs regAPtr = c.data.regs regAPtr := hFrC10 regAPtr (by ki2_nm)
          have hMem10_eq : c10.data.mem = copyWordsMem c.data.mem 0 (kiBank0BakSlot w slotWords) nW := by
            change c9.data.mem = _; rw [hMem9, hc4_eq, hC3_m]
          have hMem10_stage : ∀ a, stageBank w j ≤ a → a < stageBank w j + bankSz w →
              c10.data.mem a = c.data.mem a := fun a h1 h2 => by
            rw [hMem10_eq]; unfold copyWordsMem
            simp only [show ¬(kiBank0BakSlot w slotWords ≤ a ∧ a < kiBank0BakSlot w slotWords + nW)
              by pm_omega, ↓reduceIte]
          have hWfTlLe : wordsFor w tl.length ≤ bankSz w :=
            le_trans (wordsFor_mono w (by simp : tl.length ≤ (true :: tl).length)) (by pm_omega)
          obtain ⟨hPTPost2, hPTHalt⟩ := ProgAt.split_append
            (s₁ := [.const regAPtr (hubBuf1Addr w), .copy regALen regOutLen])
            (s₂ := [.halt regAPtr regALen])
            (by simpa [copyWordsCode_length, shr1FromRegCode_length, Nat.add_assoc] using hPTPost0)
          obtain ⟨c13, hs13, hpc13, hAP13, hAL13, hMem13, hq13, hTc13, ht13, hFr13⟩ :=
            ki2_shr1Post_exec (spec := spec) (maxTime := maxTime) hw64
              (by simpa [copyWordsCode_length, Nat.add_assoc] using hPTShr0) hPTPost2 c10 rfl
              ((hFrC10 regZero (by ki2_nm)).trans hG.hZero)
              ((hFrC10 regOne (by ki2_nm)).trans hG.hOne)
              ((hFrC10 regW (by ki2_nm)).trans hG.hW) (by simp [c10, RAMData.set])
              ((hFrC10 regALen (by ki2_nm)).trans hAL) hFitLen
              (by rw [hAP10]; exact (unpackWords_congr w (c.data.regs regAPtr) (true :: tl).length
                fun u hu => hMem10_stage _ (by pm_omega) (by pm_omega)).trans hUnp)
              (fun k hk => by rw [hAP10, hMem10_stage _ (by pm_omega) (by pm_omega)]; exact hG.hMemFits _)
              (Or.inl (by rw [hAP10]; unfold hubBuf1Addr; pm_omega))
              (by rw [hAP10]; unfold Fits; pm_omega) (by unfold Fits hubBuf1Addr; pm_omega)
              (by rw [hc4_eq] at ht9; dsimp [c10, pT4, nW] at ht9 ⊢; pm_omega)
          have ht13' : c13.time ≤ c.time + 7 * wordsFor w ramWireMin + 11 * wordsFor w tl.length + 38 := by
            rw [hc4_eq] at ht9; dsimp [c10, pT4, nW] at ht9 ht13; pm_omega
          let cEnd : KiCfg r_A :=
            ⟨c13.pc, c13.data, c13.time + 1 + wordsFor w tl.length, c13.queries,
              c13.touched ∪ Finset.Ico (hubBuf1Addr w) (hubBuf1Addr w + wordsFor w tl.length)⟩
          have hsHalt : ramExec (spec := spec) w p maxTime c13 = pure (some (tl, cEnd)) := by
            rw [ramExec_step w p maxTime c13 (by pm_omega)]
            have hp2 : p[basePC + 47]? = some (.halt regAPtr regALen) := by
              simpa [Nat.add_assoc] using hPTHalt 0 (by simp)
            have hUnp13 : unpackWords w c13.data.mem (hubBuf1Addr w) tl.length = tl := by
              rw [hMem13, unpackWords_writeWords_packBits hw0]
            have hFitH : Fits w (hubBuf1Addr w + wordsFor w tl.length) := by
              unfold Fits hubBuf1Addr; pm_omega
            have hLeT : c13.time + (1 + wordsFor w tl.length) ≤ maxTime := by pm_omega
            unfold ramStepWithin ramStep
            simp only [hpc13, hp2, ramInstrPreCost, hAL13, hAP13, hFitH, hUnp13, cEnd, Nat.add_assoc,
              hLeT, ↓reduceIte, pure_bind]
          have hTcC10 : ∀ a ∈ c10.touched, a < 15 * bankSz w := fun a ha =>
            ki2_touched_union2 (fun x hx => hTcC3 x (by rw [hc4_eq] at hx; exact hx))
              (by dsimp [nW]; pm_omega) (by pm_omega) a (hTc9 ha)
          refine ⟨cEnd,
            (dHead4.ramExec_eq (spec := spec)).trans
              (hs9.trans ((d10.ramExec_eq (spec := spec)).trans (hs13.trans hsHalt))),
            (hFr13 regKiMode (by ki2_nm)).trans (by
              change Function.update c9.data.regs regOutPtr (hubBuf1Addr w) regKiMode = 1
              rw [Function.update_of_ne (by ki2_ne), hFr9 regKiMode (by ki2_nm)]
              exact applyConsts_getElem_of_nodup c4.data.regs pT4 0 (by simp [pT4]) hND4),
            fun a ha => by
              change c13.data.mem _ = _
              rw [hMem13, writeWords_out _ _ _ _ (by rw [packBits_length hw0]; unfold hubBuf1Addr; pm_omega),
                hMem10_eq]
              unfold copyWordsMem
              simp only [show kiBank0BakSlot w slotWords ≤ kiBank0BakSlot w slotWords + a ∧
                  kiBank0BakSlot w slotWords + a < kiBank0BakSlot w slotWords + nW by
                dsimp [nW]; pm_omega, and_self, ↓reduceIte, Nat.add_sub_cancel_left, Nat.zero_add],
            fun a hOutBak hOutHub => by
              change c13.data.mem _ = _
              rw [hMem13, writeWords_out _ _ _ _ (by rw [packBits_length hw0]; exact hOutHub), hMem10_eq]
              unfold copyWordsMem
              simp only [show ¬(kiBank0BakSlot w slotWords ≤ a ∧ a < kiBank0BakSlot w slotWords + nW) by
                dsimp [nW]; pm_omega, ↓reduceIte],
            fun a => by
              change c13.data.mem a < 2 ^ w; rw [hMem13]
              refine writeWords_packBits_lt
                (fun b => by rw [hMem10_eq]; unfold copyWordsMem; split_ifs <;> exact hG.hMemFits _) _ _ a,
            fun a ha => by
              simp only [cEnd, Finset.mem_union, Finset.mem_Ico] at ha
              rcases ha with ha13 | ⟨_, hHi⟩
              · exact ki2_touched_union2 hTcC10 (by rw [hAP10]; pm_omega)
                  (by unfold hubBuf1Addr; pm_omega) a (hTc13 ha13)
              · unfold hubBuf1Addr at hHi; pm_omega,
            by change c13.queries = _; rw [hq13]; dsimp [c10]; rw [hq9, hc4_eq],
            fun rg hrg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
              exact (hFr13 rg (by simp [hrg])).trans (hFrC10 rg (by simp [hrg]))⟩
      | false =>
          dsimp only at hTime ⊢
          have hAnd1Eq : w0 &&& 1 = 0 := (and_one_eq_zero_iff w0).2 hBit0
          have dHead4 := straightCfgRun_dnq_branch_eq (w := w) (maxTime := maxTime)
            head3 regTmp1 regZero c hPHead hpc (by simp [head3]; pm_omega) hHead3OK
            (by rw [hT1_3, hC3_fr regZero (by ki2_ne), hG.hZero]; exact hAnd1Eq)
          let c4 : KiCfg r_A := ⟨basePC + 48, c3.data, c3.time + 1, c3.queries, c3.touched⟩
          have hFitTl : Fits w tl.length := by unfold Fits at hFitLen ⊢; simp at hFitLen; pm_omega
          have hT7 : c.time + 7 ≤ maxTime := by split_ifs at hTime <;> pm_omega
          let fPre2 : KiProg r_A := [.bin .sub regTmp2 regALen regOne, .const regTmp1 n]
          obtain ⟨hPFPre2, hPFPreRest⟩ := ProgAt.split_append (s₁ := fPre2)
            (s₂ := [.branch (.lt regTmp1 regTmp2) abortPC, .const regOutPtr (kiInSlot w slotWords)])
            (by simpa [fPre2, copyWordsCode_length, shr1FromRegCode_length, Nat.add_assoc] using hPFPre0)
          let c6 := straightCfgRun fPre2 c4
          have dFPre2 := straightCfgRun_dnq (w := w) (maxTime := maxTime) fPre2 c4 hPFPre2 rfl
            (by simp [fPre2, c4]; pm_omega)
            ⟨by simp [straightStepOK, RAMBinOp.eval, c4, hC3_fr regALen (by ki2_ne),
              hC3_fr regOne (by ki2_ne), hAL, hG.hOne, hFitTl], hFitN, trivial⟩
          have hT1_6 : c6.data.regs regTmp1 = n := by ki2_simp_regs [c6, fPre2]
          have hT2_6 : c6.data.regs regTmp2 = tl.length := by
            ki2_simp_regs [c6, fPre2, c4, hC3_fr regALen (by ki2_ne), hC3_fr regOne (by ki2_ne),
              hAL, hG.hOne]; simp
          have hFrC6 : ∀ rg, rg ∉ ([regTmp1, regTmp2] : List _) → c6.data.regs rg = c.data.regs rg :=
            fun rg hrg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
              exact (straightCfgRun_reg_frame fPre2 c4 rg
                (by simp [fPre2, writtenRegs, instrWrittenRegs, hrg])).trans (hC3_fr rg hrg.1)
          have hC6_pc : c6.pc = basePC + 50 := by
            rw [straightCfgRun_pc fPre2 c4 (by simp [fPre2, instrStraightTag])]; rfl
          have hC6_t : c6.time = c.time + 6 := by
            rw [straightCfgRun_time fPre2 c4 (by simp [fPre2, instrStraightTag])]; dsimp [c4, fPre2]; pm_omega
          have hC6_m : c6.data.mem = c.data.mem :=
            (straightCfgRun_mem fPre2 c4 (by simp [fPre2, instrNoStore])).trans hC3_m
          have hC6_q : c6.queries = c.queries := (straightCfgRun_queries fPre2 c4).trans hC3_q
          have hC6_tc : c6.touched = c3.touched :=
            straightCfgRun_touched fPre2 c4 (by simp [fPre2, instrNoMemOp])
          split_ifs with hGt
          · have d7 := dnq_branch_lt_true (w := w) (maxTime := maxTime) c6
              (by rw [hC6_pc]; simpa [fPre2, Nat.add_assoc] using hPFPreRest 0 (by simp))
              (by rw [hT1_6, hT2_6]; exact hGt) (by pm_omega)
            have hG7 : GlobalStateInv w ⟨abortPC, c6.data, c6.time + 1, c6.queries, c6.touched⟩ :=
              mkGInv_frame_caps hG hFrC6 (by ki2_nm) (by ki2_nm) (by ki2_nm) (fun cls => by ki2_nm)
                (fun a => by rw [hC6_m]; exact hG.hMemFits a) (fun a ha => hTcC3 a (hC6_tc ▸ ha))
            exact ⟨_, (dHead4.trans (dFPre2.trans d7)).ramExec_eq (spec := spec), hG7, rfl,
              by dsimp; pm_omega, hC6_q, hFrC6 regKiMode (by ki2_nm)⟩
          · simp only [hGt, ↓reduceIte] at hTime
            have hWfTlSlot : wordsFor w tl.length ≤ slotWords :=
              le_trans (wordsFor_mono w (Nat.le_of_not_lt hGt)) hSlotN
            let fPreTail : KiProg r_A :=
              [.branch (.lt regTmp1 regTmp2) abortPC, .const regOutPtr (kiInSlot w slotWords)]
            let c8 := straightCfgRun fPreTail c6
            have d8 := straightCfgRun_dnq (w := w) (maxTime := maxTime) fPreTail c6
              (by simpa [fPre2, Nat.add_assoc] using hPFPreRest) hC6_pc (by simp [fPreTail]; pm_omega)
              ⟨by simp [straightStepOK, hT1_6, hT2_6]; pm_omega, by simp [straightStepOK, Fits]; pm_omega,
                trivial⟩
            have hFrC8 : ∀ rg, rg ∉ ([regOutPtr, regTmp1, regTmp2] : List _) →
                c8.data.regs rg = c.data.regs rg := fun rg hrg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
              exact (straightCfgRun_reg_frame fPreTail c6 rg
                (by simp [fPreTail, writtenRegs, instrWrittenRegs, hrg])).trans
                (hFrC6 rg (by simp [hrg]))
            have hAP8 : c8.data.regs regAPtr = c.data.regs regAPtr := hFrC8 regAPtr (by ki2_nm)
            have hC8_m : c8.data.mem = c.data.mem :=
              (straightCfgRun_mem fPreTail c6 (by simp [fPreTail, instrNoStore])).trans hC6_m
            have hC8_t : c8.time = c.time + 8 := by
              rw [straightCfgRun_time fPreTail c6 (by simp [fPreTail, instrStraightTag])]
              dsimp [fPreTail]; pm_omega
            obtain ⟨hPFPost2, hPFJmp⟩ := ProgAt.split_append
              (s₁ := [.const regAPtr (kiInSlot w slotWords), .copy regALen regOutLen])
              (s₂ := [.jump subQRetPC])
              (by simpa [copyWordsCode_length, shr1FromRegCode_length, Nat.add_assoc] using hPFPost0)
            obtain ⟨c11, hs11, hpc11, hAP11, hAL11, hMem11, hq11, hTc11, ht11, hFr11⟩ :=
              ki2_shr1Post_exec (spec := spec) (maxTime := maxTime) hw64
                (by simpa [copyWordsCode_length, shr1FromRegCode_length, Nat.add_assoc] using hPFShr0)
                hPFPost2 c8
                (by rw [straightCfgRun_pc fPreTail c6 (by simp [fPreTail, instrStraightTag]), hC6_pc]; rfl)
                ((hFrC8 regZero (by ki2_nm)).trans hG.hZero)
                ((hFrC8 regOne (by ki2_nm)).trans hG.hOne)
                ((hFrC8 regW (by ki2_nm)).trans hG.hW) (by ki2_simp_regs [c8, fPreTail])
                ((hFrC8 regALen (by ki2_nm)).trans hAL) hFitLen
                (by rw [hAP8, hC8_m, hUnp]) (fun _ _ => by rw [hC8_m]; exact hG.hMemFits _)
                (Or.inl (by rw [hAP8]; pm_omega)) (by rw [hAP8]; unfold Fits; pm_omega)
                (by unfold Fits; pm_omega) (by pm_omega)
            have dJmp := dnq_jump (w := w) (maxTime := maxTime) c11
              (by rw [hpc11]; simpa [Nat.add_assoc] using hPFJmp 0 (by simp)) (by pm_omega)
            have hFr12 : ∀ rg, rg ∉ ([regAPtr, regALen, regSrcB, regOutPtr, regOutLen, regStage,
                regCur, regPaused, regTmp1, regTmp2, regTmp3] : List _) →
                c11.data.regs rg = c.data.regs rg := fun rg hrg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
              exact (hFr11 rg (by simp [hrg])).trans (hFrC8 rg (by simp [hrg]))
            have hC11_m : c11.data.mem = writeWords c.data.mem (kiInSlot w slotWords) (packBits w tl) := by
              rwa [hC8_m] at hMem11
            have hTcC8 : ∀ a ∈ c8.touched, a < 15 * bankSz w := fun a ha =>
              hTcC3 a (by rwa [straightCfgRun_touched fPreTail c6 (by simp [fPreTail, instrNoMemOp]),
                hC6_tc] at ha)
            have hG12 : GlobalStateInv w ⟨subQRetPC, c11.data, c11.time + 1, c11.queries, c11.touched⟩ :=
              mkGInv_frame_caps hG hFr12 (by ki2_nm) (by ki2_nm) (by ki2_nm) (fun cls => by ki2_nm)
                (fun a => by rw [hC11_m]; exact writeWords_packBits_lt hG.hMemFits _ _ a)
                (fun a ha => ki2_touched_union2 hTcC8 (by rw [hAP8]; pm_omega) (by pm_omega) a (hTc11 ha))
            exact ⟨_, ((dHead4.trans (dFPre2.trans d8)).ramExec_eq (spec := spec)).trans
                (hs11.trans (dJmp.ramExec_eq (spec := spec))),
              hG12, rfl, hAP11, hAL11, by rw [hC11_m, unpackWords_writeWords_packBits hw0],
              fun a hOut => by rw [hC11_m, writeWords_out _ _ _ _ (by rw [packBits_length hw0]; exact hOut)],
              by change c11.queries = _; rw [hq11, straightCfgRun_queries, hC6_q],
              by dsimp; pm_omega, hFr12⟩

set_option maxHeartbeats 800000 in
/-- Execute Stage-2 boot (`constBootHeader` + `seg0` + `ki2Boot2Code`, `43` instrs). -/
theorem ki2Boot2_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w slotWords maxTime bootPC loadFinPC abortPC qFuel₂ qPrimR cExec : ℕ}
    (j : Fin 8) (G_geom : BankGeom w slotWords) {p : KiProg r_A}
    (hPBoot : ProgAt p 0 (constBootHeader w (qPrimR + cExec) cExec 0 0))
    (hPSeg0 : ProgAt p 6 [.const regW w, .jump bootPC])
    (hPKiBoot : ProgAt p bootPC (ki2Boot2Code w slotWords j qFuel₂ loadFinPC abortPC bootPC))
    (hQF : Fits w qFuel₂) (hCap0 : Fits w (qPrimR + cExec)) (hCap1 : Fits w cExec)
    (hInBank : 1 + wordsFor w ramWireMin ≤ bankSz w)
    (hSlotIn : 1 + wordsFor w ramWireMin ≤ slotWords)
    {snap : RAMSnapshot (linkRegs rChain r_A)} (hSnapMem : ∀ a, snap.data.mem a < 2 ^ w)
    (hSnapTc : ∀ a ∈ snap.touched, a < 15 * bankSz w)
    {xBits : List Bool} (hXLen : xBits.length ≤ ramWireMin) {c₀ : KiCfg r_A}
    (hLoad : ramLoad w snap xBits = some c₀) (hTime : 21 * wordsFor w ramWireMin + 64 ≤ maxTime) :
    match snap.data.regs regKiMode with
    | 0 =>
        ∃ c' : KiCfg r_A, ramExec (spec := spec) w p maxTime c₀ = ramExec (spec := spec) w p maxTime c' ∧
          GlobalStateInv w c' ∧ c'.pc = loadFinPC ∧ c'.queries = 0 ∧
          c'.time ≤ 7 * wordsFor w ramWireMin + 30 ∧ c'.data.regs regKiFuel = qFuel₂ ∧
          (∀ cls : Fin 4, c'.data.regs (capReg cls) = (![qPrimR + cExec, cExec, 0, 0] : Fin 4 → ℕ) cls) ∧
          c'.data.mem (kiInSlot w slotWords) = xBits.length ∧
          unpackWords w c'.data.mem (kiInSlot w slotWords + 1) xBits.length = xBits ∧
          (∀ a, 1 + wordsFor w ramWireMin ≤ a →
            (a < kiInSlot w slotWords ∨ kiInSlot w slotWords + (1 + wordsFor w ramWireMin) ≤ a) →
            c'.data.mem a = snap.data.mem a) ∧
          (∀ rg, rg ∉ ([regZero, regOne, regW, capReg 0, capReg 1, capReg 2, capReg 3, regKiFuel,
            regSrcB, regOutPtr, regOutLen, regCur, regTmp1, regTmp2] : List _) →
            c'.data.regs rg = snap.data.regs rg)
    | 1 =>
        ∃ c' : KiCfg r_A, ramExec (spec := spec) w p maxTime c₀ = ramExec (spec := spec) w p maxTime c' ∧
          GlobalStateInv w c' ∧ c'.pc = bootPC + 43 ∧ c'.queries = 0 ∧
          c'.time ≤ 21 * wordsFor w ramWireMin + 64 ∧ c'.data.regs regKiFuel = qFuel₂ ∧
          c'.data.regs regBank = stageBank w j ∧ c'.data.regs regKiSavePh = 0 ∧
          (∀ cls : Fin 4, c'.data.regs (capReg cls) = (![qPrimR + cExec, cExec, 0, 0] : Fin 4 → ℕ) cls) ∧
          c'.data.mem (kiInSlot w slotWords) = xBits.length ∧
          unpackWords w c'.data.mem (kiInSlot w slotWords + 1) xBits.length = xBits ∧
          (∀ u < 1 + wordsFor w ramWireMin, c'.data.mem u = snap.data.mem (kiBank0BakSlot w slotWords + u)) ∧
          (∀ u < bankSz w, c'.data.mem (stageBank w j + u) =
            (writeWords (fun k => snap.data.mem (stageBank w j + k)) 0 (xBits.length :: packBits w xBits)) u) ∧
          (∀ a, 1 + wordsFor w ramWireMin ≤ a →
            (a < stageBank w j ∨ stageBank w j + bankSz w ≤ a) →
            (a < kiInSlot w slotWords ∨ kiInSlot w slotWords + (1 + wordsFor w ramWireMin) ≤ a) →
            c'.data.mem a = snap.data.mem a) ∧
          (∀ rg, rg ∉ ([regZero, regOne, regW, capReg 0, capReg 1, capReg 2, capReg 3, regKiFuel,
            regBank, regKiSavePh, regSrcB, regOutPtr, regOutLen, regCur, regTmp1, regTmp2,
            regTmp3] : List _) → c'.data.regs rg = snap.data.regs rg)
    | _ + 2 =>
        ∃ c' : KiCfg r_A, ramExec (spec := spec) w p maxTime c₀ = ramExec (spec := spec) w p maxTime c' ∧
          GlobalStateInv w c' ∧ c'.pc = abortPC ∧ c'.queries = 0 ∧
          c'.time ≤ 7 * wordsFor w ramWireMin + 32 := by
  have hw64 := G_geom.hw_lo; have hw192 := G_geom.hw_hi; have hw0 : 0 < w := by pm_omega
  have hPow := G_geom.pow_eq; have hSlotHi := G_geom.hSlot_fit
  obtain ⟨hStageGe4, hStageEnd⟩ := ki_stageBank_bounds (w := w) j
  let nW := 1 + wordsFor w ramWireMin
  have hInGe : 14 * bankSz w ≤ kiInSlot w slotWords := by unfold kiInSlot slotBase; pm_omega
  have hInEnd : kiInSlot w slotWords + nW ≤ 15 * bankSz w := by
    unfold kiInSlot slotBase; dsimp [nW]; pm_omega
  have hBakGe : kiInSlot w slotWords + nW ≤ kiBank0BakSlot w slotWords := by
    unfold kiInSlot kiBank0BakSlot slotBase; dsimp [nW]; pm_omega
  have hBakEnd : kiBank0BakSlot w slotWords + nW ≤ 15 * bankSz w := by
    unfold kiBank0BakSlot slotBase; dsimp [nW]; pm_omega
  obtain ⟨hpc0, ht0, hq0, hRegs0, hMem0, hTc0⟩ :
      c₀.pc = 0 ∧ c₀.time = 0 ∧ c₀.queries = 0 ∧ c₀.data.regs = snap.data.regs ∧
      c₀.data.mem = writeWords snap.data.mem 0 (xBits.length :: packBits w xBits) ∧
      c₀.touched = snap.touched ∪ Finset.range (1 + wordsFor w xBits.length) := by
    unfold ramLoad at hLoad; dsimp only at hLoad; split_ifs at hLoad; cases hLoad
    exact ⟨rfl, rfl, rfl, rfl, rfl, by simp [packBits_length hw0, Nat.add_comm]⟩
  have hMem0Fits : ∀ a, c₀.data.mem a < 2 ^ w := fun a => by
    rw [hMem0, writeWords_cons]; refine writeWords_packBits_lt (fun b => ?_) _ _ a
    by_cases hb : b = 0
    · subst hb; rw [Function.update_self]
      have : ramWireMin < 2 ^ 64 := by unfold ramWireMin; decide
      exact ki_fits_of_lt_64 hw64 (by pm_omega)
    · rw [Function.update_of_ne hb]; exact hSnapMem b
  have hTc0Lt : ∀ a ∈ c₀.touched, a < 15 * bankSz w := fun a ha => by
    rw [hTc0] at ha; simp only [Finset.mem_union, Finset.mem_range] at ha
    rcases ha with haS | _; exact hSnapTc a haS; have := wordsFor_mono w hXLen; pm_omega
  obtain ⟨c1, hs1, hpc1, hMem1, hq1, hTc1, ht1, hZ1, hO1, hC0', hC1', hC2', hC3', hFr1⟩ :=
    constBootHeader_exec (spec := spec) (w := w) (maxTime := maxTime) (by pm_omega) hPBoot c₀ hpc0 (by pm_omega)
  have hFitW : Fits w w := ki_fits_of_lt_64 hw64 (by pm_omega)
  have hCapEq1 : ∀ cls : Fin 4, c1.data.regs (capReg cls) = (![qPrimR + cExec, cExec, 0, 0] : Fin 4 → ℕ) cls :=
    fun cls => by
      fin_cases cls
      · change c1.data.regs regCap0 = qPrimR + cExec; rw [hC0']; unfold Fits at hCap0; pm_omega
      · change c1.data.regs regCap1 = cExec; rw [hC1']; unfold Fits at hCap1; pm_omega
      · change c1.data.regs regCap2 = 0; rw [hC2']; simp
      · change c1.data.regs regCap3 = 0; rw [hC3']; simp
  let c3 : KiCfg r_A := ⟨bootPC, c1.data.set regW w, c1.time + 2, c1.queries, c1.touched⟩
  have dSeg0 : DetNonQuery w p maxTime c1 c3 := by
    simpa [c3, straightCfgRun, straightCfgStep, Nat.add_assoc] using
      straightCfgRun_dnq_jump (w := w) (maxTime := maxTime) [.const regW w] c1 hPSeg0 hpc1
        (by simp; pm_omega) ⟨hFitW, trivial⟩
  unfold ki2Boot2Code at hPKiBoot
  obtain ⟨hB6, hBSetEnd0⟩ := ProgAt.split_append hPKiBoot
  obtain ⟨hB5, hBCopy3_0⟩ := ProgAt.split_append hB6
  obtain ⟨hB4, hBPrep3_0⟩ := ProgAt.split_append hB5
  obtain ⟨hB3, hBCopy2_0⟩ := ProgAt.split_append hB4
  obtain ⟨hB2, hBPrep2_0⟩ := ProgAt.split_append hB3
  obtain ⟨hB1, hBDisp0⟩ := ProgAt.split_append hB2
  obtain ⟨hBPre1, hBCopy1_0⟩ := ProgAt.split_append hB1
  let p4 : List (KiReg r_A × ℕ) :=
    [(regKiFuel, qFuel₂), (regSrcB, 0), (regOutPtr, kiInSlot w slotWords), (regOutLen, nW)]
  have hND4 : (p4.map Prod.fst).Nodup := ki_nodup_of_val_map (by simp only [p4]; ki2_reg_val)
  have hOne3 : applyConsts c3.data.regs p4 regOne = 1 :=
    (applyConsts_eq_of_not_mem_fst _ p4 regOne (by simp only [p4]; ki2_nm)).trans
      (by simp only [c3, RAMData.set]; rw [Function.update_of_ne (by ki2_ne)]; exact hO1)
  obtain ⟨c5, hs5, hpc5, hMem5, hq5, hTc5, ht5, hFr5⟩ :=
    ki2_constCopy_exec (spec := spec) (w := w) (maxTime := maxTime)
      (src := 0) (dst := kiInSlot w slotWords) (cnt := nW) regOutLen ki_copyRegs_std p4 hBPre1
      (by simpa [p4] using hBCopy1_0)
      (fun kv hkv => by
        simp only [p4, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl | rfl | rfl
        · exact hQF
        · exact Nat.two_pow_pos w
        · unfold Fits; pm_omega
        · unfold Fits; dsimp [nW]; pm_omega)
      c3 rfl
      (by simpa [p4] using applyConsts_getElem_of_nodup c3.data.regs p4 1 (by simp [p4]) hND4)
      (by simpa [p4] using applyConsts_getElem_of_nodup c3.data.regs p4 2 (by simp [p4]) hND4)
      (by simpa [p4] using applyConsts_getElem_of_nodup c3.data.regs p4 3 (by simp [p4]) hND4) hOne3
      (Or.inl (by dsimp [nW]; pm_omega)) (by unfold Fits; dsimp [nW]; pm_omega) (by unfold Fits; pm_omega)
      (by dsimp [c3, p4, nW]; pm_omega)
  have ht5' : c5.time ≤ 7 * wordsFor w ramWireMin + 22 := by dsimp [c3, p4, nW] at ht5; pm_omega
  have hq5' : c5.queries = 0 := by rw [hq5]; simp [c3, hq1, hq0]
  have hPreExec : ramExec (spec := spec) w p maxTime c₀ = ramExec (spec := spec) w p maxTime c5 :=
    hs1.trans ((dSeg0.ramExec_eq (spec := spec)).trans hs5)
  have hC5_Z : c5.data.regs regZero = 0 := (hFr5 regZero (by ki2_nm)).trans
    ((applyConsts_eq_of_not_mem_fst _ p4 regZero (by simp only [p4]; ki2_nm)).trans
      (by simp only [c3, RAMData.set]; rw [Function.update_of_ne (by ki2_ne)]; exact hZ1))
  have hC5_O : c5.data.regs regOne = 1 := (hFr5 regOne (by ki2_nm)).trans hOne3
  have hC5_W : c5.data.regs regW = w := (hFr5 regW (by ki2_nm)).trans
    ((applyConsts_eq_of_not_mem_fst _ p4 regW (by simp only [p4]; ki2_nm)).trans
      (by simp [c3, RAMData.set]))
  have hC5_Fuel : c5.data.regs regKiFuel = qFuel₂ :=
    (hFr5 _ (by ki2_nm)).trans (applyConsts_getElem_of_nodup _ p4 0 (by simp [p4]) hND4)
  have hC5_Caps : ∀ cls : Fin 4, c5.data.regs (capReg cls) = (![qPrimR + cExec, cExec, 0, 0] : Fin 4 → ℕ) cls :=
    fun cls => (hFr5 _ (by ki2_nm)).trans
      ((applyConsts_eq_of_not_mem_fst _ p4 _ (by simp only [p4]; ki2_nm)).trans
        (by simp only [c3, RAMData.set]; rw [Function.update_of_ne (by ki2_ne)]; exact hCapEq1 cls))
  have hFrC5_snap : ∀ rg,
      rg ∉ ([regZero, regOne, regW, capReg 0, capReg 1, capReg 2, capReg 3, regKiFuel,
        regSrcB, regOutPtr, regOutLen, regCur, regTmp1, regTmp2] : List _) →
      c5.data.regs rg = snap.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    rcases hrg with ⟨hZ, hO, hW', hC0, hC1, hC2, hC3, hFl, hSB, hOP, hOL, hCu, hT1, hT2⟩
    refine (hFr5 rg (by simp [hCu, hT1, hT2])).trans
      ((applyConsts_eq_of_not_mem_fst _ p4 rg (by simp [p4, hFl, hSB, hOP, hOL])).trans ?_)
    simp only [c3, RAMData.set, Function.update_of_ne hW']
    refine (hFr1 rg ?_).trans (congrFun hRegs0 rg)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨hZ, hO, hC0, hC1, hC2, hC3⟩
  have hC5_Mode : c5.data.regs regKiMode = snap.data.regs regKiMode := hFrC5_snap regKiMode (by ki2_nm)
  have hC5_MemEq : ∀ a, c5.data.mem a =
      if kiInSlot w slotWords ≤ a ∧ a < kiInSlot w slotWords + nW then
        c₀.data.mem (a - kiInSlot w slotWords)
      else c₀.data.mem a :=
    fun a => by rw [hMem5]; unfold copyWordsMem; split_ifs <;> simp [c3, hMem1]
  have hC5_InLen : c5.data.mem (kiInSlot w slotWords) = xBits.length := by
    rw [hC5_MemEq]
    simp only [show kiInSlot w slotWords ≤ kiInSlot w slotWords ∧
        kiInSlot w slotWords < kiInSlot w slotWords + nW by dsimp [nW]; pm_omega,
      and_self, ↓reduceIte, Nat.sub_self, hMem0]
    exact writeWords_in snap.data.mem 0 (xBits.length :: packBits w xBits) 0 (by simp)
  have hC5_InBits : unpackWords w c5.data.mem (kiInSlot w slotWords + 1) xBits.length = xBits := by
    have hEq : unpackWords w c5.data.mem (kiInSlot w slotWords + 1) xBits.length =
        unpackWords w (writeWords c5.data.mem (kiInSlot w slotWords + 1) (packBits w xBits))
          (kiInSlot w slotWords + 1) xBits.length :=
      unpackWords_congr w (kiInSlot w slotWords + 1) xBits.length fun u hu => by
        have huW : u < wordsFor w ramWireMin := lt_of_lt_of_le hu (wordsFor_mono w hXLen)
        rw [hC5_MemEq]
        simp only [show kiInSlot w slotWords ≤ kiInSlot w slotWords + 1 + u ∧
            kiInSlot w slotWords + 1 + u < kiInSlot w slotWords + nW by dsimp [nW]; pm_omega,
          and_self, ↓reduceIte, show kiInSlot w slotWords + 1 + u - kiInSlot w slotWords = u + 1 by pm_omega,
          hMem0]
        have h1 := writeWords_in snap.data.mem 0 (xBits.length :: packBits w xBits) (u + 1)
          (by simp [packBits_length hw0]; pm_omega)
        have h2 := writeWords_in c5.data.mem (kiInSlot w slotWords + 1) (packBits w xBits) u
          (by rw [packBits_length hw0]; exact hu)
        simp only [Nat.zero_add, List.getElem_cons_succ] at h1; rw [h1, h2]
    rw [hEq, unpackWords_writeWords_packBits hw0]
  have hG5 : GlobalStateInv w c5 :=
    ⟨hC5_Z, hC5_O, hC5_W, fun a => by rw [hC5_MemEq a]; split_ifs <;> exact hMem0Fits _,
     fun a ha => ki2_touched_union2 (fun x hx => hTc0Lt x (by simpa [c3, hTc1] using hx))
       (by dsimp [nW]; pm_omega) (by pm_omega) a (hTc5 ha),
     fun cls => by rw [hC5_Caps cls]; fin_cases cls <;>
       [exact hCap0; exact hCap1; exact Nat.two_pow_pos w; exact Nat.two_pow_pos w]⟩
  have hBDisp : ProgAt p (bootPC + 12)
      [.branch (.eq regKiMode regZero) loadFinPC, .branch (.eq regKiMode regOne) (bootPC + 15),
       .jump abortPC] := by
    simpa [copyWordsCode_length, Nat.add_assoc] using hBDisp0
  rcases hM : snap.data.regs regKiMode with _ | _ | k
  · have d6 := dnq_branch_eq_true (w := w) (maxTime := maxTime) c5
      (by rw [hpc5]; simpa [p4] using hBDisp 0 (by simp)) (by rw [hC5_Mode, hM, hC5_Z]) (by pm_omega)
    exact ⟨_, hPreExec.trans (d6.ramExec_eq (spec := spec)),
      ⟨hG5.hZero, hG5.hOne, hG5.hW, hG5.hMemFits, hG5.hTouched, hG5.hCapsFit⟩, rfl, hq5',
      by dsimp; pm_omega, hC5_Fuel, hC5_Caps, hC5_InLen, hC5_InBits,
      fun a hGe hOut => by
        rw [hC5_MemEq a]
        simp only [show ¬(kiInSlot w slotWords ≤ a ∧ a < kiInSlot w slotWords + nW) by
          dsimp [nW]; pm_omega, ↓reduceIte, hMem0]
        exact writeWords_out _ _ _ _ (by
          right; simp only [List.length_cons, packBits_length hw0]; have := wordsFor_mono w hXLen; pm_omega),
      hFrC5_snap⟩
  · have hBDisp2 := (ProgAt.split_append
      (s₁ := [.branch (.eq regKiMode regZero) loadFinPC, .branch (.eq regKiMode regOne) (bootPC + 15)])
      (s₂ := [.jump abortPC]) hBDisp).1
    have dDisp := straightCfgRun_dnq_branch_eq (w := w) (maxTime := maxTime)
      [.branch (.eq regKiMode regZero) loadFinPC] regKiMode regOne c5 hBDisp2
      (by simpa [p4] using hpc5) (by simp; pm_omega)
      ⟨by simp [straightStepOK, hC5_Mode, hM, hC5_Z], trivial⟩
      (by simp [straightCfgRun, straightCfgStep, hC5_Mode, hM, hC5_O])
    let c7 : KiCfg r_A := ⟨bootPC + 15, c5.data, c5.time + 2, c5.queries, c5.touched⟩
    let p3 : List (KiReg r_A × ℕ) :=
      [(regSrcB, kiBank0BakSlot w slotWords), (regOutPtr, 0), (regOutLen, nW)]
    have hND3 : (p3.map Prod.fst).Nodup := ki_nodup_of_val_map (by simp only [p3]; ki2_reg_val)
    obtain ⟨c11, hs11, hpc11, hMem11, hq11, hTc11, ht11, hFr11⟩ :=
      ki2_constCopy_exec (spec := spec) (w := w) (maxTime := maxTime)
        (src := kiBank0BakSlot w slotWords) (dst := 0) (cnt := nW) regOutLen ki_copyRegs_std p3
        (by simpa [p3, constInstrs, copyWordsCode_length, Nat.add_assoc, nW] using hBPrep2_0)
        (by simpa [p3, copyWordsCode_length, Nat.add_assoc] using hBCopy2_0)
        (fun kv hkv => by
          simp only [p3, List.mem_cons, List.not_mem_nil, or_false] at hkv
          rcases hkv with rfl | rfl | rfl
          · unfold Fits; dsimp; pm_omega
          · exact Nat.two_pow_pos w
          · unfold Fits; dsimp [nW]; pm_omega)
        c7 rfl
        (by simpa [p3] using applyConsts_getElem_of_nodup c7.data.regs p3 0 (by simp [p3]) hND3)
        (by simpa [p3] using applyConsts_getElem_of_nodup c7.data.regs p3 1 (by simp [p3]) hND3)
        (by simpa [p3] using applyConsts_getElem_of_nodup c7.data.regs p3 2 (by simp [p3]) hND3)
        ((applyConsts_eq_of_not_mem_fst _ p3 regOne (by simp only [p3]; ki2_nm)).trans hC5_O)
        (Or.inr (by dsimp [nW]; pm_omega)) (by unfold Fits; pm_omega) (by unfold Fits; dsimp [nW]; pm_omega)
        (by dsimp [c7, p3, nW]; pm_omega)
    have ht11' : c11.time ≤ 14 * wordsFor w ramWireMin + 38 := by dsimp [c7, p3, nW] at ht11; pm_omega
    have hC11_MemEq : ∀ a, c11.data.mem a =
        if a < nW then snap.data.mem (kiBank0BakSlot w slotWords + a) else c5.data.mem a := fun a => by
      rw [hMem11]; unfold copyWordsMem
      by_cases ha : a < nW
      · simp only [Nat.zero_le, Nat.zero_add, ha, and_self, ↓reduceIte, Nat.sub_zero]
        rw [hC5_MemEq]
        simp only [show ¬(kiInSlot w slotWords ≤ kiBank0BakSlot w slotWords + a ∧
            kiBank0BakSlot w slotWords + a < kiInSlot w slotWords + nW) by pm_omega, ↓reduceIte, hMem0]
        exact writeWords_out _ _ _ _ (by
          right; simp only [List.length_cons, packBits_length hw0]; have := wordsFor_mono w hXLen; pm_omega)
      · simp only [Nat.zero_le, Nat.zero_add, ha, and_false, ↓reduceIte]; rfl
    have hC11_InLen : c11.data.mem (kiInSlot w slotWords) = xBits.length := by
      rw [hC11_MemEq]; simp only [show ¬(kiInSlot w slotWords < nW) by dsimp [nW]; pm_omega, ↓reduceIte]
      exact hC5_InLen
    have hWordsFormula : (xBits.length + (w - 1)) / w = wordsFor w xBits.length := by
      unfold wordsFor; simp only [show ¬ w = 0 by pm_omega, ↓reduceIte]
      rw [show xBits.length + (w - 1) = xBits.length + w - 1 by pm_omega]
    have hC11_Fr5 : ∀ rg,
        rg ∉ ([regSrcB, regOutPtr, regOutLen, regCur, regTmp1, regTmp2] : List _) →
        c11.data.regs rg = c5.data.regs rg := fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      exact (hFr11 rg (by simp [hrg])).trans (applyConsts_eq_of_not_mem_fst _ p3 rg (by simp [p3, hrg]))
    have hC11_O : c11.data.regs regOne = 1 := (hC11_Fr5 regOne (by ki2_nm)).trans hC5_O
    have hC11_W : c11.data.regs regW = w := (hC11_Fr5 regW (by ki2_nm)).trans hC5_W
    let prep3 : KiProg r_A :=
      [.const regSrcB (kiInSlot w slotWords), .const regOutPtr (stageBank w j),
       .load regOutLen regSrcB, .bin .sub regTmp3 regW regOne, .bin .add regOutLen regOutLen regTmp3,
       .bin .div regOutLen regOutLen regW, .bin .add regOutLen regOutLen regOne]
    have hWfXLe : wordsFor w xBits.length ≤ wordsFor w ramWireMin := wordsFor_mono w hXLen
    have hFitWSub1 : Fits w (w - 1) := lt_of_le_of_lt (Nat.sub_le w 1) hFitW
    have hFitAdd : Fits w (xBits.length + (w - 1)) := by
      have : ramWireMin + 192 < 2 ^ 64 := by unfold ramWireMin; decide
      exact ki_fits_of_lt_64 hw64 (by pm_omega)
    let c17 := straightCfgRun prep3 c11
    have d17 := straightCfgRun_dnq (w := w) (maxTime := maxTime) prep3 c11
      (by simpa [prep3, copyWordsCode_length, Nat.add_assoc] using hBPrep3_0)
      (by simpa [p3] using hpc11) (by simp [prep3]; pm_omega)
      (by ki2_simp_regs [prep3, hC11_InLen, hC11_W, hC11_O, hWordsFormula]
          exact ⟨by unfold Fits; pm_omega, by unfold Fits; pm_omega, trivial, hFitWSub1, hFitAdd,
            by unfold Fits; pm_omega, by unfold Fits; pm_omega, trivial⟩)
    obtain ⟨hSrc17, hDst17, hLen17⟩ :
        c17.data.regs regSrcB = kiInSlot w slotWords ∧ c17.data.regs regOutPtr = stageBank w j ∧
        c17.data.regs regOutLen = 1 + wordsFor w xBits.length := by
      ki2_simp_regs [c17, prep3, hC11_InLen, hC11_W, hC11_O, hWordsFormula]
      exact ⟨trivial, trivial, by pm_omega⟩
    have hC17_t : c17.time = c11.time + 7 :=
      straightCfgRun_time prep3 c11 (by simp [prep3, instrStraightTag])
    have hC17_m : c17.data.mem = c11.data.mem :=
      straightCfgRun_mem prep3 c11 (by simp [prep3, instrNoStore])
    obtain ⟨c18, hs18, hpc18, hMem18, hq18, hTc18, ht18, hFr18⟩ :=
      copyWordsCode_exec (spec := spec) (w := w) (maxTime := maxTime) ki_copyRegs_std
        (by simpa [copyWordsCode_length, Nat.add_assoc] using hBCopy3_0) c17
        (by rw [straightCfgRun_pc prep3 c11 (by simp [prep3, instrStraightTag]), hpc11]; rfl)
        ((straightCfgRun_reg_frame prep3 c11 regOne (by simp only [prep3]; ki2_nm)).trans hC11_O)
        (by rw [hSrc17, hDst17, hLen17]; right; pm_omega)
        (by rw [hSrc17, hLen17]; unfold Fits; dsimp [nW] at hInEnd; pm_omega)
        (by rw [hDst17, hLen17]; unfold Fits; pm_omega) (by rw [hLen17]; pm_omega)
    let pEnd2 : List (KiReg r_A × ℕ) := [(regBank, stageBank w j), (regKiSavePh, 0)]
    let c20 : KiCfg r_A :=
      ⟨bootPC + 43, ⟨applyConsts c18.data.regs pEnd2, c18.data.mem⟩,
        c18.time + 2, c18.queries, c18.touched⟩
    have d20 : DetNonQuery w p maxTime c18 c20 := by
      simpa [c20, pEnd2, Nat.add_assoc] using constInstrs_dnq (w := w) (maxTime := maxTime) pEnd2 c18
        (by simpa [pEnd2, constInstrs, copyWordsCode_length, Nat.add_assoc] using hBSetEnd0) hpc18
        (fun kv hkv => by
          simp only [pEnd2, List.mem_cons, List.not_mem_nil, or_false] at hkv
          rcases hkv with rfl | rfl; unfold Fits; pm_omega; exact Nat.two_pow_pos w)
        (by rw [hLen17] at ht18; dsimp [pEnd2]; pm_omega)
    have hFrC20_c5 : ∀ rg,
        rg ∉ ([regBank, regKiSavePh, regSrcB, regOutPtr, regOutLen, regCur, regTmp1, regTmp2,
          regTmp3] : List _) → c20.data.regs rg = c5.data.regs rg := fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      rcases hrg with ⟨hBk, hPh, hSB, hOP, hOL, hCu, hT1, hT2, hT3⟩
      exact (applyConsts_eq_of_not_mem_fst _ pEnd2 rg (by simp [pEnd2, hBk, hPh])).trans
        ((hFr18 rg hCu hT1 hT2).trans ((straightCfgRun_reg_frame prep3 c11 rg
          (by simp [prep3, writtenRegs, instrWrittenRegs, hSB, hOP, hOL, hT3])).trans
          (hC11_Fr5 rg (by simp [hSB, hOP, hOL, hCu, hT1, hT2]))))
    have hC20_MemEq : ∀ a, c20.data.mem a =
        if stageBank w j ≤ a ∧ a < stageBank w j + (1 + wordsFor w xBits.length) then
          c11.data.mem (kiInSlot w slotWords + (a - stageBank w j))
        else c11.data.mem a :=
      fun a => by change c18.data.mem a = _; rw [hMem18, hSrc17, hDst17, hLen17, hC17_m]; rfl
    have h11Fit : ∀ b, c11.data.mem b < 2 ^ w := fun b => by
      rw [hC11_MemEq b]; split_ifs; exact hSnapMem _; exact hG5.hMemFits b
    have hTc11Lt : ∀ a ∈ c11.touched, a < 15 * bankSz w := fun a ha =>
      ki2_touched_union2 hG5.hTouched (by pm_omega) (by dsimp [nW]; pm_omega) a (hTc11 ha)
    have hTc17Lt : ∀ a ∈ c17.touched, a < 15 * bankSz w := fun a ha => by
      simp only [c17, prep3, straightCfgRun, straightCfgStep, RAMData.set, Function.update_self,
        Function.update_of_ne (by ki2_ne : regSrcB (r_A := r_A) ≠ regOutPtr), Finset.mem_insert] at ha
      rcases ha with rfl | ha11; dsimp [nW] at hInEnd; pm_omega; exact hTc11Lt a ha11
    have hG20 : GlobalStateInv w c20 :=
      mkGInv_frame_caps hG5 hFrC20_c5 (by ki2_nm) (by ki2_nm) (by ki2_nm) (fun cls => by ki2_nm)
        (fun a => by rw [hC20_MemEq a]; split_ifs <;> exact h11Fit _)
        (fun a ha =>
          ki2_touched_union2 (b₁ := kiInSlot w slotWords + (1 + wordsFor w xBits.length))
            (b₂ := stageBank w j + (1 + wordsFor w xBits.length))
            hTc17Lt (by dsimp [nW] at hInEnd; pm_omega) (by pm_omega) a
            (by rw [hSrc17, hDst17, hLen17] at hTc18; exact hTc18 ha))
    have hNDEnd2 : (pEnd2.map Prod.fst).Nodup := ki_nodup_of_val_map (by simp only [pEnd2]; ki2_reg_val)
    exact ⟨c20, hPreExec.trans ((dDisp.ramExec_eq (spec := spec)).trans
        (hs11.trans ((d17.ramExec_eq (spec := spec)).trans (hs18.trans (d20.ramExec_eq (spec := spec)))))),
      hG20, rfl, by dsimp [c20]; rw [hq18, straightCfgRun_queries, hq11]; exact hq5',
      by rw [hLen17] at ht18; dsimp [c20]; pm_omega,
      (hFrC20_c5 regKiFuel (by ki2_nm)).trans hC5_Fuel,
      by simpa [c20, pEnd2] using applyConsts_getElem_of_nodup c18.data.regs pEnd2 0 (by simp [pEnd2]) hNDEnd2,
      by simpa [c20, pEnd2] using applyConsts_getElem_of_nodup c18.data.regs pEnd2 1 (by simp [pEnd2]) hNDEnd2,
      fun cls => (hFrC20_c5 _ (by ki2_nm)).trans (hC5_Caps cls),
      by rw [hC20_MemEq]
         simp only [show ¬(stageBank w j ≤ kiInSlot w slotWords ∧
           kiInSlot w slotWords < stageBank w j + (1 + wordsFor w xBits.length)) by pm_omega, ↓reduceIte]
         exact hC11_InLen,
      (unpackWords_congr w (kiInSlot w slotWords + 1) xBits.length fun u hu => by
        rw [hC20_MemEq]
        simp only [show ¬(stageBank w j ≤ kiInSlot w slotWords + 1 + u ∧
          kiInSlot w slotWords + 1 + u < stageBank w j + (1 + wordsFor w xBits.length)) by pm_omega,
          ↓reduceIte]
        rw [hC11_MemEq]
        simp only [show ¬(kiInSlot w slotWords + 1 + u < nW) by dsimp [nW]; pm_omega, ↓reduceIte]).trans
        hC5_InBits,
      fun u hu => by
        rw [hC20_MemEq]
        simp only [show ¬(stageBank w j ≤ u ∧ u < stageBank w j + (1 + wordsFor w xBits.length)) by
          pm_omega, ↓reduceIte]
        rw [hC11_MemEq]
        simp only [show u < nW by dsimp [nW]; exact hu, ↓reduceIte],
      fun u hu => by
        rw [hC20_MemEq (stageBank w j + u)]
        by_cases hU : u < 1 + wordsFor w xBits.length
        · simp only [show stageBank w j ≤ stageBank w j + u ∧
              stageBank w j + u < stageBank w j + (1 + wordsFor w xBits.length) by pm_omega,
            and_self, ↓reduceIte, Nat.add_sub_cancel_left]
          rw [hC11_MemEq]
          simp only [show ¬(kiInSlot w slotWords + u < nW) by dsimp [nW]; pm_omega, ↓reduceIte]
          rw [hC5_MemEq]
          simp only [show kiInSlot w slotWords ≤ kiInSlot w slotWords + u ∧
              kiInSlot w slotWords + u < kiInSlot w slotWords + nW by dsimp [nW]; pm_omega,
            and_self, ↓reduceIte, Nat.add_sub_cancel_left, hMem0]
          have h1 := writeWords_in snap.data.mem 0 (xBits.length :: packBits w xBits) u
            (by simp [packBits_length hw0]; pm_omega)
          have h2 := writeWords_in (fun k => snap.data.mem (stageBank w j + k)) 0
            (xBits.length :: packBits w xBits) u (by simp [packBits_length hw0]; pm_omega)
          simp only [Nat.zero_add] at h1 h2; rw [h1, h2]
        · simp only [show ¬(stageBank w j ≤ stageBank w j + u ∧
            stageBank w j + u < stageBank w j + (1 + wordsFor w xBits.length)) by pm_omega, ↓reduceIte]
          rw [hC11_MemEq]
          simp only [show ¬(stageBank w j + u < nW) by dsimp [nW]; pm_omega, ↓reduceIte]
          rw [hC5_MemEq]
          simp only [show ¬(kiInSlot w slotWords ≤ stageBank w j + u ∧
            stageBank w j + u < kiInSlot w slotWords + nW) by pm_omega, ↓reduceIte, hMem0]
          rw [writeWords_out _ _ _ _ (by right; simp [packBits_length hw0]; pm_omega),
            writeWords_out _ _ _ _ (by right; simp [packBits_length hw0]; pm_omega)],
      fun a hGe hOutSt hOutIn => by
        rw [hC20_MemEq]
        simp only [show ¬(stageBank w j ≤ a ∧
          a < stageBank w j + (1 + wordsFor w xBits.length)) by pm_omega, ↓reduceIte]
        rw [hC11_MemEq]; simp only [show ¬(a < nW) by dsimp [nW]; pm_omega, ↓reduceIte]
        rw [hC5_MemEq]
        simp only [show ¬(kiInSlot w slotWords ≤ a ∧ a < kiInSlot w slotWords + nW) by
          dsimp [nW]; pm_omega, ↓reduceIte, hMem0]
        exact writeWords_out _ _ _ _ (by right; simp [packBits_length hw0]; pm_omega),
      fun rg hrg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        exact (hFrC20_c5 rg (by simp [hrg])).trans (hFrC5_snap rg (by simp [hrg]))⟩
  · have dAb := straightCfgRun_dnq_jump (w := w) (maxTime := maxTime)
      [.branch (.eq regKiMode regZero) loadFinPC, .branch (.eq regKiMode regOne) (bootPC + 15)]
      c5 hBDisp (by simpa [p4] using hpc5) (by simp; pm_omega)
      ⟨by simp [straightStepOK, hC5_Mode, hM, hC5_Z],
       by simp [straightStepOK, straightCfgStep, hC5_Mode, hM, hC5_O], trivial⟩
    exact ⟨_, hPreExec.trans (dAb.ramExec_eq (spec := spec)),
      ⟨by simp [straightCfgRun, straightCfgStep, hG5.hZero],
       by simp [straightCfgRun, straightCfgStep, hG5.hOne],
       by simp [straightCfgRun, straightCfgStep, hG5.hW],
       by simp [straightCfgRun, straightCfgStep]; exact hG5.hMemFits,
       by simp [straightCfgRun, straightCfgStep]; exact hG5.hTouched,
       fun cls => by simp [straightCfgRun, straightCfgStep, hG5.hCapsFit cls]⟩,
      rfl, hq5', by dsimp [straightCfgRun, straightCfgStep]; pm_omega⟩

private theorem or_bit0_double (m : ℕ) (b : Bool) :
    (2 * m) ||| (if b then 1 else 0) = (if b then 1 else 0) + 2 * m := by
  cases b with
  | false => simp
  | true =>
      simp only [↓reduceIte]; refine Nat.eq_of_testBit_eq fun i => ?_; rw [Nat.testBit_or]
      cases i with
      | zero => simp [Nat.testBit_zero]
      | succ k =>
          rw [show (1 : ℕ).testBit (k + 1) = false by rw [Nat.testBit_succ]; simp, Bool.or_false,
            Nat.testBit_succ, Nat.testBit_succ, show (2 * m) / 2 = m by pm_omega,
            show (1 + 2 * m) / 2 = m by pm_omega]

private theorem packBits_cons_eq_or_bit0 {w : ℕ} (hw : 1 ≤ w) (b : Bool) (bs : List Bool) :
    packBits w (b :: bs) = match packBits w (false :: bs) with
      | [] => []
      | w0 :: rest => (w0 ||| (if b then 1 else 0)) :: rest := by
  have hw0 : 0 < w := by pm_omega
  have hLenF : (packBits w (false :: bs)).length = wordsFor w (bs.length + 1) := by
    rw [packBits_length hw0]; rfl
  have hLenB : (packBits w (b :: bs)).length = wordsFor w (bs.length + 1) := by
    rw [packBits_length hw0]; rfl
  have hPos : 1 ≤ wordsFor w (bs.length + 1) :=
    Nat.succ_le_of_lt (by simpa using wordsFor_gt_div_of_lt hw0 (Nat.succ_pos bs.length))
  cases hPF : packBits w (false :: bs) with
  | nil => rw [hPF] at hLenF; simp at hLenF; pm_omega
  | cons w0 rest =>
      have hLenR : (w0 :: rest).length = wordsFor w (bs.length + 1) := by rw [← hPF, hLenF]
      refine List.ext_getElem (by simp only [List.length_cons] at hLenR ⊢; rw [hLenB, ← hLenR])
        fun k hk1 hk2 => ?_
      cases k with
      | zero =>
          simp only [List.getElem_cons_zero]
          have hB0 : (packBits w (b :: bs))[0]'hk1 = bitsToNat ((b :: bs).take w) := by
            rw [packBits_getElem]; simp
          have hF0 : w0 = bitsToNat ((false :: bs).take w) := by
            simpa [hPF] using packBits_getElem (w := w) (false :: bs) 0 (by rw [hPF]; simp)
          rw [hB0, hF0]
          cases w with
          | zero => pm_omega
          | succ w' =>
              simp only [List.take_succ_cons, bitsToNat, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
              exact (or_bit0_double _ b).symm
      | succ k' =>
          simp only [List.getElem_cons_succ]
          have hF := packBits_getElem (w := w) (false :: bs) (k' + 1) (by rw [hPF]; exact hk2)
          simp only [hPF, List.getElem_cons_succ] at hF
          rw [packBits_getElem (w := w) (b :: bs) (k' + 1) hk1, hF]
          have hPosM : 1 ≤ (k' + 1) * w := Nat.mul_pos (Nat.succ_pos k') hw0
          rw [show (k' + 1) * w = ((k' + 1) * w - 1) + 1 by pm_omega]; simp

/-- Execute `ki2LoadFinCode` (`42` instrs). -/
theorem ki2LoadFin_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w slotWords maxTime basePC : ℕ} (G_geom : BankGeom w slotWords) (j : Fin 8)
    {p : KiProg r_A} (hProg : ProgAt p basePC (ki2LoadFinCode w slotWords j basePC))
    (hInBank2 : 2 + wordsFor w ramWireMin ≤ bankSz w)
    (hSlotIn : 1 + wordsFor w ramWireMin ≤ slotWords)
    (c : KiCfg r_A) (hG : GlobalStateInv w c) (hpc : c.pc = basePC)
    {b : Bool} (hSBit : c.data.regs (sBit j) = if b then 1 else 0)
    {xBits : List Bool} (hXLen : xBits.length ≤ ramWireMin)
    (hInLen : c.data.mem (kiInSlot w slotWords) = xBits.length)
    (hInBits : unpackWords w c.data.mem (kiInSlot w slotWords + 1) xBits.length = xBits)
    (hTime : c.time + 11 * wordsFor w xBits.length + 32 ≤ maxTime) :
    ∃ c' : KiCfg r_A,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧ c'.pc = basePC + 42 ∧ c'.data.regs regBank = stageBank w j ∧
      c'.data.regs regKiSavePh = 2 ∧
      c'.data.mem = writeWords c.data.mem (stageBank w j) ((b :: xBits).length :: packBits w (b :: xBits)) ∧
      c'.queries = c.queries ∧ c'.time ≤ c.time + 11 * wordsFor w xBits.length + 32 ∧
      ∀ rg : KiReg r_A,
        rg ∉ ([regBank, regKiSavePh, regKiSaveOut, regAPtr, regALen, regOutPtr, regOutLen, regStage,
          regCur, regPaused, regSrcB, regTmp1, regTmp2, regTmp3] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  have hw64 := G_geom.hw_lo
  have hw0 : 0 < w := by pm_omega
  have hPow := G_geom.pow_eq
  have hBPos : 0 < bankSz w := Nat.two_pow_pos (w - 4); have hSlotHi := G_geom.hSlot_fit
  obtain ⟨_, hStageEnd⟩ := ki_stageBank_bounds (w := w) j
  have hInGe : 14 * bankSz w ≤ kiInSlot w slotWords := by unfold kiInSlot slotBase; pm_omega
  have hInEnd : kiInSlot w slotWords + (1 + wordsFor w ramWireMin) ≤ 15 * bankSz w := by
    unfold kiInSlot slotBase; pm_omega
  have hWfXLe : wordsFor w xBits.length ≤ wordsFor w ramWireMin := wordsFor_mono w hXLen
  have hDivLe : xBits.length / w ≤ wordsFor w xBits.length := wordsFor_ge hw0 xBits.length
  unfold ki2LoadFinCode at hProg
  obtain ⟨hP1, hPPost0⟩ := ProgAt.split_append hProg; obtain ⟨hPPre, hPShl0⟩ := ProgAt.split_append hP1
  let pre3 : KiProg r_A :=
    [.const regTmp1 (kiInSlot w slotWords), .load regALen regTmp1,
     .const regAPtr (kiInSlot w slotWords + 1)]
  let c3 := straightCfgRun pre3 c
  have dPre3 := straightCfgRun_dnq (w := w) (maxTime := maxTime) pre3 c hPPre hpc
    (by simp [pre3]; pm_omega)
    ⟨by simp [straightStepOK, Fits]; pm_omega, trivial, by simp [straightStepOK, Fits]; pm_omega, trivial⟩
  have hFrC3 : ∀ rg, rg ∉ ([regAPtr, regALen, regTmp1] : List _) → c3.data.regs rg = c.data.regs rg :=
    fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      exact straightCfgRun_reg_frame pre3 c rg (by simp [pre3, writtenRegs, instrWrittenRegs, hrg])
  have hAP3 : c3.data.regs regAPtr = kiInSlot w slotWords + 1 := by ki2_simp_regs [c3, pre3]
  have hAL3 : c3.data.regs regALen = xBits.length := by ki2_simp_regs [c3, pre3, hInLen]
  have hC3_m : c3.data.mem = c.data.mem := straightCfgRun_mem pre3 c (by simp [pre3, instrNoStore])
  have hC3_t : c3.time = c.time + 3 := straightCfgRun_time pre3 c (by simp [pre3, instrStraightTag])
  have hFitLen1 : Fits w (xBits.length + 1) := by
    have : ramWireMin + 1 < 2 ^ 64 := by unfold ramWireMin; decide
    exact ki_fits_of_lt_64 hw64 (by pm_omega)
  obtain ⟨c4, hs4, hpc4, _, hAL4, hMem4, hq4, hTc4, ht4, hFr4⟩ :=
    fastShiftLeft1Code_exec (spec := spec) (w := w) (maxTime := maxTime) hw64 (by simpa using hPShl0)
      c3 (by rw [straightCfgRun_pc pre3 c (by simp [pre3, instrStraightTag]), hpc]; rfl)
      ((hFrC3 regZero (by ki2_nm)).trans hG.hZero) ((hFrC3 regOne (by ki2_nm)).trans hG.hOne)
      ((hFrC3 regW (by ki2_nm)).trans hG.hW) (by rw [hAL3]; exact hFitLen1)
      (fun k _ => by rw [hC3_m]; exact hG.hMemFits _)
      (Or.inr (by rw [hAP3, hAL3]; pm_omega)) (by rw [hAP3, hAL3]; unfold Fits; pm_omega)
      (by rw [hAL3]; unfold Fits; pm_omega) (by rw [hAL3]; pm_omega)
  have hAL4' : c4.data.regs regALen = xBits.length + 1 := by rw [hAL4, hAL3]
  have hMem4Eq : c4.data.mem = writeWords c.data.mem (stageBank w j + 1) (packBits w (false :: xBits)) := by
    rw [hMem4, hAP3, hAL3, hC3_m, hInBits]
  have ht4' : c4.time ≤ c.time + 11 * wordsFor w xBits.length + 25 := by rw [hAL3] at ht4; pm_omega
  have hC4_Fr : ∀ rg, rg ∉ ([regKiSaveOut, regAPtr, regALen, regOutPtr, regOutLen, regStage, regCur,
      regPaused, regSrcB, regTmp1, regTmp2, regTmp3] : List _) → c4.data.regs rg = c.data.regs rg :=
    fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      exact (hFr4 rg (by simp [hrg])).trans (hFrC3 rg (by simp [hrg]))
  have hC4_O : c4.data.regs regOne = 1 := (hC4_Fr regOne (by ki2_nm)).trans hG.hOne
  have hC4_SBit : c4.data.regs (sBit j) = if b then 1 else 0 := (hC4_Fr (sBit j) (by ki2_nm)).trans hSBit
  have hPF_ne : (packBits w (false :: xBits)).length ≥ 1 := by
    rw [packBits_length hw0]
    exact Nat.succ_le_of_lt (by simpa using wordsFor_gt_div_of_lt hw0 (Nat.succ_pos xBits.length))
  let w0 := (packBits w (false :: xBits))[0]'(by pm_omega)
  have hReadW0 : Function.update c4.data.mem (stageBank w j) (xBits.length + 1) (stageBank w j + 1) = w0 := by
    rw [Function.update_of_ne (by pm_omega), hMem4Eq]
    simpa [w0] using writeWords_in c.data.mem (stageBank w j + 1) (packBits w (false :: xBits)) 0 (by pm_omega)
  have hFitW0' : Fits w (w0 ||| if b then 1 else 0) :=
    Nat.or_lt_two_pow (packBits_mem_lt (false :: xBits) (List.getElem_mem _))
      (by cases b <;> [exact Nat.two_pow_pos w; exact Nat.one_lt_two_pow (by pm_omega)])
  have hSBitNe : ∀ k : ℕ, k < 22 → (sBit (r_A := r_A) j).val ≠ k := fun k hk => by rw [sBit_val]; pm_omega
  let post7 : KiProg r_A :=
    [.const regBank (stageBank w j), .store regBank regALen, .bin .add regTmp1 regBank regOne,
     .load regTmp2 regTmp1, .bin .or regTmp2 regTmp2 (sBit j), .store regTmp1 regTmp2,
     .const regKiSavePh 2]
  let c11 := straightCfgRun post7 c4
  have dPost7 := straightCfgRun_dnq (w := w) (maxTime := maxTime) post7 c4
    (by simpa [post7, fastShiftLeft1Code_length, Nat.add_assoc] using hPPost0) hpc4
    (by simp [post7]; pm_omega)
    (by ki2_simp_regs [post7, hSBitNe 17 (by decide), hSBitNe 16 (by decide), hSBitNe 3 (by decide),
          hAL4', hC4_O, hReadW0, hC4_SBit]
        exact ⟨by unfold Fits; pm_omega, trivial, by unfold Fits; pm_omega, trivial, hFitW0', trivial,
          ki_fits_of_lt_64 hw64 (by decide), trivial⟩)
  have hMem11Eq : c11.data.mem =
      writeWords c.data.mem (stageBank w j) ((b :: xBits).length :: packBits w (b :: xBits)) := by
    ki2_simp_regs [c11, post7, hSBitNe 17 (by decide), hSBitNe 16 (by decide), hSBitNe 3 (by decide),
      hAL4', hC4_O, hReadW0, hC4_SBit]
    rw [hMem4Eq, packBits_cons_eq_or_bit0 (by pm_omega) b xBits]
    cases hPF : packBits w (false :: xBits) with
    | nil => rw [hPF] at hPF_ne; simp at hPF_ne
    | cons x0 rest =>
        have hx0 : w0 = x0 := by simp [w0, hPF]
        rw [hx0]; funext a; by_cases ha1 : a = stageBank w j + 1
        · subst ha1; rw [Function.update_self]
          simpa using (writeWords_in c.data.mem (stageBank w j)
            ((b :: xBits).length :: (x0 ||| if b then 1 else 0) :: rest) 1 (by simp)).symm
        · rw [Function.update_of_ne ha1]; by_cases ha0 : a = stageBank w j
          · subst ha0; rw [Function.update_self]
            simpa using (writeWords_in c.data.mem (stageBank w j)
              ((b :: xBits).length :: (x0 ||| if b then 1 else 0) :: rest) 0 (by simp)).symm
          · rw [Function.update_of_ne ha0]
            by_cases haIn : stageBank w j + 2 ≤ a ∧ a < stageBank w j + 2 + rest.length
            · let m := a - (stageBank w j + 2)
              have hL := writeWords_in c.data.mem (stageBank w j + 1) (x0 :: rest) (m + 1)
                (by dsimp [m]; simp; pm_omega)
              have hR := writeWords_in c.data.mem (stageBank w j)
                ((b :: xBits).length :: (x0 ||| if b then 1 else 0) :: rest) (m + 2)
                (by dsimp [m]; simp; pm_omega)
              rw [show stageBank w j + 1 + (m + 1) = a by dsimp [m]; pm_omega] at hL
              rw [show stageBank w j + (m + 2) = a by dsimp [m]; pm_omega] at hR; rw [hL, hR]; rfl
            · rw [writeWords_out _ _ _ _ (by simp; pm_omega), writeWords_out _ _ _ _ (by simp; pm_omega)]
  have hFr11 : ∀ rg : KiReg r_A,
      rg ∉ ([regBank, regKiSavePh, regKiSaveOut, regAPtr, regALen, regOutPtr, regOutLen, regStage,
        regCur, regPaused, regSrcB, regTmp1, regTmp2, regTmp3] : List _) →
      c11.data.regs rg = c.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    exact (straightCfgRun_reg_frame post7 c4 rg
      (by simp [post7, writtenRegs, instrWrittenRegs, hrg])).trans (hC4_Fr rg (by simp [hrg]))
  have hG11 : GlobalStateInv w c11 :=
    mkGInv_frame_caps hG hFr11 (by ki2_nm) (by ki2_nm) (by ki2_nm) (fun cls => by ki2_nm)
      (fun a => by
        rw [hMem11Eq, writeWords_cons]
        refine writeWords_packBits_lt (fun b => ?_) _ _ a
        by_cases hb : b = stageBank w j
        · subst hb; rw [Function.update_self]; exact hFitLen1
        · rw [Function.update_of_ne hb]; exact hG.hMemFits b)
      (fun a ha => by
        simp only [c11, post7, straightCfgRun, straightCfgStep, RAMData.set, RAMBinOp.eval,
          Function.update_self, Function.update_of_ne (by ki2_ne : regOne (r_A := r_A) ≠ regBank),
          Function.update_of_ne (by ki2_ne : regTmp1 (r_A := r_A) ≠ regTmp2), hC4_O,
          Finset.mem_insert] at ha
        rcases ha with rfl | rfl | rfl | ha4; pm_omega; pm_omega; pm_omega
        have ha3 := hTc4 ha4; rw [hAP3, hAL3] at ha3
        simp only [Finset.mem_union, Finset.mem_Ico] at ha3
        rcases ha3 with (haC | ⟨_, _⟩) | ⟨_, _⟩
        · simp only [c3, pre3, straightCfgRun, straightCfgStep, RAMData.set, Function.update_self,
            Finset.mem_insert] at haC
          rcases haC with rfl | hC; pm_omega; exact hG.hTouched a hC
        · pm_omega
        · pm_omega)
  exact ⟨c11, (dPre3.ramExec_eq (spec := spec)).trans (hs4.trans (dPost7.ramExec_eq (spec := spec))),
    hG11, by rw [straightCfgRun_pc post7 c4 (by simp [post7, instrStraightTag]), hpc4]; rfl,
    by ki2_simp_regs [c11, post7], by ki2_simp_regs [c11, post7], hMem11Eq,
    (straightCfgRun_queries post7 c4).trans (hq4.trans (straightCfgRun_queries pre3 c)),
    by rw [straightCfgRun_time post7 c4 (by simp [post7, instrStraightTag])]; dsimp [post7]; pm_omega,
    hFr11⟩

/-- Unified 2-stage 3-phase execution engine: delegates directly to
`AutoFlatlinkKiClose.{kiClosePhase_exec, kiClosePhase_primCall_resume}`. -/
theorem ki2Phase_exec (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    {r_A w slotWords maxTime : ℕ} {β : Type} (j : Fin 8) (G_geom : BankGeom w slotWords)
    {r₀ : ℕ} (hr₀ : r₀ ≤ 256) {p : KiProg r_A}
    (rCallPC dPC₁ afterD1 phaseRetPC abortPC pc0 pc1 pc2 : ℕ) (p0 p1 p2 : RAMProgram r₀)
    (phIdx : Fin 3) (p₀ : RAMProgram r₀) (basePC exitPC T₀ Q₀ Sp₀ df tailReserve : ℕ)
    (post₀ : List Bool → RAMSnapshot r₀ → Prop)
    (Rel_final : Option (List Bool × KiCfg r_A) → β → Prop)
    (K_abort : OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ)) β)
    (K_cont : List Bool → RAMCfg r₀ → (Fin 4 → ℕ) →
      OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ)) β)
    (K_none : (Fin 4 → ℕ) → OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ)) β)
    (hD1PC : dPC₁ = rCallPC + 36) (hAfterD1 : afterD1 = dPC₁ + queryDispatchLen .twoSum)
    (hPhaseRet : phaseRetPC = afterD1 + 27)
    (hPhMatch : (phIdx = 0 → basePC = pc0 ∧ p₀ = p0) ∧ (phIdx = 1 → basePC = pc1 ∧ p₀ = p1) ∧
      (phIdx = 2 → basePC = pc2 ∧ p₀ = p2))
    (hDf : advDispFuel (advQuerySitesAux 0 p₀).length ≤ df)
    (hSitesLt : (advQuerySitesAux 0 p₀).length < 2 ^ w)
    (hT0Bank : T₀ ≤ bankSz w) (hWT0 : w * T₀ + 1 < 2 ^ w) (hTailMin : 25 ≤ tailReserve)
    (hPUnit : ProgAt p basePC (relocCallUnit2 (embStage j hr₀) regBank (stageBank w j) (bankSz w)
      basePC rCallPC exitPC abortPC p₀))
    (hPRouter : ProgAt p rCallPC (ki2RouterCode abortPC))
    (hPShl : ProgAt p (rCallPC + 2) (fastShiftLeft1Code (hubBuf1Addr w) (rCallPC + 2)))
    (hPPrep1 : ProgAt p (rCallPC + 34) [.const regTmp1 (hubBuf1Addr w), .const regTmp2 (hubBuf2Addr w)])
    (hPD1 : ProgAt p dPC₁ (queryDispatchCode w (2 ^ w - 1) .twoSum regALen regOutLen abortPC dPC₁))
    (hPShr : ProgAt p afterD1 (fastShiftRight1Code (hubBuf2Addr w) afterD1))
    (hPRetPh : ProgAt p phaseRetPC [.branch (.eq regKiSavePh regZero) (relocCallDispPC2 pc0 p0),
      .branch (.eq regKiSavePh regOne) (relocCallDispPC2 pc1 p1), .jump (relocCallDispPC2 pc2 p2)])
    (snap : RAMSnapshot r₀) (inBits : List Bool) (rCaps₀ caps₀ : Fin 4 → ℕ) (c_start : KiCfg r_A)
    (hAbortCoup : ∀ (caps : Fin 4 → ℕ) (c_ab : KiCfg r_A),
      GlobalStateInv w c_ab → c_ab.pc = abortPC →
      c_ab.data.regs regKiMode = c_start.data.regs regKiMode → c_ab.time + 5 ≤ maxTime →
      CoupPureQB4 (fun cls => liftPred (clsPredTwoSum cls)) Rel_final caps
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt) (mprimAnsBudget ℓ))
          (ramExec (spec := MPrimGA ℓ Pt) w p maxTime c_ab)) K_abort)
    (hFitsSnap : RAMDataFits w snap.data) (hInLenFit : Fits w inBits.length)
    (hInMem : 1 + (packBits w inBits).length ≤ bankSz w)
    (hPostMem : ∀ out snap', post₀ out snap' → ∀ a ∈ snap'.touched, a < bankSz w)
    (hHalts : RAMPhaseHaltsAt primSpec w RAMMacros.none p₀ T₀ Q₀ Sp₀ primAnsBudget post₀ snap inBits)
    (hGStart : GlobalStateInv w c_start) (hpcStart : c_start.pc = basePC)
    (hBankStart : c_start.data.regs regBank = stageBank w j)
    (hPhStart : c_start.data.regs regKiSavePh = phIdx.val)
    (hPRStart : c_start.data.regs regKiPrimRem = rCaps₀ 0) (hFitR0 : Fits w (rCaps₀ 0))
    (hCapsStart : ∀ cls : Fin 4, c_start.data.regs (capReg cls) = caps₀ cls)
    (hRegsStart : ∀ i : Fin r₀, c_start.data.regs (fR (embStage j hr₀ i)) = snap.data.regs i)
    (hMemStart : ∀ u < bankSz w, c_start.data.mem (stageBank w j + u) =
      (writeWords snap.data.mem 0 (inBits.length :: packBits w inBits)) u)
    (hTimeStart : c_start.time + 12 * T₀ + (85 + 2 * df) * Q₀ + tailReserve ≤ maxTime)
    (hExit : ∀ (outBits : List Bool) (c₀' : RAMCfg r₀) (rCaps' caps' : Fin 4 → ℕ) (c_ex : KiCfg r_A),
      post₀ outBits ⟨c₀'.data, c₀'.touched⟩ → c₀'.time ≤ T₀ → c₀'.queries ≤ Q₀ →
      (∀ a ∈ c₀'.touched, a < bankSz w) → RAMDataFits w c₀'.data → Fits w outBits.length →
      GlobalStateInv w c_ex → c_ex.pc = exitPC →
      c_ex.data.regs regBank = stageBank w j → c_ex.data.regs regKiPrimRem = rCaps' 0 →
      rCaps' 0 ≤ rCaps₀ 0 → (∀ cls : Fin 4, c_ex.data.regs (capReg cls) = caps' cls) →
      c_ex.data.regs regALen = outBits.length → stageBank w j ≤ c_ex.data.regs regAPtr →
      c_ex.data.regs regAPtr + wordsFor w outBits.length ≤ stageBank w j + bankSz w →
      unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) outBits.length = outBits →
      (∀ i : Fin r₀, c_ex.data.regs (fR (embStage j hr₀ i)) = c₀'.data.regs i) →
      (∀ u < bankSz w, c_ex.data.mem (stageBank w j + u) = c₀'.data.mem u) →
      (∀ rg, KiClosePresReg j hr₀ ([] : List _) rg → c_ex.data.regs rg = c_start.data.regs rg) →
      (∀ addr, (addr < stageBank w j ∨ stageBank w j + bankSz w ≤ addr) →
        (addr < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ addr) →
        c_ex.data.mem addr = c_start.data.mem addr) →
      c_ex.time + 12 * (T₀ - c₀'.time) + 12 * (1 + wordsFor w outBits.length) + tailReserve ≤
        maxTime + 6 →
      CoupPureQB4 (fun cls => liftPred (clsPredTwoSum cls)) Rel_final caps'
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt) (mprimAnsBudget ℓ))
          (ramExec (spec := MPrimGA ℓ Pt) w p maxTime c_ex)) (K_cont outBits c₀' rCaps')) :
    CoupPureQB4 (fun cls => liftPred (clsPredTwoSum cls)) Rel_final caps₀
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt) (mprimAnsBudget ℓ))
        (ramExec (spec := MPrimGA ℓ Pt) w p maxTime c_start))
      (evalPhaseAbort ki2SrcCls (ki2SimSrc ℓ Pt) K_abort
        (fun res rCaps' => match res with | none => K_none rCaps' | some (out, c') => K_cont out c' rCaps')
        (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
          (ramRunPhase (spec := primSpec) w RAMMacros.none p₀ T₀ snap inBits)) rCaps₀) := by
  have hExec := kiClosePhase_exec (specSrc := primSpec) (specOut := MPrimGA ℓ Pt)
    (ansSrc := primAnsBudget) (ansOut := mprimAnsBudget ℓ) (clsP := clsPredTwoSum)
    j G_geom hr₀ shortAnsNonemptyAt_primSpec rCallPC phaseRetPC abortPC pc0 pc1 pc2 p0 p1 p2
    phIdx p₀ basePC exitPC T₀ Q₀ Sp₀ df tailReserve ki2SrcCls (ki2SimSrc ℓ Pt) ([] : List _)
    (fun _ _ => True) post₀ Rel_final K_abort K_cont K_none hPhMatch hSitesLt hWT0 hTailMin
    hPUnit hPRetPh snap inBits rCaps₀ caps₀ c_start hFitsSnap hInLenFit hInMem hPostMem hHalts
    hGStart hpcStart hBankStart hPhStart hPRStart trivial (fun _ _ => trivial) (fun _ _ => trivial)
    hCapsStart hRegsStart hMemStart hTimeStart
    (fun qRem rCaps caps c₀ c_q ptr len outR outLen k hk q_src rem hCap0 hFits0 hDec hpcQ hZQ
        hALQ hAPGe hAPEnd hUnpQ hPre => by
      obtain ⟨c_pre, ⟨hGPre, _, _, hPPre, hLe0, _, _, _, hPrPre, _, hTmPre⟩, htQ, _, hTcQ, hMemQ, hFrQ⟩ := hPre
      have hPRQ : c_q.data.regs regKiPrimRem = rCaps 0 := (hFrQ _ (by ki2_nm)).trans hPPre
      have hRtr := ki2Router_exec (spec := MPrimGA ℓ Pt) (w := w) (maxTime := maxTime) hPRouter c_q
        hpcQ hZQ ((hFrQ _ (by ki2_nm)).trans hGPre.hOne)
        (by rw [hPRQ]; unfold Fits at hFitR0 ⊢; pm_omega) (by pm_omega)
      simp only [show c_q.data.regs regKiPrimRem = 0 by rw [hPRQ]; exact hCap0, ↓reduceIte] at hRtr
      obtain ⟨c_ab, hsAb, hpcAb, hDataAb, _, hTcAb, _⟩ := hRtr
      have hGAb : GlobalStateInv w c_ab :=
        mkGInv_frame_caps hGPre (fun rg hrg => by rw [hDataAb]; exact hFrQ rg hrg)
          (by ki2_nm) (by ki2_nm) (by ki2_nm) (fun cls => by ki2_nm)
          (fun a => by rw [hDataAb, hMemQ]; exact hGPre.hMemFits a)
          (fun a ha => by rw [hTcAb, hTcQ] at ha; exact hGPre.hTouched a ha)
      have hModeAb : c_ab.data.regs regKiMode = c_start.data.regs regKiMode := by
        rw [hDataAb, hFrQ _ (by ki2_nm)]
        exact hPrPre regKiMode ⟨by ki2_ne, by ki2_ne, by ki2_ne, by simp,
          fun cls => by ki2_ne, fun i => by ki2_ne, by ki2_nm⟩
      dsimp only [KiSimOut]; rw [hsAb]; exact hAbortCoup caps c_ab hGAb hpcAb hModeAb (by pm_omega))
    (fun hPhaseRetExec qRem rCaps caps c₀ c_q ptr len outR outLen k hk q_src rem K_after
        hPosR hFits0 hSite hAtQ hPreT0 hPreQ0 hDec hInBank0 hAns hpcQ hZQ hALQ hAPGe hAPEnd hUnpQ
        hAOutQ hRetQ hRegsQ hMemQ hPre hResume => by
      obtain ⟨c_pre, hPreInv, htQ, hqQ, hTcQ, hMemQ_pre, hFrQ⟩ := hPre
      have ⟨hGPre, hBkPre, hPhPre, hPPre, hLe0, _, _, hCpPre, _, _, hTmPre⟩ := hPreInv
      have hPRQ : c_q.data.regs regKiPrimRem = rCaps 0 := (hFrQ _ (by ki2_nm)).trans hPPre
      have hRtr := ki2Router_exec (spec := MPrimGA ℓ Pt) (w := w) (maxTime := maxTime) hPRouter c_q
        hpcQ hZQ ((hFrQ _ (by ki2_nm)).trans hGPre.hOne)
        (by rw [hPRQ]; unfold Fits at hFitR0 ⊢; pm_omega) (by pm_omega)
      simp only [show c_q.data.regs regKiPrimRem ≠ 0 by rw [hPRQ]; exact Nat.ne_of_gt hPosR,
        ↓reduceIte] at hRtr
      obtain ⟨c_r1, hsR1, hpcR1, hMemR1, _, hTcR1, htR1, hPR_r1, hFrR1⟩ := hRtr
      have hGR1 : GlobalStateInv w c_r1 :=
        mkGInv_frame_caps (W := [regKiPrimRem, regAPtr, regALen, regAOut, regRetIdx, regTmp1]) hGPre
          (fun rg hrg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
            exact (hFrR1 rg hrg.1).trans (hFrQ rg (by simp [hrg])))
          (by ki2_nm) (by ki2_nm) (by ki2_nm) (fun cls => by ki2_nm)
          (fun a => by rw [hMemR1, hMemQ_pre]; exact hGPre.hMemFits a)
          (fun a ha => by rw [hTcR1, hTcQ] at ha; exact hGPre.hTouched a ha)
      dsimp only [KiSimOut]; rw [hsR1]
      exact kiClosePhase_primCall_resume (mode := .twoSum) (prePC := rCallPC + 2) (abortPC := abortPC)
        (p₀ := p₀) (basePC := basePC) (T₀ := T₀) (df := df) (tailReserve := tailReserve)
        (maxTime := maxTime) j G_geom hr₀ phIdx ki2SrcCls (ki2SimSrc ℓ Pt) ([] : List _)
        (fun _ _ => True) c_start rCaps₀ Rel_final (by decide) (by decide) hWT0 hT0Bank hPShl
        (by rw [show rCallPC + 2 + 32 = rCallPC + 34 by pm_omega]; exact hPPrep1)
        (by rw [show rCallPC + 2 + 34 = dPC₁ by pm_omega]; exact hPD1)
        (by rw [show rCallPC + 2 + 34 + queryDispatchLen .twoSum = afterD1 by pm_omega]; exact hPShr)
        (fun c_r hpcR => hPhaseRetExec c_r (by rw [hpcR]; pm_omega))
        (q_src := q_src) (q_out := .inl q_src) (rem := rem) rfl rfl
        (fun cls hne => by fin_cases cls <;> simp at hne <;> rfl)
        (fun a => a)
        (fun a ha => (shortAnsAt_sum_inl_iff (W₁ := primSpec) (W₂ := sessPrimSpec ℓ Pt)
          primAnsBudget (sessPrimAnsBudget ℓ) q_src a).1 ha)
        (fun _ => rfl) rfl (fun bs hD => decode_sum_inl_cons hD)
        (fun v _ hb0 _ => by simp [leafBitTag, hb0]) (fun h => absurd h (by decide)) hPreInv
        (by pm_omega) (hMemR1.trans hMemQ_pre) hGR1 hpcR1
        ((hFrR1 _ (by ki2_ne)).trans ((hFrQ _ (by ki2_nm)).trans hPhPre))
        ((hFrR1 _ (by ki2_ne)).trans ((hFrQ _ (by ki2_nm)).trans hBkPre))
        (by rw [hPR_r1, hPRQ])
        (fun rg h1 _ h3 => (hFrR1 rg h1).trans (hFrQ rg (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h3 ⊢
          exact ⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2.1⟩)))
        (fun cls => (hFrR1 _ (by ki2_ne)).trans ((hFrQ _ (by ki2_nm)).trans (hCpPre cls)))
        (hFrR1 _ (by ki2_ne)) (hFrR1 _ (by ki2_ne)) (hFrR1 _ (by ki2_ne))
        ((hFrR1 _ (by ki2_ne)).trans hRetQ) hALQ hAPGe hAPEnd hAOutQ
        (by rw [hMemR1, hFrR1 _ (by ki2_ne), hFrR1 _ (by ki2_ne), hUnpQ]; exact hDec)
        (fun i => (hFrR1 _ (by ki2_ne)).trans (hRegsQ i))
        (fun u hu => by rw [hMemR1]; exact hMemQ u hu) hPreT0 hAns
        (fun _ _ => trivial) (fun _ h => by cases h) hResume hDf hTailMin)
    (fun outBits c₀' rCaps' caps' c_ex hPost ht hq hTc hFits hFitO hGEx hpcEx hBk hPR hLe0 _
        hCap hAL hAPGe hAPEnd hUnp hRegs hMem hFr hMemOut hTm =>
      hExit outBits c₀' rCaps' caps' c_ex hPost ht hq hTc hFits hFitO hGEx hpcEx hBk hPR hLe0
        hCap hAL hAPGe hAPEnd hUnp hRegs hMem hFr hMemOut hTm)
  convert hExec using 2

end GadgetAndPhaseExec

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndClose2Exec
