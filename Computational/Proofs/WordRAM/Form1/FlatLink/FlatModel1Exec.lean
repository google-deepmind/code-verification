/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatModel1Caps -- proof-setup: allow-public-import FlatModel1Params, relocTransducer1BitsLowPC appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortCore -- proof-setup: allow-public-import FB3AGeom appears in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortGlue -- proof-setup: allow-public-import CapsFiveOK, SixCaps appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat -- proof-setup: allow-public-import KindChainWithin, KindObsChain appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import KeyIndMPrimRAMWithinWords, KeyIndMPrimSharedRoWitness, KindNoHkdfChain, bhAnsBudgetTight, deqOnAnsAt appear in public signatures
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.Cli.KindAdvFit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkQuery
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecAdv
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecR2
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.TransducerLink1
meta import Lean

/-!
# Banks-`0..1` Adversary Loop & Whole-Program 1-Stage Model Flat-Linker (`FlatModel1Exec`)

Untrusted, proofs only (`0` `sorry`, `std3` axioms only). Instantiates the unified
`FlatBank3AbortGlue` + `FlatBank3AbortExecR2.Bank3R2Ctx` engine for the 1-stage Model layout
(`FlatModel1Params`, `B_A` in Banks `0..1`, `R₂` in Bank `2`, scratch in Bank `3`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatModel1Exec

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


open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits OracleRAMTransducer RAMCfg RAMData
  RAMInstr RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot
  ShortAnsAt ansBudgetSum decodeOrDefault eqOnAnsAt evalOracleRAM evalRAMPhase packBits
  ramCanonQueriesWhere ramLoad ramProgramBits ramRunHaltsAt
  ramRunPhase restrictAnsAt runRAMHandleLoop specAnsAt
  stepFuel unpackWords wordsFor writeWords)
open _root_.SignalPqxdh (BoundedAdv CryptoWellFormedPrimitivesδ KeyIndAdversary KeyIndQuery
  QueryBudget Setup keyIndSpec primImpl)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded keyIndAnsBudget)
open CryptoVerification.E2E (bhQueryKind)
open CryptoVerification.E2E.RAM (BhG bhGame kindWire)
open CryptoVerification.E2E.Abstract (BhGA KeyIndMPrimRAMWithin MPrimGA ModelPrimBundle
  mprimAnsBudget simMPrimAdv)
open Computational.Proofs.WordRAM.Form1.Cli.KindAdvFit (allQ_query_bind_iff)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (KeyIndMPrimRAMWithinWords
  KeyIndMPrimSharedRoWitness KindNoHkdfChain KindNoHkdfLoop NoMPrimHkdfFree bhAnsBudgetTight
  deqOnAnsAt keyInd1KeyRealMPrimAdvantage_eq_realAdvantage_of_noHkdfFree
  keyInd1KeyRoMPrimSharedAdvantage_eq_roAdvantage_of_noHkdfFree noMPrimHkdfFree_map_iff
  ramMPrimWordsAt)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (ramPhaseHaltsAt_of_stepAt)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz embStage immCapC rChain
  regAdvSaveOut regAdvSaveQLen regAdvSaveRet)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (RAMDataFits fA fA_injective fR
  linkRegs packBits_length ramDataFits_empty ramDataFits_ramLoad
  regALen regAOut regAPtr regBank regBankSz regCur regOne regOutLen regOutPtr regRetIdx
  regSrcB regStage regTmp1 regTmp2 regTmp3 regW regZero streamAppendCode sysReg
  unpackWords_congr unpackWords_length wordsFor_mono writeWords_out)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt ProgAt.split_append
  liftPred ramExec ramRunWithin_eq_ramExec)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (unpackWords_writeWords_packBits)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkQuery (aflIsQueryBoundP_mono_pred
  aflIsQueryBoundP_of_ramMPrimCountAt aflIsQueryBoundP_restrictAnsAt_inr)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep (DetNonQuery dnq_branch_eq_true
  instrNoMemOp instrStraightTag instrWrittenRegs reg_ne_of_val reg_not_mem_of_val
  reg_update_apply straightCfgRun straightCfgStep straightRunOK straightStepOK writtenRegs)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortCore (FB3AGeom fb3aAdvQSlot fb3aJ1
  fb3aSlot fbBhTot fbCapOn fbCapR2Mp fbCapRecv fbCapRo fbCapSend fbCapTot fbKindCnt0 fbKindCnt1
  fbMaxKiLen relocR2Off relocR2Off_zero)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortGlue (Bank3SysInv CapsFiveOK
  SafeFromP SixCaps abortSeg_safe_and_exec_gen advQStage_det_gen bootConsts_jump_det_gen
  capsFiveOK_of_mem_support_runRestrictedSixCaps concatPackToA_advRet_tail_gen decOptBool
  decodeExecBool evalOracleRAM_eq_map_ramExec fbKindGuard_loadR2_det_gen lawfulBitCodec_bhGADomain
  none_not_mem_support_ramExec_of_halts none_not_mem_support_simMPrimShort
  ramCanonQueriesWhere_mono_ans ramExec_query_raw ramLoad_unit_empty
  ramMPrimCountAt_mono_ans ramMPrimWordsAt_mono_ans ramRunHaltsAt_mono_ans_mem
  runRestrictedSixCaps runRestrictedSixCaps_bind_eq_of_bounds safeFromP_to_phase_certs
  shortAnsNonemptyAt_mprim_keyInd simMPrimShort simulateQ_evalRAMPhase_eq_ramExec
  simulateQ_ramExec_eq_of_halts_le simulateQ_simMPrimShort stepBhCounts
  stepBhCounts_some_iff straightSeg_pure)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecR2 (Bank3R2Ctx Bank3R2Rel
  R2PresDisj bank3R2Fin_roundtrip_rel bank3R2Fin_roundtrip_safe
  bank3R2Phase_rel bank3R2Phase_safe)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecAdv (Bank3AdvCtx bank3Adv_step)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatModel1Caps (FlatModel1Params
  relocTransducer1BitsLowPC)
open Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat (KindChainWithin KindLoopWithin
  KindObsChain KindObsLoop ramMPrimCountAt)

/-- Public alias preserving the `M1CapsFiveOK` seam name for `GenericStage`. -/
abbrev M1CapsFiveOK := @CapsFiveOK

/-- Per-adversary-query glue budget (body jump + 5-step stub + `advQSeg` + `R₂` exit cushion +
`advQRetSeg` + `binTreeAux` return dispatch). -/
@[expose] def m1StepGlueA (nIO nAns w : ℕ) : ℕ :=
  42 * nIO + 21 * (nIO + nAns) + 2 * w + 60

/-- Whole-program execution time budget for the Bank-`0..3` 1-stage Model machine. -/
@[expose] def m1TotalTime (T_A nIO nAns w qTot T_R2 c_R2 q_tot_cap : ℕ) : ℕ :=
  T_A + m1StepGlueA nIO nAns w * qTot + 2 * T_R2 + 12 * c_R2 + 140 * q_tot_cap + 42 * nIO + 150

/-! ## §1. Bank-2 Context, `M1AdvRel`, & Glue Segment Lemmas -/

local macro "m1Adv_reg_val" : tactic =>
  `(tactic| (
    simp only [FlatModel1Params.regs, linkRegs, FlatBank3AbortGlue.bank3SysRegs,
      List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false, true_or, or_true,
      regZero, regOne, regW, regBank, regBankSz, regStage,
      regAPtr, regALen, regAOut, regRetIdx, regOutPtr, regOutLen,
      regTmp1, regTmp2, regTmp3, regCur, regSrcB,
      regAdvSaveOut, regAdvSaveRet, regAdvSaveQLen,
      fbMaxKiLen, fbCapR2Mp, fbCapRo, fbCapSend, fbCapRecv, fbCapOn, fbCapTot,
      fbBhTot, fbKindCnt0, fbKindCnt1, embStage, fb3aJ1, rChain, fR, fA, sysReg,
      Fin.val_mk, Fin.val_zero, Fin.val_one]
    try decide
    try pm_omega))

local macro "m1_eval_regs" : tactic =>
  `(tactic| (
    simp only [straightCfgRun, straightCfgStep, RAMData.set]
    repeat rw [reg_update_apply]
    simp only [FlatModel1Params.regs, linkRegs,
      regZero, regOne, regW, regBank, regBankSz, regStage,
      regAPtr, regALen, regAOut, regRetIdx, regOutPtr, regOutLen,
      regTmp1, regTmp2, regTmp3, regCur, regSrcB,
      regAdvSaveOut, regAdvSaveRet, regAdvSaveQLen,
      fbMaxKiLen, fbCapR2Mp, fbCapRo, fbCapSend, fbCapRecv, fbCapOn, fbCapTot,
      fbBhTot, fbKindCnt0, fbKindCnt1, fR, fA, sysReg,
      Fin.val_mk, Fin.val_zero, Fin.val_one,
      Nat.reduceEqDiff, ↓reduceIte]))

local macro "m1_nmem" : term => `(reg_not_mem_of_val (by m1Adv_reg_val))
local macro "m1_ne" : term => `(reg_ne_of_val (by m1Adv_reg_val))

section CoreGlue

private abbrev M1SysInv (M : FlatModel1Params) := Bank3SysInv (r_A := M.r_A) M.w M.n_ki

private abbrev M1CapsEq (M : FlatModel1Params) (caps : SixCaps) (d : RAMData M.regs) : Prop :=
  d.regs fbCapR2Mp = caps.1 ∧ d.regs fbCapRo = caps.2.1 ∧
  d.regs fbCapSend = caps.2.2.1 ∧ d.regs fbCapRecv = caps.2.2.2.1 ∧
  d.regs fbCapOn = caps.2.2.2.2.1 ∧ d.regs fbCapTot = caps.2.2.2.2.2

private abbrev M1BhEq (M : FlatModel1Params) (fuel_bh c0 c1 : ℕ) (d : RAMData M.regs) : Prop :=
  d.regs fbBhTot = fuel_bh ∧ d.regs fbKindCnt0 = c0 ∧ d.regs fbKindCnt1 = c1

private abbrev M1CapsFit (M : FlatModel1Params) : Prop :=
  M.c_R2_cap < 2 ^ M.w ∧ M.q_ro_cap < 2 ^ M.w ∧ M.q_send_cap < 2 ^ M.w ∧
  M.q_recv_cap < 2 ^ M.w ∧ M.q_on_cap < 2 ^ M.w ∧ M.q_tot_cap < 2 ^ M.w ∧
  M.qTot_bh_cap < 2 ^ M.w ∧ M.cnt0_cap < 2 ^ M.w ∧ M.cnt1_cap < 2 ^ M.w

private abbrev M1AnsB (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] :
    (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ :=
  ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (keyIndAnsBudget S)

private abbrev m1R2Ctx (M : FlatModel1Params) (G : FB3AGeom M.w M.slotWords) : Bank3R2Ctx where
  w := M.w; slotWords := M.slotWords; n_ki := M.n_ki; r_A := M.r_A; R₂ := M.R₂; hr₂ := M.hr₂
  abortPC := M.abortPC; kiCapHubPC := M.kiCapHubPC; r2InitDisp := M.r2InitDisp
  r2HandleDisp := M.r2HandleDisp; r2FinDisp := M.r2FinDisp; prog := M.prog; G := G
  hAbP := M.prog_segments.2.1; hKiP := M.prog_segments.2.2.1

private def IsM1R2PreservedReg (M : FlatModel1Params) (rg : Fin M.regs) : Prop :=
  rg = regAdvSaveOut ∨ rg = regAdvSaveRet ∨ rg = regAdvSaveQLen ∨
  rg = fbBhTot ∨ rg = fbKindCnt0 ∨ rg = fbKindCnt1 ∨ ∃ j : Fin M.r_A, rg = fA j

private theorem isM1R2Pres_disj (M : FlatModel1Params) (G : FB3AGeom M.w M.slotWords) :
    R2PresDisj (m1R2Ctx M G) (IsM1R2PreservedReg M) := by
  intro rg x hP hx heq; subst heq; have hr2 := M.hr₂
  rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | ⟨j, rfl⟩ <;>
    (simp only [m1R2Ctx, regAdvSaveOut, regAdvSaveRet, regAdvSaveQLen, fbBhTot, fbKindCnt0,
      fbKindCnt1, fR, fA, rChain, Fin.val_mk] at hx; pm_omega)

private abbrev m1AdvCtx (M : FlatModel1Params) (G : FB3AGeom M.w M.slotWords)
    (hLenA : M.p_A.length < 2 ^ M.w) : Bank3AdvCtx :=
  { w := M.w, r_A := M.r_A, n0 := M.nIO, advMemLim := 2 * bankSz M.w, p_A := M.p_A, prog := M.prog
    advBasePC := M.advBasePC, advQPC := M.advQPC, advHaltPC := M.advHaltPC, advDispPC := M.advDispPC
    abortPC := M.abortPC, hw_lo := G.hw_lo, hMemLim_le := by have := G.pow_eq; pm_omega
    hAdvP := M.prog_segments.2.2.2.2.2.2.2.2.2.2, hDispEq := rfl, hLenA := hLenA }

private def m1AdvQNext {r_A : ℕ} (w : ℕ) (c_A : RAMCfg r_A) (ptr len outR outLen : Fin r_A)
    (bs : List Bool) : RAMCfg r_A :=
  let pk := packBits w bs
  let nw := wordsFor w (c_A.data.regs len)
  { pc := c_A.pc + 1
    data := ⟨Function.update c_A.data.regs outLen bs.length, writeWords c_A.data.mem (c_A.data.regs outR) pk⟩
    time := c_A.time + 1 + nw + pk.length
    queries := c_A.queries + 1
    touched := c_A.touched ∪ Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + nw) ∪
      Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + pk.length) }

private structure M1AdvRel (M : FlatModel1Params) (snap2 : RAMSnapshot M.R₂.r)
    (caps : SixCaps) (fuel_bh c0 c1 : ℕ)
    (c_A : RAMCfg M.r_A) (c_L : RAMCfg M.regs) : Prop where
  hSys : M1SysInv M c_L.data
  hFits : RAMDataFits M.w c_L.data
  hCaps : M1CapsEq M caps c_L.data
  hBh : M1BhEq M fuel_bh c0 c1 c_L.data
  hEmb2 : ∀ i : Fin M.R₂.r, c_L.data.regs (fR (embStage fb3aJ1 M.hr₂ i)) = snap2.data.regs i
  hMem2 : ∀ u < bankSz M.w, c_L.data.mem (2 * bankSz M.w + u) = snap2.data.mem u
  hRegA : ∀ j : Fin M.r_A, c_L.data.regs (fA j) = c_A.data.regs j
  hMem01 : ∀ addr < 2 * bankSz M.w, c_L.data.mem addr = c_A.data.mem addr

private theorem M1AdvRel.of_keep {M : FlatModel1Params} {snap2 : RAMSnapshot M.R₂.r}
    {caps : SixCaps} {fuel_bh c0 c1 : ℕ} {c_A c_A' : RAMCfg M.r_A} {c_L c_L' : RAMCfg M.regs}
    (hRel : M1AdvRel M snap2 caps fuel_bh c0 c1 c_A c_L)
    (hK : ∀ rg : Fin M.regs, rg.val < 2198 →
      rg.val ∉ ([5, 10, 11, 12, 13, 16, 17, 18, 19, 20] : List ℕ) →
      c_L'.data.regs rg = c_L.data.regs rg)
    (hFits' : RAMDataFits M.w c_L'.data)
    (hMemOut : ∀ addr, 2 * bankSz M.w ≤ addr → c_L'.data.mem addr = c_L.data.mem addr)
    (hRegA : ∀ j : Fin M.r_A, c_L'.data.regs (fA j) = c_A'.data.regs j)
    (hMem01 : ∀ addr < 2 * bankSz M.w, c_L'.data.mem addr = c_A'.data.mem addr) :
    M1AdvRel M snap2 caps fuel_bh c0 c1 c_A' c_L' := by
  have hk := fun (rg : Fin M.regs) (h1 : rg.val < 2198) (h2 : rg.val ∉ ([5, 10, 11, 12, 13, 16, 17, 18, 19, 20] : List ℕ)) => hK rg h1 h2
  exact
    { hSys := hRel.hSys.of_eq (hk _ (by m1Adv_reg_val) (by m1Adv_reg_val))
        (hk _ (by m1Adv_reg_val) (by m1Adv_reg_val)) (hk _ (by m1Adv_reg_val) (by m1Adv_reg_val))
        (hk _ (by m1Adv_reg_val) (by m1Adv_reg_val)) (hk _ (by m1Adv_reg_val) (by m1Adv_reg_val))
      hFits := hFits'
      hCaps := ⟨(hk _ (by m1Adv_reg_val) (by m1Adv_reg_val)).trans hRel.hCaps.1,
        (hk _ (by m1Adv_reg_val) (by m1Adv_reg_val)).trans hRel.hCaps.2.1,
        (hk _ (by m1Adv_reg_val) (by m1Adv_reg_val)).trans hRel.hCaps.2.2.1,
        (hk _ (by m1Adv_reg_val) (by m1Adv_reg_val)).trans hRel.hCaps.2.2.2.1,
        (hk _ (by m1Adv_reg_val) (by m1Adv_reg_val)).trans hRel.hCaps.2.2.2.2.1,
        (hk _ (by m1Adv_reg_val) (by m1Adv_reg_val)).trans hRel.hCaps.2.2.2.2.2⟩
      hBh := ⟨(hk _ (by m1Adv_reg_val) (by m1Adv_reg_val)).trans hRel.hBh.1,
        (hk _ (by m1Adv_reg_val) (by m1Adv_reg_val)).trans hRel.hBh.2.1,
        (hk _ (by m1Adv_reg_val) (by m1Adv_reg_val)).trans hRel.hBh.2.2⟩
      hEmb2 := fun i => (hk _ (by have := i.isLt; have := M.hr₂; m1Adv_reg_val)
        (by m1Adv_reg_val)).trans (hRel.hEmb2 i)
      hMem2 := fun u hu => (hMemOut _ (by pm_omega)).trans (hRel.hMem2 u hu)
      hRegA := hRegA, hMem01 := hMem01 }

private theorem M1AdvRel.of_fr_mem {M : FlatModel1Params} {snap2 : RAMSnapshot M.R₂.r}
    {caps : SixCaps} {fuel_bh c0 c1 : ℕ} {c_A c_A' : RAMCfg M.r_A} {c_L c_L' : RAMCfg M.regs}
    (hRel : M1AdvRel M snap2 caps fuel_bh c0 c1 c_A c_L)
    (hFr : ∀ rg : Fin M.regs, rg ≠ regAPtr → rg ≠ regALen → rg ≠ regAOut → rg ≠ regRetIdx →
      c_L'.data.regs rg = c_L.data.regs rg)
    (hFits' : RAMDataFits M.w c_L'.data) (hMem : c_L'.data.mem = c_L.data.mem)
    (hAEnd : c_A'.data = c_A.data) :
    M1AdvRel M snap2 caps fuel_bh c0 c1 c_A' c_L' :=
  hRel.of_keep
    (fun rg _ hN => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hN
      exact hFr rg m1_ne m1_ne m1_ne m1_ne)
    hFits' (fun _ _ => by rw [hMem])
    (fun j => (hFr _ m1_ne m1_ne m1_ne m1_ne).trans ((hRel.hRegA j).trans (by rw [hAEnd])))
    (fun a ha => by rw [hMem, hAEnd]; exact hRel.hMem01 a ha)

private theorem M1AdvRel.set_fA {M : FlatModel1Params} {snap2 : RAMSnapshot M.R₂.r}
    {caps : SixCaps} {fuel_bh c0 c1 : ℕ} {c_A : RAMCfg M.r_A} {c_L : RAMCfg M.regs}
    (hRel : M1AdvRel M snap2 caps fuel_bh c0 c1 c_A c_L)
    (d : Fin M.r_A) {v : ℕ} (hv : Fits M.w v) (c_A' : RAMCfg M.r_A) (c_L' : RAMCfg M.regs)
    (hdA : c_A'.data = c_A.data.set d v) (hdL : c_L'.data = c_L.data.set (fA d) v) :
    M1AdvRel M snap2 caps fuel_bh c0 c1 c_A' c_L' :=
  hRel.of_keep
    (fun rg hLo _ => by rw [hdL]; dsimp only [RAMData.set]; rw [Function.update_of_ne (reg_ne_of_val (by m1Adv_reg_val))])
    ⟨fun rg => by
      rw [hdL]; dsimp only [RAMData.set]
      by_cases hEq : rg = fA d
      · subst hEq; rw [Function.update_self]; exact hv
      · rw [Function.update_of_ne hEq]; exact hRel.hFits.1 rg,
     by rw [hdL]; exact hRel.hFits.2⟩
    (fun _ _ => by rw [hdL]; rfl)
    (fun j => by
      rw [hdA, hdL]; dsimp only [RAMData.set]
      by_cases hEq : j = d
      · subst hEq; rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne (fun h => hEq (fA_injective h)), Function.update_of_ne hEq]
        exact hRel.hRegA j)
    (fun addr haddr => by rw [hdA, hdL]; exact hRel.hMem01 addr haddr)

private theorem m1AdvQSeg_det {S : Setup} {ℓ : ℕ}
    (M : FlatModel1Params) (G : FB3AGeom M.w M.slotWords) {maxTime : ℕ}
    (snap2 : RAMSnapshot M.R₂.r) {caps : SixCaps} {fuel_bh c0 c1 : ℕ}
    {c_A : RAMCfg M.r_A} (c : RAMCfg M.regs) (gq : (BhGA S ℓ).Domain)
    (hpc : c.pc = M.advQPC) (hRel : M1AdvRel M snap2 caps fuel_bh c0 c1 c_A c)
    (hUnp : unpackWords M.w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) = BitCodec.encode gq)
    (hSrcBank : c.data.regs regAPtr + wordsFor M.w (c.data.regs regALen) ≤ 2 * bankSz M.w)
    (hGqLe : (BitCodec.encode gq).length ≤ M.nIO) (hIOFit : M.nIO < 2 ^ M.w)
    (hSlotW : wordsFor M.w (BitCodec.encode gq).length + 1 ≤ M.slotWords)
    (hTime : c.time + (42 * (BitCodec.encode gq).length + 34) ≤ maxTime) :
    match stepBhCounts fuel_bh c0 c1 gq with
    | none =>
        ∃ c_ab : RAMCfg M.regs, DetNonQuery M.w M.prog maxTime c c_ab ∧
          c_ab.pc = M.abortPC ∧ M1SysInv M c_ab.data ∧
          (∀ a ∈ c_ab.touched, a ∈ c.touched ∨ a < 4 * bankSz M.w) ∧
          c_ab.time ≤ c.time + (21 * (BitCodec.encode gq).length + 22)
    | some (fuel', c0', c1') =>
        ∃ (c₂_load : RAMCfg M.R₂.r) (c' : RAMCfg M.regs),
          ramLoad M.w snap2 (BitCodec.encode gq) = some c₂_load ∧
          DetNonQuery M.w M.prog maxTime c c' ∧
          c'.pc = M.r2HandlePC + relocR2Off M.R₂.handleP c₂_load.pc ∧ c₂_load.time = 0 ∧
          Bank3R2Rel (m1R2Ctx M G) caps c₂_load c' ∧
          c'.data.regs regAdvSaveOut = c.data.regs regAOut ∧
          c'.data.regs regAdvSaveRet = c.data.regs regRetIdx ∧
          c'.data.regs regAdvSaveQLen = (BitCodec.encode gq).length ∧
          M1BhEq M fuel' c0' c1' c'.data ∧
          unpackWords M.w c'.data.mem (fb3aAdvQSlot M.w M.slotWords) (BitCodec.encode gq).length =
            BitCodec.encode gq ∧
          (∀ j : Fin M.r_A, c'.data.regs (fA j) = c_A.data.regs j) ∧
          (∀ addr < 2 * bankSz M.w, c'.data.mem addr = c_A.data.mem addr) ∧
          (∀ a ∈ c'.touched, a ∈ c.touched ∨ a < 4 * bankSz M.w) ∧
          c'.time ≤ c.time + (42 * (BitCodec.encode gq).length + 34) := by
  have hwLo := G.hw_lo; have hPow := G.pow_eq; have hSlotFit := G.hSlot_fit; have hBkGe := G.bank_ge_32
  have hPC := M.pcEqs
  have hLenEq : c.data.regs regALen = (BitCodec.encode gq).length := by
    have h := unpackWords_length (w := M.w) (by pm_omega) c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)
    rw [hUnp] at h; exact h.symm
  obtain ⟨hP1, hJmpP⟩ := ProgAt.split_append M.prog_segments.2.2.2.2.2.2.1
  obtain ⟨hP2, hLoadP⟩ := ProgAt.split_append hP1
  obtain ⟨hP3, hBankP⟩ := ProgAt.split_append hP2
  obtain ⟨hP4, hKgP⟩ := ProgAt.split_append hP3
  obtain ⟨hP5, hChkP⟩ := ProgAt.split_append hP4
  obtain ⟨hHdrP, hStrP⟩ := ProgAt.split_append hP5
  obtain ⟨c_s, dStg, hpcS, hmemS, _, hCsAO, hCsRet, hCsQL', hCsSt, hFrS, hTcS, htS⟩ :=
    advQStage_det_gen (w := M.w) (slotWords := M.slotWords) (n_ki := M.n_ki) (basePC := M.advQPC)
      (maxTime := maxTime) regStage (Or.inr rfl) hwLo hPow hSlotFit hHdrP (by simpa using hStrP)
      (by rw [M.prog_length_eq]; simp; pm_omega) c hpc hRel.hSys hRel.hFits hSrcBank
      (by rw [hLenEq]; exact hSlotW) (by rw [hLenEq]; pm_omega)
  have hCsQL : c_s.data.regs regAdvSaveQLen = (BitCodec.encode gq).length := hCsQL'.trans hLenEq
  let chk2 : RAMProgram M.regs :=
    [.const regTmp1 (min M.nIO (2 ^ M.w - 1)), .branch (.lt regTmp1 regAdvSaveQLen) M.abortPC]
  have hOK2 : straightRunOK M.w chk2 c_s := by
    simp only [chk2, straightRunOK, straightStepOK, straightCfgStep, RAMData.set,
      Function.update_of_ne (m1_ne : (regAdvSaveQLen : Fin M.regs) ≠ regTmp1),
      Function.update_self, hCsQL]
    exact ⟨by unfold Fits; pm_omega, by pm_omega, trivial⟩
  let l := straightCfgRun chk2 c_s
  obtain ⟨dChk, hpcL, htL, hmL, _, htcL, hLFr'⟩ := straightSeg_pure (maxTime := maxTime) c_s l 2
    (by simpa [streamAppendCode, Nat.add_assoc] using hChkP) hpcS
    (by rw [hLenEq] at htS; pm_omega) hOK2 rfl rfl
  have dPre := dStg.trans dChk
  have hLNe : ∀ rg : Fin M.regs, rg.val ≠ 16 → l.data.regs rg = c_s.data.regs rg := fun rg hrg =>
    hLFr' rg (by simp [chk2, writtenRegs, instrWrittenRegs]; exact m1_ne)
  have hLFr : ∀ rg : Fin M.regs,
      rg ∉ ([regStage, regSrcB, regCur, regTmp1, regTmp2, regTmp3,
        regAdvSaveOut, regAdvSaveRet, regAdvSaveQLen] : List _) →
      l.data.regs rg = c.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    exact (hLFr' rg (by simp [chk2, writtenRegs, instrWrittenRegs, hrg])).trans (hFrS rg (by simp [hrg]))
  have hLSt : l.data.regs regStage = fb3aAdvQSlot M.w M.slotWords := (hLNe _ (by m1Adv_reg_val)).trans hCsSt
  have hLQL : l.data.regs regAdvSaveQLen = (BitCodec.encode gq).length := (hLNe _ (by m1Adv_reg_val)).trans hCsQL
  have hUnpL : unpackWords M.w l.data.mem (fb3aAdvQSlot M.w M.slotWords) (BitCodec.encode gq).length =
      BitCodec.encode gq := by
    rw [hmL, hmemS, hUnp]; exact unpackWords_writeWords_packBits (by pm_omega) _ _ _
  have hTcL : ∀ a ∈ l.touched, a ∈ c.touched ∨ a < 4 * bankSz M.w := fun a ha => hTcS a (htcL ▸ ha)
  have hMemL2 : ∀ u < bankSz M.w, l.data.mem (2 * bankSz M.w + u) = snap2.data.mem u := fun u hu => by
    rw [hmL, hmemS, writeWords_out _ _ _ _ (Or.inl (by unfold fb3aAdvQSlot fb3aSlot; pm_omega))]
    exact hRel.hMem2 u hu
  have hKgRes := fbKindGuard_loadR2_det_gen (S := S) (ℓ := ℓ) (w := M.w) (slotWords := M.slotWords)
    (n_ki := M.n_ki) (r_A := M.r_A) (r₂ := M.R₂.r) (abortPC := M.abortPC) (kgPC := M.advQPC + 29)
    (r2HandlePC := M.r2HandlePC) (slotAddr := fb3aAdvQSlot M.w M.slotWords) (maxTime := maxTime)
    regAdvSaveQLen hwLo hPow hBkGe (by unfold fb3aAdvQSlot fb3aSlot; pm_omega) m1_nmem
    (by simpa [streamAppendCode, Nat.add_assoc] using hKgP)
    (by simpa [streamAppendCode, Nat.add_assoc] using hBankP)
    (by simpa [streamAppendCode, Nat.add_assoc] using hLoadP)
    (by simpa [streamAppendCode, Nat.add_assoc] using hJmpP)
    (by rw [M.prog_length_eq]; simp; pm_omega)
    snap2 l gq hpcL (hRel.hSys.of_frame hLFr (by m1Adv_reg_val))
    (dPre.preserves_ramDataFits hRel.hFits) hLSt hLQL hUnpL hSlotW hMemL2
    (by rw [hLenEq] at htS; pm_omega)
  rw [hLFr fbBhTot m1_nmem, hLFr fbKindCnt0 m1_nmem, hLFr fbKindCnt1 m1_nmem,
      hRel.hBh.1, hRel.hBh.2.1, hRel.hBh.2.2] at hKgRes
  cases hSt : stepBhCounts fuel_bh c0 c1 gq with
  | none =>
      rw [hSt] at hKgRes; obtain ⟨c_ab, dAb, hpcAb, hSysAb, _, htcAb, htAb⟩ := hKgRes
      exact ⟨c_ab, dPre.trans dAb, hpcAb, hSysAb,
        fun a ha => (htcAb a ha).elim (hTcL a) Or.inr, by rw [hLenEq] at htS; pm_omega⟩
  | some tr =>
      rcases tr with ⟨fuel', c0', c1'⟩; rw [hSt] at hKgRes
      obtain ⟨c₂_load, c', hLoad2, dKg, hpc', hc2pc, hc2t, _, hc2r, hSys', hFits', hBk',
        hBh', hC0', hC1', hMem', hMem2', hFrKg, _, htc', ht'⟩ := hKgRes
      have hKeep : ∀ rg : Fin M.regs,
          rg.val ∉ ([3, 5, 15, 16, 17, 18, 19, 20, 25, 26, 27, 70, 71, 72] : List ℕ) →
          c'.data.regs rg = c.data.regs rg := fun rg hrg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        exact (hFrKg rg m1_nmem).trans (hLFr rg m1_nmem)
      refine ⟨c₂_load, c', hLoad2, dPre.trans dKg,
        by rw [hpc', hc2pc, relocR2Off_zero, Nat.add_zero], hc2t,
        ⟨hSys', hFits', hBk',
         (hKeep _ (by m1Adv_reg_val)).trans hRel.hCaps.1, (hKeep _ (by m1Adv_reg_val)).trans hRel.hCaps.2.1,
         (hKeep _ (by m1Adv_reg_val)).trans hRel.hCaps.2.2.1, (hKeep _ (by m1Adv_reg_val)).trans hRel.hCaps.2.2.2.1,
         (hKeep _ (by m1Adv_reg_val)).trans hRel.hCaps.2.2.2.2.1, (hKeep _ (by m1Adv_reg_val)).trans hRel.hCaps.2.2.2.2.2,
         fun i => (hKeep _ (by m1Adv_reg_val)).trans ((hRel.hEmb2 i).trans (congrFun hc2r i).symm), hMem2'⟩,
        (hFrKg _ m1_nmem).trans ((hLNe _ (by m1Adv_reg_val)).trans hCsAO),
        (hFrKg _ m1_nmem).trans ((hLNe _ (by m1Adv_reg_val)).trans hCsRet),
        (hFrKg _ m1_nmem).trans hLQL, ⟨hBh', hC0', hC1'⟩, ?_,
        fun j => (hKeep _ (by m1Adv_reg_val)).trans (hRel.hRegA j),
        fun addr ha => by
          rw [hMem', writeWords_out _ _ _ _ (Or.inl ha), hmL, hmemS,
            writeWords_out _ _ _ _ (Or.inl (by unfold fb3aAdvQSlot fb3aSlot; pm_omega))]
          exact hRel.hMem01 addr ha,
        fun a ha => (htc' a ha).elim (hTcL a) Or.inr, by rw [hLenEq] at htS; pm_omega⟩
      refine (unpackWords_congr M.w (fb3aAdvQSlot M.w M.slotWords) (BitCodec.encode gq).length
        fun j hj => ?_).trans hUnpL
      rw [hMem']; apply writeWords_out; right
      rw [List.length_cons, packBits_length (by pm_omega)]; unfold fb3aAdvQSlot fb3aSlot; pm_omega

private theorem m1AdvQRetSeg_abort_zero (M : FlatModel1Params) {maxTime : ℕ}
    (c : RAMCfg M.regs) (hpc : c.pc = M.advQRetPC) (hSys : M1SysInv M c.data)
    (hZero : c.data.regs regOutLen = 0) (hTime : c.time + 1 ≤ maxTime) :
    ∃ c_ab : RAMCfg M.regs, DetNonQuery M.w M.prog maxTime c c_ab ∧
      c_ab.pc = M.abortPC ∧ M1SysInv M c_ab.data ∧ c_ab.touched = c.touched ∧ c_ab.time = c.time + 1 := by
  obtain ⟨hP1, _⟩ := ProgAt.split_append M.prog_segments.2.2.2.2.2.2.2.1
  obtain ⟨hHdrP, _⟩ := ProgAt.split_append hP1
  exact ⟨_, dnq_branch_eq_true c (by rw [hpc]; simpa using hHdrP 0 (by simp)) (by rw [hZero, hSys.1]) hTime,
    rfl, hSys, rfl, rfl⟩

/-- Unified `advQRetSeg → binTreeAux → M1AdvRel` return builder shared by `m1AdvLoop_{safe,eq}`. -/
private theorem m1AdvQRet_to_next {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (M : FlatModel1Params) (G : FB3AGeom M.w M.slotWords) {maxTime_L : ℕ}
    {gq : (BhGA S ℓ).Domain} {ans : (BhGA S ℓ).Range gq} {out_R : List Bool}
    {c_A : RAMCfg M.r_A} {ptr len outR outLen : Fin M.r_A} {k : ℕ}
    {c_R_end : RAMCfg M.R₂.r} {caps_ex : SixCaps} {fuel' c0' c1' : ℕ}
    {c_r2 c_exit : RAMCfg M.regs}
    (hLenFit : 1 + M.nIO + M.nAns < 2 ^ M.w) (hSlot : wordsFor M.w M.nIO + 1 ≤ M.slotWords)
    (hGqLen : (BitCodec.encode gq).length ≤ M.nIO)
    (hOutNE : out_R ≠ []) (hOutLe : out_R.length ≤ M.nAns)
    (hEnc : BitCodec.encode (⟨gq, ans⟩ : Σ q' : (BhGA S ℓ).Domain, (BhGA S ℓ).Range q') =
      BitCodec.encode gq ++ out_R)
    (hDstBank : c_A.data.regs outR + wordsFor M.w ((BitCodec.encode gq).length + out_R.length) ≤ 2 * bankSz M.w)
    (hpcEx : c_exit.pc = M.advQRetPC) (hRelEx : Bank3R2Rel (m1R2Ctx M G) caps_ex c_R_end c_exit)
    (hOEq : unpackWords M.w c_exit.data.mem (c_exit.data.regs regOutPtr) (c_exit.data.regs regOutLen) = out_R)
    (hOB : 2 * bankSz M.w ≤ c_exit.data.regs regOutPtr ∧
      c_exit.data.regs regOutPtr + wordsFor M.w (c_exit.data.regs regOutLen) ≤ 3 * bankSz M.w)
    (hTcEx : ∀ a ∈ c_exit.touched, a < 4 * bankSz M.w)
    (hMemOut : ∀ addr, (addr < 2 * bankSz M.w ∨ 3 * bankSz M.w ≤ addr) → c_exit.data.mem addr = c_r2.data.mem addr)
    (hPr : ∀ rg, IsM1R2PreservedReg M rg → c_exit.data.regs rg = c_r2.data.regs rg)
    (hSaveOut : c_r2.data.regs regAdvSaveOut = c_A.data.regs outR)
    (hSaveRet : c_r2.data.regs regAdvSaveRet = k)
    (hSaveQL : c_r2.data.regs regAdvSaveQLen = (BitCodec.encode gq).length)
    (hBhR2 : M1BhEq M fuel' c0' c1' c_r2.data)
    (hQSlotR2 : unpackWords M.w c_r2.data.mem (fb3aAdvQSlot M.w M.slotWords) (BitCodec.encode gq).length = BitCodec.encode gq)
    (hAdvRegR2 : ∀ j : Fin M.r_A, c_r2.data.regs (fA j) = c_A.data.regs j)
    (hAdvMemR2 : ∀ addr < 2 * bankSz M.w, c_r2.data.mem addr = c_A.data.mem addr)
    (hBinNext : ∀ c_disp : RAMCfg M.regs,
      c_disp.pc = M.advDispPC → RAMDataFits M.w c_disp.data → c_disp.data.regs regRetIdx = k →
      c_disp.data.regs regSrcB =
        (BitCodec.encode (⟨gq, ans⟩ : Σ q' : (BhGA S ℓ).Domain, (BhGA S ℓ).Range q')).length →
      (∀ j : Fin M.r_A, c_disp.data.regs (fA j) = c_A.data.regs j) →
      c_disp.time + (2 * M.w + 2) ≤ maxTime_L →
      ∃ c_n : RAMCfg M.regs,
        DetNonQuery M.w M.prog maxTime_L c_disp c_n ∧ c_n.pc = M.advBasePC + (c_A.pc + 1) ∧
        RAMDataFits M.w c_n.data ∧ c_n.data.mem = c_disp.data.mem ∧
        (∀ rg : Fin M.regs, rg.val < 2198 → rg.val ≠ 16 → c_n.data.regs rg = c_disp.data.regs rg) ∧
        (∀ j : Fin M.r_A, c_n.data.regs (fA j) =
          Function.update c_A.data.regs outLen
            (BitCodec.encode (⟨gq, ans⟩ : Σ q' : (BhGA S ℓ).Domain, (BhGA S ℓ).Range q')).length j) ∧
        c_n.touched = c_disp.touched ∧ c_n.time ≤ c_disp.time + (2 * M.w + 2))
    (hTimeEx : c_exit.time + (21 * (M.nIO + M.nAns) + 14) + (2 * M.w + 2) ≤ maxTime_L) :
    let c_A_next := m1AdvQNext M.w c_A ptr len outR outLen
      (BitCodec.encode (⟨gq, ans⟩ : Σ q' : (BhGA S ℓ).Domain, (BhGA S ℓ).Range q'))
    ∃ c_n : RAMCfg M.regs,
      DetNonQuery M.w M.prog maxTime_L c_exit c_n ∧ c_n.pc = M.advBasePC + c_A_next.pc ∧
      M1AdvRel M ⟨c_R_end.data, c_R_end.touched⟩ caps_ex fuel' c0' c1' c_A_next c_n ∧
      (∀ a ∈ c_n.touched, a < 4 * bankSz M.w) ∧
      c_n.time ≤ c_exit.time + (21 * (M.nIO + M.nAns) + 2 * M.w + 16) := by
  have hwLo := G.hw_lo; have hPow := G.pow_eq; have hSlotFit := G.hSlot_fit; have hBkGe := G.bank_ge_32
  have hPC := M.pcEqs
  have hOLEq : c_exit.data.regs regOutLen = out_R.length := by
    have h := unpackWords_length (w := M.w) (by pm_omega) c_exit.data.mem (c_exit.data.regs regOutPtr) (c_exit.data.regs regOutLen)
    rw [hOEq] at h; exact h.symm
  have hQLEx : c_exit.data.regs regAdvSaveQLen = (BitCodec.encode gq).length :=
    (hPr regAdvSaveQLen (Or.inr (Or.inr (Or.inl rfl)))).trans hSaveQL
  have hOutEx : c_exit.data.regs regAdvSaveOut = c_A.data.regs outR :=
    (hPr regAdvSaveOut (Or.inl rfl)).trans hSaveOut
  have hRetEx : c_exit.data.regs regAdvSaveRet = k :=
    (hPr regAdvSaveRet (Or.inr (Or.inl rfl))).trans hSaveRet
  have hSlotW : wordsFor M.w (c_exit.data.regs regAdvSaveQLen) ≤ M.slotWords := by
    rw [hQLEx]; exact (wordsFor_mono M.w hGqLen).trans (by pm_omega)
  have hQSlotEx : unpackWords M.w c_exit.data.mem (fb3aAdvQSlot M.w M.slotWords) (c_exit.data.regs regAdvSaveQLen) =
      BitCodec.encode gq := by
    rw [hQLEx]
    refine (unpackWords_congr M.w (fb3aAdvQSlot M.w M.slotWords) (BitCodec.encode gq).length fun j _ => ?_).trans hQSlotR2
    exact hMemOut _ (Or.inr (by unfold fb3aAdvQSlot fb3aSlot; pm_omega))
  obtain ⟨hP1, hTail⟩ := ProgAt.split_append M.prog_segments.2.2.2.2.2.2.2.1
  obtain ⟨hHdrP, hCatP⟩ := ProgAt.split_append hP1
  let hdr6 : RAMProgram M.regs :=
    [.branch (.eq regOutLen regZero) M.abortPC, .const regTmp1 (min M.nAns (2 ^ M.w - 1)),
     .branch (.lt regTmp1 regOutLen) M.abortPC, .const regStage (fb3aAdvQSlot M.w M.slotWords),
     .copy regALen regAdvSaveQLen, .copy regAOut regAdvSaveOut]
  have hOK6 : straightRunOK M.w hdr6 c_exit := by
    dsimp only [hdr6, straightRunOK, straightStepOK, straightCfgStep, RAMData.set]
    simp only [hRelEx.1.1, Function.update_self,
      Function.update_of_ne (reg_ne_of_val (by m1Adv_reg_val) : (regOutLen : Fin M.regs) ≠ regTmp1)]
    have hPos : 0 < c_exit.data.regs regOutLen := by rw [hOLEq]; exact List.length_pos_iff.2 hOutNE
    exact ⟨by pm_omega, by unfold Fits; pm_omega, by rw [hOLEq]; pm_omega,
      by unfold fb3aAdvQSlot fb3aSlot Fits; pm_omega, trivial, trivial, trivial⟩
  let s6 := straightCfgRun hdr6 c_exit
  obtain ⟨dHdr, hpc6, ht6, hm6, _, htc6, hS6Fr'⟩ := straightSeg_pure (maxTime := maxTime_L) c_exit s6 6
    hHdrP hpcEx (by pm_omega) hOK6 (by simp [instrStraightTag]) (by simp [instrNoMemOp])
  have hS6Fr : ∀ rg : Fin M.regs, rg ∉ ([regStage, regALen, regAOut, regTmp1] : List _) →
      s6.data.regs rg = c_exit.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    exact hS6Fr' rg (by simp [writtenRegs, instrWrittenRegs, hrg.1, hrg.2.1, hrg.2.2.1, hrg.2.2.2])
  have hS6St : s6.data.regs regStage = fb3aAdvQSlot M.w M.slotWords := by dsimp only [s6, hdr6]; m1_eval_regs
  have hS6AL : s6.data.regs regALen = c_exit.data.regs regAdvSaveQLen := by dsimp only [s6, hdr6]; m1_eval_regs
  have hS6AO : s6.data.regs regAOut = c_exit.data.regs regAdvSaveOut := by dsimp only [s6, hdr6]; m1_eval_regs
  have hS6OP : s6.data.regs regOutPtr = c_exit.data.regs regOutPtr := hS6Fr _ (reg_not_mem_of_val (by m1Adv_reg_val))
  have hS6OL : s6.data.regs regOutLen = c_exit.data.regs regOutLen := hS6Fr _ (reg_not_mem_of_val (by m1Adv_reg_val))
  obtain ⟨c_disp, dTail, hpcD, hSysD, hFitsD, hRetD, hSrcBD, hmemD, hFrD, _, htcD, htD⟩ :=
    concatPackToA_advRet_tail_gen (w := M.w) (slotWords := M.slotWords) (n_ki := M.n_ki)
      (catPC := M.advQRetPC + 6) (advDispPC := M.advDispPC) (maxTime := maxTime_L)
      hwLo hPow hSlotFit hBkGe (by simpa using hCatP) (by simpa [Nat.add_assoc] using hTail)
      (by rw [M.prog_length_eq]; simp; pm_omega) s6 (BitCodec.encode gq) (c_exit.data.regs regAdvSaveQLen)
      (c_exit.data.regs regOutLen) hpc6 (hRelEx.1.of_frame hS6Fr (by m1Adv_reg_val))
      (dHdr.preserves_ramDataFits hRelEx.2.1) hS6St hS6AL hS6OL (by rw [hm6]; exact hQSlotEx)
      (by rw [hS6OP]; pm_omega) (by rw [hS6AO, hS6OP, hOutEx, hQLEx, hOLEq]; pm_omega)
      hSlotW (by unfold Fits; rw [hQLEx, hOLEq]; pm_omega) (by rw [hQLEx, hOLEq]; pm_omega)
  have hKeepD : ∀ rg : Fin M.regs, rg.val ∉ ([5, 11, 12, 13, 16, 17, 18, 19, 20] : List ℕ) →
      c_disp.data.regs rg = c_exit.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    exact (hFrD rg (reg_not_mem_of_val (by m1Adv_reg_val))).trans (hS6Fr rg (reg_not_mem_of_val (by m1Adv_reg_val)))
  have hRegAD : ∀ j : Fin M.r_A, c_disp.data.regs (fA j) = c_A.data.regs j := fun j =>
    (hKeepD _ (by m1Adv_reg_val)).trans
      ((hPr (fA j) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, rfl⟩))))))).trans (hAdvRegR2 j))
  obtain ⟨c_n, dBin, hpcN, hFN, hMemN, hKN, hRegN, hTcN, htN⟩ :=
    hBinNext c_disp hpcD hFitsD (hRetD.trans ((hS6Fr _ (reg_not_mem_of_val (by m1Adv_reg_val))).trans hRetEx))
      (by rw [hSrcBD, hm6, hS6OP, hOEq, ← hEnc]) hRegAD (by rw [hQLEx, hOLEq] at htD; pm_omega)
  have hKeepN : ∀ rg : Fin M.regs, rg.val < 2198 →
      rg.val ∉ ([5, 11, 12, 13, 16, 17, 18, 19, 20] : List ℕ) →
      c_n.data.regs rg = c_exit.data.regs rg := fun rg hLo hN =>
    (hKN rg hLo (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hN; pm_omega)).trans (hKeepD rg hN)
  refine ⟨c_n, (dHdr.trans dTail).trans dBin, hpcN,
    { hSys := hSysD.of_eq (hKN _ (by m1Adv_reg_val) (by m1Adv_reg_val)) (hKN _ (by m1Adv_reg_val) (by m1Adv_reg_val))
        (hKN _ (by m1Adv_reg_val) (by m1Adv_reg_val)) (hKN _ (by m1Adv_reg_val) (by m1Adv_reg_val))
        (hKN _ (by m1Adv_reg_val) (by m1Adv_reg_val))
      hFits := hFN
      hCaps := ⟨(hKeepN _ (by m1Adv_reg_val) (by m1Adv_reg_val)).trans hRelEx.2.2.2.1,
        (hKeepN _ (by m1Adv_reg_val) (by m1Adv_reg_val)).trans hRelEx.2.2.2.2.1,
        (hKeepN _ (by m1Adv_reg_val) (by m1Adv_reg_val)).trans hRelEx.2.2.2.2.2.1,
        (hKeepN _ (by m1Adv_reg_val) (by m1Adv_reg_val)).trans hRelEx.2.2.2.2.2.2.1,
        (hKeepN _ (by m1Adv_reg_val) (by m1Adv_reg_val)).trans hRelEx.2.2.2.2.2.2.2.1,
        (hKeepN _ (by m1Adv_reg_val) (by m1Adv_reg_val)).trans hRelEx.2.2.2.2.2.2.2.2.1⟩
      hBh := ⟨(hKeepN _ (by m1Adv_reg_val) (by m1Adv_reg_val)).trans ((hPr fbBhTot (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans hBhR2.1),
        (hKeepN _ (by m1Adv_reg_val) (by m1Adv_reg_val)).trans ((hPr fbKindCnt0 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).trans hBhR2.2.1),
        (hKeepN _ (by m1Adv_reg_val) (by m1Adv_reg_val)).trans ((hPr fbKindCnt1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))).trans hBhR2.2.2)⟩
      hEmb2 := fun i => (hKeepN _ (by have := i.isLt; have := M.hr₂; m1Adv_reg_val) (by m1Adv_reg_val)).trans (hRelEx.2.2.2.2.2.2.2.2.2.1 i)
      hMem2 := fun u hu => by
        rw [hMemN, hmemD, hm6, hS6AO, hS6OP, hOEq, ← hEnc, hOutEx]
        rw [writeWords_out _ _ _ _ (Or.inr (by rw [packBits_length (by pm_omega), hEnc, List.length_append]; pm_omega))]
        exact hRelEx.2.2.2.2.2.2.2.2.2.2 u hu
      hRegA := hRegN
      hMem01 := fun addr haddr => by
        dsimp only [m1AdvQNext]
        rw [hMemN, hmemD, hm6, hS6AO, hS6OP, hOEq, ← hEnc, hOutEx]
        unfold writeWords
        split_ifs with hIn
        · rfl
        · exact (hMemOut addr (Or.inl haddr)).trans (hAdvMemR2 addr haddr) },
    fun a ha => (htcD a (hTcN ▸ ha)).elim (fun h => hTcEx a (htc6 ▸ h)) id,
    by rw [hQLEx, hOLEq] at htD; pm_omega⟩

end CoreGlue

/-! ## §2. Six-Cap Support, `m1RunLoopRestricted`, & Probabilistic Helpers -/

section AdvHelpers

private theorem m1DecEncBh {S : Setup} {ℓ : ℕ} (gq : (BhGA S ℓ).Domain) :
    1 ≤ (BitCodec.encode gq).length ∧ BitCodec.decode (BitCodec.encode gq) = some (gq, []) :=
  ⟨by rcases gq with a | b <;> (change 1 ≤ (_ :: _).length; simp),
   by simpa using lawfulBitCodec_bhGADomain S ℓ gq []⟩

private theorem decOptBool_false_eq {r : ℕ} : (decOptBool (r := r) false) = decodeExecBool :=
  funext fun o => by rcases o with _ | ⟨_, _⟩ <;> rfl

private theorem m1LiftPred_inl {α : Type} (p : α → Bool) (u : ℕ) : liftPred p (.inl u) = false := rfl
private theorem m1LiftPred_inr {α : Type} (p : α → Bool) (a : α) : liftPred p (.inr a) = p a := rfl

private theorem m1TcSub {w : ℕ} {t s : Finset ℕ} (hTcL : ∀ a ∈ t, a < 4 * bankSz w)
    (hs : s ⊆ t ∪ Finset.Ico 0 (2 * bankSz w)) : ∀ a ∈ s, a < 4 * bankSz w := fun a ha => by
  rcases Finset.mem_union.1 (hs ha) with ha1 | ha2
  · exact hTcL a ha1
  · rw [Finset.mem_Ico] at ha2; pm_omega

private noncomputable def m1RunLoopRestricted {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimBundle ℓ Pt) (w : ℕ) (R : OracleRAMTransducer)
    (ans0 : (BhGA S ℓ).Domain → ℕ)
    (K_fin : Bool × RAMSnapshot R.r →
      OracleComp (unifSpec + specAnsAt (keyIndSpec S) (keyIndAnsBudget S)) Bool)
    (oa : OracleComp (unifSpec + specAnsAt (BhGA S ℓ) ans0) Bool) :
    ℕ → RAMSnapshot R.r →
      OracleComp (unifSpec + specAnsAt (keyIndSpec S) (keyIndAnsBudget S)) Bool :=
  OracleComp.construct
    (C := fun _ => ℕ → RAMSnapshot R.r →
      OracleComp (unifSpec + specAnsAt (keyIndSpec S) (keyIndAnsBudget S)) Bool)
    (fun b _ snap => K_fin (b, snap))
    (fun q _ rec fuel snap =>
      match q with
      | .inl u =>
          (liftM (OracleSpec.query (spec := unifSpec + specAnsAt (keyIndSpec S) (keyIndAnsBudget S)) (.inl u)) :
            OracleComp _ _) >>= fun v => rec v fuel snap
      | .inr gq =>
          match fuel with
          | 0 => pure false
          | fuel' + 1 =>
              simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
                (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
                  (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none R.handleP
                    (stepFuel w R.tStep R.tStepK (bhGame S ℓ) gq) snap (BitCodec.encode gq))) >>= fun p =>
                if h : ShortAnsAt (BhGA S ℓ) ans0 gq ((bhGame S ℓ).decR gq p.1) then
                  rec ⟨(bhGame S ℓ).decR gq p.1, h⟩ fuel' p.2
                else pure false)
    oa

private theorem m1RunLoopRestricted_eq_runRAMHandleLoop {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimBundle ℓ Pt) (w nIO : ℕ) (R : OracleRAMTransducer)
    (ans0 : (BhGA S ℓ).Domain → ℕ) (hAns0Ge : ∀ gq, bhAnsBudgetTight S ℓ gq ≤ ans0 gq)
    (K_fin_raw : Bool × RAMSnapshot R.r →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool) :
    let K_fin := fun p => simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (K_fin_raw p))
    ∀ (A : OracleComp (unifSpec + BhGA S ℓ) Bool) (fuel c0 c1 : ℕ) (snap : RAMSnapshot R.r),
      AllGameQueriesFit nIO A →
      IsQueryBoundP A (fun q => liftPred (fun _ => true) q = true) fuel →
      IsQueryBoundP A (fun q => liftPred (fun gq => decide (bhQueryKind gq ≠ 1)) q = true) c0 →
      IsQueryBoundP A (fun q => liftPred (fun gq => decide (bhQueryKind gq = 1)) q = true) c1 →
      KindObsLoop S ℓ MP w nIO R fuel c0 c1 snap →
      simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
        (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
          (runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none R.handleP
            (stepFuel w R.tStep R.tStepK (bhGame S ℓ)) (bhGame S ℓ) (kindWire S ℓ Pt).cAOut
            A fuel snap >>= K_fin_raw)) =
      m1RunLoopRestricted MP w R ans0 K_fin
        (simulateQ (restrictAnsAt (spec := BhGA S ℓ) ans0) A) fuel snap := by
  intro K_fin A
  induction A using OracleComp.inductionOn with
  | pure b => intro _ _ _ _ _ _ _ _ _; simp [runRAMHandleLoop, m1RunLoopRestricted, K_fin]
  | query_bind q k ih =>
      intro fuel c0 c1 snap hFit hTot hC0 hC1 hObs
      rw [isQueryBoundP_query_bind_iff] at hTot hC0 hC1
      rcases q with u | gq
      · change simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
            (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
              (((liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inl u)) :
                OracleComp _ _) >>= fun v =>
                  runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none R.handleP
                    (stepFuel w R.tStep R.tStepK (bhGame S ℓ)) (bhGame S ℓ) (kindWire S ℓ Pt).cAOut
                    (k v) fuel snap) >>= K_fin_raw)) = _
        rw [bind_assoc, simulateQ_bind, simulateQ_bind]; simp only [simulateQ_spec_query, simMPrimAdv]
        refine OracleComp.bind_congr_of_forall_mem_support _ fun v _ =>
          ih v fuel c0 c1 snap (hFit v) (by simpa [m1LiftPred_inl] using hTot.2 v)
            (by simpa [m1LiftPred_inl] using hC0.2 v) (by simpa [m1LiftPred_inl] using hC1.2 v) hObs
      · have hFuelPos : 1 ≤ fuel := hTot.1.resolve_left (fun hf => hf (by simp [m1LiftPred_inr]))
        cases fuel with
        | zero => pm_omega
        | succ fuel' =>
            have hKindPos : if bhQueryKind gq = 1 then 1 ≤ c1 else 1 ≤ c0 := by
              by_cases hk1 : bhQueryKind gq = 1
              · simp only [hk1, ↓reduceIte]; exact hC1.1.resolve_left (fun hf => hf (by simp [m1LiftPred_inr, hk1]))
              · simp only [hk1, ↓reduceIte]; exact hC0.1.resolve_left (fun hf => hf (by simp [m1LiftPred_inr, hk1]))
            change simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
                (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
                  ((evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none R.handleP
                      (stepFuel w R.tStep R.tStepK (bhGame S ℓ) gq) snap (BitCodec.encode gq) >>= fun p =>
                    runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none R.handleP
                      (stepFuel w R.tStep R.tStepK (bhGame S ℓ)) (bhGame S ℓ) (kindWire S ℓ Pt).cAOut
                      (k ((bhGame S ℓ).decR gq p.1)) fuel' p.2) >>= K_fin_raw)) = _
            rw [bind_assoc, simulateQ_bind, simulateQ_bind]
            change _ = simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
                (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
                  (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none R.handleP
                    (stepFuel w R.tStep R.tStepK (bhGame S ℓ) gq) snap (BitCodec.encode gq))) >>= fun p =>
                if h : ShortAnsAt (BhGA S ℓ) ans0 gq ((bhGame S ℓ).decR gq p.1) then
                  m1RunLoopRestricted MP w R ans0 K_fin
                    (simulateQ (restrictAnsAt (spec := BhGA S ℓ) ans0) (k ((bhGame S ℓ).decR gq p.1))) fuel' p.2
                else pure false
            refine OracleComp.bind_congr_of_forall_mem_support _ fun p hp => ?_
            obtain ⟨_, ⟨ans, hEnc, hDec⟩, hLenP, _, hObs'⟩ := hObs gq hFit.1 hKindPos p hp
            have hShort : ShortAnsAt (BhGA S ℓ) ans0 gq ((bhGame S ℓ).decR gq p.1) := by
              change (BitCodec.encode (⟨gq, (bhGame S ℓ).decR gq p.1⟩ : Σ q', (BhGA S ℓ).Range q')).length ≤
                (BitCodec.encode gq).length + ans0 gq
              rw [hDec, hEnc, List.length_append]; exact Nat.add_le_add_left (hLenP.trans (hAns0Ge gq)) _
            simp only [hShort, ↓reduceDIte]
            by_cases hk1 : bhQueryKind gq = 1
            · exact ih _ fuel' c0 (c1 - 1) p.2 (hFit.2 _)
                (by simpa [m1LiftPred_inr] using hTot.2 _) (by simpa [m1LiftPred_inr, hk1] using hC0.2 _)
                (by simpa [m1LiftPred_inr, hk1] using hC1.2 _) (by simpa [hk1] using hObs')
            · exact ih _ fuel' (c0 - 1) c1 p.2 (hFit.2 _)
                (by simpa [m1LiftPred_inr] using hTot.2 _) (by simpa [m1LiftPred_inr, hk1] using hC0.2 _)
                (by simpa [m1LiftPred_inr, hk1] using hC1.2 _) (by simpa [hk1] using hObs')

private theorem m1DecOptBool_eq_of_halts {S : Setup} {ℓ : ℕ}
    {r w T Q Sp : ℕ} {p : RAMProgram r} {ans0 : (BhGA S ℓ).Domain → ℕ}
    {memOK : Finset ℕ → Prop} {c₀ : RAMCfg r} (dOut : Bool)
    (hLoad : ramLoad w (RAMSnapshot.empty r) (BitCodec.encode ()) = some c₀)
    (hHalts : RAMPhaseHaltsStepAt (BhGA S ℓ) w p T Q Sp ans0 memOK
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
      (RAMSnapshot.empty r) (BitCodec.encode ())) :
    simulateQ (restrictAnsAt (spec := BhGA S ℓ) ans0) (decOptBool false <$> ramExec (spec := BhGA S ℓ) w p T c₀) =
      simulateQ (restrictAnsAt (spec := BhGA S ℓ) ans0) (decOptBool dOut <$> ramExec (spec := BhGA S ℓ) w p T c₀) := by
  have hAt := ramPhaseHaltsAt_of_stepAt hHalts
  have hc0t : c₀.time = 0 := by unfold ramLoad at hLoad; dsimp only at hLoad; split_ifs at hLoad; cases hLoad; rfl
  rw [simulateQ_map, simulateQ_map, map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun o ho => ?_
  obtain ⟨out, c', rfl, _, _, _, _, y, rem, hDec⟩ := hAt o (by
    unfold ramRunPhase; rw [hLoad]; dsimp only; rwa [ramRunWithin_eq_ramExec w p T T c₀ (by pm_omega)])
  simp [decOptBool, decodeOrDefault, hDec]

private theorem m1StripSixCaps {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {r w n_ki t Sp c_p : ℕ} {p : RAMProgram r} {c₀ : RAMCfg r}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop} {caps : SixCaps}
    (hH : ramRunHaltsAt (MPrimGA ℓ Pt + keyIndSpec S) w p t t Sp
      (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (keyIndAnsBudget S)) memOK post t c₀)
    (hMp : IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
        (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (keyIndAnsBudget S)))
      (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) w p t c₀)) (fun q => q matches .inr (.inl _)) c_p)
    (hcLe : c_p ≤ caps.1)
    (K_ph : List Bool × RAMSnapshot r → OracleComp (unifSpec + specAnsAt (keyIndSpec S) (keyIndAnsBudget S)) Bool)
    (K_un : Option (List Bool × RAMCfg r) → OracleComp (unifSpec + specAnsAt (keyIndSpec S) (keyIndAnsBudget S)) Bool)
    (hKUn : ∀ out c', K_un (some (out, c')) = K_ph (out, ⟨c'.data, c'.touched⟩))
    (hCaps5 : CapsFiveOK n_ki caps
      (simulateQ (simMPrimShort hPt MP hP hSpqr (keyIndSpec S) (keyIndAnsBudget S))
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
          (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (keyIndAnsBudget S)))
          (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) w p t c₀)) >>= K_un)) :
    (simulateQ (simMPrimShort hPt MP hP hSpqr (keyIndSpec S) (keyIndAnsBudget S))
      (runRestrictedSixCaps n_ki (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
        (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (keyIndAnsBudget S)))
        (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) w p t c₀)) caps) >>= fun o =>
        match o with
        | none => pure false
        | some (some (out_R, c_R_end), _) => K_ph (out_R, ⟨c_R_end.data, c_R_end.touched⟩)
        | some (none, _) => pure false) =
    (simulateQ (simMPrimShort hPt MP hP hSpqr (keyIndSpec S) (keyIndAnsBudget S))
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
        (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (keyIndAnsBudget S)))
        (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) w p t c₀)) >>= K_un) :=
  (bind_congr fun o => by rcases o with _ | ⟨(_ | ⟨_, _⟩), _⟩ <;> rfl).trans
    (runRestrictedSixCaps_bind_eq_of_bounds n_ki hPt MP hP hSpqr (keyIndAnsBudget S) false _ hMp hcLe hCaps5
      (K_cap := fun o _ => match o with | none => pure false | some (out_R, c_R_end) => K_ph (out_R, ⟨c_R_end.data, c_R_end.touched⟩))
      (K_un := K_un)
      (fun o _ ho _ _ => by
        cases o with
        | none => exact False.elim (none_not_mem_support_simMPrimShort hPt MP hP hSpqr (keyIndAnsBudget S)
            _ (none_not_mem_support_ramExec_of_halts hH) ho)
        | some p' => exact (hKUn p'.1 p'.2).symm))

private theorem m1PhEq {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {r w T_decl t Sp : ℕ} {p : RAMProgram r} {snap : RAMSnapshot r} {inp : List Bool}
    {c₀ : RAMCfg r} {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    (hLoad : ramLoad w snap inp = some c₀) (htLe : t ≤ T_decl)
    (hH : ramRunHaltsAt (MPrimGA ℓ Pt + keyIndSpec S) w p t t Sp
      (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (keyIndAnsBudget S)) memOK post t c₀) :
    simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
        (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p T_decl snap inp)) =
      (fun o : Option (List Bool × RAMCfg r) =>
        match o with | none => ([], RAMSnapshot.empty r) | some (out, c') => (out, ⟨c'.data, c'.touched⟩)) <$>
        simulateQ (simMPrimShort hPt MP hP hSpqr (keyIndSpec S) (keyIndAnsBudget S))
          (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
            (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (keyIndAnsBudget S)))
            (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) w p t c₀)) := by
  rw [← simulateQ_simMPrimShort hPt MP hP hSpqr (keyIndAnsBudget S),
    simulateQ_evalRAMPhase_eq_ramExec hLoad htLe hH, simulateQ_map]; rfl

private theorem m1CapsFiveOK_rand {S : Setup} {n_ki : ℕ} {caps : SixCaps} {u : ℕ}
    {f : (unifSpec + specAnsAt (keyIndSpec S) (keyIndAnsBudget S)).Range (.inl u) →
      OracleComp (unifSpec + specAnsAt (keyIndSpec S) (keyIndAnsBudget S)) Bool}
    (h : CapsFiveOK n_ki caps
      ((liftM ((unifSpec + specAnsAt (keyIndSpec S) (keyIndAnsBudget S)).query (.inl u)) :
        OracleComp _ _) >>= f)) (v : Fin (u + 1)) :
    CapsFiveOK n_ki caps (f v) := by
  obtain ⟨bRo, bSd, bRc, bOn, bTt, bAll⟩ := h
  rw [isQueryBoundP_query_bind_iff] at bRo bSd bRc bOn bTt
  have bAllS := (allQ_query_bind_iff (T := unifSpec + specAnsAt (keyIndSpec S) (keyIndAnsBudget S))
    (fun q : ℕ ⊕ KeyIndQuery S => match q with | .inl _ => True | .inr kq => (BitCodec.encode kq).length ≤ n_ki)
    (.inl u) f).1 bAll
  exact ⟨by simpa [m1LiftPred_inl] using bRo.2 v, by simpa [m1LiftPred_inl] using bSd.2 v,
    by simpa [m1LiftPred_inl] using bRc.2 v, by simpa [m1LiftPred_inl] using bOn.2 v,
    by simpa [m1LiftPred_inl] using bTt.2 v, bAllS.2 v⟩

private theorem m1MPrimQB {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {r w t Sp c_p : ℕ} {p : RAMProgram r} {c₀ : RAMCfg r}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    (hH : ramRunHaltsAt (MPrimGA ℓ Pt + keyIndSpec S) w p t t Sp (M1AnsB S ℓ Pt) memOK post t c₀)
    (hCnt : ramMPrimCountAt (MPrimGA ℓ Pt + keyIndSpec S) w p t (M1AnsB S ℓ Pt) t c_p c₀) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) (M1AnsB S ℓ Pt))
      (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) w p t c₀)) (fun q => q matches .inr (.inl _)) c_p :=
  aflIsQueryBoundP_of_ramMPrimCountAt
    (shortAnsNonemptyAt_mprim_keyInd hPt MP hP hSpqr (ansK := keyIndAnsBudget S)
      (fun _ => by unfold keyIndAnsBudget; decide)) (fun _ => by simp) (fun _ => by simp) hH hCnt

private theorem m1BhStepPos {S : Setup} {ℓ : ℕ}
    {gq : (BhGA S ℓ).Domain} {fuel c0 c1 : ℕ}
    {hT : (liftPred (fun _ : (BhGA S ℓ).Domain => true) (.inr gq) = true → 1 ≤ fuel)}
    {h0 : (liftPred (fun q : (BhGA S ℓ).Domain => decide (bhQueryKind q ≠ 1)) (.inr gq) = true → 1 ≤ c0)}
    {h1 : (liftPred (fun q : (BhGA S ℓ).Domain => decide (bhQueryKind q = 1)) (.inr gq) = true → 1 ≤ c1)} :
    1 ≤ fuel ∧ (if bhQueryKind gq = 1 then 1 ≤ c1 else 1 ≤ c0) := by
  refine ⟨hT (by simp [m1LiftPred_inr]), ?_⟩
  by_cases hk1 : bhQueryKind gq = 1
  · simp only [hk1, ↓reduceIte]; exact h1 (by simp [m1LiftPred_inr, hk1])
  · simp only [hk1, ↓reduceIte]; exact h0 (by simp [m1LiftPred_inr, hk1])

private theorem m1Fin_mprim_bound {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (M : FlatModel1Params) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {S_R2 fuel_bh c0 c1 T_R2_rem c_R2_rem W_R2_rem : ℕ} {snap2 : RAMSnapshot M.R₂.r}
    (hSR2Le : S_R2 ≤ bankSz M.w)
    (hLoop : KindLoopWithin (Pt := Pt) S ℓ M.w M.nIO S_R2 M.R₂ fuel_bh c0 c1 T_R2_rem c_R2_rem W_R2_rem snap2)
    (y : Bool) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) (M1AnsB S ℓ Pt))
      (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) M.w RAMMacros.none M.R₂.finishP M.R₂.tFin snap2 (BitCodec.encode y)))
      (fun q => q matches .inr (.inl _)) c_R2_rem := by
  have hAnsLe : ∀ q : (MPrimGA ℓ Pt + keyIndSpec S).Domain,
      M1AnsB S ℓ Pt q ≤ ansBudgetSum (W₂ := keyIndSpec S) (mprimAnsBudget ℓ (Pt := Pt)) (fun _ => 2 ^ 20) q := fun q => by
    rcases q with _ | _; exact le_rfl; simp [M1AnsB, ansBudgetSum, keyIndAnsBudget]
  obtain ⟨tF, cF, _, htF, _, hcF, _, ⟨c0, hL, hHF⟩, _, hCF, _⟩ := match fuel_bh, hLoop with | 0, h => h y | _ + 1, h => h.1 y
  have hHF' := ramRunHaltsAt_mono_ans_mem hAnsLe (fun _ hs a ha => lt_of_lt_of_le (hs a ha) hSR2Le) hHF
  rw [simulateQ_evalRAMPhase_eq_ramExec hL htF hHF', OracleComp.isQueryBoundP_map_iff]
  exact Computational.Proofs.WordRAM.Link.NativeRelocCap.isQueryBoundP_mono_nat
    (m1MPrimQB hPt MP hP hSpqr hHF' (ramMPrimCountAt_mono_ans hAnsLe (hCF c0 hL))) hcF

end AdvHelpers

/-! ## §3. Whole-Program Loops (`m1AdvLoop_*`), `m1Prog_*`, & Master Linker -/

section AdvLoopAndProg

/-- Static side conditions shared across `m1AdvLoop_{safe,eq}` and `m1Prog_{safe,eq}`. -/
private structure M1Env (S : Setup) (ℓ : ℕ) (M : FlatModel1Params)
    (ans0 : (BhGA S ℓ).Domain → ℕ) (S_R2 : ℕ) : Prop where
  hAns0Ge : ∀ gq, bhAnsBudgetTight S ℓ gq ≤ ans0 gq
  hSR2Le : S_R2 ≤ bankSz M.w
  hLenA : M.p_A.length < 2 ^ M.w
  hLen40 : M.R₂.initP.length < 2 ^ 40 ∧ M.R₂.handleP.length < 2 ^ 40 ∧ M.R₂.finishP.length < 2 ^ 40
  hnKiFit : M.n_ki + 1 < 2 ^ M.w
  hLenFit : 1 + M.nIO + M.nAns < 2 ^ M.w
  hTightAns : ∀ gq : (BhGA S ℓ).Domain, bhAnsBudgetTight S ℓ gq ≤ M.nAns
  hSlot : wordsFor M.w M.nIO + 1 ≤ M.slotWords

private theorem m1AdvLoop_safe {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (M : FlatModel1Params) (G : FB3AGeom M.w M.slotWords)
    (ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ)
    (hAnsLe : ∀ q, ansB q ≤ ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (fun _ : KeyIndQuery S => 2 ^ 20) q)
    (ans0 : (BhGA S ℓ).Domain → ℕ) (S_R2 : ℕ) (env : M1Env S ℓ M ans0 S_R2)
    {noHkdf : Bool} {T_A Q_A S_A maxTime_L : ℕ} :
    ∀ {fuel fuel_bh c0 c1 T_R2_rem c_R2_rem W_R2_rem : ℕ}
      {snap2 : RAMSnapshot M.R₂.r} {caps : SixCaps} {c_A : RAMCfg M.r_A} {c_L : RAMCfg M.regs},
      ramRunHaltsAt (BhGA S ℓ) M.w M.p_A T_A Q_A S_A ans0 (fun s => ∀ a ∈ s, a < 2 * bankSz M.w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel c_A →
      ramCanonQueriesWhere (BhGA S ℓ) M.w
        (fun rawLen bs => rawLen ≤ M.nIO ∧ ∃ gq : (BhGA S ℓ).Domain, bs = BitCodec.encode gq)
        M.p_A T_A ans0 fuel c_A →
      RAMDataFits M.w c_A.data → RAMDataFits M.w snap2.data →
      M1AdvRel M snap2 caps fuel_bh c0 c1 c_A c_L → c_L.pc = M.advBasePC + c_A.pc →
      (∀ a ∈ c_L.touched, a < 4 * bankSz M.w) →
      KindLoopWithin (Pt := Pt) S ℓ M.w M.nIO S_R2 M.R₂ fuel_bh c0 c1 T_R2_rem c_R2_rem W_R2_rem snap2 →
      (noHkdf = true → KindNoHkdfLoop (Pt := Pt) S ℓ M.w M.nIO ansB M.R₂ fuel_bh c0 c1 snap2) →
      c_L.time + (T_A - c_A.time) + m1StepGlueA M.nIO M.nAns M.w * fuel_bh +
        2 * T_R2_rem + 12 * c_R2_rem + 140 * caps.2.2.2.2.2 + 42 * M.nIO + 110 ≤ maxTime_L →
      SafeFromP M.w M.n_ki M.prog ansB maxTime_L W_R2_rem c_L noHkdf
  | 0, _, _, _, _, _, _, _, _, _, _, hH, _, _, _, _, _, _, _, _, _ => False.elim hH
  | fuel + 1, fuel_bh, c0, c1, T_R2_rem, c_R2_rem, W_R2_rem, snap2, caps, c_A, c_L,
      hH, hCan, hFA, hFSnap, hRel, hpcL, hTcL, hLoop, hNoL, hTime => by
      have hStep := bank3Adv_step (G_in := BhGA S ℓ) (S := S) (ℓ := ℓ) (Pt := Pt) (m1AdvCtx M G env.hLenA)
          ansB ans0 m1DecEncBh (maxTime_L := maxTime_L) hH hCan hFA hRel.hFits
          hRel.hRegA hRel.hMem01 hpcL (by pm_omega)
      dsimp only [m1AdvCtx] at hStep
      rcases hStep with
        ⟨c_A', c_L', _, dL, hH', hCan', hFA', hFL', hLow, hRegA', hMemIn', hMemOut', hpc', ht', ⟨htA1, htALe⟩, hTc'⟩ |
        ⟨d, s, nextA, nextL, hpL, hsEq, hFitS, hTL1, hNADef, hNLDef, _, _, hBr⟩ |
        ⟨out_A, y, c_A_end, c_h, _, hDecY, dH, hpcH, hFH, hMemH, hAEnd, hFrH, hOEq, hAPtrLt, htH, hTcH⟩ |
        ⟨gq, ptr, len, outR, outLen, k, hk, c_q, _, _, _, _, hGqLen, dQ, hpcQ, hFQ, hMemQ, hFrQ, hUnpQ, hLenQ, hSrcB, hAOutQ, hRetQ, htQ, hTcQ, hRetAns⟩
      · exact SafeFromP.of_detNonQuery dL (m1AdvLoop_safe M G ansB hAnsLe ans0 S_R2 env hH' hCan' hFA' hFSnap
          (hRel.of_keep (fun rg hLo _ => hLow rg hLo) hFL' hMemOut' hRegA' hMemIn')
          hpc' (m1TcSub hTcL hTc') hLoop hNoL (by pm_omega))
      · refine SafeFromP.of_rand hpL hTL1 (hsEq ▸ hFitS) fun v => ?_
        let v' : Fin (c_A.data.regs s + 1) := Fin.cast (by rw [hsEq]) v
        have hEqCfg : (⟨c_L.pc + 1, c_L.data.set (fA d) v.val, c_L.time + 1, c_L.queries, c_L.touched⟩ : RAMCfg M.regs) = nextL v' := by
          rw [hNLDef v']; rfl
        rw [hEqCfg]; obtain ⟨hvFit, hH', hCan', hFA', hpc', ht', ⟨htA1, htALe⟩, hTc'⟩ := hBr v'
        exact m1AdvLoop_safe M G ansB hAnsLe ans0 S_R2 env hH' hCan' hFA' hFSnap
          (hRel.set_fA d hvFit (nextA v') (nextL v') (by rw [hNADef]) (by rw [hNLDef]))
          hpc' (fun a ha => hTcL a (hTc' ha)) hLoop hNoL (by pm_omega)
      · dsimp only at hpcH hAPtrLt
        have hRelH := hRel.of_fr_mem (fun rg h1 h2 _ _ => hFrH rg h1 h2) hFH hMemH hAEnd
        refine SafeFromP.of_detNonQuery dH (SafeFromP.mono_words (W₁ := 0 + W_R2_rem) ?_ (by pm_omega))
        exact bank3R2Fin_roundtrip_safe (m1R2Ctx M G) (nIO := M.nIO)
          (maxTime_L := maxTime_L) (W_other := 0)
          M.prog_segments.2.2.2.2.2.2.2.2.1 (by rw [M.prog_length_eq]; have := M.pcEqs; pm_omega)
          M.prog_segments.2.2.2.2.2.1 M.prog_segments.2.2.2.2.2.2.2.2.2.1 rfl ansB hAnsLe S_R2 env.hSR2Le
          env.hLen40.2.2 env.hnKiFit c_h y hpcH hRelH.hSys hRelH.hFits hFSnap hRelH.hCaps
          hRelH.hEmb2 hRelH.hMem2 (by dsimp [m1R2Ctx]; pm_omega) (by rw [hOEq]; exact hDecY false)
          (hTcH ▸ hTcL) hLoop
          (fun hNH => by cases fuel_bh with | zero => exact hNoL hNH y | succ _ => exact (hNoL hNH).1 y)
          (by dsimp [m1R2Ctx]; pm_omega)
      · dsimp only at hGqLen hpcQ hSrcB hRetAns
        have hRelQ := hRel.of_fr_mem hFrQ hFQ hMemQ rfl
        refine SafeFromP.of_detNonQuery dQ ?_
        have hQSeg := m1AdvQSeg_det M G (maxTime := maxTime_L) snap2 c_q gq hpcQ hRelQ hUnpQ hSrcB hGqLen
          (by have := env.hLenFit; pm_omega) (by have := wordsFor_mono M.w hGqLen; have := env.hSlot; pm_omega) (by pm_omega)
        cases hStep : stepBhCounts fuel_bh c0 c1 gq with
        | none =>
            rw [hStep] at hQSeg; obtain ⟨c_ab, dAb, hpcAb, hSysAb, hTcAb, htAb⟩ := hQSeg
            exact SafeFromP.of_detNonQuery dAb (abortSeg_safe_and_exec_gen (n_ki := M.n_ki) (noHkdf := noHkdf)
              G.hw_lo G.pow_eq G.hSlot_fit G.hSlot_lo M.prog_segments.2.1 ansB c_ab hpcAb hSysAb.1 hSysAb.2.1
              (fun a ha => (hTcAb a ha).elim (fun h => hTcL a (hTcQ ▸ h)) id) (by pm_omega)).1
        | some tr =>
            rcases tr with ⟨fuel', c0', c1'⟩; rw [hStep] at hQSeg
            obtain ⟨hFPos, hKindPos, hc0Eq, hc1Eq⟩ := stepBhCounts_some_iff hStep
            cases fuel_bh with
            | zero => pm_omega
            | succ fuel_bh' =>
                have hF'Eq : fuel' = fuel_bh' := by pm_omega
                subst fuel'
                obtain ⟨c₂_load, c_r2, hLoad2, dR2, hpcR2, hc2t, hRelR2, hSaveOut, hSaveRet, hSaveQL,
                  hBhR2, hQSlotR2, hAdvRegR2, hAdvMemR2, hTcR2, htR2⟩ := hQSeg
                obtain ⟨tH, cH, wH, htHDecl, htHLe, hcHLe, hwHLe, ⟨c₂_load', hLoadH, hHH⟩, hCanH, hCntH, hWdsH⟩ :=
                  hLoop.2 gq hGqLen hKindPos
                have hEqL : c₂_load' = c₂_load := Option.some.inj (hLoadH.symm.trans hLoad2); subst c₂_load'
                have hHH' := ramRunHaltsAt_mono_ans_mem hAnsLe (fun _ hs a ha => lt_of_lt_of_le (hs a ha) env.hSR2Le) hHH
                have hNHExec : noHkdf = true → NoMPrimHkdfFree
                    (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
                      (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) M.w M.R₂.handleP tH c₂_load)) := fun hNH => by
                  have h1 := ((hNoL hNH).2 gq hGqLen hKindPos).1
                  rwa [simulateQ_evalRAMPhase_eq_ramExec hLoadH htHDecl hHH', noMPrimHkdfFree_map_iff] at h1
                refine SafeFromP.of_detNonQuery dR2 (SafeFromP.mono_words (W₁ := (W_R2_rem - wH) + wH) ?_ (by pm_omega))
                exact bank3R2Phase_safe (m1R2Ctx M G) (isM1R2Pres_disj M G) (phIdx := 1) (by decide) rfl
                  env.hLen40.2.1 env.hnKiFit M.prog_segments.2.2.2.2.1 hHH'
                  (ramCanonQueriesWhere_mono_ans hAnsLe (hCanH c₂_load hLoadH))
                  (ramMPrimCountAt_mono_ans hAnsLe (hCntH c₂_load hLoadH))
                  (ramMPrimWordsAt_mono_ans hAnsLe (hWdsH c₂_load hLoadH)) hNHExec
                  (ramDataFits_ramLoad hFSnap hLoadH) hRelR2 hpcR2
                  (fun a ha => (hTcR2 a ha).elim (fun h => hTcL a (hTcQ ▸ h)) id) (by rw [hc2t]; pm_omega)
                  fun out_R c_R_end c_exit caps_ex c_mp_ex w_mp_ex hMemR hpcEx hPost hFEnd hRelEx hOEq hOB _ _ _ hTEx hTcEx hMemOut hPr => by
                    have hOLEq : c_exit.data.regs regOutLen = out_R.length := by
                      have h := unpackWords_length (w := M.w) (by have := G.hw_lo; pm_omega) c_exit.data.mem
                        (c_exit.data.regs regOutPtr) (c_exit.data.regs regOutLen)
                      rw [hOEq] at h; exact h.symm
                    by_cases hOut0 : out_R = []
                    · obtain ⟨c_ab, dAb, hpcAb, hSysAb, hTcAb, htAb⟩ :=
                        m1AdvQRetSeg_abort_zero M (maxTime := maxTime_L) c_exit hpcEx hRelEx.1 (by rw [hOLEq, hOut0]; rfl)
                          (by rw [hc2t] at hTEx; pm_omega)
                      exact SafeFromP.of_detNonQuery dAb (abortSeg_safe_and_exec_gen (n_ki := M.n_ki) (noHkdf := noHkdf)
                        G.hw_lo G.pow_eq G.hSlot_fit G.hSlot_lo M.prog_segments.2.1 ansB c_ab hpcAb hSysAb.1 hSysAb.2.1
                        (hTcAb ▸ hTcEx) (by rw [hc2t] at hTEx; pm_omega)).1
                    · obtain ⟨⟨ans, hEnc⟩, hOutTight, _, hLoopNext⟩ := hPost hOut0
                      obtain ⟨_, _, ⟨htAGt, htALe⟩, hDstBank, hHNext, hCanNext, hFANext, hBinNext⟩ :=
                        hRetAns ans out_R hEnc (hOutTight.trans (env.hAns0Ge gq))
                      obtain ⟨c_n, dRetBin, hpcN, hRelN, hTcN, htN⟩ :=
                        m1AdvQRet_to_next (Pt := Pt) (maxTime_L := maxTime_L) (ptr := ptr) (len := len) (outLen := outLen)
                          M G env.hLenFit env.hSlot hGqLen hOut0 (hOutTight.trans (env.hTightAns gq)) hEnc hDstBank
                          hpcEx hRelEx hOEq hOB hTcEx hMemOut hPr (hSaveOut.trans hAOutQ) (hSaveRet.trans hRetQ) hSaveQL
                          hBhR2 hQSlotR2 hAdvRegR2 hAdvMemR2 hBinNext
                          (by unfold m1StepGlueA at hTime; rw [hc2t] at hTEx; rw [Nat.mul_succ] at hTime; pm_omega)
                      have hNoNext : noHkdf = true →
                          KindNoHkdfLoop (Pt := Pt) S ℓ M.w M.nIO ansB M.R₂ fuel_bh' c0' c1'
                            ⟨c_R_end.data, c_R_end.touched⟩ := fun hNH => by
                        have hMemPh : (out_R, (⟨c_R_end.data, c_R_end.touched⟩ : RAMSnapshot M.R₂.r)) ∈
                            support (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
                              (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) M.w RAMMacros.none M.R₂.handleP
                                (stepFuel M.w M.R₂.tStep M.R₂.tStepK (bhGame S ℓ) gq) snap2 (BitCodec.encode gq))) := by
                          rw [simulateQ_evalRAMPhase_eq_ramExec hLoadH htHDecl hHH', support_map]
                          exact ⟨some (out_R, c_R_end), hMemR, rfl⟩
                        rw [hc0Eq, hc1Eq]; exact ((hNoL hNH).2 gq hGqLen hKindPos).2 _ hMemPh
                      refine SafeFromP.of_detNonQuery dRetBin (SafeFromP.mono_words (W₁ := W_R2_rem - wH) ?_ (by pm_omega))
                      exact m1AdvLoop_safe M G ansB hAnsLe ans0 S_R2 env hHNext hCanNext hFANext hFEnd hRelN hpcN hTcN
                        (by rw [hc0Eq, hc1Eq]; exact hLoopNext) hNoNext
                        (by unfold m1StepGlueA at hTime ⊢; rw [hc2t] at hTEx; rw [Nat.mul_succ] at hTime; dsimp only [m1AdvQNext]; pm_omega)

private theorem m1AdvLoop_eq {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (M : FlatModel1Params) (G : FB3AGeom M.w M.slotWords)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (ans0 : (BhGA S ℓ).Domain → ℕ) (S_R2 : ℕ) (env : M1Env S ℓ M ans0 S_R2)
    {T_A Q_A S_A maxTime_L : ℕ} :
    let ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ := ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (keyIndAnsBudget S)
    let simS := simMPrimShort hPt MP hP hSpqr (keyIndSpec S) (keyIndAnsBudget S)
    let K_fin : Bool × RAMSnapshot M.R₂.r → OracleComp (unifSpec + specAnsAt (keyIndSpec S) (keyIndAnsBudget S)) Bool :=
      fun p => simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
        (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
          (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) M.w RAMMacros.none M.R₂.finishP M.R₂.tFin p.2 (BitCodec.encode p.1) >>=
            fun q => pure (decodeOrDefault false q.1)))
    ∀ {fuel fuel_bh c0 c1 T_R2_rem c_R2_rem W_R2_rem : ℕ}
      {snap2 : RAMSnapshot M.R₂.r} {caps : SixCaps} {c_A : RAMCfg M.r_A} {c_L : RAMCfg M.regs},
      ramRunHaltsAt (BhGA S ℓ) M.w M.p_A T_A Q_A S_A ans0 (fun s => ∀ a ∈ s, a < 2 * bankSz M.w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel c_A →
      ramCanonQueriesWhere (BhGA S ℓ) M.w
        (fun rawLen bs => rawLen ≤ M.nIO ∧ ∃ gq : (BhGA S ℓ).Domain, bs = BitCodec.encode gq)
        M.p_A T_A ans0 fuel c_A →
      RAMDataFits M.w c_A.data → RAMDataFits M.w snap2.data →
      M1AdvRel M snap2 caps fuel_bh c0 c1 c_A c_L → c_L.pc = M.advBasePC + c_A.pc →
      (∀ a ∈ c_L.touched, a < 4 * bankSz M.w) →
      KindLoopWithin (Pt := Pt) S ℓ M.w M.nIO S_R2 M.R₂ fuel_bh c0 c1 T_R2_rem c_R2_rem W_R2_rem snap2 →
      KindObsLoop S ℓ MP M.w M.nIO M.R₂ fuel_bh c0 c1 snap2 → c_R2_rem ≤ caps.1 →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := BhGA S ℓ) ans0) (decOptBool false <$> ramExec (spec := BhGA S ℓ) M.w M.p_A T_A c_A))
        (fun q => liftPred (fun _ => true) q = true) fuel_bh →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := BhGA S ℓ) ans0) (decOptBool false <$> ramExec (spec := BhGA S ℓ) M.w M.p_A T_A c_A))
        (fun q => liftPred (fun gq => decide (bhQueryKind gq ≠ 1)) q = true) c0 →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := BhGA S ℓ) ans0) (decOptBool false <$> ramExec (spec := BhGA S ℓ) M.w M.p_A T_A c_A))
        (fun q => liftPred (fun gq => decide (bhQueryKind gq = 1)) q = true) c1 →
      CapsFiveOK M.n_ki caps (m1RunLoopRestricted MP M.w M.R₂ ans0 K_fin
        (simulateQ (restrictAnsAt (spec := BhGA S ℓ) ans0) (decOptBool false <$> ramExec (spec := BhGA S ℓ) M.w M.p_A T_A c_A)) fuel_bh snap2) →
      c_L.time + (T_A - c_A.time) + m1StepGlueA M.nIO M.nAns M.w * fuel_bh +
        2 * T_R2_rem + 12 * c_R2_rem + 140 * caps.2.2.2.2.2 + 42 * M.nIO + 110 ≤ maxTime_L →
      simulateQ simS (decodeExecBool <$> simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
        (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) M.w M.prog maxTime_L c_L)) =
      m1RunLoopRestricted MP M.w M.R₂ ans0 K_fin
        (simulateQ (restrictAnsAt (spec := BhGA S ℓ) ans0) (decOptBool false <$> ramExec (spec := BhGA S ℓ) M.w M.p_A T_A c_A))
        fuel_bh snap2 := by
  intro ansB simS K_fin fuel
  have hAnsKLe : ∀ kq : KeyIndQuery S, keyIndAnsBudget S kq ≤ 2 ^ 20 := fun _ => by unfold keyIndAnsBudget; decide
  have hAnsLe : ∀ q, ansB q ≤ ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (fun _ => 2 ^ 20) q := fun q => by
    rcases q with _ | kq; exact le_rfl; exact hAnsKLe kq
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ hH; exact False.elim hH
  | succ fuel ih =>
      intro fuel_bh c0 c1 T_R2_rem c_R2_rem W_R2_rem snap2 caps c_A c_L
        hH hCan hFA hFSnap hRel hpcL hTcL hLoop hObs hcMpLe hQbTot hQb0 hQb1 hCaps5 hTime
      have hStep := bank3Adv_step (G_in := BhGA S ℓ) (S := S) (ℓ := ℓ) (Pt := Pt) (m1AdvCtx M G env.hLenA)
          ansB ans0 m1DecEncBh (maxTime_L := maxTime_L) hH hCan hFA hRel.hFits
          hRel.hRegA hRel.hMem01 hpcL (by pm_omega)
      dsimp only [m1AdvCtx] at hStep
      rcases hStep with
        ⟨c_A', c_L', hExA, dL, hH', hCan', hFA', hFL', hLow, hRegA', hMemIn', hMemOut', hpc', ht', ⟨htA1, htALe⟩, hTc'⟩ |
        ⟨d, s, nextA, nextL, _, _, _, _, hNADef, hNLDef, hExA, hSimL, hBr⟩ |
        ⟨out_A, y, c_A_end, c_h, hExA, hDecY, dH, hpcH, hFH, hMemH, hAEnd, hFrH, hOEq, hAPtrLt, htH, hTcH⟩ |
        ⟨gq, ptr, len, outR, outLen, k, hk, c_q, hpA, hpreA, hFitsInA, hDecA, hGqLen, dQ, hpcQ, hFQ, hMemQ, hFrQ, hUnpQ, hLenQ, hSrcB, hAOutQ, hRetQ, htQ, hTcQ, hRetAns⟩
      · rw [dL.ramExec_eq, hExA]; rw [hExA] at hQbTot hQb0 hQb1 hCaps5
        exact ih hH' hCan' hFA' hFSnap
          (hRel.of_keep (fun rg hLo _ => hLow rg hLo) hFL' hMemOut' hRegA' hMemIn')
          hpc' (m1TcSub hTcL hTc') hLoop hObs hcMpLe hQbTot hQb0 hQb1 hCaps5 (by pm_omega)
      · rw [hSimL, hExA]; rw [hExA] at hQbTot hQb0 hQb1 hCaps5
        simp only [map_bind, simulateQ_bind, simulateQ_spec_query, restrictAnsAt] at hQbTot hQb0 hQb1 hCaps5 ⊢
        change (liftM (OracleSpec.query (spec := unifSpec + specAnsAt (keyIndSpec S) (keyIndAnsBudget S)) (.inl (c_A.data.regs s))) :
            OracleComp _ (Fin (c_A.data.regs s + 1))) >>=
            (fun v => simulateQ simS (decodeExecBool <$> simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
              (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) M.w M.prog maxTime_L (nextL v)))) =
          (liftM (OracleSpec.query (spec := unifSpec + specAnsAt (keyIndSpec S) (keyIndAnsBudget S)) (.inl (c_A.data.regs s))) :
            OracleComp _ (Fin (c_A.data.regs s + 1))) >>=
            (fun v => m1RunLoopRestricted MP M.w M.R₂ ans0 K_fin
              (simulateQ (restrictAnsAt (spec := BhGA S ℓ) ans0) (decOptBool false <$> ramExec (spec := BhGA S ℓ) M.w M.p_A T_A (nextA v)))
              fuel_bh snap2)
        change IsQueryBoundP ((liftM ((unifSpec + specAnsAt (BhGA S ℓ) ans0).query (.inl (c_A.data.regs s))) :
          OracleComp _ _) >>= fun v => simulateQ (restrictAnsAt (spec := BhGA S ℓ) ans0)
            (decOptBool false <$> ramExec (spec := BhGA S ℓ) M.w M.p_A T_A (nextA v))) _ _ at hQbTot hQb0 hQb1
        rw [isQueryBoundP_query_bind_iff] at hQbTot hQb0 hQb1
        have hC5 : ∀ v, CapsFiveOK M.n_ki caps (m1RunLoopRestricted MP M.w M.R₂ ans0 K_fin
            (simulateQ (restrictAnsAt (spec := BhGA S ℓ) ans0)
              (decOptBool false <$> ramExec (spec := BhGA S ℓ) M.w M.p_A T_A (nextA v))) fuel_bh snap2) :=
          m1CapsFiveOK_rand hCaps5
        refine OracleComp.bind_congr_of_forall_mem_support _ fun v _ => ?_
        obtain ⟨hvFit, hH', hCan', hFA', hpc', ht', ⟨htA1, htALe⟩, hTc'⟩ := hBr v
        exact ih hH' hCan' hFA' hFSnap
          (hRel.set_fA d hvFit (nextA v) (nextL v) (by rw [hNADef]) (by rw [hNLDef]))
          hpc' (fun a ha => hTcL a (hTc' ha)) hLoop hObs hcMpLe
          (by simpa [m1LiftPred_inl] using hQbTot.2 v) (by simpa [m1LiftPred_inl] using hQb0.2 v)
          (by simpa [m1LiftPred_inl] using hQb1.2 v) (hC5 v) (by pm_omega)
      · dsimp only at hpcH hAPtrLt
        have hRelH := hRel.of_fr_mem (fun rg h1 h2 _ _ => hFrH rg h1 h2) hFH hMemH hAEnd
        rw [dH.ramExec_eq, hExA]; rw [hExA] at hCaps5
        have hDecF : decOptBool false (some (out_A, c_A_end)) = y := hDecY false
        simp only [map_pure, simulateQ_pure, hDecF] at hCaps5 ⊢
        change _ = K_fin (y, snap2)
        have hKFinEq : K_fin (y, snap2) =
            simulateQ simS (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
              (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) M.w RAMMacros.none M.R₂.finishP M.R₂.tFin snap2 (BitCodec.encode y))) >>=
              fun p => pure (decodeOrDefault false p.1) := by
          dsimp only [K_fin, simS, ansB]
          rw [← simulateQ_simMPrimShort hPt MP hP hSpqr (keyIndAnsBudget S)]
          simp only [simulateQ_bind, simulateQ_pure]
        rw [bank3R2Fin_roundtrip_rel (m1R2Ctx M G) (nIO := M.nIO)
          M.prog_segments.2.2.2.2.2.2.2.2.1 (by rw [M.prog_length_eq]; have := M.pcEqs; pm_omega)
          M.prog_segments.2.2.2.2.2.1 M.prog_segments.2.2.2.2.2.2.2.2.2.1 rfl
          hPt MP hP hSpqr (keyIndAnsBudget S) hAnsKLe Eq (fun _ => rfl)
          (fun {α} X {f g} h => OracleComp.bind_congr_of_forall_mem_support X h)
          S_R2 env.hSR2Le env.hLen40.2.2 env.hnKiFit c_h y hpcH hRelH.hSys hRelH.hFits hFSnap hRelH.hCaps
          hRelH.hEmb2 hRelH.hMem2 (by dsimp [m1R2Ctx]; pm_omega) (by rw [hOEq]; exact hDecY false)
          (hTcH ▸ hTcL) hLoop (by dsimp [m1R2Ctx]; pm_omega)]
        change CapsFiveOK M.n_ki caps (K_fin (y, snap2)) at hCaps5; rw [hKFinEq] at hCaps5 ⊢
        exact (bind_congr fun o => by rcases o with _ | ⟨p, snd⟩ <;> rfl).trans
          (runRestrictedSixCaps_bind_eq_of_bounds M.n_ki hPt MP hP hSpqr (keyIndAnsBudget S) false _
            (m1Fin_mprim_bound M hPt MP hP hSpqr env.hSR2Le hLoop y) hcMpLe hCaps5 (fun _ _ _ _ _ => rfl))
      · dsimp only at hGqLen hpcQ hSrcB hRetAns
        have hRelQ := hRel.of_fr_mem hFrQ hFQ hMemQ rfl
        have hExecAQ := ramExec_query_raw (spec := BhGA S ℓ) M.w T_A c_A hpA hpreA hFitsInA hDecA
        rw [hExecAQ] at hQbTot hQb0 hQb1 hCaps5 ⊢
        simp only [map_bind, simulateQ_bind, simulateQ_spec_query, restrictAnsAt, bind_map_left] at hQbTot hQb0 hQb1 hCaps5 ⊢
        change IsQueryBoundP ((liftM ((unifSpec + specAnsAt (BhGA S ℓ) ans0).query (.inr gq)) :
          OracleComp _ _) >>= _) _ _ at hQbTot hQb0 hQb1
        rw [isQueryBoundP_query_bind_iff] at hQbTot hQb0 hQb1
        obtain ⟨hFuelPos, hKindPos⟩ := m1BhStepPos (gq := gq) (fuel := fuel_bh) (c0 := c0) (c1 := c1)
          (hT := fun h => hQbTot.1.resolve_left (fun hf => hf h))
          (h0 := fun h => hQb0.1.resolve_left (fun hf => hf h))
          (h1 := fun h => hQb1.1.resolve_left (fun hf => hf h))
        cases fuel_bh with
        | zero => pm_omega
        | succ fuel_bh' =>
            let c0' := if bhQueryKind gq = 1 then c0 else c0 - 1
            let c1' := if bhQueryKind gq = 1 then c1 - 1 else c1
            have hStepBh : stepBhCounts (fuel_bh' + 1) c0 c1 gq = some (fuel_bh', c0', c1') := by
              unfold stepBhCounts
              simp only [c0', c1']
              by_cases hk1 : bhQueryKind gq = 1
              · simp only [hk1, ↓reduceIte] at hKindPos ⊢
                simp [show c1 ≠ 0 by pm_omega]
              · simp only [hk1, ↓reduceIte] at hKindPos ⊢
                simp [show c0 ≠ 0 by pm_omega]
            have hQSeg := m1AdvQSeg_det M G (maxTime := maxTime_L) snap2 c_q gq hpcQ hRelQ hUnpQ hSrcB hGqLen
              (by have := env.hLenFit; pm_omega) (by have := wordsFor_mono M.w hGqLen; have := env.hSlot; pm_omega) (by pm_omega)
            rw [hStepBh] at hQSeg
            obtain ⟨c₂_load, c_r2, hLoad2, dR2, hpcR2, hc2t, hRelR2, hSaveOut, hSaveRet, hSaveQL,
              hBhR2, hQSlotR2, hAdvRegR2, hAdvMemR2, hTcR2, htR2⟩ := hQSeg
            obtain ⟨tH, cH, wH, htHDecl, htHLe, hcHLe, _, ⟨c₂_load', hLoadH, hHH⟩, hCanH, hCntH, hWdsH⟩ :=
              hLoop.2 gq hGqLen hKindPos
            have hEqL : c₂_load' = c₂_load := Option.some.inj (hLoadH.symm.trans hLoad2); subst c₂_load'
            have hHH' := ramRunHaltsAt_mono_ans_mem hAnsLe (fun _ hs a ha => lt_of_lt_of_le (hs a ha) env.hSR2Le) hHH
            have hCntH' := ramMPrimCountAt_mono_ans hAnsLe (hCntH c₂_load hLoadH)
            let Z_exec := simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
              (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) M.w M.R₂.handleP tH c₂_load)
            let k_ans : { a : (BhGA S ℓ).Range gq // ShortAnsAt (BhGA S ℓ) ans0 gq a } →
                OracleComp (unifSpec + specAnsAt (BhGA S ℓ) ans0) Bool := fun a =>
              let bs := BitCodec.encode (⟨gq, a.1⟩ : Σ q' : (BhGA S ℓ).Domain, (BhGA S ℓ).Range q')
              let cN := m1AdvQNext M.w c_A ptr len outR outLen bs
              simulateQ (restrictAnsAt (spec := BhGA S ℓ) ans0) (decOptBool false <$>
                if Fits M.w bs.length ∧ Fits M.w (c_A.data.regs outR + (packBits M.w bs).length) ∧ cN.time ≤ T_A then
                  ramExec (spec := BhGA S ℓ) M.w M.p_A T_A cN
                else pure none)
            let K_ph : List Bool × RAMSnapshot M.R₂.r →
                OracleComp (unifSpec + specAnsAt (keyIndSpec S) (keyIndAnsBudget S)) Bool := fun p =>
              if h : ShortAnsAt (BhGA S ℓ) ans0 gq ((bhGame S ℓ).decR gq p.1) then
                m1RunLoopRestricted MP M.w M.R₂ ans0 K_fin (k_ans ⟨(bhGame S ℓ).decR gq p.1, h⟩) fuel_bh' p.2
              else pure false
            let K_opt : Option (List Bool × RAMCfg M.R₂.r) →
                OracleComp (unifSpec + specAnsAt (keyIndSpec S) (keyIndAnsBudget S)) Bool := fun o =>
              match o with | none => K_ph ([], RAMSnapshot.empty M.R₂.r) | some (out_R, c_R_end) => K_ph (out_R, ⟨c_R_end.data, c_R_end.touched⟩)
            have hPhEq := m1PhEq hPt MP hP hSpqr hLoadH htHDecl hHH'
            have hRhsEq : m1RunLoopRestricted MP M.w M.R₂ ans0 K_fin
                ((liftM (OracleSpec.query (spec := unifSpec + specAnsAt (BhGA S ℓ) ans0) (.inr gq)) :
                  OracleComp (unifSpec + specAnsAt (BhGA S ℓ) ans0) _) >>= k_ans) (fuel_bh' + 1) snap2 =
                simulateQ simS Z_exec >>= K_opt := by
              change simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
                  (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
                    (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) M.w RAMMacros.none M.R₂.handleP
                      (stepFuel M.w M.R₂.tStep M.R₂.tStepK (bhGame S ℓ) gq) snap2 (BitCodec.encode gq))) >>= K_ph = _
              rw [hPhEq, bind_map_left]; refine bind_congr fun o => by cases o <;> rfl
            change CapsFiveOK M.n_ki caps (m1RunLoopRestricted MP M.w M.R₂ ans0 K_fin
              ((liftM (OracleSpec.query (spec := unifSpec + specAnsAt (BhGA S ℓ) ans0) (.inr gq)) :
                OracleComp (unifSpec + specAnsAt (BhGA S ℓ) ans0) _) >>= k_ans) (fuel_bh' + 1) snap2) at hCaps5
            change _ = m1RunLoopRestricted MP M.w M.R₂ ans0 K_fin
              ((liftM (OracleSpec.query (spec := unifSpec + specAnsAt (BhGA S ℓ) ans0) (.inr gq)) :
                OracleComp (unifSpec + specAnsAt (BhGA S ℓ) ans0) _) >>= k_ans) (fuel_bh' + 1) snap2
            rw [hRhsEq] at hCaps5 ⊢
            have hMpZ : IsQueryBoundP Z_exec (fun q => q matches .inr (.inl _)) cH :=
              m1MPrimQB hPt MP hP hSpqr hHH' hCntH'
            rw [(dQ.trans dR2).ramExec_eq]
            refine (bank3R2Phase_rel (m1R2Ctx M G) (isM1R2Pres_disj M G) hPt MP hP hSpqr (keyIndAnsBudget S)
              Eq (fun _ => rfl) (fun {α} X {f g} h => OracleComp.bind_congr_of_forall_mem_support X h)
              (phIdx := 1) (by decide) rfl env.hLen40.2.1 env.hnKiFit M.prog_segments.2.2.2.2.1
              (F_cont := fun out_R snap2' _ => K_ph (out_R, snap2'))
              hHH' (ramCanonQueriesWhere_mono_ans hAnsLe (hCanH c₂_load hLoadH)) hCntH'
              (ramMPrimWordsAt_mono_ans hAnsLe (hWdsH c₂_load hLoadH)) (ramDataFits_ramLoad hFSnap hLoadH)
              hRelR2 hpcR2 (fun a ha => (hTcR2 a ha).elim (fun h => hTcL a (hTcQ ▸ h)) id) (by rw [hc2t]; pm_omega)
              fun out_R c_R_end c_exit caps_ex hMemSix hpcEx hPost hFEnd hRelEx hOEq hOB _ hTEx hTcEx hMemOut hPr => by
                obtain ⟨hMemZ, hCap1Rem, hCapsNext⟩ :=
                  capsFiveOK_of_mem_support_runRestrictedSixCaps M.n_ki hPt MP hP hSpqr (keyIndAnsBudget S)
                    Z_exec hMpZ (hcHLe.trans hcMpLe) hCaps5 hMemSix
                have hMemPh : (out_R, (⟨c_R_end.data, c_R_end.touched⟩ : RAMSnapshot M.R₂.r)) ∈
                    support (simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
                      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
                        (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) M.w RAMMacros.none M.R₂.handleP
                          (stepFuel M.w M.R₂.tStep M.R₂.tStepK (bhGame S ℓ) gq) snap2 (BitCodec.encode gq)))) := by
                  rw [hPhEq, support_map]; exact ⟨some (out_R, c_R_end), hMemZ, rfl⟩
                obtain ⟨hOutNE, ⟨ans, hEnc, hDecR⟩, hOutTight, _, hObsNext⟩ := hObs gq hGqLen hKindPos _ hMemPh
                obtain ⟨_, _, _, hLoopNext⟩ := hPost hOutNE
                have hShortAns : ShortAnsAt (BhGA S ℓ) ans0 gq ans := by
                  change (BitCodec.encode (⟨gq, ans⟩ : Σ q', (BhGA S ℓ).Range q')).length ≤ (BitCodec.encode gq).length + ans0 gq
                  rw [hEnc, List.length_append]; exact Nat.add_le_add_left (hOutTight.trans (env.hAns0Ge gq)) _
                obtain ⟨hF1, hF2, ⟨htAGt, htALe⟩, hDstBank, hHNext, hCanNext, hFANext, hBinNext⟩ :=
                  hRetAns ans out_R hEnc (hOutTight.trans (env.hAns0Ge gq))
                obtain ⟨c_n, dRetBin, hpcN, hRelN, hTcN, htN⟩ :=
                  m1AdvQRet_to_next (Pt := Pt) (maxTime_L := maxTime_L) (ptr := ptr) (len := len) (outLen := outLen)
                    M G env.hLenFit env.hSlot hGqLen hOutNE (hOutTight.trans (env.hTightAns gq)) hEnc hDstBank
                    hpcEx hRelEx hOEq hOB hTcEx hMemOut hPr (hSaveOut.trans hAOutQ) (hSaveRet.trans hRetQ) hSaveQL
                    hBhR2 hQSlotR2 hAdvRegR2 hAdvMemR2 hBinNext
                    (by unfold m1StepGlueA at hTime; rw [hc2t] at hTEx; rw [Nat.mul_succ] at hTime; pm_omega)
                let cN := m1AdvQNext M.w c_A ptr len outR outLen
                  (BitCodec.encode (⟨gq, ans⟩ : Σ q' : (BhGA S ℓ).Domain, (BhGA S ℓ).Range q'))
                have hKPhEq : K_ph (out_R, ⟨c_R_end.data, c_R_end.touched⟩) =
                    m1RunLoopRestricted MP M.w M.R₂ ans0 K_fin
                      (simulateQ (restrictAnsAt (spec := BhGA S ℓ) ans0)
                        (decOptBool false <$> ramExec (spec := BhGA S ℓ) M.w M.p_A T_A cN))
                      fuel_bh' ⟨c_R_end.data, c_R_end.touched⟩ := by
                  dsimp only [K_ph, k_ans, cN, m1AdvQNext]
                  simp only [hDecR.symm ▸ hShortAns, ↓reduceDIte]
                  simp only [hDecR, hF1, hF2, htALe, and_self, ↓reduceIte]
                have hQbTotN := hQbTot.2 ⟨ans, hShortAns⟩
                have hQb0N := hQb0.2 ⟨ans, hShortAns⟩
                have hQb1N := hQb1.2 ⟨ans, hShortAns⟩
                simp only [m1LiftPred_inr, ↓reduceIte, hF1, hF2, and_self, htALe] at hQbTotN hQb0N hQb1N
                rw [dRetBin.ramExec_eq, hKPhEq]
                exact ih hHNext hCanNext hFANext hFEnd hRelN hpcN hTcN hLoopNext hObsNext (by pm_omega) hQbTotN
                  (by by_cases hk1 : bhQueryKind gq = 1
                      · simp only [c0', hk1, ↓reduceIte, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true] at hQb0N ⊢; exact hQb0N
                      · simp only [c0', hk1, ↓reduceIte, ne_eq, not_false_eq_true, decide_true] at hQb0N ⊢; exact hQb0N)
                  (by by_cases hk1 : bhQueryKind gq = 1
                      · simp only [c1', hk1, ↓reduceIte, decide_true] at hQb1N ⊢; exact hQb1N
                      · simp only [c1', hk1, ↓reduceIte, decide_false, Bool.false_eq_true] at hQb1N ⊢; exact hQb1N)
                  (hKPhEq ▸ hCapsNext)
                  (by unfold m1StepGlueA at hTime ⊢; rw [hc2t] at hTEx; rw [Nat.mul_succ] at hTime; dsimp only [cN, m1AdvQNext]; pm_omega)).trans ?_
            exact (bind_congr fun o => by rcases o with _ | ⟨(_ | ⟨_, _⟩), _⟩ <;> rfl).trans
              (m1StripSixCaps hPt MP hP hSpqr hHH' hMpZ (hcHLe.trans hcMpLe) K_ph K_opt (fun _ _ => rfl) hCaps5)

private theorem m1Prog_boot_prep {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (M : FlatModel1Params) (G : FB3AGeom M.w M.slotWords)
    (ans0 : (BhGA S ℓ).Domain → ℕ) {S_R2 T_A Q_A S_A T_R2_tot W_R2_tot maxTime_L : ℕ}
    (hCapsFit : M1CapsFit M)
    (hKindChain : KindChainWithin (Pt := Pt) S ℓ M.w M.nIO M.qTot_bh_cap M.cnt0_cap M.cnt1_cap
      S_R2 T_R2_tot M.c_R2_cap W_R2_tot M.R₂)
    (hHaltsA : RAMPhaseHaltsStepAt (BhGA S ℓ) M.w M.p_A T_A Q_A S_A ans0 (fun s => ∀ a ∈ s, a < 2 * bankSz M.w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) (RAMSnapshot.empty M.r_A) (BitCodec.encode ()))
    (hTime16 : 16 ≤ maxTime_L) :
    ∃ (c₀ c16 : RAMCfg M.regs) (c_A0 : RAMCfg M.r_A) (c_R0 : RAMCfg M.R₂.r) (tI cI wI : ℕ),
      ramLoad M.w (RAMSnapshot.empty M.regs) (BitCodec.encode ()) = some c₀ ∧
      ramLoad M.w (RAMSnapshot.empty M.r_A) (BitCodec.encode ()) = some c_A0 ∧
      ramLoad M.w (RAMSnapshot.empty M.R₂.r) (BitCodec.encode ()) = some c_R0 ∧
      c_A0.pc = 0 ∧ c_A0.time = 0 ∧ c_R0.time = 0 ∧
      DetNonQuery M.w M.prog maxTime_L c₀ c16 ∧
      c16.pc = M.r2InitPC + relocR2Off M.R₂.initP c_R0.pc ∧ c16.time = 16 ∧
      (∀ a ∈ c16.touched, a < 4 * bankSz M.w) ∧
      Bank3R2Rel (m1R2Ctx M G) (M.c_R2_cap, M.q_ro_cap, M.q_send_cap, M.q_recv_cap, M.q_on_cap, M.q_tot_cap) c_R0 c16 ∧
      tI ≤ M.R₂.tInit ∧ tI ≤ T_R2_tot ∧ cI ≤ M.c_R2_cap ∧ wI ≤ W_R2_tot ∧
      ramRunHaltsAt (MPrimGA ℓ Pt + keyIndSpec S) M.w M.R₂.initP tI tI S_R2
        (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (fun _ : KeyIndQuery S => 2 ^ 20))
        (fun s => ∀ a ∈ s, a < S_R2)
        (fun _ snap' => KindLoopWithin (Pt := Pt) S ℓ M.w M.nIO S_R2 M.R₂ M.qTot_bh_cap M.cnt0_cap M.cnt1_cap
          (T_R2_tot - tI) (M.c_R2_cap - cI) (W_R2_tot - wI) snap') tI c_R0 ∧
      ramCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) M.w
        (fun _ qbs => match qbs with | false :: _ => True | _ => ∃ kq : KeyIndQuery S, qbs = true :: BitCodec.encode kq)
        M.R₂.initP tI (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (fun _ : KeyIndQuery S => 2 ^ 20)) tI c_R0 ∧
      ramMPrimCountAt (MPrimGA ℓ Pt + keyIndSpec S) M.w M.R₂.initP tI
        (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (fun _ : KeyIndQuery S => 2 ^ 20)) tI cI c_R0 ∧
      ramMPrimWordsAt (MPrimGA ℓ Pt + keyIndSpec S) M.w M.R₂.initP tI
        (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (fun _ : KeyIndQuery S => 2 ^ 20)) tI wI c_R0 ∧
      ramRunHaltsAt (BhGA S ℓ) M.w M.p_A T_A Q_A S_A ans0 (fun s => ∀ a ∈ s, a < 2 * bankSz M.w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) T_A c_A0 ∧
      (∀ (c_R_end : RAMCfg M.R₂.r) (c_adv0 : RAMCfg M.regs) (caps_ex : SixCaps),
        Bank3R2Rel (m1R2Ctx M G) caps_ex c_R_end c_adv0 →
        (∀ addr, (addr < 2 * bankSz M.w ∨ 3 * bankSz M.w ≤ addr) → c_adv0.data.mem addr = c16.data.mem addr) →
        (∀ rg, IsM1R2PreservedReg M rg → c_adv0.data.regs rg = c16.data.regs rg) →
        M1AdvRel M ⟨c_R_end.data, c_R_end.touched⟩ caps_ex M.qTot_bh_cap M.cnt0_cap M.cnt1_cap c_A0 c_adv0) := by
  have hwLo := G.hw_lo; have hPow := G.pow_eq
  obtain ⟨c₀, hLoad0, _, _, _, _, _, _⟩ := ramLoad_unit_empty (r := M.regs) (w := M.w) (by pm_omega)
  obtain ⟨c_A0, hLoadA0, hpcA0, htA0, _, _, hRegA0, hMemA0⟩ := ramLoad_unit_empty (r := M.r_A) (w := M.w) (by pm_omega)
  obtain ⟨c_R0, hLoadR0, hpcR0, htR0, _, _, hRegR0, hMemR0⟩ := ramLoad_unit_empty (r := M.R₂.r) (w := M.w) (by pm_omega)
  have hFitsP : ∀ kv ∈ M.bootConsts, Fits M.w kv.2 := by
    intro kv hkv; simp only [FlatModel1Params.bootConsts, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have hw2 : M.w < 2 ^ M.w := Nat.lt_two_pow_self
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (unfold Fits; pm_omega)
  have hNodup : (M.bootConsts.map Prod.fst).Nodup :=
    List.Nodup.of_map Fin.val (by dsimp only [FlatModel1Params.bootConsts]; m1Adv_reg_val)
  have hLt73 : ∀ kv ∈ M.bootConsts, kv.1.val < 73 := by
    intro kv hkv; simp only [FlatModel1Params.bootConsts, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      m1Adv_reg_val
  obtain ⟨c16, dBoot, hpc16, ht16, _, htc16, hMem16, hFits16, hVal, hZero⟩ :=
    bootConsts_jump_det_gen (w := M.w) (prog := M.prog) (jumpPC := M.r2InitPC) (maxTime := maxTime_L)
      M.bootConsts M.prog_segments.1 hFitsP hNodup hLt73 c₀ hLoad0 hTime16
  have hV : ∀ i (hi : i < 15),
      c16.data.regs (M.bootConsts[i]'(by simp [FlatModel1Params.bootConsts]; pm_omega)).1 =
        (M.bootConsts[i]'(by simp [FlatModel1Params.bootConsts]; pm_omega)).2 := fun i hi => hVal i _
  have hMinEq : ∀ v, v < 2 ^ M.w → min v (2 ^ M.w - 1) = v := fun v hv => Nat.min_eq_left (by pm_omega)
  obtain ⟨tI, cI, wI, htIDecl, htILe, hcILe, hwILe, ⟨c_R0', hLoadI, hHI⟩, hCanI, hCntI, hWdsI⟩ := hKindChain
  have hEqR0 : c_R0' = c_R0 := Option.some.inj (hLoadI.symm.trans hLoadR0); subst c_R0'
  obtain ⟨c_A0', hLoadA', hHA⟩ := hHaltsA
  have hEqA0 : c_A0' = c_A0 := Option.some.inj (hLoadA'.symm.trans hLoadA0); subst c_A0'
  exact ⟨c₀, c16, c_A0, c_R0, tI, cI, wI, hLoad0, hLoadA0, hLoadR0, hpcA0, htA0, htR0, dBoot,
    by rw [hpc16, hpcR0, relocR2Off_zero, Nat.add_zero], ht16,
    fun a ha => by rw [htc16, Finset.mem_singleton] at ha; subst ha; pm_omega,
    ⟨⟨hV 0 (by decide), hV 1 (by decide), hV 2 (by decide), hV 4 (by decide), hV 5 (by decide)⟩,
     hFits16, hV 3 (by decide),
     (hV 6 (by decide)).trans (hMinEq _ hCapsFit.1), (hV 7 (by decide)).trans (hMinEq _ hCapsFit.2.1),
     (hV 8 (by decide)).trans (hMinEq _ hCapsFit.2.2.1), (hV 9 (by decide)).trans (hMinEq _ hCapsFit.2.2.2.1),
     (hV 10 (by decide)).trans (hMinEq _ hCapsFit.2.2.2.2.1), (hV 11 (by decide)).trans (hMinEq _ hCapsFit.2.2.2.2.2.1),
     fun i => (hZero _ (by have := i.isLt; have := M.hr₂; m1Adv_reg_val)).trans (hRegR0 i).symm,
     fun u _ => by rw [hMem16, hMemR0]⟩,
    htIDecl, htILe, hcILe, hwILe, hHI, hCanI c_R0 hLoadI, hCntI c_R0 hLoadI, hWdsI c_R0 hLoadI, hHA,
    fun c_R_end c_adv0 caps_ex hRelEx hMemOut hPr =>
      { hSys := hRelEx.1, hFits := hRelEx.2.1
        hCaps := ⟨hRelEx.2.2.2.1, hRelEx.2.2.2.2.1, hRelEx.2.2.2.2.2.1,
          hRelEx.2.2.2.2.2.2.1, hRelEx.2.2.2.2.2.2.2.1, hRelEx.2.2.2.2.2.2.2.2.1⟩
        hBh := ⟨(hPr fbBhTot (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans ((hV 12 (by decide)).trans (hMinEq _ hCapsFit.2.2.2.2.2.2.1)),
          (hPr fbKindCnt0 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).trans ((hV 13 (by decide)).trans (hMinEq _ hCapsFit.2.2.2.2.2.2.2.1)),
          (hPr fbKindCnt1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))).trans ((hV 14 (by decide)).trans (hMinEq _ hCapsFit.2.2.2.2.2.2.2.2))⟩
        hEmb2 := hRelEx.2.2.2.2.2.2.2.2.2.1, hMem2 := hRelEx.2.2.2.2.2.2.2.2.2.2
        hRegA := fun j => (hPr (fA j) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, rfl⟩))))))).trans
          ((hZero _ (by m1Adv_reg_val)).trans (hRegA0 j).symm)
        hMem01 := fun addr ha => (hMemOut addr (Or.inl ha)).trans (by rw [hMem16, hMemA0]) }⟩

private theorem m1Prog_safe {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (M : FlatModel1Params) (G : FB3AGeom M.w M.slotWords)
    (ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ)
    (hAnsLe : ∀ q, ansB q ≤ ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (fun _ : KeyIndQuery S => 2 ^ 20) q)
    (ans0 : (BhGA S ℓ).Domain → ℕ) (S_R2 : ℕ) (env : M1Env S ℓ M ans0 S_R2)
    (hCapsFit : M1CapsFit M)
    {noHkdf : Bool} {T_A Q_A S_A T_R2_tot W_R2_tot maxTime_L : ℕ}
    (hKindChain : KindChainWithin (Pt := Pt) S ℓ M.w M.nIO M.qTot_bh_cap M.cnt0_cap M.cnt1_cap
      S_R2 T_R2_tot M.c_R2_cap W_R2_tot M.R₂)
    (hNoChain : noHkdf = true →
      KindNoHkdfChain (Pt := Pt) S ℓ M.w M.nIO M.qTot_bh_cap M.cnt0_cap M.cnt1_cap ansB M.R₂)
    (hHaltsA : RAMPhaseHaltsStepAt (BhGA S ℓ) M.w M.p_A T_A Q_A S_A ans0 (fun s => ∀ a ∈ s, a < 2 * bankSz M.w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) (RAMSnapshot.empty M.r_A) (BitCodec.encode ()))
    (hCanonA : RAMPhaseCanonQueriesWhere (BhGA S ℓ) M.w
      (fun rawLen bs => rawLen ≤ M.nIO ∧ ∃ gq : (BhGA S ℓ).Domain, bs = BitCodec.encode gq)
      M.p_A T_A ans0 (RAMSnapshot.empty M.r_A) (BitCodec.encode ()))
    (hTime : m1TotalTime T_A M.nIO M.nAns M.w M.qTot_bh_cap T_R2_tot M.c_R2_cap M.q_tot_cap ≤ maxTime_L) :
    ∃ c₀ : RAMCfg M.regs,
      ramLoad M.w (RAMSnapshot.empty M.regs) (BitCodec.encode ()) = some c₀ ∧
      SafeFromP M.w M.n_ki M.prog ansB maxTime_L W_R2_tot c₀ noHkdf := by
  obtain ⟨c₀, c16, c_A0, c_R0, tI, cI, wI, hLoad0, hLoadA0, hLoadR0, hpcA0, htA0, htR0, dBoot,
    hpc16, ht16, htc16, hRel16, htIDecl, htILe, hcILe, hwILe, hHI, hCanI, hCntI, hWdsI, hHA, mkAdv0⟩ :=
    m1Prog_boot_prep (maxTime_L := maxTime_L) M G ans0 hCapsFit hKindChain hHaltsA (by unfold m1TotalTime at hTime; pm_omega)
  have hHI' := ramRunHaltsAt_mono_ans_mem hAnsLe (fun _ hs a ha => lt_of_lt_of_le (hs a ha) env.hSR2Le) hHI
  have hNHInit : noHkdf = true → NoMPrimHkdfFree
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
        (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) M.w M.R₂.initP tI c_R0)) := fun hNH => by
    have h1 := (hNoChain hNH).1
    rw [simulateQ_evalRAMPhase_eq_ramExec hLoadR0 htIDecl hHI'] at h1
    exact (noMPrimHkdfFree_map_iff _ _).1 h1
  refine ⟨c₀, hLoad0, SafeFromP.of_detNonQuery dBoot (SafeFromP.mono_words (W₁ := (W_R2_tot - wI) + wI) ?_ (by pm_omega))⟩
  exact bank3R2Phase_safe (m1R2Ctx M G) (isM1R2Pres_disj M G) (phIdx := 0) (by decide) rfl env.hLen40.1 env.hnKiFit
    M.prog_segments.2.2.2.1 hHI' (ramCanonQueriesWhere_mono_ans hAnsLe hCanI)
    (ramMPrimCountAt_mono_ans hAnsLe hCntI) (ramMPrimWordsAt_mono_ans hAnsLe hWdsI) hNHInit
    (ramDataFits_ramLoad (ramDataFits_empty M.w M.R₂.r) hLoadR0) hRel16 hpc16 htc16
    (by unfold m1TotalTime at hTime; dsimp only; rw [ht16, htR0]; pm_omega)
    fun out_R c_R_end c_adv0 caps_ex _ _ hMemR hpcAdv0 hLoop0 hFEnd hRelEx _ _ _ _ _ hTEx hTcEx hMemOut hPr => by
      have hNoLoop0 : noHkdf = true →
          KindNoHkdfLoop (Pt := Pt) S ℓ M.w M.nIO ansB M.R₂ M.qTot_bh_cap M.cnt0_cap M.cnt1_cap
            ⟨c_R_end.data, c_R_end.touched⟩ := fun hNH => by
        have hMemInit : (out_R, (⟨c_R_end.data, c_R_end.touched⟩ : RAMSnapshot M.R₂.r)) ∈
            support (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
              (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) M.w RAMMacros.none M.R₂.initP M.R₂.tInit
                (RAMSnapshot.empty M.R₂.r) (BitCodec.encode ()))) := by
          rw [simulateQ_evalRAMPhase_eq_ramExec hLoadR0 htIDecl hHI', support_map]
          exact ⟨some (out_R, c_R_end), hMemR, rfl⟩
        exact (hNoChain hNH).2 _ hMemInit
      refine SafeFromP.mono_words (W₁ := W_R2_tot - wI) ?_ (by pm_omega)
      exact m1AdvLoop_safe M G ansB hAnsLe ans0 S_R2 env hHA (hCanonA c_A0 hLoadA0)
        (ramDataFits_ramLoad (ramDataFits_empty M.w M.r_A) hLoadA0)
        hFEnd (mkAdv0 c_R_end c_adv0 caps_ex hRelEx hMemOut hPr) (by rw [hpcAdv0, hpcA0, Nat.add_zero]) hTcEx hLoop0
        hNoLoop0 (by unfold m1TotalTime at hTime; rw [htA0]; dsimp only at hTEx ⊢; rw [ht16, htR0] at hTEx; pm_omega)

private theorem m1Prog_eq {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (M : FlatModel1Params) (G : FB3AGeom M.w M.slotWords)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (ans0 : (BhGA S ℓ).Domain → ℕ) (S_R2 : ℕ) (env : M1Env S ℓ M ans0 S_R2)
    (hCapsFit : M1CapsFit M)
    (dOut_A : Bool) {T_A Q_A S_A T_R2_tot W_R2_tot maxTime_L : ℕ}
    (hKindChain : KindChainWithin (Pt := Pt) S ℓ M.w M.nIO M.qTot_bh_cap M.cnt0_cap M.cnt1_cap
      S_R2 T_R2_tot M.c_R2_cap W_R2_tot M.R₂)
    (hObsChain : KindObsChain S ℓ MP M.w M.nIO M.qTot_bh_cap M.cnt0_cap M.cnt1_cap M.R₂)
    (B_A : OracleComp (unifSpec + BhG S ℓ) Bool)
    (hHaltsA : RAMPhaseHaltsStepAt (BhGA S ℓ) M.w M.p_A T_A Q_A S_A ans0 (fun s => ∀ a ∈ s, a < 2 * bankSz M.w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) (RAMSnapshot.empty M.r_A) (BitCodec.encode ()))
    (hCanonA : RAMPhaseCanonQueriesWhere (BhGA S ℓ) M.w
      (fun rawLen bs => rawLen ≤ M.nIO ∧ ∃ gq : (BhGA S ℓ).Domain, bs = BitCodec.encode gq)
      M.p_A T_A ans0 (RAMSnapshot.empty M.r_A) (BitCodec.encode ()))
    (hEqA : eqOnAnsAt (spec := BhGA S ℓ) ans0 (evalOracleRAM M.w RAMMacros.none M.p_A dOut_A T_A ()) B_A)
    (hBhTot : IsQueryBoundP B_A (fun q => liftPred (fun _ => true) q = true) M.qTot_bh_cap)
    (hBhK0 : IsQueryBoundP B_A (fun q => liftPred (fun gq => decide (bhQueryKind gq ≠ 1)) q = true) M.cnt0_cap)
    (hBhK1 : IsQueryBoundP B_A (fun q => liftPred (fun gq => decide (bhQueryKind gq = 1)) q = true) M.cnt1_cap)
    (hFitIO : AllGameQueriesFit M.nIO B_A)
    (hCaps5_init : CapsFiveOK M.n_ki
      (M.c_R2_cap, M.q_ro_cap, M.q_send_cap, M.q_recv_cap, M.q_on_cap, M.q_tot_cap)
      (simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
        (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
          (M.R₂.evalKernel M.w RAMMacros.none (kindWire S ℓ Pt) (fun _ => B_A) () M.qTot_bh_cap))))
    (hTime : m1TotalTime T_A M.nIO M.nAns M.w M.qTot_bh_cap T_R2_tot M.c_R2_cap M.q_tot_cap ≤ maxTime_L) :
    eqOnAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S)
      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
        (evalOracleRAM (spec := MPrimGA ℓ Pt + keyIndSpec S) M.w RAMMacros.none M.prog false maxTime_L ()))
      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
        (M.R₂.evalKernel M.w RAMMacros.none (kindWire S ℓ Pt) (fun _ => B_A) () M.qTot_bh_cap)) := by
  let ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ := ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (keyIndAnsBudget S)
  let simS := simMPrimShort hPt MP hP hSpqr (keyIndSpec S) (keyIndAnsBudget S)
  have hAnsLe : ∀ q, ansB q ≤ ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (fun _ => 2 ^ 20) q := fun q => by
    rcases q with _ | _; exact le_rfl; simp [ansB, ansBudgetSum, keyIndAnsBudget]
  obtain ⟨c₀, c16, c_A0, c_R0, tI, cI, wI, hLoad0, hLoadA0, hLoadR0, hpcA0, htA0, htR0, dBoot,
    hpc16, ht16, htc16, hRel16, htIDecl, htILe, hcILe, _, hHI, hCanI, hCntI, hWdsI, hHA, mkAdv0⟩ :=
    m1Prog_boot_prep (maxTime_L := maxTime_L) M G ans0 hCapsFit hKindChain hHaltsA (by unfold m1TotalTime at hTime; pm_omega)
  have hHI' := ramRunHaltsAt_mono_ans_mem hAnsLe (fun _ hs a ha => lt_of_lt_of_le (hs a ha) env.hSR2Le) hHI
  have hCntI' := ramMPrimCountAt_mono_ans hAnsLe hCntI
  have hEqA_false : simulateQ (restrictAnsAt (spec := BhGA S ℓ) ans0)
      (decOptBool false <$> ramExec (spec := BhGA S ℓ) M.w M.p_A T_A c_A0) =
      simulateQ (restrictAnsAt (spec := BhGA S ℓ) ans0) B_A :=
    (m1DecOptBool_eq_of_halts dOut_A hLoadA0 ⟨c_A0, hLoadA0, hHA⟩).trans
      (by rwa [evalOracleRAM_eq_map_ramExec hLoadA0] at hEqA)
  have hQbTotA := hEqA_false.symm ▸ aflIsQueryBoundP_restrictAnsAt_inr ans0 (fun _ => true) B_A hBhTot
  have hQb0A := hEqA_false.symm ▸ aflIsQueryBoundP_restrictAnsAt_inr ans0 (fun gq => decide (bhQueryKind gq ≠ 1)) B_A hBhK0
  have hQb1A := hEqA_false.symm ▸ aflIsQueryBoundP_restrictAnsAt_inr ans0 (fun gq => decide (bhQueryKind gq = 1)) B_A hBhK1
  let K_fin_raw : Bool × RAMSnapshot M.R₂.r → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool :=
    fun p => evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) M.w RAMMacros.none M.R₂.finishP M.R₂.tFin p.2 (BitCodec.encode p.1) >>=
      fun q => pure (decodeOrDefault false q.1)
  let K_fin := fun p => simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
    (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (K_fin_raw p))
  let Z_init := simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
    (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) M.w M.R₂.initP tI c_R0)
  have hInitEq := m1PhEq hPt MP hP hSpqr hLoadR0 htIDecl hHI'
  let runAt := fun snap => m1RunLoopRestricted MP M.w M.R₂ ans0 K_fin
    (simulateQ (restrictAnsAt (spec := BhGA S ℓ) ans0) (decOptBool false <$> ramExec (spec := BhGA S ℓ) M.w M.p_A T_A c_A0))
    M.qTot_bh_cap snap
  let K_loop : Option (List Bool × RAMCfg M.R₂.r) →
      OracleComp (unifSpec + specAnsAt (keyIndSpec S) (keyIndAnsBudget S)) Bool := fun o =>
    match o with | none => runAt (RAMSnapshot.empty M.R₂.r) | some (_, c_R_end) => runAt ⟨c_R_end.data, c_R_end.touched⟩
  have hKernelEq : simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
        (M.R₂.evalKernel M.w RAMMacros.none (kindWire S ℓ Pt) (fun _ => B_A) () M.qTot_bh_cap)) =
      simulateQ simS Z_init >>= K_loop := by
    unfold OracleRAMTransducer.evalKernel; simp only [simulateQ_bind]
    have hCong : (simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
        (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
          (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) M.w RAMMacros.none M.R₂.initP M.R₂.tInit
            (RAMSnapshot.empty M.R₂.r) (BitCodec.encode ()))) >>= fun p =>
          simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
            (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
              (runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + keyIndSpec S) M.w RAMMacros.none M.R₂.handleP
                (stepFuel M.w M.R₂.tStep M.R₂.tStepK (bhGame S ℓ)) (bhGame S ℓ) (kindWire S ℓ Pt).cAOut
                B_A M.qTot_bh_cap p.2 >>= K_fin_raw))) =
        (simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
          (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
            (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) M.w RAMMacros.none M.R₂.initP M.R₂.tInit
              (RAMSnapshot.empty M.R₂.r) (BitCodec.encode ()))) >>= fun p => runAt p.2) := by
      refine OracleComp.bind_congr_of_forall_mem_support _ fun p hp => ?_
      dsimp only [runAt]; rw [hEqA_false]
      exact m1RunLoopRestricted_eq_runRAMHandleLoop MP M.w M.nIO M.R₂ ans0 env.hAns0Ge K_fin_raw
        B_A M.qTot_bh_cap M.cnt0_cap M.cnt1_cap p.2 hFitIO hBhTot hBhK0 hBhK1 (hObsChain p hp)
    change simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
        (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
          (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) M.w RAMMacros.none M.R₂.initP M.R₂.tInit
            (RAMSnapshot.empty M.R₂.r) (BitCodec.encode ()))) >>= _ = _
    refine (bind_congr fun p => by simp only [K_fin_raw, simulateQ_bind, simulateQ_pure]; rfl).trans (hCong.trans ?_)
    rw [hInitEq, bind_map_left]; refine bind_congr fun o => by cases o <;> rfl
  unfold eqOnAnsAt; rw [hKernelEq] at hCaps5_init ⊢
  rw [evalOracleRAM_eq_map_ramExec hLoad0, decOptBool_false_eq,
    ← simulateQ_simMPrimShort hPt MP hP hSpqr (keyIndAnsBudget S), simulateQ_map, dBoot.ramExec_eq]
  have hMpInit : IsQueryBoundP Z_init (fun q => q matches .inr (.inl _)) cI :=
    m1MPrimQB hPt MP hP hSpqr hHI' hCntI'
  refine (bank3R2Phase_rel (m1R2Ctx M G) (isM1R2Pres_disj M G) hPt MP hP hSpqr (keyIndAnsBudget S)
    Eq (fun _ => rfl) (fun {α} X {f g} h => OracleComp.bind_congr_of_forall_mem_support X h)
    (phIdx := 0) (by decide) rfl env.hLen40.1 env.hnKiFit M.prog_segments.2.2.2.1
    (F_cont := fun _ snap2' _ => runAt snap2')
    hHI' (ramCanonQueriesWhere_mono_ans hAnsLe hCanI) hCntI' (ramMPrimWordsAt_mono_ans hAnsLe hWdsI)
    (ramDataFits_ramLoad (ramDataFits_empty M.w M.R₂.r) hLoadR0) hRel16 hpc16 htc16
    (by unfold m1TotalTime at hTime; dsimp only; rw [ht16, htR0]; pm_omega)
    fun out_R c_R_end c_adv0 caps_ex hMemSix hpcAdv0 hLoop0 hFEnd hRelEx _ _ _ hTEx hTcEx hMemOut hPr => by
      obtain ⟨hMemZ, hCap1Rem, hCapsNext⟩ :=
        capsFiveOK_of_mem_support_runRestrictedSixCaps M.n_ki hPt MP hP hSpqr (keyIndAnsBudget S)
          Z_init hMpInit hcILe hCaps5_init hMemSix
      have hMemInit : (out_R, (⟨c_R_end.data, c_R_end.touched⟩ : RAMSnapshot M.R₂.r)) ∈
          support (simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
            (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
              (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) M.w RAMMacros.none M.R₂.initP M.R₂.tInit
                (RAMSnapshot.empty M.R₂.r) (BitCodec.encode ())))) := by
        rw [hInitEq, support_map]; exact ⟨some (out_R, c_R_end), hMemZ, rfl⟩
      exact m1AdvLoop_eq M G hPt MP hP hSpqr ans0 S_R2 env hHA (hCanonA c_A0 hLoadA0)
        (ramDataFits_ramLoad (ramDataFits_empty M.w M.r_A) hLoadA0)
        hFEnd (mkAdv0 c_R_end c_adv0 caps_ex hRelEx hMemOut hPr) (by rw [hpcAdv0, hpcA0, Nat.add_zero]) hTcEx hLoop0
        (hObsChain _ hMemInit) hCap1Rem hQbTotA hQb0A hQb1A hCapsNext
        (by unfold m1TotalTime at hTime; rw [htA0]; dsimp only at hTEx ⊢; rw [ht16, htR0] at hTEx; pm_omega)).trans ?_
  exact (bind_congr fun o => by rcases o with _ | ⟨(_ | ⟨_, _⟩), _⟩ <;> rfl).trans
    (m1StripSixCaps hPt MP hP hSpqr hHI' hMpInit hcILe (fun p => runAt p.2) K_loop (fun _ _ => rfl) hCaps5_init)

/-- **Master Bank-`0..3` 1-Stage Model Linker with Slack & Shared-RO Witness
(`flatModel1_keyInd_link_slack_sharedRo`)**:
produces `advK_ram`, `KeyIndMPrimRAMWithinWords`, `KeyIndMPrimRAMWithin`, exact `eqOnAnsAt`,
`deqOnAnsAt`, and `KeyIndMPrimSharedRoWitness`. -/
theorem flatModel1_keyInd_link_slack_sharedRo {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (M : FlatModel1Params) (G : FB3AGeom M.w M.slotWords)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b_ki : QueryBudget)
    (ans0 : (BhGA S ℓ).Domain → ℕ) (hAns0Ge : ∀ gq, bhAnsBudgetTight S ℓ gq ≤ ans0 gq)
    (S_R2 : ℕ) (hSR2Le : S_R2 ≤ bankSz M.w)
    {D_A D_B : ℕ} (hpA : ramProgramBits M.p_A ≤ D_A)
    (hLowPC : 27 * (M.R₂.initP.length + M.R₂.handleP.length + M.R₂.finishP.length) + 1000 < 2 ^ 25)
    (hPCImm : 27 * (M.R₂.initP.length + M.R₂.handleP.length + M.R₂.finishP.length) + 12 * D_A + 1000 < immCapC)
    (hDB : 512 * D_A + relocTransducer1BitsLowPC M.R₂ + 140000 ≤ D_B)
    (hLenA : M.p_A.length < 2 ^ M.w)
    (hLen40 : M.R₂.initP.length < 2 ^ 40 ∧ M.R₂.handleP.length < 2 ^ 40 ∧ M.R₂.finishP.length < 2 ^ 40)
    (hnKiFit : M.n_ki + 1 < 2 ^ M.w) (hLenFit : 1 + M.nIO + M.nAns < 2 ^ M.w)
    (hTightAns : ∀ gq : (BhGA S ℓ).Domain, bhAnsBudgetTight S ℓ gq ≤ M.nAns)
    (hSlot : wordsFor M.w M.nIO + 1 ≤ M.slotWords)
    (hCapsFit : M.c_R2_cap < 2 ^ M.w ∧ M.q_ro_cap < 2 ^ M.w ∧ M.q_send_cap < 2 ^ M.w ∧
      M.q_recv_cap < 2 ^ M.w ∧ M.q_on_cap < 2 ^ M.w ∧ M.q_tot_cap < 2 ^ M.w ∧
      M.qTot_bh_cap < 2 ^ M.w ∧ M.cnt0_cap < 2 ^ M.w ∧ M.cnt1_cap < 2 ^ M.w)
    (hCapsKi : M.q_ro_cap ≤ b_ki.q_ro ∧ M.q_send_cap ≤ S.N_send_tot ∧
      M.q_recv_cap ≤ S.N_recv_tot ∧ M.q_tot_cap ≤ b_ki.q_total ∧ M.q_on_cap ≤ b_ki.q_on)
    (dOut_A : Bool) {T_A Q_A S_A T_R2_tot W_R2_tot T_exec T_ki cAdvK : ℕ}
    (hTLe : T_exec ≤ T_ki) (hcLe : M.c_R2_cap ≤ cAdvK)
    (hKindChain : KindChainWithin (Pt := Pt) S ℓ M.w M.nIO M.qTot_bh_cap M.cnt0_cap M.cnt1_cap
      S_R2 T_R2_tot M.c_R2_cap W_R2_tot M.R₂)
    (hObsChain : KindObsChain S ℓ MP M.w M.nIO M.qTot_bh_cap M.cnt0_cap M.cnt1_cap M.R₂)
    (ansM : (MPrimGA ℓ Pt).Domain → ℕ)
    (hAnsMLe : ∀ mp, ansM mp ≤ mprimAnsBudget ℓ (Pt := Pt) mp)
    (hMpFit : ∀ (q : (MPrimGA ℓ Pt).Domain) (a : (MPrimGA ℓ Pt).Range q),
      a ∈ support ((primImpl MP.P +
        SessionPrim.sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT
          MP.sP.decT MP.sP.lam) q) →
      ShortAnsAt (MPrimGA ℓ Pt) ansM q a)
    (hNoChain : KindNoHkdfChain (Pt := Pt) S ℓ M.w M.nIO M.qTot_bh_cap M.cnt0_cap M.cnt1_cap
      (ansBudgetSum (W₂ := keyIndSpec S) ansM (keyIndAnsBudget S)) M.R₂)
    (B_A : OracleComp (unifSpec + BhG S ℓ) Bool)
    (hHaltsA : RAMPhaseHaltsStepAt (BhGA S ℓ) M.w M.p_A T_A Q_A S_A ans0 (fun s => ∀ a ∈ s, a < 2 * bankSz M.w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) (RAMSnapshot.empty M.r_A) (BitCodec.encode ()))
    (hCanonA : RAMPhaseCanonQueriesWhere (BhGA S ℓ) M.w
      (fun rawLen bs => rawLen ≤ M.nIO ∧ ∃ gq : (BhGA S ℓ).Domain, bs = BitCodec.encode gq)
      M.p_A T_A ans0 (RAMSnapshot.empty M.r_A) (BitCodec.encode ()))
    (hEqA : eqOnAnsAt (spec := BhGA S ℓ) ans0 (evalOracleRAM M.w RAMMacros.none M.p_A dOut_A T_A ()) B_A)
    (hBhTot : IsQueryBoundP B_A (fun q => liftPred (fun _ => true) q = true) M.qTot_bh_cap)
    (hBhK0 : IsQueryBoundP B_A (fun q => liftPred (fun gq => decide (bhQueryKind gq ≠ 1)) q = true) M.cnt0_cap)
    (hBhK1 : IsQueryBoundP B_A (fun q => liftPred (fun gq => decide (bhQueryKind gq = 1)) q = true) M.cnt1_cap)
    (hFitIO : AllGameQueriesFit M.nIO B_A)
    (hCaps5_init : M1CapsFiveOK M.n_ki
      (M.c_R2_cap, M.q_ro_cap, M.q_send_cap, M.q_recv_cap, M.q_on_cap, M.q_tot_cap)
      (simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
        (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
          (M.R₂.evalKernel M.w RAMMacros.none (kindWire S ℓ Pt) (fun _ => B_A) () M.qTot_bh_cap))))
    (hTime : m1TotalTime T_A M.nIO M.nAns M.w M.qTot_bh_cap T_R2_tot M.c_R2_cap M.q_tot_cap ≤ T_exec) :
    ∃ advK_ram : BoundedAdv (KeyIndAdversary S) b_ki,
      KeyIndMPrimRAMWithinWords ℓ S MP M.w M.n_ki T_exec D_B b_ki.q_total M.c_R2_cap W_R2_tot advK_ram.1.run ∧
      KeyIndMPrimRAMWithin ℓ Pt S MP M.w M.n_ki T_ki D_B b_ki.q_total cAdvK advK_ram.1.run ∧
      eqOnAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S)
        (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
          (M.R₂.evalKernel M.w RAMMacros.none (kindWire S ℓ Pt) (fun _ => B_A) () M.qTot_bh_cap))
        advK_ram.1.run ∧
      deqOnAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S)
        (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
          (M.R₂.evalKernel M.w RAMMacros.none (kindWire S ℓ Pt) (fun _ => B_A) () M.qTot_bh_cap))
        advK_ram.1.run ∧
      KeyIndMPrimSharedRoWitness ℓ S MP M.w M.n_ki T_ki D_B b_ki cAdvK advK_ram := by
  have hwLo := G.hw_lo
  have env : M1Env S ℓ M ans0 S_R2 := ⟨hAns0Ge, hSR2Le, hLenA, hLen40, hnKiFit, hLenFit, hTightAns, hSlot⟩
  let g_exec : Unit → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool :=
    fun x => evalOracleRAM M.w RAMMacros.none M.prog false T_ki x
  let oa := simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (g_exec ())
  obtain ⟨hQB, hFitKi, hDirectQB, hDirectFit⟩ := M.queryBounded_and_fit_prog MP b_ki (by pm_omega) hCapsKi T_ki
  let advK_ram : BoundedAdv (KeyIndAdversary S) b_ki := ⟨⟨oa⟩, hQB⟩
  have hBits : ramProgramBits M.prog + (BitCodec.encode false).length ≤ D_B :=
    (M.ramProgramBits_prog_le_lowPC G hpA hLowPC hPCImm).trans hDB
  have hDirectQB_c : _root_.CryptoVerification.E2E.Abstract.KeyIndMPrimProgQueryBounded ℓ Pt S b_ki cAdvK (g_exec ()) :=
    ⟨hDirectQB.1, hDirectQB.2.1, hDirectQB.2.2.1, hDirectQB.2.2.2.1, hDirectQB.2.2.2.2.1,
     Computational.Proofs.WordRAM.Link.NativeRelocCap.isQueryBoundP_mono_nat hDirectQB.2.2.2.2.2 hcLe⟩
  have mkCerts : ∀ (ansK : KeyIndQuery S → ℕ), (∀ kq, 2 ≤ ansK kq) → (∀ kq, ansK kq ≤ 2 ^ 20) →
      ∀ (T_cap c_cap : ℕ),
        m1TotalTime T_A M.nIO M.nAns M.w M.qTot_bh_cap T_R2_tot M.c_R2_cap M.q_tot_cap ≤ T_cap →
        M.c_R2_cap ≤ c_cap →
      ∃ c₀ : RAMCfg M.regs,
        ramLoad M.w (RAMSnapshot.empty M.regs) (BitCodec.encode ()) = some c₀ ∧
        RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + keyIndSpec S) M.w M.prog T_cap
          (b_ki.q_total + c_cap) (4 * bankSz M.w)
          (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK)
          (fun touched => ∀ a ∈ touched, a < 4 * bankSz M.w)
          (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
          (RAMSnapshot.empty M.regs) (BitCodec.encode ()) ∧
        RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) M.w
          (fun rawLen bs => match bs with
            | false :: _ => True
            | _ => rawLen ≤ M.n_ki + 1 ∧ ∃ kq : KeyIndQuery S, bs = true :: BitCodec.encode kq)
          M.prog T_cap (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK)
          (RAMSnapshot.empty M.regs) (BitCodec.encode ()) ∧
        Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge.RAMPhaseMPrimWordsAt
          (MPrimGA ℓ Pt + keyIndSpec S) M.w M.prog T_cap W_R2_tot
          (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK)
          (RAMSnapshot.empty M.regs) (BitCodec.encode ()) := by
    intro ansK hAK2 hAKLe T_cap c_cap hTCap hcCap
    obtain ⟨c₀, hLoad, hSafe⟩ := m1Prog_safe M G
      (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK)
      (fun q => by rcases q with _ | kq; exact le_rfl; exact hAKLe kq)
      ans0 S_R2 env hCapsFit (noHkdf := false) hKindChain
      (fun h => absurd h (by decide)) hHaltsA hCanonA hTCap
    obtain ⟨hHalt, hCan, hWds⟩ := safeFromP_to_phase_certs M.capLayout M.capLayoutValid
      hPt MP hP hSpqr (ansK := ansK) hAK2 (Q := b_ki.q_total + c_cap)
      (by dsimp [FlatModel1Params.capLayout]; pm_omega)
      (by dsimp [FlatModel1Params.capLayout]; pm_omega) hLoad hSafe
    dsimp only [FlatModel1Params.capLayout] at hHalt hCan hWds
    exact ⟨c₀, hLoad, hHalt, hCan, hWds⟩
  let ansK_words : KeyIndQuery S → ℕ := fun _ => min (max M.n_ki (2 ^ 17)) (2 ^ 20)
  obtain ⟨c₀_w, hLoadW, hHaltW, hCanW, hWdsW⟩ :=
    mkCerts ansK_words (fun _ => by dsimp [ansK_words]; pm_omega)
      (fun _ => Nat.min_le_right _ _) T_exec M.c_R2_cap hTime le_rfl
  have hEqTimeW : eqOnAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
      (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK_words)
      (evalOracleRAM M.w RAMMacros.none M.prog false T_exec ()) (g_exec ()) := by
    unfold eqOnAnsAt
    dsimp only [g_exec]
    rw [evalOracleRAM_eq_map_ramExec hLoadW, evalOracleRAM_eq_map_ramExec hLoadW,
      simulateQ_map, simulateQ_map]
    obtain ⟨c₀', hLoad', hRunW⟩ := hHaltW
    have hEqC : c₀' = c₀_w := Option.some.inj (hLoad'.symm.trans hLoadW)
    subst c₀'
    rw [simulateQ_ramExec_eq_of_halts_le hTLe hRunW]
  obtain ⟨_, _, hHaltK, hCanK, _⟩ :=
    mkCerts (keyIndAnsBudget S) (fun _ => by unfold keyIndAnsBudget; decide)
      (fun _ => by unfold keyIndAnsBudget; decide) T_ki cAdvK (hTime.trans hTLe) hcLe
  have hEqExact := (m1Prog_eq M G hPt MP hP hSpqr ans0 S_R2 env hCapsFit dOut_A hKindChain hObsChain
    B_A hHaltsA hCanonA hEqA hBhTot hBhK0 hBhK1 hFitIO hCaps5_init (hTime.trans hTLe)).symm
  have hNoHkdf : NoMPrimHkdfFree
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
        (ansBudgetSum (W₂ := keyIndSpec S) ansM (keyIndAnsBudget S))) (g_exec ())) := by
    obtain ⟨c₀_n, hLoadN, hSafeN⟩ := m1Prog_safe M G (ansBudgetSum (W₂ := keyIndSpec S) ansM (keyIndAnsBudget S))
      (fun q => by rcases q with mp | _; exact hAnsMLe mp; simp [ansBudgetSum, keyIndAnsBudget])
      ans0 S_R2 env hCapsFit (noHkdf := true) hKindChain (fun _ => hNoChain) hHaltsA hCanonA (hTime.trans hTLe)
    dsimp only [g_exec]
    rw [evalOracleRAM_eq_map_ramExec hLoadN, simulateQ_map, noMPrimHkdfFree_map_iff]
    exact hSafeN.2.2.2 rfl
  exact ⟨advK_ram,
    ⟨⟨g_exec,
      aflIsQueryBoundP_mono_pred (fun q hq => by rcases q with _ | (_ | _) <;> simp at hq ⊢) (g_exec ()) hDirectQB.2.2.2.1,
      aflIsQueryBoundP_mono_pred (fun q hq => by rcases q with _ | (_ | _) <;> simp at hq ⊢) (g_exec ()) hDirectQB.2.2.2.2.2,
      ⟨4 * bankSz M.w, M.regs, M.prog, false, hBits, fun x _ => by cases x; exact ⟨hHaltW, hCanW, hWdsW, hEqTimeW⟩⟩, rfl⟩, hFitKi⟩,
    ⟨⟨g_exec,
      aflIsQueryBoundP_mono_pred (fun q hq => by rcases q with _ | (_ | _) <;> simp at hq ⊢) (g_exec ()) hDirectQB_c.2.2.2.1,
      aflIsQueryBoundP_mono_pred (fun q hq => by rcases q with _ | (_ | _) <;> simp at hq ⊢) (g_exec ()) hDirectQB_c.2.2.2.2.2,
      ⟨4 * bankSz M.w, M.regs, M.prog, false, hBits, fun x _ => by cases x; exact ⟨hHaltK, hCanK, rfl⟩⟩, rfl⟩, hFitKi⟩,
    hEqExact, deqOnAnsAt.of_eqOnAnsAt hEqExact,
    ⟨g_exec, ⟨hDirectQB_c, ⟨4 * bankSz M.w, M.regs, M.prog, false, hBits, fun x _ => by cases x; exact ⟨hHaltK, hCanK, rfl⟩⟩,
      hDirectFit⟩, rfl,
     keyInd1KeyRealMPrimAdvantage_eq_realAdvantage_of_noHkdfFree hP hMpFit (g_exec ()) hNoHkdf,
     keyInd1KeyRoMPrimSharedAdvantage_eq_roAdvantage_of_noHkdfFree hP hMpFit (g_exec ()) hNoHkdf⟩⟩

end AdvLoopAndProg

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatModel1Exec
