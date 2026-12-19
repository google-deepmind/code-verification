/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCore -- proof-setup: allow-public-import KiInnerSub, kiPrimEnv_sigDdh appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight -- proof-setup: allow-public-import relocTransducer1BitsTight appears in public description bounds
public import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly -- proof-setup: allow-public-import RAMRedForAbstract, KeyIndAdvOK appear in public theorem signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimRouting
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkKiClose
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkQuery
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkSessSem
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCloseCommon
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainLink
import Computational.Proofs.WordRAM.Link.BankedChainLinkers
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.BankedChainStep
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.PqxdhLink1Witness
import Computational.Proofs.WordRAM.Link.RelocCallUnit2
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink1
import Computational.Proofs.WordRAM.Link.TransducerLink2
import Mathlib.Tactic.Linarith
meta import Lean

/-!
# Flat Multi-Stage 1-Stage KeyInd Closer (`FlatKeyIndClose1Exec`: `GapSig` & `GapDh`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Self-contained 1-stage layout, syntactic query/bit bounds, semantic abort model,
3-phase execution engine, and top-level `GapSigEufCma` / `GapDhWithSign` closers.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndClose1Exec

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


open scoped ENNReal BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (AllQueriesFit BitCodec Fits OracleRAMTransducer RAMBinOp RAMCfg RAMCond
  RAMData RAMInstr RAMKindBudget RAMMacros RAMProgram RAMSnapshot ShortAnsAt TargetRAMWithin
  TransducerWireSpec ansBudgetSum decodeOrDefault eqOnAnsAt evalOracleRAM evalRAMPhase
  instBitCodecAddOracleSigma natFieldBits nativeGameCodec packBits ramInstrBits ramKindIO ramLoad
  ramProgramBits ramRunPhase restrictAnsAt runRAMHandleLoop specAnsAt stepFuel unpackWords
  wordsFor writeWords)
open _root_.SignalPqxdh (BoundedAdv Bytes CryptoWellFormedPrimitivesδ GapDhWithSign
  GapDhWithSignAdv GapSigEufCma GapSigEufCmaAdv KeyIndAdversary KeyIndQuery QueryBudget Setup
  gapDhOracleSpec keyIndSpec primSpec sigAndDdhSpec sigOracleSpec)
open _root_.SignalPqxdh.Security (keyIndKindCounts keyIndQueryKind)
open _root_.SignalPqxdh.Security.RAM (gdhAdvOf gdhWire keyIndGame pqxdhRAMTime pqxdhRAMTimeSplit
  sigAdvOf sigWire)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded primAnsBudget ramWireMin
  sigAndDdhAnsBudget)
open _root_.SessionPrim (sessPrimSpec)
open _root_.CryptoVerification.E2E.Abstract (GapDhMPrimRAMWithin GapSigMPrimRAMWithin MPrimGA
  ModelPrimBundle mprimAnsBudget routeMPrimToSigDdh sessPrimAnsBudget simMPrimAdv)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded GdhInHonest
  KeyIndAdvOK RAMHandleChainHaltsByKind RAMHandleChainHonestResp RAMHandleLoopHaltsByKind
  RAMHandleLoopHonestResp RAMPhaseHaltsAt RAMRedForAbstract SigDdhAnsHonest SigInHonest
  gdhChalPreds isQueryBoundP_add_of_or isQueryBoundP_mono_pred keyIndBoundedAdv_advGameBounded
  keyIndNIO pqChalAnsBudget sigChalPreds)
open Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimRouting (MPrimAnsHonest
  MPrimSigDdhHonest coupPure_simulateQ embedSigDdh gapDh_adv_le_of_mprimEval1
  gapSig_adv_le_of_mprimEval1 isQueryBoundP_routeMPrimToSigDdh_ddh_of
  isQueryBoundP_routeMPrimToSigDdh_prim_of isQueryBoundP_routeMPrimToSigDdh_sig_of mprimEval1
  mprimHandleLoop mprimSigDdhHonest_shortAnsAt mprimSigDdh_shortAns_nonempty
  simulateQ_restrictAnsToHonest_restrictAnsAt)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt isQueryBoundP_mono_nat liftPred
  natFieldBits_le_of_lt_pow ramExec ramRunPhase_eq_ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode RAMDataFits ValidCapTarget
  and_one_eq_zero_iff and_two_eq_zero_iff capReg clsPredFourSum2 constBootHeader
  constBootHeader_length fA fR isProtectedCapReg leafBitTag linkRegs modeSpec_fourSum2
  not_isProtectedCapReg_fR not_isProtectedCapReg_sys packBits_length queryDispatchCode
  queryDispatchCode_length queryDispatchLen ramDataFits_empty regALen regAOut regAPtr regBank
  regCur regOne regOutLen regOutPtr regPaused regRetIdx regSrcB regStage regTmp1 regTmp2 regTmp3
  regW regZero sysReg unpackWords_getElem unpackWords_length unpackWords_zero wordsFor_mono
  writeWords_in writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (restrictHonest specHonest supportHonest)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (CoupPure InstrAllowed ProgAllowed
  advDispFuel advQuerySitesAux)
open Computational.Proofs.WordRAM.Link.TransducerCompose (extractBoolBitCode
  extractBoolBitCode_length extractBoolBitCode_progAllowed hubPassEntryPC primHubTailCode
  primHubTailCode_length primHubTailCode_progAllowed queryDispatch_exec_short
  shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Link.BankedChainLink (regSmall_sys writeWords_packBits_lt)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom GlobalStateInv InitBelow
  InstrSmallC IsSavedMemAbove ProgSmallC bankSz constBootHeader_progSmallC embStage
  extractBoolBitCode_progSmallC hrChain hubBuf1Addr hubBuf2Addr immCapC primHubTailCode_progSmallC
  queryDispatchCode_progSmallC rChain ramInstrBits_sum_le_of_progSmallC regSmall_fR_chain sBit
  stageBank)
open Computational.Proofs.WordRAM.Link.BankedChainStep (IsSavedBelow IsSavedMemBelow
  isSavedMemBelow_not_hub isSavedMemBelow_not_stageBank)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (relocCallDispPC2 relocCallUnit2)
open Computational.Proofs.WordRAM.Link.BankedChainStages (loadBoolForStageCode
  loadBoolForStageCode_length loadBoolForStageCode_progAllowed loadBoolForStageCode_progSmallC
  relocCallDispPC2_stage_bounds stageUnitLen2 stepFuel_le_tStep)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (halts_and_eqOnAnsAt_of_coup_noQ
  natFieldBits_linkRegs_rChain_le targetRAMWithin_mono)
open Computational.Proofs.WordRAM.Link.PqxdhLink1Witness (pqChalAnsBudget_eq_sigAndDdh
  shortAnsNonemptyAt_primSpec shortAnsNonemptyAt_sigAndDdh shortAnsNonemptyAt_sum)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkQuery (aflIsQueryBoundP_liftM_prob_mem
  aflSimulateQ_restrictAnsAt_liftM_probComp)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkSessSem (runRAMHandleLoop_liftComp_bind
  runRAMHandleLoop_query_succ runRAMHandleLoop_rand simMPrimAdv_inl_bind)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep (DetNonQuery capDecFall_dnq
  capDecJump_dnq capReg_val dnq_jump fA_val fR_val instrNoMemOp instrNoStore instrStraightTag
  instrWrittenRegs reg_ne_of_val reg_not_mem_of_val reg_update_apply straightCfgRun
  straightCfgRun_dnq straightCfgRun_dnq_branch_eq straightCfgRun_mem straightCfgRun_pc
  straightCfgRun_queries straightCfgRun_reg_frame straightCfgRun_time straightCfgRun_touched
  straightCfgStep straightRunOK straightStepOK sysReg_val writtenRegs)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocPhaseBitsTight
  relocTransducer1BitsTight)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCore (CoupPureQB4 KiCfg KiInnerSub
  KiOutComp KiProg KiReg KiSavedAbove KiSimOut isQueryBoundP_inr_step4 kiFold kiPrimEnv_sigDdh)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCloseCommon (embStage_fR_val
  evalPhaseAbort fastShiftLeft1Code fastShiftLeft1Code_length fastShiftLeft1Code_progAllowed
  fastShiftLeft1Code_progSmallC fastShiftRight1Code fastShiftRight1Code_length
  fastShiftRight1Code_progAllowed fastShiftRight1Code_progSmallC isQueryBoundP_evalPhaseAbort
  kiAbortCode kiAbortCode_exec kiAbortCode_length kiAbortCode_progAllowed kiAbortCode_progSmallC
  ki_fits_of_lt_64 ki_geom_immCapC ki_nodup_of_val_map ki_stageBank_bounds ki_wordsFor_pos_of_pos
  mkGInv_frame_caps regKiDdhRem regKiDdhRem_val regKiFuel regKiFuel_val regKiPrimRem
  regKiPrimRem_val regKiRem0 regKiRem0_val regKiRem1 regKiRem1_val regKiSaveOut regKiSaveOut_val
  regKiSavePh regKiSavePh_val regKiSigRem regKiSigRem_val relocCallUnit2_regBank_length sBit_val
  shortAnsAt_keyInd_of_enc threeBlock_isQueryBoundP_fourSum2)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkKiClose (KiCloseParentCore
  KiClosePresReg advGameBounded_keyInd_step advGameBounded_mprim_step advGameBounded_unif_step
  decode_sum_prefix evalPhaseAbort_honest_step isQueryBoundP_kiFold_gen
  isQueryBoundP_kiPrimEnv_sigDdh_step isSavedBelow_ne_sys kiCloseBoot1Code kiCloseBoot1Code_length
  kiCloseBoot1Code_progAllowed kiCloseBoot1Code_progSmallC kiCloseHandleEntry
  kiCloseHandleEntry_bits kiCloseHandleEntry_length kiCloseHandleEntry_progAllowed
  kiClosePhase_exec kiClosePhase_primCall_resume kiClose_boot1_exec kiClose_checkLenJump_exec
  kiClose_cntPos_of_rem kiClose_doneExit_exec kiClose_fR_of_pres kiClose_fuel0_exec
  kiClose_haltRegAPtr_exec kiClose_handlePrefix_exec kiClose_honest_eq_of_coup_some
  kiClose_hubCtx_mk kiClose_immCapC_lt_small kiClose_isSavedBelow_not_handlePref
  kiClose_loadBoolAndSetPh2_exec kiClose_potDrop kiClose_reloc_allow kiClose_reloc_bits
  kiClose_savedAbove_base kiClose_saved_of_pres kiClose_simMPrimAdv_keyInd_eq
  kiClose_simMPrimAdv_mprim_eq kiClose_stageMem_write kiFold_congr_eqOnAnsAt mkLoad_of_le_ramWireMin
  progAllowed_append_iff progAt_handleEntry progAt_step progSmallC_append_iff stepFuel_le_perKind2
  update_sub1_le)

local macro "ki1_reg_val" : tactic =>
  `(tactic| (
    simp only [List.map_cons, List.map_nil, List.map_append, List.map_map,
      List.getElem_cons_zero, List.getElem_cons_succ, Function.comp_def, writtenRegs,
      instrWrittenRegs, List.append_nil, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false, not_or, List.nodup_cons, List.nodup_nil, not_false_eq_true,
      and_true, List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, sysReg_val, capReg_val, fA_val, embStage_fR_val, fR_val,
      regKiFuel_val, regKiRem0_val, regKiRem1_val, regKiPrimRem_val, regKiSigRem_val,
      regKiDdhRem_val, regKiSaveOut_val, regKiSavePh_val, sBit_val, embStage, rChain, Fin.val_mk]
    first | decide | ((repeat' apply And.intro) <;> first | decide | pm_omega)))

local macro "ki1_ne" : tactic => `(tactic| exact reg_ne_of_val (by ki1_reg_val))
local macro "ki1_nm" : tactic => `(tactic| exact reg_not_mem_of_val (by ki1_reg_val))

local macro "ki1_simp_regs" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [straightCfgRun, straightCfgStep, straightRunOK, straightStepOK,
      RAMData.set, RAMBinOp.eval, reg_update_apply, sysReg_val, capReg_val, fR_val,
      regKiFuel_val, regKiRem0_val, regKiRem1_val, regKiPrimRem_val, regKiSigRem_val,
      regKiDdhRem_val, regKiSaveOut_val, regKiSavePh_val, sBit_val, Nat.reduceAdd,
      Nat.reduceEqDiff, ↓reduceIte, $xs,*])

private abbrev Ki1SrcSpec := primSpec + sigAndDdhSpec
private abbrev ki1SrcBud : Ki1SrcSpec.Domain → ℕ :=
  ansBudgetSum (W₁ := primSpec) (W₂ := sigAndDdhSpec) primAnsBudget sigAndDdhAnsBudget
private abbrev Ki1OutSpec (ℓ : ℕ) (Pt : Type) := MPrimGA ℓ Pt + sigAndDdhSpec
private abbrev ki1OutBud (ℓ : ℕ) {Pt : Type} [BitCodec Pt] : (Ki1OutSpec ℓ Pt).Domain → ℕ :=
  ansBudgetSum (W₁ := MPrimGA ℓ Pt) (W₂ := sigAndDdhSpec) (mprimAnsBudget ℓ) sigAndDdhAnsBudget
private abbrev Ki1Comp (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (β : Type) :=
  KiOutComp (Ki1OutSpec ℓ Pt) (ki1OutBud ℓ) β
private abbrev Ki1State (r₀ : ℕ) := ℕ × (Fin 2 → ℕ) × (Fin 4 → ℕ) × RAMSnapshot r₀

/-! ## §1. 1-Stage Program Layout, Syntactic Query Bounds, Bit Bounds, & Segments -/

section ProgramLayout

private def ki1RouterCode {r_A : ℕ} (abortPC rChalPrepPC basePC : ℕ) : KiProg r_A :=
  [.load regTmp1 regAPtr, .bin .and regTmp2 regTmp1 regOne, .branch (.eq regTmp2 regZero) (basePC + 12),
   .const regTmp3 2, .bin .and regTmp2 regTmp1 regTmp3, .branch (.eq regTmp2 regZero) (basePC + 9),
   .branch (.eq regKiDdhRem regZero) abortPC, .bin .sub regKiDdhRem regKiDdhRem regOne, .jump rChalPrepPC,
   .branch (.eq regKiSigRem regZero) abortPC, .bin .sub regKiSigRem regKiSigRem regOne, .jump rChalPrepPC,
   .branch (.eq regKiPrimRem regZero) abortPC, .bin .sub regKiPrimRem regKiPrimRem regOne]

@[simp] private theorem ki1RouterCode_length {r_A : ℕ} (abortPC rChalPrepPC basePC : ℕ) :
    (ki1RouterCode (r_A := r_A) abortPC rChalPrepPC basePC).length = 14 := rfl

private theorem ki1RouterCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop}
    (abortPC rChalPrepPC basePC : ℕ) (hAb : tgtOK abortPC) (hCh : tgtOK rChalPrepPC)
    (hIn : ∀ t, basePC ≤ t → t ≤ basePC + 14 → tgtOK t) :
    ProgAllowed (fun rg : KiReg r_A => !isProtectedCapReg rg) tgtOK
      (ki1RouterCode abortPC rChalPrepPC basePC) := by
  simp [ki1RouterCode, ProgAllowed, InstrAllowed, regTmp1, regTmp2, regTmp3,
    regKiPrimRem, regKiSigRem, regKiDdhRem, not_isProtectedCapReg_sys, not_isProtectedCapReg_fR,
    hAb, hCh, hIn (basePC + 9) (by pm_omega) (by pm_omega), hIn (basePC + 12) (by pm_omega) (by pm_omega)]

private theorem ki1RouterCode_progSmallC {r_A abortPC rChalPrepPC basePC : ℕ}
    (hAb : abortPC < immCapC) (hCh : rChalPrepPC < immCapC) (hPC : basePC + 14 < immCapC) :
    ProgSmallC (ki1RouterCode (r_A := r_A) abortPC rChalPrepPC basePC) := by
  simp [ki1RouterCode, ProgSmallC, InstrSmallC, regSmall_sys, regSmall_fR_chain,
    regKiPrimRem, regKiSigRem, regKiDdhRem, hAb, hCh, kiClose_immCapC_lt_small (by decide : 2 ≤ 8),
    show basePC + 9 < immCapC by pm_omega, show basePC + 12 < immCapC by pm_omega]

private def ki1BootPairs {r_A : ℕ} (qFuel cnt0 cnt1 qPrimR qSigR qDdhR : ℕ) :
    List (KiReg r_A × ℕ) :=
  [(regKiFuel, qFuel), (regKiRem0, cnt0), (regKiRem1, cnt1),
   (regKiPrimRem, qPrimR), (regKiSigRem, qSigR), (regKiDdhRem, qDdhR)]

@[simp] private theorem ki1BootPairs_length {r_A : ℕ} (qFuel cnt0 cnt1 qPrimR qSigR qDdhR : ℕ) :
    (ki1BootPairs (r_A := r_A) qFuel cnt0 cnt1 qPrimR qSigR qDdhR).length = 6 := rfl

private abbrev ki1Base (subNumCallers : ℕ) : ℕ :=
  8 + queryDispatchLen .fourSum2 + (448 + 2 * subNumCallers) + 48 +
    queryDispatchLen .fourSum2 + 32 + queryDispatchLen .fourSum2

private structure KiClose1Layout (r_A w : ℕ) (j : Fin 8) (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (subCodeLen subNumCallers : ℕ) where
  dPC₀ : ℕ := 8
  afterD0 : ℕ := 8 + queryDispatchLen .fourSum2
  rCallPC : ℕ := afterD0 + (448 + 2 * subNumCallers)
  rPrimShlPC : ℕ := rCallPC + 14
  dPC₁ : ℕ := rCallPC + 48
  afterD1 : ℕ := dPC₁ + queryDispatchLen .fourSum2
  phaseRetPC : ℕ := afterD1 + 27
  rChalPrepPC : ℕ := afterD1 + 30
  dPC₂ : ℕ := afterD1 + 32
  afterD2 : ℕ := ki1Base subNumCallers
  abortPC : ℕ := afterD2 + 1
  bootPC : ℕ := afterD2 + 5
  subBasePC : ℕ := afterD2 + 31
  initPC : ℕ := subBasePC + subCodeLen
  initExitPC : ℕ := initPC + stageUnitLen2 r_A j hr₀ R.initP
  handleEntryPC : ℕ := initExitPC + 1
  handlePC : ℕ := handleEntryPC + 54
  handleExitPC : ℕ := handlePC + stageUnitLen2 r_A j hr₀ R.handleP
  doneEntryPC : ℕ := handleExitPC + 3
  doneDefaultPC : ℕ := doneEntryPC + 6
  loadFinPC : ℕ := doneDefaultPC + 1
  finPC : ℕ := loadFinPC + 6
  finExitPC : ℕ := finPC + stageUnitLen2 r_A j hr₀ R.finishP

private def kiClose1Seg0 {r_A : ℕ} (w : ℕ) (j : Fin 8) (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (subCodeLen subNumCallers : ℕ) : KiProg r_A :=
  let L : KiClose1Layout r_A w j R hr₀ subCodeLen subNumCallers := {}
  [.const regW w, .jump L.bootPC]

private def kiClose1Seg1 {r_A : ℕ} (w : ℕ) (j : Fin 8) (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (subCodeLen subNumCallers : ℕ) (subMkRets : ℕ → List ℕ) : KiProg r_A :=
  let L : KiClose1Layout r_A w j R hr₀ subCodeLen subNumCallers := {}
  primHubTailCode hrChain (hubBuf1Addr w) (hubBuf2Addr w) L.dPC₀ L.afterD0 (subMkRets L.subBasePC) L.abortPC ++
  (ki1RouterCode L.abortPC L.rChalPrepPC L.rCallPC ++
  (fastShiftLeft1Code (hubBuf1Addr w) L.rPrimShlPC ++
  [.const regTmp1 (hubBuf1Addr w), .const regTmp2 (hubBuf2Addr w)]))

private def kiClose1Seg2 {r_A : ℕ} (w : ℕ) (j : Fin 8) (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (subCodeLen subNumCallers : ℕ) : KiProg r_A :=
  let L : KiClose1Layout r_A w j R hr₀ subCodeLen subNumCallers := {}
  fastShiftRight1Code (hubBuf2Addr w) L.afterD1 ++
  ([.branch (.eq regKiSavePh regZero) (relocCallDispPC2 L.initPC R.initP),
    .branch (.eq regKiSavePh regOne) (relocCallDispPC2 L.handlePC R.handleP),
    .jump (relocCallDispPC2 L.finPC R.finishP)] ++
  [.copy regTmp1 regAPtr, .copy regTmp2 regAOut])

private def kiClose1Seg3 {r_A : ℕ} (w slotWords : ℕ) (j : Fin 8) (R : OracleRAMTransducer)
    (hr₀ : R.r ≤ 256) (subCodeLen subEntryOff subQRetOff subNumCallers : ℕ)
    (subMkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → KiProg r_A)
    (n qFuel cnt0 cnt1 qPrimR qSigR qDdhR outLen : ℕ) : KiProg r_A :=
  let L : KiClose1Layout r_A w j R hr₀ subCodeLen subNumCallers := {}
  [.jump L.phaseRetPC] ++
  (kiAbortCode w slotWords outLen ++
  (kiCloseBoot1Code w j (ki1BootPairs qFuel cnt0 cnt1 qPrimR qSigR qDdhR) L.initPC L.bootPC ++
  (subMkCode L.subBasePC L.handleEntryPC L.doneEntryPC (hubPassEntryPC L.afterD0) L.abortPC ++
  (relocCallUnit2 (embStage j hr₀) regBank (stageBank w j) (bankSz w) L.initPC L.rCallPC L.initExitPC L.abortPC R.initP ++
  ([.jump (L.subBasePC + subEntryOff)] ++
  (kiCloseHandleEntry w slotWords j L.handleEntryPC L.doneDefaultPC L.abortPC ++
  (relocCallUnit2 (embStage j hr₀) regBank (stageBank w j) (bankSz w) L.handlePC L.rCallPC L.handleExitPC L.abortPC R.handleP ++
  ([.const regTmp1 n, .branch (.lt regTmp1 regALen) L.abortPC, .jump (L.subBasePC + subQRetOff)] ++
  (extractBoolBitCode (sBit j) L.doneEntryPC ++
  ([.jump L.loadFinPC] ++
  ([.const (sBit j) 0] ++
  (loadBoolForStageCode w j ++
  ([.const regBank (stageBank w j), .const regKiSavePh 2] ++
  (relocCallUnit2 (embStage j hr₀) regBank (stageBank w j) (bankSz w) L.finPC L.rCallPC L.finExitPC L.abortPC R.finishP ++
  [.halt regAPtr regALen]))))))))))))))

private def kiClose1Prog {r_A : ℕ} (w slotWords : ℕ) (j : Fin 8) (R : OracleRAMTransducer)
    (hr₀ : R.r ≤ 256) (subCodeLen subEntryOff subQRetOff subNumCallers : ℕ)
    (subMkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → KiProg r_A)
    (subMkRets : ℕ → List ℕ) (n qFuel cnt0 cnt1 qPrimR qSigR qDdhR cExec outLen : ℕ) : KiProg r_A :=
  let L : KiClose1Layout r_A w j R hr₀ subCodeLen subNumCallers := {}
  constBootHeader w (qPrimR + cExec) cExec qSigR qDdhR ++
  kiClose1Seg0 w j R hr₀ subCodeLen subNumCallers ++
  queryDispatchCode w (2 ^ w - 1) .fourSum2 regALen regOutLen L.abortPC L.dPC₀ ++
  kiClose1Seg1 w j R hr₀ subCodeLen subNumCallers subMkRets ++
  queryDispatchCode w (2 ^ w - 1) .fourSum2 regALen regOutLen L.abortPC L.dPC₁ ++
  kiClose1Seg2 w j R hr₀ subCodeLen subNumCallers ++
  queryDispatchCode w (2 ^ w - 1) .fourSum2 regALen regOutLen L.abortPC L.dPC₂ ++
  kiClose1Seg3 w slotWords j R hr₀ subCodeLen subEntryOff subQRetOff subNumCallers subMkCode
    n qFuel cnt0 cnt1 qPrimR qSigR qDdhR outLen

private theorem kiClose1Seg1_length {r_A w : ℕ} (j : Fin 8) (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (subCodeLen subNumCallers : ℕ) (subMkRets : ℕ → List ℕ)
    (hRetLen : ∀ b, (subMkRets b).length = subNumCallers) :
    (kiClose1Seg1 (r_A := r_A) w j R hr₀ subCodeLen subNumCallers subMkRets).length =
      448 + 2 * subNumCallers + 48 := by
  simp [kiClose1Seg1, primHubTailCode_length, hRetLen]

private theorem kiClose1Seg2_length {r_A w : ℕ} (j : Fin 8) (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (subCodeLen subNumCallers : ℕ) :
    (kiClose1Seg2 (r_A := r_A) w j R hr₀ subCodeLen subNumCallers).length = 32 := by
  simp [kiClose1Seg2]

private theorem kiClose1Prog_queryBound {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {In Out : Type} [BitCodec In] [BitCodec Out]
    {r_A w slotWords : ℕ} (j : Fin 8) (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (subCodeLen subEntryOff subQRetOff subNumCallers : ℕ)
    (subMkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → KiProg r_A)
    (subMkRets : ℕ → List ℕ) (hRetLen : ∀ b, (subMkRets b).length = subNumCallers)
    (hRetBounds : ∀ b t, t ∈ subMkRets b → b ≤ t ∧ t ≤ b + subCodeLen)
    (hSubAllow : ∀ {tgtOK : ℕ → Prop} (b q h m f : ℕ),
      tgtOK q → tgtOK h → tgtOK m → tgtOK f → (∀ t, b ≤ t → tgtOK t) →
      ProgAllowed (fun rg : KiReg r_A => !isProtectedCapReg rg) tgtOK (subMkCode b q h m f))
    (n qFuel cnt0 cnt1 qPrimR qSigR qDdhR cExec outLen T : ℕ) (hw : 2 ≤ w) (cls : Fin 4)
    (dOut : Out) (x : In) :
    IsQueryBoundP
      (evalOracleRAM (spec := Ki1OutSpec ℓ Pt) w RAMMacros.none
        (kiClose1Prog w slotWords j R hr₀ subCodeLen subEntryOff subQRetOff subNumCallers
          subMkCode subMkRets n qFuel cnt0 cnt1 qPrimR qSigR qDdhR cExec outLen) dOut T x)
      (fun t => liftPred (clsPredFourSum2 cls) t = true)
      ((![qPrimR + cExec, cExec, qSigR, qDdhR] : Fin 4 → ℕ) cls) := by
  set L : KiClose1Layout r_A w j R hr₀ subCodeLen subNumCallers := {}
  have hd0 : 6 + (kiClose1Seg0 (r_A := r_A) w j R hr₀ subCodeLen subNumCallers).length = L.dPC₀ := rfl
  have hd1 : L.dPC₀ + queryDispatchLen .fourSum2 +
      (kiClose1Seg1 (r_A := r_A) w j R hr₀ subCodeLen subNumCallers subMkRets).length = L.dPC₁ := by
    rw [kiClose1Seg1_length j R hr₀ subCodeLen subNumCallers subMkRets hRetLen]; dsimp [L]; pm_omega
  have hd2 : L.dPC₁ + queryDispatchLen .fourSum2 +
      (kiClose1Seg2 (r_A := r_A) w j R hr₀ subCodeLen subNumCallers).length = L.dPC₂ := by
    rw [kiClose1Seg2_length]
  let tgtOK := ValidCapTarget 6 (queryDispatchLen .fourSum2) [L.dPC₀, L.dPC₁, L.dPC₂]
  have hTgtGeD2 : ∀ t, L.afterD2 ≤ t → tgtOK t := fun t ht =>
    ⟨by dsimp [L, ki1Base] at ht ⊢; pm_omega, fun d hd => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> (dsimp [L, ki1Base] at ht ⊢; pm_omega)⟩
  have hTgtIn1 : ∀ t, L.afterD0 ≤ t → t ≤ L.dPC₁ → tgtOK t := fun t h1 h2 =>
    ⟨by dsimp [L, ki1Base] at h1 ⊢; pm_omega, fun d hd => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> (dsimp [L, ki1Base] at h1 h2 ⊢; pm_omega)⟩
  have hTgtIn2 : ∀ t, L.afterD1 ≤ t → t ≤ L.dPC₂ → tgtOK t := fun t h1 h2 =>
    ⟨by dsimp [L, ki1Base] at h1 ⊢; pm_omega, fun d hd => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> (dsimp [L, ki1Base] at h1 h2 ⊢; pm_omega)⟩
  have hTgtD0 : tgtOK L.dPC₀ := ⟨by dsimp [L]; pm_omega, fun d hd => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> (dsimp [L, ki1Base]; pm_omega)⟩
  have hTgtAb : tgtOK L.abortPC := hTgtGeD2 _ (by dsimp [L]; pm_omega)
  have hTgtCh : tgtOK L.rChalPrepPC := hTgtIn2 _ (by dsimp [L]; pm_omega) (by dsimp [L]; pm_omega)
  have hTgtRet : tgtOK L.phaseRetPC := hTgtIn2 _ (by dsimp [L]; pm_omega) (by dsimp [L]; pm_omega)
  have hTgtMid : tgtOK (hubPassEntryPC L.afterD0) :=
    hTgtIn1 _ (by unfold hubPassEntryPC; dsimp [L]; pm_omega) (by unfold hubPassEntryPC; dsimp [L]; pm_omega)
  have hTgtRCall : tgtOK L.rCallPC := hTgtIn1 _ (by dsimp [L]; pm_omega) (by dsimp [L]; pm_omega)
  have hGe : ∀ {x}, L.afterD2 ≤ x → ∀ t, x ≤ t → tgtOK t := fun hx _ ht => hTgtGeD2 _ (le_trans hx ht)
  have hAllow0 : ProgAllowed (fun rg : KiReg r_A => !isProtectedCapReg rg) tgtOK
      (kiClose1Seg0 w j R hr₀ subCodeLen subNumCallers) := by
    have hBt := hTgtGeD2 L.bootPC (by dsimp [L]; pm_omega); dsimp only [L] at hBt
    simp [kiClose1Seg0, ProgAllowed, InstrAllowed, regW, not_isProtectedCapReg_sys, hBt]
  have hAllow1 : ProgAllowed (fun rg : KiReg r_A => !isProtectedCapReg rg) tgtOK
      (kiClose1Seg1 w j R hr₀ subCodeLen subNumCallers subMkRets) := by
    simp only [kiClose1Seg1, progAllowed_append_iff]
    exact ⟨primHubTailCode_progAllowed hrChain (hubBuf1Addr w) (hubBuf2Addr w) L.dPC₀ L.afterD0
        (subMkRets L.subBasePC) L.abortPC hTgtD0 hTgtAb
        (fun t h1 h2 => hTgtIn1 t h1 (by dsimp [L] at h2 ⊢; pm_omega))
        (fun t ht => hTgtGeD2 t (by have := (hRetBounds L.subBasePC t ht).1; dsimp [L] at this ⊢; pm_omega)),
      ki1RouterCode_progAllowed L.abortPC L.rChalPrepPC L.rCallPC hTgtAb hTgtCh
        (fun t h1 h2 => hTgtIn1 t (by dsimp [L] at h1 ⊢; pm_omega) (by dsimp [L] at h2 ⊢; pm_omega)),
      fastShiftLeft1Code_progAllowed (hubBuf1Addr w) L.rPrimShlPC
        (fun t h1 h2 => hTgtIn1 t (by dsimp [L] at h1 ⊢; pm_omega) (by dsimp [L] at h2 ⊢; pm_omega)),
      by simp [ProgAllowed, InstrAllowed, regTmp1, regTmp2, not_isProtectedCapReg_sys]⟩
  have hAllow2 : ProgAllowed (fun rg : KiReg r_A => !isProtectedCapReg rg) tgtOK
      (kiClose1Seg2 w j R hr₀ subCodeLen subNumCallers) := by
    simp only [kiClose1Seg2, progAllowed_append_iff]
    have hD0 := hTgtGeD2 _ (le_trans (by dsimp [L]; pm_omega)
      (relocCallDispPC2_stage_bounds (r_A := r_A) j hr₀ L.initPC R.initP).1)
    have hD1 := hTgtGeD2 _ (le_trans (by dsimp [L]; pm_omega)
      (relocCallDispPC2_stage_bounds (r_A := r_A) j hr₀ L.handlePC R.handleP).1)
    have hD2 := hTgtGeD2 _ (le_trans (by dsimp [L]; pm_omega)
      (relocCallDispPC2_stage_bounds (r_A := r_A) j hr₀ L.finPC R.finishP).1)
    dsimp only [L] at hD0 hD1 hD2
    exact ⟨fastShiftRight1Code_progAllowed (hubBuf2Addr w) L.afterD1
        (fun t h1 h2 => hTgtIn2 t (by dsimp [L] at h1 ⊢; pm_omega) (by dsimp [L] at h2 ⊢; pm_omega)),
      by simp [ProgAllowed, InstrAllowed, hD0, hD1, hD2],
      by simp [ProgAllowed, InstrAllowed, regTmp1, regTmp2, not_isProtectedCapReg_sys]⟩
  have hAllow3 : ProgAllowed (fun rg : KiReg r_A => !isProtectedCapReg rg) tgtOK
      (kiClose1Seg3 w slotWords j R hr₀ subCodeLen subEntryOff subQRetOff subNumCallers subMkCode
        n qFuel cnt0 cnt1 qPrimR qSigR qDdhR outLen) := by
    simp only [kiClose1Seg3, progAllowed_append_iff]
    exact ⟨by simpa [ProgAllowed, InstrAllowed] using hTgtRet,
      kiAbortCode_progAllowed w slotWords outLen,
      kiCloseBoot1Code_progAllowed w j _ L.initPC L.bootPC
        (fun kv hkv => by
          simp only [ki1BootPairs, List.mem_cons, List.not_mem_nil, or_false] at hkv
          rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl <;> exact not_isProtectedCapReg_fR _)
        (hTgtGeD2 _ (by dsimp [L]; pm_omega)) (fun t h1 _ => hGe (by dsimp [L]; pm_omega) t h1),
      hSubAllow L.subBasePC L.handleEntryPC L.doneEntryPC (hubPassEntryPC L.afterD0) L.abortPC
        (hTgtGeD2 _ (by dsimp [L]; pm_omega)) (hTgtGeD2 _ (by dsimp [L]; pm_omega)) hTgtMid hTgtAb
        (hGe (by dsimp [L]; pm_omega)),
      kiClose_reloc_allow j hr₀ L.initPC L.rCallPC L.initExitPC L.abortPC _ R.initP
        hTgtGeD2 hTgtRCall hTgtAb (by dsimp [L]; pm_omega) (by dsimp [L]; pm_omega),
      by simpa [ProgAllowed, InstrAllowed] using hTgtGeD2 (L.subBasePC + subEntryOff) (by dsimp [L]; pm_omega),
      kiCloseHandleEntry_progAllowed w slotWords j L.handleEntryPC L.doneDefaultPC L.abortPC
        (hTgtGeD2 _ (by dsimp [L]; pm_omega)) hTgtAb (fun t h1 _ => hGe (by dsimp [L]; pm_omega) t h1),
      kiClose_reloc_allow j hr₀ L.handlePC L.rCallPC L.handleExitPC L.abortPC _ R.handleP
        hTgtGeD2 hTgtRCall hTgtAb (by dsimp [L]; pm_omega) (by dsimp [L]; pm_omega),
      by simpa [ProgAllowed, InstrAllowed, regTmp1, not_isProtectedCapReg_sys] using
           And.intro hTgtAb (hTgtGeD2 (L.subBasePC + subQRetOff) (by dsimp [L]; pm_omega)),
      extractBoolBitCode_progAllowed (sBit j) L.doneEntryPC (by simp [sBit, not_isProtectedCapReg_fR])
        (hTgtGeD2 _ (by dsimp [L]; pm_omega)),
      by simpa [ProgAllowed, InstrAllowed] using hTgtGeD2 L.loadFinPC (by dsimp [L]; pm_omega),
      by simp [ProgAllowed, InstrAllowed, sBit, not_isProtectedCapReg_fR],
      loadBoolForStageCode_progAllowed w j,
      by simp [ProgAllowed, InstrAllowed, regBank, regKiSavePh, not_isProtectedCapReg_sys,
          not_isProtectedCapReg_fR],
      kiClose_reloc_allow j hr₀ L.finPC L.rCallPC L.finExitPC L.abortPC _ R.finishP
        hTgtGeD2 hTgtRCall hTgtAb (by dsimp [L]; pm_omega) (by dsimp [L]; pm_omega),
      by simp [ProgAllowed, InstrAllowed]⟩
  have hMain := threeBlock_isQueryBoundP_fourSum2 primSpec (sessPrimSpec ℓ Pt)
    sigOracleSpec gapDhOracleSpec (r_R := rChain) (r_A := r_A) (w := w)
    (cap0 := qPrimR + cExec) (cap1 := cExec) (cap2 := qSigR) (cap3 := qDdhR)
    (abortPC := L.abortPC) (T := T)
    (seg0 := kiClose1Seg0 w j R hr₀ subCodeLen subNumCallers)
    (seg1 := kiClose1Seg1 w j R hr₀ subCodeLen subNumCallers subMkRets)
    (seg2 := kiClose1Seg2 w j R hr₀ subCodeLen subNumCallers)
    (seg3 := kiClose1Seg3 w slotWords j R hr₀ subCodeLen subEntryOff subQRetOff subNumCallers
      subMkCode n qFuel cnt0 cnt1 qPrimR qSigR qDdhR outLen) hw cls dOut x
  dsimp only at hMain
  simpa only [kiClose1Prog, hd0, hd1, hd2] using
    hMain (by rw [hd0, hd1, hd2]; dsimp [L, ki1Base]; pm_omega) (by rw [hd0, hd1, hd2]; exact hAllow0)
      (by rw [hd0, hd1, hd2]; exact hAllow1) (by rw [hd0, hd1, hd2]; exact hAllow2)
      (by rw [hd0, hd1, hd2]; exact hAllow3)

private theorem kiClose1Prog_ramProgramBits_le {r_A w slotWords : ℕ} (j : Fin 8)
    (G_geom : BankGeom w slotWords) (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (subCodeLen subEntryOff subQRetOff subNumCallers subInstrBitsBound : ℕ)
    (subMkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → KiProg r_A)
    (subMkRets : ℕ → List ℕ) (hRetLen : ∀ b, (subMkRets b).length = subNumCallers)
    (hRetBounds : ∀ b t, t ∈ subMkRets b → b ≤ t ∧ t ≤ b + subCodeLen)
    (hSubLen : ∀ b q h m f, (subMkCode b q h m f).length = subCodeLen)
    (hSubEntry : subEntryOff ≤ subCodeLen) (hSubQRet : subQRetOff ≤ subCodeLen)
    (hSubBits : ∀ basePC qUpPC hDonePC midPrimPC faultPC,
      basePC + subCodeLen + 10 < immCapC → qUpPC < immCapC → hDonePC < immCapC →
      midPrimPC < immCapC → faultPC < immCapC →
      ((subMkCode basePC qUpPC hDonePC midPrimPC faultPC).map ramInstrBits).sum ≤ subInstrBitsBound)
    {n qFuel cnt0 cnt1 qPrimR qSigR qDdhR cExec outLen : ℕ}
    (hn : n < immCapC) (hQF : qFuel < immCapC) (hC0 : cnt0 < immCapC) (hC1 : cnt1 < immCapC)
    (hQP : qPrimR < immCapC) (hQS : qSigR < immCapC) (hQD : qDdhR < immCapC)
    (_hCE : cExec < immCapC) (hOut : outLen ≤ 8) (hSubCLen : subNumCallers < 2 ^ 64)
    (hEndSmall : 8 + queryDispatchLen .fourSum2 + (448 + 2 * subNumCallers) + 94 +
      queryDispatchLen .fourSum2 + 83 + queryDispatchLen .fourSum2 + 34 + subCodeLen +
      stageUnitLen2 r_A j hr₀ R.initP + 55 + stageUnitLen2 r_A j hr₀ R.handleP + 16 +
      stageUnitLen2 r_A j hr₀ R.finishP + 20 < immCapC) :
    ramProgramBits (kiClose1Prog (r_A := r_A) w slotWords j R hr₀ subCodeLen subEntryOff
      subQRetOff subNumCallers subMkCode subMkRets n qFuel cnt0 cnt1 qPrimR qSigR qDdhR cExec outLen)
      + outLen ≤
      natFieldBits r_A + subInstrBitsBound + relocTransducer1BitsTight R +
        1000 * subNumCallers + 430000 := by
  set L : KiClose1Layout r_A w j R hr₀ subCodeLen subNumCallers := {}
  have hw192 := G_geom.hw_hi
  obtain ⟨_, hBankLt, _, hBuf1Lt, hBuf2Lt, _, _, _⟩ := ki_geom_immCapC G_geom j
  have hEnd : L.finExitPC + 20 < immCapC := by dsimp only [L, ki1Base]; pm_omega
  have hLt : ∀ x, x ≤ L.finExitPC + 20 → x < immCapC := fun _ hx => by pm_omega
  have hL_abort : L.abortPC < immCapC := hLt _ (by dsimp [L]; pm_omega)
  have hGlue : ∀ (q : KiProg r_A), ProgSmallC q → (q.map ramInstrBits).sum ≤ 500 * q.length :=
    fun _ h => ramInstrBits_sum_le_of_progSmallC h
  have hDisp : ∀ dPC, dPC + 30 < immCapC →
      ((queryDispatchCode (r_R := rChain) (r_A := r_A) w (2 ^ w - 1) .fourSum2 regALen regOutLen
        L.abortPC dPC).map ramInstrBits).sum ≤ 500 * 27 := fun dPC hd => by
    simpa [queryDispatchCode_length, queryDispatchLen] using hGlue _
      (queryDispatchCode_progSmallC (r_R := rChain) (r_A := r_A) (w := w) (n_q := 2 ^ w - 1)
        .fourSum2 regALen regOutLen L.abortPC dPC hw192 (regSmall_sys _) (regSmall_sys _) hL_abort hd)
  have hS1B : ((kiClose1Seg1 (r_A := r_A) w j R hr₀ subCodeLen subNumCallers subMkRets).map ramInstrBits).sum ≤
      500 * (448 + 2 * subNumCallers + 48) := by
    have hS1P : ProgSmallC (kiClose1Seg1 (r_A := r_A) w j R hr₀ subCodeLen subNumCallers subMkRets) := by
      simp only [kiClose1Seg1, progSmallC_append_iff]
      exact ⟨primHubTailCode_progSmallC hrChain (hubBuf1Addr w) (hubBuf2Addr w) L.dPC₀ L.afterD0
          (subMkRets L.subBasePC) L.abortPC hBuf1Lt hBuf2Lt
          (hLt _ (by dsimp [L, ki1Base]; pm_omega)) (hLt _ (by dsimp [L, ki1Base]; pm_omega)) hL_abort
          (by rw [hRetLen]; exact hSubCLen)
          (fun t ht => lt_of_le_of_lt (hRetBounds L.subBasePC t ht).2 (hLt _ (by dsimp [L]; pm_omega))),
        ki1RouterCode_progSmallC hL_abort (hLt _ (by dsimp [L, ki1Base]; pm_omega))
          (hLt _ (by dsimp [L, ki1Base]; pm_omega)),
        fastShiftLeft1Code_progSmallC hBuf1Lt (hLt _ (by dsimp [L, ki1Base]; pm_omega)),
        by simp [ProgSmallC, InstrSmallC, regSmall_sys, hBuf1Lt, hBuf2Lt]⟩
    simpa [kiClose1Seg1_length j R hr₀ subCodeLen subNumCallers subMkRets hRetLen] using hGlue _ hS1P
  have hS2B : ((kiClose1Seg2 (r_A := r_A) w j R hr₀ subCodeLen subNumCallers).map ramInstrBits).sum ≤ 500 * 32 := by
    have hD0 := lt_of_le_of_lt (relocCallDispPC2_stage_bounds (r_A := r_A) j hr₀ L.initPC R.initP).2
      (hLt _ (by dsimp [L]; pm_omega))
    have hD1 := lt_of_le_of_lt (relocCallDispPC2_stage_bounds (r_A := r_A) j hr₀ L.handlePC R.handleP).2
      (hLt _ (by dsimp [L]; pm_omega))
    have hD2 := lt_of_le_of_lt (relocCallDispPC2_stage_bounds (r_A := r_A) j hr₀ L.finPC R.finishP).2
      (hLt _ (by dsimp [L]; pm_omega))
    dsimp only [L] at hD0 hD1 hD2
    have hS2P : ProgSmallC (kiClose1Seg2 (r_A := r_A) w j R hr₀ subCodeLen subNumCallers) := by
      simp only [kiClose1Seg2, progSmallC_append_iff]
      exact ⟨fastShiftRight1Code_progSmallC hBuf2Lt (hLt _ (by dsimp [L, ki1Base]; pm_omega)),
        by simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_fR_chain, regKiSavePh, hD0, hD1, hD2],
        by simp [ProgSmallC, InstrSmallC, regSmall_sys]⟩
    simpa [kiClose1Seg2_length] using hGlue _ hS2P
  have hSum3 : ((kiClose1Seg3 w slotWords j R hr₀ subCodeLen subEntryOff subQRetOff subNumCallers
      subMkCode n qFuel cnt0 cnt1 qPrimR qSigR qDdhR outLen).map ramInstrBits).sum ≤
      500 * 103 + subInstrBitsBound + relocPhaseBitsTight R.initP +
        relocPhaseBitsTight R.handleP + relocPhaseBitsTight R.finishP := by
    have hSubB := hSubBits L.subBasePC L.handleEntryPC L.doneEntryPC (hubPassEntryPC L.afterD0) L.abortPC
      (hLt _ (by dsimp [L]; pm_omega)) (hLt _ (by dsimp [L]; pm_omega)) (hLt _ (by dsimp [L]; pm_omega))
      (hLt _ (by unfold hubPassEntryPC; dsimp [L, ki1Base]; pm_omega)) hL_abort
    have hR0 := kiClose_reloc_bits (r_A := r_A) (hr₀ := hr₀) G_geom j L.initPC L.rCallPC L.initExitPC L.abortPC R.initP
      (hLt _ (by dsimp [L]; pm_omega)) (hLt _ (by dsimp [L, ki1Base]; pm_omega)) (hLt _ (by dsimp [L]; pm_omega)) hL_abort
    have hR1 := kiClose_reloc_bits (r_A := r_A) (hr₀ := hr₀) G_geom j L.handlePC L.rCallPC L.handleExitPC L.abortPC R.handleP
      (hLt _ (by dsimp [L]; pm_omega)) (hLt _ (by dsimp [L, ki1Base]; pm_omega)) (hLt _ (by dsimp [L]; pm_omega)) hL_abort
    have hR2 := kiClose_reloc_bits (r_A := r_A) (hr₀ := hr₀) G_geom j L.finPC L.rCallPC L.finExitPC L.abortPC R.finishP
      (hLt _ (by dsimp [L]; pm_omega)) (hLt _ (by dsimp [L, ki1Base]; pm_omega)) (hLt _ (by dsimp [L]; pm_omega)) hL_abort
    have hb0 := hGlue [.jump L.phaseRetPC] (by simp [ProgSmallC, InstrSmallC, hLt L.phaseRetPC (by dsimp [L, ki1Base]; pm_omega)])
    have hb1 := hGlue _ (kiAbortCode_progSmallC (r_A := r_A) (outLen := outLen) G_geom (kiClose_immCapC_lt_small hOut))
    have hb2 := hGlue _ (kiCloseBoot1Code_progSmallC (initPC := L.initPC) (bootPC := L.bootPC) G_geom j
      (ki1BootPairs qFuel cnt0 cnt1 qPrimR qSigR qDdhR)
      (fun kv hkv => by
        simp only [ki1BootPairs, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨regSmall_fR_chain _, hQF⟩
        · exact ⟨regSmall_fR_chain _, hC0⟩
        · exact ⟨regSmall_fR_chain _, hC1⟩
        · exact ⟨regSmall_fR_chain _, hQP⟩
        · exact ⟨regSmall_fR_chain _, hQS⟩
        · exact ⟨regSmall_fR_chain _, hQD⟩)
      (hLt _ (by dsimp [L]; pm_omega)) (hLt _ (by dsimp [L, ki1BootPairs]; pm_omega)))
    have hb5 := hGlue [.jump (L.subBasePC + subEntryOff)]
      (by simp [ProgSmallC, InstrSmallC, hLt (L.subBasePC + subEntryOff) (by dsimp [L]; pm_omega)])
    have hbHE := kiCloseHandleEntry_bits (r_A := r_A) j G_geom L.handleEntryPC L.doneDefaultPC L.abortPC
      (hLt _ (by dsimp [L]; pm_omega)) hL_abort (hLt _ (by dsimp [L]; pm_omega))
    have hb11 := hGlue [.const regTmp1 n, .branch (.lt regTmp1 regALen) L.abortPC, .jump (L.subBasePC + subQRetOff)]
      (by simp [ProgSmallC, InstrSmallC, regSmall_sys, hn, hL_abort, hLt (L.subBasePC + subQRetOff) (by dsimp [L]; pm_omega)])
    have hb12 := hGlue _ (extractBoolBitCode_progSmallC (sBit j) L.doneEntryPC (regSmall_fR_chain _)
      (hLt _ (by dsimp [L]; pm_omega)))
    have hb13 := hGlue [.jump L.loadFinPC] (by simp [ProgSmallC, InstrSmallC, hLt L.loadFinPC (by dsimp [L]; pm_omega)])
    have hb14 := hGlue [.const (sBit j) 0]
      (by simp [ProgSmallC, InstrSmallC, sBit, regSmall_fR_chain, kiClose_immCapC_lt_small (by decide : 0 ≤ 8)])
    have hb15 := hGlue _ (loadBoolForStageCode_progSmallC j G_geom)
    have hb16 := hGlue [.const regBank (stageBank w j), .const regKiSavePh 2]
      (by simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_fR_chain, regKiSavePh, hBankLt,
          kiClose_immCapC_lt_small (by decide : 2 ≤ 8)])
    have hb18 := hGlue [.halt regAPtr regALen] (by simp [ProgSmallC, InstrSmallC, regSmall_sys])
    simp only [kiAbortCode_length, kiCloseBoot1Code_length, ki1BootPairs_length, extractBoolBitCode_length,
      loadBoolForStageCode_length, List.length_cons, List.length_nil] at hb0 hb1 hb2 hb5 hb11 hb12 hb13 hb14 hb15 hb16 hb18
    dsimp only [L] at hSubB hR0 hR1 hR2 hb0 hb1 hb2 hb5 hbHE hb11 hb12 hb13 hb14 hb15 hb16 hb18
    unfold kiClose1Seg3; simp only [List.map_append, List.sum_append]
    linarith only [hSubB, hR0, hR1, hR2, hb0, hb1, hb2, hb5, hbHE, hb11, hb12, hb13, hb14, hb15, hb16, hb18]
  have hSumAll : ((kiClose1Prog w slotWords j R hr₀ subCodeLen subEntryOff subQRetOff subNumCallers
      subMkCode subMkRets n qFuel cnt0 cnt1 qPrimR qSigR qDdhR cExec outLen).map ramInstrBits).sum ≤
      500 * (617 + 2 * subNumCallers) + 500 * 103 + subInstrBitsBound +
        relocPhaseBitsTight R.initP + relocPhaseBitsTight R.handleP + relocPhaseBitsTight R.finishP := by
    have hB0 : ((constBootHeader (r_R := rChain) (r_A := r_A) w (qPrimR + cExec) cExec qSigR qDdhR).map ramInstrBits).sum ≤ 500 * 6 := by
      simpa [constBootHeader_length] using hGlue _ (constBootHeader_progSmallC (r_R := rChain) (r_A := r_A) hw192)
    have hS0B : ((kiClose1Seg0 (r_A := r_A) w j R hr₀ subCodeLen subNumCallers).map ramInstrBits).sum ≤ 500 * 2 := by
      have hBt := hLt L.bootPC (by dsimp [L]; pm_omega); dsimp only [L] at hBt
      simpa [kiClose1Seg0] using hGlue (kiClose1Seg0 (r_A := r_A) w j R hr₀ subCodeLen subNumCallers)
        (by simp [kiClose1Seg0, ProgSmallC, InstrSmallC, regSmall_sys, show w < immCapC by unfold immCapC; pm_omega, hBt])
    have hD0B := hDisp L.dPC₀ (hLt _ (by dsimp [L, ki1Base]; pm_omega))
    have hD1B := hDisp L.dPC₁ (hLt _ (by dsimp [L, ki1Base]; pm_omega))
    have hD2B := hDisp L.dPC₂ (hLt _ (by dsimp [L, ki1Base]; pm_omega))
    dsimp only [L] at hD0B hD1B hD2B
    unfold kiClose1Prog; simp only [List.map_append, List.sum_append]
    linarith only [hB0, hS0B, hD0B, hS1B, hD1B, hS2B, hD2B, hSum3]
  have hPLenLt : (kiClose1Prog (r_A := r_A) w slotWords j R hr₀ subCodeLen subEntryOff subQRetOff
      subNumCallers subMkCode subMkRets n qFuel cnt0 cnt1 qPrimR qSigR qDdhR cExec outLen).length < 2 ^ 195 := by
    have hEq : (kiClose1Prog (r_A := r_A) w slotWords j R hr₀ subCodeLen subEntryOff subQRetOff
        subNumCallers subMkCode subMkRets n qFuel cnt0 cnt1 qPrimR qSigR qDdhR cExec outLen).length = L.finExitPC + 1 := by
      simp only [kiClose1Prog, kiClose1Seg0, kiClose1Seg3, List.length_append, constBootHeader_length,
        kiClose1Seg1_length j R hr₀ subCodeLen subNumCallers subMkRets hRetLen, kiClose1Seg2_length,
        queryDispatchCode_length, kiAbortCode_length, kiCloseBoot1Code_length, ki1BootPairs, hSubLen,
        relocCallUnit2_regBank_length j hr₀, kiCloseHandleEntry_length,
        extractBoolBitCode_length, loadBoolForStageCode_length, List.length_cons, List.length_nil]
      dsimp [L, ki1Base]; pm_omega
    rw [hEq]; have hE := hLt (L.finExitPC + 1) (by pm_omega); unfold immCapC at hE; pm_omega
  have hLenB := le_trans (natFieldBits_le_of_lt_pow (k := 195) hPLenLt) (by decide : 2 * 195 + 2 ≤ 392)
  have hRegB := natFieldBits_linkRegs_rChain_le r_A
  unfold ramProgramBits relocTransducer1BitsTight; clear * - hRegB hLenB hSumAll hOut; pm_omega

private theorem kiClose1Prog_segments {r_A w slotWords : ℕ} (j : Fin 8) (R : OracleRAMTransducer)
    (hr₀ : R.r ≤ 256) (subCodeLen subEntryOff subQRetOff subNumCallers : ℕ)
    (subMkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → KiProg r_A)
    (subMkRets : ℕ → List ℕ) (hRetLen : ∀ b, (subMkRets b).length = subNumCallers)
    (hSubLen : ∀ b q h m f, (subMkCode b q h m f).length = subCodeLen)
    (n qFuel cnt0 cnt1 qPrimR qSigR qDdhR cExec outLen : ℕ) :
    let L : KiClose1Layout r_A w j R hr₀ subCodeLen subNumCallers := {}
    let p := kiClose1Prog w slotWords j R hr₀ subCodeLen subEntryOff subQRetOff subNumCallers
      subMkCode subMkRets n qFuel cnt0 cnt1 qPrimR qSigR qDdhR cExec outLen
    ProgAt p 0 (constBootHeader w (qPrimR + cExec) cExec qSigR qDdhR) ∧
    ProgAt p 6 [.const regW w, .jump L.bootPC] ∧
    ProgAt p L.dPC₀ (queryDispatchCode w (2 ^ w - 1) .fourSum2 regALen regOutLen L.abortPC L.dPC₀) ∧
    ProgAt p L.afterD0 (primHubTailCode hrChain (hubBuf1Addr w) (hubBuf2Addr w) L.dPC₀ L.afterD0 (subMkRets L.subBasePC) L.abortPC) ∧
    ProgAt p L.rCallPC (ki1RouterCode L.abortPC L.rChalPrepPC L.rCallPC) ∧
    ProgAt p L.rPrimShlPC (fastShiftLeft1Code (hubBuf1Addr w) L.rPrimShlPC) ∧
    ProgAt p (L.rPrimShlPC + 32) [.const regTmp1 (hubBuf1Addr w), .const regTmp2 (hubBuf2Addr w)] ∧
    ProgAt p L.dPC₁ (queryDispatchCode w (2 ^ w - 1) .fourSum2 regALen regOutLen L.abortPC L.dPC₁) ∧
    ProgAt p L.afterD1 (fastShiftRight1Code (hubBuf2Addr w) L.afterD1) ∧
    ProgAt p L.phaseRetPC
      [.branch (.eq regKiSavePh regZero) (relocCallDispPC2 L.initPC R.initP),
       .branch (.eq regKiSavePh regOne) (relocCallDispPC2 L.handlePC R.handleP),
       .jump (relocCallDispPC2 L.finPC R.finishP)] ∧
    ProgAt p L.rChalPrepPC [.copy regTmp1 regAPtr, .copy regTmp2 regAOut] ∧
    ProgAt p L.dPC₂ (queryDispatchCode w (2 ^ w - 1) .fourSum2 regALen regOutLen L.abortPC L.dPC₂) ∧
    ProgAt p L.afterD2 [.jump L.phaseRetPC] ∧
    ProgAt p L.abortPC (kiAbortCode w slotWords outLen) ∧
    ProgAt p L.bootPC (kiCloseBoot1Code w j (ki1BootPairs qFuel cnt0 cnt1 qPrimR qSigR qDdhR) L.initPC L.bootPC) ∧
    ProgAt p L.subBasePC (subMkCode L.subBasePC L.handleEntryPC L.doneEntryPC (hubPassEntryPC L.afterD0) L.abortPC) ∧
    ProgAt p L.initPC (relocCallUnit2 (embStage j hr₀) regBank (stageBank w j) (bankSz w) L.initPC L.rCallPC L.initExitPC L.abortPC R.initP) ∧
    ProgAt p L.initExitPC [.jump (L.subBasePC + subEntryOff)] ∧
    ProgAt p L.handleEntryPC (kiCloseHandleEntry w slotWords j L.handleEntryPC L.doneDefaultPC L.abortPC) ∧
    ProgAt p L.handlePC (relocCallUnit2 (embStage j hr₀) regBank (stageBank w j) (bankSz w) L.handlePC L.rCallPC L.handleExitPC L.abortPC R.handleP) ∧
    ProgAt p L.handleExitPC [.const regTmp1 n, .branch (.lt regTmp1 regALen) L.abortPC, .jump (L.subBasePC + subQRetOff)] ∧
    ProgAt p L.doneEntryPC (extractBoolBitCode (sBit j) L.doneEntryPC) ∧
    ProgAt p (L.doneEntryPC + 5) [.jump L.loadFinPC] ∧
    ProgAt p L.doneDefaultPC [.const (sBit j) 0] ∧
    ProgAt p L.loadFinPC (loadBoolForStageCode w j) ∧
    ProgAt p (L.loadFinPC + 4) [.const regBank (stageBank w j), .const regKiSavePh 2] ∧
    ProgAt p L.finPC (relocCallUnit2 (embStage j hr₀) regBank (stageBank w j) (bankSz w) L.finPC L.rCallPC L.finExitPC L.abortPC R.finishP) ∧
    ProgAt p L.finExitPC [.halt regAPtr regALen] := by
  intro L p
  have hAll : ProgAt p 0 p := Computational.Proofs.WordRAM.Link.NativeRelocCap.ProgAt.of_eq p
  have hS1L := kiClose1Seg1_length (r_A := r_A) (w := w) j R hr₀ subCodeLen subNumCallers subMkRets hRetLen
  have hS2L := kiClose1Seg2_length (r_A := r_A) (w := w) j R hr₀ subCodeLen subNumCallers
  dsimp only [p, kiClose1Prog] at hAll
  obtain ⟨h0a, hSeg3⟩ := hAll.split_append; obtain ⟨h0b, hD2⟩ := h0a.split_append
  obtain ⟨h0c, hSeg2⟩ := h0b.split_append; obtain ⟨h0d, hD1⟩ := h0c.split_append
  obtain ⟨h0e, hSeg1⟩ := h0d.split_append; obtain ⟨h0f, hD0⟩ := h0e.split_append
  obtain ⟨hBoot, hSeg0⟩ := h0f.split_append
  simp only [List.length_append, constBootHeader_length, kiClose1Seg0, hS1L, hS2L,
    queryDispatchCode_length, List.length_cons, List.length_nil, Nat.zero_add] at hSeg0 hD0 hSeg1 hD1 hSeg2 hD2 hSeg3
  rw [show 6 + 2 + queryDispatchLen .fourSum2 + (448 + 2 * subNumCallers + 48) = L.dPC₁ by dsimp [L]; pm_omega] at hD1
  have hSeg2' : ProgAt p L.afterD1 (kiClose1Seg2 w j R hr₀ subCodeLen subNumCallers) := by
    rwa [show 6 + 2 + queryDispatchLen .fourSum2 + (448 + 2 * subNumCallers + 48) + queryDispatchLen .fourSum2 = L.afterD1 by dsimp [L]; pm_omega] at hSeg2
  rw [show 6 + 2 + queryDispatchLen .fourSum2 + (448 + 2 * subNumCallers + 48) + queryDispatchLen .fourSum2 + 32 = L.dPC₂ by dsimp [L]; pm_omega] at hD2
  have hSeg3' : ProgAt p L.afterD2 (kiClose1Seg3 w slotWords j R hr₀ subCodeLen subEntryOff subQRetOff
      subNumCallers subMkCode n qFuel cnt0 cnt1 qPrimR qSigR qDdhR outLen) := by
    rwa [show 6 + 2 + queryDispatchLen .fourSum2 + (448 + 2 * subNumCallers + 48) + queryDispatchLen .fourSum2 + 32 + queryDispatchLen .fourSum2 = L.afterD2 by dsimp [L, ki1Base]; pm_omega] at hSeg3
  obtain ⟨hHub, r1a⟩ := progAt_step (b := L.rCallPC) hSeg1 (by simp only [primHubTailCode_length, hRetLen]; rfl)
  obtain ⟨hRtr, r1b⟩ := progAt_step (b := L.rPrimShlPC) r1a (by simp only [ki1RouterCode_length]; rfl)
  obtain ⟨hShl, hPrep1⟩ := progAt_step (b := L.rPrimShlPC + 32) r1b (by simp only [fastShiftLeft1Code_length])
  obtain ⟨hShr, r2a⟩ := progAt_step (b := L.phaseRetPC) hSeg2' (by simp only [fastShiftRight1Code_length]; rfl)
  obtain ⟨hPhRet, hChalPrep⟩ := progAt_step (b := L.rChalPrepPC) r2a (by simp only [List.length_cons, List.length_nil]; rfl)
  obtain ⟨hJmpRet, r3a⟩ := progAt_step (b := L.abortPC) hSeg3' (by simp only [List.length_cons, List.length_nil]; rfl)
  obtain ⟨hAb, r3b⟩ := progAt_step (b := L.bootPC) r3a (by simp only [kiAbortCode_length]; rfl)
  obtain ⟨hKiBoot, r3c⟩ := progAt_step (b := L.subBasePC) r3b (by simp only [kiCloseBoot1Code_length, ki1BootPairs, List.length_cons, List.length_nil]; rfl)
  obtain ⟨hSub, r3d⟩ := progAt_step (b := L.initPC) r3c (by rw [hSubLen])
  obtain ⟨hInitU, r3e⟩ := progAt_step (b := L.initExitPC) r3d (by rw [relocCallUnit2_regBank_length j hr₀])
  obtain ⟨hInitEx, r3f⟩ := progAt_step (b := L.handleEntryPC) r3e (by simp only [List.length_cons, List.length_nil]; rfl)
  obtain ⟨hHEnt, r3g⟩ := progAt_step (b := L.handlePC) r3f (by rw [kiCloseHandleEntry_length])
  obtain ⟨hHandU, r3h⟩ := progAt_step (b := L.handleExitPC) r3g (by rw [relocCallUnit2_regBank_length j hr₀])
  obtain ⟨hHEx, r3i⟩ := progAt_step (b := L.doneEntryPC) r3h (by simp only [List.length_cons, List.length_nil]; rfl)
  obtain ⟨hDE1, r3j⟩ := progAt_step (b := L.doneEntryPC + 5) r3i (by rw [extractBoolBitCode_length])
  obtain ⟨hDE2, r3k⟩ := progAt_step (b := L.doneDefaultPC) r3j (by simp only [List.length_cons, List.length_nil]; rfl)
  obtain ⟨hDoneDef, r3l⟩ := progAt_step (b := L.loadFinPC) r3k (by simp only [List.length_cons, List.length_nil]; rfl)
  obtain ⟨hLF1, r3m⟩ := progAt_step (b := L.loadFinPC + 4) r3l (by rw [loadBoolForStageCode_length])
  obtain ⟨hLF2, r3n⟩ := progAt_step (b := L.finPC) r3m (by simp only [List.length_cons, List.length_nil]; rfl)
  obtain ⟨hFinU, hFinExit⟩ := progAt_step (b := L.finExitPC) r3n (by rw [relocCallUnit2_regBank_length j hr₀])
  exact ⟨hBoot, hSeg0, hD0, hHub, hRtr, hShl, hPrep1, hD1, hShr, hPhRet, hChalPrep, hD2,
    hJmpRet, hAb, hKiBoot, hSub, hInitU, hInitEx, hHEnt, hHandU, hHEx, hDE1, hDE2, hDoneDef,
    hLF1, hLF2, hFinU, hFinExit⟩

end ProgramLayout

/-! ## §2. Capped Semantic Model `mprimEval1Abort` & Honest-Oracle Equivalence -/

section SemanticAbortModel

private def ki1SrcCls : Ki1SrcSpec.Domain → Fin 4
  | .inl _ => 0
  | .inr (.inl _) => 2
  | .inr (.inr _) => 3

private def isKi1SrcCls (cls : Fin 4) : (unifSpec + specAnsAt Ki1SrcSpec ki1SrcBud).Domain → Bool
  | .inl _ => false
  | .inr q => decide (ki1SrcCls q = cls)

private def ki1SimSrc (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (q : Ki1SrcSpec.Domain) :
    Ki1Comp ℓ Pt { a : Ki1SrcSpec.Range q // ShortAnsAt Ki1SrcSpec ki1SrcBud q a } :=
  match q with
  | .inl pq =>
      (fun a : { a : primSpec.Range pq // ShortAnsAt (Ki1OutSpec ℓ Pt) (ki1OutBud ℓ) (.inl (.inl pq)) a } =>
        ⟨a.1, (shortAnsAt_sum_inl_iff primAnsBudget sigAndDdhAnsBudget pq a.1).2
          ((shortAnsAt_sum_inl_iff primAnsBudget (sessPrimAnsBudget ℓ) pq a.1).1
            ((shortAnsAt_sum_inl_iff (mprimAnsBudget ℓ) sigAndDdhAnsBudget (.inl pq) a.1).1 a.2))⟩) <$>
      (liftM (OracleSpec.query (spec := unifSpec + specAnsAt (Ki1OutSpec ℓ Pt) (ki1OutBud ℓ))
        (.inr (.inl (.inl pq)))) : OracleComp _ _)
  | .inr cq =>
      (fun a : { a : sigAndDdhSpec.Range cq // ShortAnsAt (Ki1OutSpec ℓ Pt) (ki1OutBud ℓ) (.inr cq) a } =>
        ⟨a.1, (shortAnsAt_sum_inr_iff primAnsBudget sigAndDdhAnsBudget cq a.1).2
          ((shortAnsAt_sum_inr_iff (mprimAnsBudget ℓ) sigAndDdhAnsBudget cq a.1).1 a.2)⟩) <$>
      (liftM (OracleSpec.query (spec := unifSpec + specAnsAt (Ki1OutSpec ℓ Pt) (ki1OutBud ℓ))
        (.inr (.inr cq))) : OracleComp _ _)

private theorem ki1SimSrc_qb4 (ℓ : ℕ) (Pt : Type) [BitCodec Pt] {β : Type} (q : Ki1SrcSpec.Domain)
    (K : { a : Ki1SrcSpec.Range q // ShortAnsAt Ki1SrcSpec ki1SrcBud q a } → Ki1Comp ℓ Pt β)
    (caps : Fin 4 → ℕ) (hPos : 0 < caps (ki1SrcCls q))
    (hK : ∀ a cls, IsQueryBoundP (K a) (fun t => liftPred (clsPredFourSum2 cls) t = true)
      (Function.update caps (ki1SrcCls q) (caps (ki1SrcCls q) - 1) cls)) :
    ∀ cls : Fin 4, IsQueryBoundP (ki1SimSrc ℓ Pt q >>= K)
      (fun t => liftPred (clsPredFourSum2 cls) t = true) (caps cls) := by
  intro cls
  let S_out := unifSpec + specAnsAt (Ki1OutSpec ℓ Pt) (ki1OutBud ℓ)
  have hStep : ∀ (t : Fin 4) {qOut : (Ki1OutSpec ℓ Pt).Domain}
      {K' : (specAnsAt (Ki1OutSpec ℓ Pt) (ki1OutBud ℓ)).Range qOut → OracleComp S_out β},
      0 < caps t → (∀ cls', cls' ≠ t → clsPredFourSum2 cls' qOut = false) →
      (∀ a cls', IsQueryBoundP (K' a) (fun u => liftPred (clsPredFourSum2 cls') u = true)
        (Function.update caps t (caps t - 1) cls')) →
      IsQueryBoundP ((liftM (OracleSpec.query (spec := S_out) (.inr qOut)) : OracleComp S_out _) >>= K')
        (fun u => liftPred (clsPredFourSum2 cls) u = true) (caps cls) := by
    intro t qOut K' hP hNe hK'; rw [isQueryBoundP_query_bind_iff]
    by_cases hC : cls = t
    · subst hC; refine ⟨Or.inr hP, fun _ => isQueryBoundP_mono_nat (hK' _ _) ?_⟩
      simp only [Function.update_self]; split <;> pm_omega
    · have hF : liftPred (clsPredFourSum2 cls) (.inr qOut) = false := hNe cls hC
      exact ⟨Or.inl (by simp [hF]), fun _ => by simpa [hF, Function.update_of_ne hC] using hK' _ cls⟩
  rcases q with pq | (sq | dq) <;>
    (dsimp only [ki1SimSrc, ki1SrcCls] at hPos hK ⊢
     rw [map_eq_bind_pure_comp, bind_assoc]; simp only [Function.comp_apply, pure_bind])
  · exact hStep 0 hPos (fun c h => by fin_cases c <;> first | exact absurd rfl h | rfl) (fun _ => hK _)
  · exact hStep 2 hPos (fun c h => by fin_cases c <;> first | exact absurd rfl h | rfl) (fun _ => hK _)
  · exact hStep 3 hPos (fun c h => by fin_cases c <;> first | exact absurd rfl h | rfl) (fun _ => hK _)

private def ki1AbortFinish (ℓ : ℕ) (Pt : Type) [BitCodec Pt] {Out : Type} [BitCodec Out]
    (dOut : Out) (R : OracleRAMTransducer) (w : ℕ) (b : Bool) (st : Ki1State R.r) :
    Ki1Comp ℓ Pt (Option Out) :=
  evalPhaseAbort ki1SrcCls (ki1SimSrc ℓ Pt) (pure none)
    (fun res _ => match res with
      | some (outBits, _) => pure (some (decodeOrDefault dOut outBits)) | none => pure none)
    (simulateQ (restrictAnsAt (spec := Ki1SrcSpec) ki1SrcBud)
      (ramRunPhase (spec := Ki1SrcSpec) w RAMMacros.none R.finishP R.tFin st.2.2.2 [b]))
    st.2.2.1

private def ki1AbortStepGame (ℓ : ℕ) (Pt : Type) [BitCodec Pt] {S : Setup} {Out : Type} [BitCodec Out]
    (dOut : Out) (R : OracleRAMTransducer) (w n : ℕ) (kq : KeyIndQuery S)
    (_cont : (keyIndSpec S).Range kq → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool)
    (st : Ki1State R.r)
    (K_after : { a : (keyIndSpec S).Range kq // ShortAnsAt (keyIndSpec S) (fun _ => n) kq a } →
      Ki1State R.r → Ki1Comp ℓ Pt (Option Out)) :
    Ki1Comp ℓ Pt (Option Out) :=
  match st.1 with
  | 0 => ki1AbortFinish ℓ Pt dOut R w false st
  | fuel' + 1 =>
      let k := keyIndQueryKind kq
      if st.2.1 k = 0 then pure none
      else evalPhaseAbort ki1SrcCls (ki1SimSrc ℓ Pt) (pure none)
        (fun res rCaps' => match res with
          | none => pure none
          | some (outBits, c_end) =>
              if hLen : outBits.length ≤ n then
                if hEnc : outBits = BitCodec.encode ((keyIndGame S).decR kq outBits) then
                  K_after ⟨(keyIndGame S).decR kq outBits, shortAnsAt_keyInd_of_enc hLen hEnc⟩
                    (fuel', Function.update st.2.1 k (st.2.1 k - 1), rCaps', ⟨c_end.data, c_end.touched⟩)
                else pure none
              else pure none)
        (simulateQ (restrictAnsAt (spec := Ki1SrcSpec) ki1SrcBud)
          (ramRunPhase (spec := Ki1SrcSpec) w RAMMacros.none R.handleP
            (stepFuel w R.tStep R.tStepK (keyIndGame S) kq) st.2.2.2 (BitCodec.encode kq)))
        st.2.2.1

private def mprimEval1Abort (ℓ : ℕ) (Pt : Type) [BitCodec Pt] {S : Setup} {In Out : Type}
    [BitCodec In] [BitCodec Out] (dOut : Out) (R : OracleRAMTransducer) (w n qFuel : ℕ)
    (counts : Fin 2 → ℕ) (rCaps₀ : Fin 4 → ℕ)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool) (x : In) :
    Ki1Comp ℓ Pt (Option Out) :=
  evalPhaseAbort ki1SrcCls (ki1SimSrc ℓ Pt) (pure none)
    (fun res rCaps₁ => match res with
      | none => pure none
      | some (_, c_init) =>
          kiFold (kiPrimEnv_sigDdh ℓ Pt).simMPrim (ki1AbortStepGame ℓ Pt dOut R w n)
            (ki1AbortFinish ℓ Pt dOut R w) oa (qFuel, counts, rCaps₁, ⟨c_init.data, c_init.touched⟩))
    (simulateQ (restrictAnsAt (spec := Ki1SrcSpec) ki1SrcBud)
      (ramRunPhase (spec := Ki1SrcSpec) w RAMMacros.none R.initP R.tInit
        (RAMSnapshot.empty R.r) (BitCodec.encode x)))
    rCaps₀

private theorem isQueryBoundP_mprimEval1Abort (ℓ : ℕ) (Pt : Type) [BitCodec Pt] {S : Setup}
    {In Out : Type} [BitCodec In] [BitCodec Out] (dOut : Out) (R : OracleRAMTransducer)
    (w n qFuel cExec : ℕ) (counts : Fin 2 → ℕ) (qPrimR qSigR qDdhR : ℕ)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool) (x : In)
    (hSubQB : IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n))) oa) (fun q => q matches .inr (.inl _)) cExec) :
    ∀ cls : Fin 4, IsQueryBoundP
      (mprimEval1Abort ℓ Pt dOut R w n qFuel counts ![qPrimR, 0, qSigR, qDdhR] oa x)
      (fun t => liftPred (clsPredFourSum2 cls) t = true)
      ((![qPrimR + cExec, cExec, qSigR, qDdhR] : Fin 4 → ℕ) cls) := by
  have hFin : ∀ b (st : Ki1State R.r) cE cls,
      IsQueryBoundP (ki1AbortFinish ℓ Pt dOut R w b st)
        (fun t => liftPred (clsPredFourSum2 cls) t = true)
        (st.2.2.1 cls + (![cE, cE, 0, 0] : Fin 4 → ℕ) cls) := fun _ st cE cls =>
    isQueryBoundP_evalPhaseAbort ki1SrcCls (ki1SimSrc ℓ Pt) (ki1SimSrc_qb4 ℓ Pt) (pure none) _
      (![cE, cE, 0, 0] : Fin 4 → ℕ) (fun _ => isQueryBoundP_pure _ _ _) _ st.2.2.1
      (fun res _ _ _ => by cases res <;> exact isQueryBoundP_pure _ _ _) cls
  have hFoldQB := isQueryBoundP_kiFold_gen (S := S) (n := n) (kiPrimEnv_sigDdh ℓ Pt).simMPrim
    clsPredFourSum2 (fun st : Ki1State R.r => st.2.2.1) (ki1AbortStepGame ℓ Pt dOut R w n)
    (ki1AbortFinish ℓ Pt dOut R w) (isQueryBoundP_kiPrimEnv_sigDdh_step ℓ Pt) hFin
    fun kq _ ⟨fuel, kRem, rCaps, snap⟩ cE K_after hAfter cls => by
      cases fuel with
      | zero => exact hFin false (0, kRem, rCaps, snap) cE cls
      | succ fuel' =>
          dsimp only [ki1AbortStepGame]; split_ifs
          · exact isQueryBoundP_pure _ _ _
          · refine isQueryBoundP_evalPhaseAbort ki1SrcCls (ki1SimSrc ℓ Pt) (ki1SimSrc_qb4 ℓ Pt)
              (pure none) _ (![cE, cE, 0, 0] : Fin 4 → ℕ) (fun _ => isQueryBoundP_pure _ _ _) _
              rCaps (fun res _ _ cls' => ?_) cls
            cases res with
            | none => exact isQueryBoundP_pure _ _ _
            | some pEnd =>
                dsimp only; split_ifs with hLen hEnc
                · exact hAfter ⟨_, shortAnsAt_keyInd_of_enc hLen hEnc⟩ _ cls'
                · exact isQueryBoundP_pure _ _ _
                · exact isQueryBoundP_pure _ _ _
  intro cls
  have hCapEq : (![qPrimR, 0, qSigR, qDdhR] : Fin 4 → ℕ) cls + (![cExec, cExec, 0, 0] : Fin 4 → ℕ) cls =
      (![qPrimR + cExec, cExec, qSigR, qDdhR] : Fin 4 → ℕ) cls := by fin_cases cls <;> simp
  rw [← hCapEq]; unfold mprimEval1Abort
  refine isQueryBoundP_evalPhaseAbort ki1SrcCls (ki1SimSrc ℓ Pt) (ki1SimSrc_qb4 ℓ Pt) (pure none) _
    (![cExec, cExec, 0, 0] : Fin 4 → ℕ) (fun _ => isQueryBoundP_pure _ _ _) _ _
    (fun res rCaps₁ _ cls' => ?_) cls
  cases res with
  | none => exact isQueryBoundP_pure _ _ _
  | some pInit =>
      exact hFoldQB oa cExec (qFuel, counts, rCaps₁, ⟨pInit.2.data, pInit.2.touched⟩) hSubQB cls'

private def restrictAnsToHonestSigDdh (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] (MP : ModelPrimBundle ℓ Pt) :
    QueryImpl (unifSpec + specAnsAt (Ki1OutSpec ℓ Pt) (ki1OutBud ℓ))
      (OracleComp (unifSpec + specHonest (Ki1OutSpec ℓ Pt) (MPrimSigDdhHonest ℓ Pt MP))) :=
  Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimRouting.restrictAnsToHonest
    (mprimSigDdhHonest_shortAnsAt (MP := MP))

private theorem mprimEval1Abort_honest_eq_some (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {S : Setup} {In Out : Type} [BitCodec In] [BitCodec Out] (dOut : Out)
    {MP : ModelPrimBundle ℓ Pt} (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (R : OracleRAMTransducer) (w n qFuel : ℕ) (hn1 : 1 ≤ n) (counts : Fin 2 → ℕ)
    (qPrimR qSigR qDdhR : ℕ)
    (ws : TransducerWireSpec (keyIndSpec S) Ki1SrcSpec
      (SignalPqxdh.PrimBaseSpec + sigAndDdhSpec) In Unit Bool Out)
    (hGame : ws.game = keyIndGame S) (hCIn : ∀ x : In, ws.cIn.encode x = BitCodec.encode x)
    (hCAOut : ∀ b : Bool, ws.cAOut.encode b = [b]) (hCAOutDef : ws.cAOut.defaultVal = false)
    (hCOut : ∀ bs : List Bool, ws.cOut.decodeOut bs = decodeOrDefault dOut bs)
    (honestIn : In → Prop)
    (hHonResp : RAMHandleChainHonestResp ws R w RAMMacros.none 2 qFuel counts n honestIn SigDdhAnsHonest)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool)
    (hAdvBnd : AdvGameBounded (keyIndGame S) qFuel counts n
      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) oa))
    (x : In) (hHonX : honestIn x)
    (hRQB : ∀ cls : Fin 4, cls ≠ 1 → IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := Ki1SrcSpec) ki1SrcBud)
        (R.evalKernel w RAMMacros.none ws
          (fun _ => simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) oa) x qFuel))
      (fun t => isKi1SrcCls cls t = true) ((![qPrimR, 0, qSigR, qDdhR] : Fin 4 → ℕ) cls))
    (qInit qFin : ℕ) (qKind : Fin 2 → ℕ) (Sp : ℕ)
    (hChainByKind : RAMHandleChainHaltsByKind ws R w RAMMacros.none 2 qFuel counts qInit qKind qFin
      n (keyIndNIO n) Sp ki1SrcBud)
    (hXIO : (BitCodec.encode x).length ≤ keyIndNIO n) :
    simulateQ (restrictAnsToHonestSigDdh ℓ Pt MP)
        (mprimEval1Abort ℓ Pt dOut R w n qFuel counts ![qPrimR, 0, qSigR, qDdhR] oa x) =
      some <$> simulateQ (restrictHonest (MPrimSigDdhHonest ℓ Pt MP))
        (mprimEval1 ℓ Pt R w ws oa x qFuel) := by
  let hP_src : (q : Ki1SrcSpec.Domain) → Ki1SrcSpec.Range q → Prop := fun q u =>
    match q with
    | .inl pq => MPrimAnsHonest ℓ Pt MP (.inl pq) u
    | .inr cq => SigDdhAnsHonest (.inr cq) u ∧ ShortAnsAt sigAndDdhSpec sigAndDdhAnsBudget cq u
  have hPhaseAbortStep :
      ∀ {β γ : Type} (p₀ : RAMProgram R.r) (T₀ Q₀ : ℕ) (post₀ : List Bool → RAMSnapshot R.r → Prop)
        (snap : RAMSnapshot R.r) (bs : List Bool)
        (K_run : Option (List Bool × RAMCfg R.r) → (Fin 4 → ℕ) → Ki1Comp ℓ Pt (Option β))
        (K_ref : List Bool × RAMSnapshot R.r →
          OracleComp (unifSpec + specHonest (Ki1OutSpec ℓ Pt) (MPrimSigDdhHonest ℓ Pt MP)) (Option β))
        (K_qb : List Bool × RAMSnapshot R.r → OracleComp (unifSpec + Ki1SrcSpec) γ) (rCaps : Fin 4 → ℕ),
      RAMPhaseHaltsAt Ki1SrcSpec w RAMMacros.none p₀ T₀ Q₀ Sp ki1SrcBud post₀ snap bs →
      (∀ cls : Fin 4, cls ≠ 1 → IsQueryBoundP (simulateQ (restrictAnsAt (spec := Ki1SrcSpec) ki1SrcBud)
        (evalRAMPhase (spec := Ki1SrcSpec) w RAMMacros.none p₀ T₀ snap bs >>= K_qb))
        (fun t => isKi1SrcCls cls t = true) (rCaps cls)) →
      (∀ outBits c_end rCaps', post₀ outBits ⟨c_end.data, c_end.touched⟩ →
        (outBits, (⟨c_end.data, c_end.touched⟩ : RAMSnapshot R.r)) ∈
          supportHonest SigDdhAnsHonest (evalRAMPhase (spec := Ki1SrcSpec) w RAMMacros.none p₀ T₀ snap bs) →
        (∀ cls : Fin 4, cls ≠ 1 → IsQueryBoundP (simulateQ (restrictAnsAt (spec := Ki1SrcSpec) ki1SrcBud)
          (K_qb (outBits, ⟨c_end.data, c_end.touched⟩))) (fun t => isKi1SrcCls cls t = true) (rCaps' cls)) →
        simulateQ (restrictAnsToHonestSigDdh ℓ Pt MP) (K_run (some (outBits, c_end)) rCaps') =
          K_ref (outBits, ⟨c_end.data, c_end.touched⟩)) →
      simulateQ (restrictAnsToHonestSigDdh ℓ Pt MP) (evalPhaseAbort ki1SrcCls (ki1SimSrc ℓ Pt) (pure none) K_run
        (simulateQ (restrictAnsAt (spec := Ki1SrcSpec) ki1SrcBud)
          (ramRunPhase (spec := Ki1SrcSpec) w RAMMacros.none p₀ T₀ snap bs)) rCaps) =
        simulateQ (restrictHonest (MPrimSigDdhHonest ℓ Pt MP)) (simulateQ (embedSigDdh ℓ Pt)
          (evalRAMPhase (spec := Ki1SrcSpec) w RAMMacros.none p₀ T₀ snap bs)) >>= K_ref :=
    fun p₀ T₀ Q₀ post₀ snap bs K_run K_ref K_qb rCaps hHalt hQBAll hCont =>
      evalPhaseAbort_honest_step (H_src := hP_src) (H_hon := SigDdhAnsHonest) (ιC := { cls : Fin 4 // cls ≠ 1 })
        ki1SrcCls (ki1SimSrc ℓ Pt) (restrictAnsToHonestSigDdh ℓ Pt MP) (embedSigDdh ℓ Pt) Eq
        (fun _ _ _ h => bind_congr h) (fun _ => rfl) (fun _ => rfl)
        (fun q u h => by rcases q with _ | _; exact ⟨MP.P, hP, hSpqr, h.1⟩; exact h.1)
        (fun q u h => by rcases q with pq | cq; exact (shortAnsAt_sum_inl_iff ..).2 h.2; exact (shortAnsAt_sum_inr_iff ..).2 h.2)
        (fun q _ _ hk => by
          rcases q with pq | cq <;>
            (dsimp only [ki1SimSrc, embedSigDdh]
             rw [simulateQ_map, simulateQ_spec_query, simulateQ_spec_query]
             dsimp only [restrictAnsToHonestSigDdh,
               Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimRouting.restrictAnsToHonest, restrictHonest]
             rw [Functor.map_map, map_eq_bind_pure_comp, map_eq_bind_pure_comp, bind_assoc, bind_assoc]
             exact bind_congr fun s => by simpa only [Function.comp_apply, pure_bind] using hk s.1 s.2))
        Subtype.val (fun ic => isKi1SrcCls ic.1) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun q => ⟨⟨ki1SrcCls q, by rcases q with _ | (_ | _) <;> simp [ki1SrcCls]⟩, rfl⟩)
        p₀ post₀ snap bs (pure none) K_run K_ref (fun _ => K_qb) rCaps hHalt (fun ic => hQBAll ic.1 ic.2)
        (fun out c rc hp hm hq => hCont out c rc hp hm (fun cls hne => hq ⟨cls, hne⟩))
  have hFinEq : ∀ (b : Bool) (fuel : ℕ) (rem : Fin 2 → ℕ) (rCaps : Fin 4 → ℕ) (snap : RAMSnapshot R.r),
      (∀ b' : Bool, (ws.cAOut.encode b').length ≤ n → RAMPhaseHaltsAt Ki1SrcSpec w RAMMacros.none R.finishP R.tFin qFin Sp
        ki1SrcBud (fun outBits snap' => (∀ a ∈ snap'.touched, a < Sp) ∧ ∃ out tail, ws.cOut.decode outBits = some (out, tail))
        snap (ws.cAOut.encode b')) →
      (∀ cls : Fin 4, cls ≠ 1 → IsQueryBoundP (simulateQ (restrictAnsAt (spec := Ki1SrcSpec) ki1SrcBud)
        (evalRAMPhase (spec := Ki1SrcSpec) w RAMMacros.none R.finishP R.tFin snap [b] >>= fun p => pure (ws.cOut.decodeOut p.1)))
        (fun t => isKi1SrcCls cls t = true) (rCaps cls)) →
      simulateQ (restrictAnsToHonestSigDdh ℓ Pt MP) (ki1AbortFinish ℓ Pt dOut R w b (fuel, rem, rCaps, snap)) =
        some <$> simulateQ (restrictHonest (MPrimSigDdhHonest ℓ Pt MP))
          (simulateQ (embedSigDdh ℓ Pt) (evalRAMPhase (spec := Ki1SrcSpec) w RAMMacros.none R.finishP R.tFin snap (ws.cAOut.encode b)) >>=
            fun q => pure (ws.cOut.decodeOut q.1)) := fun b fuel rem rCaps snap hFinH hFinQB => by
    have hF1 := hFinH b (by rw [hCAOut]; exact hn1); rw [hCAOut] at hF1 ⊢; rw [simulateQ_bind, map_bind]
    exact hPhaseAbortStep R.finishP R.tFin qFin _ snap [b] _ _ (fun p => pure (ws.cOut.decodeOut p.1))
      rCaps hF1 hFinQB fun _ _ _ _ _ _ => by simp only [simulateQ_pure, map_pure, hCOut]
  have hLoopEq : ∀ (oa' : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool)
      (fuel : ℕ) (rem : Fin 2 → ℕ) (rCaps : Fin 4 → ℕ) (snap : RAMSnapshot R.r),
      AdvGameBounded (keyIndGame S) fuel rem n (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) oa') →
      RAMHandleLoopHaltsByKind ws R w RAMMacros.none 2 qKind qFin n Sp ki1SrcBud fuel rem snap →
      RAMHandleLoopHonestResp ws R w RAMMacros.none 2 n SigDdhAnsHonest fuel rem snap →
      (∀ cls : Fin 4, cls ≠ 1 → IsQueryBoundP (simulateQ (restrictAnsAt (spec := Ki1SrcSpec) ki1SrcBud)
        (runRAMHandleLoop (W_chal := Ki1SrcSpec) w RAMMacros.none R.handleP (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut
          (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) oa') fuel snap >>= fun q =>
          evalRAMPhase (spec := Ki1SrcSpec) w RAMMacros.none R.finishP R.tFin q.2 (ws.cAOut.encode q.1) >>=
            fun r => pure (ws.cOut.decodeOut r.1))) (fun t => isKi1SrcCls cls t = true) (rCaps cls)) →
      simulateQ (restrictAnsToHonestSigDdh ℓ Pt MP)
          (kiFold (kiPrimEnv_sigDdh ℓ Pt).simMPrim (ki1AbortStepGame ℓ Pt dOut R w n) (ki1AbortFinish ℓ Pt dOut R w) oa' (fuel, rem, rCaps, snap)) =
        some <$> simulateQ (restrictHonest (MPrimSigDdhHonest ℓ Pt MP))
          (mprimHandleLoop ℓ Pt w R.handleP (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut oa' fuel snap >>= fun q =>
            simulateQ (embedSigDdh ℓ Pt) (evalRAMPhase (spec := Ki1SrcSpec) w RAMMacros.none R.finishP R.tFin q.2 (ws.cAOut.encode q.1)) >>=
              fun r => pure (ws.cOut.decodeOut r.1)) := by
    intro oa'; induction oa' using OracleComp.inductionOn with
    | pure b =>
        intro fuel rem rCaps snap _ hLoopH _ hQB
        dsimp only [kiFold, mprimHandleLoop, OracleComp.construct_pure]; simp only [pure_bind]
        exact hFinEq b fuel rem rCaps snap (match fuel, hLoopH with | 0, h => h | _ + 1, h => h.1) fun cls hne => by
          simpa only [simulateQ_pure, runRAMHandleLoop, OracleComp.construct_pure, pure_bind, hCAOut] using hQB cls hne
    | query_bind t mx ih =>
        intro fuel rem rCaps snap hAdv hLoopH hHon hQB; rcases t with u | (mpq | kq)
        · change simulateQ _ ((liftM (OracleSpec.query (spec := unifSpec + specAnsAt (Ki1OutSpec ℓ Pt) (ki1OutBud ℓ)) (.inl u)) : OracleComp _ _) >>= _) = _
          rw [simulateQ_bind, simulateQ_spec_query]
          change _ = some <$> simulateQ _ (((liftM (OracleSpec.query (spec := unifSpec + Ki1OutSpec ℓ Pt) (.inl u)) : OracleComp _ _) >>= _) >>= _)
          rw [bind_assoc, simulateQ_bind, simulateQ_spec_query, map_bind]
          dsimp only [restrictAnsToHonestSigDdh,
            Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimRouting.restrictAnsToHonest, restrictHonest]
          refine bind_congr fun v => ih v fuel rem rCaps snap (advGameBounded_unif_step hAdv v) hLoopH hHon fun cls hne => ?_
          have h0 := hQB cls hne
          rw [simMPrimAdv_inl_bind, runRAMHandleLoop_rand, bind_assoc, simulateQ_bind, simulateQ_spec_query] at h0
          dsimp only [restrictAnsAt] at h0; simpa [isKi1SrcCls] using ((isQueryBoundP_query_bind_iff _ _ _ _).1 h0).2 v
        · change simulateQ _ ((kiPrimEnv_sigDdh ℓ Pt).simMPrim mpq >>= _) = _
          rw [simulateQ_bind]
          change _ = some <$> simulateQ _ (((liftM (OracleSpec.query (spec := unifSpec + Ki1OutSpec ℓ Pt) (.inr (.inl mpq))) : OracleComp _ _) >>= _) >>= _)
          rw [bind_assoc, simulateQ_bind, simulateQ_spec_query, map_bind]; dsimp only [restrictHonest]
          rw [map_eq_bind_pure_comp, bind_assoc]
          have hSimEq := kiClose_simMPrimAdv_mprim_eq MP mpq mx
          rcases mpq with pq | spq <;>
            (dsimp only [kiPrimEnv_sigDdh]; rw [simulateQ_map, simulateQ_spec_query]
             dsimp only [restrictAnsToHonestSigDdh,
               Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimRouting.restrictAnsToHonest]
             rw [Functor.map_map, map_eq_bind_pure_comp, bind_assoc]
             refine bind_congr fun s => ?_; simp only [Function.comp_apply, pure_bind]
             refine ih s.1 fuel rem rCaps snap (advGameBounded_mprim_step hAdv s.2.1) hLoopH hHon fun cls hne => ?_
             have h0 := hQB cls hne
             rw [hSimEq, runRAMHandleLoop_liftComp_bind, liftComp_eq_liftM, bind_assoc,
               simulateQ_bind, aflSimulateQ_restrictAnsAt_liftM_probComp] at h0
             exact aflIsQueryBoundP_liftM_prob_mem (fun _ => by simp [isKi1SrcCls]) _ h0 s.2.1)
        · have hSimK := kiClose_simMPrimAdv_keyInd_eq MP kq mx
          cases fuel with
          | zero =>
              dsimp only [kiFold, ki1AbortStepGame, mprimHandleLoop, OracleComp.construct_query_bind]
              simp only [pure_bind, hCAOutDef]
              exact hFinEq false 0 rem rCaps snap hLoopH fun cls hne => by
                have h0 := hQB cls hne; rw [hSimK] at h0; dsimp only [runRAMHandleLoop] at h0
                rw [OracleComp.construct_query_bind] at h0; simpa [hCAOutDef, hCAOut] using h0
          | succ fuel' =>
              obtain ⟨hFitK, hRemPos, hAdvNext⟩ := advGameBounded_keyInd_step hAdv
              have hHandleH := hLoopH.2 kq (keyIndQueryKind kq) (by rw [hGame]; rfl) hRemPos (by rw [hGame]; exact hFitK)
              rw [hGame] at hHandleH
              have hEncEq : ws.game.encQ kq = BitCodec.encode kq := by rw [hGame]; rfl
              have hStepEq : stepFuel w R.tStep R.tStepK ws.game kq = stepFuel w R.tStep R.tStepK (keyIndGame S) kq := by rw [hGame]
              have hDecEq : ∀ bs, ws.game.decR kq bs = (keyIndGame S).decR kq bs := fun _ => by rw [hGame]
              have hQBHandle : ∀ cls : Fin 4, cls ≠ 1 → IsQueryBoundP (simulateQ (restrictAnsAt (spec := Ki1SrcSpec) ki1SrcBud)
                  (evalRAMPhase (spec := Ki1SrcSpec) w RAMMacros.none R.handleP (stepFuel w R.tStep R.tStepK (keyIndGame S) kq) snap (BitCodec.encode kq) >>= fun p =>
                    runRAMHandleLoop (W_chal := Ki1SrcSpec) w RAMMacros.none R.handleP (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut
                      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (mx ((keyIndGame S).decR kq p.1))) fuel' p.2 >>= fun q =>
                    evalRAMPhase (spec := Ki1SrcSpec) w RAMMacros.none R.finishP R.tFin q.2 (ws.cAOut.encode q.1) >>=
                      fun r => pure (ws.cOut.decodeOut r.1)))
                  (fun t => isKi1SrcCls cls t = true) (rCaps cls) := fun cls hne => by
                have h0 := hQB cls hne; rw [hSimK, runRAMHandleLoop_query_succ, bind_assoc] at h0
                simpa only [hEncEq, hStepEq, hDecEq] using h0
              change simulateQ _ (if rem (keyIndQueryKind kq) = 0 then pure none else evalPhaseAbort _ _ _ _ _ _) =
                some <$> simulateQ _ ((simulateQ _ (evalRAMPhase _ _ _ _ _ _) >>= _) >>= _)
              split_ifs with hZ
              · exact absurd hZ (by pm_omega)
              rw [bind_assoc, simulateQ_bind, map_bind, hEncEq, hStepEq]
              refine hPhaseAbortStep R.handleP (stepFuel w R.tStep R.tStepK (keyIndGame S) kq) (qKind (keyIndQueryKind kq)) _
                snap (BitCodec.encode kq) _ _ _ rCaps hHandleH hQBHandle fun outBits c_end rCaps' hPost hMem hQBNext => ?_
              have hResp := hHon kq (keyIndQueryKind kq) (by rw [hGame]; rfl) hRemPos (by rw [hGame]; exact hFitK)
                (outBits, ⟨c_end.data, c_end.touched⟩) (by rw [hStepEq, hEncEq]; exact hMem)
              rw [hGame] at hResp; obtain ⟨hCan, hLen, hHonNext⟩ := hResp
              dsimp only; split_ifs with h1
              · rw [hDecEq]; exact ih ((keyIndGame S).decR kq outBits) fuel'
                  (Function.update rem (keyIndQueryKind kq) (rem (keyIndQueryKind kq) - 1)) rCaps'
                  ⟨c_end.data, c_end.touched⟩ (hAdvNext _) hPost.2.2 hHonNext hQBNext
              · exact absurd hLen h1
  have hInitHalt := hChainByKind x (by rw [hCIn]; exact hXIO); rw [hCIn] at hInitHalt
  unfold mprimEval1Abort mprimEval1; rw [simulateQ_bind, map_bind]
  dsimp only [OracleRAMTransducer.evalKernel] at hRQB; rw [hCIn] at hRQB ⊢
  exact hPhaseAbortStep R.initP R.tInit qInit _ (RAMSnapshot.empty R.r) (BitCodec.encode x) _ _ _
    ![qPrimR, 0, qSigR, qDdhR] hInitHalt hRQB fun outBits c_init rCaps₁ hPost₀ hMem₀ hQB₁ =>
      hLoopEq oa qFuel counts rCaps₁ ⟨c_init.data, c_init.touched⟩ hAdvBnd hPost₀.2.2
        (hHonResp x hHonX (outBits, ⟨c_init.data, c_init.touched⟩) (by rw [hCIn]; exact hMem₀)) hQB₁

private theorem mprimEval1Abort_congr_eqOnAnsAt (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    {S : Setup} {In Out : Type} [BitCodec In] [BitCodec Out] (dOut : Out)
    (R : OracleRAMTransducer) (w n qFuel : ℕ) (counts : Fin 2 → ℕ) (rCaps₀ : Fin 4 → ℕ)
    {X_B g_B : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool}
    (hEq : eqOnAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)) X_B g_B) (x : In) :
    mprimEval1Abort ℓ Pt dOut R w n qFuel counts rCaps₀ X_B x =
      mprimEval1Abort ℓ Pt dOut R w n qFuel counts rCaps₀ g_B x := by
  have hFold := kiFold_congr_eqOnAnsAt (S := S) (n := n) (kiPrimEnv_sigDdh ℓ Pt).simMPrim
    (ki1AbortStepGame ℓ Pt dOut R w n) (ki1AbortFinish ℓ Pt dOut R w) Eq
    (fun _ _ => rfl) (fun _ _ _ h => bind_congr h) (fun _ _ _ h => bind_congr h)
    fun _ _ _ ⟨fuel, _, rCaps, _⟩ _ _ _ hk => by
      cases fuel with
      | zero => rfl
      | succ _ =>
          dsimp only [ki1AbortStepGame]; split_ifs
          · rfl
          · refine congrArg (fun K => evalPhaseAbort ki1SrcCls (ki1SimSrc ℓ Pt) (pure none) K _ rCaps) ?_
            funext res _; cases res with
            | none => rfl
            | some _ =>
                dsimp only; split_ifs with hLen hEnc
                · exact hk ⟨_, shortAnsAt_keyInd_of_enc hLen hEnc⟩ _
                · rfl
                · rfl
  unfold mprimEval1Abort
  refine congrArg (fun K => evalPhaseAbort ki1SrcCls (ki1SimSrc ℓ Pt) (pure none) K _ rCaps₀) ?_
  funext res _; cases res with | none => rfl | some _ => exact hFold X_B g_B _ hEq

end SemanticAbortModel

/-! ## §3. Local Router Exec & `ki1Phase_exec` -/

section LocalAndPhaseExec

private theorem ki1Src_word0_bits {w ptr len : ℕ} {mem : ℕ → ℕ}
    {q_src : Ki1SrcSpec.Domain} {rem : List Bool} (hw : 2 ≤ w)
    (hDec : BitCodec.decode (α := Ki1SrcSpec.Domain) (unpackWords w mem ptr len) = some (q_src, rem)) :
    let w0 := mem ptr
    match q_src with
    | .inl _ => 1 ≤ len ∧ w0.testBit 0 = false
    | .inr (.inl _) => 2 ≤ len ∧ w0.testBit 0 = true ∧ w0.testBit 1 = false
    | .inr (.inr _) => 2 ≤ len ∧ w0.testBit 0 = true ∧ w0.testBit 1 = true := by
  have hw0 : 0 < w := by pm_omega
  have hLenU : (unpackWords w mem ptr len).length = len := unpackWords_length hw0 mem ptr len
  have hP := decode_sum_prefix hDec
  rcases q_src with pq | cq
  · obtain ⟨rest, hEq, _⟩ := hP
    have h1 : 1 ≤ len := by rw [← hLenU, hEq]; simp
    have hb0 : (unpackWords w mem ptr len)[0]'(by pm_omega) = false := by simp [hEq]
    rw [unpackWords_getElem hw0 mem ptr len 0 (by pm_omega)] at hb0
    simpa [Nat.zero_div, Nat.zero_mod] using And.intro h1 hb0
  · obtain ⟨rest, hEq, hDecC⟩ := hP
    have hPair : ∀ b rest2, unpackWords w mem ptr len = true :: b :: rest2 →
        2 ≤ len ∧ (mem ptr).testBit 0 = true ∧ (mem ptr).testBit 1 = b := fun b rest2 hE => by
      have h2 : 2 ≤ len := by rw [← hLenU, hE]; simp
      have hb0 : (unpackWords w mem ptr len)[0]'(by pm_omega) = true := by simp [hE]
      have hb1 : (unpackWords w mem ptr len)[1]'(by pm_omega) = b := by simp [hE]
      rw [unpackWords_getElem hw0 mem ptr len 0 (by pm_omega)] at hb0
      rw [unpackWords_getElem hw0 mem ptr len 1 (by pm_omega)] at hb1
      simp only [Nat.zero_div, Nat.zero_mod, Nat.div_eq_of_lt (by pm_omega : 1 < w),
        Nat.mod_eq_of_lt (by pm_omega : 1 < w), Nat.add_zero] at hb0 hb1
      exact ⟨h2, hb0, hb1⟩
    rcases cq with sq | dq <;>
      · obtain ⟨rest2, rfl, _⟩ := decode_sum_prefix hDecC; exact hPair _ rest2 hEq

private theorem ki1Router_exec {ι : Type} {spec : OracleSpec.{0, 0} ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w maxTime abortPC rChalPrepPC basePC : ℕ} {p : KiProg r_A}
    {q_src : Ki1SrcSpec.Domain} {rem : List Bool} (hw : 2 ≤ w)
    (hProg : ProgAt p basePC (ki1RouterCode abortPC rChalPrepPC basePC))
    (c : KiCfg r_A) (hpc : c.pc = basePC)
    (hZero : c.data.regs regZero = 0) (hOne : c.data.regs regOne = 1)
    (hFitP : Fits w (c.data.regs regKiPrimRem)) (hFitS : Fits w (c.data.regs regKiSigRem))
    (hFitD : Fits w (c.data.regs regKiDdhRem))
    (hDec : BitCodec.decode (α := Ki1SrcSpec.Domain)
      (unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)) = some (q_src, rem))
    (hTime : c.time + 9 ≤ maxTime) :
    let remReg := match q_src with
      | .inl _ => regKiPrimRem (r_A := r_A) | .inr (.inl _) => regKiSigRem | .inr (.inr _) => regKiDdhRem
    if c.data.regs remReg = 0 then
      ∃ c' : KiCfg r_A, ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
        c'.pc = abortPC ∧ c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧
        c'.touched ⊆ insert (c.data.regs regAPtr) c.touched ∧ c'.time ≤ c.time + 7 ∧
        (∀ rg, rg ∉ ([regTmp1, regTmp2, regTmp3] : List _) → c'.data.regs rg = c.data.regs rg)
    else
      ∃ c' : KiCfg r_A, ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
        c'.pc = (match q_src with | .inl _ => basePC + 14 | .inr _ => rChalPrepPC) ∧
        c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧
        c'.touched ⊆ insert (c.data.regs regAPtr) c.touched ∧
        c'.time ≤ c.time + (match q_src with | .inl _ => 5 | .inr _ => 9) ∧
        c'.data.regs remReg = c.data.regs remReg - 1 ∧
        (∀ rg, rg ∉ ([regTmp1, regTmp2, regTmp3, remReg] : List _) → c'.data.regs rg = c.data.regs rg) := by
  have hwBits := ki1Src_word0_bits hw hDec
  have hPow2 : 2 < 2 ^ w := lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) hw)
  let w0 := c.data.mem (c.data.regs regAPtr)
  have hFitAnd1 : Fits w (w0 &&& 1) := Nat.lt_of_le_of_lt Nat.and_le_right (by pm_omega)
  have hFitAnd2 : Fits w (w0 &&& 2) := Nat.lt_of_le_of_lt Nat.and_le_right hPow2
  let seg0 : KiProg r_A := [.load regTmp1 regAPtr, .bin .and regTmp2 regTmp1 regOne, .branch (.eq regTmp2 regZero) (basePC + 12)]
  let seg1 : KiProg r_A := [.const regTmp3 2, .bin .and regTmp2 regTmp1 regTmp3, .branch (.eq regTmp2 regZero) (basePC + 9)]
  let segD : KiProg r_A := [.branch (.eq regKiDdhRem regZero) abortPC, .bin .sub regKiDdhRem regKiDdhRem regOne, .jump rChalPrepPC]
  let segS : KiProg r_A := [.branch (.eq regKiSigRem regZero) abortPC, .bin .sub regKiSigRem regKiSigRem regOne, .jump rChalPrepPC]
  let segP : KiProg r_A := [.branch (.eq regKiPrimRem regZero) abortPC, .bin .sub regKiPrimRem regKiPrimRem regOne]
  have hSplit : ki1RouterCode (r_A := r_A) abortPC rChalPrepPC basePC = seg0 ++ (seg1 ++ (segD ++ (segS ++ segP))) := rfl
  rw [hSplit] at hProg
  obtain ⟨hP0, hPR1⟩ := ProgAt.split_append hProg; obtain ⟨hP1, hPR2⟩ := ProgAt.split_append hPR1
  obtain ⟨hPD, hPR3⟩ := ProgAt.split_append hPR2; obtain ⟨hPS, hPP⟩ := ProgAt.split_append hPR3
  have hP01 : ProgAt p basePC (seg0 ++ seg1) :=
    (ProgAt.split_append (s₁ := seg0 ++ seg1) (s₂ := segD ++ (segS ++ segP))
      (by simpa [List.append_assoc] using hProg)).1
  have hClose : ∀ (remReg : KiReg r_A) (okPC okT : ℕ) (cM : KiCfg r_A),
      DetNonQuery w p maxTime c cM → cM.data.mem = c.data.mem → cM.queries = c.queries →
      cM.touched ⊆ insert (c.data.regs regAPtr) c.touched →
      (∀ rg, rg ∉ ([regTmp1, regTmp2, regTmp3] : List _) → cM.data.regs rg = c.data.regs rg) →
      (if c.data.regs remReg = 0 then
          ∃ c', DetNonQuery w p maxTime cM c' ∧ c'.pc = abortPC ∧ c'.data = cM.data ∧
            c'.queries = cM.queries ∧ c'.touched = cM.touched ∧ c'.time ≤ c.time + 7
        else
          ∃ c', DetNonQuery w p maxTime cM c' ∧ c'.pc = okPC ∧ c'.data = cM.data.set remReg (c.data.regs remReg - 1) ∧
            c'.queries = cM.queries ∧ c'.touched = cM.touched ∧ c'.time ≤ c.time + okT) →
      if c.data.regs remReg = 0 then
        ∃ c' : KiCfg r_A, ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
          c'.pc = abortPC ∧ c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧
          c'.touched ⊆ insert (c.data.regs regAPtr) c.touched ∧ c'.time ≤ c.time + 7 ∧
          (∀ rg, rg ∉ ([regTmp1, regTmp2, regTmp3] : List _) → c'.data.regs rg = c.data.regs rg)
      else
        ∃ c' : KiCfg r_A, ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
          c'.pc = okPC ∧ c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧
          c'.touched ⊆ insert (c.data.regs regAPtr) c.touched ∧ c'.time ≤ c.time + okT ∧
          c'.data.regs remReg = c.data.regs remReg - 1 ∧
          (∀ rg, rg ∉ ([regTmp1, regTmp2, regTmp3, remReg] : List _) → c'.data.regs rg = c.data.regs rg) := by
    intro remReg okPC okT cM dPre hMemM hQM hTcM hFrM hCap
    split_ifs with hZ <;> simp only [hZ, ↓reduceIte] at hCap
    · obtain ⟨c', dC, hpc', hD', hQ', hTc', hT'⟩ := hCap
      exact ⟨c', (dPre.trans dC).ramExec_eq (spec := spec), hpc', by rw [hD', hMemM], hQ'.trans hQM,
        hTc'.symm ▸ hTcM, hT', fun rg hrg => by rw [hD']; exact hFrM rg hrg⟩
    · obtain ⟨c', dC, hpc', hD', hQ', hTc', hT'⟩ := hCap
      exact ⟨c', (dPre.trans dC).ramExec_eq (spec := spec), hpc', by rw [hD']; exact hMemM, hQ'.trans hQM,
        hTc'.symm ▸ hTcM, hT', by rw [hD']; simp [RAMData.set], fun rg hrg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
          rw [hD']; simp [RAMData.set, Function.update_of_ne hrg.2.2.2]; exact hFrM rg (by simp [hrg])⟩
  rcases q_src with pq | (sq | dq)
  · have hAnd0 : w0 &&& 1 = 0 := (and_one_eq_zero_iff w0).2 hwBits.2
    let pre2 : KiProg r_A := [.load regTmp1 regAPtr, .bin .and regTmp2 regTmp1 regOne]
    have dPre := straightCfgRun_dnq_branch_eq (w := w) (maxTime := maxTime) pre2 regTmp2 regZero c hP0 hpc
      (by simp [pre2]; pm_omega) (by ki1_simp_regs [pre2, hOne]; exact ⟨trivial, hFitAnd1, trivial⟩)
      (by ki1_simp_regs [pre2, hOne, hZero, hAnd0, w0])
    let c3 : KiCfg r_A :=
      ⟨basePC + 12, (straightCfgRun pre2 c).data, (straightCfgRun pre2 c).time + 1, c.queries, (straightCfgRun pre2 c).touched⟩
    have hFr3 : ∀ rg, rg ∉ ([regTmp1, regTmp2, regTmp3] : List _) → c3.data.regs rg = c.data.regs rg := fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      exact straightCfgRun_reg_frame pre2 c rg (by simp [pre2, writtenRegs, instrWrittenRegs, hrg])
    have hC3_t : c3.time = c.time + 3 := by dsimp [c3]; rw [straightCfgRun_time pre2 c (by simp [pre2, instrStraightTag])]; rfl
    have hPR3 : c3.data.regs regKiPrimRem = c.data.regs regKiPrimRem := hFr3 _ (by ki1_nm)
    have dCap := capDecFall_dnq (w := w) (maxTime := maxTime) regKiPrimRem regZero regOne c3
      (by simpa [seg0, seg1, segD, segS, Nat.add_assoc] using hPP) rfl
      ((hFr3 _ (by ki1_nm)).trans hZero) ((hFr3 _ (by ki1_nm)).trans hOne)
      (by rw [hPR3]; unfold Fits at hFitP ⊢; pm_omega) (by pm_omega)
    rw [hPR3] at dCap
    exact hClose regKiPrimRem (basePC + 14) 5 c3 dPre (straightCfgRun_mem pre2 c (by simp [pre2, instrNoStore]))
      rfl (by simp [c3, pre2, straightCfgRun, straightCfgStep]) hFr3
      (by split_ifs with hZ <;> simp only [hZ, ↓reduceIte] at dCap <;> exact ⟨_, dCap, rfl, rfl, rfl, rfl, by dsimp; pm_omega⟩)
  · have hAnd1Ne : w0 &&& 1 ≠ 0 := fun h => absurd ((and_one_eq_zero_iff w0).1 h) (by rw [hwBits.2.1]; decide)
    have hAnd2Z : w0 &&& 2 = 0 := (and_two_eq_zero_iff w0).2 hwBits.2.2
    let pre5 : KiProg r_A := [.load regTmp1 regAPtr, .bin .and regTmp2 regTmp1 regOne,
      .branch (.eq regTmp2 regZero) (basePC + 12), .const regTmp3 2, .bin .and regTmp2 regTmp1 regTmp3]
    have dPre := straightCfgRun_dnq_branch_eq (w := w) (maxTime := maxTime) pre5 regTmp2 regZero c hP01 hpc
      (by simp [pre5]; pm_omega)
      (by ki1_simp_regs [pre5, hOne, hZero]; exact ⟨trivial, hFitAnd1, hAnd1Ne, hPow2, hFitAnd2, trivial⟩)
      (by ki1_simp_regs [pre5, hOne, hZero, hAnd2Z, w0])
    let c6 : KiCfg r_A :=
      ⟨basePC + 9, (straightCfgRun pre5 c).data, (straightCfgRun pre5 c).time + 1, c.queries, (straightCfgRun pre5 c).touched⟩
    have hFr6 : ∀ rg, rg ∉ ([regTmp1, regTmp2, regTmp3] : List _) → c6.data.regs rg = c.data.regs rg := fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      exact straightCfgRun_reg_frame pre5 c rg (by simp [pre5, writtenRegs, instrWrittenRegs, hrg])
    have hC6_t : c6.time = c.time + 6 := by dsimp [c6]; rw [straightCfgRun_time pre5 c (by simp [pre5, instrStraightTag])]; rfl
    have hSR6 : c6.data.regs regKiSigRem = c.data.regs regKiSigRem := hFr6 _ (by ki1_nm)
    have dCap := capDecJump_dnq (w := w) (maxTime := maxTime) regKiSigRem regZero regOne c6
      (by simpa [seg0, seg1, segD, Nat.add_assoc] using hPS) rfl
      ((hFr6 _ (by ki1_nm)).trans hZero) ((hFr6 _ (by ki1_nm)).trans hOne)
      (by rw [hSR6]; unfold Fits at hFitS ⊢; pm_omega) (by pm_omega)
    rw [hSR6] at dCap
    exact hClose regKiSigRem rChalPrepPC 9 c6 dPre (straightCfgRun_mem pre5 c (by simp [pre5, instrNoStore]))
      rfl (by simp [c6, pre5, straightCfgRun, straightCfgStep]) hFr6
      (by split_ifs with hZ <;> simp only [hZ, ↓reduceIte] at dCap <;> exact ⟨_, dCap, rfl, rfl, rfl, rfl, by dsimp; pm_omega⟩)
  · have hAnd1Ne : w0 &&& 1 ≠ 0 := fun h => absurd ((and_one_eq_zero_iff w0).1 h) (by rw [hwBits.2.1]; decide)
    have hAnd2Ne : w0 &&& 2 ≠ 0 := fun h => absurd ((and_two_eq_zero_iff w0).1 h) (by rw [hwBits.2.2]; decide)
    let c6 := straightCfgRun (seg0 ++ seg1) c
    have dPre := straightCfgRun_dnq (w := w) (maxTime := maxTime) (seg0 ++ seg1) c hP01 hpc
      (by simp [seg0, seg1]; pm_omega)
      (by ki1_simp_regs [seg0, seg1, List.cons_append, List.nil_append, hOne, hZero]
          exact ⟨trivial, hFitAnd1, hAnd1Ne, hPow2, hFitAnd2, hAnd2Ne, trivial⟩)
    have hFr6 : ∀ rg, rg ∉ ([regTmp1, regTmp2, regTmp3] : List _) → c6.data.regs rg = c.data.regs rg := fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      exact straightCfgRun_reg_frame (seg0 ++ seg1) c rg (by simp [seg0, seg1, writtenRegs, instrWrittenRegs, hrg])
    have hC6_pc : c6.pc = basePC + 6 := by
      rw [straightCfgRun_pc (seg0 ++ seg1) c (by simp [seg0, seg1, instrStraightTag]), hpc]; rfl
    have hC6_t : c6.time = c.time + 6 := straightCfgRun_time (seg0 ++ seg1) c (by simp [seg0, seg1, instrStraightTag])
    have hDR6 : c6.data.regs regKiDdhRem = c.data.regs regKiDdhRem := hFr6 _ (by ki1_nm)
    have dCap := capDecJump_dnq (w := w) (maxTime := maxTime) regKiDdhRem regZero regOne c6
      (by simpa [seg0, seg1, Nat.add_assoc] using hPD) hC6_pc
      ((hFr6 _ (by ki1_nm)).trans hZero) ((hFr6 _ (by ki1_nm)).trans hOne)
      (by rw [hDR6]; unfold Fits at hFitD ⊢; pm_omega) (by pm_omega)
    rw [hDR6] at dCap
    exact hClose regKiDdhRem rChalPrepPC 9 c6 dPre (straightCfgRun_mem (seg0 ++ seg1) c (by simp [seg0, seg1, instrNoStore]))
      (straightCfgRun_queries (seg0 ++ seg1) c) (by simp [c6, seg0, seg1, straightCfgRun, straightCfgStep]) hFr6
      (by split_ifs with hZ <;> simp only [hZ, ↓reduceIte] at dCap <;> exact ⟨_, dCap, rfl, rfl, rfl, rfl, by dsimp; pm_omega⟩)

private theorem evalOracleRAM_eq_map {ι : Type} {spec : OracleSpec.{0, 0} ι} {r : ℕ} {In Out : Type}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] [BitCodec In] [BitCodec Out]
    (w : ℕ) (p : RAMProgram r) (dOut : Out) (T : ℕ) (x : In)
    {c₀ : RAMCfg r} (hLoad : ramLoad w (RAMSnapshot.empty r) (BitCodec.encode x) = some c₀) :
    evalOracleRAM (spec := spec) w RAMMacros.none p dOut T x =
      (fun o => match o with | some (out, _) => decodeOrDefault dOut out | none => dOut) <$>
        ramExec (spec := spec) w p T c₀ := by
  unfold evalOracleRAM; rw [ramRunPhase_eq_ramExec, hLoad]; dsimp only; rw [map_eq_bind_pure_comp]
  refine bind_congr fun o => ?_; rcases o with _ | ⟨out, _⟩; rfl
  dsimp only [Function.comp_apply, decodeOrDefault]; cases BitCodec.decode (α := Out) out <;> rfl

set_option maxHeartbeats 600000 in
private theorem ki1Phase_exec (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    {r_A w slotWords maxTime : ℕ} {β : Type} (j : Fin 8) (G_geom : BankGeom w slotWords)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256) (subCodeLen subNumCallers : ℕ)
    {p : KiProg r_A} (phIdx : Fin 3) (p₀ : RAMProgram R.r)
    (basePC exitPC T₀ Q₀ Sp₀ df tailReserve : ℕ) (post₀ : List Bool → RAMSnapshot R.r → Prop)
    (Rel_final : Option (List Bool × KiCfg r_A) → β → Prop)
    (K_abort : Ki1Comp ℓ Pt β)
    (K_cont : List Bool → RAMCfg R.r → (Fin 4 → ℕ) → Ki1Comp ℓ Pt β)
    (K_none : (Fin 4 → ℕ) → Ki1Comp ℓ Pt β)
    (L : KiClose1Layout r_A w j R hr₀ subCodeLen subNumCallers) (hLDef : L = {})
    (hPhMatch : (phIdx = 0 → basePC = L.initPC ∧ p₀ = R.initP ∧ exitPC = L.initExitPC) ∧
      (phIdx = 1 → basePC = L.handlePC ∧ p₀ = R.handleP ∧ exitPC = L.handleExitPC) ∧
      (phIdx = 2 → basePC = L.finPC ∧ p₀ = R.finishP ∧ exitPC = L.finExitPC))
    (hDf : advDispFuel (advQuerySitesAux 0 p₀).length ≤ df) (hSitesLt : (advQuerySitesAux 0 p₀).length < 2 ^ w)
    (hT0Bank : T₀ ≤ bankSz w) (hWT0 : w * T₀ + 1 < 2 ^ w) (hTailMin : 25 ≤ tailReserve)
    (hPUnit : ProgAt p basePC (relocCallUnit2 (embStage j hr₀) regBank (stageBank w j) (bankSz w) basePC L.rCallPC exitPC L.abortPC p₀))
    (hPRouter : ProgAt p L.rCallPC (ki1RouterCode L.abortPC L.rChalPrepPC L.rCallPC))
    (hPShl : ProgAt p L.rPrimShlPC (fastShiftLeft1Code (hubBuf1Addr w) L.rPrimShlPC))
    (hPPrep1 : ProgAt p (L.rPrimShlPC + 32) [.const regTmp1 (hubBuf1Addr w), .const regTmp2 (hubBuf2Addr w)])
    (hPD1 : ProgAt p L.dPC₁ (queryDispatchCode w (2 ^ w - 1) .fourSum2 regALen regOutLen L.abortPC L.dPC₁))
    (hPShr : ProgAt p L.afterD1 (fastShiftRight1Code (hubBuf2Addr w) L.afterD1))
    (hPRetPh : ProgAt p L.phaseRetPC [.branch (.eq regKiSavePh regZero) (relocCallDispPC2 L.initPC R.initP),
      .branch (.eq regKiSavePh regOne) (relocCallDispPC2 L.handlePC R.handleP), .jump (relocCallDispPC2 L.finPC R.finishP)])
    (hPChalPrep : ProgAt p L.rChalPrepPC [.copy regTmp1 regAPtr, .copy regTmp2 regAOut])
    (hPD2 : ProgAt p L.dPC₂ (queryDispatchCode w (2 ^ w - 1) .fourSum2 regALen regOutLen L.abortPC L.dPC₂))
    (hPJmpRet : ProgAt p L.afterD2 [.jump L.phaseRetPC])
    (hAbortCoup : ∀ (caps : Fin 4 → ℕ) (c_ab : KiCfg r_A),
      GlobalStateInv w c_ab → c_ab.pc = L.abortPC → c_ab.time + 5 ≤ maxTime →
      CoupPureQB4 (fun cls => liftPred (clsPredFourSum2 cls)) Rel_final caps
        (KiSimOut (Ki1OutSpec ℓ Pt) (ki1OutBud ℓ) w p maxTime c_ab) K_abort)
    (snap : RAMSnapshot R.r) (inBits : List Bool) (rCaps₀ caps₀ : Fin 4 → ℕ) (c_start : KiCfg r_A)
    (hFitsSnap : RAMDataFits w snap.data) (hInLenFit : Fits w inBits.length)
    (hInMem : 1 + (packBits w inBits).length ≤ bankSz w)
    (hPostMem : ∀ out snap', post₀ out snap' → ∀ a ∈ snap'.touched, a < bankSz w)
    (hHalts : RAMPhaseHaltsAt Ki1SrcSpec w RAMMacros.none p₀ T₀ Q₀ Sp₀ ki1SrcBud post₀ snap inBits)
    (hGStart : GlobalStateInv w c_start) (hpcStart : c_start.pc = basePC)
    (hBankStart : c_start.data.regs regBank = stageBank w j)
    (hPhStart : c_start.data.regs regKiSavePh = phIdx.val)
    (hPRStart : c_start.data.regs regKiPrimRem = rCaps₀ 0)
    (hSRStart : c_start.data.regs regKiSigRem = rCaps₀ 2)
    (hDRStart : c_start.data.regs regKiDdhRem = rCaps₀ 3)
    (hFitR0 : Fits w (rCaps₀ 0)) (hFitR2 : Fits w (rCaps₀ 2)) (hFitR3 : Fits w (rCaps₀ 3))
    (hCapsStart : ∀ cls : Fin 4, c_start.data.regs (capReg cls) = caps₀ cls)
    (hRegsStart : ∀ i : Fin R.r, c_start.data.regs (fR (embStage j hr₀ i)) = snap.data.regs i)
    (hMemStart : ∀ u < bankSz w, c_start.data.mem (stageBank w j + u) =
      (writeWords snap.data.mem 0 (inBits.length :: packBits w inBits)) u)
    (hTimeStart : c_start.time + 12 * T₀ + (85 + 2 * df) * Q₀ + tailReserve ≤ maxTime)
    (hExit : ∀ (outBits : List Bool) (c₀' : RAMCfg R.r) (rCaps' caps' : Fin 4 → ℕ) (c_ex : KiCfg r_A),
      post₀ outBits ⟨c₀'.data, c₀'.touched⟩ → c₀'.time ≤ T₀ → c₀'.queries ≤ Q₀ →
      (∀ a ∈ c₀'.touched, a < bankSz w) → RAMDataFits w c₀'.data → GlobalStateInv w c_ex → c_ex.pc = exitPC →
      c_ex.data.regs regBank = stageBank w j → c_ex.data.regs regKiPrimRem = rCaps' 0 →
      c_ex.data.regs regKiSigRem = rCaps' 2 → c_ex.data.regs regKiDdhRem = rCaps' 3 →
      rCaps' 0 ≤ rCaps₀ 0 ∧ rCaps' 2 ≤ rCaps₀ 2 ∧ rCaps' 3 ≤ rCaps₀ 3 →
      (∀ cls : Fin 4, c_ex.data.regs (capReg cls) = caps' cls) → c_ex.data.regs regALen = outBits.length →
      stageBank w j ≤ c_ex.data.regs regAPtr →
      c_ex.data.regs regAPtr + wordsFor w outBits.length ≤ stageBank w j + bankSz w →
      unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) outBits.length = outBits →
      (∀ i : Fin R.r, c_ex.data.regs (fR (embStage j hr₀ i)) = c₀'.data.regs i) →
      (∀ u < bankSz w, c_ex.data.mem (stageBank w j + u) = c₀'.data.mem u) →
      (∀ rg, KiClosePresReg j hr₀ [regKiSigRem, regKiDdhRem] rg → c_ex.data.regs rg = c_start.data.regs rg) →
      (∀ addr, (addr < stageBank w j ∨ stageBank w j + bankSz w ≤ addr) →
        (addr < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ addr) → c_ex.data.mem addr = c_start.data.mem addr) →
      c_ex.time + 12 * (T₀ - c₀'.time) + 12 * (1 + wordsFor w outBits.length) + tailReserve ≤ maxTime + 6 →
      CoupPureQB4 (fun cls => liftPred (clsPredFourSum2 cls)) Rel_final caps'
        (KiSimOut (Ki1OutSpec ℓ Pt) (ki1OutBud ℓ) w p maxTime c_ex) (K_cont outBits c₀' rCaps')) :
    CoupPureQB4 (fun cls => liftPred (clsPredFourSum2 cls)) Rel_final caps₀
      (KiSimOut (Ki1OutSpec ℓ Pt) (ki1OutBud ℓ) w p maxTime c_start)
      (evalPhaseAbort ki1SrcCls (ki1SimSrc ℓ Pt) K_abort
        (fun res rCaps' => match res with | none => K_none rCaps' | some (out, c') => K_cont out c' rCaps')
        (simulateQ (restrictAnsAt (spec := Ki1SrcSpec) ki1SrcBud)
          (ramRunPhase (spec := Ki1SrcSpec) w RAMMacros.none p₀ T₀ snap inBits)) rCaps₀) := by
  have hw64 := G_geom.hw_lo
  have hw0 : 0 < w := by pm_omega
  have hw2 : 2 ≤ w := by pm_omega
  have hPow := G_geom.pow_eq
  obtain ⟨_, hBankEnd⟩ := ki_stageBank_bounds (w := w) j
  let extraRegs : List (KiReg r_A) := [regKiSigRem, regKiDdhRem]
  let CapExtra : (Fin 4 → ℕ) → KiCfg r_A → Prop := fun rCaps c =>
    c.data.regs regKiSigRem = rCaps 2 ∧ c.data.regs regKiDdhRem = rCaps 3 ∧
    rCaps 2 ≤ rCaps₀ 2 ∧ rCaps 3 ≤ rCaps₀ 3
  have hExec := kiClosePhase_exec (specSrc := Ki1SrcSpec) (specOut := Ki1OutSpec ℓ Pt)
    (ansSrc := ki1SrcBud) (ansOut := ki1OutBud ℓ)
    (clsP := clsPredFourSum2) j G_geom hr₀ (shortAnsNonemptyAt_sum shortAnsNonemptyAt_primSpec shortAnsNonemptyAt_sigAndDdh)
    L.rCallPC L.phaseRetPC L.abortPC L.initPC L.handlePC L.finPC R.initP R.handleP R.finishP
    phIdx p₀ basePC exitPC T₀ Q₀ Sp₀ df tailReserve ki1SrcCls (ki1SimSrc ℓ Pt) extraRegs CapExtra
    post₀ Rel_final K_abort K_cont K_none
    ⟨fun h => ⟨(hPhMatch.1 h).1, (hPhMatch.1 h).2.1⟩, fun h => ⟨(hPhMatch.2.1 h).1, (hPhMatch.2.1 h).2.1⟩,
     fun h => ⟨(hPhMatch.2.2 h).1, (hPhMatch.2.2 h).2.1⟩⟩
    hSitesLt hWT0 hTailMin hPUnit hPRetPh snap inBits rCaps₀ caps₀ c_start hFitsSnap hInLenFit hInMem hPostMem
    hHalts hGStart hpcStart hBankStart hPhStart hPRStart ⟨hSRStart, hDRStart, le_refl _, le_refl _⟩
    (fun ⟨hS, hD, hSL, hDL⟩ hR =>
      ⟨(hR _ (by ki1_ne) (fun i => by ki1_ne)).trans hS, (hR _ (by ki1_ne) (fun i => by ki1_ne)).trans hD, hSL, hDL⟩)
    (fun ⟨hS, hD, hSL, hDL⟩ hR => ⟨(hR _ (by ki1_nm)).trans hS, (hR _ (by ki1_nm)).trans hD, hSL, hDL⟩)
    hCapsStart hRegsStart hMemStart hTimeStart
    (fun qRem rCaps caps c₀ c_q ptr len outR outLen k hk q_src rem hCap0 hFits0 hDec hpcQ hZQ hALQ hAPGe hAPEnd hUnpQ hPre => by
      obtain ⟨c_pre, ⟨hGPre, _, _, hPPre, hLe0, ⟨hSPre, hDPre, hLe2, hLe3⟩, _, _, _, _, hTmPre⟩, htQ, _, hTcQ, hMemQ, hFrQ⟩ := hPre
      have hPRQ : c_q.data.regs regKiPrimRem = rCaps 0 := (hFrQ _ (by ki1_nm)).trans hPPre
      have hSRQ : c_q.data.regs regKiSigRem = rCaps 2 := (hFrQ _ (by ki1_nm)).trans hSPre
      have hDRQ : c_q.data.regs regKiDdhRem = rCaps 3 := (hFrQ _ (by ki1_nm)).trans hDPre
      have hRtr := ki1Router_exec (spec := Ki1OutSpec ℓ Pt) (w := w) (maxTime := maxTime) hw2 hPRouter c_q hpcQ hZQ
        ((hFrQ _ (by ki1_nm)).trans hGPre.hOne)
        (by rw [hPRQ]; unfold Fits at hFitR0 ⊢; pm_omega) (by rw [hSRQ]; unfold Fits at hFitR2 ⊢; pm_omega)
        (by rw [hDRQ]; unfold Fits at hFitR3 ⊢; pm_omega) (by rw [hUnpQ]; exact hDec) (by pm_omega)
      dsimp only at hRtr; split_ifs at hRtr with hZ
      swap; · exfalso; apply hZ; rcases q_src with _ | (_ | _) <;> simp [ki1SrcCls] at hCap0 ⊢ <;> [rw [hPRQ, hCap0]; rw [hSRQ, hCap0]; rw [hDRQ, hCap0]]
      obtain ⟨c_ab, hsAb, hpcAb, hMemAb, _, hTcAb, htAb, hFrAb⟩ := hRtr
      have hAPBound : c_q.data.regs regAPtr < 15 * bankSz w := by
        have hBits := ki1Src_word0_bits hw2 (by rw [hUnpQ]; exact hDec)
        have : 1 ≤ wordsFor w (c_q.data.regs regALen) := ki_wordsFor_pos_of_pos hw0 (by rcases q_src with _ | (_ | _) <;> pm_omega)
        pm_omega
      have hGAb : GlobalStateInv w c_ab :=
        mkGInv_frame_caps (W := [regTmp1, regTmp2, regTmp3, regAPtr, regALen, regAOut, regRetIdx]) hGPre
          (fun rg hrg => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg; exact (hFrAb rg (by simp [hrg])).trans (hFrQ rg (by simp [hrg])))
          (by ki1_nm) (by ki1_nm) (by ki1_nm) (fun cls => by ki1_nm)
          (fun a => by rw [hMemAb, hMemQ]; exact hGPre.hMemFits a)
          (fun a ha => by rcases Finset.mem_insert.1 (hTcAb ha) with rfl | haQ; exact hAPBound; rw [hTcQ] at haQ; exact hGPre.hTouched a haQ)
      dsimp only [KiSimOut]; rw [hsAb]; exact hAbortCoup caps c_ab hGAb hpcAb (by pm_omega))
    (fun hPhaseRetExec qRem rCaps caps c₀ c_q ptr len outR outLen k hk q_src rem K_after
        hPosR hFits0 hSite hAtQ hPreT0 hPreQ0 hDec hInBank0 hAns hpcQ hZQ hALQ hAPGe hAPEnd hUnpQ hAOutQ hRetQ hRegsQ hMemQ hPre hResume => by
      obtain ⟨c_pre, hPreInv, htQ, hqQ, hTcQ, hMemQ_pre, hFrQ⟩ := hPre
      have ⟨hGPre, hBkPre, hPhPre, hPPre, hLe0, ⟨hSPre, hDPre, hLe2, hLe3⟩, hTLePre, hCpPre, hPrPre, hMmPre, hTmPre⟩ := hPreInv
      have hPRQ : c_q.data.regs regKiPrimRem = rCaps 0 := (hFrQ _ (by ki1_nm)).trans hPPre
      have hSRQ : c_q.data.regs regKiSigRem = rCaps 2 := (hFrQ _ (by ki1_nm)).trans hSPre
      have hDRQ : c_q.data.regs regKiDdhRem = rCaps 3 := (hFrQ _ (by ki1_nm)).trans hDPre
      have hCapQ : ∀ cls : Fin 4, c_q.data.regs (capReg cls) = caps cls := fun cls => (hFrQ _ (by ki1_nm)).trans (hCpPre cls)
      have hDecQ : BitCodec.decode (α := Ki1SrcSpec.Domain)
          (unpackWords w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen)) = some (q_src, rem) := by
        rw [hUnpQ]; exact hDec
      have hW0Bits := ki1Src_word0_bits hw2 hDecQ
      have hQWordsPos : 1 ≤ wordsFor w (c_q.data.regs regALen) := ki_wordsFor_pos_of_pos hw0 (by rcases q_src with _ | (_ | _) <;> pm_omega)
      have hAPBound : c_q.data.regs regAPtr < 15 * bankSz w := by pm_omega
      have hRtr := ki1Router_exec (spec := Ki1OutSpec ℓ Pt) (w := w) (maxTime := maxTime) hw2 hPRouter c_q hpcQ hZQ
        ((hFrQ _ (by ki1_nm)).trans hGPre.hOne)
        (by rw [hPRQ]; unfold Fits at hFitR0 ⊢; pm_omega) (by rw [hSRQ]; unfold Fits at hFitR2 ⊢; pm_omega)
        (by rw [hDRQ]; unfold Fits at hFitR3 ⊢; pm_omega) hDecQ (by pm_omega)
      dsimp only at hRtr; split_ifs at hRtr with hZ
      · exfalso; rcases q_src with _ | (_ | _) <;> simp [ki1SrcCls] at hPosR hZ <;> [rw [hPRQ] at hZ; rw [hSRQ] at hZ; rw [hDRQ] at hZ] <;> pm_omega
      obtain ⟨c_r1, hsR1, hpcR1, hMemR1, hqR1, hTcR1, htR1, hDecRemR1, hFrR1⟩ := hRtr
      have hFrR1_nonKi : ∀ rg, rg ∉ ([regTmp1, regTmp2, regTmp3, regKiPrimRem, regKiSigRem, regKiDdhRem] : List _) →
          c_r1.data.regs rg = c_q.data.regs rg := fun rg hrg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        exact hFrR1 rg (by rcases q_src with _ | (_ | _) <;> simp [hrg])
      have hAP_r1 : c_r1.data.regs regAPtr = c_q.data.regs regAPtr := hFrR1_nonKi _ (by ki1_nm)
      have hAL_r1 : c_r1.data.regs regALen = c_q.data.regs regALen := hFrR1_nonKi _ (by ki1_nm)
      have hAO_r1 : c_r1.data.regs regAOut = c_q.data.regs regAOut := hFrR1_nonKi _ (by ki1_nm)
      have hRet_r1 : c_r1.data.regs regRetIdx = c_q.data.regs regRetIdx := hFrR1_nonKi _ (by ki1_nm)
      have hCap_r1 : ∀ cls : Fin 4, c_r1.data.regs (capReg cls) = caps cls := fun cls => (hFrR1_nonKi _ (by ki1_nm)).trans (hCapQ cls)
      have hGR1 : GlobalStateInv w c_r1 :=
        mkGInv_frame_caps (W := [regTmp1, regTmp2, regTmp3, regKiPrimRem, regKiSigRem, regKiDdhRem, regAPtr, regALen, regAOut, regRetIdx]) hGPre
          (fun rg hrg => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg; exact (hFrR1_nonKi rg (by simp [hrg])).trans (hFrQ rg (by simp [hrg])))
          (by ki1_nm) (by ki1_nm) (by ki1_nm) (fun cls => by ki1_nm)
          (fun a => by rw [hMemR1, hMemQ_pre]; exact hGPre.hMemFits a)
          (fun a ha => by rcases Finset.mem_insert.1 (hTcR1 ha) with rfl | haQ; exact hAPBound; rw [hTcQ] at haQ; exact hGPre.hTouched a haQ)
      dsimp only [KiSimOut]; rw [hsR1]
      rcases q_src with pq | cq
      · dsimp only at htR1
        refine kiClosePhase_primCall_resume (mode := .fourSum2) (prePC := L.rPrimShlPC) (abortPC := L.abortPC)
          (p₀ := p₀) (basePC := basePC) (T₀ := T₀) (df := df) (tailReserve := tailReserve) (maxTime := maxTime)
          j G_geom hr₀ phIdx ki1SrcCls (ki1SimSrc ℓ Pt) extraRegs CapExtra c_start rCaps₀ Rel_final
          (by decide) (by decide) hWT0 hT0Bank hPShl hPPrep1
          (by rw [show L.rPrimShlPC + 34 = L.dPC₁ by rw [hLDef]]; exact hPD1)
          (by rw [show L.rPrimShlPC + 34 + queryDispatchLen .fourSum2 = L.afterD1 by rw [hLDef]]; exact hPShr)
          (fun c_r hpcR => hPhaseRetExec c_r (by rw [hpcR, hLDef]))
          (q_src := .inl pq) (q_out := .inl (.inl pq)) (rem := rem) rfl rfl
          (fun cls hne => by fin_cases cls <;> simp at hne <;> rfl)
          (fun a => a) (fun a ha =>
            (shortAnsAt_sum_inl_iff (W₁ := primSpec) (W₂ := sigAndDdhSpec) primAnsBudget sigAndDdhAnsBudget pq a).2
              ((shortAnsAt_sum_inl_iff (W₁ := primSpec) (W₂ := sessPrimSpec ℓ Pt) primAnsBudget (sessPrimAnsBudget ℓ) pq a).1
                ((shortAnsAt_sum_inl_iff (W₁ := MPrimGA ℓ Pt) (W₂ := sigAndDdhSpec) (mprimAnsBudget ℓ) sigAndDdhAnsBudget (.inl pq) a).1 ha)))
          (fun _ => rfl) rfl
          (fun bs hbs => by obtain ⟨rest, rfl, hRest⟩ := decode_sum_prefix hbs; change ((BitCodec.decode (α := primSpec.Domain) rest).map _).map _ = _; rw [hRest]; rfl)
          (fun v _ hb0 hb1 => ⟨hb0, hb1⟩)
          (fun _ => by
            have hDecR1 : BitCodec.decode (α := Ki1SrcSpec.Domain)
                (unpackWords w c_r1.data.mem (c_r1.data.regs regAPtr) (c_r1.data.regs regALen)) = some (.inl pq, rem) := by
              rw [hMemR1, hAP_r1, hAL_r1]; exact hDecQ
            obtain ⟨rest, hBs, _⟩ := decode_sum_prefix hDecR1; rw [hBs]; rfl)
          hPreInv (by pm_omega) (hMemR1.trans hMemQ_pre) hGR1 (by rw [hpcR1, hLDef])
          ((hFrR1_nonKi _ (by ki1_nm)).trans ((hFrQ _ (by ki1_nm)).trans hPhPre))
          ((hFrR1_nonKi _ (by ki1_nm)).trans ((hFrQ _ (by ki1_nm)).trans hBkPre))
          (by rw [hDecRemR1, hPRQ])
          (fun rg h1 h2 h3 => by
            simp only [extraRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at h2 h3
            exact (hFrR1_nonKi rg (by simp [h1, h2, h3])).trans (hFrQ rg (by simp [h3])))
          hCap_r1 hAP_r1 hAL_r1 hAO_r1 (hRet_r1.trans hRetQ) hALQ hAPGe hAPEnd hAOutQ
          (by rw [hMemR1, hAP_r1, hAL_r1]; exact hDecQ)
          (fun i => (hFrR1_nonKi _ (by ki1_nm)).trans (hRegsQ i))
          (fun u hu => by rw [hMemR1]; exact hMemQ u hu) hPreT0 hAns
          (fun c_L' hEx =>
            ⟨by rw [hEx regKiSigRem (by simp [extraRegs]), hFrR1 _ (by ki1_nm), hSRQ, Function.update_of_ne (by decide)],
             by rw [hEx regKiDdhRem (by simp [extraRegs]), hFrR1 _ (by ki1_nm), hDRQ, Function.update_of_ne (by decide)],
             by rw [Function.update_of_ne (by decide)]; exact hLe2,
             by rw [Function.update_of_ne (by decide)]; exact hLe3⟩)
          (fun rg hrg => by
            simp only [extraRegs, List.mem_cons, List.not_mem_nil, or_false] at hrg
            rcases hrg with rfl | rfl <;> exact ⟨by ki1_nm, fun i => by ki1_ne⟩)
          hResume hDf hTailMin
      · intro hQB; rw [Nat.mul_succ] at hTmPre; dsimp only at htR1
        let clsL : Fin 4 := match cq with | .inl _ => 2 | .inr _ => 3
        have hClsEq : ki1SrcCls (.inr cq) = clsL := by rcases cq with _ | _ <;> rfl
        have hShortInr : ∀ {a : sigAndDdhSpec.Range cq},
            ShortAnsAt (Ki1OutSpec ℓ Pt) (ki1OutBud ℓ) (.inr cq) a →
            ShortAnsAt Ki1SrcSpec ki1SrcBud (.inr cq) a := fun ha =>
          (shortAnsAt_sum_inr_iff (W₁ := primSpec) (W₂ := sigAndDdhSpec) primAnsBudget sigAndDdhAnsBudget cq _).2
            ((shortAnsAt_sum_inr_iff (W₁ := MPrimGA ℓ Pt) (W₂ := sigAndDdhSpec) (mprimAnsBudget ℓ) sigAndDdhAnsBudget cq _).1 ha)
        have hQB_c := isQueryBoundP_inr_step4
          (spec := specAnsAt (Ki1OutSpec ℓ Pt) (ki1OutBud ℓ))
          (fun cls => liftPred (clsPredFourSum2 cls)) (.inr cq) (fun ans => K_after ⟨ans.1, hShortInr ans.2⟩)
          caps clsL (by rcases cq with _ | _ <;> rfl)
          (fun cls hne => by rcases cq with _ | _ <;> (fin_cases cls <;> simp [clsL] at hne <;> rfl))
          (fun cls => by
            have h0 := hQB cls
            rcases cq with _ | _ <;>
              (dsimp only [ki1SimSrc] at h0; rw [map_eq_bind_pure_comp, bind_assoc] at h0
               dsimp only [Function.comp_apply, pure_bind] at h0 ⊢; exact h0))
        let prep2 : KiProg r_A := [.copy regTmp1 regAPtr, .copy regTmp2 regAOut]
        let c_d2 := straightCfgRun prep2 c_r1
        have dPrep2 := straightCfgRun_dnq (w := w) (maxTime := maxTime) prep2 c_r1 hPChalPrep hpcR1
          (by simp [prep2]; pm_omega) ⟨trivial, trivial, trivial⟩
        have hFrD2 : ∀ rg, rg ≠ regTmp1 → rg ≠ regTmp2 → c_d2.data.regs rg = c_r1.data.regs rg := fun rg h1 h2 =>
          straightCfgRun_reg_frame prep2 c_r1 rg (by simp [prep2, writtenRegs, instrWrittenRegs, h1, h2])
        have hT1D2 : c_d2.data.regs regTmp1 = c_q.data.regs regAPtr := by ki1_simp_regs [c_d2, prep2, hAP_r1]
        have hT2D2 : c_d2.data.regs regTmp2 = c_q.data.regs regAOut := by ki1_simp_regs [c_d2, prep2, hAO_r1]
        have hALD2 : c_d2.data.regs regALen = c_q.data.regs regALen := (hFrD2 _ (by ki1_ne) (by ki1_ne)).trans hAL_r1
        have hD2_m : c_d2.data.mem = c_r1.data.mem := straightCfgRun_mem prep2 c_r1 (by simp [prep2, instrNoStore])
        have hD2_t : c_d2.time = c_r1.time + 2 := straightCfgRun_time prep2 c_r1 (by simp [prep2, instrStraightTag])
        have hD2_tc : c_d2.touched = c_r1.touched := straightCfgRun_touched prep2 c_r1 (by simp [prep2, instrNoMemOp])
        have hOutBnd : ∀ ans : { a : sigAndDdhSpec.Range cq // ShortAnsAt (Ki1OutSpec ℓ Pt) (ki1OutBud ℓ) (.inr cq) a },
            let outBits := BitCodec.encode (⟨.inr cq, ans.1⟩ : Σ q', Ki1SrcSpec.Range q')
            c₀.time + 1 + wordsFor w (c₀.data.regs len) + wordsFor w outBits.length ≤ T₀ ∧
            Fits w outBits.length ∧ c₀.data.regs outR < bankSz w ∧
            c₀.data.regs outR + (packBits w outBits).length ≤ bankSz w ∧
            (packBits w outBits).length = wordsFor w outBits.length := fun ans => by
          obtain ⟨hAT, hAFit, hAMem⟩ := hAns ⟨ans.1, hShortInr ans.2⟩; dsimp only at hAT hAFit hAMem ⊢
          set outBits := BitCodec.encode (⟨.inr cq, ans.1⟩ : Σ q', Ki1SrcSpec.Range q')
          have hPLen : (packBits w outBits).length = wordsFor w outBits.length := packBits_length hw0 _
          have hWOutPos : 1 ≤ (packBits w outBits).length := by
            rw [hPLen]; exact ki_wordsFor_pos_of_pos hw0 (by change 1 ≤ (true :: _).length; simp)
          have hOutRIn := hAMem _ (Finset.mem_Ico.2 ⟨le_refl _, by pm_omega⟩)
          have hLast := hAMem (c₀.data.regs outR + (packBits w outBits).length - 1) (Finset.mem_Ico.2 ⟨by pm_omega, by pm_omega⟩)
          rw [hPLen] at hAT; exact ⟨hAT, hAFit, hOutRIn, by pm_omega, hPLen⟩
        obtain ⟨nextC, hSimD, hNextD⟩ := queryDispatch_exec_short
          (spec := Ki1OutSpec ℓ Pt) (ansBudget := ki1OutBud ℓ)
          (maxTime := maxTime) (mode := .fourSum2) (clsL := clsL) (q := .inr cq) (rem := rem) hw2 (by decide) clsL.isLt hPD2 c_d2
          (by rw [straightCfgRun_pc prep2 c_r1 (by simp [prep2, instrStraightTag]), hpcR1, hLDef]; rfl)
          ((hFrD2 _ (by ki1_ne) (by ki1_ne)).trans hGR1.hZero)
          ((hFrD2 _ (by ki1_ne) (by ki1_ne)).trans hGR1.hOne)
          (by rw [hFrD2 _ (by ki1_ne) (by ki1_ne), hCap_r1 clsL]; exact hQB_c.1)
          (by rw [hFrD2 _ (by ki1_ne) (by ki1_ne)]; exact hGR1.hCapsFit clsL)
          (by rw [hALD2, hALQ]; exact hFits0.1 len) (by rw [hT1D2, hALD2]; unfold Fits; pm_omega)
          (by rw [hD2_m]; exact hGR1.hMemFits _)
          (by rw [hD2_m, hT1D2, hMemR1]; rcases cq with _ | _ <;> exact ⟨hW0Bits.2.1, hW0Bits.2.2⟩)
          (by rw [hD2_m, hT1D2, hALD2, hMemR1]; obtain ⟨rest, hBs, hRest⟩ := decode_sum_prefix hDecQ; rw [hBs]
              change (BitCodec.decode (α := sigAndDdhSpec.Domain) rest).map _ = _; rw [hRest]; rfl)
          (fun ans => by
            obtain ⟨hAT, hAFit, hOutRIn, hEndOut, hPLen⟩ := hOutBnd ans
            exact ⟨hAFit, by rw [hT2D2, hAOutQ]; simp only [hOutRIn, ↓reduceIte]; unfold Fits; pm_omega, by rw [hALD2, hALQ]; pm_omega⟩)
          (by rw [hALD2, hALQ]; pm_omega)
        rw [dPrep2.ramExec_eq (spec := Ki1OutSpec ℓ Pt), hSimD]
        have hSimSrcEq : ki1SimSrc ℓ Pt (.inr cq) =
            (fun a : { a : sigAndDdhSpec.Range cq // ShortAnsAt (Ki1OutSpec ℓ Pt) (ki1OutBud ℓ) (.inr cq) a } =>
              ⟨a.1, hShortInr a.2⟩) <$>
            (liftM (OracleSpec.query (spec := unifSpec + specAnsAt (Ki1OutSpec ℓ Pt) (ki1OutBud ℓ))
              (.inr (.inr cq))) : OracleComp _ _) := by rcases cq with _ | _ <;> rfl
        rw [hSimSrcEq, map_eq_bind_pure_comp, bind_assoc]; simp only [Function.comp_apply, pure_bind]
        refine CoupPure.bind (CoupPure.refl _) fun ans ans' hAnsEq => ?_; subst hAnsEq
        obtain ⟨hpcN, hOLN, hCapN, hFrN, hMemN, hqN, hTcN, htN⟩ := hNextD ans
        obtain ⟨hAT, _, hOutRIn, hEndOut, hPLen⟩ := hOutBnd ans
        set outBits := BitCodec.encode (⟨.inr cq, ans.1⟩ : Σ q', Ki1SrcSpec.Range q')
        have hOutEq : BitCodec.encode (⟨.inr cq, ans.1⟩ : Σ q', (Ki1OutSpec ℓ Pt).Range q') = outBits := rfl
        rw [hOutEq] at hOLN hMemN hTcN htN
        have hT2Eq : c_d2.data.regs regTmp2 = c₀.data.regs outR + stageBank w j := by
          rw [hT2D2, hAOutQ]; simp only [hOutRIn, ↓reduceIte]
        let c_j : KiCfg r_A := ⟨L.phaseRetPC, (nextC ans).data, (nextC ans).time + 1, (nextC ans).queries, (nextC ans).touched⟩
        have dJ : DetNonQuery w p maxTime (nextC ans) c_j :=
          dnq_jump (nextC ans) (by rw [show (nextC ans).pc = L.afterD2 by rw [hpcN, hLDef]]; simpa using hPJmpRet 0 (by simp))
            (by rw [hALD2, hALQ] at htN; pm_omega)
        have hFrN_r1 : ∀ rg, rg ∉ ([regOutLen, regTmp1, regTmp2, regTmp3, regCur, capReg clsL] : List _) →
            (nextC ans).data.regs rg = c_r1.data.regs rg := fun rg hL => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hL
          exact (hFrN rg (by simp [hL])).trans (hFrD2 rg hL.2.1 hL.2.2.1)
        have hZN : (nextC ans).data.regs regZero = 0 := (hFrN_r1 _ (by ki1_nm)).trans hGR1.hZero
        have hON : (nextC ans).data.regs regOne = 1 := (hFrN_r1 _ (by ki1_nm)).trans hGR1.hOne
        have hWN : (nextC ans).data.regs regW = w := (hFrN_r1 _ (by ki1_nm)).trans hGR1.hW
        have hPhN : (nextC ans).data.regs regKiSavePh = phIdx.val :=
          (hFrN_r1 _ (by ki1_nm)).trans ((hFrR1_nonKi _ (by ki1_nm)).trans ((hFrQ _ (by ki1_nm)).trans hPhPre))
        obtain ⟨c_d, hsD, hpcD, hDataD, hqD, hTcD, htD⟩ :=
          hPhaseRetExec c_j rfl hZN hON hPhN (by rw [hALD2, hALQ] at htN; dsimp [c_j]; pm_omega)
        rw [dJ.ramExec_eq (spec := Ki1OutSpec ℓ Pt), hsD]
        exact hResume ⟨ans.1, hShortInr ans.2⟩ c_d hpcD (by rw [hDataD]; exact hZN) (by rw [hDataD]; exact hOLN)
          (by rw [hDataD]; dsimp [c_j]; rw [hFrN_r1 _ (by ki1_nm), hRet_r1]; exact hRetQ)
          (fun i => by rw [hDataD]; dsimp [c_j]; rw [hFrN_r1 _ (by ki1_nm), hFrR1_nonKi _ (by ki1_nm)]; exact hRegsQ i)
          (fun u hu => by
            rw [hDataD]; dsimp [c_j]; rw [hMemN, hT2Eq]
            by_cases hIn : c₀.data.regs outR ≤ u ∧ u < c₀.data.regs outR + (packBits w outBits).length
            · have hjLt : u - c₀.data.regs outR < (packBits w outBits).length := by pm_omega
              have hL := writeWords_in c_d2.data.mem (c₀.data.regs outR + stageBank w j) (packBits w outBits) (u - c₀.data.regs outR) hjLt
              have hR := writeWords_in c₀.data.mem (c₀.data.regs outR) (packBits w outBits) (u - c₀.data.regs outR) hjLt
              rw [show c₀.data.regs outR + stageBank w j + (u - c₀.data.regs outR) = stageBank w j + u by pm_omega] at hL
              rw [show c₀.data.regs outR + (u - c₀.data.regs outR) = u by pm_omega] at hR; exact hL.trans hR.symm
            · rw [writeWords_out _ _ _ (stageBank w j + u) (by pm_omega),
                writeWords_out _ _ _ u (by dsimp only [outBits] at hIn ⊢; pm_omega), hD2_m, hMemR1, hMemQ u hu])
          (by rw [hALD2, hALQ] at htN; dsimp [c_j] at htD ⊢; pm_omega)
          (fun c_L' htL' _ hTcL' hMemL' hFrL' => by
            have hFrL_N : ∀ rg, rg ≠ regTmp1 → rg ≠ fR (embStage j hr₀ outLen) →
                c_L'.data.regs rg = (nextC ans).data.regs rg := fun rg h1 h2 => by rw [hFrL' rg h1 h2, hDataD]
            have hRegPass : ∀ rg : KiReg r_A, rg ≠ fR (embStage j hr₀ outLen) →
                rg ∉ ([regOutLen, regTmp1, regTmp2, regTmp3, capReg clsL, regAPtr, regALen, regAOut, regRetIdx, regCur, regKiSigRem, regKiDdhRem] : List _) →
                c_L'.data.regs rg = c_pre.data.regs rg := fun rg hEmb hL => by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hL
              rw [hFrL_N rg hL.2.1 hEmb, hFrN_r1 rg (by simp [hL]), hFrR1 rg (by rcases cq with _ | _ <;> simp [hL]), hFrQ rg (by simp [hL])]
            have hCapL' : ∀ cls : Fin 4, c_L'.data.regs (capReg cls) = Function.update caps clsL (caps clsL - 1) cls := fun cls => by
              rw [hFrL_N _ (by ki1_ne) (by ki1_ne)]
              by_cases hEq : cls = clsL
              · subst hEq; rw [hCapN, hFrD2 _ (by ki1_ne) (by ki1_ne), hCap_r1 clsL, Function.update_self]
              · have hNeVal : cls.val ≠ clsL.val := Fin.val_ne_of_ne hEq
                rw [hFrN_r1 _ (by ki1_nm), hCap_r1 cls, Function.update_of_ne hEq]
            have hGL' : GlobalStateInv w c_L' :=
              ⟨(hFrL_N _ (by ki1_ne) (by ki1_ne)).trans hZN,
               (hFrL_N _ (by ki1_ne) (by ki1_ne)).trans hON,
               (hFrL_N _ (by ki1_ne) (by ki1_ne)).trans hWN,
               fun a => by rw [hMemL', hDataD]; dsimp [c_j]; rw [hMemN, hD2_m]; exact writeWords_packBits_lt hGR1.hMemFits _ _ a,
               fun a ha => by
                 rw [hTcL', hTcD] at ha; dsimp [c_j] at ha; have ha' := hTcN ha
                 simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at ha'
                 rcases ha' with ((rfl | haD2) | ⟨_, hLt1⟩) | ⟨_, hLt2⟩
                 · rw [hT1D2]; exact hAPBound
                 · rw [hD2_tc] at haD2; exact hGR1.hTouched a haD2
                 · rw [hT1D2, hALD2] at hLt1; pm_omega
                 · rw [hT2Eq] at hLt2; pm_omega,
               fun cls => by
                 rw [hCapL' cls]; have hF := hGPre.hCapsFit cls; rw [hCpPre cls] at hF
                 by_cases hEq : cls = clsL
                 · subst hEq; simp only [Function.update_self]; unfold Fits at hF ⊢; pm_omega
                 · rw [Function.update_of_ne hEq]; exact hF⟩
            have h0NeCls : (0 : Fin 4) ≠ clsL := by rcases cq with _ | _ <;> (dsimp [clsL]; decide)
            refine ⟨hGL', (hRegPass _ (by ki1_ne) (by ki1_nm)).trans hBkPre,
              (hRegPass _ (by ki1_ne) (by ki1_nm)).trans hPhPre,
              by rw [(hRegPass _ (by ki1_ne) (by ki1_nm)).trans hPPre, hClsEq, Function.update_of_ne h0NeCls],
              by rw [hClsEq, Function.update_of_ne h0NeCls]; exact hLe0,
              ⟨by rw [hFrL_N _ (by ki1_ne) (by ki1_ne), hFrN_r1 _ (by ki1_nm), hClsEq]
                  rcases cq with _ | _
                  · dsimp [clsL]; rw [hDecRemR1, hSRQ, Function.update_self]
                  · dsimp [clsL]; rw [hFrR1 _ (by ki1_nm), hSRQ, Function.update_of_ne (by decide)],
               by rw [hFrL_N _ (by ki1_ne) (by ki1_ne), hFrN_r1 _ (by ki1_nm), hClsEq]
                  rcases cq with _ | _
                  · dsimp [clsL]; rw [hFrR1 _ (by ki1_nm), hDRQ, Function.update_of_ne (by decide)]
                  · dsimp [clsL]; rw [hDecRemR1, hDRQ, Function.update_self],
               by rw [hClsEq]; rcases cq with _ | _ <;>
                    (dsimp [clsL]; first | (rw [Function.update_self]; pm_omega) | (rw [Function.update_of_ne (by decide)]; exact hLe2)),
               by rw [hClsEq]; rcases cq with _ | _ <;>
                    (dsimp [clsL]; first | (rw [Function.update_self]; pm_omega) | (rw [Function.update_of_ne (by decide)]; exact hLe3))⟩,
              by pm_omega, fun cls => by rw [hClsEq]; exact hCapL' cls,
              fun rg hrg => by
                obtain ⟨_, _, _, hNotEx, hNeCap, hNeEmb, hNotL⟩ := hrg
                simp only [extraRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hNotEx hNotL
                exact (hRegPass rg (hNeEmb outLen) (by simp [hNotL, hNotEx, hNeCap clsL])).trans
                  (hPrPre rg ⟨by tauto, by tauto, by tauto, by simp [extraRegs, hNotEx], hNeCap, hNeEmb, by simp [hNotL]⟩),
              fun a hOutB hOutH => by
                rw [hMemL', hDataD]; dsimp [c_j]; rw [hMemN, hT2Eq, writeWords_out _ _ _ a (by pm_omega), hD2_m, hMemR1, hMemQ_pre]
                exact hMmPre a hOutB hOutH,
              by rw [hALD2, hALQ, hPLen] at htN; dsimp only [outBits] at htN hAT hPLen; rw [hPLen]; dsimp [c_j] at htD ⊢; pm_omega⟩)
          (by rw [hClsEq]; exact hQB_c.2 ans))
    (fun outBits c₀' rCaps' caps' c_ex hPost ht hq hTc hFits _ hGEx hpcEx hBk hPR hLe0 ⟨hSR, hDR, hLe2, hLe3⟩
        hCap hAL hAPGe hAPEnd hUnp hRegs hMem hFr hMemOut hTm =>
      hExit outBits c₀' rCaps' caps' c_ex hPost ht hq hTc hFits hGEx hpcEx hBk hPR hSR hDR ⟨hLe0, hLe2, hLe3⟩
        hCap hAL hAPGe hAPEnd hUnp hRegs hMem hFr hMemOut hTm)
  convert hExec using 2; funext res rCaps'; cases res <;> rfl

end LocalAndPhaseExec

/-! ## §4. Integer Time Formulas, Full Execution Coupling (`kiClose1_exec`), & Top-Level Closers -/

section FullExecAndTopLevel

/-- Per-step uniform integer potential budget for 1-stage `kiClose1Prog`. -/
@[expose] def ki1PerUnif (w n df tStep qk0 qk1 : ℕ) : ℕ :=
  (n + 21 * w + 60) + 12 * tStep + (85 + 2 * df) * max qk0 qk1

/-- Per-kind integer potential budget for 1-stage `kiClose1Prog`. -/
@[expose] def ki1PerK (w n df : ℕ) (R : OracleRAMTransducer) (qKind : Fin 2 → ℕ) (k : Fin 2) : ℕ :=
  (n + 21 * w + 60) + 12 * (R.tStepK.getD k.val 0 + ramKindIO w n) + (85 + 2 * df) * qKind k

/-- Parametric integer total time requirement for `kiClose1Prog` (`≤ T_H`). -/
@[expose] def ki1TimeReq (w n df qFuel : ℕ) (counts : Fin 2 → ℕ) (R : OracleRAMTransducer)
    (qInit qFin : ℕ) (qKind : Fin 2 → ℕ) (subTimeBudget : ℕ) : ℕ :=
  (11 * wordsFor w ramWireMin + 40) + 12 * R.tInit + (85 + 2 * df) * qInit + subTimeBudget +
    min (qFuel * ki1PerUnif w n df R.tStep (qKind 0) (qKind 1))
      (counts 0 * ki1PerK w n df R qKind 0 + counts 1 * ki1PerK w n df R qKind 1) +
    12 * R.tFin + (85 + 2 * df) * qFin + 70

private theorem kiClose1_exec {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup} {In Out : Type}
    [BitCodec In] [BitCodec Out] {r_A w slotWords : ℕ} (j : Fin 8) (hj7 : j.val < 7)
    (G_geom : BankGeom w slotWords) {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (hInitP0 : ∀ m r, (∀ a < 4 * bankSz w, m a = 0) → (∀ k, r k = 0) → initP0 m r)
    {n qFuel cExec qInit qFin qPrimR qSigR qDdhR Sp₀ T_H outLen : ℕ} {counts qKind : Fin 2 → ℕ}
    (dOut : Out) (ws : TransducerWireSpec (keyIndSpec S) Ki1SrcSpec
      (SignalPqxdh.PrimBaseSpec + sigAndDdhSpec) In Unit Bool Out)
    (hGame : ws.game = keyIndGame S) (hCIn : ∀ x : In, ws.cIn.encode x = BitCodec.encode x)
    (hCAOut : ∀ b : Bool, ws.cAOut.encode b = [b]) (hCOut : ∀ bs, ws.cOut.decode bs = BitCodec.decode (α := Out) bs)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256) (hLenK : R.tStepK.length = 2)
    (sub : KiInnerSub (kiPrimEnv_sigDdh ℓ Pt) (fun _ => n) n (fun _ => True) Unit r_A w slotWords initP0 j.val)
    (hAInLen : sub.aInLen = 0)
    (hSubQB : IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n))) (sub.comp ())) (fun q => q matches .inr (.inl _)) cExec)
    (hChain : RAMHandleChainHaltsByKind ws R w RAMMacros.none 2 qFuel counts qInit qKind qFin
      n ramWireMin Sp₀ ki1SrcBud)
    (hOutPos : 1 ≤ outLen) (hOutLe : outLen ≤ 2)
    (hAbortDec : ∃ y rem, BitCodec.decode (α := Out) (List.replicate outLen false) = some (y, rem))
    (hInBank : 1 + wordsFor w ramWireMin ≤ bankSz w) (hSlotN : wordsFor w n ≤ slotWords) (hSp0 : Sp₀ ≤ bankSz w)
    (hFitN : Fits w n) (hFitQF : Fits w qFuel) (hFitC0 : Fits w (counts 0)) (hFitC1 : Fits w (counts 1))
    (hFitP : Fits w qPrimR) (hFitS : Fits w qSigR) (hFitD : Fits w qDdhR)
    (hFitCap0 : Fits w (qPrimR + cExec)) (hFitCap1 : Fits w cExec) (hSubCallFit : Fits w sub.numCallers)
    (hTInitBank : R.tInit ≤ bankSz w)
    (hTStepBank : ∀ k : Fin 2, 0 < counts k → min R.tStep (R.tStepK.getD k.val 0 + ramKindIO w n) ≤ bankSz w)
    (hTFinBank : R.tFin ≤ bankSz w) (hWTInit : w * R.tInit + 1 < 2 ^ w)
    (hWTStep : ∀ k : Fin 2, 0 < counts k → w * min R.tStep (R.tStepK.getD k.val 0 + ramKindIO w n) + 1 < 2 ^ w)
    (hWTFin : w * R.tFin + 1 < 2 ^ w)
    (hSitesI : (advQuerySitesAux 0 R.initP).length < 2 ^ w) (hSitesH : (advQuerySitesAux 0 R.handleP).length < 2 ^ w)
    (hSitesF : (advQuerySitesAux 0 R.finishP).length < 2 ^ w) (hnGe1 : 1 ≤ n)
    {df : ℕ} (hDfI : advDispFuel (advQuerySitesAux 0 R.initP).length ≤ df)
    (hDfH : advDispFuel (advQuerySitesAux 0 R.handleP).length ≤ df)
    (hDfF : advDispFuel (advQuerySitesAux 0 R.finishP).length ≤ df)
    (hTime : ki1TimeReq w n df qFuel counts R qInit qFin qKind sub.timeBudget ≤ T_H)
    (x : In) (hXLen : (BitCodec.encode x).length ≤ ramWireMin) {c₀ : KiCfg r_A}
    (hLoad : ramLoad w (RAMSnapshot.empty (linkRegs rChain r_A)) (BitCodec.encode x) = some c₀) :
    let p := kiClose1Prog w slotWords j R hr₀ sub.codeLen sub.entryOff sub.qRetOff sub.numCallers
      sub.mkCode sub.mkRetTargets n qFuel (counts 0) (counts 1) qPrimR qSigR qDdhR cExec outLen
    CoupPure (fun o_L o_sem => ∃ outBits c_end y' rem, o_L = some (outBits, c_end) ∧ c_end.time ≤ T_H ∧
        (∀ a ∈ c_end.touched, a < 15 * bankSz w) ∧ BitCodec.decode (α := Out) outBits = some (y', rem) ∧
        (∀ out, o_sem = some out → y' = out))
      (KiSimOut (Ki1OutSpec ℓ Pt) (ki1OutBud ℓ) w p T_H c₀)
      (mprimEval1Abort ℓ Pt dOut R w n qFuel counts ![qPrimR, 0, qSigR, qDdhR] (sub.comp ()) x) := by
  intro p
  let L : KiClose1Layout r_A w j R hr₀ sub.codeLen sub.numCallers := {}
  have hw64 := G_geom.hw_lo
  have hw0 : 0 < w := by pm_omega
  have hw2 : 2 ≤ w := by pm_omega
  have hPow := G_geom.pow_eq
  obtain ⟨hBank4Le, hStageEnd⟩ := ki_stageBank_bounds (w := w) j
  let Rel_final : Option (List Bool × KiCfg r_A) → Option Out → Prop :=
    fun o_L o_sem => ∃ outBits c_end y' rem, o_L = some (outBits, c_end) ∧ c_end.time ≤ T_H ∧
      (∀ a ∈ c_end.touched, a < 15 * bankSz w) ∧ BitCodec.decode (α := Out) outBits = some (y', rem) ∧
      (∀ out, o_sem = some out → y' = out)
  have hSegs := kiClose1Prog_segments (r_A := r_A) (w := w) (slotWords := slotWords) j R hr₀
    sub.codeLen sub.entryOff sub.qRetOff sub.numCallers sub.mkCode sub.mkRetTargets sub.hRetLen sub.hCodeLen
    n qFuel (counts 0) (counts 1) qPrimR qSigR qDdhR cExec outLen
  dsimp only at hSegs
  obtain ⟨hPBoot, hPSeg0, hPD0, hPHub, hPRouter, hPShl, hPPrep1, hPD1, hPShr, hPRetPh,
    hPChalPrep, hPD2, hPJmpRet, hPAbort, hPKiBoot, hPSub, hPInitU, hPInitEx, hPHEnt,
    hPHandU, hPHEx, hPDE1, hPDE2, hPDDef, hPLFin1, hPLFin2, hPFinU, hPFinEx⟩ := hSegs
  obtain ⟨hPHFuel, hPHKind, hPHLoadGQ, hPHSet⟩ := progAt_handleEntry j _ _ _ hPHEnt
  have hAbortCoup : ∀ (caps : Fin 4 → ℕ) (c_ab : KiCfg r_A),
      GlobalStateInv w c_ab → c_ab.pc = L.abortPC → c_ab.time + 5 ≤ T_H →
      CoupPureQB4 (fun cls => liftPred (clsPredFourSum2 cls)) Rel_final caps
        (KiSimOut (Ki1OutSpec ℓ Pt) (ki1OutBud ℓ) w p T_H c_ab) (pure none) := fun caps c_ab hGAb hpcAb hTAb => by
    obtain ⟨c_end, hExAb, htEnd, _, hTcEnd, _, _⟩ :=
      kiAbortCode_exec (spec := Ki1OutSpec ℓ Pt) G_geom hOutPos hOutLe hPAbort c_ab hpcAb hGAb hTAb
    dsimp only [KiSimOut]; rw [hExAb, simulateQ_pure]; obtain ⟨y', rem, hDecAb⟩ := hAbortDec
    exact CoupPureQB4.pure ⟨List.replicate outLen false, c_end, y', rem, rfl, by pm_omega, hTcEnd, hDecAb, fun _ h => by cases h⟩
  have hHubCtx := kiClose_hubCtx_mk (T := T_H) (by decide) G_geom (sub.hRetLen L.subBasePC) hSubCallFit hPD0 hPHub
  let finRes := 12 * R.tFin + (85 + 2 * df) * qFin + 45
  let remPot : ℕ → (Fin 2 → ℕ) → ℕ := fun fuel kRem =>
    min (fuel * ki1PerUnif w n df R.tStep (qKind 0) (qKind 1))
      (kRem 0 * ki1PerK w n df R qKind 0 + kRem 1 * ki1PerK w n df R qKind 1)
  let parentReserve : Ki1State R.r → ℕ := fun st => remPot st.1 st.2.1 + finRes
  let Ki1ParentInv : Ki1State R.r → KiCfg r_A → Prop := fun st c =>
    KiCloseParentCore w qFuel qPrimR counts j hr₀ st c ∧
    c.data.regs regKiSigRem = st.2.2.1 2 ∧ c.data.regs regKiDdhRem = st.2.2.1 3 ∧
    st.2.2.1 2 ≤ qSigR ∧ st.2.2.1 3 ≤ qDdhR ∧
    RAMHandleLoopHaltsByKind ws R w RAMMacros.none 2 qKind qFin n Sp₀ ki1SrcBud st.1 st.2.1 st.2.2.2
  have hParentPres : ∀ {st : Ki1State R.r} {c₁ c₂ : KiCfg r_A},
      Ki1ParentInv st c₁ → (∀ rg, KiSavedAbove j.val rg → c₂.data.regs rg = c₁.data.regs rg) →
      (∀ addr, IsSavedMemAbove w slotWords j.val addr → c₂.data.mem addr = c₁.data.mem addr) →
      Ki1ParentInv st c₂ := fun ⟨hCore, hSR, hDR, hSRL, hDRL, hLoop⟩ hRg hMm => by
    obtain ⟨hKi, _, _⟩ := kiClose_savedAbove_base (slotWords := slotWords) j hj7 hr₀ hRg hMm
    exact ⟨hCore.of_savedAbove hj7 hRg hMm, (hKi ⟨4, by decide⟩).trans hSR, (hKi ⟨5, by decide⟩).trans hDR, hSRL, hDRL, hLoop⟩
  have hParentFrame : ∀ {st : Ki1State R.r} {c₁ c₂ : KiCfg r_A},
      Ki1ParentInv st c₁ → (∀ rg, rg ≠ sBit j → c₂.data.regs rg = c₁.data.regs rg) →
      c₂.data.mem = c₁.data.mem → Ki1ParentInv st c₂ := fun ⟨hCore, hSR, hDR, hSRL, hDRL, hLoop⟩ hFr hMemEq =>
    ⟨hCore.of_frame (fun rg hrg => hFr rg (by
      rcases hrg with hL | ⟨i, rfl⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
        rcases hL with rfl | rfl | rfl | rfl <;> ki1_ne
      · ki1_ne)) (fun u _ => congrFun hMemEq _),
     (hFr _ (by ki1_ne)).trans hSR, (hFr _ (by ki1_ne)).trans hDR, hSRL, hDRL, hLoop⟩
  have hRunLoadFin : ∀ (b : Bool) (st : Ki1State R.r) (caps : Fin 4 → ℕ) (c_lf : KiCfg r_A),
      GlobalStateInv w c_lf → Ki1ParentInv st c_lf → (∀ cls : Fin 4, c_lf.data.regs (capReg cls) = caps cls) →
      c_lf.pc = L.loadFinPC → c_lf.data.regs (sBit j) = (if b then 1 else 0) →
      c_lf.time + 12 * R.tFin + (85 + 2 * df) * qFin + 35 ≤ T_H →
      CoupPureQB4 (fun cls => liftPred (clsPredFourSum2 cls)) Rel_final caps
        (KiSimOut (Ki1OutSpec ℓ Pt) (ki1OutBud ℓ) w p T_H c_lf) (ki1AbortFinish ℓ Pt dOut R w b st) := by
    intro b st caps c_lf hGLF ⟨⟨_, _, _, hPR, _, _, _, hPRL, hRegs, hMem, _, hFits⟩, hSR, hDR, hSRL, hDRL, hLoop⟩ hCapLF hpcLF hBitLF hTimeLF
    have hFinHalts : RAMPhaseHaltsAt Ki1SrcSpec w RAMMacros.none R.finishP R.tFin qFin Sp₀ ki1SrcBud
        (fun outBits snap' => (∀ a ∈ snap'.touched, a < Sp₀) ∧ (∃ out tail, ws.cOut.decode outBits = some (out, tail))) st.2.2.2 [b] := by
      have hB : (ws.cAOut.encode b).length ≤ n := by rw [hCAOut b]; simp [hnGe1]
      have h0 := match st.1, hLoop with | 0, h => h b hB | _ + 1, h => h.1 b hB; rwa [hCAOut b] at h0
    obtain ⟨c3, hs3, hG3, hpc3, hBk3, hPh3, hMem1, ht3, hFr3⟩ :=
      kiClose_loadBoolAndSetPh2_exec (spec := Ki1OutSpec ℓ Pt) (maxTime := T_H)
        j G_geom hPLFin1 hPLFin2 (by dsimp [L]) st.2.2.2 b c_lf hpcLF hGLF hBitLF hMem (by pm_omega)
    dsimp only [KiSimOut]; rw [hs3]; unfold ki1AbortFinish
    have hRes := ki1Phase_exec (ℓ := ℓ) (Pt := Pt) (maxTime := T_H) j G_geom R hr₀
      sub.codeLen sub.numCallers 2 R.finishP L.finPC L.finExitPC R.tFin qFin Sp₀ df 25 _
      Rel_final (pure none) (fun outBits _ _ => pure (some (decodeOrDefault dOut outBits))) (fun _ => pure none) L rfl
      ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ⟨rfl, rfl, rfl⟩⟩
      hDfF hSitesF hTFinBank hWTFin le_rfl hPFinU hPRouter hPShl hPPrep1 hPD1 hPShr hPRetPh hPChalPrep hPD2 hPJmpRet hAbortCoup
      st.2.2.2 [b] st.2.2.1 caps c3 hFits (by simp only [List.length_singleton]; exact ki_fits_of_lt_64 hw64 (by decide))
      (by rw [packBits_length hw0, List.length_singleton]
          have : wordsFor w 1 = 1 := by unfold wordsFor; simp only [show w ≠ 0 by pm_omega, ↓reduceIte, Nat.add_sub_cancel_left]; exact Nat.div_self hw0
          have := G_geom.bank_ge_four; pm_omega)
      (fun _ _ hp a ha => lt_of_lt_of_le (hp.1 a ha) hSp0) hFinHalts hG3 hpc3 hBk3 hPh3
      ((hFr3 _ (by ki1_nm)).trans hPR) ((hFr3 _ (by ki1_nm)).trans hSR) ((hFr3 _ (by ki1_nm)).trans hDR)
      (by unfold Fits at hFitP ⊢; pm_omega) (by unfold Fits at hFitS ⊢; pm_omega) (by unfold Fits at hFitD ⊢; pm_omega)
      (fun cls => (hFr3 _ (by ki1_nm)).trans (hCapLF cls)) (fun i => (hFr3 _ (by ki1_nm)).trans (hRegs i)) hMem1 (by pm_omega)
      (fun outBits _ _ _ c_ex hPostEx _ _ _ _ hGEx hpcEx _ _ _ _ _ _ hALEx _ hAPEnd hUnpEx _ _ _ _ hTimeEx => by
        obtain ⟨cEnd, hsH, _, htEnd, hTcEnd⟩ := kiClose_haltRegAPtr_exec (spec := Ki1OutSpec ℓ Pt) (maxTime := T_H) j G_geom
          (by rw [hpcEx]; simpa using hPFinEx 0 (by simp)) hGEx hALEx hAPEnd hUnpEx (by pm_omega)
        dsimp only [KiSimOut]; rw [hsH, simulateQ_pure]; obtain ⟨y', rem, hDecOut⟩ := hPostEx.2; rw [hCOut] at hDecOut
        exact CoupPureQB4.pure ⟨outBits, cEnd, y', rem, rfl, htEnd, hTcEnd, hDecOut,
          fun out hEq => by injection hEq with hEq'; rw [← hEq']; unfold decodeOrDefault; rw [hDecOut]⟩)
    convert hRes using 2; funext res _; cases res <;> rfl
  obtain ⟨c_init, hsBoot, hGInit, hpcInit, _, htInit, hExAt, hBkI, hPhI, hCapI, hFA0, hFR0, hMemI, hMemOutI⟩ :=
    kiClose_boot1_exec (spec := Ki1OutSpec ℓ Pt) (maxTime := T_H) j G_geom
      (ki1BootPairs qFuel (counts 0) (counts 1) qPrimR qSigR qDdhR) (by simp [ki1BootPairs])
      (ki_nodup_of_val_map (by simp only [ki1BootPairs]; ki1_reg_val))
      (fun kv hkv => by
        simp only [ki1BootPairs, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl <;> ki1_reg_val)
      (fun kv hkv => by
        simp only [ki1BootPairs, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      hPBoot hPSeg0 hPKiBoot hFitCap0 hFitCap1 hFitS hFitD hInBank hXLen hLoad (by unfold ki1TimeReq at hTime; pm_omega)
  have hFlI : c_init.data.regs regKiFuel = qFuel := hExAt 0 (by simp [ki1BootPairs])
  have hR0I : c_init.data.regs regKiRem0 = counts 0 := hExAt 1 (by simp [ki1BootPairs])
  have hR1I : c_init.data.regs regKiRem1 = counts 1 := hExAt 2 (by simp [ki1BootPairs])
  have hPRI : c_init.data.regs regKiPrimRem = qPrimR := hExAt 3 (by simp [ki1BootPairs])
  have hSRI : c_init.data.regs regKiSigRem = qSigR := hExAt 4 (by simp [ki1BootPairs])
  have hDRI : c_init.data.regs regKiDdhRem = qDdhR := hExAt 5 (by simp [ki1BootPairs])
  have hInitHalt : RAMPhaseHaltsAt Ki1SrcSpec w RAMMacros.none R.initP R.tInit qInit Sp₀ ki1SrcBud
      (fun outBits snap₀ => (∀ a ∈ snap₀.touched, a < Sp₀) ∧ (∃ a tail, ws.cAIn.decode outBits = some (a, tail)) ∧
        RAMHandleLoopHaltsByKind ws R w RAMMacros.none 2 qKind qFin n Sp₀ ki1SrcBud qFuel counts snap₀)
      (RAMSnapshot.empty R.r) (BitCodec.encode x) := by
    have h0 := hChain x (by rw [hCIn x]; exact hXLen); rwa [hCIn x] at h0
  refine (?_ : CoupPureQB4 (fun cls => liftPred (clsPredFourSum2 cls)) Rel_final ![qPrimR + cExec, cExec, qSigR, qDdhR]
      (KiSimOut (Ki1OutSpec ℓ Pt) (ki1OutBud ℓ) w p T_H c₀)
      (mprimEval1Abort ℓ Pt dOut R w n qFuel counts ![qPrimR, 0, qSigR, qDdhR] (sub.comp ()) x))
    (isQueryBoundP_mprimEval1Abort ℓ Pt dOut R w n qFuel cExec counts qPrimR qSigR qDdhR (sub.comp ()) x hSubQB)
  dsimp only [KiSimOut]; rw [hsBoot]; unfold mprimEval1Abort
  refine ki1Phase_exec (ℓ := ℓ) (Pt := Pt) (maxTime := T_H) j G_geom R hr₀
    sub.codeLen sub.numCallers 0 R.initP L.initPC L.initExitPC R.tInit qInit Sp₀ df
    (sub.timeBudget + parentReserve (qFuel, counts, ![qPrimR, 0, qSigR, qDdhR], RAMSnapshot.empty R.r) + 25) _
    Rel_final (pure none)
    (fun _ c_i rCaps₁ => kiFold (kiPrimEnv_sigDdh ℓ Pt).simMPrim (ki1AbortStepGame ℓ Pt dOut R w n)
      (ki1AbortFinish ℓ Pt dOut R w) (sub.comp ()) (qFuel, counts, rCaps₁, ⟨c_i.data, c_i.touched⟩))
    (fun _ => pure none) L rfl ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    hDfI hSitesI hTInitBank hWTInit (by pm_omega)
    hPInitU hPRouter hPShl hPPrep1 hPD1 hPShr hPRetPh hPChalPrep hPD2 hPJmpRet hAbortCoup
    (RAMSnapshot.empty R.r) (BitCodec.encode x) ![qPrimR, 0, qSigR, qDdhR] ![qPrimR + cExec, cExec, qSigR, qDdhR] c_init
    (ramDataFits_empty w R.r) (by have : ramWireMin < 2 ^ 64 := by unfold ramWireMin; decide
                                  exact ki_fits_of_lt_64 hw64 (by pm_omega))
    (by rw [packBits_length hw0]; have := wordsFor_mono w hXLen; pm_omega)
    (fun _ _ hp a ha => lt_of_lt_of_le (hp.1 a ha) hSp0)
    hInitHalt hGInit hpcInit hBkI hPhI hPRI hSRI hDRI hFitP hFitS hFitD hCapI
    (fun i => hFR0 (embStage j hr₀ i) (by unfold embStage; dsimp; pm_omega)) hMemI
    (by dsimp [parentReserve, remPot, finRes]; unfold ki1TimeReq at hTime; pm_omega)
    (fun _ c_i rCaps₁ caps₁ c_ex0 hPost0 _ _ hTcI0 hFitsI0 hGEx0 hpcEx0 _
        hPR_0 hSR_0 hDR_0 hLeR0 hCap0 _ _ _ _ hRegs0 hMem0 hFr0 hMemOut0 hTime0 => by
      let c_sub : KiCfg r_A := ⟨L.subBasePC + sub.entryOff, c_ex0.data, c_ex0.time + 1, c_ex0.queries, c_ex0.touched⟩
      have dJmp : DetNonQuery w p T_H c_ex0 c_sub := dnq_jump c_ex0 (by rw [hpcEx0]; simpa using hPInitEx 0 (by simp)) (by pm_omega)
      dsimp only [KiSimOut]; rw [dJmp.ramExec_eq (spec := Ki1OutSpec ℓ Pt)]
      have hSubInitBelow : InitBelow w initP0 j.val c_sub := by
        have hMemLow : ∀ a < stageBank w j, c_sub.data.mem a = 0 := fun a ha =>
          (hMemOut0 a (Or.inl ha) (Or.inl (by unfold hubBuf1Addr; pm_omega))).trans (hMemOutI a (Or.inl ha))
        exact ⟨hInitP0 _ _ (fun a ha => hMemLow a (by pm_omega))
            (fun k => (kiClose_saved_of_pres hFr0 (by ki1_reg_val) hj7 (Or.inl ⟨k, rfl⟩)).trans (hFA0 k)),
          fun a _ h2 => hMemLow a h2,
          fun i h1 h2 => (kiClose_saved_of_pres hFr0 (by ki1_reg_val) hj7 (Or.inr ⟨i, Or.inr ⟨h1, h2⟩, rfl⟩)).trans (hFR0 i (by pm_omega))⟩
      have hSubParent0 : Ki1ParentInv (qFuel, counts, rCaps₁, ⟨c_i.data, c_i.touched⟩) c_sub :=
        ⟨⟨(kiClose_fR_of_pres hFr0 100 (by decide) (by decide) (by decide) (by decide) (by decide) (by ki1_nm)).trans hFlI,
          (kiClose_fR_of_pres hFr0 101 (by decide) (by decide) (by decide) (by decide) (by decide) (by ki1_nm)).trans hR0I,
          (kiClose_fR_of_pres hFr0 102 (by decide) (by decide) (by decide) (by decide) (by decide) (by ki1_nm)).trans hR1I,
          hPR_0, le_refl _, le_refl _, le_refl _, hLeR0.1, hRegs0, hMem0, hTcI0, hFitsI0⟩,
         hSR_0, hDR_0, hLeR0.2.1, hLeR0.2.2, hPost0.2.2⟩
      refine sub.execStart (extraRets := []) (p := p) (maxTime := T_H) (abortPC := L.abortPC)
        (dPC := L.dPC₀) (faultPC := L.abortPC) (basePC := L.subBasePC)
        (qUpPC := L.handleEntryPC) (hDonePC := L.doneEntryPC)
        (modeSpec_fourSum2 primSpec (sessPrimSpec ℓ Pt) sigOracleSpec gapDhOracleSpec hw2)
        hHubCtx (by simpa using hSubCallFit) (by dsimp only [kiPrimEnv_sigDdh, L]; exact hPSub)
        Rel_final parentReserve Ki1ParentInv hParentPres
        (ki1AbortStepGame ℓ Pt dOut R w n) (ki1AbortFinish ℓ Pt dOut R w)
        (fun kq _ st caps_u bRem _ c_up K_after _ hKqFit hGUp hPUp _ hCapUp hpcUp hOPUp hOLUp hUnpUp hTimeUp hRet => by
          rcases st with ⟨fuel, kRem, rCaps, snap⟩
          have ⟨⟨hFlu, hR0u, hR1u, hPRu, hFlLu, hR0Lu, hR1Lu, hPRLu, hRegsu, hMemu, _, hFitsu⟩,
            hSRu, hDRu, hSRLu, hDRLu, hLoopu⟩ := hPUp
          cases fuel with
          | zero =>
              dsimp only [ki1AbortStepGame]
              obtain ⟨c_lf, hsLF, hGLF, hpcLF, hBitLF, hMemLF, _, hFrLF⟩ :=
                kiClose_fuel0_exec (spec := Ki1OutSpec ℓ Pt) (maxTime := T_H)
                  j hPHFuel hPDDef (by dsimp [L]) c_up hGUp hpcUp hFlu (by dsimp [parentReserve, finRes] at hTimeUp; pm_omega)
              dsimp only [KiSimOut]; rw [hsLF]
              exact hRunLoadFin false (0, kRem, rCaps, snap) caps_u c_lf hGLF (hParentFrame hPUp hFrLF hMemLF)
                (fun cls => (hFrLF _ (by ki1_ne)).trans (hCapUp cls)) hpcLF hBitLF
                (by dsimp [parentReserve, finRes] at hTimeUp; pm_omega)
          | succ fuel' =>
              dsimp only [ki1AbortStepGame]
              have hPrefH := kiClose_handlePrefix_exec (spec := Ki1OutSpec ℓ Pt) (maxTime := T_H) (counts := counts)
                j G_geom hPHFuel hPHKind hPHLoadGQ hPHSet (by dsimp [L]) hSlotN hFitN hFitQF hFitC0 hFitC1
                hKqFit hFlLu hR0Lu hR1Lu c_up hGUp hpcUp hFlu hR0u hR1u hOPUp hOLUp hUnpUp
                (by dsimp [parentReserve, finRes] at hTimeUp; pm_omega)
                (fun hPos => by
                  have hPD := kiClose_potDrop (w := w) (n := n) (df := df) (tStep := R.tStep)
                    (tK := R.tStepK) (qK := qKind) (cF := 1) (fuel' := fuel') (kRem := kRem) hLenK hKqFit hPos
                  simp only [Nat.one_mul] at hPD
                  dsimp [parentReserve, remPot, finRes, ki1PerUnif, ki1PerK] at hTimeUp hPD; pm_omega)
              split_ifs with hKZ
              · simp only [hKZ, ↓reduceIte] at hPrefH; obtain ⟨c_ab, hsAb, hGAb, hpcAb, _, _⟩ := hPrefH
                dsimp only [KiSimOut]; rw [hsAb]
                exact hAbortCoup caps_u c_ab hGAb hpcAb (by dsimp [parentReserve, finRes] at hTimeUp; pm_omega)
              · simp only [hKZ, ↓reduceIte] at hPrefH
                obtain ⟨c_hStart, hsH, hGHStart, hpcH, htH, hBkH, hPhH, hKiFStart, hKiR0Start, hKiR1Start, hMemH0, hMemOutH0, hFrHStart⟩ := hPrefH
                let k := keyIndQueryKind kq; let kRem' := Function.update kRem k (kRem k - 1)
                have hStepLeU := stepFuel_le_tStep w R.tStep R.tStepK (keyIndGame S) kq
                have hStepLeK := stepFuel_le_perKind2 R.tStep R.tStepK w n hLenK hKqFit
                have hCntPos := kiClose_cntPos_of_rem hR0Lu hR1Lu hKZ
                have hPotDrop := kiClose_potDrop (w := w) (n := n) (df := df) (tStep := R.tStep)
                  (tK := R.tStepK) (qK := qKind) (cF := 1) (fuel' := fuel') (kRem := kRem) hLenK hKqFit hKZ
                simp only [Nat.one_mul] at hPotDrop
                have hHandHalt : RAMPhaseHaltsAt Ki1SrcSpec w RAMMacros.none
                    R.handleP (stepFuel w R.tStep R.tStepK (keyIndGame S) kq) (qKind k) Sp₀ ki1SrcBud
                    (fun outBits snap' => (∀ a ∈ snap'.touched, a < Sp₀) ∧ outBits = BitCodec.encode ((keyIndGame S).decR kq outBits) ∧
                      RAMHandleLoopHaltsByKind ws R w RAMMacros.none 2 qKind qFin n Sp₀ ki1SrcBud fuel' kRem' snap')
                    snap (BitCodec.encode kq) := by
                  have h0 := hLoopu.2 kq k (by rw [hGame]; rfl) (by dsimp only [k]; pm_omega) (by rw [hGame]; exact hKqFit)
                  simpa only [hGame, kRem', k, keyIndGame, nativeGameCodec] using h0
                dsimp only [KiSimOut]; rw [hsH]
                refine ki1Phase_exec (ℓ := ℓ) (Pt := Pt) (maxTime := T_H) j G_geom R hr₀
                  sub.codeLen sub.numCallers 1 R.handleP L.handlePC L.handleExitPC
                  (stepFuel w R.tStep R.tStepK (keyIndGame S) kq) (qKind k) Sp₀ df
                  (bRem + parentReserve (fuel', kRem', rCaps, snap) + 25) _ Rel_final (pure none)
                  (fun outBits c_end rCaps' => if hLen : outBits.length ≤ n then
                    if hEnc : outBits = BitCodec.encode ((keyIndGame S).decR kq outBits) then
                      K_after ⟨(keyIndGame S).decR kq outBits, shortAnsAt_keyInd_of_enc hLen hEnc⟩
                        (fuel', kRem', rCaps', ⟨c_end.data, c_end.touched⟩)
                    else pure none else pure none)
                  (fun _ => pure none) L rfl ⟨fun h => absurd h (by decide), fun _ => ⟨rfl, rfl, rfl⟩, fun h => absurd h (by decide)⟩
                  hDfH hSitesH (le_trans (le_min hStepLeU hStepLeK) (hTStepBank k hCntPos))
                  (lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left w (le_min hStepLeU hStepLeK)) 1) (hWTStep k hCntPos)) (by pm_omega)
                  hPHandU hPRouter hPShl hPPrep1 hPD1 hPShr hPRetPh hPChalPrep hPD2 hPJmpRet hAbortCoup
                  snap (BitCodec.encode kq) rCaps caps_u c_hStart hFitsu (by unfold Fits at hFitN ⊢; pm_omega)
                  (by rw [packBits_length hw0]; have := wordsFor_mono w hKqFit; have := G_geom.hSlot_fit; have := G_geom.hSlot_lo; pm_omega)
                  (fun _ _ hp a ha => lt_of_lt_of_le (hp.1 a ha) hSp0) hHandHalt hGHStart hpcH hBkH hPhH
                  ((hFrHStart _ (by ki1_nm)).trans hPRu) ((hFrHStart _ (by ki1_nm)).trans hSRu) ((hFrHStart _ (by ki1_nm)).trans hDRu)
                  (lt_of_le_of_lt hPRLu hFitP) (lt_of_le_of_lt hSRLu hFitS) (lt_of_le_of_lt hDRLu hFitD)
                  (fun cls => (hFrHStart _ (by ki1_nm)).trans (hCapUp cls)) (fun i => (hFrHStart _ (by ki1_nm)).trans (hRegsu i))
                  (kiClose_stageMem_write j _ hMemH0 hMemu)
                  (by dsimp [parentReserve, remPot, finRes, ki1PerUnif, ki1PerK, kRem', k] at hTimeUp hPotDrop ⊢; pm_omega)
                  (fun outBits c_end rCaps' caps' c_ex hPostH _ _ hTcH hFitsH hGEx hpcEx _
                      hPRH hSRH hDRH hLeRH hCapH hALH hAPGeH hAPEndH hUnpH hRegsH hMemH hFrH hMemOutH hTimeH => by
                    have hCLJ := kiClose_checkLenJump_exec (spec := Ki1OutSpec ℓ Pt) (maxTime := T_H) hPHEx hFitN c_ex hGEx hpcEx hALH (by pm_omega)
                    by_cases hLen : outBits.length ≤ n
                    · simp only [hLen, ↓reduceIte] at hCLJ
                      obtain ⟨cRet, hsRet, hGRet, hpcRet, hMemRet, htRet, hFrRet⟩ := hCLJ
                      simp only [hLen, eq_true hPostH.2.1, ↓reduceDIte]; dsimp only [KiSimOut]; rw [hsRet]
                      have hPRet : Ki1ParentInv (fuel', kRem', rCaps', ⟨c_end.data, c_end.touched⟩) cRet :=
                        ⟨⟨(hFrRet _ (by ki1_ne)).trans ((kiClose_fR_of_pres hFrH 100 (by decide) (by decide) (by decide) (by decide) (by decide) (by ki1_nm)).trans hKiFStart),
                          (hFrRet _ (by ki1_ne)).trans ((kiClose_fR_of_pres hFrH 101 (by decide) (by decide) (by decide) (by decide) (by decide) (by ki1_nm)).trans hKiR0Start),
                          (hFrRet _ (by ki1_ne)).trans ((kiClose_fR_of_pres hFrH 102 (by decide) (by decide) (by decide) (by decide) (by decide) (by ki1_nm)).trans hKiR1Start),
                          (hFrRet _ (by ki1_ne)).trans hPRH, by pm_omega, update_sub1_le hR0Lu hR1Lu, update_sub1_le hR0Lu hR1Lu,
                          le_trans hLeRH.1 hPRLu, fun i => (hFrRet _ (by ki1_ne)).trans (hRegsH i),
                          fun u hu => by rw [hMemRet]; exact hMemH u hu, hTcH, hFitsH⟩,
                         (hFrRet _ (by ki1_ne)).trans hSRH, (hFrRet _ (by ki1_ne)).trans hDRH,
                         le_trans hLeRH.2.1 hSRLu, le_trans hLeRH.2.2 hDRLu, hPostH.2.2⟩
                      refine hRet ⟨(keyIndGame S).decR kq outBits, shortAnsAt_keyInd_of_enc hLen hPostH.2.1⟩
                        outBits (fuel', kRem', rCaps', ⟨c_end.data, c_end.touched⟩) caps' cRet
                        (by change BitCodec.encode kq ++ BitCodec.encode ((keyIndGame S).decR kq outBits) = _; rw [← hPostH.2.1])
                        hLen hGRet hPRet (fun cls => (hFrRet _ (by ki1_ne)).trans (hCapH cls))
                        hpcRet ((hFrRet _ (by ki1_ne)).trans hALH)
                        (by rw [hMemRet, hFrRet _ (by ki1_ne)]; exact hUnpH)
                        (by rw [hFrRet _ (by ki1_ne)]; exact hAPGeH)
                        (Or.inl (by rw [hFrRet _ (by ki1_ne)]; pm_omega))
                        (fun rg hS => (hFrRet rg (isSavedBelow_ne_sys hS 16 (by decide))).trans
                          ((kiClose_saved_of_pres hFrH (by ki1_reg_val) hj7 hS).trans
                            (hFrHStart rg (kiClose_isSavedBelow_not_handlePref hj7 hS))))
                        (fun addr hSM => by
                          rw [hMemRet]; exact (hMemOutH addr (isSavedMemBelow_not_stageBank j (le_refl _) hSM)
                            (isSavedMemBelow_not_hub (by pm_omega) hSM)).trans
                            (hMemOutH0 addr (isSavedMemBelow_not_stageBank j (le_refl _) hSM)))
                        (by dsimp [parentReserve] at hTimeH ⊢; pm_omega)
                    · simp only [hLen, ↓reduceIte] at hCLJ; obtain ⟨c_ab, hsAb, hGAb, hpcAb, _, htAb, _⟩ := hCLJ
                      simp only [hLen, ↓reduceDIte]; dsimp only [KiSimOut]; rw [hsAb]
                      exact hAbortCoup caps' c_ab hGAb hpcAb (by pm_omega)))
        (fun b st caps_d c_done hGDone hPDone hCapDone hpcDone _ hIcoAP hDecB hTimeDone => by
          obtain ⟨c_lf, hsLF, hGLF, hpcLF, hBitLF, hMemLF, _, hFrLF⟩ :=
            kiClose_doneExit_exec (spec := Ki1OutSpec ℓ Pt) (maxTime := T_H)
              j G_geom hPDE1 hPDE2 c_done hGDone hpcDone hIcoAP hDecB (by dsimp [parentReserve, finRes] at hTimeDone; pm_omega)
          dsimp only [KiSimOut]; rw [hsLF]
          exact hRunLoadFin b st caps_d c_lf hGLF (hParentFrame hPDone hFrLF hMemLF)
            (fun cls => (hFrLF _ (by ki1_ne)).trans (hCapDone cls)) hpcLF hBitLF
            (by dsimp [parentReserve, finRes] at hTimeDone; pm_omega))
        () (qFuel, counts, rCaps₁, ⟨c_i.data, c_i.touched⟩) caps₁ c_sub
        ⟨hGEx0.hZero, hGEx0.hOne, hGEx0.hW, hGEx0.hMemFits, hGEx0.hTouched, hGEx0.hCapsFit⟩
        hSubInitBelow hSubParent0 hCap0 rfl (by rw [hAInLen, unpackWords_zero]; rfl)
        (by dsimp [c_sub, parentReserve] at hTime0 ⊢; pm_omega))

/-- Shared parameter bundle for `flatLink_gapSig_mprim` and `flatLink_gapDh_mprim`. -/
structure Ki1CloseCtx {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    [Inhabited Pt] {S : Setup} (MP : ModelPrimBundle ℓ Pt) {r_A w slotWords : ℕ} (j : Fin 8)
    (G_geom : BankGeom w slotWords) (initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop)
    (b : QueryBudget) (n cAdvK cExec q_prim q_sig q_ddh T_H df : ℕ)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (B : BoundedAdv (KeyIndAdversary S) b)
    (g_B : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool)
    (sub : KiInnerSub (kiPrimEnv_sigDdh ℓ Pt) (G := keyIndSpec S) (fun _ => n) n (fun _ => True) Unit r_A w slotWords initP0 j.val) : Prop where
  hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512
  hP : CryptoWellFormedPrimitivesδ MP.P
  hSpqr : SpqrOutBounded MP.P
  hj7 : j.val < 7
  hInitP0 : ∀ m r, (∀ a < 4 * bankSz w, m a = 0) → (∀ k, r k = 0) → initP0 m r
  hcExec : cExec ≤ cAdvK
  hFitB : AllQueriesFit n B.1.run
  hSimB : B.1.run = simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) g_B
  hAInLen : sub.aInLen = 0
  hEqSub : eqOnAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)) (sub.comp ()) g_B
  hSubQB : IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
    (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n))) (sub.comp ())) (fun q => q matches .inr (.inl _)) cExec
  hInBank : 1 + wordsFor w ramWireMin ≤ bankSz w
  hSlotN : wordsFor w n ≤ slotWords
  hnMin : ramWireMin ≤ n
  hFitN : Fits w n
  hFitQF : Fits w b.q_total
  hFitC0 : Fits w (keyIndKindCounts b 0)
  hFitC1 : Fits w (keyIndKindCounts b 1)
  hFitP : Fits w q_prim
  hFitS : Fits w q_sig
  hFitD : Fits w q_ddh
  hFitCap0 : Fits w (q_prim + cExec)
  hFitCap1 : Fits w cExec
  hSubCallFit : Fits w sub.numCallers
  hSubCall64 : sub.numCallers < 2 ^ 64
  hTInitBank : R.tInit ≤ bankSz w
  hTStepBank : ∀ k : Fin 2, 0 < keyIndKindCounts b k → min R.tStep (R.tStepK.getD k.val 0 + ramKindIO w n) ≤ bankSz w
  hTFinBank : R.tFin ≤ bankSz w
  hWTInit : w * R.tInit + 1 < 2 ^ w
  hWTStep : ∀ k : Fin 2, 0 < keyIndKindCounts b k → w * min R.tStep (R.tStepK.getD k.val 0 + ramKindIO w n) + 1 < 2 ^ w
  hWTFin : w * R.tFin + 1 < 2 ^ w
  hSitesI : (advQuerySitesAux 0 R.initP).length < 2 ^ w
  hSitesH : (advQuerySitesAux 0 R.handleP).length < 2 ^ w
  hSitesF : (advQuerySitesAux 0 R.finishP).length < 2 ^ w
  hEndSmall : 8 + queryDispatchLen .fourSum2 + (448 + 2 * sub.numCallers) + 94 + queryDispatchLen .fourSum2 + 83 +
    queryDispatchLen .fourSum2 + 34 + sub.codeLen + stageUnitLen2 r_A j hr₀ R.initP + 55 +
    stageUnitLen2 r_A j hr₀ R.handleP + 16 + stageUnitLen2 r_A j hr₀ R.finishP + 20 < immCapC
  hSpBank : ∀ T_u T_s, 2 * T_u + 64 ≤ pqxdhRAMTime S b (keyIndNIO n) →
    2 * T_s + 64 ≤ pqxdhRAMTimeSplit S b b.q_ro (keyIndNIO n) → min T_u T_s + keyIndNIO n + 2 ≤ bankSz w
  hDfI : advDispFuel (advQuerySitesAux 0 R.initP).length ≤ df
  hDfH : advDispFuel (advQuerySitesAux 0 R.handleP).length ≤ df
  hDfF : advDispFuel (advQuerySitesAux 0 R.finishP).length ≤ df
  hTime : ∀ T_u T_s qInit qFin (qKind : Fin 2 → ℕ),
    2 * T_u + 16 * (qInit + b.q_total * max (qKind 0) (qKind 1) + qFin) + 64 ≤ pqxdhRAMTime S b (keyIndNIO n) →
    2 * T_s + 16 * (qInit + keyIndKindCounts b 0 * qKind 0 + keyIndKindCounts b 1 * qKind 1 + qFin) + 64 ≤ pqxdhRAMTimeSplit S b b.q_ro (keyIndNIO n) →
    R.tInit + b.q_total * R.tStep + R.tFin ≤ T_u → RAMKindBudget R w n 2 (keyIndKindCounts b) T_s →
    ki1TimeReq w n df b.q_total (keyIndKindCounts b) R qInit qFin qKind sub.timeBudget ≤ T_H

private theorem flatLink_ki1_core {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {S : Setup} {MP : ModelPrimBundle ℓ Pt}
    {In Out : Type} [BitCodec In] [BitCodec Out] {r_A w slotWords : ℕ} (j : Fin 8)
    (G_geom : BankGeom w slotWords) {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    {b : QueryBudget} {D_ki n cAdvK cExec qPrimR qSigR qDdhR T_H df outLen : ℕ} (dOut : Out)
    {honestIn : In → Prop} {chalPreds : Fin 3 → Ki1SrcSpec.Domain → Bool} {chalCaps : Fin 3 → ℕ}
    (hPredMap : (∃ i0 : Fin 3, (∀ q, ki1SrcCls q = 0 → chalPreds i0 q = true) ∧ chalCaps i0 ≤ qPrimR) ∧
      (∃ i2 : Fin 3, (∀ q, ki1SrcCls q = 2 → chalPreds i2 q = true) ∧ chalCaps i2 ≤ qSigR) ∧
      (∃ i3 : Fin 3, (∀ q, ki1SrcCls q = 3 → chalPreds i3 q = true) ∧ chalCaps i3 ≤ qDdhR))
    (ws : TransducerWireSpec (keyIndSpec S) Ki1SrcSpec (SignalPqxdh.PrimBaseSpec + sigAndDdhSpec) In Unit Bool Out)
    (hGame : ws.game = keyIndGame S) (hCIn : ∀ x : In, ws.cIn.encode x = BitCodec.encode x)
    (hCAOut : ∀ b' : Bool, ws.cAOut.encode b' = [b']) (hCAOutDef : ws.cAOut.defaultVal = false)
    (hCOut : ∀ bs, ws.cOut.decode bs = BitCodec.decode (α := Out) bs)
    (hCOutOut : ∀ bs, ws.cOut.decodeOut bs = decodeOrDefault dOut bs)
    (R : OracleRAMTransducer)
    (hRed : RAMRedForAbstract D_ki S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b)
      pqChalAnsBudget honestIn SigDdhAnsHonest chalPreds chalCaps ws R (KeyIndAdvOK S b))
    (B : BoundedAdv (KeyIndAdversary S) b) {g_B : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool}
    (sub : KiInnerSub (kiPrimEnv_sigDdh ℓ Pt) (fun _ => n) n (fun _ => True) Unit r_A w slotWords initP0 j.val)
    (C : Ki1CloseCtx MP j G_geom initP0 b n cAdvK cExec qPrimR qSigR qDdhR T_H df R hRed.res.r_le B g_B sub)
    (hOutPos : 1 ≤ outLen) (hOutLe : outLen ≤ 2) (hDOutLen : (BitCodec.encode dOut).length ≤ outLen)
    (hAbortDec : ∃ y rem, BitCodec.decode (α := Out) (List.replicate outLen false) = some (y, rem)) :
    let p := kiClose1Prog w slotWords j R hRed.res.r_le sub.codeLen sub.entryOff sub.qRetOff
      sub.numCallers sub.mkCode sub.mkRetTargets n b.q_total (keyIndKindCounts b 0) (keyIndKindCounts b 1) qPrimR qSigR qDdhR cExec outLen
    let g_nat : In → OracleComp (unifSpec + Ki1OutSpec ℓ Pt) Out :=
      fun x => evalOracleRAM (spec := Ki1OutSpec ℓ Pt) w RAMMacros.none p dOut T_H x
    (∀ x : In, ∀ cls : Fin 4, IsQueryBoundP (g_nat x) (fun t => liftPred (clsPredFourSum2 cls) t = true)
        ((![qPrimR + cExec, cExec, qSigR, qDdhR] : Fin 4 → ℕ) cls)) ∧
    TargetRAMWithin (Ki1OutSpec ℓ Pt) w ramWireMin (ki1OutBud ℓ) T_H
      (qPrimR + cExec + cExec + qSigR + qDdhR)
      (natFieldBits r_A + sub.instrBitsBound + relocTransducer1BitsTight R + 1000 * sub.numCallers + 430000) g_nat ∧
    (∀ x : In, honestIn x → (BitCodec.encode x).length ≤ ramWireMin →
      simulateQ (restrictHonest (MPrimSigDdhHonest ℓ Pt MP)) (g_nat x) =
        simulateQ (restrictHonest (MPrimSigDdhHonest ℓ Pt MP)) (mprimEval1 ℓ Pt R w ws g_B x b.q_total)) := by
  intro p g_nat
  have hw64 := G_geom.hw_lo
  have hw2 : 2 ≤ w := by pm_omega
  have hw192 := G_geom.hw_hi
  have hPow192 : 2 ^ w ≤ immCapC := Nat.pow_le_pow_right (by decide) (by pm_omega)
  have hQBc : ∀ x : In, ∀ cls : Fin 4, IsQueryBoundP (g_nat x)
      (fun t => liftPred (clsPredFourSum2 cls) t = true)
      ((![qPrimR + cExec, cExec, qSigR, qDdhR] : Fin 4 → ℕ) cls) := fun x cls =>
    kiClose1Prog_queryBound j R hRed.res.r_le sub.codeLen sub.entryOff sub.qRetOff sub.numCallers
      sub.mkCode sub.mkRetTargets sub.hRetLen sub.hRetBounds sub.hProgAllowed
      n b.q_total (keyIndKindCounts b 0) (keyIndKindCounts b 1) qPrimR qSigR qDdhR cExec outLen T_H hw2 cls dOut x
  obtain ⟨T_u, T_s, qInit, qFin, qKind, hTu, hTs, _, hTUnif, hKindB, hChainRaw⟩ := hRed.res.budgetAndChain
  rw [pqChalAnsBudget_eq_sigAndDdh] at hChainRaw
  have hSpLe := C.hSpBank T_u T_s (by pm_omega) (by pm_omega)
  have hChain : RAMHandleChainHaltsByKind ws R w RAMMacros.none 2 b.q_total (keyIndKindCounts b)
      qInit qKind qFin n ramWireMin (min T_u T_s + keyIndNIO n + 2) ki1SrcBud :=
    fun x hx => hChainRaw x (le_trans hx (by unfold keyIndNIO ramWireMin; pm_omega))
  have hMkLoad : ∀ (x : In), (BitCodec.encode x).length ≤ ramWireMin →
      ∃ c₀ : KiCfg r_A, ramLoad w (RAMSnapshot.empty (linkRegs rChain r_A)) (BitCodec.encode x) = some c₀ :=
    fun x hXLen => mkLoad_of_le_ramWireMin G_geom C.hInBank (RAMSnapshot.empty _) (BitCodec.encode x) hXLen
  have hCoupAll := fun (x : In) (hXLen : (BitCodec.encode x).length ≤ ramWireMin) {c₀ : KiCfg r_A}
      (hLoad : ramLoad w (RAMSnapshot.empty (linkRegs rChain r_A)) (BitCodec.encode x) = some c₀) =>
    kiClose1_exec j C.hj7 G_geom C.hInitP0 dOut ws hGame hCIn hCAOut hCOut R hRed.res.r_le hKindB.1
      sub C.hAInLen C.hSubQB hChain hOutPos hOutLe hAbortDec C.hInBank C.hSlotN hSpLe
      C.hFitN C.hFitQF C.hFitC0 C.hFitC1 C.hFitP C.hFitS C.hFitD C.hFitCap0 C.hFitCap1 C.hSubCallFit
      C.hTInitBank C.hTStepBank C.hTFinBank C.hWTInit C.hWTStep C.hWTFin C.hSitesI C.hSitesH C.hSitesF
      (by have := C.hnMin; unfold ramWireMin at this; pm_omega) C.hDfI C.hDfH C.hDfF
      (C.hTime T_u T_s qInit qFin qKind hTu hTs hTUnif hKindB) x hXLen hLoad
  refine ⟨hQBc, ?_, ?_⟩
  · have hDescBnd : ramProgramBits p + (BitCodec.encode dOut).length ≤
        natFieldBits r_A + sub.instrBitsBound + relocTransducer1BitsTight R + 1000 * sub.numCallers + 430000 := by
      have h0 := kiClose1Prog_ramProgramBits_le (outLen := outLen) j G_geom R hRed.res.r_le sub.codeLen sub.entryOff
        sub.qRetOff sub.numCallers sub.instrBitsBound sub.mkCode sub.mkRetTargets
        sub.hRetLen sub.hRetBounds sub.hCodeLen sub.hEntryOff sub.hQRetOff sub.hInstrBits
        (lt_of_lt_of_le C.hFitN hPow192) (lt_of_lt_of_le C.hFitQF hPow192) (lt_of_lt_of_le C.hFitC0 hPow192)
        (lt_of_lt_of_le C.hFitC1 hPow192) (lt_of_lt_of_le C.hFitP hPow192) (lt_of_lt_of_le C.hFitS hPow192)
        (lt_of_lt_of_le C.hFitD hPow192) (lt_of_lt_of_le C.hFitCap1 hPow192) (by pm_omega) C.hSubCall64 C.hEndSmall
      change ramProgramBits p + outLen ≤ _ at h0; pm_omega
    refine ⟨15 * bankSz w, linkRegs rChain r_A, p, dOut, hDescBnd, fun x hXLen => ?_⟩
    obtain ⟨c₀, hLoad⟩ := hMkLoad x hXLen
    have hQBTot : IsQueryBoundP (g_nat x) (fun q : (unifSpec + Ki1OutSpec ℓ Pt).Domain => q.isRight = true)
        (qPrimR + cExec + cExec + qSigR + qDdhR) := by
      refine isQueryBoundP_mono_pred (g_nat x) (fun q hq => ?_)
        (isQueryBoundP_add_of_or (g_nat x) (fun _ h => h) (isQueryBoundP_add_of_or (g_nat x) (fun _ h => h)
          (isQueryBoundP_add_of_or (g_nat x) (fun _ h => h) (hQBc x 0) (hQBc x 1)) (hQBc x 2)) (hQBc x 3))
      rcases q with _ | ((_ | _) | (_ | _))
      · cases hq
      · exact Or.inl (Or.inl (Or.inl rfl))
      · exact Or.inl (Or.inl (Or.inr rfl))
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr rfl
    obtain ⟨J, hJ1, _, hJR⟩ := hCoupAll x hXLen hLoad
    exact halts_and_eqOnAnsAt_of_coup_noQ (Ki1OutSpec ℓ Pt)
      (mprimSigDdh_shortAns_nonempty (ℓ := ℓ) (Pt := Pt) C.hPt MP C.hP C.hSpqr) p dOut g_nat x hLoad hQBTot
      ⟨(fun o_L => (o_L, match o_L with | some (out, _) => decodeOrDefault dOut out | none => dOut)) <$>
        KiSimOut (Ki1OutSpec ℓ Pt) (ki1OutBud ℓ) w p T_H c₀,
       by simp [Functor.map_map],
       by dsimp only [g_nat, KiSimOut]; rw [evalOracleRAM_eq_map w p dOut T_H x hLoad, simulateQ_map, Functor.map_map]
          congr 1; funext o; cases o <;> rfl,
       fun pr hpr => by
         rw [support_map, Set.mem_image] at hpr; obtain ⟨o_L, hoL, rfl⟩ := hpr
         rw [← hJ1, support_map, Set.mem_image] at hoL; obtain ⟨⟨o_L', o_sem⟩, hMemJ, rfl⟩ := hoL
         obtain ⟨outBits, c_end, y', rem, rfl, ht, hTc, hDec, _⟩ := hJR _ hMemJ
         exact ⟨outBits, c_end, y', rem, rfl, ht, hTc, hDec, by dsimp only; unfold decodeOrDefault; rw [hDec]⟩⟩
  · intro x hHonX hXLen; obtain ⟨c₀, hLoad⟩ := hMkLoad x hXLen
    have hCoup := hCoupAll x hXLen hLoad
    rw [mprimEval1Abort_congr_eqOnAnsAt ℓ Pt dOut R w n b.q_total (keyIndKindCounts b)
      ![qPrimR, 0, qSigR, qDdhR] C.hEqSub x] at hCoup
    have hCoupH := coupPure_simulateQ (restrictAnsToHonestSigDdh ℓ Pt MP) hCoup
    have hAdvBnd : AdvGameBounded (keyIndGame S) b.q_total (keyIndKindCounts b) n
        (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) g_B) := by
      rw [← C.hSimB]; exact keyIndBoundedAdv_advGameBounded B C.hFitB
    have hRQB : ∀ cls : Fin 4, cls ≠ 1 → IsQueryBoundP (simulateQ (restrictAnsAt (spec := Ki1SrcSpec) ki1SrcBud)
        (R.evalKernel w RAMMacros.none ws (fun _ => simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) g_B) x b.q_total))
        (fun t => isKi1SrcCls cls t = true) ((![qPrimR, 0, qSigR, qDdhR] : Fin 4 → ℕ) cls) := by
      have hQCRaw := hRed.res.queryCaps x hHonX (by rw [hCIn x]; exact le_trans hXLen (by unfold keyIndNIO ramWireMin; pm_omega))
        (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) g_B) (by rw [hGame]; exact hAdvBnd) (by rw [← C.hSimB]; exact B.2)
      obtain ⟨⟨i0, hP0, hC0⟩, ⟨i2, hP2, hC2⟩, ⟨i3, hP3, hC3⟩⟩ := hPredMap
      have mkB : ∀ (cls : Fin 4) (idx : Fin 3) (cap : ℕ), (∀ q, ki1SrcCls q = cls → chalPreds idx q = true) → chalCaps idx ≤ cap →
          IsQueryBoundP _ (fun t => isKi1SrcCls cls t = true) cap := fun cls idx cap hPm hCm => by
        have h0 := hQCRaw idx; rw [pqChalAnsBudget_eq_sigAndDdh] at h0
        exact isQueryBoundP_mono_nat (isQueryBoundP_mono_pred _ (fun q hq => by
          rcases q with _ | q'
          · simp [isKi1SrcCls] at hq
          · simp only [isKi1SrcCls, decide_eq_true_eq] at hq; exact hPm q' hq) h0) hCm
      intro cls hne
      match cls with
      | 0 => exact mkB 0 i0 qPrimR hP0 hC0
      | 1 => exact absurd rfl hne
      | 2 => exact mkB 2 i2 qSigR hP2 hC2
      | 3 => exact mkB 3 i3 qDdhR hP3 hC3
    rw [mprimEval1Abort_honest_eq_some ℓ Pt dOut C.hP C.hSpqr R w n b.q_total
      (by have := C.hnMin; unfold ramWireMin at this; pm_omega)
      (keyIndKindCounts b) qPrimR qSigR qDdhR ws hGame hCIn hCAOut hCAOutDef hCOutOut honestIn hRed.res.honestResp
      g_B hAdvBnd x hHonX hRQB qInit qFin qKind (min T_u T_s + keyIndNIO n + 2) hChainRaw
      (le_trans hXLen (by unfold keyIndNIO ramWireMin; pm_omega))] at hCoupH
    have hSimEq : simulateQ (restrictHonest (MPrimSigDdhHonest ℓ Pt MP)) (g_nat x) =
        (fun o => match o with | some (out, _) => decodeOrDefault dOut out | none => dOut) <$>
          simulateQ (restrictAnsToHonestSigDdh ℓ Pt MP) (KiSimOut (Ki1OutSpec ℓ Pt) (ki1OutBud ℓ) w p T_H c₀) := by
      dsimp only [g_nat, restrictAnsToHonestSigDdh, KiSimOut]
      rw [simulateQ_restrictAnsToHonest_restrictAnsAt, evalOracleRAM_eq_map w p dOut T_H x hLoad, simulateQ_map]
      congr 1; funext o; rcases o with _ | ⟨_, _⟩ <;> rfl
    rw [hSimEq]; dsimp only [p]
    convert kiClose_honest_eq_of_coup_some (dOut := dOut) (by
      obtain ⟨J, hJ1, hJ2, hJR⟩ := hCoupH
      exact ⟨J, hJ1, hJ2, fun pr hpr => by
        obtain ⟨outBits, c_end, y', rem, h1, _, _, hDec, hEq⟩ := hJR pr hpr
        exact ⟨outBits, c_end, y', rem, h1, hDec, hEq⟩⟩) using 1
    congr 1; funext o; rcases o with _ | ⟨_, _⟩ <;> rfl

/-- **Flat Multi-Stage `GapSigEufCma` Closer (`flatLink_gapSig_mprim`).** -/
theorem flatLink_gapSig_mprim {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {S : Setup} {MP : ModelPrimBundle ℓ Pt}
    {r_A w slotWords : ℕ} (j : Fin 8) (G_geom : BankGeom w slotWords)
    {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop} {b : QueryBudget} {D_ki n cAdvK cExec q_sig q_ddh q_prim T_H df : ℕ}
    (R_sig : OracleRAMTransducer)
    (hRed : RAMRedForAbstract D_ki S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b)
      pqChalAnsBudget SigInHonest SigDdhAnsHonest sigChalPreds ![q_sig, q_ddh, q_prim] (sigWire (keyIndGame S)) R_sig (KeyIndAdvOK S b))
    (B : BoundedAdv (KeyIndAdversary S) b) {g_B : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool}
    (sub : KiInnerSub (kiPrimEnv_sigDdh ℓ Pt) (fun _ => n) n (fun _ => True) Unit r_A w slotWords initP0 j.val)
    (C : Ki1CloseCtx MP j G_geom initP0 b n cAdvK cExec q_prim q_sig q_ddh T_H df R_sig hRed.res.r_le B g_B sub) :
    ∃ sigNat : GapSigEufCmaAdv,
      (sigNat.Bounded ∧ sigNat.q_sig ≤ q_sig ∧ sigNat.q_ddh ≤ q_ddh ∧ sigNat.q_prim ≤ q_prim + cAdvK) ∧
      GapSigMPrimRAMWithin ℓ Pt MP.sP w T_H
        (natFieldBits r_A + sub.instrBitsBound + relocTransducer1BitsTight R_sig + 1000 * sub.numCallers + 430000) cAdvK sigNat ∧
      GapSigEufCma MP.P MP.P.isValidDhTriple (sigAdvOf w R_sig (keyIndGame S) B.1.run b.q_total q_sig q_ddh q_prim) ≤
        GapSigEufCma MP.P MP.P.isValidDhTriple sigNat := by
  let dOut : Bytes × Bytes := ([], [])
  obtain ⟨hQBc, hTarget, hObs⟩ := flatLink_ki1_core (ℓ := ℓ) (Pt := Pt) j G_geom (outLen := 2) dOut
    ⟨⟨2, fun q hq => by rcases q with _ | (_ | _) <;> simp only [ki1SrcCls] at hq <;> first | exact absurd hq (by decide) | rfl, le_refl _⟩,
     ⟨0, fun q hq => by rcases q with _ | (_ | _) <;> simp only [ki1SrcCls] at hq <;> first | exact absurd hq (by decide) | rfl, le_refl _⟩,
     ⟨1, fun q hq => by rcases q with _ | (_ | _) <;> simp only [ki1SrcCls] at hq <;> first | exact absurd hq (by decide) | rfl, le_refl _⟩⟩
    (sigWire (keyIndGame S)) rfl (fun _ => rfl) (fun _ => rfl) rfl (fun _ => rfl) (fun _ => rfl)
    R_sig hRed B sub C (by decide) (by decide) (by decide) ⟨([], []), [], by decide⟩
  let p := kiClose1Prog w slotWords j R_sig hRed.res.r_le sub.codeLen sub.entryOff sub.qRetOff sub.numCallers
    sub.mkCode sub.mkRetTargets n b.q_total (keyIndKindCounts b 0) (keyIndKindCounts b 1) q_prim q_sig q_ddh cExec 2
  let g_nat : Bytes → OracleComp (unifSpec + Ki1OutSpec ℓ Pt) (Bytes × Bytes) :=
    fun pk => evalOracleRAM (spec := Ki1OutSpec ℓ Pt) w RAMMacros.none p dOut T_H pk
  let sigNat : GapSigEufCmaAdv :=
    { run := fun pk => simulateQ (routeMPrimToSigDdh ℓ Pt MP.sP) (g_nat pk),
      q_sig := q_sig, q_ddh := q_ddh, q_prim := q_prim + cExec }
  have hQBOf : ∀ pk cls {P : (unifSpec + Ki1OutSpec ℓ Pt).Domain → Prop} [DecidablePred P],
      (∀ q, P q → liftPred (clsPredFourSum2 cls) q = true) →
      IsQueryBoundP (g_nat pk) P ((![q_prim + cExec, cExec, q_sig, q_ddh] : Fin 4 → ℕ) cls) :=
    fun pk cls {_} _ hImp => isQueryBoundP_mono_pred _ hImp (hQBc pk cls)
  exact ⟨sigNat,
    ⟨⟨fun pk => isQueryBoundP_routeMPrimToSigDdh_sig_of MP.sP (g_nat pk) (hQBOf pk 2 fun q hq => by rcases q with _ | ((_ | _) | (_ | _)) <;> (simp at hq <;> rfl)),
      fun pk => isQueryBoundP_routeMPrimToSigDdh_ddh_of MP.sP (g_nat pk) (hQBOf pk 3 fun q hq => by rcases q with _ | ((_ | _) | (_ | _)) <;> (simp at hq <;> rfl)),
      fun pk => isQueryBoundP_routeMPrimToSigDdh_prim_of MP.sP (g_nat pk) (hQBOf pk 0 fun q hq => by rcases q with _ | ((_ | _) | (_ | _)) <;> (simp at hq <;> rfl))⟩,
     le_refl _, le_refl _, by dsimp [sigNat]; have := C.hcExec; pm_omega⟩,
    ⟨g_nat, fun pk => isQueryBoundP_mono_nat (hQBOf pk 1 fun q hq => by rcases q with _ | ((_ | _) | (_ | _)) <;> (simp at hq <;> rfl)) C.hcExec,
     targetRAMWithin_mono hTarget (le_refl _) (by dsimp [sigNat]; have := C.hcExec; pm_omega) (le_refl _), fun _ _ => rfl⟩,
    gapSig_adv_le_of_mprimEval1 ℓ Pt C.hPt C.hP C.hSpqr B C.hFitB rfl C.hSimB hRed (fun _ _ => rfl) hObs⟩

/-- **Flat Multi-Stage `GapDhWithSign` Closer (`flatLink_gapDh_mprim`).** -/
theorem flatLink_gapDh_mprim {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {S : Setup} {MP : ModelPrimBundle ℓ Pt}
    {r_A w slotWords : ℕ} (j : Fin 8) (G_geom : BankGeom w slotWords)
    {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop} {b : QueryBudget} {D_ki n cAdvK cExec q_ddh q_sig q_prim T_H df : ℕ}
    (R_gdh : OracleRAMTransducer)
    (hRed : RAMRedForAbstract D_ki S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b)
      pqChalAnsBudget GdhInHonest SigDdhAnsHonest gdhChalPreds ![q_ddh, q_sig, q_prim] (gdhWire (keyIndGame S)) R_gdh (KeyIndAdvOK S b))
    (B : BoundedAdv (KeyIndAdversary S) b) {g_B : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool}
    (sub : KiInnerSub (kiPrimEnv_sigDdh ℓ Pt) (fun _ => n) n (fun _ => True) Unit r_A w slotWords initP0 j.val)
    (C : Ki1CloseCtx MP j G_geom initP0 b n cAdvK cExec q_prim q_sig q_ddh T_H df R_gdh hRed.res.r_le B g_B sub) :
    ∃ gdhNat : GapDhWithSignAdv,
      (gdhNat.Bounded ∧ gdhNat.q_ddh ≤ q_ddh ∧ gdhNat.q_sig ≤ q_sig ∧ gdhNat.q_prim ≤ q_prim + cAdvK) ∧
      GapDhMPrimRAMWithin ℓ Pt MP.sP w T_H
        (natFieldBits r_A + sub.instrBitsBound + relocTransducer1BitsTight R_gdh + 1000 * sub.numCallers + 430000) cAdvK gdhNat ∧
      GapDhWithSign MP.P MP.P.isValidDhTriple MP.P.pow8 (gdhAdvOf w R_gdh (keyIndGame S) B.1.run b.q_total q_ddh q_sig q_prim) ≤
        GapDhWithSign MP.P MP.P.isValidDhTriple MP.P.pow8 gdhNat := by
  let dOut : Bytes := []
  obtain ⟨hQBc, hTarget, hObs⟩ := flatLink_ki1_core (ℓ := ℓ) (Pt := Pt) j G_geom (outLen := 1) dOut
    ⟨⟨2, fun q hq => by rcases q with _ | (_ | _) <;> simp only [ki1SrcCls] at hq <;> first | exact absurd hq (by decide) | rfl, le_refl _⟩,
     ⟨1, fun q hq => by rcases q with _ | (_ | _) <;> simp only [ki1SrcCls] at hq <;> first | exact absurd hq (by decide) | rfl, le_refl _⟩,
     ⟨0, fun q hq => by rcases q with _ | (_ | _) <;> simp only [ki1SrcCls] at hq <;> first | exact absurd hq (by decide) | rfl, le_refl _⟩⟩
    (gdhWire (keyIndGame S)) rfl (fun _ => rfl) (fun _ => rfl) rfl (fun _ => rfl) (fun _ => rfl)
    R_gdh hRed B sub C (by decide) (by decide) (by decide) ⟨[], [], by decide⟩
  let p := kiClose1Prog w slotWords j R_gdh hRed.res.r_le sub.codeLen sub.entryOff sub.qRetOff sub.numCallers
    sub.mkCode sub.mkRetTargets n b.q_total (keyIndKindCounts b 0) (keyIndKindCounts b 1) q_prim q_sig q_ddh cExec 1
  let g_nat : (Bytes × Bytes) → OracleComp (unifSpec + Ki1OutSpec ℓ Pt) Bytes :=
    fun uv => evalOracleRAM (spec := Ki1OutSpec ℓ Pt) w RAMMacros.none p dOut T_H uv
  let gdhNat : GapDhWithSignAdv :=
    { run := fun U V => simulateQ (routeMPrimToSigDdh ℓ Pt MP.sP) (g_nat (U, V)),
      q_ddh := q_ddh, q_sig := q_sig, q_prim := q_prim + cExec }
  have hQBOf : ∀ uv cls {P : (unifSpec + Ki1OutSpec ℓ Pt).Domain → Prop} [DecidablePred P],
      (∀ q, P q → liftPred (clsPredFourSum2 cls) q = true) →
      IsQueryBoundP (g_nat uv) P ((![q_prim + cExec, cExec, q_sig, q_ddh] : Fin 4 → ℕ) cls) :=
    fun uv cls {_} _ hImp => isQueryBoundP_mono_pred _ hImp (hQBc uv cls)
  exact ⟨gdhNat,
    ⟨⟨fun U V => isQueryBoundP_routeMPrimToSigDdh_ddh_of MP.sP (g_nat (U, V)) (hQBOf (U, V) 3 fun q hq => by rcases q with _ | ((_ | _) | (_ | _)) <;> (simp at hq <;> rfl)),
      fun U V => isQueryBoundP_routeMPrimToSigDdh_sig_of MP.sP (g_nat (U, V)) (hQBOf (U, V) 2 fun q hq => by rcases q with _ | ((_ | _) | (_ | _)) <;> (simp at hq <;> rfl)),
      fun U V => isQueryBoundP_routeMPrimToSigDdh_prim_of MP.sP (g_nat (U, V)) (hQBOf (U, V) 0 fun q hq => by rcases q with _ | ((_ | _) | (_ | _)) <;> (simp at hq <;> rfl))⟩,
     le_refl _, le_refl _, by dsimp [gdhNat]; have := C.hcExec; pm_omega⟩,
    ⟨g_nat, fun uv => isQueryBoundP_mono_nat (hQBOf uv 1 fun q hq => by rcases q with _ | ((_ | _) | (_ | _)) <;> (simp at hq <;> rfl)) C.hcExec,
     targetRAMWithin_mono hTarget (le_refl _) (by dsimp [gdhNat]; have := C.hcExec; pm_omega) (le_refl _), fun _ _ _ => rfl⟩,
    gapDh_adv_le_of_mprimEval1 ℓ Pt C.hPt C.hP C.hSpqr B C.hFitB rfl C.hSimB hRed (fun _ _ _ => rfl) hObs⟩

end FullExecAndTopLevel

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndClose1Exec
