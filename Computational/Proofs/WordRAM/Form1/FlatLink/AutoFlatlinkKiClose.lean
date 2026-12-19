/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCloseCommon -- proof-setup: allow-public-import evalPhaseAbort, kiKindGuardCode, fastShiftLeft1Code, fastShiftRight1Code, regKiFuel appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCore -- proof-setup: allow-public-import CoupPureQB4, KiSavedAbove, KiCfg, KiProg, KiReg, KiOutComp, KiSimOut, kiFold, kiPrimEnv_sigDdh, kiPrimEnv_shcr appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep -- proof-setup: allow-public-import applyConsts, constInstrs appear in public kiBoot_common_exec signature
public import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight -- proof-setup: allow-public-import relocPhaseBitsTight appears in public kiClose_reloc_bits signature
public import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly -- proof-setup: allow-public-import pqPrimAnsBudget, RAMPhaseHaltsAt, AdvGameBounded appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainLink -- proof-setup: allow-public-import HubCtx, RegSmall appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainStages -- proof-setup: allow-public-import loadBoolForStageCode, loadGQWordsAtStageBankCode, stageUnitLen2 appear in public signatures
public import Computational.Proofs.WordRAM.Link.TransducerCompose -- proof-setup: allow-public-import extractBoolBitCode, primHubTailCode appear in public gadget signatures
public import Computational.Proofs.WordRAM.Link.TransducerLink1 -- proof-setup: allow-public-import specHonest, supportHonest appear in public evalPhaseAbort_honest_step signature
public import Computational.Proofs.WordRAM.Link.TransducerLink2 -- proof-setup: allow-public-import CoupPure, ProgAllowed, zeroWordsCode appear in public theorem/def signatures
import Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimRouting
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkQuery
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainStep
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.RelocCallUnit2
import Mathlib.Tactic.Ring
meta import Lean

/-!
# Shared Closer Gadgets & Unified Phase Execution Engine (`AutoFlatlinkKiClose`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Provides shared closer support lemmas, boot/fold/frame/coupling/layout helpers, and the
unified parametric relocated-phase engine (`kiClosePhase_exec`, `kiClosePhase_primCall_resume`)
using integer `12 * tRem + (85 + 2 * df) * qRem` time bounds for both `FlatKeyIndClose1Exec`
and `FlatKeyIndClose2*`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkKiClose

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


open scoped ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits RAMBinOp RAMCfg RAMData RAMInstr
  RAMMacros RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMStep ShortAnsAt ansBudgetSum
  decodeOrDefault eqOnAnsAt evalRAMPhase instBitCodecAddOracleSigma nativeGameCodec packBits
  ramInstrBits ramInstrPreCost ramKindIO ramLoad ramRunHaltsAt ramRunPhase ramRunWithin ramStep
  ramStepWithin restrictAnsAt runnerIOK specAnsAt stepFuel supportAnsAt unpackWords wordsFor
  writeWords)
open _root_.SignalPqxdh (KeyIndQuery Setup keyIndSpec primSpec sigAndDdhSpec)
open _root_.SignalPqxdh.Security (keyIndQueryKind)
open _root_.SignalPqxdh.Security.RAM (keyIndGame)
open _root_.SignalPqxdh.Security.Abstract (primAnsBudget ramWireMin sigAndDdhAnsBudget)
open _root_.CryptoVerification.E2E.Abstract (MPrimGA ModelPrimBundle mprimAnsBudget simMPrimAdv)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded RAMPhaseHaltsAt
  isGameKind pqPrimAnsBudget)
open Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimRouting (mprimProbImpl)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt isQueryBoundP_mono_nat liftPred
  ramExec ramExec_det_halt ramExec_step ramRunPhase_eq_ramExec ramRunWithin_eq_ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode RAMDataFits ShortAnsNonemptyAt
  capReg capReg_ne_fA capReg_ne_fR capReg_ne_sys clsPredFourSum2 clsPredTwoSum constBootHeader
  constBootHeader_exec copyWordsCode copyWordsCode_exec copyWordsCode_length copyWordsMem exec_bin
  exec_branch_eq_false exec_branch_eq_true exec_branch_lt_false exec_branch_lt_true exec_const
  exec_jump fA fR fR_injective fR_ne_fA isProtectedCapReg leafBitTag linkRegs modeNumClasses
  not_isProtectedCapReg_fR not_isProtectedCapReg_sys packBits_length queryDispatchCode
  queryDispatchLen ramDataFits_empty ramDataFits_ramLoad ramRunHaltsAt_of_supportAnsAt regALen
  regAOut regAPtr regBank regCap0 regCap1 regCap2 regCap3 regCur regOne regOutLen regOutPtr
  regPaused regRetIdx regSrcB regStage regTmp1 regTmp2 regTmp3 regW regZero
  supportAnsAt_subset_support sysReg sysReg_ne_fA sysReg_ne_fR unpackWords_length wordsFor_ge
  wordsFor_mono wordsFor_succ writeWords_in writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (card_le_of_forall_lt restrictHonest
  specHonest supportHonest)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (CoupPure InstrAllowed ProgAllowed
  advDispFuel advQuerySitesAux eqOnAnsAt_pure_left eqOnAnsAt_queryBind_inl_left
  eqOnAnsAt_queryBind_inr_left np_ramRunHaltsAt_iff zeroMemRange zeroWordsCode zeroWordsCode_exec
  zeroWordsCode_length zeroWordsCode_progAllowed)
open Computational.Proofs.WordRAM.Link.TransducerCompose (extractBoolBitCode
  extractBoolBitCode_exec primHubTailCode shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Link.BankedChainLink (HubCtx RegSmall regSmall_sys)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom GlobalStateInv InstrSmallC
  IsSavedMemAbove ProgSmallC bankSz copyWordsCode_progSmallC embStage embStage_injective hrChain
  hubBuf1Addr hubBuf2Addr immCapC rChain ramInstrBits_sum_le_of_progSmallC regSmall_fR_chain sBit
  slotBase stageBank zeroWordsCode_progSmallC)
open Computational.Proofs.WordRAM.Link.BankedChainStep (IsSavedBelow IsSavedMemBelow upGQSlot)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (callOff2_zero relocCallDispPC2
  relocCallUnit2 relocCallUnit2_progAllowed)
open Computational.Proofs.WordRAM.Link.BankedChainStages (loadBoolForStageCode
  loadBoolForStageCode_exec loadGQWordsAtStageBankCode loadGQWordsAtStageBankCode_exec
  loadGQWordsAtStageBankCode_length loadGQWordsAtStageBankCode_progAllowed
  loadGQWordsAtStageBankCode_progSmallC stageUnitLen2 stepFuel_le_tStep)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (
  relocCallUnit2_instrSum_le_sites_immCapC relocPhaseBitsTight)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkQuery (aflIsQueryBoundP_liftM_prob_mem)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep (DetNonQuery applyConsts
  applyConsts_getElem_of_nodup capReg_val constInstrs constInstrs_dnq dnq_jump fA_val fR_val
  instrNoMemOp instrNoStore instrWrittenRegs reg_ne_of_val reg_not_mem_of_val reg_update_apply
  straightCfgRun straightCfgRun_dnq straightCfgRun_dnq_jump straightCfgRun_mem
  straightCfgRun_reg_frame straightCfgRun_touched straightCfgStep straightRunOK straightRunOK_pc
  straightRunOK_time straightStepOK sysReg_val writtenRegs)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCore (CoupPureQB4 KiCfg KiOutComp
  KiProg KiReg KiSavedAbove KiSimOut isQueryBoundP_inr_step4 kiFold kiPrimEnv_shcr
  kiPrimEnv_sigDdh ramQueryNextCfg relocCallUnit2_exec_gen)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCloseCommon (
  applyConsts_eq_of_not_mem_fst embStage_fR_val evalPhaseAbort evalPhaseAbort_pure
  fastShiftLeft1Code fastShiftRight1Code kiInSlot kiKindGuardCode kiKindGuardCode_exec
  kiKindGuardCode_length kiKindGuardCode_progAllowed kiKindGuardCode_progSmallC kiRPrimCall_exec
  kiReg_kiSavedAbove kiReg_ne_isSavedBelow ki_copyRegs_std ki_fits_of_lt_64 ki_geom_immCapC
  ki_len_le_w_mul_wordsFor ki_nodup_of_val_map ki_phaseRet_exec ki_stageBank_bounds
  ki_wordsFor_pos_of_pos mkGInv_frame_caps regKi3 regKi3_val regKiDdhRem regKiDdhRem_val
  regKiFuel regKiFuel_val regKiMode regKiMode_val regKiPrimRem regKiPrimRem_val regKiRem0
  regKiRem0_val regKiRem1 regKiRem1_val regKiSaveOut regKiSaveOut_val regKiSavePh
  regKiSavePh_val regKiSigRem regKiSigRem_val relocCallUnit2_regBank_length sBit_val)

local macro "akc_reg_val" : tactic =>
  `(tactic| (
    simp only [List.map_cons, List.map_nil, List.map_append, List.map_map,
      List.getElem_cons_zero, List.getElem_cons_succ, Function.comp_def, writtenRegs,
      instrWrittenRegs, List.append_nil, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false, not_or, List.nodup_cons, List.nodup_nil, not_false_eq_true,
      and_true, sysReg_val, capReg_val, fA_val, embStage_fR_val, fR_val,
      regKiFuel_val, regKiRem0_val, regKiRem1_val, regKiPrimRem_val, regKiSigRem_val,
      regKiDdhRem_val, regKiSaveOut_val, regKiSavePh_val, regKiMode_val, regKi3_val,
      sBit_val, embStage, rChain, Fin.val_mk]
    first | decide | ((repeat' apply And.intro) <;> first | decide | pm_omega)))

local macro "akc_ne" : tactic => `(tactic| exact reg_ne_of_val (by akc_reg_val))
local macro "akc_nm" : tactic => `(tactic| exact reg_not_mem_of_val (by akc_reg_val))

local macro "akc_simp_regs" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [straightCfgRun, straightCfgStep, straightRunOK, straightStepOK,
      RAMData.set, RAMBinOp.eval, reg_update_apply, sysReg_val, capReg_val, fR_val,
      regKiFuel_val, regKiRem0_val, regKiRem1_val, regKiPrimRem_val, regKiSigRem_val,
      regKiDdhRem_val, regKiSaveOut_val, regKiSavePh_val, regKiMode_val, regKi3_val,
      sBit_val, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte, $xs,*])

/-! ## §1. Semantic, Query-Bound, Coupling & Support Helpers -/

section SemanticHelpers

private theorem support_restrictHonest_mono {ι : Type} {W : OracleSpec ι}
    {P₁ P₂ : (q : W.Domain) → W.Range q → Prop} (hImp : ∀ q a, P₁ q a → P₂ q a) :
    ∀ {α : Type} (Z : OracleComp (unifSpec + W) α) {a : α},
      a ∈ support (simulateQ (restrictHonest P₁) Z) → a ∈ supportHonest P₂ Z := by
  intro α Z; induction Z using OracleComp.inductionOn with
  | pure x => intro a ha; simpa [supportHonest] using ha
  | query_bind t mx ih =>
      intro a ha; unfold supportHonest; rcases t with u | q
      · rw [simulateQ_bind, simulateQ_spec_query] at ha ⊢; dsimp only [restrictHonest] at ha ⊢
        obtain ⟨v, _, hav⟩ := (mem_support_bind_iff _ _ _).1 ha
        exact (mem_support_bind_iff _ _ _).2 ⟨v, by simp, ih v hav⟩
      · rw [simulateQ_bind, simulateQ_spec_query] at ha ⊢; dsimp only [restrictHonest] at ha ⊢
        rw [map_eq_bind_pure_comp, bind_assoc] at ha ⊢
        simp only [Function.comp_apply, pure_bind, mem_support_bind_iff] at ha ⊢
        obtain ⟨s, _, has⟩ := ha; exact ⟨⟨s.1, hImp q s.1 s.2⟩, by simp, ih s.1 has⟩

theorem evalPhaseAbort_honest_step {ιSrc ιOut : Type}
    {spec_src : OracleSpec.{0, 0} ιSrc} {spec_out : OracleSpec.{0, 0} ιOut}
    [BitCodec spec_src.Domain] [BitCodec (Σ q : spec_src.Domain, spec_src.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansSrc : spec_src.Domain → ℕ} {ansOut : spec_out.Domain → ℕ}
    {H_out : (q : spec_out.Domain) → spec_out.Range q → Prop}
    {H_src H_hon : (q : spec_src.Domain) → spec_src.Range q → Prop}
    {r w T₀ Q₀ Sp : ℕ} {α β γ ιC : Type}
    (srcCls : spec_src.Domain → Fin 4)
    (simSrc : (q : spec_src.Domain) →
      KiOutComp spec_out ansOut { a : spec_src.Range q // ShortAnsAt spec_src ansSrc q a })
    (restrictToHonest : QueryImpl (unifSpec + specAnsAt spec_out ansOut)
      (OracleComp (unifSpec + specHonest spec_out H_out)))
    (embedSrc : QueryImpl (unifSpec + spec_src) (OracleComp (unifSpec + spec_out)))
    (RComp : OracleComp (unifSpec + specHonest spec_out H_out) α →
      OracleComp (unifSpec + specHonest spec_out H_out) β → Prop)
    (hBindUnif : ∀ (u : unifSpec.Domain)
        (k₁ : unifSpec.Range u → OracleComp (unifSpec + specHonest spec_out H_out) α)
        (k₂ : unifSpec.Range u → OracleComp (unifSpec + specHonest spec_out H_out) β),
      (∀ v, RComp (k₁ v) (k₂ v)) →
      RComp ((liftM (OracleSpec.query (spec := unifSpec + specHonest spec_out H_out) (.inl u)) :
          OracleComp _ _) >>= k₁)
        ((liftM (OracleSpec.query (spec := unifSpec + specHonest spec_out H_out) (.inl u)) :
          OracleComp _ _) >>= k₂))
    (hRestrUnif : ∀ u, restrictToHonest (.inl u) =
      liftM (OracleSpec.query (spec := unifSpec + specHonest spec_out H_out) (.inl u)))
    (hEmbedUnif : ∀ u, embedSrc (.inl u) =
      liftM (OracleSpec.query (spec := unifSpec + spec_out) (.inl u)))
    (hHToHon : ∀ q a, H_src q a → H_hon q a)
    (hHToShort : ∀ q a, H_src q a → ShortAnsAt spec_src ansSrc q a)
    (hSimStep : ∀ (q : spec_src.Domain)
        (k₁ : { a : spec_src.Range q // ShortAnsAt spec_src ansSrc q a } →
          OracleComp (unifSpec + specHonest spec_out H_out) α)
        (k₂ : spec_src.Range q → OracleComp (unifSpec + specHonest spec_out H_out) β),
      (∀ a (ha : H_src q a), RComp (k₁ ⟨a, hHToShort q a ha⟩) (k₂ a)) →
      RComp (simulateQ restrictToHonest (simSrc q) >>= k₁)
        (simulateQ (restrictHonest H_out) (embedSrc (.inr q)) >>= k₂))
    (clsOf : ιC → Fin 4) (predOf : ιC → (unifSpec + specAnsAt spec_src ansSrc).Domain → Bool)
    (hPredInl : ∀ ic u, predOf ic (.inl u) = false)
    (hPredInr : ∀ ic q, predOf ic (.inr q) = decide (srcCls q = clsOf ic))
    (hHasIdx : ∀ q : spec_src.Domain, ∃ ic : ιC, clsOf ic = srcCls q)
    (p₀ : RAMProgram r) (post₀ : List Bool → RAMSnapshot r → Prop)
    (snap : RAMSnapshot r) (bs : List Bool)
    (K_ab : KiOutComp spec_out ansOut α)
    (K_run : Option (List Bool × RAMCfg r) → (Fin 4 → ℕ) → KiOutComp spec_out ansOut α)
    (K_ref : List Bool × RAMSnapshot r → OracleComp (unifSpec + specHonest spec_out H_out) β)
    (K_qb : ιC → List Bool × RAMSnapshot r → OracleComp (unifSpec + spec_src) γ)
    (rCaps : Fin 4 → ℕ)
    (hHalt : RAMPhaseHaltsAt spec_src w RAMMacros.none p₀ T₀ Q₀ Sp ansSrc post₀ snap bs)
    (hQBAll : ∀ ic : ιC,
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := spec_src) ansSrc)
          (evalRAMPhase (spec := spec_src) w RAMMacros.none p₀ T₀ snap bs >>= K_qb ic))
        (fun t => predOf ic t = true) (rCaps (clsOf ic)))
    (hCont : ∀ (outBits : List Bool) (c_end : RAMCfg r) (rCaps' : Fin 4 → ℕ),
      post₀ outBits ⟨c_end.data, c_end.touched⟩ →
      (outBits, (⟨c_end.data, c_end.touched⟩ : RAMSnapshot r)) ∈
        supportHonest H_hon (evalRAMPhase (spec := spec_src) w RAMMacros.none p₀ T₀ snap bs) →
      (∀ ic : ιC, IsQueryBoundP (simulateQ (restrictAnsAt (spec := spec_src) ansSrc)
          (K_qb ic (outBits, ⟨c_end.data, c_end.touched⟩)))
        (fun t => predOf ic t = true) (rCaps' (clsOf ic))) →
      RComp (simulateQ restrictToHonest (K_run (some (outBits, c_end)) rCaps'))
        (K_ref (outBits, ⟨c_end.data, c_end.touched⟩))) :
    RComp
      (simulateQ restrictToHonest (evalPhaseAbort srcCls simSrc K_ab K_run
        (simulateQ (restrictAnsAt (spec := spec_src) ansSrc)
          (ramRunPhase (spec := spec_src) w RAMMacros.none p₀ T₀ snap bs)) rCaps))
      (simulateQ (restrictHonest H_out)
        (simulateQ embedSrc (evalRAMPhase (spec := spec_src) w RAMMacros.none p₀ T₀ snap bs)) >>=
        K_ref) := by
  let decOpt : Option (List Bool × RAMCfg r) → List Bool × RAMSnapshot r
    | some (out, c) => (out, ⟨c.data, c.touched⟩)
    | none => ([], RAMSnapshot.empty r)
  have hEvalEq : evalRAMPhase (spec := spec_src) w RAMMacros.none p₀ T₀ snap bs =
      decOpt <$> ramRunPhase (spec := spec_src) w RAMMacros.none p₀ T₀ snap bs := by
    unfold evalRAMPhase; rw [map_eq_bind_pure_comp]; exact bind_congr fun o => by cases o <;> rfl
  simp only [hEvalEq, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind] at hQBAll
  rw [hEvalEq, simulateQ_map, simulateQ_map, map_eq_bind_pure_comp, bind_assoc]
  simp only [Function.comp_apply, pure_bind]
  suffices hGen : ∀ (Z : OracleComp (unifSpec + spec_src) (Option (List Bool × RAMCfg r)))
      (rc : Fin 4 → ℕ),
      (∀ o ∈ supportAnsAt (spec := spec_src) ansSrc Z,
        ∃ out c, o = some (out, c) ∧ post₀ out ⟨c.data, c.touched⟩) →
      (∀ o ∈ support (simulateQ (restrictHonest H_src) Z),
        decOpt o ∈ supportHonest H_hon (evalRAMPhase (spec := spec_src) w RAMMacros.none p₀ T₀ snap bs)) →
      (∀ ic : ιC, IsQueryBoundP (simulateQ (restrictAnsAt (spec := spec_src) ansSrc)
          (Z >>= fun o => K_qb ic (decOpt o))) (fun t => predOf ic t = true) (rc (clsOf ic))) →
      RComp (simulateQ restrictToHonest (evalPhaseAbort srcCls simSrc K_ab K_run
          (simulateQ (restrictAnsAt (spec := spec_src) ansSrc) Z) rc))
        (simulateQ (restrictHonest H_out) (simulateQ embedSrc Z) >>= fun o => K_ref (decOpt o)) by
    refine hGen _ rCaps
      (fun o ho => by obtain ⟨out, c, rfl, _, _, _, hp⟩ := hHalt o ho; exact ⟨out, c, rfl, hp⟩)
      (fun o ho => by
        rw [hEvalEq, supportHonest, simulateQ_map, support_map]
        exact Set.mem_image_of_mem decOpt (support_restrictHonest_mono hHToHon _ ho)) hQBAll
  intro Z; induction Z using OracleComp.inductionOn with
  | pure o =>
      intro rc hH hMem hQ; obtain ⟨out, c, rfl, hp⟩ := hH o (by simp [supportAnsAt])
      simp only [simulateQ_pure, evalPhaseAbort_pure, pure_bind] at hQ ⊢
      exact hCont out c rc hp (hMem (some (out, c)) (by simp)) hQ
  | query_bind t mx ih =>
      intro rc hH hMem hQ; rcases t with u | q
      · rw [simulateQ_bind, simulateQ_spec_query]; dsimp only [restrictAnsAt]
        change RComp (simulateQ restrictToHonest
          ((liftM (OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl u)) :
            OracleComp _ _) >>= fun v => evalPhaseAbort srcCls simSrc K_ab K_run
              (simulateQ (restrictAnsAt (spec := spec_src) ansSrc) (mx v)) rc)) _
        rw [simulateQ_bind, simulateQ_spec_query, hRestrUnif u,
          simulateQ_bind, simulateQ_spec_query, hEmbedUnif u, simulateQ_bind, simulateQ_spec_query]
        dsimp only [restrictHonest]; rw [bind_assoc]
        refine hBindUnif u _ _ fun v => ih v rc
          (fun o ho => hH o (by
            unfold supportAnsAt; rw [simulateQ_bind, simulateQ_spec_query]
            dsimp only [restrictAnsAt]; exact (mem_support_bind_iff _ _ _).2 ⟨v, by simp, ho⟩))
          (fun o ho => hMem o (by
            rw [simulateQ_bind, simulateQ_spec_query]; dsimp only [restrictHonest]
            exact (mem_support_bind_iff _ _ _).2 ⟨v, by simp, ho⟩))
          (fun ic => by
            have h0 := hQ ic; rw [bind_assoc, simulateQ_bind, simulateQ_spec_query] at h0
            dsimp only [restrictAnsAt] at h0
            simpa [hPredInl] using ((isQueryBoundP_query_bind_iff _ _ _ _).1 h0).2 v)
      · rw [simulateQ_bind, simulateQ_spec_query]; dsimp only [restrictAnsAt]
        rw [map_eq_bind_pure_comp, bind_assoc]; simp only [Function.comp_apply, pure_bind]
        obtain ⟨ic₀, hic₀⟩ := hHasIdx q
        have hQC := hQ ic₀; rw [bind_assoc, simulateQ_bind, simulateQ_spec_query] at hQC
        dsimp only [restrictAnsAt] at hQC; rw [map_eq_bind_pure_comp, bind_assoc] at hQC
        simp only [Function.comp_apply, pure_bind] at hQC
        have hPosC : 0 < rc (srcCls q) := by
          have := ((isQueryBoundP_query_bind_iff _ _ _ _).1 hQC).1
          rw [hPredInr ic₀ q, hic₀] at this; simpa using this
        change RComp (simulateQ restrictToHonest (if rc (srcCls q) = 0 then K_ab else simSrc q >>= fun ans =>
          evalPhaseAbort srcCls simSrc K_ab K_run (simulateQ (restrictAnsAt (spec := spec_src) ansSrc) (mx ans.1))
            (Function.update rc (srcCls q) (rc (srcCls q) - 1)))) _
        simp only [show ¬(rc (srcCls q) = 0) by pm_omega, ↓reduceIte, simulateQ_bind]
        rw [simulateQ_spec_query, bind_assoc]
        refine hSimStep q _ _ fun a ha => ih a (Function.update rc (srcCls q) (rc (srcCls q) - 1))
          (fun o ho => hH o (by
            unfold supportAnsAt; rw [simulateQ_bind, simulateQ_spec_query]; dsimp only [restrictAnsAt]
            rw [map_eq_bind_pure_comp, bind_assoc]; simp only [Function.comp_apply, pure_bind, mem_support_bind_iff]
            exact ⟨⟨a, hHToShort q a ha⟩, by simp, ho⟩))
          (fun o ho => hMem o (by
            rw [simulateQ_bind, simulateQ_spec_query]; dsimp only [restrictHonest]
            rw [map_eq_bind_pure_comp, bind_assoc]; simp only [Function.comp_apply, pure_bind, mem_support_bind_iff]
            exact ⟨⟨a, ha⟩, by simp, ho⟩))
          (fun ic => by
            have h0 := hQ ic; rw [bind_assoc, simulateQ_bind, simulateQ_spec_query] at h0
            dsimp only [restrictAnsAt] at h0; rw [map_eq_bind_pure_comp, bind_assoc] at h0
            simp only [Function.comp_apply, pure_bind] at h0
            have h1 := ((isQueryBoundP_query_bind_iff _ _ _ _).1 h0).2 ⟨a, hHToShort q a ha⟩
            rw [hPredInr ic q] at h1
            by_cases hEq : clsOf ic = srcCls q
            · rw [hEq, Function.update_self]; simpa [hEq] using h1
            · rw [Function.update_of_ne hEq]; simpa [Ne.symm hEq] using h1)

theorem isQueryBoundP_kiFold_gen {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup} {n : ℕ}
    {ιOut : Type} {spec_out : OracleSpec.{0, 0} ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {σ β : Type}
    (simMPrim : (q : (MPrimGA ℓ Pt).Domain) →
      KiOutComp spec_out ansOut
        { a : (MPrimGA ℓ Pt).Range q // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) q a })
    (clsP : Fin 4 → spec_out.Domain → Bool) (getRCaps : σ → Fin 4 → ℕ)
    (stepGame : (kq : KeyIndQuery S) →
      ((keyIndSpec S).Range kq → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool) → σ →
      ({ a : (keyIndSpec S).Range kq // ShortAnsAt (keyIndSpec S) (fun _ => n) kq a } → σ →
        KiOutComp spec_out ansOut β) → KiOutComp spec_out ansOut β)
    (K_done : Bool → σ → KiOutComp spec_out ansOut β)
    (hSimMP : ∀ (mpq : (MPrimGA ℓ Pt).Domain)
        (K : { a : (MPrimGA ℓ Pt).Range mpq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) mpq a } →
          KiOutComp spec_out ansOut β) (rCaps : Fin 4 → ℕ) (cExec : ℕ), 0 < cExec →
      (∀ a cls, IsQueryBoundP (K a) (fun t => liftPred (clsP cls) t = true)
        (rCaps cls + (![cExec - 1, cExec - 1, 0, 0] : Fin 4 → ℕ) cls)) →
      ∀ cls, IsQueryBoundP (simMPrim mpq >>= K) (fun t => liftPred (clsP cls) t = true)
        (rCaps cls + (![cExec, cExec, 0, 0] : Fin 4 → ℕ) cls))
    (hDone : ∀ b st cExec cls, IsQueryBoundP (K_done b st) (fun t => liftPred (clsP cls) t = true)
      (getRCaps st cls + (![cExec, cExec, 0, 0] : Fin 4 → ℕ) cls))
    (hStepG : ∀ kq cont st cExec
        (K_after : { a : (keyIndSpec S).Range kq // ShortAnsAt (keyIndSpec S) (fun _ => n) kq a } → σ →
          KiOutComp spec_out ansOut β),
      (∀ a st' cls, IsQueryBoundP (K_after a st') (fun t => liftPred (clsP cls) t = true)
        (getRCaps st' cls + (![cExec, cExec, 0, 0] : Fin 4 → ℕ) cls)) →
      ∀ cls, IsQueryBoundP (stepGame kq cont st K_after) (fun t => liftPred (clsP cls) t = true)
        (getRCaps st cls + (![cExec, cExec, 0, 0] : Fin 4 → ℕ) cls)) :
    ∀ (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool) (cExec : ℕ) (st : σ),
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n))) oa)
        (fun q => q matches .inr (.inl _)) cExec →
      ∀ cls : Fin 4, IsQueryBoundP (kiFold simMPrim stepGame K_done oa st)
        (fun t => liftPred (clsP cls) t = true)
        (getRCaps st cls + (![cExec, cExec, 0, 0] : Fin 4 → ℕ) cls) := by
  intro oa; induction oa using OracleComp.inductionOn with
  | pure b => intro cExec st _ cls; exact hDone b st cExec cls
  | query_bind t mx ih =>
      intro cExec st hQB cls; rcases t with u | (mpq | kq)
      · dsimp only [kiFold]; rw [OracleComp.construct_query_bind, isQueryBoundP_query_bind_iff]
        have hF : liftPred (clsP cls) (.inl u : (unifSpec + specAnsAt spec_out ansOut).Domain) = false := rfl
        simp only [hF, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and]
        intro v; rw [simulateQ_bind, simulateQ_spec_query] at hQB; dsimp only [restrictAnsAt] at hQB
        exact ih v cExec st (by simpa using ((isQueryBoundP_query_bind_iff _ _ _ _).1 hQB).2 v) cls
      · rw [simulateQ_bind, simulateQ_spec_query] at hQB; dsimp only [restrictAnsAt] at hQB
        rw [map_eq_bind_pure_comp, bind_assoc] at hQB; simp only [Function.comp_apply, pure_bind] at hQB
        have hStep := (isQueryBoundP_query_bind_iff _ _ _ _).1 hQB
        exact hSimMP mpq _ (getRCaps st) cExec (by simpa using hStep.1) (fun a cls' =>
          ih a.1 (cExec - 1) st (by simpa using hStep.2 ⟨a.1, (shortAnsAt_sum_inl_iff ..).2 a.2⟩) cls') cls
      · rw [simulateQ_bind, simulateQ_spec_query] at hQB; dsimp only [restrictAnsAt] at hQB
        rw [map_eq_bind_pure_comp, bind_assoc] at hQB; simp only [Function.comp_apply, pure_bind] at hQB
        have hStep := (isQueryBoundP_query_bind_iff _ _ _ _).1 hQB
        dsimp only [kiFold]; rw [OracleComp.construct_query_bind]
        exact hStepG kq mx st cExec _
          (fun a st' cls' => ih a.1 cExec st'
            (by simpa using hStep.2 ⟨a.1, (shortAnsAt_sum_inr_iff ..).2 a.2⟩) cls') cls

private theorem isQueryBoundP_mprim2_step {ιOut : Type} {specOut : OracleSpec ιOut} {β : Type}
    {clsP : Fin 4 → specOut.Domain → Bool} {q : specOut.Domain} {target : Fin 4}
    {K : specOut.Range q → OracleComp (unifSpec + specOut) β}
    {rCaps : Fin 4 → ℕ} {cExec : ℕ} (hcPos : 0 < cExec) (hTgt : target = 0 ∨ target = 1)
    (hNe : ∀ cls : Fin 4, cls ≠ target → clsP cls q = false)
    (hK : ∀ a cls, IsQueryBoundP (K a) (fun t => liftPred (clsP cls) t = true)
      (rCaps cls + (![cExec - 1, cExec - 1, 0, 0] : Fin 4 → ℕ) cls)) :
    ∀ cls : Fin 4, IsQueryBoundP
      ((liftM (OracleSpec.query (spec := unifSpec + specOut) (.inr q)) : OracleComp _ _) >>= K)
      (fun t => liftPred (clsP cls) t = true)
      (rCaps cls + (![cExec, cExec, 0, 0] : Fin 4 → ℕ) cls) := fun cls => by
  rw [isQueryBoundP_query_bind_iff]
  by_cases hEq : cls = target
  · subst hEq
    rcases hTgt with rfl | rfl <;>
    · refine ⟨Or.inr (by simp; pm_omega), fun _ => isQueryBoundP_mono_nat (hK _ _) ?_⟩
      simp; split <;> pm_omega
  · have hF : liftPred (clsP cls) (.inr q : (unifSpec + specOut).Domain) = false := hNe cls hEq
    refine ⟨Or.inl (by simp [hF]), fun _ => isQueryBoundP_mono_nat (hK _ cls) ?_⟩
    simp only [hF, Bool.false_eq_true, ↓reduceIte]
    exact Nat.add_le_add_left (by fin_cases cls <;> simp) _

theorem isQueryBoundP_kiPrimEnv_sigDdh_step (ℓ : ℕ) (Pt : Type) [BitCodec Pt] {β : Type}
    (mpq : (MPrimGA ℓ Pt).Domain)
    (K : { a : (MPrimGA ℓ Pt).Range mpq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) mpq a } →
      KiOutComp (MPrimGA ℓ Pt + sigAndDdhSpec) (ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget) β)
    (rCaps : Fin 4 → ℕ) (cExec : ℕ) (hcPos : 0 < cExec)
    (hK : ∀ a cls, IsQueryBoundP (K a) (fun t => liftPred (clsPredFourSum2 cls) t = true)
      (rCaps cls + (![cExec - 1, cExec - 1, 0, 0] : Fin 4 → ℕ) cls)) :
    ∀ cls : Fin 4, IsQueryBoundP ((kiPrimEnv_sigDdh ℓ Pt).simMPrim mpq >>= K)
      (fun t => liftPred (clsPredFourSum2 cls) t = true)
      (rCaps cls + (![cExec, cExec, 0, 0] : Fin 4 → ℕ) cls) := by
  rcases mpq with pq | spq <;>
    (dsimp only [kiPrimEnv_sigDdh]; rw [map_eq_bind_pure_comp, bind_assoc]
     simp only [Function.comp_apply, pure_bind])
  · exact isQueryBoundP_mprim2_step (target := 0) hcPos (Or.inl rfl)
      (fun cls hne => by fin_cases cls <;> first | exact absurd rfl hne | rfl) (fun _ => hK _)
  · exact isQueryBoundP_mprim2_step (target := 1) hcPos (Or.inr rfl)
      (fun cls hne => by fin_cases cls <;> first | exact absurd rfl hne | rfl) (fun _ => hK _)

theorem isQueryBoundP_kiPrimEnv_shcr_step (ℓ : ℕ) (Pt : Type) [BitCodec Pt] {β : Type}
    (mpq : (MPrimGA ℓ Pt).Domain)
    (K : { a : (MPrimGA ℓ Pt).Range mpq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) mpq a } →
      KiOutComp (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) β)
    (rCaps : Fin 4 → ℕ) (cExec : ℕ) (hcPos : 0 < cExec)
    (hK : ∀ a cls, IsQueryBoundP (K a) (fun t => liftPred (clsPredTwoSum cls) t = true)
      (rCaps cls + (![cExec - 1, cExec - 1, 0, 0] : Fin 4 → ℕ) cls)) :
    ∀ cls : Fin 4, IsQueryBoundP ((kiPrimEnv_shcr ℓ Pt).simMPrim mpq >>= K)
      (fun t => liftPred (clsPredTwoSum cls) t = true)
      (rCaps cls + (![cExec, cExec, 0, 0] : Fin 4 → ℕ) cls) := by
  rcases mpq with pq | spq
  · exact isQueryBoundP_mprim2_step (target := 0) hcPos (Or.inl rfl)
      (fun cls hne => by fin_cases cls <;> first | exact absurd rfl hne | rfl) hK
  · exact isQueryBoundP_mprim2_step (target := 1) hcPos (Or.inr rfl)
      (fun cls hne => by fin_cases cls <;> first | exact absurd rfl hne | rfl) hK

private theorem allGameQueriesFit_liftM_prob_mem {ι : Type} {G : OracleSpec ι} [BitCodec G.Domain]
    {α β : Type} {n : ℕ} (m : ProbComp α) (k : α → OracleComp (unifSpec + G) β)
    (h : AllGameQueriesFit n ((liftM m : OracleComp (unifSpec + G) α) >>= k))
    {a : α} (ha : a ∈ support m) : AllGameQueriesFit n (k a) := by
  induction m using OracleComp.inductionOn with
  | pure x => simp only [support_pure, Set.mem_singleton_iff] at ha; subst ha; simpa using h
  | query_bind u mx ih =>
      obtain ⟨v, _, hav⟩ := (mem_support_bind_iff _ _ _).1 ha; exact ih v (h v) hav

section AdvBoundedSteps
variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
  {S : Setup}

theorem kiClose_simMPrimAdv_mprim_eq (MP : ModelPrimBundle ℓ Pt)
    (mpq : (MPrimGA ℓ Pt).Domain)
    (mx : (MPrimGA ℓ Pt).Range mpq → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool) :
    simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
      ((liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S))
        (.inr (.inl mpq))) : OracleComp _ _) >>= mx) =
    liftComp (mprimProbImpl ℓ Pt MP mpq) (unifSpec + keyIndSpec S) >>=
      fun a' => simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (mx a') := by
  rw [simulateQ_bind, simulateQ_spec_query, liftComp_eq_liftM]; rcases mpq with _ | _ <;> rfl

omit [BitCodec Pt] in
theorem kiClose_simMPrimAdv_keyInd_eq (MP : ModelPrimBundle ℓ Pt)
    (kq : KeyIndQuery S)
    (mx : (keyIndSpec S).Range kq → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool) :
    simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
      ((liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S))
        (.inr (.inr kq))) : OracleComp _ _) >>= mx) =
    (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inr kq)) : OracleComp _ _) >>=
      fun a => simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (mx a) := by
  rw [simulateQ_bind, simulateQ_spec_query]; rfl

omit [BitCodec Pt] in
theorem advGameBounded_unif_step [Inhabited Pt] {MP : ModelPrimBundle ℓ Pt}
    {fuel n : ℕ} {rem : Fin 2 → ℕ} {u : unifSpec.Domain}
    {mx : unifSpec.Range u → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool}
    (hAdv : AdvGameBounded (keyIndGame S) fuel rem n
      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
        ((liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inl u)) :
          OracleComp _ _) >>= mx)))
    (v : unifSpec.Range u) :
    AdvGameBounded (keyIndGame S) fuel rem n
      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (mx v)) := by
  obtain ⟨hF, hC, hFit⟩ := hAdv
  rw [simulateQ_bind, simulateQ_spec_query] at hF hFit; dsimp only [simMPrimAdv] at hF hFit
  refine ⟨by simpa using ((isQueryBoundP_query_bind_iff _ _ _ _).1 hF).2 v, fun k => ?_, hFit v⟩
  have hk := hC k; rw [simulateQ_bind, simulateQ_spec_query] at hk; dsimp only [simMPrimAdv] at hk
  simpa [isGameKind] using ((isQueryBoundP_query_bind_iff _ _ _ _).1 hk).2 v

theorem advGameBounded_mprim_step [Inhabited Pt] {MP : ModelPrimBundle ℓ Pt}
    {fuel n : ℕ} {rem : Fin 2 → ℕ} {mpq : (MPrimGA ℓ Pt).Domain}
    {mx : (MPrimGA ℓ Pt).Range mpq → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool}
    (hAdv : AdvGameBounded (keyIndGame S) fuel rem n
      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
        ((liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S))
          (.inr (.inl mpq))) : OracleComp _ _) >>= mx)))
    {a : (MPrimGA ℓ Pt).Range mpq} (ha : a ∈ support (mprimProbImpl ℓ Pt MP mpq)) :
    AdvGameBounded (keyIndGame S) fuel rem n
      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (mx a)) := by
  have hSimEq := kiClose_simMPrimAdv_mprim_eq (S := S) MP mpq mx
  rw [liftComp_eq_liftM] at hSimEq
  obtain ⟨hF, hC, hFit⟩ := hAdv; rw [hSimEq] at hF hFit
  refine ⟨aflIsQueryBoundP_liftM_prob_mem (fun _ => by simp) _ hF ha, fun k => ?_,
    allGameQueriesFit_liftM_prob_mem _ _ hFit ha⟩
  have hk := hC k; rw [hSimEq] at hk
  exact aflIsQueryBoundP_liftM_prob_mem (fun _ => by simp [isGameKind]) _ hk ha

omit [BitCodec Pt] in
theorem advGameBounded_keyInd_step [Inhabited Pt] {MP : ModelPrimBundle ℓ Pt}
    {fuel' n : ℕ} {rem : Fin 2 → ℕ} {kq : (keyIndSpec S).Domain}
    {mx : (keyIndSpec S).Range kq → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool}
    (hAdv : AdvGameBounded (keyIndGame S) (fuel' + 1) rem n
      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
        ((liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S))
          (.inr (.inr kq))) : OracleComp _ _) >>= mx))) :
    (BitCodec.encode kq).length ≤ n ∧ 0 < rem (keyIndQueryKind kq) ∧
    ∀ a : (keyIndSpec S).Range kq,
      AdvGameBounded (keyIndGame S) fuel'
        (Function.update rem (keyIndQueryKind kq) (rem (keyIndQueryKind kq) - 1)) n
        (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (mx a)) := by
  have hSimK := kiClose_simMPrimAdv_keyInd_eq (S := S) MP kq mx
  obtain ⟨hF, hC, hFit⟩ := hAdv; rw [hSimK] at hF hFit
  refine ⟨hFit.1, ?_, fun a => ⟨by simpa using ((isQueryBoundP_query_bind_iff _ _ _ _).1 hF).2 a,
    fun k => ?_, hFit.2 a⟩⟩
  · have hk := hC (keyIndQueryKind kq); rw [hSimK] at hk
    simpa [isGameKind, keyIndGame, nativeGameCodec] using ((isQueryBoundP_query_bind_iff _ _ _ _).1 hk).1
  · have hk := hC k; rw [hSimK] at hk; have hk1 := (isQueryBoundP_query_bind_iff _ _ _ _).1 hk
    by_cases hEq : k = keyIndQueryKind kq
    · subst hEq; simpa [Function.update_self, isGameKind, keyIndGame, nativeGameCodec] using hk1.2 a
    · have hValNe : (keyIndQueryKind kq).val ≠ k.val := fun h => hEq (Fin.ext h.symm)
      simpa [Function.update_of_ne hEq, isGameKind, keyIndGame, nativeGameCodec, hValNe] using hk1.2 a

end AdvBoundedSteps

theorem kiFold_congr_eqOnAnsAt {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup} {n : ℕ}
    {ιOut : Type} {spec_out : OracleSpec.{0, 0} ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {σ β : Type}
    (simMPrim : (q : (MPrimGA ℓ Pt).Domain) →
      KiOutComp spec_out ansOut
        { a : (MPrimGA ℓ Pt).Range q // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) q a })
    (stepGame : (kq : KeyIndQuery S) →
      ((keyIndSpec S).Range kq → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool) → σ →
      ({ a : (keyIndSpec S).Range kq // ShortAnsAt (keyIndSpec S) (fun _ => n) kq a } → σ →
        KiOutComp spec_out ansOut β) → KiOutComp spec_out ansOut β)
    (K_done : Bool → σ → KiOutComp spec_out ansOut β)
    (RComp : KiOutComp spec_out ansOut β → KiOutComp spec_out ansOut β → Prop)
    (hDone : ∀ b st, RComp (K_done b st) (K_done b st))
    (hBindUnif : ∀ (u : unifSpec.Domain)
        (k₁ k₂ : unifSpec.Range u → KiOutComp spec_out ansOut β),
      (∀ v, RComp (k₁ v) (k₂ v)) →
      RComp ((liftM (OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl u)) :
          OracleComp _ _) >>= k₁)
        ((liftM (OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl u)) :
          OracleComp _ _) >>= k₂))
    (hBindMP : ∀ (mpq : (MPrimGA ℓ Pt).Domain)
        (k₁ k₂ : { a : (MPrimGA ℓ Pt).Range mpq //
          ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) mpq a } → KiOutComp spec_out ansOut β),
      (∀ a, RComp (k₁ a) (k₂ a)) → RComp (simMPrim mpq >>= k₁) (simMPrim mpq >>= k₂))
    (hStepG : ∀ kq mx my st k₁ k₂,
      (∀ a, ShortAnsAt (keyIndSpec S) (fun _ => n) kq a →
        eqOnAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)) (mx a) (my a)) →
      (∀ a st', RComp (k₁ a st') (k₂ a st')) → RComp (stepGame kq mx st k₁) (stepGame kq my st k₂)) :
    ∀ (X Y : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool) (st : σ),
      eqOnAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)) X Y →
      RComp (kiFold simMPrim stepGame K_done X st) (kiFold simMPrim stepGame K_done Y st) := by
  intro X; induction X using OracleComp.inductionOn with
  | pure b => intro Y st hE; rw [eqOnAnsAt_pure_left hE]; exact hDone b st
  | query_bind t mx ih =>
      intro Y st hE; rcases t with u | (mpq | kq)
      · obtain ⟨my, rfl, hmy⟩ := eqOnAnsAt_queryBind_inl_left hE
        exact hBindUnif u _ _ fun v => ih v (my v) st (hmy v)
      · obtain ⟨my, rfl, hmy⟩ := eqOnAnsAt_queryBind_inr_left hE
        exact hBindMP mpq _ _ fun a => ih a.1 (my a.1) st
          (hmy a.1 ((shortAnsAt_sum_inl_iff (mprimAnsBudget ℓ) (fun _ => n) mpq a.1).2 a.2))
      · obtain ⟨my, rfl, hmy⟩ := eqOnAnsAt_queryBind_inr_left hE
        exact hStepG kq mx my st _ _
          (fun a ha => hmy a ((shortAnsAt_sum_inr_iff (mprimAnsBudget ℓ) (fun _ => n) kq a).2 ha))
          (fun a st' => ih a.1 (my a.1) st'
            (hmy a.1 ((shortAnsAt_sum_inr_iff (mprimAnsBudget ℓ) (fun _ => n) kq a.1).2 a.2)))

theorem pqPrimAnsBudget_eq_primAnsBudget : pqPrimAnsBudget = primAnsBudget := by
  funext q; cases q <;> rfl

theorem update_sub1_le {k i : Fin 2} {f g : Fin 2 → ℕ} (h0 : f 0 ≤ g 0) (h1 : f 1 ≤ g 1) :
    Function.update f k (f k - 1) i ≤ g i := by
  by_cases h : i = k
  · subst h; rw [Function.update_self]; fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one] <;> pm_omega
  · rw [Function.update_of_ne h]; fin_cases i <;> assumption

theorem decode_sum_prefix {α β : Type} [BitCodec α] [BitCodec β] :
    ∀ {bs : List Bool} {x : α ⊕ β} {rem : List Bool},
      BitCodec.decode (α := α ⊕ β) bs = some (x, rem) →
      match x with
      | .inl a => ∃ rest, bs = false :: rest ∧ BitCodec.decode (α := α) rest = some (a, rem)
      | .inr b => ∃ rest, bs = true :: rest ∧ BitCodec.decode (α := β) rest = some (b, rem) := by
  intro bs x rem h; cases bs with
  | nil => simp [BitCodec.decode] at h
  | cons b rest =>
      cases b <;>
        (simp only [BitCodec.decode, Option.map_eq_some_iff] at h
         obtain ⟨⟨v, r⟩, hDec, hEq⟩ := h; injection hEq with hx hr; subst hx; subst hr
         exact ⟨rest, rfl, hDec⟩)

theorem mkLoad_of_le_ramWireMin {r w slotWords : ℕ} (G_geom : BankGeom w slotWords)
    (hInBank : 1 + wordsFor w ramWireMin ≤ bankSz w)
    (snap : RAMSnapshot r) (bs : List Bool) (hLen : bs.length ≤ ramWireMin) :
    ∃ c₀ : RAMCfg r, ramLoad w snap bs = some c₀ := by
  have hw64 := G_geom.hw_lo; have hw0 : 0 < w := by pm_omega
  have hFitB : Fits w bs.length := ki_fits_of_lt_64 hw64 (lt_of_le_of_lt hLen (by unfold ramWireMin; decide))
  have hFitWs : Fits w ((packBits w bs).length + 1) := by
    rw [packBits_length hw0]; have := wordsFor_mono w hLen; have := G_geom.pow_eq; unfold Fits; pm_omega
  exact ⟨_, by unfold ramLoad; simp only [hFitB, hFitWs, and_self, ↓reduceIte]; rfl⟩

private theorem ramRunWithin_time_le_maxTime {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} :
    ∀ (fuel : ℕ) (c : RAMCfg r) (out : List Bool) (c_end : RAMCfg r),
      some (out, c_end) ∈ support (ramRunWithin (spec := spec) w RAMMacros.none p maxTime fuel c) →
      c_end.time ≤ maxTime
  | 0, _, _, _, hMem => by simp [ramRunWithin] at hMem
  | fuel + 1, c, out, c_end, hMem => by
      dsimp only [ramRunWithin, ramStepWithin] at hMem
      cases hp : p[c.pc]? with
      | none => simp [hp] at hMem
      | some instr =>
          simp only [hp] at hMem; split_ifs at hMem with hPre
          · obtain ⟨step, hStepIn, hCont⟩ := (mem_support_bind_iff ..).1 hMem
            obtain ⟨s', _, hs'⟩ := (mem_support_bind_iff ..).1 hStepIn
            cases s' with
            | fault => simp only [support_pure, Set.mem_singleton_iff] at hs'; subst hs'; simp at hCont
            | halt o' c' =>
                dsimp only at hs'; split_ifs at hs' with hLe <;>
                  (simp only [support_pure, Set.mem_singleton_iff] at hs'; subst hs')
                · simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at hCont
                  exact hCont.2 ▸ hLe
                · simp at hCont
            | next c' =>
                dsimp only at hs'; split_ifs at hs' with hLe <;>
                  (simp only [support_pure, Set.mem_singleton_iff] at hs'; subst hs')
                · exact ramRunWithin_time_le_maxTime fuel c' out c_end hCont
                · simp at hCont
          · simp at hMem

theorem ramExec_time_le_maxTime {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} {c : RAMCfg r} {out : List Bool} {c_end : RAMCfg r}
    (hMem : some (out, c_end) ∈ support (ramExec (spec := spec) w p maxTime c)) :
    c_end.time ≤ maxTime := by
  by_cases hT : c.time ≤ maxTime
  · rw [← ramRunWithin_eq_ramExec w p maxTime (maxTime - c.time) c (by pm_omega)] at hMem
    exact ramRunWithin_time_le_maxTime _ c out c_end hMem
  · rw [← ramRunWithin_eq_ramExec w p maxTime 0 c (by pm_omega)] at hMem; simp [ramRunWithin] at hMem

private theorem ramRunWithin_queries_le_of_qb2 {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} :
    ∀ (fuel : ℕ) (c : RAMCfg r) (Q : ℕ),
      IsQueryBoundP (ramRunWithin (spec := spec) w RAMMacros.none p maxTime fuel c)
        (fun q : (unifSpec + spec).Domain => q.isRight = true) Q →
      ∀ (out : List Bool) (c_end : RAMCfg r),
        some (out, c_end) ∈ support (ramRunWithin (spec := spec) w RAMMacros.none p maxTime fuel c) →
        c_end.queries ≤ c.queries + Q
  | 0, _, _, _, _, _, hMem => by simp [ramRunWithin] at hMem
  | fuel + 1, c, Q, hQB, out, c_end, hMem => by
      dsimp only [ramRunWithin, ramStepWithin] at hQB hMem
      cases hp0 : p[c.pc]? with
      | none => simp [hp0] at hMem
      | some instr =>
          simp only [hp0] at hQB hMem; split_ifs at hQB hMem with hPre
          · cases instr with
            | rand d s =>
                dsimp only [ramStep] at hQB hMem; rw [hp0] at hQB hMem; simp only [bind_assoc] at hQB hMem
                obtain ⟨_, hn⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hQB
                obtain ⟨v, _, hMemV⟩ := (mem_support_bind_iff ..).1 hMem
                have hQBV := hn v; simp only [Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte] at hQBV
                split_ifs at hQBV hMemV with hFitV
                · simp only [pure_bind] at hQBV hMemV
                  split_ifs at hQBV hMemV with hPost
                  · simp only [pure_bind] at hQBV hMemV
                    exact ramRunWithin_queries_le_of_qb2 fuel _ Q hQBV out c_end hMemV
                  · simp at hMemV
                · simp at hMemV
            | query ptr len outR outLen =>
                dsimp only [ramStep] at hQB hMem; rw [hp0] at hQB hMem; dsimp only at hQB hMem
                split_ifs at hQB hMem with hFitIn
                · cases hDec : BitCodec.decode (α := spec.Domain)
                      (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
                  | none => simp [hDec] at hMem
                  | some qr =>
                      rcases qr with ⟨q, rem⟩; simp only [hDec, bind_assoc] at hQB hMem
                      obtain ⟨hPos, hn⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hQB
                      have hQPos : 0 < Q := hPos.resolve_left (by simp)
                      obtain ⟨ans, _, hMemA⟩ := (mem_support_bind_iff ..).1 hMem
                      have hQBA := hn ans; simp only [Sum.isRight_inr, ↓reduceIte] at hQBA
                      split_ifs at hQBA hMemA with hFitOut
                      · simp only [pure_bind] at hQBA hMemA
                        split_ifs at hQBA hMemA with hPost
                        · simp only [pure_bind] at hQBA hMemA
                          have hIH := ramRunWithin_queries_le_of_qb2 fuel _ (Q - 1) hQBA out c_end hMemA
                          dsimp only at hIH; pm_omega
                        · simp at hMemA
                      · simp at hMemA
                · simp at hMem
            | _ =>
                have hStep : ∃ s : RAMStep r, ramStep (spec := spec) w RAMMacros.none p c = pure s ∧
                    (∀ c', s = .next c' → c'.queries = c.queries) ∧
                    (∀ o' c', s = .halt o' c' → c'.queries = c.queries) := by
                  unfold ramStep; rw [hp0]
                  repeat (first | exact ⟨_, rfl, by rintro _ ⟨⟩; rfl, by rintro _ _ ⟨⟩; rfl⟩
                                | exact ⟨_, rfl, by rintro _ ⟨⟩, by rintro _ _ ⟨⟩; rfl⟩
                                | exact ⟨_, rfl, by rintro _ ⟨⟩; rfl, by rintro _ _ ⟨⟩⟩
                                | exact ⟨_, rfl, by rintro _ ⟨⟩, by rintro _ _ ⟨⟩⟩
                                | (dsimp only [RAMMacros.none]; split_ifs) | simp only [ite_self])
                obtain ⟨s, hs, hN, hH⟩ := hStep; rw [hs, pure_bind] at hQB hMem
                cases s with
                | fault => simp at hMem
                | halt o' c' =>
                    have hq := hH o' c' rfl; dsimp only at hMem; split_ifs at hMem
                    · simp only [pure_bind, support_pure, Set.mem_singleton_iff,
                        Option.some.injEq, Prod.mk.injEq] at hMem
                      rcases hMem with ⟨_, rfl⟩; pm_omega
                    · simp at hMem
                | next c' =>
                    have hq := hN c' rfl; dsimp only at hQB hMem; split_ifs at hQB hMem
                    · simp only [pure_bind] at hQB hMem
                      have := ramRunWithin_queries_le_of_qb2 fuel c' Q hQB out c_end hMem; pm_omega
                    · simp at hMem
          · simp at hMem

private theorem isQueryBoundP_bind_fst {ι : Type} {spec : OracleSpec ι} {α β : Type}
    (m : OracleComp spec α) (f : α → OracleComp spec β)
    (P : ι → Prop) [DecidablePred P] (k : ℕ) (h : IsQueryBoundP (m >>= f) P k) :
    IsQueryBoundP m P k := by
  induction m using OracleComp.inductionOn generalizing k with
  | pure _ => simp
  | query_bind t mx ih =>
      rw [bind_assoc, isQueryBoundP_query_bind_iff] at h; rw [isQueryBoundP_query_bind_iff]
      exact ⟨h.1, fun v => ih v _ (h.2 v)⟩

theorem isQueryBoundP_map_of {ι : Type} {spec : OracleSpec ι} {α β : Type}
    {m : OracleComp spec α} {P : ι → Prop} [DecidablePred P] {k : ℕ}
    (f : α → β) (h : IsQueryBoundP m P k) : IsQueryBoundP (f <$> m) P k := by
  induction m using OracleComp.inductionOn generalizing k with
  | pure _ => simp
  | query_bind t mx ih =>
      rw [isQueryBoundP_query_bind_iff] at h
      rw [map_eq_bind_pure_comp, bind_assoc, isQueryBoundP_query_bind_iff]
      exact ⟨h.1, fun v => by rw [← map_eq_bind_pure_comp]; exact ih v (h.2 v)⟩

theorem coupPure_trans {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β γ : Type}
    {R₁ : α → β → Prop} {R₂ : β → γ → Prop}
    {x : OracleComp spec α} {y : OracleComp spec β} {z : OracleComp spec γ}
    (h₁ : CoupPure R₁ x y) (h₂ : CoupPure R₂ y z) :
    CoupPure (fun a c => ∃ b, R₁ a b ∧ R₂ b c) x z := by
  obtain ⟨J₁, rfl, hy₁, hR₁⟩ := h₁; obtain ⟨J₂, hy₂, rfl, hR₂⟩ := h₂
  have hAux : ∀ (A : OracleComp spec (α × β)) (B : OracleComp spec (β × γ)),
      (∀ p ∈ support A, R₁ p.1 p.2) → (∀ q ∈ support B, R₂ q.1 q.2) →
      Prod.snd <$> A = Prod.fst <$> B →
      CoupPure (fun a c => ∃ b, R₁ a b ∧ R₂ b c) (Prod.fst <$> A) (Prod.snd <$> B) := by
    intro A; induction A using OracleComp.inductionOn with
    | pure p =>
        intro B hA hB hEq; cases B with
        | pure q =>
            change PFunctor.FreeM.pure p.2 = PFunctor.FreeM.pure q.1 at hEq; injection hEq with hpq
            exact ⟨pure (p.1, q.2), by simp, by simp, fun r hr => by
              simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr
              exact ⟨p.2, hA p (by simp), hpq ▸ hB q (by simp)⟩⟩
        | queryBind t' m₂ =>
            change PFunctor.FreeM.pure p.2 =
              OracleComp.queryBind (spec := spec) t' (fun v => Prod.fst <$> m₂ v) at hEq
            nomatch hEq
    | query_bind t m₁ ih =>
        intro B hA hB hEq; cases B with
        | pure q =>
            change OracleComp.queryBind (spec := spec) t (fun v => Prod.snd <$> m₁ v) =
              PFunctor.FreeM.pure q.1 at hEq
            nomatch hEq
        | queryBind t' m₂ =>
            change OracleComp.queryBind (spec := spec) t (fun v => Prod.snd <$> m₁ v) =
              OracleComp.queryBind (spec := spec) t' (fun v => Prod.fst <$> m₂ v) at hEq
            injection hEq with ht hm; subst ht
            have hm' : (fun v => Prod.snd <$> m₁ v) = (fun v => Prod.fst <$> m₂ v) := eq_of_heq hm
            have hSub : ∀ v : spec.Range t, ∃ Jv : OracleComp spec (α × γ),
                Prod.fst <$> Jv = Prod.fst <$> m₁ v ∧ Prod.snd <$> Jv = Prod.snd <$> m₂ v ∧
                ∀ r ∈ support Jv, ∃ b, R₁ r.1 b ∧ R₂ b r.2 := fun v =>
              ih v (m₂ v) (fun p hp => hA p (by rw [mem_support_bind_iff]; exact ⟨v, by simp, hp⟩))
                (fun q hq => hB q (by
                  change q ∈ support (liftM (OracleSpec.query (spec := spec) t) >>= m₂)
                  rw [mem_support_bind_iff]; exact ⟨v, by simp, hq⟩)) (congrFun hm' v)
            refine ⟨OracleComp.queryBind (spec := spec) t (fun v => Classical.choose (hSub v)),
              congrArg (OracleComp.queryBind (spec := spec) t) (funext fun v => (Classical.choose_spec (hSub v)).1),
              congrArg (OracleComp.queryBind (spec := spec) t) (funext fun v => (Classical.choose_spec (hSub v)).2.1),
              fun r hr => by
                change r ∈ support (liftM (OracleSpec.query (spec := spec) t) >>= fun v => Classical.choose (hSub v)) at hr
                obtain ⟨v, _, hv⟩ := (mem_support_bind_iff ..).1 hr
                exact (Classical.choose_spec (hSub v)).2.2 r hv⟩
  exact hAux J₁ J₂ hR₁ hR₂ (hy₁.trans hy₂.symm)

theorem ramPhaseHaltsStepAt_of_coup_noQ {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T Q S : ℕ} {p : RAMProgram r} {ansBudget : spec.Domain → ℕ}
    {post : List Bool → RAMSnapshot r → Prop} {snap : RAMSnapshot r} {bs : List Bool}
    {c₀ : RAMCfg r} (hNE : ShortAnsNonemptyAt spec ansBudget) (hLoad : ramLoad w snap bs = some c₀)
    (hQB : IsQueryBoundP (evalRAMPhase (spec := spec) w RAMMacros.none p T snap bs)
      (fun q : (unifSpec + spec).Domain => q.isRight = true) Q)
    (hExec : ∀ o ∈ supportAnsAt (spec := spec) ansBudget (ramExec (spec := spec) w p T c₀),
      ∃ out c_end, o = some (out, c_end) ∧ c_end.time ≤ T ∧
        (∀ a ∈ c_end.touched, a < S) ∧ post out ⟨c_end.data, c_end.touched⟩) :
    RAMPhaseHaltsStepAt spec w p T Q S ansBudget (fun _ => True) post snap bs := by
  have hZero : c₀.time = 0 ∧ c₀.queries = 0 := by
    unfold ramLoad at hLoad; dsimp only at hLoad; split_ifs at hLoad; cases hLoad; exact ⟨rfl, rfl⟩
  have hQBRW : IsQueryBoundP (ramRunWithin (spec := spec) w RAMMacros.none p T T c₀)
      (fun q : (unifSpec + spec).Domain => q.isRight = true) Q := by
    unfold evalRAMPhase at hQB
    have h1 := isQueryBoundP_bind_fst _ _ _ _ hQB
    rw [ramRunPhase_eq_ramExec, hLoad] at h1; rwa [ramRunWithin_eq_ramExec w p T T c₀ (by pm_omega)]
  refine ⟨c₀, hLoad, (np_ramRunHaltsAt_iff ..).1 ?_⟩
  refine ramRunHaltsAt_of_supportAnsAt spec hNE (fun _ _ => trivial) fun o ho => ?_
  have hoMem := supportAnsAt_subset_support ansBudget _ ho
  rw [ramRunWithin_eq_ramExec w p T T c₀ (by pm_omega)] at ho
  obtain ⟨out, c_end, rfl, ht, hlt, hp⟩ := hExec o ho
  have hq := ramRunWithin_queries_le_of_qb2 T c₀ Q hQBRW out c_end hoMem
  exact ⟨out, c_end, rfl, ht, by pm_omega, card_le_of_forall_lt hlt, hp, trivial⟩

theorem stepFuel_le_perKind2 {S : Setup} (tBase : ℕ) (tK : List ℕ) (w n : ℕ)
    (hLenK : tK.length = 2) {kq : KeyIndQuery S} (hFit : (BitCodec.encode kq).length ≤ n) :
    stepFuel w tBase tK (keyIndGame S) kq ≤ tK.getD (keyIndQueryKind kq).val 0 + ramKindIO w n := by
  unfold stepFuel ramKindIO; cases hL : tK with
  | nil => rw [hL] at hLenK; simp at hLenK
  | cons hd tl =>
      have hkLt : (keyIndQueryKind kq).val < (hd :: tl).length := by
        rw [← hL, hLenK]; exact (keyIndQueryKind kq).isLt
      have hGet : (hd :: tl).getD (keyIndQueryKind kq).val tBase =
          (hd :: tl).getD (keyIndQueryKind kq).val 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkLt]
      change min _ ((hd :: tl).getD (keyIndQueryKind kq).val tBase + _) ≤ _
      rw [hGet]; refine le_trans (Nat.min_le_right _ _) ?_
      have := Nat.mul_le_mul_left runnerIOK (Nat.add_le_add_right (Nat.div_le_div_right (c := w) hFit) 1)
      change _ + runnerIOK * ((BitCodec.encode kq).length / w + 1) ≤ _; pm_omega

theorem kiClose_honest_eq_of_coup_some {ι : Type} {spec : OracleSpec.{0, 0} ι} {α Out : Type}
    [BitCodec Out] {dOut : Out} {mExec : OracleComp spec (Option (List Bool × α))}
    {sem : OracleComp spec Out}
    (hCoup : CoupPure
      (fun o_L o_sem => ∃ outBits a y' rem, o_L = some (outBits, a) ∧
        BitCodec.decode (α := Out) outBits = some (y', rem) ∧ ∀ y, o_sem = some y → y' = y)
      mExec (some <$> sem)) :
    ((fun o => match o with | some (bs, _) => decodeOrDefault dOut bs | none => dOut) <$> mExec) =
      sem := by
  obtain ⟨J, hJ1, hJ2, hJR⟩ := hCoup
  have hLHS : ((fun o => match o with | some (bs, _) => decodeOrDefault dOut bs | none => dOut) <$> mExec) =
      (fun pr => match pr.1 with | some (bs, _) => decodeOrDefault dOut bs | none => dOut) <$> J := by
    rw [← hJ1, Functor.map_map]
  have hRHS : sem = (fun pr => match pr.2 with | some y => y | none => dOut) <$> J := by
    have hMap : (fun oy : Option Out => match oy with | some y => y | none => dOut) <$>
        (some <$> sem) = sem := by simp [Functor.map_map]
    rw [← hMap, ← hJ2, Functor.map_map]
  rw [hLHS, hRHS, map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  refine bind_congr_of_forall_mem_support J fun pr hpr => ?_
  obtain ⟨outBits, _, y', rem, hO1, hDec, hEqY⟩ := hJR pr hpr
  have hMem2 : pr.2 ∈ support (some <$> sem) := by rw [← hJ2, support_map]; exact ⟨pr, hpr, rfl⟩
  rw [support_map, Set.mem_image] at hMem2; obtain ⟨y, _, hEq⟩ := hMem2
  dsimp only [Function.comp_apply]; rw [hO1, ← hEq]; dsimp only [decodeOrDefault]; rw [hDec, hEqY y hEq.symm]

end SemanticHelpers

/-! ## §2. Shared Layout, Frame, Bit-Bound, & Program-Gadget Helpers -/

section LayoutAndFrameHelpers

theorem progAllowed_append_iff {r : ℕ} {regOK : Fin r → Bool} {tgtOK : ℕ → Prop}
    {p₁ p₂ : RAMProgram r} :
    ProgAllowed regOK tgtOK (p₁ ++ p₂) ↔
      ProgAllowed regOK tgtOK p₁ ∧ ProgAllowed regOK tgtOK p₂ :=
  ⟨fun h => ⟨fun x hx => h x (List.mem_append_left _ hx), fun x hx => h x (List.mem_append_right _ hx)⟩,
   fun ⟨h1, h2⟩ x hx => (List.mem_append.1 hx).elim (h1 x) (h2 x)⟩

theorem progSmallC_append_iff {r : ℕ} {p₁ p₂ : RAMProgram r} :
    ProgSmallC (p₁ ++ p₂) ↔ ProgSmallC p₁ ∧ ProgSmallC p₂ :=
  ⟨fun h => ⟨fun x hx => h x (List.mem_append_left _ hx), fun x hx => h x (List.mem_append_right _ hx)⟩,
   fun ⟨h1, h2⟩ x hx => (List.mem_append.1 hx).elim (h1 x) (h2 x)⟩

theorem progAt_step {r : ℕ} {p seg rest : RAMProgram r} {a b : ℕ}
    (h : ProgAt p a (seg ++ rest)) (hb : a + seg.length = b) : ProgAt p a seg ∧ ProgAt p b rest := by
  obtain ⟨h1, h2⟩ := ProgAt.split_append h; exact ⟨h1, hb ▸ h2⟩

theorem kiClose_bits_append {r : ℕ} {p q : RAMProgram r} {a b : ℕ}
    (hp : (p.map ramInstrBits).sum ≤ a) (hq : (q.map ramInstrBits).sum ≤ b) :
    ((p ++ q).map ramInstrBits).sum ≤ a + b := by
  rw [List.map_append, List.sum_append]; exact Nat.add_le_add hp hq

theorem kiClose_immCapC_lt_small {k : ℕ} (hk : k ≤ 8) : k < immCapC := by
  unfold immCapC; pm_omega

theorem kiClose_copyWords_allow {r_A : ℕ} {tgtOK : ℕ → Prop}
    (rCnt : KiReg r_A) (basePC : ℕ) (hIn : ∀ t, basePC ≤ t → t ≤ basePC + 8 → tgtOK t) :
    ProgAllowed (fun rg : KiReg r_A => !isProtectedCapReg rg) tgtOK
      (copyWordsCode regSrcB regOutPtr rCnt regOne regCur regTmp1 regTmp2 basePC) := by
  simp [copyWordsCode, ProgAllowed, InstrAllowed, regCur, regTmp1, regTmp2,
    not_isProtectedCapReg_sys, hIn (basePC + 8) (by pm_omega) (by pm_omega),
    hIn (basePC + 1) (by pm_omega) (by pm_omega)]

theorem kiClose_copyWords_small {r_A basePC : ℕ} (rCnt : KiReg r_A)
    (hCnt : RegSmall rCnt = true) (hPC : basePC + 9 < immCapC) :
    ProgSmallC (copyWordsCode regSrcB regOutPtr rCnt regOne regCur regTmp1 regTmp2 basePC) :=
  copyWordsCode_progSmallC regSrcB regOutPtr rCnt regOne regCur regTmp1 regTmp2 basePC
    (regSmall_sys _) (regSmall_sys _) hCnt (regSmall_sys _) (regSmall_sys _)
    (regSmall_sys _) (regSmall_sys _) hPC

theorem kiClose_reloc_allow {r_A w r₀ : ℕ} {tgtOK : ℕ → Prop} (j : Fin 8) (hr₀ : r₀ ≤ 256)
    (basePC rCallPC exitPC abortPC base : ℕ) (p₀ : RAMProgram r₀)
    (hT1 : ∀ t, base ≤ t → tgtOK t) (hRC : tgtOK rCallPC) (hAb : tgtOK abortPC)
    (hB : base ≤ basePC) (hE : base ≤ exitPC) :
    ProgAllowed (fun rg : KiReg r_A => !isProtectedCapReg rg) tgtOK
      (relocCallUnit2 (embStage j hr₀) regBank (stageBank w j) (bankSz w)
        basePC rCallPC exitPC abortPC p₀) :=
  relocCallUnit2_progAllowed (embStage j hr₀) regBank (stageBank w j) (bankSz w)
    basePC rCallPC exitPC abortPC p₀ hRC (hT1 _ hE) hAb (fun _ ht => hT1 _ (le_trans hB ht))

theorem kiClose_reloc_bits {r_A w slotWords r₀ : ℕ} {hr₀ : r₀ ≤ 256}
    (G_geom : BankGeom w slotWords) (j : Fin 8) (basePC rCallPC exitPC abortPC : ℕ)
    (p₀ : RAMProgram r₀) (hEnd : basePC + stageUnitLen2 r_A j hr₀ p₀ < immCapC)
    (hRC : rCallPC < immCapC) (hEx : exitPC < immCapC) (hAb : abortPC < immCapC) :
    ((relocCallUnit2 (r_A := r_A) (embStage j hr₀) regBank (stageBank w j) (bankSz w)
      basePC rCallPC exitPC abortPC p₀).map ramInstrBits).sum ≤ relocPhaseBitsTight p₀ := by
  obtain ⟨_, hBankLt, hBszLt, _⟩ := ki_geom_immCapC G_geom j
  exact relocCallUnit2_instrSum_le_sites_immCapC (r_A := r_A) (embStage j hr₀) regBank
    (stageBank w j) (bankSz w) basePC rCallPC exitPC abortPC p₀
    (fun _ => regSmall_fR_chain _) (regSmall_sys _) hBankLt hBszLt
    (by rw [relocCallUnit2_regBank_length j hr₀]; exact hEnd) hRC hEx hAb

/-- Shared `5`-const boot tail common to `Close1` and `Close2` Stage-1 boot blocks. -/
@[expose] def kiCloseBoot1Tail {r_A : ℕ} (w : ℕ) (j : Fin 8) : List (KiReg r_A × ℕ) :=
  [(regBank, stageBank w j), (regKiSavePh, 0), (regSrcB, 0),
   (regOutPtr, stageBank w j), (regOutLen, 1 + wordsFor w ramWireMin)]

/-- Shared post-boot initialization block (`extraPairs.length + 20` instrs) for `Close1` & `Close2`. -/
@[expose] def kiCloseBoot1Code {r_A : ℕ} (w : ℕ) (j : Fin 8)
    (extraPairs : List (KiReg r_A × ℕ)) (initPC bootPC : ℕ) : KiProg r_A :=
  constInstrs (extraPairs ++ kiCloseBoot1Tail w j) ++
  copyWordsCode regSrcB regOutPtr regOutLen regOne regCur regTmp1 regTmp2
    (bootPC + (extraPairs.length + 5)) ++
  zeroWordsCode regZero regOne regTmp1 regTmp2 0 (1 + wordsFor w ramWireMin)
    (bootPC + (extraPairs.length + 13)) ++
  [.jump initPC]

@[simp] theorem kiCloseBoot1Code_length {r_A : ℕ} (w : ℕ) (j : Fin 8)
    (extraPairs : List (KiReg r_A × ℕ)) (initPC bootPC : ℕ) :
    (kiCloseBoot1Code (r_A := r_A) w j extraPairs initPC bootPC).length =
      extraPairs.length + 20 := by
  simp [kiCloseBoot1Code, kiCloseBoot1Tail, constInstrs]

theorem kiCloseBoot1Code_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop} (w : ℕ) (j : Fin 8)
    (extraPairs : List (KiReg r_A × ℕ)) (initPC bootPC : ℕ)
    (hExOK : ∀ kv ∈ extraPairs, isProtectedCapReg kv.1 = false) (hInit : tgtOK initPC)
    (hIn : ∀ t, bootPC ≤ t → t ≤ bootPC + (extraPairs.length + 20) → tgtOK t) :
    ProgAllowed (fun rg : KiReg r_A => !isProtectedCapReg rg) tgtOK
      (kiCloseBoot1Code w j extraPairs initPC bootPC) := by
  have hConsts : ProgAllowed (fun rg : KiReg r_A => !isProtectedCapReg rg) tgtOK
      (constInstrs (extraPairs ++ kiCloseBoot1Tail w j)) := by
    intro ins hins; simp only [constInstrs, List.mem_map, List.mem_append] at hins
    obtain ⟨kv, hkv | hkv, rfl⟩ := hins
    · simp [InstrAllowed, hExOK kv hkv]
    · simp only [kiCloseBoot1Tail, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl | rfl <;>
        simp [InstrAllowed, regBank, regKiSavePh, regSrcB, regOutPtr, regOutLen,
          not_isProtectedCapReg_sys, not_isProtectedCapReg_fR]
  simp only [kiCloseBoot1Code, progAllowed_append_iff]
  refine ⟨⟨⟨hConsts,
    kiClose_copyWords_allow regOutLen (bootPC + (extraPairs.length + 5))
      (fun t h1 h2 => hIn t (by pm_omega) (by pm_omega))⟩,
    zeroWordsCode_progAllowed regZero regOne regTmp1 regTmp2 0 (1 + wordsFor w ramWireMin)
      (bootPC + (extraPairs.length + 13)) (by simp [regTmp1, not_isProtectedCapReg_sys])
      (by simp [regTmp2, not_isProtectedCapReg_sys])
      (hIn _ (by pm_omega) (by pm_omega)) (hIn _ (by pm_omega) (by pm_omega))⟩,
    by simp [ProgAllowed, InstrAllowed, hInit]⟩

theorem kiCloseBoot1Code_progSmallC {r_A w slotWords initPC bootPC : ℕ}
    (G_geom : BankGeom w slotWords) (j : Fin 8) (extraPairs : List (KiReg r_A × ℕ))
    (hExSm : ∀ kv ∈ extraPairs, RegSmall kv.1 = true ∧ kv.2 < immCapC)
    (hInit : initPC < immCapC) (hBoot : bootPC + (extraPairs.length + 20) < immCapC) :
    ProgSmallC (kiCloseBoot1Code (r_A := r_A) w j extraPairs initPC bootPC) := by
  obtain ⟨_, hBank, _, _, _, _, _, hInW⟩ := ki_geom_immCapC G_geom j
  have hConsts : ProgSmallC (constInstrs (extraPairs ++ kiCloseBoot1Tail w j)) := by
    intro ins hins; simp only [constInstrs, List.mem_map, List.mem_append] at hins
    obtain ⟨kv, hkv | hkv, rfl⟩ := hins
    · exact hExSm kv hkv
    · simp only [kiCloseBoot1Tail, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl | rfl <;>
        simp [InstrSmallC, regSmall_sys, regSmall_fR_chain, regKiSavePh, hBank, hInW,
          kiClose_immCapC_lt_small (by decide : 0 ≤ 8)]
  simp only [kiCloseBoot1Code, progSmallC_append_iff]
  refine ⟨⟨⟨hConsts, kiClose_copyWords_small regOutLen (regSmall_sys _) (by pm_omega)⟩,
    zeroWordsCode_progSmallC regZero regOne regTmp1 regTmp2 0 (1 + wordsFor w ramWireMin)
      (bootPC + (extraPairs.length + 13)) (regSmall_sys _) (regSmall_sys _) (regSmall_sys _)
      (regSmall_sys _) (by pm_omega) (by pm_omega)⟩,
    by simp [ProgSmallC, InstrSmallC, hInit]⟩

/-- Shared `54`-instruction fuel/kindGuard/loadGQ/setBank handle-entry block for `Close1` & `Close2`. -/
@[expose] def kiCloseHandleEntry {r_A : ℕ} (w slotWords : ℕ) (j : Fin 8)
    (hePC doneDefaultPC abortPC : ℕ) : KiProg r_A :=
  [.branch (.eq regKiFuel regZero) doneDefaultPC, .bin .sub regKiFuel regKiFuel regOne] ++
  (kiKindGuardCode (upGQSlot w slotWords j.val) abortPC (hePC + 2) ++
  (loadGQWordsAtStageBankCode w j (hePC + 13) ++ [.const regBank (stageBank w j), .const regKiSavePh 1]))

@[simp] theorem kiCloseHandleEntry_length {r_A : ℕ} (w slotWords : ℕ) (j : Fin 8)
    (hePC doneDefaultPC abortPC : ℕ) :
    (kiCloseHandleEntry (r_A := r_A) w slotWords j hePC doneDefaultPC abortPC).length = 54 := by
  simp [kiCloseHandleEntry, kiKindGuardCode_length, loadGQWordsAtStageBankCode_length]

theorem kiCloseHandleEntry_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop}
    (w slotWords : ℕ) (j : Fin 8) (hePC doneDefaultPC abortPC : ℕ)
    (hDD : tgtOK doneDefaultPC) (hAb : tgtOK abortPC)
    (hIn : ∀ t, hePC ≤ t → t ≤ hePC + 54 → tgtOK t) :
    ProgAllowed (fun rg : KiReg r_A => !isProtectedCapReg rg) tgtOK
      (kiCloseHandleEntry w slotWords j hePC doneDefaultPC abortPC) := by
  simp only [kiCloseHandleEntry, progAllowed_append_iff]
  exact ⟨by simp [ProgAllowed, InstrAllowed, regKiFuel, not_isProtectedCapReg_fR, hDD],
    kiKindGuardCode_progAllowed _ abortPC (hePC + 2) hAb
      (hIn _ (by pm_omega) (by pm_omega)) (hIn _ (by pm_omega) (by pm_omega)),
    loadGQWordsAtStageBankCode_progAllowed w j (hePC + 13) (fun t h1 h2 => hIn t (by pm_omega) (by pm_omega)),
    by simp [ProgAllowed, InstrAllowed, regBank, regKiSavePh, not_isProtectedCapReg_sys, not_isProtectedCapReg_fR]⟩

theorem kiCloseHandleEntry_bits {r_A w slotWords : ℕ} (j : Fin 8) (G_geom : BankGeom w slotWords)
    (hePC doneDefaultPC abortPC : ℕ) (hDD : doneDefaultPC < immCapC) (hAb : abortPC < immCapC)
    (hHE : hePC + 54 < immCapC) :
    ((kiCloseHandleEntry (r_A := r_A) w slotWords j hePC doneDefaultPC abortPC).map ramInstrBits).sum ≤
      500 * 54 := by
  obtain ⟨_, hBankLt, _, _, _, hGQSlotLt, _, _⟩ := ki_geom_immCapC G_geom j
  have hS : ProgSmallC (kiCloseHandleEntry (r_A := r_A) w slotWords j hePC doneDefaultPC abortPC) := by
    simp only [kiCloseHandleEntry, progSmallC_append_iff]
    exact ⟨by simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_fR_chain, regKiFuel, hDD],
      kiKindGuardCode_progSmallC hGQSlotLt hAb (by pm_omega),
      loadGQWordsAtStageBankCode_progSmallC j (hePC + 13) G_geom (by pm_omega),
      by simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_fR_chain, regKiSavePh,
        hBankLt, kiClose_immCapC_lt_small (by pm_omega : 1 ≤ 8)]⟩
  simpa only [kiCloseHandleEntry_length] using ramInstrBits_sum_le_of_progSmallC hS

theorem progAt_handleEntry {r_A w slotWords : ℕ} (j : Fin 8)
    {p : KiProg r_A} (hePC doneDefaultPC abortPC : ℕ)
    (h : ProgAt p hePC (kiCloseHandleEntry w slotWords j hePC doneDefaultPC abortPC)) :
    ProgAt p hePC [.branch (.eq regKiFuel regZero) doneDefaultPC, .bin .sub regKiFuel regKiFuel regOne] ∧
    ProgAt p (hePC + 2) (kiKindGuardCode (upGQSlot w slotWords j.val) abortPC (hePC + 2)) ∧
    ProgAt p (hePC + 13) (loadGQWordsAtStageBankCode w j (hePC + 13)) ∧
    ProgAt p (hePC + 52) [.const regBank (stageBank w j), .const regKiSavePh 1] := by
  obtain ⟨hFuel, r1⟩ := progAt_step (b := hePC + 2) h (by simp only [List.length_cons, List.length_nil])
  obtain ⟨hKind, r2⟩ := progAt_step (b := hePC + 13) r1 (by simp only [kiKindGuardCode_length])
  obtain ⟨hLoad, hSet⟩ := progAt_step (b := hePC + 52) r2 (by simp only [loadGQWordsAtStageBankCode_length])
  exact ⟨hFuel, hKind, hLoad, hSet⟩

theorem isSavedBelow_ne_sys {r_A d : ℕ} {rg : KiReg r_A}
    (hS : IsSavedBelow d rg) (m : ℕ) (hm : m < 22) : rg ≠ sysReg m hm := fun hEq => by
  subst hEq; rcases hS with ⟨k0, hk0⟩ | ⟨i, _, hi⟩
  · exact sysReg_ne_fA m hm k0 hk0
  · exact sysReg_ne_fR m hm i hi

private theorem isSavedBelow_ne_cap {r_A d : ℕ} {rg : KiReg r_A}
    (hS : IsSavedBelow d rg) (cls : Fin 4) : rg ≠ capReg cls := fun hEq => by
  subst hEq; rcases hS with ⟨k0, hk0⟩ | ⟨i, _, hi⟩
  · exact capReg_ne_fA cls k0 hk0
  · exact capReg_ne_fR cls i hi

private theorem isSavedBelow_ne_emb {r_A rR : ℕ} {j : Fin 8} {hr₀ : rR ≤ 256}
    {rg : KiReg r_A} (hS : IsSavedBelow j.val rg) (i : Fin rR) :
    rg ≠ fR (embStage j hr₀ i) := by
  rcases hS with ⟨k0, rfl⟩ | ⟨i', hi', rfl⟩
  · exact (fR_ne_fA _ k0).symm
  · exact fR_injective.ne (by unfold embStage; simp [Fin.ext_iff]; pm_omega)

theorem isSavedBelow_not_mem_of_vals {r_A : ℕ} {j : Fin 8} (hj7 : j.val < 7)
    {rg : KiReg r_A} (hS : IsSavedBelow j.val rg) {L : List (KiReg r_A)}
    (hL : (L.map Fin.val).all (fun v => decide (v < 22) || (decide (122 ≤ v) && decide (v < 134))) = true) :
    rg ∉ L := by
  intro hMem
  have hVal := List.all_eq_true.1 hL rg.val (List.mem_map_of_mem hMem)
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hVal
  rcases hS with ⟨k, rfl⟩ | ⟨i, hi, rfl⟩
  · simp only [fA_val, rChain] at hVal; pm_omega
  · simp only [fR_val] at hVal; rcases hi with ⟨_, _⟩ | ⟨_, _⟩ <;> pm_omega

theorem kiClose_cntPos_of_rem {counts rem : Fin 2 → ℕ} {k : Fin 2}
    (hR0 : rem 0 ≤ counts 0) (hR1 : rem 1 ≤ counts 1) (hNZ : rem k ≠ 0) : 0 < counts k := by
  rcases k with ⟨_ | ⟨_ | _⟩, _⟩
  · exact lt_of_lt_of_le (Nat.pos_of_ne_zero hNZ) hR0
  · exact lt_of_lt_of_le (Nat.pos_of_ne_zero hNZ) hR1
  · pm_omega

theorem kiClose_isSavedMemBelow_lt_inSlot {w slotWords : ℕ} (j : Fin 8) (hj7 : j.val < 7)
    {a : ℕ} (hSM : IsSavedMemBelow w slotWords j.val a) : a < kiInSlot w slotWords := by
  let _ := hj7
  rcases hSM with h1 | ⟨_, h2⟩
  · have := Nat.mul_le_mul_right (bankSz w) (show 4 + j.val ≤ 14 by pm_omega)
    unfold kiInSlot slotBase; pm_omega
  · have := Nat.mul_le_mul_right slotWords (show 3 + 3 * j.val ≤ 24 by pm_omega)
    unfold slotBase at h2; unfold kiInSlot slotBase; pm_omega

theorem kiClose_isSavedBelow_not_handlePref {r_A : ℕ} {j : Fin 8} (hj7 : j.val < 7)
    {rg : KiReg r_A} (hS : IsSavedBelow j.val rg) :
    rg ∉ ([regAPtr, regALen, regBank, regSrcB, regOutLen, regCur, regTmp1, regTmp2, regTmp3,
      regKiFuel, regKiRem0, regKiRem1, regKiSavePh] : List _) :=
  isSavedBelow_not_mem_of_vals hj7 hS (by akc_reg_val)

theorem kiClose_savedAbove_base {r_A r₀ w slotWords : ℕ} (j : Fin 8) (hj7 : j.val < 7)
    (hr₀ : r₀ ≤ 256) {c₁ c₂ : KiCfg r_A}
    (hRg : ∀ rg, KiSavedAbove j.val rg → c₂.data.regs rg = c₁.data.regs rg)
    (hMm : ∀ addr, IsSavedMemAbove w slotWords j.val addr → c₂.data.mem addr = c₁.data.mem addr) :
    (∀ k : Fin 10,
      c₂.data.regs (fR (r_A := r_A) ⟨100 + k.val, by unfold rChain; pm_omega⟩) =
      c₁.data.regs (fR (r_A := r_A) ⟨100 + k.val, by unfold rChain; pm_omega⟩)) ∧
    (∀ i : Fin r₀, c₂.data.regs (fR (embStage j hr₀ i)) = c₁.data.regs (fR (embStage j hr₀ i))) ∧
    (∀ u < bankSz w, c₂.data.mem (stageBank w j + u) = c₁.data.mem (stageBank w j + u)) :=
  ⟨fun k => hRg _ (kiReg_kiSavedAbove (k := 100 + k.val) (by pm_omega) (by pm_omega) (by pm_omega)),
   fun i => hRg _ ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨embStage j hr₀ i,
     Or.inr (by unfold embStage; dsimp; pm_omega), rfl⟩))), (capReg_ne_fR 1 _).symm⟩,
   fun u hu => hMm (stageBank w j + u) (Or.inl ⟨by unfold stageBank; pm_omega, by
     have := (ki_stageBank_bounds (w := w) j).2; pm_omega⟩)⟩

/-- Shared core parent-invariant predicate for 1-stage and 2-stage KeyInd closers. -/
@[expose] def KiCloseParentCore {r_A r₀ : ℕ} (w qFuel qPrimR : ℕ) (counts : Fin 2 → ℕ)
    (j : Fin 8) (hr₀ : r₀ ≤ 256) (st : ℕ × (Fin 2 → ℕ) × (Fin 4 → ℕ) × RAMSnapshot r₀)
    (c : KiCfg r_A) : Prop :=
  c.data.regs regKiFuel = st.1 ∧ c.data.regs regKiRem0 = st.2.1 0 ∧
  c.data.regs regKiRem1 = st.2.1 1 ∧ c.data.regs regKiPrimRem = st.2.2.1 0 ∧
  st.1 ≤ qFuel ∧ st.2.1 0 ≤ counts 0 ∧ st.2.1 1 ≤ counts 1 ∧ st.2.2.1 0 ≤ qPrimR ∧
  (∀ i : Fin r₀, c.data.regs (fR (embStage j hr₀ i)) = st.2.2.2.data.regs i) ∧
  (∀ u < bankSz w, c.data.mem (stageBank w j + u) = st.2.2.2.data.mem u) ∧
  (∀ a ∈ st.2.2.2.touched, a < bankSz w) ∧ RAMDataFits w st.2.2.2.data

theorem KiCloseParentCore.of_frame {r_A r₀ w qFuel qPrimR : ℕ}
    {counts : Fin 2 → ℕ} {j : Fin 8} {hr₀ : r₀ ≤ 256}
    {st : ℕ × (Fin 2 → ℕ) × (Fin 4 → ℕ) × RAMSnapshot r₀} {c₁ c₂ : KiCfg r_A}
    (hP : KiCloseParentCore w qFuel qPrimR counts j hr₀ st c₁)
    (hRg : ∀ rg,
      rg ∈ ([regKiFuel, regKiRem0, regKiRem1, regKiPrimRem] : List _) ∨
        (∃ i : Fin r₀, rg = fR (embStage j hr₀ i)) →
      c₂.data.regs rg = c₁.data.regs rg)
    (hMm : ∀ u < bankSz w, c₂.data.mem (stageBank w j + u) = c₁.data.mem (stageBank w j + u)) :
    KiCloseParentCore w qFuel qPrimR counts j hr₀ st c₂ := by
  obtain ⟨hFl, hR0, hR1, hPR, hFlL, hR0L, hR1L, hPRL, hRegs, hMm1, hTc, hFits⟩ := hP
  exact ⟨(hRg _ (Or.inl (by simp))).trans hFl, (hRg _ (Or.inl (by simp))).trans hR0,
    (hRg _ (Or.inl (by simp))).trans hR1, (hRg _ (Or.inl (by simp))).trans hPR,
    hFlL, hR0L, hR1L, hPRL, fun i => (hRg _ (Or.inr ⟨i, rfl⟩)).trans (hRegs i),
    fun u hu => (hMm u hu).trans (hMm1 u hu), hTc, hFits⟩

theorem KiCloseParentCore.of_savedAbove {r_A r₀ w slotWords qFuel qPrimR : ℕ}
    {counts : Fin 2 → ℕ} {j : Fin 8} (hj7 : j.val < 7) {hr₀ : r₀ ≤ 256}
    {st : ℕ × (Fin 2 → ℕ) × (Fin 4 → ℕ) × RAMSnapshot r₀} {c₁ c₂ : KiCfg r_A}
    (hP : KiCloseParentCore w qFuel qPrimR counts j hr₀ st c₁)
    (hRg : ∀ rg, KiSavedAbove j.val rg → c₂.data.regs rg = c₁.data.regs rg)
    (hMm : ∀ addr, IsSavedMemAbove w slotWords j.val addr → c₂.data.mem addr = c₁.data.mem addr) :
    KiCloseParentCore w qFuel qPrimR counts j hr₀ st c₂ := by
  obtain ⟨hKi, hEmb, hMem⟩ := kiClose_savedAbove_base (slotWords := slotWords) j hj7 hr₀ hRg hMm
  exact hP.of_frame (fun rg h => by
    rcases h with hL | ⟨i, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl | rfl | rfl
      · exact hKi ⟨0, by decide⟩
      · exact hKi ⟨1, by decide⟩
      · exact hKi ⟨2, by decide⟩
      · exact hKi ⟨3, by decide⟩
    · exact hEmb i) hMem

/-- Register preservation predicate shared by both `Close1` and `Close2` relocated phase execution. -/
@[expose] def KiClosePresReg {r_A r₀ : ℕ} (j : Fin 8) (hr₀ : r₀ ≤ 256)
    (extraRegs : List (KiReg r_A)) (rg : KiReg r_A) : Prop :=
  rg ≠ regBank ∧ rg ≠ regKiSavePh ∧ rg ≠ regKiPrimRem ∧ rg ∉ extraRegs ∧
  (∀ cls, rg ≠ capReg cls) ∧ (∀ i : Fin r₀, rg ≠ fR (embStage j hr₀ i)) ∧
  rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regOutPtr, regOutLen, regStage, regCur, regPaused,
    regSrcB, regTmp1, regTmp2, regTmp3, regKiSaveOut] : List _)

theorem kiClose_saved_of_pres {r_A rR : ℕ} {j : Fin 8} {hr₀ : rR ≤ 256}
    {extraRegs : List (KiReg r_A)} {c₁ c₂ : KiCfg r_A}
    (hFr : ∀ rg : KiReg r_A, KiClosePresReg j hr₀ extraRegs rg → c₂.data.regs rg = c₁.data.regs rg)
    (hExKi : (extraRegs.map Fin.val).all (fun v => decide (v < 22) || (decide (122 ≤ v) && decide (v < 134))) = true)
    (hj7 : j.val < 7) {rg : KiReg r_A} (hS : IsSavedBelow j.val rg) :
    c₂.data.regs rg = c₁.data.regs rg :=
  hFr rg ⟨isSavedBelow_ne_sys hS 3 (by decide),
    kiReg_ne_isSavedBelow (k := 107) (by pm_omega) (by decide) (by decide) hS,
    kiReg_ne_isSavedBelow (k := 103) (by pm_omega) (by decide) (by decide) hS,
    isSavedBelow_not_mem_of_vals hj7 hS hExKi,
    isSavedBelow_ne_cap hS, isSavedBelow_ne_emb hS,
    isSavedBelow_not_mem_of_vals hj7 hS (by akc_reg_val)⟩

theorem kiClose_fR_of_pres {r_A rR : ℕ} {j : Fin 8} {hr₀ : rR ≤ 256}
    {extraRegs : List (KiReg r_A)} {c₁ c₂ : KiCfg r_A}
    (hFr : ∀ rg : KiReg r_A, KiClosePresReg j hr₀ extraRegs rg → c₂.data.regs rg = c₁.data.regs rg)
    (m : ℕ) (hm : m < rChain) (h3 : m ≠ 103) (h6 : m ≠ 106) (h7 : m ≠ 107) (hLt : m < 128)
    (hNotEx : fR (r_A := r_A) ⟨m, hm⟩ ∉ extraRegs) :
    c₂.data.regs (fR ⟨m, hm⟩) = c₁.data.regs (fR ⟨m, hm⟩) :=
  hFr (fR ⟨m, hm⟩) ⟨by akc_ne, by akc_ne, by akc_ne, hNotEx,
    fun cls => by akc_ne, fun i => reg_ne_of_val (by simp only [fR_val, embStage]; pm_omega),
    by akc_nm⟩

theorem kiClose_stageMem_write {w : ℕ} (j : Fin 8) {m₁ m₂ m₀ : ℕ → ℕ} (ws : List ℕ)
    (hEq : ∀ u < bankSz w, m₁ (stageBank w j + u) = writeWords (fun m => m₂ (stageBank w j + m)) 0 ws u)
    (hOld : ∀ u < bankSz w, m₂ (stageBank w j + u) = m₀ u) :
    ∀ u < bankSz w, m₁ (stageBank w j + u) = writeWords m₀ 0 ws u := fun u hu => by
  rw [hEq u hu]; by_cases hIn : u < ws.length
  · rw [← Nat.zero_add u, writeWords_in _ 0 _ u hIn, writeWords_in _ 0 _ u hIn]
  · rw [writeWords_out _ 0 _ u (by pm_omega), writeWords_out _ 0 _ u (by pm_omega)]; exact hOld u hu

theorem kiClose_stageMem_writeAt {w : ℕ} (j : Fin 8) {m₁ m₂ m₀ : ℕ → ℕ} (ws : List ℕ)
    (hEq : m₁ = writeWords m₂ (stageBank w j) ws)
    (hOld : ∀ u < bankSz w, m₂ (stageBank w j + u) = m₀ u) :
    ∀ u < bankSz w, m₁ (stageBank w j + u) = writeWords m₀ 0 ws u := fun u hu => by
  rw [hEq]; by_cases hIn : u < ws.length
  · have h0 := writeWords_in m₀ 0 ws u hIn; rw [Nat.zero_add] at h0
    rw [writeWords_in _ (stageBank w j) _ u hIn, h0]
  · rw [writeWords_out _ (stageBank w j) _ (stageBank w j + u) (by pm_omega),
      writeWords_out _ 0 _ u (by pm_omega)]; exact hOld u hu

/-- Integer potential-drop lemma (`12` steps/unit, `85 + 2 * df` steps/query). -/
theorem kiClose_potDrop {S : Setup} {w n df tStep : ℕ} {tK : List ℕ}
    {qK : Fin 2 → ℕ} {cF fuel' : ℕ} {kRem : Fin 2 → ℕ} {kq : KeyIndQuery S}
    (hLenK : tK.length = 2) (hKqFit : (BitCodec.encode kq).length ≤ n)
    (hPos : kRem (keyIndQueryKind kq) ≠ 0) :
    let k := keyIndQueryKind kq; let kRem' := Function.update kRem k (kRem k - 1)
    let perU := cF * (n + 21 * w + 60) + 12 * tStep + (85 + 2 * df) * max (qK 0) (qK 1)
    let perK : Fin 2 → ℕ := fun i =>
      cF * (n + 21 * w + 60) + 12 * (tK.getD i.val 0 + ramKindIO w n) + (85 + 2 * df) * qK i
    min (fuel' * perU) (kRem' 0 * perK 0 + kRem' 1 * perK 1) +
      (cF * (n + 21 * w + 60) + 12 * stepFuel w tStep tK (keyIndGame S) kq + (85 + 2 * df) * qK k) ≤
    min ((fuel' + 1) * perU) (kRem 0 * perK 0 + kRem 1 * perK 1) := by
  intro k kRem' perU perK
  have hStepU := stepFuel_le_tStep w tStep tK (keyIndGame S) kq
  have hStepK := stepFuel_le_perKind2 tStep tK w n hLenK hKqFit
  refine le_min ?_ ?_
  · refine le_trans (Nat.add_le_add_right (Nat.min_le_left _ _) _) ?_
    rw [Nat.add_mul fuel' 1, Nat.one_mul]
    have hQK : qK k ≤ max (qK 0) (qK 1) := by
      rcases hk : k with ⟨_ | ⟨_ | _⟩, _⟩; exact le_max_left _ _; exact le_max_right _ _; pm_omega
    have := Nat.mul_le_mul_left (85 + 2 * df) hQK
    exact Nat.add_le_add_left (by dsimp only [perU]; pm_omega) _
  · refine le_trans (Nat.add_le_add_right (Nat.min_le_right _ _) _) ?_
    have hKSum : kRem' 0 * perK 0 + kRem' 1 * perK 1 + perK k =
        kRem 0 * perK 0 + kRem 1 * perK 1 := by
      dsimp only [kRem']; rcases hk : k with ⟨_ | ⟨_ | _⟩, hkLt⟩
      · have h0 : (⟨0, hkLt⟩ : Fin 2) = 0 := rfl; dsimp only [k] at hk; rw [hk, h0] at hPos; rw [h0]
        simp only [Function.update_self, Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
        obtain ⟨m, hm⟩ : ∃ m, kRem 0 = m + 1 := ⟨kRem 0 - 1, by pm_omega⟩
        rw [hm, Nat.add_sub_cancel, Nat.succ_mul]; pm_omega
      · have h1 : (⟨1, hkLt⟩ : Fin 2) = 1 := rfl; dsimp only [k] at hk; rw [hk, h1] at hPos; rw [h1]
        simp only [Function.update_self, Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
        obtain ⟨m, hm⟩ : ∃ m, kRem 1 = m + 1 := ⟨kRem 1 - 1, by pm_omega⟩
        rw [hm, Nat.add_sub_cancel, Nat.succ_mul]; pm_omega
      · pm_omega
    dsimp only [perK, k] at hKSum ⊢; pm_omega

theorem kiClose_hubCtx_mk {r_A w slotWords T abortPC subBasePC numCallers : ℕ}
    {mode : CapMode} (hMode : mode ≠ .uncapped) {p : KiProg r_A} {mkRets : ℕ → List ℕ}
    (G_geom : BankGeom w slotWords) (hRetLen : (mkRets subBasePC).length = numCallers)
    (hSubCallFit : Fits w numCallers)
    (hPD0 : ProgAt p 8 (queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC 8))
    (hPHub : ProgAt p (8 + queryDispatchLen mode)
      (primHubTailCode hrChain (hubBuf1Addr w) (hubBuf2Addr w) 8 (8 + queryDispatchLen mode)
        (mkRets subBasePC) abortPC)) :
    HubCtx hrChain w T abortPC 8 mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
      (mkRets subBasePC ++ []) abortPC p := by
  have hw64 := G_geom.hw_lo; have hPow := G_geom.pow_eq; have hB4 := G_geom.bank_ge_four
  rw [List.append_nil]
  refine ⟨by pm_omega, hMode, hPD0, by convert hPHub using 1, hB4,
    by unfold hubBuf1Addr hubBuf2Addr; pm_omega, by unfold Fits hubBuf1Addr; pm_omega,
    by unfold Fits hubBuf2Addr; pm_omega, ki_fits_of_lt_64 hw64 (by decide),
    by rw [hRetLen]; exact hSubCallFit⟩

end LayoutAndFrameHelpers

/-! ## §3. Shared Closer Execution Gadgets -/

section CloserExecGadgets
variable {ι : Type} {spec : OracleSpec.{0, 0} ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

theorem kiBoot_common_exec {r_A w slotWords maxTime bootPC initPC cap0 cap1 cap2 cap3 : ℕ}
    (j : Fin 8) (G_geom : BankGeom w slotWords) {p : KiProg r_A}
    (pairs : List (KiReg r_A × ℕ)) (hPairsLen : pairs.length ≤ 14)
    (hND : (pairs.map Prod.fst).Nodup) (hPairsFit : ∀ kv ∈ pairs, Fits w kv.2)
    (hNoSys : regZero ∉ pairs.map Prod.fst ∧ regOne ∉ pairs.map Prod.fst ∧ regW ∉ pairs.map Prod.fst ∧
      ∀ cls : Fin 4, capReg cls ∉ pairs.map Prod.fst)
    (hSrcP : applyConsts (Function.update (fun _ => 0) regW w) pairs regSrcB = 0)
    (hDstP : applyConsts (Function.update (fun _ => 0) regW w) pairs regOutPtr = stageBank w j)
    (hLenP : applyConsts (Function.update (fun _ => 0) regW w) pairs regOutLen = 1 + wordsFor w ramWireMin)
    (hPBoot : ProgAt p 0 (constBootHeader w cap0 cap1 cap2 cap3))
    (hPSeg0 : ProgAt p 6 [.const regW w, .jump bootPC])
    (hPKiBoot : ProgAt p bootPC
      (constInstrs pairs ++
        copyWordsCode regSrcB regOutPtr regOutLen regOne regCur regTmp1 regTmp2 (bootPC + pairs.length) ++
        zeroWordsCode regZero regOne regTmp1 regTmp2 0 (1 + wordsFor w ramWireMin) (bootPC + pairs.length + 8) ++
        [.jump initPC]))
    (hCap0 : Fits w cap0) (hCap1 : Fits w cap1) (hCap2 : Fits w cap2) (hCap3 : Fits w cap3)
    (hInBank : 1 + wordsFor w ramWireMin ≤ bankSz w) {xBits : List Bool}
    (hXLen : xBits.length ≤ ramWireMin) {c₀ : KiCfg r_A}
    (hLoad : ramLoad w (RAMSnapshot.empty (linkRegs rChain r_A)) xBits = some c₀)
    (hTime : 11 * wordsFor w ramWireMin + 40 ≤ maxTime) :
    ∃ c_init : KiCfg r_A,
      ramExec (spec := spec) w p maxTime c₀ = ramExec (spec := spec) w p maxTime c_init ∧
      GlobalStateInv w c_init ∧ c_init.pc = initPC ∧ c_init.queries = 0 ∧
      c_init.time ≤ 11 * wordsFor w ramWireMin + 40 ∧
      (∀ i (hi : i < pairs.length), (pairs[i]'hi).1 ∉ ([regCur, regTmp1, regTmp2] : List _) →
        c_init.data.regs (pairs[i]'hi).1 = (pairs[i]'hi).2) ∧
      (∀ cls : Fin 4, c_init.data.regs (capReg cls) = (![cap0, cap1, cap2, cap3] : Fin 4 → ℕ) cls) ∧
      (∀ rg : KiReg r_A, rg ∉ ([regZero, regOne, regW, regCur, regTmp1, regTmp2] : List _) →
        (∀ cls : Fin 4, rg ≠ capReg cls) → rg ∉ pairs.map Prod.fst → c_init.data.regs rg = 0) ∧
      (∀ u < bankSz w, c_init.data.mem (stageBank w j + u) =
        (writeWords (fun _ => 0) 0 (xBits.length :: packBits w xBits)) u) ∧
      (∀ addr, (addr < stageBank w j ∨ stageBank w j + bankSz w ≤ addr) → c_init.data.mem addr = 0) := by
  have hw64 := G_geom.hw_lo
  have hw0 : 0 < w := by pm_omega
  have hPow := G_geom.pow_eq
  obtain ⟨hBankGe4, hBankEnd⟩ := ki_stageBank_bounds (w := w) j
  have hFits0 : RAMDataFits w c₀.data := ramDataFits_ramLoad (ramDataFits_empty w _) hLoad
  obtain ⟨hpc0, ht0, hq0, hRegs0, hMem0, hTc0⟩ :
      c₀.pc = 0 ∧ c₀.time = 0 ∧ c₀.queries = 0 ∧ (∀ rg, c₀.data.regs rg = 0) ∧
      c₀.data.mem = writeWords (fun _ => 0) 0 (xBits.length :: packBits w xBits) ∧
      c₀.touched = Finset.Ico 0 (1 + wordsFor w xBits.length) := by
    unfold ramLoad at hLoad; dsimp only at hLoad; split_ifs at hLoad
    cases hLoad; exact ⟨rfl, rfl, rfl, fun _ => rfl, rfl, by simp [RAMSnapshot.empty, packBits_length hw0, Nat.add_comm]⟩
  obtain ⟨c1, hs1, hpc1, hMem1, hq1, hTc1, ht1, hZ1, hO1, hC0', hC1', hC2', hC3', hFr1⟩ :=
    constBootHeader_exec (spec := spec) (w := w) (maxTime := maxTime) (by pm_omega) hPBoot c₀ hpc0 (by pm_omega)
  have hCapEq1 : ∀ cls : Fin 4, c1.data.regs (capReg cls) = (![cap0, cap1, cap2, cap3] : Fin 4 → ℕ) cls := fun cls => by
    fin_cases cls <;> [change c1.data.regs regCap0 = cap0; change c1.data.regs regCap1 = cap1;
      change c1.data.regs regCap2 = cap2; change c1.data.regs regCap3 = cap3] <;>
      first | (rw [hC0']; unfold Fits at hCap0; pm_omega) | (rw [hC1']; unfold Fits at hCap1; pm_omega)
            | (rw [hC2']; unfold Fits at hCap2; pm_omega) | (rw [hC3']; unfold Fits at hCap3; pm_omega)
  let nW := 1 + wordsFor w ramWireMin
  let c3 : KiCfg r_A := ⟨bootPC, c1.data.set regW w, c1.time + 2, c1.queries, c1.touched⟩
  have dSeg0 : DetNonQuery w p maxTime c1 c3 := by
    simpa [c3, straightCfgRun, straightCfgStep, Nat.add_assoc] using
      straightCfgRun_dnq_jump (w := w) (maxTime := maxTime) [.const regW w] c1 hPSeg0 hpc1 (by simp; pm_omega)
        ⟨ki_fits_of_lt_64 hw64 (by have := G_geom.hw_hi; pm_omega), trivial⟩
  obtain ⟨hP012, hPJmp0⟩ := ProgAt.split_append hPKiBoot
  obtain ⟨hP01, hPZero0⟩ := ProgAt.split_append hP012
  obtain ⟨hPConsts, hPCopy0⟩ := ProgAt.split_append hP01
  let c4 : KiCfg r_A :=
    ⟨bootPC + pairs.length, ⟨applyConsts c3.data.regs pairs, c3.data.mem⟩,
      c3.time + pairs.length, c3.queries, c3.touched⟩
  have dConsts := constInstrs_dnq (w := w) (maxTime := maxTime) pairs c3 hPConsts rfl hPairsFit (by dsimp [c3]; pm_omega)
  have hC3EqBase : ∀ rg, rg ∉ ([regZero, regOne, regCap0, regCap1, regCap2, regCap3] : List _) →
      c3.data.regs rg = Function.update (fun _ => 0) regW w rg := fun rg hrg => by
    by_cases hw' : rg = regW
    · subst hw'; simp [c3, RAMData.set]
    · simp only [c3, RAMData.set, Function.update_of_ne hw']; rw [hFr1 rg hrg, hRegs0]
  have hApplyEq : ∀ rg, rg ∉ ([regZero, regOne, regCap0, regCap1, regCap2, regCap3] : List _) →
      applyConsts c3.data.regs pairs rg = applyConsts (Function.update (fun _ => 0) regW w) pairs rg := fun rg hrg => by
    by_cases hMem : rg ∈ pairs.map Prod.fst
    · obtain ⟨i, hi, hEq⟩ := List.getElem_of_mem hMem; rw [List.getElem_map] at hEq
      rw [← hEq, applyConsts_getElem_of_nodup c3.data.regs pairs i (by simpa using hi) hND,
        applyConsts_getElem_of_nodup _ pairs i (by simpa using hi) hND]
    · rw [applyConsts_eq_of_not_mem_fst _ _ _ hMem, applyConsts_eq_of_not_mem_fst _ _ _ hMem, hC3EqBase rg hrg]
  have hOne4 : c4.data.regs regOne = 1 :=
    (applyConsts_eq_of_not_mem_fst _ pairs regOne hNoSys.2.1).trans
      (by change Function.update c1.data.regs regW w regOne = 1; rw [Function.update_of_ne (by akc_ne)]; exact hO1)
  have hSrc4 : c4.data.regs regSrcB = 0 := (hApplyEq _ (by akc_nm)).trans hSrcP
  have hDst4 : c4.data.regs regOutPtr = stageBank w j := (hApplyEq _ (by akc_nm)).trans hDstP
  have hLen4 : c4.data.regs regOutLen = nW := (hApplyEq _ (by akc_nm)).trans hLenP
  obtain ⟨c5, hs5, hpc5, hMem5, hq5, hTc5, ht5, hFr5⟩ :=
    copyWordsCode_exec (spec := spec) (w := w) (maxTime := maxTime) ki_copyRegs_std
      (by simpa [constInstrs] using hPCopy0) c4 rfl hOne4
      (by rw [hSrc4, hDst4, hLen4]; left; pm_omega) (by rw [hSrc4, hLen4]; unfold Fits; dsimp [nW]; pm_omega)
      (by rw [hDst4, hLen4]; unfold Fits; pm_omega) (by rw [hLen4]; dsimp [c4, c3, nW]; pm_omega)
  have hZ5 : c5.data.regs regZero = 0 :=
    (hFr5 _ (by akc_ne) (by akc_ne) (by akc_ne)).trans ((applyConsts_eq_of_not_mem_fst _ pairs regZero hNoSys.1).trans
      (by change Function.update c1.data.regs regW w regZero = 0; rw [Function.update_of_ne (by akc_ne)]; exact hZ1))
  have hO5 : c5.data.regs regOne = 1 := (hFr5 _ (by akc_ne) (by akc_ne) (by akc_ne)).trans hOne4
  obtain ⟨c6, hs6, hpc6, hMem6, hq6, hTc6, ht6, hFr6⟩ :=
    zeroWordsCode_exec (spec := spec) (w := w) (maxTime := maxTime) regZero regOne regTmp1 regTmp2
      (ki_nodup_of_val_map (by akc_reg_val)) 0 nW (bootPC + pairs.length + 8)
      (by unfold Fits; dsimp [nW]; pm_omega) (by simpa [constInstrs, copyWordsCode_length, Nat.add_assoc] using hPZero0)
      c5 hpc5 hZ5 hO5 (by rw [hLen4] at ht5; dsimp [c4, c3, nW] at ht5 ⊢; pm_omega)
  let c_init : KiCfg r_A := ⟨initPC, c6.data, c6.time + 1, c6.queries, c6.touched⟩
  have dJmp : DetNonQuery w p maxTime c6 c_init :=
    dnq_jump c6 (by rw [hpc6]; simpa [constInstrs, copyWordsCode_length, zeroWordsCode_length, Nat.add_assoc] using hPJmp0 0 (by simp))
      (by rw [hLen4] at ht5; dsimp [c4, c3, nW] at ht5 ht6 ⊢; pm_omega)
  have hRegPres : ∀ rg, rg ∉ ([regCur, regTmp1, regTmp2] : List _) → c_init.data.regs rg = c4.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    exact (hFr6 rg hrg.2.1 hrg.2.2).trans (hFr5 rg hrg.1 hrg.2.1 hrg.2.2)
  have hMemCopy : ∀ addr, c_init.data.mem addr =
      if stageBank w j ≤ addr ∧ addr < stageBank w j + nW then c₀.data.mem (addr - stageBank w j) else 0 := fun addr => by
    change c6.data.mem addr = _; rw [hMem6]; unfold zeroMemRange
    by_cases hLow : 0 ≤ addr ∧ addr < 0 + nW
    · simp only [hLow, show ¬(stageBank w j ≤ addr ∧ addr < stageBank w j + nW) by pm_omega, ↓reduceIte]; rfl
    · simp only [hLow, ↓reduceIte, hMem5, hSrc4, hDst4, hLen4]; unfold copyWordsMem
      split_ifs
      · change c1.data.mem _ = _; rw [Nat.zero_add]; exact congrFun hMem1 _
      · change c1.data.mem _ = _; rw [hMem1, hMem0, writeWords_out]
        right; simp only [List.length_cons, packBits_length hw0]; have := wordsFor_mono w hXLen; pm_omega
  have hCaps : ∀ cls : Fin 4, c_init.data.regs (capReg cls) = (![cap0, cap1, cap2, cap3] : Fin 4 → ℕ) cls := fun cls =>
    (hRegPres _ (by akc_nm)).trans ((applyConsts_eq_of_not_mem_fst _ pairs (capReg cls) (hNoSys.2.2.2 cls)).trans
      (by change Function.update c1.data.regs regW w (capReg cls) = _; rw [Function.update_of_ne (by akc_ne)]; exact hCapEq1 cls))
  have hGInv : GlobalStateInv w c_init :=
    { hZero := (hFr6 _ (by akc_ne) (by akc_ne)).trans hZ5
      hOne := (hFr6 _ (by akc_ne) (by akc_ne)).trans hO5
      hW := (hRegPres _ (by akc_nm)).trans ((applyConsts_eq_of_not_mem_fst c3.data.regs pairs regW hNoSys.2.2.1).trans
        (by change Function.update c1.data.regs regW w regW = w; exact Function.update_self regW w c1.data.regs))
      hMemFits := fun a => by rw [hMemCopy a]; split_ifs; exact hFits0.2 _; exact Nat.two_pow_pos w
      hTouched := fun a ha => by
        have ha6 : a ∈ c5.touched ∪ Finset.Ico 0 (0 + nW) := by simpa [c_init, hTc6] using ha
        simp only [Finset.mem_union, Finset.mem_Ico] at ha6
        rcases ha6 with ha5 | ⟨_, _⟩
        · have ha4 := hTc5 ha5; rw [hSrc4, hDst4, hLen4] at ha4; simp only [Finset.mem_union, Finset.mem_Ico] at ha4
          rcases ha4 with (ha0 | ⟨_, _⟩) | ⟨_, _⟩
          · have : a ∈ Finset.Ico 0 (1 + wordsFor w xBits.length) := by simpa [c4, c3, hTc1, hTc0] using ha0
            simp only [Finset.mem_Ico] at this; have := wordsFor_mono w hXLen; pm_omega
          · pm_omega
          · pm_omega
        · pm_omega
      hCapsFit := fun cls => by rw [hCaps cls]; fin_cases cls <;> assumption }
  refine ⟨c_init, hs1.trans (((dSeg0.trans dConsts).ramExec_eq (spec := spec)).trans
      (hs5.trans (hs6.trans (dJmp.ramExec_eq (spec := spec))))),
    hGInv, rfl, by simp [c_init, hq6, hq5, c4, c3, hq1, hq0],
    by rw [hLen4] at ht5; dsimp [c_init, c4, c3, nW] at ht5 ht6 ⊢; pm_omega,
    fun i hi hNotTmp => (hRegPres _ hNotTmp).trans (applyConsts_getElem_of_nodup c3.data.regs pairs i hi hND),
    hCaps,
    fun rg hNotSys hNotCap hNotP => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNotSys
      have h1 := (hRegPres rg (by simp [hNotSys])).trans (applyConsts_eq_of_not_mem_fst _ pairs rg hNotP)
      rw [h1, hC3EqBase rg (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                               exact ⟨hNotSys.1, hNotSys.2.1, hNotCap 0, hNotCap 1, hNotCap 2, hNotCap 3⟩),
        Function.update_of_ne hNotSys.2.2.1],
    fun u hu => by
      rw [hMemCopy (stageBank w j + u)]; split_ifs
      · rw [Nat.add_sub_cancel_left, hMem0]
      · rw [writeWords_out]; right; simp only [List.length_cons, packBits_length hw0]
        have := wordsFor_mono w hXLen; pm_omega,
    fun addr hOut => by
      rw [hMemCopy addr]; simp [show ¬(stageBank w j ≤ addr ∧ addr < stageBank w j + nW) by pm_omega]⟩

/-- Unified Stage-1 boot executor for `kiCloseBoot1Code` (`Close1` & `Close2`). -/
theorem kiClose_boot1_exec {r_A w slotWords maxTime bootPC initPC cap0 cap1 cap2 cap3 : ℕ}
    (j : Fin 8) (G_geom : BankGeom w slotWords) {p : KiProg r_A}
    (extraPairs : List (KiReg r_A × ℕ)) (hExLen : extraPairs.length ≤ 9)
    (hExND : (extraPairs.map Prod.fst).Nodup)
    (hExKi : ∀ kv ∈ extraPairs, 122 ≤ kv.1.val ∧ kv.1.val < 134 ∧ kv.1.val ≠ 129)
    (hExFit : ∀ kv ∈ extraPairs, Fits w kv.2)
    (hPBoot : ProgAt p 0 (constBootHeader w cap0 cap1 cap2 cap3))
    (hPSeg0 : ProgAt p 6 [.const regW w, .jump bootPC])
    (hPKiBoot : ProgAt p bootPC (kiCloseBoot1Code w j extraPairs initPC bootPC))
    (hCap0 : Fits w cap0) (hCap1 : Fits w cap1) (hCap2 : Fits w cap2) (hCap3 : Fits w cap3)
    (hInBank : 1 + wordsFor w ramWireMin ≤ bankSz w) {xBits : List Bool}
    (hXLen : xBits.length ≤ ramWireMin) {c₀ : KiCfg r_A}
    (hLoad : ramLoad w (RAMSnapshot.empty (linkRegs rChain r_A)) xBits = some c₀)
    (hTime : 11 * wordsFor w ramWireMin + 40 ≤ maxTime) :
    ∃ c_init : KiCfg r_A,
      ramExec (spec := spec) w p maxTime c₀ = ramExec (spec := spec) w p maxTime c_init ∧
      GlobalStateInv w c_init ∧ c_init.pc = initPC ∧ c_init.queries = 0 ∧
      c_init.time ≤ 11 * wordsFor w ramWireMin + 40 ∧
      (∀ i (hi : i < extraPairs.length), c_init.data.regs (extraPairs[i]'hi).1 = (extraPairs[i]'hi).2) ∧
      c_init.data.regs regBank = stageBank w j ∧ c_init.data.regs regKiSavePh = 0 ∧
      (∀ cls : Fin 4, c_init.data.regs (capReg cls) = (![cap0, cap1, cap2, cap3] : Fin 4 → ℕ) cls) ∧
      (∀ k : Fin r_A, c_init.data.regs (fA k) = 0) ∧
      (∀ i : Fin rChain, (i.val < 100 ∨ 112 ≤ i.val) → c_init.data.regs (fR i) = 0) ∧
      (∀ u < bankSz w, c_init.data.mem (stageBank w j + u) =
        (writeWords (fun _ => 0) 0 (xBits.length :: packBits w xBits)) u) ∧
      (∀ addr, (addr < stageBank w j ∨ stageBank w j + bankSz w ≤ addr) → c_init.data.mem addr = 0) := by
  have hPow := G_geom.pow_eq; obtain ⟨_, hBankEnd⟩ := ki_stageBank_bounds (w := w) j
  let pairs := extraPairs ++ kiCloseBoot1Tail w j
  have hTailND : ((kiCloseBoot1Tail (r_A := r_A) w j).map Prod.fst).Nodup :=
    ki_nodup_of_val_map (by simp only [kiCloseBoot1Tail]; akc_reg_val)
  have hNotEx : ∀ rg : KiReg r_A, (rg.val < 122 ∨ 134 ≤ rg.val ∨ rg.val = 129) →
      rg ∉ extraPairs.map Prod.fst := fun rg hVal hMem => by
    obtain ⟨kv, hkv, rfl⟩ := List.mem_map.1 hMem; obtain ⟨h1, h2, h3⟩ := hExKi kv hkv; pm_omega
  have hNotPairs : ∀ rg : KiReg r_A, (rg.val < 122 ∨ 134 ≤ rg.val) →
      rg ∉ (kiCloseBoot1Tail (r_A := r_A) w j).map Prod.fst → rg ∉ pairs.map Prod.fst := fun rg hv ht hm => by
    rw [List.map_append, List.mem_append] at hm
    exact hm.elim (hNotEx rg (by pm_omega)) ht
  have hND : (pairs.map Prod.fst).Nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨hExND, hTailND, fun rg h1 rg2 h2 hEq => ?_⟩
    subst hEq
    simp only [kiCloseBoot1Tail, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with rfl | rfl | rfl | rfl | rfl <;>
      exact hNotEx _ (by akc_reg_val) h1
  have hLen : pairs.length = extraPairs.length + 5 := by simp [pairs, kiCloseBoot1Tail]
  have hTailAt : ∀ (k : Fin 5),
      pairs[extraPairs.length + k.val]'(by pm_omega) = (kiCloseBoot1Tail w j)[k.val] := fun k => by
    simp [pairs, List.getElem_append_right]
  have hAppTail : ∀ (k : Fin 5),
      applyConsts (Function.update (fun _ => 0) regW w) pairs ((kiCloseBoot1Tail w j)[k.val]).1 =
        ((kiCloseBoot1Tail w j)[k.val]).2 := fun k => by
    have h0 := applyConsts_getElem_of_nodup (Function.update (fun _ => 0) regW w) pairs
      (extraPairs.length + k.val) (by pm_omega) hND
    rwa [hTailAt k] at h0
  obtain ⟨c_init, hs, hG, hpc, hq, ht, hAt, hCaps, hZeroOther, hMemIn, hMemOut⟩ :=
    kiBoot_common_exec (spec := spec) (maxTime := maxTime) j G_geom pairs (by pm_omega) hND
      (fun kv hkv => by
        rw [List.mem_append] at hkv
        rcases hkv with h | h
        · exact hExFit kv h
        · simp only [kiCloseBoot1Tail, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl | rfl | rfl <;>
            first | exact Nat.two_pow_pos w | (unfold Fits; pm_omega))
      ⟨hNotPairs _ (by akc_reg_val) (by simp only [kiCloseBoot1Tail]; akc_nm),
       hNotPairs _ (by akc_reg_val) (by simp only [kiCloseBoot1Tail]; akc_nm),
       hNotPairs _ (by akc_reg_val) (by simp only [kiCloseBoot1Tail]; akc_nm),
       fun cls => hNotPairs _ (by akc_reg_val) (by simp only [kiCloseBoot1Tail]; akc_nm)⟩
      (hAppTail ⟨2, by decide⟩) (hAppTail ⟨3, by decide⟩) (hAppTail ⟨4, by decide⟩)
      hPBoot hPSeg0
      (by simpa [pairs, hLen, kiCloseBoot1Code, Nat.add_assoc] using hPKiBoot)
      hCap0 hCap1 hCap2 hCap3 hInBank hXLen hLoad hTime
  refine ⟨c_init, hs, hG, hpc, hq, ht, fun i hi => ?_, ?_, ?_, hCaps,
    fun k => hZeroOther (fA k) (by akc_nm) (fun cls => by akc_ne)
      (hNotPairs _ (by akc_reg_val) (by simp only [kiCloseBoot1Tail]; akc_nm)),
    fun i hi => hZeroOther (fR i) (by akc_nm) (fun cls => by akc_ne)
      (hNotPairs _ (by akc_reg_val) (by simp only [kiCloseBoot1Tail]; akc_nm)),
    hMemIn, hMemOut⟩
  · have hEq : pairs[i]'(by pm_omega) = extraPairs[i]'hi := List.getElem_append_left hi
    have hKi := hExKi (extraPairs[i]'hi) (List.getElem_mem hi)
    have h0 := hAt i (by pm_omega) (by rw [hEq]; exact reg_not_mem_of_val (by akc_reg_val))
    rwa [hEq] at h0
  · have h0 := hAt (extraPairs.length + 0) (by pm_omega)
      (by rw [hTailAt ⟨0, by decide⟩]; simp only [kiCloseBoot1Tail]; akc_nm)
    rwa [hTailAt ⟨0, by decide⟩] at h0
  · have h0 := hAt (extraPairs.length + 1) (by pm_omega)
      (by rw [hTailAt ⟨1, by decide⟩]; simp only [kiCloseBoot1Tail]; akc_nm)
    rwa [hTailAt ⟨1, by decide⟩] at h0

theorem kiClose_fuel0_exec {r_A w maxTime entryPC doneDefaultPC loadPC : ℕ} (j : Fin 8)
    {p : KiProg r_A}
    (hPHFuel : ProgAt p entryPC [.branch (.eq regKiFuel regZero) doneDefaultPC, .bin .sub regKiFuel regKiFuel regOne])
    (hPDDef : ProgAt p doneDefaultPC [.const (sBit j) 0]) (hPcEq : doneDefaultPC + 1 = loadPC)
    (c : KiCfg r_A) (hG : GlobalStateInv w c) (hpc : c.pc = entryPC)
    (hFl : c.data.regs regKiFuel = 0) (hT : c.time + 2 ≤ maxTime) :
    ∃ c' : KiCfg r_A,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧ c'.pc = loadPC ∧ c'.data.regs (sBit j) = 0 ∧
      c'.data.mem = c.data.mem ∧ c'.time = c.time + 2 ∧
      (∀ rg, rg ≠ sBit j → c'.data.regs rg = c.data.regs rg) := by
  let c1 : KiCfg r_A := ⟨doneDefaultPC, c.data, c.time + 1, c.queries, c.touched⟩
  let c2 : KiCfg r_A := ⟨loadPC, c1.data.set (sBit j) 0, c.time + 2, c.queries, c.touched⟩
  have hs1 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c1 := by
    simpa [c1] using exec_branch_eq_true (spec := spec) (w := w) (maxTime := maxTime)
      c (by rw [hpc]; simpa using hPHFuel 0 (by simp)) (by rw [hFl, hG.hZero]) (by pm_omega)
  have hs2 : ramExec (spec := spec) w p maxTime c1 = ramExec (spec := spec) w p maxTime c2 := by
    simpa [c2, c1, hPcEq] using exec_const (spec := spec) (w := w) (maxTime := maxTime)
      c1 (by simpa using hPDDef 0 (by simp)) (Nat.two_pow_pos w) (by dsimp [c1]; pm_omega)
  have hFr : ∀ rg, rg ≠ sBit j → c2.data.regs rg = c.data.regs rg := fun rg h => by
    simp [c2, c1, RAMData.set, Function.update_of_ne h]
  have hG2 := mkGInv_frame_caps (W := [sBit j]) hG (fun rg h => hFr rg (by simpa using h))
    (by akc_nm) (by akc_nm) (by akc_nm) (fun cls => by akc_nm) hG.hMemFits hG.hTouched
  exact ⟨c2, hs1.trans hs2, hG2, rfl, by simp [c2, RAMData.set], rfl, rfl, hFr⟩

theorem kiClose_handlePrefix_exec {S : Setup}
    {r_A w slotWords maxTime entryPC doneDefaultPC abortPC handlePC n qFuel : ℕ}
    {counts : Fin 2 → ℕ} (j : Fin 8) (G_geom : BankGeom w slotWords) {p : KiProg r_A}
    (hPHFuel : ProgAt p entryPC [.branch (.eq regKiFuel regZero) doneDefaultPC, .bin .sub regKiFuel regKiFuel regOne])
    (hPHKind : ProgAt p (entryPC + 2) (kiKindGuardCode (upGQSlot w slotWords j.val) abortPC (entryPC + 2)))
    (hPHLoadGQ : ProgAt p (entryPC + 13) (loadGQWordsAtStageBankCode w j (entryPC + 13)))
    (hPHSet : ProgAt p (entryPC + 52) [.const regBank (stageBank w j), .const regKiSavePh 1])
    (hPcH : entryPC + 54 = handlePC) (hSlotN : wordsFor w n ≤ slotWords) (hFitN : Fits w n)
    (hFitQF : Fits w qFuel) (hFitC0 : Fits w (counts 0)) (hFitC1 : Fits w (counts 1))
    {kq : KeyIndQuery S} (hKqFit : (BitCodec.encode kq).length ≤ n)
    {fuel' : ℕ} {kRem : Fin 2 → ℕ} (hFlLe : fuel' + 1 ≤ qFuel)
    (hR0Le : kRem 0 ≤ counts 0) (hR1Le : kRem 1 ≤ counts 1)
    (c : KiCfg r_A) (hG : GlobalStateInv w c) (hpc : c.pc = entryPC)
    (hFl : c.data.regs regKiFuel = fuel' + 1) (hR0 : c.data.regs regKiRem0 = kRem 0)
    (hR1 : c.data.regs regKiRem1 = kRem 1) (hOP : c.data.regs regOutPtr = upGQSlot w slotWords j.val)
    (hOL : c.data.regs regOutLen = (BitCodec.encode kq).length)
    (hUnp : unpackWords w c.data.mem (upGQSlot w slotWords j.val) (BitCodec.encode kq).length = BitCodec.encode kq)
    (hT0 : c.time + 11 ≤ maxTime)
    (hT1 : kRem (keyIndQueryKind kq) ≠ 0 → c.time + ((BitCodec.encode kq).length + 21 * w + 28) ≤ maxTime) :
    let k := keyIndQueryKind kq; let kRem' := Function.update kRem k (kRem k - 1)
    if kRem k = 0 then
      ∃ c_ab : KiCfg r_A,
        ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c_ab ∧
        GlobalStateInv w c_ab ∧ c_ab.pc = abortPC ∧ c_ab.time ≤ c.time + 9 ∧
        (∀ rg, rg ∉ ([regKiFuel, regTmp1, regTmp2] : List _) → c_ab.data.regs rg = c.data.regs rg)
    else
      ∃ c_h : KiCfg r_A,
        ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c_h ∧
        GlobalStateInv w c_h ∧ c_h.pc = handlePC ∧
        c_h.time ≤ c.time + ((BitCodec.encode kq).length + 21 * w + 28) ∧
        c_h.data.regs regBank = stageBank w j ∧ c_h.data.regs regKiSavePh = 1 ∧
        c_h.data.regs regKiFuel = fuel' ∧ c_h.data.regs regKiRem0 = kRem' 0 ∧ c_h.data.regs regKiRem1 = kRem' 1 ∧
        (∀ u < bankSz w, c_h.data.mem (stageBank w j + u) =
          writeWords (fun m => c.data.mem (stageBank w j + m)) 0 ((BitCodec.encode kq).length :: packBits w (BitCodec.encode kq)) u) ∧
        (∀ a, (a < stageBank w j ∨ stageBank w j + bankSz w ≤ a) → c_h.data.mem a = c.data.mem a) ∧
        (∀ rg, rg ∉ ([regAPtr, regALen, regBank, regSrcB, regOutLen, regCur, regTmp1, regTmp2,
          regTmp3, regKiFuel, regKiRem0, regKiRem1, regKiSavePh] : List _) → c_h.data.regs rg = c.data.regs rg) := by
  intro k kRem'
  have hw64 := G_geom.hw_lo; have hPow := G_geom.pow_eq; have hj8 := j.isLt
  obtain ⟨_, hStageEnd⟩ := ki_stageBank_bounds (w := w) j
  let c1 : KiCfg r_A := ⟨entryPC + 1, c.data, c.time + 1, c.queries, c.touched⟩
  let c2 : KiCfg r_A := ⟨entryPC + 2, c1.data.set regKiFuel fuel', c.time + 2, c.queries, c.touched⟩
  have hs1 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c1 := by
    simpa [c1, hpc] using exec_branch_eq_false (spec := spec) (w := w) (maxTime := maxTime)
      c (by rw [hpc]; simpa using hPHFuel 0 (by simp)) (by rw [hFl, hG.hZero]; pm_omega) (by pm_omega)
  have hs2 : ramExec (spec := spec) w p maxTime c1 = ramExec (spec := spec) w p maxTime c2 := by
    simpa [c2, c1, show c.time + 1 + 1 = c.time + 2 by pm_omega] using
      exec_bin (spec := spec) (w := w) (maxTime := maxTime) (v := fuel') c1 (hPHFuel 1 (by simp))
        (by simp [c1, RAMBinOp.eval, hFl, hG.hOne]) (by unfold Fits at hFitQF ⊢; pm_omega) (by dsimp [c1]; pm_omega)
  have hFr2 : ∀ rg, rg ≠ regKiFuel → c2.data.regs rg = c.data.regs rg := fun rg h => by
    simp [c2, c1, RAMData.set, Function.update_of_ne h]
  have hGQBound : upGQSlot w slotWords j.val < 15 * bankSz w := by
    have hMul : (4 + 3 * j.val) * slotWords ≤ 32 * slotWords := Nat.mul_le_mul_right slotWords (by pm_omega)
    have hStep : (3 + 3 * j.val) * slotWords + slotWords = (4 + 3 * j.val) * slotWords := by ring
    have := G_geom.hSlot_fit; have := G_geom.hSlot_lo; unfold upGQSlot slotBase; pm_omega
  have hR0_2 : c2.data.regs regKiRem0 = kRem 0 := (hFr2 _ (by akc_ne)).trans hR0
  have hR1_2 : c2.data.regs regKiRem1 = kRem 1 := (hFr2 _ (by akc_ne)).trans hR1
  have hKG := kiKindGuardCode_exec (spec := spec) (maxTime := maxTime) (kq := kq) hw64
    (by unfold Fits; pm_omega) hPHKind c2 rfl
    ((hFr2 _ (by akc_ne)).trans hG.hZero) ((hFr2 _ (by akc_ne)).trans hG.hOne)
    (hG.hMemFits _) hUnp (by rw [hR0_2]; unfold Fits at hFitC0 ⊢; pm_omega)
    (by rw [hR1_2]; unfold Fits at hFitC1 ⊢; pm_omega) (by dsimp [c2]; pm_omega)
  have hRCurEq : (if keyIndQueryKind kq = 0 then c2.data.regs regKiRem0 else c2.data.regs regKiRem1) = kRem k := by
    dsimp only [k]; rcases hk : keyIndQueryKind kq with ⟨_ | ⟨_ | _⟩, _⟩ <;> [simp [hR0_2]; simp [hR1_2]; pm_omega]
  dsimp only at hKG; rw [hRCurEq] at hKG
  split_ifs with hKZ
  · simp only [hKZ, ↓reduceIte] at hKG
    obtain ⟨c_ab, hsAb, hpcAb, hMemAb, _, hTcAb, htAb, hFrAb⟩ := hKG
    have hFrAll : ∀ rg, rg ∉ ([regKiFuel, regTmp1, regTmp2] : List _) → c_ab.data.regs rg = c.data.regs rg := fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      exact (hFrAb rg (by simp [hrg])).trans (hFr2 rg hrg.1)
    exact ⟨c_ab, (hs1.trans hs2).trans hsAb,
      mkGInv_frame_caps hG hFrAll (by akc_nm) (by akc_nm) (by akc_nm) (fun cls => by akc_nm)
        (fun a => by rw [hMemAb]; exact hG.hMemFits a)
        (fun a ha => (Finset.mem_insert.1 (hTcAb ha)).elim (fun h => h ▸ hGQBound) (hG.hTouched a)),
      hpcAb, by dsimp [c2] at htAb; pm_omega, hFrAll⟩
  · simp only [hKZ, ↓reduceIte] at hKG; have hT := hT1 hKZ
    obtain ⟨c_kg, hsKG, hpcKG, hMemKG, _, hTcKG, htKG, hR0KG, hR1KG, hFrKG⟩ := hKG
    have hGKG : GlobalStateInv w c_kg := mkGInv_frame_caps (W := [regKiFuel, regTmp1, regTmp2, regKiRem0, regKiRem1]) hG
      (fun rg hrg => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg; exact (hFrKG rg (by simp [hrg])).trans (hFr2 rg hrg.1))
      (by akc_nm) (by akc_nm) (by akc_nm) (fun cls => by akc_nm)
      (fun a => by rw [hMemKG]; exact hG.hMemFits a)
      (fun a ha => (Finset.mem_insert.1 (hTcKG ha)).elim (fun h => h ▸ hGQBound) (hG.hTouched a))
    obtain ⟨c_lg, hsLG, hGLG, hpcLG, hMemLG, hMemOutLG, _, htLG, hFrLG⟩ :=
      loadGQWordsAtStageBankCode_exec (spec := spec) (maxTime := maxTime) j (BitCodec.encode kq) G_geom hPHLoadGQ c_kg hpcKG hGKG
        ((hFrKG _ (by akc_nm)).trans ((hFr2 _ (by akc_ne)).trans hOP))
        ((hFrKG _ (by akc_nm)).trans ((hFr2 _ (by akc_ne)).trans hOL))
        (by rw [hMemKG]; exact hUnp) (by unfold Fits at hFitN ⊢; pm_omega)
        (le_trans (wordsFor_mono w hKqFit) hSlotN) (by dsimp [c2] at htKG; pm_omega)
    let set2 : KiProg r_A := [.const regBank (stageBank w j), .const regKiSavePh 1]
    have hOKSet : straightRunOK w set2 c_lg := by
      akc_simp_regs [set2]; exact ⟨by unfold Fits; pm_omega, ki_fits_of_lt_64 hw64 (by decide), trivial⟩
    let c_h := straightCfgRun set2 c_lg
    have dSet := straightCfgRun_dnq (w := w) (maxTime := maxTime) set2 c_lg hPHSet hpcLG
      (by simp [set2]; dsimp [c2] at htKG htLG; pm_omega) hOKSet
    have hFrH : ∀ rg, rg ∉ ([regAPtr, regALen, regBank, regSrcB, regOutLen, regCur, regTmp1, regTmp2,
        regTmp3, regKiFuel, regKiRem0, regKiRem1, regKiSavePh] : List _) → c_h.data.regs rg = c.data.regs rg := fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      rw [straightCfgRun_reg_frame set2 c_lg rg (by simp [set2, writtenRegs, instrWrittenRegs, hrg]),
        hFrLG rg (by simp [hrg]), hFrKG rg (by simp [hrg])]; exact hFr2 rg hrg.2.2.2.2.2.2.2.2.2.1
    refine ⟨c_h, (((hs1.trans hs2).trans hsKG).trans hsLG).trans (dSet.ramExec_eq (spec := spec)),
      mkGInv_frame_caps hG hFrH (by akc_nm) (by akc_nm) (by akc_nm) (fun cls => by akc_nm)
        (by rw [straightCfgRun_mem set2 c_lg (by simp [set2, instrNoStore])]; exact hGLG.hMemFits)
        (by rw [straightCfgRun_touched set2 c_lg (by simp [set2, instrNoMemOp])]; exact hGLG.hTouched),
      by rw [straightRunOK_pc set2 c_lg hOKSet, hpcLG]; dsimp [set2]; pm_omega,
      by rw [straightRunOK_time set2 c_lg hOKSet]; dsimp [set2, c2] at htKG htLG ⊢; pm_omega,
      by akc_simp_regs [c_h, set2], by akc_simp_regs [c_h, set2],
      by rw [straightCfgRun_reg_frame set2 c_lg _ (reg_not_mem_of_val (by dsimp only [set2]; akc_reg_val)),
           hFrLG _ (by akc_nm), hFrKG _ (by akc_nm)]; simp [c2, RAMData.set],
      by rw [straightCfgRun_reg_frame set2 c_lg _ (reg_not_mem_of_val (by dsimp only [set2]; akc_reg_val)),
           hFrLG _ (by akc_nm), hR0KG, hR0_2]
         dsimp only [kRem', k]; rcases hk : keyIndQueryKind kq with ⟨_ | ⟨_ | _⟩, _⟩ <;> [simp [Function.update]; simp [Function.update]; pm_omega],
      by rw [straightCfgRun_reg_frame set2 c_lg _ (reg_not_mem_of_val (by dsimp only [set2]; akc_reg_val)),
           hFrLG _ (by akc_nm), hR1KG, hR1_2]
         dsimp only [kRem', k]; rcases hk : keyIndQueryKind kq with ⟨_ | ⟨_ | _⟩, _⟩ <;> [simp [Function.update]; simp [Function.update]; pm_omega],
      fun u hu => by rw [straightCfgRun_mem set2 c_lg (by simp [set2, instrNoStore]), hMemLG u hu]; congr 1; funext m; rw [hMemKG]; rfl,
      fun a ha => by rw [straightCfgRun_mem set2 c_lg (by simp [set2, instrNoStore]), hMemOutLG a ha, hMemKG]; rfl, hFrH⟩

theorem kiClose_doneExit_exec {r_A w slotWords maxTime doneEntryPC loadPC : ℕ} (j : Fin 8)
    (G_geom : BankGeom w slotWords) {p : KiProg r_A}
    (hPDE1 : ProgAt p doneEntryPC (extractBoolBitCode (sBit j) doneEntryPC))
    (hPDE2 : ProgAt p (doneEntryPC + 5) [.jump loadPC])
    {b : Bool} (c : KiCfg r_A) (hG : GlobalStateInv w c) (hpc : c.pc = doneEntryPC)
    (hIcoAP : ∀ a ∈ Finset.Ico (c.data.regs regAPtr) (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)),
      a < (4 + j.val) * bankSz w)
    (hDecB : decodeOrDefault false (unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)) = b)
    (hT : c.time + 6 ≤ maxTime) :
    ∃ c' : KiCfg r_A,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧ c'.pc = loadPC ∧ c'.data.regs (sBit j) = (if b then 1 else 0) ∧
      c'.data.mem = c.data.mem ∧ c'.time ≤ c.time + 6 ∧
      (∀ rg, rg ≠ sBit j → c'.data.regs rg = c.data.regs rg) := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; pm_omega
  have hj8 := j.isLt
  obtain ⟨c_de, hsDE, hpcDE, hBitDE, hFrDE, hMemDE, _, hTcEq0, hTcDE, htDE⟩ :=
    extractBoolBitCode_exec (spec := spec) (w := w) (maxTime := maxTime) (regBit := sBit j) (by pm_omega)
      (by akc_ne) (by akc_ne) (by akc_ne) (by akc_ne) hPDE1 c hpc hG.hZero hG.hOne (by pm_omega)
  let c' : KiCfg r_A := ⟨loadPC, c_de.data, c_de.time + 1, c_de.queries, c_de.touched⟩
  have hsJ : ramExec (spec := spec) w p maxTime c_de = ramExec (spec := spec) w p maxTime c' := by
    simpa [c'] using exec_jump (spec := spec) (w := w) (maxTime := maxTime) c_de
      (by rw [hpcDE]; simpa using hPDE2 0 (by simp)) (by pm_omega)
  have hG' : GlobalStateInv w c' := mkGInv_frame_caps (W := [sBit j]) hG (fun rg h => hFrDE rg (by simpa using h))
    (by akc_nm) (by akc_nm) (by akc_nm) (fun cls => by akc_nm)
    (fun a => by change c_de.data.mem a < _; rw [hMemDE]; exact hG.hMemFits a)
    (fun a ha => by
      by_cases hAL0 : c.data.regs regALen = 0
      · exact hG.hTouched a (by rwa [← hTcEq0 hAL0])
      · rcases Finset.mem_insert.1 (hTcDE ha) with rfl | h1
        · have hWPos := ki_wordsFor_pos_of_pos hw0 (by pm_omega : 1 ≤ c.data.regs regALen)
          have hLt := hIcoAP (c.data.regs regAPtr) (Finset.mem_Ico.2 ⟨le_refl _, by pm_omega⟩)
          have := Nat.mul_le_mul_right (bankSz w) (show 4 + j.val ≤ 15 by pm_omega); pm_omega
        · exact hG.hTouched a h1)
  exact ⟨c', hsDE.trans hsJ, hG', rfl, by rw [← hDecB]; exact hBitDE, hMemDE, by dsimp [c']; pm_omega, hFrDE⟩

theorem kiClose_checkLenJump_exec {r_A w maxTime exitPC abortPC retPC n len : ℕ} {p : KiProg r_A}
    (hP : ProgAt p exitPC [.const regTmp1 n, .branch (.lt regTmp1 regALen) abortPC, .jump retPC])
    (hFitN : Fits w n) (c : KiCfg r_A) (hG : GlobalStateInv w c)
    (hpc : c.pc = exitPC) (hAL : c.data.regs regALen = len) (hT : c.time + 3 ≤ maxTime) :
    if len ≤ n then
      ∃ cRet : KiCfg r_A,
        ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime cRet ∧
        GlobalStateInv w cRet ∧ cRet.pc = retPC ∧ cRet.data.mem = c.data.mem ∧
        cRet.time = c.time + 3 ∧ (∀ rg, rg ≠ regTmp1 → cRet.data.regs rg = c.data.regs rg)
    else
      ∃ c_ab : KiCfg r_A,
        ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c_ab ∧
        GlobalStateInv w c_ab ∧ c_ab.pc = abortPC ∧ c_ab.data.mem = c.data.mem ∧
        c_ab.time = c.time + 2 ∧ (∀ rg, rg ≠ regTmp1 → c_ab.data.regs rg = c.data.regs rg) := by
  let c1 : KiCfg r_A := ⟨exitPC + 1, c.data.set regTmp1 n, c.time + 1, c.queries, c.touched⟩
  have hs1 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c1 := by
    simpa [c1, hpc] using exec_const (spec := spec) (w := w) (maxTime := maxTime) c
      (by rw [hpc]; simpa using hP 0 (by simp)) hFitN (by pm_omega)
  have hFr1 : ∀ rg, rg ≠ regTmp1 → c1.data.regs rg = c.data.regs rg := fun rg h => by
    simp [c1, RAMData.set, Function.update_of_ne h]
  have hG1 := mkGInv_frame_caps (W := [regTmp1]) hG (fun rg h => hFr1 rg (by simpa using h))
    (by akc_nm) (by akc_nm) (by akc_nm) (fun cls => by akc_nm) hG.hMemFits hG.hTouched
  split_ifs with hLen
  · let c2 : KiCfg r_A := ⟨exitPC + 2, c1.data, c.time + 2, c.queries, c.touched⟩
    let c3 : KiCfg r_A := ⟨retPC, c2.data, c.time + 3, c.queries, c.touched⟩
    have hs2 : ramExec (spec := spec) w p maxTime c1 = ramExec (spec := spec) w p maxTime c2 := by
      simpa [c2, c1] using exec_branch_lt_false (spec := spec) (w := w) (maxTime := maxTime) c1
        (hP 1 (by simp)) (by akc_simp_regs [c1, hAL]; pm_omega) (by dsimp [c1]; pm_omega)
    have hs3 : ramExec (spec := spec) w p maxTime c2 = ramExec (spec := spec) w p maxTime c3 := by
      simpa [c3, c2] using exec_jump (spec := spec) (w := w) (maxTime := maxTime) c2
        (hP 2 (by simp)) (by dsimp [c2]; pm_omega)
    exact ⟨c3, (hs1.trans hs2).trans hs3, ⟨hG1.hZero, hG1.hOne, hG1.hW, hG1.hMemFits, hG1.hTouched, hG1.hCapsFit⟩,
      rfl, rfl, rfl, hFr1⟩
  · let c_ab : KiCfg r_A := ⟨abortPC, c1.data, c.time + 2, c.queries, c.touched⟩
    have hsAb : ramExec (spec := spec) w p maxTime c1 = ramExec (spec := spec) w p maxTime c_ab := by
      simpa [c_ab, c1] using exec_branch_lt_true (spec := spec) (w := w) (maxTime := maxTime) c1
        (hP 1 (by simp)) (by akc_simp_regs [c1, hAL]; pm_omega) (by dsimp [c1]; pm_omega)
    exact ⟨c_ab, hs1.trans hsAb, ⟨hG1.hZero, hG1.hOne, hG1.hW, hG1.hMemFits, hG1.hTouched, hG1.hCapsFit⟩,
      rfl, rfl, rfl, hFr1⟩

theorem kiClose_loadBoolAndSetPh2_exec {r_A r₀ w slotWords maxTime loadPC nextPC : ℕ}
    (j : Fin 8) (G_geom : BankGeom w slotWords) {p : KiProg r_A}
    (hPL1 : ProgAt p loadPC (loadBoolForStageCode w j))
    (hPL2 : ProgAt p (loadPC + 4) [.const regBank (stageBank w j), .const regKiSavePh 2])
    (hNext : loadPC + 6 = nextPC) (snap : RAMSnapshot r₀) (b : Bool)
    (c : KiCfg r_A) (hpc : c.pc = loadPC) (hG : GlobalStateInv w c)
    (hBit : c.data.regs (sBit j) = if b then 1 else 0)
    (hMem : ∀ u < bankSz w, c.data.mem (stageBank w j + u) = snap.data.mem u)
    (hT : c.time + 6 ≤ maxTime) :
    ∃ c' : KiCfg r_A,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧ c'.pc = nextPC ∧
      c'.data.regs regBank = stageBank w j ∧ c'.data.regs regKiSavePh = 2 ∧
      (∀ u < bankSz w, c'.data.mem (stageBank w j + u) = writeWords snap.data.mem 0 ([b].length :: packBits w [b]) u) ∧
      c'.time ≤ c.time + 6 ∧
      (∀ rg, rg ∉ ([regBank, regTmp1, regKiSavePh] : List _) → c'.data.regs rg = c.data.regs rg) := by
  have hw64 := G_geom.hw_lo; have hPow := G_geom.pow_eq; have hB4 := G_geom.bank_ge_four
  obtain ⟨_, hStageEnd⟩ := ki_stageBank_bounds (w := w) j
  obtain ⟨c1, hs1, hG1, hpc1, hMem1, _, _, ht1, hFr1⟩ :=
    loadBoolForStageCode_exec (spec := spec) (maxTime := maxTime) j G_geom hPL1 snap b c hpc hG hBit hMem (by pm_omega)
  let set2 : KiProg r_A := [.const regBank (stageBank w j), .const regKiSavePh 2]
  have hOK : straightRunOK w set2 c1 := by
    akc_simp_regs [set2]; exact ⟨by unfold Fits; pm_omega, ki_fits_of_lt_64 hw64 (by decide), trivial⟩
  let c3 := straightCfgRun set2 c1
  have dSet := straightCfgRun_dnq (w := w) (maxTime := maxTime) set2 c1 hPL2 hpc1 (by simp [set2]; pm_omega) hOK
  have hFr3 : ∀ rg, rg ∉ ([regBank, regTmp1, regKiSavePh] : List _) → c3.data.regs rg = c.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    rw [straightCfgRun_reg_frame set2 c1 rg (by simp [set2, writtenRegs, instrWrittenRegs, hrg])]
    exact hFr1 rg hrg.1 hrg.2.1
  exact ⟨c3, hs1.trans (dSet.ramExec_eq (spec := spec)),
    mkGInv_frame_caps hG hFr3 (by akc_nm) (by akc_nm) (by akc_nm) (fun cls => by akc_nm)
      (by rw [straightCfgRun_mem set2 c1 (by simp [set2, instrNoStore])]; exact hG1.hMemFits)
      (by rw [straightCfgRun_touched set2 c1 (by simp [set2, instrNoMemOp])]; exact hG1.hTouched),
    by rw [straightRunOK_pc set2 c1 hOK, hpc1]; dsimp [set2]; pm_omega, by akc_simp_regs [c3, set2], by akc_simp_regs [c3, set2],
    fun u hu => by rw [straightCfgRun_mem set2 c1 (by simp [set2, instrNoStore])]; exact hMem1 u hu,
    by rw [straightRunOK_time set2 c1 hOK]; dsimp [set2]; pm_omega, hFr3⟩

theorem kiClose_haltRegAPtr_exec {r_A w slotWords maxTime : ℕ} (j : Fin 8)
    (G_geom : BankGeom w slotWords) {p : KiProg r_A} {outBits : List Bool} {c_ex : KiCfg r_A}
    (hpH : p[c_ex.pc]? = some (.halt regAPtr regALen)) (hGEx : GlobalStateInv w c_ex)
    (hALEx : c_ex.data.regs regALen = outBits.length)
    (hAPEnd : c_ex.data.regs regAPtr + wordsFor w outBits.length ≤ stageBank w j + bankSz w)
    (hUnpEx : unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) outBits.length = outBits)
    (hTime : c_ex.time + 1 + wordsFor w outBits.length ≤ maxTime) :
    ∃ cEnd : KiCfg r_A,
      ramExec (spec := spec) w p maxTime c_ex = pure (some (outBits, cEnd)) ∧
      cEnd.data = c_ex.data ∧ cEnd.time ≤ maxTime ∧ (∀ a ∈ cEnd.touched, a < 15 * bankSz w) := by
  have hPow := G_geom.pow_eq; have hB4 := G_geom.bank_ge_four
  obtain ⟨_, hStageEnd⟩ := ki_stageBank_bounds (w := w) j
  have hFitAPEnd : Fits w (c_ex.data.regs regAPtr + wordsFor w outBits.length) := by unfold Fits; pm_omega
  have hHaltTime : c_ex.time + 1 + wordsFor w (c_ex.data.regs regALen) ≤ maxTime := by rw [hALEx]; exact hTime
  let cEnd : KiCfg r_A :=
    RAMCfg.mk c_ex.pc c_ex.data (c_ex.time + 1 + wordsFor w (c_ex.data.regs regALen)) c_ex.queries
      (c_ex.touched ∪ Finset.Ico (c_ex.data.regs regAPtr) (c_ex.data.regs regAPtr + wordsFor w (c_ex.data.regs regALen)))
  have hStepH : ramStep (spec := spec) w RAMMacros.none p c_ex = pure (.halt outBits cEnd) := by
    unfold ramStep; rw [hpH]; simp [hALEx, hFitAPEnd, hUnpEx, cEnd]
  exact ⟨cEnd, ramExec_det_halt hpH (by dsimp [ramInstrPreCost]; pm_omega) hStepH hHaltTime, rfl, hHaltTime,
    fun a ha => (Finset.mem_union.1 ha).elim (hGEx.hTouched a) (fun h => by rw [Finset.mem_Ico, hALEx] at h; pm_omega)⟩

end CloserExecGadgets

/-! ## §4. Unified 3-Phase Relocated Execution Engine (`kiClosePhase_exec` & `kiClosePhase_primCall_resume`) -/

section UnifiedPhaseEngine

/-- Shared external phase invariant for `kiClosePhase_exec` using integer `12 * tRem + (85 + 2 * df) * qRem` bounds. -/
@[expose] def KiClosePhaseInv {r_A r₀ : ℕ} (w : ℕ) (j : Fin 8) (hr₀ : r₀ ≤ 256)
    (phIdx : Fin 3) (T₀ df tailReserve maxTime : ℕ) (rCaps₀ : Fin 4 → ℕ)
    (extraRegs : List (KiReg r_A)) (CapExtra : (Fin 4 → ℕ) → KiCfg r_A → Prop)
    (c_start : KiCfg r_A) (tRem qRem : ℕ) (rCaps caps : Fin 4 → ℕ) (c_L : KiCfg r_A) : Prop :=
  GlobalStateInv w c_L ∧ c_L.data.regs regBank = stageBank w j ∧
  c_L.data.regs regKiSavePh = phIdx.val ∧ c_L.data.regs regKiPrimRem = rCaps 0 ∧
  rCaps 0 ≤ rCaps₀ 0 ∧ CapExtra rCaps c_L ∧ tRem ≤ T₀ ∧
  (∀ cls : Fin 4, c_L.data.regs (capReg cls) = caps cls) ∧
  (∀ rg, KiClosePresReg j hr₀ extraRegs rg → c_L.data.regs rg = c_start.data.regs rg) ∧
  (∀ addr, (addr < stageBank w j ∨ stageBank w j + bankSz w ≤ addr) →
    (addr < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ addr) → c_L.data.mem addr = c_start.data.mem addr) ∧
  c_L.time + 12 * tRem + (85 + 2 * df) * qRem + tailReserve ≤ maxTime

variable {ιSrc ιOut : Type} {specSrc : OracleSpec.{0, 0} ιSrc} {specOut : OracleSpec.{0, 0} ιOut}
  [BitCodec specSrc.Domain] [BitCodec (Σ q : specSrc.Domain, specSrc.Range q)]
  [BitCodec specOut.Domain] [BitCodec (Σ q : specOut.Domain, specOut.Range q)]
  {ansSrc : specSrc.Domain → ℕ} {ansOut : specOut.Domain → ℕ}

/-- Shared `primSpec`-class (class `0`) query execution + phase return + resume step inside
`kiClosePhase_exec` (using 32/27-instr shift adapters and integer `12 * tRem` time bounds). -/
theorem kiClosePhase_primCall_resume {clsP : Fin 4 → ιOut → Bool} {mode : CapMode}
    {r_A r₀ w slotWords maxTime prePC abortPC basePC T₀ df tailReserve : ℕ} {β : Type}
    (j : Fin 8) (G_geom : BankGeom w slotWords) (hr₀ : r₀ ≤ 256)
    {p : KiProg r_A} {p₀ : RAMProgram r₀} (phIdx : Fin 3) (srcCls : specSrc.Domain → Fin 4)
    (simSrc : (q : (specAnsAt specSrc ansSrc).Domain) →
      KiOutComp specOut ansOut ((specAnsAt specSrc ansSrc).Range q))
    (extraRegs : List (KiReg r_A)) (CapExtra : (Fin 4 → ℕ) → KiCfg r_A → Prop)
    (c_start : KiCfg r_A) (rCaps₀ : Fin 4 → ℕ) (Rel_final : Option (List Bool × KiCfg r_A) → β → Prop)
    (hNotU : mode ≠ .uncapped) (hCls0Pos : 0 < modeNumClasses mode)
    (hWT0 : w * T₀ + 1 < 2 ^ w) (hT0Bank : T₀ ≤ bankSz w)
    (hPShl : ProgAt p prePC (fastShiftLeft1Code (hubBuf1Addr w) prePC))
    (hPPrep1 : ProgAt p (prePC + 32) [.const regTmp1 (hubBuf1Addr w), .const regTmp2 (hubBuf2Addr w)])
    (hPD1 : ProgAt p (prePC + 34) (queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC (prePC + 34)))
    (hPShr : ProgAt p (prePC + 34 + queryDispatchLen mode)
      (fastShiftRight1Code (hubBuf2Addr w) (prePC + 34 + queryDispatchLen mode)))
    (hPhaseRetExec : ∀ c_r : KiCfg r_A,
      c_r.pc = prePC + 34 + queryDispatchLen mode + 27 →
      c_r.data.regs regZero = 0 → c_r.data.regs regOne = 1 →
      c_r.data.regs regKiSavePh = phIdx.val → c_r.time + 3 ≤ maxTime →
      ∃ c_d : KiCfg r_A,
        ramExec (spec := specOut) w p maxTime c_r = ramExec (spec := specOut) w p maxTime c_d ∧
        c_d.pc = relocCallDispPC2 basePC p₀ ∧ c_d.data = c_r.data ∧ c_d.queries = c_r.queries ∧
        c_d.touched = c_r.touched ∧ c_d.time ≤ c_r.time + 3)
    {qRem : ℕ} {rCaps caps : Fin 4 → ℕ} {c₀ : RAMCfg r₀} {c_pre c_q c_r1 : KiCfg r_A}
    {len outR outLen : Fin r₀} {k : ℕ} {q_src : specSrc.Domain} {q_out : specOut.Domain} {rem : List Bool}
    {K_after : (specAnsAt specSrc ansSrc).Range q_src → KiOutComp specOut ansOut β}
    (hSrcCls0 : srcCls q_src = 0)
    (hClsOut0 : clsP 0 q_out = true) (hClsOutNe : ∀ cls : Fin 4, cls ≠ 0 → clsP cls q_out = false)
    (hCast : specOut.Range q_out → specSrc.Range q_src)
    (hShortCast : ∀ a, ShortAnsAt specOut ansOut q_out a → ShortAnsAt specSrc ansSrc q_src (hCast a))
    (hCastBits : ∀ a : specOut.Range q_out,
      BitCodec.encode (⟨q_out, a⟩ : Σ q', specOut.Range q') =
        false :: BitCodec.encode (⟨q_src, hCast a⟩ : Σ q', specSrc.Range q'))
    (hSimSrcEq : simSrc q_src =
      (fun a : { a : specOut.Range q_out // ShortAnsAt specOut ansOut q_out a } =>
        ⟨hCast a.1, hShortCast a.1 a.2⟩) <$>
        (liftM (OracleSpec.query (spec := unifSpec + specAnsAt specOut ansOut) (.inr q_out)) :
          OracleComp _ _))
    (hFwdDec : ∀ bs, BitCodec.decode (α := specSrc.Domain) bs = some (q_src, rem) →
      BitCodec.decode (α := specOut.Domain) (false :: bs) = some (q_out, rem))
    (hTag0 : ∀ v, v < 2 ^ w → v.testBit 0 = false → v.testBit 1 = false → leafBitTag mode 0 v)
    (hUnpPrefix : mode = .fourSum2 →
      (unpackWords w c_r1.data.mem (c_r1.data.regs regAPtr) (c_r1.data.regs regALen)).head? = some false)
    (hPreInv : KiClosePhaseInv w j hr₀ phIdx T₀ df tailReserve maxTime rCaps₀ extraRegs CapExtra c_start
      (T₀ - c₀.time) (qRem + 1) rCaps caps c_pre)
    (htR1 : c_r1.time ≤ c_pre.time + 16) (hMemR1 : c_r1.data.mem = c_pre.data.mem)
    (hGR1 : GlobalStateInv w c_r1) (hpcR1 : c_r1.pc = prePC)
    (hPh_r1 : c_r1.data.regs regKiSavePh = phIdx.val) (hBk_r1 : c_r1.data.regs regBank = stageBank w j)
    (hPR_r1 : c_r1.data.regs regKiPrimRem = rCaps 0 - 1)
    (hFrR1 : ∀ rg : KiReg r_A, rg ≠ regKiPrimRem → rg ∉ extraRegs →
      rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regTmp1, regTmp2, regTmp3] : List _) →
      c_r1.data.regs rg = c_pre.data.regs rg)
    (hCapR1 : ∀ cls : Fin 4, c_r1.data.regs (capReg cls) = caps cls)
    (hAP_r1 : c_r1.data.regs regAPtr = c_q.data.regs regAPtr)
    (hAL_r1 : c_r1.data.regs regALen = c_q.data.regs regALen)
    (hAO_r1 : c_r1.data.regs regAOut = c_q.data.regs regAOut)
    (hRet_r1 : c_r1.data.regs regRetIdx = k) (hALQ : c_q.data.regs regALen = c₀.data.regs len)
    (hAPGe : stageBank w j ≤ c_q.data.regs regAPtr)
    (hAPEnd : c_q.data.regs regAPtr + wordsFor w (c_q.data.regs regALen) ≤ stageBank w j + bankSz w)
    (hAOutQ : c_q.data.regs regAOut = if c₀.data.regs outR < bankSz w then c₀.data.regs outR + stageBank w j else stageBank w j)
    (hDec_r1 : BitCodec.decode (α := specSrc.Domain)
      (unpackWords w c_r1.data.mem (c_r1.data.regs regAPtr) (c_r1.data.regs regALen)) = some (q_src, rem))
    (hRegsQ : ∀ i : Fin r₀, c_r1.data.regs (fR (embStage j hr₀ i)) = c₀.data.regs i)
    (hMemQ : ∀ u < bankSz w, c_r1.data.mem (stageBank w j + u) = c₀.data.mem u)
    (hPreT0 : c₀.time + 1 + wordsFor w (c₀.data.regs len) ≤ T₀)
    (hAns : ∀ a : (specAnsAt specSrc ansSrc).Range q_src,
      let outBits := BitCodec.encode (⟨q_src, a.1⟩ : Σ q', specSrc.Range q')
      c₀.time + 1 + wordsFor w (c₀.data.regs len) + (packBits w outBits).length ≤ T₀ ∧
      Fits w outBits.length ∧
      ∀ x ∈ Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + (packBits w outBits).length), x < bankSz w)
    (hCapExtraStep : ∀ c_L' : KiCfg r_A,
      (∀ rg ∈ extraRegs, c_L'.data.regs rg = c_r1.data.regs rg) →
      CapExtra (Function.update rCaps 0 (rCaps 0 - 1)) c_L')
    (hExtraNotIn : ∀ rg ∈ extraRegs,
      rg ∉ ([regKiSaveOut, regAPtr, regALen, regOutPtr, regOutLen, regStage, regCur, regPaused,
        regSrcB, regTmp1, regTmp2, regTmp3, capReg 0] : List _) ∧
      (∀ i : Fin r₀, rg ≠ fR (embStage j hr₀ i)))
    (hResume : ∀ (a : (specAnsAt specSrc ansSrc).Range q_src) (c_disp : KiCfg r_A),
      let outBits := BitCodec.encode (⟨q_src, a.1⟩ : Σ q', specSrc.Range q')
      c_disp.pc = relocCallDispPC2 basePC p₀ → c_disp.data.regs regZero = 0 →
      c_disp.data.regs regOutLen = outBits.length → c_disp.data.regs regRetIdx = k →
      (∀ i : Fin r₀, c_disp.data.regs (fR (embStage j hr₀ i)) = c₀.data.regs i) →
      (∀ u < bankSz w, c_disp.data.mem (stageBank w j + u) =
        writeWords c₀.data.mem (c₀.data.regs outR) (packBits w outBits) u) →
      c_disp.time + 2 * advDispFuel (advQuerySitesAux 0 p₀).length + 2 ≤ maxTime →
      (∀ c_L' : KiCfg r_A,
        c_L'.time ≤ c_disp.time + 2 * advDispFuel (advQuerySitesAux 0 p₀).length + 2 →
        c_L'.queries = c_disp.queries → c_L'.touched = c_disp.touched → c_L'.data.mem = c_disp.data.mem →
        (∀ rg, rg ≠ regTmp1 → rg ≠ fR (embStage j hr₀ outLen) → c_L'.data.regs rg = c_disp.data.regs rg) →
        KiClosePhaseInv w j hr₀ phIdx T₀ df tailReserve maxTime rCaps₀ extraRegs CapExtra c_start
          (T₀ - (c₀.time + 1 + wordsFor w (c₀.data.regs len) + (packBits w outBits).length)) qRem
          (Function.update rCaps (srcCls q_src) (rCaps (srcCls q_src) - 1))
          (Function.update caps (srcCls q_src) (caps (srcCls q_src) - 1)) c_L') →
      CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final
        (Function.update caps (srcCls q_src) (caps (srcCls q_src) - 1))
        (KiSimOut specOut ansOut w p maxTime c_disp) (K_after a))
    (hDf : advDispFuel (advQuerySitesAux 0 p₀).length ≤ df) (hTailMin : 25 ≤ tailReserve) :
    CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps
      (KiSimOut specOut ansOut w p maxTime c_r1) (simSrc q_src >>= K_after) := by
  intro hQB
  let _ := hAPGe
  obtain ⟨_, _, _, _, hLe0, _, _, _, hPrPre, hMmPre, hTmPre⟩ := hPreInv
  have hw64 := G_geom.hw_lo; have hw0 : 0 < w := by pm_omega
  have hPow := G_geom.pow_eq; have hB4 := G_geom.bank_ge_four
  obtain ⟨_, hBankEnd⟩ := ki_stageBank_bounds (w := w) j
  rw [Nat.mul_succ] at hTmPre
  have hQB0 := isQueryBoundP_inr_step4 (spec := specAnsAt specOut ansOut) (fun cls => liftPred (clsP cls)) q_out
    (fun ans => K_after ⟨hCast ans.1, hShortCast ans.1 ans.2⟩) caps 0 hClsOut0
    (fun cls hne => by dsimp only [liftPred]; exact hClsOutNe cls hne) (fun cls => by
      have h0 := hQB cls; rw [hSimSrcEq, map_eq_bind_pure_comp, bind_assoc] at h0
      dsimp only [Function.comp_apply, pure_bind] at h0 ⊢; exact h0)
  have hLenBound : ∀ m : ℕ, wordsFor w m ≤ T₀ → Fits w (m + 1) := fun m hm => by
    have := ki_len_le_w_mul_wordsFor hw0 m; have := Nat.mul_le_mul_left w hm; unfold Fits; pm_omega
  have hFitQ1 : Fits w (c_r1.data.regs regALen + 1) := by rw [hAL_r1, hALQ]; exact hLenBound _ (by pm_omega)
  have hInBuf1 : wordsFor w (c_r1.data.regs regALen + 1) ≤ bankSz w := by
    rw [hAL_r1, hALQ, wordsFor_succ hw0]; have := wordsFor_ge hw0 (c₀.data.regs len); pm_omega
  obtain ⟨nextC, hSimCall, hNextSpec⟩ := kiRPrimCall_exec (spec_src := specSrc) (spec_out := specOut)
    (ansOut := ansOut) (maxTime := maxTime) (abortPC := abortPC) (prePC := prePC) (mode := mode)
    G_geom hNotU hCls0Pos hPShl hPPrep1 hPD1 hPShr hFwdDec hTag0 hCast hCastBits
    c_r1 hGR1 hpcR1 (by rw [hCapR1 0]; exact hQB0.1)
    (by rw [hAP_r1, hAL_r1]; pm_omega) (by rw [hAO_r1, hAOutQ]; split_ifs <;> pm_omega)
    hFitQ1 hInBuf1 hDec_r1 hUnpPrefix
    (fun a haOut => by
      obtain ⟨htA, _, hIcoO⟩ := hAns ⟨hCast a, hShortCast a haOut⟩; dsimp only at htA hIcoO
      set outBits := BitCodec.encode (⟨q_src, hCast a⟩ : Σ q', specSrc.Range q')
      rw [packBits_length hw0] at htA hIcoO
      have hFitB := hLenBound outBits.length (by pm_omega)
      have hWfB1 : wordsFor w (outBits.length + 1) ≤ bankSz w := by
        rw [wordsFor_succ hw0]; have := wordsFor_ge hw0 outBits.length; pm_omega
      have hOutEnd : c_r1.data.regs regAOut + wordsFor w outBits.length ≤ 12 * bankSz w := by
        rw [hAO_r1, hAOutQ]
        by_cases hZ : wordsFor w outBits.length = 0
        · split_ifs <;> pm_omega
        · have hIn0 := hIcoO (c₀.data.regs outR) (Finset.mem_Ico.2 ⟨le_refl _, by pm_omega⟩)
          have hLast := hIcoO (c₀.data.regs outR + wordsFor w outBits.length - 1) (Finset.mem_Ico.2 ⟨by pm_omega, by pm_omega⟩)
          simp only [hIn0, ↓reduceIte]; pm_omega
      exact ⟨hFitB, hWfB1, hOutEnd, by rw [hAL_r1, hALQ]; pm_omega⟩)
    (by rw [hAL_r1, hALQ]; pm_omega)
  rw [hSimCall, hSimSrcEq, map_eq_bind_pure_comp, bind_assoc]; simp only [Function.comp_apply, pure_bind]
  refine CoupPure.bind (CoupPure.refl _) fun ans ans' hEqA => ?_; subst hEqA
  obtain ⟨hGN, hpcN, hOLN, hCap0N, hFrN, hMemNIn, hMemNOut, hqN, htN⟩ := hNextSpec ans
  set outBits := BitCodec.encode (⟨q_src, hCast ans.1⟩ : Σ q', specSrc.Range q')
  have haSrc : ShortAnsAt specSrc ansSrc q_src (hCast ans.1) := hShortCast ans.1 ans.2
  obtain ⟨hAT, _, hAMem⟩ := hAns ⟨hCast ans.1, haSrc⟩; dsimp only at hAT hAMem
  have hPLen : (packBits w outBits).length = wordsFor w outBits.length := packBits_length hw0 _
  rw [hPLen] at hAT hAMem
  have hOutREnd : 0 < wordsFor w outBits.length →
      c₀.data.regs outR + wordsFor w outBits.length ≤ bankSz w ∧
      c_r1.data.regs regAOut = c₀.data.regs outR + stageBank w j := fun hPosW => by
    have hIn0 := hAMem (c₀.data.regs outR) (Finset.mem_Ico.2 ⟨le_refl _, by pm_omega⟩)
    have hLast := hAMem (c₀.data.regs outR + wordsFor w outBits.length - 1) (Finset.mem_Ico.2 ⟨by pm_omega, by pm_omega⟩)
    exact ⟨by pm_omega, by rw [hAO_r1, hAOutQ]; simp only [hIn0, ↓reduceIte]⟩
  have hPhN : (nextC ans).data.regs regKiSavePh = phIdx.val := (hFrN regKiSavePh (by akc_nm)).trans hPh_r1
  obtain ⟨c_d, hsD, hpcD, hDataD, hqD, hTcD, htD⟩ :=
    hPhaseRetExec (nextC ans) hpcN hGN.hZero hGN.hOne hPhN (by rw [hAL_r1, hALQ] at htN; pm_omega)
  dsimp only [KiSimOut]; rw [hsD]
  exact hResume ⟨hCast ans.1, haSrc⟩ c_d hpcD (by rw [hDataD]; exact hGN.hZero) (by rw [hDataD]; exact hOLN)
    (by rw [hDataD, hFrN regRetIdx (by akc_nm)]; exact hRet_r1)
    (fun i => by rw [hDataD, hFrN _ (by akc_nm)]; exact hRegsQ i)
    (fun u hu => by
      rw [hDataD]
      by_cases hIn : c₀.data.regs outR ≤ u ∧ u < c₀.data.regs outR + (packBits w outBits).length
      · have hAOutEq := (hOutREnd (by rw [hPLen] at hIn; pm_omega)).2
        have hjLt : u - c₀.data.regs outR < (packBits w outBits).length := by pm_omega
        rw [show stageBank w j + u = c_r1.data.regs regAOut + (u - c₀.data.regs outR) by pm_omega, hMemNIn _ hjLt]
        have hWIn := writeWords_in c₀.data.mem (c₀.data.regs outR) (packBits w outBits) (u - c₀.data.regs outR) hjLt
        rw [show c₀.data.regs outR + (u - c₀.data.regs outR) = u by pm_omega] at hWIn; exact hWIn.symm
      · have hOutA : stageBank w j + u < c_r1.data.regs regAOut ∨
            c_r1.data.regs regAOut + (packBits w outBits).length ≤ stageBank w j + u := by
          by_cases hZ : wordsFor w outBits.length = 0
          · rw [hPLen, hZ, Nat.add_zero]; pm_omega
          · have := (hOutREnd (Nat.pos_of_ne_zero hZ)).2; pm_omega
        rw [hMemNOut _ (Or.inl (by unfold hubBuf1Addr; pm_omega)) hOutA, hMemQ u hu,
          writeWords_out _ _ _ u (by dsimp only [outBits] at hIn ⊢; pm_omega)])
    (by rw [hAL_r1, hALQ] at htN; pm_omega)
    (fun c_L' htL' _ hTcL' hMemL' hFrL' => by
      have hFrD : ∀ rg : KiReg r_A, rg ≠ regTmp1 → rg ≠ fR (embStage j hr₀ outLen) →
          c_L'.data.regs rg = (nextC ans).data.regs rg := fun rg h1 h2 => by rw [hFrL' rg h1 h2, hDataD]
      have hCapL' : ∀ cls : Fin 4, c_L'.data.regs (capReg cls) = Function.update caps 0 (caps 0 - 1) cls := fun cls => by
        rw [hFrD (capReg cls) (by akc_ne) (by akc_ne)]
        fin_cases cls
        · simpa [Function.update_self, hCapR1 0] using hCap0N
        · exact (hFrN (capReg 1) (by akc_nm)).trans (hCapR1 1)
        · exact (hFrN (capReg 2) (by akc_nm)).trans (hCapR1 2)
        · exact (hFrN (capReg 3) (by akc_nm)).trans (hCapR1 3)
      have hGL' : GlobalStateInv w c_L' :=
        ⟨(hFrD regZero (by akc_ne) (by akc_ne)).trans hGN.hZero,
         (hFrD regOne (by akc_ne) (by akc_ne)).trans hGN.hOne,
         (hFrD regW (by akc_ne) (by akc_ne)).trans hGN.hW,
         fun a => by rw [hMemL', hDataD]; exact hGN.hMemFits a,
         fun a ha => by rw [hTcL', hTcD] at ha; exact hGN.hTouched a ha,
         fun cls => by rw [hFrD (capReg cls) (by akc_ne) (by akc_ne)]; exact hGN.hCapsFit cls⟩
      have hExtraL' : ∀ rg ∈ extraRegs, c_L'.data.regs rg = c_r1.data.regs rg := fun rg hrg => by
        obtain ⟨hNotL, hNeEmb⟩ := hExtraNotIn rg hrg
        have hNeT1 : rg ≠ regTmp1 := fun h => hNotL (by simp [h])
        rw [hFrD rg hNeT1 (hNeEmb outLen), hFrN rg hNotL]
      refine ⟨hGL',
        (hFrD regBank (by akc_ne) (by akc_ne)).trans ((hFrN _ (by akc_nm)).trans hBk_r1),
        (hFrD regKiSavePh (by akc_ne) (by akc_ne)).trans hPhN,
        by rw [hFrD regKiPrimRem (by akc_ne) (by akc_ne), hFrN _ (by akc_nm), hPR_r1, hSrcCls0, Function.update_self],
        by rw [hSrcCls0, Function.update_self]; pm_omega,
        by rw [hSrcCls0]; exact hCapExtraStep c_L' hExtraL', by pm_omega,
        fun cls => by rw [hSrcCls0]; exact hCapL' cls,
        fun rg hrg => by
          obtain ⟨_, _, hNePR, hNotEx, hNeCap, hNeEmb, hNotL⟩ := hrg
          have hNeT1 : rg ≠ regTmp1 := fun h => hNotL (by simp [h])
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNotL
          rw [hFrD rg hNeT1 (hNeEmb outLen),
            hFrN rg (by simp [hNotL, hNeCap 0]), hFrR1 rg hNePR hNotEx (by simp [hNotL])]
          exact hPrPre rg ⟨by tauto, by tauto, hNePR, hNotEx, hNeCap, hNeEmb, by simp [hNotL]⟩,
        fun a hOutB hOutH => by
          have hOutA : a < c_r1.data.regs regAOut ∨ c_r1.data.regs regAOut + (packBits w outBits).length ≤ a := by
            by_cases hZ : wordsFor w outBits.length = 0
            · rw [hPLen, hZ, Nat.add_zero]; pm_omega
            · obtain ⟨_, _⟩ := hOutREnd (Nat.pos_of_ne_zero hZ); rw [hPLen]; pm_omega
          rw [hMemL', hDataD, hMemNOut a hOutH hOutA, hMemR1]; exact hMmPre a hOutB hOutH,
        by rw [hAL_r1, hALQ] at htN; rw [hPLen]; pm_omega⟩) (by rw [hSrcCls0]; exact hQB0.2 ans)

/-- **Unified 3-Phase Relocated Execution Engine (`kiClosePhase_exec`)**: shared by both
1-stage `FlatKeyIndClose1Exec` and 2-stage `FlatKeyIndClose2`. -/
theorem kiClosePhase_exec {clsP : Fin 4 → ιOut → Bool}
    {r_A r₀ w slotWords maxTime : ℕ} {β : Type}
    (j : Fin 8) (G_geom : BankGeom w slotWords) (hr₀ : r₀ ≤ 256)
    (hNESrc : ShortAnsNonemptyAt specSrc ansSrc) {p : KiProg r_A}
    (rCallPC phaseRetPC abortPC pc0 pc1 pc2 : ℕ) (p0 p1 p2 : RAMProgram r₀)
    (phIdx : Fin 3) (p₀ : RAMProgram r₀) (basePC exitPC T₀ Q₀ Sp₀ df tailReserve : ℕ)
    (srcCls : specSrc.Domain → Fin 4)
    (simSrc : (q : (specAnsAt specSrc ansSrc).Domain) →
      KiOutComp specOut ansOut ((specAnsAt specSrc ansSrc).Range q))
    (extraRegs : List (KiReg r_A)) (CapExtra : (Fin 4 → ℕ) → KiCfg r_A → Prop)
    (post₀ : List Bool → RAMSnapshot r₀ → Prop)
    (Rel_final : Option (List Bool × KiCfg r_A) → β → Prop)
    (K_abort : KiOutComp specOut ansOut β)
    (K_cont : List Bool → RAMCfg r₀ → (Fin 4 → ℕ) → KiOutComp specOut ansOut β)
    (K_none : (Fin 4 → ℕ) → KiOutComp specOut ansOut β)
    (hPhMatch : (phIdx = 0 → basePC = pc0 ∧ p₀ = p0) ∧
      (phIdx = 1 → basePC = pc1 ∧ p₀ = p1) ∧ (phIdx = 2 → basePC = pc2 ∧ p₀ = p2))
    (hSitesLt : (advQuerySitesAux 0 p₀).length < 2 ^ w) (hWT0 : w * T₀ + 1 < 2 ^ w)
    (hTailMin : 25 ≤ tailReserve)
    (hPUnit : ProgAt p basePC (relocCallUnit2 (embStage j hr₀) regBank (stageBank w j) (bankSz w)
      basePC rCallPC exitPC abortPC p₀))
    (hPRetPh : ProgAt p phaseRetPC
      [.branch (.eq regKiSavePh regZero) (relocCallDispPC2 pc0 p0),
       .branch (.eq regKiSavePh regOne) (relocCallDispPC2 pc1 p1),
       .jump (relocCallDispPC2 pc2 p2)])
    (snap : RAMSnapshot r₀) (inBits : List Bool) (rCaps₀ caps₀ : Fin 4 → ℕ) (c_start : KiCfg r_A)
    (hFitsSnap : RAMDataFits w snap.data) (hInLenFit : Fits w inBits.length)
    (hInMem : 1 + (packBits w inBits).length ≤ bankSz w)
    (hPostMem : ∀ out snap', post₀ out snap' → ∀ a ∈ snap'.touched, a < bankSz w)
    (hHalts : RAMPhaseHaltsAt specSrc w RAMMacros.none p₀ T₀ Q₀ Sp₀ ansSrc post₀ snap inBits)
    (hGStart : GlobalStateInv w c_start) (hpcStart : c_start.pc = basePC)
    (hBankStart : c_start.data.regs regBank = stageBank w j)
    (hPhStart : c_start.data.regs regKiSavePh = phIdx.val)
    (hPRStart : c_start.data.regs regKiPrimRem = rCaps₀ 0)
    (hCapExtraStart : CapExtra rCaps₀ c_start)
    (hCapExtraStep : ∀ {rCaps c₁ c₂}, CapExtra rCaps c₁ →
      (∀ rg, rg ≠ regTmp1 → (∀ i : Fin r₀, rg ≠ fR (embStage j hr₀ i)) → c₂.data.regs rg = c₁.data.regs rg) →
      CapExtra rCaps c₂)
    (hCapExtraExit : ∀ {rCaps c₁ c₂}, CapExtra rCaps c₁ →
      (∀ rg, rg ∉ ([regAPtr, regALen] : List _) → c₂.data.regs rg = c₁.data.regs rg) →
      CapExtra rCaps c₂)
    (hCapsStart : ∀ cls : Fin 4, c_start.data.regs (capReg cls) = caps₀ cls)
    (hRegsStart : ∀ i : Fin r₀, c_start.data.regs (fR (embStage j hr₀ i)) = snap.data.regs i)
    (hMemStart : ∀ u < bankSz w, c_start.data.mem (stageBank w j + u) =
      (writeWords snap.data.mem 0 (inBits.length :: packBits w inBits)) u)
    (hTimeStart : c_start.time + 12 * T₀ + (85 + 2 * df) * Q₀ + tailReserve ≤ maxTime)
    (hOnQueryAbort : ∀ (qRem : ℕ) (rCaps caps : Fin 4 → ℕ) (c₀ : RAMCfg r₀) (c_q : KiCfg r_A)
      (ptr len outR outLen : Fin r₀) (k : ℕ) (_ : k < (advQuerySitesAux 0 p₀).length)
      (q_src : specSrc.Domain) (rem : List Bool),
      rCaps (srcCls q_src) = 0 → RAMDataFits w c₀.data →
      BitCodec.decode (α := specSrc.Domain)
        (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) = some (q_src, rem) →
      c_q.pc = rCallPC → c_q.data.regs regZero = 0 → c_q.data.regs regALen = c₀.data.regs len →
      stageBank w j ≤ c_q.data.regs regAPtr →
      c_q.data.regs regAPtr + wordsFor w (c_q.data.regs regALen) ≤ stageBank w j + bankSz w →
      unpackWords w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) =
        unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len) →
      (∃ c_pre, KiClosePhaseInv w j hr₀ phIdx T₀ df tailReserve maxTime rCaps₀ extraRegs CapExtra c_start
          (T₀ - c₀.time) (qRem + 1) rCaps caps c_pre ∧
        c_q.time ≤ c_pre.time + 11 ∧ c_q.queries = c_pre.queries ∧ c_q.touched = c_pre.touched ∧
        c_q.data.mem = c_pre.data.mem ∧
        ∀ rg, rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regTmp1] : List _) → c_q.data.regs rg = c_pre.data.regs rg) →
      CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps
        (KiSimOut specOut ansOut w p maxTime c_q) K_abort)
    (hOnQuery :
      (∀ c_r : KiCfg r_A, c_r.pc = phaseRetPC →
        c_r.data.regs regZero = 0 → c_r.data.regs regOne = 1 → c_r.data.regs regKiSavePh = phIdx.val →
        c_r.time + 3 ≤ maxTime →
        ∃ c_d : KiCfg r_A,
          ramExec (spec := specOut) w p maxTime c_r = ramExec (spec := specOut) w p maxTime c_d ∧
          c_d.pc = relocCallDispPC2 basePC p₀ ∧ c_d.data = c_r.data ∧ c_d.queries = c_r.queries ∧
          c_d.touched = c_r.touched ∧ c_d.time ≤ c_r.time + 3) →
      ∀ (qRem : ℕ) (rCaps caps : Fin 4 → ℕ) (c₀ : RAMCfg r₀) (c_q : KiCfg r_A)
        (ptr len outR outLen : Fin r₀) (k : ℕ) (_ : k < (advQuerySitesAux 0 p₀).length)
        (q_src : specSrc.Domain) (rem : List Bool)
        (K_after : (specAnsAt specSrc ansSrc).Range q_src → KiOutComp specOut ansOut β),
        0 < rCaps (srcCls q_src) → RAMDataFits w c₀.data →
        (advQuerySitesAux 0 p₀)[k] = (c₀.pc, ptr, len, outR, outLen) →
        p₀[c₀.pc]? = some (.query ptr len outR outLen) →
        c₀.time + 1 + wordsFor w (c₀.data.regs len) ≤ T₀ → c₀.queries + (qRem + 1) ≤ Q₀ →
        BitCodec.decode (α := specSrc.Domain)
          (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) = some (q_src, rem) →
        (∀ x ∈ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)), x < bankSz w) →
        (∀ a : (specAnsAt specSrc ansSrc).Range q_src,
          let outBits := BitCodec.encode (⟨q_src, a.1⟩ : Σ q', specSrc.Range q')
          c₀.time + 1 + wordsFor w (c₀.data.regs len) + (packBits w outBits).length ≤ T₀ ∧
          Fits w outBits.length ∧
          ∀ x ∈ Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + (packBits w outBits).length), x < bankSz w) →
        c_q.pc = rCallPC → c_q.data.regs regZero = 0 → c_q.data.regs regALen = c₀.data.regs len →
        stageBank w j ≤ c_q.data.regs regAPtr →
        c_q.data.regs regAPtr + wordsFor w (c_q.data.regs regALen) ≤ stageBank w j + bankSz w →
        unpackWords w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) =
          unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len) →
        c_q.data.regs regAOut = (if c₀.data.regs outR < bankSz w then c₀.data.regs outR + stageBank w j else stageBank w j) →
        c_q.data.regs regRetIdx = k →
        (∀ i : Fin r₀, c_q.data.regs (fR (embStage j hr₀ i)) = c₀.data.regs i) →
        (∀ u < bankSz w, c_q.data.mem (stageBank w j + u) = c₀.data.mem u) →
        (∃ c_pre, KiClosePhaseInv w j hr₀ phIdx T₀ df tailReserve maxTime rCaps₀ extraRegs CapExtra c_start
            (T₀ - c₀.time) (qRem + 1) rCaps caps c_pre ∧
          c_q.time ≤ c_pre.time + 11 ∧ c_q.queries = c_pre.queries ∧ c_q.touched = c_pre.touched ∧
          c_q.data.mem = c_pre.data.mem ∧
          ∀ rg, rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regTmp1] : List _) → c_q.data.regs rg = c_pre.data.regs rg) →
        (∀ (a : (specAnsAt specSrc ansSrc).Range q_src) (c_disp : KiCfg r_A),
          let outBits := BitCodec.encode (⟨q_src, a.1⟩ : Σ q', specSrc.Range q')
          c_disp.pc = relocCallDispPC2 basePC p₀ → c_disp.data.regs regZero = 0 →
          c_disp.data.regs regOutLen = outBits.length → c_disp.data.regs regRetIdx = k →
          (∀ i : Fin r₀, c_disp.data.regs (fR (embStage j hr₀ i)) = c₀.data.regs i) →
          (∀ u < bankSz w, c_disp.data.mem (stageBank w j + u) =
            writeWords c₀.data.mem (c₀.data.regs outR) (packBits w outBits) u) →
          c_disp.time + 2 * advDispFuel (advQuerySitesAux 0 p₀).length + 2 ≤ maxTime →
          (∀ c_L' : KiCfg r_A,
            c_L'.time ≤ c_disp.time + 2 * advDispFuel (advQuerySitesAux 0 p₀).length + 2 →
            c_L'.queries = c_disp.queries → c_L'.touched = c_disp.touched → c_L'.data.mem = c_disp.data.mem →
            (∀ rg, rg ≠ regTmp1 → rg ≠ fR (embStage j hr₀ outLen) → c_L'.data.regs rg = c_disp.data.regs rg) →
            KiClosePhaseInv w j hr₀ phIdx T₀ df tailReserve maxTime rCaps₀ extraRegs CapExtra c_start
              (T₀ - (c₀.time + 1 + wordsFor w (c₀.data.regs len) + (packBits w outBits).length)) qRem
              (Function.update rCaps (srcCls q_src) (rCaps (srcCls q_src) - 1))
              (Function.update caps (srcCls q_src) (caps (srcCls q_src) - 1)) c_L') →
          CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final
            (Function.update caps (srcCls q_src) (caps (srcCls q_src) - 1))
            (KiSimOut specOut ansOut w p maxTime c_disp) (K_after a)) →
        CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps
          (KiSimOut specOut ansOut w p maxTime c_q) (simSrc q_src >>= K_after))
    (hExit : ∀ (outBits : List Bool) (c₀' : RAMCfg r₀) (rCaps' caps' : Fin 4 → ℕ) (c_ex : KiCfg r_A),
      post₀ outBits ⟨c₀'.data, c₀'.touched⟩ → c₀'.time ≤ T₀ → c₀'.queries ≤ Q₀ →
      (∀ a ∈ c₀'.touched, a < bankSz w) → RAMDataFits w c₀'.data → Fits w outBits.length →
      GlobalStateInv w c_ex → c_ex.pc = exitPC →
      c_ex.data.regs regBank = stageBank w j → c_ex.data.regs regKiPrimRem = rCaps' 0 →
      rCaps' 0 ≤ rCaps₀ 0 → CapExtra rCaps' c_ex →
      (∀ cls : Fin 4, c_ex.data.regs (capReg cls) = caps' cls) →
      c_ex.data.regs regALen = outBits.length → stageBank w j ≤ c_ex.data.regs regAPtr →
      c_ex.data.regs regAPtr + wordsFor w outBits.length ≤ stageBank w j + bankSz w →
      unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) outBits.length = outBits →
      (∀ i : Fin r₀, c_ex.data.regs (fR (embStage j hr₀ i)) = c₀'.data.regs i) →
      (∀ u < bankSz w, c_ex.data.mem (stageBank w j + u) = c₀'.data.mem u) →
      (∀ rg, KiClosePresReg j hr₀ extraRegs rg → c_ex.data.regs rg = c_start.data.regs rg) →
      (∀ addr, (addr < stageBank w j ∨ stageBank w j + bankSz w ≤ addr) →
        (addr < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ addr) →
        c_ex.data.mem addr = c_start.data.mem addr) →
      c_ex.time + 12 * (T₀ - c₀'.time) + 12 * (1 + wordsFor w outBits.length) + tailReserve ≤ maxTime + 6 →
      CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps'
        (KiSimOut specOut ansOut w p maxTime c_ex) (K_cont outBits c₀' rCaps')) :
    CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps₀
      (KiSimOut specOut ansOut w p maxTime c_start)
      (evalPhaseAbort srcCls simSrc K_abort
        (fun res rCaps' => match res with | none => K_none rCaps' | some (out, c') => K_cont out c' rCaps')
        (simulateQ (restrictAnsAt (spec := specSrc) ansSrc)
          (ramRunPhase (spec := specSrc) w RAMMacros.none p₀ T₀ snap inBits))
        rCaps₀) := by
  have hw64 := G_geom.hw_lo; have hw0 : 0 < w := by pm_omega
  have hPow := G_geom.pow_eq; have hB4 := G_geom.bank_ge_four
  obtain ⟨_, hBankEnd⟩ := ki_stageBank_bounds (w := w) j
  let c₀Init : RAMCfg r₀ :=
    ⟨0, ⟨snap.data.regs, writeWords snap.data.mem 0 (inBits.length :: packBits w inBits)⟩,
      0, 0, snap.touched ∪ Finset.range ((packBits w inBits).length + 1)⟩
  have hLoad₀ : ramLoad w snap inBits = some c₀Init := by
    unfold ramLoad; dsimp only; simp [hInLenFit, show Fits w ((packBits w inBits).length + 1) by unfold Fits; pm_omega, c₀Init]
  have hRunEq : ramRunPhase (spec := specSrc) w RAMMacros.none p₀ T₀ snap inBits = ramExec (spec := specSrc) w p₀ T₀ c₀Init := by
    rw [ramRunPhase_eq_ramExec, hLoad₀]
  rw [hRunEq]
  have hH0 : ramRunHaltsAt specSrc w p₀ T₀ Q₀ Sp₀ ansSrc (fun s => ∀ x ∈ s, x < bankSz w) post₀ T₀ c₀Init :=
    (np_ramRunHaltsAt_iff specSrc w p₀ T₀ Q₀ Sp₀ ansSrc (fun s => ∀ x ∈ s, x < bankSz w) post₀ T₀ c₀Init).1
      (ramRunHaltsAt_of_supportAnsAt specSrc (memOK := fun s => ∀ x ∈ s, x < bankSz w)
        hNESrc (fun hSub h a ha => h a (hSub ha)) fun o ho => by
        have ho' : o ∈ supportAnsAt (spec := specSrc) ansSrc (ramRunPhase (spec := specSrc) w RAMMacros.none p₀ T₀ snap inBits) := by
          rw [hRunEq]; rwa [ramRunWithin_eq_ramExec w p₀ T₀ T₀ c₀Init (by dsimp [c₀Init]; pm_omega)] at ho
        obtain ⟨out, c', rfl, ht, hq, hCard, hp⟩ := hHalts o ho'
        exact ⟨out, c', rfl, ht, hq, hCard, hp, hPostMem out ⟨c'.data, c'.touched⟩ hp⟩)
  have hPhaseRetExec : ∀ c_r : KiCfg r_A, c_r.pc = phaseRetPC →
      c_r.data.regs regZero = 0 → c_r.data.regs regOne = 1 → c_r.data.regs regKiSavePh = phIdx.val →
      c_r.time + 3 ≤ maxTime →
      ∃ c_d : KiCfg r_A,
        ramExec (spec := specOut) w p maxTime c_r = ramExec (spec := specOut) w p maxTime c_d ∧
        c_d.pc = relocCallDispPC2 basePC p₀ ∧ c_d.data = c_r.data ∧ c_d.queries = c_r.queries ∧
        c_d.touched = c_r.touched ∧ c_d.time ≤ c_r.time + 3 := fun c_r hpcR hZR hOR hPhR hTR => by
    obtain ⟨c_d, hsD, hpcD, hd, hq, htc, ht⟩ :=
      ki_phaseRet_exec (spec := specOut) (maxTime := maxTime) phIdx hPRetPh c_r hpcR hZR hOR hPhR hTR
    refine ⟨c_d, hsD, ?_, hd, hq, htc, ht⟩
    fin_cases phIdx
    · obtain ⟨rfl, rfl⟩ := hPhMatch.1 rfl; exact hpcD
    · obtain ⟨rfl, rfl⟩ := hPhMatch.2.1 rfl; exact hpcD
    · obtain ⟨rfl, rfl⟩ := hPhMatch.2.2 rfl; exact hpcD
  have hInvStep : ∀ {tRem₁ tRem₂ qRem : ℕ} {rCaps caps : Fin 4 → ℕ} {c₁ c₂ : KiCfg r_A},
      KiClosePhaseInv w j hr₀ phIdx T₀ df tailReserve maxTime rCaps₀ extraRegs CapExtra c_start tRem₁ qRem rCaps caps c₁ →
      tRem₂ + 1 ≤ tRem₁ → c₂.time ≤ c₁.time + 2 → c₂.queries = c₁.queries →
      c₂.touched ⊆ c₁.touched ∪ Finset.Ico (stageBank w j) (stageBank w j + bankSz w) →
      (∀ rg, rg ≠ regTmp1 → (∀ i : Fin r₀, rg ≠ fR (embStage j hr₀ i)) → c₂.data.regs rg = c₁.data.regs rg) →
      (∀ addr, (addr < stageBank w j ∨ stageBank w j + bankSz w ≤ addr) → c₂.data.mem addr = c₁.data.mem addr) →
      (∀ addr, stageBank w j ≤ addr → addr < stageBank w j + bankSz w → c₂.data.mem addr < 2 ^ w) →
      KiClosePhaseInv w j hr₀ phIdx T₀ df tailReserve maxTime rCaps₀ extraRegs CapExtra c_start tRem₂ qRem rCaps caps c₂ := by
    intro tRem₁ tRem₂ qRem rCaps caps c₁ c₂
      ⟨hG1, hBk1, hPh1, hP1, hLe0, hCE1, hTLe1, hCp1, hPr1, hMm1, hTm1⟩ htD htC _ hTcC hRegC hMemC hMemIn
    have hG2 : GlobalStateInv w c₂ :=
      ⟨(hRegC regZero (by akc_ne) (fun i => by akc_ne)).trans hG1.hZero,
       (hRegC regOne (by akc_ne) (fun i => by akc_ne)).trans hG1.hOne,
       (hRegC regW (by akc_ne) (fun i => by akc_ne)).trans hG1.hW,
       fun a => by by_cases hIn : stageBank w j ≤ a ∧ a < stageBank w j + bankSz w; exact hMemIn a hIn.1 hIn.2; rw [hMemC a (by pm_omega)]; exact hG1.hMemFits a,
       fun a ha => by have ha' := hTcC ha; simp only [Finset.mem_union, Finset.mem_Ico] at ha'; rcases ha' with ha1 | ⟨_, _⟩; exact hG1.hTouched a ha1; pm_omega,
       fun cls => by rw [hRegC (capReg cls) (by akc_ne) (fun i => by akc_ne)]; exact hG1.hCapsFit cls⟩
    refine ⟨hG2,
      (hRegC regBank (by akc_ne) (fun i => by akc_ne)).trans hBk1,
      (hRegC regKiSavePh (by akc_ne) (fun i => by akc_ne)).trans hPh1,
      (hRegC regKiPrimRem (by akc_ne) (fun i => by akc_ne)).trans hP1,
      hLe0, hCapExtraStep hCE1 hRegC, by pm_omega,
      fun cls => (hRegC (capReg cls) (by akc_ne) (fun i => by akc_ne)).trans (hCp1 cls),
      fun rg hrg => (hRegC rg (fun h => hrg.2.2.2.2.2.2 (by simp [h])) hrg.2.2.2.2.2.1).trans (hPr1 rg hrg),
      fun a hOutB hOutH => (hMemC a hOutB).trans (hMm1 a hOutB hOutH), by pm_omega⟩
  let K_done : Option (List Bool × RAMCfg r₀) → (Fin 4 → ℕ) → KiOutComp specOut ansOut β :=
    fun o₀ rc => match o₀ with | some (out₀, c₀_end) => K_cont out₀ c₀_end rc | none => K_none rc
  let InvExt := KiClosePhaseInv w j hr₀ phIdx T₀ df tailReserve maxTime rCaps₀ extraRegs CapExtra c_start
  let Inv : ℕ → RAMCfg r₀ → (Fin 4 → ℕ) → (Fin 4 → ℕ) → KiCfg r_A → Prop :=
    fun _ c₀' rc cp c => c₀'.time ≤ T₀ ∧ c₀'.queries ≤ Q₀ ∧ InvExt (T₀ - c₀'.time) (Q₀ - c₀'.queries) rc cp c
  let RHS : RAMCfg r₀ → (Fin 4 → ℕ) → KiOutComp specOut ansOut β :=
    fun c₀' rc => evalPhaseAbort srcCls simSrc K_abort K_done
      (simulateQ (restrictAnsAt (spec := specSrc) ansSrc) (ramExec (spec := specSrc) w p₀ T₀ c₀')) rc
  have hExecEq : CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps₀
      (KiSimOut specOut ansOut w p maxTime c_start) (RHS c₀Init rCaps₀) := by
    have hInitLe : c₀Init.time ≤ T₀ ∧ c₀Init.queries ≤ Q₀ := by
      cases T₀ with | zero => exact False.elim hH0 | succ _ => exact ⟨hH0.1, hH0.2.1⟩
    refine relocCallUnit2_exec_gen (spec_src := specSrc) (spec_out := specOut) (ansSrc := ansSrc)
      (ansOut := ansOut) (clsP := clsP) (st := rCaps₀) (fuel := T₀) (embStage j hr₀)
      (fun _ _ h => embStage_injective j hr₀ h) regBank (stageBank w j) (bankSz w)
      basePC rCallPC exitPC abortPC p₀ Inv RHS Rel_final (by pm_omega) (by pm_omega)
      (by unfold Fits; pm_omega) (by unfold Fits; pm_omega) hSitesLt hPUnit
      (fun h => h.2.2.2.1) (fun h => by have := h.2.2.2.2.2.2.2.2.2.2.2; pm_omega)
      ?_ ?_ ?_ ?_ (ramDataFits_ramLoad hFitsSnap hLoad₀) hH0
      (by dsimp [c₀Init]; rw [hpcStart, callOff2_zero, Nat.add_zero])
      hGStart.hZero hRegsStart hMemStart
      ⟨hInitLe.1, hInitLe.2, ⟨hGStart, hBankStart, hPhStart, hPRStart,
        le_refl _, hCapExtraStart, le_refl _, hCapsStart, fun _ _ => rfl, fun _ _ _ => rfl, hTimeStart⟩⟩
    · intro _ c₀_d c₀' rc cp c₁ c₂ _ hF' hSW _ hcTLt ht' hq' ⟨_, _, hI1⟩ htL hqL htcL hFrR hMemO hMem'
      have hEx : ramExec (spec := specSrc) w p₀ T₀ c₀_d = ramExec (spec := specSrc) w p₀ T₀ c₀' := by
        rw [ramExec_step w p₀ T₀ c₀_d hcTLt, hSW, pure_bind]
      refine ⟨by dsimp [RHS]; rw [hEx], by pm_omega, by pm_omega, ?_⟩
      rw [hq']
      exact hInvStep hI1 (by pm_omega) htL hqL htcL hFrR hMemO fun addr h1 h2 => by
        rw [show addr = stageBank w j + (addr - stageBank w j) by pm_omega, hMem' _ (by pm_omega)]; exact hF'.2 _
    · intro _ c₀_r rc cp c₁ d s c₀_next c₁_next _ _ hPre0 hSW hTQv hFitsv _ hBrL ⟨_, _, hI1⟩
      have hEx : ramExec (spec := specSrc) w p₀ T₀ c₀_r =
          ((OracleSpec.query (spec := unifSpec + specSrc) (.inl (c₀_r.data.regs s)) :
            OracleComp (unifSpec + specSrc) (Fin (c₀_r.data.regs s + 1))) >>= fun v =>
            ramExec (spec := specSrc) w p₀ T₀ (c₀_next v)) := by
        rw [ramExec_step w p₀ T₀ c₀_r (by pm_omega), hSW, bind_assoc]; simp only [pure_bind]
      refine ⟨by dsimp [RHS]; rw [hEx, simulateQ_bind, simulateQ_spec_query]; rfl, fun v => ?_⟩
      obtain ⟨htv, hqv, htcv, hmemv, hFrv, hMemBv⟩ := hBrL v
      obtain ⟨ht0v, hq0v, _⟩ := hTQv v
      refine ⟨by pm_omega, by pm_omega, ?_⟩; rw [hq0v]
      exact hInvStep hI1 (by pm_omega) (by pm_omega) hqv (by rw [htcv]; exact Finset.subset_union_left)
        (fun rg _ hNE => hFrv rg hNE) (fun _ _ => by rw [hmemv])
        (fun addr h1 h2 => by
          rw [show addr = stageBank w j + (addr - stageBank w j) by pm_omega, hMemBv _ (by pm_omega)]
          exact (hFitsv v).2 _)
    · intro _ c₀_q rc cp c₁ c_q ptr len outR outLen k q_src rem c₀_next hFitsQ ⟨_, _, hI1⟩ hk hSiteQ hp₀Q
        hPreQ hPreT _ hIcoIn hDecQ hAnsQ hSimQ hpcQ hZQ hALQ hAPLo hAPHi hUnpQ hAOQ hRIQ hRegsQ hMemBQ
        htQ hqQ htcQ hmemQ hFrQ hCont
      let qRem := Q₀ - c₀_q.queries - 1
      have hQSub : Q₀ - c₀_q.queries = qRem + 1 := by pm_omega
      rw [hQSub] at hI1; dsimp [RHS]; rw [hSimQ]
      change CoupPureQB4 _ _ _ _ (if rc (srcCls q_src) = 0 then K_abort else simSrc q_src >>= fun ans =>
        RHS (c₀_next ans.1) (Function.update rc (srcCls q_src) (rc (srcCls q_src) - 1)))
      split_ifs with hCap0
      · exact hOnQueryAbort qRem rc cp c₀_q c_q ptr len outR outLen k hk q_src rem hCap0 hFitsQ hDecQ
          hpcQ hZQ hALQ hAPLo hAPHi hUnpQ ⟨c₁, hI1, htQ, hqQ, htcQ, hmemQ, hFrQ⟩
      · refine hOnQuery hPhaseRetExec qRem rc cp c₀_q c_q ptr len outR outLen k hk q_src rem _
          (Nat.pos_of_ne_zero hCap0) hFitsQ hSiteQ hp₀Q hPreT (by pm_omega) hDecQ hIcoIn
          (fun ans => by obtain ⟨hFB, _, hTA, hIco, _⟩ := hAnsQ ans.1 ans.2; exact ⟨hTA, hFB, hIco⟩)
          hpcQ hZQ hALQ hAPLo hAPHi hUnpQ hAOQ hRIQ hRegsQ hMemBQ ⟨c₁, hI1, htQ, hqQ, htcQ, hmemQ, hFrQ⟩
          fun ans c_d hpcD hZD hOLD hRID hRegsD hMemD hTmD hInvD => ?_
        exact hCont ans (Function.update rc (srcCls q_src) (rc (srcCls q_src) - 1))
          (Function.update cp (srcCls q_src) (cp (srcCls q_src) - 1)) c_d
          hpcD hZD hOLD hRID hRegsD hMemD hTmD fun c_L' htL' hqL' htcL' hmemL' hFrL' => by
            obtain ⟨_, _, hTA, _⟩ := hAnsQ ans.1 ans.2
            refine ⟨by dsimp [c₀_next, ramQueryNextCfg]; exact hTA,
              by dsimp [c₀_next, ramQueryNextCfg]; pm_omega, ?_⟩
            have hQE : Q₀ - (c₀_next ans.1).queries = qRem := by dsimp [c₀_next, ramQueryNextCfg, qRem]; pm_omega
            rw [hQE]; exact hInvD c_L' htL' hqL' htcL' hmemL' hFrL'
    · intro _ c₀_h rc cp c₁ c_ex ptr len outBits c₀' hFitsH ⟨_, _, hI1⟩ hp₀H hSW hcT' hcTLe hcQ' hcData hPost
        hpcEx hZEx hALEx hAPLo hAPHi hUnpEx hRegsEx hMemBEx htEx hqEx htcEx hmemEx hFrEx
      have hSimH : ramExec (spec := specSrc) w p₀ T₀ c₀_h = pure (some (outBits, c₀')) := by
        rw [ramExec_step w p₀ T₀ c₀_h (by pm_omega), hSW]; simp
      dsimp [RHS]; rw [hSimH, simulateQ_pure, evalPhaseAbort_pure]; dsimp [K_done]
      have hOutLenEq : outBits.length = c₀_h.data.regs len := by
        unfold ramStepWithin ramStep at hSW; rw [hp₀H] at hSW; dsimp only at hSW
        split_ifs at hSW <;> simp at hSW
        split_ifs at hSW <;> simp at hSW
        rw [← hSW.1]; exact unpackWords_length hw0 _ _ _
      obtain ⟨hGPre, hBkPre, _, hPPre, hLe0, hCEPre, hTLePre, hCpPre, hPrPre, hMmPre, hTmPre⟩ := hI1
      have hGEx := mkGInv_frame_caps hGPre hFrEx (by akc_nm) (by akc_nm) (by akc_nm) (fun cls => by akc_nm)
        (fun a => by rw [hmemEx]; exact hGPre.hMemFits a)
        (fun a ha => by rw [htcEx] at ha; exact hGPre.hTouched a ha)
      have hFitOut : Fits w outBits.length := by
        have := ki_len_le_w_mul_wordsFor hw0 outBits.length
        have := Nat.mul_le_mul_left w (show wordsFor w outBits.length ≤ T₀ by rw [hOutLenEq]; pm_omega)
        unfold Fits; pm_omega
      exact hExit outBits c₀' rc cp c_ex hPost hcTLe (by pm_omega)
        (hPostMem outBits ⟨c₀'.data, c₀'.touched⟩ hPost) (hcData ▸ hFitsH) hFitOut hGEx hpcEx
        ((hFrEx regBank (by akc_nm)).trans hBkPre)
        ((hFrEx regKiPrimRem (by akc_nm)).trans hPPre)
        hLe0 (hCapExtraExit hCEPre hFrEx)
        (fun cls => (hFrEx (capReg cls) (by akc_nm)).trans (hCpPre cls))
        hALEx hAPLo (by rw [← hALEx]; exact hAPHi) (by rw [← hALEx]; exact hUnpEx) hRegsEx hMemBEx
        (fun rg hrg => (hFrEx rg (by
          have hL := hrg.2.2.2.2.2.2; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hL ⊢
          exact ⟨hL.1, hL.2.1⟩)).trans (hPrPre rg hrg))
        (fun a hOutB hOutH => (congrFun hmemEx a).trans (hMmPre a hOutB hOutH))
        (by rw [hcT', hOutLenEq]; pm_omega)
  convert hExecEq using 2; funext o r; cases o <;> rfl

end UnifiedPhaseEngine

end Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkKiClose
