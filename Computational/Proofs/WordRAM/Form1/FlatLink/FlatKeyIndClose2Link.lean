/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCore -- proof-setup: allow-public-import KiInnerSub, kiPrimEnv_shcr appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight -- proof-setup: allow-public-import relocTransducer2BitsTight appears in public description bounds
public import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly -- proof-setup: allow-public-import RAMRed2ForAbstract, KeyIndAdvOK appear in public theorem signatures
import Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimRouting
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkKiClose
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndClose2
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndClose2Exec
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.BankedChainStep
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink1
import Computational.Proofs.WordRAM.Link.TransducerLink2
meta import Lean

/-!
# Flat Multi-Stage 2-Stage `KemShCr` KeyInd Closer Assembly (`FlatKeyIndClose2Link`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Combines `FlatKeyIndClose2` and `FlatKeyIndClose2Exec` into `flatLink_kemShCr_mprim`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndClose2Link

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
open _root_.MainSecurity (AllQueriesFit BitCodec Fits RAMCfg RAMData RAMKindBudget2 RAMMacros
  RAMProgram RAMSnapshot RAMTransducerMid RAMTwoStageTotalTime ShortAnsAt TargetRAMWithin2
  TwoStageRAMTransducer TwoStageWireSpec ansBudgetSum decodeOrDefault eqOnAnsAt evalRAMPhase
  natFieldBits nativeGameCodec packBits ramKindIO ramLoad ramProgramBits ramRunPhase restrictAnsAt
  specAnsAt stepFuel supportAnsAt unpackWords wordsFor)
open _root_.SignalPqxdh (BoundedAdv Bytes CryptoWellFormedPrimitivesδ KemShCr KemShCrAdv
  KeyIndAdversary PrimBaseSpec QueryBudget Setup keyIndSpec primSpec)
open _root_.SignalPqxdh.Security (keyIndKindCounts keyIndQueryKind)
open _root_.SignalPqxdh.Security.RAM (keyIndGame pqxdhRAMTime pqxdhRAMTimeSplit shcrAdvOf shcrWire)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded primAnsBudget ramWireMin)
open _root_.SessionPrim (sessPrimSpec)
open _root_.CryptoVerification.E2E.Abstract (KemShCrMPrimRAMWithin MPrimGA ModelPrimBundle
  mprimAnsBudget routeMPrimToPrimBase simMPrimAdv)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded KeyIndAdvOK
  RAMPhaseHaltsAt RAMRed2ForAbstract RAMStage1ChainHaltsByKind RAMStage1LoopHaltsByKind
  RAMStage2DoneHaltsByKind RAMStage2PausedHaltsByKind RAMStage2PostLoopHaltsByKind ShcrIn₁Honest
  ShcrIn₂Honest isQueryBoundP_add_of_or isQueryBoundP_mono_pred keyIndBoundedAdv_advGameBounded
  keyIndNIO)
open Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimRouting (MPrimAnsHonest
  coupPure_simulateQ isQueryBoundP_routeMPrimToPrimBase_prim_of kemShCr_adv_le_of_mprimStage12
  mprimStage1 mprimStage2 mprim_shortAns_nonempty simulateQ_restrictAnsToHonest_restrictAnsAt)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (isQueryBoundP_mono_nat liftPred ramExec
  ramRunPhase_eq_ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (RAMDataFits ShortAnsNonemptyAt capReg
  clsPredTwoSum exec_const exec_jump fA fR linkRegs modeSpec_twoSum packBits_length queryDispatchLen
  ramDataFits_empty regALen regAOut regAPtr regBank regCur regOne regOutLen regOutPtr regPaused
  regRetIdx regSrcB regStage regTmp1 regTmp2 regTmp3 regW regZero sysReg sysReg_ne_fR
  unpackWords_congr unpackWords_zero wordsFor_ge wordsFor_mono wordsFor_succ)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (restrictHonest)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (CoupPure advDispFuel advQuerySitesAux)
open Computational.Proofs.WordRAM.Link.TransducerCompose (shortAnsAt_sum_inl_iff
  shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom GlobalStateInv InitBelow
  IsSavedMemAbove bankSz embStage hubBuf1Addr hubBuf2Addr immCapC rChain sBit slotBase stageBank)
open Computational.Proofs.WordRAM.Link.BankedChainStep (IsSavedBelow IsSavedMemBelow
  isSavedMemBelow_not_hub isSavedMemBelow_not_stageBank)
open Computational.Proofs.WordRAM.Link.BankedChainStages (stageUnitLen2 stepFuel_le_tStep)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep (capReg_val reg_ne_of_val
  reg_not_mem_of_val)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkKiClose (KiCloseParentCore
  KiClosePresReg coupPure_trans isQueryBoundP_map_of isSavedBelow_ne_sys
  isSavedBelow_not_mem_of_vals kiClose_boot1_exec kiClose_checkLenJump_exec kiClose_cntPos_of_rem
  kiClose_doneExit_exec kiClose_fR_of_pres kiClose_fuel0_exec kiClose_haltRegAPtr_exec
  kiClose_handlePrefix_exec kiClose_honest_eq_of_coup_some kiClose_hubCtx_mk
  kiClose_isSavedBelow_not_handlePref kiClose_isSavedMemBelow_lt_inSlot
  kiClose_loadBoolAndSetPh2_exec kiClose_potDrop kiClose_saved_of_pres kiClose_stageMem_write
  kiClose_stageMem_writeAt mkLoad_of_le_ramWireMin pqPrimAnsBudget_eq_primAnsBudget
  progAt_handleEntry ramExec_time_le_maxTime ramPhaseHaltsStepAt_of_coup_noQ stepFuel_le_perKind2
  update_sub1_le)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocTransducer2BitsTight)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCore (CoupPureQB4 KiCfg KiInnerSub
  KiOutComp KiProg KiReg KiSavedAbove KiSimOut kiFold kiPrimEnv_shcr)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCloseCommon (evalPhaseAbort
  kiAbortCode_exec kiAbortSlot kiBank0BakSlot kiInSlot kiReg_kiSavedAbove ki_fits_of_lt_64
  ki_nodup_of_val_map ki_stageBank_bounds mkGInv_frame_caps regKiFuel regKiMode regKiPrimRem
  regKiRem0 regKiRem1 regKiSaveOut regKiSavePh shortAnsAt_keyInd_of_enc)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndClose2 (Ki2LoopState Ki2MidAbort
  Ki2MidEqAt Ki2MidHonest KiClose2Layout1 KiClose2Layout2 isQueryBoundP_mprimStage1Abort
  isQueryBoundP_mprimStage2Abort ki2Boot1Pairs ki2ChDoneAbort ki2FinishAbort ki2PostStepAbort
  ki2PreStepAbort ki2SimSrc ki2SrcCls kiClose2Prog1 kiClose2Prog12_ramProgramBits_le
  kiClose2Prog1_queryBound kiClose2Prog1_segments kiClose2Prog2 kiClose2Prog2_queryBound
  kiClose2Prog2_segments mprimStage1Abort mprimStage1Abort_coup_eqOnAnsAt
  mprimStage1Abort_honest_coup mprimStage2Abort mprimStage2Abort_congr_mid
  mprimStage2Abort_honest_eq restrictAnsToHonestMPrim)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndClose2Exec (ki2Boot2_exec
  ki2LoadFin_exec ki2Phase_exec ki2PreExit_exec)

/-! ## §1. Support Tracking for `mprimStage1Abort` -/

section SupportHelpers

private abbrev Ki2Out (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (β : Type) :=
  KiOutComp (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) β

private abbrev ki2ResSub (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (S : Setup) (n : ℕ) :=
  restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
    (ansBudgetSum (W₁ := MPrimGA ℓ Pt) (W₂ := keyIndSpec S) (mprimAnsBudget ℓ) (fun _ => n))

private def RCapsOK (qPrimR : ℕ) (rCaps : Fin 4 → ℕ) : Prop :=
  rCaps 0 ≤ qPrimR ∧ rCaps 1 = 0 ∧ rCaps 2 = 0 ∧ rCaps 3 = 0

private theorem evalPhaseAbort_ki2_support {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {α β : Type} {qPrimR : ℕ}
    (simSrc : (q : (specAnsAt primSpec primAnsBudget).Domain) →
      Ki2Out ℓ Pt ((specAnsAt primSpec primAnsBudget).Range q))
    (K_ab : Ki2Out ℓ Pt β) (K_res : α → (Fin 4 → ℕ) → Ki2Out ℓ Pt β)
    (m : OracleComp (unifSpec + specAnsAt primSpec primAnsBudget) α) :
    ∀ (rCaps₀ : Fin 4 → ℕ), RCapsOK qPrimR rCaps₀ →
      ∀ o ∈ support (evalPhaseAbort ki2SrcCls simSrc K_ab K_res m rCaps₀),
        o ∈ support K_ab ∨ ∃ res rCaps', RCapsOK qPrimR rCaps' ∧ o ∈ support (K_res res rCaps') := by
  induction m using OracleComp.inductionOn with
  | pure a => intro rCaps₀ hOK o ho; exact Or.inr ⟨a, rCaps₀, hOK, ho⟩
  | query_bind t mx ih =>
      intro rCaps₀ hOK o ho; rcases t with u | q
      · dsimp only [evalPhaseAbort, OracleComp.construct_query_bind] at ho
        obtain ⟨v, _, hv⟩ := (mem_support_bind_iff ..).1 ho; exact ih v rCaps₀ hOK o hv
      · dsimp only [evalPhaseAbort, OracleComp.construct_query_bind, ki2SrcCls] at ho
        split_ifs at ho with hz
        · exact Or.inl ho
        · obtain ⟨a, _, ha⟩ := (mem_support_bind_iff ..).1 ho
          exact ih a (Function.update rCaps₀ 0 (rCaps₀ 0 - 1))
            ⟨by rw [Function.update_self]; exact Nat.le_trans (Nat.sub_le _ 1) hOK.1,
             by rw [Function.update_of_ne (by decide)]; exact hOK.2.1,
             by rw [Function.update_of_ne (by decide)]; exact hOK.2.2.1,
             by rw [Function.update_of_ne (by decide)]; exact hOK.2.2.2⟩ o ha

private theorem mprimStage1Abort_support_props {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}
    (R : TwoStageRAMTransducer) (w n qFuel₁ cExec qPrimR : ℕ) (counts : Fin 2 → ℕ)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool) (x₁ : Bytes × Bytes)
    (hSubQB : IsQueryBoundP (simulateQ (ki2ResSub ℓ Pt S n) oa)
      (fun q => q matches .inr (.inl _)) cExec) :
    ∀ o ∈ support (mprimStage1Abort ℓ Pt R w n qFuel₁ counts ![qPrimR, 0, 0, 0] oa x₁),
      match o.2 with
      | .aborted => True
      | .done _ _ rCaps _ => RCapsOK qPrimR rCaps
      | .paused kq cont _ rCaps _ =>
          RCapsOK qPrimR rCaps ∧
          ∀ a : { a : (keyIndSpec S).Range kq // ShortAnsAt (keyIndSpec S) (fun _ => n) kq a },
            IsQueryBoundP (simulateQ (ki2ResSub ℓ Pt S n) (cont a.1))
              (fun q => q matches .inr (.inl _)) cExec := by
  let PropMid (o : Option Bytes × Ki2MidAbort ℓ Pt S R.r) : Prop :=
    match o.2 with
    | .aborted => True
    | .done _ _ rCaps _ => RCapsOK qPrimR rCaps
    | .paused kq cont _ rCaps _ =>
        RCapsOK qPrimR rCaps ∧
        ∀ a : { a : (keyIndSpec S).Range kq // ShortAnsAt (keyIndSpec S) (fun _ => n) kq a },
          IsQueryBoundP (simulateQ (ki2ResSub ℓ Pt S n) (cont a.1))
            (fun q => q matches .inr (.inl _)) cExec
  have hAbPure : ∀ o, o ∈ support (pure (none, (Ki2MidAbort.aborted : Ki2MidAbort ℓ Pt S R.r)) :
      Ki2Out ℓ Pt _) → PropMid o := fun o ho => by
    simp only [support_pure, Set.mem_singleton_iff] at ho; subst ho; trivial
  have hCD : ∀ (b : Bool) (st : Ki2LoopState R.r), RCapsOK qPrimR st.2.2.1 →
      ∀ o ∈ support (ki2ChDoneAbort ℓ Pt R w (S := S) b st), PropMid o := fun b ⟨fl, rem, rCaps, snap⟩ hOK o ho => by
    dsimp only [ki2ChDoneAbort] at ho
    rcases evalPhaseAbort_ki2_support _ _ _ _ rCaps hOK o ho with hAb | ⟨res, rCaps', hOK', hRes⟩
    · exact hAbPure o hAb
    · rcases res with _ | ⟨_, _⟩
      · exact hAbPure o hRes
      · simp only [support_pure, Set.mem_singleton_iff] at hRes; subst hRes; exact hOK'
  have hLoop : ∀ (oa' : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool)
      (st : Ki2LoopState R.r) (cRem : ℕ), cRem ≤ cExec → RCapsOK qPrimR st.2.2.1 →
      IsQueryBoundP (simulateQ (ki2ResSub ℓ Pt S n) oa') (fun q => q matches .inr (.inl _)) cRem →
      ∀ o ∈ support (kiFold (kiPrimEnv_shcr ℓ Pt).simMPrim (ki2PreStepAbort ℓ Pt R w n)
        (ki2ChDoneAbort ℓ Pt R w) oa' st), PropMid o := by
    intro oa'; induction oa' using OracleComp.inductionOn with
    | pure b => intro st _ _ hOK _ o ho; exact hCD b st hOK o ho
    | query_bind t mx ih =>
        intro ⟨fl, rem, rCaps, snap⟩ cRem hcLe hOK hQB o ho
        rw [simulateQ_bind, simulateQ_spec_query] at hQB
        dsimp only [ki2ResSub, restrictAnsAt] at hQB
        rcases t with u | (mpq | kq)
        · have hStep := ((isQueryBoundP_query_bind_iff _ _ _ _).1 hQB).2
          dsimp only [kiFold, OracleComp.construct_query_bind] at ho
          obtain ⟨v, _, hv⟩ := (mem_support_bind_iff ..).1 ho
          exact ih v (fl, rem, rCaps, snap) cRem hcLe hOK (by simpa using hStep v) o hv
        · dsimp only at hQB; rw [map_eq_bind_pure_comp, bind_assoc] at hQB
          simp only [Function.comp_apply, pure_bind] at hQB
          have hStep := ((isQueryBoundP_query_bind_iff _ _ _ _).1 hQB).2
          dsimp only [kiFold, OracleComp.construct_query_bind] at ho
          obtain ⟨a, _, ha⟩ := (mem_support_bind_iff ..).1 ho
          exact ih a.1 (fl, rem, rCaps, snap) (cRem - 1) (by pm_omega) hOK
            (by simpa using hStep ⟨a.1, (shortAnsAt_sum_inl_iff ..).2 a.2⟩) o ha
        · dsimp only at hQB; rw [map_eq_bind_pure_comp, bind_assoc] at hQB
          simp only [Function.comp_apply, pure_bind] at hQB
          have hStep : ∀ a : { a : (keyIndSpec S).Range kq // ShortAnsAt (keyIndSpec S) (fun _ => n) kq a },
              IsQueryBoundP (simulateQ (ki2ResSub ℓ Pt S n) (mx a.1))
                (fun q => q matches .inr (.inl _)) cRem := fun a =>
            ((isQueryBoundP_query_bind_iff _ _ _ _).1 hQB).2 ⟨a.1, (shortAnsAt_sum_inr_iff ..).2 a.2⟩
          dsimp only [kiFold, OracleComp.construct_query_bind, ki2PreStepAbort] at ho
          cases fl with
          | zero => exact hCD false (0, rem, rCaps, snap) hOK o ho
          | succ fl' =>
              split_ifs at ho with hKZ
              · exact hAbPure o ho
              · rcases evalPhaseAbort_ki2_support _ _ _ _ rCaps hOK o ho with
                    hAb | ⟨res, rCaps', hOK', hRes⟩
                · exact hAbPure o hAb
                · rcases res with _ | ⟨_ | ⟨_ | _, tl⟩, c_end⟩
                  · exact hAbPure o hRes
                  · exact hAbPure o hRes
                  · dsimp only at hRes; split_ifs at hRes with hLen hCan
                    · exact ih ((keyIndGame S).decR kq tl)
                        (fl', Function.update rem (keyIndQueryKind kq) (rem (keyIndQueryKind kq) - 1),
                          rCaps', ⟨c_end.data, c_end.touched⟩)
                        cRem hcLe hOK'
                        (hStep ⟨(keyIndGame S).decR kq tl, shortAnsAt_keyInd_of_enc hLen hCan⟩) o hRes
                    · exact hAbPure o hRes
                    · exact hAbPure o hRes
                  · simp only [support_pure, Set.mem_singleton_iff] at hRes; subst hRes
                    exact ⟨hOK', fun a => isQueryBoundP_mono_nat (hStep a) hcLe⟩
  intro o ho; unfold mprimStage1Abort at ho
  rcases evalPhaseAbort_ki2_support _ _ _ _ ![qPrimR, 0, 0, 0] ⟨le_refl _, rfl, rfl, rfl⟩ o ho with
      hAb | ⟨res, rCaps₁, hOK₁, hRes⟩
  · exact hAbPure o hAb
  · rcases res with _ | ⟨_, c_i⟩
    · exact hAbPure o hRes
    · exact hLoop oa (qFuel₁, counts, rCaps₁, ⟨c_i.data, c_i.touched⟩) cExec (le_refl _) hOK₁ hSubQB o hRes

end SupportHelpers

/-! ## §2. Time Formulas, Snapshot Invariant, & Shared Context -/

section SnapInvAndTime

/-- Per-step uniform integer potential budget for Stage-1 `handlePreP`. -/
@[expose] def ki2PerPreUnif (w n df tPre qk0 qk1 : ℕ) : ℕ :=
  (n + 21 * w + 60) + 12 * tPre + (85 + 2 * df) * max qk0 qk1

/-- Per-kind integer potential budget for Stage-1 `handlePreP`. -/
@[expose] def ki2PerPreK (w n df : ℕ) (R : TwoStageRAMTransducer) (qPreK : Fin 2 → ℕ) (k : Fin 2) : ℕ :=
  (n + 21 * w + 60) + 12 * (R.tPreK.getD k.val 0 + ramKindIO w n) + (85 + 2 * df) * qPreK k

/-- Parametric integer total time requirement for Stage-1 `kiClose2Prog1` (`≤ T₁`). -/
@[expose] def ki2Stage1TimeReq (w n df qFuel₁ : ℕ) (counts : Fin 2 → ℕ)
    (R : TwoStageRAMTransducer) (qInit qCD : ℕ) (qPreK : Fin 2 → ℕ) (subTimeBudget : ℕ) : ℕ :=
  (11 * wordsFor w ramWireMin + 40) + 12 * R.tInit + (85 + 2 * df) * qInit + subTimeBudget +
    min (qFuel₁ * ki2PerPreUnif w n df R.tPre (qPreK 0) (qPreK 1))
      (counts 0 * ki2PerPreK w n df R qPreK 0 + counts 1 * ki2PerPreK w n df R qPreK 1) +
    12 * R.tCD + (85 + 2 * df) * qCD + 7 * wordsFor w ramWireMin + 120

/-- Per-step uniform integer potential budget for Stage-2 `handlePostP`. -/
@[expose] def ki2PerPostUnif (w n df tPost qk0 qk1 : ℕ) : ℕ :=
  (n + 21 * w + 60) + 12 * tPost + (85 + 2 * df) * max qk0 qk1

/-- Per-kind integer potential budget for Stage-2 `handlePostP`. -/
@[expose] def ki2PerPostK (w n df : ℕ) (R : TwoStageRAMTransducer) (qPostK : Fin 2 → ℕ) (k : Fin 2) : ℕ :=
  (n + 21 * w + 60) + 12 * (R.tPostK.getD k.val 0 + ramKindIO w n) + (85 + 2 * df) * qPostK k

/-- Parametric integer total time requirement for Stage-2 `kiClose2Prog2` (`≤ T₂`). -/
@[expose] def ki2Stage2TimeReq (w n df qFuel₂ : ℕ) (counts : Fin 2 → ℕ)
    (R : TwoStageRAMTransducer) (qRes qFin : ℕ) (qPostK : Fin 2 → ℕ) (subTimeBudget : ℕ) : ℕ :=
  (21 * wordsFor w ramWireMin + 64) + 12 * R.tRes + (85 + 2 * df) * qRes + subTimeBudget +
    min (qFuel₂ * ki2PerPostUnif w n df R.tPost (qPostK 0) (qPostK 1))
      (counts 0 * ki2PerPostK w n df R qPostK 0 + counts 1 * ki2PerPostK w n df R qPostK 1) +
    11 * wordsFor w ramWireMin + 12 * R.tFin + (85 + 2 * df) * qFin + 130

private def Ki2SnapInvRaw {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}
    {r_A w slotWords : ℕ} (j : Fin 8) {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (n qFuel₂ qPrimR qRes qFin Sp₀ : ℕ) (counts qPostK : Fin 2 → ℕ)
    (ws : TwoStageWireSpec (keyIndSpec S) primSpec primSpec PrimBaseSpec
      (Bytes × Bytes) Bytes (Bytes × Bytes) Unit Bool Bytes)
    (sub : KiInnerSub (G := keyIndSpec S) (kiPrimEnv_shcr ℓ Pt) (fun _ => n) n (fun _ => True)
      Unit r_A w slotWords initP0 j.val)
    (mid : Ki2MidAbort ℓ Pt S R.r) (snap : RAMSnapshot (linkRegs rChain r_A)) : Prop :=
  match mid with
  | .aborted =>
      snap.data.regs regKiMode = 2 ∧ (∀ a, snap.data.mem a < 2 ^ w) ∧
      (∀ a ∈ snap.touched, a < 15 * bankSz w)
  | .done b _ rCaps snapR =>
      snap.data.regs regKiMode = 0 ∧ snap.data.regs (sBit j) = (if b then 1 else 0) ∧
      snap.data.regs regKiPrimRem = rCaps 0 ∧ rCaps 0 ≤ qPrimR ∧
      (∀ i : Fin R.r, snap.data.regs (fR (embStage j hr₀ i)) = snapR.data.regs i) ∧
      (∀ u < bankSz w, snap.data.mem (stageBank w j + u) = snapR.data.mem u) ∧
      RAMDataFits w snapR.data ∧ (∀ a ∈ snapR.touched, a < bankSz w) ∧
      (∀ a, snap.data.mem a < 2 ^ w) ∧ (∀ a ∈ snap.touched, a < 15 * bankSz w) ∧
      RAMStage2DoneHaltsByKind ws R w RAMMacros.none qFin (keyIndNIO n) Sp₀ primAnsBudget b snapR
  | .paused kq cont kRem rCaps snapR =>
      snap.data.regs regKiMode = 1 ∧ snap.data.regs regKiRem0 = kRem 0 ∧
      snap.data.regs regKiRem1 = kRem 1 ∧ snap.data.regs regKiPrimRem = rCaps 0 ∧
      kRem 0 ≤ counts 0 ∧ kRem 1 ≤ counts 1 ∧ rCaps 0 ≤ qPrimR ∧
      (∀ i : Fin R.r, snap.data.regs (fR (embStage j hr₀ i)) = snapR.data.regs i) ∧
      (∀ u < bankSz w, snap.data.mem (stageBank w j + u) = snapR.data.mem u) ∧
      RAMDataFits w snapR.data ∧ (∀ a ∈ snapR.touched, a < bankSz w) ∧
      (∀ a, snap.data.mem a < 2 ^ w) ∧ (∀ a ∈ snap.touched, a < 15 * bankSz w) ∧
      RAMStage2PausedHaltsByKind ws R w RAMMacros.none 2 qFuel₂ kRem qRes qPostK qFin n
        (keyIndNIO n) Sp₀ primAnsBudget kq snapR ∧
      ∃ (bRem : ℕ) (ctx : sub.PausedCtx) (c_up : KiCfg r_A),
        sub.pausedInv kq cont bRem ctx c_up ∧
        (∀ rg, IsSavedBelow j.val rg → snap.data.regs rg = c_up.data.regs rg) ∧
        (∀ u < 1 + wordsFor w ramWireMin, snap.data.mem (kiBank0BakSlot w slotWords + u) = c_up.data.mem u) ∧
        (∀ a, 1 + wordsFor w ramWireMin ≤ a → IsSavedMemBelow w slotWords j.val a →
          snap.data.mem a = c_up.data.mem a)

private def Ki2SnapInv {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}
    {r_A w slotWords : ℕ} (j : Fin 8) {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (n qFuel₂ qPrimR cExec qRes qFin Sp₀ : ℕ) (counts qPostK : Fin 2 → ℕ)
    (ws : TwoStageWireSpec (keyIndSpec S) primSpec primSpec PrimBaseSpec
      (Bytes × Bytes) Bytes (Bytes × Bytes) Unit Bool Bytes)
    (sub : KiInnerSub (G := keyIndSpec S) (kiPrimEnv_shcr ℓ Pt) (fun _ => n) n (fun _ => True)
      Unit r_A w slotWords initP0 j.val)
    (mid : Ki2MidAbort ℓ Pt S R.r) (snap : RAMSnapshot (linkRegs rChain r_A)) : Prop :=
  Ki2SnapInvRaw j R hr₀ n qFuel₂ qPrimR qRes qFin Sp₀ counts qPostK ws sub mid snap ∧
  match mid with
  | .aborted => True
  | .done _ _ rCaps _ => rCaps 1 = 0 ∧ rCaps 2 = 0 ∧ rCaps 3 = 0
  | .paused kq cont _ rCaps _ =>
      (rCaps 1 = 0 ∧ rCaps 2 = 0 ∧ rCaps 3 = 0) ∧
      ∀ a : { a : (keyIndSpec S).Range kq // ShortAnsAt (keyIndSpec S) (fun _ => n) kq a },
        IsQueryBoundP (simulateQ (ki2ResSub ℓ Pt S n) (cont a.1))
          (fun q => q matches .inr (.inl _)) cExec

/-- Shared geometry, fit, and transducer parameter bundle for `kiClose2_stage{1,2}_exec`. -/
private structure Ki2LinkCtx (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (S : Setup)
    (r_A w slotWords : ℕ) (j : Fin 8) (initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop)
    (n qFuel₁ qFuel₂ cExec qInit qCD qRes qFin qPrimR Sp₀ df : ℕ)
    (counts qPreK qPostK : Fin 2 → ℕ) (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (sub : KiInnerSub (G := keyIndSpec S) (kiPrimEnv_shcr ℓ Pt) (fun _ => n) n (fun _ => True)
      Unit r_A w slotWords initP0 j.val) where
  hj7 : j.val < 7
  G_geom : BankGeom w slotWords
  hInBank2 : 2 + wordsFor w ramWireMin ≤ bankSz w
  hSlotIn : 1 + wordsFor w ramWireMin ≤ slotWords
  hSlotN : wordsFor w n ≤ slotWords
  hSp0 : Sp₀ ≤ bankSz w
  hnMin : ramWireMin ≤ n
  hFitN : Fits w n
  hFitQF1 : Fits w qFuel₁
  hFitQF2 : Fits w qFuel₂
  hFitC0 : Fits w (counts 0)
  hFitC1 : Fits w (counts 1)
  hFitP : Fits w qPrimR
  hFitCap0 : Fits w (qPrimR + cExec)
  hFitCap1 : Fits w cExec
  hSubCallFit : Fits w sub.numCallers

end SnapInvAndTime

local macro "ki2l_reg_val" : tactic =>
  `(tactic| (
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or,
      regZero, regOne, regW, regBank, regAPtr, regALen, regAOut, regRetIdx, regOutPtr, regOutLen,
      regStage, regTmp1, regTmp2, regTmp3, regCur, regSrcB, regPaused, regKiFuel, regKiRem0,
      regKiRem1, regKiPrimRem, regKiSaveOut, regKiSavePh, regKiMode, sBit, embStage,
      capReg_val, sysReg, fR, fA, rChain, Fin.val_mk]
    first | decide | ((repeat' apply And.intro) <;> first | decide | pm_omega)))

local macro "ki2l_ne" : tactic => `(tactic| exact reg_ne_of_val (by ki2l_reg_val))
local macro "ki2l_nm" : tactic => `(tactic| exact reg_not_mem_of_val (by ki2l_reg_val))

section SharedStageHelpers

private theorem ki2_saved {r_A rR : ℕ} {j : Fin 8} {hr₀ : rR ≤ 256} {c₁ c₂ : KiCfg r_A}
    (hFr : ∀ rg : KiReg r_A, KiClosePresReg j hr₀ ([] : List _) rg → c₂.data.regs rg = c₁.data.regs rg)
    (hj7 : j.val < 7) {rg : KiReg r_A} (hS : IsSavedBelow j.val rg) :
    c₂.data.regs rg = c₁.data.regs rg :=
  kiClose_saved_of_pres hFr rfl hj7 hS

private theorem ki2_fR {r_A rR : ℕ} {j : Fin 8} {hr₀ : rR ≤ 256} {c₁ c₂ : KiCfg r_A}
    (hFr : ∀ rg : KiReg r_A, KiClosePresReg j hr₀ ([] : List _) rg → c₂.data.regs rg = c₁.data.regs rg)
    (m : ℕ) (hm : m < rChain) (h3 : m ≠ 103) (h6 : m ≠ 106) (h7 : m ≠ 107) (hLt : m < 128) :
    c₂.data.regs (fR ⟨m, hm⟩) = c₁.data.regs (fR ⟨m, hm⟩) :=
  kiClose_fR_of_pres hFr m hm h3 h6 h7 hLt (by simp)

private theorem ki2_fits_of_le_ramWireMin {w k : ℕ} (hw64 : 64 ≤ w) (hk : k ≤ ramWireMin + 1) :
    Fits w k := by
  have : ramWireMin + 1 < 2 ^ 64 := by unfold ramWireMin; decide
  exact ki_fits_of_lt_64 hw64 (by pm_omega)

private theorem ki2_decode_eq {bs : List Bool} {x y : Bytes} {rem : List Bool}
    (hDec : BitCodec.decode (α := Bytes) bs = some (x, rem))
    (hEq : some (decodeOrDefault ([] : Bytes) bs) = some y) : x = y := by
  injection hEq with hEq'; rw [← hEq']; unfold decodeOrDefault; rw [hDec]

private theorem ki2_sim_evalRAM_eq {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {MP : ModelPrimBundle ℓ Pt}
    {r w T : ℕ} {α : Type} (p : RAMProgram r) (snap : RAMSnapshot r) (inp : List Bool)
    {c₀ : RAMCfg r} (hLoad : ramLoad w snap inp = some c₀)
    (f : List Bool × RAMSnapshot r → α) (f' : Option (List Bool × RAMCfg r) → α)
    (hfNone : f' none = f ([], RAMSnapshot.empty r))
    (hfSome : ∀ bs c, f' (some (bs, c)) = f (bs, ⟨c.data, c.touched⟩)) :
    simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
      (f <$> evalRAMPhase (spec := MPrimGA ℓ Pt) w RAMMacros.none p T snap inp) =
    f' <$> simulateQ (restrictAnsToHonestMPrim ℓ Pt MP)
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt) (mprimAnsBudget ℓ))
        (ramExec (spec := MPrimGA ℓ Pt) w p T c₀)) := by
  dsimp only [restrictAnsToHonestMPrim]; rw [simulateQ_restrictAnsToHonest_restrictAnsAt]
  unfold evalRAMPhase; rw [ramRunPhase_eq_ramExec, hLoad]; dsimp only
  rw [simulateQ_map, simulateQ_bind, map_eq_bind_pure_comp, map_eq_bind_pure_comp, bind_assoc]
  exact bind_congr fun o => by
    rcases o with _ | ⟨bs, c⟩ <;> simp only [simulateQ_pure, pure_bind, Function.comp_apply, hfNone, hfSome]

end SharedStageHelpers

/-! ## §3. Stage-1 Execution Coupling (`kiClose2_stage1_exec`) -/

section Stage1Exec

set_option maxHeartbeats 1200000 in
private theorem kiClose2_stage1_exec {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}
    {r_A w slotWords : ℕ} (j : Fin 8) {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (hInitP0 : ∀ m r, (∀ a < 4 * bankSz w, m a = 0) → (∀ k, r k = 0) → initP0 m r)
    {n qFuel₁ qFuel₂ cExec qInit qCD qRes qFin qPrimR Sp₀ df T₁ : ℕ}
    {counts qPreK qPostK : Fin 2 → ℕ}
    (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256) (hLenPreK : R.tPreK.length = 2)
    (sub : KiInnerSub (kiPrimEnv_shcr ℓ Pt) (fun _ => n) n (fun _ => True) Unit r_A w slotWords initP0 j.val)
    (C : Ki2LinkCtx ℓ Pt S r_A w slotWords j initP0 n qFuel₁ qFuel₂ cExec qInit qCD qRes qFin qPrimR
      Sp₀ df counts qPreK qPostK R hr₀ sub)
    (hAInLen : sub.aInLen = 0)
    (hSubQB : IsQueryBoundP (simulateQ (ki2ResSub ℓ Pt S n) (sub.comp ()))
      (fun q => q matches .inr (.inl _)) cExec)
    (hChain : RAMStage1ChainHaltsByKind (shcrWire (keyIndGame S)) R w RAMMacros.none 2 qFuel₁ qFuel₂
      counts qInit qCD qRes qFin qPreK qPostK n (keyIndNIO n) Sp₀ primAnsBudget primAnsBudget
      (fun _ => True))
    (hTInitBank : R.tInit ≤ bankSz w)
    (hTPreBank : ∀ k : Fin 2, 0 < counts k → min R.tPre (R.tPreK.getD k.val 0 + ramKindIO w n) ≤ bankSz w)
    (hTCDBank : R.tCD ≤ bankSz w) (hWTInit : w * R.tInit + 1 < 2 ^ w)
    (hWTPre : ∀ k : Fin 2, 0 < counts k → w * min R.tPre (R.tPreK.getD k.val 0 + ramKindIO w n) + 1 < 2 ^ w)
    (hWTCD : w * R.tCD + 1 < 2 ^ w)
    (hSitesI : (advQuerySitesAux 0 R.initP).length < 2 ^ w)
    (hSitesP : (advQuerySitesAux 0 R.handlePreP).length < 2 ^ w)
    (hSitesC : (advQuerySitesAux 0 R.chDoneP).length < 2 ^ w)
    (hDfI : advDispFuel (advQuerySitesAux 0 R.initP).length ≤ df)
    (hDfP : advDispFuel (advQuerySitesAux 0 R.handlePreP).length ≤ df)
    (hDfC : advDispFuel (advQuerySitesAux 0 R.chDoneP).length ≤ df)
    (hTime : ki2Stage1TimeReq w n df qFuel₁ counts R qInit qCD qPreK sub.timeBudget ≤ T₁)
    (x₁ : Bytes × Bytes) (hX₁Len : (BitCodec.encode x₁).length ≤ ramWireMin)
    {c₀ : KiCfg r_A}
    (hLoad : ramLoad w (RAMSnapshot.empty (linkRegs rChain r_A)) (BitCodec.encode x₁) = some c₀) :
    let p₁ := kiClose2Prog1 w slotWords j R hr₀ sub.codeLen sub.entryOff sub.qRetOff sub.numCallers
      sub.mkCode sub.mkRetTargets n qFuel₁ (counts 0) (counts 1) qPrimR cExec
    CoupPure
      (fun o_L o_sem =>
        ∃ (outBits : List Bool) (c_end : KiCfg r_A) (ch' : Bytes) (rem : List Bool),
          o_L = some (outBits, c_end) ∧ c_end.time ≤ T₁ ∧ (∀ a ∈ c_end.touched, a < 15 * bankSz w) ∧
          BitCodec.decode (α := Bytes) outBits = some (ch', rem) ∧
          (∀ ch, o_sem.1 = some ch → ch' = ch) ∧
          Ki2SnapInv j R hr₀ n qFuel₂ qPrimR cExec qRes qFin Sp₀ counts qPostK (shcrWire (keyIndGame S))
            sub o_sem.2 ⟨c_end.data, c_end.touched⟩)
      (KiSimOut (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) w p₁ T₁ c₀)
      (mprimStage1Abort ℓ Pt R w n qFuel₁ counts ![qPrimR, 0, 0, 0] (sub.comp ()) x₁) := by
  intro p₁; let ws := shcrWire (keyIndGame S)
  let L : KiClose2Layout1 r_A w j R hr₀ sub.codeLen sub.numCallers := {}
  have hj7 := C.hj7; have G_geom := C.G_geom; have hw64 := G_geom.hw_lo; have hw0 : 0 < w := by pm_omega
  have hPow := G_geom.pow_eq; have hj8 := j.isLt
  have hnGe1 : 1 ≤ n := by have := C.hnMin; unfold ramWireMin at this; pm_omega
  have hInBank : 1 + wordsFor w ramWireMin ≤ bankSz w := by have := C.hInBank2; pm_omega
  obtain ⟨hStageGe4, hStageEnd⟩ := ki_stageBank_bounds (w := w) j
  let RelRaw : Option (List Bool × KiCfg r_A) → (Option Bytes × Ki2MidAbort ℓ Pt S R.r) → Prop :=
    fun o_L o_sem =>
      ∃ (outBits : List Bool) (c_end : KiCfg r_A) (ch' : Bytes) (rem : List Bool),
        o_L = some (outBits, c_end) ∧ c_end.time ≤ T₁ ∧ (∀ a ∈ c_end.touched, a < 15 * bankSz w) ∧
        BitCodec.decode (α := Bytes) outBits = some (ch', rem) ∧ (∀ ch, o_sem.1 = some ch → ch' = ch) ∧
        Ki2SnapInvRaw j R hr₀ n qFuel₂ qPrimR qRes qFin Sp₀ counts qPostK ws sub o_sem.2
          ⟨c_end.data, c_end.touched⟩
  obtain ⟨hPref, hPKiBoot, hPSub, hPInitU, hPInitEx, hPHEnt, hPHandU, hPHEx,
    hPDE1, hPDE2, hPDDef, hPLCD1, hPLCD2, hPCDU, hPCDEx⟩ :=
    kiClose2Prog1_segments (r_A := r_A) (w := w) (slotWords := slotWords) j R hr₀
      sub.codeLen sub.entryOff sub.qRetOff sub.numCallers sub.mkCode sub.mkRetTargets
      sub.hRetLen sub.hCodeLen n qFuel₁ (counts 0) (counts 1) qPrimR cExec
  obtain ⟨hPHFuel, hPHKind, hPHLoadGQ, hPHSet⟩ :=
    progAt_handleEntry j L.handlePreEntryPC L.doneDefaultPC L.abortPC hPHEnt
  have hAbortCoup : ∀ (caps : Fin 4 → ℕ) (c_ab : KiCfg r_A),
      GlobalStateInv w c_ab → c_ab.pc = L.abortPC → c_ab.data.regs regKiMode = 2 → c_ab.time + 5 ≤ T₁ →
      CoupPureQB4 (fun cls => liftPred (clsPredTwoSum cls)) RelRaw caps
        (KiSimOut (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) w p₁ T₁ c_ab)
        (pure (none, Ki2MidAbort.aborted)) := fun caps c_ab hGAb hpcAb hModeAb hTAb => by
    obtain ⟨c_end, hExAb, htEnd, _, hTcEnd, hMemEnd, hFrEnd⟩ :=
      kiAbortCode_exec (spec := MPrimGA ℓ Pt) G_geom (le_refl 1) (by decide) hPref.ab c_ab hpcAb hGAb hTAb
    dsimp only [KiSimOut]; rw [hExAb, simulateQ_pure]
    exact CoupPureQB4.pure ⟨[false], c_end, [], [], rfl, by pm_omega, hTcEnd, by decide,
      (fun _ h => by cases h),
      ⟨(hFrEnd regKiMode (sysReg_ne_fR _ _ _).symm (sysReg_ne_fR _ _ _).symm).trans hModeAb,
       fun a => by
         rw [hMemEnd]; by_cases ha : a = kiAbortSlot w slotWords
         · subst ha; rw [Function.update_self]; exact Nat.two_pow_pos w
         · rw [Function.update_of_ne ha]; exact hGAb.hMemFits a, hTcEnd⟩⟩
  have hHubCtx := kiClose_hubCtx_mk (by decide) (T := T₁) G_geom (sub.hRetLen L.subBasePC)
    C.hSubCallFit hPref.d0 hPref.hub
  let cdRes := 12 * R.tCD + (85 + 2 * df) * qCD + 7 * wordsFor w ramWireMin + 70
  let remPot : ℕ → (Fin 2 → ℕ) → ℕ := fun fuel kRem =>
    min (fuel * ki2PerPreUnif w n df R.tPre (qPreK 0) (qPreK 1))
      (kRem 0 * ki2PerPreK w n df R qPreK 0 + kRem 1 * ki2PerPreK w n df R qPreK 1)
  let parentReserve : Ki2LoopState R.r → ℕ := fun st => remPot st.1 st.2.1 + cdRes
  let Ki2ParentInv1 : Ki2LoopState R.r → KiCfg r_A → Prop := fun st c =>
    KiCloseParentCore w qFuel₁ qPrimR counts j hr₀ st c ∧ c.data.regs regKiMode = 2 ∧
    RAMStage1LoopHaltsByKind ws R w RAMMacros.none 2 qFuel₂ qCD qRes qFin qPreK qPostK
      n (keyIndNIO n) Sp₀ primAnsBudget primAnsBudget (fun _ => True) st.1 st.2.1 st.2.2.2
  have hParentPres1 : ∀ {st : Ki2LoopState R.r} {c₁ c₂ : KiCfg r_A},
      Ki2ParentInv1 st c₁ → (∀ rg, KiSavedAbove j.val rg → c₂.data.regs rg = c₁.data.regs rg) →
      (∀ addr, IsSavedMemAbove w slotWords j.val addr → c₂.data.mem addr = c₁.data.mem addr) →
      Ki2ParentInv1 st c₂ := fun hP hRg hMm =>
    ⟨hP.1.of_savedAbove hj7 hRg hMm,
     (hRg _ (kiReg_kiSavedAbove (k := 108) (by pm_omega) (by decide) (by decide))).trans hP.2.1, hP.2.2⟩
  have hParentFrame1 : ∀ {st : Ki2LoopState R.r} {c₁ c₂ : KiCfg r_A},
      Ki2ParentInv1 st c₁ → (∀ rg, rg ≠ sBit j → c₂.data.regs rg = c₁.data.regs rg) →
      c₂.data.mem = c₁.data.mem → Ki2ParentInv1 st c₂ := fun hP hFr hMemEq =>
    ⟨hP.1.of_frame (fun rg h => hFr rg (by
      rcases h with hL | ⟨i, rfl⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
        rcases hL with rfl | rfl | rfl | rfl <;> ki2l_ne
      · ki2l_ne)) (fun u _ => by rw [hMemEq]), (hFr _ (by ki2l_ne)).trans hP.2.1, hP.2.2⟩
  have hRunChDone : ∀ (b : Bool) (st : Ki2LoopState R.r) (caps : Fin 4 → ℕ) (c_lc : KiCfg r_A),
      GlobalStateInv w c_lc → Ki2ParentInv1 st c_lc →
      (∀ cls : Fin 4, c_lc.data.regs (capReg cls) = caps cls) →
      c_lc.pc = L.loadCDPC → c_lc.data.regs (sBit j) = (if b then 1 else 0) →
      c_lc.time + 12 * R.tCD + (85 + 2 * df) * qCD + 35 ≤ T₁ →
      CoupPureQB4 (fun cls => liftPred (clsPredTwoSum cls)) RelRaw caps
        (KiSimOut (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) w p₁ T₁ c_lc)
        (ki2ChDoneAbort ℓ Pt R w b st) := fun b st caps c_lc hGLC hPLC hCapLC hpcLC hBitLC hTimeLC => by
    obtain ⟨⟨_, _, _, hPR, _, _, _, hPRL, hRegs, hMem, _, hFits⟩, hMd, hLoop⟩ := hPLC
    have hCDHalt : RAMPhaseHaltsAt primSpec w RAMMacros.none R.chDoneP R.tCD qCD Sp₀ primAnsBudget
        (fun chBits snap' => (∀ a ∈ snap'.touched, a < Sp₀) ∧
          (∃ ch tail, ws.cCh.decode chBits = some (ch, tail) ∧ True) ∧
          RAMStage2DoneHaltsByKind ws R w RAMMacros.none qFin (keyIndNIO n) Sp₀ primAnsBudget b snap')
        st.2.2.2 [b] := by
      have hB : (ws.cAOut.encode b).length ≤ n := by change [b].length ≤ n; simp; exact hnGe1
      exact match st.1, hLoop with | 0, h => h b hB | _ + 1, h => h.1 b hB
    obtain ⟨c3, hs13, hG3, hpc3, hBk3, hPh3, hMem1, ht3, hFr3⟩ :=
      kiClose_loadBoolAndSetPh2_exec (spec := MPrimGA ℓ Pt) (maxTime := T₁) j G_geom hPLCD1 hPLCD2
        (by dsimp [L]) st.2.2.2 b c_lc hpcLC hGLC hBitLC hMem (by pm_omega)
    have hMd3 : c3.data.regs regKiMode = 2 := (hFr3 regKiMode (by ki2l_nm)).trans hMd
    have hBit3 : c3.data.regs (sBit j) = if b then 1 else 0 := (hFr3 (sBit j) (by ki2l_nm)).trans hBitLC
    dsimp only [KiSimOut]; rw [hs13]; unfold ki2ChDoneAbort
    have hRes := ki2Phase_exec ℓ Pt (r_A := r_A) (maxTime := T₁) j G_geom hr₀ (p := p₁)
      L.rCallPC L.dPC₁ L.afterD1 L.phaseRetPC L.abortPC L.initPC L.handlePrePC L.chDonePC
      R.initP R.handlePreP R.chDoneP 2 R.chDoneP L.chDonePC L.chDoneExitPC R.tCD qCD Sp₀ df 25 _
      RelRaw (pure (none, Ki2MidAbort.aborted))
      (fun chBits c_end rCaps' =>
        pure (some (decodeOrDefault [] chBits), Ki2MidAbort.done b st.2.1 rCaps' ⟨c_end.data, c_end.touched⟩))
      (fun _ => pure (none, Ki2MidAbort.aborted)) rfl rfl rfl
      ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ⟨rfl, rfl⟩⟩
      hDfC hSitesC hTCDBank hWTCD (by pm_omega)
      hPCDU hPref.rtr hPref.shl hPref.prep1 hPref.d1 hPref.shr hPref.phRet
      st.2.2.2 [b] st.2.2.1 caps c3
      (fun caps_a c_ab hGA hpcA hMdA hTA => hAbortCoup caps_a c_ab hGA hpcA (hMdA.trans hMd3) hTA)
      hFits (ki2_fits_of_le_ramWireMin hw64 (by simp [ramWireMin]))
      (by rw [packBits_length hw0, List.length_singleton]
          have hW1' : wordsFor w 1 = 1 := by
            unfold wordsFor; simp only [show ¬ w = 0 by pm_omega, ↓reduceIte, Nat.add_sub_cancel_left]
            exact Nat.div_self hw0
          have := G_geom.bank_ge_four; pm_omega)
      (fun _ _ hp a ha => lt_of_lt_of_le (hp.1 a ha) C.hSp0) hCDHalt hG3 hpc3 hBk3 hPh3
      ((hFr3 regKiPrimRem (by ki2l_nm)).trans hPR) (by have := C.hFitP; unfold Fits at this ⊢; pm_omega)
      (fun cls => (hFr3 (capReg cls) (by ki2l_nm)).trans (hCapLC cls))
      (fun i => (hFr3 (fR (embStage j hr₀ i)) (by ki2l_nm)).trans (hRegs i)) hMem1 (by pm_omega)
      (fun chBits c₀' rCaps' caps' c_ex hPostEx _ _ hTcEx hFitsEx _ hGEx hpcEx _
          hPREx hPRLe _ hALEx _ hAPEnd hUnpEx hRegsEx hMemEx hFrEx _ hTimeEx => by
        have hpM0 := hPCDEx 0 (by simp); simp only [Nat.add_zero] at hpM0
        have hpH := hPCDEx 1 (by simp)
        let c_m : KiCfg r_A :=
          ⟨L.chDoneExitPC + 1, c_ex.data.set regKiMode 0, c_ex.time + 1, c_ex.queries, c_ex.touched⟩
        have hsM : ramExec (spec := MPrimGA ℓ Pt) w p₁ T₁ c_ex = ramExec (spec := MPrimGA ℓ Pt) w p₁ T₁ c_m := by
          simpa [c_m, hpcEx] using exec_const (spec := MPrimGA ℓ Pt) (w := w) (maxTime := T₁) c_ex
            (by rw [hpcEx]; exact hpM0) (Nat.two_pow_pos w) (by pm_omega)
        have hFrM : ∀ rg, rg ≠ regKiMode → c_m.data.regs rg = c_ex.data.regs rg := fun rg h => by
          simp [c_m, RAMData.set, Function.update_of_ne h]
        have hGM : GlobalStateInv w c_m := mkGInv_frame_caps (W := [regKiMode]) hGEx
          (fun rg h => hFrM rg (by simpa using h)) (by ki2l_nm) (by ki2l_nm) (by ki2l_nm)
          (fun cls => by ki2l_nm) hGEx.hMemFits hGEx.hTouched
        obtain ⟨cEnd, hsH, hDataEnd, hHaltTime, hTcEnd⟩ :=
          kiClose_haltRegAPtr_exec (spec := MPrimGA ℓ Pt) (maxTime := T₁) j G_geom (c_ex := c_m) hpH hGM
            ((hFrM regALen (by ki2l_ne)).trans hALEx)
            (by rw [hFrM regAPtr (by ki2l_ne)]; exact hAPEnd)
            (by change unpackWords w c_ex.data.mem _ _ = _; rw [hFrM regAPtr (by ki2l_ne)]; exact hUnpEx)
            (by dsimp [c_m]; pm_omega)
        rw [hsM, hsH, simulateQ_pure]; obtain ⟨ch', rem, hDecCh, _⟩ := hPostEx.2.1
        refine CoupPureQB4.pure ⟨chBits, cEnd, ch', rem, rfl, hHaltTime, hTcEnd, hDecCh,
          fun ch hEq => ki2_decode_eq hDecCh hEq,
          by rw [hDataEnd]; simp [c_m, RAMData.set],
          by rw [hDataEnd, hFrM (sBit j) (by ki2l_ne)]
             exact (ki2_fR hFrEx (16 + 12 * j.val + 7)
               (by unfold rChain; pm_omega) (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega)).trans hBit3,
          by rw [hDataEnd, hFrM regKiPrimRem (by ki2l_ne)]; exact hPREx, le_trans hPRLe hPRL,
          fun i => by rw [hDataEnd, hFrM (fR (embStage j hr₀ i)) (by ki2l_ne)]; exact hRegsEx i,
          by rw [hDataEnd]; exact hMemEx, hFitsEx, hTcEx, by rw [hDataEnd]; exact hGEx.hMemFits,
          hTcEnd, hPostEx.2.2⟩)
    convert hRes using 2; funext res _; cases res <;> rfl
  obtain ⟨c_init, hsBoot, hGInit, hpcInit, _, htInit, hExAt, hBkI, hPhI, hCapI, hFA0, hFR0,
      hMemI, hMemOutI⟩ :=
    kiClose_boot1_exec (spec := MPrimGA ℓ Pt) (maxTime := T₁) j G_geom
      (ki2Boot1Pairs qFuel₁ (counts 0) (counts 1) qPrimR) (by simp [ki2Boot1Pairs])
      (ki_nodup_of_val_map (by simp only [ki2Boot1Pairs]; ki2l_reg_val))
      (fun kv hkv => by
        simp only [ki2Boot1Pairs, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl | rfl | rfl | rfl <;> ki2l_reg_val)
      (fun kv hkv => by
        simp only [ki2Boot1Pairs, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl | rfl | rfl | rfl
        · exact C.hFitQF1
        · exact C.hFitC0
        · exact C.hFitC1
        · exact C.hFitP
        · exact ki_fits_of_lt_64 hw64 (by dsimp; decide))
      hPref.bootHdr hPref.seg0 hPKiBoot C.hFitCap0 C.hFitCap1 (Nat.two_pow_pos w) (Nat.two_pow_pos w)
      hInBank hX₁Len hLoad (by unfold ki2Stage1TimeReq at hTime; pm_omega)
  have hFlI : c_init.data.regs regKiFuel = qFuel₁ := hExAt 0 (by simp [ki2Boot1Pairs])
  have hR0I : c_init.data.regs regKiRem0 = counts 0 := hExAt 1 (by simp [ki2Boot1Pairs])
  have hR1I : c_init.data.regs regKiRem1 = counts 1 := hExAt 2 (by simp [ki2Boot1Pairs])
  have hPRI : c_init.data.regs regKiPrimRem = qPrimR := hExAt 3 (by simp [ki2Boot1Pairs])
  have hMdI : c_init.data.regs regKiMode = 2 := hExAt 4 (by simp [ki2Boot1Pairs])
  have hInitHalt : RAMPhaseHaltsAt primSpec w RAMMacros.none R.initP R.tInit qInit Sp₀ primAnsBudget
      (fun outBits snap₀ => (∀ a ∈ snap₀.touched, a < Sp₀) ∧
        (∃ a tail, ws.cAIn.decode outBits = some (a, tail)) ∧
        RAMStage1LoopHaltsByKind ws R w RAMMacros.none 2 qFuel₂ qCD qRes qFin qPreK qPostK
          n (keyIndNIO n) Sp₀ primAnsBudget primAnsBudget (fun _ => True) qFuel₁ counts snap₀)
      (RAMSnapshot.empty R.r) (BitCodec.encode x₁) :=
    hChain x₁ (le_trans hX₁Len (by have := C.hnMin; unfold keyIndNIO; pm_omega))
  have hCoupRaw : CoupPure RelRaw (KiSimOut (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) w p₁ T₁ c₀)
      (mprimStage1Abort ℓ Pt R w n qFuel₁ counts ![qPrimR, 0, 0, 0] (sub.comp ()) x₁) := by
    refine (?_ : CoupPureQB4 (fun cls => liftPred (clsPredTwoSum cls)) RelRaw
        ![qPrimR + cExec, cExec, 0, 0] _ _)
      (isQueryBoundP_mprimStage1Abort ℓ Pt R w n qFuel₁ cExec counts qPrimR (sub.comp ()) x₁ hSubQB)
    dsimp only [KiSimOut]; rw [hsBoot]; unfold mprimStage1Abort
    have hRes := ki2Phase_exec ℓ Pt (r_A := r_A) (maxTime := T₁) j G_geom hr₀ (p := p₁)
      L.rCallPC L.dPC₁ L.afterD1 L.phaseRetPC L.abortPC L.initPC L.handlePrePC L.chDonePC
      R.initP R.handlePreP R.chDoneP 0 R.initP L.initPC L.initExitPC R.tInit qInit Sp₀ df
      (sub.timeBudget + parentReserve (qFuel₁, counts, ![qPrimR, 0, 0, 0], RAMSnapshot.empty R.r) + 25)
      _ RelRaw (pure (none, Ki2MidAbort.aborted))
      (fun _ c_i rCaps₁ => kiFold (kiPrimEnv_shcr ℓ Pt).simMPrim (ki2PreStepAbort ℓ Pt R w n)
        (ki2ChDoneAbort ℓ Pt R w) (sub.comp ()) (qFuel₁, counts, rCaps₁, ⟨c_i.data, c_i.touched⟩))
      (fun _ => pure (none, Ki2MidAbort.aborted)) rfl rfl rfl
      ⟨fun _ => ⟨rfl, rfl⟩, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      hDfI hSitesI hTInitBank hWTInit (by pm_omega)
      hPInitU hPref.rtr hPref.shl hPref.prep1 hPref.d1 hPref.shr hPref.phRet
      (RAMSnapshot.empty R.r) (BitCodec.encode x₁) ![qPrimR, 0, 0, 0] ![qPrimR + cExec, cExec, 0, 0] c_init
      (fun caps_a c_ab hGA hpcA hMdA hTA => hAbortCoup caps_a c_ab hGA hpcA (hMdA.trans hMdI) hTA)
      (ramDataFits_empty w R.r) (ki2_fits_of_le_ramWireMin hw64 (by pm_omega))
      (by rw [packBits_length hw0]; have := wordsFor_mono w hX₁Len; pm_omega)
      (fun _ _ hp a ha => lt_of_lt_of_le (hp.1 a ha) C.hSp0) hInitHalt hGInit hpcInit hBkI hPhI hPRI
      C.hFitP hCapI (fun i => hFR0 (embStage j hr₀ i) (by unfold embStage; dsimp; pm_omega)) hMemI
      (by dsimp [parentReserve, remPot, cdRes]; unfold ki2Stage1TimeReq at hTime; pm_omega)
      (fun _ c_i rCaps₁ caps₁ c_ex0 hPost0 _ _ hTcI0 hFitsI0 _ hGEx0 hpcEx0 _
          hPR_0 hLeR0 hCap0 _ _ _ _ hRegs0 hMem0 hFr0 hMemOut0 hTime0 => by
        have hpJmp := hPInitEx 0 (by simp); simp only [Nat.add_zero] at hpJmp
        let c_sub : KiCfg r_A :=
          ⟨L.subBasePC + sub.entryOff, c_ex0.data, c_ex0.time + 1, c_ex0.queries, c_ex0.touched⟩
        have hsJmp : ramExec (spec := MPrimGA ℓ Pt) w p₁ T₁ c_ex0 =
            ramExec (spec := MPrimGA ℓ Pt) w p₁ T₁ c_sub := by
          simpa [c_sub, hpcEx0] using exec_jump (spec := MPrimGA ℓ Pt) (w := w) (maxTime := T₁)
            c_ex0 (by rw [hpcEx0]; exact hpJmp) (by pm_omega)
        rw [hsJmp]
        have hSubInitBelow : InitBelow w initP0 j.val c_sub := by
          have hStageLeHub : stageBank w j ≤ hubBuf1Addr w := by
            unfold stageBank hubBuf1Addr; exact Nat.mul_le_mul_right _ (by pm_omega)
          have hMemLow : ∀ a < stageBank w j, c_sub.data.mem a = 0 := fun a ha =>
            (hMemOut0 a (Or.inl ha) (Or.inl (by pm_omega))).trans (hMemOutI a (Or.inl ha))
          exact ⟨hInitP0 _ _ (fun a ha => hMemLow a (by pm_omega))
              (fun k => (ki2_saved hFr0 hj7 (Or.inl ⟨k, rfl⟩)).trans (hFA0 k)),
            fun a _ h2 => hMemLow a h2,
            fun i h1 h2 => (ki2_saved hFr0 hj7 (Or.inr ⟨i, Or.inr ⟨h1, h2⟩, rfl⟩)).trans (hFR0 i (by pm_omega))⟩
        have hSubParent0 : Ki2ParentInv1 (qFuel₁, counts, rCaps₁, ⟨c_i.data, c_i.touched⟩) c_sub :=
          ⟨⟨(ki2_fR hFr0 100 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hFlI,
            (ki2_fR hFr0 101 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hR0I,
            (ki2_fR hFr0 102 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hR1I,
            hPR_0, le_refl _, le_refl _, le_refl _, hLeR0, hRegs0, hMem0, hTcI0, hFitsI0⟩,
           (ki2_fR hFr0 108 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hMdI,
           hPost0.2.2⟩
        refine sub.execStart (extraRets := []) (p := p₁) (maxTime := T₁)
          (abortPC := L.abortPC) (dPC := L.dPC₀) (faultPC := L.abortPC)
          (basePC := L.subBasePC) (qUpPC := L.handlePreEntryPC) (hDonePC := L.doneEntryPC)
          (modeSpec_twoSum primSpec (sessPrimSpec ℓ Pt) hw0) hHubCtx (by simpa using C.hSubCallFit)
          (by dsimp only [kiPrimEnv_shcr, L]; exact hPSub) RelRaw parentReserve Ki2ParentInv1 hParentPres1
          (ki2PreStepAbort ℓ Pt R w n) (ki2ChDoneAbort ℓ Pt R w)
          (fun kq cont st caps_u bRem ctx c_up K_after _ hKqFit hGUp hPUp hPausedUp hCapUp
              hpcUp hOPUp hOLUp hUnpUp hTimeUp hRet => by
            rcases st with ⟨fuel, kRem, rCaps, snap⟩
            obtain ⟨⟨hFlu, hR0u, hR1u, hPRu, hFlLu, hR0Lu, hR1Lu, hPRLu, hRegsu, hMemu, hTcu, hFitsu⟩,
              hMdu, hLoopu⟩ := hPUp
            cases fuel with
            | zero =>
                dsimp only [ki2PreStepAbort]
                obtain ⟨c_lc, hsLC, hGLC, hpcLC, hBitLC, hMemLC, htLC, hFrLC⟩ :=
                  kiClose_fuel0_exec (spec := MPrimGA ℓ Pt) (maxTime := T₁) j hPHFuel hPDDef (by dsimp [L])
                    c_up hGUp hpcUp hFlu (by dsimp [parentReserve, cdRes] at hTimeUp; pm_omega)
                dsimp only [KiSimOut]; rw [hsLC]
                exact hRunChDone false (0, kRem, rCaps, snap) caps_u c_lc hGLC
                  (hParentFrame1 ⟨⟨hFlu, hR0u, hR1u, hPRu, hFlLu, hR0Lu, hR1Lu, hPRLu,
                    hRegsu, hMemu, hTcu, hFitsu⟩, hMdu, hLoopu⟩ hFrLC hMemLC)
                  (fun cls => (hFrLC _ (by ki2l_ne)).trans (hCapUp cls))
                  hpcLC hBitLC (by dsimp [parentReserve, cdRes] at hTimeUp; pm_omega)
            | succ fuel' =>
                dsimp only [ki2PreStepAbort]
                have hPrefH := kiClose_handlePrefix_exec (spec := MPrimGA ℓ Pt) (maxTime := T₁) (counts := counts)
                  j G_geom hPHFuel hPHKind hPHLoadGQ hPHSet (by dsimp [L]) C.hSlotN C.hFitN C.hFitQF1
                  C.hFitC0 C.hFitC1 hKqFit hFlLu hR0Lu hR1Lu c_up hGUp hpcUp hFlu hR0u hR1u hOPUp hOLUp hUnpUp
                  (by dsimp [parentReserve, cdRes] at hTimeUp; pm_omega)
                  (fun hPos => by
                    have hPD := kiClose_potDrop (w := w) (n := n) (df := df) (tStep := R.tPre)
                      (tK := R.tPreK) (qK := qPreK) (cF := 1) (fuel' := fuel') (kRem := kRem) hLenPreK hKqFit hPos
                    simp only [Nat.one_mul] at hPD
                    dsimp [parentReserve, remPot, cdRes, ki2PerPreUnif, ki2PerPreK] at hTimeUp hPD; pm_omega)
                split_ifs with hKZ
                · simp only [hKZ, ↓reduceIte] at hPrefH
                  obtain ⟨c_ab, hsAb, hGAb, hpcAb, htAb, hFrAb⟩ := hPrefH
                  dsimp only [KiSimOut]; rw [hsAb]
                  exact hAbortCoup caps_u c_ab hGAb hpcAb ((hFrAb regKiMode (by ki2l_nm)).trans hMdu)
                    (by dsimp [parentReserve, cdRes] at hTimeUp; pm_omega)
                · simp only [hKZ, ↓reduceIte] at hPrefH
                  obtain ⟨c_h, hsH, hGH, hpcH, htH, hBkH, hPhH, hFlH, hR0H, hR1H, hMemH0, hMemOutH0, hFrH0⟩ := hPrefH
                  let k := keyIndQueryKind kq; let kRem' := Function.update kRem k (kRem k - 1)
                  have hPotDrop := kiClose_potDrop (w := w) (n := n) (df := df) (tStep := R.tPre)
                    (tK := R.tPreK) (qK := qPreK) (cF := 1) (fuel' := fuel') (kRem := kRem) hLenPreK hKqFit hKZ
                  simp only [Nat.one_mul] at hPotDrop
                  have hStepLeU := stepFuel_le_tStep w R.tPre R.tPreK (keyIndGame S) kq
                  have hStepLeK := stepFuel_le_perKind2 R.tPre R.tPreK w n hLenPreK hKqFit
                  have hCntPos := kiClose_cntPos_of_rem hR0Lu hR1Lu hKZ
                  have hPreHalt : RAMPhaseHaltsAt primSpec w RAMMacros.none R.handlePreP
                      (stepFuel w R.tPre R.tPreK (keyIndGame S) kq) (qPreK k) Sp₀ primAnsBudget
                      (fun outBits snap' => (∀ a ∈ snap'.touched, a < Sp₀) ∧
                        match outBits with
                        | true :: chBits => (∃ ch tail, ws.cCh.decode chBits = some (ch, tail) ∧ True) ∧
                            RAMStage2PausedHaltsByKind ws R w RAMMacros.none 2 qFuel₂ kRem' qRes qPostK qFin
                              n (keyIndNIO n) Sp₀ primAnsBudget kq snap'
                        | false :: respBits => respBits = BitCodec.encode ((keyIndGame S).decR kq respBits) ∧
                            RAMStage1LoopHaltsByKind ws R w RAMMacros.none 2 qFuel₂ qCD qRes qFin qPreK qPostK
                              n (keyIndNIO n) Sp₀ primAnsBudget primAnsBudget (fun _ => True) fuel' kRem' snap'
                        | [] => False) snap (BitCodec.encode kq) :=
                    hLoopu.2 kq k rfl (by dsimp only [k]; pm_omega) hKqFit
                  have hMdH0 : c_h.data.regs regKiMode = 2 := (hFrH0 regKiMode (by ki2l_nm)).trans hMdu
                  dsimp only [KiSimOut]; rw [hsH]
                  have hRes := ki2Phase_exec ℓ Pt (r_A := r_A) (maxTime := T₁) j G_geom hr₀ (p := p₁)
                    L.rCallPC L.dPC₁ L.afterD1 L.phaseRetPC L.abortPC L.initPC L.handlePrePC L.chDonePC
                    R.initP R.handlePreP R.chDoneP 1 R.handlePreP L.handlePrePC L.handlePreExitPC
                    (stepFuel w R.tPre R.tPreK (keyIndGame S) kq) (qPreK k) Sp₀ df
                    (bRem + parentReserve (fuel', kRem', rCaps, snap) + 25)
                    _ RelRaw (pure (none, Ki2MidAbort.aborted))
                    (fun outBits c_end rCaps' => match outBits with
                      | true :: chBits => pure (some (decodeOrDefault [] chBits),
                          Ki2MidAbort.paused kq cont kRem' rCaps' ⟨c_end.data, c_end.touched⟩)
                      | false :: respBits => if hLen : respBits.length ≤ n then
                          if hCan : respBits = BitCodec.encode ((keyIndGame S).decR kq respBits) then
                            K_after ⟨(keyIndGame S).decR kq respBits, shortAnsAt_keyInd_of_enc hLen hCan⟩
                              (fuel', kRem', rCaps', ⟨c_end.data, c_end.touched⟩)
                          else pure (none, Ki2MidAbort.aborted) else pure (none, Ki2MidAbort.aborted)
                      | [] => pure (none, Ki2MidAbort.aborted))
                    (fun _ => pure (none, Ki2MidAbort.aborted)) rfl rfl rfl
                    ⟨fun h => absurd h (by decide), fun _ => ⟨rfl, rfl⟩, fun h => absurd h (by decide)⟩
                    hDfP hSitesP (le_trans (le_min hStepLeU hStepLeK) (hTPreBank k hCntPos))
                    (lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left w (le_min hStepLeU hStepLeK)) 1)
                      (hWTPre k hCntPos)) (by pm_omega)
                    hPHandU hPref.rtr hPref.shl hPref.prep1 hPref.d1 hPref.shr hPref.phRet
                    snap (BitCodec.encode kq) rCaps caps_u c_h
                    (fun caps_a c_ab hGA hpcA hMdA hTA => hAbortCoup caps_a c_ab hGA hpcA (hMdA.trans hMdH0) hTA)
                    hFitsu (by have := C.hFitN; unfold Fits at this ⊢; pm_omega)
                    (by rw [packBits_length hw0]; have := wordsFor_mono w hKqFit
                        have := C.hSlotN; have := G_geom.hSlot_fit; have := G_geom.hSlot_lo; pm_omega)
                    (fun _ _ hp a ha => lt_of_lt_of_le (hp.1 a ha) C.hSp0) hPreHalt hGH hpcH hBkH hPhH
                    ((hFrH0 regKiPrimRem (by ki2l_nm)).trans hPRu) (lt_of_le_of_lt hPRLu C.hFitP)
                    (fun cls => (hFrH0 (capReg cls) (by ki2l_nm)).trans (hCapUp cls))
                    (fun i => (hFrH0 (fR (embStage j hr₀ i)) (by ki2l_nm)).trans (hRegsu i))
                    (kiClose_stageMem_write j _ hMemH0 hMemu)
                    (by dsimp [parentReserve, remPot, cdRes, ki2PerPreUnif, ki2PerPreK, kRem', k] at hTimeUp hPotDrop ⊢; pm_omega)
                    (fun outBits c_end rCaps' caps' c_ex hPostH _ _ hTcH hFitsH hFitOutH hGEx hpcEx _
                        hPRH hLeRH hCapH hALH hAPGeH hAPEndH hUnpH hRegsH hMemH hFrH hMemOutH hTimeH => by
                      have hMdEx : c_ex.data.regs regKiMode = 2 :=
                        (ki2_fR hFrH 108 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hMdH0
                      have hSavedEx_reg : ∀ rg, IsSavedBelow j.val rg → c_ex.data.regs rg = c_up.data.regs rg :=
                        fun rg hS => (ki2_saved hFrH hj7 hS).trans (hFrH0 rg (kiClose_isSavedBelow_not_handlePref hj7 hS))
                      have hSavedEx_mem : ∀ addr, IsSavedMemBelow w slotWords j.val addr →
                          c_ex.data.mem addr = c_up.data.mem addr := fun addr hSM =>
                        (hMemOutH addr (isSavedMemBelow_not_stageBank j (le_refl _) hSM)
                          (isSavedMemBelow_not_hub (by pm_omega) hSM)).trans
                          (hMemOutH0 addr (isSavedMemBelow_not_stageBank j (le_refl _) hSM))
                      have hPreEx := ki2PreExit_exec (spec := MPrimGA ℓ Pt) (maxTime := T₁) G_geom j
                        hPHEx hInBank C.hSlotIn C.hSlotN C.hFitN c_ex hGEx hpcEx hFitOutH hALH
                        hAPGeH hAPEndH hUnpH (by
                          rcases outBits with _ | ⟨_ | _, tl⟩
                          · dsimp [parentReserve, cdRes] at hTimeH; pm_omega
                          · dsimp only; split_ifs with hGt
                            · dsimp [parentReserve, cdRes] at hTimeH; pm_omega
                            · have := wordsFor_mono w (show tl.length ≤ tl.length + 1 by pm_omega)
                              simp only [List.length_cons] at hTimeH
                              dsimp [parentReserve, cdRes] at hTimeH; pm_omega
                          · have := wordsFor_mono w (show tl.length ≤ tl.length + 1 by pm_omega)
                            simp only [List.length_cons] at hTimeH
                            dsimp [parentReserve, cdRes] at hTimeH ⊢; pm_omega)
                      rcases outBits with _ | ⟨_ | _, tl⟩
                      · obtain ⟨c_ab, hsAb, hGAb, hpcAb, _, _, hMdAb⟩ := hPreEx; rw [hsAb]
                        exact hAbortCoup caps' c_ab hGAb hpcAb (hMdAb.trans hMdEx)
                          (by dsimp [parentReserve, cdRes] at hTimeH; pm_omega)
                      · by_cases hGt : n < tl.length
                        · simp only [hGt, ↓reduceIte] at hPreEx
                          obtain ⟨c_ab, hsAb, hGAb, hpcAb, _, _, hMdAb⟩ := hPreEx
                          simp only [show ¬ tl.length ≤ n by pm_omega, ↓reduceDIte]; rw [hsAb]
                          exact hAbortCoup caps' c_ab hGAb hpcAb (hMdAb.trans hMdEx)
                            (by dsimp [parentReserve, cdRes] at hTimeH; pm_omega)
                        · simp only [hGt, ↓reduceIte] at hPreEx
                          have hLen : tl.length ≤ n := Nat.le_of_not_lt hGt
                          simp only [hLen, eq_true hPostH.2.1, ↓reduceDIte]
                          obtain ⟨cRet, hsRet, hGRet, hpcRet, hAPRet, hALRet, hUnpRet, hMemOutRet, _, htRet, hFrRet⟩ := hPreEx
                          rw [hsRet]
                          have hPRet : Ki2ParentInv1 (fuel', kRem', rCaps', ⟨c_end.data, c_end.touched⟩) cRet :=
                            ⟨⟨(hFrRet _ (by ki2l_nm)).trans ((ki2_fR hFrH 100 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hFlH),
                              (hFrRet _ (by ki2l_nm)).trans ((ki2_fR hFrH 101 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hR0H),
                              (hFrRet _ (by ki2l_nm)).trans ((ki2_fR hFrH 102 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hR1H),
                              (hFrRet _ (by ki2l_nm)).trans hPRH, by pm_omega, update_sub1_le hR0Lu hR1Lu,
                              update_sub1_le hR0Lu hR1Lu, le_trans hLeRH hPRLu,
                              fun i => (hFrRet _ (by ki2l_nm)).trans (hRegsH i),
                              fun u hu => (hMemOutRet (stageBank w j + u) (Or.inl (by unfold kiInSlot slotBase; pm_omega))).trans (hMemH u hu),
                              hTcH, hFitsH⟩, (hFrRet _ (by ki2l_nm)).trans hMdEx, hPostH.2.2⟩
                          refine hRet ⟨(keyIndGame S).decR kq tl, shortAnsAt_keyInd_of_enc hLen hPostH.2.1⟩
                            tl (fuel', kRem', rCaps', ⟨c_end.data, c_end.touched⟩) caps' cRet
                            (by change BitCodec.encode kq ++ BitCodec.encode ((keyIndGame S).decR kq tl) =
                                  BitCodec.encode kq ++ tl; rw [← hPostH.2.1])
                            hLen hGRet hPRet (fun cls => (hFrRet (capReg cls) (by ki2l_nm)).trans (hCapH cls))
                            hpcRet hALRet (by rw [hAPRet]; exact hUnpRet)
                            (by rw [hAPRet]; unfold kiInSlot slotBase
                                have := Nat.mul_le_mul_right (bankSz w) (show 4 + j.val ≤ 14 by pm_omega); pm_omega)
                            (Or.inr ⟨by rw [hAPRet]; unfold kiInSlot slotBase
                                        have := Nat.mul_le_mul_right slotWords (show 4 + 3 * j.val ≤ 24 by pm_omega); pm_omega,
                              by rw [hAPRet]; unfold kiInSlot slotBase
                                 have := wordsFor_mono w hLen; have := C.hSlotN; have := G_geom.hSlot_fit; pm_omega⟩)
                            (fun rg hS => (hFrRet rg (isSavedBelow_not_mem_of_vals hj7 hS (by ki2l_reg_val))).trans (hSavedEx_reg rg hS))
                            (fun addr hSM => (hMemOutRet addr (Or.inl (kiClose_isSavedMemBelow_lt_inSlot j hj7 hSM))).trans (hSavedEx_mem addr hSM))
                            (by have := wordsFor_mono w (show tl.length ≤ tl.length + 1 by pm_omega)
                                simp only [List.length_cons] at hTimeH; dsimp [parentReserve] at hTimeH ⊢; pm_omega)
                      · obtain ⟨cEnd, hsEnd, hMdEnd, hBakEnd, hOutMemEnd, hFitMemEnd, hTcEnd, _, hFrEnd⟩ := hPreEx
                        rw [hsEnd, simulateQ_pure]; obtain ⟨ch', rem, hDecCh, _⟩ := hPostH.2.1
                        have hTimeEnd : cEnd.time ≤ T₁ :=
                          ramExec_time_le_maxTime (show some (tl, cEnd) ∈ support _ by rw [hsEnd]; simp)
                        refine CoupPureQB4.pure ⟨tl, cEnd, ch', rem, rfl, hTimeEnd, hTcEnd, hDecCh,
                          fun ch hEq => ki2_decode_eq hDecCh hEq, hMdEnd,
                          (hFrEnd regKiRem0 (by ki2l_nm)).trans ((ki2_fR hFrH 101 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hR0H),
                          (hFrEnd regKiRem1 (by ki2l_nm)).trans ((ki2_fR hFrH 102 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hR1H),
                          (hFrEnd regKiPrimRem (by ki2l_nm)).trans hPRH,
                          update_sub1_le hR0Lu hR1Lu, update_sub1_le hR0Lu hR1Lu, le_trans hLeRH hPRLu,
                          fun i => (hFrEnd _ (by ki2l_nm)).trans (hRegsH i),
                          fun u hu => (hOutMemEnd (stageBank w j + u)
                            (Or.inl (by unfold kiBank0BakSlot slotBase; pm_omega))
                            (Or.inl (by unfold hubBuf1Addr; pm_omega))).trans (hMemH u hu),
                          hFitsH, hTcH, hFitMemEnd, hTcEnd, hPostH.2.2, bRem, ctx, c_up, hPausedUp,
                          fun rg hS => (hFrEnd rg (isSavedBelow_not_mem_of_vals hj7 hS (by ki2l_reg_val))).trans (hSavedEx_reg rg hS),
                          fun u hu => (hBakEnd u hu).trans
                            (hSavedEx_mem u (Or.inl (by have := Nat.le_mul_of_pos_left (bankSz w) (show 0 < 4 + j.val by pm_omega); pm_omega))),
                          fun a _ hSM => by
                            have hLtBak : a < kiBank0BakSlot w slotWords := by
                              have := kiClose_isSavedMemBelow_lt_inSlot j hj7 hSM
                              have := C.hSlotIn; unfold kiInSlot kiBank0BakSlot slotBase at *; pm_omega
                            have hNotHub1 : a < hubBuf1Addr w ∨ hubBuf1Addr w + wordsFor w tl.length ≤ a := by
                              rcases isSavedMemBelow_not_hub (by pm_omega) hSM with h1 | h2
                              · exact Or.inl h1
                              · have := wordsFor_mono w (show tl.length ≤ (true :: tl).length by simp)
                                unfold hubBuf2Addr at h2; unfold hubBuf1Addr; pm_omega
                            exact (hOutMemEnd a (Or.inl hLtBak) hNotHub1).trans (hSavedEx_mem a hSM)⟩)
                  convert hRes using 2; funext res rCaps''; cases res <;> rfl)
          (fun b st caps_d c_done hGDone hPDone hCapDone hpcDone _ hIcoAP hDecB hTimeDone => by
            obtain ⟨c_lc, hsLC, hGLC, hpcLC, hBitLC, hMemLC, htLC, hFrLC⟩ :=
              kiClose_doneExit_exec (spec := MPrimGA ℓ Pt) (maxTime := T₁) j G_geom hPDE1 hPDE2
                c_done hGDone hpcDone hIcoAP hDecB (by dsimp [parentReserve, cdRes] at hTimeDone; pm_omega)
            dsimp only [KiSimOut]; rw [hsLC]
            exact hRunChDone b st caps_d c_lc hGLC (hParentFrame1 hPDone hFrLC hMemLC)
              (fun cls => (hFrLC _ (by ki2l_ne)).trans (hCapDone cls))
              hpcLC hBitLC (by dsimp [parentReserve, cdRes] at hTimeDone; pm_omega))
          () (qFuel₁, counts, rCaps₁, ⟨c_i.data, c_i.touched⟩) caps₁ c_sub
          ⟨hGEx0.hZero, hGEx0.hOne, hGEx0.hW, hGEx0.hMemFits, hGEx0.hTouched, hGEx0.hCapsFit⟩
          hSubInitBelow hSubParent0 hCap0 rfl (by rw [hAInLen, unpackWords_zero]; rfl)
          (by dsimp [c_sub, parentReserve] at hTime0 ⊢; pm_omega))
    convert hRes using 2; funext res rCaps₁; cases res <;> rfl
  obtain ⟨J, hJ1, hJ2, hJR⟩ := hCoupRaw
  refine ⟨J, hJ1, hJ2, fun pr hpr => ?_⟩
  obtain ⟨outBits, c_end, ch', rem, hEq1, htE, hTcE, hDecE, hChE, hInvRaw⟩ := hJR pr hpr
  have hSup := mprimStage1Abort_support_props R w n qFuel₁ cExec qPrimR counts (sub.comp ()) x₁ hSubQB
    pr.2 (by rw [← hJ2, support_map]; exact ⟨pr, hpr, rfl⟩)
  refine ⟨outBits, c_end, ch', rem, hEq1, htE, hTcE, hDecE, hChE, hInvRaw, ?_⟩
  rcases pr with ⟨oL, ⟨chO, midO⟩⟩; dsimp only at hSup ⊢
  rcases midO with _ | ⟨_, _, rCaps, _⟩ | ⟨kq, cont, _, rCaps, _⟩
  · trivial
  · exact hSup.2
  · exact ⟨hSup.1.2, hSup.2⟩

end Stage1Exec

/-! ## §4. Stage-2 Execution Coupling (`kiClose2_stage2_exec`) -/

section Stage2Exec

set_option maxHeartbeats 1200000 in
private theorem kiClose2_stage2_exec {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}
    {r_A w slotWords : ℕ} (j : Fin 8) {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    {n qFuel₁ qFuel₂ cExec qInit qCD qRes qFin qPrimR Sp₀ df T₂ : ℕ}
    {counts qPreK qPostK : Fin 2 → ℕ}
    (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256) (hLenPostK : R.tPostK.length = 2)
    (sub : KiInnerSub (G := keyIndSpec S) (kiPrimEnv_shcr ℓ Pt) (fun _ => n) n (fun _ => True)
      Unit r_A w slotWords initP0 j.val)
    (C : Ki2LinkCtx ℓ Pt S r_A w slotWords j initP0 n qFuel₁ qFuel₂ cExec qInit qCD qRes qFin qPrimR
      Sp₀ df counts qPreK qPostK R hr₀ sub)
    (hTResBank : R.tRes ≤ bankSz w)
    (hTPostBank : ∀ k : Fin 2, 0 < counts k → min R.tPost (R.tPostK.getD k.val 0 + ramKindIO w n) ≤ bankSz w)
    (hTFinBank : R.tFin ≤ bankSz w) (hWTRes : w * R.tRes + 1 < 2 ^ w)
    (hWTPost : ∀ k : Fin 2, 0 < counts k → w * min R.tPost (R.tPostK.getD k.val 0 + ramKindIO w n) + 1 < 2 ^ w)
    (hWTFin : w * R.tFin + 1 < 2 ^ w)
    (hSitesR : (advQuerySitesAux 0 R.resumeP).length < 2 ^ w)
    (hSitesP : (advQuerySitesAux 0 R.handlePostP).length < 2 ^ w)
    (hSitesF : (advQuerySitesAux 0 R.finishP).length < 2 ^ w)
    (hDfR : advDispFuel (advQuerySitesAux 0 R.resumeP).length ≤ df)
    (hDfP : advDispFuel (advQuerySitesAux 0 R.handlePostP).length ≤ df)
    (hDfF : advDispFuel (advQuerySitesAux 0 R.finishP).length ≤ df)
    (hTime : ki2Stage2TimeReq w n df qFuel₂ counts R qRes qFin qPostK sub.timeBudget ≤ T₂)
    {mid : Ki2MidAbort ℓ Pt S R.r} {snap : RAMSnapshot (linkRegs rChain r_A)}
    (hInv : Ki2SnapInv j R hr₀ n qFuel₂ qPrimR cExec qRes qFin Sp₀ counts qPostK
      (shcrWire (keyIndGame S)) sub mid snap)
    (x₂ : Bytes × Bytes) (hX₂Len : (BitCodec.encode x₂).length ≤ ramWireMin)
    {c₀ : KiCfg r_A} (hLoad : ramLoad w snap (BitCodec.encode x₂) = some c₀) :
    let p₂ := kiClose2Prog2 w slotWords j R hr₀ sub.codeLen sub.qRetOff sub.numCallers
      sub.mkCode sub.mkRetTargets n qFuel₂ qPrimR cExec
    CoupPure
      (fun o_L o_sem =>
        ∃ (outBits : List Bool) (c_end : KiCfg r_A) (y' : Bytes) (rem : List Bool),
          o_L = some (outBits, c_end) ∧ c_end.time ≤ T₂ ∧ (∀ a ∈ c_end.touched, a < 15 * bankSz w) ∧
          BitCodec.decode (α := Bytes) outBits = some (y', rem) ∧ (∀ y, o_sem = some y → y' = y))
      (KiSimOut (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) w p₂ T₂ c₀)
      (mprimStage2Abort ℓ Pt R w n qFuel₂ mid x₂) := by
  intro p₂; let ws := shcrWire (keyIndGame S)
  let L : KiClose2Layout2 r_A w j R hr₀ sub.codeLen sub.numCallers := {}
  have hj7 := C.hj7; have G_geom := C.G_geom; have hw64 := G_geom.hw_lo; have hw0 : 0 < w := by pm_omega
  have hPow := G_geom.pow_eq; have hj8 := j.isLt
  have hnGe1 : 1 ≤ n := by have := C.hnMin; unfold ramWireMin at this; pm_omega
  obtain ⟨hStageGe4, hStageEnd⟩ := ki_stageBank_bounds (w := w) j
  let Rel2 : Option (List Bool × KiCfg r_A) → Option Bytes → Prop := fun o_L o_sem =>
    ∃ (outBits : List Bool) (c_end : KiCfg r_A) (y' : Bytes) (rem : List Bool),
      o_L = some (outBits, c_end) ∧ c_end.time ≤ T₂ ∧ (∀ a ∈ c_end.touched, a < 15 * bankSz w) ∧
      BitCodec.decode (α := Bytes) outBits = some (y', rem) ∧ (∀ y, o_sem = some y → y' = y)
  obtain ⟨hPref, hPKiBoot, hPResU, hPResEx, hPSub, hPHEnt, hPHandU, hPHEx,
    hPDE1, hPDE2, hPDDef, hPLFin, hPFinU, hPFinEx⟩ :=
    kiClose2Prog2_segments (r_A := r_A) (w := w) (slotWords := slotWords) j R hr₀
      sub.codeLen sub.qRetOff sub.numCallers sub.mkCode sub.mkRetTargets
      sub.hRetLen sub.hCodeLen n qFuel₂ qPrimR cExec
  obtain ⟨hPHFuel, hPHKind, hPHLoadGQ, hPHSet⟩ :=
    progAt_handleEntry j L.handlePostEntryPC L.doneDefaultPC L.abortPC hPHEnt
  have hAbortCoup : ∀ (caps : Fin 4 → ℕ) (c_ab : KiCfg r_A),
      GlobalStateInv w c_ab → c_ab.pc = L.abortPC → c_ab.time + 5 ≤ T₂ →
      CoupPureQB4 (fun cls => liftPred (clsPredTwoSum cls)) Rel2 caps
        (KiSimOut (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) w p₂ T₂ c_ab) (pure none) :=
    fun caps c_ab hGAb hpcAb hTAb => by
      obtain ⟨c_end, hExAb, htEnd, _, hTcEnd, _, _⟩ :=
        kiAbortCode_exec (spec := MPrimGA ℓ Pt) G_geom (le_refl 1) (by decide) hPref.ab c_ab hpcAb hGAb hTAb
      dsimp only [KiSimOut]; rw [hExAb, simulateQ_pure]
      exact CoupPureQB4.pure ⟨[false], c_end, [], [], rfl, by pm_omega, hTcEnd, by decide, fun _ h => by cases h⟩
  have hRunLoadFin : ∀ (b : Bool) (rCaps : Fin 4 → ℕ) (snapR : RAMSnapshot R.r)
      (caps : Fin 4 → ℕ) (c_lf : KiCfg r_A),
      GlobalStateInv w c_lf → c_lf.pc = L.loadFinPC →
      c_lf.data.regs regKiPrimRem = rCaps 0 → rCaps 0 ≤ qPrimR →
      c_lf.data.regs (sBit j) = (if b then 1 else 0) →
      (∀ cls : Fin 4, c_lf.data.regs (capReg cls) = caps cls) →
      (∀ i : Fin R.r, c_lf.data.regs (fR (embStage j hr₀ i)) = snapR.data.regs i) →
      (∀ u < bankSz w, c_lf.data.mem (stageBank w j + u) = snapR.data.mem u) →
      c_lf.data.mem (kiInSlot w slotWords) = (BitCodec.encode x₂).length →
      unpackWords w c_lf.data.mem (kiInSlot w slotWords + 1) (BitCodec.encode x₂).length = BitCodec.encode x₂ →
      RAMDataFits w snapR.data →
      RAMPhaseHaltsAt primSpec w RAMMacros.none R.finishP R.tFin qFin Sp₀ primAnsBudget
        (fun outBits snap' => (∀ a ∈ snap'.touched, a < Sp₀) ∧
          (∃ out tail, ws.cOut.decode outBits = some (out, tail)))
        snapR (b :: BitCodec.encode x₂) →
      c_lf.time + 11 * wordsFor w ramWireMin + 12 * R.tFin + (85 + 2 * df) * qFin + 57 ≤ T₂ →
      CoupPureQB4 (fun cls => liftPred (clsPredTwoSum cls)) Rel2 caps
        (KiSimOut (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) w p₂ T₂ c_lf)
        (evalPhaseAbort ki2SrcCls (ki2SimSrc ℓ Pt) (pure none)
          (fun res _ => match res with | none => pure none | some (outBits, _) => pure (some (decodeOrDefault [] outBits)))
          (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
            (ramRunPhase (spec := primSpec) w RAMMacros.none R.finishP R.tFin snapR (b :: BitCodec.encode x₂)))
          rCaps) := fun b rCaps snapR caps c_lf hGLF hpcLF hPR hPRLe hSBit hCapLF hRegs hMem hInLen hInBits hFitsR hFinHalt hTimeLF => by
    have hWfX2 := wordsFor_mono w hX₂Len
    obtain ⟨c_f, hsLF, hGF, hpcF, hBkF, hPhF, hMemF, _, htF, hFrF⟩ :=
      ki2LoadFin_exec (spec := MPrimGA ℓ Pt) (maxTime := T₂) G_geom j hPLFin C.hInBank2 C.hSlotIn
        c_lf hGLF hpcLF hSBit hX₂Len hInLen hInBits (by pm_omega)
    dsimp only [KiSimOut]; rw [hsLF]
    have hRes := ki2Phase_exec ℓ Pt (r_A := r_A) (maxTime := T₂) j G_geom hr₀ (p := p₂)
      L.rCallPC L.dPC₁ L.afterD1 L.phaseRetPC L.abortPC L.resumePC L.handlePostPC L.finPC
      R.resumeP R.handlePostP R.finishP 2 R.finishP L.finPC L.finExitPC R.tFin qFin Sp₀ df 25 _
      Rel2 (pure none) (fun outBits _ _ => pure (some (decodeOrDefault [] outBits))) (fun _ => pure none)
      rfl rfl rfl ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ⟨rfl, rfl⟩⟩
      hDfF hSitesF hTFinBank hWTFin (by pm_omega)
      hPFinU hPref.rtr hPref.shl hPref.prep1 hPref.d1 hPref.shr hPref.phRet
      snapR (b :: BitCodec.encode x₂) rCaps caps c_f
      (fun caps_a c_ab hGA hpcA _ hTA => hAbortCoup caps_a c_ab hGA hpcA hTA)
      hFitsR (ki2_fits_of_le_ramWireMin hw64 (by simp only [List.length_cons]; pm_omega))
      (by rw [packBits_length hw0, List.length_cons]
          have := wordsFor_succ hw0 (BitCodec.encode x₂).length
          have := wordsFor_ge hw0 (BitCodec.encode x₂).length; have := C.hInBank2; pm_omega)
      (fun _ _ hp a ha => lt_of_lt_of_le (hp.1 a ha) C.hSp0) hFinHalt hGF hpcF hBkF hPhF
      ((hFrF regKiPrimRem (by ki2l_nm)).trans hPR) (by have := C.hFitP; unfold Fits at this ⊢; pm_omega)
      (fun cls => (hFrF (capReg cls) (by ki2l_nm)).trans (hCapLF cls))
      (fun i => (hFrF (fR (embStage j hr₀ i)) (by ki2l_nm)).trans (hRegs i))
      (kiClose_stageMem_writeAt j _ hMemF hMem) (by pm_omega)
      (fun outBits _ _ _ c_ex hPostEx _ _ _ _ _ hGEx hpcEx _ _ _ _ hALEx _ hAPEnd hUnpEx _ _ _ _ hTimeEx => by
        have hpH := hPFinEx 0 (by simp); simp only [Nat.add_zero] at hpH
        obtain ⟨cEnd, hsH, _, hHaltTime, hTcEnd⟩ :=
          kiClose_haltRegAPtr_exec (spec := MPrimGA ℓ Pt) (maxTime := T₂) j G_geom (c_ex := c_ex)
            (by rw [hpcEx]; exact hpH) hGEx hALEx hAPEnd hUnpEx (by pm_omega)
        rw [hsH, simulateQ_pure]; obtain ⟨out', rem, hDecO⟩ := hPostEx.2
        exact CoupPureQB4.pure ⟨outBits, cEnd, out', rem, rfl, hHaltTime, hTcEnd, hDecO,
          fun y hEq => ki2_decode_eq hDecO hEq⟩)
    convert hRes using 2; funext res _; cases res <;> rfl
  refine (?_ : CoupPureQB4 (fun cls => liftPred (clsPredTwoSum cls)) Rel2
      ![qPrimR + cExec, cExec, 0, 0] _ _)
    (isQueryBoundP_mprimStage2Abort ℓ Pt R w n qFuel₂ cExec mid x₂ ![qPrimR + cExec, cExec, 0, 0] (by
      rcases mid with _ | ⟨_, _, rCaps, _⟩ | ⟨kq, cont, _, rCaps, _⟩
      · trivial
      · intro cls; obtain ⟨⟨_, _, _, hPRLe, _⟩, hR1, hR2, hR3⟩ := hInv
        fin_cases cls <;> (simp [hR1, hR2, hR3]; try pm_omega)
      · obtain ⟨⟨_, _, _, _, _, _, hPRLe, _⟩, ⟨hR1, hR2, hR3⟩, hContQB⟩ := hInv
        exact ⟨fun cls => by fin_cases cls <;> (simp [hR1, hR2, hR3]; try pm_omega), hContQB⟩))
  rcases mid with _ | ⟨b, kRem, rCaps, snapR⟩ | ⟨kq, cont, kRem, rCaps, snapR⟩
  · obtain ⟨⟨hMode, hSnapMem, hSnapTc⟩, _⟩ := hInv
    have hBoot := ki2Boot2_exec (spec := MPrimGA ℓ Pt) (maxTime := T₂) j G_geom hPref.bootHdr hPref.seg0 hPKiBoot
      C.hFitQF2 C.hFitCap0 C.hFitCap1 (by have := C.hInBank2; pm_omega) C.hSlotIn hSnapMem hSnapTc hX₂Len hLoad
      (by unfold ki2Stage2TimeReq at hTime; pm_omega)
    rw [hMode] at hBoot; obtain ⟨c_ab, hsBoot, hGAb, hpcAb, _, htAb⟩ := hBoot
    dsimp only [KiSimOut]; rw [hsBoot]
    exact hAbortCoup _ c_ab hGAb hpcAb (by unfold ki2Stage2TimeReq at hTime; pm_omega)
  · obtain ⟨⟨hMode, hSBit, hPR, hPRLe, hRegs, hMem, hFitsR, _, hSnapMem, hSnapTc, hDoneH⟩, _⟩ := hInv
    have hBoot := ki2Boot2_exec (spec := MPrimGA ℓ Pt) (maxTime := T₂) j G_geom hPref.bootHdr hPref.seg0 hPKiBoot
      C.hFitQF2 C.hFitCap0 C.hFitCap1 (by have := C.hInBank2; pm_omega) C.hSlotIn hSnapMem hSnapTc hX₂Len hLoad
      (by unfold ki2Stage2TimeReq at hTime; pm_omega)
    rw [hMode] at hBoot
    obtain ⟨c_lf, hsBoot, hGLF, hpcLF, _, htLF, _, hCapLF, hInLen, hInBits, hMemPres, hRegPres⟩ := hBoot
    have hFinHalt : RAMPhaseHaltsAt primSpec w RAMMacros.none R.finishP R.tFin qFin Sp₀ primAnsBudget
        (fun outBits snap' => (∀ a ∈ snap'.touched, a < Sp₀) ∧
          (∃ out tail, ws.cOut.decode outBits = some (out, tail)))
        snapR (b :: BitCodec.encode x₂) :=
      hDoneH x₂ (le_trans hX₂Len (by have := C.hnMin; unfold keyIndNIO; pm_omega))
    dsimp only [KiSimOut]; rw [hsBoot]
    exact hRunLoadFin b rCaps snapR _ c_lf hGLF hpcLF
      ((hRegPres regKiPrimRem (by ki2l_nm)).trans hPR) hPRLe
      ((hRegPres (sBit j) (by ki2l_nm)).trans hSBit) hCapLF
      (fun i => (hRegPres (fR (embStage j hr₀ i)) (by ki2l_nm)).trans (hRegs i))
      (fun u hu => (hMemPres (stageBank w j + u) (by have := C.hInBank2; pm_omega)
        (Or.inl (by unfold kiInSlot slotBase; pm_omega))).trans (hMem u hu))
      hInLen hInBits hFitsR hFinHalt (by unfold ki2Stage2TimeReq at hTime; pm_omega)
  · obtain ⟨⟨hMode, hR0, hR1, hPR, hR0Le, hR1Le, hPRLe, hRegs, hMem, hFitsR, _,
      hSnapMem, hSnapTc, hPausedH, bRem, ctx, c_up, hPausedUp, hSavedReg, hBakMem, hSavedMemHi⟩, _⟩ := hInv
    have hBRemLe : bRem ≤ sub.timeBudget := sub.pausedBRem_le hPausedUp
    have hBoot := ki2Boot2_exec (spec := MPrimGA ℓ Pt) (maxTime := T₂) j G_geom hPref.bootHdr hPref.seg0 hPKiBoot
      C.hFitQF2 C.hFitCap0 C.hFitCap1 (by have := C.hInBank2; pm_omega) C.hSlotIn hSnapMem hSnapTc hX₂Len hLoad
      (by unfold ki2Stage2TimeReq at hTime; pm_omega)
    rw [hMode] at hBoot
    obtain ⟨c_res, hsBoot, hGRes, hpcRes0, _, htRes, hFlB, hBkB, hPhB, hCapB,
      hInLenB, hInBitsB, hBank0Rest, hStageRest, hMemOutB, hRegPresB⟩ := hBoot
    have hSavedB_reg : ∀ rg, IsSavedBelow j.val rg → c_res.data.regs rg = c_up.data.regs rg :=
      fun rg hS => (hRegPresB rg (isSavedBelow_not_mem_of_vals hj7 hS (by ki2l_reg_val))).trans (hSavedReg rg hS)
    have hSavedB_mem : ∀ a, IsSavedMemBelow w slotWords j.val a → c_res.data.mem a = c_up.data.mem a := fun a hSM => by
      by_cases hLo : a < 1 + wordsFor w ramWireMin
      · exact (hBank0Rest a hLo).trans (hBakMem a hLo)
      · exact (hMemOutB a (by pm_omega) (isSavedMemBelow_not_stageBank j (le_refl _) hSM)
          (Or.inl (kiClose_isSavedMemBelow_lt_inSlot j hj7 hSM))).trans (hSavedMemHi a (by pm_omega) hSM)
    have hResHalt : RAMPhaseHaltsAt primSpec w RAMMacros.none R.resumeP R.tRes qRes Sp₀ primAnsBudget
        (fun respBits snap₁ => (∀ a ∈ snap₁.touched, a < Sp₀) ∧
          respBits = BitCodec.encode ((keyIndGame S).decR kq respBits) ∧
          RAMStage2PostLoopHaltsByKind ws R w RAMMacros.none 2 qPostK qFin n Sp₀ primAnsBudget x₂ qFuel₂ kRem snap₁)
        snapR (BitCodec.encode x₂) :=
      hPausedH x₂ (le_trans hX₂Len (by have := C.hnMin; unfold keyIndNIO; pm_omega))
    have hHubCtx := kiClose_hubCtx_mk (by decide) (T := T₂) G_geom (sub.hRetLen L.subBasePC)
      C.hSubCallFit hPref.d0 hPref.hub
    let finRes := 11 * wordsFor w ramWireMin + 12 * R.tFin + (85 + 2 * df) * qFin + 80
    let remPot : ℕ → (Fin 2 → ℕ) → ℕ := fun fuel rem =>
      min (fuel * ki2PerPostUnif w n df R.tPost (qPostK 0) (qPostK 1))
        (rem 0 * ki2PerPostK w n df R qPostK 0 + rem 1 * ki2PerPostK w n df R qPostK 1)
    let parentReserve : Ki2LoopState R.r → ℕ := fun st => remPot st.1 st.2.1 + finRes
    let Ki2ParentInv2 : Ki2LoopState R.r → KiCfg r_A → Prop := fun st c =>
      KiCloseParentCore w qFuel₂ qPrimR counts j hr₀ st c ∧
      c.data.mem (kiInSlot w slotWords) = (BitCodec.encode x₂).length ∧
      unpackWords w c.data.mem (kiInSlot w slotWords + 1) (BitCodec.encode x₂).length = BitCodec.encode x₂ ∧
      RAMStage2PostLoopHaltsByKind ws R w RAMMacros.none 2 qPostK qFin n Sp₀ primAnsBudget x₂ st.1 st.2.1 st.2.2.2
    have hParentPres2 : ∀ {st : Ki2LoopState R.r} {c₁ c₂ : KiCfg r_A},
        Ki2ParentInv2 st c₁ → (∀ rg, KiSavedAbove j.val rg → c₂.data.regs rg = c₁.data.regs rg) →
        (∀ addr, IsSavedMemAbove w slotWords j.val addr → c₂.data.mem addr = c₁.data.mem addr) →
        Ki2ParentInv2 st c₂ := fun hP hRg hMm => by
      have hInSlotAbove : ∀ u < 1 + wordsFor w (BitCodec.encode x₂).length,
          IsSavedMemAbove w slotWords j.val (kiInSlot w slotWords + u) := fun u hu => by
        right; right
        have := Nat.mul_le_mul_right slotWords (show 4 + 3 * j.val ≤ 24 by pm_omega)
        have := wordsFor_mono w hX₂Len; have := C.hSlotIn; have := G_geom.hSlot_fit
        unfold kiInSlot slotBase; pm_omega
      exact ⟨hP.1.of_savedAbove hj7 hRg hMm,
        (hMm (kiInSlot w slotWords) (by simpa using hInSlotAbove 0 (by pm_omega))).trans hP.2.1,
        (unpackWords_congr w (kiInSlot w slotWords + 1) (BitCodec.encode x₂).length fun u hu =>
          hMm (kiInSlot w slotWords + 1 + u) (by simpa [Nat.add_assoc] using hInSlotAbove (1 + u) (by pm_omega))).trans
          hP.2.2.1, hP.2.2.2⟩
    dsimp only [KiSimOut]; rw [hsBoot]; dsimp only [mprimStage2Abort]
    have hRes := ki2Phase_exec ℓ Pt (r_A := r_A) (maxTime := T₂) j G_geom hr₀ (p := p₂)
      L.rCallPC L.dPC₁ L.afterD1 L.phaseRetPC L.abortPC L.resumePC L.handlePostPC L.finPC
      R.resumeP R.handlePostP R.finishP 0 R.resumeP L.resumePC L.resumeExitPC R.tRes qRes Sp₀ df
      (bRem + parentReserve (qFuel₂, kRem, rCaps, snapR) + 30) _ Rel2 (pure none)
      (fun respBits c_res_end rCaps₁ => if hLen : respBits.length ≤ n then
        if hCan : respBits = BitCodec.encode ((keyIndGame S).decR kq respBits) then
          kiFold (kiPrimEnv_shcr ℓ Pt).simMPrim (ki2PostStepAbort ℓ Pt R w n x₂) (ki2FinishAbort ℓ Pt R w x₂)
            (cont ((keyIndGame S).decR kq respBits)) (qFuel₂, kRem, rCaps₁, ⟨c_res_end.data, c_res_end.touched⟩)
        else pure none else pure none)
      (fun _ => pure none) rfl rfl rfl
      ⟨fun _ => ⟨rfl, rfl⟩, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      hDfR hSitesR hTResBank hWTRes (by pm_omega)
      hPResU hPref.rtr hPref.shl hPref.prep1 hPref.d1 hPref.shr hPref.phRet
      snapR (BitCodec.encode x₂) rCaps ![qPrimR + cExec, cExec, 0, 0] c_res
      (fun caps_a c_ab hGA hpcA _ hTA => hAbortCoup caps_a c_ab hGA hpcA hTA)
      hFitsR (ki2_fits_of_le_ramWireMin hw64 (by pm_omega))
      (by rw [packBits_length hw0]; have := wordsFor_mono w hX₂Len; have := C.hInBank2; pm_omega)
      (fun _ _ hp a ha => lt_of_lt_of_le (hp.1 a ha) C.hSp0) hResHalt hGRes hpcRes0 hBkB hPhB
      ((hRegPresB regKiPrimRem (by ki2l_nm)).trans hPR) (by have := C.hFitP; unfold Fits at this ⊢; pm_omega) hCapB
      (fun i => (hRegPresB (fR (embStage j hr₀ i)) (by ki2l_nm)).trans (hRegs i))
      (kiClose_stageMem_write j _ hStageRest hMem)
      (by dsimp [parentReserve, remPot, finRes]
          have := Nat.mul_le_mul_right (ki2PerPostK w n df R qPostK 0) hR0Le
          have := Nat.mul_le_mul_right (ki2PerPostK w n df R qPostK 1) hR1Le
          have hMinLe : min (qFuel₂ * ki2PerPostUnif w n df R.tPost (qPostK 0) (qPostK 1))
              (kRem 0 * ki2PerPostK w n df R qPostK 0 + kRem 1 * ki2PerPostK w n df R qPostK 1) ≤
              min (qFuel₂ * ki2PerPostUnif w n df R.tPost (qPostK 0) (qPostK 1))
                (counts 0 * ki2PerPostK w n df R qPostK 0 + counts 1 * ki2PerPostK w n df R qPostK 1) :=
            le_min (Nat.min_le_left _ _) (le_trans (Nat.min_le_right _ _) (by pm_omega))
          unfold ki2Stage2TimeReq at hTime; pm_omega)
      (fun respBits c_r1 rCaps₁ caps₁ c_ex0 hPostR _ _ hTcR1 hFitsR1 _ hGEx0 hpcEx0 _
          hPR_0 hLeR0 hCap0 hAL0 hAPGe0 hAPEnd0 hUnp0 hRegs0 hMem0 hFr0 hMemOut0 hTime0 => by
        have hCLJ := kiClose_checkLenJump_exec (spec := MPrimGA ℓ Pt) (maxTime := T₂) hPResEx C.hFitN
          c_ex0 hGEx0 hpcEx0 hAL0 (by pm_omega)
        by_cases hLen : respBits.length ≤ n
        · simp only [hLen, ↓reduceIte] at hCLJ
          obtain ⟨cRet0, hsRet0, hGRet0, hpcRet0, hMemRet0, htRet0, hFrRet0⟩ := hCLJ
          simp only [hLen, eq_true hPostR.2.1, ↓reduceDIte]; rw [hsRet0]
          have hInSlotMem0 : ∀ u < 1 + wordsFor w (BitCodec.encode x₂).length,
              cRet0.data.mem (kiInSlot w slotWords + u) = c_res.data.mem (kiInSlot w slotWords + u) := fun u _ => by
            rw [hMemRet0]
            exact hMemOut0 (kiInSlot w slotWords + u) (Or.inr (by unfold kiInSlot slotBase; pm_omega))
              (Or.inr (by unfold kiInSlot slotBase hubBuf2Addr; pm_omega))
          have hPRet0 : Ki2ParentInv2 (qFuel₂, kRem, rCaps₁, ⟨c_r1.data, c_r1.touched⟩) cRet0 :=
            ⟨⟨(hFrRet0 _ (by ki2l_ne)).trans ((ki2_fR hFr0 100 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hFlB),
              (hFrRet0 _ (by ki2l_ne)).trans ((ki2_fR hFr0 101 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hRegPresB regKiRem0 (by ki2l_nm)).trans hR0)),
              (hFrRet0 _ (by ki2l_ne)).trans ((ki2_fR hFr0 102 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hRegPresB regKiRem1 (by ki2l_nm)).trans hR1)),
              (hFrRet0 _ (by ki2l_ne)).trans hPR_0, le_refl _, hR0Le, hR1Le, le_trans hLeR0 hPRLe,
              fun i => (hFrRet0 _ (by ki2l_ne)).trans (hRegs0 i),
              fun u hu => by rw [hMemRet0]; exact hMem0 u hu, hTcR1, hFitsR1⟩,
             (by have h0 := hInSlotMem0 0 (by pm_omega); simp only [Nat.add_zero] at h0; exact h0.trans hInLenB),
             (unpackWords_congr w (kiInSlot w slotWords + 1) (BitCodec.encode x₂).length fun u hu =>
               by simpa [Nat.add_assoc] using hInSlotMem0 (1 + u) (by pm_omega)).trans hInBitsB,
             hPostR.2.2⟩
          have hPausedRet0 : sub.pausedInv kq cont bRem ctx cRet0 :=
            sub.pausedInv_ext hPausedUp
              (fun rg hS => (hFrRet0 rg (isSavedBelow_ne_sys hS 16 (by decide))).trans ((ki2_saved hFr0 hj7 hS).trans (hSavedB_reg rg hS)))
              (fun addr hSM => by
                rw [hMemRet0]
                exact (hMemOut0 addr (isSavedMemBelow_not_stageBank j (le_refl _) hSM)
                  (isSavedMemBelow_not_hub (by pm_omega) hSM)).trans (hSavedB_mem addr hSM))
          refine sub.execResume (extraRets := []) (p := p₂) (maxTime := T₂)
            (abortPC := L.abortPC) (dPC := L.dPC₀) (faultPC := L.abortPC)
            (basePC := L.subBasePC) (qUpPC := L.handlePostEntryPC) (hDonePC := L.doneEntryPC)
            (modeSpec_twoSum primSpec (sessPrimSpec ℓ Pt) hw0) hHubCtx (by simpa using C.hSubCallFit)
            (by dsimp only [kiPrimEnv_shcr, L]; exact hPSub) Rel2 parentReserve Ki2ParentInv2 hParentPres2
            (ki2PostStepAbort ℓ Pt R w n x₂) (ki2FinishAbort ℓ Pt R w x₂)
            (fun kq' cont' st caps_u bRem' ctx' c_up' K_after _ hKqFit hGUp hPUp _ hCapUp
                hpcUp hOPUp hOLUp hUnpUp hTimeUp hRet => by
              rcases st with ⟨fuel, rem, rCaps', snap'⟩
              obtain ⟨⟨hFlu, hR0u, hR1u, hPRu, hFlLu, hR0Lu, hR1Lu, hPRLu, hRegsu, hMemu, hTcu, hFitsu⟩,
                hInLenu, hInBitsu, hLoopu⟩ := hPUp
              cases fuel with
              | zero =>
                  dsimp only [ki2PostStepAbort, ki2FinishAbort]
                  obtain ⟨c_lf, hsLF, hGLF, hpcLF, hBitLF, hMemLF, htLF, hFrLF⟩ :=
                    kiClose_fuel0_exec (spec := MPrimGA ℓ Pt) (maxTime := T₂) j hPHFuel hPDDef (by dsimp [L])
                      c_up' hGUp hpcUp hFlu (by dsimp [parentReserve, finRes] at hTimeUp; pm_omega)
                  have hFinH : RAMPhaseHaltsAt primSpec w RAMMacros.none R.finishP R.tFin qFin Sp₀ primAnsBudget
                      (fun outBits snap'' => (∀ a ∈ snap''.touched, a < Sp₀) ∧
                        (∃ out tail, ws.cOut.decode outBits = some (out, tail)))
                      snap' (false :: BitCodec.encode x₂) :=
                    hLoopu false (by change [false].length ≤ n; simp; exact hnGe1)
                  dsimp only [KiSimOut]; rw [hsLF]
                  exact hRunLoadFin false rCaps' snap' caps_u c_lf hGLF hpcLF
                    ((hFrLF _ (by ki2l_ne)).trans hPRu) hPRLu hBitLF
                    (fun cls => (hFrLF _ (by ki2l_ne)).trans (hCapUp cls))
                    (fun i => (hFrLF _ (by ki2l_ne)).trans (hRegsu i))
                    (fun u hu => by rw [hMemLF]; exact hMemu u hu) (by rw [hMemLF]; exact hInLenu)
                    (by rw [hMemLF]; exact hInBitsu) hFitsu hFinH
                    (by dsimp [parentReserve, finRes] at hTimeUp; pm_omega)
              | succ fuel' =>
                  dsimp only [ki2PostStepAbort]
                  have hPrefH := kiClose_handlePrefix_exec (spec := MPrimGA ℓ Pt) (maxTime := T₂) (counts := counts)
                    j G_geom hPHFuel hPHKind hPHLoadGQ hPHSet (by dsimp [L]) C.hSlotN C.hFitN C.hFitQF2
                    C.hFitC0 C.hFitC1 hKqFit hFlLu hR0Lu hR1Lu c_up' hGUp hpcUp hFlu hR0u hR1u hOPUp hOLUp hUnpUp
                    (by dsimp [parentReserve, finRes] at hTimeUp; pm_omega)
                    (fun hPos => by
                      have hPD := kiClose_potDrop (w := w) (n := n) (df := df) (tStep := R.tPost)
                        (tK := R.tPostK) (qK := qPostK) (cF := 1) (fuel' := fuel') (kRem := rem) hLenPostK hKqFit hPos
                      simp only [Nat.one_mul] at hPD
                      dsimp [parentReserve, remPot, finRes, ki2PerPostUnif, ki2PerPostK] at hTimeUp hPD; pm_omega)
                  split_ifs with hKZ
                  · simp only [hKZ, ↓reduceIte] at hPrefH
                    obtain ⟨c_ab, hsAb, hGAb, hpcAb, _, _⟩ := hPrefH
                    dsimp only [KiSimOut]; rw [hsAb]
                    exact hAbortCoup caps_u c_ab hGAb hpcAb (by dsimp [parentReserve, finRes] at hTimeUp; pm_omega)
                  · simp only [hKZ, ↓reduceIte] at hPrefH
                    obtain ⟨c_h, hsH, hGH, hpcH, htH, hBkH, hPhH, hFlH, hR0H, hR1H, hMemH0, hMemOutH0, hFrH0⟩ := hPrefH
                    let k := keyIndQueryKind kq'; let rem' := Function.update rem k (rem k - 1)
                    have hPotDrop := kiClose_potDrop (w := w) (n := n) (df := df) (tStep := R.tPost)
                      (tK := R.tPostK) (qK := qPostK) (cF := 1) (fuel' := fuel') (kRem := rem) hLenPostK hKqFit hKZ
                    simp only [Nat.one_mul] at hPotDrop
                    have hStepLeU := stepFuel_le_tStep w R.tPost R.tPostK (keyIndGame S) kq'
                    have hStepLeK := stepFuel_le_perKind2 R.tPost R.tPostK w n hLenPostK hKqFit
                    have hCntPos := kiClose_cntPos_of_rem hR0Lu hR1Lu hKZ
                    have hPostHalt : RAMPhaseHaltsAt primSpec w RAMMacros.none R.handlePostP
                        (stepFuel w R.tPost R.tPostK (keyIndGame S) kq') (qPostK k) Sp₀ primAnsBudget
                        (fun outBits snap'' => (∀ a ∈ snap''.touched, a < Sp₀) ∧
                          outBits = BitCodec.encode ((keyIndGame S).decR kq' outBits) ∧
                          RAMStage2PostLoopHaltsByKind ws R w RAMMacros.none 2 qPostK qFin n Sp₀ primAnsBudget
                            x₂ fuel' rem' snap'') snap' (BitCodec.encode kq') :=
                      hLoopu.2 kq' k rfl (by dsimp only [k]; pm_omega) hKqFit
                    dsimp only [KiSimOut]; rw [hsH]
                    have hRes := ki2Phase_exec ℓ Pt (r_A := r_A) (maxTime := T₂) j G_geom hr₀ (p := p₂)
                      L.rCallPC L.dPC₁ L.afterD1 L.phaseRetPC L.abortPC L.resumePC L.handlePostPC L.finPC
                      R.resumeP R.handlePostP R.finishP 1 R.handlePostP L.handlePostPC L.handlePostExitPC
                      (stepFuel w R.tPost R.tPostK (keyIndGame S) kq') (qPostK k) Sp₀ df
                      (bRem' + parentReserve (fuel', rem', rCaps', snap') + 25) _ Rel2 (pure none)
                      (fun outBits c_end rCaps'' => if hLen' : outBits.length ≤ n then
                        if hCan' : outBits = BitCodec.encode ((keyIndGame S).decR kq' outBits) then
                          K_after ⟨(keyIndGame S).decR kq' outBits, shortAnsAt_keyInd_of_enc hLen' hCan'⟩
                            (fuel', rem', rCaps'', ⟨c_end.data, c_end.touched⟩)
                        else pure none else pure none)
                      (fun _ => pure none) rfl rfl rfl
                      ⟨fun h => absurd h (by decide), fun _ => ⟨rfl, rfl⟩, fun h => absurd h (by decide)⟩
                      hDfP hSitesP (le_trans (le_min hStepLeU hStepLeK) (hTPostBank k hCntPos))
                      (lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left w (le_min hStepLeU hStepLeK)) 1)
                        (hWTPost k hCntPos)) (by pm_omega)
                      hPHandU hPref.rtr hPref.shl hPref.prep1 hPref.d1 hPref.shr hPref.phRet
                      snap' (BitCodec.encode kq') rCaps' caps_u c_h
                      (fun caps_a c_ab hGA hpcA _ hTA => hAbortCoup caps_a c_ab hGA hpcA hTA)
                      hFitsu (by have := C.hFitN; unfold Fits at this ⊢; pm_omega)
                      (by rw [packBits_length hw0]; have := wordsFor_mono w hKqFit
                          have := C.hSlotN; have := G_geom.hSlot_fit; have := G_geom.hSlot_lo; pm_omega)
                      (fun _ _ hp a ha => lt_of_lt_of_le (hp.1 a ha) C.hSp0) hPostHalt hGH hpcH hBkH hPhH
                      ((hFrH0 regKiPrimRem (by ki2l_nm)).trans hPRu) (lt_of_le_of_lt hPRLu C.hFitP)
                      (fun cls => (hFrH0 (capReg cls) (by ki2l_nm)).trans (hCapUp cls))
                      (fun i => (hFrH0 (fR (embStage j hr₀ i)) (by ki2l_nm)).trans (hRegsu i))
                      (kiClose_stageMem_write j _ hMemH0 hMemu)
                      (by dsimp [parentReserve, remPot, finRes, ki2PerPostUnif, ki2PerPostK, rem', k] at hTimeUp hPotDrop ⊢; pm_omega)
                      (fun outBits c_end rCaps'' caps' c_ex hPostH _ _ hTcH hFitsH _ hGEx hpcEx _
                          hPRH hLeRH hCapH hALH hAPGeH hAPEndH hUnpH hRegsH hMemH hFrH hMemOutH hTimeH => by
                        have hCLJ' := kiClose_checkLenJump_exec (spec := MPrimGA ℓ Pt) (maxTime := T₂)
                          hPHEx C.hFitN c_ex hGEx hpcEx hALH (by pm_omega)
                        by_cases hLen' : outBits.length ≤ n
                        · simp only [hLen', ↓reduceIte] at hCLJ'
                          obtain ⟨cRet, hsRet, hGRet, hpcRet, hMemRet, htRet, hFrRet⟩ := hCLJ'
                          simp only [hLen', eq_true hPostH.2.1, ↓reduceDIte]; rw [hsRet]
                          have hInSlotEx : ∀ u < 1 + wordsFor w (BitCodec.encode x₂).length,
                              cRet.data.mem (kiInSlot w slotWords + u) = c_up'.data.mem (kiInSlot w slotWords + u) := fun u _ => by
                            rw [hMemRet, hMemOutH (kiInSlot w slotWords + u)
                              (Or.inr (by unfold kiInSlot slotBase; pm_omega))
                              (Or.inr (by unfold kiInSlot slotBase hubBuf2Addr; pm_omega))]
                            exact hMemOutH0 (kiInSlot w slotWords + u) (Or.inr (by unfold kiInSlot slotBase; pm_omega))
                          have hPRet : Ki2ParentInv2 (fuel', rem', rCaps'', ⟨c_end.data, c_end.touched⟩) cRet :=
                            ⟨⟨(hFrRet _ (by ki2l_ne)).trans ((ki2_fR hFrH 100 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hFlH),
                              (hFrRet _ (by ki2l_ne)).trans ((ki2_fR hFrH 101 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hR0H),
                              (hFrRet _ (by ki2l_ne)).trans ((ki2_fR hFrH 102 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hR1H),
                              (hFrRet _ (by ki2l_ne)).trans hPRH, by pm_omega, update_sub1_le hR0Lu hR1Lu,
                              update_sub1_le hR0Lu hR1Lu, le_trans hLeRH hPRLu,
                              fun i => (hFrRet _ (by ki2l_ne)).trans (hRegsH i),
                              fun u hu => by rw [hMemRet]; exact hMemH u hu, hTcH, hFitsH⟩,
                             (by have h0 := hInSlotEx 0 (by pm_omega); simp only [Nat.add_zero] at h0; exact h0.trans hInLenu),
                             (unpackWords_congr w (kiInSlot w slotWords + 1) (BitCodec.encode x₂).length fun u hu =>
                               by simpa [Nat.add_assoc] using hInSlotEx (1 + u) (by pm_omega)).trans hInBitsu,
                             hPostH.2.2⟩
                          refine hRet ⟨(keyIndGame S).decR kq' outBits, shortAnsAt_keyInd_of_enc hLen' hPostH.2.1⟩
                            outBits (fuel', rem', rCaps'', ⟨c_end.data, c_end.touched⟩) caps' cRet
                            (by change BitCodec.encode kq' ++ BitCodec.encode ((keyIndGame S).decR kq' outBits) =
                                  BitCodec.encode kq' ++ outBits; rw [← hPostH.2.1])
                            hLen' hGRet hPRet (fun cls => (hFrRet _ (by ki2l_ne)).trans (hCapH cls))
                            hpcRet ((hFrRet _ (by ki2l_ne)).trans hALH)
                            (by rw [hMemRet, hFrRet _ (by ki2l_ne)]; exact hUnpH)
                            (by rw [hFrRet _ (by ki2l_ne)]; exact hAPGeH)
                            (Or.inl (by rw [hFrRet _ (by ki2l_ne)]; pm_omega))
                            (fun rg hS => (hFrRet rg (isSavedBelow_ne_sys hS 16 (by decide))).trans
                              ((ki2_saved hFrH hj7 hS).trans (hFrH0 rg (kiClose_isSavedBelow_not_handlePref hj7 hS))))
                            (fun addr hSM => by
                              rw [hMemRet]
                              exact (hMemOutH addr (isSavedMemBelow_not_stageBank j (le_refl _) hSM)
                                (isSavedMemBelow_not_hub (by pm_omega) hSM)).trans
                                (hMemOutH0 addr (isSavedMemBelow_not_stageBank j (le_refl _) hSM)))
                            (by dsimp [parentReserve] at hTimeH ⊢; pm_omega)
                        · simp only [hLen', ↓reduceIte] at hCLJ'
                          obtain ⟨c_ab, hsAb, hGAb, hpcAb, _, _, _⟩ := hCLJ'
                          simp only [hLen', ↓reduceDIte]; rw [hsAb]
                          exact hAbortCoup caps' c_ab hGAb hpcAb (by pm_omega))
                    convert hRes using 2; funext res rCaps''; cases res <;> rfl)
            (fun b st caps_d c_done hGDone hPDone hCapDone hpcDone _ hIcoAP hDecB hTimeDone => by
              obtain ⟨c_lf, hsLF, hGLF, hpcLF, hBitLF, hMemLF, _, hFrLF⟩ :=
                kiClose_doneExit_exec (spec := MPrimGA ℓ Pt) (maxTime := T₂) j G_geom hPDE1 hPDE2
                  c_done hGDone hpcDone hIcoAP hDecB (by dsimp [parentReserve, finRes] at hTimeDone; pm_omega)
              obtain ⟨⟨_, _, _, hPR', _, _, _, hPRL', hRegs', hMem', _, hFits'⟩, hInLen', hInBits', hLoop'⟩ := hPDone
              have hFinH : RAMPhaseHaltsAt primSpec w RAMMacros.none R.finishP R.tFin qFin Sp₀ primAnsBudget
                  (fun outBits snap'' => (∀ a ∈ snap''.touched, a < Sp₀) ∧
                    (∃ out tail, ws.cOut.decode outBits = some (out, tail)))
                  st.2.2.2 (b :: BitCodec.encode x₂) := by
                have hB : (ws.cAOut.encode b).length ≤ n := by change [b].length ≤ n; simp; exact hnGe1
                exact match st.1, hLoop' with | 0, h => h b hB | _ + 1, h => h.1 b hB
              dsimp only [KiSimOut]; rw [hsLF]; dsimp only [ki2FinishAbort]
              exact hRunLoadFin b st.2.2.1 st.2.2.2 caps_d c_lf hGLF hpcLF
                ((hFrLF _ (by ki2l_ne)).trans hPR') hPRL' hBitLF
                (fun cls => (hFrLF _ (by ki2l_ne)).trans (hCapDone cls))
                (fun i => (hFrLF _ (by ki2l_ne)).trans (hRegs' i))
                (fun u hu => by rw [hMemLF]; exact hMem' u hu) (by rw [hMemLF]; exact hInLen')
                (by rw [hMemLF]; exact hInBits') hFits' hFinH
                (by dsimp [parentReserve, finRes] at hTimeDone; pm_omega))
            kq cont bRem ctx ⟨(keyIndGame S).decR kq respBits, shortAnsAt_keyInd_of_enc hLen hPostR.2.1⟩
            respBits (qFuel₂, kRem, rCaps₁, ⟨c_r1.data, c_r1.touched⟩) caps₁ cRet0
            (by change BitCodec.encode kq ++ BitCodec.encode ((keyIndGame S).decR kq respBits) =
                  BitCodec.encode kq ++ respBits; rw [← hPostR.2.1])
            hLen hGRet0 hPRet0 hPausedRet0 (fun cls => (hFrRet0 _ (by ki2l_ne)).trans (hCap0 cls))
            hpcRet0 ((hFrRet0 _ (by ki2l_ne)).trans hAL0)
            (by rw [hMemRet0, hFrRet0 _ (by ki2l_ne)]; exact hUnp0)
            (by rw [hFrRet0 _ (by ki2l_ne)]; exact hAPGe0)
            (Or.inl (by rw [hFrRet0 _ (by ki2l_ne)]; pm_omega)) (by dsimp [parentReserve] at hTime0 ⊢; pm_omega)
        · simp only [hLen, ↓reduceIte] at hCLJ
          obtain ⟨c_ab, hsAb, hGAb, hpcAb, _, _, _⟩ := hCLJ
          simp only [hLen, ↓reduceDIte]; rw [hsAb]
          exact hAbortCoup caps₁ c_ab hGAb hpcAb (by pm_omega))
    convert hRes using 2; funext res rCaps₁; cases res <;> rfl

end Stage2Exec

/-! ## §5. Top-Level Flat Multi-Stage `KemShCr` Closer -/

section TopLevel

private theorem isQueryBoundP_twoSum_tot {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {α : Type}
    {m : OracleComp (unifSpec + MPrimGA ℓ Pt) α} {qPrim cExec cAdvK : ℕ} (hcExec : cExec ≤ cAdvK)
    (h0 : IsQueryBoundP m (fun t => liftPred (clsPredTwoSum 0) t = true) (qPrim + cExec))
    (h1 : IsQueryBoundP m (fun t => liftPred (clsPredTwoSum 1) t = true) cExec) :
    IsQueryBoundP m (fun q : (unifSpec + MPrimGA ℓ Pt).Domain => q.isRight = true)
      (qPrim + cExec + cAdvK) :=
  isQueryBoundP_mono_nat
    (isQueryBoundP_mono_pred _ (fun q hq => by rcases q with _ | (_ | _) <;> [cases hq; exact Or.inl rfl; exact Or.inr rfl])
      (isQueryBoundP_add_of_or _ (fun _ h => h) h0 h1)) (by pm_omega)

private theorem isQueryBoundP_twoSum_inl {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {α : Type}
    {m : OracleComp (unifSpec + MPrimGA ℓ Pt) α} {k : ℕ}
    (h : IsQueryBoundP m (fun t => liftPred (clsPredTwoSum 0) t = true) k) :
    IsQueryBoundP m (fun q => q matches .inr (.inl _)) k :=
  isQueryBoundP_mono_pred _ (fun q hq => by rcases q with _ | (_ | _) <;> [cases hq; rfl; cases hq]) h

private theorem isQueryBoundP_twoSum_inr {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {α : Type}
    {m : OracleComp (unifSpec + MPrimGA ℓ Pt) α} {k : ℕ}
    (h : IsQueryBoundP m (fun t => liftPred (clsPredTwoSum 1) t = true) k) :
    IsQueryBoundP m (fun q => q matches .inr (.inr _)) k :=
  isQueryBoundP_mono_pred _ (fun q hq => by rcases q with _ | (_ | _) <;> [cases hq; cases hq; rfl]) h

set_option maxHeartbeats 1200000 in
theorem flatLink_kemShCr_mprim {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {S : Setup} {MP : ModelPrimBundle ℓ Pt}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P)
    {r_A w slotWords : ℕ} (j : Fin 8) (hj7 : j.val < 7) (G_geom : BankGeom w slotWords)
    {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (hInitP0 : ∀ m r, (∀ a < 4 * bankSz w, m a = 0) → (∀ k, r k = 0) → initP0 m r)
    {b : QueryBudget} {D_ki n cAdvK cExec q_prim T₁ T₂ : ℕ} (hcExec : cExec ≤ cAdvK)
    (R_shcr : TwoStageRAMTransducer)
    (hRed : RAMRed2ForAbstract D_ki S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b)
      ShcrIn₁Honest ShcrIn₂Honest q_prim (shcrWire (keyIndGame S)) R_shcr (fun _ => True) (KeyIndAdvOK S b))
    (B : BoundedAdv (KeyIndAdversary S) b) (hFitB : AllQueriesFit n B.1.run)
    {g_B : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool}
    (hSimB : B.1.run = simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) g_B)
    (sub : KiInnerSub (kiPrimEnv_shcr ℓ Pt) (fun _ => n) n (fun _ => True) Unit r_A w slotWords initP0 j.val)
    (hAInLen : sub.aInLen = 0)
    (hEqSub : eqOnAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)) (sub.comp ()) g_B)
    (hSubQB : IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n))) (sub.comp ()))
      (fun q => q matches .inr (.inl _)) cExec)
    (hInBank2 : 2 + wordsFor w ramWireMin ≤ bankSz w) (hSlotIn : 1 + wordsFor w ramWireMin ≤ slotWords)
    (hSlotN : wordsFor w n ≤ slotWords) (hnMin : ramWireMin ≤ n)
    (hFitN : Fits w n) (hFitQF : Fits w b.q_total) (hFitC0 : Fits w (keyIndKindCounts b 0))
    (hFitC1 : Fits w (keyIndKindCounts b 1)) (hFitP : Fits w q_prim) (hFitCap0 : Fits w (q_prim + cExec))
    (hFitCap1 : Fits w cExec) (hSubCallFit : Fits w sub.numCallers) (hSubCall64 : sub.numCallers < 2 ^ 64)
    (hTInitBank : R_shcr.tInit ≤ bankSz w)
    (hTPreBank : ∀ k : Fin 2, 0 < keyIndKindCounts b k →
      min R_shcr.tPre (R_shcr.tPreK.getD k.val 0 + ramKindIO w n) ≤ bankSz w)
    (hTCDBank : R_shcr.tCD ≤ bankSz w) (hTResBank : R_shcr.tRes ≤ bankSz w)
    (hTPostBank : ∀ k : Fin 2, 0 < keyIndKindCounts b k →
      min R_shcr.tPost (R_shcr.tPostK.getD k.val 0 + ramKindIO w n) ≤ bankSz w)
    (hTFinBank : R_shcr.tFin ≤ bankSz w) (hWTInit : w * R_shcr.tInit + 1 < 2 ^ w)
    (hWTPre : ∀ k : Fin 2, 0 < keyIndKindCounts b k →
      w * min R_shcr.tPre (R_shcr.tPreK.getD k.val 0 + ramKindIO w n) + 1 < 2 ^ w)
    (hWTCD : w * R_shcr.tCD + 1 < 2 ^ w) (hWTRes : w * R_shcr.tRes + 1 < 2 ^ w)
    (hWTPost : ∀ k : Fin 2, 0 < keyIndKindCounts b k →
      w * min R_shcr.tPost (R_shcr.tPostK.getD k.val 0 + ramKindIO w n) + 1 < 2 ^ w)
    (hWTFin : w * R_shcr.tFin + 1 < 2 ^ w)
    (hSitesI : (advQuerySitesAux 0 R_shcr.initP).length < 2 ^ w)
    (hSitesPr : (advQuerySitesAux 0 R_shcr.handlePreP).length < 2 ^ w)
    (hSitesC : (advQuerySitesAux 0 R_shcr.chDoneP).length < 2 ^ w)
    (hSitesR : (advQuerySitesAux 0 R_shcr.resumeP).length < 2 ^ w)
    (hSitesPo : (advQuerySitesAux 0 R_shcr.handlePostP).length < 2 ^ w)
    (hSitesF : (advQuerySitesAux 0 R_shcr.finishP).length < 2 ^ w)
    (hEnd1 : 8 + queryDispatchLen .twoSum + (448 + 2 * sub.numCallers) + 82 +
      queryDispatchLen .twoSum + 113 + sub.codeLen + stageUnitLen2 r_A j hRed.res.r_le R_shcr.initP + 55 +
      stageUnitLen2 r_A j hRed.res.r_le R_shcr.handlePreP + 127 +
      stageUnitLen2 r_A j hRed.res.r_le R_shcr.chDoneP + 20 < immCapC)
    (hEnd2 : 8 + queryDispatchLen .twoSum + (448 + 2 * sub.numCallers) + 82 +
      queryDispatchLen .twoSum + 130 + stageUnitLen2 r_A j hRed.res.r_le R_shcr.resumeP + 3 +
      sub.codeLen + 54 + stageUnitLen2 r_A j hRed.res.r_le R_shcr.handlePostP + 98 +
      stageUnitLen2 r_A j hRed.res.r_le R_shcr.finishP + 20 < immCapC)
    (hSpBank : ∀ T_u T_s, 2 * T_u + 64 ≤ pqxdhRAMTime S b (keyIndNIO n) →
      2 * T_s + 64 ≤ pqxdhRAMTimeSplit S b b.q_ro (keyIndNIO n) → min T_u T_s + keyIndNIO n + 2 ≤ bankSz w)
    {df : ℕ} (hDfI : advDispFuel (advQuerySitesAux 0 R_shcr.initP).length ≤ df)
    (hDfPr : advDispFuel (advQuerySitesAux 0 R_shcr.handlePreP).length ≤ df)
    (hDfC : advDispFuel (advQuerySitesAux 0 R_shcr.chDoneP).length ≤ df)
    (hDfR : advDispFuel (advQuerySitesAux 0 R_shcr.resumeP).length ≤ df)
    (hDfPo : advDispFuel (advQuerySitesAux 0 R_shcr.handlePostP).length ≤ df)
    (hDfF : advDispFuel (advQuerySitesAux 0 R_shcr.finishP).length ≤ df)
    (hTime : ∀ T_u T_s qInit qCD qRes qFin (qPreK qPostK : Fin 2 → ℕ),
      2 * T_u + 16 * (qInit + b.q_total * max (qPreK 0) (qPreK 1) + qCD +
        qRes + b.q_total * max (qPostK 0) (qPostK 1) + qFin) + 64 ≤ pqxdhRAMTime S b (keyIndNIO n) →
      2 * T_s + 16 * (qInit + keyIndKindCounts b 0 * max (qPreK 0) (qPostK 0) +
        keyIndKindCounts b 1 * max (qPreK 1) (qPostK 1) + qCD + qRes + qFin) + 64 ≤
        pqxdhRAMTimeSplit S b b.q_ro (keyIndNIO n) →
      RAMTwoStageTotalTime R_shcr b.q_total T_u → RAMKindBudget2 R_shcr w n 2 (keyIndKindCounts b) T_s →
      ki2Stage1TimeReq w n df b.q_total (keyIndKindCounts b) R_shcr qInit qCD qPreK sub.timeBudget ≤ T₁ ∧
      ki2Stage2TimeReq w n df b.q_total (keyIndKindCounts b) R_shcr qRes qFin qPostK sub.timeBudget ≤ T₂) :
    ∃ shcrNat : KemShCrAdv,
      (shcrNat.Bounded ∧ shcrNat.q_prim ≤ q_prim + cAdvK) ∧
      KemShCrMPrimRAMWithin ℓ Pt MP.sP w (T₁ + T₂)
        (2 * natFieldBits r_A + 2 * sub.instrBitsBound + relocTransducer2BitsTight R_shcr +
          2000 * sub.numCallers + 900000) cAdvK shcrNat ∧
      KemShCr MP.P (shcrAdvOf w R_shcr (keyIndGame S) B.1.run b.q_total q_prim) ≤ KemShCr MP.P shcrNat := by
  have hw64 := G_geom.hw_lo; have hw0 : 0 < w := by pm_omega
  have hPow192 : 2 ^ w ≤ immCapC := by
    unfold immCapC; exact Nat.pow_le_pow_right (by decide) (by have := G_geom.hw_hi; pm_omega)
  obtain ⟨T_u, T_s, qInit, qCD, qRes, qFin, qPreK, qPostK, hTu, hTs, _, _, hTUnif, hKindB, hChainRaw⟩ :=
    hRed.res.budgetAndChain
  rw [pqPrimAnsBudget_eq_primAnsBudget] at hChainRaw
  let Sp₀ := min T_u T_s + keyIndNIO n + 2
  have hSp0 : Sp₀ ≤ bankSz w := hSpBank T_u T_s (by pm_omega) (by pm_omega)
  have ⟨hTime1, hTime2⟩ := hTime T_u T_s qInit qCD qRes qFin qPreK qPostK hTu hTs hTUnif hKindB
  let ctx : Ki2LinkCtx ℓ Pt S r_A w slotWords j initP0 n b.q_total b.q_total cExec qInit qCD qRes qFin
      q_prim Sp₀ df (keyIndKindCounts b) qPreK qPostK R_shcr hRed.res.r_le sub :=
    ⟨hj7, G_geom, hInBank2, hSlotIn, hSlotN, hSp0, hnMin, hFitN, hFitQF, hFitQF, hFitC0, hFitC1,
      hFitP, hFitCap0, hFitCap1, hSubCallFit⟩
  let p₁ := kiClose2Prog1 w slotWords j R_shcr hRed.res.r_le sub.codeLen sub.entryOff sub.qRetOff
    sub.numCallers sub.mkCode sub.mkRetTargets n b.q_total (keyIndKindCounts b 0) (keyIndKindCounts b 1)
    q_prim cExec
  let p₂ := kiClose2Prog2 w slotWords j R_shcr hRed.res.r_le sub.codeLen sub.qRetOff
    sub.numCallers sub.mkCode sub.mkRetTargets n b.q_total q_prim cExec
  let chooseW : (Bytes × Bytes) → OracleComp (unifSpec + MPrimGA ℓ Pt) (Bytes × RAMSnapshot (linkRegs rChain r_A)) :=
    fun x₁ => (fun o => (decodeOrDefault ([] : Bytes) o.1, o.2)) <$>
      evalRAMPhase (spec := MPrimGA ℓ Pt) w RAMMacros.none p₁ T₁ (RAMSnapshot.empty _) (BitCodec.encode x₁)
  let findW : RAMSnapshot (linkRegs rChain r_A) → (Bytes × Bytes) → OracleComp (unifSpec + MPrimGA ℓ Pt) Bytes :=
    fun st x₂ => (fun o => decodeOrDefault ([] : Bytes) o.1) <$>
      evalRAMPhase (spec := MPrimGA ℓ Pt) w RAMMacros.none p₂ T₂ st (BitCodec.encode x₂)
  let shcrNat : KemShCrAdv :=
    { State := RAMSnapshot (linkRegs rChain r_A)
      choosePk := fun pk sk => simulateQ (routeMPrimToPrimBase ℓ Pt MP.sP) (chooseW (pk, sk))
      findCollision := fun st ss ct => simulateQ (routeMPrimToPrimBase ℓ Pt MP.sP) (findW st (ss, ct))
      q_prim := q_prim + cExec }
  have hQB1 : ∀ (cls : Fin 2) (x₁ : Bytes × Bytes),
      IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt) w RAMMacros.none p₁ T₁ (RAMSnapshot.empty _) (BitCodec.encode x₁))
        (fun t => liftPred (clsPredTwoSum ⟨cls.val, by pm_omega⟩) t = true)
        ((![q_prim + cExec, cExec, 0, 0] : Fin 4 → ℕ) ⟨cls.val, by pm_omega⟩) := fun cls x₁ =>
    kiClose2Prog1_queryBound (ℓ := ℓ) (Pt := Pt) j R_shcr hRed.res.r_le sub.codeLen sub.entryOff sub.qRetOff
      sub.numCallers sub.mkCode sub.mkRetTargets sub.hRetLen sub.hRetBounds sub.hProgAllowed
      n b.q_total (keyIndKindCounts b 0) (keyIndKindCounts b 1) q_prim cExec T₁ (by pm_omega) cls (BitCodec.encode x₁)
  have hQB2 : ∀ (cls : Fin 2) (st : RAMSnapshot (linkRegs rChain r_A)) (x₂ : Bytes × Bytes),
      IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt) w RAMMacros.none p₂ T₂ st (BitCodec.encode x₂))
        (fun t => liftPred (clsPredTwoSum ⟨cls.val, by pm_omega⟩) t = true)
        ((![q_prim + cExec, cExec, 0, 0] : Fin 4 → ℕ) ⟨cls.val, by pm_omega⟩) := fun cls st x₂ =>
    kiClose2Prog2_queryBound (ℓ := ℓ) (Pt := Pt) j R_shcr hRed.res.r_le sub.codeLen sub.qRetOff
      sub.numCallers sub.mkCode sub.mkRetTargets sub.hRetLen sub.hRetBounds sub.hProgAllowed
      n b.q_total q_prim cExec T₂ (by pm_omega) cls st (BitCodec.encode x₂)
  have hBnd : shcrNat.Bounded :=
    ⟨fun pk sk => isQueryBoundP_routeMPrimToPrimBase_prim_of MP.sP (chooseW (pk, sk))
        (isQueryBoundP_twoSum_inl (isQueryBoundP_map_of _ (hQB1 0 (pk, sk)))),
     fun st ss ct => isQueryBoundP_routeMPrimToPrimBase_prim_of MP.sP (findW st (ss, ct))
        (isQueryBoundP_twoSum_inl (isQueryBoundP_map_of _ (hQB2 0 st (ss, ct))))⟩
  have hSess1 : ∀ ps, IsQueryBoundP (chooseW ps) (fun q => q matches .inr (.inr _)) cAdvK := fun ps =>
    isQueryBoundP_mono_nat (isQueryBoundP_twoSum_inr (isQueryBoundP_map_of _ (hQB1 1 ps))) hcExec
  have hSess2 : ∀ st sc, IsQueryBoundP (findW st sc) (fun q => q matches .inr (.inr _)) cAdvK := fun st sc =>
    isQueryBoundP_mono_nat (isQueryBoundP_twoSum_inr (isQueryBoundP_map_of _ (hQB2 1 st sc))) hcExec
  have hNE : ShortAnsNonemptyAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) := mprim_shortAns_nonempty ℓ Pt hPt MP hP hSpqr
  have hLoadOf := mkLoad_of_le_ramWireMin (r := linkRegs rChain r_A) G_geom (by pm_omega)
  have hExec1 := kiClose2_stage1_exec j hInitP0 R_shcr hRed.res.r_le hKindB.1 sub ctx hAInLen hSubQB
    hChainRaw hTInitBank hTPreBank hTCDBank hWTInit hWTPre hWTCD hSitesI hSitesPr hSitesC hDfI hDfPr hDfC hTime1
  have hExec2 := fun {mid snap} => kiClose2_stage2_exec j R_shcr hRed.res.r_le hKindB.2.1 sub ctx
    hTResBank hTPostBank hTFinBank hWTRes hWTPost hWTFin hSitesR hSitesPo hSitesF hDfR hDfPo hDfF hTime2
    (mid := mid) (snap := snap)
  have hDescBnd : ramProgramBits p₁ + ramProgramBits p₂ + (BitCodec.encode ([] : Bytes)).length +
      (BitCodec.encode ([] : Bytes)).length ≤
      2 * natFieldBits r_A + 2 * sub.instrBitsBound + relocTransducer2BitsTight R_shcr +
        2000 * sub.numCallers + 900000 := by
    have h0 := kiClose2Prog12_ramProgramBits_le j G_geom R_shcr hRed.res.r_le sub.codeLen sub.entryOff sub.qRetOff
      sub.numCallers sub.instrBitsBound sub.mkCode sub.mkRetTargets sub.hRetLen sub.hRetBounds sub.hCodeLen
      sub.hEntryOff sub.hQRetOff sub.hInstrBits (cExec := cExec)
      (lt_of_lt_of_le hFitN hPow192) (lt_of_lt_of_le hFitQF hPow192) (lt_of_lt_of_le hFitQF hPow192)
      (lt_of_lt_of_le hFitC0 hPow192) (lt_of_lt_of_le hFitC1 hPow192) (lt_of_lt_of_le hFitP hPow192)
      hSubCall64 (by pm_omega) (by pm_omega)
    have hE : (BitCodec.encode ([] : Bytes)).length = 1 := rfl
    change ramProgramBits p₁ + ramProgramBits p₂ + 2 ≤ _ at h0; pm_omega
  have hIdPair : (fun cs : Bytes × shcrNat.State => (cs.1, cs.2)) = id := funext fun cs => by cases cs; rfl
  have hTarget2 : TargetRAMWithin2 (MPrimGA ℓ Pt) w ramWireMin ramWireMin (mprimAnsBudget ℓ) (T₁ + T₂)
      (shcrNat.q_prim + cAdvK)
      (2 * natFieldBits r_A + 2 * sub.instrBitsBound + relocTransducer2BitsTight R_shcr +
        2000 * sub.numCallers + 900000) chooseW findW := by
    refine ⟨linkRegs rChain r_A, p₁, p₂, ([] : Bytes), ([] : Bytes), id, T₁, T₂, 15 * bankSz w,
      le_refl _, hDescBnd, fun x₁ hX₁Len => ⟨?_, ?_⟩, fun _ _ _ => rfl⟩
    · obtain ⟨c₀, hLoad⟩ := hLoadOf (RAMSnapshot.empty _) (BitCodec.encode x₁) hX₁Len
      obtain ⟨J1, hJ1_1, _, hJ1_R⟩ := hExec1 x₁ hX₁Len hLoad
      refine ramPhaseHaltsStepAt_of_coup_noQ hNE hLoad
        (isQueryBoundP_twoSum_tot hcExec (hQB1 0 x₁) (hQB1 1 x₁)) fun o ho => ?_
      unfold supportAnsAt at ho; dsimp only [p₁] at ho; dsimp only [KiSimOut] at hJ1_1
      rw [← hJ1_1, support_map, Set.mem_image] at ho
      obtain ⟨pr, hpr, rfl⟩ := ho
      obtain ⟨outBits, c_end, ch', rem, hEq1, htE, hTcE, hDecE, _, hSnapInv⟩ := hJ1_R pr hpr
      refine ⟨outBits, c_end, hEq1, htE, hTcE, ⟨ch', rem, hDecE⟩, fun x₂ hX₂Len => ?_⟩
      obtain ⟨c₀₂, hLoad2⟩ := hLoadOf ⟨c_end.data, c_end.touched⟩ (BitCodec.encode x₂) hX₂Len
      obtain ⟨J2, hJ2_1, _, hJ2_R⟩ := hExec2 hSnapInv x₂ hX₂Len hLoad2
      refine ramPhaseHaltsStepAt_of_coup_noQ hNE hLoad2
        (isQueryBoundP_twoSum_tot hcExec (hQB2 0 _ x₂) (hQB2 1 _ x₂)) fun o2 ho2 => ?_
      unfold supportAnsAt at ho2; dsimp only [p₂] at ho2; dsimp only [KiSimOut] at hJ2_1
      rw [← hJ2_1, support_map, Set.mem_image] at ho2
      obtain ⟨pr2, hpr2, rfl⟩ := ho2
      obtain ⟨outBits2, c_end2, y', rem2, hEq2, htE2, hTcE2, hDecE2, _⟩ := hJ2_R pr2 hpr2
      exact ⟨outBits2, c_end2, hEq2, htE2, hTcE2, y', rem2, hDecE2⟩
    · dsimp only [chooseW, eqOnAnsAt, id]; rw [hIdPair, id_map]
  let RelMach : RAMTransducerMid (MPrimGA ℓ Pt + keyIndSpec S) Bool R_shcr.r →
      RAMSnapshot (linkRegs rChain r_A) → Prop := fun mid snapMach =>
    ∃ (midX midG : Ki2MidAbort ℓ Pt S R_shcr.r),
      Ki2SnapInv j R_shcr hRed.res.r_le n b.q_total q_prim cExec qRes qFin Sp₀ (keyIndKindCounts b)
        qPostK (shcrWire (keyIndGame S)) sub midX snapMach ∧
      Ki2MidEqAt ℓ Pt n midX midG ∧
      Ki2MidHonest ℓ Pt MP R_shcr w n b.q_total qRes qFin qPostK Sp₀ (shcrWire (keyIndGame S))
        ShcrIn₂Honest [] midG mid
  have hAdvBnd : AdvGameBounded (keyIndGame S) b.q_total (keyIndKindCounts b) n
      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) g_B) := by
    rw [← hSimB]; exact keyIndBoundedAdv_advGameBounded B hFitB
  have hAdvOK : KeyIndAdvOK S b (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) g_B) := by
    rw [← hSimB]; exact B.2
  have hStage1Mach : ∀ ps : Bytes × Bytes, ShcrIn₁Honest ps → (BitCodec.encode ps).length ≤ ramWireMin →
      CoupPure (fun x y => x.1 = y.1 ∧ RelMach x.2 y.2)
        (simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
          (mprimStage1 ℓ Pt R_shcr w (shcrWire (keyIndGame S)) g_B ps b.q_total))
        (simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP)) (chooseW ps)) := by
    intro ps hHonPs hPsLen
    obtain ⟨c₀, hLoad⟩ := hLoadOf (RAMSnapshot.empty _) (BitCodec.encode ps) hPsLen
    have hC1H := coupPure_simulateQ (restrictAnsToHonestMPrim ℓ Pt MP) (hExec1 ps hPsLen hLoad)
    have hCEqH := coupPure_simulateQ (restrictAnsToHonestMPrim ℓ Pt MP)
      (mprimStage1Abort_coup_eqOnAnsAt ℓ Pt R_shcr w n b.q_total (keyIndKindCounts b) ![q_prim, 0, 0, 0] hEqSub ps)
    have hCHon := mprimStage1Abort_honest_coup ℓ Pt hP hSpqr R_shcr w n b.q_total b.q_total
      (by unfold ramWireMin at hnMin; pm_omega) (le_refl _) (keyIndKindCounts b) q_prim qInit qCD qRes qFin
      qPreK qPostK Sp₀ (shcrWire (keyIndGame S)) rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl
      (fun _ => rfl) ShcrIn₁Honest ShcrIn₂Honest (fun _ => True) hChainRaw hRed.res.honestResp g_B hAdvBnd
      ps hHonPs (le_trans hPsLen (by unfold keyIndNIO; pm_omega)) fun x₂ hx₂ => by
        have h0 := hRed.res.queryCaps ps x₂ (le_trans hPsLen (by unfold keyIndNIO; pm_omega)) hx₂
          (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) g_B) hAdvBnd hAdvOK
        rwa [pqPrimAnsBudget_eq_primAnsBudget] at h0
    obtain ⟨J, hJ1, hJ2, hJR⟩ := coupPure_trans (coupPure_trans hC1H hCEqH) hCHon
    refine ⟨(fun pr => (pr.2, match pr.1 with
        | some (bs, c) => (decodeOrDefault ([] : Bytes) bs, ⟨c.data, c.touched⟩)
        | none => ([], RAMSnapshot.empty _))) <$> J,
      by rw [Functor.map_map]; exact hJ2, ?_, ?_⟩
    · rw [Functor.map_map,
        ki2_sim_evalRAM_eq (MP := MP) p₁ (RAMSnapshot.empty _) (BitCodec.encode ps) hLoad
          (fun o => (decodeOrDefault ([] : Bytes) o.1, o.2))
          (fun o => match o with | some (bs, c) => (decodeOrDefault ([] : Bytes) bs, ⟨c.data, c.touched⟩)
                                 | none => ([], RAMSnapshot.empty _))
          (by simp [decodeOrDefault]; rfl) (fun _ _ => rfl), ← hJ1, Functor.map_map]; rfl
    · intro pr hpr; rw [support_map, Set.mem_image] at hpr
      obtain ⟨⟨oL, om⟩, hMemJ, rfl⟩ := hpr
      obtain ⟨oG, ⟨oX, hRX, hEq1, hEqMid⟩, hChG, hMidHon⟩ := hJR (oL, om) hMemJ
      obtain ⟨outBits, c_end, ch', rem, rfl, _, _, hDecE, hChE, hSnapInv⟩ := hRX
      refine ⟨by dsimp only; unfold decodeOrDefault; rw [hDecE, hChE om.1 (hEq1.trans hChG)],
        oX.2, oG.2, hSnapInv, hEqMid, ?_⟩
      rcases oG with ⟨oG1, oG2⟩; rcases om with ⟨om1, om2⟩; dsimp only at hMidHon ⊢
      rcases oG2 with _ | _ | _ <;> rcases om2 with _ | _ <;> exact hMidHon
  have hStage2Mach : ∀ (ps : Bytes × Bytes) (pk' : Bytes)
      (mid : RAMTransducerMid (MPrimGA ℓ Pt + keyIndSpec S) Bool R_shcr.r)
      (st : shcrNat.State) (sc : Bytes × Bytes),
      ShcrIn₁Honest ps → (BitCodec.encode ps).length ≤ ramWireMin → ShcrIn₂Honest pk' sc →
      (BitCodec.encode sc).length ≤ ramWireMin → RelMach mid st →
      simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
          (mprimStage2 ℓ Pt R_shcr w (shcrWire (keyIndGame S)) mid sc b.q_total) =
        simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP)) (findW st sc) := by
    intro _ _ mid st sc _ _ hHonSc hScLen hRel
    obtain ⟨midX, midG, hSnapInv, hEqMid, hMidHon⟩ := hRel
    obtain ⟨c₀₂, hLoad2⟩ := hLoadOf st (BitCodec.encode sc) hScLen
    have hC2 := hExec2 hSnapInv sc hScLen hLoad2
    rw [mprimStage2Abort_congr_mid ℓ Pt R_shcr w n b.q_total hEqMid sc] at hC2
    have hC2H := coupPure_simulateQ (restrictAnsToHonestMPrim ℓ Pt MP) hC2
    rw [mprimStage2Abort_honest_eq ℓ Pt hP hSpqr R_shcr w n b.q_total qRes qFin
      (by unfold ramWireMin at hnMin; pm_omega) qPostK Sp₀ (shcrWire (keyIndGame S)) rfl
      (fun _ => rfl) (fun _ => rfl) rfl (fun _ => rfl) ShcrIn₂Honest [] hMidHon sc hHonSc
      (le_trans hScLen (by unfold keyIndNIO; pm_omega))] at hC2H
    rw [ki2_sim_evalRAM_eq (MP := MP) p₂ st (BitCodec.encode sc) hLoad2
      (fun o => decodeOrDefault ([] : Bytes) o.1)
      (fun o => match o with | some (bs, _) => decodeOrDefault ([] : Bytes) bs | none => [])
      (by simp [decodeOrDefault]; rfl) (fun _ _ => rfl)]
    dsimp only [p₂]; obtain ⟨J, hJ1, hJ2, hJR⟩ := hC2H
    convert (kiClose_honest_eq_of_coup_some (dOut := ([] : Bytes))
      ⟨J, hJ1, hJ2, fun pr hpr => by
        obtain ⟨outBits, c_end, y', rem, hO1, _, _, hDecE, hEqY⟩ := hJR pr hpr
        exact ⟨outBits, c_end, y', rem, hO1, hDecE, hEqY⟩⟩).symm using 1
    congr 1; funext o; rcases o with _ | ⟨_, _⟩ <;> rfl
  exact ⟨shcrNat, ⟨hBnd, by dsimp [shcrNat]; pm_omega⟩,
    ⟨chooseW, findW, hSess1, hSess2, hTarget2, fun _ _ _ => by rw [hIdPair, id_map], fun _ _ _ _ => rfl⟩,
    kemShCr_adv_le_of_mprimStage12 ℓ Pt hPt hP hSpqr B hFitB rfl hSimB hRed
      (fun _ _ _ => by rw [hIdPair, id_map]) (fun _ _ _ _ => rfl) RelMach hStage1Mach hStage2Mach⟩

end TopLevel

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndClose2Link
