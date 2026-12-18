/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VCVio.OracleComp.QueryTracking.QueryBound.Basic
public import VCVio.OracleComp.SimSemantics.SimulateQ
public import Computational.Specifications.MainSecurity.OracleWordRAM
public import Computational.Specifications.MainSecurity.RAMAdversaryNative
public import Computational.Proofs.IntermediateSpecs.MainSecurity.RAMNative
public import Computational.Proofs.WordRAM.Link.NativeRelocCap -- proof-setup: allow-public-import ProgAt, liftPred
public import Computational.Proofs.WordRAM.Link.NativePhaseReloc -- proof-setup: allow-public-import linkRegs, CapMode, ModeSpec
public import Computational.Proofs.WordRAM.Link.TransducerLink2 -- proof-setup: allow-public-import CoupPure, AllQueriesShortUnderAt, compileAdvUnit
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Link.AutoLinkNativeRamExec
import Computational.Proofs.WordRAM.Link.AutoLinkNativeTactics
meta import Lean

/-!
# Generic Single-Stage Native Word-RAM Transducer Linker (`TransducerLink1`)

Untrusted, proofs only (`0` `ReductionDsl` imports). Links any bounded `OracleRAMTransducer` `R`
(`initP`, `handleP`, `finishP`) with a native game adversary (`GameAdvRAMWithinAt` /
`GameAdvRAMWithin`) into a single native `OracleWordRAM` program `Link1Params.prog`
(`RAMMacros.none`) satisfying:

1. **Syntactic in-RAM per-class query capping & query-width fit (`WellFormedCapProg` /
   `WellFormedDispatchProg`)**: `P.prog` enforces per-class query caps `caps : Fin 4 → ℕ`
   (`IsQueryBoundP` for all inputs `x`) and `AllQueriesFit n_q` syntactically via `NativePhaseReloc`
   without external `capQ` wrappers.
2. **Two-budget `(ansW_halt, ansW_obs)` answer clamping (Proto audit finding 1b)**:
   * Under worst-case `ansW_halt` (`primAnsBudget`), `qHandlerPC` clamps any oversized `R.handleP`
     output (`regOutLen > nAns_A`) to a canonical short fallback answer via `FallbackSpec`
     (`constWordFallbackCode` in 4 instructions for uniform default answers), and `abortPC` outputs
     canonical `BitCodec.encode dOut` in 1 instruction, establishing `TargetRAMWithin` /
     `RAMComputesWithinCanonWhere` unconditionally.
   * Under observational `ansW_obs` (`∀ q, ansW_obs q ≤ ansW_halt q`), the clamp never fires and
     `evalOracleRAM w RAMMacros.none P.prog dOut T_L x` is `eqOnAnsAt W ansW_obs`-equal to
     `R.evalKernel w RAMMacros.none ws (fun _ => oa) x qFuel`.
3. **Tight description & step budgets**: placing all relocated `R` phases at low PCs (`< 2 ^ 47`)
   ahead of `compileAdvUnit` keeps `R`'s relocated code within `250 * R.descBits` and `p_A`'s
   compiled unit within `512 * D_A ≤ ramLinkFactor * D_A` across all `w ≤ 192` and `Fits w D_A`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Link.TransducerLink1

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

local macro "fast_ram_ne" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic => do
  let dsArr := ds.getElems
  `(tactic| (
    first
    | (intro _hEq
       have _hv := congrArg Fin.val _hEq
       ram_simp_fin [$dsArr,*] at _hv
       first | (clear * - _hv; revert _hv; decide) | (clear * - _hv; pm_omega) | pm_omega)
    | (exact absurd (by assumption : (_ : Fin _) = (_ : Fin _)) (by
         intro _hEq
         have _hv := congrArg Fin.val _hEq
         ram_simp_fin [$dsArr,*] at _hv
         first | (clear * - _hv; revert _hv; decide) | (clear * - _hv; pm_omega) | pm_omega))))

local macro "fast_ram_ne" : tactic => `(tactic| fast_ram_ne [])

local macro "fast_ram_not_mem" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic => do
  let dsArr := ds.getElems
  `(tactic| (
    ram_simp_fin [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff, $dsArr,*]
    first | decide | (intro _hMem; first | (clear * - _hMem; pm_omega) | pm_omega)))

local macro "fast_ram_not_mem" : tactic => `(tactic| fast_ram_not_mem [])

local macro "fast_ram_upd" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic => do
  let dsArr := ds.getElems
  `(tactic| (
    dsimp only [AutoLinkNativeRamExec.straightData, MainSecurity.RAMData.set,
      MainSecurity.RAMBinOp.eval]
    repeat (first
      | rw [AutoLinkNativeTactics.regUpdate_self]
      | focus (
          rw [AutoLinkNativeTactics.regUpdate_of_ne]
          try swap
          intro _hEq
          have _hv := congrArg Fin.val _hEq
          ram_simp_fin [$dsArr,*] at _hv
          first | (clear * - _hv; revert _hv; decide) | (clear * - _hv; pm_omega) | pm_omega))))

local macro "fast_ram_upd" : tactic => `(tactic| fast_ram_upd [])

open scoped BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec LawfulBitCodec Fits RAMBinOp RAMCond RAMInstr RAMData RAMCfg
  RAMStep RAMMacros RAMProgram RAMSnapshot WireCodec GameWireCodec TransducerWireSpec
  OracleRAMTransducer stepFuel natToBits bitsToNat natFieldBits ramInstrBits ramProgramBits
  wordsFor packBits unpackWords writeWords ramStep ramInstrPreCost ramStepWithin ramRunWithin
  ramLoad ramRunPhase evalRAMPhase runRAMHandleLoop evalOracleRAM capQ
  ShortAnsAt ShortAns specAnsAt restrictAnsAt supportAnsAt eqOnAnsAt eqOnAnsLe AllQueriesFit
  ramQueryPreOK ramRunHaltsAt RAMPhaseHaltsStepAt
  ramCanonQueriesWhere ramCanonQueriesAt ramCanonQueries RAMPhaseCanonQueriesWhere
  RAMPhaseCanonQueriesAt RAMPhaseCanonQueries RAMComputesWithinAt RAMComputesWithin
  RAMComputesWithinCanonWhere GameAdvRAMWithinAt GameAdvRAMWithinAns GameAdvRAMWithin
  TargetRAMWithin decodeOrDefault ramLinkFactor ramComposeD linkOverhead routeUnifAssoc)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt ramExec ramExec_step
  ramExec_det_next ramExec_det_halt ramRunWithin_eq_ramExec ramRunPhase_eq_ramExec
  ramRunWithin_mono isQueryBoundP_mono_nat natToBits_length_mono natFieldBits_le_of_lt_pow
  natFieldBits_mono liftPred binTreeAux binTreeAux_length_le binTreeAux_exec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (linkRegs sysReg sysReg_ne fR fA fR_ne_fA
  sysReg_ne_fR sysReg_ne_fA fA_injective regZero regOne regW regBank regBankSz regStage
  regCap0 regCap1 regCap2 regCap3 capReg capReg_ne_fA regAPtr regALen regAOut regRetIdx
  regOutPtr regOutLen regTmp1 regTmp2 regTmp3 regCur regSrcB regPaused
  exec_const exec_copy exec_bin exec_load exec_store exec_jump exec_branch_eq_true
  exec_branch_eq_false exec_branch_lt_true exec_branch_lt_false
  packBits_nil packBits_length packBits_getElem packBits_mem_lt writeWords_nil writeWords_in
  writeWords_cons writeWords_out unpackWords_length unpackWords_getElem unpackWords_congr
  wordsFor_mono wordsFor_le_self wordsFor_gt_div_of_lt
  streamAppendCode streamAppendCode_length streamAppendCode_exec
  ramLoadAtBankCode ramLoadAtBankCode_length ramLoadAtBankCode_exec
  concatPackToACode concatPackToACode_length concatPackToACode_exec
  CapMode modeNumClasses queryDispatchLen ModeSpec
  relocOff relocProg relocProg_length relocProg_length_eq_relocOff relocProg_length_le
  natFieldBits_pos_two ramInstrBits_ge_six relocProg_ramInstrBits_le
  constBootHeader constBootHeader_length constBootHeader_exec ConstBootInv bootPrefixOK_const
  isProtectedCapReg not_isProtectedCapReg_fA not_isProtectedCapReg_sys
  ValidCapTarget CapInertInstr DecodeEncodeLenLe DEntry relocDBlocks relocProg_wf_segment
  WellFormedDispatchProg boot_step_pc_const
  WellFormedCapProg isQueryBoundP_evalOracleRAM_of_wellFormed
  RAMDataFits ramDataFits_empty ramDataFits_ramLoad unpackWords_bank_eq
  ShortAnsNonemptyAt ramRunHaltsAt_of_supportAnsAt isQueryBoundP_map_iff
  PhaseRel IsRelocPreservedReg isRelocPreservedReg_fA isRelocPreservedReg_sys
  phaseRemComp relocProg_step_classify
  activeCapSum modeCapTotal activeCapSum_congr activeCapSum_dec
  relocProg_halts_sim_capQ)
open Computational.Proofs.WordRAM.Link.AutoLinkNativeRamExec (ramExec_straight ramExec_straight_noMem
  straightData straightTouched straightData_regs_of_not_mem straightData_mem_of_no_store)
open Computational.Proofs.WordRAM.Link.AutoLinkNativeTactics (regUpdate_self regUpdate_of_ne)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (ProgAllowed InstrAllowed progAllowed_cons
  progAllowed_nil progAllowed_append capInertInstr_of_instrAllowed ProgAt.instrAllowed_of_range
  compileAdvUnit_progAllowed copyWordsCode_progAllowed
  streamAppendCode_progAllowed ramLoadAtBankCode_progAllowed concatPackToACode_progAllowed
  compileAdvUnit_instrSum_le_gen wellFormedDispatchProg_of_3reloc ramCanonQueriesAt_at_query
  CoupPure AllQueriesShortUnderAt
  AnswersFitAt allQueriesShortUnderAt_of_answersFitAt
  AllQueriesFitShortAt allQueriesFitShortAt_of_allQueriesFit
  eqOnAnsAt_pure_left eqOnAnsAt_queryBind_inl_left eqOnAnsAt_queryBind_inr_left
  copyWordsLoop copyWordsCode copyWordsCode_length copyMemRange copyWordsCode_exec
  mapCond advQuerySitesAux advHaltSitesAux compileAdvBodyAux compileAdvBodyAux_length
  compileQueryStub compileQueryStubsAux compileQueryStubsAux_length
  compileHaltStub compileHaltStubs compileHaltStubs_length advDispLeaves advDispFuel
  le_two_pow_advDispFuel advDispFuel_le_of_lt_pow compileAdvUnit advDispBasePC
  compileAdvUnit_length_le exec_advQueryStub exec_advHaltStub
  AdvStepOutcomeAt adv_step_classify_at)

/-! ## §1. Register embedding, boot/halt/fallback gadgets, and `ShortAnsAt` budget monotonicity -/

section Gadgets1

private theorem bitsToNat_testBit_lt :
    ∀ (bs : List Bool) (k : ℕ) (_ : k < bs.length), (bitsToNat bs).testBit k = bs[k]
  | [], _, hk => by simp at hk
  | b :: _, 0, _ => by cases b <;> simp [bitsToNat]
  | b :: rest, k + 1, hk => by
      simp only [bitsToNat, List.getElem_cons_succ, Nat.testBit_succ]
      rw [show ((if b then 1 else 0) + 2 * bitsToNat rest) / 2 = bitsToNat rest by cases b <;> simp; pm_omega]
      exact bitsToNat_testBit_lt rest k (by simp at hk; pm_omega)

theorem unpackWords_writeWords_packBits {w : ℕ} (hw : 0 < w) (m : ℕ → ℕ) (a : ℕ) (bs : List Bool) :
    unpackWords w (writeWords m a (packBits w bs)) a bs.length = bs := by
  refine List.ext_getElem (unpackWords_length hw _ a bs.length) fun i _ h2 => ?_
  rw [unpackWords_getElem hw _ a bs.length i h2]
  have hj : i / w < (packBits w bs).length := by rw [packBits_length hw]; exact wordsFor_gt_div_of_lt hw h2
  rw [writeWords_in m a (packBits w bs) (i / w) hj, packBits_getElem bs (i / w) hj]
  have hdiv := Nat.div_add_mod i w; rw [Nat.mul_comm] at hdiv
  have hmod : i % w < ((bs.drop (i / w * w)).take w).length := by
    simp only [List.length_take, List.length_drop]; have := Nat.mod_lt i hw; pm_omega
  rw [bitsToNat_testBit_lt _ (i % w) hmod, List.getElem_take, List.getElem_drop]; congr 1

theorem wordsFor_one_of_le {w n : ℕ} (hw : 1 ≤ w) (hpos : 1 ≤ n) (hle : n ≤ w) : wordsFor w n = 1 := by
  simp only [wordsFor, show w ≠ 0 by pm_omega, ↓reduceIte]
  rw [show n + w - 1 = w + (n - 1) by pm_omega, Nat.add_div_left _ (by pm_omega), Nat.div_eq_of_lt (by pm_omega)]

theorem wordsFor_le_one_of_le {w n : ℕ} (hw : 1 ≤ w) (hle : n ≤ w) : wordsFor w n ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp only [wordsFor, show w ≠ 0 by pm_omega, ↓reduceIte]; rw [Nat.div_eq_of_lt (by pm_omega)]; decide
  · exact le_of_eq (wordsFor_one_of_le hw hpos hle)

private theorem unpackWords_one_word {w a : ℕ} (hw : 1 ≤ w) {m : ℕ → ℕ} {bs : List Bool}
    (hLen : bs.length ≤ w) (hm : m a = (packBits w bs).headD 0) :
    unpackWords w m a bs.length = bs := by
  by_cases h0 : bs = []
  · simp [h0, unpackWords]
  · have hLen1 : (packBits w bs).length = 1 := by
      rw [packBits_length (by pm_omega)]; exact wordsFor_one_of_le hw (List.length_pos_of_ne_nil h0) hLen
    rcases hpk : packBits w bs with _ | ⟨v, _ | _⟩ <;> simp [hpk] at hLen1
    have hmEq : m = writeWords m a (packBits w bs) := by
      funext x; rw [hpk, writeWords_cons, writeWords_nil]
      by_cases hx : x = a <;> simp [hx, hm, hpk]
    conv_lhs => rw [hmEq]
    exact unpackWords_writeWords_packBits (by pm_omega) m a bs

private theorem fits_packBits_headD {w : ℕ} (bs : List Bool) : Fits w ((packBits w bs).headD 0) := by
  rcases hpk : packBits w bs with _ | ⟨v, _⟩
  · exact Nat.two_pow_pos w
  · exact packBits_mem_lt bs (by rw [hpk]; simp)

/-- Embed `p_A`'s registers `Fin r_A` into `fA 0 .. fA (r_A - 1)` inside `linkRegs r_R (r_A + 1)`,
reserving `fA r_A` (`regAbortPtr`) as a dedicated preserved pointer for `abortPC`. -/
@[expose] def embA1 {r_R r_A : ℕ} (j : Fin r_A) : Fin (linkRegs r_R (r_A + 1)) :=
  fA (r_R := r_R) ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩

/-- Preserved register holding `abortOutBase` throughout `linkProg1`. -/
@[expose] def regAbortPtr {r_R r_A : ℕ} : Fin (linkRegs r_R (r_A + 1)) :=
  fA (r_R := r_R) ⟨r_A, Nat.lt_succ_self r_A⟩

/-- Preserved register (`sysReg 21`) holding `(BitCodec.encode dOut).length` throughout `linkProg1`. -/
abbrev regAbortLen {r_R r_A : ℕ} : Fin (linkRegs r_R (r_A + 1)) :=
  regPaused (r_R := r_R) (r_A := r_A + 1)

theorem embA1_injective {r_R r_A : ℕ} : Function.Injective (embA1 (r_R := r_R) (r_A := r_A)) :=
  fun _ _ h => Fin.ext (Fin.mk.inj (fA_injective h))

theorem embA1_ne_regAbortPtr {r_R r_A : ℕ} (j : Fin r_A) :
    embA1 (r_R := r_R) j ≠ regAbortPtr (r_R := r_R) (r_A := r_A) :=
  fun h => Nat.ne_of_lt j.isLt (Fin.mk.inj (fA_injective h))

theorem sysReg_ne_embA1 {r_R r_A : ℕ} (k : ℕ) (hk : k < 22) (j : Fin r_A) :
    sysReg (r_R := r_R) (r_A := r_A + 1) k hk ≠ embA1 j :=
  sysReg_ne_fA k hk ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩

theorem sysReg_ne_regAbortPtr {r_R r_A : ℕ} (k : ℕ) (hk : k < 22) :
    sysReg (r_R := r_R) (r_A := r_A + 1) k hk ≠ regAbortPtr :=
  sysReg_ne_fA k hk ⟨r_A, Nat.lt_succ_self r_A⟩

theorem fR_ne_embA1 {r_R r_A : ℕ} (i : Fin r_R) (j : Fin r_A) :
    fR (r_A := r_A + 1) i ≠ embA1 j :=
  fR_ne_fA i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩

theorem fR_ne_regAbortPtr {r_R r_A : ℕ} (i : Fin r_R) :
    fR (r_A := r_A + 1) i ≠ regAbortPtr (r_R := r_R) (r_A := r_A) :=
  fR_ne_fA i ⟨r_A, Nat.lt_succ_self r_A⟩

theorem isRelocPreservedReg_embA1 {r_R r_A : ℕ} (mode : CapMode) (j : Fin r_A) :
    IsRelocPreservedReg mode (embA1 (r_R := r_R) j) :=
  isRelocPreservedReg_fA mode ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩

theorem isRelocPreservedReg_regAbortPtr {r_R r_A : ℕ} (mode : CapMode) :
    IsRelocPreservedReg mode (regAbortPtr (r_R := r_R) (r_A := r_A)) :=
  isRelocPreservedReg_fA mode ⟨r_A, Nat.lt_succ_self r_A⟩

theorem isRelocPreservedReg_regAbortLen {r_R r_A : ℕ} (mode : CapMode) :
    IsRelocPreservedReg mode (regAbortLen (r_R := r_R) (r_A := r_A)) :=
  isRelocPreservedReg_sys mode 21 (by decide) (by repeat' (apply And.intro); all_goals decide)

/-- Functional specification of zeroing `[0, nWords)`. -/
@[expose] def zeroMemBelow (m : ℕ → ℕ) (nWords : ℕ) : ℕ → ℕ :=
  fun a => if a < nWords then 0 else m a

/-- 6-instruction loop zeroing `mem[0 .. nWords)` (`4 * nWords + 3` steps). -/
@[expose] def zeroWordsCode {r_R r_A : ℕ} (basePC nWords : ℕ) :
    RAMProgram (linkRegs r_R (r_A + 1)) :=
  [.const regTmp1 0, .const regTmp2 nWords, .branch (.eq regTmp1 regTmp2) (basePC + 6),
   .store regTmp1 regZero, .bin .add regTmp1 regTmp1 regOne, .jump (basePC + 2)]

@[simp] theorem zeroWordsCode_length {r_R r_A : ℕ} (basePC nWords : ℕ) :
    (zeroWordsCode (r_R := r_R) (r_A := r_A) basePC nWords).length = 6 := rfl

theorem zeroWordsCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A w maxTime : ℕ} {p : RAMProgram (linkRegs r_R (r_A + 1))}
    (basePC nWords : ℕ) (hFit : Fits w nWords)
    (hProg : ProgAt p basePC (zeroWordsCode basePC nWords))
    (c : RAMCfg (linkRegs r_R (r_A + 1))) (hpc : c.pc = basePC)
    (hZ : c.data.regs regZero = 0) (hO : c.data.regs regOne = 1)
    (hTime : c.time + (4 * nWords + 3) ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs r_R (r_A + 1)),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 6 ∧ c'.data.mem = zeroMemBelow c.data.mem nWords ∧
      c'.queries = c.queries ∧ c'.touched ⊆ c.touched ∪ Finset.Ico 0 nWords ∧
      c'.time ≤ c.time + (4 * nWords + 3) ∧
      ∀ rg : Fin (linkRegs r_R (r_A + 1)), rg ≠ regTmp1 → rg ≠ regTmp2 → c'.data.regs rg = c.data.regs rg := by
  obtain ⟨c', hc', hpc', hmem', hq', htc', ht', hrg'⟩ :=
    Computational.Proofs.WordRAM.Link.TransducerLink2.zeroWordsCode_exec (spec := spec) (maxTime := maxTime)
      regZero regOne regTmp1 regTmp2 (by simp [List.nodup_cons, regZero, regOne, regTmp1, regTmp2, sysReg, Fin.ext_iff])
      0 nWords basePC (by simpa using hFit) (by simpa [zeroWordsCode, TransducerLink2.zeroWordsCode] using hProg) c hpc hZ hO hTime
  refine ⟨c', hc', hpc', ?_, hq', by rw [htc']; simp, ht', hrg'⟩
  rw [hmem']; funext a; simp [zeroMemBelow, TransducerLink2.zeroMemRange]

/-- 5-instruction `hHandlerPC` gadget canonicalizing `p_A`'s `Bool` output (`b :: rem` at
`regAPtr`) into `writeWords mem bankBase (1 :: packBits w [b])` (`5` steps, `0` queries). -/
@[expose] def boolLoadAtBankCode {r_R r_A : ℕ} : RAMProgram (linkRegs r_R (r_A + 1)) :=
  [.load regTmp1 regAPtr, .bin .and regTmp1 regTmp1 regOne, .store regBank regOne,
   .bin .add regTmp2 regBank regOne, .store regTmp2 regTmp1]

@[simp] theorem boolLoadAtBankCode_length {r_R r_A : ℕ} :
    (boolLoadAtBankCode (r_R := r_R) (r_A := r_A)).length = 5 := rfl

theorem boolLoadAtBankCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A w maxTime : ℕ} {p : RAMProgram (linkRegs r_R (r_A + 1))}
    (basePC bankBase addrBound : ℕ) (hw : 1 ≤ w) (hBankFit : Fits w (bankBase + 1))
    (hProg : ProgAt p basePC (boolLoadAtBankCode (r_R := r_R) (r_A := r_A)))
    (c : RAMCfg (linkRegs r_R (r_A + 1))) (b : Bool) (rem : List Bool)
    (hpc : c.pc = basePC) (hO : c.data.regs regOne = 1) (hBank : c.data.regs regBank = bankBase)
    (hAPtrLt : c.data.regs regAPtr < addrBound)
    (hOutEq : unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) = b :: rem)
    (hTime : c.time + 5 ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs r_R (r_A + 1)),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 5 ∧
      c'.data.mem = writeWords c.data.mem bankBase (1 :: packBits w (BitCodec.encode b)) ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico 0 addrBound ∪ Finset.Ico bankBase (bankBase + 2) ∧
      c'.time ≤ c.time + 5 ∧
      ∀ rg : Fin (linkRegs r_R (r_A + 1)),
        rg ≠ regTmp1 → rg ≠ regTmp2 → c'.data.regs rg = c.data.regs rg := by
  have hLenPos : 0 < c.data.regs regALen := by
    have hL := unpackWords_length (w := w) (by pm_omega) c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)
    rw [hOutEq] at hL; simp at hL; pm_omega
  have hBit0 : (c.data.mem (c.data.regs regAPtr)).testBit 0 = b := by
    have hG := unpackWords_getElem (w := w) (by pm_omega) c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) 0 hLenPos
    have h0 : (unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen))[0]'(by
        rw [unpackWords_length (w := w) (by pm_omega)]; exact hLenPos) = b := by simp [hOutEq]
    simpa [Nat.zero_div, Nat.add_zero, Nat.zero_mod, h0] using hG.symm
  let bNat : ℕ := if b then 1 else 0
  have hAndEq : c.data.mem (c.data.regs regAPtr) &&& 1 = bNat := by
    rw [Nat.and_one_is_mod, Nat.testBit_zero] at *; dsimp [bNat]; cases b <;> simp_all
  have hFitB : Fits w bNat := by
    unfold Fits; dsimp [bNat]; cases b <;> [exact Nat.two_pow_pos w; exact Nat.one_lt_two_pow (by pm_omega)]
  have hs := ramExec_straight (spec := spec) (w := w) (maxTime := maxTime)
    (is := boolLoadAtBankCode (r_R := r_R) (r_A := r_A)) hProg hpc
    ⟨by fast_ram_upd; rw [hO, hAndEq]; exact hFitB, by fast_ram_upd; rw [hBank, hO]; exact hBankFit, trivial⟩ (by simp; pm_omega)
  have hPackB : packBits w (BitCodec.encode b) = [bNat] := by
    change packBits w [b] = [bNat]
    have hLen : (packBits w [b]).length = 1 := by
      rw [packBits_length (by pm_omega), List.length_singleton]; exact wordsFor_one_of_le hw le_rfl hw
    refine List.ext_getElem (by simp [hLen]) fun i hi1 _ => ?_
    obtain rfl : i = 0 := by pm_omega
    rw [packBits_getElem [b] 0 hi1]
    simp only [Nat.zero_mul, List.drop_zero, List.take_of_length_le (by simp; pm_omega : ([b]).length ≤ w)]
    cases b <;> rfl
  refine ⟨_, hs, rfl, ?_, rfl, ?_, by simp, fun rg h1 h2 =>
    straightData_regs_of_not_mem _ c.data rg (by simp [boolLoadAtBankCode, AutoLinkNativeRamExec.straightWrittenRegs, h1, h2])⟩
  · rw [hPackB]; dsimp only [boolLoadAtBankCode]; fast_ram_upd
    rw [hBank, hO, hAndEq, writeWords_cons, writeWords_cons, writeWords_nil]
  · intro x hx
    dsimp only [boolLoadAtBankCode, straightTouched, straightData, RAMData.set, RAMBinOp.eval] at hx
    repeat (first | rw [Function.update_self] at hx | rw [Function.update_of_ne (by fast_ram_ne)] at hx)
    rw [hBank, hO] at hx; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_Ico] at hx ⊢
    rcases hx with rfl | rfl | rfl | hc <;> [exact Or.inr ⟨by pm_omega, by pm_omega⟩; exact Or.inr ⟨le_rfl, by pm_omega⟩;
      exact Or.inl (Or.inr ⟨Nat.zero_le _, hAPtrLt⟩); exact Or.inl (Or.inl hc)]

/-- Pluggable `qHandlerPC` fallback contract (Proto audit finding 1b). -/
structure FallbackSpec {ιG : Type} (G : OracleSpec ιG)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_R r_A : ℕ} (w nAns_A stageBase dfltBase dfltWords fallbackLen fallbackSteps : ℕ)
    (fallbackCode : ℕ → RAMProgram (linkRegs r_R (r_A + 1))) : Prop where
  len_eq : ∀ basePC, (fallbackCode basePC).length = fallbackLen
  steps_le : fallbackSteps ≤ 64
  dfltWords_pos : 1 ≤ dfltWords
  cap_inert :
    ∀ basePC bootDonePC dLen (dPCs : List ℕ),
      bootDonePC ≤ basePC →
      (∀ dPC ∈ dPCs, basePC + fallbackLen ≤ dPC ∨ dPC + dLen ≤ basePC) →
      ∀ instr ∈ fallbackCode basePC, CapInertInstr bootDonePC dLen dPCs instr
  bits_le :
    ∀ basePC,
      w ≤ 192 →
      dfltBase < 2 ^ 192 →
      basePC + fallbackLen < 2 ^ 192 →
      ((fallbackCode basePC).map ramInstrBits).sum ≤ 4096
  exec :
    ∀ {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
      {maxTime : ℕ} {p : RAMProgram (linkRegs r_R (r_A + 1))}
      (basePC : ℕ) (_hProg : ProgAt p basePC (fallbackCode basePC))
      (gq : G.Domain) (c : RAMCfg (linkRegs r_R (r_A + 1))),
      c.pc = basePC →
      c.data.regs regZero = 0 →
      c.data.regs regOne = 1 →
      c.data.regs regW = w →
      c.data.regs regStage = stageBase →
      unpackWords w c.data.mem stageBase (c.data.regs regALen) = BitCodec.encode gq →
      dfltBase + dfltWords < 2 ^ w →
      c.time + fallbackSteps ≤ maxTime →
      ∃ (c' : RAMCfg (linkRegs r_R (r_A + 1))) (dAns : G.Range gq),
        ramExec (spec := W) w p maxTime c = ramExec (spec := W) w p maxTime c' ∧
        c'.pc = basePC + fallbackLen ∧
        ShortAnsAt G (fun _ => nAns_A) gq dAns ∧
        c'.data.regs regOutLen ≤ nAns_A ∧
        BitCodec.encode gq ++
            unpackWords w c'.data.mem (c'.data.regs regOutPtr) (c'.data.regs regOutLen) =
          BitCodec.encode (⟨gq, dAns⟩ : Σ q', G.Range q') ∧
        dfltBase ≤ c'.data.regs regOutPtr ∧
        c'.data.regs regOutPtr + wordsFor w (c'.data.regs regOutLen) ≤ dfltBase + dfltWords ∧
        (∀ addr, (addr < dfltBase ∨ dfltBase + dfltWords ≤ addr) →
          c'.data.mem addr = c.data.mem addr) ∧
        c'.queries = c.queries ∧
        c'.touched ⊆ c.touched ∪ Finset.Ico stageBase (stageBase + 1) ∪
          Finset.Ico dfltBase (dfltBase + dfltWords) ∧
        c'.time ≤ c.time + fallbackSteps ∧
        ∀ rg : Fin (linkRegs r_R (r_A + 1)),
          rg ∉ ([regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur] :
            List (Fin (linkRegs r_R (r_A + 1)))) →
          c'.data.regs rg = c.data.regs rg

/-- 4-instruction constant-word fallback gadget writing `packBits w dAnsBits` (`≤ 1` word) to
`dfltBase` (`[false, false]` for `KeyInd`/`Auth`, `[false]` for `SM.spec`/option games). -/
@[expose] def constWordFallbackCode {r_R r_A : ℕ} (w dfltBase : ℕ) (dAnsBits : List Bool)
    (_basePC : ℕ) : RAMProgram (linkRegs r_R (r_A + 1)) :=
  [ .const regOutPtr dfltBase,
    .const regTmp1 ((packBits w dAnsBits).headD 0),
    .store regOutPtr regTmp1,
    .const regOutLen dAnsBits.length ]

private theorem natFieldBits_sysReg_le_12 {r_R r_A k : ℕ} (hk : k < 22) :
    natFieldBits (sysReg (r_R := r_R) (r_A := r_A) k hk).val ≤ 12 := by
  have hlt : (sysReg (r_R := r_R) (r_A := r_A) k hk).val < 2 ^ 5 := by simp [sysReg]; pm_omega
  exact le_trans (natFieldBits_le_of_lt_pow hlt) (by pm_omega)

theorem constWordFallback_spec {ιG : Type} (G : OracleSpec ιG)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_R r_A : ℕ} (w nAns_A stageBase dfltBase : ℕ) (dAnsBits : List Bool)
    (hw : 2 ≤ w) (hLenW : dAnsBits.length ≤ w) (hLenAns : dAnsBits.length ≤ nAns_A)
    (hDefault : ∀ gq : G.Domain, ∃ dAns : G.Range gq,
      BitCodec.encode (⟨gq, dAns⟩ : Σ q', G.Range q') = BitCodec.encode gq ++ dAnsBits) :
    FallbackSpec (r_R := r_R) (r_A := r_A) G w nAns_A stageBase dfltBase 1 4 4
      (constWordFallbackCode w dfltBase dAnsBits) where
  len_eq _ := rfl
  steps_le := by decide
  dfltWords_pos := le_rfl
  cap_inert _ _ _ _ _ _ instr hMem := by
    simp only [constWordFallbackCode, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl
    · exact not_isProtectedCapReg_sys (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact not_isProtectedCapReg_sys (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · trivial
    · exact not_isProtectedCapReg_sys (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  bits_le _ hw192 hDflt _ := by
    have hWordLt := lt_of_lt_of_le (fits_packBits_headD (w := w) dAnsBits) (Nat.pow_le_pow_right (by decide) hw192)
    have hB : ∀ x < 2 ^ 192, natFieldBits x ≤ 386 := fun _ h => le_trans (natFieldBits_le_of_lt_pow h) (by pm_omega)
    have := hB _ hDflt; have := hB _ hWordLt; have := hB _ (show dAnsBits.length < 2 ^ 192 by pm_omega)
    have := natFieldBits_sysReg_le_12 (r_R := r_R) (r_A := r_A + 1) (k := 14) (by decide)
    have := natFieldBits_sysReg_le_12 (r_R := r_R) (r_A := r_A + 1) (k := 15) (by decide)
    have := natFieldBits_sysReg_le_12 (r_R := r_R) (r_A := r_A + 1) (k := 16) (by decide)
    simp only [constWordFallbackCode, List.map, List.sum_cons, List.sum_nil, ramInstrBits]
    dsimp only [regOutPtr, regOutLen, regTmp1] at *; pm_omega
  exec {ιW W _ _ maxTime p} basePC hProg gq c hpc _ _ _ _ _ hDfltFit hTime := by
    obtain ⟨dAns, hdAns⟩ := hDefault gq
    let code := constWordFallbackCode (r_R := r_R) (r_A := r_A) w dfltBase dAnsBits basePC
    have hs := ramExec_straight (spec := W) (w := w) (maxTime := maxTime) (is := code) hProg hpc
      ⟨by unfold Fits; pm_omega, fits_packBits_headD dAnsBits, lt_of_le_of_lt hLenW Nat.lt_two_pow_self, trivial⟩
      (by dsimp [code, constWordFallbackCode]; pm_omega)
    have hTc4 : straightTouched code c.data c.touched = insert dfltBase c.touched := by
      dsimp only [code, constWordFallbackCode, straightTouched]; fast_ram_upd
    have hOP4 : (straightData code c.data).regs regOutPtr = dfltBase := by
      dsimp only [code, constWordFallbackCode]; fast_ram_upd
    have hOL4 : (straightData code c.data).regs regOutLen = dAnsBits.length := by
      dsimp only [code, constWordFallbackCode]; fast_ram_upd
    have hMem4 : (straightData code c.data).mem = Function.update c.data.mem dfltBase ((packBits w dAnsBits).headD 0) := by
      dsimp only [code, constWordFallbackCode]; fast_ram_upd
    have hUnp : unpackWords w (straightData code c.data).mem dfltBase dAnsBits.length = dAnsBits :=
      unpackWords_one_word (by pm_omega) hLenW (by rw [hMem4, Function.update_self])
    have hWF1 := wordsFor_le_one_of_le (by pm_omega) hLenW
    refine ⟨_, dAns, hs, rfl,
      by change (BitCodec.encode (⟨gq, dAns⟩ : Σ q', G.Range q')).length ≤ (BitCodec.encode gq).length + nAns_A
         rw [hdAns, List.length_append]; pm_omega,
      by rw [hOL4]; exact hLenAns, by rw [hOP4, hOL4, hUnp, hdAns], by rw [hOP4], by rw [hOP4, hOL4]; pm_omega,
      fun addr hOut => by rw [hMem4]; exact Function.update_of_ne (by rcases hOut with h | h <;> pm_omega) _ _,
      rfl, fun x hx => by
        rw [hTc4] at hx
        rcases Finset.mem_insert.1 hx with rfl | hx'
        · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨le_rfl, by pm_omega⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx'),
      by dsimp [code, constWordFallbackCode]; pm_omega,
      fun rg hrg => straightData_regs_of_not_mem code c.data rg (by
        simp only [code, constWordFallbackCode, AutoLinkNativeRamExec.straightWrittenRegs,
          List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg ⊢; exact ⟨hrg.1, hrg.2.2.1, hrg.2.1⟩)⟩

end Gadgets1

section Link1Prog

/-- Bundle of static code-generation parameters for `linkProg1`. -/
structure Link1Params (r_R r_A : ℕ) where
  w : ℕ
  n_in : ℕ
  n : ℕ
  nAns_A : ℕ
  n_q : ℕ
  mode : CapMode
  caps : Fin 4 → ℕ
  addrBound : ℕ
  bankBase : ℕ
  bankSize : ℕ
  stageBase : ℕ
  dfltBase : ℕ
  dfltWords : ℕ
  abortOutBase : ℕ
  abortOutLen : ℕ
  abortWordVal : ℕ
  p_init : RAMProgram r_R
  p_handle : RAMProgram r_R
  p_fin : RAMProgram r_R
  p_A : RAMProgram r_A
  fallbackLen : ℕ
  fallbackSteps : ℕ
  fallbackCode : ℕ → RAMProgram (linkRegs r_R (r_A + 1))

namespace Link1Params

@[expose] def initWords {r_R r_A : ℕ} (P : Link1Params r_R r_A) : ℕ := 1 + wordsFor P.w P.n_in
@[expose] def bootDonePC {r_R r_A : ℕ} (_ : Link1Params r_R r_A) : ℕ := 6
@[expose] def abortPC {r_R r_A : ℕ} (_ : Link1Params r_R r_A) : ℕ := 30
@[expose] def initBasePC {r_R r_A : ℕ} (_ : Link1Params r_R r_A) : ℕ := 31
@[expose] def initExitPC {r_R r_A : ℕ} (P : Link1Params r_R r_A) : ℕ :=
  P.initBasePC + relocOff P.mode P.p_init P.p_init.length
@[expose] def qHandlerPC {r_R r_A : ℕ} (P : Link1Params r_R r_A) : ℕ := P.initExitPC + 1
@[expose] def loadQPC {r_R r_A : ℕ} (P : Link1Params r_R r_A) : ℕ := P.qHandlerPC + 23
@[expose] def handleBasePC {r_R r_A : ℕ} (P : Link1Params r_R r_A) : ℕ := P.qHandlerPC + 48
@[expose] def handleExitPC {r_R r_A : ℕ} (P : Link1Params r_R r_A) : ℕ :=
  P.handleBasePC + relocOff P.mode P.p_handle P.p_handle.length
@[expose] def fallbackPC {r_R r_A : ℕ} (P : Link1Params r_R r_A) : ℕ := P.handleExitPC + 3
@[expose] def packBasePC {r_R r_A : ℕ} (P : Link1Params r_R r_A) : ℕ := P.fallbackPC + P.fallbackLen
@[expose] def packDonePC {r_R r_A : ℕ} (P : Link1Params r_R r_A) : ℕ := P.packBasePC + 45
@[expose] def hHandlerPC {r_R r_A : ℕ} (P : Link1Params r_R r_A) : ℕ := P.packBasePC + 46
@[expose] def finBasePC {r_R r_A : ℕ} (P : Link1Params r_R r_A) : ℕ := P.hHandlerPC + 5
@[expose] def finExitPC {r_R r_A : ℕ} (P : Link1Params r_R r_A) : ℕ :=
  P.finBasePC + relocOff P.mode P.p_fin P.p_fin.length
@[expose] def advBasePC {r_R r_A : ℕ} (P : Link1Params r_R r_A) : ℕ := P.finExitPC + 1
@[expose] def totalAddrBound {r_R r_A : ℕ} (P : Link1Params r_R r_A) : ℕ := P.abortOutBase + 1

section Segments

variable {r_R r_A : ℕ} (P : Link1Params r_R r_A)

/-- Preamble (`[0, 31)`): `constBootHeader` (`0..5`), system regs (`6..9`), `abortPC` word setup
(`10..13`), `copyWordsCode` (`14..22`), `zeroWordsCode` (`23..28`), `.jump 31` (`29`), and
`abortPC` `.halt regAbortPtr regAbortLen` (`30`). -/
@[expose] def bootAndAbortSeg : RAMProgram (linkRegs r_R (r_A + 1)) :=
  constBootHeader P.w (P.caps 0) (P.caps 1) (P.caps 2) (P.caps 3) ++
  [ .const regW P.w,
    .const regBank P.bankBase,
    .const regBankSz P.bankSize,
    .const regStage P.stageBase,
    .const regAbortPtr P.abortOutBase,
    .const regAbortLen P.abortOutLen,
    .const regTmp1 P.abortWordVal,
    .store regAbortPtr regTmp1 ] ++
  copyWordsCode regOne regTmp1 regTmp2 regTmp3 regCur 0 P.bankBase P.initWords 14 ++
  zeroWordsCode 23 P.initWords ++
  [ .jump 31,
    .halt regAbortPtr regAbortLen ]

@[simp] theorem bootAndAbortSeg_length : P.bootAndAbortSeg.length = 31 := rfl

/-- Query-entry preamble (`[qHandlerPC, handleBasePC)`, `48` instructions). -/
@[expose] def qPreSeg : RAMProgram (linkRegs r_R (r_A + 1)) :=
  [.const regSrcB 0] ++
  streamAppendCode regAPtr regALen regStage regSrcB regZero regOne regW
    regCur regTmp1 regTmp2 regTmp3 (P.qHandlerPC + 1) ++
  ramLoadAtBankCode regAPtr regALen P.loadQPC

@[simp] theorem qPreSeg_length : P.qPreSeg.length = 48 := rfl

/-- Post-`handleP` clamp + fallback + `concatPackToACode` + return jump. -/
@[expose] def qPostSeg : RAMProgram (linkRegs r_R (r_A + 1)) :=
  [ .const regTmp1 (min P.nAns_A (2 ^ P.w - 1)),
    .branch (.lt regTmp1 regOutLen) P.fallbackPC,
    .jump P.packBasePC ] ++
  P.fallbackCode P.fallbackPC ++
  concatPackToACode P.packBasePC ++
  [ .jump (advDispBasePC P.advBasePC P.p_A) ]

theorem qPostSeg_length (hFb : (P.fallbackCode P.fallbackPC).length = P.fallbackLen) :
    P.qPostSeg.length = 49 + P.fallbackLen := by
  simp [qPostSeg, hFb]; pm_omega

/-- Compiled bank-0 adversary unit placed at `P.advBasePC`. -/
@[expose] def advSeg : RAMProgram (linkRegs r_R (r_A + 1)) :=
  compileAdvUnit embA1 regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
    P.advBasePC P.qHandlerPC P.hHandlerPC P.abortPC P.p_A

/-- **Complete linked 1-stage native word-RAM program (`P.prog`)**. -/
@[expose] def prog : RAMProgram (linkRegs r_R (r_A + 1)) :=
  P.bootAndAbortSeg ++
  relocProg P.w P.n_q P.mode P.p_init P.initBasePC P.initExitPC P.abortPC ++
  [ .jump P.advBasePC ] ++
  P.qPreSeg ++
  relocProg P.w P.n_q P.mode P.p_handle P.handleBasePC P.handleExitPC P.abortPC ++
  P.qPostSeg ++
  boolLoadAtBankCode ++
  relocProg P.w P.n_q P.mode P.p_fin P.finBasePC P.finExitPC P.abortPC ++
  [ .halt regOutPtr regOutLen ] ++
  P.advSeg

/-- Combined list of all `queryDispatchCode` blocks across `p_init`, `p_handle`, and `p_fin`. -/
@[expose] def allDBlocks : List (DEntry r_R (r_A + 1)) :=
  relocDBlocks P.mode P.p_init P.initBasePC P.abortPC ++
  relocDBlocks P.mode P.p_handle P.handleBasePC P.abortPC ++
  relocDBlocks P.mode P.p_fin P.finBasePC P.abortPC

theorem prog_length_eq (hFb : (P.fallbackCode P.fallbackPC).length = P.fallbackLen) :
    P.prog.length = P.advBasePC + P.advSeg.length := by
  simp only [prog, List.length_append, bootAndAbortSeg_length, relocProg_length_eq_relocOff,
    List.length_singleton, qPreSeg_length, qPostSeg_length P hFb, boolLoadAtBankCode_length,
    advBasePC, finExitPC, finBasePC, hHandlerPC, packBasePC, fallbackPC, handleExitPC,
    handleBasePC, qHandlerPC, initExitPC, initBasePC]
  pm_omega

private theorem progAt_singleton {r : ℕ} {p : RAMProgram r} {pc : ℕ} {ins : RAMInstr r}
    (h : ProgAt p pc [ins]) : p[pc]? = some ins := by simpa using h 0 (by simp)

/-- Extract `ProgAt` certificates for every segment of `P.prog`. -/
theorem prog_segments (hFb : (P.fallbackCode P.fallbackPC).length = P.fallbackLen) :
    ProgAt P.prog 0 P.bootAndAbortSeg ∧
    ProgAt P.prog P.initBasePC
      (relocProg P.w P.n_q P.mode P.p_init P.initBasePC P.initExitPC P.abortPC) ∧
    P.prog[P.initExitPC]? = some (.jump P.advBasePC) ∧
    ProgAt P.prog P.qHandlerPC P.qPreSeg ∧
    ProgAt P.prog P.handleBasePC
      (relocProg P.w P.n_q P.mode P.p_handle P.handleBasePC P.handleExitPC P.abortPC) ∧
    ProgAt P.prog P.handleExitPC P.qPostSeg ∧
    ProgAt P.prog P.hHandlerPC boolLoadAtBankCode ∧
    ProgAt P.prog P.finBasePC
      (relocProg P.w P.n_q P.mode P.p_fin P.finBasePC P.finExitPC P.abortPC) ∧
    P.prog[P.finExitPC]? = some (.halt regOutPtr regOutLen) ∧
    ProgAt P.prog P.advBasePC P.advSeg := by
  have hAll : ProgAt P.prog 0 P.prog := fun i hi => by rw [Nat.zero_add]; exact List.getElem?_eq_getElem hi
  obtain ⟨h0_8, h9⟩ := ProgAt.split_append (p := P.prog) hAll
  obtain ⟨h0_7, h8⟩ := ProgAt.split_append h0_8; obtain ⟨h0_6, h7⟩ := ProgAt.split_append h0_7
  obtain ⟨h0_5, h6⟩ := ProgAt.split_append h0_6; obtain ⟨h0_4, h5⟩ := ProgAt.split_append h0_5
  obtain ⟨h0_3, h4⟩ := ProgAt.split_append h0_4; obtain ⟨h0_2, h3⟩ := ProgAt.split_append h0_3
  obtain ⟨h0_1, h2⟩ := ProgAt.split_append h0_2; obtain ⟨h0, h1⟩ := ProgAt.split_append h0_1
  simp only [List.length_append, bootAndAbortSeg_length, relocProg_length_eq_relocOff,
    List.length_singleton, qPreSeg_length, qPostSeg_length P hFb, boolLoadAtBankCode_length,
    Nat.zero_add] at h1 h2 h3 h4 h5 h6 h7 h8 h9
  have hAdj : ∀ {q : RAMProgram _} {a b : ℕ}, ProgAt P.prog a q → a = b → ProgAt P.prog b q := fun h e => e ▸ h
  have hPCs :
      P.initBasePC + relocOff P.mode P.p_init P.p_init.length + 1 + 48 +
        relocOff P.mode P.p_handle P.p_handle.length + (49 + P.fallbackLen) = P.hHandlerPC ∧
      P.initBasePC + relocOff P.mode P.p_init P.p_init.length + 1 + 48 +
        relocOff P.mode P.p_handle P.p_handle.length + (49 + P.fallbackLen) + 5 = P.finBasePC ∧
      P.initBasePC + relocOff P.mode P.p_init P.p_init.length + 1 + 48 +
        relocOff P.mode P.p_handle P.p_handle.length + (49 + P.fallbackLen) + 5 +
        relocOff P.mode P.p_fin P.p_fin.length = P.finExitPC ∧
      P.initBasePC + relocOff P.mode P.p_init P.p_init.length + 1 + 48 +
        relocOff P.mode P.p_handle P.p_handle.length + (49 + P.fallbackLen) + 5 +
        relocOff P.mode P.p_fin P.p_fin.length + 1 = P.advBasePC := by
    dsimp [advBasePC, finExitPC, finBasePC, hHandlerPC, packBasePC, fallbackPC, handleExitPC,
      handleBasePC, qHandlerPC, initExitPC, initBasePC]; pm_omega
  exact ⟨h0, h1, progAt_singleton h2, h3, h4, h5, hAdj h6 hPCs.1, hAdj h7 hPCs.2.1,
    progAt_singleton (hAdj h8 hPCs.2.2.1), hAdj h9 hPCs.2.2.2⟩

private theorem relocDBlocks_bounds_local {p_R : RAMProgram r_R} {basePC : ℕ}
    {blk : DEntry r_R (r_A + 1)}
    (hMem : blk ∈ relocDBlocks P.mode p_R basePC P.abortPC) :
    basePC ≤ blk.1 ∧ blk.1 + queryDispatchLen P.mode ≤ basePC + relocOff P.mode p_R p_R.length := by
  have hAux : ∀ curPC (rem : RAMProgram r_R),
      blk ∈ NativePhaseReloc.relocDBlocksAux (r_A := r_A + 1) P.mode P.abortPC curPC rem →
      curPC ≤ blk.1 ∧
      blk.1 + queryDispatchLen P.mode ≤ curPC + (rem.map (NativePhaseReloc.relocInstrLen P.mode)).sum := by
    intro curPC rem; induction rem generalizing curPC with
    | nil => intro h; simp [NativePhaseReloc.relocDBlocksAux] at h
    | cons ins rest ih =>
        intro h; cases ins with
        | query _ _ _ _ =>
            dsimp only [NativePhaseReloc.relocDBlocksAux] at h
            rcases List.mem_cons.1 h with rfl | hRest
            · cases P.mode <;> simp [queryDispatchLen, NativePhaseReloc.relocInstrLen,
                NativePhaseReloc.relocQueryLen] <;> pm_omega
            · obtain ⟨h1, h2⟩ := ih _ hRest; simp [NativePhaseReloc.relocInstrLen]; pm_omega
        | _ => obtain ⟨h1, h2⟩ := ih _ h; simp only [List.map_cons, List.sum_cons]; pm_omega
  rw [relocOff, List.take_length]; exact hAux basePC p_R hMem

/-- **Syntactic `WellFormedDispatchProg` for `P.prog`**: holds unconditionally regardless of input
or runtime state! -/
local macro "tl1_rok" : tactic =>
  `(tactic| (
    simp only [Bool.not_eq_true', not_isProtectedCapReg_fA, regAbortPtr, regAbortLen, embA1,
      regW, regBank, regBankSz, regStage, regAPtr, regALen, regAOut, regRetIdx,
      regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur, regSrcB, regPaused]
    first | done | rfl | (apply not_isProtectedCapReg_sys <;> decide)))

local macro "tl1_np_simp" : tactic =>
  `(tactic| (
    simp only [progAllowed_cons, progAllowed_nil, InstrAllowed, Bool.not_eq_true',
      not_isProtectedCapReg_fA, regAbortPtr, regAbortLen, embA1,
      regW, regBank, regBankSz, regStage, regAPtr, regALen, regAOut, regRetIdx,
      regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur, regSrcB, regPaused]
    repeat' first | assumption | refine And.intro ?_ ?_
    all_goals first
      | exact trivial
      | exact rfl
      | assumption
      | (apply not_isProtectedCapReg_sys <;> decide)))

theorem wf_dispatch {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (hFbSpec : FallbackSpec G P.w P.nAns_A P.stageBase P.dfltBase P.dfltWords
      P.fallbackLen P.fallbackSteps P.fallbackCode) :
    WellFormedDispatchProg P.w P.n_q P.mode P.prog P.bootDonePC P.allDBlocks := by
  have hFb := hFbSpec.len_eq P.fallbackPC
  have hLenEq := P.prog_length_eq hFb
  obtain ⟨hBootA, hInitP, hInitJ, hQPre, hHandleP, hQPost, hBool, hFinP, hFinH, hAdvP⟩ := P.prog_segments hFb
  generalize hpL_eq : P.prog = pL at *
  have hBoot6 : ProgAt pL 0 (constBootHeader P.w (P.caps 0) (P.caps 1) (P.caps 2) (P.caps 3)) := by
    dsimp only [bootAndAbortSeg] at hBootA
    exact (ProgAt.split_append (ProgAt.split_append (ProgAt.split_append (ProgAt.split_append hBootA).1).1).1).1
  have hOrder : P.bootDonePC = 6 ∧ P.abortPC = 30 ∧ P.initBasePC = 31 ∧
      P.initBasePC ≤ P.initExitPC ∧ P.initExitPC < P.qHandlerPC ∧ P.qHandlerPC < P.handleBasePC ∧
      P.handleBasePC ≤ P.handleExitPC ∧ P.handleExitPC < P.hHandlerPC ∧ P.hHandlerPC < P.finBasePC ∧
      P.finBasePC ≤ P.finExitPC ∧ P.finExitPC < P.advBasePC := by
    dsimp [bootDonePC, abortPC, advBasePC, finExitPC, finBasePC, hHandlerPC, packBasePC,
      fallbackPC, handleExitPC, handleBasePC, qHandlerPC, initExitPC, initBasePC]; pm_omega
  have hBoot := bootPrefixOK_const (spec := unifSpec) P.w 0 pL P.caps 0 hBoot6
  refine wellFormedDispatchProg_of_3reloc (by pm_omega) hBoot.no_query
    (fun hpc hst => boot_step_pc_const hBoot6 hpc hst) hInitP hHandleP hFinP
    (by simp [initExitPC, relocProg_length_eq_relocOff])
    (by simp [handleExitPC, relocProg_length_eq_relocOff])
    (by simp [finExitPC, relocProg_length_eq_relocOff])
    ⟨by pm_omega, hOrder.2.2.2.1, by pm_omega, hOrder.2.2.2.2.2.2.1, by pm_omega, hOrder.2.2.2.2.2.2.2.2.2.1⟩
    (Or.inl ⟨by pm_omega, by pm_omega⟩)
    fun hSafeT pc hpc hge hReg => ?_
  have hS0 : ∀ t, 6 ≤ t → t ≤ 31 → _ := fun t h1 h2 => hSafeT t (Or.inl ⟨h1, h2⟩)
  have hS1 : ∀ t, P.initExitPC ≤ t → t ≤ P.handleBasePC → _ := fun t h1 h2 => hSafeT t (Or.inr (Or.inl ⟨h1, h2⟩))
  have hS2 : ∀ t, P.handleExitPC ≤ t → t ≤ P.finBasePC → _ := fun t h1 h2 => hSafeT t (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
  have hS3 : ∀ t, P.finExitPC ≤ t → _ := fun t h1 => hSafeT t (Or.inr (Or.inr (Or.inr h1)))
  have hAbV := hS0 P.abortPC (by pm_omega) (by pm_omega)
  rcases hReg with hc1 | ⟨hGe1, hc4⟩ | ⟨hGe2, hc7⟩ | hGe3
  · apply capInertInstr_of_instrAllowed
    dsimp only [bootAndAbortSeg] at hBootA
    obtain ⟨hB0123, hBTail⟩ := ProgAt.split_append hBootA
    obtain ⟨hB012, hBZero⟩ := ProgAt.split_append hB0123
    obtain ⟨hB01, hBCopy⟩ := ProgAt.split_append hB012
    obtain ⟨_, hBMid⟩ := ProgAt.split_append hB01
    by_cases h14 : pc < 14
    · exact ProgAt.instrAllowed_of_range (by simpa [constBootHeader_length] using hBMid) (by tl1_np_simp) hpc (by pm_omega) (by simp; pm_omega)
    · by_cases h23 : pc < 23
      · refine ProgAt.instrAllowed_of_range (by simpa [constBootHeader_length] using hBCopy) ?_ hpc (by pm_omega) (by simp; pm_omega)
        exact copyWordsCode_progAllowed _ _ _ _ _ _ _ _ _ (by tl1_rok) (by tl1_rok) (by tl1_rok) (by tl1_rok)
          (hS0 _ (by pm_omega) (by pm_omega)) (hS0 _ (by pm_omega) (by pm_omega))
      · by_cases h29 : pc < 29
        · refine ProgAt.instrAllowed_of_range (by simpa [constBootHeader_length, copyWordsCode_length] using hBZero) ?_ hpc (by pm_omega) (by simp; pm_omega)
          have _ := hS0 29 (by pm_omega) (by pm_omega); have _ := hS0 25 (by pm_omega) (by pm_omega)
          unfold zeroWordsCode; tl1_np_simp
        · refine ProgAt.instrAllowed_of_range (by simpa [constBootHeader_length, copyWordsCode_length, zeroWordsCode_length] using hBTail) ?_ hpc (by pm_omega) (by simp; pm_omega)
          have _ := hS0 31 (by pm_omega) (by pm_omega); tl1_np_simp
  · apply capInertInstr_of_instrAllowed
    by_cases hcJ : pc = P.initExitPC
    · have hP : ProgAt pL P.initExitPC [.jump P.advBasePC] := fun k hk => by simp at hk; subst hk; simpa using hInitJ
      refine ProgAt.instrAllowed_of_range hP ?_ hpc (by pm_omega) (by simp; pm_omega)
      have _ := hS3 P.advBasePC (by pm_omega); tl1_np_simp
    · refine ProgAt.instrAllowed_of_range hQPre ?_ hpc (by dsimp [qHandlerPC]; pm_omega)
        (by dsimp [qPreSeg, ramLoadAtBankCode, handleBasePC, loadQPC, qHandlerPC] at hc4 ⊢; simp; pm_omega)
      unfold qPreSeg
      refine progAllowed_append (progAllowed_append (by tl1_np_simp) ?_) ?_
      · exact streamAppendCode_progAllowed _ _ _ _ _ _ _ _ _ _ _ _ (by tl1_rok) (by tl1_rok) (by tl1_rok) (by tl1_rok) (by tl1_rok)
          (hS1 _ (by dsimp [qHandlerPC]; pm_omega) (by dsimp [handleBasePC, loadQPC, qHandlerPC]; pm_omega))
          (hS1 _ (by dsimp [qHandlerPC]; pm_omega) (by dsimp [handleBasePC, loadQPC, qHandlerPC]; pm_omega))
          (hS1 _ (by dsimp [qHandlerPC]; pm_omega) (by dsimp [handleBasePC, loadQPC, qHandlerPC]; pm_omega))
          (hS1 _ (by dsimp [qHandlerPC]; pm_omega) (by dsimp [handleBasePC, loadQPC, qHandlerPC]; pm_omega))
      · exact ramLoadAtBankCode_progAllowed _ _ _ (by tl1_rok) (by tl1_rok) (by tl1_rok) (by tl1_rok) (by tl1_rok) (by tl1_rok)
          (fun t h1 h2 => hS1 t (by dsimp [loadQPC, qHandlerPC] at h1; pm_omega) (by dsimp [handleBasePC, loadQPC] at h2 ⊢; pm_omega))
  · by_cases hcQP : pc < P.hHandlerPC
    · dsimp only [qPostSeg] at hQPost
      obtain ⟨hQP012, hQP3⟩ := ProgAt.split_append hQPost
      obtain ⟨hQP01, hQP2⟩ := ProgAt.split_append hQP012
      obtain ⟨hQP0, hQP1⟩ := ProgAt.split_append hQP01
      by_cases hcFb : P.fallbackPC ≤ pc ∧ pc < P.packBasePC
      · have hP3 : ProgAt pL P.fallbackPC (P.fallbackCode P.fallbackPC) := by simpa [fallbackPC] using hQP1
        have hkf : pc - P.fallbackPC < (P.fallbackCode P.fallbackPC).length := by rw [hFb]; dsimp [packBasePC] at hcFb; pm_omega
        have hAf := hP3 (pc - P.fallbackPC) hkf
        rw [show P.fallbackPC + (pc - P.fallbackPC) = pc by pm_omega, List.getElem?_eq_getElem hpc] at hAf
        exact hFbSpec.cap_inert P.fallbackPC P.bootDonePC _ _ (by dsimp [fallbackPC]; pm_omega)
          (fun dPC hd => by
            obtain ⟨blk, hblk, rfl⟩ := List.mem_map.1 hd; simp only [List.mem_append] at hblk
            rcases hblk with (hb1 | hb2) | hb3
            · right; have := P.relocDBlocks_bounds_local hb1; have hIE : P.initExitPC = 31 + relocOff P.mode P.p_init P.p_init.length := rfl; dsimp [fallbackPC] at ⊢; pm_omega
            · right; have := P.relocDBlocks_bounds_local hb2; dsimp [fallbackPC, handleExitPC] at this ⊢; pm_omega
            · left; have := P.relocDBlocks_bounds_local hb3; dsimp [finBasePC, hHandlerPC, packBasePC] at this ⊢; pm_omega)
          pL[pc] (by rw [Option.some.inj hAf]; exact List.getElem_mem hkf)
      · apply capInertInstr_of_instrAllowed
        by_cases hcPreFb : pc < P.fallbackPC
        · refine ProgAt.instrAllowed_of_range hQP0 ?_ hpc hGe2 (by dsimp [fallbackPC] at hcPreFb; simp; pm_omega)
          have _ := hS2 P.fallbackPC (by dsimp [fallbackPC]; pm_omega) (by dsimp [finBasePC, hHandlerPC, packBasePC, fallbackPC]; pm_omega)
          have _ := hS2 P.packBasePC (by dsimp [packBasePC, fallbackPC]; pm_omega) (by dsimp [finBasePC, hHandlerPC]; pm_omega)
          tl1_np_simp
        · have hP2' : ProgAt pL P.packBasePC (concatPackToACode P.packBasePC) := by
            convert hQP2 using 2; simp only [List.length_append, List.length_cons, List.length_nil, hFb]
            dsimp [packBasePC, fallbackPC]; pm_omega
          by_cases hcJEnd : pc < P.packBasePC + 45
          · refine ProgAt.instrAllowed_of_range hP2' ?_ hpc (by pm_omega) (by simp; pm_omega)
            exact concatPackToACode_progAllowed _ (by tl1_rok) (by tl1_rok) (by tl1_rok) (by tl1_rok) (by tl1_rok)
              (fun t h1 h2 => hS2 t (by dsimp [packBasePC, fallbackPC] at h1; pm_omega) (by dsimp [finBasePC, hHandlerPC] at h2 ⊢; pm_omega))
          · have hP3' : ProgAt pL (P.packBasePC + 45) [.jump (advDispBasePC P.advBasePC P.p_A)] := by
              have hOff : P.handleExitPC + (([RAMInstr.const regTmp1 (min P.nAns_A (2 ^ P.w - 1)),
                  RAMInstr.branch (RAMCond.lt regTmp1 regOutLen) P.fallbackPC,
                  RAMInstr.jump P.packBasePC] ++ P.fallbackCode P.fallbackPC) ++
                  concatPackToACode P.packBasePC).length = P.packBasePC + 45 := by
                simp only [List.length_append, List.length_cons, List.length_nil, hFb, concatPackToACode_length]
                dsimp [packBasePC, fallbackPC]; pm_omega
              rwa [hOff] at hQP3
            refine ProgAt.instrAllowed_of_range hP3' ?_ hpc (by pm_omega) (by dsimp [hHandlerPC] at hcQP; simp; pm_omega)
            have _ := hS3 (advDispBasePC P.advBasePC P.p_A) (by dsimp [advDispBasePC]; pm_omega); tl1_np_simp
    · apply capInertInstr_of_instrAllowed
      refine ProgAt.instrAllowed_of_range hBool ?_ hpc (by pm_omega) (by rw [boolLoadAtBankCode_length]; dsimp [finBasePC] at hc7; pm_omega)
      unfold boolLoadAtBankCode; tl1_np_simp
  · apply capInertInstr_of_instrAllowed
    by_cases hcFE : pc = P.finExitPC
    · have hP : ProgAt pL P.finExitPC [.halt regOutPtr regOutLen] := fun k hk => by simp at hk; subst hk; simpa using hFinH
      refine ProgAt.instrAllowed_of_range hP (by tl1_np_simp) hpc (by pm_omega) (by simp; pm_omega)
    · refine ProgAt.instrAllowed_of_range hAdvP ?_ hpc (by dsimp [advBasePC]; pm_omega) (by rw [← hLenEq]; exact hpc)
      exact compileAdvUnit_progAllowed embA1 regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
        P.advBasePC P.qHandlerPC P.hHandlerPC P.abortPC P.p_A
        (fun _ => by tl1_rok) (by tl1_rok) (by tl1_rok) (by tl1_rok) (by tl1_rok) (by tl1_rok)
        (hS1 _ (by pm_omega) (by pm_omega)) (hS2 _ (by pm_omega) (by pm_omega)) hAbV (fun t ht => hS3 t (by pm_omega))

/-- **Syntactic `WellFormedCapProg` for `P.prog`** for every query class `cls < modeNumClasses`. -/
theorem wf_cap {ιG ιW : Type} {G : OracleSpec ιG} {W : OracleSpec ιW}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {clsPred : Fin 4 → W.Domain → Bool} {cls : Fin 4}
    (T_L : ℕ)
    (hFbSpec : FallbackSpec G P.w P.nAns_A P.stageBase P.dfltBase P.dfltWords
      P.fallbackLen P.fallbackSteps P.fallbackCode)
    (hMode : ModeSpec P.mode W P.w clsPred)
    (hCls : cls.val < modeNumClasses P.mode) :
    WellFormedCapProg W P.w P.n_q T_L P.mode P.prog P.bootDonePC P.allDBlocks
      clsPred cls (P.caps cls) (ConstBootInv cls (P.caps cls)) := by
  have hFb := hFbSpec.len_eq P.fallbackPC
  obtain ⟨hBootA, -⟩ := P.prog_segments hFb
  dsimp only [bootAndAbortSeg] at hBootA
  obtain ⟨hB0123, -⟩ := ProgAt.split_append hBootA
  obtain ⟨hB012, -⟩ := ProgAt.split_append hB0123
  obtain ⟨hB01, -⟩ := ProgAt.split_append hB012
  obtain ⟨hBoot6, -⟩ := ProgAt.split_append hB01
  exact ⟨P.wf_dispatch hFbSpec, bootPrefixOK_const W P.w T_L P.prog P.caps cls hBoot6, hMode, hCls⟩

/-- **Unconditional per-class `IsQueryBoundP` on `evalOracleRAM` of `P.prog`**. -/
theorem isQueryBoundP_evalOracleRAM {ιG ιW : Type} {G : OracleSpec ιG} {W : OracleSpec ιW}
    {In Out : Type} [BitCodec In] [BitCodec Out]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {clsPred : Fin 4 → W.Domain → Bool} {cls : Fin 4}
    (T_L : ℕ)
    (hFbSpec : FallbackSpec G P.w P.nAns_A P.stageBase P.dfltBase P.dfltWords
      P.fallbackLen P.fallbackSteps P.fallbackCode)
    (hMode : ModeSpec P.mode W P.w clsPred)
    (hCls : cls.val < modeNumClasses P.mode)
    (dOut : Out) (x : In) :
    IsQueryBoundP (evalOracleRAM (spec := W) P.w RAMMacros.none P.prog dOut T_L x)
      (fun t => liftPred (clsPred cls) t = true) (P.caps cls) :=
  isQueryBoundP_evalOracleRAM_of_wellFormed (P.wf_cap T_L hFbSpec hMode hCls) dOut x

end Segments

/-! ### §2.3. `r_A`-unbounded `ramProgramBits` bound (`P.ramProgramBits_le`) -/

section ProgramBits

/-- Additive upper bound on `natFieldBits (a + b)` for `a < 2 ^ k` (`1 ≤ k`) and **arbitrary**
`b : ℕ` (no upper bound on `b` needed!). -/
theorem natFieldBits_add_le {a b k : ℕ} (hk : 1 ≤ k) (ha : a < 2 ^ k) :
    natFieldBits (a + b) ≤ 2 * k + natFieldBits b := by
  rcases b with _ | b'
  · rw [Nat.add_zero]
    have h0 := natFieldBits_pos_two 0
    have ha0 := natFieldBits_le_of_lt_pow ha
    pm_omega
  · by_cases hab : a ≤ b' + 1
    · have hle : a + (b' + 1) ≤ 2 * b' + 1 + 1 := by pm_omega
      have hlen := natToBits_length_mono hle
      have hdiv : (2 * b' + 1 + 1) / 2 = b' + 1 := by pm_omega
      have htb : (natToBits (2 * b' + 1 + 1)).length = 1 + (natToBits (b' + 1)).length := by
        simp [natToBits, hdiv]; pm_omega
      unfold natFieldBits
      pm_omega
    · have hlt2 : a + (b' + 1) < 2 ^ (k + 1) := by
        rw [Nat.pow_succ]; pm_omega
      have hb1 := natFieldBits_le_of_lt_pow hlt2
      have hbPos : 4 ≤ natFieldBits (b' + 1) := by
        unfold natFieldBits natToBits; simp
      pm_omega

private theorem natFieldBits_le_398 {K x : ℕ} (hK : K ≤ 198) (hx : x < 2 ^ K) :
    natFieldBits x ≤ 398 :=
  le_trans (natFieldBits_le_of_lt_pow hx) (by pm_omega)

theorem compileAdvUnit_ramInstrBits_le_gen {r_A r : ℕ} (embA : Fin r_A → Fin r)
    (regAPtr regALen regAOut regRetIdx regTmp regVal : Fin r)
    (advBasePC qHandlerPC hHandlerPC faultPC K : ℕ) (p_A : RAMProgram r_A)
    (hK : K ≤ 198)
    (hSys : regAPtr.val < 32 ∧ regALen.val < 32 ∧ regAOut.val < 32 ∧ regRetIdx.val < 32 ∧
      regTmp.val < 32 ∧ regVal.val < 32)
    (hEmb : ∀ j : Fin r_A, natFieldBits (embA j).val ≤ 98 + natFieldBits j.val)
    (hEnd : advBasePC + (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp regVal
      advBasePC qHandlerPC hHandlerPC faultPC p_A).length ≤ 2 ^ K)
    (hQH : qHandlerPC < 2 ^ K) (hHH : hHandlerPC < 2 ^ K) (hFault : faultPC < 2 ^ K) :
    ((compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp regVal
        advBasePC qHandlerPC hHandlerPC faultPC p_A).map ramInstrBits).sum ≤
      512 * ramProgramBits p_A := by
  have hSum := compileAdvUnit_instrSum_le_gen embA regAPtr regALen regAOut regRetIdx regTmp regVal
    advBasePC qHandlerPC hHandlerPC faultPC K p_A hK hSys
    (fun j => le_trans (hEmb j) (by pm_omega)) hEnd hQH hHH hFault
  have hrA := natFieldBits_pos_two r_A; have hpA := natFieldBits_pos_two p_A.length
  unfold ramProgramBits; pm_omega

private def sysInstrOk {r : ℕ} (ins : RAMInstr r) : Prop :=
  match ins with
  | .const d v => d.val < 32 ∧ v < 2 ^ 198
  | .copy d s | .load d s | .store d s | .halt d s => d.val < 32 ∧ s.val < 32
  | .bin _ d i j => d.val < 32 ∧ i.val < 32 ∧ j.val < 32
  | .jump t => t < 2 ^ 198
  | .branch (.eq i j) t | .branch (.lt i j) t => i.val < 32 ∧ j.val < 32 ∧ t < 2 ^ 198
  | _ => False

private theorem sysInstr_bits_le_450 {r : ℕ} (ins : RAMInstr r) (hBound : sysInstrOk ins) :
    ramInstrBits ins ≤ 450 := by
  have r12 : ∀ x < 32, natFieldBits x ≤ 12 := fun _ h => le_trans (natFieldBits_le_of_lt_pow (k := 5) h) (by pm_omega)
  have p398 : ∀ x < 2 ^ 198, natFieldBits x ≤ 398 := fun _ h => natFieldBits_le_398 le_rfl h
  cases ins with
  | const d v => have := r12 d.val hBound.1; have := p398 v hBound.2; simp only [ramInstrBits]; pm_omega
  | copy d s | load d s | store d s | halt d s =>
      have := r12 d.val hBound.1; have := r12 s.val hBound.2; simp only [ramInstrBits]; pm_omega
  | bin _ d i j =>
      have := r12 d.val hBound.1; have := r12 i.val hBound.2.1; have := r12 j.val hBound.2.2
      simp only [ramInstrBits]; pm_omega
  | jump t => have := p398 t hBound; simp only [ramInstrBits]; pm_omega
  | branch cnd t =>
      cases cnd with
      | eq i j | lt i j =>
          have := r12 i.val hBound.1; have := r12 j.val hBound.2.1; have := p398 t hBound.2.2
          simp only [ramInstrBits]; pm_omega
  | rand _ _ | query _ _ _ _ | «macro» _ _ _ _ _ => exact False.elim hBound

private theorem map_bits_sum_le_450 {r : ℕ} {xs : RAMProgram r} (h : ∀ ins ∈ xs, sysInstrOk ins) :
    (xs.map ramInstrBits).sum ≤ xs.length * 450 := by
  induction xs with
  | nil => simp
  | cons hd tl ih =>
      have := sysInstr_bits_le_450 hd (h hd (by simp))
      have := ih fun x hx => h x (by simp [hx])
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]; pm_omega

private theorem p_length_mul_six_le {r : ℕ} (p : RAMProgram r) :
    6 * p.length ≤ (p.map ramInstrBits).sum := by
  induction p with
  | nil => simp
  | cons hd tl ih =>
      have := ramInstrBits_ge_six hd; simp only [List.length_cons, List.map_cons, List.sum_cons]; pm_omega

private theorem advQuerySitesAux_length_le {r_A : ℕ} (k : ℕ) (xs : RAMProgram r_A) :
    (advQuerySitesAux k xs).length ≤ xs.length := by
  induction xs generalizing k with
  | nil => simp [advQuerySitesAux]
  | cons hd tl ih => have := ih (k + 1); cases hd <;> simp [advQuerySitesAux] <;> pm_omega

private theorem advHaltSitesAux_length_le {r_A : ℕ} (k : ℕ) (xs : RAMProgram r_A) :
    (advHaltSitesAux k xs).length ≤ xs.length := by
  induction xs generalizing k with
  | nil => simp [advHaltSitesAux]
  | cons hd tl ih => have := ih (k + 1); cases hd <;> simp [advHaltSitesAux] <;> pm_omega

private theorem relocProg_bits_le_250 {r_R r_A : ℕ} (w n_q : ℕ) (mode : CapMode)
    (p : RAMProgram r_R) (basePC exitPC abortPC : ℕ) (hw192 : w ≤ 192)
    (hExit : exitPC < 2 ^ 47) (hAbort : abortPC < 2 ^ 47) (hEnd : basePC + 34 * p.length < 2 ^ 47) :
    ((relocProg (r_A := r_A) w n_q mode p basePC exitPC abortPC).map ramInstrBits).sum ≤
      250 * (p.map ramInstrBits).sum := by
  have hPC96 : ∀ x < 2 ^ 47, natFieldBits x ≤ 96 := fun _ h => le_trans (natFieldBits_le_of_lt_pow h) (by pm_omega)
  exact (relocProg_ramInstrBits_le w n_q 96 mode p basePC exitPC abortPC
    (hPC96 _ hExit) (hPC96 _ hAbort) (fun t ht => hPC96 t (by pm_omega))).2 hw192 le_rfl

/-- **Complete `ramProgramBits` bound for `P.prog`**. -/
theorem ramProgramBits_le {r_R r_A : ℕ} (P : Link1Params r_R r_A)
    {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (hFbSpec : FallbackSpec G P.w P.nAns_A P.stageBase P.dfltBase P.dfltWords
      P.fallbackLen P.fallbackSteps P.fallbackCode)
    (hw192 : P.w ≤ 192) (hrR : r_R ≤ 2 ^ 45)
    (hRBits : (P.p_init.map ramInstrBits).sum + (P.p_handle.map ramInstrBits).sum +
      (P.p_fin.map ramInstrBits).sum ≤ 2 ^ 40)
    (hFbLen : P.fallbackLen ≤ 2 ^ 16) (hABits : ramProgramBits P.p_A < 2 ^ 192)
    (hConsts : P.bankBase < 2 ^ 192 ∧ P.bankSize < 2 ^ 192 ∧ P.stageBase < 2 ^ 192 ∧
      P.dfltBase < 2 ^ 192 ∧ P.abortOutBase < 2 ^ 192 ∧ P.abortOutLen < 2 ^ 192 ∧
      P.abortWordVal < 2 ^ 192 ∧ P.initWords < 2 ^ 192) :
    ramProgramBits P.prog ≤
      250 * ((P.p_init.map ramInstrBits).sum + (P.p_handle.map ramInstrBits).sum +
        (P.p_fin.map ramInstrBits).sum) +
      516 * ramProgramBits P.p_A + 70000 := by
  have hFb := hFbSpec.len_eq P.fallbackPC
  have hPowW : 2 ^ P.w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
  have hPow198 : (2 : ℕ) ^ 192 ≤ 2 ^ 198 := Nat.pow_le_pow_right (by decide) (by decide)
  have hRLenSum : P.p_init.length + P.p_handle.length + P.p_fin.length ≤ 2 ^ 40 := by
    have := p_length_mul_six_le P.p_init; have := p_length_mul_six_le P.p_handle
    have := p_length_mul_six_le P.p_fin; pm_omega
  have hOffLe : ∀ p : RAMProgram r_R, relocOff P.mode p p.length ≤ 34 * p.length := fun p => by
    rw [← relocProg_length_eq_relocOff (r_A := r_A + 1) P.w P.n_q P.mode p 0 0 0]
    exact relocProg_length_le (r_A := r_A + 1) P.w P.n_q P.mode p 0 0 0
  have hO1 := hOffLe P.p_init; have hO2 := hOffLe P.p_handle; have hO3 := hOffLe P.p_fin
  have hPC47 : P.initExitPC < 2 ^ 47 ∧ P.handleExitPC < 2 ^ 47 ∧ P.finExitPC < 2 ^ 47 ∧
      P.initBasePC + 34 * P.p_init.length < 2 ^ 47 ∧ P.handleBasePC + 34 * P.p_handle.length < 2 ^ 47 ∧
      P.finBasePC + 34 * P.p_fin.length < 2 ^ 47 ∧ P.advBasePC < 2 ^ 47 := by
    dsimp [advBasePC, finExitPC, finBasePC, hHandlerPC, packBasePC, fallbackPC, handleExitPC,
      handleBasePC, qHandlerPC, initExitPC, initBasePC]; pm_omega
  have hALenLt : P.p_A.length < 2 ^ 192 := by
    have := p_length_mul_six_le P.p_A; unfold ramProgramBits at hABits; pm_omega
  have hAdvLenLe : P.advSeg.length ≤ 15 * P.p_A.length + 2 := by
    have := compileAdvUnit_length_le (embA1 (r_R := r_R)) regAPtr regALen regAOut regRetIdx
      regTmp1 regSrcB P.advBasePC P.qHandlerPC P.hHandlerPC P.abortPC P.p_A
    have := advQuerySitesAux_length_le 0 P.p_A; have := advHaltSitesAux_length_le 0 P.p_A
    dsimp only [advSeg]; pm_omega
  have hProgEnd198 : P.advBasePC + P.advSeg.length < 2 ^ 198 := by pm_omega
  have hDispLt : advDispBasePC P.advBasePC P.p_A < 2 ^ 198 := by
    have : advDispBasePC P.advBasePC P.p_A ≤ P.advBasePC + P.advSeg.length := by
      simp [advSeg, compileAdvUnit, advDispBasePC]; pm_omega
    pm_omega
  have hPCs198 : P.qHandlerPC + 23 < 2 ^ 198 ∧ P.loadQPC + 25 < 2 ^ 198 ∧
      P.fallbackPC < 2 ^ 198 ∧ P.packBasePC + 45 < 2 ^ 198 ∧ P.hHandlerPC < 2 ^ 198 ∧
      P.fallbackPC + P.fallbackLen < 2 ^ 192 := by
    have : (2 : ℕ) ^ 47 ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) (by decide)
    dsimp [advBasePC, finExitPC, finBasePC, hHandlerPC, packBasePC, fallbackPC, handleExitPC,
      handleBasePC, loadQPC, qHandlerPC] at hPC47 ⊢; pm_omega
  have hSysOk : ∀ xs : RAMProgram (linkRegs r_R (r_A + 1)),
      (∀ ins ∈ xs, sysInstrOk ins) → (xs.map ramInstrBits).sum ≤ xs.length * 450 :=
    fun _ => map_bits_sum_le_450
  have hSA450 : ∀ (rSB rSL rDB rDL : Fin (linkRegs r_R (r_A + 1))) (bPC : ℕ),
      rSB.val < 32 → rSL.val < 32 → rDB.val < 32 → rDL.val < 32 → bPC + 22 < 2 ^ 198 →
      ((streamAppendCode rSB rSL rDB rDL regZero regOne regW regCur regTmp1 regTmp2 regTmp3 bPC).map ramInstrBits).sum ≤ 9900 := by
    intro rSB rSL rDB rDL bPC _ _ _ _ _
    have hSum := map_bits_sum_le_450 (xs := streamAppendCode rSB rSL rDB rDL regZero regOne regW regCur regTmp1 regTmp2 regTmp3 bPC)
      fun ins hm => by
        simp only [streamAppendCode, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (dsimp only [sysInstrOk]; (try ram_simp_fin); pm_omega)
    rwa [streamAppendCode_length] at hSum
  have hAllSys := hSysOk (constBootHeader (r_R := r_R) (r_A := r_A + 1) P.w
      (P.caps 0) (P.caps 1) (P.caps 2) (P.caps 3) ++
      copyWordsCode regOne regTmp1 regTmp2 regTmp3 regCur 0 P.bankBase P.initWords 14 ++
      zeroWordsCode 23 P.initWords ++ boolLoadAtBankCode (r_R := r_R) (r_A := r_A) ++
      [.const regW P.w, .const regBank P.bankBase, .const regBankSz P.bankSize,
       .const regStage P.stageBase, .const regAbortLen P.abortOutLen, .const regTmp1 P.abortWordVal,
       .jump 31, .jump P.advBasePC, .halt regOutPtr regOutLen,
       .const regSrcB 0, .store regBank regALen, .bin .add regSrcB regBank regOne, .const regOutLen 0,
       .const regTmp1 (min P.nAns_A (2 ^ P.w - 1)), .branch (.lt regTmp1 regOutLen) P.fallbackPC,
       .jump P.packBasePC, .const regSrcB 0, .jump (advDispBasePC P.advBasePC P.p_A)])
    fun ins hm => by
      simp only [constBootHeader, copyWordsCode, copyWordsLoop, zeroWordsCode, boolLoadAtBankCode,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with ((((rfl | rfl | rfl | rfl | rfl | rfl) | ((rfl | rfl | rfl) |
        (rfl | rfl | rfl | rfl | rfl | rfl))) | (rfl | rfl | rfl | rfl | rfl | rfl)) |
        (rfl | rfl | rfl | rfl | rfl)) |
        (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        (dsimp only [sysInstrOk, regAbortLen]; (try ram_simp_fin); pm_omega)
  have hS32 : ∀ k (hk : k < 22), (sysReg (r_R := r_R) (r_A := r_A + 1) k hk).val < 32 :=
    fun _ hk => by simp [sysReg]; pm_omega
  have hRel1 := relocProg_bits_le_250 (r_A := r_A + 1) P.w P.n_q P.mode P.p_init P.initBasePC
    P.initExitPC P.abortPC hw192 hPC47.1 (by dsimp [abortPC]; decide) hPC47.2.2.2.1
  have hRel2 := relocProg_bits_le_250 (r_A := r_A + 1) P.w P.n_q P.mode P.p_handle P.handleBasePC
    P.handleExitPC P.abortPC hw192 hPC47.2.1 (by dsimp [abortPC]; decide) hPC47.2.2.2.2.1
  have hRel3 := relocProg_bits_le_250 (r_A := r_A + 1) P.w P.n_q P.mode P.p_fin P.finBasePC
    P.finExitPC P.abortPC hw192 hPC47.2.2.1 (by dsimp [abortPC]; decide) hPC47.2.2.2.2.2.1
  have hAddB : ∀ a b, a < 2 ^ 49 → natFieldBits (a + b) ≤ 98 + natFieldBits b :=
    fun _ _ ha => natFieldBits_add_le (k := 49) (by decide) ha
  have hEmbB : ∀ j : Fin r_A, natFieldBits (embA1 (r_R := r_R) j).val ≤ 98 + natFieldBits j.val :=
    fun j => by rw [show (embA1 (r_R := r_R) j).val = (22 + r_R) + j.val by simp [embA1, fA]]; exact hAddB _ _ (by pm_omega)
  have hAbPtrB : natFieldBits (regAbortPtr (r_R := r_R) (r_A := r_A)).val ≤ 98 + natFieldBits r_A := by
    rw [show (regAbortPtr (r_R := r_R) (r_A := r_A)).val = (22 + r_R) + r_A by simp [regAbortPtr, fA]]; exact hAddB _ _ (by pm_omega)
  have hLinkRegsB : natFieldBits (linkRegs r_R (r_A + 1)) ≤ 98 + natFieldBits r_A := by
    rw [show linkRegs r_R (r_A + 1) = (23 + r_R) + r_A by simp [linkRegs]; pm_omega]; exact hAddB _ _ (by pm_omega)
  have hAdvBits : (P.advSeg.map ramInstrBits).sum ≤ 512 * ramProgramBits P.p_A :=
    compileAdvUnit_ramInstrBits_le_gen embA1 regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
      P.advBasePC P.qHandlerPC P.hHandlerPC P.abortPC 198 P.p_A le_rfl
      ⟨hS32 10 (by decide), hS32 11 (by decide), hS32 12 (by decide), hS32 13 (by decide),
       hS32 16 (by decide), hS32 20 (by decide)⟩
      hEmbB (Nat.le_of_lt hProgEnd198) (by pm_omega) (by pm_omega) (by dsimp [abortPC]; decide)
  have hAbBits : ramInstrBits (.const (regAbortPtr (r_R := r_R) (r_A := r_A)) P.abortOutBase) +
      ramInstrBits (.store (regAbortPtr (r_R := r_R) (r_A := r_A)) regTmp1) +
      ramInstrBits (.halt (regAbortPtr (r_R := r_R) (r_A := r_A)) regAbortLen) ≤ 740 + 3 * natFieldBits r_A := by
    have := natFieldBits_le_398 (K := 198) le_rfl (show P.abortOutBase < 2 ^ 198 by pm_omega)
    have := natFieldBits_sysReg_le_12 (r_R := r_R) (r_A := r_A + 1) (k := 16) (by decide)
    have := natFieldBits_sysReg_le_12 (r_R := r_R) (r_A := r_A + 1) (k := 21) (by decide)
    simp only [ramInstrBits, regTmp1, regAbortLen, regPaused] at *; pm_omega
  have hFbBits := hFbSpec.bits_le P.fallbackPC hw192 hConsts.2.2.2.1 hPCs198.2.2.2.2.2
  have hSA1 := hSA450 regAPtr regALen regStage regSrcB (P.qHandlerPC + 1) (hS32 _ _) (hS32 _ _) (hS32 _ _) (hS32 _ _) (by pm_omega)
  have hSA2 := hSA450 regAPtr regALen regSrcB regOutLen (P.loadQPC + 3) (hS32 _ _) (hS32 _ _) (hS32 _ _) (hS32 _ _) (by pm_omega)
  have hSA3 := hSA450 regStage regALen regAOut regSrcB (P.packBasePC + 1) (hS32 _ _) (hS32 _ _) (hS32 _ _) (hS32 _ _) (by pm_omega)
  have hSA4 := hSA450 regOutPtr regOutLen regAOut regSrcB (P.packBasePC + 23) (hS32 _ _) (hS32 _ _) (hS32 _ _) (hS32 _ _) (by pm_omega)
  have hLenB : natFieldBits P.prog.length ≤ 398 := by rw [P.prog_length_eq hFb]; exact natFieldBits_le_398 le_rfl hProgEnd198
  have hrALe : natFieldBits r_A ≤ ramProgramBits P.p_A := by unfold ramProgramBits; pm_omega
  simp only [List.length_append, constBootHeader_length, copyWordsCode_length, zeroWordsCode_length,
    boolLoadAtBankCode_length, List.length_cons, List.length_nil, List.map_append, List.sum_append,
    List.map_cons, List.sum_cons, List.map_nil, List.sum_nil] at hAllSys
  change natFieldBits (linkRegs r_R (r_A + 1)) + natFieldBits P.prog.length + (P.prog.map ramInstrBits).sum ≤ _
  conv_lhs => rhs; dsimp only [prog, bootAndAbortSeg, qPreSeg, ramLoadAtBankCode, qPostSeg, concatPackToACode]
  simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil]; pm_omega

end ProgramBits

end Link1Params

end Link1Prog

/-! ## §3. Worst-case per-kind halting (`Link1Params.prog_halts`) -/

section HaltsAndObs

/-- Equivalence between `MainSecurity.ramRunHaltsAt` and `NativePhaseReloc.ramRunHaltsAt`. -/
theorem np_ramRunHaltsAt_iff {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime Q S : ℕ} {p : RAMProgram r} {ansBudget : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop} :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      ramRunHaltsAt spec w p maxTime Q S ansBudget memOK post fuel c ↔
        NativePhaseReloc.ramRunHaltsAt spec w p maxTime Q S ansBudget memOK post fuel c
  | 0, _ => Iff.rfl
  | _ + 1, _ =>
      and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun st =>
      imp_congr_right fun _ => by
        cases st with
        | fault => exact Iff.rfl
        | next _ => exact np_ramRunHaltsAt_iff
        | halt _ _ => exact Iff.rfl

/-- Identity wrapper retained for compatibility (`MainSecurity.ramRunHaltsAt`). -/
theorem tl2_ramRunHaltsAt_iff {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime Q S : ℕ} {p : RAMProgram r} {ansBudget : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop} :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      ramRunHaltsAt spec w p maxTime Q S ansBudget memOK post fuel c ↔
        ramRunHaltsAt spec w p maxTime Q S ansBudget memOK post fuel c
  | _, _ => Iff.rfl

theorem card_le_of_forall_lt {s : Finset ℕ} {B : ℕ} (h : ∀ a ∈ s, a < B) :
    s.card ≤ B := by
  have hSub : s ⊆ Finset.range B := fun a ha => Finset.mem_range.2 (h a ha)
  exact le_trans (Finset.card_le_card hSub) (by simp)

theorem ramRunHaltsAt_weaken_memOK {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime Q S : ℕ} {p : RAMProgram r} {ansBudget : spec.Domain → ℕ}
    {memOK₁ memOK₂ : Finset ℕ → Prop} (hImp : ∀ s, memOK₁ s → memOK₂ s)
    {post : List Bool → RAMSnapshot r → Prop} :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      ramRunHaltsAt spec w p maxTime Q S ansBudget memOK₁ post fuel c →
      ramRunHaltsAt spec w p maxTime Q S ansBudget memOK₂ post fuel c
  | 0, _, h => h
  | _ + 1, c, ⟨h1, h2, h3, h4, h5, hStep⟩ =>
      ⟨h1, h2, h3, hImp _ h4, by
        unfold ramQueryPreOK at h5 ⊢
        rcases hp : p[c.pc]? with _ | ins <;> rw [hp] at h5
        · trivial
        · cases ins with
          | query _ _ _ _ => dsimp only at h5 ⊢; exact ⟨h5.1, h5.2.1, hImp _ h5.2.2⟩
          | _ => trivial,
       fun st hst => by
        have hs := hStep st hst
        cases st with
        | fault => exact hs
        | next _ => exact ramRunHaltsAt_weaken_memOK hImp hs
        | halt _ _ => exact ⟨hs.1, hs.2.1, hs.2.2.1, hImp _ hs.2.2.2.1, hs.2.2.2.2⟩⟩

theorem tl2_ramRunHaltsAt_bounds {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime Q S fuel : ℕ} {p : RAMProgram r} {ansBudget : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop} {c : RAMCfg r}
    (h : ramRunHaltsAt spec w p maxTime Q S ansBudget memOK post fuel c) :
    c.time ≤ maxTime ∧ c.queries ≤ Q := by
  cases fuel with
  | zero => exact False.elim h
  | succ _ => exact ⟨h.1, h.2.1⟩

private theorem restrictAnsAt_inl {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansBudget : spec.Domain → ℕ) (u : ℕ) :
    restrictAnsAt (spec := spec) ansBudget (.inl u) =
      liftM ((unifSpec + specAnsAt spec ansBudget).query (.inl u)) := rfl

private theorem restrictAnsAt_inr {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansBudget : spec.Domain → ℕ) (q : spec.Domain) :
    restrictAnsAt (spec := spec) ansBudget (.inr q) =
      Subtype.val <$> liftM ((unifSpec + specAnsAt spec ansBudget).query (.inr q)) := rfl

private theorem simulateQ_ramExec_query_local {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w maxTime : ℕ) {ansBudget : spec.Domain → ℕ} {p : RAMProgram r}
    (c : RAMCfg r) {ptr len outR outLen : Fin r} {q : spec.Domain} {rem : List Bool}
    (hp : p[c.pc]? = some (.query ptr len outR outLen))
    (hpre : c.time + (1 + wordsFor w (c.data.regs len)) ≤ maxTime)
    (hFitsIn : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)))
    (hDec : BitCodec.decode (α := spec.Domain)
      (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q, rem))
    (hPost : ∀ ans : { a : spec.Range q // ShortAnsAt spec ansBudget q a },
      let bits := BitCodec.encode (⟨q, ans.1⟩ : Σ q' : spec.Domain, spec.Range q')
      let ws := packBits w bits
      Fits w bits.length ∧ Fits w (c.data.regs outR + ws.length) ∧
        c.time + 1 + wordsFor w (c.data.regs len) + ws.length ≤ maxTime) :
    simulateQ (restrictAnsAt (spec := spec) ansBudget) (ramExec (spec := spec) w p maxTime c) =
      liftM ((unifSpec + specAnsAt spec ansBudget).query (.inr q)) >>= fun ans =>
        let bits := BitCodec.encode (⟨q, ans.1⟩ : Σ q' : spec.Domain, spec.Range q')
        let ws := packBits w bits
        simulateQ (restrictAnsAt (spec := spec) ansBudget)
          (ramExec (spec := spec) w p maxTime
            { pc := c.pc + 1
              data := ⟨Function.update c.data.regs outLen bits.length,
                writeWords c.data.mem (c.data.regs outR) ws⟩
              time := c.time + 1 + wordsFor w (c.data.regs len) + ws.length
              queries := c.queries + 1
              touched := c.touched ∪
                Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor w (c.data.regs len)) ∪
                Finset.Ico (c.data.regs outR) (c.data.regs outR + ws.length) }) := by
  rw [ramExec_step w p maxTime c (by pm_omega)]
  unfold ramStepWithin ramStep
  simp only [hp, ramInstrPreCost, hpre, hFitsIn, hDec, ↓reduceIte, bind_assoc, simulateQ_bind]
  change (Subtype.val <$> (liftM ((unifSpec + specAnsAt spec ansBudget).query (.inr q)) :
      OracleComp (unifSpec + specAnsAt spec ansBudget)
        { a : spec.Range q // ShortAnsAt spec ansBudget q a })) >>= _ = _
  rw [map_eq_bind_pure_comp, bind_assoc]
  simp only [Function.comp_apply, pure_bind]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun ans _ => ?_
  obtain ⟨hF1, hF2, hT⟩ := hPost ans
  simp [hF1, hF2, hT]

theorem randStep_mem_eq {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} {c : RAMCfg r} {d s : Fin r}
    {c_next : Fin (c.data.regs s + 1) → RAMCfg r}
    (hp : p[c.pc]? = some (.rand d s))
    (hSW : ramStepWithin (spec := spec) w RAMMacros.none maxTime p c =
      (liftM ((unifSpec + spec).query (.inl (c.data.regs s))) >>= fun v => pure (.next (c_next v))))
    (v : Fin (c.data.regs s + 1)) : (c_next v).data.mem = c.data.mem := by
  have hMem : RAMStep.next (c_next v) ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) := by
    rw [hSW, mem_support_bind_iff]; exact ⟨v, by simp, by simp⟩
  unfold ramStepWithin ramStep at hMem; simp only [hp, ramInstrPreCost] at hMem
  split_ifs at hMem with hPre
  · rw [bind_assoc, mem_support_bind_iff] at hMem; obtain ⟨u, _, hu⟩ := hMem
    split_ifs at hu with hF
    · simp only [pure_bind] at hu; split_ifs at hu
      simp only [support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hu; rw [hu]; rfl
    · simp at hu
  · simp at hMem

private theorem ramLoad_time_zero {r w : ℕ} {snap : RAMSnapshot r} {bs : List Bool} {c₀ : RAMCfg r}
    (hLoad : ramLoad w snap bs = some c₀) : c₀.time = 0 := by
  unfold ramLoad at hLoad; dsimp only at hLoad; split_ifs at hLoad; cases hLoad; rfl

/-- Upgrade post-hoc `supportAnsAt` phase halting (`ramRunPhase`) to `NativePhaseReloc.ramRunHaltsAt`
whenever `post` guarantees `∀ a ∈ σ.touched, a < bankSize`. -/
theorem np_ramRunHaltsAt_of_phaseSupport {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T Q bankSize : ℕ} {p : RAMProgram r} {ansBudget : spec.Domain → ℕ}
    {post : List Bool → RAMSnapshot r → Prop} {snap : RAMSnapshot r} {bs : List Bool}
    {c₀ : RAMCfg r}
    (hNE : ShortAnsNonemptyAt spec ansBudget)
    (hLoad : ramLoad w snap bs = some c₀)
    (hPost : ∀ out σ, post out σ → ∀ a ∈ σ.touched, a < bankSize)
    (hPhase : ∀ o ∈ supportAnsAt (spec := spec) ansBudget
        (ramRunPhase (spec := spec) w RAMMacros.none p T snap bs),
      ∃ out c, o = some (out, c) ∧ c.time ≤ T ∧ c.queries ≤ Q ∧ post out ⟨c.data, c.touched⟩) :
    NativePhaseReloc.ramRunHaltsAt spec w p T Q bankSize ansBudget
      (fun s => ∀ a ∈ s, a < bankSize) post T c₀ := by
  have ht0 := ramLoad_time_zero hLoad
  refine ramRunHaltsAt_of_supportAnsAt spec hNE (fun hsub h2 a ha => h2 a (hsub ha)) fun o ho => ?_
  rw [ramRunWithin_eq_ramExec w p T T c₀ (by pm_omega)] at ho
  obtain ⟨out, c, rfl, ht, hq, hp⟩ := hPhase o (by rw [ramRunPhase_eq_ramExec, hLoad]; exact ho)
  have hlt := hPost out ⟨c.data, c.touched⟩ hp
  exact ⟨out, c, rfl, ht, hq, card_le_of_forall_lt hlt, hp, hlt⟩

/-- Upgrade `supportAnsAt` halting of `ramExec` from `c₀` (`ramLoad ... = some c₀`) directly to
`RAMPhaseHaltsStepAt` at `S := totalAddrBound`. -/
theorem ramPhaseHaltsStepAt_of_ramExec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T Q S : ℕ} {p : RAMProgram r} {ansBudget : spec.Domain → ℕ}
    {post : List Bool → RAMSnapshot r → Prop} {snap : RAMSnapshot r} {bs : List Bool}
    {c₀ : RAMCfg r}
    (hNE : ShortAnsNonemptyAt spec ansBudget)
    (hLoad : ramLoad w snap bs = some c₀)
    (hExec : ∀ o ∈ supportAnsAt (spec := spec) ansBudget (ramExec (spec := spec) w p T c₀),
      ∃ out c_end, o = some (out, c_end) ∧ c_end.time ≤ T ∧ c_end.queries ≤ Q ∧
        (∀ a ∈ c_end.touched, a < S) ∧ post out ⟨c_end.data, c_end.touched⟩) :
    RAMPhaseHaltsStepAt spec w p T Q S ansBudget (fun s => ∀ a ∈ s, a < S) post snap bs := by
  have ht0 := ramLoad_time_zero hLoad
  refine ⟨c₀, hLoad, np_ramRunHaltsAt_iff.2 (ramRunHaltsAt_of_supportAnsAt spec hNE
    (fun hsub h2 a ha => h2 a (hsub ha)) fun o ho => ?_)⟩
  rw [ramRunWithin_eq_ramExec w p T T c₀ (by pm_omega)] at ho
  obtain ⟨out, c_end, rfl, ht, hq, hlt, hp⟩ := hExec o ho
  exact ⟨out, c_end, rfl, ht, hq, card_le_of_forall_lt hlt, hp, hlt⟩

private theorem mem_supportAnsAt_inl_local {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {ansBudget : G.Domain → ℕ} {α : Type} (u : ℕ)
    (k : Fin (u + 1) → OracleComp (unifSpec + G) α) (v : Fin (u + 1)) {x : α}
    (hx : x ∈ supportAnsAt (spec := G) ansBudget (k v)) :
    x ∈ supportAnsAt (spec := G) ansBudget
      ((OracleSpec.query (spec := unifSpec + G) (.inl u) :
        OracleComp (unifSpec + G) (Fin (u + 1))) >>= k) := by
  simp only [supportAnsAt, simulateQ_bind] at hx ⊢
  rw [mem_support_bind_iff]
  exact ⟨v, by simp [restrictAnsAt], hx⟩

/-- Step `ramCanonQueriesAt` across deterministic `.next`, `.rand`, and `.query` transitions of `p_A`
and extract `c_A.data.regs len ≤ n_q ∧ unpackWords ... = BitCodec.encode gq` at `.query`. -/
theorem ramCanonQueriesAt_step_det {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A w n_q T_A fuel : ℕ} {p_A : RAMProgram r_A}
    {ansBudget_A : G.Domain → ℕ} {c c' : RAMCfg r_A}
    (h : ramCanonQueriesAt G w n_q p_A T_A ansBudget_A (fuel + 1) c)
    (hSW : ramStepWithin (spec := G) w RAMMacros.none T_A p_A c = pure (.next c')) :
    ramCanonQueriesAt G w n_q p_A T_A ansBudget_A fuel c' := by
  apply h.2 (.next c')
  rw [hSW]; simp [supportAnsAt]

theorem ramCanonQueriesAt_step_rand {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A w n_q T_A fuel bnd : ℕ} {p_A : RAMProgram r_A}
    {ansBudget_A : G.Domain → ℕ} {c : RAMCfg r_A} {c_next : Fin (bnd + 1) → RAMCfg r_A}
    (h : ramCanonQueriesAt G w n_q p_A T_A ansBudget_A (fuel + 1) c)
    (hSW : ramStepWithin (spec := G) w RAMMacros.none T_A p_A c =
      ((OracleSpec.query (spec := unifSpec + G) (.inl bnd) :
          OracleComp (unifSpec + G) (Fin (bnd + 1))) >>=
        fun v => pure (.next (c_next v))))
    (v : Fin (bnd + 1)) :
    ramCanonQueriesAt G w n_q p_A T_A ansBudget_A fuel (c_next v) := by
  apply h.2 (.next (c_next v))
  rw [hSW]
  exact mem_supportAnsAt_inl_local bnd _ v (by simp [supportAnsAt])

theorem ramCanonQueriesAt_at_query_local {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (hLawful : LawfulBitCodec G.Domain)
    {r_A w n_q T_A fuel : ℕ} {p_A : RAMProgram r_A}
    {ansBudget_A : G.Domain → ℕ} {c_A : RAMCfg r_A}
    {ptr len outR outLen : Fin r_A} {gq : G.Domain} {rem : List Bool}
    (hCanon : ramCanonQueriesAt G w n_q p_A T_A ansBudget_A (fuel + 1) c_A)
    (hpA : p_A[c_A.pc]? = some (.query ptr len outR outLen))
    (hPreT : c_A.time + 1 + wordsFor w (c_A.data.regs len) ≤ T_A)
    (hFitQ : Fits w (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)))
    (hDec : BitCodec.decode (α := G.Domain)
      (unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)) = some (gq, rem)) :
    c_A.data.regs len ≤ n_q ∧
    unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len) = BitCodec.encode gq ∧
    rem = [] ∧
    ∀ ans : G.Range gq, ShortAnsAt G ansBudget_A gq ans →
      let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')
      let ws := packBits w bits
      let c_A' : RAMCfg r_A :=
        { pc := c_A.pc + 1
          data := ⟨Function.update c_A.data.regs outLen bits.length,
            writeWords c_A.data.mem (c_A.data.regs outR) ws⟩
          time := c_A.time + 1 + wordsFor w (c_A.data.regs len) + ws.length
          queries := c_A.queries + 1
          touched := c_A.touched ∪
            Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)) ∪
            Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length) }
      Fits w bits.length → Fits w (c_A.data.regs outR + ws.length) →
      c_A.time + 1 + wordsFor w (c_A.data.regs len) + ws.length ≤ T_A →
      ramCanonQueriesAt G w n_q p_A T_A ansBudget_A fuel c_A' :=
  ramCanonQueriesAt_at_query hLawful hCanon hpA hPreT hFitQ hDec

/-- Push `IsQueryBoundP` on `oa` through `simulateQ (restrictAnsAt ansBudget)`. -/
theorem isQueryBoundP_simulateQ_restrictAnsAt {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansBudget : spec.Domain → ℕ) {p : ι → Bool} {α : Type}
    {oa : OracleComp (unifSpec + spec) α} {m : ℕ}
    (h : IsQueryBoundP oa (fun t => liftPred p t = true) m) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := spec) ansBudget) oa)
      (fun t => liftPred p t = true) m := by
  induction oa using OracleComp.inductionOn generalizing m with
  | pure _ => simp
  | query_bind t mx ih =>
      rw [isQueryBoundP_query_bind_iff] at h; rcases t with u | q
      · rw [show simulateQ (restrictAnsAt (spec := spec) ansBudget) (liftM ((unifSpec + spec).query (.inl u)) >>= mx) =
            liftM ((unifSpec + specAnsAt spec ansBudget).query (.inl u)) >>=
              fun v => simulateQ (restrictAnsAt (spec := spec) ansBudget) (mx v) by rw [simulateQ_bind]; rfl,
          isQueryBoundP_query_bind_iff]
        simp only [liftPred, Bool.false_eq_true, ↓reduceIte, not_false_eq_true, true_or, true_and] at h ⊢
        exact fun v => ih v (h v)
      · rw [show simulateQ (restrictAnsAt (spec := spec) ansBudget) (liftM ((unifSpec + spec).query (.inr q)) >>= mx) =
            liftM ((unifSpec + specAnsAt spec ansBudget).query (.inr q)) >>=
              fun a : { x : spec.Range q // ShortAnsAt spec ansBudget q x } =>
                simulateQ (restrictAnsAt (spec := spec) ansBudget) (mx a.1) by
            rw [simulateQ_bind, simulateQ_spec_query]
            change (Subtype.val <$> liftM ((unifSpec + specAnsAt spec ansBudget).query (.inr q))) >>= _ = _
            rw [map_eq_bind_pure_comp, bind_assoc]; simp only [Function.comp, pure_bind],
          isQueryBoundP_query_bind_iff]
        exact ⟨h.1, fun a => ih a.1 (h.2 a.1)⟩

private theorem evalOracleRAM_eq_map_ramExec {ι : Type} {W : OracleSpec ι}
    {In Out : Type} [BitCodec In] [BitCodec Out]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {dOut : Out} {x : In} {c₀ : RAMCfg r}
    (hLoad : ramLoad w (RAMSnapshot.empty r) (BitCodec.encode x) = some c₀) :
    evalOracleRAM (spec := W) w RAMMacros.none p dOut T x =
      (fun o => match o with | some (out, _) => decodeOrDefault dOut out | none => dOut) <$>
        ramExec (spec := W) w p T c₀ := by
  unfold evalOracleRAM; rw [ramRunPhase_eq_ramExec, hLoad, map_eq_bind_pure_comp]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun o _ => ?_
  cases o with | none => rfl | some oc => dsimp only [Function.comp, decodeOrDefault]; cases BitCodec.decode (α := Out) oc.1 <;> rfl

/-- Extract `IsQueryBoundP` on `simulateQ (restrictAnsAt (fun _ => nAns)) (ramExec w p_A T_A c_A₀)`
directly from `eqOnAnsAt (fun _ => nAns) (evalOracleRAM w none p_A dOut_A T_A ()) oa` and
`IsQueryBoundP oa`. -/
theorem isQueryBoundP_ramExec_of_oa {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A w T_A nAns m : ℕ} {p_A : RAMProgram r_A} {dOut_A : Bool} {c_A₀ : RAMCfg r_A}
    {oa : OracleComp (unifSpec + G) Bool} {pred : ι → Bool}
    (hLoad : ramLoad w (RAMSnapshot.empty r_A) (BitCodec.encode ()) = some c_A₀)
    (hEq : eqOnAnsAt (spec := G) (fun _ => nAns)
      (evalOracleRAM w RAMMacros.none p_A dOut_A T_A ()) oa)
    (hBnd : IsQueryBoundP oa (fun t => liftPred pred t = true) m) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := G) (fun _ => nAns)) (ramExec w p_A T_A c_A₀))
      (fun t => liftPred pred t = true) m := by
  have hSim := isQueryBoundP_simulateQ_restrictAnsAt (fun _ => nAns) hBnd
  rwa [← hEq, evalOracleRAM_eq_map_ramExec hLoad, simulateQ_map, isQueryBoundP_map_iff] at hSim

private theorem finSum_update_sub_one {K : ℕ} (rem stepMax : Fin K → ℕ) (k₀ : Fin K)
    (hpos : 0 < rem k₀) :
    stepMax k₀ + (∑ k : Fin K, Function.update rem k₀ (rem k₀ - 1) k * stepMax k) =
      ∑ k : Fin K, rem k * stepMax k := by
  have hmem : k₀ ∈ (Finset.univ : Finset (Fin K)) := Finset.mem_univ k₀
  rw [← Finset.add_sum_erase _ _ hmem]
  conv_rhs => rw [← Finset.add_sum_erase _ _ hmem]
  rw [Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)],
    Function.update_self]
  obtain ⟨m, hm⟩ : ∃ m, rem k₀ = m + 1 := ⟨rem k₀ - 1, by pm_omega⟩
  rw [hm, Nat.add_sub_cancel, Nat.succ_mul]; pm_omega

private theorem writeWords_shift_bank {bankBase bankSize : ℕ} (m_L m_R : ℕ → ℕ) (ws : List ℕ)
    (hMem : ∀ u < bankSize, m_L (bankBase + u) = m_R u) :
    ∀ u < bankSize, writeWords m_L bankBase ws (bankBase + u) = writeWords m_R 0 ws u := fun u hu => by
  unfold writeWords
  by_cases h : u < ws.length
  · rw [ite_eq_left_iff.2 (fun hn => absurd ⟨by pm_omega, by pm_omega⟩ hn),
      ite_eq_left_iff.2 (fun hn => absurd ⟨by pm_omega, by pm_omega⟩ hn)]; congr 1; pm_omega
  · rw [ite_eq_right_iff.2 (fun h' => by pm_omega), ite_eq_right_iff.2 (fun h' => by pm_omega)]; exact hMem u hu

private theorem disj_of_ico_lt {a m B : ℕ} (h : ∀ x ∈ Finset.Ico a (a + m), x < B) :
    a + m ≤ B ∨ m = 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · exact Or.inr rfl
  · left; have := h (a + m - 1) (Finset.mem_Ico.2 ⟨by pm_omega, by pm_omega⟩); pm_omega

namespace Link1Params

local macro "tl1_reloc_sys" : tactic =>
  `(tactic| exact isRelocPreservedReg_sys _ _ (by decide)
      (by repeat' (apply And.intro); all_goals decide))

local macro "tl1_nmem" : tactic => `(tactic| fast_ram_not_mem [regAbortPtr, regAbortLen, embA1])

section Execution

variable {r_R r_A : ℕ} (P : Link1Params r_R (r_A := r_A))

/-- Static arithmetic/address-layout invariant for `Link1Params`. -/
structure LayoutOK {Out : Type} [BitCodec Out] (dOut : Out) : Prop where
  w_ge : 2 ≤ P.w
  n_in_fit : P.n_in < 2 ^ P.w
  n_fit : P.n < 2 ^ P.w
  nAns_fit : P.n + P.nAns_A < 2 ^ P.w
  n_q_fit : P.n_q < 2 ^ P.w
  p_A_fit : P.p_A.length < 2 ^ P.w
  bank_ge_two : 2 ≤ P.bankSize
  initWords_le_addr : P.initWords ≤ P.addrBound
  initWords_le_bank : P.initWords ≤ P.bankSize
  qWords_le_bank : 1 + wordsFor P.w P.n ≤ P.bankSize
  addr_le_bank : P.addrBound ≤ P.bankBase
  bank_le_stage : P.bankBase + P.bankSize ≤ P.stageBase
  stage_le_dflt : P.stageBase + max 1 (wordsFor P.w P.n) ≤ P.dfltBase
  dflt_le_abort : P.dfltBase + P.dfltWords ≤ P.abortOutBase
  total_lt_pow : P.totalAddrBound < 2 ^ P.w
  dOut_len_le_w : (BitCodec.encode dOut).length ≤ P.w
  abortOutLen_eq : P.abortOutLen = (BitCodec.encode dOut).length
  abortWordVal_eq : P.abortWordVal = (packBits P.w (BitCodec.encode dOut)).headD 0

/-- Preserved `abortPC` readiness and global `< P.totalAddrBound` touched-cell invariant. -/
structure AbortReady (c_L : RAMCfg (linkRegs r_R (r_A + 1))) : Prop where
  abortPtr_ok : c_L.data.regs regAbortPtr = P.abortOutBase
  abortLen_ok : c_L.data.regs regAbortLen = P.abortOutLen
  abortMem_ok : c_L.data.mem P.abortOutBase = P.abortWordVal
  touched_lt : ∀ x ∈ c_L.touched, x < P.totalAddrBound

/-- Full machine-state correspondence at `P.advBasePC + c_A.pc` linking `snap_R` (in `[bankBase,
bankBase + bankSize)`) and `c_A` (in `[0, addrBound)`). -/
structure AdvLinkRel (snap_R : RAMSnapshot r_R) (c_A : RAMCfg r_A)
    (c_L : RAMCfg (linkRegs r_R (r_A + 1))) : Prop where
  pc_eq : c_L.pc = P.advBasePC + c_A.pc
  zero_ok : c_L.data.regs regZero = 0
  one_ok : c_L.data.regs regOne = 1
  w_ok : c_L.data.regs regW = P.w
  bank_ok : c_L.data.regs regBank = P.bankBase
  banksz_ok : c_L.data.regs regBankSz = P.bankSize
  stage_ok : c_L.data.regs regStage = P.stageBase
  abort_ready : P.AbortReady c_L
  caps_fit : ∀ j : Fin 4, Fits P.w (c_L.data.regs (capReg j))
  regs_A : ∀ j : Fin r_A, c_L.data.regs (embA1 j) = c_A.data.regs j
  mem_A : ∀ a < P.addrBound, c_L.data.mem a = c_A.data.mem a
  regs_R : ∀ i : Fin r_R, c_L.data.regs (fR i) = snap_R.data.regs i
  mem_R : ∀ u < P.bankSize, c_L.data.mem (P.bankBase + u) = snap_R.data.mem u

private theorem halt_exec_core {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {maxTime : ℕ} {rPtr rLen : Fin (linkRegs r_R (r_A + 1))}
    (c : RAMCfg (linkRegs r_R (r_A + 1))) (out : List Bool)
    (hp : P.prog[c.pc]? = some (.halt rPtr rLen))
    (hUnp : unpackWords P.w c.data.mem (c.data.regs rPtr) (c.data.regs rLen) = out)
    (hEndLt : c.data.regs rPtr + wordsFor P.w (c.data.regs rLen) ≤ P.totalAddrBound)
    (hTot : P.totalAddrBound < 2 ^ P.w)
    (hTouched : ∀ x ∈ c.touched, x < P.totalAddrBound)
    (hTime : c.time + 1 + wordsFor P.w (c.data.regs rLen) ≤ maxTime) :
    ∃ c_end : RAMCfg (linkRegs r_R (r_A + 1)),
      ramExec (spec := W) P.w P.prog maxTime c = pure (some (out, c_end)) ∧
      c_end.time ≤ maxTime ∧ c_end.queries = c.queries ∧
      (∀ x ∈ c_end.touched, x < P.totalAddrBound) := by
  let nw := wordsFor P.w (c.data.regs rLen)
  have hFitH : Fits P.w (c.data.regs rPtr + nw) := by unfold Fits; dsimp [nw]; pm_omega
  let c_end : RAMCfg (linkRegs r_R (r_A + 1)) :=
    { c with time := c.time + 1 + nw, touched := c.touched ∪ Finset.Ico (c.data.regs rPtr) (c.data.regs rPtr + nw) }
  refine ⟨c_end, ramExec_det_halt hp (by simp only [ramInstrPreCost]; pm_omega)
    (by unfold ramStep; rw [hp]; dsimp only; simp [hFitH, hUnp, c_end, nw]) (by dsimp [c_end, nw]; pm_omega),
    by dsimp [c_end, nw]; pm_omega, rfl, fun x hx => ?_⟩
  rcases Finset.mem_union.1 hx with hx1 | hx2
  · exact hTouched x hx1
  · rw [Finset.mem_Ico] at hx2; dsimp [nw] at hx2; pm_omega

/-- Execute `abortPC` (`pc = 30`), outputting canonical `BitCodec.encode dOut` in `≤ 2` steps. -/
theorem abortPC_exec {ιW : Type} {W : OracleSpec ιW} {Out : Type} [BitCodec Out]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {dOut : Out} {maxTime : ℕ}
    (hLawOut : LawfulBitCodec Out) (hLay : P.LayoutOK dOut)
    (hFb : (P.fallbackCode P.fallbackPC).length = P.fallbackLen)
    (c : RAMCfg (linkRegs r_R (r_A + 1))) (hpc : c.pc = P.abortPC)
    (hAb : P.AbortReady c) (hTime : c.time + 2 ≤ maxTime) :
    ∃ c_end : RAMCfg (linkRegs r_R (r_A + 1)),
      ramExec (spec := W) P.w P.prog maxTime c =
        pure (some (BitCodec.encode dOut, c_end)) ∧
      c_end.time ≤ maxTime ∧ c_end.queries = c.queries ∧
      (∀ x ∈ c_end.touched, x < P.totalAddrBound) ∧
      BitCodec.decode (α := Out) (BitCodec.encode dOut) = some (dOut, []) := by
  obtain ⟨hBootA, -⟩ := P.prog_segments hFb
  have hw := hLay.w_ge
  have hWF1 : wordsFor P.w P.abortOutLen ≤ 1 :=
    hLay.abortOutLen_eq ▸ wordsFor_le_one_of_le (by pm_omega) hLay.dOut_len_le_w
  obtain ⟨c_end, hEx, hT, hQ, hTc⟩ := P.halt_exec_core (W := W) (maxTime := maxTime) c (BitCodec.encode dOut)
    (by rw [hpc]; exact hBootA 30 (by simp))
    (by rw [hAb.abortPtr_ok, hAb.abortLen_ok, hLay.abortOutLen_eq]
        exact unpackWords_one_word (by pm_omega) hLay.dOut_len_le_w (hAb.abortMem_ok.trans hLay.abortWordVal_eq))
    (by rw [hAb.abortPtr_ok, hAb.abortLen_ok]; dsimp [totalAddrBound]; pm_omega)
    hLay.total_lt_pow hAb.touched_lt (by rw [hAb.abortLen_ok]; pm_omega)
  exact ⟨c_end, hEx, hT, hQ, hTc, by simpa using hLawOut dOut []⟩

/-- Execute `finExitPC` (`.halt regOutPtr regOutLen`) in `1 + wordsFor P.w out_fin.length` steps. -/
theorem finExit_exec {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {Out : Type} [BitCodec Out] {dOut : Out} {maxTime : ℕ}
    (hLay : P.LayoutOK dOut) (hFb : (P.fallbackCode P.fallbackPC).length = P.fallbackLen)
    (c : RAMCfg (linkRegs r_R (r_A + 1))) (out_fin : List Bool) (hpc : c.pc = P.finExitPC)
    (hUnp : unpackWords P.w c.data.mem (c.data.regs regOutPtr) (c.data.regs regOutLen) = out_fin)
    (hOB1 : P.bankBase ≤ c.data.regs regOutPtr)
    (hOB2 : c.data.regs regOutPtr + wordsFor P.w (c.data.regs regOutLen) ≤ P.bankBase + P.bankSize)
    (hTouched : ∀ x ∈ c.touched, x < P.totalAddrBound)
    (hTime : c.time + 1 + P.bankSize ≤ maxTime) :
    ∃ c_end : RAMCfg (linkRegs r_R (r_A + 1)),
      ramExec (spec := W) P.w P.prog maxTime c = pure (some (out_fin, c_end)) ∧
      c_end.time ≤ maxTime ∧ c_end.queries = c.queries ∧
      (∀ x ∈ c_end.touched, x < P.totalAddrBound) := by
  obtain ⟨_, _, _, _, _, _, _, _, hFinH, _⟩ := P.prog_segments hFb
  have := hLay.bank_le_stage; have := hLay.stage_le_dflt; have := hLay.dflt_le_abort
  exact P.halt_exec_core (W := W) (maxTime := maxTime) c out_fin (hpc ▸ hFinH) hUnp
    (by dsimp [totalAddrBound]; pm_omega) hLay.total_lt_pow hTouched (by pm_omega)

private theorem boot_sys_exec {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {Out : Type} [BitCodec Out] {dOut : Out} {maxTime : ℕ}
    (hLay : P.LayoutOK dOut)
    (hBSys : ProgAt P.prog 6
      [.const regW P.w, .const regBank P.bankBase, .const regBankSz P.bankSize,
       .const regStage P.stageBase, .const regAbortPtr P.abortOutBase,
       .const regAbortLen P.abortOutLen, .const regTmp1 P.abortWordVal,
       .store regAbortPtr regTmp1])
    (c₁ : RAMCfg (linkRegs r_R (r_A + 1))) (hpc1 : c₁.pc = 6) (hT : c₁.time + 8 ≤ maxTime) :
    ∃ c₂ : RAMCfg (linkRegs r_R (r_A + 1)),
      ramExec (spec := W) P.w P.prog maxTime c₁ =
        ramExec (spec := W) P.w P.prog maxTime c₂ ∧
      c₂.pc = 14 ∧ c₂.data.mem = Function.update c₁.data.mem P.abortOutBase P.abortWordVal ∧
      c₂.queries = c₁.queries ∧ c₂.touched = insert P.abortOutBase c₁.touched ∧
      c₂.time = c₁.time + 8 ∧
      c₂.data.regs regW = P.w ∧ c₂.data.regs regBank = P.bankBase ∧
      c₂.data.regs regBankSz = P.bankSize ∧ c₂.data.regs regStage = P.stageBase ∧
      c₂.data.regs regAbortPtr = P.abortOutBase ∧ c₂.data.regs regAbortLen = P.abortOutLen ∧
      (∀ rg, rg ∉ ([regW, regBank, regBankSz, regStage, regAbortPtr, regAbortLen, regTmp1] : List _) →
        c₂.data.regs rg = c₁.data.regs rg) := by
  have := hLay.total_lt_pow; have := hLay.addr_le_bank; have := hLay.bank_le_stage
  have := hLay.stage_le_dflt; have := hLay.dflt_le_abort; dsimp [totalAddrBound] at *
  let bSys7 : RAMProgram (linkRegs r_R (r_A + 1)) :=
    [.const regW P.w, .const regBank P.bankBase, .const regBankSz P.bankSize,
     .const regStage P.stageBase, .const regAbortPtr P.abortOutBase,
     .const regAbortLen P.abortOutLen, .const regTmp1 P.abortWordVal]
  have hBSys7 : ProgAt P.prog 6 bSys7 := fun j hj => by
    have hL : bSys7.length = 7 := rfl; rw [hL] at hj
    have h := hBSys j (by simp; pm_omega); rw [h]; congr 1; interval_cases j <;> rfl
  have hs2a := ramExec_straight_noMem (spec := W) (w := P.w) (maxTime := maxTime) (is := bSys7) hBSys7 hpc1 rfl
    ⟨Nat.lt_two_pow_self, by unfold Fits; pm_omega, by unfold Fits; pm_omega, by unfold Fits; pm_omega,
     by unfold Fits; pm_omega, hLay.abortOutLen_eq ▸ lt_of_le_of_lt hLay.dOut_len_le_w Nat.lt_two_pow_self,
     hLay.abortWordVal_eq ▸ fits_packBits_headD _, trivial⟩ (by dsimp [bSys7]; pm_omega)
  let c₁' : RAMCfg (linkRegs r_R (r_A + 1)) :=
    ⟨13, ⟨(straightData bSys7 c₁.data).regs, c₁.data.mem⟩, c₁.time + 7, c₁.queries, c₁.touched⟩
  have hAbP1 : c₁'.data.regs regAbortPtr = P.abortOutBase := by dsimp only [c₁', bSys7]; fast_ram_upd [regAbortPtr, regAbortLen]
  have hT1_1 : c₁'.data.regs regTmp1 = P.abortWordVal := by dsimp only [c₁', bSys7]; fast_ram_upd [regAbortPtr, regAbortLen]
  let c₂ : RAMCfg (linkRegs r_R (r_A + 1)) :=
    ⟨14, ⟨c₁'.data.regs, Function.update c₁.data.mem P.abortOutBase P.abortWordVal⟩,
      c₁'.time + 1, c₁'.queries, insert P.abortOutBase c₁'.touched⟩
  have hs2b : ramExec (spec := W) P.w P.prog maxTime c₁' = ramExec (spec := W) P.w P.prog maxTime c₂ :=
    exec_store (spec := W) (w := P.w) (maxTime := maxTime) c₁' (by simpa using hBSys 7 (by simp)) hAbP1 hT1_1 (by dsimp [c₁']; pm_omega)
  refine ⟨c₂, hs2a.trans hs2b, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, hAbP1, ?_, fun rg hrg =>
    straightData_regs_of_not_mem bSys7 c₁.data rg (by dsimp [bSys7, AutoLinkNativeRamExec.straightWrittenRegs]; exact hrg)⟩
  all_goals (dsimp only [c₂, c₁', bSys7]; fast_ram_upd [regAbortPtr, regAbortLen])

/-- Execute `bootAndAbortSeg` (`[0, 30)`) from `c₀` (`ramLoad ... bs = some c₀`, `bs.length ≤ P.n_in`)
to `c_init` at `pc = 31 = P.initBasePC` in `≤ 10 * P.initWords + 22` steps, simultaneously producing
the initial `R.initP` configuration `c_R₀` (`PhaseRel`) and the initial `p_A` configuration `c_A₀`. -/
theorem boot_exec {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {Out : Type} [BitCodec Out] {dOut : Out} {maxTime : ℕ} {bs : List Bool}
    (hLay : P.LayoutOK dOut) (hFb : (P.fallbackCode P.fallbackPC).length = P.fallbackLen)
    (hbs : bs.length ≤ P.n_in) (hTime : 10 * P.initWords + 22 ≤ maxTime) :
    ∃ (c₀ c_init : RAMCfg (linkRegs r_R (r_A + 1))) (c_R₀ : RAMCfg r_R) (c_A₀ : RAMCfg r_A),
      ramLoad P.w (RAMSnapshot.empty (linkRegs r_R (r_A + 1))) bs = some c₀ ∧
      ramLoad P.w (RAMSnapshot.empty r_R) bs = some c_R₀ ∧
      ramLoad P.w (RAMSnapshot.empty r_A) (BitCodec.encode ()) = some c_A₀ ∧
      ramExec (spec := W) P.w P.prog maxTime c₀ =
        ramExec (spec := W) P.w P.prog maxTime c_init ∧
      c_init.pc = P.initBasePC ∧
      c_R₀.pc = 0 ∧ c_R₀.time = 0 ∧ c_R₀.queries = 0 ∧
      c_A₀.pc = 0 ∧ c_A₀.time = 0 ∧ c_A₀.queries = 0 ∧
      (∀ x ∈ c_A₀.touched, x < P.addrBound) ∧
      RAMDataFits P.w c_R₀.data ∧
      PhaseRel P.w P.bankBase P.bankSize c_R₀ c_init ∧
      P.AbortReady c_init ∧ c_init.queries = 0 ∧ c_init.time ≤ 10 * P.initWords + 22 ∧
      (∀ j : Fin 4, c_init.data.regs (capReg j) = min (P.caps j) (2 ^ P.w - 1)) ∧
      activeCapSum P.mode c_init ≤ modeCapTotal P.mode P.caps ∧
      c_init.data.regs regW = P.w ∧ c_init.data.regs regStage = P.stageBase ∧
      (∀ j : Fin r_A, c_init.data.regs (embA1 j) = c_A₀.data.regs j) ∧
      (∀ a < P.addrBound, c_init.data.mem a = c_A₀.data.mem a) := by
  have hw := hLay.w_ge; have hNin := hLay.n_in_fit; have hTot := hLay.total_lt_pow
  have hIA := hLay.initWords_le_addr; have hIB := hLay.initWords_le_bank
  have hAB := hLay.addr_le_bank; have hBS := hLay.bank_le_stage
  have hSD := hLay.stage_le_dflt; have hDA := hLay.dflt_le_abort
  dsimp [totalAddrBound] at hTot
  have hInitPos : 1 ≤ P.initWords := by dsimp [initWords]; pm_omega
  have hWs1Le : (packBits P.w bs).length + 1 ≤ P.initWords := by
    rw [packBits_length (by pm_omega)]; have := wordsFor_mono P.w hbs; dsimp [initWords]; pm_omega
  have hFitBs : Fits P.w bs.length ∧ Fits P.w ((packBits P.w bs).length + 1) :=
    ⟨by unfold Fits; pm_omega, by unfold Fits; pm_omega⟩
  have hE : BitCodec.encode () = ([] : List Bool) := rfl
  let c₀ : RAMCfg (linkRegs r_R (r_A + 1)) :=
    ⟨0, ⟨(RAMSnapshot.empty (linkRegs r_R (r_A + 1))).data.regs,
      writeWords (RAMSnapshot.empty (linkRegs r_R (r_A + 1))).data.mem 0 (bs.length :: packBits P.w bs)⟩,
      0, 0, (RAMSnapshot.empty (linkRegs r_R (r_A + 1))).touched ∪ Finset.range ((packBits P.w bs).length + 1)⟩
  let c_R₀ : RAMCfg r_R :=
    ⟨0, ⟨(RAMSnapshot.empty r_R).data.regs,
      writeWords (RAMSnapshot.empty r_R).data.mem 0 (bs.length :: packBits P.w bs)⟩,
      0, 0, (RAMSnapshot.empty r_R).touched ∪ Finset.range ((packBits P.w bs).length + 1)⟩
  let c_A₀ : RAMCfg r_A :=
    ⟨0, ⟨(RAMSnapshot.empty r_A).data.regs,
      writeWords (RAMSnapshot.empty r_A).data.mem 0 ((BitCodec.encode ()).length :: packBits P.w (BitCodec.encode ()))⟩,
      0, 0, (RAMSnapshot.empty r_A).touched ∪ Finset.range ((packBits P.w (BitCodec.encode ())).length + 1)⟩
  have hLoadL : ramLoad P.w (RAMSnapshot.empty (linkRegs r_R (r_A + 1))) bs = some c₀ := by simp [ramLoad, hFitBs, c₀]
  have hLoadR : ramLoad P.w (RAMSnapshot.empty r_R) bs = some c_R₀ := by simp [ramLoad, hFitBs, c_R₀]
  have hLoadA : ramLoad P.w (RAMSnapshot.empty r_A) (BitCodec.encode ()) = some c_A₀ := by
    have hF1 : Fits P.w 0 := Nat.two_pow_pos P.w
    have hF2 : Fits P.w 1 := Nat.one_lt_two_pow (by pm_omega)
    simp [ramLoad, hE, packBits_nil, hF1, hF2, c_A₀]
  obtain ⟨hBootA, -⟩ := P.prog_segments hFb
  dsimp only [bootAndAbortSeg] at hBootA
  obtain ⟨hB0123, hB4⟩ := ProgAt.split_append hBootA
  obtain ⟨hB012, hBZero⟩ := ProgAt.split_append hB0123
  obtain ⟨hB01, hBCopy⟩ := ProgAt.split_append hB012
  obtain ⟨hBHdr, hBSys⟩ := ProgAt.split_append hB01
  simp only [constBootHeader_length, List.length_append, List.length_cons, List.length_nil,
    copyWordsCode_length, zeroWordsCode_length, Nat.zero_add] at hBSys hBCopy hBZero hB4
  obtain ⟨c₁, hs1, hpc1, hmem1, hq1, htc1, ht1, hz1, ho1, hc0_1, hc1_1, hc2_1, hc3_1, hrg1⟩ :=
    constBootHeader_exec (spec := W) (maxTime := maxTime) (by pm_omega) hBHdr c₀ rfl
      (le_trans (by pm_omega : 6 ≤ 10 * P.initWords + 22) hTime)
  obtain ⟨c₂, hs2, hpc2, hmem2, hq2, htc2, ht2, hW2, hBk2, hBS2, hStg2, hAbP2, hAbL2, hSysPres2⟩ :=
    P.boot_sys_exec (W := W) (maxTime := maxTime) hLay hBSys c₁ hpc1 (by dsimp [c₀] at ht1; pm_omega)
  have hz2 : c₂.data.regs regZero = 0 := (hSysPres2 regZero (by tl1_nmem)).trans hz1
  have ho2 : c₂.data.regs regOne = 1 := (hSysPres2 regOne (by tl1_nmem)).trans ho1
  have ht2_le : c₂.time ≤ 14 := by dsimp [c₀] at ht1; pm_omega
  obtain ⟨c₃, hsCopy, hpc3, hmem3, hq3, htc3, ht3, hrg3⟩ :=
    copyWordsCode_exec (spec := W) (w := P.w) (maxTime := maxTime)
      regOne regTmp1 regTmp2 regTmp3 regCur (by simp [List.nodup_cons, sysReg, Fin.ext_iff])
      0 P.bankBase P.initWords 14 (by unfold Fits; pm_omega) (by unfold Fits; pm_omega)
      (Or.inl (by simpa using le_trans hIA hAB)) (by simpa using hBCopy) c₂ hpc2 ho2 (by pm_omega)
  obtain ⟨c₄, hsZero, hpc4, hmem4, hq4, htc4, ht4, hrg4⟩ :=
    zeroWordsCode_exec (spec := W) (w := P.w) (maxTime := maxTime) 23 P.initWords
      (by unfold Fits; pm_omega) (by simpa using hBZero) c₃ hpc3
      ((hrg3 regZero (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hz2)
      ((hrg3 regOne (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans ho2)
      (by pm_omega)
  let c_init : RAMCfg (linkRegs r_R (r_A + 1)) := ⟨31, c₄.data, c₄.time + 1, c₄.queries, c₄.touched⟩
  have hsJmp : ramExec (spec := W) P.w P.prog maxTime c₄ = ramExec (spec := W) P.w P.prog maxTime c_init :=
    exec_jump c₄ (by rw [hpc4]; simpa using hB4 0 (by simp)) (by pm_omega)
  have hReg2Init : ∀ rg, rg ∉ ([regTmp1, regTmp2, regTmp3, regCur] : List _) → c_init.data.regs rg = c₂.data.regs rg :=
    fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      exact (hrg4 rg hrg.1 hrg.2.1).trans (hrg3 rg hrg.1 hrg.2.1 hrg.2.2.1 hrg.2.2.2)
  have hCapInit : ∀ j : Fin 4, c_init.data.regs (capReg j) = min (P.caps j) (2 ^ P.w - 1) := fun j => by
    have hne2 : capReg (r_R := r_R) (r_A := r_A + 1) j ∉
        ([regW, regBank, regBankSz, regStage, regAbortPtr, regAbortLen, regTmp1] : List _) := by
      rcases j with ⟨_ | _ | _ | _ | _, hj⟩ <;> (simp [capReg, sysReg, regAbortPtr, fA, Fin.ext_iff]; pm_omega)
    rw [hReg2Init (capReg j) (by tl1_nmem), hSysPres2 (capReg j) hne2]
    rcases j with ⟨_ | _ | _ | _ | _, hj⟩
    · exact hc0_1
    · exact hc1_1
    · exact hc2_1
    · exact hc3_1
    · pm_omega
  have hMemInitEq : c_init.data.mem = zeroMemBelow
      (copyMemRange (Function.update c₀.data.mem P.abortOutBase P.abortWordVal) 0 P.bankBase P.initWords) P.initWords := by
    change c₄.data.mem = _; rw [hmem4, hmem3, hmem2, hmem1]
  have hMemBank : ∀ u < P.bankSize, c_init.data.mem (P.bankBase + u) = c_R₀.data.mem u := fun u hu => by
    rw [hMemInitEq]; unfold zeroMemBelow copyMemRange
    rw [ite_eq_right_iff.2 (fun h => by pm_omega)]
    by_cases huI : u < P.initWords
    · rw [ite_eq_left_iff.2 (fun h => absurd ⟨by pm_omega, by pm_omega⟩ h), Nat.add_sub_cancel_left, Nat.zero_add,
        Function.update_of_ne (by pm_omega)]
      dsimp only [c₀, c_R₀, RAMSnapshot.empty, RAMData.zero]
    · rw [ite_eq_right_iff.2 (fun h => by pm_omega), Function.update_of_ne (by pm_omega)]
      dsimp only [c₀, c_R₀]
      rw [writeWords_out _ 0 _ (P.bankBase + u) (Or.inr (by simp; pm_omega)),
          writeWords_out _ 0 _ u (Or.inr (by simp; pm_omega))]; rfl
  have hMemA : ∀ a < P.addrBound, c_init.data.mem a = c_A₀.data.mem a := fun a ha => by
    have hA0 : c_A₀.data.mem a = 0 := by
      dsimp [c_A₀, RAMSnapshot.empty]; rw [hE, packBits_nil, writeWords_cons, writeWords_nil]
      by_cases ha0 : a = 0 <;> simp [ha0, RAMData.zero]
    rw [hA0, hMemInitEq]
    by_cases haI : a < P.initWords
    · simp [zeroMemBelow, haI]
    · unfold zeroMemBelow copyMemRange
      rw [ite_eq_right_iff.2 (fun h => absurd h haI), ite_eq_right_iff.2 (fun h => by pm_omega),
        Function.update_of_ne (by pm_omega)]
      exact writeWords_out _ 0 _ a (Or.inr (by simp; pm_omega))
  have hCapSum : activeCapSum P.mode c_init ≤ modeCapTotal P.mode P.caps := by
    have h0 : c_init.data.regs regCap0 ≤ P.caps 0 := (hCapInit 0).le.trans (Nat.min_le_left _ _)
    have h1 : c_init.data.regs regCap1 ≤ P.caps 1 := (hCapInit 1).le.trans (Nat.min_le_left _ _)
    have h2 : c_init.data.regs regCap2 ≤ P.caps 2 := (hCapInit 2).le.trans (Nat.min_le_left _ _)
    have h3 : c_init.data.regs regCap3 ≤ P.caps 3 := (hCapInit 3).le.trans (Nat.min_le_left _ _)
    cases P.mode <;> dsimp only [activeCapSum, modeCapTotal] <;> pm_omega
  refine ⟨c₀, c_init, c_R₀, c_A₀, hLoadL, hLoadR, hLoadA,
    hs1.trans (hs2.trans (hsCopy.trans (hsZero.trans hsJmp))), rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fun x hx => by
      dsimp [c_A₀, RAMSnapshot.empty] at hx; simp only [hE, packBits_nil, List.length_nil, Finset.empty_union, Finset.mem_range] at hx; pm_omega,
    ramDataFits_ramLoad (ramDataFits_empty P.w r_R) hLoadR,
    ⟨(hReg2Init regZero (by tl1_nmem)).trans hz2, (hReg2Init regOne (by tl1_nmem)).trans ho2,
      (hReg2Init regBank (by tl1_nmem)).trans hBk2, (hReg2Init regBankSz (by tl1_nmem)).trans hBS2,
      fun j => by rw [hCapInit j]; exact NativePhaseReloc.fits_min_two_pow_sub_one P.w (P.caps j),
      fun i => by rw [hReg2Init (fR i) (by tl1_nmem), hSysPres2 (fR i) (by tl1_nmem), hrg1 (fR i) (by tl1_nmem)]; rfl,
      hMemBank⟩,
    ⟨(hReg2Init regAbortPtr (by tl1_nmem)).trans hAbP2, (hReg2Init regAbortLen (by tl1_nmem)).trans hAbL2,
     by rw [hMemInitEq]; unfold zeroMemBelow copyMemRange
        rw [ite_eq_right_iff.2 (fun h => by pm_omega), ite_eq_right_iff.2 (fun h => by pm_omega), Function.update_self],
     fun x hx => by
       have hx4 := htc4 hx; rw [htc3, Nat.zero_add, htc2, htc1] at hx4; dsimp [c₀, RAMSnapshot.empty] at hx4
       simp only [Finset.empty_union, Finset.mem_union, Finset.mem_insert, Finset.mem_range, Finset.mem_Ico] at hx4
       dsimp [totalAddrBound]; rcases hx4 with (((rfl | h0) | hS) | hD) | hxZ <;> pm_omega⟩,
    by change c₄.queries = 0; rw [hq4, hq3, hq2]; exact hq1,
    by dsimp [c_init]; pm_omega, hCapInit, hCapSum,
    (hReg2Init regW (by tl1_nmem)).trans hW2, (hReg2Init regStage (by tl1_nmem)).trans hStg2,
    fun j => by rw [hReg2Init (embA1 j) (by tl1_nmem), hSysPres2 (embA1 j) (by tl1_nmem), hrg1 (embA1 j) (by tl1_nmem)]; rfl,
    hMemA⟩

/-- Execute `qPreSeg` (`[qHandlerPC, handleBasePC)`) in `≤ 42 * P.n + 8` steps. -/
theorem qPre_exec {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {Out : Type} [BitCodec Out] {dOut : Out} {maxTime : ℕ}
    (hLay : P.LayoutOK dOut) (hFb : (P.fallbackCode P.fallbackPC).length = P.fallbackLen)
    (snap_R : RAMSnapshot r_R) (hFitsSnap : RAMDataFits P.w snap_R.data)
    (c : RAMCfg (linkRegs r_R (r_A + 1))) (qBits : List Bool) (hpc : c.pc = P.qHandlerPC)
    (hZ : c.data.regs regZero = 0) (hO : c.data.regs regOne = 1) (hW : c.data.regs regW = P.w)
    (hBank : c.data.regs regBank = P.bankBase) (hBSz : c.data.regs regBankSz = P.bankSize)
    (hStg : c.data.regs regStage = P.stageBase)
    (hCaps : ∀ j : Fin 4, Fits P.w (c.data.regs (capReg j)))
    (hAb : P.AbortReady c)
    (hRegsR : ∀ i : Fin r_R, c.data.regs (fR i) = snap_R.data.regs i)
    (hMemR : ∀ u < P.bankSize, c.data.mem (P.bankBase + u) = snap_R.data.mem u)
    (hUnpQ : unpackWords P.w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) = qBits)
    (hQLen : c.data.regs regALen ≤ P.n)
    (hFitAPtr : Fits P.w (c.data.regs regAPtr + wordsFor P.w (c.data.regs regALen)))
    (hQRange : ∀ x ∈ Finset.Ico (c.data.regs regAPtr)
        (c.data.regs regAPtr + wordsFor P.w (c.data.regs regALen)), x < P.addrBound)
    (hTime : c.time + (42 * P.n + 8) ≤ maxTime) :
    ∃ (c' : RAMCfg (linkRegs r_R (r_A + 1))) (c_R₀ : RAMCfg r_R),
      ramLoad P.w snap_R qBits = some c_R₀ ∧ RAMDataFits P.w c_R₀.data ∧
      ramExec (spec := W) P.w P.prog maxTime c = ramExec (spec := W) P.w P.prog maxTime c' ∧
      c'.pc = P.handleBasePC ∧ c_R₀.pc = 0 ∧ c_R₀.time = 0 ∧ c_R₀.queries = 0 ∧
      PhaseRel P.w P.bankBase P.bankSize c_R₀ c' ∧ P.AbortReady c' ∧
      c'.queries = c.queries ∧ activeCapSum P.mode c' = activeCapSum P.mode c ∧
      (∀ j : Fin 4, c'.data.regs (capReg j) = c.data.regs (capReg j)) ∧
      c'.time ≤ c.time + (42 * P.n + 8) ∧ c'.data.regs regW = P.w ∧
      c'.data.regs regStage = P.stageBase ∧ c'.data.regs regALen = qBits.length ∧
      c'.data.regs regAOut = c.data.regs regAOut ∧ c'.data.regs regRetIdx = c.data.regs regRetIdx ∧
      unpackWords P.w c'.data.mem P.stageBase (c'.data.regs regALen) = qBits ∧
      (∀ j : Fin r_A, c'.data.regs (embA1 j) = c.data.regs (embA1 j)) ∧
      (∀ a < P.addrBound, c'.data.mem a = c.data.mem a) := by
  have hw := hLay.w_ge; have hNFit := hLay.n_fit; have hQB := hLay.qWords_le_bank
  have hAB := hLay.addr_le_bank; have hBS := hLay.bank_le_stage
  have hSD := hLay.stage_le_dflt; have hDA := hLay.dflt_le_abort
  have hTot := hLay.total_lt_pow; dsimp [totalAddrBound] at hTot
  have hqBitsLen : qBits.length = c.data.regs regALen := by
    rw [← hUnpQ, unpackWords_length (by pm_omega)]
  have hWFLe : wordsFor P.w (c.data.regs regALen) ≤ wordsFor P.w P.n := wordsFor_mono P.w hQLen
  have hWFq : wordsFor P.w qBits.length ≤ wordsFor P.w P.n := hqBitsLen ▸ hWFLe
  have hWFMax : wordsFor P.w (c.data.regs regALen) ≤ max 1 (wordsFor P.w P.n) :=
    le_trans hWFLe (Nat.le_max_right _ _)
  have hDisjAPtr := disj_of_ico_lt hQRange
  obtain ⟨_, _, _, hQPre, _⟩ := P.prog_segments hFb
  dsimp only [qPreSeg] at hQPre
  obtain ⟨hQP01, hQPLoad⟩ := ProgAt.split_append hQPre
  obtain ⟨hQP0, hQPSA⟩ := ProgAt.split_append hQP01
  simp only [List.length_cons, List.length_nil, streamAppendCode_length, List.length_append] at hQPSA hQPLoad
  let c₀ := RAMCfg.mk (P.qHandlerPC + 1) (c.data.set regSrcB 0) (c.time + 1) c.queries c.touched
  have hs0 : ramExec (spec := W) P.w P.prog maxTime c = ramExec (spec := W) P.w P.prog maxTime c₀ := by
    simpa [c₀, hpc] using exec_const (spec := W) c (by rw [hpc]; simpa using hQP0 0 (by simp))
      (Nat.two_pow_pos P.w) (by pm_omega)
  have hSAR1 : NativePhaseReloc.StreamAppendRegs (r := linkRegs r_R (r_A + 1))
      regAPtr regALen regStage regSrcB regZero regOne regW regCur regTmp1 regTmp2 regTmp3 := by
    refine ⟨by simp [List.nodup_cons, sysReg, Fin.ext_iff], fun x hx hm => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hm
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hm with h | h | h | h | h <;> exact sysReg_ne (by decide) h
  have hRg0 : ∀ rg, rg ≠ regSrcB → c₀.data.regs rg = c.data.regs rg := fun _ h => Function.update_of_ne h _ _
  have hAPtr0 : c₀.data.regs regAPtr = c.data.regs regAPtr := hRg0 regAPtr (sysReg_ne (by decide))
  have hALen0 : c₀.data.regs regALen = c.data.regs regALen := hRg0 regALen (sysReg_ne (by decide))
  have hStg0 : c₀.data.regs regStage = P.stageBase := (hRg0 regStage (sysReg_ne (by decide))).trans hStg
  have hFitALen : Fits P.w (c.data.regs regALen) := by unfold Fits; pm_omega
  obtain ⟨c₁, hs1, hpc1, _, hmem1, hq1, htc1, ht1, hrg1⟩ :=
    streamAppendCode_exec (spec := W) (w := P.w) (maxTime := maxTime)
      (by pm_omega) hSAR1 (by simpa using hQPSA) c.data.mem [] c₀ rfl
      ((hRg0 regZero (sysReg_ne (by decide))).trans hZ) ((hRg0 regOne (sysReg_ne (by decide))).trans hO)
      ((hRg0 regW (sysReg_ne (by decide))).trans hW) (by simp [c₀, RAMData.set])
      (by simp [c₀, RAMData.set, packBits_nil, writeWords_nil])
      (by rw [hAPtr0, hALen0, hStg0]
          rcases hDisjAPtr with h | h
          · left; pm_omega
          · simp only [h, List.length_nil, Nat.zero_add]
            by_cases hle : c.data.regs regAPtr ≤ P.stageBase <;> [left; right] <;> pm_omega)
      (by rw [hALen0]; exact hFitALen)
      (by rw [hAPtr0, hALen0]; exact hFitAPtr)
      (by rw [hALen0]; simpa using hFitALen)
      (by rw [hStg0, hALen0]; simp only [List.length_nil, Nat.zero_add]; unfold Fits; pm_omega)
      (by rw [hALen0]; dsimp [c₀]; pm_omega)
  have hMem1Eq : c₁.data.mem = writeWords c.data.mem P.stageBase (packBits P.w qBits) := by
    rw [hmem1, hStg0, hAPtr0, hALen0]
    change _ = writeWords c.data.mem P.stageBase (packBits P.w qBits)
    rw [show unpackWords P.w c₀.data.mem (c.data.regs regAPtr) (c.data.regs regALen) = qBits from hUnpQ,
      List.nil_append]
  have hPres1 : ∀ rg, rg ∉ ([regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List _) →
      c₁.data.regs rg = c.data.regs rg := fun rg hrg => by
    rw [hrg1 rg hrg]; simp only [List.mem_cons, not_or] at hrg; exact hRg0 rg hrg.1
  have hPkQLen : (packBits P.w qBits).length = wordsFor P.w (c.data.regs regALen) := by
    rw [packBits_length (by pm_omega), hqBitsLen]
  have hUnp1 : unpackWords P.w c₁.data.mem (c₁.data.regs regAPtr) (c₁.data.regs regALen) = qBits := by
    rw [hPres1 regAPtr (by tl1_nmem), hPres1 regALen (by tl1_nmem), hMem1Eq, ← hUnpQ]
    refine unpackWords_congr P.w (c.data.regs regAPtr) (c.data.regs regALen) fun j hj =>
      writeWords_out _ _ _ _ (Or.inl (by
        have := hQRange (c.data.regs regAPtr + j) (Finset.mem_Ico.2 ⟨by pm_omega, by pm_omega⟩); pm_omega))
  obtain ⟨c', hs2, hpc2, hmem2, hq2, htc2, ht2, hrg2⟩ :=
    ramLoadAtBankCode_exec (spec := W) (w := P.w) (maxTime := maxTime)
      regAPtr regALen P.loadQPC (by pm_omega)
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨sysReg_ne (by decide), sysReg_ne (by decide)⟩)
      (show ProgAt P.prog P.loadQPC (ramLoadAtBankCode regAPtr regALen P.loadQPC) from hQPLoad)
      c₁ (by dsimp [loadQPC]; pm_omega)
      ((hPres1 regZero (by tl1_nmem)).trans hZ) ((hPres1 regOne (by tl1_nmem)).trans hO)
      ((hPres1 regW (by tl1_nmem)).trans hW)
      (by rw [hPres1 regAPtr (by tl1_nmem), hPres1 regALen (by tl1_nmem), (hPres1 regBank (by tl1_nmem)).trans hBank]
          rcases hDisjAPtr with h | h
          · left; pm_omega
          · rw [h]; by_cases hle : c.data.regs regAPtr ≤ P.bankBase <;> [left; right] <;> pm_omega)
      (by rw [hPres1 regALen (by tl1_nmem)]; exact hFitALen)
      (by rw [hPres1 regAPtr (by tl1_nmem), hPres1 regALen (by tl1_nmem)]; exact hFitAPtr)
      (by rw [(hPres1 regBank (by tl1_nmem)).trans hBank, hPres1 regALen (by tl1_nmem)]; unfold Fits; pm_omega)
      (by rw [hPres1 regALen (by tl1_nmem)]; rw [hALen0] at ht1; dsimp [c₀] at ht1; pm_omega)
  have hMem2Eq : c'.data.mem = writeWords c₁.data.mem P.bankBase (qBits.length :: packBits P.w qBits) := by
    rw [hmem2, hUnp1, (hPres1 regBank (by tl1_nmem)).trans hBank]
  have hPresAll : ∀ rg, rg ∉ ([regSrcB, regOutLen, regCur, regTmp1, regTmp2, regTmp3] : List _) →
      c'.data.regs rg = c.data.regs rg := fun rg hrg => by
    rw [hrg2 rg hrg]; apply hPres1 rg; simp only [List.mem_cons, not_or] at hrg ⊢; exact ⟨hrg.1, hrg.2.2⟩
  let c_R₀ : RAMCfg r_R :=
    ⟨0, ⟨snap_R.data.regs, writeWords snap_R.data.mem 0 (qBits.length :: packBits P.w qBits)⟩,
      0, 0, snap_R.touched ∪ Finset.range ((packBits P.w qBits).length + 1)⟩
  have hLoadR : ramLoad P.w snap_R qBits = some c_R₀ := by
    have hFitQ : Fits P.w qBits.length ∧ Fits P.w ((packBits P.w qBits).length + 1) := by
      rw [hPkQLen, hqBitsLen]; exact ⟨by unfold Fits; pm_omega, by unfold Fits; pm_omega⟩
    simp [ramLoad, hFitQ, c_R₀]
  have hCapEq : ∀ j : Fin 4, c'.data.regs (capReg j) = c.data.regs (capReg j) := fun j =>
    hPresAll (capReg j) (by tl1_nmem)
  have hALen' : c'.data.regs regALen = qBits.length := (hPresAll regALen (by tl1_nmem)).trans hqBitsLen.symm
  refine ⟨c', c_R₀, hLoadR, ramDataFits_ramLoad hFitsSnap hLoadR, hs0.trans (hs1.trans hs2),
    by dsimp [handleBasePC, loadQPC] at hpc2 ⊢; pm_omega, rfl, rfl, rfl,
    ⟨(hPresAll regZero (by tl1_nmem)).trans hZ, (hPresAll regOne (by tl1_nmem)).trans hO,
      (hPresAll regBank (by tl1_nmem)).trans hBank, (hPresAll regBankSz (by tl1_nmem)).trans hBSz,
      fun j => by rw [hCapEq j]; exact hCaps j,
      fun i => (hPresAll (fR i) (by tl1_nmem)).trans (hRegsR i),
      fun u hu => by
        rw [hMem2Eq]
        exact writeWords_shift_bank c₁.data.mem snap_R.data.mem _
          (fun v hv => by rw [hMem1Eq, writeWords_out _ P.stageBase _ (P.bankBase + v) (Or.inl (by pm_omega))]; exact hMemR v hv) u hu⟩,
    ⟨(hPresAll regAbortPtr (by tl1_nmem)).trans hAb.abortPtr_ok,
     (hPresAll regAbortLen (by tl1_nmem)).trans hAb.abortLen_ok,
     by rw [hMem2Eq, writeWords_out _ P.bankBase _ P.abortOutBase (Or.inr (by simp [hPkQLen]; pm_omega)),
          hMem1Eq, writeWords_out _ P.stageBase _ P.abortOutBase (Or.inr (by rw [hPkQLen]; pm_omega))]
        exact hAb.abortMem_ok,
     fun x hx => by
       have hx2 := htc2 hx
       rw [hPres1 regAPtr (by tl1_nmem), hPres1 regALen (by tl1_nmem), (hPres1 regBank (by tl1_nmem)).trans hBank] at hx2
       simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at hx2
       dsimp [totalAddrBound]
       rcases hx2 with ((rfl | hx1) | hxQ) | hxB
       · pm_omega
       · have hx1' := htc1 hx1
         rw [hAPtr0, hALen0, hStg0] at hx1'
         dsimp [c₀] at hx1'; simp only [Finset.mem_union, Finset.mem_Ico, Nat.zero_add] at hx1'
         rcases hx1' with (hx0 | hxQ0) | hxS
         · exact hAb.touched_lt x hx0
         · have := hQRange x (Finset.mem_Ico.2 hxQ0); pm_omega
         · pm_omega
       · have := hQRange x (Finset.mem_Ico.2 hxQ); pm_omega
       · pm_omega⟩,
    by rw [hq2, hq1], activeCapSum_congr fun j _ => hCapEq j, hCapEq,
    by rw [hPres1 regALen (by tl1_nmem)] at ht2; rw [hALen0] at ht1; dsimp [c₀] at ht1; pm_omega,
    (hPresAll regW (by tl1_nmem)).trans hW, (hPresAll regStage (by tl1_nmem)).trans hStg, hALen',
    hPresAll regAOut (by tl1_nmem), hPresAll regRetIdx (by tl1_nmem),
    by rw [hALen']
       have hCong : unpackWords P.w c'.data.mem P.stageBase qBits.length =
           unpackWords P.w c₁.data.mem P.stageBase qBits.length :=
         unpackWords_congr P.w P.stageBase qBits.length fun j hj => by
           rw [hMem2Eq]; exact writeWords_out _ _ _ _ (Or.inr (by simp [hPkQLen]; pm_omega))
       rw [hCong, hMem1Eq]; exact unpackWords_writeWords_packBits (by pm_omega) c.data.mem P.stageBase qBits,
    fun j => hPresAll (embA1 j) (by tl1_nmem),
    fun a ha => by rw [hMem2Eq, writeWords_out _ P.bankBase _ a (Or.inl (by pm_omega)),
      hMem1Eq, writeWords_out _ P.stageBase _ a (Or.inl (by pm_omega))]⟩

/-- Execute `qPostSeg` + `binTreeAux` (`handleExitPC -> advBasePC + c_A.pc + 1`). -/
theorem qPost_exec {ιG ιW : Type} {G : OracleSpec ιG} {W : OracleSpec ιW}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {Out : Type} [BitCodec Out] {dOut : Out} {maxTime : ℕ}
    (hLay : P.LayoutOK dOut)
    (hFbSpec : FallbackSpec G P.w P.nAns_A P.stageBase P.dfltBase P.dfltWords
      P.fallbackLen P.fallbackSteps P.fallbackCode)
    (snap_R' : RAMSnapshot r_R)
    (c_A : RAMCfg r_A) (ptr len outR outLen : Fin r_A) (k : ℕ)
    (hk : k < (advQuerySitesAux 0 P.p_A).length)
    (hSite : (advQuerySitesAux 0 P.p_A)[k] = (c_A.pc, ptr, len, outR, outLen))
    (gq : G.Domain) (out_R : List Bool) (decR : (t : G.Domain) → List Bool → G.Range t)
    (hEncPair : BitCodec.encode gq ++ out_R =
      BitCodec.encode (⟨gq, decR gq out_R⟩ : Σ q', G.Range q'))
    (c : RAMCfg (linkRegs r_R (r_A + 1))) (hpc : c.pc = P.handleExitPC)
    (hZ : c.data.regs regZero = 0) (hO : c.data.regs regOne = 1) (hW : c.data.regs regW = P.w)
    (hBank : c.data.regs regBank = P.bankBase) (hBSz : c.data.regs regBankSz = P.bankSize)
    (hStg : c.data.regs regStage = P.stageBase)
    (hCaps : ∀ j : Fin 4, Fits P.w (c.data.regs (capReg j)))
    (hAb : P.AbortReady c)
    (hRegsR : ∀ i : Fin r_R, c.data.regs (fR i) = snap_R'.data.regs i)
    (hMemR : ∀ u < P.bankSize, c.data.mem (P.bankBase + u) = snap_R'.data.mem u)
    (hRegsA : ∀ j : Fin r_A, c.data.regs (embA1 j) = c_A.data.regs j)
    (hMemA : ∀ a < P.addrBound, c.data.mem a = c_A.data.mem a)
    (hALen : c.data.regs regALen = (BitCodec.encode gq).length)
    (hQLenLe : (BitCodec.encode gq).length ≤ P.n)
    (hStageUnp : unpackWords P.w c.data.mem P.stageBase (c.data.regs regALen) = BitCodec.encode gq)
    (hOutUnp : unpackWords P.w c.data.mem (c.data.regs regOutPtr) (c.data.regs regOutLen) = out_R)
    (hOB1 : P.bankBase ≤ c.data.regs regOutPtr)
    (hOB2 : c.data.regs regOutPtr + wordsFor P.w (c.data.regs regOutLen) ≤ P.bankBase + P.bankSize)
    (hAOut : c.data.regs regAOut = c_A.data.regs outR)
    (hRet : c.data.regs regRetIdx = k)
    (hPostA : ∀ ans : G.Range gq, ShortAnsAt G (fun _ => P.nAns_A) gq ans →
      let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')
      let ws := packBits P.w bits
      Fits P.w bits.length ∧ Fits P.w (c_A.data.regs outR + ws.length) ∧
      ∀ x ∈ Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length), x < P.addrBound)
    (hTime : c.time + (21 * (P.n + P.nAns_A) + 2 * P.w + 74) ≤ maxTime) :
    ∃ (ans_eff : G.Range gq) (c_L' : RAMCfg (linkRegs r_R (r_A + 1))),
      ShortAnsAt G (fun _ => P.nAns_A) gq ans_eff ∧
      (out_R.length ≤ P.nAns_A → ans_eff = decR gq out_R) ∧
      ramExec (spec := W) P.w P.prog maxTime c = ramExec (spec := W) P.w P.prog maxTime c_L' ∧
      (let bits := BitCodec.encode (⟨gq, ans_eff⟩ : Σ q', G.Range q')
       let ws := packBits P.w bits
       let c_A' : RAMCfg r_A :=
         { pc := c_A.pc + 1
           data := ⟨Function.update c_A.data.regs outLen bits.length,
             writeWords c_A.data.mem (c_A.data.regs outR) ws⟩
           time := c_A.time + 1 + wordsFor P.w (c_A.data.regs len) + ws.length
           queries := c_A.queries + 1
           touched := c_A.touched ∪
             Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor P.w (c_A.data.regs len)) ∪
             Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length) }
       P.AdvLinkRel snap_R' c_A' c_L') ∧
      c_L'.queries = c.queries ∧
      activeCapSum P.mode c_L' = activeCapSum P.mode c ∧
      (∀ j : Fin 4, c_L'.data.regs (capReg j) = c.data.regs (capReg j)) ∧
      c_L'.time ≤ c.time + (21 * (P.n + P.nAns_A) + 2 * P.w + 74) := by
  have hw := hLay.w_ge; have hNFit := hLay.n_fit; have hAnsFit := hLay.nAns_fit
  have hpAFit := hLay.p_A_fit; have hAB := hLay.addr_le_bank; have hBS := hLay.bank_le_stage
  have hSD := hLay.stage_le_dflt; have hDA := hLay.dflt_le_abort; have hTot := hLay.total_lt_pow
  have hFb := hFbSpec.len_eq P.fallbackPC; have hFbSteps := hFbSpec.steps_le
  have hDWPos := hFbSpec.dfltWords_pos; dsimp [totalAddrBound] at hTot
  have hMinEq : min P.nAns_A (2 ^ P.w - 1) = P.nAns_A := Nat.min_eq_left (by pm_omega)
  have hOutLenEq : out_R.length = c.data.regs regOutLen := by
    rw [← hOutUnp, unpackWords_length (by pm_omega)]
  obtain ⟨_, _, _, _, _, hQPost, _, _, _, hAdvP⟩ := P.prog_segments hFb
  dsimp only [qPostSeg] at hQPost
  obtain ⟨hQP012, hQPJmp⟩ := ProgAt.split_append hQPost
  obtain ⟨hQP01, hQPPack0⟩ := ProgAt.split_append hQP012
  obtain ⟨hQPHdr, hQPFb0⟩ := ProgAt.split_append hQP01
  simp only [List.length_append, List.length_cons, List.length_nil, hFb, concatPackToACode_length] at hQPFb0 hQPPack0 hQPJmp
  have hQPPack : ProgAt P.prog P.packBasePC (concatPackToACode P.packBasePC) := by
    convert hQPPack0 using 2; dsimp [packBasePC, fallbackPC]; pm_omega
  have hpJmpDisp : P.prog[P.packDonePC]? = some (.jump (advDispBasePC P.advBasePC P.p_A)) := by
    have h0 := hQPJmp 0 (by simp)
    rwa [show P.handleExitPC + (3 + P.fallbackLen + 45) + 0 = P.packDonePC by
      dsimp [packDonePC, packBasePC, fallbackPC]; pm_omega] at h0
  let c₁ := RAMCfg.mk (P.handleExitPC + 1) (c.data.set regTmp1 P.nAns_A) (c.time + 1) c.queries c.touched
  have hs0 : ramExec (spec := W) P.w P.prog maxTime c = ramExec (spec := W) P.w P.prog maxTime c₁ := by
    simpa [c₁, hpc] using exec_const (spec := W) c
      (by rw [hpc, ← hMinEq]; simpa using hQPHdr 0 (by simp)) (by unfold Fits; pm_omega) (by pm_omega)
  have hRg1 : ∀ rg, rg ≠ regTmp1 → c₁.data.regs rg = c.data.regs rg := fun _ h => Function.update_of_ne h _ _
  have hp1 : P.prog[P.handleExitPC + 1]? = some (.branch (.lt regTmp1 regOutLen) P.fallbackPC) := by
    simpa using hQPHdr 1 (by simp)
  have hMerged : ∃ (ans_eff : G.Range gq) (c_pk : RAMCfg (linkRegs r_R (r_A + 1))),
      ShortAnsAt G (fun _ => P.nAns_A) gq ans_eff ∧ (out_R.length ≤ P.nAns_A → ans_eff = decR gq out_R) ∧
      ramExec (spec := W) P.w P.prog maxTime c₁ = ramExec (spec := W) P.w P.prog maxTime c_pk ∧
      c_pk.pc = P.packBasePC ∧ c_pk.queries = c.queries ∧ c_pk.time ≤ c.time + 66 ∧
      c_pk.data.regs regOutLen ≤ P.nAns_A ∧ P.bankBase ≤ c_pk.data.regs regOutPtr ∧
      c_pk.data.regs regOutPtr + wordsFor P.w (c_pk.data.regs regOutLen) ≤ P.dfltBase + P.dfltWords ∧
      BitCodec.encode gq ++ unpackWords P.w c_pk.data.mem (c_pk.data.regs regOutPtr) (c_pk.data.regs regOutLen) =
        BitCodec.encode (⟨gq, ans_eff⟩ : Σ q', G.Range q') ∧
      unpackWords P.w c_pk.data.mem P.stageBase (c_pk.data.regs regALen) = BitCodec.encode gq ∧
      (∀ addr, (addr < P.dfltBase ∨ P.dfltBase + P.dfltWords ≤ addr) → c_pk.data.mem addr = c.data.mem addr) ∧
      (∀ x ∈ c_pk.touched, x < P.totalAddrBound) ∧
      (∀ rg, rg ∉ ([regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur] : List _) →
        c_pk.data.regs rg = c.data.regs rg) := by
    have hCmp : c₁.data.regs regTmp1 = P.nAns_A ∧ c₁.data.regs regOutLen = c.data.regs regOutLen :=
      ⟨by simp [c₁, RAMData.set], hRg1 _ (sysReg_ne (by decide))⟩
    by_cases hOver : P.nAns_A < c.data.regs regOutLen
    · let c₂ := RAMCfg.mk P.fallbackPC c₁.data (c₁.time + 1) c₁.queries c₁.touched
      have hs1 : ramExec (spec := W) P.w P.prog maxTime c₁ = ramExec (spec := W) P.w P.prog maxTime c₂ :=
        exec_branch_lt_true c₁ hp1 (by rw [hCmp.1, hCmp.2]; exact hOver) (by dsimp [c₁]; pm_omega)
      obtain ⟨c_pk, dAns, hsFb, hpcFb, hShortD, hOLenD, hEncD, hOP1D, hOP2D, hMemD, hqD, hTcD, htD, hRgD⟩ :=
        hFbSpec.exec (W := W) (maxTime := maxTime) P.fallbackPC (show ProgAt P.prog P.fallbackPC _ from hQPFb0)
          gq c₂ rfl ((hRg1 _ (sysReg_ne (by decide))).trans hZ) ((hRg1 _ (sysReg_ne (by decide))).trans hO)
          ((hRg1 _ (sysReg_ne (by decide))).trans hW) ((hRg1 _ (sysReg_ne (by decide))).trans hStg)
          (by rw [show c₂.data.regs regALen = c.data.regs regALen from hRg1 _ (sysReg_ne (by decide))]; exact hStageUnp)
          (by pm_omega) (by dsimp [c₂, c₁]; pm_omega)
      refine ⟨dAns, c_pk, hShortD, fun hLe => absurd hLe (by pm_omega), hs1.trans hsFb,
        by dsimp [packBasePC]; exact hpcFb, hqD, by dsimp [c₂, c₁] at htD; pm_omega, hOLenD, by pm_omega,
        hOP2D, hEncD, ?_, hMemD, fun x hx => ?_, fun rg hrg => by
          rw [hRgD rg hrg]; simp only [List.mem_cons, not_or] at hrg; exact hRg1 rg hrg.2.2.1⟩
      · rw [(hRgD regALen (by tl1_nmem)).trans (hRg1 _ (sysReg_ne (by decide))), ← hStageUnp]
        exact unpackWords_congr P.w P.stageBase (c.data.regs regALen) fun j hj =>
          hMemD _ (Or.inl (by
            have : wordsFor P.w (c.data.regs regALen) ≤ max 1 (wordsFor P.w P.n) := by
              rw [hALen]; exact le_trans (wordsFor_mono P.w hQLenLe) (Nat.le_max_right _ _)
            pm_omega))
      · have hx' := hTcD hx; dsimp [c₂, c₁] at hx'; simp only [Finset.mem_union, Finset.mem_Ico] at hx'
        dsimp [totalAddrBound]; rcases hx' with (hx0 | hxS) | hxD
        · exact hAb.touched_lt x hx0
        · have : 1 ≤ max 1 (wordsFor P.w P.n) := Nat.le_max_left _ _; pm_omega
        · pm_omega
    · let c₂ := RAMCfg.mk (P.handleExitPC + 2) c₁.data (c₁.time + 1) c₁.queries c₁.touched
      let c_pk := RAMCfg.mk P.packBasePC c₂.data (c₂.time + 1) c₂.queries c₂.touched
      have hs1 : ramExec (spec := W) P.w P.prog maxTime c₁ = ramExec (spec := W) P.w P.prog maxTime c₂ :=
        exec_branch_lt_false c₁ hp1 (by rw [hCmp.1, hCmp.2]; pm_omega) (by dsimp [c₁]; pm_omega)
      have hs2 : ramExec (spec := W) P.w P.prog maxTime c₂ = ramExec (spec := W) P.w P.prog maxTime c_pk :=
        exec_jump c₂ (by simpa using hQPHdr 2 (by simp)) (by dsimp [c₂, c₁]; pm_omega)
      have hOPPk := hRg1 regOutPtr (sysReg_ne (by decide))
      have hOLPk := hRg1 regOutLen (sysReg_ne (by decide))
      have hALPk := hRg1 regALen (sysReg_ne (by decide))
      refine ⟨decR gq out_R, c_pk,
        by change (BitCodec.encode (⟨gq, decR gq out_R⟩ : Σ q', G.Range q')).length ≤
            (BitCodec.encode gq).length + P.nAns_A; rw [← hEncPair, List.length_append]; pm_omega,
        fun _ => rfl, hs1.trans hs2, rfl, rfl, by dsimp [c_pk, c₂, c₁]; pm_omega,
        by change c₁.data.regs regOutLen ≤ _; rw [hOLPk]; pm_omega,
        by change _ ≤ c₁.data.regs regOutPtr; rw [hOPPk]; exact hOB1,
        by change c₁.data.regs regOutPtr + wordsFor P.w (c₁.data.regs regOutLen) ≤ _
           rw [hOPPk, hOLPk]; pm_omega,
        by change BitCodec.encode gq ++ unpackWords P.w c.data.mem (c₁.data.regs regOutPtr) (c₁.data.regs regOutLen) = _
           rw [hOPPk, hOLPk, hOutUnp]; exact hEncPair,
        by change unpackWords P.w c.data.mem P.stageBase (c₁.data.regs regALen) = _; rw [hALPk]; exact hStageUnp,
        fun _ _ => rfl, hAb.touched_lt, fun rg hrg => by
          simp only [List.mem_cons, not_or] at hrg; exact hRg1 rg hrg.2.2.1⟩
  obtain ⟨ans_eff, c_pk, hShortEff, hAnsEq, hsMerge, hpcPk, hqPk, htPk, hOLPkLe, hOP1Pk, hOP2Pk,
    hEncPk, hStgUnpPk, hMemPk, hTcPk, hRgPk⟩ := hMerged
  let bits := BitCodec.encode (⟨gq, ans_eff⟩ : Σ q', G.Range q')
  let ws := packBits P.w bits
  obtain ⟨hFitBits, hFitOutA, hOutRangeA⟩ := hPostA ans_eff hShortEff
  have hStgPk := (hRgPk regStage (by tl1_nmem)).trans hStg
  have hALenPk := (hRgPk regALen (by tl1_nmem)).trans hALen
  have hAOutPk := (hRgPk regAOut (by tl1_nmem)).trans hAOut
  have hTotLenEq : c_pk.data.regs regALen + c_pk.data.regs regOutLen = bits.length := by
    have hL := congrArg List.length hEncPk
    rw [List.length_append, unpackWords_length (by pm_omega), ← hALenPk] at hL; exact hL
  have hWsLen : ws.length = wordsFor P.w (c_pk.data.regs regALen + c_pk.data.regs regOutLen) := by
    dsimp [ws]; rw [packBits_length (by pm_omega), hTotLenEq]
  have hOutDisj : c_A.data.regs outR + ws.length ≤ P.addrBound ∨ ws.length = 0 := disj_of_ico_lt hOutRangeA
  have hWFQLeTot : wordsFor P.w (c_pk.data.regs regALen) ≤ ws.length := by
    rw [hWsLen]; exact wordsFor_mono P.w (Nat.le_add_right _ _)
  have hWFQMax : wordsFor P.w (c_pk.data.regs regALen) ≤ max 1 (wordsFor P.w P.n) := by
    rw [hALenPk]; exact le_trans (wordsFor_mono P.w hQLenLe) (Nat.le_max_right _ _)
  obtain ⟨c_pd, hsPack, hpcPd, hSrcBPd, hMemPd, hqPd, hTcPd, htPd, hRgPd⟩ :=
    concatPackToACode_exec (spec := W) (w := P.w) (maxTime := maxTime) (basePC := P.packBasePC)
      (by pm_omega) hQPPack c_pk hpcPk ((hRgPk regZero (by tl1_nmem)).trans hZ)
      ((hRgPk regOne (by tl1_nmem)).trans hO) ((hRgPk regW (by tl1_nmem)).trans hW)
      (by rw [hStgPk, hAOutPk]; rcases hOutDisj with h | h
          · right; pm_omega
          · rw [show wordsFor P.w (c_pk.data.regs regALen) = 0 by pm_omega]
            by_cases hle : P.stageBase ≤ c_A.data.regs outR <;> [left; right] <;> pm_omega)
      (by rw [hAOutPk, ← hWsLen]; rcases hOutDisj with h | h
          · right; pm_omega
          · have h0 : wordsFor P.w (c_pk.data.regs regOutLen) = 0 :=
              Nat.eq_zero_of_le_zero (by have := wordsFor_mono P.w (Nat.le_add_left (c_pk.data.regs regOutLen) (c_pk.data.regs regALen)); pm_omega)
            rw [h, h0]; by_cases hle : c_pk.data.regs regOutPtr ≤ c_A.data.regs outR <;> [left; right] <;> pm_omega)
      (by rw [hALenPk]; unfold Fits; pm_omega) (by rw [hStgPk]; unfold Fits; pm_omega)
      (by unfold Fits; pm_omega) (by unfold Fits; pm_omega)
      (by rw [hTotLenEq]; exact hFitBits) (by rw [hAOutPk, ← hWsLen]; exact hFitOutA)
      (by rw [hALenPk]; pm_omega)
  have hConcatEq : unpackWords P.w c_pk.data.mem (c_pk.data.regs regStage) (c_pk.data.regs regALen) ++
      unpackWords P.w c_pk.data.mem (c_pk.data.regs regOutPtr) (c_pk.data.regs regOutLen) = bits := by
    rw [hStgPk, hStgUnpPk, hEncPk]
  let c_disp := RAMCfg.mk (advDispBasePC P.advBasePC P.p_A) c_pd.data (c_pd.time + 1) c_pd.queries c_pd.touched
  have hsJmpDisp : ramExec (spec := W) P.w P.prog maxTime c_pd = ramExec (spec := W) P.w P.prog maxTime c_disp :=
    exec_jump c_pd (by rw [show c_pd.pc = P.packDonePC from hpcPd]; exact hpJmpDisp) (by rw [hALenPk] at htPd; pm_omega)
  dsimp only [advSeg, compileAdvUnit] at hAdvP
  obtain ⟨_, hAdvTree0⟩ := ProgAt.split_append hAdvP
  simp only [List.length_append, compileAdvBodyAux_length, compileQueryStubsAux_length, compileHaltStubs_length] at hAdvTree0
  let leaves := advDispLeaves (embA1 (r_R := r_R)) P.advBasePC (advQuerySitesAux 0 P.p_A)
  let fuelT := advDispFuel (advQuerySitesAux 0 P.p_A).length
  have hAdvTree : ProgAt P.prog (advDispBasePC P.advBasePC P.p_A)
      (binTreeAux regRetIdx regTmp1 regSrcB fuelT 0 (advDispBasePC P.advBasePC P.p_A) leaves) := by
    rwa [show P.advBasePC + (((P.p_A.length + 1) + 5 * (advQuerySitesAux 0 P.p_A).length) +
      3 * (advHaltSitesAux 0 P.p_A).length) = advDispBasePC P.advBasePC P.p_A by
        dsimp [advDispBasePC]; pm_omega] at hAdvTree0
  have hLeavesLen : leaves.length = (advQuerySitesAux 0 P.p_A).length := by simp [leaves, advDispLeaves]
  have hFuelLeW : fuelT ≤ P.w :=
    advDispFuel_le_of_lt_pow (by pm_omega) (lt_of_le_of_lt (advQuerySitesAux_length_le 0 P.p_A) hpAFit)
  obtain ⟨c_L', hsTree, hpcL', hMemL', hqL', hTcL', htL', hLeafReg, hRgTree⟩ :=
    binTreeAux_exec (spec := W) (w := P.w) (maxTime := maxTime)
      regRetIdx regTmp1 regSrcB (sysReg_ne (by decide)) (sysReg_ne (by decide))
      fuelT 0 (advDispBasePC P.advBasePC P.p_A) leaves k (hLeavesLen ▸ hk)
      (by rw [hLeavesLen]; exact le_two_pow_advDispFuel _)
      (by rw [Nat.zero_add, hLeavesLen]; unfold Fits; have := advQuerySitesAux_length_le 0 P.p_A; pm_omega)
      hAdvTree c_disp rfl
      (by dsimp [c_disp]; rw [Nat.zero_add, hRgPd regRetIdx (by tl1_nmem), (hRgPk regRetIdx (by tl1_nmem)).trans hRet])
      (by dsimp [c_disp]; rw [hALenPk] at htPd; pm_omega)
  have hLeafEq : leaves[k]'(hLeavesLen ▸ hk) = (embA1 outLen, P.advBasePC + c_A.pc + 1) := by
    simp only [leaves, advDispLeaves, List.getElem_map]; rw [hSite]
  have hPresFull : ∀ rg, rg ≠ embA1 outLen →
      rg ∉ ([regOutPtr, regOutLen, regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List _) →
      c_L'.data.regs rg = c.data.regs rg := fun rg hneOut hnot => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
    rw [hRgTree rg hnot.2.2.2.2.1 (by rw [hLeafEq]; exact hneOut)]
    dsimp [c_disp]
    rw [hRgPd rg (by simp [hnot.2.2.1, hnot.2.2.2.1, hnot.2.2.2.2.1, hnot.2.2.2.2.2.1, hnot.2.2.2.2.2.2])]
    exact hRgPk rg (by simp [hnot.1, hnot.2.1, hnot.2.2.2.2.1, hnot.2.2.2.2.2.1, hnot.2.2.2.2.2.2, hnot.2.2.2.1])
  have hCapEq : ∀ j : Fin 4, c_L'.data.regs (capReg j) = c.data.regs (capReg j) := fun j =>
    hPresFull (capReg j) (by fast_ram_ne [embA1]) (by tl1_nmem)
  have hMemFinal : c_L'.data.mem = writeWords c_pk.data.mem (c_A.data.regs outR) ws := by
    rw [hMemL']; dsimp [c_disp]; rw [hMemPd, hAOutPk, hConcatEq]
  have hMemOut : ∀ addr, P.addrBound ≤ addr → c_L'.data.mem addr = c_pk.data.mem addr := fun addr hge => by
    rw [hMemFinal]; rcases hOutDisj with h | h
    · exact writeWords_out _ _ _ _ (Or.inr (by pm_omega))
    · rw [List.eq_nil_of_length_eq_zero h, writeWords_nil]
  refine ⟨ans_eff, c_L', hShortEff, hAnsEq,
    hs0.trans (hsMerge.trans (hsPack.trans (hsJmpDisp.trans hsTree))), ?_,
    by rw [hqL']; dsimp [c_disp]; rw [hqPd, hqPk], activeCapSum_congr fun j _ => hCapEq j, hCapEq,
    by dsimp [c_disp] at htL'; rw [hALenPk] at htPd; pm_omega⟩
  dsimp only
  refine ⟨by rw [hpcL', hLeafEq, Nat.add_assoc],
    (hPresFull regZero (sysReg_ne_embA1 0 (by decide) outLen) (by tl1_nmem)).trans hZ,
    (hPresFull regOne (sysReg_ne_embA1 1 (by decide) outLen) (by tl1_nmem)).trans hO,
    (hPresFull regW (sysReg_ne_embA1 2 (by decide) outLen) (by tl1_nmem)).trans hW,
    (hPresFull regBank (sysReg_ne_embA1 3 (by decide) outLen) (by tl1_nmem)).trans hBank,
    (hPresFull regBankSz (sysReg_ne_embA1 4 (by decide) outLen) (by tl1_nmem)).trans hBSz,
    (hPresFull regStage (sysReg_ne_embA1 5 (by decide) outLen) (by tl1_nmem)).trans hStg,
    ⟨(hPresFull regAbortPtr (embA1_ne_regAbortPtr outLen).symm (by tl1_nmem)).trans hAb.abortPtr_ok,
     (hPresFull regAbortLen (sysReg_ne_embA1 21 (by decide) outLen) (by tl1_nmem)).trans hAb.abortLen_ok,
     (hMemOut P.abortOutBase (by pm_omega)).trans ((hMemPk P.abortOutBase (Or.inr (by pm_omega))).trans hAb.abortMem_ok),
     fun x hx => by
       rw [hTcL'] at hx; dsimp [c_disp] at hx; have hxPd := hTcPd hx
       rw [hStgPk, hAOutPk, ← hWsLen] at hxPd; simp only [Finset.mem_union, Finset.mem_Ico] at hxPd
       rcases hxPd with ((hxPk | hxS) | hxO) | hxA
       · exact hTcPk x hxPk
       · dsimp [totalAddrBound]; pm_omega
       · dsimp [totalAddrBound]; pm_omega
       · have := hOutRangeA x (Finset.mem_Ico.2 hxA); dsimp [totalAddrBound]; pm_omega⟩,
    fun j => by rw [hCapEq j]; exact hCaps j,
    fun j => by
      dsimp only
      by_cases hj : j = outLen
      · subst hj; rw [show embA1 (r_R := r_R) j = (leaves[k]'(hLeavesLen ▸ hk)).1 by rw [hLeafEq],
          hLeafReg, show c_disp.data.regs regSrcB = bits.length by dsimp [c_disp]; rw [hSrcBPd, hConcatEq]]
        simp [bits]
      · rw [hPresFull (embA1 j) (fun h => hj (embA1_injective h)) (by tl1_nmem), hRegsA j, Function.update_of_ne hj],
    fun a ha => by
      dsimp only; rw [hMemFinal]; dsimp only [ws, bits]; unfold writeWords
      by_cases hIn : c_A.data.regs outR ≤ a ∧
          a < c_A.data.regs outR + (packBits P.w (BitCodec.encode (⟨gq, ans_eff⟩ : Σ q', G.Range q'))).length
      · simp only [hIn, and_self, ↓reduceIte]
      · simp only [hIn, ↓reduceIte]; rw [hMemPk a (Or.inl (by pm_omega)), hMemA a ha],
    fun i => (hPresFull (fR i) (fR_ne_embA1 i outLen) (by tl1_nmem)).trans (hRegsR i),
    fun u hu => (hMemOut (P.bankBase + u) (by pm_omega)).trans
      ((hMemPk (P.bankBase + u) (Or.inl (by pm_omega))).trans (hMemR u hu))⟩

/-- Execute `boolLoadAtBankCode` (`[hHandlerPC, finBasePC)`) in `≤ 5` steps. -/
theorem hHandler_exec {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {Out : Type} [BitCodec Out] {dOut : Out} {maxTime : ℕ}
    (hLay : P.LayoutOK dOut) (hFb : (P.fallbackCode P.fallbackPC).length = P.fallbackLen)
    (snap_R : RAMSnapshot r_R) (hFitsSnap : RAMDataFits P.w snap_R.data)
    (c : RAMCfg (linkRegs r_R (r_A + 1))) (b : Bool) (rem : List Bool) (hpc : c.pc = P.hHandlerPC)
    (hZ : c.data.regs regZero = 0) (hO : c.data.regs regOne = 1)
    (hBank : c.data.regs regBank = P.bankBase) (hBSz : c.data.regs regBankSz = P.bankSize)
    (hCaps : ∀ j : Fin 4, Fits P.w (c.data.regs (capReg j)))
    (hAb : P.AbortReady c)
    (hRegsR : ∀ i : Fin r_R, c.data.regs (fR i) = snap_R.data.regs i)
    (hMemR : ∀ u < P.bankSize, c.data.mem (P.bankBase + u) = snap_R.data.mem u)
    (hAPtrLt : c.data.regs regAPtr < P.addrBound)
    (hUnpB : unpackWords P.w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) = b :: rem)
    (hTime : c.time + 5 ≤ maxTime) :
    ∃ (c' : RAMCfg (linkRegs r_R (r_A + 1))) (c_R₀ : RAMCfg r_R),
      ramLoad P.w snap_R (BitCodec.encode b) = some c_R₀ ∧ RAMDataFits P.w c_R₀.data ∧
      ramExec (spec := W) P.w P.prog maxTime c = ramExec (spec := W) P.w P.prog maxTime c' ∧
      c'.pc = P.finBasePC ∧ c_R₀.pc = 0 ∧ c_R₀.time = 0 ∧ c_R₀.queries = 0 ∧
      PhaseRel P.w P.bankBase P.bankSize c_R₀ c' ∧ P.AbortReady c' ∧
      c'.queries = c.queries ∧ activeCapSum P.mode c' = activeCapSum P.mode c ∧
      (∀ j : Fin 4, c'.data.regs (capReg j) = c.data.regs (capReg j)) ∧
      c'.time ≤ c.time + 5 := by
  have hw := hLay.w_ge; have hB2 := hLay.bank_ge_two; have hAB := hLay.addr_le_bank
  have hBS := hLay.bank_le_stage; have hSD := hLay.stage_le_dflt; have hDA := hLay.dflt_le_abort
  have hTot := hLay.total_lt_pow; dsimp [totalAddrBound] at hTot
  obtain ⟨_, _, _, _, _, _, hBool, _⟩ := P.prog_segments hFb
  obtain ⟨c', hs, hpc', hmem', hq', htc', ht', hrg'⟩ :=
    boolLoadAtBankCode_exec (spec := W) (w := P.w) (maxTime := maxTime)
      P.hHandlerPC P.bankBase P.addrBound (by pm_omega) (by unfold Fits; pm_omega)
      hBool c b rem hpc hO hBank hAPtrLt hUnpB hTime
  have hEncB : BitCodec.encode b = [b] := rfl
  have hPkLen : (packBits P.w (BitCodec.encode b)).length = 1 := by
    rw [hEncB, packBits_length (by pm_omega)]; exact wordsFor_one_of_le (by pm_omega) le_rfl (by simp; pm_omega)
  let c_R₀ : RAMCfg r_R :=
    ⟨0, ⟨snap_R.data.regs, writeWords snap_R.data.mem 0 ((BitCodec.encode b).length :: packBits P.w (BitCodec.encode b))⟩,
      0, 0, snap_R.touched ∪ Finset.range ((packBits P.w (BitCodec.encode b)).length + 1)⟩
  have hLoadR : ramLoad P.w snap_R (BitCodec.encode b) = some c_R₀ := by
    have hF1 : Fits P.w 1 := Nat.one_lt_two_pow (by pm_omega)
    have hF2 : Fits P.w ((packBits P.w [b]).length + 1) := by
      rw [show (packBits P.w [b]).length = 1 from hPkLen]; unfold Fits; pm_omega
    simp [ramLoad, hEncB, hF1, hF2, c_R₀]
  have hCapEq : ∀ j : Fin 4, c'.data.regs (capReg j) = c.data.regs (capReg j) := fun j =>
    hrg' (capReg j) (by fast_ram_ne) (by fast_ram_ne)
  refine ⟨c', c_R₀, hLoadR, ramDataFits_ramLoad hFitsSnap hLoadR, hs, by dsimp [finBasePC]; exact hpc',
    rfl, rfl, rfl,
    ⟨(hrg' regZero (by fast_ram_ne) (by fast_ram_ne)).trans hZ, (hrg' regOne (by fast_ram_ne) (by fast_ram_ne)).trans hO,
     (hrg' regBank (by fast_ram_ne) (by fast_ram_ne)).trans hBank, (hrg' regBankSz (by fast_ram_ne) (by fast_ram_ne)).trans hBSz,
     fun j => by rw [hCapEq j]; exact hCaps j,
     fun i => (hrg' (fR i) (by fast_ram_ne) (by fast_ram_ne)).trans (hRegsR i),
     fun u hu => hmem' ▸ writeWords_shift_bank c.data.mem snap_R.data.mem _ hMemR u hu⟩,
    ⟨(hrg' regAbortPtr (by fast_ram_ne [regAbortPtr]) (by fast_ram_ne [regAbortPtr])).trans hAb.abortPtr_ok,
     (hrg' regAbortLen (by fast_ram_ne [regAbortLen]) (by fast_ram_ne [regAbortLen])).trans hAb.abortLen_ok,
     by rw [hmem', writeWords_out _ P.bankBase _ P.abortOutBase (Or.inr (by simp [hPkLen]; pm_omega))]; exact hAb.abortMem_ok,
     fun x hx => by
       have hx' := htc' hx; simp only [Finset.mem_union, Finset.mem_Ico] at hx'; dsimp [totalAddrBound]
       rcases hx' with (hx0 | hxA) | hxB <;> [exact hAb.touched_lt x hx0; pm_omega; pm_omega]⟩,
    hq', activeCapSum_congr fun j _ => hCapEq j, hCapEq, ht'⟩

/-- Per-query step overhead of `qStub + qPreSeg + relocProg_exit + qPostSeg + binTreeAux`. -/
@[expose] def perQueryLinkSteps {r_R r_A : ℕ} (P : Link1Params r_R r_A) : ℕ :=
  63 * P.n + 21 * P.nAns_A + 2 * P.w + 91

end Execution

private theorem presAbort {r_R r_A : ℕ} (P : Link1Params r_R r_A) {Out : Type} [BitCodec Out] {dOut : Out} (hLay : P.LayoutOK dOut)
    {c₁ c₂ : RAMCfg (linkRegs r_R (r_A + 1))} (h1 : P.AbortReady c₁)
    (hTc : c₂.touched ⊆ c₁.touched ∪ Finset.Ico P.bankBase (P.bankBase + P.bankSize))
    (hM : ∀ addr, (addr < P.bankBase ∨ P.bankBase + P.bankSize ≤ addr) → c₂.data.mem addr = c₁.data.mem addr)
    (hP : ∀ rg, IsRelocPreservedReg P.mode rg → c₂.data.regs rg = c₁.data.regs rg) :
    P.AbortReady c₂ := by
  have := hLay.bank_le_stage; have := hLay.stage_le_dflt; have := hLay.dflt_le_abort
  refine ⟨(hP regAbortPtr (isRelocPreservedReg_regAbortPtr P.mode)).trans h1.abortPtr_ok,
    (hP regAbortLen (isRelocPreservedReg_regAbortLen P.mode)).trans h1.abortLen_ok,
    (hM P.abortOutBase (Or.inr (by pm_omega))).trans h1.abortMem_ok, fun a ha => ?_⟩
  rcases Finset.mem_union.1 (hTc ha) with ha1 | ha2
  · exact h1.touched_lt a ha1
  · rw [Finset.mem_Ico] at ha2; dsimp [totalAddrBound]; pm_omega

private theorem advLinkRel_of_init {r_R r_A : ℕ} (P : Link1Params r_R r_A) {Out : Type} [BitCodec Out] {dOut : Out} (hLay : P.LayoutOK dOut)
    {c_R : RAMCfg r_R} {c_A₀ : RAMCfg r_A} {c_init c_ex0 : RAMCfg (linkRegs r_R (r_A + 1))}
    (hpcA₀ : c_A₀.pc = 0) (hRel1 : PhaseRel P.w P.bankBase P.bankSize c_R c_ex0)
    (hAb₀ : P.AbortReady c_init) (hW₀ : c_init.data.regs regW = P.w)
    (hStg₀ : c_init.data.regs regStage = P.stageBase)
    (hRegsA₀ : ∀ j : Fin r_A, c_init.data.regs (embA1 j) = c_A₀.data.regs j)
    (hMemA₀ : ∀ a < P.addrBound, c_init.data.mem a = c_A₀.data.mem a)
    (hTcEx0 : c_ex0.touched ⊆ c_init.touched ∪ Finset.Ico P.bankBase (P.bankBase + P.bankSize))
    (hMEx0 : ∀ addr, (addr < P.bankBase ∨ P.bankBase + P.bankSize ≤ addr) → c_ex0.data.mem addr = c_init.data.mem addr)
    (hPEx0 : ∀ rg, IsRelocPreservedReg P.mode rg → c_ex0.data.regs rg = c_init.data.regs rg) :
    P.AdvLinkRel ⟨c_R.data, c_R.touched⟩ c_A₀
      (RAMCfg.mk P.advBasePC c_ex0.data (c_ex0.time + 1) c_ex0.queries c_ex0.touched) := by
  have := hLay.addr_le_bank
  exact ⟨by simp [hpcA₀], hRel1.zero_ok, hRel1.one_ok, (hPEx0 regW (by tl1_reloc_sys)).trans hW₀,
    hRel1.bank_ok, hRel1.banksz_ok, (hPEx0 regStage (by tl1_reloc_sys)).trans hStg₀,
    P.presAbort hLay hAb₀ hTcEx0 hMEx0 hPEx0, hRel1.caps_fit,
    fun j => (hPEx0 (embA1 j) (isRelocPreservedReg_embA1 P.mode j)).trans (hRegsA₀ j),
    fun a ha => (hMEx0 a (Or.inl (by pm_omega))).trans (hMemA₀ a ha), hRel1.regs_eq, hRel1.mem_eq⟩

private theorem advLinkRel_of_advStep {r_R r_A : ℕ} (P : Link1Params r_R r_A) {Out : Type} [BitCodec Out] {dOut : Out} (hLay : P.LayoutOK dOut)
    {snap_R : RAMSnapshot r_R} {c_A c_A' : RAMCfg r_A} {c_L c_L' : RAMCfg (linkRegs r_R (r_A + 1))}
    (hRelA : P.AdvLinkRel snap_R c_A c_L)
    (hpcL' : c_L'.pc = P.advBasePC + c_A'.pc)
    (hRegsA' : ∀ j : Fin r_A, c_L'.data.regs (embA1 j) = c_A'.data.regs j)
    (hRgOth : ∀ rg, (∀ j : Fin r_A, rg ≠ embA1 j) → c_L'.data.regs rg = c_L.data.regs rg)
    (hMemA' : ∀ a < P.addrBound, c_L'.data.mem a = c_A'.data.mem a)
    (hMemGe : ∀ a, P.addrBound ≤ a → c_L'.data.mem a = c_L.data.mem a)
    (hTcL' : c_L'.touched ⊆ c_L.touched ∪ Finset.Ico 0 P.addrBound) :
    P.AdvLinkRel snap_R c_A' c_L' := by
  have := hLay.addr_le_bank; have := hLay.bank_le_stage; have := hLay.stage_le_dflt; have := hLay.dflt_le_abort
  exact ⟨hpcL',
    (hRgOth regZero fun _ => by fast_ram_ne [embA1]).trans hRelA.zero_ok,
    (hRgOth regOne fun _ => by fast_ram_ne [embA1]).trans hRelA.one_ok,
    (hRgOth regW fun _ => by fast_ram_ne [embA1]).trans hRelA.w_ok,
    (hRgOth regBank fun _ => by fast_ram_ne [embA1]).trans hRelA.bank_ok,
    (hRgOth regBankSz fun _ => by fast_ram_ne [embA1]).trans hRelA.banksz_ok,
    (hRgOth regStage fun _ => by fast_ram_ne [embA1]).trans hRelA.stage_ok,
    ⟨(hRgOth regAbortPtr fun _ => by fast_ram_ne [regAbortPtr, embA1]).trans hRelA.abort_ready.abortPtr_ok,
     (hRgOth regAbortLen fun _ => by fast_ram_ne [regAbortLen, embA1]).trans hRelA.abort_ready.abortLen_ok,
     (hMemGe P.abortOutBase (by pm_omega)).trans hRelA.abort_ready.abortMem_ok,
     fun a ha => by
       rcases Finset.mem_union.1 (hTcL' ha) with ha1 | ha2
       · exact hRelA.abort_ready.touched_lt a ha1
       · rw [Finset.mem_Ico] at ha2; dsimp [totalAddrBound]; pm_omega⟩,
    fun j => by rw [hRgOth (capReg j) fun _ => by fast_ram_ne [embA1]]; exact hRelA.caps_fit j,
    hRegsA', hMemA',
    fun i => (hRgOth (fR i) fun _ => by fast_ram_ne [embA1]).trans (hRelA.regs_R i),
    fun u hu => (hMemGe (P.bankBase + u) (by pm_omega)).trans (hRelA.mem_R u hu)⟩

private def advNextCA {ιG : Type} {G : OracleSpec ιG} [BitCodec G.Domain]
    [BitCodec (Σ q : G.Domain, G.Range q)] {r_A : ℕ} (w : ℕ) (c_A : RAMCfg r_A)
    (ptr len outR outLen : Fin r_A) (gq : G.Domain) (ans : G.Range gq) : RAMCfg r_A :=
  let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')
  let ws := packBits w bits
  { pc := c_A.pc + 1
    data := ⟨Function.update c_A.data.regs outLen bits.length, writeWords c_A.data.mem (c_A.data.regs outR) ws⟩
    time := c_A.time + 1 + wordsFor w (c_A.data.regs len) + ws.length
    queries := c_A.queries + 1
    touched := c_A.touched ∪ Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)) ∪
      Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length) }

private theorem advRand_qb_step {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A w T_A nAns_A K : ℕ} {p_A : RAMProgram r_A} {kindOf : G.Domain → Fin K} {rem : Fin K → ℕ}
    {c_A : RAMCfg r_A} {s : Fin r_A} {c_A_next : Fin (c_A.data.regs s + 1) → RAMCfg r_A}
    (hExecARandEq : ramExec (spec := G) w p_A T_A c_A =
      liftM ((unifSpec + G).query (.inl (c_A.data.regs s))) >>= fun u => ramExec (spec := G) w p_A T_A (c_A_next u))
    (hQBA : ∀ k : Fin K, IsQueryBoundP (simulateQ (restrictAnsAt (spec := G) (fun _ => nAns_A))
      (ramExec w p_A T_A c_A)) (fun q => liftPred (fun t => decide (kindOf t = k)) q = true) (rem k))
    (v : Fin (c_A.data.regs s + 1)) (k : Fin K) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := G) (fun _ => nAns_A))
      (ramExec w p_A T_A (c_A_next v))) (fun q => liftPred (fun t => decide (kindOf t = k)) q = true) (rem k) := by
  have hk0 := hQBA k
  rw [hExecARandEq, simulateQ_bind, simulateQ_spec_query, restrictAnsAt_inl, isQueryBoundP_query_bind_iff] at hk0
  have h2 := hk0.2 v; simp only [liftPred, Bool.false_eq_true, ↓reduceIte] at h2; exact h2

private theorem advQuery_qb_step {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A w T_A nAns_A K : ℕ} {p_A : RAMProgram r_A} {kindOf : G.Domain → Fin K} {rem : Fin K → ℕ}
    {c_A : RAMCfg r_A} {ptr len outR outLen : Fin r_A} {gq : G.Domain} {remBits : List Bool}
    (hpA : p_A[c_A.pc]? = some (.query ptr len outR outLen))
    (hPreT : c_A.time + (1 + wordsFor w (c_A.data.regs len)) ≤ T_A)
    (hFitPtrA : Fits w (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)))
    (hDecQ : BitCodec.decode (α := G.Domain) (unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)) = some (gq, remBits))
    (hPostFits : ∀ ans : G.Range gq, ShortAnsAt G (fun _ => nAns_A) gq ans →
      let b := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q'); let wL := packBits w b
      Fits w b.length ∧ Fits w (c_A.data.regs outR + wL.length) ∧ c_A.time + 1 + wordsFor w (c_A.data.regs len) + wL.length ≤ T_A)
    (hQBA : ∀ k : Fin K, IsQueryBoundP (simulateQ (restrictAnsAt (spec := G) (fun _ => nAns_A))
      (ramExec w p_A T_A c_A)) (fun q => liftPred (fun t => decide (kindOf t = k)) q = true) (rem k)) :
    0 < rem (kindOf gq) ∧
    ∀ (ans : G.Range gq), ShortAnsAt G (fun _ => nAns_A) gq ans → ∀ k : Fin K,
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := G) (fun _ => nAns_A))
        (ramExec w p_A T_A (advNextCA w c_A ptr len outR outLen gq ans)))
        (fun q => liftPred (fun t => decide (kindOf t = k)) q = true)
        (Function.update rem (kindOf gq) (rem (kindOf gq) - 1) k) := by
  have hSimQ := simulateQ_ramExec_query_local w T_A c_A hpA hPreT hFitPtrA hDecQ (fun ans => hPostFits ans.1 ans.2)
  refine ⟨by
    have hk0 := hQBA (kindOf gq); rw [hSimQ] at hk0
    rcases ((isQueryBoundP_query_bind_iff _ _ _ _).1 hk0).1 with hNot | hGt
    · simp [liftPred] at hNot
    · exact hGt, fun ans hSh k => ?_⟩
  have hk := hQBA k; rw [hSimQ] at hk
  have hSubA := ((isQueryBoundP_query_bind_iff _ _ _ _).1 hk).2 ⟨ans, hSh⟩
  have hEqRem : (if liftPred (fun t => decide (kindOf t = k)) (.inr gq) = true then rem k - 1 else rem k) =
      Function.update rem (kindOf gq) (rem (kindOf gq) - 1) k := by
    by_cases hkk : k = kindOf gq
    · subst hkk; simp [liftPred]
    · simp [liftPred, Function.update_of_ne hkk, Ne.symm hkk]
  rwa [hEqRem] at hSubA

section LoopPrep

variable {r_A : ℕ} {R : OracleRAMTransducer} {P : Link1Params R.r r_A}
  {ιG ιW ιT : Type} {G : OracleSpec ιG} {W : OracleSpec ιW} {T : OracleSpec ιT}
  {In Out : Type} [BitCodec In] [BitCodec Out]
  [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
  [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
  {ansW_halt : W.Domain → ℕ} {dOut : Out}
  {ws : TransducerWireSpec G W T In Unit Bool Out}
  {T_A Q_A T_L K : ℕ} {kindOf : G.Domain → Fin K} {stepMax qKind : Fin K → ℕ} {qFin : ℕ}
  {Inv_loop : ℕ → (Fin K → ℕ) → RAMSnapshot R.r → Prop}

omit [BitCodec Out] [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)] in
private theorem np_init_of_phase
    (hNE_W : ShortAnsNonemptyAt W ansW_halt) (hWireIn : ws.cIn.encode = BitCodec.encode)
    {x : In} {counts : Fin K → ℕ} {qInit : ℕ} {c_R₀ : RAMCfg R.r}
    (hLoadR : ramLoad P.w (RAMSnapshot.empty R.r) (BitCodec.encode x) = some c_R₀)
    (hInitH : ∀ o ∈ supportAnsAt (spec := W) ansW_halt
        (ramRunPhase (spec := W) P.w RAMMacros.none R.initP R.tInit (RAMSnapshot.empty R.r) (ws.cIn.encode x)),
      ∃ out c, o = some (out, c) ∧ c.time ≤ R.tInit ∧ c.queries ≤ qInit ∧
        (∀ a ∈ c.touched, a < P.bankSize) ∧ Inv_loop Q_A counts ⟨c.data, c.touched⟩) :
    NativePhaseReloc.ramRunHaltsAt W P.w R.initP R.tInit qInit P.bankSize ansW_halt
      (fun s => ∀ a ∈ s, a < P.bankSize)
      (fun _ σ => (∀ a ∈ σ.touched, a < P.bankSize) ∧ Inv_loop Q_A counts σ) R.tInit c_R₀ :=
  np_ramRunHaltsAt_of_phaseSupport hNE_W hLoadR (fun _ _ hp => hp.1) fun o' ho' => by
    rw [← hWireIn] at ho'; obtain ⟨out, c, rfl, ht, hq, hlt, hInv⟩ := hInitH o' ho'; exact ⟨out, c, rfl, ht, hq, hlt, hInv⟩

omit [BitCodec In] in
private theorem adv_query_step_prep
    (hLay : P.LayoutOK dOut) (hLawG : LawfulBitCodec G.Domain) (hNE_W : ShortAnsNonemptyAt W ansW_halt)
    (hFbSpec : FallbackSpec G P.w P.nAns_A P.stageBase P.dfltBase P.dfltWords P.fallbackLen P.fallbackSteps P.fallbackCode)
    (hGameEnc : ws.game.encQ = BitCodec.encode)
    (hStepFuel : ∀ gq : G.Domain, (BitCodec.encode gq).length ≤ P.n →
      stepFuel P.w R.tStep R.tStepK ws.game gq ≤ stepMax (kindOf gq))
    (hStepH : ∀ (qRem' : ℕ) (rem : Fin K → ℕ) (snap : RAMSnapshot R.r) (gq : G.Domain),
      Inv_loop (qRem' + 1) rem snap → 0 < rem (kindOf gq) → (BitCodec.encode gq).length ≤ P.n →
      ∀ o ∈ supportAnsAt (spec := W) ansW_halt
          (ramRunPhase (spec := W) P.w RAMMacros.none R.handleP
            (stepFuel P.w R.tStep R.tStepK ws.game gq) snap (ws.game.encQ gq)),
        ∃ out c, o = some (out, c) ∧ c.time ≤ stepFuel P.w R.tStep R.tStepK ws.game gq ∧
          c.queries ≤ qKind (kindOf gq) ∧ (∀ a ∈ c.touched, a < P.bankSize) ∧
          BitCodec.encode gq ++ out = BitCodec.encode (⟨gq, ws.game.decR gq out⟩ : Σ q', G.Range q') ∧
          Inv_loop qRem' (Function.update rem (kindOf gq) (rem (kindOf gq) - 1)) ⟨c.data, c.touched⟩)
    {fuel_A' : ℕ} {c_A : RAMCfg r_A} {c_L : RAMCfg (linkRegs R.r (r_A + 1))}
    {snap_R : RAMSnapshot R.r} {rem : Fin K → ℕ}
    {ptr len outR outLen : Fin r_A} {kSite : ℕ} {gq : G.Domain} {remBits : List Bool}
    (hCA : ramCanonQueriesAt G P.w P.n P.p_A T_A (fun _ => P.nAns_A) (fuel_A' + 1) c_A)
    (hQBA : ∀ k : Fin K, IsQueryBoundP (simulateQ (restrictAnsAt (spec := G) (fun _ => P.nAns_A))
      (ramExec P.w P.p_A T_A c_A)) (fun q => liftPred (fun t => decide (kindOf t = k)) q = true) (rem k))
    (hFitsS : RAMDataFits P.w snap_R.data) (hInvS : Inv_loop (Q_A - c_A.queries) rem snap_R)
    (hRelA : P.AdvLinkRel snap_R c_A c_L)
    (hTimeA : c_L.time + (T_A - c_A.time) + (Q_A - c_A.queries) * P.perQueryLinkSteps +
      2 * (∑ k : Fin K, rem k * stepMax k) + 16 * (∑ k : Fin K, rem k * qKind k) +
      9 + (2 * R.tFin + 16 * qFin + 3) + (18 + P.bankSize) ≤ T_L)
    (hpA : P.p_A[c_A.pc]? = some (.query ptr len outR outLen))
    (hkSite : kSite < (advQuerySitesAux 0 P.p_A).length)
    (hSiteEq : (advQuerySitesAux 0 P.p_A)[kSite] = (c_A.pc, ptr, len, outR, outLen))
    (hqALt : c_A.queries < Q_A)
    (htPreQ : c_A.time + 1 + wordsFor P.w (c_A.data.regs len) ≤ T_A)
    (hFitPtrA : Fits P.w (c_A.data.regs ptr + wordsFor P.w (c_A.data.regs len)))
    (hQRangeA : ∀ x ∈ Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor P.w (c_A.data.regs len)), x < P.addrBound)
    (hUnpEq : unpackWords P.w c_L.data.mem (c_A.data.regs ptr) (c_A.data.regs len) =
      unpackWords P.w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len))
    (hDecQ : BitCodec.decode (α := G.Domain) (unpackWords P.w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)) = some (gq, remBits))
    (hPostQA : ∀ ans : G.Range gq, ShortAnsAt G (fun _ => P.nAns_A) gq ans →
      let b := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q'); let wL := packBits P.w b
      Fits P.w b.length ∧ Fits P.w (c_A.data.regs outR + wL.length) ∧
      c_A.time + 1 + wordsFor P.w (c_A.data.regs len) + wL.length ≤ T_A ∧
      ∀ x ∈ Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + wL.length), x < P.addrBound)
    (hStubL : Fits P.w kSite → c_L.time + 6 ≤ T_L → ∃ c_st : RAMCfg (linkRegs R.r (r_A + 1)),
      ramExec (spec := W) P.w P.prog T_L c_L = ramExec (spec := W) P.w P.prog T_L c_st ∧
      c_st.pc = P.qHandlerPC ∧ c_st.data.mem = c_L.data.mem ∧ c_st.queries = c_L.queries ∧
      c_st.touched = c_L.touched ∧ c_st.time ≤ c_L.time + 6 ∧
      c_st.data.regs regAPtr = c_A.data.regs ptr ∧ c_st.data.regs regALen = c_A.data.regs len ∧
      c_st.data.regs regAOut = c_A.data.regs outR ∧ c_st.data.regs regRetIdx = kSite ∧
      ∀ rg, rg ∉ ([regAPtr, regALen, regAOut, regRetIdx] : List _) → c_st.data.regs rg = c_L.data.regs rg) :
    let k₀ := kindOf gq; let rem' := Function.update rem k₀ (rem k₀ - 1)
    let tStepGq := stepFuel P.w R.tStep R.tStepK ws.game gq
    ∃ (c_h0 : RAMCfg (linkRegs R.r (r_A + 1))) (c_R_h0 : RAMCfg R.r),
      0 < rem k₀ ∧ (BitCodec.encode gq).length ≤ P.n ∧ tStepGq ≤ stepMax k₀ ∧
      Q_A - c_A.queries = (Q_A - (c_A.queries + 1)) + 1 ∧
      (∑ k, rem k * stepMax k = stepMax k₀ + ∑ k, rem' k * stepMax k) ∧
      (∑ k, rem k * qKind k = qKind k₀ + ∑ k, rem' k * qKind k) ∧
      ramLoad P.w snap_R (BitCodec.encode gq) = some c_R_h0 ∧ RAMDataFits P.w c_R_h0.data ∧
      ramExec (spec := W) P.w P.prog T_L c_L = ramExec (spec := W) P.w P.prog T_L c_h0 ∧
      c_h0.pc = P.handleBasePC ∧ c_R_h0.pc = 0 ∧ c_R_h0.time = 0 ∧ c_R_h0.queries = 0 ∧
      PhaseRel P.w P.bankBase P.bankSize c_R_h0 c_h0 ∧ P.AbortReady c_h0 ∧
      c_h0.queries = c_L.queries ∧ activeCapSum P.mode c_h0 = activeCapSum P.mode c_L ∧
      (∀ j : Fin 4, c_h0.data.regs (capReg j) = c_L.data.regs (capReg j)) ∧
      c_h0.time ≤ c_L.time + (42 * P.n + 14) ∧
      NativePhaseReloc.ramRunHaltsAt W P.w R.handleP tStepGq (qKind k₀) P.bankSize ansW_halt
        (fun s => ∀ a ∈ s, a < P.bankSize)
        (fun out σ => (∀ a ∈ σ.touched, a < P.bankSize) ∧
          BitCodec.encode gq ++ out = BitCodec.encode (⟨gq, ws.game.decR gq out⟩ : Σ q', G.Range q') ∧
          Inv_loop (Q_A - (c_A.queries + 1)) rem' σ) tStepGq c_R_h0 ∧
      (∀ ans : G.Range gq, ShortAnsAt G (fun _ => P.nAns_A) gq ans →
        ramCanonQueriesAt G P.w P.n P.p_A T_A (fun _ => P.nAns_A) fuel_A' (advNextCA P.w c_A ptr len outR outLen gq ans) ∧
        ∀ k : Fin K, IsQueryBoundP (simulateQ (restrictAnsAt (spec := G) (fun _ => P.nAns_A))
          (ramExec P.w P.p_A T_A (advNextCA P.w c_A ptr len outR outLen gq ans)))
          (fun q => liftPred (fun t => decide (kindOf t = k)) q = true) (rem' k)) ∧
      (∀ (out_R : List Bool) (c_R_hEnd : RAMCfg R.r) (c_exH : RAMCfg (linkRegs R.r (r_A + 1))),
        BitCodec.encode gq ++ out_R = BitCodec.encode (⟨gq, ws.game.decR gq out_R⟩ : Σ q', G.Range q') →
        c_exH.pc = P.handleExitPC → PhaseRel P.w P.bankBase P.bankSize c_R_hEnd c_exH →
        unpackWords P.w c_exH.data.mem (c_exH.data.regs regOutPtr) (c_exH.data.regs regOutLen) = out_R →
        P.bankBase ≤ c_exH.data.regs regOutPtr →
        c_exH.data.regs regOutPtr + wordsFor P.w (c_exH.data.regs regOutLen) ≤ P.bankBase + P.bankSize →
        c_exH.touched ⊆ c_h0.touched ∪ Finset.Ico P.bankBase (P.bankBase + P.bankSize) →
        (∀ addr, (addr < P.bankBase ∨ P.bankBase + P.bankSize ≤ addr) → c_exH.data.mem addr = c_h0.data.mem addr) →
        (∀ rg, IsRelocPreservedReg P.mode rg → c_exH.data.regs rg = c_h0.data.regs rg) →
        c_exH.time + (21 * (P.n + P.nAns_A) + 2 * P.w + 74) ≤ T_L →
        ∃ (ans_eff : G.Range gq) (c_L' : RAMCfg (linkRegs R.r (r_A + 1))),
          ShortAnsAt G (fun _ => P.nAns_A) gq ans_eff ∧ (out_R.length ≤ P.nAns_A → ans_eff = ws.game.decR gq out_R) ∧
          ramExec (spec := W) P.w P.prog T_L c_exH = ramExec (spec := W) P.w P.prog T_L c_L' ∧
          P.AdvLinkRel ⟨c_R_hEnd.data, c_R_hEnd.touched⟩ (advNextCA P.w c_A ptr len outR outLen gq ans_eff) c_L' ∧
          c_L'.queries = c_exH.queries ∧ activeCapSum P.mode c_L' = activeCapSum P.mode c_exH ∧
          (∀ j : Fin 4, c_L'.data.regs (capReg j) = c_exH.data.regs (capReg j)) ∧
          c_L'.time ≤ c_exH.time + (21 * (P.n + P.nAns_A) + 2 * P.w + 74)) := by
  intro k₀ rem' tStepGq
  have hw := hLay.w_ge; have hFb := hFbSpec.len_eq P.fallbackPC
  obtain ⟨hLenQLe, hUnpGq, rfl, hCanonNext⟩ := ramCanonQueriesAt_at_query_local hLawG hCA hpA htPreQ hFitPtrA hDecQ
  have hFitKSite : Fits P.w kSite := lt_trans (lt_of_lt_of_le hkSite (advQuerySitesAux_length_le 0 P.p_A)) hLay.p_A_fit
  obtain ⟨hPosRem, hQBNext⟩ := advQuery_qb_step hpA (by pm_omega) hFitPtrA hDecQ
    (fun ans hSh => let ⟨h1, h2, h3, _⟩ := hPostQA ans hSh; ⟨h1, h2, h3⟩) hQBA
  have hQSubEq : Q_A - c_A.queries = (Q_A - (c_A.queries + 1)) + 1 := by pm_omega
  have hGqLen : (BitCodec.encode gq).length ≤ P.n := by rw [← hUnpGq, unpackWords_length (by pm_omega)]; exact hLenQLe
  have hFuelLeMax : tStepGq ≤ stepMax k₀ := hStepFuel gq hGqLen
  have hHdlPhase := hStepH (Q_A - (c_A.queries + 1)) rem snap_R gq (hQSubEq ▸ hInvS) hPosRem hGqLen
  have hMulSplit : (Q_A - c_A.queries) * P.perQueryLinkSteps =
      (63 * P.n + 21 * P.nAns_A + 2 * P.w + 91) + (Q_A - (c_A.queries + 1)) * P.perQueryLinkSteps := by
    rw [hQSubEq, Nat.succ_mul, Nat.add_comm]; rfl
  have hFS := (finSum_update_sub_one rem stepMax k₀ hPosRem).symm
  have hQS := (finSum_update_sub_one rem qKind k₀ hPosRem).symm
  obtain ⟨c_st, hsStub, hpcSt, hMemSt, hqSt, hTcSt, htSt, hAPtrSt, hALenSt, hAOutSt, hRetSt, hRgSt⟩ := hStubL hFitKSite (by pm_omega)
  have hCapSt : ∀ j : Fin 4, c_st.data.regs (capReg j) = c_L.data.regs (capReg j) := fun j => hRgSt (capReg j) (by tl1_nmem)
  obtain ⟨c_h0, c_R_h0, hLoadRH, hFitsRH0, hsQPre, hpcH0, hpcRH0, htRH0, hqRH0,
    hRelH0, hAbH0, hqH0, hCSH0, hCapH0, htH0, hWH0, hStgH0, hALenH0, hAOutH0, hRetH0,
    hUnpStgH0, hRegsAH0, hMemAH0⟩ :=
    P.qPre_exec (W := W) (maxTime := T_L) hLay hFb snap_R hFitsS c_st (BitCodec.encode gq) hpcSt
      ((hRgSt regZero (by tl1_nmem)).trans hRelA.zero_ok) ((hRgSt regOne (by tl1_nmem)).trans hRelA.one_ok)
      ((hRgSt regW (by tl1_nmem)).trans hRelA.w_ok) ((hRgSt regBank (by tl1_nmem)).trans hRelA.bank_ok)
      ((hRgSt regBankSz (by tl1_nmem)).trans hRelA.banksz_ok) ((hRgSt regStage (by tl1_nmem)).trans hRelA.stage_ok)
      (fun j => by rw [hCapSt j]; exact hRelA.caps_fit j)
      ⟨(hRgSt regAbortPtr (by tl1_nmem)).trans hRelA.abort_ready.abortPtr_ok,
       (hRgSt regAbortLen (by tl1_nmem)).trans hRelA.abort_ready.abortLen_ok,
       hMemSt ▸ hRelA.abort_ready.abortMem_ok, hTcSt ▸ hRelA.abort_ready.touched_lt⟩
      (fun i => (hRgSt (fR i) (by tl1_nmem)).trans (hRelA.regs_R i))
      (fun u hu => hMemSt ▸ hRelA.mem_R u hu)
      (by rw [hMemSt, hAPtrSt, hALenSt, hUnpEq, hUnpGq]) (hALenSt ▸ hLenQLe)
      (by rw [hAPtrSt, hALenSt]; exact hFitPtrA) (by rw [hAPtrSt, hALenSt]; exact hQRangeA) (by pm_omega)
  refine ⟨c_h0, c_R_h0, hPosRem, hGqLen, hFuelLeMax, hQSubEq, hFS, hQS,
    hLoadRH, hFitsRH0, hsStub.trans hsQPre, hpcH0, hpcRH0, htRH0, hqRH0, hRelH0, hAbH0,
    hqH0.trans hqSt, hCSH0.trans (activeCapSum_congr fun j _ => hCapSt j),
    fun j => (hCapH0 j).trans (hCapSt j), by pm_omega,
    np_ramRunHaltsAt_of_phaseSupport hNE_W hLoadRH (fun _ _ hp => hp.1) (fun o' ho' => by
      rw [← hGameEnc] at ho'; obtain ⟨out, c, rfl, ht, hq, hlt, hEncP, hInvN⟩ := hHdlPhase o' ho'
      exact ⟨out, c, rfl, ht, hq, hlt, hEncP, hInvN⟩),
    fun ans hSh => let ⟨hF1, hF2, hTA', _⟩ := hPostQA ans hSh; ⟨hCanonNext ans hSh hF1 hF2 hTA', hQBNext ans hSh⟩,
    fun out_R c_R_hEnd c_exH hEncPair hpcExH hRelH1 hOutEqH hOB1H hOB2H hTcExH hMExH hPExH hTPost => by
      have hALenExH : c_exH.data.regs regALen = (BitCodec.encode gq).length := (hPExH regALen (by tl1_reloc_sys)).trans hALenH0
      have hStgUnpExH : unpackWords P.w c_exH.data.mem P.stageBase (c_exH.data.regs regALen) = BitCodec.encode gq := by
        have := hLay.bank_le_stage; rw [hALenExH, ← hALenH0, ← hUnpStgH0]
        exact unpackWords_congr P.w P.stageBase (c_h0.data.regs regALen) fun j _ => hMExH _ (Or.inr (by pm_omega))
      exact P.qPost_exec (W := W) (maxTime := T_L) hLay hFbSpec ⟨c_R_hEnd.data, c_R_hEnd.touched⟩
        c_A ptr len outR outLen kSite hkSite hSiteEq gq out_R ws.game.decR hEncPair c_exH hpcExH
        hRelH1.zero_ok hRelH1.one_ok ((hPExH regW (by tl1_reloc_sys)).trans hWH0)
        hRelH1.bank_ok hRelH1.banksz_ok ((hPExH regStage (by tl1_reloc_sys)).trans hStgH0)
        hRelH1.caps_fit (P.presAbort hLay hAbH0 hTcExH hMExH hPExH) hRelH1.regs_eq hRelH1.mem_eq
        (fun j => (hPExH (embA1 j) (isRelocPreservedReg_embA1 P.mode j)).trans ((hRegsAH0 j).trans ((hRgSt (embA1 j) (by tl1_nmem)).trans (hRelA.regs_A j))))
        (fun a ha => (hMExH a (Or.inl (by have := hLay.addr_le_bank; pm_omega))).trans ((hMemAH0 a ha).trans (hMemSt ▸ hRelA.mem_A a ha)))
        hALenExH hGqLen hStgUnpExH hOutEqH hOB1H hOB2H
        ((hPExH regAOut (by tl1_reloc_sys)).trans (hAOutH0.trans hAOutSt))
        ((hPExH regRetIdx (by tl1_reloc_sys)).trans (hRetH0.trans hRetSt))
        (fun ans hSh => let ⟨h1, h2, _, h4⟩ := hPostQA ans hSh; ⟨h1, h2, h4⟩) hTPost⟩

private theorem adv_halt_step_prep
    (hLay : P.LayoutOK dOut) (hNE_W : ShortAnsNonemptyAt W ansW_halt)
    (hFb : (P.fallbackCode P.fallbackPC).length = P.fallbackLen)
    (hFinH : ∀ (qRem : ℕ) (rem : Fin K → ℕ) (snap : RAMSnapshot R.r) (b : Bool),
      Inv_loop qRem rem snap →
      ∀ o ∈ supportAnsAt (spec := W) ansW_halt
          (ramRunPhase (spec := W) P.w RAMMacros.none R.finishP R.tFin snap (BitCodec.encode b)),
        ∃ out c, o = some (out, c) ∧ c.time ≤ R.tFin ∧ c.queries ≤ qFin ∧
          (∀ a ∈ c.touched, a < P.bankSize) ∧ ∃ y tail, BitCodec.decode (α := Out) out = some (y, tail))
    {c_A : RAMCfg r_A} {c_L : RAMCfg (linkRegs R.r (r_A + 1))}
    {snap_R : RAMSnapshot R.r} {rem : Fin K → ℕ}
    {ptr len : Fin r_A} {outBits : List Bool} {b : Bool} {remB : List Bool}
    (hFitsS : RAMDataFits P.w snap_R.data) (hInvS : Inv_loop (Q_A - c_A.queries) rem snap_R)
    (hRelA : P.AdvLinkRel snap_R c_A c_L)
    (hDecB : BitCodec.decode (α := Bool) outBits = some (b, remB))
    (hOutDef : outBits = unpackWords P.w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len))
    (hUnpL : unpackWords P.w c_L.data.mem (c_A.data.regs ptr) (c_A.data.regs len) = outBits)
    (hHRange : ∀ x ∈ Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor P.w (c_A.data.regs len)), x < P.addrBound)
    (hTimeH : c_L.time + 9 + (2 * R.tFin + 16 * qFin + 3) + (18 + P.bankSize) ≤ T_L)
    (hStubH : c_L.time + 4 ≤ T_L → ∃ c_h : RAMCfg (linkRegs R.r (r_A + 1)),
      ramExec (spec := W) P.w P.prog T_L c_L = ramExec (spec := W) P.w P.prog T_L c_h ∧
      c_h.pc = P.hHandlerPC ∧ c_h.data.mem = c_L.data.mem ∧ c_h.queries = c_L.queries ∧
      c_h.touched = c_L.touched ∧ c_h.time ≤ c_L.time + 4 ∧
      c_h.data.regs regAPtr = c_A.data.regs ptr ∧ c_h.data.regs regALen = c_A.data.regs len ∧
      ∀ rg, rg ∉ ([regAPtr, regALen] : List _) → c_h.data.regs rg = c_L.data.regs rg) :
    ∃ (c_fin0 : RAMCfg (linkRegs R.r (r_A + 1))) (c_R_fin0 : RAMCfg R.r),
      ramLoad P.w snap_R (BitCodec.encode b) = some c_R_fin0 ∧ RAMDataFits P.w c_R_fin0.data ∧
      ramExec (spec := W) P.w P.prog T_L c_L = ramExec (spec := W) P.w P.prog T_L c_fin0 ∧
      c_fin0.pc = P.finBasePC ∧ c_R_fin0.pc = 0 ∧ c_R_fin0.time = 0 ∧ c_R_fin0.queries = 0 ∧
      PhaseRel P.w P.bankBase P.bankSize c_R_fin0 c_fin0 ∧ P.AbortReady c_fin0 ∧
      c_fin0.queries = c_L.queries ∧ activeCapSum P.mode c_fin0 = activeCapSum P.mode c_L ∧
      (∀ j : Fin 4, c_fin0.data.regs (capReg j) = c_L.data.regs (capReg j)) ∧
      c_fin0.time ≤ c_L.time + 9 ∧
      NativePhaseReloc.ramRunHaltsAt W P.w R.finishP R.tFin qFin P.bankSize ansW_halt
        (fun s => ∀ a ∈ s, a < P.bankSize)
        (fun out σ => (∀ a ∈ σ.touched, a < P.bankSize) ∧ ∃ y tail, BitCodec.decode (α := Out) out = some (y, tail))
        R.tFin c_R_fin0 := by
  obtain ⟨c_h, hsHStub, hpcH, hMemH, hqH, hTcH, htH, hAPtrH, hALenH, hRgH⟩ := hStubH (by pm_omega)
  have hOutCons : outBits = b :: remB := by
    rcases outBits with _ | ⟨_, _⟩
    · simp [BitCodec.decode] at hDecB
    · simp only [BitCodec.decode, Option.some.injEq, Prod.mk.injEq] at hDecB; rcases hDecB with ⟨rfl, rfl⟩; rfl
  have hPtrLt : c_A.data.regs ptr < P.addrBound := by
    have hw := hLay.w_ge
    have hL := unpackWords_length (w := P.w) (by pm_omega) c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)
    rw [← hOutDef, hOutCons] at hL; simp at hL
    have hWFPos : 0 < wordsFor P.w (c_A.data.regs len) := by
      simp only [wordsFor, show P.w ≠ 0 by pm_omega, ↓reduceIte]; exact Nat.div_pos (by pm_omega) (by pm_omega)
    exact hHRange _ (Finset.mem_Ico.2 ⟨le_rfl, by pm_omega⟩)
  have hCapH : ∀ j : Fin 4, c_h.data.regs (capReg j) = c_L.data.regs (capReg j) := fun j => hRgH (capReg j) (by tl1_nmem)
  obtain ⟨c_fin0, c_R_fin0, hLoadRF, hFitsRF0, hsBool, hpcFin0, hpcRF0, htRF0, hqRF0,
    hRelF0, hAbF0, hqF0, hCSF0, hCapF0, htF0⟩ :=
    P.hHandler_exec (W := W) (maxTime := T_L) hLay hFb snap_R hFitsS c_h b remB hpcH
      ((hRgH regZero (by tl1_nmem)).trans hRelA.zero_ok) ((hRgH regOne (by tl1_nmem)).trans hRelA.one_ok)
      ((hRgH regBank (by tl1_nmem)).trans hRelA.bank_ok) ((hRgH regBankSz (by tl1_nmem)).trans hRelA.banksz_ok)
      (fun j => by rw [hCapH j]; exact hRelA.caps_fit j)
      ⟨(hRgH regAbortPtr (by tl1_nmem)).trans hRelA.abort_ready.abortPtr_ok,
       (hRgH regAbortLen (by tl1_nmem)).trans hRelA.abort_ready.abortLen_ok,
       hMemH ▸ hRelA.abort_ready.abortMem_ok, hTcH ▸ hRelA.abort_ready.touched_lt⟩
      (fun i => (hRgH (fR i) (by tl1_nmem)).trans (hRelA.regs_R i))
      (fun u hu => hMemH ▸ hRelA.mem_R u hu) (hAPtrH ▸ hPtrLt)
      (by rw [hMemH, hAPtrH, hALenH, hUnpL, hOutCons]) (by pm_omega)
  exact ⟨c_fin0, c_R_fin0, hLoadRF, hFitsRF0, hsHStub.trans hsBool, hpcFin0, hpcRF0, htRF0, hqRF0,
    hRelF0, hAbF0, hqF0.trans hqH, hCSF0.trans (activeCapSum_congr fun j _ => hCapH j),
    fun j => (hCapF0 j).trans (hCapH j), by pm_omega,
    np_ramRunHaltsAt_of_phaseSupport hNE_W hLoadRF (fun _ _ hp => hp.1) fun o' ho' => by
      obtain ⟨out, c, rfl, ht, hq, hlt, hDecY⟩ := hFinH (Q_A - c_A.queries) rem snap_R b hInvS o' ho'
      exact ⟨out, c, rfl, ht, hq, hlt, hDecY⟩⟩

end LoopPrep

/-- **Worst-case per-kind halting of `P.prog` (`Link1Params.prog_halts`)** along all
`ShortAnsAt W ansW_halt` branches (`P.mode ≠ .uncapped`, covering `one`, `twoSum`, `threeRightSum`,
and `fourSum2`), using `relocProg_halts_sim_capQ` so relocation step overhead is bounded by
`2 * T_p + 16 * q_p + 3` over per-phase executed query caps `(qInit, qKind, qFin)` (never scaling
hardware caps `P.caps j` by `16`), while simultaneously guaranteeing BOTH
`c.queries ≤ modeCapTotal P.mode P.caps` AND `c.queries ≤ qInit + ∑ counts k * qKind k + qFin`! -/
theorem prog_halts {r_A : ℕ} (R : OracleRAMTransducer) (P : Link1Params R.r r_A)
    {ιG ιW ιT : Type} {G : OracleSpec ιG} {W : OracleSpec ιW} {T : OracleSpec ιT}
    {In Out : Type} [BitCodec In] [BitCodec Out]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {clsPred : Fin 4 → W.Domain → Bool}
    {ansW_halt : W.Domain → ℕ}
    {dOut : Out} {dOut_A : Bool}
    (ws : TransducerWireSpec G W T In Unit Bool Out)
    (oa : OracleComp (unifSpec + G) Bool)
    (T_A Q_A Sp_A T_L Q_L : ℕ)
    {K : ℕ} (kindOf : G.Domain → Fin K) (counts stepMax : Fin K → ℕ)
    (qInit : ℕ) (qKind : Fin K → ℕ) (qFin : ℕ)
    (Inv_loop : ℕ → (Fin K → ℕ) → RAMSnapshot R.r → Prop)
    (hPR : P.p_init = R.initP ∧ P.p_handle = R.handleP ∧ P.p_fin = R.finishP)
    (hLay : P.LayoutOK dOut)
    (hLawOut : LawfulBitCodec Out)
    (hLawG : LawfulBitCodec G.Domain)
    (hNE_W : ShortAnsNonemptyAt W ansW_halt)
    (hNotU : P.mode ≠ .uncapped)
    (hMode : ModeSpec P.mode W P.w clsPred)
    (hFbSpec : FallbackSpec G P.w P.nAns_A P.stageBase P.dfltBase P.dfltWords
      P.fallbackLen P.fallbackSteps P.fallbackCode)
    (hWireIn : ws.cIn.encode = BitCodec.encode)
    (hGameEnc : ws.game.encQ = BitCodec.encode)
    (hAdvH : RAMPhaseHaltsStepAt G P.w P.p_A T_A Q_A Sp_A (fun _ => P.nAns_A)
      (fun s => ∀ a ∈ s, a < P.addrBound)
      (fun out _ => ∃ b rem, BitCodec.decode (α := Bool) out = some (b, rem))
      (RAMSnapshot.empty r_A) (BitCodec.encode ()))
    (hAdvCanon : RAMPhaseCanonQueriesAt G P.w P.n P.p_A T_A (fun _ => P.nAns_A)
      (RAMSnapshot.empty r_A) (BitCodec.encode ()))
    (hAdvEq : eqOnAnsAt (spec := G) (fun _ => P.nAns_A)
      (evalOracleRAM P.w RAMMacros.none P.p_A dOut_A T_A ()) oa)
    (hKindBnd : ∀ k : Fin K,
      IsQueryBoundP oa
        (fun q => liftPred (fun t => decide (kindOf t = k)) q = true) (counts k))
    (hStepFuel : ∀ gq : G.Domain, (BitCodec.encode gq).length ≤ P.n →
      stepFuel P.w R.tStep R.tStepK ws.game gq ≤ stepMax (kindOf gq))
    (hInitH : ∀ x : In, (BitCodec.encode x).length ≤ P.n_in →
      ∀ o ∈ supportAnsAt (spec := W) ansW_halt
          (ramRunPhase (spec := W) P.w RAMMacros.none R.initP R.tInit
            (RAMSnapshot.empty R.r) (ws.cIn.encode x)),
        ∃ out c, o = some (out, c) ∧ c.time ≤ R.tInit ∧ c.queries ≤ qInit ∧
          (∀ a ∈ c.touched, a < P.bankSize) ∧
          Inv_loop Q_A counts ⟨c.data, c.touched⟩)
    (hStepH : ∀ (qRem' : ℕ) (rem : Fin K → ℕ) (snap : RAMSnapshot R.r) (gq : G.Domain),
      Inv_loop (qRem' + 1) rem snap →
      0 < rem (kindOf gq) →
      (BitCodec.encode gq).length ≤ P.n →
      ∀ o ∈ supportAnsAt (spec := W) ansW_halt
          (ramRunPhase (spec := W) P.w RAMMacros.none R.handleP
            (stepFuel P.w R.tStep R.tStepK ws.game gq) snap (ws.game.encQ gq)),
        ∃ out c, o = some (out, c) ∧
          c.time ≤ stepFuel P.w R.tStep R.tStepK ws.game gq ∧
          c.queries ≤ qKind (kindOf gq) ∧
          (∀ a ∈ c.touched, a < P.bankSize) ∧
          BitCodec.encode gq ++ out =
            BitCodec.encode (⟨gq, ws.game.decR gq out⟩ : Σ q', G.Range q') ∧
          Inv_loop qRem' (Function.update rem (kindOf gq) (rem (kindOf gq) - 1))
            ⟨c.data, c.touched⟩)
    (hFinH : ∀ (qRem : ℕ) (rem : Fin K → ℕ) (snap : RAMSnapshot R.r) (b : Bool),
      Inv_loop qRem rem snap →
      ∀ o ∈ supportAnsAt (spec := W) ansW_halt
          (ramRunPhase (spec := W) P.w RAMMacros.none R.finishP R.tFin snap (BitCodec.encode b)),
        ∃ out c, o = some (out, c) ∧ c.time ≤ R.tFin ∧ c.queries ≤ qFin ∧
          (∀ a ∈ c.touched, a < P.bankSize) ∧
          ∃ y tail, BitCodec.decode (α := Out) out = some (y, tail))
    (hQL : modeCapTotal P.mode P.caps ≤ Q_L ∨
      qInit + (∑ k : Fin K, counts k * qKind k) + qFin ≤ Q_L)
    (hTL : (10 * P.initWords + 22) + (2 * R.tInit + 16 * qInit + 3) + 1 + T_A +
      Q_A * P.perQueryLinkSteps + 2 * (∑ k : Fin K, counts k * stepMax k) +
      16 * (∑ k : Fin K, counts k * qKind k) +
      9 + (2 * R.tFin + 16 * qFin + 3) + (18 + P.bankSize) ≤ T_L) :
    ∀ x : In, (BitCodec.encode x).length ≤ P.n_in →
      RAMPhaseHaltsStepAt W P.w P.prog T_L Q_L P.totalAddrBound ansW_halt
        (fun s => ∀ a ∈ s, a < P.totalAddrBound)
        (fun out _ => ∃ y tail, BitCodec.decode (α := Out) out = some (y, tail))
        (RAMSnapshot.empty (linkRegs R.r (r_A + 1))) (BitCodec.encode x) := by
  rcases hPR with ⟨hpInitEq, hpHdlEq, hpFinEq⟩; intro x hxLen
  have hw := hLay.w_ge; have hB2 := hLay.bank_ge_two; have hAB := hLay.addr_le_bank
  have hBS := hLay.bank_le_stage; have hSD := hLay.stage_le_dflt; have hDA := hLay.dflt_le_abort
  have hTot := hLay.total_lt_pow; dsimp [totalAddrBound] at hTot
  have hBankFit : P.bankBase + P.bankSize < 2 ^ P.w := by pm_omega
  have hFb := hFbSpec.len_eq P.fallbackPC
  obtain ⟨_, hSegInit, hInitJmp, _, hSegHdl, _, _, hSegFin, _, hSegAdv⟩ := P.prog_segments hFb
  obtain ⟨c₀, c_init, c_R₀, c_A₀, hLoadL, hLoadR, hLoadA, hsBoot, hpcInit,
    hpcR₀, htR₀, hqR₀, hpcA₀, htA₀, hqA₀, _, hFitsR₀, hRel₀, hAb₀, hqL₀, htL₀,
    _, hCS₀, hW₀, hStg₀, hRegsA₀, hMemA₀⟩ := P.boot_exec (W := W) (maxTime := T_L) hLay hFb hxLen (by pm_omega)
  refine ramPhaseHaltsStepAt_of_ramExec hNE_W hLoadL fun o ho₀ => ?_
  rw [hsBoot] at ho₀
  obtain ⟨c_A₀', hLoadA', hHaltsA₀'⟩ := hAdvH; rw [hLoadA] at hLoadA'; injection hLoadA' with hEqCA; subst hEqCA
  have finishAbort : ∀ c_ab : RAMCfg (linkRegs R.r (r_A + 1)),
      o ∈ supportAnsAt (spec := W) ansW_halt (ramExec (spec := W) P.w P.prog T_L c_ab) →
      c_ab.pc = P.abortPC → P.AbortReady c_ab → c_ab.time + 2 ≤ T_L → c_ab.queries ≤ Q_L →
      ∃ out c_end, o = some (out, c_end) ∧ c_end.time ≤ T_L ∧ c_end.queries ≤ Q_L ∧
        (∀ a ∈ c_end.touched, a < P.totalAddrBound) ∧ ∃ y tail, BitCodec.decode (α := Out) out = some (y, tail) := by
    intro c_ab hoAb hpcAb hAbReady htAb hqAb
    obtain ⟨c_end, hExAb, htEnd, hqEnd, hTcEnd, hDecEnd⟩ := P.abortPC_exec (W := W) hLawOut hLay hFb c_ab hpcAb hAbReady htAb
    rw [hExAb] at hoAb; simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hoAb
    exact ⟨BitCodec.encode dOut, c_end, hoAb, htEnd, hqEnd ▸ hqAb, hTcEnd, dOut, [], hDecEnd⟩
  have hNP_init := np_init_of_phase (P := P) (ws := ws) hNE_W hWireIn hLoadR (hInitH x hxLen)
  rcases relocProg_halts_sim_capQ (maxTime_L := T_L) hw hNotU (by pm_omega) hBankFit hMode
      (hpInitEq ▸ hSegInit) hNP_init hFitsR₀ hRel₀ (by rw [hpcInit, hpcR₀]; simp [relocOff])
      (by dsimp [perQueryLinkSteps] at hTL; pm_omega) o ho₀ with
    ⟨_, c_R_initEnd, c_ex0, hoEx0, hpcEx0, _, _, htREnd0, hqREnd0, ⟨_, hInv0⟩, hFitsR1, hRel1,
      _, _, _, hTEx0, hQEx0, hCSEx0, hTcEx0, hMEx0, hPEx0⟩ |
    ⟨c_ab, hoAb, hpcAb, _, htAb, hqAb, hCSAb, hTcAb, hMAb, hPAb⟩
  · let c_L0 := RAMCfg.mk P.advBasePC c_ex0.data (c_ex0.time + 1) c_ex0.queries c_ex0.touched
    rw [exec_jump c_ex0 (hpcEx0 ▸ hInitJmp) (by dsimp [perQueryLinkSteps] at hTL; pm_omega)] at hoEx0
    have hAdvLoop : ∀ (fuel_A : ℕ) (c_A : RAMCfg r_A) (c_L : RAMCfg (linkRegs R.r (r_A + 1)))
        (snap_R : RAMSnapshot R.r) (rem : Fin K → ℕ),
        ramRunHaltsAt G P.w P.p_A T_A Q_A Sp_A (fun _ => P.nAns_A) (fun s => ∀ a ∈ s, a < P.addrBound)
          (fun out _ => ∃ b tl, BitCodec.decode (α := Bool) out = some (b, tl)) fuel_A c_A →
        ramCanonQueriesAt G P.w P.n P.p_A T_A (fun _ => P.nAns_A) fuel_A c_A →
        (∀ k : Fin K, IsQueryBoundP (simulateQ (restrictAnsAt (spec := G) (fun _ => P.nAns_A))
            (ramExec P.w P.p_A T_A c_A)) (fun q => liftPred (fun t => decide (kindOf t = k)) q = true) (rem k)) →
        RAMDataFits P.w snap_R.data → Inv_loop (Q_A - c_A.queries) rem snap_R → P.AdvLinkRel snap_R c_A c_L →
        c_L.queries + activeCapSum P.mode c_L ≤ modeCapTotal P.mode P.caps →
        c_L.queries + (∑ k : Fin K, rem k * qKind k) + qFin ≤ qInit + (∑ k : Fin K, counts k * qKind k) + qFin →
        c_L.time + (T_A - c_A.time) + (Q_A - c_A.queries) * P.perQueryLinkSteps +
          2 * (∑ k : Fin K, rem k * stepMax k) + 16 * (∑ k : Fin K, rem k * qKind k) +
          9 + (2 * R.tFin + 16 * qFin + 3) + (18 + P.bankSize) ≤ T_L →
        o ∈ supportAnsAt (spec := W) ansW_halt (ramExec (spec := W) P.w P.prog T_L c_L) →
        ∃ out c_end, o = some (out, c_end) ∧ c_end.time ≤ T_L ∧ c_end.queries ≤ Q_L ∧
          (∀ a ∈ c_end.touched, a < P.totalAddrBound) ∧ ∃ y tail, BitCodec.decode (α := Out) out = some (y, tail) := by
      intro fuel_A; induction fuel_A with
      | zero => intros _ _ _ _ hF; exact False.elim hF
      | succ fuel_A' ih =>
          intro c_A c_L snap_R rem hHA hCA hQBA hFitsS hInvS hRelA hQCap hQSum hTimeA hoL
          rcases adv_step_classify_at G W (embA1 (r_R := R.r)) embA1_injective
              regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
              (by simp [List.nodup_cons, sysReg, Fin.ext_iff]) (fun j => by tl1_nmem)
              (maxTime_L := T_L) hSegAdv hHA hRelA.pc_eq hRelA.regs_A hRelA.mem_A with
            ⟨c_A', hSW, hHA', htA', hqA', hStepL⟩ |
            ⟨d, s, c_A_next, hpA, htPreA, hSW, hHA_next, htq_next, hStepL⟩ |
            ⟨ptr, len, outR, outLen, kSite, gq, remBits, hpA, ⟨hkSite, hSiteEq⟩, hqALt,
              htPreQ, hFitPtrA, hQRangeA, hUnpEq, hDecQ, hPostQA, hStubL⟩ |
            ⟨ptr, len, outBits, c_A', hpA, hSW, hOutDef, hUnpL, htPreH, _, hHRange, hPostA, hStubH⟩
          · have ⟨htA'_le, _⟩ := tl2_ramRunHaltsAt_bounds hHA'
            obtain ⟨c_L', hExL, hpcL', hRegsA', hRgOth, hMemA', hMemGe, htL', hqL', hTcL'⟩ := hStepL (by pm_omega)
            rw [hExL] at hoL
            have hExecAEq : ramExec (spec := G) P.w P.p_A T_A c_A = ramExec (spec := G) P.w P.p_A T_A c_A' := by
              rw [ramExec_step P.w P.p_A T_A c_A (by pm_omega), hSW, pure_bind]
            have hCS' := activeCapSum_congr (mode := P.mode) fun j _ => hRgOth (capReg j) fun _ => by fast_ram_ne [embA1]
            exact ih c_A' c_L' snap_R rem hHA' (ramCanonQueriesAt_step_det hCA hSW) (fun k => hExecAEq ▸ hQBA k)
              hFitsS (hqA' ▸ hInvS) (P.advLinkRel_of_advStep hLay hRelA hpcL' hRegsA' hRgOth hMemA' hMemGe hTcL')
              (by rw [hqL', hCS']; exact hQCap) (hqL' ▸ hQSum) (by rw [hqA', htL', htA']; pm_omega) hoL
          · obtain ⟨c_L_next, hExL, hBrL⟩ := hStepL (by pm_omega)
            rw [hExL] at hoL; simp only [supportAnsAt, simulateQ_bind, support_bind, Set.mem_iUnion] at hoL
            obtain ⟨v, _, hoV⟩ := hoL
            obtain ⟨hpcLv, hRegsAv, hRgOth, hMemLv, htLv, hqLv, hTcLv⟩ := hBrL v
            obtain ⟨htAv, hqAv⟩ := htq_next v; have ⟨htAv_le, _⟩ := tl2_ramRunHaltsAt_bounds (hHA_next v)
            have hMemAv := randStep_mem_eq hpA hSW v
            have hCS' := activeCapSum_congr (mode := P.mode) fun j _ => hRgOth (capReg j) fun _ => by fast_ram_ne [embA1]
            have hExecARandEq : ramExec (spec := G) P.w P.p_A T_A c_A =
                liftM ((unifSpec + G).query (.inl (c_A.data.regs s))) >>= fun u => ramExec (spec := G) P.w P.p_A T_A (c_A_next u) := by
              rw [ramExec_step P.w P.p_A T_A c_A (by pm_omega), hSW, bind_assoc]; exact bind_congr fun u => by simp only [pure_bind]
            exact ih (c_A_next v) (c_L_next v) snap_R rem (hHA_next v) (ramCanonQueriesAt_step_rand hCA hSW v)
              (advRand_qb_step hExecARandEq hQBA v) hFitsS (hqAv ▸ hInvS)
              (P.advLinkRel_of_advStep hLay hRelA hpcLv hRegsAv hRgOth
                (fun a ha => by rw [hMemLv, hMemAv]; exact hRelA.mem_A a ha) (fun _ _ => by rw [hMemLv]) (by rw [hTcLv]; exact Finset.subset_union_left))
              (by rw [hqLv, hCS']; exact hQCap) (hqLv ▸ hQSum) (by rw [hqAv, htLv, htAv]; pm_omega) hoV
          · obtain ⟨c_h0, c_R_h0, _, _, hFuelLeMax, hQSubEq, hFS, hQS, _, hFitsRH0, hsPre, hpcH0, hpcRH0, htRH0, hqRH0,
              hRelH0, hAbH0, hqH0, hCSH0, _, htH0, hNP_hdl, hNextA, hDoPost⟩ :=
              adv_query_step_prep (ws := ws) hLay hLawG hNE_W hFbSpec hGameEnc hStepFuel hStepH
                hCA hQBA hFitsS hInvS hRelA hTimeA hpA hkSite hSiteEq hqALt htPreQ hFitPtrA hQRangeA hUnpEq hDecQ
                (fun ans hSh => let ⟨h1, h2, h3, h4, _⟩ := hPostQA ans hSh; ⟨h1, h2, h3, h4⟩) hStubL
            have hMulSplit : (Q_A - c_A.queries) * P.perQueryLinkSteps =
                (63 * P.n + 21 * P.nAns_A + 2 * P.w + 91) + (Q_A - (c_A.queries + 1)) * P.perQueryLinkSteps := by
              rw [hQSubEq, Nat.succ_mul, Nat.add_comm]; rfl
            rw [hsPre] at hoL
            rcases relocProg_halts_sim_capQ (maxTime_L := T_L) hw hNotU (by pm_omega) hBankFit hMode
                (hpHdlEq ▸ hSegHdl) hNP_hdl hFitsRH0 hRelH0 (by rw [hpcH0, hpcRH0]; simp [relocOff]) (by pm_omega) o hoL with
              ⟨out_R, c_R_hEnd, c_exH, hoExH, hpcExH, _, _, htREndH, hqREndH, ⟨_, hEncPair, hInvNext⟩, hFitsRH1, hRelH1,
                hOutEqH, hOB1H, hOB2H, hTExH, hQExH, hCSExH, hTcExH, hMExH, hPExH⟩ |
              ⟨c_ab, hoAb, hpcAb, _, htAb, hqAb, hCSAb, hTcAb, hMAb, hPAb⟩
            · obtain ⟨ans_eff, c_L', hShortEff, _, hsQPost, hAdvRel', hqL', hCSL', _, htL'⟩ :=
                hDoPost out_R c_R_hEnd c_exH hEncPair hpcExH hRelH1 hOutEqH hOB1H hOB2H hTcExH hMExH hPExH (by pm_omega)
              rw [hsQPost] at hoExH
              obtain ⟨hCA_eff, hQB_eff⟩ := hNextA ans_eff hShortEff
              exact ih _ c_L' ⟨c_R_hEnd.data, c_R_hEnd.touched⟩ _ (hPostQA ans_eff hShortEff).2.2.2.2 hCA_eff hQB_eff
                hFitsRH1 hInvNext hAdvRel' (by pm_omega) (by pm_omega) (by dsimp only [advNextCA]; pm_omega) hoExH
            · exact finishAbort c_ab hoAb hpcAb (P.presAbort hLay hAbH0 hTcAb hMAb hPAb) htAb (by rcases hQL with h | h <;> pm_omega)
          · obtain ⟨b, remB, hDecB⟩ := hPostA
            obtain ⟨c_fin0, c_R_fin0, _, hFitsRF0, hsPre, hpcFin0, hpcRF0, htRF0, hqRF0,
              hRelF0, hAbF0, hqF0, hCSF0, _, htF0, hNP_fin⟩ :=
              adv_halt_step_prep (P := P) hLay hNE_W hFb hFinH hFitsS hInvS hRelA hDecB hOutDef hUnpL hHRange (by pm_omega) hStubH
            rw [hsPre] at hoL
            rcases relocProg_halts_sim_capQ (maxTime_L := T_L) hw hNotU (by pm_omega) hBankFit hMode
                (hpFinEq ▸ hSegFin) hNP_fin hFitsRF0 hRelF0 (by rw [hpcFin0, hpcRF0]; simp [relocOff]) (by pm_omega) o hoL with
              ⟨out_fin, _, c_exF, hoExF, hpcExF, _, _, _, hqREndF, ⟨_, hDecFin⟩, _, _, hOutEqF,
                hOB1F, hOB2F, hTExF, hQExF, hCSExF, hTcExF, hMExF, hPExF⟩ |
              ⟨c_ab, hoAb, hpcAb, _, htAb, hqAb, hCSAb, hTcAb, hMAb, hPAb⟩
            · obtain ⟨c_end, hExFin, htEnd, hqEnd, hTcEnd⟩ :=
                P.finExit_exec (W := W) (maxTime := T_L) hLay hFb c_exF out_fin hpcExF hOutEqF hOB1F hOB2F
                  (P.presAbort hLay hAbF0 hTcExF hMExF hPExF).touched_lt (by pm_omega)
              rw [hExFin] at hoExF
              change o ∈ supportAnsAt (spec := W) ansW_halt (pure (some (out_fin, c_end))) at hoExF
              simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hoExF
              exact ⟨out_fin, c_end, hoExF, htEnd, by rcases hQL with h | h <;> pm_omega, hTcEnd, hDecFin⟩
            · exact finishAbort c_ab hoAb hpcAb (P.presAbort hLay hAbF0 hTcAb hMAb hPAb) htAb (by rcases hQL with h | h <;> pm_omega)
    exact hAdvLoop T_A c_A₀ c_L0 ⟨c_R_initEnd.data, c_R_initEnd.touched⟩ counts
      (tl2_ramRunHaltsAt_iff.1 hHaltsA₀') (hAdvCanon c_A₀ hLoadA)
      (fun k => isQueryBoundP_ramExec_of_oa hLoadA hAdvEq (hKindBnd k)) hFitsR1
      (by rw [hqA₀, Nat.sub_zero]; exact hInv0)
      (P.advLinkRel_of_init hLay hpcA₀ hRel1 hAb₀ hW₀ hStg₀ hRegsA₀ hMemA₀ hTcEx0 hMEx0 hPEx0)
      (by have hCSL0 : activeCapSum P.mode c_L0 = activeCapSum P.mode c_ex0 := rfl; rw [hCSL0, hCSEx0, hqL₀, Nat.zero_add]; exact hCS₀)
      (by dsimp [c_L0]; pm_omega)
      (by dsimp [c_L0]; simp only [hqA₀, htA₀, Nat.sub_zero]; pm_omega) hoEx0
  · exact finishAbort c_ab hoAb hpcAb (P.presAbort hLay hAb₀ hTcAb hMAb hPAb) htAb (by rcases hQL with h | h <;> pm_omega)

end Link1Params

end HaltsAndObs

/-! ## §4. Observational equivalence along honest challenger runs (`P.prog_obs_honest`) -/

section HonestObs

/-- Honest-answer-restricted `OracleSpec` admitting only answers satisfying `honestW q`. -/
@[expose, reducible] def specHonest {ι : Type} (spec : OracleSpec ι)
    (honestW : (q : spec.Domain) → spec.Range q → Prop) : OracleSpec ι :=
  fun q => { a : spec.Range q // honestW q a }

/-- Reroute `unifSpec + spec` into `unifSpec + specHonest spec honestW`. -/
@[expose] def restrictHonest {ι : Type} {spec : OracleSpec ι}
    (honestW : (q : spec.Domain) → spec.Range q → Prop) :
    QueryImpl (unifSpec + spec) (OracleComp (unifSpec + specHonest spec honestW))
  | .inl u => liftM ((unifSpec + specHonest spec honestW).query (.inl u))
  | .inr q => Subtype.val <$> liftM ((unifSpec + specHonest spec honestW).query (.inr q))

/-- Support of `oa` along branches whose challenger answers satisfy `honestW`. -/
@[expose] def supportHonest {ι : Type} {spec : OracleSpec ι}
    (honestW : (q : spec.Domain) → spec.Range q → Prop) {α : Type}
    (oa : OracleComp (unifSpec + spec) α) : Set α :=
  support (simulateQ (restrictHonest (spec := spec) honestW) oa)

/-- Narrow `unifSpec + specAnsAt W ansW` into `unifSpec + specHonest W (honestW ∩ ShortAnsAt W ansW)`. -/
@[expose] def narrowHonest {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansW : W.Domain → ℕ) (honestW : (q : W.Domain) → W.Range q → Prop) :
    QueryImpl (unifSpec + specAnsAt W ansW)
      (OracleComp (unifSpec + specHonest W (fun q a => honestW q a ∧ ShortAnsAt W ansW q a)))
  | .inl u => liftM ((unifSpec + specHonest W (fun q a => honestW q a ∧ ShortAnsAt W ansW q a)).query (.inl u))
  | .inr q =>
      (fun s : { a : W.Range q // honestW q a ∧ ShortAnsAt W ansW q a } =>
        (⟨s.1, s.2.2⟩ : { a : W.Range q // ShortAnsAt W ansW q a })) <$>
      liftM ((unifSpec + specHonest W (fun q a => honestW q a ∧ ShortAnsAt W ansW q a)).query (.inr q))

theorem simulateQ_narrowHonest {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansW : W.Domain → ℕ) (honestW : (q : W.Domain) → W.Range q → Prop) {α : Type}
    (X : OracleComp (unifSpec + W) α) :
    simulateQ (narrowHonest ansW honestW) (simulateQ (restrictAnsAt (spec := W) ansW) X) =
      simulateQ (restrictHonest (fun q a => honestW q a ∧ ShortAnsAt W ansW q a)) X := by
  induction X using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind t _ ih =>
      rcases t with _ | _
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt_inl, narrowHonest, restrictHonest]; exact bind_congr ih
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt_inr, bind_map_left, narrowHonest, restrictHonest]; exact bind_congr fun s => ih s.1

theorem supportHonest_mono {ι : Type} {W : OracleSpec ι}
    {h₁ h₂ : (q : W.Domain) → W.Range q → Prop}
    (hImp : ∀ q a, h₁ q a → h₂ q a) {α : Type} (X : OracleComp (unifSpec + W) α) :
    supportHonest h₁ X ⊆ supportHonest h₂ X := by
  induction X using OracleComp.inductionOn with
  | pure _ => simp [supportHonest]
  | query_bind t _ ih =>
      intro _ hz; rcases t with _ | q
      · simp only [supportHonest, simulateQ_bind, simulateQ_spec_query, restrictHonest, mem_support_bind_iff] at hz ⊢
        obtain ⟨r, _, hzr⟩ := hz; exact ⟨r, by simp, ih r hzr⟩
      · simp only [supportHonest, simulateQ_bind, simulateQ_spec_query, restrictHonest, bind_map_left, mem_support_bind_iff] at hz ⊢
        obtain ⟨⟨a', ha'⟩, _, hza⟩ := hz; exact ⟨⟨a', hImp q a' ha'⟩, by simp, ih a' hza⟩

theorem isQueryBoundP_narrowHonest {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansW : W.Domain → ℕ) (honestW : (q : W.Domain) → W.Range q → Prop)
    {p : ι → Bool} {α : Type} {X : OracleComp (unifSpec + W) α} {m : ℕ}
    (h : IsQueryBoundP (simulateQ (restrictAnsAt (spec := W) ansW) X) (fun t => liftPred p t = true) m) :
    IsQueryBoundP (simulateQ (restrictHonest (fun q a => honestW q a ∧ ShortAnsAt W ansW q a)) X)
      (fun t => liftPred p t = true) m := by
  induction X using OracleComp.inductionOn generalizing m with
  | pure _ => simp
  | query_bind t _ ih =>
      rcases t with _ | _
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt_inl, restrictHonest,
          isQueryBoundP_query_bind_iff, liftPred, Bool.false_eq_true, ↓reduceIte, not_false_eq_true, true_or, true_and] at h ⊢
        exact fun v => ih v (h v)
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt_inr, restrictHonest,
          bind_map_left, isQueryBoundP_query_bind_iff] at h ⊢
        exact ⟨h.1, fun s => ih s.1 (h.2 ⟨s.1, s.2.2⟩)⟩

private theorem isQueryBoundP_bind_add_local {ι : Type} {spec : OracleSpec ι} {α β : Type}
    {P : ι → Prop} [DecidablePred P]
    {m₁ : OracleComp spec α} {m₂ : α → OracleComp spec β} {k₁ k₂ : ℕ}
    (h₁ : IsQueryBoundP m₁ P k₁) (h₂ : ∀ a, IsQueryBoundP (m₂ a) P k₂) :
    IsQueryBoundP (m₁ >>= m₂) P (k₁ + k₂) := by
  induction m₁ using OracleComp.inductionOn generalizing k₁ with
  | pure a => rw [pure_bind]; exact IsQueryBoundP.mono (h₂ a) (Nat.le_add_left k₂ k₁)
  | query_bind q _ ih =>
      rw [isQueryBoundP_query_bind_iff] at h₁; rw [bind_assoc, isQueryBoundP_query_bind_iff]
      by_cases hq : P q
      · simp only [hq, not_true_eq_false, false_or, ↓reduceIte] at h₁ ⊢
        have := h₁.1; exact ⟨by pm_omega, fun u => (show k₁ - 1 + k₂ = k₁ + k₂ - 1 by pm_omega) ▸ ih u (h₁.2 u)⟩
      · simp only [hq, not_false_eq_true, true_or, ↓reduceIte, true_and] at h₁ ⊢; exact fun u => ih u (h₁ u)

private theorem isQueryBoundP_ramStepWithin_one {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r : ℕ} (w maxTime : ℕ) (p : RAMProgram r) (c : RAMCfg r) (pred : ι → Bool) :
    IsQueryBoundP (ramStepWithin (spec := W) w RAMMacros.none maxTime p c) (fun t => liftPred pred t = true) 1 := by
  unfold ramStepWithin; rcases hp : p[c.pc]? with _ | ins
  · simp
  · dsimp only; split_ifs with hPre
    · rw [show (1 : ℕ) = 1 + 0 from rfl]
      refine isQueryBoundP_bind_add_local ?_ (fun st => by cases st <;> (dsimp only; try split_ifs) <;> simp)
      unfold ramStep; simp only [hp]
      cases ins with
      | rand _ _ => change IsQueryBoundP (liftM ((unifSpec + W).query (.inl _)) >>= _) _ 1; rw [isQueryBoundP_query_bind_iff]; simp [liftPred]
      | query ptr len _ _ =>
          dsimp only; split_ifs
          · rcases BitCodec.decode (α := W.Domain) (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with _ | qr
            · simp
            · change IsQueryBoundP (liftM ((unifSpec + W).query (.inr qr.1)) >>= _) _ 1
              rw [isQueryBoundP_query_bind_iff]; exact ⟨Or.inr (by decide), fun _ => by split_ifs <;> simp⟩
          · simp
      | «macro» _ _ _ _ _ => dsimp only; split_ifs <;> simp [RAMMacros.none]
      | halt _ _ => dsimp only; split_ifs <;> simp
      | _ => simp
    · simp

private theorem isQueryBoundP_ramRunWithin_fuel {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r : ℕ} (w maxTime : ℕ) (p : RAMProgram r) (pred : ι → Bool) :
    ∀ (fuel : ℕ) (c : RAMCfg r),
      IsQueryBoundP (ramRunWithin (spec := W) w RAMMacros.none p maxTime fuel c) (fun t => liftPred pred t = true) fuel
  | 0, _ => by simp [ramRunWithin]
  | fuel + 1, c => by
      simp only [ramRunWithin]; rw [show fuel + 1 = 1 + fuel from Nat.add_comm fuel 1]
      refine isQueryBoundP_bind_add_local (isQueryBoundP_ramStepWithin_one w maxTime p c pred) fun st => ?_
      cases st with | next c' => exact isQueryBoundP_ramRunWithin_fuel w maxTime p pred fuel c' | _ => simp

private theorem isQueryBoundP_evalRAMPhase_fuel {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r : ℕ} (w fuel : ℕ) (p : RAMProgram r) (snap : RAMSnapshot r) (bs : List Bool) (pred : ι → Bool) :
    IsQueryBoundP (evalRAMPhase (spec := W) w RAMMacros.none p fuel snap bs) (fun t => liftPred pred t = true) fuel := by
  unfold evalRAMPhase ramRunPhase; rw [← Nat.add_zero fuel]
  refine isQueryBoundP_bind_add_local ?_ (fun o => by cases o <;> simp)
  cases ramLoad w snap bs with | none => simp | some c₀ => exact isQueryBoundP_ramRunWithin_fuel w fuel p pred fuel c₀

private theorem isQueryBoundP_runRAMHandleLoop_sum {ιG ιW : Type}
    {G : OracleSpec ιG} {W : OracleSpec ιW} {aOut : Type}
    [BitCodec G.Domain] [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r : ℕ} (w n : ℕ) (handleP : RAMProgram r) (tStep : G.Domain → ℕ)
    (game : GameWireCodec G) (cAOut : WireCodec aOut)
    {K : ℕ} (kindOf : G.Domain → Fin K) (stepMax : Fin K → ℕ)
    (hStepFuel : ∀ gq : G.Domain, (BitCodec.encode gq).length ≤ n → tStep gq ≤ stepMax (kindOf gq))
    (pred : ιW → Bool) :
    ∀ {oa : OracleComp (unifSpec + G) aOut} (fuel : ℕ) (rem : Fin K → ℕ) (snap : RAMSnapshot r),
      AllQueriesFit n oa →
      (∀ k : Fin K, IsQueryBoundP oa (fun q => liftPred (fun t => decide (kindOf t = k)) q = true) (rem k)) →
      IsQueryBoundP (runRAMHandleLoop (W_chal := W) w RAMMacros.none handleP tStep game cAOut oa fuel snap)
        (fun t => liftPred pred t = true) (∑ k : Fin K, rem k * stepMax k) := by
  intro oa; induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ _ _ _; change IsQueryBoundP (pure _) _ _; simp
  | query_bind q _ ih =>
      intro fuel rem snap hFit hKB; rcases q with u | gq
      · change IsQueryBoundP (liftM ((unifSpec + W).query (.inl u)) >>= _) _ _
        rw [isQueryBoundP_query_bind_iff]
        simp only [liftPred, Bool.false_eq_true, ↓reduceIte, not_false_eq_true, true_or, true_and]
        exact fun v => ih v fuel rem snap (hFit v) fun k => by
          have h2 := ((isQueryBoundP_query_bind_iff _ _ _ _).1 (hKB k)).2 v; simp only [liftPred, Bool.false_eq_true, ↓reduceIte] at h2; exact h2
      · cases fuel with
        | zero => change IsQueryBoundP (pure _) _ _; simp
        | succ fuel' =>
            let k₀ := kindOf gq
            have hPos : 0 < rem k₀ := by
              rcases ((isQueryBoundP_query_bind_iff _ _ _ _).1 (hKB k₀)).1 with hNot | hGt
              · simp [liftPred, k₀] at hNot
              · exact hGt
            let rem' := Function.update rem k₀ (rem k₀ - 1)
            rw [← finSum_update_sub_one rem stepMax k₀ hPos]
            change IsQueryBoundP (evalRAMPhase (spec := W) w RAMMacros.none handleP (tStep gq) snap (game.encQ gq) >>= _) _ _
            refine isQueryBoundP_bind_add_local
              (IsQueryBoundP.mono (isQueryBoundP_evalRAMPhase_fuel w (tStep gq) handleP snap (game.encQ gq) pred) (hStepFuel gq hFit.1))
              fun p => ih (game.decR gq p.1) fuel' rem' p.2 (hFit.2 _) fun k => ?_
            have hSub := ((isQueryBoundP_query_bind_iff _ _ _ _).1 (hKB k)).2 (game.decR gq p.1)
            rwa [show (if liftPred (fun t' => decide (kindOf t' = k)) (.inr gq) = true then rem k - 1 else rem k) = rem' k by
              by_cases hkk : k = k₀
              · subst hkk; simp [liftPred, rem', k₀]
              · have hne : kindOf gq ≠ k := Ne.symm hkk; simp [liftPred, rem', Function.update_of_ne hkk, hne]] at hSub

private noncomputable def bindOnSupportLocal {ι : Type} {spec : OracleSpec.{0, 0} ι} {α γ : Type}
    (J : OracleComp spec α) {P : α → Prop} (k : (a : α) → P a → OracleComp spec γ) :
    (∀ a ∈ support J, P a) → OracleComp spec γ :=
  OracleComp.construct (C := fun J' => (∀ a ∈ support J', P a) → OracleComp spec γ)
    (fun a h => k a (h a (by simp)))
    (fun t _ rec h => liftM (spec.query t) >>= fun u => rec u fun a ha => h a ((mem_support_bind_iff _ _ _).2 ⟨u, by simp, ha⟩)) J

private theorem map_bindOnSupportLocal_eq {ι : Type} {spec : OracleSpec.{0, 0} ι} {α γ δ : Type}
    (J : OracleComp spec α) {P : α → Prop} (k : (a : α) → P a → OracleComp spec γ)
    (pr : γ → δ) (f : α → OracleComp spec δ) (hpr : ∀ a (ha : P a), pr <$> k a ha = f a) :
    ∀ (h : ∀ a ∈ support J, P a), pr <$> bindOnSupportLocal J k h = J >>= f := by
  induction J using OracleComp.inductionOn with
  | pure a => intro _; change pr <$> k a _ = pure a >>= f; rw [pure_bind]; exact hpr a _
  | query_bind t mx ih =>
      intro _; change pr <$> (liftM (spec.query t) >>= fun u => bindOnSupportLocal (mx u) k _) = (liftM (spec.query t) >>= mx) >>= f
      rw [map_bind, bind_assoc]; exact bind_congr fun u => ih u _

/-- Transport equality on `restrictHonest honestW` directly to `QueryImpl.ofLift unifSpec ProbComp + impl`. -/
theorem simulateQ_eq_of_honest {ι : Type} {W : OracleSpec ι}
    {honestW : (q : W.Domain) → W.Range q → Prop}
    (impl : QueryImpl W ProbComp)
    (hImpl : ∀ (q : W.Domain) (a : W.Range q), a ∈ support (impl q) → honestW q a)
    {α : Type} {X Y : OracleComp (unifSpec + W) α}
    (hEq : simulateQ (restrictHonest honestW) X = simulateQ (restrictHonest honestW) Y) :
    simulateQ (QueryImpl.ofLift unifSpec ProbComp + impl) X =
      simulateQ (QueryImpl.ofLift unifSpec ProbComp + impl) Y := by
  let evalH : QueryImpl (unifSpec + specHonest W honestW) ProbComp := fun t =>
    match t with | .inl u => liftM (unifSpec.query u) | .inr q => bindOnSupportLocal (impl q) (fun a ha => pure ⟨a, ha⟩) (hImpl q)
  have hFactor : ∀ Z : OracleComp (unifSpec + W) α,
      simulateQ evalH (simulateQ (restrictHonest honestW) Z) = simulateQ (QueryImpl.ofLift unifSpec ProbComp + impl) Z := fun Z => by
    induction Z using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind t _ ih =>
        rcases t with _ | q
        · simp only [simulateQ_bind, simulateQ_spec_query, restrictHonest, evalH, QueryImpl.add_apply_inl, QueryImpl.ofLift_apply]; exact bind_congr ih
        · simp only [simulateQ_bind, simulateQ_spec_query, restrictHonest, bind_map_left, evalH, QueryImpl.add_apply_inr]
          have hHead : Subtype.val <$> bindOnSupportLocal (impl q) (fun a ha => pure ⟨a, ha⟩) (hImpl q) = impl q :=
            (map_bindOnSupportLocal_eq (impl q) (fun a ha => pure (⟨a, ha⟩ : { a // honestW q a })) Subtype.val pure (fun _ _ => by simp) (hImpl q)).trans (bind_pure _)
          conv_rhs => rw [← hHead, bind_map_left]
          exact bind_congr fun s => ih s.1
  rw [← hFactor X, ← hFactor Y, hEq]

/-- **Single-phase observational lockstep on `restrictHonest (honestW ∩ ShortAnsAt W ansW)`**
(`relocProg_exec_obs_honest`): built on `relocProg_step_classify` (`2 * maxTime_R + 16 * Q_R + 3`
step headroom over per-phase executed query cap `Q_R`, independent of `regCap_j`), delivering
`some (out_R, c_R_end) ∈ S₀` at `exitPC` so continuation properties (`RAMHandleLoopHonestResp`)
only need to hold along `supportHonest`! -/
theorem relocProg_exec_obs_honest {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r_R r_A : ℕ} {w n_q : ℕ} {mode : CapMode} {clsPred : Fin 4 → W.Domain → Bool}
    {p_R : RAMProgram r_R} {basePC exitPC abortPC : ℕ}
    {p_L : RAMProgram (linkRegs r_R r_A)}
    {maxTime_R Q_R S_R maxTime_L bankBase bankSize : ℕ}
    {ansW : W.Domain → ℕ} {honestW : (q : W.Domain) → W.Range q → Prop}
    {post_R : List Bool → RAMSnapshot r_R → Prop}
    {β : Type}
    (K_out : Option (List Bool × RAMCfg (linkRegs r_R r_A)) → β)
    (F_R : Option (List Bool × RAMCfg r_R) →
      OracleComp (unifSpec + specHonest W (fun q a => honestW q a ∧ ShortAnsAt W ansW q a)) β)
    (S₀ : Set (Option (List Bool × RAMCfg r_R)))
    (hw : 2 ≤ w)
    (hBankPos : 1 ≤ bankSize) (hBankFit : bankBase + bankSize < 2 ^ w)
    (hMode : ModeSpec mode W w clsPred)
    (hProg : ProgAt p_L basePC (relocProg w n_q mode p_R basePC exitPC abortPC))
    (hQLen : ∀ {c_R' : RAMCfg r_R} {ptr len o ol : Fin r_R},
      RAMDataFits w c_R'.data →
      p_R[c_R'.pc]? = some (.query ptr len o ol) →
      (∀ x ∈ Finset.Ico (c_R'.data.regs ptr)
        (c_R'.data.regs ptr + wordsFor w (c_R'.data.regs len)), x < bankSize) →
      (∃ q rem, BitCodec.decode (α := W.Domain)
        (unpackWords w c_R'.data.mem (c_R'.data.regs ptr) (c_R'.data.regs len)) = some (q, rem)) →
      c_R'.data.regs len ≤ min n_q (2 ^ w - 1)) :
    ∀ {fuel : ℕ} {c_R : RAMCfg r_R} {c_L : RAMCfg (linkRegs r_R r_A)},
      NativePhaseReloc.ramRunHaltsAt W w p_R maxTime_R Q_R S_R ansW
        (fun s => ∀ a ∈ s, a < bankSize) post_R fuel c_R →
      RAMDataFits w c_R.data →
      PhaseRel w bankBase bankSize c_R c_L →
      c_L.pc = basePC + relocOff mode p_R c_R.pc →
      c_L.time + 2 * (maxTime_R - c_R.time) + 16 * (Q_R - c_R.queries) + 3 ≤ maxTime_L →
      support (simulateQ (restrictHonest (fun q a => honestW q a ∧ ShortAnsAt W ansW q a))
        (ramExec (spec := W) w p_R maxTime_R c_R)) ⊆ S₀ →
      (∀ j : Fin 4, j.val < modeNumClasses mode →
        IsQueryBoundP
          (simulateQ (restrictHonest (fun q a => honestW q a ∧ ShortAnsAt W ansW q a))
            (ramExec (spec := W) w p_R maxTime_R c_R) >>= F_R)
          (fun t => liftPred (clsPred j) t = true) (c_L.data.regs (capReg j))) →
      (∀ (out_R : List Bool) (c_R_end : RAMCfg r_R) (c_exit : RAMCfg (linkRegs r_R r_A)),
        some (out_R, c_R_end) ∈ S₀ →
        c_exit.pc = exitPC →
        c_R.time ≤ c_R_end.time →
        c_R.queries ≤ c_R_end.queries →
        c_R_end.time ≤ maxTime_R →
        c_R_end.queries ≤ Q_R →
        post_R out_R ⟨c_R_end.data, c_R_end.touched⟩ →
        RAMDataFits w c_R_end.data →
        PhaseRel w bankBase bankSize c_R_end c_exit →
        unpackWords w c_exit.data.mem (c_exit.data.regs regOutPtr)
          (c_exit.data.regs regOutLen) = out_R →
        bankBase ≤ c_exit.data.regs regOutPtr →
        c_exit.data.regs regOutPtr + wordsFor w (c_exit.data.regs regOutLen) ≤
          bankBase + bankSize →
        c_exit.time ≤
          c_L.time + 2 * (c_R_end.time - c_R.time) + 16 * (c_R_end.queries - c_R.queries) + 3 →
        c_exit.touched ⊆ c_L.touched ∪ Finset.Ico bankBase (bankBase + bankSize) →
        (∀ addr, (addr < bankBase ∨ bankBase + bankSize ≤ addr) →
          c_exit.data.mem addr = c_L.data.mem addr) →
        (∀ rg, IsRelocPreservedReg mode rg → c_exit.data.regs rg = c_L.data.regs rg) →
        (∀ j : Fin 4, j.val < modeNumClasses mode →
          IsQueryBoundP (F_R (some (out_R, c_R_end)))
            (fun t => liftPred (clsPred j) t = true) (c_exit.data.regs (capReg j))) →
        K_out <$> simulateQ (restrictHonest (fun q a => honestW q a ∧ ShortAnsAt W ansW q a))
          (ramExec (spec := W) w p_L maxTime_L c_exit) =
          F_R (some (out_R, c_R_end))) →
      K_out <$> simulateQ (restrictHonest (fun q a => honestW q a ∧ ShortAnsAt W ansW q a))
          (ramExec (spec := W) w p_L maxTime_L c_L) =
        simulateQ (restrictHonest (fun q a => honestW q a ∧ ShortAnsAt W ansW q a))
          (ramExec (spec := W) w p_R maxTime_R c_R) >>= F_R
  | 0, _, _, hH, _, _, _, _, _, _, _ => False.elim hH
  | fuel + 1, c_R, c_L, hH, hFits, hRel, hpc, hTime, hSub, hCap, hExit => by
      have hqR_le : c_R.queries ≤ Q_R := hH.2.1
      let honestW' := fun (q : W.Domain) (a : W.Range q) => honestW q a ∧ ShortAnsAt W ansW q a
      have hRAEq : restrictAnsAt (spec := W) ansW = NativePhaseReloc.restrictAnsAt (spec := W) ansW := rfl
      have hLiftInl : ∀ {r' : ℕ} {p' : RAMProgram r'} {T' : ℕ} {c' : RAMCfg r'} {u : ℕ} {nxt : Fin (u + 1) → RAMCfg r'},
          (simulateQ (NativePhaseReloc.restrictAnsAt (spec := W) ansW) (ramExec (spec := W) w p' T' c') =
            liftM ((unifSpec + specAnsAt W ansW).query (.inl u)) >>= fun v =>
              simulateQ (NativePhaseReloc.restrictAnsAt (spec := W) ansW) (ramExec (spec := W) w p' T' (nxt v))) →
          simulateQ (restrictHonest honestW') (ramExec (spec := W) w p' T' c') =
            liftM ((unifSpec + specHonest W honestW').query (.inl u)) >>= fun v =>
              simulateQ (restrictHonest honestW') (ramExec (spec := W) w p' T' (nxt v)) := fun hS => by
        rw [← simulateQ_narrowHonest ansW honestW, hRAEq, hS, simulateQ_bind]
        simp only [← hRAEq, simulateQ_query, narrowHonest]; exact bind_congr fun v => simulateQ_narrowHonest ansW honestW _
      have hLiftInr : ∀ {r' : ℕ} {p' : RAMProgram r'} {T' : ℕ} {c' : RAMCfg r'} {q : W.Domain}
          {nxt : { a // ShortAnsAt W ansW q a } → RAMCfg r'},
          (simulateQ (NativePhaseReloc.restrictAnsAt (spec := W) ansW) (ramExec (spec := W) w p' T' c') =
            liftM ((unifSpec + specAnsAt W ansW).query (.inr q)) >>= fun s =>
              simulateQ (NativePhaseReloc.restrictAnsAt (spec := W) ansW) (ramExec (spec := W) w p' T' (nxt s))) →
          simulateQ (restrictHonest honestW') (ramExec (spec := W) w p' T' c') =
            liftM ((unifSpec + specHonest W honestW').query (.inr q)) >>= fun s =>
              simulateQ (restrictHonest honestW') (ramExec (spec := W) w p' T' (nxt ⟨s.1, s.2.2⟩)) := fun hS => by
        rw [← simulateQ_narrowHonest ansW honestW, hRAEq, hS, simulateQ_bind]
        simp only [← hRAEq, simulateQ_query, narrowHonest, bind_map_left]; exact bind_congr fun s => simulateQ_narrowHonest ansW honestW _
      let liftExit {c_R' : RAMCfg r_R} {c_L' : RAMCfg (linkRegs r_R r_A)}
          (h1 : c_R.time ≤ c_R'.time) (h2 : c_R.queries ≤ c_R'.queries)
          (h3 : c_L'.time ≤ c_L.time + 2 * (c_R'.time - c_R.time) + 16 * (c_R'.queries - c_R.queries))
          (hTc : c_L'.touched ⊆ c_L.touched ∪ Finset.Ico bankBase (bankBase + bankSize))
          (hMOut : ∀ addr, (addr < bankBase ∨ bankBase + bankSize ≤ addr) → c_L'.data.mem addr = c_L.data.mem addr)
          (hPr : ∀ rg, IsRelocPreservedReg mode rg → c_L'.data.regs rg = c_L.data.regs rg) :=
        fun out_R c_R_end c_ex hMemS hpcEx (htM : c_R'.time ≤ c_R_end.time) (hqM : c_R'.queries ≤ c_R_end.queries)
            h2' hqE h3' h4 h5 h6 h7 h8 (h10 : c_ex.time ≤ c_L'.time + 2 * (c_R_end.time - c_R'.time) + 16 * (c_R_end.queries - c_R'.queries) + 3)
            (h11 : c_ex.touched ⊆ c_L'.touched ∪ Finset.Ico bankBase (bankBase + bankSize))
            (h12 : ∀ addr, (addr < bankBase ∨ bankBase + bankSize ≤ addr) → c_ex.data.mem addr = c_L'.data.mem addr)
            (h13 : ∀ rg, IsRelocPreservedReg mode rg → c_ex.data.regs rg = c_L'.data.regs rg) h14 =>
          hExit out_R c_R_end c_ex hMemS hpcEx (by pm_omega) (by pm_omega) h2' hqE h3' h4 h5 h6 h7 h8 (by pm_omega)
            (fun x hx => by rcases Finset.mem_union.1 (h11 hx) with hx1 | hx2; exact hTc hx1; exact Finset.mem_union_right _ hx2)
            (fun a ha => (h12 a ha).trans (hMOut a ha)) (fun rg hP => (h13 rg hP).trans (hPr rg hP)) h14
      rcases relocProg_step_classify (maxTime_L := maxTime_L) hw hBankPos hBankFit hMode hProg hH hFits hRel hpc hTime with
        ⟨c_R', c_L', hH', hFits', hExecR, hExecL, hRel', hpc', hTStep, ⟨htLt, htLe⟩, ⟨hqR', _⟩, hTc, hMOut, hPr, hCapEq⟩ |
        ⟨s, nextR, nextL, hSimR, hSimL, hBr⟩ |
        ⟨out_R, c_R_end, c_exit, hExecR, hExecL, ⟨htEnd, hqEnd, _, _, hPost⟩,
          hFitsEnd, hRelEnd, hpcEx, hOutEq, ⟨hOB1, hOB2⟩, ⟨hTEx, htLtEx⟩, ⟨hqREx, _⟩, hTcEx, hMOutEx, hPrEx, hCapEx⟩ |
        ⟨ptr, len, outR, outLen, q, rem, nextR, _, hpR, hRangeIn, hDec, hSimR, hViol, _, _, _, _, _, _, _, _, _⟩ |
        ⟨q, nextR, nextL, hSimR, hSimL, _, hBr⟩
      · rw [hExecL, hExecR]
        exact relocProg_exec_obs_honest K_out F_R S₀ hw hBankPos hBankFit hMode hProg hQLen hH' hFits' hRel' hpc'
          (by pm_omega) (by rwa [← hExecR]) (fun j hj => by rw [hCapEq j hj, ← hExecR]; exact hCap j hj)
          (liftExit (by pm_omega) (by pm_omega) (by pm_omega) hTc hMOut hPr)
      · have hHR := hLiftInl hSimR; have hHL := hLiftInl hSimL
        change K_out <$> simulateQ (restrictHonest honestW') _ = simulateQ (restrictHonest honestW') _ >>= F_R
        rw [hHL, hHR, map_bind, bind_assoc]; refine bind_congr fun v => ?_
        obtain ⟨hH', hFits', hRel', hpc', hTStep, ⟨htLt, htLe⟩, ⟨hqR', _⟩, hTc, hMOut, hPr, hCapEq⟩ := hBr v
        exact relocProg_exec_obs_honest K_out F_R S₀ hw hBankPos hBankFit hMode hProg hQLen hH' hFits' hRel' hpc' (by pm_omega)
          (fun z hz => hSub (by change z ∈ support (simulateQ (restrictHonest honestW') _); rw [hHR, mem_support_bind_iff]; exact ⟨v, by simp, hz⟩))
          (fun j hj => by
            have hCj := hCap j hj; change IsQueryBoundP (simulateQ (restrictHonest honestW') _ >>= F_R) _ _ at hCj
            rw [hHR, bind_assoc] at hCj; have hSubV := ((isQueryBoundP_query_bind_iff _ _ _ _).1 hCj).2 v
            simp only [liftPred, Bool.false_eq_true, ↓reduceIte] at hSubV; rwa [hCapEq j hj])
          (liftExit (by pm_omega) (by pm_omega) (by pm_omega) hTc hMOut hPr)
      · rw [hExecL, hExecR, simulateQ_pure, pure_bind]
        exact hExit out_R c_R_end c_exit (hSub (by rw [hExecR]; simp)) hpcEx (by pm_omega) (by pm_omega) htEnd hqEnd
          hPost hFitsEnd hRelEnd hOutEq hOB1 hOB2 (by pm_omega) hTcEx hMOutEx hPrEx fun j hj => by
            have hCj := hCap j hj; rw [hExecR, simulateQ_pure, pure_bind] at hCj; rwa [hCapEx j hj]
      · exfalso; have hHR := hLiftInr hSimR
        refine hViol ⟨hQLen hFits hpR hRangeIn ⟨q, rem, hDec⟩, fun j hj hPj => ?_⟩
        have hCj := hCap j hj; change IsQueryBoundP (simulateQ (restrictHonest honestW') _ >>= F_R) _ _ at hCj
        rw [hHR, bind_assoc] at hCj
        rcases ((isQueryBoundP_query_bind_iff _ _ _ _).1 hCj).1 with hNot | hGt
        · simp [liftPred, hPj] at hNot
        · exact hGt
      · have hHR := hLiftInr hSimR; have hHL := hLiftInr hSimL
        change K_out <$> simulateQ (restrictHonest honestW') _ = simulateQ (restrictHonest honestW') _ >>= F_R
        rw [hHL, hHR, map_bind, bind_assoc]; refine bind_congr fun s => ?_
        obtain ⟨hH', hFits', hRel', hpc', hTStep, ⟨htLt, htLe⟩, ⟨hqR', _⟩, hTc, hMOut, hPr, hCapUpd⟩ := hBr ⟨s.1, s.2.2⟩
        have hqLe' : (nextR ⟨s.1, s.2.2⟩).queries ≤ Q_R := by cases fuel with | zero => exact False.elim hH' | succ _ => exact hH'.2.1
        exact relocProg_exec_obs_honest K_out F_R S₀ hw hBankPos hBankFit hMode hProg hQLen hH' hFits' hRel' hpc' (by pm_omega)
          (fun z hz => hSub (by change z ∈ support (simulateQ (restrictHonest honestW') _); rw [hHR, mem_support_bind_iff]; exact ⟨s, by simp, hz⟩))
          (fun j hj => by
            have hCj := hCap j hj; change IsQueryBoundP (simulateQ (restrictHonest honestW') _ >>= F_R) _ _ at hCj
            rw [hHR, bind_assoc] at hCj; have hSubS := ((isQueryBoundP_query_bind_iff _ _ _ _).1 hCj).2 s
            rwa [show (if liftPred (clsPred j) (.inr q) = true then c_L.data.regs (capReg j) - 1 else c_L.data.regs (capReg j)) =
              (nextL ⟨s.1, s.2.2⟩).data.regs (capReg j) by rw [hCapUpd j hj]; rfl] at hSubS)
          (liftExit (by pm_omega) (by pm_omega) (by pm_omega) hTc hMOut hPr)

private theorem evalRAMPhase_eq_ramExec_bind {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w fuel : ℕ} {p : RAMProgram r} {snap : RAMSnapshot r} {bs : List Bool} {c₀ : RAMCfg r}
    (hLoad : ramLoad w snap bs = some c₀) :
    evalRAMPhase (spec := W) w RAMMacros.none p fuel snap bs =
      ramExec (spec := W) w p fuel c₀ >>= fun o =>
        match o with | some (out, c) => pure (out, ⟨c.data, c.touched⟩) | none => pure ([], RAMSnapshot.empty r) := by
  unfold evalRAMPhase; rw [ramRunPhase_eq_ramExec, hLoad]; rfl

/-- **Full observational equivalence of `Link1Params.prog` along honest challenger runs**
(`Link1Params.prog_obs_honest`): on any input `x` with `(BitCodec.encode x).length ≤ P.n_in` and
`honestIn x`, `evalOracleRAM P.w RAMMacros.none P.prog dOut T_L x` agrees identically with
`R.evalKernel P.w RAMMacros.none ws (fun _ => oa) x Q_A` under
`simulateQ (restrictHonest (fun q a => honestW q a ∧ ShortAnsAt W ansW_halt q a))`!
Requires ONLY `T_L ≤ 2 ^ P.w` (`hTLFit`) rather than `P.caps j < 2 ^ P.w`, so `P.caps j` may exceed
`2 ^ P.w` (`constBootHeader` clamps to `2 ^ P.w - 1 > R.tInit + ∑ counts * stepMax + R.tFin`). -/
theorem Link1Params.prog_obs_honest {r_A : ℕ} (R : OracleRAMTransducer) (P : Link1Params R.r r_A)
    {ιG ιW ιT : Type} {G : OracleSpec ιG} {W : OracleSpec ιW} {T : OracleSpec ιT}
    {In Out : Type} [BitCodec In] [BitCodec Out]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {clsPred : Fin 4 → W.Domain → Bool}
    {ansW_halt : W.Domain → ℕ}
    {honestW : (q : W.Domain) → W.Range q → Prop}
    {dOut : Out} {dOut_A : Bool}
    (ws : TransducerWireSpec G W T In Unit Bool Out)
    (oa : OracleComp (unifSpec + G) Bool)
    (T_A Q_A Sp_A T_L : ℕ)
    {K : ℕ} (kindOf : G.Domain → Fin K) (counts stepMax : Fin K → ℕ)
    (qInit : ℕ) (qKind : Fin K → ℕ) (qFin : ℕ)
    (Inv_loop : ℕ → (Fin K → ℕ) → RAMSnapshot R.r → Prop)
    (Inv_honest : ℕ → (Fin K → ℕ) → RAMSnapshot R.r → Prop)
    (hPR : P.p_init = R.initP ∧ P.p_handle = R.handleP ∧ P.p_fin = R.finishP)
    (hLay : P.LayoutOK dOut)
    (hLawG : LawfulBitCodec G.Domain)
    (hNE_W : ShortAnsNonemptyAt W ansW_halt)
    (hMode : ModeSpec P.mode W P.w clsPred)
    (hTLFit : T_L ≤ 2 ^ P.w)
    (hFbSpec : FallbackSpec G P.w P.nAns_A P.stageBase P.dfltBase P.dfltWords
      P.fallbackLen P.fallbackSteps P.fallbackCode)
    (hWireIn : ws.cIn.encode = BitCodec.encode)
    (hWireAOut : ws.cAOut.encode = BitCodec.encode)
    (hWireOut : ws.cOut.decodeOut = decodeOrDefault dOut)
    (hGameEnc : ws.game.encQ = BitCodec.encode)
    (hQLenR : ∀ (p_R : RAMProgram R.r) {c_R' : RAMCfg R.r} {ptr len o ol : Fin R.r},
      (p_R = R.initP ∨ p_R = R.handleP ∨ p_R = R.finishP) →
      RAMDataFits P.w c_R'.data →
      p_R[c_R'.pc]? = some (.query ptr len o ol) →
      (∀ x ∈ Finset.Ico (c_R'.data.regs ptr)
        (c_R'.data.regs ptr + wordsFor P.w (c_R'.data.regs len)), x < P.bankSize) →
      (∃ q rem, BitCodec.decode (α := W.Domain)
        (unpackWords P.w c_R'.data.mem (c_R'.data.regs ptr) (c_R'.data.regs len)) = some (q, rem)) →
      c_R'.data.regs len ≤ min P.n_q (2 ^ P.w - 1))
    (hAdvH : RAMPhaseHaltsStepAt G P.w P.p_A T_A Q_A Sp_A (fun _ => P.nAns_A)
      (fun s => ∀ a ∈ s, a < P.addrBound)
      (fun out _ => ∃ b rem, BitCodec.decode (α := Bool) out = some (b, rem))
      (RAMSnapshot.empty r_A) (BitCodec.encode ()))
    (hAdvCanon : RAMPhaseCanonQueriesAt G P.w P.n P.p_A T_A (fun _ => P.nAns_A)
      (RAMSnapshot.empty r_A) (BitCodec.encode ()))
    (hAdvEq : eqOnAnsAt (spec := G) (fun _ => P.nAns_A)
      (evalOracleRAM P.w RAMMacros.none P.p_A dOut_A T_A ()) oa)
    (hAdvFit : AllQueriesFit P.n oa)
    (hKindBnd : ∀ k : Fin K,
      IsQueryBoundP oa
        (fun q => liftPred (fun t => decide (kindOf t = k)) q = true) (counts k))
    (hStepFuel : ∀ gq : G.Domain, (BitCodec.encode gq).length ≤ P.n →
      stepFuel P.w R.tStep R.tStepK ws.game gq ≤ stepMax (kindOf gq))
    (x : In) (hxLen : (BitCodec.encode x).length ≤ P.n_in)
    (hInitH : ∀ o ∈ supportAnsAt (spec := W) ansW_halt
        (ramRunPhase (spec := W) P.w RAMMacros.none R.initP R.tInit
          (RAMSnapshot.empty R.r) (ws.cIn.encode x)),
      ∃ out c, o = some (out, c) ∧ c.time ≤ R.tInit ∧ c.queries ≤ qInit ∧
        (∀ a ∈ c.touched, a < P.bankSize) ∧
        Inv_loop Q_A counts ⟨c.data, c.touched⟩)
    (hStepH : ∀ (qRem' : ℕ) (rem : Fin K → ℕ) (snap : RAMSnapshot R.r) (gq : G.Domain),
      Inv_loop (qRem' + 1) rem snap →
      0 < rem (kindOf gq) →
      (BitCodec.encode gq).length ≤ P.n →
      ∀ o ∈ supportAnsAt (spec := W) ansW_halt
          (ramRunPhase (spec := W) P.w RAMMacros.none R.handleP
            (stepFuel P.w R.tStep R.tStepK ws.game gq) snap (ws.game.encQ gq)),
        ∃ out c, o = some (out, c) ∧
          c.time ≤ stepFuel P.w R.tStep R.tStepK ws.game gq ∧
          c.queries ≤ qKind (kindOf gq) ∧
          (∀ a ∈ c.touched, a < P.bankSize) ∧
          BitCodec.encode gq ++ out =
            BitCodec.encode (⟨gq, ws.game.decR gq out⟩ : Σ q', G.Range q') ∧
          Inv_loop qRem' (Function.update rem (kindOf gq) (rem (kindOf gq) - 1))
            ⟨c.data, c.touched⟩)
    (hFinH : ∀ (qRem : ℕ) (rem : Fin K → ℕ) (snap : RAMSnapshot R.r) (b : Bool),
      Inv_loop qRem rem snap →
      ∀ o ∈ supportAnsAt (spec := W) ansW_halt
          (ramRunPhase (spec := W) P.w RAMMacros.none R.finishP R.tFin snap (BitCodec.encode b)),
        ∃ out c, o = some (out, c) ∧ c.time ≤ R.tFin ∧ c.queries ≤ qFin ∧
          (∀ a ∈ c.touched, a < P.bankSize) ∧
          ∃ y tail, BitCodec.decode (α := Out) out = some (y, tail))
    (hInitHonest : ∀ p₀ ∈ supportHonest honestW
        (evalRAMPhase (spec := W) P.w RAMMacros.none R.initP R.tInit
          (RAMSnapshot.empty R.r) (ws.cIn.encode x)),
      Inv_honest Q_A counts p₀.2)
    (hStepHonest : ∀ (qRem' : ℕ) (rem : Fin K → ℕ) (snap : RAMSnapshot R.r) (gq : G.Domain),
      Inv_honest (qRem' + 1) rem snap →
      0 < rem (kindOf gq) →
      (BitCodec.encode gq).length ≤ P.n →
      ∀ p ∈ supportHonest honestW
          (evalRAMPhase (spec := W) P.w RAMMacros.none R.handleP
            (stepFuel P.w R.tStep R.tStepK ws.game gq) snap (ws.game.encQ gq)),
        BitCodec.encode gq ++ p.1 =
          BitCodec.encode (⟨gq, ws.game.decR gq p.1⟩ : Σ q', G.Range q') ∧
        p.1.length ≤ P.nAns_A ∧
        Inv_honest qRem' (Function.update rem (kindOf gq) (rem (kindOf gq) - 1)) p.2)
    (hQCaps : ∀ j : Fin 4, j.val < modeNumClasses P.mode →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := W) ansW_halt)
          (R.evalKernel P.w RAMMacros.none ws (fun _ => oa) x Q_A))
        (fun t => liftPred (clsPred j) t = true) (P.caps j))
    (hTL : (10 * P.initWords + 22) + (2 * R.tInit + 16 * qInit + 3) + 1 + T_A +
      Q_A * P.perQueryLinkSteps + 2 * (∑ k : Fin K, counts k * stepMax k) +
      16 * (∑ k : Fin K, counts k * qKind k) +
      9 + (2 * R.tFin + 16 * qFin + 3) + (18 + P.bankSize) ≤ T_L) :
    let honestW' := fun (q : W.Domain) (a : W.Range q) => honestW q a ∧ ShortAnsAt W ansW_halt q a
    simulateQ (restrictHonest honestW')
      (evalOracleRAM (spec := W) P.w RAMMacros.none P.prog dOut T_L x) =
    simulateQ (restrictHonest honestW')
      (R.evalKernel P.w RAMMacros.none ws (fun _ => oa) x Q_A) := by
  rcases hPR with ⟨hpInitEq, hpHdlEq, hpFinEq⟩; dsimp only
  let honestW' := fun (q : W.Domain) (a : W.Range q) => honestW q a ∧ ShortAnsAt W ansW_halt q a
  let oa_RAM := evalOracleRAM (spec := G) P.w RAMMacros.none P.p_A dOut_A T_A ()
  have hKernelSwap : simulateQ (restrictHonest honestW') (R.evalKernel P.w RAMMacros.none ws (fun _ => oa_RAM) x Q_A) =
      simulateQ (restrictHonest honestW') (R.evalKernel P.w RAMMacros.none ws (fun _ => oa) x Q_A) := by
    unfold OracleRAMTransducer.evalKernel; rw [simulateQ_bind, simulateQ_bind]
    refine OracleComp.bind_congr_of_forall_mem_support _ fun p₀ hp₀ => ?_
    have hIH₀ := hInitHonest p₀ (supportHonest_mono (h₁ := honestW') (fun _ _ h => h.1) _ hp₀)
    have hLoopEq : ∀ {oa₁ oa₂ : OracleComp (unifSpec + G) Bool} (fuel : ℕ) (rem : Fin K → ℕ) (snap : RAMSnapshot R.r),
        eqOnAnsAt (spec := G) (fun _ => P.nAns_A) oa₁ oa₂ → AllQueriesFitShortAt G P.n (fun _ => P.nAns_A) oa₂ →
        (∀ k : Fin K, IsQueryBoundP oa₂ (fun q => liftPred (fun t => decide (kindOf t = k)) q = true) (rem k)) →
        Inv_honest fuel rem snap →
        simulateQ (restrictHonest honestW') (runRAMHandleLoop (W_chal := W) P.w RAMMacros.none R.handleP
          (stepFuel P.w R.tStep R.tStepK ws.game) ws.game ws.cAOut oa₁ fuel snap) =
        simulateQ (restrictHonest honestW') (runRAMHandleLoop (W_chal := W) P.w RAMMacros.none R.handleP
          (stepFuel P.w R.tStep R.tStepK ws.game) ws.game ws.cAOut oa₂ fuel snap) := by
      intro oa₁; induction oa₁ with
      | pure _ => intro _ _ _ _ hEq _ _ _; have h := eqOnAnsAt_pure_left hEq; subst h; rfl
      | queryBind q _ ih =>
          intro _ fuel rem snap hEq hFit hKB hIH; rcases q with u | t
          · obtain ⟨_, rfl, hk⟩ := eqOnAnsAt_queryBind_inl_left hEq
            change simulateQ (restrictHonest honestW') (liftM ((unifSpec + W).query (.inl u)) >>= _) =
              simulateQ (restrictHonest honestW') (liftM ((unifSpec + W).query (.inl u)) >>= _)
            rw [simulateQ_bind, simulateQ_bind]
            exact bind_congr fun v => ih v fuel rem snap (hk v) (hFit v) (fun k => by
              have h2 := ((isQueryBoundP_query_bind_iff _ _ _ _).1 (hKB k)).2 v
              simp only [liftPred, Bool.false_eq_true, ↓reduceIte] at h2; exact h2) hIH
          · obtain ⟨_, rfl, hk⟩ := eqOnAnsAt_queryBind_inr_left hEq
            cases fuel with
            | zero => rfl
            | succ fuel' =>
                have hPosK : 0 < rem (kindOf t) := by
                  rcases ((isQueryBoundP_query_bind_iff _ _ _ _).1 (hKB (kindOf t))).1 with hNot | hGt
                  · simp [liftPred] at hNot
                  · exact hGt
                change simulateQ (restrictHonest honestW') (evalRAMPhase (spec := W) P.w RAMMacros.none R.handleP _ snap (ws.game.encQ t) >>= _) =
                  simulateQ (restrictHonest honestW') (evalRAMPhase (spec := W) P.w RAMMacros.none R.handleP _ snap (ws.game.encQ t) >>= _)
                rw [simulateQ_bind, simulateQ_bind]
                refine OracleComp.bind_congr_of_forall_mem_support _ fun p hp => ?_
                obtain ⟨hEncP, hLenP, hIHNext⟩ := hStepHonest fuel' rem snap t hIH hPosK hFit.1 p
                  (supportHonest_mono (h₁ := honestW') (fun _ _ h => h.1) _ hp)
                have hSh : ShortAnsAt G (fun _ => P.nAns_A) t (ws.game.decR t p.1) := by
                  change (BitCodec.encode (⟨t, ws.game.decR t p.1⟩ : Σ q', G.Range q')).length ≤ (BitCodec.encode t).length + P.nAns_A
                  rw [← hEncP, List.length_append]; pm_omega
                refine ih (ws.game.decR t p.1) fuel' (Function.update rem (kindOf t) (rem (kindOf t) - 1)) p.2
                  (hk _ hSh) (hFit.2 _ hSh) (fun k => ?_) hIHNext
                have hSubK := ((isQueryBoundP_query_bind_iff _ _ _ _).1 (hKB k)).2 (ws.game.decR t p.1)
                rwa [show (if liftPred (fun t' => decide (kindOf t' = k)) (.inr t) = true then rem k - 1 else rem k) =
                  Function.update rem (kindOf t) (rem (kindOf t) - 1) k by
                  by_cases hkk : k = kindOf t
                  · subst hkk; simp [liftPred]
                  · simp [liftPred, Function.update_of_ne hkk, Ne.symm hkk]] at hSubK
    rw [simulateQ_bind, simulateQ_bind, hLoopEq Q_A counts p₀.2 hAdvEq (allQueriesFitShortAt_of_allQueriesFit _ hAdvFit) hKindBnd hIH₀]
  rw [← hKernelSwap]
  have hw := hLay.w_ge; have hB2 := hLay.bank_ge_two; have hAB := hLay.addr_le_bank
  have hBS := hLay.bank_le_stage; have hSD := hLay.stage_le_dflt; have hDA := hLay.dflt_le_abort
  have hTot := hLay.total_lt_pow; dsimp [Link1Params.totalAddrBound] at hTot
  have hQCaps_RAM : ∀ j : Fin 4, j.val < modeNumClasses P.mode →
      IsQueryBoundP (simulateQ (restrictHonest honestW') (R.evalKernel P.w RAMMacros.none ws (fun _ => oa_RAM) x Q_A))
        (fun t => liftPred (clsPred j) t = true) (min (P.caps j) (2 ^ P.w - 1)) := fun j hj => by
    rw [hKernelSwap]
    refine NativePhaseReloc.isQueryBoundP_min (isQueryBoundP_narrowHonest ansW_halt honestW (hQCaps j hj)) ?_
    have hRawFuel : IsQueryBoundP (R.evalKernel P.w RAMMacros.none ws (fun _ => oa) x Q_A)
        (fun t => liftPred (clsPred j) t = true) (R.tInit + ((∑ k : Fin K, counts k * stepMax k) + R.tFin)) := by
      unfold OracleRAMTransducer.evalKernel
      refine isQueryBoundP_bind_add_local (isQueryBoundP_evalRAMPhase_fuel P.w R.tInit R.initP _ _ (clsPred j)) fun p₀ =>
        isQueryBoundP_bind_add_local (isQueryBoundP_runRAMHandleLoop_sum P.w P.n R.handleP
          (stepFuel P.w R.tStep R.tStepK ws.game) ws.game ws.cAOut kindOf stepMax hStepFuel (clsPred j) Q_A counts p₀.2 hAdvFit hKindBnd) fun bs => by
        rw [← Nat.add_zero R.tFin]
        exact isQueryBoundP_bind_add_local (isQueryBoundP_evalRAMPhase_fuel P.w R.tFin R.finishP bs.2 _ (clsPred j)) (fun _ => by simp)
    exact IsQueryBoundP.mono (isQueryBoundP_narrowHonest ansW_halt honestW (isQueryBoundP_simulateQ_restrictAnsAt ansW_halt hRawFuel))
      (by dsimp [Link1Params.perQueryLinkSteps] at hTL; pm_omega)
  have hBankFit : P.bankBase + P.bankSize < 2 ^ P.w := by pm_omega
  have hFb := hFbSpec.len_eq P.fallbackPC
  obtain ⟨_, hSegInit, hInitJmp, _, hSegHdl, _, _, hSegFin, _, hSegAdv⟩ := P.prog_segments hFb
  obtain ⟨c₀, c_init, c_R₀, c_A₀, hLoadL, hLoadR, hLoadA, hsBoot, hpcInit,
    hpcR₀, htR₀, hqR₀, hpcA₀, htA₀, hqA₀, _, hFitsR₀, hRel₀, hAb₀, _, htL₀,
    hCapInit, _, hW₀, hStg₀, hRegsA₀, hMemA₀⟩ := P.boot_exec (W := W) (maxTime := T_L) hLay hFb hxLen (by pm_omega)
  let K_L : Option (List Bool × RAMCfg (linkRegs R.r (r_A + 1))) → Out :=
    fun o => match o with | some (out, _) => decodeOrDefault dOut out | none => dOut
  let K_A : Option (List Bool × RAMCfg r_A) → Bool :=
    fun o => match o with | some (out, _) => decodeOrDefault dOut_A out | none => dOut_A
  rw [show simulateQ (restrictHonest honestW') (evalOracleRAM (spec := W) P.w RAMMacros.none P.prog dOut T_L x) =
      K_L <$> simulateQ (restrictHonest honestW') (ramExec (spec := W) P.w P.prog T_L c_init) by
    rw [evalOracleRAM_eq_map_ramExec hLoadL, simulateQ_map, hsBoot]; congr 1; ext o; cases o <;> rfl]
  obtain ⟨c_A₀', hLoadA', hHaltsA₀'⟩ := hAdvH; rw [hLoadA] at hLoadA'; injection hLoadA' with hEqCA; subst hEqCA
  have hoa_RAM_eq : oa_RAM = K_A <$> ramExec (spec := G) P.w P.p_A T_A c_A₀ := evalOracleRAM_eq_map_ramExec hLoadA
  let F_init_raw : (List Bool × RAMSnapshot R.r) → OracleComp (unifSpec + W) Out := fun p₀ =>
    runRAMHandleLoop (W_chal := W) P.w RAMMacros.none R.handleP (stepFuel P.w R.tStep R.tStepK ws.game) ws.game ws.cAOut oa_RAM Q_A p₀.2 >>=
      fun bs => evalRAMPhase (spec := W) P.w RAMMacros.none R.finishP R.tFin bs.2 (ws.cAOut.encode bs.1) >>= fun outP => pure (ws.cOut.decodeOut outP.1)
  let F_init_H : Option (List Bool × RAMCfg R.r) → OracleComp (unifSpec + specHonest W honestW') Out := fun o =>
    match o with
    | some (out, c) => simulateQ (restrictHonest honestW') (F_init_raw (out, ⟨c.data, c.touched⟩))
    | none => simulateQ (restrictHonest honestW') (F_init_raw ([], RAMSnapshot.empty R.r))
  have hRHS_init : simulateQ (restrictHonest honestW') (R.evalKernel P.w RAMMacros.none ws (fun _ => oa_RAM) x Q_A) =
      simulateQ (restrictHonest honestW') (ramExec (spec := W) P.w R.initP R.tInit c_R₀) >>= F_init_H := by
    unfold OracleRAMTransducer.evalKernel; rw [hWireIn, evalRAMPhase_eq_ramExec_bind hLoadR, bind_assoc, simulateQ_bind]
    exact bind_congr fun o => by cases o <;> simp [F_init_H, F_init_raw]
  rw [hRHS_init]
  refine relocProg_exec_obs_honest K_L F_init_H
    (support (simulateQ (restrictHonest honestW') (ramExec (spec := W) P.w R.initP R.tInit c_R₀)))
    hw (by pm_omega) hBankFit hMode (hpInitEq ▸ hSegInit)
    (fun hF hpR hRg hD => hQLenR R.initP (Or.inl rfl) hF hpR hRg hD)
    (Link1Params.np_init_of_phase (P := P) (ws := ws) hNE_W hWireIn hLoadR hInitH)
    hFitsR₀ hRel₀ (by rw [hpcInit, hpcR₀]; simp [relocOff])
    (by dsimp [Link1Params.perQueryLinkSteps] at hTL; pm_omega) Set.Subset.rfl
    (fun j hj => by have hC := hQCaps_RAM j hj; rw [hRHS_init] at hC; rwa [hCapInit j])
    fun out₀ c_R_initEnd c_ex0 hMemInit hpcEx0 _ _ htREnd0 hqREnd0 ⟨_, hInv0⟩ hFitsR1 hRel1
      _ _ _ hTEx0 hTcEx0 hMEx0 hPEx0 hCapEx0 => ?_
  let snap₀ : RAMSnapshot R.r := ⟨c_R_initEnd.data, c_R_initEnd.touched⟩
  have hIH0 : Inv_honest Q_A counts snap₀ := hInitHonest (out₀, snap₀)
    (supportHonest_mono (h₁ := honestW') (fun _ _ h => h.1) _ (by
      rw [supportHonest, hWireIn, evalRAMPhase_eq_ramExec_bind hLoadR, simulateQ_bind, mem_support_bind_iff]
      exact ⟨some (out₀, c_R_initEnd), hMemInit, by simp [snap₀]⟩))
  let c_L0 := RAMCfg.mk P.advBasePC c_ex0.data (c_ex0.time + 1) c_ex0.queries c_ex0.touched
  rw [exec_jump c_ex0 (hpcEx0 ▸ hInitJmp) (by dsimp [Link1Params.perQueryLinkSteps] at hTL; pm_omega)]
  let tailComp : RAMCfg r_A → RAMSnapshot R.r → OracleComp (unifSpec + W) Out := fun c_A snap =>
    runRAMHandleLoop (W_chal := W) P.w RAMMacros.none R.handleP (stepFuel P.w R.tStep R.tStepK ws.game) ws.game ws.cAOut
      (K_A <$> ramExec (spec := G) P.w P.p_A T_A c_A) (Q_A - c_A.queries) snap >>= fun bs =>
      evalRAMPhase (spec := W) P.w RAMMacros.none R.finishP R.tFin bs.2 (ws.cAOut.encode bs.1) >>= fun outP => pure (ws.cOut.decodeOut outP.1)
  have hAdvObs : ∀ (fuel_A : ℕ) (c_A : RAMCfg r_A) (c_L : RAMCfg (linkRegs R.r (r_A + 1)))
      (snap_R : RAMSnapshot R.r) (rem : Fin K → ℕ),
      ramRunHaltsAt G P.w P.p_A T_A Q_A Sp_A (fun _ => P.nAns_A) (fun s => ∀ a ∈ s, a < P.addrBound)
        (fun out _ => ∃ b tl, BitCodec.decode (α := Bool) out = some (b, tl)) fuel_A c_A →
      ramCanonQueriesAt G P.w P.n P.p_A T_A (fun _ => P.nAns_A) fuel_A c_A →
      (∀ k : Fin K, IsQueryBoundP (simulateQ (restrictAnsAt (spec := G) (fun _ => P.nAns_A))
          (ramExec P.w P.p_A T_A c_A)) (fun q => liftPred (fun t => decide (kindOf t = k)) q = true) (rem k)) →
      RAMDataFits P.w snap_R.data → Inv_loop (Q_A - c_A.queries) rem snap_R → Inv_honest (Q_A - c_A.queries) rem snap_R →
      P.AdvLinkRel snap_R c_A c_L →
      (∀ j : Fin 4, j.val < modeNumClasses P.mode →
        IsQueryBoundP (simulateQ (restrictHonest honestW') (tailComp c_A snap_R))
          (fun t => liftPred (clsPred j) t = true) (c_L.data.regs (capReg j))) →
      c_L.time + (T_A - c_A.time) + (Q_A - c_A.queries) * P.perQueryLinkSteps +
        2 * (∑ k : Fin K, rem k * stepMax k) + 16 * (∑ k : Fin K, rem k * qKind k) +
        9 + (2 * R.tFin + 16 * qFin + 3) + (18 + P.bankSize) ≤ T_L →
      K_L <$> simulateQ (restrictHonest honestW') (ramExec (spec := W) P.w P.prog T_L c_L) =
        simulateQ (restrictHonest honestW') (tailComp c_A snap_R) := by
    intro fuel_A; induction fuel_A with
    | zero => intros _ _ _ _ hF; exact False.elim hF
    | succ fuel_A' ih =>
        intro c_A c_L snap_R rem hHA hCA hQBA hFitsS hInvS hIHS hRelA hCapRem hTimeA
        rcases adv_step_classify_at G W (embA1 (r_R := R.r)) embA1_injective
            regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
            (by simp [List.nodup_cons, sysReg, Fin.ext_iff]) (fun j => by simp [(sysReg_ne_embA1 _ _ j).symm])
            (maxTime_L := T_L) hSegAdv hHA hRelA.pc_eq hRelA.regs_A hRelA.mem_A with
          ⟨c_A', hSW, hHA', htA', hqA', hStepL⟩ |
          ⟨d, s, c_A_next, hpA, htPreA, hSW, hHA_next, htq_next, hStepL⟩ |
          ⟨ptr, len, outR, outLen, kSite, gq, remBits, hpA, ⟨hkSite, hSiteEq⟩, hqALt,
            htPreQ, hFitPtrA, hQRangeA, hUnpEq, hDecQ, hPostQA, hStubL⟩ |
          ⟨ptr, len, outBits, c_A', hpA, hSW, hOutDef, hUnpL, htPreH, _, hHRange, hPostA, hStubH⟩
        · have ⟨htA'_le, _⟩ := tl2_ramRunHaltsAt_bounds hHA'
          obtain ⟨c_L', hExL, hpcL', hRegsA', hRgOth, hMemA', hMemGe, htL', hqL', hTcL'⟩ := hStepL (by pm_omega)
          have hExecAEq : ramExec (spec := G) P.w P.p_A T_A c_A = ramExec (spec := G) P.w P.p_A T_A c_A' := by
            rw [ramExec_step P.w P.p_A T_A c_A (by pm_omega), hSW, pure_bind]
          have hTailEq : tailComp c_A snap_R = tailComp c_A' snap_R := by dsimp [tailComp]; rw [hExecAEq, hqA']
          rw [hExL, hTailEq]
          exact ih c_A' c_L' snap_R rem hHA' (ramCanonQueriesAt_step_det hCA hSW) (fun k => hExecAEq ▸ hQBA k)
            hFitsS (hqA' ▸ hInvS) (hqA' ▸ hIHS) (P.advLinkRel_of_advStep hLay hRelA hpcL' hRegsA' hRgOth hMemA' hMemGe hTcL')
            (fun j hj => by rw [hRgOth (capReg j) fun _ => by fast_ram_ne [embA1], ← hTailEq]; exact hCapRem j hj)
            (by rw [hqA', htL', htA']; pm_omega)
        · obtain ⟨c_L_next, hExL, hBrL⟩ := hStepL (by pm_omega)
          have hExecARandEq : ramExec (spec := G) P.w P.p_A T_A c_A =
              liftM ((unifSpec + G).query (.inl (c_A.data.regs s))) >>= fun u => ramExec (spec := G) P.w P.p_A T_A (c_A_next u) := by
            rw [ramExec_step P.w P.p_A T_A c_A (by pm_omega), hSW, bind_assoc]; exact bind_congr fun u => by simp only [pure_bind]
          have hTailRand : simulateQ (restrictHonest honestW') (tailComp c_A snap_R) =
              liftM ((unifSpec + specHonest W honestW').query (.inl (c_A.data.regs s))) >>= fun v =>
                simulateQ (restrictHonest honestW') (tailComp (c_A_next v) snap_R) := by
            dsimp only [tailComp]; rw [hExecARandEq, map_bind]
            change simulateQ (restrictHonest honestW')
              ((liftM ((unifSpec + W).query (.inl (c_A.data.regs s))) >>= fun v =>
                runRAMHandleLoop _ _ _ _ _ _ (K_A <$> ramExec P.w P.p_A T_A (c_A_next v)) (Q_A - c_A.queries) snap_R) >>= _) = _
            rw [bind_assoc, simulateQ_bind]; simp only [restrictHonest, simulateQ_query]
            exact bind_congr fun v => by rw [(htq_next v).2]
          rw [hExL, simulateQ_bind, map_bind, hTailRand]; simp only [restrictHonest, simulateQ_query]
          refine bind_congr fun v => ?_
          obtain ⟨hpcLv, hRegsAv, hRgOth, hMemLv, htLv, hqLv, hTcLv⟩ := hBrL v
          obtain ⟨htAv, hqAv⟩ := htq_next v; have ⟨htAv_le, _⟩ := tl2_ramRunHaltsAt_bounds (hHA_next v)
          have hMemAv := randStep_mem_eq hpA hSW v
          exact ih (c_A_next v) (c_L_next v) snap_R rem (hHA_next v) (ramCanonQueriesAt_step_rand hCA hSW v)
            (Link1Params.advRand_qb_step hExecARandEq hQBA v) hFitsS (hqAv ▸ hInvS) (hqAv ▸ hIHS)
            (P.advLinkRel_of_advStep hLay hRelA hpcLv hRegsAv hRgOth
              (fun a ha => by rw [hMemLv, hMemAv]; exact hRelA.mem_A a ha) (fun _ _ => by rw [hMemLv]) (by rw [hTcLv]; exact Finset.subset_union_left))
            (fun j hj => by
              have hCj := hCapRem j hj; rw [hTailRand] at hCj
              have hSubV := ((isQueryBoundP_query_bind_iff _ _ _ _).1 hCj).2 v
              simp only [liftPred, Bool.false_eq_true, ↓reduceIte] at hSubV
              rwa [hRgOth (capReg j) fun _ => by fast_ram_ne [embA1]])
            (by rw [hqAv, htLv, htAv]; pm_omega)
        · obtain ⟨c_h0, c_R_h0, hPosRem, hGqLen, hFuelLeMax, hQSubEq, hFS, hQS, hLoadRH, hFitsRH0, hsPre,
            hpcH0, hpcRH0, htRH0, hqRH0, hRelH0, _, _, _, hCapH0, htH0, hNP_hdl, hNextA, hDoPost⟩ :=
            Link1Params.adv_query_step_prep (ws := ws) hLay hLawG hNE_W hFbSpec hGameEnc hStepFuel hStepH
              hCA hQBA hFitsS hInvS hRelA hTimeA hpA hkSite hSiteEq hqALt htPreQ hFitPtrA hQRangeA hUnpEq hDecQ
              (fun ans hSh => let ⟨h1, h2, h3, h4, _⟩ := hPostQA ans hSh; ⟨h1, h2, h3, h4⟩) hStubL
          have hMulSplit : (Q_A - c_A.queries) * P.perQueryLinkSteps =
              (63 * P.n + 21 * P.nAns_A + 2 * P.w + 91) + (Q_A - (c_A.queries + 1)) * P.perQueryLinkSteps := by
            rw [hQSubEq, Nat.succ_mul, Nat.add_comm]; rfl
          let nextCA := Link1Params.advNextCA P.w c_A ptr len outR outLen gq
          have hRawQ_A : ∃ k_raw : G.Range gq → OracleComp (unifSpec + G) Bool,
              K_A <$> ramExec (spec := G) P.w P.p_A T_A c_A = (liftM ((unifSpec + G).query (.inr gq)) >>= k_raw) ∧
              ∀ ans : G.Range gq, ShortAnsAt G (fun _ => P.nAns_A) gq ans → k_raw ans = K_A <$> ramExec (spec := G) P.w P.p_A T_A (nextCA ans) := by
            have hPreT' : c_A.time + (1 + wordsFor P.w (c_A.data.regs len)) ≤ T_A := by pm_omega
            refine ⟨fun ans => K_A <$> (do
              let b := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q'); let wL := packBits P.w b
              let st ← if Fits P.w b.length ∧ Fits P.w (c_A.data.regs outR + wL.length) then
                if (nextCA ans).time ≤ T_A then pure (RAMStep.next (nextCA ans)) else pure RAMStep.fault else pure RAMStep.fault
              match st with | .next c' => ramExec P.w P.p_A T_A c' | .halt out c' => pure (some (out, c')) | .fault => pure none), ?_, ?_⟩
            · rw [ramExec_step P.w P.p_A T_A c_A (by pm_omega)]; unfold ramStepWithin ramStep
              simp only [hpA, ramInstrPreCost, hPreT', ↓reduceIte, hFitPtrA, hDecQ, bind_assoc, map_bind]
              refine bind_congr fun ans => ?_; dsimp only [nextCA, Link1Params.advNextCA]
              by_cases h1 : Fits P.w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')).length ∧
                  Fits P.w (c_A.data.regs outR + (packBits P.w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q'))).length)
              · by_cases h2 : c_A.time + 1 + wordsFor P.w (c_A.data.regs len) +
                    (packBits P.w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q'))).length ≤ T_A <;> simp [h1, h2]
              · simp [h1]
            · intro ans hSh; obtain ⟨hF1, hF2, hTA, _, _⟩ := hPostQA ans hSh
              have hBoth : Fits P.w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')).length ∧
                  Fits P.w (c_A.data.regs outR + (packBits P.w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q'))).length) := ⟨hF1, hF2⟩
              have hTA' : (nextCA ans).time ≤ T_A := hTA; simp only [hBoth, and_self, ↓reduceIte, hTA', pure_bind]
          obtain ⟨k_raw, hExecAQ, hkRawEq⟩ := hRawQ_A
          rw [hsPre]
          let tStepGq := stepFuel P.w R.tStep R.tStepK ws.game gq
          let F_hdl_raw : (List Bool × RAMSnapshot R.r) → OracleComp (unifSpec + W) Out := fun pH =>
            runRAMHandleLoop (W_chal := W) P.w RAMMacros.none R.handleP (stepFuel P.w R.tStep R.tStepK ws.game) ws.game ws.cAOut
              (k_raw (ws.game.decR gq pH.1)) (Q_A - (c_A.queries + 1)) pH.2 >>= fun bs =>
              evalRAMPhase (spec := W) P.w RAMMacros.none R.finishP R.tFin bs.2 (ws.cAOut.encode bs.1) >>= fun outP => pure (ws.cOut.decodeOut outP.1)
          let F_hdl_H : Option (List Bool × RAMCfg R.r) → OracleComp (unifSpec + specHonest W honestW') Out := fun o =>
            match o with
            | some (out, c) => simulateQ (restrictHonest honestW') (F_hdl_raw (out, ⟨c.data, c.touched⟩))
            | none => simulateQ (restrictHonest honestW') (F_hdl_raw ([], RAMSnapshot.empty R.r))
          have hTailQ : simulateQ (restrictHonest honestW') (tailComp c_A snap_R) =
              simulateQ (restrictHonest honestW') (ramExec (spec := W) P.w R.handleP tStepGq c_R_h0) >>= F_hdl_H := by
            dsimp only [tailComp]; rw [hExecAQ, hQSubEq]
            change simulateQ (restrictHonest honestW')
              ((evalRAMPhase (spec := W) P.w RAMMacros.none R.handleP tStepGq snap_R (ws.game.encQ gq) >>= fun pH =>
                runRAMHandleLoop _ _ _ _ _ _ (k_raw (ws.game.decR gq pH.1)) (Q_A - (c_A.queries + 1)) pH.2) >>= _) = _
            rw [bind_assoc, hGameEnc, evalRAMPhase_eq_ramExec_bind hLoadRH, bind_assoc, simulateQ_bind]
            exact bind_congr fun o => by cases o <;> simp [F_hdl_H, F_hdl_raw]
          rw [hTailQ]
          refine relocProg_exec_obs_honest K_L F_hdl_H
            (support (simulateQ (restrictHonest honestW') (ramExec (spec := W) P.w R.handleP tStepGq c_R_h0)))
            hw (by pm_omega) hBankFit hMode (hpHdlEq ▸ hSegHdl)
            (fun hF hpR hRg hD => hQLenR R.handleP (Or.inr (Or.inl rfl)) hF hpR hRg hD)
            hNP_hdl hFitsRH0 hRelH0 (by rw [hpcH0, hpcRH0]; simp [relocOff]) (by pm_omega) Set.Subset.rfl
            (fun j hj => by have hCj := hCapRem j hj; rw [hTailQ] at hCj; rwa [hCapH0 j])
            fun out_R c_R_hEnd c_exH hMemHdl hpcExH _ _ htREndH hqREndH ⟨_, hEncPair, hInvNext⟩
              hFitsRH1 hRelH1 hOutEqH hOB1H hOB2H hTExH hTcExH hMExH hPExH hCapExH => ?_
          let snap_R' : RAMSnapshot R.r := ⟨c_R_hEnd.data, c_R_hEnd.touched⟩
          obtain ⟨_, hOutRLenLe, hIHNext⟩ := hStepHonest (Q_A - (c_A.queries + 1)) rem snap_R gq (hQSubEq ▸ hIHS) hPosRem hGqLen
            (out_R, snap_R') (supportHonest_mono (h₁ := honestW') (fun _ _ h => h.1) _ (by
              rw [supportHonest, hGameEnc, evalRAMPhase_eq_ramExec_bind hLoadRH, simulateQ_bind, mem_support_bind_iff]
              exact ⟨some (out_R, c_R_hEnd), hMemHdl, by simp [snap_R']⟩))
          obtain ⟨ans_eff, c_L', hShortEff, hAnsEq, hsQPost, hAdvRel', _, _, hCapPost, htL'⟩ :=
            hDoPost out_R c_R_hEnd c_exH hEncPair hpcExH hRelH1 hOutEqH hOB1H hOB2H hTcExH hMExH hPExH (by pm_omega)
          have rfl_ans : ans_eff = ws.game.decR gq out_R := hAnsEq hOutRLenLe; subst rfl_ans; rw [hsQPost]
          have hFHdlEq : F_hdl_H (some (out_R, c_R_hEnd)) =
              simulateQ (restrictHonest honestW') (tailComp (nextCA (ws.game.decR gq out_R)) snap_R') := by
            dsimp only [F_hdl_H, F_hdl_raw, tailComp, snap_R']; rw [hkRawEq _ hShortEff]; rfl
          rw [hFHdlEq]; obtain ⟨hCA_eff, hQB_eff⟩ := hNextA _ hShortEff
          exact ih (nextCA (ws.game.decR gq out_R)) c_L' snap_R' _ (hPostQA _ hShortEff).2.2.2.2 hCA_eff hQB_eff
            hFitsRH1 hInvNext hIHNext hAdvRel'
            (fun j hj => by have hCj := hCapExH j hj; rw [hFHdlEq] at hCj; rwa [hCapPost j])
            (by dsimp [nextCA, Link1Params.advNextCA]; pm_omega)
        · obtain ⟨b, remB, hDecB⟩ := hPostA
          have hExecAHalt : K_A <$> ramExec (spec := G) P.w P.p_A T_A c_A = pure b := by
            rw [ramExec_step P.w P.p_A T_A c_A (by pm_omega), hSW, pure_bind, map_pure]; dsimp [K_A, decodeOrDefault]; rw [hDecB]
          obtain ⟨c_fin0, c_R_fin0, hLoadRF, hFitsRF0, hsPre, hpcFin0, hpcRF0, htRF0, hqRF0,
            hRelF0, hAbF0, _, _, hCapF0, htF0, hNP_fin⟩ :=
            Link1Params.adv_halt_step_prep (P := P) hLay hNE_W hFb hFinH hFitsS hInvS hRelA hDecB hOutDef hUnpL hHRange (by pm_omega) hStubH
          rw [hsPre]
          let F_fin_H : Option (List Bool × RAMCfg R.r) → OracleComp (unifSpec + specHonest W honestW') Out := fun o =>
            match o with | some (out, _) => pure (decodeOrDefault dOut out) | none => pure (decodeOrDefault dOut [])
          have hTailFin : simulateQ (restrictHonest honestW') (tailComp c_A snap_R) =
              simulateQ (restrictHonest honestW') (ramExec (spec := W) P.w R.finishP R.tFin c_R_fin0) >>= F_fin_H := by
            dsimp only [tailComp]; rw [hExecAHalt]
            change simulateQ (restrictHonest honestW') (evalRAMPhase (spec := W) P.w RAMMacros.none R.finishP R.tFin snap_R
              (ws.cAOut.encode b) >>= fun outP => pure (ws.cOut.decodeOut outP.1)) = _
            rw [hWireAOut, hWireOut, evalRAMPhase_eq_ramExec_bind hLoadRF, bind_assoc, simulateQ_bind]
            exact bind_congr fun o => by cases o <;> simp [F_fin_H]
          rw [hTailFin]
          refine relocProg_exec_obs_honest K_L F_fin_H
            (support (simulateQ (restrictHonest honestW') (ramExec (spec := W) P.w R.finishP R.tFin c_R_fin0)))
            hw (by pm_omega) hBankFit hMode (hpFinEq ▸ hSegFin)
            (fun hF hpR hRg hD => hQLenR R.finishP (Or.inr (Or.inr rfl)) hF hpR hRg hD)
            hNP_fin hFitsRF0 hRelF0 (by rw [hpcFin0, hpcRF0]; simp [relocOff]) (by pm_omega) Set.Subset.rfl
            (fun j hj => by have hCj := hCapRem j hj; rw [hTailFin] at hCj; rwa [hCapF0 j])
            fun out_fin _ c_exF _ hpcExF _ _ _ hqREndF _ _ _ hOutEqF hOB1F hOB2F hTExF hTcExF hMExF hPExF _ => ?_
          obtain ⟨c_end, hExFin, _, _, _⟩ := P.finExit_exec (W := W) (maxTime := T_L) hLay hFb c_exF out_fin
            hpcExF hOutEqF hOB1F hOB2F (P.presAbort hLay hAbF0 hTcExF hMExF hPExF).touched_lt (by pm_omega)
          rw [hExFin, simulateQ_pure, map_pure]
  have hFInitEq : F_init_H (some (out₀, c_R_initEnd)) = simulateQ (restrictHonest honestW') (tailComp c_A₀ snap₀) := by
    dsimp [F_init_H, F_init_raw, tailComp, snap₀]; rw [hqA₀, Nat.sub_zero, hoa_RAM_eq]
  rw [hFInitEq]
  exact hAdvObs T_A c_A₀ c_L0 snap₀ counts (tl2_ramRunHaltsAt_iff.1 hHaltsA₀') (hAdvCanon c_A₀ hLoadA)
    (fun k => isQueryBoundP_ramExec_of_oa hLoadA hAdvEq (hKindBnd k)) hFitsR1
    (by rw [hqA₀, Nat.sub_zero]; exact hInv0) (by rw [hqA₀, Nat.sub_zero]; exact hIH0)
    (P.advLinkRel_of_init hLay hpcA₀ hRel1 hAb₀ hW₀ hStg₀ hRegsA₀ hMemA₀ hTcEx0 hMEx0 hPEx0)
    (fun j hj => by have hCj := hCapEx0 j hj; rwa [hFInitEq] at hCj)
    (by dsimp [c_L0]; simp only [hqA₀, htA₀, Nat.sub_zero]; pm_omega)

end HonestObs

end Computational.Proofs.WordRAM.Link.TransducerLink1

