/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AbstractBridge -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Link.TransducerLink2 -- proof-setup: allow-public-import
import Computational.Specifications.Pqxdh.Security.NativeCodecs
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Link.AutoLinkNativeRamExec
import Computational.Proofs.WordRAM.Link.AutoLinkNativeTactics
meta import Lean

/-!
# Full Two-Stage Execution & Coupling Proof for `(linkProg1, linkProg2)` (`TransducerLink2Exec`)

Untrusted leaf module (`0` `ReductionDsl` imports, `std3` axioms only) discharging the 18-segment
step-simulation and observational coupling of `(linkProg1, linkProg2)` for all certified 2-stage
PQXDH transducers (`RAMRed2ForAbstract`):

1. **Address layout & unified split/uniform step-budget arithmetic (`§§1–2`):**
   `PrimLink2Layout`, `PrimStepBudget`, `clampGameAns`, `advCompOfCfg`, `emitDummy`, and
   `withQueryCount`.
2. **Deterministic glue segment `_exec` lemmas (`§3`):**
   Exact `ramExec` step specifications for all Stage-1 and Stage-2 non-relocated segments of
   `linkProg1` and `linkProg2`, parameterized over an arbitrary `OracleSpec`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Link.TransducerLink2Exec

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

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits GameWireCodec RAMBinOp RAMCfg RAMData
  RAMInstr RAMMacros RAMProgram RAMSnapshot RAMStep RAMWidthOK RAMWordWindow ShortAnsAt
  TwoStageRAMTransducer TwoStageWireSpec eqOnAnsAt evalOracleRAM linkOverhead packBits
  ramInstrPreCost ramKindIO ramLoad ramQueryIOK ramRunPhase ramRunWithin ramStep ramStepWithin
  ramTime ramTime0 ramTimeK ramWireMax restrictAnsAt specAnsAt stepFuel supportAnsAt unpackWords
  wordsFor writeWords)
open _root_.SignalPqxdh (QueryBudget Setup primSpec)
open _root_.SignalPqxdh.Security (stepCostBudgetRAM stepCostBudgetSplitRAM)
open _root_.SignalPqxdh.Security.RAM (pqxdhRAMTime pqxdhRAMTimeSplit)
open _root_.SignalPqxdh.Security.Abstract (pqxdhAddrBudget pqxdhTimeH ramWireMin)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded RAMPhaseHaltsAt)
open Computational.Proofs.WordRAM.Link.AutoLinkNativeRamExec (ramExec_straight
  ramExec_straight_branch_true ramExec_straight_branch_true_noMem ramExec_straight_ex
  ramExec_straight_jump_noMem ramExec_straight_noMem ramLoad_eq_fields straightData
  straightData_mem_of_no_store straightData_regs_of_not_mem straightHasMem straightHasStore
  straightOk straightTouched straightWrittenRegs)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt binTreeAux binTreeAux_exec liftPred
  ramExec ramExec_det_halt ramRunPhase_eq_ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (PhaseRel StreamAppendRegs capReg
  clampBootHeader_exec clsPredOne concatPackToACode concatPackToACode_exec concatPackToACode_length
  constBootHeader_exec exec_branch_eq_false exec_branch_eq_true exec_const exec_jump fR
  fits_min_two_pow_sub_one linkRegs packBits_length packBits_mem_lt packBits_nil phaseRemComp
  ramLoadAtBankCode ramLoadAtBankCode_exec regALen regAOut regAPtr regBank regBankSz regCap0
  regCap1 regCap2 regCap3 regCur regOne regOutLen regOutPtr regPaused regRetIdx regSrcB regStage
  regTmp1 regTmp2 regTmp3 regW regZero streamAppendCode streamAppendCode_exec
  streamAppendCode_length sysReg unpackWords_congr unpackWords_length wordsFor_mono
  writeWords_in writeWords_nil writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (Link2Params advDispBasePC advDispFuel
  advDispLeaves advQuerySitesAux bitSliceAppendCode_exec compileAdvUnit copyMemRange
  copyWordsCode_exec copyWordsCode_length embA2 eqOnAnsAt_pure_left eqOnAnsAt_queryBind_inl_left
  eqOnAnsAt_queryBind_inr_left le_two_pow_advDispFuel linkProg1 linkProg1_segments linkProg2
  linkProg2_segments packBoolBitCode packBoolBitCode_exec regAbortLen regAbortPtr
  restore_ramLoad_bank0 unpackWords_head_of_decode_bool unpackWords_writeWords_packBits
  wordShiftRight1Code_exec wordShiftRight1Code_length writeConstWordsCode writeConstWordsCode_exec
  zeroMemRange zeroWordsCode_exec)

/-! ## 1. Concrete `Link2Params` instantiation, address layout, and unified step-budget bounds -/

/-- Single-oracle `primSpec` `Link2Params` configuration matching
`PqxdhLink2Witness.mkPrimLink2Params` by `rfl`. -/
@[expose] def primLink2Params (w n nIO qFuel q_prim : ℕ)
    (dAOut : Bool) (dAnsBits dChBits dOutBits : List Bool) : Link2Params :=
  { w, addrBound := 2 ^ (w - 4), bankSize := 2 ^ (w - 4), n, nAns := n, nIO,
    qFuel₁ := qFuel, qFuel₂ := qFuel, dAOut, dAnsBits, dChBits, dOutBits,
    mode₁ := .one, mode₂ := .one, caps₁ := ![q_prim, 0, 0, 0], caps₂ := ![q_prim, 0, 0, 0] }

/-- Validated address, width, and fuel bounds for `P_lk := primLink2Params ...`. -/
structure PrimLink2Layout (P_lk : Link2Params) {r_A : ℕ} (p_A : RAMProgram r_A) : Prop where
  hw64 : 64 ≤ P_lk.w
  hw192 : P_lk.w ≤ 192
  hnMin : ramWireMin ≤ P_lk.n
  hnMax : P_lk.n ≤ ramWireMax
  hnIO_ge : P_lk.n + 2 ^ 18 ≤ P_lk.nIO
  hdAns : P_lk.dAnsBits.length ≤ 8
  hdCh : P_lk.dChBits.length ≤ 64
  hdOut : P_lk.dOutBits.length ≤ 64
  hAddrEq : P_lk.addrBound = 2 ^ (P_lk.w - 4)
  hBankSzEq : P_lk.bankSize = 2 ^ (P_lk.w - 4)
  hNAnsEq : P_lk.nAns = P_lk.n
  hMode1 : P_lk.mode₁ = .one
  hMode2 : P_lk.mode₂ = .one
  hCapsEq : P_lk.caps₂ = P_lk.caps₁
  hQFuelEq : P_lk.qFuel₂ = P_lk.qFuel₁
  hSaveWordsLe : P_lk.saveWords ≤ P_lk.nIO + 3
  hSaveLtBank : 4 * P_lk.saveWords + 16 < P_lk.bankSize
  hBankBaseEq : P_lk.bankBase = 2 ^ (P_lk.w - 4)
  hMemTopLt : P_lk.memTop < 4 * 2 ^ (P_lk.w - 4)
  hFourBanksLt : 4 * 2 ^ (P_lk.w - 4) ≤ 2 ^ P_lk.w
  hMemTopFits : Fits P_lk.w P_lk.memTop
  hNIOFits : Fits P_lk.w P_lk.nIO
  hNIO1Fits : Fits P_lk.w (P_lk.nIO + 1)
  hQFuelFits : Fits P_lk.w P_lk.qFuel₁
  hwChLe : P_lk.wCh ≤ 1
  hwOutLe : P_lk.wOut ≤ 1
  hwAns1Eq : P_lk.wAns1 = 1
  hwAns2Le : P_lk.wAns2 ≤ 1
  hPLenFits : p_A.length < 2 ^ P_lk.w
  hDispFuelLe : advDispFuel (advQuerySitesAux 0 p_A).length ≤ P_lk.w

private theorem wordsFor_le_one_of_le {w k : ℕ} (hw : 1 ≤ w) (hk : k ≤ w) : wordsFor w k ≤ 1 := by
  unfold wordsFor; rw [ite_eq_right_iff.2 fun _ => by pm_omega]
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by pm_omega)).2 (by pm_omega))

private theorem wordsFor_eq_one_of_pos_le {w k : ℕ} (hw : 1 ≤ w) (h1 : 1 ≤ k) (hk : k ≤ w) :
    wordsFor w k = 1 := by
  have hle := wordsFor_le_one_of_le hw hk
  have hge : 1 ≤ wordsFor w k := by
    unfold wordsFor; rw [ite_eq_right_iff.2 fun _ => by pm_omega]
    exact (Nat.le_div_iff_mul_le (by pm_omega)).2 (by pm_omega)
  pm_omega

private theorem advQuerySitesAux_length_le {r_A : ℕ} :
    ∀ (pc : ℕ) (xs : List (RAMInstr r_A)), (advQuerySitesAux pc xs).length ≤ xs.length
  | _, [] => le_rfl
  | pc, instr :: rest => by
      have ih := advQuerySitesAux_length_le (pc + 1) rest
      cases instr <;> (simp only [advQuerySitesAux, List.length_cons]; pm_omega)

private theorem addr_lt_bank_of_widthOK {S : Setup} {b : QueryBudget} {w nIO T_A : ℕ}
    (hw64 : 64 ≤ w) (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO) :
    16 * 2 ^ (w - 4) = 2 ^ w ∧ pqxdhAddrBudget S b T_A nIO + 4 * nIO + 64 < 2 ^ (w - 4) := by
  have hFour : 16 * 2 ^ (w - 4) = 2 ^ w := by
    have hw4 : w = (w - 4) + 4 := by pm_omega
    conv_rhs => rw [hw4, Nat.pow_add]
    ring
  have hW_lt : (16 * pqxdhAddrBudget S b T_A nIO + nIO + 1) * (w + 1) < 2 ^ w := by
    unfold RAMWidthOK at hOK
    by_cases h0 : (16 * pqxdhAddrBudget S b T_A nIO + nIO + 1) * (w + 1) = 0
    · have := Nat.two_pow_pos w; pm_omega
    · exact (Nat.log_lt_iff_lt_pow (by decide) h0).1 (by pm_omega)
  have h65 : 65 * (16 * pqxdhAddrBudget S b T_A nIO + nIO + 1) ≤
      (16 * pqxdhAddrBudget S b T_A nIO + nIO + 1) * (w + 1) := by
    rw [Nat.mul_comm _ (w + 1)]; exact Nat.mul_le_mul_right _ (by pm_omega)
  have hPow60 : 2 ^ 60 ≤ 2 ^ (w - 4) := Nat.pow_le_pow_right (by decide) (by pm_omega)
  exact ⟨hFour, by pm_omega⟩

/-- Construct `PrimLink2Layout` from `HeadlineAbstract` parameter bounds. -/
theorem mkPrimLink2Layout {S : Setup} {b : QueryBudget} {w n nIO T_A q_prim : ℕ}
    {dAOut : Bool} {dAnsBits dChBits dOutBits : List Bool}
    {r_A : ℕ} (p_A : RAMProgram r_A)
    (hw : RAMWordWindow w) (hnMin : ramWireMin ≤ n) (hnMax : n ≤ ramWireMax)
    (hnIO : n + 2 ^ 18 ≤ nIO)
    (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO)
    (hPLen : p_A.length < 2 ^ w)
    (hdAns : dAnsBits.length ≤ 8) (hdCh : dChBits.length ≤ 64) (hdOut : dOutBits.length ≤ 64) :
    PrimLink2Layout (primLink2Params w n nIO b.q_total q_prim dAOut dAnsBits dChBits dOutBits)
      p_A := by
  set P_lk := primLink2Params w n nIO b.q_total q_prim dAOut dAnsBits dChBits dOutBits
  obtain ⟨hw64, hw192⟩ := hw
  obtain ⟨hFourEq, hAddr_lt_bank⟩ := addr_lt_bank_of_widthOK hw64 hOK
  have hQ_le_addr : b.q_total ≤ pqxdhAddrBudget S b T_A nIO := by
    unfold pqxdhAddrBudget pqxdhTimeH linkOverhead; dsimp only
    have : b.q_total ≤ (b.q_total + 1) * (nIO + 1) :=
      le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    pm_omega
  have hSaveLe : P_lk.saveWords ≤ nIO + 3 := by
    dsimp only [P_lk, primLink2Params, Link2Params.saveWords]
    have := NativePhaseReloc.wordsFor_le_self w nIO; pm_omega
  have hSaveLtBank : 4 * P_lk.saveWords + 16 < 2 ^ (w - 4) := by pm_omega
  have hBankBase : P_lk.bankBase = 2 ^ (w - 4) :=
    Nat.max_eq_left (by pm_omega : P_lk.saveWords ≤ 2 ^ (w - 4))
  have hMemTopLt : P_lk.memTop < 4 * 2 ^ (w - 4) := by
    dsimp only [Link2Params.memTop, Link2Params.abortOutBase, Link2Params.saveBase,
      Link2Params.x2SaveBase, Link2Params.bSaveBase, Link2Params.qSaveBase, Link2Params.ioOutBase]
    rw [hBankBase]; have hBS : P_lk.bankSize = 2 ^ (w - 4) := rfl; rw [hBS]; pm_omega
  exact
    { hw64, hw192, hnMin, hnMax, hnIO_ge := hnIO, hdAns, hdCh, hdOut,
      hAddrEq := rfl, hBankSzEq := rfl, hNAnsEq := rfl, hMode1 := rfl, hMode2 := rfl,
      hCapsEq := rfl, hQFuelEq := rfl, hSaveWordsLe := hSaveLe, hSaveLtBank,
      hBankBaseEq := hBankBase, hMemTopLt,
      hFourBanksLt := by change 4 * 2 ^ (w - 4) ≤ 2 ^ w; pm_omega,
      hMemTopFits := by change P_lk.memTop < 2 ^ w; pm_omega,
      hNIOFits := by change nIO < 2 ^ w; pm_omega,
      hNIO1Fits := by change nIO + 1 < 2 ^ w; pm_omega,
      hQFuelFits := by change b.q_total < 2 ^ w; pm_omega,
      hwChLe := by
        dsimp [P_lk, primLink2Params, Link2Params.wCh]
        rw [packBits_length (by pm_omega)]; exact wordsFor_le_one_of_le (by pm_omega) (by pm_omega),
      hwOutLe := by
        dsimp [P_lk, primLink2Params, Link2Params.wOut]
        rw [packBits_length (by pm_omega)]; exact wordsFor_le_one_of_le (by pm_omega) (by pm_omega),
      hwAns1Eq := by
        dsimp [P_lk, primLink2Params, Link2Params.wAns1]
        rw [packBits_length (by pm_omega), List.length_cons]
        exact wordsFor_eq_one_of_pos_le (by pm_omega) (by pm_omega) (by pm_omega),
      hwAns2Le := by
        dsimp [P_lk, primLink2Params, Link2Params.wAns2]
        rw [packBits_length (by pm_omega)]; exact wordsFor_le_one_of_le (by pm_omega) (by pm_omega),
      hPLenFits := hPLen,
      hDispFuelLe := TransducerLink2.advDispFuel_le_of_lt_pow (Nat.le_trans (by decide) hw64)
        (lt_of_le_of_lt (advQuerySitesAux_length_le 0 p_A) hPLen) }

/-- Selected uniform-vs-split transducer step/query budget witness for `R`. -/
structure PrimStepBudget {ιG : Type} {G : OracleSpec ιG} (g : GameWireCodec G)
    (R : TwoStageRAMTransducer) (w n nIO T_A T_H bankSize : ℕ)
    (qFuel : ℕ) (counts : Fin 2 → ℕ)
    (qInit qCD qRes qFin : ℕ) (qPreK qPostK : Fin 2 → ℕ) (S_R : ℕ) : Prop where
  hSpaceLtBank : S_R < bankSize
  hQMinFits :
    min (qInit + qFuel * max (qPreK 0) (qPreK 1) + qCD +
          qRes + qFuel * max (qPostK 0) (qPostK 1) + qFin)
        (qInit + counts 0 * max (qPreK 0) (qPostK 0) +
          counts 1 * max (qPreK 1) (qPostK 1) + qCD + qRes + qFin) ≤ 2 ^ w - 1
  stage_time_le :
    ∀ (tUsed qUsed nw_pause : ℕ),
      (tUsed ≤ R.tInit + R.tCD + R.tRes + R.tFin + qFuel * max R.tPre R.tPost ∧
       qUsed ≤ qInit + qFuel * max (qPreK 0) (qPreK 1) + qCD +
         qRes + qFuel * max (qPostK 0) (qPostK 1) + qFin ∧
       nw_pause ≤ R.tPre) →
      (∀ (tSplitMax qSplitMax : ℕ),
        tSplitMax = R.tInit + R.tCD + R.tRes + R.tFin +
          (∑ k : Fin 2,
            counts k * (max (R.tPreK.getD k.val 0) (R.tPostK.getD k.val 0) + ramKindIO w n)) →
        qSplitMax = qInit + counts 0 * max (qPreK 0) (qPostK 0) +
          counts 1 * max (qPreK 1) (qPostK 1) + qCD + qRes + qFin →
        tUsed ≤ tSplitMax ∧ qUsed ≤ qSplitMax ∧ nw_pause ≤ tSplitMax) →
      T_A + 2 * tUsed + 16 * qUsed + (17 * (nw_pause / 2) - nw_pause) +
        120 * ((qFuel + 1) * (nIO + 1)) ≤ T_H

theorem stepFuel_le_unif {ιG : Type} {G : OracleSpec ιG}
    (w tStep : ℕ) (tStepK : List ℕ) (g : GameWireCodec G) (t : G.Domain) :
    stepFuel w tStep tStepK g t ≤ tStep := by
  unfold stepFuel; cases tStepK with | nil => exact le_rfl | cons _ _ => exact Nat.min_le_left _ _

/-- Derive `PrimStepBudget` from `Res2ForAbstract.budgetAndChain` and `RAMWidthOK`. -/
theorem mkPrimStepBudget {ιG ιT : Type} {G : OracleSpec ιG} {T : OracleSpec ιT}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    {In₁ Ch In₂ Out : Type}
    {S : Setup} {b : QueryBudget} {w n nIO q_off T_A : ℕ} {counts : Fin 2 → ℕ}
    {wire : TwoStageWireSpec G primSpec primSpec T In₁ Ch In₂ Unit Bool Out}
    {R : TwoStageRAMTransducer}
    {T_unif T_split qInit qCD qRes qFin : ℕ} {qPreK qPostK : Fin 2 → ℕ}
    (hw : RAMWordWindow w) (hnMin : ramWireMin ≤ n) (hnIO : n + 2 ^ 18 ≤ nIO)
    (hqOff : q_off ≤ b.q_ro + b.q_roRoot)
    (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO)
    (hUnifB : 2 * T_unif +
      16 * (qInit + b.q_total * max (qPreK 0) (qPreK 1) + qCD +
        qRes + b.q_total * max (qPostK 0) (qPostK 1) + qFin) + 64 ≤
      pqxdhRAMTime S b nIO)
    (hSplitB : 2 * T_split +
      16 * (qInit + counts 0 * max (qPreK 0) (qPostK 0) +
        counts 1 * max (qPreK 1) (qPostK 1) + qCD + qRes + qFin) + 64 ≤
      pqxdhRAMTimeSplit S b q_off nIO)
    (htPreLe : R.tPre ≤ T_unif)
    (hTotUnif : R.tInit + R.tCD + R.tRes + R.tFin + b.q_total * max R.tPre R.tPost ≤ T_unif)
    (hKind2 : R.tPreK.length = 2 ∧ R.tPostK.length = 2 ∧
      R.tInit + R.tCD + R.tRes + R.tFin +
        (∑ k : Fin 2,
          counts k * (max (R.tPreK.getD k.val 0) (R.tPostK.getD k.val 0) + ramKindIO w n)) ≤
        T_split) :
    PrimStepBudget wire.game R w n nIO T_A (pqxdhTimeH S b q_off T_A nIO) (2 ^ (w - 4))
      b.q_total counts qInit qCD qRes qFin qPreK qPostK (min T_unif T_split + nIO + 2) := by
  obtain ⟨hw64, _⟩ := hw
  obtain ⟨_, hAddr_lt_bank⟩ := addr_lt_bank_of_widthOK hw64 hOK
  have hRamMin_le_addr :
      min (pqxdhRAMTime S b nIO) (pqxdhRAMTimeSplit S b q_off nIO) ≤
        pqxdhAddrBudget S b T_A nIO :=
    Computational.Proofs.WordRAM.Form1.Pqxdh.AbstractBridge.pqxdhRAMTimeMin_le_addrBudget
      S b hqOff T_A nIO
  have hMinT : min T_unif T_split ≤ min (pqxdhRAMTime S b nIO) (pqxdhRAMTimeSplit S b q_off nIO) :=
    min_le_min (by clear * - hUnifB; pm_omega) (by clear * - hSplitB; pm_omega)
  have hQMinFits :
      min (qInit + b.q_total * max (qPreK 0) (qPreK 1) + qCD + qRes +
            b.q_total * max (qPostK 0) (qPostK 1) + qFin)
          (qInit + counts 0 * max (qPreK 0) (qPostK 0) +
            counts 1 * max (qPreK 1) (qPostK 1) + qCD + qRes + qFin) ≤ 2 ^ w - 1 := by
    have h2 : 2 ^ (w - 4) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by pm_omega)
    have hQMin := min_le_min (by clear * - hUnifB; pm_omega : _ ≤ pqxdhRAMTime S b nIO)
      (by clear * - hSplitB; pm_omega : _ ≤ pqxdhRAMTimeSplit S b q_off nIO)
    clear * - hQMin hRamMin_le_addr hAddr_lt_bank h2; pm_omega
  refine ⟨by clear * - hMinT hRamMin_le_addr hAddr_lt_bank; pm_omega, hQMinFits,
    fun tUsed qUsed nw_pause hU hS => ?_⟩
  have hnIO_num : 327680 ≤ nIO := by unfold ramWireMin at hnMin; pm_omega
  have hCoreIneq : ∀ (c_v T_R Q_R : ℕ), 2 * T_R + 16 * Q_R + 64 ≤ ramTime c_v b.q_total nIO →
      tUsed ≤ T_R → qUsed ≤ Q_R → nw_pause ≤ T_R →
      T_A + 2 * tUsed + 16 * qUsed + (17 * (nw_pause / 2) - nw_pause) +
        120 * ((b.q_total + 1) * (nIO + 1)) ≤
      T_A + 4 * ramTime c_v b.q_total nIO + linkOverhead b.q_total nIO + c_v * (nIO + 64) :=
    fun c_v T_R Q_R hTR htU hqU hnw => by
      have hShiftLe : 2 * (17 * (nw_pause / 2) - nw_pause) ≤ 15 * T_R := by
        have := Nat.mul_div_le nw_pause 2; clear * - this hnw; pm_omega
      have hTR2 : 2 * T_R ≤ ramTime c_v b.q_total nIO - 64 := by clear * - hTR; pm_omega
      have hUsed2 : 2 * tUsed + 16 * qUsed ≤ ramTime c_v b.q_total nIO - 64 := by
        clear * - hTR htU hqU; pm_omega
      have hc_nIO : 327744 * c_v ≤ c_v * (nIO + 64) := by
        rw [Nat.mul_comm c_v]; exact Nat.mul_le_mul_right c_v (by clear * - hnIO_num; pm_omega)
      have hq_nIO_pos : 327681 ≤ (b.q_total + 1) * (nIO + 1) := by
        simpa using Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le b.q_total))
          (show 327681 ≤ nIO + 1 by clear * - hnIO_num; pm_omega)
      clear * - hShiftLe hTR2 hUsed2 hc_nIO hq_nIO_pos
      unfold ramTime ramTimeK ramQueryIOK ramTime0 at hTR2 hUsed2 ⊢; unfold linkOverhead; pm_omega
  unfold pqxdhTimeH; dsimp only
  by_cases hCmp : stepCostBudgetRAM S b ≤ stepCostBudgetSplitRAM S b q_off
  · rw [Nat.min_eq_left hCmp]
    exact hCoreIneq _ T_unif _ hUnifB (le_trans hU.1 hTotUnif) hU.2.1 (le_trans hU.2.2 htPreLe)
  · rw [Nat.min_eq_right (Nat.le_of_not_le hCmp)]
    obtain ⟨htS, hqS, hnwS⟩ := hS _ _ rfl rfl
    exact hCoreIneq _ T_split _ hSplitB (le_trans htS hKind2.2.2) hqS (le_trans hnwS hKind2.2.2)

/-! ## 2. Clamped adversary tree (`clampGameAns`), `emitDummy`, and `withQueryCount` -/

section ClampGameAns
variable {ι : Type} {G : OracleSpec ι}
  [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]

/-- Clamp every game-query response `a : G.Range t` exceeding `n` encoded bits to `ans₀ t`. -/
@[expose] def clampGameAns (n : ℕ) (ans₀ : (t : G.Domain) → G.Range t) {α : Type} :
    OracleComp (unifSpec + G) α → OracleComp (unifSpec + G) α
  | .pure x => .pure x
  | .queryBind (.inl u) k => .queryBind (.inl u) fun r => clampGameAns n ans₀ (k r)
  | .queryBind (.inr t) k =>
      .queryBind (.inr t) fun (a : G.Range t) =>
        clampGameAns n ans₀ (k (if (BitCodec.encode a).length ≤ n then a else ans₀ t))

private theorem queryBind_eq_liftM_bind {ι' : Type} {S : OracleSpec ι'} {β : Type}
    (q : S.Domain) (k : S.Range q → OracleComp S β) :
    OracleComp.queryBind q k = (liftM (S.query q) >>= k) := rfl

section WithSig
variable [BitCodec (Σ q : G.Domain, G.Range q)]

theorem clampGameAns_shortAns
    (hSig : ∀ (q : G.Domain) (a : G.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q', G.Range q') = BitCodec.encode q ++ BitCodec.encode a)
    {n : ℕ} {ans₀ : (t : G.Domain) → G.Range t} {dAnsBits : List Bool}
    (hAns₀ : ∀ t : G.Domain, dAnsBits = BitCodec.encode (ans₀ t))
    (hdAnsN : dAnsBits.length ≤ n) (t : G.Domain) (a : G.Range t) :
    ShortAnsAt G (fun _ => n) t (if (BitCodec.encode a).length ≤ n then a else ans₀ t) := by
  unfold ShortAnsAt; dsimp only; rw [hSig, List.length_append]
  split_ifs with hle
  · pm_omega
  · have : (BitCodec.encode (ans₀ t)).length ≤ n := hAns₀ t ▸ hdAnsN; pm_omega

theorem clampGameAns_eqOnAnsAt
    (hSig : ∀ (q : G.Domain) (a : G.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q', G.Range q') = BitCodec.encode q ++ BitCodec.encode a)
    {n : ℕ} {ans₀ : (t : G.Domain) → G.Range t} {α : Type} :
    ∀ (oa₁ oa₂ : OracleComp (unifSpec + G) α),
      eqOnAnsAt (spec := G) (fun _ => n) oa₁ oa₂ →
      eqOnAnsAt (spec := G) (fun _ => n) (clampGameAns n ans₀ oa₁) oa₂
  | .pure _, _, hEq => by obtain rfl := eqOnAnsAt_pure_left hEq; rfl
  | .queryBind (.inl _) k₁, _, hEq => by
      obtain ⟨k₂, rfl, hk⟩ := eqOnAnsAt_queryBind_inl_left hEq
      unfold eqOnAnsAt; simp only [clampGameAns, queryBind_eq_liftM_bind, simulateQ_bind]
      exact bind_congr fun r => clampGameAns_eqOnAnsAt hSig (k₁ r) (k₂ r) (hk r)
  | .queryBind (.inr t) k₁, _, hEq => by
      obtain ⟨k₂, rfl, hk⟩ := eqOnAnsAt_queryBind_inr_left hEq
      unfold eqOnAnsAt; simp only [clampGameAns, queryBind_eq_liftM_bind, simulateQ_bind,
        simulateQ_spec_query]
      change (Subtype.val <$>
          (OracleSpec.query (spec := unifSpec + specAnsAt G (fun _ => n)) (.inr t) :
            OracleComp (unifSpec + specAnsAt G (fun _ => n))
              ((specAnsAt G (fun _ => n)).Range t))) >>= _ =
        (Subtype.val <$>
          (OracleSpec.query (spec := unifSpec + specAnsAt G (fun _ => n)) (.inr t) :
            OracleComp (unifSpec + specAnsAt G (fun _ => n))
              ((specAnsAt G (fun _ => n)).Range t))) >>= _
      simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
      refine bind_congr fun ⟨a, ha⟩ => ?_
      have hle : (BitCodec.encode a).length ≤ n := by
        unfold ShortAnsAt at ha; dsimp only at ha; rw [hSig, List.length_append] at ha; pm_omega
      rw [ite_eq_left_iff.2 fun h => absurd hle h]
      exact clampGameAns_eqOnAnsAt hSig (k₁ a) (k₂ a) (hk a ha)

theorem clampGameAns_isQueryBoundP
    (hSig : ∀ (q : G.Domain) (a : G.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q', G.Range q') = BitCodec.encode q ++ BitCodec.encode a)
    {n : ℕ} {ans₀ : (t : G.Domain) → G.Range t} {dAnsBits : List Bool}
    (hAns₀ : ∀ t : G.Domain, dAnsBits = BitCodec.encode (ans₀ t))
    (hdAnsN : dAnsBits.length ≤ n)
    (P : (unifSpec + G).Domain → Prop) [DecidablePred P] {α : Type} :
    ∀ (oa₁ oa₂ : OracleComp (unifSpec + G) α) {m : ℕ},
      eqOnAnsAt (spec := G) (fun _ => n) oa₁ oa₂ →
      IsQueryBoundP oa₂ P m → IsQueryBoundP (clampGameAns n ans₀ oa₁) P m
  | .pure _, _, _, _, _ => isQueryBoundP_pure _ _ _
  | .queryBind (.inl _) k₁, _, _, hEq, hB => by
      obtain ⟨k₂, rfl, hk⟩ := eqOnAnsAt_queryBind_inl_left hEq
      simp only [clampGameAns, queryBind_eq_liftM_bind, isQueryBoundP_query_bind_iff] at hB ⊢
      exact ⟨hB.1, fun r => clampGameAns_isQueryBoundP hSig hAns₀ hdAnsN P _ _ (hk r) (hB.2 r)⟩
  | .queryBind (.inr t) k₁, _, _, hEq, hB => by
      obtain ⟨k₂, rfl, hk⟩ := eqOnAnsAt_queryBind_inr_left hEq
      simp only [clampGameAns, queryBind_eq_liftM_bind, isQueryBoundP_query_bind_iff] at hB ⊢
      exact ⟨hB.1, fun (a : G.Range t) => clampGameAns_isQueryBoundP hSig hAns₀ hdAnsN P
        _ _ (hk _ (clampGameAns_shortAns hSig hAns₀ hdAnsN t a)) (hB.2 _)⟩

theorem clampGameAns_allGameQueriesFit
    (hSig : ∀ (q : G.Domain) (a : G.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q', G.Range q') = BitCodec.encode q ++ BitCodec.encode a)
    {n : ℕ} {ans₀ : (t : G.Domain) → G.Range t} {dAnsBits : List Bool}
    (hAns₀ : ∀ t : G.Domain, dAnsBits = BitCodec.encode (ans₀ t))
    (hdAnsN : dAnsBits.length ≤ n) {α : Type} :
    ∀ (oa₁ oa₂ : OracleComp (unifSpec + G) α),
      eqOnAnsAt (spec := G) (fun _ => n) oa₁ oa₂ →
      AllGameQueriesFit n oa₂ → AllGameQueriesFit n (clampGameAns n ans₀ oa₁)
  | .pure _, _, _, _ => trivial
  | .queryBind (.inl _) k₁, _, hEq, hFit => by
      obtain ⟨k₂, rfl, hk⟩ := eqOnAnsAt_queryBind_inl_left hEq
      exact fun r => clampGameAns_allGameQueriesFit hSig hAns₀ hdAnsN _ _ (hk r) (hFit r)
  | .queryBind (.inr t) k₁, _, hEq, hFit => by
      obtain ⟨k₂, rfl, hk⟩ := eqOnAnsAt_queryBind_inr_left hEq
      exact ⟨hFit.1, fun (a : G.Range t) => clampGameAns_allGameQueriesFit hSig hAns₀ hdAnsN
        _ _ (hk _ (clampGameAns_shortAns hSig hAns₀ hdAnsN t a)) (hFit.2 _)⟩

theorem clampGameAns_advGameBounded
    (hSig : ∀ (q : G.Domain) (a : G.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q', G.Range q') = BitCodec.encode q ++ BitCodec.encode a)
    {g : GameWireCodec G} {qFuel : ℕ} {counts : Fin 2 → ℕ} {n : ℕ}
    {ans₀ : (t : G.Domain) → G.Range t} {dAnsBits : List Bool}
    (hAns₀ : ∀ t : G.Domain, dAnsBits = BitCodec.encode (ans₀ t))
    (hdAnsN : dAnsBits.length ≤ n) {oa₁ oa₂ : OracleComp (unifSpec + G) Bool}
    (hEq : eqOnAnsAt (spec := G) (fun _ => n) oa₁ oa₂)
    (hB : AdvGameBounded g qFuel counts n oa₂) :
    AdvGameBounded g qFuel counts n (clampGameAns n ans₀ oa₁) :=
  ⟨clampGameAns_isQueryBoundP hSig hAns₀ hdAnsN _ oa₁ oa₂ hEq hB.1,
   fun k => clampGameAns_isQueryBoundP hSig hAns₀ hdAnsN _ oa₁ oa₂ hEq (hB.2.1 k),
   clampGameAns_allGameQueriesFit hSig hAns₀ hdAnsN oa₁ oa₂ hEq hB.2.2⟩

end WithSig
end ClampGameAns

/-- Output decoder of `evalOracleRAM` from a `ramExec` result. -/
@[expose] def decodeAdvRes {r_A : ℕ} (dAOut : Bool) : Option (List Bool × RAMCfg r_A) → Bool
  | some (out, _) => match BitCodec.decode (α := Bool) out with | some (y, _) => y | none => dAOut
  | none => dAOut

/-- Residual `OracleComp` tree of `p_A` from configuration `c_A`. -/
@[expose] def advCompOfCfg {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A : ℕ} (w : ℕ) (p_A : RAMProgram r_A) (dAOut : Bool) (T_A : ℕ) (c_A : RAMCfg r_A) :
    OracleComp (unifSpec + G) Bool :=
  decodeAdvRes dAOut <$> ramExec (spec := G) w p_A T_A c_A

theorem evalOracleRAM_eq_advCompOfCfg {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A : ℕ} (w : ℕ) (p_A : RAMProgram r_A) (dAOut : Bool) (T_A : ℕ)
    {c_A₀ : RAMCfg r_A}
    (hLoad : ramLoad w (RAMSnapshot.empty r_A) (BitCodec.encode ()) = some c_A₀) :
    evalOracleRAM (spec := G) w RAMMacros.none p_A dAOut T_A () =
      advCompOfCfg w p_A dAOut T_A c_A₀ := by
  unfold evalOracleRAM advCompOfCfg
  rw [ramRunPhase_eq_ramExec (spec := G), hLoad, map_eq_bind_pure_comp]
  refine bind_congr fun o => ?_
  rcases o with _ | ⟨out, _⟩
  · rfl
  · dsimp only [Function.comp, decodeAdvRes]; cases BitCodec.decode (α := Bool) out <;> rfl

section ClampAdvSteps
variable {ι : Type} {G : OracleSpec ι}
  [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)] [BitCodec (Σ q : G.Domain, G.Range q)]
  {r_A : ℕ} {w n T_A : ℕ} {ans₀ : (t : G.Domain) → G.Range t}
  {p_A : RAMProgram r_A} {dAOut : Bool}

theorem clampAdvComp_detStep {c_A c_A' : RAMCfg r_A}
    (hSW : ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A = pure (.next c_A'))
    (htLt : c_A.time < T_A) :
    clampGameAns n ans₀ (advCompOfCfg w p_A dAOut T_A c_A) =
      clampGameAns n ans₀ (advCompOfCfg w p_A dAOut T_A c_A') := by
  unfold advCompOfCfg
  rw [NativeRelocCap.ramExec_step (spec := G) w p_A T_A c_A htLt, hSW, pure_bind]

theorem clampAdvComp_randStep {c_A : RAMCfg r_A}
    {s : Fin r_A} {c_A_next : Fin (c_A.data.regs s + 1) → RAMCfg r_A}
    (hSW : ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A =
      ((OracleSpec.query (spec := unifSpec + G) (.inl (c_A.data.regs s)) :
          OracleComp (unifSpec + G) (Fin (c_A.data.regs s + 1))) >>=
        fun v => pure (.next (c_A_next v))))
    (htLt : c_A.time < T_A) :
    clampGameAns n ans₀ (advCompOfCfg w p_A dAOut T_A c_A) =
      OracleComp.queryBind (spec := unifSpec + G) (.inl (c_A.data.regs s))
        fun (v : Fin (c_A.data.regs s + 1)) =>
          clampGameAns n ans₀ (advCompOfCfg w p_A dAOut T_A (c_A_next v)) := by
  have hEx : advCompOfCfg (G := G) w p_A dAOut T_A c_A =
      OracleComp.queryBind (spec := unifSpec + G) (.inl (c_A.data.regs s))
        fun (v : Fin (c_A.data.regs s + 1)) => advCompOfCfg w p_A dAOut T_A (c_A_next v) := by
    unfold advCompOfCfg
    rw [NativeRelocCap.ramExec_step (spec := G) w p_A T_A c_A htLt, hSW, bind_assoc, map_bind]
    simp only [pure_bind]; rfl
  rw [hEx]; rfl

theorem clampAdvComp_haltSite {b : Bool} {rem outBits : List Bool} {c_A c_A' : RAMCfg r_A}
    (hSW : ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A = pure (.halt outBits c_A'))
    (htLt : c_A.time < T_A) (hDec : BitCodec.decode (α := Bool) outBits = some (b, rem)) :
    clampGameAns n ans₀ (advCompOfCfg (G := G) w p_A dAOut T_A c_A) = .pure b := by
  have hEx : advCompOfCfg (G := G) w p_A dAOut T_A c_A = .pure b := by
    unfold advCompOfCfg
    rw [NativeRelocCap.ramExec_step (spec := G) w p_A T_A c_A htLt, hSW, pure_bind,
      map_eq_bind_pure_comp, pure_bind]
    simp only [Function.comp, decodeAdvRes, hDec]; rfl
  rw [hEx]; rfl

theorem clampAdvComp_querySite
    (hSig : ∀ (q : G.Domain) (a : G.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q', G.Range q') = BitCodec.encode q ++ BitCodec.encode a)
    {dAnsBits : List Bool} (hAns₀ : ∀ t : G.Domain, dAnsBits = BitCodec.encode (ans₀ t))
    (hdAnsN : dAnsBits.length ≤ n) {c_A : RAMCfg r_A}
    {ptr len outR outLen : Fin r_A} {gq : G.Domain} {rem : List Bool}
    (hpA : p_A[c_A.pc]? = some (.query ptr len outR outLen))
    (hPreT : c_A.time + 1 + wordsFor w (c_A.data.regs len) ≤ T_A)
    (hFitQ : Fits w (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)))
    (hDec : BitCodec.decode (α := G.Domain)
      (unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)) = some (gq, rem))
    (hShortStep : ∀ ans : G.Range gq, ShortAnsAt G (fun _ => n) gq ans →
      let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')
      let ws := packBits w bits
      Fits w bits.length ∧ Fits w (c_A.data.regs outR + ws.length) ∧
      c_A.time + 1 + wordsFor w (c_A.data.regs len) + ws.length ≤ T_A) :
    let nextCfg : G.Range gq → RAMCfg r_A := fun ans =>
      let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')
      let ws := packBits w bits
      { pc := c_A.pc + 1
        data := ⟨Function.update c_A.data.regs outLen bits.length,
          writeWords c_A.data.mem (c_A.data.regs outR) ws⟩
        time := c_A.time + 1 + wordsFor w (c_A.data.regs len) + ws.length
        queries := c_A.queries + 1
        touched := c_A.touched ∪
          Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)) ∪
          Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length) }
    clampGameAns n ans₀ (advCompOfCfg w p_A dAOut T_A c_A) =
      OracleComp.queryBind (spec := unifSpec + G) (.inr gq) fun (a : G.Range gq) =>
        clampGameAns n ans₀ (advCompOfCfg w p_A dAOut T_A
          (nextCfg (if (BitCodec.encode a).length ≤ n then a else ans₀ gq))) := by
  intro nextCfg
  have hPreT' : c_A.time + (1 + wordsFor w (c_A.data.regs len)) ≤ T_A := by pm_omega
  let rawCont : G.Range gq → OracleComp (unifSpec + G) Bool := fun a =>
    let b := BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q'); let wL := packBits w b
    if Fits w b.length ∧ Fits w (c_A.data.regs outR + wL.length) then
      if c_A.time + 1 + wordsFor w (c_A.data.regs len) + wL.length ≤ T_A
      then advCompOfCfg w p_A dAOut T_A (nextCfg a) else pure dAOut
    else pure dAOut
  have hAdvEq : advCompOfCfg w p_A dAOut T_A c_A =
      OracleComp.queryBind (spec := unifSpec + G) (.inr gq) rawCont := by
    unfold advCompOfCfg
    rw [NativeRelocCap.ramExec_step (spec := G) w p_A T_A c_A (by pm_omega)]
    unfold ramStepWithin ramStep
    simp only [hpA, ramInstrPreCost, hPreT', ↓reduceIte, hFitQ, hDec, bind_assoc, map_bind]
    rw [queryBind_eq_liftM_bind]; refine bind_congr fun (a : G.Range gq) => ?_
    dsimp only [rawCont, nextCfg]
    by_cases h1 : Fits w (BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q')).length ∧
        Fits w (c_A.data.regs outR + (packBits w (BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q'))).length)
    · simp only [h1, and_self, ↓reduceIte]
      by_cases h2 : c_A.time + 1 + wordsFor w (c_A.data.regs len) +
          (packBits w (BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q'))).length ≤ T_A
      · simp [h2, advCompOfCfg, Finset.union_assoc]
      · simp [h2, decodeAdvRes]
    · simp [h1, decodeAdvRes]
  rw [hAdvEq]; dsimp only [clampGameAns]; congr 1; funext (a : G.Range gq)
  obtain ⟨hFB, hFO, hTO⟩ := hShortStep _ (clampGameAns_shortAns hSig hAns₀ hdAnsN gq a)
  change clampGameAns n ans₀ (rawCont _) = _
  dsimp only [rawCont]
  rw [ite_eq_left_iff.2 fun h => absurd ⟨hFB, hFO⟩ h, ite_eq_left_iff.2 fun h => absurd hTO h]

end ClampAdvSteps

private theorem ramStep_halt_words {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w : ℕ} (hw : 0 < w) {p : RAMProgram r} {c : RAMCfg r} {out : List Bool} {c_end : RAMCfg r}
    (hs : RAMStep.halt out c_end ∈ support (ramStep (spec := spec) w RAMMacros.none p c)) :
    1 + wordsFor w out.length ≤ c_end.time := by
  unfold ramStep at hs
  rcases hp : p[c.pc]? with _ | instr
  · simp [hp] at hs
  · rw [hp] at hs
    cases instr with
    | halt ptr len =>
        dsimp only at hs; split_ifs at hs
        · simp only [support_pure, Set.mem_singleton_iff, RAMStep.halt.injEq] at hs
          obtain ⟨rfl, rfl⟩ := hs; rw [unpackWords_length hw]; dsimp only; pm_omega
        · simp at hs
    | const _ _ | bin _ _ _ _ | branch _ _ => dsimp only at hs; split_ifs at hs <;> simp at hs
    | copy _ _ | load _ _ | store _ _ | jump _ => simp at hs
    | rand _ _ =>
        dsimp only at hs; rw [mem_support_bind_iff] at hs
        obtain ⟨_, _, hv⟩ := hs; split_ifs at hv <;> simp at hv
    | query _ _ _ _ =>
        dsimp only at hs; split_ifs at hs
        · split at hs
          · simp at hs
          · rw [mem_support_bind_iff] at hs; obtain ⟨_, _, hv⟩ := hs; split_ifs at hv <;> simp at hv
        · simp at hs
    | «macro» _ _ _ _ _ => dsimp only at hs; split_ifs at hs <;> simp [RAMMacros.none] at hs

private theorem ramRunWithin_halt_words {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxT : ℕ} (hw : 0 < w) {p : RAMProgram r} :
    ∀ (fuel : ℕ) (c : RAMCfg r) (out : List Bool) (c_end : RAMCfg r),
      some (out, c_end) ∈ support (ramRunWithin (spec := spec) w RAMMacros.none p maxT fuel c) →
      1 + wordsFor w out.length ≤ c_end.time
  | 0, _, _, _, h => by simp [ramRunWithin] at h
  | fuel + 1, c, out, c_end, h => by
      simp only [ramRunWithin, mem_support_bind_iff] at h
      obtain ⟨st, hst, hcont⟩ := h
      cases st with
      | fault => simp at hcont
      | next c' => exact ramRunWithin_halt_words hw fuel c' out c_end hcont
      | halt out' c' =>
          simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at hcont
          obtain ⟨rfl, rfl⟩ := hcont; unfold ramStepWithin at hst
          rcases hp : p[c.pc]? with _ | instr
          · simp [hp] at hst
          · simp only [hp] at hst; split_ifs at hst
            · rw [mem_support_bind_iff] at hst; obtain ⟨s, hs0, hs1⟩ := hst
              cases s with
              | next _ => dsimp only at hs1; split_ifs at hs1 <;> simp at hs1
              | fault => simp at hs1
              | halt o' c'' =>
                  dsimp only at hs1; split_ifs at hs1
                  · simp only [support_pure, Set.mem_singleton_iff, RAMStep.halt.injEq] at hs1
                    obtain ⟨rfl, rfl⟩ := hs1; exact ramStep_halt_words hw hs0
                  · simp at hs1
            · simp at hst

/-- Convert `UnboundedAssembly.RAMPhaseHaltsAt` directly into `NativePhaseReloc.ramRunHaltsAt`
with `1 + wordsFor w out.length ≤ T` recorded in the postcondition. -/
theorem ramPhaseHaltsAt_to_ramRunHaltsAt {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w T Q S bankSize : ℕ} {ansW : spec.Domain → ℕ}
    {p : RAMProgram r} {post : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool}
    (hw : 0 < w)
    (hNE : NativePhaseReloc.ShortAnsNonemptyAt spec ansW)
    (hHalts : RAMPhaseHaltsAt spec w RAMMacros.none p T Q S ansW post snap bs)
    (hAddr : ∀ out snap', post out snap' → ∀ a ∈ snap'.touched, a < bankSize) :
    ∃ c₀ : RAMCfg r,
      ramLoad w snap bs = some c₀ ∧ c₀.time = 0 ∧ c₀.queries = 0 ∧
      NativePhaseReloc.ramRunHaltsAt spec w p T Q S ansW
        (fun s => ∀ a ∈ s, a < bankSize)
        (fun out snap' => post out snap' ∧ 1 + wordsFor w out.length ≤ T) T c₀ := by
  rcases hL : ramLoad w snap bs with _ | c₀
  · exfalso
    obtain ⟨o₀, ho₀⟩ := NativePhaseReloc.supportAnsAt_nonempty hNE
      (ramRunPhase (spec := spec) w RAMMacros.none p T snap bs)
    obtain ⟨_, _, hEq, -⟩ := hHalts o₀ ho₀
    simp [ramRunPhase, hL] at ho₀; subst ho₀; cases hEq
  · obtain ⟨_, hc0_t, hc0_q, _⟩ := ramLoad_eq_fields hL
    refine ⟨c₀, rfl, hc0_t, hc0_q,
      NativePhaseReloc.ramRunHaltsAt_of_supportAnsAt spec hNE
        (fun hsub hm a ha => hm a (hsub ha)) fun o ho => ?_⟩
    obtain ⟨out, c_end, rfl, ht, hq, hs, hp⟩ := hHalts o
      (by simpa [ramRunPhase, hL] using (show o ∈ supportAnsAt (spec := spec) ansW
        (ramRunWithin (spec := spec) w RAMMacros.none p T T c₀) from ho))
    have hSub := NativePhaseReloc.supportAnsAt_subset_support ansW _ ho
    exact ⟨out, c_end, rfl, ht, hq, hs, ⟨hp, le_trans (ramRunWithin_halt_words hw T c₀ _ _ hSub) ht⟩,
      hAddr out ⟨c_end.data, c_end.touched⟩ hp⟩

section WithQueryCount

variable {ι : Type} {S spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

/-- Dummy `specAnsAt` query emitter used as `W_exit` in relocated-phase coupling. -/
@[expose] def emitDummy (ansBudget : spec.Domain → ℕ) (q₀ : spec.Domain) :
    ℕ → OracleComp (unifSpec + specAnsAt spec ansBudget) Unit
  | 0 => pure ()
  | m + 1 =>
      liftM ((unifSpec + specAnsAt spec ansBudget).query (.inr q₀)) >>=
        fun _ => emitDummy ansBudget q₀ m

theorem isQueryBoundP_emitDummy_iff {ansBudget : spec.Domain → ℕ} {q₀ : spec.Domain}
    (u₀ : (specAnsAt spec ansBudget).Range q₀) :
    ∀ (m B : ℕ),
      IsQueryBoundP (emitDummy ansBudget q₀ m)
        (fun t => liftPred (clsPredOne 0) t = true) B ↔ m ≤ B
  | 0, _ => by simp [emitDummy]
  | m + 1, B => by
      dsimp only [emitDummy]; rw [isQueryBoundP_query_bind_iff]
      have hPred : liftPred (clsPredOne 0)
          (Sum.inr q₀ : (unifSpec + specAnsAt spec ansBudget).Domain) = true := rfl
      simp only [hPred, not_true_eq_false, false_or, ↓reduceIte]
      exact ⟨fun ⟨hPos, hAll⟩ => by
          have := (isQueryBoundP_emitDummy_iff u₀ m (B - 1)).1 (hAll u₀); pm_omega,
        fun hle => ⟨by pm_omega, fun _ => (isQueryBoundP_emitDummy_iff u₀ m (B - 1)).2 (by pm_omega)⟩⟩

/-- Instrument an `OracleComp (unifSpec + S)` computation with its exact `.inr` query count. -/
@[expose] def withQueryCount {α : Type} :
    OracleComp (unifSpec + S) α → OracleComp (unifSpec + S) (α × ℕ)
  | .pure x => .pure (x, 0)
  | .queryBind (.inl u) k => .queryBind (.inl u) fun r => withQueryCount (k r)
  | .queryBind (.inr q) k =>
      .queryBind (.inr q) fun a => (fun p => (p.1, p.2 + 1)) <$> withQueryCount (k a)

theorem fst_map_withQueryCount {α : Type} :
    ∀ (M : OracleComp (unifSpec + S) α), Prod.fst <$> withQueryCount M = M
  | .pure _ => rfl
  | .queryBind (.inl _) k => by
      simp only [withQueryCount, queryBind_eq_liftM_bind, map_bind]
      exact bind_congr fun r => fst_map_withQueryCount (k r)
  | .queryBind (.inr _) k => by
      simp only [withQueryCount, queryBind_eq_liftM_bind, map_bind, Functor.map_map]
      exact bind_congr fun a => fst_map_withQueryCount (k a)

theorem withQueryCount_bind {α β : Type} :
    ∀ (M : OracleComp (unifSpec + S) α) (N : α → OracleComp (unifSpec + S) β),
      withQueryCount (M >>= N) =
        (withQueryCount M >>= fun p => (fun q => (q.1, p.2 + q.2)) <$> withQueryCount (N p.1))
  | .pure _, _ => by simp [withQueryCount]
  | .queryBind (.inl _) k, N => by
      change withQueryCount (OracleComp.queryBind (.inl _) fun r => k r >>= N) = _
      simp only [withQueryCount, queryBind_eq_liftM_bind, bind_assoc]
      exact bind_congr fun r => withQueryCount_bind (k r) N
  | .queryBind (.inr _) k, N => by
      change withQueryCount (OracleComp.queryBind (.inr _) fun a => k a >>= N) = _
      simp only [withQueryCount, queryBind_eq_liftM_bind, bind_assoc, bind_map_left]
      refine bind_congr fun a => ?_
      rw [withQueryCount_bind (k a) N, map_bind]
      refine bind_congr fun p => ?_
      rw [Functor.map_map]
      exact congrArg (· <$> _) (funext fun _ => Prod.ext rfl (by pm_omega))

/-- Residual `IsQueryBoundP` extraction along any `(o, k) ∈ support (withQueryCount M)`. -/
theorem isQueryBoundP_of_withQueryCount {α β : Type} :
    ∀ (M : OracleComp (unifSpec + S) α) (N : α → OracleComp (unifSpec + S) β) {B o k},
      (o, k) ∈ support (withQueryCount M) →
      IsQueryBoundP (M >>= N) (fun t => t.isRight = true) B →
      k ≤ B ∧ IsQueryBoundP (N o) (fun t => t.isRight = true) (B - k)
  | .pure x, _, B, o, k, hMem, hQB => by
      change (o, k) ∈ support (pure (x, 0)) at hMem
      simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hMem
      obtain ⟨rfl, rfl⟩ := hMem; exact ⟨Nat.zero_le B, by simpa using hQB⟩
  | .queryBind (.inl _) mx, N, _, _, _, hMem, hQB => by
      simp only [withQueryCount, queryBind_eq_liftM_bind, support_bind, Set.mem_iUnion] at hMem
      rw [queryBind_eq_liftM_bind, bind_assoc, isQueryBoundP_query_bind_iff] at hQB
      simp only [Sum.isRight_inl, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte,
        true_and] at hQB
      obtain ⟨r, _, hSub⟩ := hMem; exact isQueryBoundP_of_withQueryCount (mx r) N hSub (hQB r)
  | .queryBind (.inr _) mx, N, B, _, _, hMem, hQB => by
      simp only [withQueryCount, queryBind_eq_liftM_bind, support_bind, Set.mem_iUnion] at hMem
      rw [queryBind_eq_liftM_bind, bind_assoc, isQueryBoundP_query_bind_iff] at hQB
      simp only [Sum.isRight_inr, not_true_eq_false, false_or, ↓reduceIte] at hQB
      obtain ⟨a, _, hSubMap⟩ := hMem; rw [support_map, Set.mem_image] at hSubMap
      obtain ⟨⟨o', k'⟩, hSub, hPair⟩ := hSubMap; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPair
      obtain ⟨hkLe, hRes⟩ := isQueryBoundP_of_withQueryCount (mx a) N hSub (hQB.2 a)
      exact ⟨by pm_omega, by simpa [show B - 1 - k' = B - (k' + 1) by pm_omega] using hRes⟩

@[simp] private theorem withQueryCount_pure {α : Type} (x : α) :
    withQueryCount (pure x : OracleComp (unifSpec + S) α) = pure (x, 0) := rfl

private theorem ramStep_withQueryCount {r w maxT : ℕ} {p : RAMProgram r}
    {ansBudget : spec.Domain → ℕ} {c : RAMCfg r} {st : RAMStep r} {k : ℕ}
    (h : (st, k) ∈ support
      (withQueryCount (simulateQ (restrictAnsAt (spec := spec) ansBudget)
        (ramStepWithin (spec := spec) w RAMMacros.none maxT p c)))) :
    (∀ c', st = .next c' → c'.queries = c.queries + k) ∧
    (∀ out c', st = .halt out c' → c'.queries = c.queries + k) := by
  unfold ramStepWithin at h
  rcases hp : p[c.pc]? with _ | instr
  · simp [hp] at h; rcases h with ⟨rfl, rfl⟩; simp
  · simp only [hp] at h; split_ifs at h
    · rw [simulateQ_bind, withQueryCount_bind] at h
      simp only [support_bind, Set.mem_iUnion, support_map, Set.mem_image] at h
      obtain ⟨⟨s, k₁⟩, hs, ⟨⟨st', k₂⟩, hst', hEq⟩⟩ := h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      have hStep : (∀ c', s = .next c' → c'.queries = c.queries + k₁) ∧
          (∀ out c', s = .halt out c' → c'.queries = c.queries + k₁) := by
        unfold ramStep at hs; rw [hp] at hs
        cases instr with
        | const _ _ | bin _ _ _ _ | branch _ _ | halt _ _ =>
            dsimp only at hs; split_ifs at hs <;> (simp at hs; rcases hs with ⟨rfl, rfl⟩; simp)
        | copy _ _ | load _ _ | store _ _ | jump _ =>
            simp at hs; rcases hs with ⟨rfl, rfl⟩; simp
        | «macro» _ _ _ _ _ =>
            dsimp only at hs
            split_ifs at hs <;> (simp [RAMMacros.none] at hs; rcases hs with ⟨rfl, rfl⟩; simp)
        | rand d src =>
            simp only [simulateQ_bind, withQueryCount_bind, support_bind, Set.mem_iUnion,
              support_map, Set.mem_image] at hs
            obtain ⟨⟨v, kv⟩, hv, ⟨⟨s', ks⟩, hs', hE⟩⟩ := hs
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hE
            rw [show simulateQ (restrictAnsAt (spec := spec) ansBudget)
                (query (spec := unifSpec + spec) (Sum.inl (c.data.regs src))) =
              OracleComp.queryBind (spec := unifSpec + specAnsAt spec ansBudget)
                (.inl (c.data.regs src)) pure by
                rw [simulateQ_HasQuery_query]; rfl] at hv
            simp [withQueryCount] at hv; subst hv
            split_ifs at hs' <;> (simp at hs'; rcases hs' with ⟨rfl, rfl⟩; simp)
        | query ptr len outR outLen =>
            dsimp only at hs; split_ifs at hs
            · rcases hDec : BitCodec.decode (α := spec.Domain)
                (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with _ | ⟨q, _⟩
              · rw [hDec] at hs; simp at hs; rcases hs with ⟨rfl, rfl⟩; simp
              · rw [hDec] at hs
                simp only [simulateQ_bind, withQueryCount_bind, support_bind, Set.mem_iUnion,
                  support_map, Set.mem_image] at hs
                obtain ⟨⟨ans, ka⟩, ha, ⟨⟨s', ks⟩, hs', hE⟩⟩ := hs
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj hE
                rw [show simulateQ (restrictAnsAt (spec := spec) ansBudget)
                    (query (spec := unifSpec + spec) (Sum.inr q)) =
                  OracleComp.queryBind (.inr q) (fun u => pure u.1) by
                    rw [simulateQ_HasQuery_query]; dsimp [restrictAnsAt]
                    rw [map_eq_bind_pure_comp]; rfl] at ha
                simp [withQueryCount] at ha; obtain ⟨_, _, rfl⟩ := ha
                split_ifs at hs' <;> (simp at hs'; rcases hs' with ⟨rfl, rfl⟩; simp)
            · simp at hs; rcases hs with ⟨rfl, rfl⟩; simp
      cases s with
      | fault => simp at hst'; rcases hst' with ⟨rfl, rfl⟩; simp
      | next c₁ =>
          dsimp only at hst'; split_ifs at hst' <;> (simp at hst'; rcases hst' with ⟨rfl, rfl⟩)
          · exact ⟨fun _ h => by cases h; simpa using hStep.1 c₁ rfl, fun _ _ h => by cases h⟩
          · simp
      | halt o₁ c₁ =>
          dsimp only at hst'; split_ifs at hst' <;> (simp at hst'; rcases hst' with ⟨rfl, rfl⟩)
          · exact ⟨(fun _ h => by cases h), fun _ _ h => by cases h; simpa using hStep.2 o₁ c₁ rfl⟩
          · simp
    · simp at h; rcases h with ⟨rfl, rfl⟩; simp

theorem ramRunWithin_withQueryCount {r w maxT : ℕ} {p : RAMProgram r}
    {ansBudget : spec.Domain → ℕ} :
    ∀ (fuel : ℕ) (c : RAMCfg r) (out : List Bool) (c_end : RAMCfg r) (k : ℕ),
      (some (out, c_end), k) ∈ support
        (withQueryCount (simulateQ (restrictAnsAt (spec := spec) ansBudget)
          (ramRunWithin (spec := spec) w RAMMacros.none p maxT fuel c))) →
      c_end.queries = c.queries + k
  | 0, _, _, _, _, h => by simp [ramRunWithin] at h
  | fuel + 1, c, out, c_end, k, h => by
      simp only [ramRunWithin, simulateQ_bind, withQueryCount_bind, support_bind, Set.mem_iUnion,
        support_map, Set.mem_image] at h
      obtain ⟨⟨st, k₁⟩, hst, ⟨⟨res, k₂⟩, hres, hEq⟩⟩ := h
      obtain ⟨rfl, _⟩ := Prod.mk.inj hEq
      have hStep := ramStep_withQueryCount hst
      cases st with
      | fault => simp at hres
      | halt _ _ => simp at hres; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hres; have := hStep.2 out c_end rfl; pm_omega
      | next c' =>
          have := hStep.1 c' rfl
          have := ramRunWithin_withQueryCount fuel c' out c_end k₂ hres; pm_omega

private theorem isQueryBoundP_bind_sub_count {α β : Type}
    {G : α → ℕ → OracleComp (unifSpec + S) β}
    (hG : ∀ x m, IsQueryBoundP (G x m) (fun t => t.isRight = true) m) :
    ∀ (M : OracleComp (unifSpec + S) α) {F : α → ℕ} (cap₀ : ℕ),
      (∀ x, (∀ m₁ m₂, G x m₁ = G x m₂) ∨ ∀ k, (x, k) ∈ support (withQueryCount M) → F x = k) →
      IsQueryBoundP M (fun t => t.isRight = true) cap₀ →
      IsQueryBoundP (M >>= fun x => G x (cap₀ - F x)) (fun t => t.isRight = true) cap₀
  | .pure x, F, cap₀, hF, _ => by
      change IsQueryBoundP (G x (cap₀ - F x)) _ cap₀
      rcases hF x with hC | hEq
      · rw [hC (cap₀ - F x) cap₀]; exact hG x cap₀
      · rw [hEq 0 (by change (x, 0) ∈ support (pure (x, 0)); simp), Nat.sub_zero]; exact hG x cap₀
  | .queryBind (.inl _) mx, F, cap₀, hF, hQB => by
      rw [queryBind_eq_liftM_bind] at hQB ⊢
      rw [bind_assoc, isQueryBoundP_query_bind_iff]; rw [isQueryBoundP_query_bind_iff] at hQB
      simp only [Sum.isRight_inl, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte,
        true_and] at hQB ⊢
      intro r
      exact isQueryBoundP_bind_sub_count hG (mx r) cap₀ (fun x => (hF x).imp_right fun hEq k hxk =>
        hEq k (by simp only [withQueryCount, queryBind_eq_liftM_bind, support_bind, Set.mem_iUnion]
                  exact ⟨r, by simp, hxk⟩)) (hQB r)
  | .queryBind (.inr _) mx, F, cap₀, hF, hQB => by
      rw [queryBind_eq_liftM_bind] at hQB ⊢
      rw [bind_assoc, isQueryBoundP_query_bind_iff]; rw [isQueryBoundP_query_bind_iff] at hQB
      simp only [Sum.isRight_inr, not_true_eq_false, false_or, ↓reduceIte] at hQB ⊢
      refine ⟨hQB.1, fun a => ?_⟩
      have hLift : ∀ {x k}, (x, k) ∈ support (withQueryCount (mx a)) →
          (x, k + 1) ∈ support (withQueryCount (.queryBind (.inr _) mx)) := fun hxk => by
        simp only [withQueryCount, queryBind_eq_liftM_bind, support_bind, Set.mem_iUnion,
          support_map, Set.mem_image]
        exact ⟨a, by simp, (_, _), hxk, rfl⟩
      have hSub := isQueryBoundP_bind_sub_count hG (mx a) (F := fun x => F x - 1) (cap₀ - 1)
        (fun x => (hF x).imp_right fun hEq k hxk => by have := hEq (k + 1) (hLift hxk); pm_omega)
        (hQB.2 a)
      refine (OracleComp.bind_congr_of_forall_mem_support (mx a) fun x hx => ?_) ▸ hSub
      rcases hF x with hC | hEq
      · exact hC _ _
      · have hImg : x ∈ Prod.fst '' support (withQueryCount (mx a)) := by
          rw [← support_map, fst_map_withQueryCount]; exact hx
        obtain ⟨⟨x, k⟩, hxk, rfl⟩ := hImg
        have hFk := hEq (k + 1) (hLift hxk); congr 1; pm_omega

private theorem isQueryBoundP_congr_pred {α : Type} {P Q : S.Domain → Prop}
    [DecidablePred P] [DecidablePred Q] (hPQ : ∀ t, P t ↔ Q t) :
    ∀ (oa : OracleComp S α) {B : ℕ}, IsQueryBoundP oa P B ↔ IsQueryBoundP oa Q B
  | .pure _, _ => Iff.rfl
  | .queryBind t mx, _ => by
      rw [queryBind_eq_liftM_bind, isQueryBoundP_query_bind_iff, isQueryBoundP_query_bind_iff]
      by_cases hPt : P t
      · simp only [hPt, (hPQ t).1 hPt, ↓reduceIte]
        exact and_congr Iff.rfl (forall_congr' fun u => isQueryBoundP_congr_pred hPQ (mx u))
      · simp only [hPt, mt (hPQ t).2 hPt, ↓reduceIte]
        exact and_congr Iff.rfl (forall_congr' fun u => isQueryBoundP_congr_pred hPQ (mx u))

theorem isQueryBoundP_phaseRemComp_emitDummy {r w maxT : ℕ} {p : RAMProgram r}
    {ansBudget : spec.Domain → ℕ} (q₀ : spec.Domain) (u₀ : (specAnsAt spec ansBudget).Range q₀)
    (c : RAMCfg r) (cap₀ : ℕ)
    (hQB : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := spec) ansBudget) (ramExec (spec := spec) w p maxT c))
      (fun t => t.isRight = true) cap₀) :
    IsQueryBoundP
      (phaseRemComp w p maxT ansBudget
        (fun _ c_end => emitDummy ansBudget q₀ (cap₀ - (c_end.queries - c.queries))) c)
      (fun t => liftPred (clsPredOne 0) t = true) cap₀ := by
  have hPred : ∀ t : (unifSpec + specAnsAt spec ansBudget).Domain,
      (liftPred (clsPredOne 0) t = true) ↔ (t.isRight = true) := fun t => by cases t <;> rfl
  rw [isQueryBoundP_congr_pred hPred]; unfold phaseRemComp
  let G : Option (List Bool × RAMCfg r) → ℕ →
      OracleComp (unifSpec + specAnsAt spec ansBudget) (Option Unit)
    | some _, m => some <$> emitDummy ansBudget q₀ m
    | none, _ => pure none
  let F : Option (List Bool × RAMCfg r) → ℕ | some (_, c_end) => c_end.queries - c.queries | none => 0
  have hG : ∀ o m, IsQueryBoundP (G o m) (fun t => t.isRight = true) m := fun o m => by
    cases o with
    | none => simp [G]
    | some _ =>
        dsimp only [G]; rw [OracleComp.isQueryBoundP_map_iff, ← isQueryBoundP_congr_pred hPred]
        exact (isQueryBoundP_emitDummy_iff u₀ m m).2 le_rfl
  refine (OracleComp.bind_congr_of_forall_mem_support _ fun o _ => ?_) ▸
    isQueryBoundP_bind_sub_count hG
      (simulateQ (restrictAnsAt (spec := spec) ansBudget) (ramExec (spec := spec) w p maxT c))
      (F := F) cap₀ (fun o' => ?_) hQB
  · cases o <;> rfl
  · cases o' with
    | none => exact Or.inl fun _ _ => rfl
    | some oc =>
        exact Or.inr fun k hok => by
          have := ramRunWithin_withQueryCount (maxT - c.time) c oc.1 oc.2 k hok; dsimp [F]; pm_omega

end WithQueryCount

/-! ## 3. Deterministic glue segment `_exec` lemmas (Stage 1 & Stage 2) -/

/-- Bundled system registers and bank-1 `snap_R` state invariant shared across `GlueExec` and
`TransducerLink2Coupling`. -/
structure SysBankInv (P : Link2Params) (R : TwoStageRAMTransducer) {r_A : ℕ}
    (snap_R : RAMSnapshot R.r) (c : RAMCfg (linkRegs R.r (r_A + 2))) : Prop where
  zero : c.data.regs regZero = 0
  one : c.data.regs regOne = 1
  w : c.data.regs regW = P.w
  bank : c.data.regs regBank = P.bankBase
  bankSz : c.data.regs regBankSz = P.bankSize
  caps : ∀ j : Fin 4, Fits P.w (c.data.regs (capReg j))
  regsR : ∀ i : Fin R.r, c.data.regs (fR i) = snap_R.data.regs i
  memR : ∀ a < P.bankSize, c.data.mem (P.bankBase + a) = snap_R.data.mem a

section GlueHelpers

local macro "l2_nm" : tactic => `(tactic| fast_ram_not_mem [regAbortPtr, regAbortLen, embA2])
local macro "l2_ne" : tactic => `(tactic| fast_ram_ne [regAbortPtr, regAbortLen, embA2])
local macro "l2_sub" h:ident : tactic =>
  `(tactic| (clear * - $h; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at $h ⊢; tauto))

private theorem PrimLink2Layout.memFacts {P : Link2Params} {r_A : ℕ} {p_A : RAMProgram r_A}
    (hL : PrimLink2Layout P p_A) :
    2 ≤ P.w ∧ 2 ^ 64 ≤ 2 ^ P.w ∧ 2 ≤ P.saveWords ∧ 4 * P.saveWords + 16 < P.bankSize ∧
    P.bankBase = P.bankSize ∧ P.ioOutBase = P.bankBase + P.bankSize ∧
    P.qSaveBase = P.ioOutBase + P.bankSize ∧ P.bSaveBase = P.qSaveBase + P.saveWords ∧
    P.x2SaveBase = P.bSaveBase + 2 ∧ P.saveBase = P.x2SaveBase + P.saveWords ∧
    P.abortOutBase = P.saveBase + P.saveWords ∧ P.memTop = P.abortOutBase + 2 ∧
    P.memTop < 2 ^ P.w :=
  ⟨by have := hL.hw64; pm_omega, Nat.pow_le_pow_right (by decide) hL.hw64,
   by dsimp [Link2Params.saveWords]; pm_omega, hL.hSaveLtBank,
   hL.hBankBaseEq.trans hL.hBankSzEq.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hL.hMemTopFits⟩

private theorem PrimLink2Layout.fits_le {P : Link2Params} {r_A : ℕ} {p_A : RAMProgram r_A}
    (hL : PrimLink2Layout P p_A) {x : ℕ} (hx : x ≤ P.memTop) : Fits P.w x := by
  have := hL.hMemTopFits; unfold Fits at this ⊢; pm_omega

private theorem PrimLink2Layout.fits_small {P : Link2Params} {r_A : ℕ} {p_A : RAMProgram r_A}
    (hL : PrimLink2Layout P p_A) {x : ℕ} (hx : x < 2 ^ 64) : Fits P.w x := by
  have hF := hL.memFacts; unfold Fits; pm_omega

private theorem PrimLink2Layout.fits_nAns1 {P : Link2Params} {r_A : ℕ} {p_A : RAMProgram r_A}
    (hL : PrimLink2Layout P p_A) : Fits P.w (P.nAns + 1) := by
  rw [hL.hNAnsEq]; have := hL.hnMax; unfold ramWireMax at this; exact hL.fits_small (by pm_omega)

private theorem capReg_fits4 {r_R r_A w : ℕ} {regs : Fin (linkRegs r_R (r_A + 2)) → ℕ}
    (h0 : Fits w (regs regCap0)) (h1 : Fits w (regs regCap1))
    (h2 : Fits w (regs regCap2)) (h3 : Fits w (regs regCap3)) :
    ∀ j : Fin 4, Fits w (regs (capReg j)) := fun ⟨j, hj⟩ => by
  match j, hj with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | _ + 4, hj => pm_omega

private theorem copyMemRange_out {m : ℕ → ℕ} {s d n a : ℕ} (h : a < d ∨ d + n ≤ a) :
    copyMemRange m s d n a = m a := by
  dsimp only [copyMemRange]; exact ite_eq_right_iff.2 fun _ => by pm_omega

private theorem copyMemRange_in {m : ℕ → ℕ} {s d n a : ℕ} (h1 : d ≤ a) (h2 : a < d + n) :
    copyMemRange m s d n a = m (s + (a - d)) := by
  dsimp only [copyMemRange]; exact ite_eq_left_iff.2 fun h => absurd ⟨h1, h2⟩ h

private theorem zeroMemRange_out {m : ℕ → ℕ} {d n a : ℕ} (h : a < d ∨ d + n ≤ a) :
    zeroMemRange m d n a = m a := by
  dsimp only [zeroMemRange]; exact ite_eq_right_iff.2 fun _ => by pm_omega

private theorem bank0_write_congr {m₁ m₂ : ℕ → ℕ} {base B : ℕ} {ws : List ℕ} {a : ℕ}
    (hLo : ∀ x < B, m₁ x = m₂ x) (ha : a < B) :
    writeWords m₁ base ws a = writeWords m₂ base ws a := by
  by_cases hIn : base ≤ a ∧ a < base + ws.length
  · have h1 := writeWords_in m₁ base ws (a - base) (by pm_omega)
    have h2 := writeWords_in m₂ base ws (a - base) (by pm_omega)
    rw [Nat.add_sub_cancel' hIn.1] at h1 h2; exact h1.trans h2.symm
  · rw [writeWords_out _ _ _ a (by pm_omega), writeWords_out _ _ _ a (by pm_omega)]; exact hLo a ha

private theorem bank1_load_congr {m₁ m₂ : ℕ → ℕ} {bankBase a : ℕ} {ws : List ℕ}
    (hOut : a ≥ ws.length → m₁ (bankBase + a) = m₂ a) :
    writeWords m₁ bankBase ws (bankBase + a) = writeWords m₂ 0 ws a := by
  by_cases haL : a < ws.length
  · have h2 := writeWords_in m₂ 0 ws a haL; rw [Nat.zero_add] at h2
    exact (writeWords_in m₁ bankBase ws a haL).trans h2.symm
  · rw [writeWords_out _ bankBase _ (bankBase + a) (Or.inr (by pm_omega)),
      writeWords_out _ 0 _ a (Or.inr (by pm_omega))]
    exact hOut (by pm_omega)

private theorem progAt_right {r : ℕ} {p a b : RAMProgram r} {off off' : ℕ}
    (h : ProgAt p off (a ++ b)) (hEq : off + a.length = off') : ProgAt p off' b :=
  hEq ▸ (ProgAt.split_append h).2

private theorem tc_ins {t s : Finset ℕ} {a m : ℕ} (ha : a < m) (hs : s ⊆ t ∪ Finset.Ico 0 m) :
    insert a s ⊆ t ∪ Finset.Ico 0 m :=
  Finset.insert_subset_iff.2 ⟨Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨Nat.zero_le _, ha⟩), hs⟩

private theorem tc_union_ico {t s : Finset ℕ} {a b m : ℕ} (hb : b ≤ m)
    (hs : s ⊆ t ∪ Finset.Ico 0 m) : s ∪ Finset.Ico a b ⊆ t ∪ Finset.Ico 0 m :=
  Finset.union_subset hs fun _ hx =>
    Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨Nat.zero_le _, by rw [Finset.mem_Ico] at hx; pm_omega⟩)

private theorem tc_trans {t₁ t₂ t₃ : Finset ℕ} {m : ℕ}
    (h₁ : t₂ ⊆ t₁ ∪ Finset.Ico 0 m) (h₂ : t₃ ⊆ t₂ ∪ Finset.Ico 0 m) :
    t₃ ⊆ t₁ ∪ Finset.Ico 0 m :=
  h₂.trans (Finset.union_subset h₁ Finset.subset_union_right)

private theorem tc0_ins {s : Finset ℕ} {a m : ℕ} (ha : a < m) (hs : s ⊆ Finset.Ico 0 m) :
    insert a s ⊆ Finset.Ico 0 m :=
  Finset.insert_subset_iff.2 ⟨Finset.mem_Ico.2 ⟨Nat.zero_le _, ha⟩, hs⟩

private theorem tc0_union_ico {s : Finset ℕ} {a b m : ℕ} (hb : b ≤ m)
    (hs : s ⊆ Finset.Ico 0 m) : s ∪ Finset.Ico a b ⊆ Finset.Ico 0 m :=
  Finset.union_subset hs fun _ hx =>
    Finset.mem_Ico.2 ⟨Nat.zero_le _, by rw [Finset.mem_Ico] at hx; pm_omega⟩

private theorem SysBankInv.phaseRel_of_fr {P : Link2Params} {R : TwoStageRAMTransducer} {r_A : ℕ}
    {snap_R : RAMSnapshot R.r} {bs : List Bool} {c_R0 : RAMCfg R.r}
    {c c' : RAMCfg (linkRegs R.r (r_A + 2))} {bad : List (Fin (linkRegs R.r (r_A + 2)))}
    (hS : SysBankInv P R snap_R c) (hLoadR : ramLoad P.w snap_R bs = some c_R0)
    (hFr : ∀ rg, rg ∉ bad → c'.data.regs rg = c.data.regs rg)
    (hMem : ∀ a < P.bankSize, c'.data.mem (P.bankBase + a) = c_R0.data.mem a)
    (hZ : regZero ∉ bad := by fast_ram_not_mem [regAbortPtr, regAbortLen, embA2])
    (h1 : regOne ∉ bad := by fast_ram_not_mem [regAbortPtr, regAbortLen, embA2])
    (hB : regBank ∉ bad := by fast_ram_not_mem [regAbortPtr, regAbortLen, embA2])
    (hBS : regBankSz ∉ bad := by fast_ram_not_mem [regAbortPtr, regAbortLen, embA2])
    (hC : ∀ j : Fin 4, capReg j ∉ bad := by intro _; fast_ram_not_mem [regAbortPtr, regAbortLen, embA2])
    (hR : ∀ i : Fin R.r, fR i ∉ bad := by intro _; fast_ram_not_mem [regAbortPtr, regAbortLen, embA2]) :
    PhaseRel P.w P.bankBase P.bankSize c_R0 c' := by
  obtain ⟨_, _, _, hcR_regs, _, _⟩ := ramLoad_eq_fields hLoadR
  exact ⟨(hFr _ hZ).trans hS.zero, (hFr _ h1).trans hS.one, (hFr _ hB).trans hS.bank,
    (hFr _ hBS).trans hS.bankSz, fun j => by rw [hFr _ (hC j)]; exact hS.caps j,
    fun i => by rw [hFr _ (hR i), hS.regsR i, hcR_regs i], hMem⟩

private theorem unpackWords_packBool_bSave {P : Link2Params} {r_A : ℕ} {p_A : RAMProgram r_A}
    (hL : PrimLink2Layout P p_A) {mem : ℕ → ℕ} {ptr len : ℕ} {b : Bool} {rem : List Bool}
    (hDec : BitCodec.decode (α := Bool) (unpackWords P.w mem ptr len) = some (b, rem)) :
    unpackWords P.w (writeWords mem P.bSaveBase [mem ptr &&& 1]) P.bSaveBase 1 = [b] := by
  have hF := hL.memFacts
  obtain ⟨_, _, hBitPack⟩ := unpackWords_head_of_decode_bool hF.1 mem ptr len hDec
  change unpackWords P.w (writeWords mem P.bSaveBase [mem ptr &&& 1]) P.bSaveBase [b].length = [b]
  rw [show [mem ptr &&& 1] = packBits P.w [b] from hBitPack]
  exact unpackWords_writeWords_packBits (by pm_omega) mem P.bSaveBase [b]

end GlueHelpers

section GlueExec

local macro "l2_nm" : tactic => `(tactic| fast_ram_not_mem [regAbortPtr, regAbortLen, embA2])
local macro "l2_ne" : tactic => `(tactic| fast_ram_ne [regAbortPtr, regAbortLen, embA2])
local macro "l2_sub" h:ident : tactic =>
  `(tactic| (clear * - $h; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at $h ⊢; tauto))

variable {ιW : Type} {W : OracleSpec ιW}
  [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
  {P : Link2Params} {R : TwoStageRAMTransducer} {r_A : ℕ} {p_A : RAMProgram r_A} {maxTime : ℕ}

/-! ### Specialized gadget execution wrappers for `GlueExec` -/

private theorem wcw_exec {p : RAMProgram (linkRegs R.r (r_A + 2))} (hL : PrimLink2Layout P p_A)
    (bs : List Bool) (dst basePC : ℕ) (c : RAMCfg (linkRegs R.r (r_A + 2)))
    (hProg : ProgAt p basePC (writeConstWordsCode regTmp1 regTmp2 dst (packBits P.w bs)))
    (hFit : dst + (packBits P.w bs).length ≤ P.memTop) (hpc : c.pc = basePC)
    (hTime : c.time + 3 * (packBits P.w bs).length ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs R.r (r_A + 2)),
      ramExec (spec := W) P.w p maxTime c = ramExec (spec := W) P.w p maxTime c' ∧
      c'.pc = basePC + 3 * (packBits P.w bs).length ∧
      c'.data.mem = writeWords c.data.mem dst (packBits P.w bs) ∧ c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico dst (dst + (packBits P.w bs).length) ∧
      c'.time = c.time + 3 * (packBits P.w bs).length ∧
      ∀ rg, rg ≠ regTmp1 → rg ≠ regTmp2 → c'.data.regs rg = c.data.regs rg :=
  writeConstWordsCode_exec (spec := W) (w := P.w) (maxTime := maxTime) regTmp1 regTmp2 (by fast_ram_ne)
    (packBits P.w bs) dst basePC c hProg (fun _ hv => packBits_mem_lt _ hv) (hL.fits_le hFit) hpc hTime

private theorem copyW_exec {p : RAMProgram (linkRegs R.r (r_A + 2))} (hL : PrimLink2Layout P p_A)
    (src dst nW basePC : ℕ) (hS : src + nW ≤ P.memTop) (hD : dst + nW ≤ P.memTop)
    (hDisj : src + nW ≤ dst ∨ dst + nW ≤ src)
    (hProg : ProgAt p basePC (TransducerLink2.copyWordsCode regOne regTmp1 regTmp2 regTmp3 regCur
      src dst nW basePC))
    (c : RAMCfg (linkRegs R.r (r_A + 2))) (hpc : c.pc = basePC) (hOne : c.data.regs regOne = 1)
    (hTime : c.time + (6 * nW + 4) ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs R.r (r_A + 2)),
      ramExec (spec := W) P.w p maxTime c = ramExec (spec := W) P.w p maxTime c' ∧
      c'.pc = basePC + 9 ∧ c'.data.mem = copyMemRange c.data.mem src dst nW ∧
      c'.queries = c.queries ∧
      c'.touched = c.touched ∪ Finset.Ico src (src + nW) ∪ Finset.Ico dst (dst + nW) ∧
      c'.time ≤ c.time + (6 * nW + 4) ∧
      ∀ rg, rg ∉ ([regTmp1, regTmp2, regTmp3, regCur] : List _) → c'.data.regs rg = c.data.regs rg := by
  obtain ⟨c', h1, h2, h3, h4, h5, h6, h7⟩ :=
    copyWordsCode_exec (spec := W) (w := P.w) (maxTime := maxTime) regOne regTmp1 regTmp2 regTmp3
      regCur (by simp [regOne, regTmp1, regTmp2, regTmp3, regCur, sysReg, Fin.ext_iff])
      src dst nW basePC (hL.fits_le hS) (hL.fits_le hD) hDisj hProg c hpc hOne hTime
  exact ⟨c', h1, h2, h3, h4, h5, h6, fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    exact h7 rg hrg.1 hrg.2.1 hrg.2.2.1 hrg.2.2.2⟩

private theorem zeroW_exec {p : RAMProgram (linkRegs R.r (r_A + 2))} (hL : PrimLink2Layout P p_A)
    (dst nW basePC : ℕ) (hD : dst + nW ≤ P.memTop)
    (hProg : ProgAt p basePC (TransducerLink2.zeroWordsCode regZero regOne regTmp1 regTmp2
      dst nW basePC))
    (c : RAMCfg (linkRegs R.r (r_A + 2))) (hpc : c.pc = basePC)
    (hZ : c.data.regs regZero = 0) (hOne : c.data.regs regOne = 1)
    (hTime : c.time + (4 * nW + 3) ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs R.r (r_A + 2)),
      ramExec (spec := W) P.w p maxTime c = ramExec (spec := W) P.w p maxTime c' ∧
      c'.pc = basePC + 6 ∧ c'.data.mem = zeroMemRange c.data.mem dst nW ∧
      c'.queries = c.queries ∧ c'.touched = c.touched ∪ Finset.Ico dst (dst + nW) ∧
      c'.time ≤ c.time + (4 * nW + 3) ∧
      ∀ rg, rg ≠ regTmp1 → rg ≠ regTmp2 → c'.data.regs rg = c.data.regs rg :=
  zeroWordsCode_exec (spec := W) (w := P.w) (maxTime := maxTime) regZero regOne regTmp1 regTmp2
    (by simp [regZero, regOne, regTmp1, regTmp2, sysReg, Fin.ext_iff])
    dst nW basePC (hL.fits_le hD) hProg c hpc hZ hOne hTime

private theorem streamAppendRegs_std (rPtr rLen rDst rBit : Fin (linkRegs R.r (r_A + 2)))
    (hBit : rBit ∉ ([regCur, regTmp1, regTmp2, regTmp3] : List _) := by
      fast_ram_not_mem [regAbortPtr, regAbortLen, embA2])
    (hP : rPtr ∉ ([rBit, regCur, regTmp1, regTmp2, regTmp3] : List _) := by
      fast_ram_not_mem [regAbortPtr, regAbortLen, embA2])
    (hL : rLen ∉ ([rBit, regCur, regTmp1, regTmp2, regTmp3] : List _) := by
      fast_ram_not_mem [regAbortPtr, regAbortLen, embA2])
    (hD : rDst ∉ ([rBit, regCur, regTmp1, regTmp2, regTmp3] : List _) := by
      fast_ram_not_mem [regAbortPtr, regAbortLen, embA2])
    (hZ : regZero ∉ ([rBit, regCur, regTmp1, regTmp2, regTmp3] : List _) := by
      fast_ram_not_mem [regAbortPtr, regAbortLen, embA2])
    (h1 : regOne ∉ ([rBit, regCur, regTmp1, regTmp2, regTmp3] : List _) := by
      fast_ram_not_mem [regAbortPtr, regAbortLen, embA2])
    (hW : regW ∉ ([rBit, regCur, regTmp1, regTmp2, regTmp3] : List _) := by
      fast_ram_not_mem [regAbortPtr, regAbortLen, embA2]) :
    StreamAppendRegs rPtr rLen rDst rBit regZero regOne regW regCur regTmp1 regTmp2 regTmp3 :=
  ⟨List.nodup_cons.2 ⟨hBit, by simp [regCur, regTmp1, regTmp2, regTmp3, sysReg, Fin.ext_iff]⟩,
   fun x hx => by
     simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
     rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption⟩

private theorem ramLdB_exec {p : RAMProgram (linkRegs R.r (r_A + 2))} (hL : PrimLink2Layout P p_A)
    (rSrc rLen : Fin (linkRegs R.r (r_A + 2))) (basePC : ℕ)
    (hProg : ProgAt p basePC (ramLoadAtBankCode rSrc rLen basePC))
    (c : RAMCfg (linkRegs R.r (r_A + 2))) (hpc : c.pc = basePC)
    (hZ : c.data.regs regZero = 0) (h1 : c.data.regs regOne = 1) (hW : c.data.regs regW = P.w)
    (hDisj : c.data.regs rSrc + wordsFor P.w (c.data.regs rLen) ≤ c.data.regs regBank ∨
      c.data.regs regBank + 1 + wordsFor P.w (c.data.regs rLen) ≤ c.data.regs rSrc)
    (hFitLen : Fits P.w (c.data.regs rLen))
    (hSrcEnd : c.data.regs rSrc + wordsFor P.w (c.data.regs rLen) ≤ P.memTop)
    (hDstEnd : c.data.regs regBank + 1 + wordsFor P.w (c.data.regs rLen) ≤ P.memTop)
    (hTime : c.time + (21 * c.data.regs rLen + 5) ≤ maxTime)
    (hSrcN : rSrc ∉ ([regSrcB, regOutLen, regCur, regTmp1, regTmp2, regTmp3] : List _) := by
      fast_ram_not_mem [regAbortPtr, regAbortLen, embA2])
    (hLenN : rLen ∉ ([regSrcB, regOutLen, regCur, regTmp1, regTmp2, regTmp3] : List _) := by
      fast_ram_not_mem [regAbortPtr, regAbortLen, embA2]) :
    let bs := unpackWords P.w c.data.mem (c.data.regs rSrc) (c.data.regs rLen)
    ∃ c' : RAMCfg (linkRegs R.r (r_A + 2)),
      ramExec (spec := W) P.w p maxTime c = ramExec (spec := W) P.w p maxTime c' ∧
      c'.pc = basePC + 25 ∧
      c'.data.mem = writeWords c.data.mem (c.data.regs regBank) (bs.length :: packBits P.w bs) ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ insert (c.data.regs regBank) c.touched ∪
        Finset.Ico (c.data.regs rSrc) (c.data.regs rSrc + wordsFor P.w (c.data.regs rLen)) ∪
        Finset.Ico (c.data.regs regBank + 1)
          (c.data.regs regBank + 1 + wordsFor P.w (c.data.regs rLen)) ∧
      c'.time ≤ c.time + (21 * c.data.regs rLen + 5) ∧
      ∀ rg, rg ∉ ([regSrcB, regOutLen, regCur, regTmp1, regTmp2, regTmp3] : List _) →
        c'.data.regs rg = c.data.regs rg :=
  ramLoadAtBankCode_exec (spec := W) (w := P.w) (maxTime := maxTime) rSrc rLen basePC
    (by have := hL.hw64; pm_omega)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx hSrcN hLenN
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by tauto, by tauto⟩)
    hProg c hpc hZ h1 hW hDisj hFitLen (hL.fits_le hSrcEnd) (hL.fits_le hDstEnd) hTime

private theorem packBool_exec {p : RAMProgram (linkRegs R.r (r_A + 2))} (hL : PrimLink2Layout P p_A)
    (basePC : ℕ)
    (hProg : ProgAt p basePC (packBoolBitCode regOne regAPtr regCur regTmp1 P.bSaveBase))
    (c : RAMCfg (linkRegs R.r (r_A + 2))) (hpc : c.pc = basePC) (hOne : c.data.regs regOne = 1)
    (hTime : c.time + 4 ≤ maxTime) :
    let bitWord := c.data.mem (c.data.regs regAPtr) &&& 1
    ∃ c' : RAMCfg (linkRegs R.r (r_A + 2)),
      ramExec (spec := W) P.w p maxTime c = ramExec (spec := W) P.w p maxTime c' ∧
      c'.pc = basePC + 4 ∧ c'.data.mem = writeWords c.data.mem P.bSaveBase [bitWord] ∧
      c'.queries = c.queries ∧
      c'.touched = insert P.bSaveBase (insert (c.data.regs regAPtr) c.touched) ∧
      c'.time ≤ c.time + 4 ∧ c'.data.regs regCur = bitWord ∧
      ∀ rg, rg ≠ regCur → rg ≠ regTmp1 → c'.data.regs rg = c.data.regs rg :=
  packBoolBitCode_exec (spec := W) (w := P.w) (maxTime := maxTime) (by have := hL.hw64; pm_omega)
    regOne regAPtr regCur regTmp1
    (by simp [regOne, regAPtr, regCur, regTmp1, sysReg, Fin.ext_iff])
    P.bSaveBase basePC (hL.fits_le (by have hF := hL.memFacts; pm_omega)) hProg c hpc hOne hTime

private theorem halt_exec_helper {p : RAMProgram (linkRegs R.r (r_A + 2))}
    (hL : PrimLink2Layout P p_A) {rPtr rLen : Fin (linkRegs R.r (r_A + 2))} {out_R : List Bool}
    (c : RAMCfg (linkRegs R.r (r_A + 2))) (hp : p[c.pc]? = some (.halt rPtr rLen))
    (hOutUnp : unpackWords P.w c.data.mem (c.data.regs rPtr) (c.data.regs rLen) = out_R)
    (hEnd : c.data.regs rPtr + wordsFor P.w (c.data.regs rLen) ≤ P.memTop)
    (hTime : c.time + wordsFor P.w (c.data.regs rLen) + 1 ≤ maxTime) :
    ∃ c_end : RAMCfg (linkRegs R.r (r_A + 2)),
      ramExec (spec := W) P.w p maxTime c = pure (some (out_R, c_end)) ∧
      c_end.queries = c.queries ∧ c_end.time = c.time + wordsFor P.w (c.data.regs rLen) + 1 ∧
      c_end.touched ⊆ c.touched ∪ Finset.Ico 0 P.memTop ∧ c_end.data = c.data := by
  let c_end : RAMCfg (linkRegs R.r (r_A + 2)) :=
    RAMCfg.mk c.pc c.data (c.time + 1 + wordsFor P.w (c.data.regs rLen)) c.queries
      (c.touched ∪ Finset.Ico (c.data.regs rPtr)
        (c.data.regs rPtr + wordsFor P.w (c.data.regs rLen)))
  have hFitH : Fits P.w (c.data.regs rPtr + wordsFor P.w (c.data.regs rLen)) := hL.fits_le hEnd
  refine ⟨c_end, ramExec_det_halt (spec := W) hp (by simp only [ramInstrPreCost]; pm_omega)
    (by unfold ramStep; rw [hp]; dsimp only; rw [ite_eq_left_iff.2 fun h => absurd hFitH h, hOutUnp])
    (by dsimp [c_end]; pm_omega), rfl, by dsimp [c_end]; pm_omega,
    tc_union_ico hEnd Finset.subset_union_left, rfl⟩

/-- **Glue 1 (`bootAndPreInit1_exec`):** executes `constBootHeader ++ segPreInit1` (`0 → P.initRelocPC₁`). -/
theorem bootAndPreInit1_exec (hL : PrimLink2Layout P p_A) {bs : List Bool} (hbs : bs.length ≤ P.nIO)
    {c₀ : RAMCfg (linkRegs R.r (r_A + 2))}
    (hLoadL : ramLoad P.w (RAMSnapshot.empty (linkRegs R.r (r_A + 2))) bs = some c₀)
    {c_R0 : RAMCfg R.r} (hLoadR : ramLoad P.w (RAMSnapshot.empty R.r) bs = some c_R0)
    (hTime : 10 * P.saveWords + 3 * P.wCh + 22 ≤ maxTime) :
    let p := linkProg1 P R p_A
    ∃ c' : RAMCfg (linkRegs R.r (r_A + 2)),
      ramExec (spec := W) P.w p maxTime c₀ = ramExec (spec := W) P.w p maxTime c' ∧
      c'.pc = P.initRelocPC₁ ∧ c'.queries = 0 ∧
      c'.time ≤ 10 * P.saveWords + 3 * P.wCh + 22 ∧
      c'.touched ⊆ Finset.Ico 0 P.memTop ∧
      PhaseRel P.w P.bankBase P.bankSize c_R0 c' ∧
      c'.data.regs regW = P.w ∧ c'.data.regs regPaused = 2 ∧
      c'.data.regs regAbortPtr = P.abortOutBase ∧ c'.data.regs regAbortLen = P.dChBits.length ∧
      c'.data.regs regCap0 = min (P.caps₁ 0) (2 ^ P.w - 1) ∧
      (∀ j : Fin r_A, c'.data.regs (embA2 j) = 0) ∧
      (∀ a < P.bankBase, c'.data.mem a = 0) ∧
      unpackWords P.w c'.data.mem P.abortOutBase P.dChBits.length = P.dChBits := by
  intro p; have hF := hL.memFacts
  obtain ⟨hc0_pc, hc0_t, hc0_q, hc0_regs, hc0_mem, hc0_tc⟩ := ramLoad_eq_fields hLoadL
  obtain ⟨_, _, _, hcR_regs, hcR_mem, _⟩ := ramLoad_eq_fields hLoadR
  have hPackLen : (packBits P.w bs).length + 1 ≤ P.saveWords := by
    rw [packBits_length (by pm_omega)]; have := wordsFor_mono P.w hbs; dsimp [Link2Params.saveWords]; pm_omega
  obtain ⟨hBootP, hSegP, _⟩ := linkProg1_segments P R p_A
  obtain ⟨c₁, hs1, hpc1, hmem1, hq1, htc1, ht1, hc1_0, hc1_1, hc1_c0, hc1_c1, hc1_c2, hc1_c3, hFr1⟩ :=
    constBootHeader_exec (spec := W) (w := P.w) (maxTime := maxTime) (by pm_omega) hBootP c₀ hc0_pc
      (by rw [hc0_t]; clear * - hTime; pm_omega)
  obtain ⟨hP_012, hP_zero⟩ := ProgAt.split_append hSegP
  obtain ⟨hP_01, hP_copy⟩ := ProgAt.split_append hP_012
  obtain ⟨hP_wc, hP_mid⟩ := ProgAt.split_append hP_01
  obtain ⟨c₂, hs2, hpc2, hmem2, hq2, htc2, ht2, hFr2⟩ :=
    wcw_exec (W := W) (maxTime := maxTime) hL P.dChBits P.abortOutBase 6 c₁ hP_wc
      (by have := hL.hwChLe; dsimp [Link2Params.wCh] at this; pm_omega) hpc1
      (by rw [hc0_t] at ht1; change c₁.time + 3 * P.wCh ≤ maxTime; clear * - ht1 hTime; pm_omega)
  set baseM := 6 + 3 * P.wCh
  have ht2_b : c₂.time ≤ baseM := by rw [hc0_t] at ht1; dsimp [baseM, Link2Params.wCh]; pm_omega
  have hc2_0 : c₂.data.regs regZero = 0 := (hFr2 _ (by fast_ram_ne) (by fast_ram_ne)).trans hc1_0
  have hc2_1 : c₂.data.regs regOne = 1 := (hFr2 _ (by fast_ram_ne) (by fast_ram_ne)).trans hc1_1
  have hMem2 : ∀ a < P.abortOutBase,
      c₂.data.mem a = writeWords (fun _ => 0) 0 (bs.length :: packBits P.w bs) a := fun a ha => by
    rw [hmem2, writeWords_out _ P.abortOutBase _ a (Or.inl ha), hmem1, hc0_mem]; rfl
  have hMem2At0 : c₂.data.mem 0 = bs.length := by
    rw [hMem2 0 (by pm_omega)]
    exact (writeWords_in (fun _ => 0) 0 (bs.length :: packBits P.w bs) 0 (by simp)).trans rfl
  let midIs : List (RAMInstr (linkRegs R.r (r_A + 2))) :=
    [.const regAbortPtr P.abortOutBase, .const regAbortLen P.dChBits.length, .const regW P.w,
     .const regBank P.bankBase, .const regBankSz P.bankSize, .const regPaused 2,
     .load regTmp1 regZero, .const regTmp2 P.nIO, .branch (.lt regTmp2 regTmp1) (P.abortPC₁ R)]
  obtain ⟨s9, esMid, hpc9, hd9, ht9, hq9, htc9⟩ :=
    ramExec_straight_ex (spec := W) (w := P.w) (maxTime := maxTime) (is := midIs)
      (by simpa [baseM, midIs, Link2Params.wCh] using hP_mid)
      (by simpa [baseM, Link2Params.wCh] using hpc2) rfl
      ⟨hL.fits_le (by pm_omega), hL.fits_small (by have := hL.hdCh; pm_omega), Nat.lt_two_pow_self,
       hL.fits_le (by pm_omega), hL.fits_le (by pm_omega), hL.fits_small (by decide), hL.hNIOFits,
       by change ¬ _ < _; fast_ram_upd [regAbortPtr, regAbortLen]; rw [hc2_0, hMem2At0]; pm_omega, trivial⟩
      (by dsimp only [midIs, List.length]; clear * - ht2_b hTime; pm_omega)
  have hs9_mem : s9.data.mem = c₂.data.mem := hd9 ▸ straightData_mem_of_no_store midIs c₂.data rfl
  have hs9_tc : s9.touched = insert 0 c₂.touched := by
    rw [htc9]; dsimp only [midIs, straightTouched]; fast_ram_upd [regAbortPtr, regAbortLen]; rw [hc2_0]
  have hs9_Fr : ∀ rg, rg ∉ ([regAbortPtr, regAbortLen, regW, regBank, regBankSz, regPaused,
      regTmp1, regTmp2] : List _) → s9.data.regs rg = c₂.data.regs rg := fun rg hrg =>
    hd9 ▸ straightData_regs_of_not_mem midIs c₂.data rg
      (by simpa [midIs, straightWrittenRegs] using hrg)
  obtain ⟨c₃, hs_cp, hpc3, hmem3, hq3, htc3, ht3, hFr3⟩ :=
    copyW_exec (W := W) (maxTime := maxTime) hL 0 P.bankBase P.saveWords (baseM + 9)
      (by pm_omega) (by pm_omega) (Or.inl (by pm_omega))
      (by simpa [baseM, Link2Params.wCh, Nat.add_assoc] using hP_copy) s9 hpc9
      ((hs9_Fr _ (by l2_nm)).trans hc2_1)
      (by dsimp [midIs] at ht9; clear * - ht9 ht2_b hTime; pm_omega)
  obtain ⟨c₄, hs_zr, hpc4, hmem4, hq4, htc4, ht4, hFr4⟩ :=
    zeroW_exec (W := W) (maxTime := maxTime) hL 0 P.saveWords (baseM + 18) (by pm_omega)
      (by simpa [baseM, Link2Params.wCh, Nat.add_assoc] using hP_zero) c₃ (by pm_omega)
      ((hFr3 _ (by l2_nm)).trans ((hs9_Fr _ (by l2_nm)).trans hc2_0))
      ((hFr3 _ (by l2_nm)).trans ((hs9_Fr _ (by l2_nm)).trans hc2_1))
      (by dsimp [midIs] at ht9; clear * - ht9 ht2_b ht3 hTime; pm_omega)
  have hKeep : ∀ rg, rg ∉ ([regTmp1, regTmp2, regTmp3, regCur] : List _) →
      c₄.data.regs rg = s9.data.regs rg := fun rg hrg =>
    (hFr4 rg (by l2_sub hrg) (by l2_sub hrg)).trans (hFr3 rg hrg)
  have hKeepC1 : ∀ rg, rg ∉ ([regAbortPtr, regAbortLen, regW, regBank, regBankSz, regPaused,
      regCur, regTmp1, regTmp2, regTmp3] : List _) → c₄.data.regs rg = c₁.data.regs rg := fun rg hrg =>
    (hKeep rg (by l2_sub hrg)).trans ((hs9_Fr rg (by l2_sub hrg)).trans
      (hFr2 rg (by l2_sub hrg) (by l2_sub hrg)))
  have htc2_sub : c₂.touched ⊆ Finset.Ico 0 P.memTop := by
    have hwCh := hL.hwChLe; dsimp [Link2Params.wCh] at hwCh
    refine htc2.trans (tc0_union_ico (by pm_omega) ?_)
    rw [htc1, hc0_tc]; simp only [RAMSnapshot.empty, Finset.empty_union]
    exact fun _ hx => Finset.mem_Ico.2 ⟨Nat.zero_le _, by rw [Finset.mem_range] at hx; pm_omega⟩
  refine ⟨c₄, hs1.trans (hs2.trans (esMid.trans (hs_cp.trans hs_zr))),
    by dsimp [baseM, Link2Params.initRelocPC₁] at hpc4 ⊢; pm_omega, by rw [hq4, hq3, hq9, hq2, hq1, hc0_q],
    by dsimp [midIs] at ht9; clear * - ht9 ht2_b ht3 ht4; pm_omega,
    by rw [htc4, htc3, hs9_tc]
       exact tc0_union_ico (by pm_omega) (tc0_union_ico (by pm_omega)
         (tc0_union_ico (by pm_omega) (tc0_ins (by pm_omega) htc2_sub))),
    ⟨(hKeepC1 _ (by l2_nm)).trans hc1_0, (hKeepC1 _ (by l2_nm)).trans hc1_1,
     (hKeep _ (by l2_nm)).trans (by rw [hd9]; dsimp only [midIs]; fast_ram_upd [regAbortPtr, regAbortLen]),
     (hKeep _ (by l2_nm)).trans (by rw [hd9]; dsimp only [midIs]; fast_ram_upd [regAbortPtr, regAbortLen]),
     capReg_fits4
       (by rw [hKeepC1 _ (by l2_nm), hc1_c0]; exact fits_min_two_pow_sub_one P.w _)
       (by rw [hKeepC1 _ (by l2_nm), hc1_c1]; exact fits_min_two_pow_sub_one P.w _)
       (by rw [hKeepC1 _ (by l2_nm), hc1_c2]; exact fits_min_two_pow_sub_one P.w _)
       (by rw [hKeepC1 _ (by l2_nm), hc1_c3]; exact fits_min_two_pow_sub_one P.w _),
     fun i => by rw [hKeepC1 _ (by l2_nm), hFr1 _ (by l2_nm), hc0_regs, hcR_regs]; rfl,
     fun a ha => by
       rw [hmem4, zeroMemRange_out (Or.inr (by pm_omega)), hmem3, hs9_mem]
       by_cases haS : a < P.saveWords
       · rw [copyMemRange_in (by pm_omega) (by pm_omega), Nat.add_sub_cancel_left, Nat.zero_add,
           hMem2 a (by pm_omega), hcR_mem]; rfl
       · rw [copyMemRange_out (Or.inr (by pm_omega)), hMem2 (P.bankBase + a) (by pm_omega), hcR_mem,
           writeWords_out _ 0 _ (P.bankBase + a) (Or.inr (by simp; pm_omega)),
           writeWords_out _ 0 _ a (Or.inr (by simp; pm_omega))]; rfl⟩,
    (hKeep _ (by l2_nm)).trans (by rw [hd9]; dsimp only [midIs]; fast_ram_upd [regAbortPtr, regAbortLen]),
    (hKeep _ (by l2_nm)).trans (by rw [hd9]; dsimp only [midIs]; fast_ram_upd [regAbortPtr, regAbortLen]),
    (hKeep _ (by l2_nm)).trans (by rw [hd9]; dsimp only [midIs]; fast_ram_upd [regAbortPtr, regAbortLen]),
    (hKeep _ (by l2_nm)).trans (by rw [hd9]; dsimp only [midIs]; fast_ram_upd [regAbortPtr, regAbortLen]),
    (hKeepC1 _ (by l2_nm)).trans hc1_c0,
    fun j => by rw [hKeepC1 _ (by l2_nm), hFr1 _ (by l2_nm), hc0_regs]; rfl,
    fun a ha => by
      rw [hmem4]; by_cases hIn : a < P.saveWords
      · dsimp only [zeroMemRange]; rw [ite_eq_left_iff.2 fun h => absurd ⟨Nat.zero_le _, by pm_omega⟩ h]
      · rw [zeroMemRange_out (Or.inr (by pm_omega)), hmem3, copyMemRange_out (Or.inl ha), hs9_mem,
          hMem2 a (by pm_omega), writeWords_out _ 0 _ a (Or.inr (by simp; pm_omega))],
    (unpackWords_congr (mem₂ := c₂.data.mem) P.w _ _ fun q _ => by
      rw [hmem4, zeroMemRange_out (Or.inr (by pm_omega)), hmem3,
        copyMemRange_out (Or.inr (by pm_omega)), hs9_mem]).trans
      (by rw [hmem2]; exact unpackWords_writeWords_packBits (by pm_omega) _ P.abortOutBase P.dChBits)⟩

/-- **Glue 2 (`segPostInit1_exec`):** executes `segPostInit1` (`P.postInitPC₁ R → P.advBasePC₁ R`). -/
theorem segPostInit1_exec (hL : PrimLink2Layout P p_A)
    (c : RAMCfg (linkRegs R.r (r_A + 2))) (hpc : c.pc = P.postInitPC₁ R)
    (hTime : c.time + 2 ≤ maxTime) :
    let p := linkProg1 P R p_A
    ∃ c' : RAMCfg (linkRegs R.r (r_A + 2)),
      ramExec (spec := W) P.w p maxTime c = ramExec (spec := W) P.w p maxTime c' ∧
      c'.pc = P.advBasePC₁ R ∧ c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧
      c'.touched = c.touched ∧ c'.time = c.time + 2 ∧ c'.data.regs regStage = P.qFuel₁ ∧
      ∀ rg, rg ≠ regStage → c'.data.regs rg = c.data.regs rg := by
  intro p; obtain ⟨_, _, _, hSeg, _⟩ := linkProg1_segments P R p_A
  exact ⟨_, ramExec_straight_jump_noMem (spec := W) (w := P.w) (maxTime := maxTime)
    (is := [.const regStage P.qFuel₁]) (target := P.advBasePC₁ R)
    (by simpa [TransducerLink2.segPostInit1] using hSeg) hpc rfl ⟨hL.hQFuelFits, trivial⟩
    (by simp; pm_omega), rfl, rfl, rfl, rfl, rfl, by fast_ram_upd, fun rg hne => by
    dsimp only [straightData, RAMData.set]; exact Function.update_of_ne hne _ _⟩

/-- **Glue 3/12 (`segQPre_pos_exec`):** unified Stage-1 (`stage2 = false`) and Stage-2
(`stage2 = true`) query-prefix execution when `0 < c.data.regs regStage`. -/
theorem segQPre_pos_exec (stage2 : Bool)
    (hL : PrimLink2Layout P p_A)
    {snap_R : RAMSnapshot R.r} {qBits : List Bool} {c_R0 : RAMCfg R.r}
    (hqLen : qBits.length ≤ P.n) (hLoadR : ramLoad P.w snap_R qBits = some c_R0)
    (c : RAMCfg (linkRegs R.r (r_A + 2)))
    (hpc : c.pc = if stage2 then P.qHandlerPC₂ R else P.qHandlerPC₁ R)
    (hSys : SysBankInv P R snap_R c)
    (hStagePos : 0 < c.data.regs regStage) (hStageFit : Fits P.w (c.data.regs regStage))
    (hQUnp : unpackWords P.w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) = qBits)
    (hQInBank0 : c.data.regs regAPtr + wordsFor P.w (c.data.regs regALen) ≤ P.bankBase)
    (hTime : c.time + (42 * qBits.length + 12) ≤ maxTime) :
    let p := if stage2 then linkProg2 P R p_A else linkProg1 P R p_A
    ∃ c' : RAMCfg (linkRegs R.r (r_A + 2)),
      ramExec (spec := W) P.w p maxTime c = ramExec (spec := W) P.w p maxTime c' ∧
      c'.pc = (if stage2 then P.postRelocPC₂ R else P.preRelocPC₁ R) ∧
      c'.queries = c.queries ∧ c'.time ≤ c.time + (42 * qBits.length + 12) ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico 0 P.memTop ∧
      PhaseRel P.w P.bankBase P.bankSize c_R0 c' ∧
      c'.data.regs regStage = c.data.regs regStage - 1 ∧
      unpackWords P.w c'.data.mem P.qSaveBase qBits.length = qBits ∧
      (∀ a < P.bankBase, c'.data.mem a = c.data.mem a) ∧
      (∀ a, P.qSaveBase + P.saveWords ≤ a → c'.data.mem a = c.data.mem a) ∧
      ∀ rg : Fin (linkRegs R.r (r_A + 2)),
        rg ∉ [regStage, regOutPtr, regOutLen, regSrcB, regCur, regTmp1, regTmp2, regTmp3] →
        c'.data.regs rg = c.data.regs rg := by
  intro p; have hF := hL.memFacts
  set base := if stage2 then P.qHandlerPC₂ R else P.qHandlerPC₁ R
  set midOff := if stage2 then 7 else 13
  have ⟨hHdr, hCsts, hStrQ, hLoadB, hEndPC⟩ :
      ProgAt p base [.branch (.eq regStage regZero) (base + 3), .bin .sub regStage regStage regOne,
        .jump (base + midOff)] ∧
      ProgAt p (base + midOff) [.const regOutPtr P.qSaveBase, .const regSrcB 0] ∧
      ProgAt p (base + midOff + 2) (streamAppendCode regAPtr regALen regOutPtr regSrcB regZero
        regOne regW regCur regTmp1 regTmp2 regTmp3 (base + midOff + 2)) ∧
      ProgAt p (base + midOff + 24) (ramLoadAtBankCode regAPtr regALen (base + midOff + 24)) ∧
      base + midOff + 49 = (if stage2 then P.postRelocPC₂ R else P.preRelocPC₁ R) := by
    cases stage2
    · obtain ⟨_, _, _, _, hSeg, _⟩ := linkProg1_segments P R p_A
      obtain ⟨h4, hLd⟩ := ProgAt.split_append hSeg; obtain ⟨h3, hStr⟩ := ProgAt.split_append h4
      obtain ⟨h2, hCst⟩ := ProgAt.split_append h3; obtain ⟨h1, _⟩ := ProgAt.split_append h2
      obtain ⟨hHdr, _⟩ := ProgAt.split_append h1
      obtain ⟨_, hC2⟩ := ProgAt.split_append (s₁ := [.jump (P.chDoneRelocPC₁ R)])
        (by simpa [Nat.add_assoc] using hCst)
      exact ⟨by simpa [p, base, midOff] using hHdr, by simpa [p, base, midOff, Nat.add_assoc] using hC2,
        by simpa [p, base, midOff, Nat.add_assoc] using hStr,
        by simpa [p, base, midOff, Nat.add_assoc] using hLd, by simp [base, midOff, Link2Params.preRelocPC₁]⟩
    · obtain ⟨_, _, _, _, hSeg, _⟩ := linkProg2_segments P R p_A
      obtain ⟨h3, hLd⟩ := ProgAt.split_append hSeg; obtain ⟨h2, hStr⟩ := ProgAt.split_append h3
      obtain ⟨h1, hCst⟩ := ProgAt.split_append h2; obtain ⟨hHdr, _⟩ := ProgAt.split_append h1
      obtain ⟨_, hC2⟩ := ProgAt.split_append (s₁ := [.jump (P.finPrepPC₂ R)])
        (by simpa [Nat.add_assoc] using hCst)
      exact ⟨by simpa [p, base, midOff] using hHdr, by simpa [p, base, midOff, Nat.add_assoc] using hC2,
        by simpa [p, base, midOff, Nat.add_assoc] using hStr,
        by simpa [p, base, midOff, Nat.add_assoc] using hLd, by simp [base, midOff, Link2Params.postRelocPC₂]⟩
  have hALenEq : c.data.regs regALen = qBits.length :=
    (unpackWords_length (by pm_omega) _ _ _).symm.trans (congrArg List.length hQUnp)
  let hdr2 : List (RAMInstr (linkRegs R.r (r_A + 2))) :=
    [.branch (.eq regStage regZero) (base + 3), .bin .sub regStage regStage regOne]
  let csts2 : List (RAMInstr (linkRegs R.r (r_A + 2))) :=
    [.const regOutPtr P.qSaveBase, .const regSrcB 0]
  let s3 : RAMCfg (linkRegs R.r (r_A + 2)) :=
    ⟨base + midOff, ⟨(straightData hdr2 c.data).regs, c.data.mem⟩, c.time + 3, c.queries, c.touched⟩
  have eHdr : ramExec (spec := W) P.w p maxTime c = ramExec (spec := W) P.w p maxTime s3 :=
    ramExec_straight_jump_noMem (spec := W) (w := P.w) (maxTime := maxTime) (is := hdr2)
      (target := base + midOff) hHdr hpc rfl
      ⟨by change ¬ _ = _; rw [hSys.zero]; pm_omega,
       by dsimp [RAMBinOp.eval]; rw [hSys.one]; unfold Fits at hStageFit ⊢; pm_omega, trivial⟩
      (by dsimp [hdr2]; pm_omega)
  let s5 : RAMCfg (linkRegs R.r (r_A + 2)) :=
    ⟨base + midOff + 2, ⟨(straightData csts2 s3.data).regs, c.data.mem⟩,
      s3.time + 2, s3.queries, s3.touched⟩
  have eCst : ramExec (spec := W) P.w p maxTime s3 = ramExec (spec := W) P.w p maxTime s5 :=
    ramExec_straight_noMem (spec := W) (w := P.w) (maxTime := maxTime) hCsts rfl rfl
      ⟨hL.fits_le (by pm_omega), hL.fits_le (by pm_omega), trivial⟩ (by dsimp [s3, csts2]; pm_omega)
  have hs5_Fr : ∀ rg, rg ∉ ([regStage, regOutPtr, regSrcB] : List _) →
      s5.data.regs rg = c.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    dsimp [s5, s3, hdr2, csts2, straightData, RAMData.set]
    rw [Function.update_of_ne hrg.2.2, Function.update_of_ne hrg.2.1, Function.update_of_ne hrg.1]
  have hQWordsLt : wordsFor P.w qBits.length + 1 ≤ P.saveWords := by
    have := wordsFor_mono P.w (show qBits.length ≤ P.nIO by have := hL.hnIO_ge; pm_omega)
    dsimp [Link2Params.saveWords]; pm_omega
  have hFitQLen : Fits P.w qBits.length := by
    have h1 := hL.hNIOFits; have h2 := hL.hnIO_ge; unfold Fits at h1 ⊢; pm_omega
  have hS5_OP : s5.data.regs regOutPtr = P.qSaveBase := by dsimp [s5, csts2]; fast_ram_upd
  have hS5_AP : s5.data.regs regAPtr = c.data.regs regAPtr := hs5_Fr _ (by l2_nm)
  have hS5_AL : s5.data.regs regALen = qBits.length := (hs5_Fr _ (by l2_nm)).trans hALenEq
  obtain ⟨c₆, eStr, hpc6, _, hmem6, hq6, htc6, ht6, hFr6⟩ :=
    streamAppendCode_exec (spec := W) (w := P.w) (maxTime := maxTime) (by pm_omega)
      (streamAppendRegs_std regAPtr regALen regOutPtr regSrcB) hStrQ c.data.mem [] s5 rfl
      ((hs5_Fr _ (by l2_nm)).trans hSys.zero) ((hs5_Fr _ (by l2_nm)).trans hSys.one)
      ((hs5_Fr _ (by l2_nm)).trans hSys.w) (by dsimp [s5, csts2]; fast_ram_upd)
      (by dsimp [s5]; rw [packBits_nil, writeWords_nil])
      (by left; rw [hS5_AP, hS5_AL, hS5_OP]; rw [hALenEq] at hQInBank0; pm_omega)
      (by rw [hS5_AL]; exact hFitQLen)
      (by rw [hS5_AP, hS5_AL]; rw [hALenEq] at hQInBank0; exact hL.fits_le (by pm_omega))
      (by simp [hS5_AL, hFitQLen])
      (by simp only [List.length_nil, Nat.zero_add, hS5_OP, hS5_AL]; exact hL.fits_le (by pm_omega))
      (by dsimp [s5, s3]; rw [hS5_AL]; pm_omega)
  have hc6_Fr : ∀ rg, rg ∉ ([regStage, regOutPtr, regSrcB, regCur, regTmp1, regTmp2,
      regTmp3] : List _) → c₆.data.regs rg = c.data.regs rg :=
    fun rg hrg => (hFr6 rg (by l2_sub hrg)).trans (hs5_Fr rg (by l2_sub hrg))
  have hc6_APtr : c₆.data.regs regAPtr = c.data.regs regAPtr := hc6_Fr _ (by l2_nm)
  have hc6_ALen : c₆.data.regs regALen = qBits.length := (hc6_Fr _ (by l2_nm)).trans hALenEq
  have hc6_Bank : c₆.data.regs regBank = P.bankBase := (hc6_Fr _ (by l2_nm)).trans hSys.bank
  have hUnpQ6 : unpackWords P.w c₆.data.mem (c₆.data.regs regAPtr) (c₆.data.regs regALen) = qBits := by
    rw [hc6_APtr, hc6_ALen, ← hALenEq, ← hQUnp]
    exact unpackWords_congr P.w _ _ fun _ _ => by rw [hmem6, writeWords_out]; left; rw [hS5_OP]; pm_omega
  obtain ⟨c₇, eLd, hpc7, hmem7, hq7, htc7, ht7, hFr7⟩ :=
    ramLdB_exec (W := W) (maxTime := maxTime) hL regAPtr regALen (base + midOff + 24)
      hLoadB c₆ (by pm_omega)
      ((hc6_Fr _ (by l2_nm)).trans hSys.zero) ((hc6_Fr _ (by l2_nm)).trans hSys.one)
      ((hc6_Fr _ (by l2_nm)).trans hSys.w)
      (by left; rw [hc6_APtr, hc6_ALen, hc6_Bank]; rw [hALenEq] at hQInBank0; pm_omega)
      (by rw [hc6_ALen]; exact hFitQLen)
      (by rw [hc6_APtr, hc6_ALen]; rw [hALenEq] at hQInBank0; pm_omega)
      (by rw [hc6_Bank, hc6_ALen]; pm_omega)
      (by rw [hc6_ALen]; rw [hS5_AL] at ht6; dsimp [s5, s3] at ht6; pm_omega)
  have hc7_Fr : ∀ rg, rg ∉ ([regStage, regOutPtr, regOutLen, regSrcB, regCur, regTmp1, regTmp2,
      regTmp3] : List _) → c₇.data.regs rg = c.data.regs rg :=
    fun rg hrg => (hFr7 rg (by l2_sub hrg)).trans (hc6_Fr rg (by l2_sub hrg))
  obtain ⟨_, _, _, _, hcR_mem, _⟩ := ramLoad_eq_fields hLoadR
  rw [hUnpQ6, hc6_Bank] at hmem7
  rw [hS5_OP, show unpackWords P.w s5.data.mem (s5.data.regs regAPtr) (s5.data.regs regALen) = qBits
    by rw [hS5_AP, hS5_AL, ← hALenEq]; exact hQUnp, List.nil_append] at hmem6
  refine ⟨c₇, eHdr.trans (eCst.trans (eStr.trans eLd)), by pm_omega, by rw [hq7, hq6],
    by rw [hc6_ALen] at ht7; rw [hS5_AL] at ht6; dsimp [s5, s3] at ht6; pm_omega,
    by rw [hc6_APtr, hc6_ALen, hc6_Bank] at htc7; rw [hS5_AP, hS5_AL, hS5_OP] at htc6
       rw [hALenEq] at hQInBank0
       exact htc7.trans (tc_union_ico (by pm_omega) (tc_union_ico (by pm_omega)
         (tc_ins (by pm_omega) (htc6.trans (tc_union_ico (by simp; pm_omega)
           (tc_union_ico (by pm_omega) Finset.subset_union_left)))))),
    hSys.phaseRel_of_fr hLoadR hc7_Fr (hMem := fun a ha => by
      rw [hmem7, hcR_mem]
      exact bank1_load_congr fun _ => by
        rw [hmem6, writeWords_out _ P.qSaveBase _ _ (Or.inl (by pm_omega))]; exact hSys.memR a ha),
    (hFr7 _ (by l2_nm)).trans ((hFr6 _ (by l2_nm)).trans
      (by dsimp [s5, s3, hdr2, csts2]; fast_ram_upd; rw [hSys.one])),
    (unpackWords_congr (mem₂ := c₆.data.mem) P.w _ _ fun _ _ => by
      rw [hmem7, writeWords_out _ P.bankBase _ _
        (Or.inr (by rw [List.length_cons, packBits_length (w := P.w) (by pm_omega)]; pm_omega))]).trans
      (by rw [hmem6]; exact unpackWords_writeWords_packBits (by pm_omega) _ P.qSaveBase qBits),
    fun a ha => by
      rw [hmem7, writeWords_out _ P.bankBase _ a (Or.inl ha),
        hmem6, writeWords_out _ P.qSaveBase _ a (Or.inl (by pm_omega))],
    fun a ha => by
      rw [hmem7, writeWords_out _ P.bankBase _ a
          (Or.inr (by rw [List.length_cons, packBits_length (by pm_omega)]; pm_omega)),
        hmem6, writeWords_out _ P.qSaveBase _ a (Or.inr (by rw [packBits_length (by pm_omega)]; pm_omega))],
    hc7_Fr⟩

/-- **Glue 3 (`segQPre1_pos_exec`):** Stage-1 query-prefix execution (`Link2At` seam wrapper). -/
theorem segQPre1_pos_exec (hL : PrimLink2Layout P p_A)
    {snap_R : RAMSnapshot R.r} {qBits : List Bool} {c_R0 : RAMCfg R.r}
    (hqLen : qBits.length ≤ P.n) (hLoadR : ramLoad P.w snap_R qBits = some c_R0)
    (c : RAMCfg (linkRegs R.r (r_A + 2))) (hpc : c.pc = P.qHandlerPC₁ R)
    (hZero : c.data.regs regZero = 0) (hOne : c.data.regs regOne = 1) (hW : c.data.regs regW = P.w)
    (hBank : c.data.regs regBank = P.bankBase) (hBankSz : c.data.regs regBankSz = P.bankSize)
    (hCaps : ∀ j : Fin 4, Fits P.w (c.data.regs (capReg j)))
    (hRegsR : ∀ i : Fin R.r, c.data.regs (fR i) = snap_R.data.regs i)
    (hMemR : ∀ a < P.bankSize, c.data.mem (P.bankBase + a) = snap_R.data.mem a)
    (hStagePos : 0 < c.data.regs regStage) (hStageFit : Fits P.w (c.data.regs regStage))
    (hQUnp : unpackWords P.w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) = qBits)
    (hQInBank0 : c.data.regs regAPtr + wordsFor P.w (c.data.regs regALen) ≤ P.bankBase)
    (hTime : c.time + (42 * qBits.length + 12) ≤ maxTime) :
    let p := linkProg1 P R p_A
    ∃ c' : RAMCfg (linkRegs R.r (r_A + 2)),
      ramExec (spec := W) P.w p maxTime c = ramExec (spec := W) P.w p maxTime c' ∧
      c'.pc = P.preRelocPC₁ R ∧ c'.queries = c.queries ∧ c'.time ≤ c.time + (42 * qBits.length + 12) ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico 0 P.memTop ∧ PhaseRel P.w P.bankBase P.bankSize c_R0 c' ∧
      c'.data.regs regStage = c.data.regs regStage - 1 ∧
      unpackWords P.w c'.data.mem P.qSaveBase qBits.length = qBits ∧
      (∀ a < P.bankBase, c'.data.mem a = c.data.mem a) ∧
      (∀ a, P.qSaveBase + P.saveWords ≤ a → c'.data.mem a = c.data.mem a) ∧
      ∀ rg : Fin (linkRegs R.r (r_A + 2)),
        rg ∉ [regStage, regOutPtr, regOutLen, regSrcB, regCur, regTmp1, regTmp2, regTmp3] →
        c'.data.regs rg = c.data.regs rg :=
  segQPre_pos_exec false hL hqLen hLoadR c hpc
    ⟨hZero, hOne, hW, hBank, hBankSz, hCaps, hRegsR, hMemR⟩ hStagePos hStageFit hQUnp hQInBank0 hTime

/-- **Glue 12 (`segQPre2_pos_exec`):** Stage-2 query-prefix execution (`Link2At` seam wrapper). -/
theorem segQPre2_pos_exec (hL : PrimLink2Layout P p_A)
    {snap_R : RAMSnapshot R.r} {qBits : List Bool} {c_R0 : RAMCfg R.r}
    (hqLen : qBits.length ≤ P.n) (hLoadR : ramLoad P.w snap_R qBits = some c_R0)
    (c : RAMCfg (linkRegs R.r (r_A + 2))) (hpc : c.pc = P.qHandlerPC₂ R)
    (hZero : c.data.regs regZero = 0) (hOne : c.data.regs regOne = 1) (hW : c.data.regs regW = P.w)
    (hBank : c.data.regs regBank = P.bankBase) (hBankSz : c.data.regs regBankSz = P.bankSize)
    (hCaps : ∀ j : Fin 4, Fits P.w (c.data.regs (capReg j)))
    (hRegsR : ∀ i : Fin R.r, c.data.regs (fR i) = snap_R.data.regs i)
    (hMemR : ∀ a < P.bankSize, c.data.mem (P.bankBase + a) = snap_R.data.mem a)
    (hStagePos : 0 < c.data.regs regStage) (hStageFit : Fits P.w (c.data.regs regStage))
    (hQUnp : unpackWords P.w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) = qBits)
    (hQInBank0 : c.data.regs regAPtr + wordsFor P.w (c.data.regs regALen) ≤ P.bankBase)
    (hTime : c.time + (42 * qBits.length + 12) ≤ maxTime) :
    let p := linkProg2 P R p_A
    ∃ c' : RAMCfg (linkRegs R.r (r_A + 2)),
      ramExec (spec := W) P.w p maxTime c = ramExec (spec := W) P.w p maxTime c' ∧
      c'.pc = P.postRelocPC₂ R ∧ c'.queries = c.queries ∧ c'.time ≤ c.time + (42 * qBits.length + 12) ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico 0 P.memTop ∧ PhaseRel P.w P.bankBase P.bankSize c_R0 c' ∧
      c'.data.regs regStage = c.data.regs regStage - 1 ∧
      unpackWords P.w c'.data.mem P.qSaveBase qBits.length = qBits ∧
      (∀ a < P.bankBase, c'.data.mem a = c.data.mem a) ∧
      (∀ a, P.qSaveBase + P.saveWords ≤ a → c'.data.mem a = c.data.mem a) ∧
      ∀ rg : Fin (linkRegs R.r (r_A + 2)),
        rg ∉ [regStage, regOutPtr, regOutLen, regSrcB, regCur, regTmp1, regTmp2, regTmp3] →
        c'.data.regs rg = c.data.regs rg :=
  segQPre_pos_exec true hL hqLen hLoadR c hpc
    ⟨hZero, hOne, hW, hBank, hBankSz, hCaps, hRegsR, hMemR⟩ hStagePos hStageFit hQUnp hQInBank0 hTime

/-- Shared helper: execute `.jump (advDispBasePC advBase p_A)` followed by `binTreeAux` return
dispatch inside `compileAdvUnit`, landing at `advBase + pc_k + 1` in `≤ 2 * P.w + 3` steps. -/
private theorem dispatchReturn_exec {p : RAMProgram (linkRegs R.r (r_A + 2))}
    (hL : PrimLink2Layout P p_A)
    {advBase qH hH faultPC k pc_k : ℕ} {ptr_k len_k outR_k outLen_k : Fin r_A}
    (hUnit : ProgAt p advBase
      (compileAdvUnit embA2 regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
        advBase qH hH faultPC p_A))
    (hkLt : k < (advQuerySitesAux 0 p_A).length)
    (hSite : (advQuerySitesAux 0 p_A)[k]? = some (pc_k, ptr_k, len_k, outR_k, outLen_k))
    (c : RAMCfg (linkRegs R.r (r_A + 2)))
    (hJump : p[c.pc]? = some (.jump (advDispBasePC advBase p_A)))
    (hRet : c.data.regs regRetIdx = k) (hTime : c.time + (2 * P.w + 3) ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs R.r (r_A + 2)),
      ramExec (spec := W) P.w p maxTime c = ramExec (spec := W) P.w p maxTime c' ∧
      c'.pc = advBase + pc_k + 1 ∧ c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧
      c'.touched = c.touched ∧ c'.time ≤ c.time + (2 * P.w + 3) ∧
      c'.data.regs (embA2 outLen_k) = c.data.regs regSrcB ∧
      ∀ rg, rg ≠ regTmp1 → rg ≠ embA2 outLen_k → c'.data.regs rg = c.data.regs rg := by
  let qSites := advQuerySitesAux 0 p_A
  let leaves := advDispLeaves (embA2 (r_R := R.r)) advBase qSites
  have hTree : ProgAt p (advDispBasePC advBase p_A)
      (binTreeAux regRetIdx regTmp1 regSrcB (advDispFuel qSites.length) 0
        (advDispBasePC advBase p_A) leaves) :=
    progAt_right hUnit (by
      simp only [List.length_append, TransducerLink2.compileAdvBodyAux_length,
        TransducerLink2.compileQueryStubsAux_length, TransducerLink2.compileHaltStubs_length,
        advDispBasePC]; pm_omega)
  let c₁ := RAMCfg.mk (advDispBasePC advBase p_A) c.data (c.time + 1) c.queries c.touched
  have hs0 : ramExec (spec := W) P.w p maxTime c = ramExec (spec := W) P.w p maxTime c₁ :=
    exec_jump (spec := W) (maxTime := maxTime) c hJump (by pm_omega)
  have hFuelLe := hL.hDispFuelLe
  obtain ⟨c₂, hs1, hpc2, hmem2, hq2, htc2, ht2, hout2, hFr2⟩ :=
    binTreeAux_exec (spec := W) (w := P.w) (maxTime := maxTime)
      regRetIdx regTmp1 regSrcB (by fast_ram_ne) (by fast_ram_ne)
      (advDispFuel qSites.length) 0 (advDispBasePC advBase p_A) leaves k
      (by simp [leaves, advDispLeaves, qSites, hkLt])
      (by simp only [leaves, advDispLeaves, List.length_map]; exact le_two_pow_advDispFuel _)
      (by simp only [Nat.zero_add, leaves, advDispLeaves, List.length_map]
          exact lt_of_le_of_lt (advQuerySitesAux_length_le 0 p_A) hL.hPLenFits)
      hTree c₁ rfl (by simp [c₁, hRet]) (by dsimp [c₁, qSites]; pm_omega)
  have hLeafEq : leaves[k]'(by simp [leaves, advDispLeaves, qSites, hkLt]) =
      (embA2 outLen_k, advBase + pc_k + 1) := by
    have hqK : qSites[k] = (pc_k, ptr_k, len_k, outR_k, outLen_k) :=
      Option.some.inj ((List.getElem?_eq_getElem hkLt).symm.trans hSite)
    simp [leaves, advDispLeaves, hqK]
  rw [hLeafEq] at hpc2 hout2 hFr2
  exact ⟨c₂, hs0.trans hs1, hpc2, hmem2, hq2, htc2, by dsimp [c₁, qSites] at ht2; pm_omega, hout2, hFr2⟩

/-- **Glue 4 (`segPostPre1_pause_exec`):** executes `segPostPre1` on a paused output `true :: chBits`. -/
theorem segPostPre1_pause_exec (hL : PrimLink2Layout P p_A) {chBits : List Bool}
    (c : RAMCfg (linkRegs R.r (r_A + 2))) (hpc : c.pc = P.postPrePC₁ R)
    (hZero : c.data.regs regZero = 0) (hOne : c.data.regs regOne = 1) (hW : c.data.regs regW = P.w)
    (hFitOutLen : Fits P.w (c.data.regs regOutLen))
    (hOutUnp : unpackWords P.w c.data.mem (c.data.regs regOutPtr) (c.data.regs regOutLen) =
      true :: chBits)
    (hOutRange : P.bankBase ≤ c.data.regs regOutPtr ∧
      c.data.regs regOutPtr + wordsFor P.w (c.data.regs regOutLen) ≤ P.ioOutBase)
    (hWordsFit : ∀ q < wordsFor P.w (c.data.regs regOutLen),
      c.data.mem (c.data.regs regOutPtr + q) < 2 ^ P.w)
    (hTime : c.time + (17 * (wordsFor P.w (c.data.regs regOutLen) / 2) +
      6 * P.saveWords + wordsFor P.w (c.data.regs regOutLen) + 29) ≤ maxTime) :
    let p := linkProg1 P R p_A
    let nw := wordsFor P.w (c.data.regs regOutLen)
    ∃ (c_end : RAMCfg (linkRegs R.r (r_A + 2))) (m_mid : ℕ → ℕ),
      ramExec (spec := W) P.w p maxTime c = pure (some (chBits, c_end)) ∧
      c_end.queries = c.queries ∧
      c_end.time ≤ c.time + (17 * (nw / 2) + 6 * P.saveWords + nw + 29) ∧
      c_end.touched ⊆ c.touched ∪ Finset.Ico 0 P.memTop ∧
      c_end.data.regs regPaused = 1 ∧
      c_end.data.mem = copyMemRange m_mid 0 P.saveBase P.saveWords ∧
      (∀ a < P.ioOutBase, m_mid a = c.data.mem a) ∧
      (∀ a, P.qSaveBase ≤ a → m_mid a = c.data.mem a) ∧
      ∀ rg : Fin (linkRegs R.r (r_A + 2)),
        rg ∉ [regSrcB, regTmp3, regCur, regTmp1, regStage, regPaused, regOutLen, regTmp2] →
        c_end.data.regs rg = c.data.regs rg := by
  intro p nw; have hF := hL.memFacts
  have hOutLenEq : c.data.regs regOutLen = chBits.length + 1 :=
    (unpackWords_length (w := P.w) (by pm_omega) _ _ _).symm.trans (by rw [hOutUnp, List.length_cons])
  obtain ⟨hOutPos, hBit0, _⟩ := unpackWords_head_of_decode_bool hF.1 c.data.mem
    (c.data.regs regOutPtr) (c.data.regs regOutLen) (by rw [hOutUnp]; rfl)
  have hAnd1 : c.data.mem (c.data.regs regOutPtr) &&& 1 = 1 := by
    rw [← TransducerLink2.testBit_zero_eq_and_one, hBit0]; rfl
  obtain ⟨_, _, _, _, _, _, hSeg, _⟩ := linkProg1_segments P R p_A
  set base := P.postPrePC₁ R
  obtain ⟨hS0_9, _⟩ := ProgAt.split_append hSeg; obtain ⟨hS0_8, _⟩ := ProgAt.split_append hS0_9
  obtain ⟨hS0_7, _⟩ := ProgAt.split_append hS0_8; obtain ⟨hS0_6, _⟩ := ProgAt.split_append hS0_7
  obtain ⟨hS0_5, _⟩ := ProgAt.split_append hS0_6; obtain ⟨hS0_4, _⟩ := ProgAt.split_append hS0_5
  obtain ⟨hS0_3, hTailHalt⟩ := ProgAt.split_append hS0_4
  obtain ⟨hS0_2, hCopy0⟩ := ProgAt.split_append hS0_3
  obtain ⟨hS0_1, hConstP0⟩ := ProgAt.split_append hS0_2
  obtain ⟨hHdr, hShift0⟩ := ProgAt.split_append hS0_1
  let hdrIs : List (RAMInstr (linkRegs R.r (r_A + 2))) :=
    [.branch (.eq regOutLen regZero) (base + 51), .load regTmp1 regOutPtr,
     .bin .and regTmp1 regTmp1 regOne, .branch (.eq regTmp1 regZero) (base + 51)]
  obtain ⟨s4, eHdr, hpc4, hd4, ht4, hq4, htc4⟩ :=
    ramExec_straight_ex (spec := W) (w := P.w) (maxTime := maxTime) (is := hdrIs) hHdr hpc rfl
      ⟨by change _ ≠ _; rw [hOutLenEq, hZero]; pm_omega,
       by fast_ram_upd; rw [hOne, hAnd1]; exact hL.fits_small (by decide),
       by change _ ≠ _; fast_ram_upd; rw [hOne, hAnd1, hZero]; decide, trivial⟩
      (by dsimp [hdrIs]; clear * - hTime; pm_omega)
  have hs4_mem : s4.data.mem = c.data.mem := hd4 ▸ straightData_mem_of_no_store hdrIs c.data rfl
  have hs4_tc : s4.touched = insert (c.data.regs regOutPtr) c.touched := by
    rw [htc4]; dsimp [hdrIs, straightTouched]
  have hs4_Fr : ∀ rg, rg ≠ regTmp1 → s4.data.regs rg = c.data.regs rg := fun rg hne =>
    hd4 ▸ straightData_regs_of_not_mem hdrIs c.data rg
      (by simpa [hdrIs, straightWrittenRegs] using hne)
  obtain ⟨c₁, esh, hpc1, hc1_Stg, hc1_SB, hc1_unp, hc1_memOut, hq1, htc1, ht1, hFr1⟩ :=
    wordShiftRight1Code_exec (spec := W) (w := P.w) (maxTime := maxTime) hF.1
      (by simpa [base] using hShift0) s4 (by dsimp [hdrIs] at hpc4; exact hpc4)
      ((hs4_Fr _ (by fast_ram_ne)).trans hZero) ((hs4_Fr _ (by fast_ram_ne)).trans hOne)
      ((hs4_Fr _ (by fast_ram_ne)).trans hW) (by rw [hs4_Fr _ (by fast_ram_ne)]; exact hOutPos)
      (by rw [hs4_Fr _ (by fast_ram_ne)]; exact hFitOutLen)
      (by rw [hs4_mem, hs4_Fr _ (by fast_ram_ne), hs4_Fr _ (by fast_ram_ne)]; exact hWordsFit)
      (by rw [hs4_Fr _ (by fast_ram_ne), hs4_Fr _ (by fast_ram_ne)]; exact hOutRange.2)
      (by rw [hs4_Fr _ (by fast_ram_ne)]; exact hL.fits_le (by pm_omega))
      (by rw [hs4_Fr _ (by fast_ram_ne)]; dsimp [hdrIs, nw] at ht4 hTime ⊢; clear * - ht4 hTime; pm_omega)
  rw [hs4_Fr _ (by fast_ram_ne), hs4_Fr _ (by fast_ram_ne)] at hc1_unp htc1
  rw [hs4_mem] at hc1_unp; rw [hs4_Fr _ (by fast_ram_ne)] at hc1_SB ht1 hc1_memOut
  let c₂ : RAMCfg (linkRegs R.r (r_A + 2)) :=
    ⟨base + 41, c₁.data.set regPaused 1, c₁.time + 1, c₁.queries, c₁.touched⟩
  have ec2 : ramExec (spec := W) P.w p maxTime c₁ = ramExec (spec := W) P.w p maxTime c₂ := by
    simpa [c₂, hpc1, Nat.add_assoc] using exec_const (spec := W) (w := P.w) (maxTime := maxTime) c₁
      (by rw [hpc1]; simpa [base, Nat.add_assoc] using hConstP0 0 (by simp))
      (hL.fits_small (by decide)) (by dsimp [hdrIs, nw] at ht4 ht1 hTime; clear * - ht4 ht1 hTime; pm_omega)
  obtain ⟨c₃, ecp, hpc3, hmem3, hq3, htc3, ht3, hFr3⟩ :=
    copyW_exec (W := W) (maxTime := maxTime) hL 0 P.saveBase P.saveWords (base + 41)
      (by pm_omega) (by pm_omega) (Or.inl (by pm_omega)) (by simpa [base, Nat.add_assoc] using hCopy0) c₂ rfl
      (by dsimp only [c₂, RAMData.set]; rw [Function.update_of_ne (by fast_ram_ne)]
          exact (hFr1 _ (by l2_nm)).trans ((hs4_Fr _ (by fast_ram_ne)).trans hOne))
      (by dsimp [c₂, hdrIs, nw] at ht4 ht1 hTime ⊢; clear * - ht4 ht1 hTime; pm_omega)
  have hc3_Stg : c₃.data.regs regStage = P.ioOutBase :=
    (hFr3 _ (by l2_nm)).trans (by dsimp only [c₂, RAMData.set]; rw [Function.update_of_ne (by fast_ram_ne)]; exact hc1_Stg)
  have hc3_SB : c₃.data.regs regSrcB = chBits.length :=
    (hFr3 _ (by l2_nm)).trans (by dsimp only [c₂, RAMData.set]; rw [Function.update_of_ne (by fast_ram_ne)]; rw [hc1_SB, hOutLenEq]; pm_omega)
  have hChWordsLe : wordsFor P.w chBits.length ≤ nw := wordsFor_mono P.w (by rw [hOutLenEq]; pm_omega)
  have hc3_unp : unpackWords P.w c₃.data.mem (c₃.data.regs regStage) (c₃.data.regs regSrcB) = chBits := by
    rw [hc3_Stg, hc3_SB]
    exact (unpackWords_congr (mem₂ := c₁.data.mem) P.w _ _ fun _ _ => by
      rw [hmem3, copyMemRange_out (Or.inl (by pm_omega))]; rfl).trans
      (by rw [show chBits.length = c.data.regs regOutLen - 1 by pm_omega, hc1_unp, hOutUnp]; rfl)
  obtain ⟨c_end, eHalt, hqE, htE, htcE, hdataE⟩ :=
    halt_exec_helper (W := W) (maxTime := maxTime) hL c₃
      (by rw [hpc3]; simpa [base, Nat.add_assoc] using hTailHalt 0 (by simp)) hc3_unp
      (by rw [hc3_Stg, hc3_SB]; pm_omega)
      (by rw [hc3_SB]; dsimp [c₂, hdrIs, nw] at ht4 ht1 ht3 hTime ⊢
          clear * - ht4 ht1 ht3 hChWordsLe hTime; pm_omega)
  have htc1_sub : c₁.touched ⊆ c.touched ∪ Finset.Ico 0 P.memTop :=
    htc1.trans (tc_union_ico (by pm_omega) (tc_union_ico (by pm_omega)
      (hs4_tc ▸ tc_ins (by pm_omega) Finset.subset_union_left)))
  refine ⟨c_end, c₁.data.mem, eHdr.trans (esh.trans (ec2.trans (ecp.trans eHalt))),
    by rw [hqE, hq3, hq1, hq4],
    by rw [htE, hc3_SB]; dsimp [c₂, hdrIs, nw] at ht4 ht1 ht3 ⊢; clear * - ht4 ht1 ht3 hChWordsLe; pm_omega,
    tc_trans (htc3 ▸ tc_union_ico (by pm_omega) (tc_union_ico (by pm_omega) htc1_sub)) htcE,
    by rw [hdataE, hFr3 _ (by l2_nm)]; simp [c₂, RAMData.set],
    by rw [hdataE, hmem3]; rfl,
    fun a ha => by rw [hc1_memOut a (Or.inl ha), hs4_mem],
    fun a ha => by rw [hc1_memOut a (Or.inr (by pm_omega)), hs4_mem],
    fun rg hrg => by
      rw [hdataE, hFr3 rg (by l2_sub hrg)]; dsimp [c₂, RAMData.set]
      rw [Function.update_of_ne (by l2_sub hrg)]
      exact (hFr1 rg hrg).trans (hs4_Fr rg (by l2_sub hrg))⟩

/-- Unified response-length clamp helper covering both `segPostPre1` (`withTag = true`) and
`segPostStage2` (`withTag = false`). -/
private theorem clampResp_exec_core {p : RAMProgram (linkRegs R.r (r_A + 2))}
    (hL : PrimLink2Layout P p_A) (withTag : Bool) {base packPC : ℕ} {respBits : List Bool}
    (hClamp : ProgAt p base
      [.const regTmp1 (if withTag then P.nAns + 1 else P.nAns),
       .branch (.lt regTmp1 regOutLen) (base + 3), .jump packPC])
    (hWC : ProgAt p (base + 3)
      (writeConstWordsCode regTmp1 regTmp2 P.ioOutBase
        (packBits P.w (if withTag then false :: P.dAnsBits else P.dAnsBits))))
    (hSet : ProgAt p (base + 3 + 3 * (if withTag then P.wAns1 else P.wAns2))
      [.const regOutPtr P.ioOutBase,
       .const regOutLen (if withTag then P.dAnsBits.length + 1 else P.dAnsBits.length)])
    (hPackEq : packPC = base + 5 + 3 * (if withTag then P.wAns1 else P.wAns2))
    (c : RAMCfg (linkRegs R.r (r_A + 2))) (hpc : c.pc = base)
    (hOutUnp : unpackWords P.w c.data.mem (c.data.regs regOutPtr) (c.data.regs regOutLen) =
      if withTag then false :: respBits else respBits)
    (hOutRange : P.bankBase ≤ c.data.regs regOutPtr ∧
      c.data.regs regOutPtr + wordsFor P.w (c.data.regs regOutLen) ≤ P.ioOutBase)
    (hTime : c.time + 8 ≤ maxTime) :
    let effResp := if respBits.length ≤ P.n then respBits else P.dAnsBits
    ∃ c_pk : RAMCfg (linkRegs R.r (r_A + 2)),
      ramExec (spec := W) P.w p maxTime c = ramExec (spec := W) P.w p maxTime c_pk ∧
      c_pk.pc = packPC ∧ c_pk.queries = c.queries ∧ c_pk.time ≤ c.time + 8 ∧
      c_pk.touched ⊆ c.touched ∪ Finset.Ico 0 P.memTop ∧
      c_pk.data.regs regOutLen = (if withTag then effResp.length + 1 else effResp.length) ∧
      unpackWords P.w c_pk.data.mem (c_pk.data.regs regOutPtr) (c_pk.data.regs regOutLen) =
        (if withTag then false :: effResp else effResp) ∧
      P.bankBase ≤ c_pk.data.regs regOutPtr ∧
      c_pk.data.regs regOutPtr + wordsFor P.w (c_pk.data.regs regOutLen) ≤ P.qSaveBase ∧
      (∀ a < P.ioOutBase, c_pk.data.mem a = c.data.mem a) ∧
      (∀ a, P.qSaveBase ≤ a → c_pk.data.mem a = c.data.mem a) ∧
      ∀ rg, rg ∉ ([regOutPtr, regOutLen, regTmp1, regTmp2] : List _) →
        c_pk.data.regs rg = c.data.regs rg := by
  intro effResp; have hF := hL.memFacts
  have hOutLenEq : c.data.regs regOutLen = if withTag then respBits.length + 1 else respBits.length := by
    have h := (unpackWords_length (by pm_omega) c.data.mem (c.data.regs regOutPtr)
      (c.data.regs regOutLen)).symm.trans (congrArg List.length hOutUnp)
    cases withTag <;> simpa using h
  have hFitCap : Fits P.w (if withTag then P.nAns + 1 else P.nAns) := by
    have h1 := hL.fits_nAns1
    cases withTag <;> (unfold Fits at h1 ⊢; simp only [Bool.false_eq_true, ↓reduceIte]; pm_omega)
  by_cases hShort : respBits.length ≤ P.n
  · have hEff : effResp = respBits := ite_eq_left_iff.2 fun h => absurd hShort h
    let pre2 : List (RAMInstr (linkRegs R.r (r_A + 2))) :=
      [.const regTmp1 (if withTag then P.nAns + 1 else P.nAns),
       .branch (.lt regTmp1 regOutLen) (base + 3)]
    have hEx := ramExec_straight_jump_noMem (spec := W) (w := P.w) (maxTime := maxTime)
      (is := pre2) (target := packPC) hClamp hpc rfl
      ⟨hFitCap, by change ¬ _ < _; fast_ram_upd; rw [hOutLenEq, hL.hNAnsEq]
                   cases withTag <;> (simp only [Bool.false_eq_true, ↓reduceIte]; pm_omega), trivial⟩
      (by dsimp [pre2]; pm_omega)
    refine ⟨_, hEx, rfl, rfl, by dsimp [pre2]; pm_omega, Finset.subset_union_left,
      by dsimp [pre2]; fast_ram_upd; rw [hOutLenEq, hEff],
      by dsimp [pre2]; fast_ram_upd; rw [hEff]; exact hOutUnp,
      by dsimp [pre2]; fast_ram_upd; exact hOutRange.1, by dsimp [pre2]; fast_ram_upd; pm_omega,
      fun _ _ => rfl, fun _ _ => rfl,
      fun rg hrg => by dsimp [pre2, straightData, RAMData.set]; exact Function.update_of_ne (by l2_sub hrg) _ _⟩
  · have hEff : effResp = P.dAnsBits := ite_eq_right_iff.2 fun h => absurd h hShort
    obtain ⟨hPre2, _⟩ := ProgAt.split_append (s₁ :=
      [.const regTmp1 (if withTag then P.nAns + 1 else P.nAns),
       .branch (.lt regTmp1 regOutLen) (base + 3)]) hClamp
    let s2 : RAMCfg (linkRegs R.r (r_A + 2)) :=
      ⟨base + 3, ⟨(straightData [.const regTmp1 (if withTag then P.nAns + 1 else P.nAns)] c.data).regs,
        c.data.mem⟩, c.time + 2, c.queries, c.touched⟩
    have eBr : ramExec (spec := W) P.w p maxTime c = ramExec (spec := W) P.w p maxTime s2 :=
      ramExec_straight_branch_true_noMem (spec := W) (w := P.w) (maxTime := maxTime)
        (is := [.const regTmp1 (if withTag then P.nAns + 1 else P.nAns)]) hPre2 hpc rfl
        ⟨hFitCap, trivial⟩
        (by change _ < _; fast_ram_upd; rw [hOutLenEq, hL.hNAnsEq]
            cases withTag <;> (simp only [Bool.false_eq_true, ↓reduceIte]; pm_omega)) (by simp; pm_omega)
    have hwAnsLe : (packBits P.w (if withTag then false :: P.dAnsBits else P.dAnsBits)).length ≤ 1 := by
      cases withTag
      · simpa [Link2Params.wAns2] using hL.hwAns2Le
      · simpa [Link2Params.wAns1] using le_of_eq hL.hwAns1Eq
    have hwAnsEq : (packBits P.w (if withTag then false :: P.dAnsBits else P.dAnsBits)).length =
        if withTag then P.wAns1 else P.wAns2 := by cases withTag <;> rfl
    obtain ⟨s3, ewc, hpc3, hmem3, hq3, htc3, ht3, hFr3⟩ :=
      wcw_exec (W := W) (maxTime := maxTime) hL (if withTag then false :: P.dAnsBits else P.dAnsBits)
        P.ioOutBase (base + 3) s2 hWC (by pm_omega) rfl (by dsimp [s2]; pm_omega)
    let set2 : List (RAMInstr (linkRegs R.r (r_A + 2))) :=
      [.const regOutPtr P.ioOutBase,
       .const regOutLen (if withTag then P.dAnsBits.length + 1 else P.dAnsBits.length)]
    have eSet := ramExec_straight_noMem (spec := W) (w := P.w) (maxTime := maxTime) hSet
      (by rw [← hwAnsEq]; exact hpc3) rfl
      ⟨hL.fits_le (by pm_omega),
       hL.fits_small (by have := hL.hdAns; cases withTag <;> (simp only [Bool.false_eq_true, ↓reduceIte]; pm_omega)),
       trivial⟩ (by dsimp [set2]; rw [ht3]; dsimp [s2]; pm_omega)
    refine ⟨_, eBr.trans (ewc.trans eSet), by dsimp [set2]; pm_omega, hq3,
      by dsimp [set2]; rw [ht3]; dsimp [s2]; pm_omega,
      htc3.trans (tc_union_ico (by pm_omega) Finset.subset_union_left),
      by dsimp [set2]; fast_ram_upd; rw [hEff],
      by dsimp [set2]; fast_ram_upd; rw [hEff, hmem3]
         rw [show (if withTag then P.dAnsBits.length + 1 else P.dAnsBits.length) =
           (if withTag then false :: P.dAnsBits else P.dAnsBits).length by cases withTag <;> simp]
         exact unpackWords_writeWords_packBits (w := P.w) (by pm_omega) _ P.ioOutBase _,
      by dsimp [set2]; fast_ram_upd; pm_omega,
      by dsimp [set2]; fast_ram_upd
         have hLen1 : (if withTag then P.dAnsBits.length + 1 else P.dAnsBits.length) ≤ P.w := by
           have := hL.hdAns; have := hL.hw64; cases withTag <;> simp <;> pm_omega
         have := wordsFor_le_one_of_le (w := P.w) (by pm_omega) hLen1; pm_omega,
      fun a ha => by rw [hmem3, writeWords_out _ P.ioOutBase _ a (Or.inl ha)],
      fun a ha => by rw [hmem3, writeWords_out _ P.ioOutBase _ a (Or.inr (by pm_omega))],
      fun rg hrg => by
        dsimp [set2, straightData, RAMData.set]
        rw [Function.update_of_ne (by l2_sub hrg), Function.update_of_ne (by l2_sub hrg),
          hFr3 rg (by l2_sub hrg) (by l2_sub hrg)]
        dsimp [s2, straightData, RAMData.set]; exact Function.update_of_ne (by l2_sub hrg) _ _⟩

/-- **Glue 5 (`segPostPre1_cont_exec`):** executes `segPostPre1` + `compileAdvUnit` return dispatch
on a continue output `false :: respBits`. -/
theorem segPostPre1_cont_exec (hL : PrimLink2Layout P p_A)
    {qBits respBits : List Bool} {k pc_k : ℕ} {ptr_k len_k outR_k outLen_k : Fin r_A}
    (hqLen : qBits.length ≤ P.n) (hkLt : k < (advQuerySitesAux 0 p_A).length)
    (hSite : (advQuerySitesAux 0 p_A)[k]? = some (pc_k, ptr_k, len_k, outR_k, outLen_k))
    (c : RAMCfg (linkRegs R.r (r_A + 2))) (hpc : c.pc = P.postPrePC₁ R)
    (hZero : c.data.regs regZero = 0) (hOne : c.data.regs regOne = 1) (hW : c.data.regs regW = P.w)
    (hALen : c.data.regs regALen = qBits.length) (hRet : c.data.regs regRetIdx = k)
    (hQSave : unpackWords P.w c.data.mem P.qSaveBase qBits.length = qBits)
    (hOutUnp : unpackWords P.w c.data.mem (c.data.regs regOutPtr) (c.data.regs regOutLen) =
      false :: respBits)
    (hOutRange : P.bankBase ≤ c.data.regs regOutPtr ∧
      c.data.regs regOutPtr + wordsFor P.w (c.data.regs regOutLen) ≤ P.ioOutBase)
    (_hFitOutPtrWord : Fits P.w (c.data.mem (c.data.regs regOutPtr)))
    (hAOutBank0 : c.data.regs regAOut +
      wordsFor P.w (qBits.length + (if respBits.length ≤ P.n then respBits else P.dAnsBits).length) ≤
        P.bankBase)
    (hTime : c.time + (42 * P.n + 2 * P.w + 25) ≤ maxTime) :
    let p := linkProg1 P R p_A
    let effResp := if respBits.length ≤ P.n then respBits else P.dAnsBits
    ∃ c' : RAMCfg (linkRegs R.r (r_A + 2)),
      ramExec (spec := W) P.w p maxTime c = ramExec (spec := W) P.w p maxTime c' ∧
      c'.pc = P.advBasePC₁ R + pc_k + 1 ∧ c'.queries = c.queries ∧
      c'.time ≤ c.time + (42 * P.n + 2 * P.w + 25) ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico 0 P.memTop ∧
      c'.data.regs regPaused = 2 ∧ c'.data.regs (embA2 outLen_k) = (qBits ++ effResp).length ∧
      (∀ a < P.bankBase,
        c'.data.mem a =
          writeWords c.data.mem (c.data.regs regAOut) (packBits P.w (qBits ++ effResp)) a) ∧
      (∀ a, P.bankBase ≤ a → a < P.ioOutBase → c'.data.mem a = c.data.mem a) ∧
      (∀ a, P.qSaveBase ≤ a → c'.data.mem a = c.data.mem a) ∧
      ∀ rg : Fin (linkRegs R.r (r_A + 2)),
        rg ∉ [embA2 outLen_k, regOutPtr, regOutLen, regPaused, regSrcB, regCur,
          regTmp1, regTmp2, regTmp3] →
        c'.data.regs rg = c.data.regs rg := by
  intro p effResp; have hF := hL.memFacts
  change c.data.regs regAOut + wordsFor P.w (qBits.length + effResp.length) ≤ P.bankBase at hAOutBank0
  have hEffLen : effResp.length ≤ P.n := by
    dsimp [effResp]; split_ifs with hle; exact hle
    have := hL.hdAns; have := hL.hnMin; unfold ramWireMin at this; pm_omega
  have hOutLenEq : c.data.regs regOutLen = respBits.length + 1 :=
    (unpackWords_length (w := P.w) (by pm_omega) _ _ _).symm.trans (by rw [hOutUnp, List.length_cons])
  obtain ⟨_, hBit0, _⟩ := unpackWords_head_of_decode_bool hF.1 c.data.mem
    (c.data.regs regOutPtr) (c.data.regs regOutLen) (by rw [hOutUnp]; rfl)
  have hAnd0 : c.data.mem (c.data.regs regOutPtr) &&& 1 = 0 := by
    rw [← TransducerLink2.testBit_zero_eq_and_one, hBit0]; rfl
  obtain ⟨_, _, _, _, _, _, hSeg, _, _, _, _, hAdvUnit, _⟩ := linkProg1_segments P R p_A
  set base := P.postPrePC₁ R; set packPC := base + 56 + 3 * P.wAns1
  obtain ⟨hS0_9, _⟩ := ProgAt.split_append hSeg; obtain ⟨hS0_8, _⟩ := ProgAt.split_append hS0_9
  obtain ⟨hS0_7, _⟩ := ProgAt.split_append hS0_8; obtain ⟨hS0_6, _⟩ := ProgAt.split_append hS0_7
  obtain ⟨hS0_5, _⟩ := ProgAt.split_append hS0_6; obtain ⟨hS0_4, _⟩ := ProgAt.split_append hS0_5
  obtain ⟨hS0_3, _⟩ := ProgAt.split_append hS0_4; obtain ⟨hS0_2, _⟩ := ProgAt.split_append hS0_3
  obtain ⟨hS0_1, _⟩ := ProgAt.split_append hS0_2; obtain ⟨hHdr, _⟩ := ProgAt.split_append hS0_1
  have hLenWC : (writeConstWordsCode (r := linkRegs R.r (r_A + 2)) regTmp1 regTmp2
      P.ioOutBase (packBits P.w (false :: P.dAnsBits))).length = 3 * P.wAns1 := by simp [Link2Params.wAns1]
  let hdr3 : List (RAMInstr (linkRegs R.r (r_A + 2))) :=
    [.branch (.eq regOutLen regZero) (base + 51), .load regTmp1 regOutPtr,
     .bin .and regTmp1 regTmp1 regOne]
  let s4 : RAMCfg (linkRegs R.r (r_A + 2)) :=
    ⟨base + 51, straightData hdr3 c.data, c.time + 4, c.queries, straightTouched hdr3 c.data c.touched⟩
  have eHdr : ramExec (spec := W) P.w p maxTime c = ramExec (spec := W) P.w p maxTime s4 :=
    ramExec_straight_branch_true (spec := W) (w := P.w) (maxTime := maxTime) (is := hdr3) hHdr hpc
      ⟨by change _ ≠ _; rw [hOutLenEq, hZero]; pm_omega,
       by fast_ram_upd; rw [hOne, hAnd0]; exact hL.fits_le (by pm_omega), trivial⟩
      (by change _ = _; dsimp only [hdr3]; fast_ram_upd; rw [hOne, hAnd0, hZero])
      (by dsimp [hdr3]; clear * - hTime; pm_omega)
  have hs4_mem : s4.data.mem = c.data.mem := straightData_mem_of_no_store hdr3 c.data rfl
  have hs4_tc : s4.touched = insert (c.data.regs regOutPtr) c.touched := by
    dsimp [s4, hdr3, straightTouched]
  have hs4_Fr : ∀ rg, rg ≠ regTmp1 → s4.data.regs rg = c.data.regs rg := fun rg hne =>
    straightData_regs_of_not_mem hdr3 c.data rg (by simpa [hdr3, straightWrittenRegs] using hne)
  obtain ⟨_, hClamp3⟩ := ProgAt.split_append (s₁ := [.halt regStage regSrcB])
    (progAt_right hS0_4 (off' := base + 50) (by simp [wordShiftRight1Code_length, copyWordsCode_length]))
  obtain ⟨hSet2, hMid2⟩ := ProgAt.split_append
    (s₁ := [.const regOutPtr P.ioOutBase, .const regOutLen (P.dAnsBits.length + 1)])
    (progAt_right hS0_6 (off' := base + 54 + 3 * P.wAns1) (by
      simp only [List.length_append, hLenWC, wordShiftRight1Code_length, copyWordsCode_length]
      dsimp only [List.length]; pm_omega))
  obtain ⟨c_pk, eClamp, hpcPk, hqPk, htPk, htcPk, hPkOL, hPkUnp, hPkOP_lo, hPkOP_hi,
      hPkMemLo, hPkMemHi, hPkFr⟩ :=
    clampResp_exec_core (W := W) (maxTime := maxTime) hL true (base := base + 51) (packPC := packPC)
      hClamp3 (progAt_right hS0_5 (off' := base + 54) (by simp [wordShiftRight1Code_length, copyWordsCode_length]))
      hSet2 rfl s4 rfl
      (by rw [hs4_mem, hs4_Fr _ (by fast_ram_ne), hs4_Fr _ (by fast_ram_ne)]; exact hOutUnp)
      (by rw [hs4_Fr _ (by fast_ram_ne), hs4_Fr _ (by fast_ram_ne)]; exact hOutRange)
      (by dsimp [s4]; clear * - hTime; pm_omega)
  simp only [↓reduceIte] at hPkOL hPkUnp
  let mid2 : List (RAMInstr (linkRegs R.r (r_A + 2))) :=
    [.const regPaused P.qSaveBase, .const regSrcB 0]
  let p2 : RAMCfg (linkRegs R.r (r_A + 2)) :=
    ⟨packPC + 2, ⟨(straightData mid2 c_pk.data).regs, c_pk.data.mem⟩,
      c_pk.time + 2, c_pk.queries, c_pk.touched⟩
  have eMid2 : ramExec (spec := W) P.w p maxTime c_pk = ramExec (spec := W) P.w p maxTime p2 :=
    ramExec_straight_noMem (spec := W) (w := P.w) (maxTime := maxTime) (is := mid2)
      (AutoLinkNativeRamExec.ProgAt.congr_off hMid2 (by dsimp only [packPC, List.length]; pm_omega))
      hpcPk rfl ⟨hL.fits_le (by pm_omega), hL.fits_le (by pm_omega), trivial⟩
      (by dsimp [mid2, s4] at htPk ⊢; clear * - htPk hTime; pm_omega)
  have hp2_Fr : ∀ rg, rg ∉ ([regPaused, regSrcB, regOutPtr, regOutLen, regTmp1, regTmp2] : List _) →
      p2.data.regs rg = c.data.regs rg := fun rg hrg => by
    dsimp [p2, mid2, straightData, RAMData.set]
    rw [Function.update_of_ne (by l2_sub hrg), Function.update_of_ne (by l2_sub hrg)]
    exact (hPkFr rg (by l2_sub hrg)).trans (hs4_Fr rg (by l2_sub hrg))
  have hQWordsLt : wordsFor P.w qBits.length ≤ P.saveWords := by
    have := wordsFor_mono P.w (show qBits.length ≤ P.nIO by have := hL.hnIO_ge; pm_omega)
    dsimp [Link2Params.saveWords]; pm_omega
  have hFitTot : Fits P.w (qBits.length + effResp.length) :=
    hL.fits_small (by have := hL.hnMax; unfold ramWireMax at this; pm_omega)
  have hAOutQLe : c.data.regs regAOut + wordsFor P.w qBits.length ≤ P.bankBase :=
    le_trans (Nat.add_le_add_left (wordsFor_mono P.w (Nat.le_add_right _ _)) _) hAOutBank0
  have hp2_UnpQ : unpackWords P.w p2.data.mem P.qSaveBase qBits.length = qBits :=
    (unpackWords_congr P.w _ _ fun _ _ => (hPkMemHi _ (by pm_omega)).trans (congrFun hs4_mem _)).trans hQSave
  have hp2_AL : p2.data.regs regALen = qBits.length := (hp2_Fr _ (by l2_nm)).trans hALen
  have hp2_AO : p2.data.regs regAOut = c.data.regs regAOut := hp2_Fr _ (by l2_nm)
  obtain ⟨p3, estr, hpc3, hp3_SB, hp3_mem, hq3, htc3, ht3, hFr3⟩ :=
    streamAppendCode_exec (spec := W) (w := P.w) (maxTime := maxTime) (by pm_omega)
      (streamAppendRegs_std regPaused regALen regAOut regSrcB)
      (progAt_right hS0_7 (by simp only [List.length_append, hLenWC, wordShiftRight1Code_length, copyWordsCode_length]; dsimp only [List.length, packPC]; pm_omega))
      c_pk.data.mem [] p2 rfl
      ((hp2_Fr _ (by l2_nm)).trans hZero) ((hp2_Fr _ (by l2_nm)).trans hOne)
      ((hp2_Fr _ (by l2_nm)).trans hW) (by dsimp [p2, mid2]; fast_ram_upd)
      (by dsimp [p2]; rw [packBits_nil, writeWords_nil])
      (by right; rw [hp2_AO, hp2_AL]; dsimp [p2, mid2]; fast_ram_upd; simp only [Nat.zero_add]; pm_omega)
      (by rw [hp2_AL]; unfold Fits at hFitTot ⊢; pm_omega)
      (by rw [hp2_AL]; dsimp [p2, mid2]; fast_ram_upd; exact hL.fits_le (by pm_omega))
      (by simp only [List.length_nil, Nat.zero_add, hp2_AL]; unfold Fits at hFitTot ⊢; pm_omega)
      (by rw [hp2_AO, hp2_AL]; simp only [List.length_nil, Nat.zero_add]; exact hL.fits_le (by pm_omega))
      (by change p2.time + (21 * p2.data.regs regALen + 2) ≤ maxTime
          rw [hp2_AL]; dsimp [p2, s4] at htPk ⊢; clear * - htPk hqLen hTime; pm_omega)
  have hP2_P : p2.data.regs regPaused = P.qSaveBase := by dsimp [p2, mid2]; fast_ram_upd
  rw [hP2_P, hp2_AL, hp2_AO, hp2_UnpQ, List.nil_append] at hp3_mem
  rw [hp2_AL, List.length_nil, Nat.zero_add] at hp3_SB
  let p4 : RAMCfg (linkRegs R.r (r_A + 2)) :=
    ⟨packPC + 25, p3.data.set regPaused 2, p3.time + 1, p3.queries, p3.touched⟩
  have ep4 : ramExec (spec := W) P.w p maxTime p3 = ramExec (spec := W) P.w p maxTime p4 := by
    have hR := progAt_right hS0_8 (off' := packPC + 24)
      (by simp only [List.length_append, hLenWC, wordShiftRight1Code_length, copyWordsCode_length]
          dsimp only [List.length, packPC, streamAppendCode]; pm_omega)
    simpa [p4, show p3.pc = packPC + 24 by pm_omega] using
      exec_const (spec := W) (w := P.w) (maxTime := maxTime) p3
        (by rw [show p3.pc = packPC + 24 by pm_omega]; exact hR 0 (by simp))
        (hL.fits_small (by decide))
        (by rw [hp2_AL] at ht3; dsimp [p2, s4] at htPk ht3; clear * - htPk ht3 hqLen hTime; pm_omega)
  have hp4_Fr : ∀ rg, rg ∉ ([regPaused, regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List _) →
      p4.data.regs rg = c_pk.data.regs rg := fun rg hrg => by
    dsimp [p4, RAMData.set]; rw [Function.update_of_ne (by l2_sub hrg), hFr3 rg (by l2_sub hrg)]
    dsimp [p2, mid2, straightData, RAMData.set]
    rw [Function.update_of_ne (by l2_sub hrg), Function.update_of_ne (by l2_sub hrg)]
  have hp4_OP : p4.data.regs regOutPtr = c_pk.data.regs regOutPtr := hp4_Fr _ (by l2_nm)
  have hp4_OL : p4.data.regs regOutLen = effResp.length + 1 := (hp4_Fr _ (by l2_nm)).trans hPkOL
  have hp4_AO : p4.data.regs regAOut = c.data.regs regAOut :=
    (hp4_Fr _ (by l2_nm)).trans ((hPkFr _ (by l2_nm)).trans (hs4_Fr _ (by fast_ram_ne)))
  have hp4_SB : p4.data.regs regSrcB = qBits.length := by
    dsimp only [p4, RAMData.set]; rw [Function.update_of_ne (by fast_ram_ne)]; exact hp3_SB
  have hp4_UnpOut : unpackWords P.w p4.data.mem (p4.data.regs regOutPtr) (p4.data.regs regOutLen) =
      false :: effResp := by
    rw [hp4_OP, hp4_OL, ← hPkOL]
    exact (unpackWords_congr P.w _ _ fun _ _ => by
      dsimp [p4]; rw [hp3_mem, writeWords_out _ (c.data.regs regAOut) _ _
        (Or.inr (by rw [packBits_length (by pm_omega)]; pm_omega))]).trans hPkUnp
  obtain ⟨p5, ebs, hpc5, hp5_SB, hp5_mem, hq5, htc5, ht5, hFr5⟩ :=
    bitSliceAppendCode_exec (spec := W) (w := P.w) (maxTime := maxTime) (by pm_omega)
      (streamAppendRegs_std regOutPtr regOutLen regAOut regSrcB)
      (progAt_right hS0_9 (by simp only [List.length_append, hLenWC, wordShiftRight1Code_length, copyWordsCode_length]; dsimp only [List.length, packPC, streamAppendCode]; pm_omega))
      c_pk.data.mem qBits p4 rfl
      ((hp4_Fr _ (by l2_nm)).trans ((hPkFr _ (by l2_nm)).trans ((hs4_Fr _ (by fast_ram_ne)).trans hZero)))
      ((hp4_Fr _ (by l2_nm)).trans ((hPkFr _ (by l2_nm)).trans ((hs4_Fr _ (by fast_ram_ne)).trans hOne)))
      ((hp4_Fr _ (by l2_nm)).trans ((hPkFr _ (by l2_nm)).trans ((hs4_Fr _ (by fast_ram_ne)).trans hW)))
      hp4_SB (by rw [hp4_AO]; dsimp [p4]; exact hp3_mem)
      (by right; rw [hp4_AO, hp4_OP, hp4_OL]; simp only [Nat.add_sub_cancel]; exact le_trans hAOutBank0 hPkOP_lo)
      (by rw [hp4_OL]; exact hL.fits_small (by have := hL.hnMax; unfold ramWireMax at this; pm_omega))
      (by rw [hp4_OP, hp4_OL, ← hPkOL]; exact hL.fits_le (by pm_omega))
      (by rw [hp4_OL]; exact hL.fits_small (by have := hL.hnMax; unfold ramWireMax at this; pm_omega))
      (by rw [hp4_AO, hp4_OL]; simp only [Nat.add_sub_cancel]; exact hL.fits_le (by pm_omega))
      (by rw [hp4_OL]; dsimp [p4, p2, s4] at htPk ht3 ⊢; rw [hp2_AL] at ht3
          clear * - htPk ht3 hqLen hEffLen hTime; pm_omega)
  rw [hp4_UnpOut, List.drop_one, List.tail_cons, hp4_AO] at hp5_mem
  rw [hp4_OL, show effResp.length + 1 - 1 = effResp.length by pm_omega] at hp5_SB
  obtain ⟨c_end, edisp, hpcE, hmemE, hqE, htcE, htE, houtE, hFrE⟩ :=
    dispatchReturn_exec (W := W) (maxTime := maxTime) hL hAdvUnit hkLt hSite p5
      (by rw [show p5.pc = packPC + 48 by pm_omega]
          exact progAt_right hSeg (off' := packPC + 48)
            (by simp only [List.length_append, hLenWC, wordShiftRight1Code_length, copyWordsCode_length,
                  TransducerLink2.bitSliceAppendCode_length, streamAppendCode_length]
                dsimp only [List.length, packPC]; pm_omega) 0 (by simp))
      ((hFr5 _ (by l2_nm)).trans ((hp4_Fr _ (by l2_nm)).trans
        ((hPkFr _ (by l2_nm)).trans ((hs4_Fr _ (by fast_ram_ne)).trans hRet))))
      (by rw [hp4_OL] at ht5; rw [hp2_AL] at ht3; dsimp [p4, p2, s4] at htPk ht3 ht5
          clear * - htPk ht3 ht5 hqLen hEffLen hTime; pm_omega)
  have htcPk_sub := tc_trans (hs4_tc ▸ tc_ins (by pm_omega) Finset.subset_union_left) htcPk
  have htc3_sub : p3.touched ⊆ c.touched ∪ Finset.Ico 0 P.memTop := by
    rw [hP2_P, hp2_AL, hp2_AO] at htc3
    exact htc3.trans (tc_union_ico (by simp; pm_omega) (tc_union_ico (by pm_omega) htcPk_sub))
  refine ⟨c_end, eHdr.trans (eClamp.trans (eMid2.trans (estr.trans (ep4.trans (ebs.trans edisp))))),
    hpcE, by rw [hqE, hq5, hq3, hqPk],
    by rw [hp4_OL] at ht5; rw [hp2_AL] at ht3; dsimp [p4, p2, s4] at htPk ht3 ht5
       clear * - htPk ht3 ht5 htE hqLen hEffLen; pm_omega,
    by rw [htcE]; rw [hp4_OP, hp4_OL, ← hPkOL, hp4_AO] at htc5
       exact htc5.trans (tc_union_ico (by rw [hPkOL]; dsimp only [effResp] at hAOutBank0; simp; pm_omega)
         (tc_union_ico (by pm_omega) htc3_sub)),
    by rw [hFrE _ (by fast_ram_ne) (by l2_ne), hFr5 _ (by l2_nm)]; simp [p4, RAMData.set],
    by rw [houtE, hp5_SB, List.length_append],
    fun a ha => by
      rw [hmemE, hp5_mem]
      exact bank0_write_congr (fun x hx => (hPkMemLo x (by pm_omega)).trans (congrFun hs4_mem x)) ha,
    fun a _ haHi => by
      rw [hmemE, hp5_mem, writeWords_out _ _ _ a
        (Or.inr (by rw [packBits_length (by pm_omega), List.length_append]; pm_omega))]
      exact (hPkMemLo a haHi).trans (congrFun hs4_mem a),
    fun a ha => by
      rw [hmemE, hp5_mem, writeWords_out _ _ _ a
        (Or.inr (by rw [packBits_length (by pm_omega), List.length_append]; pm_omega))]
      exact (hPkMemHi a ha).trans (congrFun hs4_mem a),
    fun rg hrg => by
      rw [hFrE rg (by l2_sub hrg) (by l2_sub hrg), hFr5 rg (by l2_sub hrg),
        hp4_Fr rg (by l2_sub hrg), hPkFr rg (by l2_sub hrg)]
      exact hs4_Fr rg (by l2_sub hrg)⟩

/-- **Glue 6 (`segHPre1_exec`):** executes `segHPre1` (`P.hHandlerPC₁ R → P.chDoneRelocPC₁ R`). -/
theorem segHPre1_exec (hL : PrimLink2Layout P p_A)
    {snap_R : RAMSnapshot R.r} {b : Bool} {rem : List Bool} {c_R0 : RAMCfg R.r}
    (hLoadR : ramLoad P.w snap_R (BitCodec.encode b) = some c_R0)
    (c : RAMCfg (linkRegs R.r (r_A + 2))) (hpc : c.pc = P.hHandlerPC₁ R)
    (hZero : c.data.regs regZero = 0) (hOne : c.data.regs regOne = 1)
    (hBank : c.data.regs regBank = P.bankBase) (hBankSz : c.data.regs regBankSz = P.bankSize)
    (hCaps : ∀ j : Fin 4, Fits P.w (c.data.regs (capReg j)))
    (hRegsR : ∀ i : Fin R.r, c.data.regs (fR i) = snap_R.data.regs i)
    (hMemR : ∀ a < P.bankSize, c.data.mem (P.bankBase + a) = snap_R.data.mem a)
    (hAPtrBank0 : c.data.regs regAPtr < P.bankBase)
    (hDec : BitCodec.decode (α := Bool)
      (unpackWords P.w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)) = some (b, rem))
    (hTime : c.time + 7 ≤ maxTime) :
    let p := linkProg1 P R p_A
    ∃ c' : RAMCfg (linkRegs R.r (r_A + 2)),
      ramExec (spec := W) P.w p maxTime c = ramExec (spec := W) P.w p maxTime c' ∧
      c'.pc = P.chDoneRelocPC₁ R ∧ c'.queries = c.queries ∧ c'.time ≤ c.time + 7 ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico 0 P.memTop ∧
      PhaseRel P.w P.bankBase P.bankSize c_R0 c' ∧
      unpackWords P.w c'.data.mem P.bSaveBase 1 = [b] ∧
      (∀ a < P.bankBase, c'.data.mem a = c.data.mem a) ∧
      (∀ a, P.bSaveBase + 1 ≤ a → c'.data.mem a = c.data.mem a) ∧
      ∀ rg : Fin (linkRegs R.r (r_A + 2)), rg ∉ [regCur, regTmp1] → c'.data.regs rg = c.data.regs rg := by
  intro p; have hF := hL.memFacts
  obtain ⟨_, _, hBitPack⟩ := unpackWords_head_of_decode_bool hF.1 c.data.mem
    (c.data.regs regAPtr) (c.data.regs regALen) hDec
  have hEncB : BitCodec.encode b = [b] := rfl
  rw [hEncB] at hBitPack hLoadR
  obtain ⟨_, _, _, _, _, _, _, hSeg, _⟩ := linkProg1_segments P R p_A
  obtain ⟨hPB, hSt3⟩ := ProgAt.split_append hSeg
  obtain ⟨c₁, epb, hpc1, hmem1, hq1, htc1, ht1, hc1_Cur, hFr1⟩ :=
    packBool_exec (W := W) (maxTime := maxTime) hL (P.hHandlerPC₁ R) hPB c hpc hOne (by pm_omega)
  have hc1_Bank : c₁.data.regs regBank = P.bankBase := (hFr1 _ (by fast_ram_ne) (by fast_ram_ne)).trans hBank
  have hc1_One : c₁.data.regs regOne = 1 := (hFr1 _ (by fast_ram_ne) (by fast_ram_ne)).trans hOne
  let st3 : List (RAMInstr (linkRegs R.r (r_A + 2))) :=
    [.store regBank regOne, .bin .add regTmp1 regBank regOne, .store regTmp1 regCur]
  let c₄ : RAMCfg (linkRegs R.r (r_A + 2)) :=
    ⟨P.hHandlerPC₁ R + 7, straightData st3 c₁.data, c₁.time + 3, c₁.queries,
      straightTouched st3 c₁.data c₁.touched⟩
  have eSt : ramExec (spec := W) P.w p maxTime c₁ = ramExec (spec := W) P.w p maxTime c₄ :=
    ramExec_straight (spec := W) (w := P.w) (maxTime := maxTime) (is := st3)
      (by simpa [st3] using hSt3) hpc1
      ⟨by dsimp [RAMBinOp.eval]; rw [hc1_Bank, hc1_One]; exact hL.fits_le (by pm_omega), trivial⟩
      (by dsimp [st3]; pm_omega)
  have hc4_mem : c₄.data.mem = Function.update (Function.update c₁.data.mem P.bankBase 1)
      (P.bankBase + 1) (c.data.mem (c.data.regs regAPtr) &&& 1) := by
    dsimp [c₄, st3]; fast_ram_upd; rw [hc1_Bank, hc1_One, hc1_Cur]
  have hc4_tc : c₄.touched = insert (P.bankBase + 1) (insert P.bankBase c₁.touched) := by
    dsimp [c₄, st3, straightTouched]; fast_ram_upd; rw [hc1_Bank, hc1_One]
  have hc4_Fr : ∀ rg, rg ∉ ([regCur, regTmp1] : List _) → c₄.data.regs rg = c.data.regs rg :=
    fun rg hrg => (straightData_regs_of_not_mem st3 c₁.data rg
      (by simpa [st3, straightWrittenRegs] using (by l2_sub hrg : rg ≠ regTmp1))).trans
      (hFr1 rg (by l2_sub hrg) (by l2_sub hrg))
  obtain ⟨_, _, _, hcR_regs, hcR_mem, _⟩ := ramLoad_eq_fields hLoadR
  refine ⟨c₄, epb.trans eSt, rfl, hq1, by dsimp [c₄]; pm_omega,
    by rw [hc4_tc, htc1]
       exact tc_ins (by pm_omega) (tc_ins (by pm_omega) (tc_ins (by pm_omega) (tc_ins (by pm_omega) Finset.subset_union_left))),
    ⟨(hc4_Fr _ (by l2_nm)).trans hZero, (hc4_Fr _ (by l2_nm)).trans hOne,
     (hc4_Fr _ (by l2_nm)).trans hBank, (hc4_Fr _ (by l2_nm)).trans hBankSz,
     fun j => by rw [hc4_Fr _ (by l2_nm)]; exact hCaps j,
     fun i => by rw [hc4_Fr _ (by l2_nm), hRegsR i, hcR_regs i],
     fun a ha => by
       rw [hc4_mem, hcR_mem, ← hBitPack]; simp only [List.length_singleton]
       rcases a with _ | _ | a'
       · simp only [Nat.add_zero]; rw [Function.update_of_ne (by pm_omega), Function.update_self]
         simpa using (writeWords_in snap_R.data.mem 0 [1, c.data.mem (c.data.regs regAPtr) &&& 1] 0 (by simp)).symm
       · rw [Function.update_self]
         simpa using (writeWords_in snap_R.data.mem 0 [1, c.data.mem (c.data.regs regAPtr) &&& 1] 1 (by simp)).symm
       · rw [Function.update_of_ne (by pm_omega), Function.update_of_ne (by pm_omega), hmem1,
           writeWords_out _ P.bSaveBase _ _ (Or.inl (by pm_omega)),
           writeWords_out snap_R.data.mem 0 [1, _] _ (Or.inr (by simp))]; exact hMemR _ ha⟩,
    (unpackWords_congr (mem₂ := c₁.data.mem) P.w _ _ fun _ _ => by
      rw [hc4_mem, Function.update_of_ne (by pm_omega), Function.update_of_ne (by pm_omega)]).trans
      (hmem1 ▸ unpackWords_packBool_bSave hL hDec),
    fun a ha => by
      rw [hc4_mem, Function.update_of_ne (by pm_omega), Function.update_of_ne (by pm_omega),
        hmem1, writeWords_out _ P.bSaveBase _ a (Or.inl (by pm_omega))],
    fun a ha => by
      rw [hc4_mem, Function.update_of_ne (by pm_omega), Function.update_of_ne (by pm_omega),
        hmem1, writeWords_out _ P.bSaveBase _ a (Or.inr (by simp; pm_omega))],
    hc4_Fr⟩

/-- **Glue 7 (`chDoneExit1_exec`):** executes `[.const regPaused 0, .halt regOutPtr regOutLen]`. -/
theorem chDoneExit1_exec (hL : PrimLink2Layout P p_A) {out_R : List Bool}
    (c : RAMCfg (linkRegs R.r (r_A + 2))) (hpc : c.pc = P.chDoneExitPC₁ R)
    (hOutUnp : unpackWords P.w c.data.mem (c.data.regs regOutPtr) (c.data.regs regOutLen) = out_R)
    (hOutRange : P.bankBase ≤ c.data.regs regOutPtr ∧
      c.data.regs regOutPtr + wordsFor P.w (c.data.regs regOutLen) ≤ P.ioOutBase)
    (hTime : c.time + wordsFor P.w (c.data.regs regOutLen) + 2 ≤ maxTime) :
    let p := linkProg1 P R p_A
    ∃ c_end : RAMCfg (linkRegs R.r (r_A + 2)),
      ramExec (spec := W) P.w p maxTime c = pure (some (out_R, c_end)) ∧
      c_end.queries = c.queries ∧ c_end.time = c.time + wordsFor P.w (c.data.regs regOutLen) + 2 ∧
      c_end.touched ⊆ c.touched ∪ Finset.Ico 0 P.memTop ∧
      c_end.data.regs regPaused = 0 ∧ c_end.data.mem = c.data.mem ∧
      ∀ rg : Fin (linkRegs R.r (r_A + 2)), rg ≠ regPaused → c_end.data.regs rg = c.data.regs rg := by
  intro p; have hF := hL.memFacts; obtain ⟨_, _, _, _, _, _, _, _, _, hSeg, _⟩ := linkProg1_segments P R p_A
  let c₁ := RAMCfg.mk (c.pc + 1) (c.data.set regPaused 0) (c.time + 1) c.queries c.touched
  have es0 : ramExec (spec := W) P.w p maxTime c = ramExec (spec := W) P.w p maxTime c₁ :=
    exec_const (spec := W) (w := P.w) (maxTime := maxTime) c (hpc ▸ hSeg 0 (by simp))
      (Nat.two_pow_pos P.w) (by pm_omega)
  have hc1_OP : c₁.data.regs regOutPtr = c.data.regs regOutPtr := by
    dsimp only [c₁, RAMData.set]; exact Function.update_of_ne (by fast_ram_ne) _ _
  have hc1_OL : c₁.data.regs regOutLen = c.data.regs regOutLen := by
    dsimp only [c₁, RAMData.set]; exact Function.update_of_ne (by fast_ram_ne) _ _
  obtain ⟨c_end, es1, hqE, htE, htcE, hdataE⟩ :=
    halt_exec_helper (W := W) (maxTime := maxTime) (out_R := out_R) hL c₁
      (by dsimp [c₁]; rw [hpc]; exact hSeg 1 (by simp))
      (by rw [hc1_OP, hc1_OL]; exact hOutUnp) (by rw [hc1_OP, hc1_OL]; pm_omega)
      (by rw [hc1_OL]; dsimp [c₁]; pm_omega)
  exact ⟨c_end, es0.trans es1, hqE, by rw [htE, hc1_OL]; dsimp [c₁]; pm_omega, htcE,
    by rw [hdataE]; simp [c₁, RAMData.set], by rw [hdataE]; rfl,
    fun rg hne => by rw [hdataE]; dsimp [c₁, RAMData.set]; exact Function.update_of_ne hne _ _⟩

/-- **Glue 8 (`finExit2_exec`):** executes `[.halt regOutPtr regOutLen]` at `P.finExitPC₂ R`. -/
theorem finExit2_exec (hL : PrimLink2Layout P p_A) {out_R : List Bool}
    (c : RAMCfg (linkRegs R.r (r_A + 2))) (hpc : c.pc = P.finExitPC₂ R)
    (hOutUnp : unpackWords P.w c.data.mem (c.data.regs regOutPtr) (c.data.regs regOutLen) = out_R)
    (hOutRange : P.bankBase ≤ c.data.regs regOutPtr ∧
      c.data.regs regOutPtr + wordsFor P.w (c.data.regs regOutLen) ≤ P.ioOutBase)
    (hTime : c.time + wordsFor P.w (c.data.regs regOutLen) + 1 ≤ maxTime) :
    let p := linkProg2 P R p_A
    ∃ c_end : RAMCfg (linkRegs R.r (r_A + 2)),
      ramExec (spec := W) P.w p maxTime c = pure (some (out_R, c_end)) ∧
      c_end.queries = c.queries ∧ c_end.time = c.time + wordsFor P.w (c.data.regs regOutLen) + 1 ∧
      c_end.touched ⊆ c.touched ∪ Finset.Ico 0 P.memTop := by
  intro p; have hF := hL.memFacts
  obtain ⟨_, _, _, _, _, _, _, _, _, hSeg, _⟩ := linkProg2_segments P R p_A
  obtain ⟨c_end, es0, hqE, htE, htcE, _⟩ :=
    halt_exec_helper (W := W) (maxTime := maxTime) hL c (hpc ▸ hSeg 0 (by simp)) hOutUnp (by pm_omega) hTime
  exact ⟨c_end, es0, hqE, htE, htcE⟩

/-- Shared Stage-2 boot prefix (`0 → 14 + 3 * P.wOut + 19`). -/
private theorem bootAndPre2_prefix_exec (hL : PrimLink2Layout P p_A)
    {snap₁ : RAMSnapshot (linkRegs R.r (r_A + 2))} {bs₂ : List Bool}
    {c₀ : RAMCfg (linkRegs R.r (r_A + 2))}
    (hbs₂ : bs₂.length ≤ P.nIO) (hLoadL : ramLoad P.w snap₁ bs₂ = some c₀)
    (hPausedNe2 : snap₁.data.regs regPaused ≠ 2) (hTcSnap1 : snap₁.touched ⊆ Finset.Ico 0 P.memTop)
    (hTime : 6 * P.saveWords + 3 * P.wOut + 28 ≤ maxTime) :
    let p := linkProg2 P R p_A
    let baseM := 14 + 3 * P.wOut
    ∃ (c₁ c₂ c₃ : RAMCfg (linkRegs R.r (r_A + 2))),
      ramExec (spec := W) P.w p maxTime c₀ = ramExec (spec := W) P.w p maxTime c₃ ∧
      c₃.pc = baseM + 19 ∧ c₃.queries = 0 ∧ c₃.time ≤ 6 * P.saveWords + 3 * P.wOut + 28 ∧
      c₃.touched ⊆ Finset.Ico 0 P.memTop ∧
      c₃.data.regs regZero = 0 ∧ c₃.data.regs regOne = 1 ∧ c₃.data.regs regW = P.w ∧
      c₃.data.regs regBank = P.bankBase ∧ c₃.data.regs regBankSz = P.bankSize ∧
      c₃.data.regs regPaused = snap₁.data.regs regPaused ∧
      c₃.data.regs regCap0 = min (snap₁.data.regs regCap0) (min (P.caps₂ 0) (2 ^ P.w - 1)) ∧
      (∀ j : Fin 4, Fits P.w (c₃.data.regs (capReg j))) ∧
      c₃.data.mem = copyMemRange c₂.data.mem 0 P.x2SaveBase P.saveWords ∧
      (∀ a < P.abortOutBase,
        c₂.data.mem a = writeWords snap₁.data.mem 0 (bs₂.length :: packBits P.w bs₂) a) ∧
      c₃.data.mem P.x2SaveBase = bs₂.length ∧
      unpackWords P.w c₃.data.mem (P.x2SaveBase + 1) bs₂.length = bs₂ ∧
      (∀ rg, rg ∉ ([regAbortPtr, regAbortLen, regW, regBank, regBankSz, regCur,
        regTmp1, regTmp2, regTmp3] : List _) → c₃.data.regs rg = c₁.data.regs rg) ∧
      (∀ rg, rg ∉ ([regZero, regOne, regCap0, regCap1, regCap2, regCap3,
        regTmp1] : List _) → c₁.data.regs rg = snap₁.data.regs rg) := by
  intro p baseM; have hF := hL.memFacts
  obtain ⟨hc0_pc, hc0_t, hc0_q, hc0_regs, hc0_mem, hc0_tc⟩ := ramLoad_eq_fields hLoadL
  have hPackLen : (packBits P.w bs₂).length + 1 ≤ P.saveWords := by
    rw [packBits_length (by pm_omega)]; have := wordsFor_mono P.w hbs₂; dsimp [Link2Params.saveWords]; pm_omega
  obtain ⟨hBootP, hSegP, _⟩ := linkProg2_segments P R p_A
  obtain ⟨c₁, hs1, hpc1, hmem1, hq1, htc1, ht1, hc1_0, hc1_1, hc1_c0, hc1_c1, hc1_c2, hc1_c3, hFr1⟩ :=
    clampBootHeader_exec (spec := W) (w := P.w) (maxTime := maxTime) (by pm_omega) hBootP c₀ hc0_pc
      (by rw [hc0_t]; clear * - hTime; pm_omega)
  obtain ⟨hS0_5, _⟩ := ProgAt.split_append hSegP; obtain ⟨hS0_4, _⟩ := ProgAt.split_append hS0_5
  obtain ⟨hS0_3, _⟩ := ProgAt.split_append hS0_4; obtain ⟨hS0_2, _⟩ := ProgAt.split_append hS0_3
  obtain ⟨hS0_1, hP_cpX2_0⟩ := ProgAt.split_append hS0_2
  obtain ⟨hP_wc, hP_mid0⟩ := ProgAt.split_append hS0_1
  obtain ⟨c₂, hs2, hpc2, hmem2, hq2, htc2, ht2, hFr2⟩ :=
    wcw_exec (W := W) (maxTime := maxTime) hL P.dOutBits P.abortOutBase 14 c₁ hP_wc
      (by have := hL.hwOutLe; dsimp [Link2Params.wOut] at this; pm_omega) hpc1
      (by rw [hc0_t] at ht1; change c₁.time + 3 * P.wOut ≤ maxTime; clear * - ht1 hTime; pm_omega)
  have ht2_b : c₂.time ≤ baseM := by rw [hc0_t] at ht1; dsimp [baseM, Link2Params.wOut]; pm_omega
  have hC2Mem : ∀ a < P.abortOutBase,
      c₂.data.mem a = writeWords snap₁.data.mem 0 (bs₂.length :: packBits P.w bs₂) a := fun a ha => by
    rw [hmem2, writeWords_out _ P.abortOutBase _ a (Or.inl ha), hmem1, hc0_mem]
  have hMem2At0 : c₂.data.mem 0 = bs₂.length := by
    rw [hC2Mem 0 (by pm_omega)]
    exact (writeWords_in snap₁.data.mem 0 (bs₂.length :: packBits P.w bs₂) 0 (by simp)).trans rfl
  have hc2_0 : c₂.data.regs regZero = 0 := (hFr2 _ (by fast_ram_ne) (by fast_ram_ne)).trans hc1_0
  have hc2_1 : c₂.data.regs regOne = 1 := (hFr2 _ (by fast_ram_ne) (by fast_ram_ne)).trans hc1_1
  have hc2_paused : c₂.data.regs regPaused = snap₁.data.regs regPaused := by
    rw [hFr2 _ (by fast_ram_ne) (by fast_ram_ne), hFr1 _ (by l2_nm), hc0_regs]
  let midA : List (RAMInstr (linkRegs R.r (r_A + 2))) :=
    [.const regAbortPtr P.abortOutBase, .const regAbortLen P.dOutBits.length, .const regW P.w,
     .const regBank P.bankBase, .const regBankSz P.bankSize]
  let midB : List (RAMInstr (linkRegs R.r (r_A + 2))) :=
    [.load regTmp1 regZero, .const regTmp2 P.nIO, .branch (.lt regTmp2 regTmp1) (P.abortPC₂ R),
     .const regTmp1 2, .branch (.eq regPaused regTmp1) (P.abortPC₂ R)]
  obtain ⟨hMidA, hMidB⟩ := ProgAt.split_append (s₁ := midA) (s₂ := midB)
    (by simpa [baseM, midA, midB, Link2Params.wOut, Nat.add_assoc] using hP_mid0)
  obtain ⟨s5, eMidA, hpc5, hd5, ht5, hq5, htc5⟩ :=
    ramExec_straight_ex (spec := W) (w := P.w) (maxTime := maxTime) (is := midA) hMidA hpc2 rfl
      ⟨hL.fits_le (by pm_omega), hL.fits_small (by have := hL.hdOut; pm_omega), Nat.lt_two_pow_self,
       hL.fits_le (by pm_omega), hL.fits_le (by pm_omega), trivial⟩
      (by dsimp only [midA, List.length]; have := hL.hwOutLe; clear * - ht2_b hTime this; dsimp [baseM] at ht2_b; pm_omega)
  have hs5_mem : s5.data.mem = c₂.data.mem := hd5 ▸ straightData_mem_of_no_store midA c₂.data rfl
  have hs5_Fr : ∀ rg, rg ∉ ([regAbortPtr, regAbortLen, regW, regBank, regBankSz] : List _) →
      s5.data.regs rg = c₂.data.regs rg := fun rg hrg =>
    hd5 ▸ straightData_regs_of_not_mem midA c₂.data rg (by simpa [midA, straightWrittenRegs] using hrg)
  obtain ⟨s10, eMidB, hpc10, hd10, ht10, hq10, htc10⟩ :=
    ramExec_straight_ex (spec := W) (w := P.w) (maxTime := maxTime) (is := midB)
      (AutoLinkNativeRamExec.ProgAt.congr_off hMidB (by dsimp only [baseM, Link2Params.wOut, midA, List.length]))
      hpc5 rfl
      ⟨hL.hNIOFits, by change ¬ _ < _; fast_ram_upd; rw [(hs5_Fr _ (by l2_nm)).trans hc2_0, hs5_mem, hMem2At0]; pm_omega,
       hL.fits_small (by decide), by change _ ≠ _; fast_ram_upd; rw [(hs5_Fr _ (by l2_nm)).trans hc2_paused]; exact hPausedNe2, trivial⟩
      (by dsimp only [midA, midB, List.length] at ht5 ⊢; have := hL.hwOutLe
          clear * - ht5 ht2_b hTime this; dsimp [baseM] at ht2_b; pm_omega)
  have hs10_mem : s10.data.mem = c₂.data.mem :=
    (hd10 ▸ straightData_mem_of_no_store midB s5.data rfl).trans hs5_mem
  have hs10_tc : s10.touched = insert 0 c₂.touched := by
    rw [htc10, htc5]; dsimp only [midA, midB, straightTouched, straightData, RAMData.set]
    rw [(hs5_Fr _ (by l2_nm)).trans hc2_0]
  have hs10_FrB : ∀ rg, rg ≠ regTmp1 → rg ≠ regTmp2 → s10.data.regs rg = s5.data.regs rg :=
    fun rg h1 h2 => hd10 ▸ straightData_regs_of_not_mem midB s5.data rg
      (by simp [midB, straightWrittenRegs, h1, h2])
  have hs10_Fr : ∀ rg, rg ∉ ([regAbortPtr, regAbortLen, regW, regBank, regBankSz,
      regTmp1, regTmp2] : List _) → s10.data.regs rg = c₂.data.regs rg :=
    fun rg hrg => (hs10_FrB rg (by l2_sub hrg) (by l2_sub hrg)).trans (hs5_Fr rg (by l2_sub hrg))
  obtain ⟨c₃, ecp1, hpc3, hmem3, hq3, htc3, ht3, hFr3⟩ :=
    copyW_exec (W := W) (maxTime := maxTime) hL 0 P.x2SaveBase P.saveWords (baseM + 10)
      (by pm_omega) (by pm_omega) (Or.inl (by pm_omega))
      (by simpa [baseM, Link2Params.wOut, Nat.add_assoc] using hP_cpX2_0) s10 hpc10
      ((hs10_Fr _ (by l2_nm)).trans hc2_1)
      (by dsimp [midA, midB] at ht5 ht10; clear * - ht5 ht10 ht2_b hTime; pm_omega)
  have hFromC1 : ∀ rg, rg ∉ ([regAbortPtr, regAbortLen, regW, regBank, regBankSz, regCur,
      regTmp1, regTmp2, regTmp3] : List _) → c₃.data.regs rg = c₁.data.regs rg := fun rg hrg => by
    rw [hFr3 rg (by l2_sub hrg), hs10_Fr rg (by l2_sub hrg), hFr2 rg (by l2_sub hrg) (by l2_sub hrg)]
  have htc2_sub : c₂.touched ⊆ Finset.Ico 0 P.memTop := by
    have hwO := hL.hwOutLe; dsimp [Link2Params.wOut] at hwO
    refine htc2.trans (tc0_union_ico (by pm_omega) ?_)
    rw [htc1, hc0_tc]
    exact Finset.union_subset hTcSnap1 fun _ hx =>
      Finset.mem_Ico.2 ⟨Nat.zero_le _, by rw [Finset.mem_range] at hx; pm_omega⟩
  rw [hs10_mem] at hmem3
  refine ⟨c₁, c₂, c₃, hs1.trans (hs2.trans ((eMidA.trans eMidB).trans ecp1)), by pm_omega,
    by rw [hq3, hq10, hq5, hq2, hq1, hc0_q],
    by dsimp [midA, midB] at ht5 ht10; clear * - ht5 ht10 ht2_b ht3; pm_omega,
    by rw [htc3, hs10_tc]; exact tc0_union_ico (by pm_omega) (tc0_union_ico (by pm_omega) (tc0_ins (by pm_omega) htc2_sub)),
    (hFromC1 _ (by l2_nm)).trans hc1_0, (hFromC1 _ (by l2_nm)).trans hc1_1,
    (hFr3 _ (by l2_nm)).trans ((hs10_FrB _ (by fast_ram_ne) (by fast_ram_ne)).trans (by rw [hd5]; dsimp only [midA]; fast_ram_upd [regAbortPtr, regAbortLen])),
    (hFr3 _ (by l2_nm)).trans ((hs10_FrB _ (by fast_ram_ne) (by fast_ram_ne)).trans (by rw [hd5]; dsimp only [midA]; fast_ram_upd [regAbortPtr, regAbortLen])),
    (hFr3 _ (by l2_nm)).trans ((hs10_FrB _ (by fast_ram_ne) (by fast_ram_ne)).trans (by rw [hd5]; dsimp only [midA]; fast_ram_upd [regAbortPtr, regAbortLen])),
    (hFr3 _ (by l2_nm)).trans ((hs10_Fr _ (by l2_nm)).trans hc2_paused),
    by rw [hFromC1 _ (by l2_nm), hc1_c0, hc0_regs],
    capReg_fits4
      (by rw [hFromC1 _ (by l2_nm), hc1_c0]; exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (fits_min_two_pow_sub_one P.w _))
      (by rw [hFromC1 _ (by l2_nm), hc1_c1]; exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (fits_min_two_pow_sub_one P.w _))
      (by rw [hFromC1 _ (by l2_nm), hc1_c2]; exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (fits_min_two_pow_sub_one P.w _))
      (by rw [hFromC1 _ (by l2_nm), hc1_c3]; exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (fits_min_two_pow_sub_one P.w _)),
    hmem3, hC2Mem,
    by rw [hmem3, copyMemRange_in le_rfl (by pm_omega), Nat.sub_self]; exact hMem2At0,
    (unpackWords_congr P.w _ _ fun q hq => by
      have hqS : 1 + q < P.saveWords := by
        have := wordsFor_mono P.w hbs₂; dsimp [Link2Params.saveWords]; pm_omega
      rw [hmem3, copyMemRange_in (by pm_omega) (by pm_omega),
        show 0 + (P.x2SaveBase + 1 + q - P.x2SaveBase) = q + 1 by pm_omega, hC2Mem (q + 1) (by pm_omega)]
      have hqLt : q < (packBits P.w bs₂).length := by rw [packBits_length (by pm_omega)]; exact hq
      have h1 := writeWords_in snap₁.data.mem 0 (bs₂.length :: packBits P.w bs₂) (q + 1) (by simp [hqLt])
      have h2 := writeWords_in snap₁.data.mem (P.x2SaveBase + 1) (packBits P.w bs₂) q hqLt
      rw [Nat.zero_add] at h1; exact h1.trans h2.symm).trans
      (unpackWords_writeWords_packBits (by pm_omega) snap₁.data.mem (P.x2SaveBase + 1) bs₂),
    hFromC1, fun rg hrg => (hFr1 rg hrg).trans (hc0_regs rg)⟩

/-- **Glue 9 (`bootAndPre2_paused_exec`):** executes `clampBootHeader ++ segPre2` when `regPaused = 1`. -/
theorem bootAndPre2_paused_exec (hL : PrimLink2Layout P p_A)
    {snap₁ : RAMSnapshot (linkRegs R.r (r_A + 2))} {m_mid : ℕ → ℕ}
    {snap_R : RAMSnapshot R.r} {bs₂ : List Bool} {c₀ : RAMCfg (linkRegs R.r (r_A + 2))}
    {c_R0 : RAMCfg R.r} (hbs₂ : bs₂.length ≤ P.nIO)
    (hLoadL : ramLoad P.w snap₁ bs₂ = some c₀) (hLoadR : ramLoad P.w snap_R bs₂ = some c_R0)
    (hPaused1 : snap₁.data.regs regPaused = 1)
    (hMemSnap1 : snap₁.data.mem = copyMemRange m_mid 0 P.saveBase P.saveWords)
    (hRegsR : ∀ i : Fin R.r, snap₁.data.regs (fR i) = snap_R.data.regs i)
    (hMemR : ∀ a < P.bankSize, m_mid (P.bankBase + a) = snap_R.data.mem a)
    (hTcSnap1 : snap₁.touched ⊆ Finset.Ico 0 P.memTop)
    (hTime : 12 * P.saveWords + 21 * bs₂.length + 3 * P.wOut + 41 ≤ maxTime) :
    let p := linkProg2 P R p_A
    ∃ c' : RAMCfg (linkRegs R.r (r_A + 2)),
      ramExec (spec := W) P.w p maxTime c₀ = ramExec (spec := W) P.w p maxTime c' ∧
      c'.pc = P.resRelocPC₂ ∧ c'.queries = 0 ∧
      c'.time ≤ 12 * P.saveWords + 21 * bs₂.length + 3 * P.wOut + 41 ∧
      c'.touched ⊆ Finset.Ico 0 P.memTop ∧ PhaseRel P.w P.bankBase P.bankSize c_R0 c' ∧
      c'.data.regs regW = P.w ∧
      c'.data.regs regCap0 = min (snap₁.data.regs regCap0) (min (P.caps₂ 0) (2 ^ P.w - 1)) ∧
      c'.data.mem P.x2SaveBase = bs₂.length ∧
      unpackWords P.w c'.data.mem (P.x2SaveBase + 1) bs₂.length = bs₂ ∧
      (∀ a < P.bankBase, c'.data.mem a = m_mid a) ∧
      (∀ a, P.qSaveBase ≤ a → a < P.x2SaveBase → c'.data.mem a = m_mid a) ∧
      ∀ rg : Fin (linkRegs R.r (r_A + 2)),
        rg ∉ [regZero, regOne, regCap0, regCap1, regCap2, regCap3, regAbortPtr, regAbortLen,
          regW, regBank, regBankSz, regOutPtr, regOutLen, regStage, regSrcB, regCur,
          regTmp1, regTmp2, regTmp3] →
        c'.data.regs rg = snap₁.data.regs rg := by
  intro p; have hF := hL.memFacts
  obtain ⟨_, _, _, hcR_regs, hcR_mem, _⟩ := ramLoad_eq_fields hLoadR
  have hPackLen : (bs₂.length :: packBits P.w bs₂).length + 1 ≤ P.saveWords := by
    simp only [List.length_cons, packBits_length (w := P.w) (by pm_omega)]
    have := wordsFor_mono P.w hbs₂; dsimp [Link2Params.saveWords]; pm_omega
  obtain ⟨c₁, c₂, c₃, ePre, hpc3, hq3, ht3, htc3, hc3_Z, hc3_1, hc3_W, hc3_B, hc3_BSz, hc3_P,
      hc3_C0, hc3_Caps, hmem3, hC2Mem, hc3_X2L, hc3_X2U, hFromC1, hC1Snap⟩ :=
    bootAndPre2_prefix_exec (W := W) (maxTime := maxTime) hL hbs₂ hLoadL (by pm_omega) hTcSnap1
      (by clear * - hTime; pm_omega)
  obtain ⟨_, hSegP, _⟩ := linkProg2_segments P R p_A
  obtain ⟨hS0_5, hP_loadB0⟩ := ProgAt.split_append hSegP
  obtain ⟨hS0_4, hP_preLd0⟩ := ProgAt.split_append hS0_5
  obtain ⟨hS0_3, hP_cpRest0⟩ := ProgAt.split_append hS0_4
  obtain ⟨_, hP_brDone0⟩ := ProgAt.split_append hS0_3
  set baseM := 14 + 3 * P.wOut
  let c₄ := RAMCfg.mk (baseM + 20) c₃.data (c₃.time + 1) c₃.queries c₃.touched
  have ebr0 : ramExec (spec := W) P.w p maxTime c₃ = ramExec (spec := W) P.w p maxTime c₄ := by
    simpa [c₄, hpc3] using exec_branch_eq_false (spec := W) (w := P.w) (maxTime := maxTime) c₃
      (by rw [hpc3]; simpa [baseM, Link2Params.wOut, Nat.add_assoc] using hP_brDone0 0 (by simp))
      (by rw [hc3_P, hPaused1, hc3_Z]; decide) (by clear * - ht3 hTime; pm_omega)
  obtain ⟨c₅, ecp2, hpc5, hmem5, hq5, htc5, ht5, hFr5⟩ :=
    copyW_exec (W := W) (maxTime := maxTime) hL P.saveBase 0 P.saveWords (baseM + 20)
      (by pm_omega) (by pm_omega) (Or.inr (by pm_omega))
      (by simpa [baseM, Link2Params.wOut, Nat.add_assoc] using hP_cpRest0) c₄ rfl hc3_1
      (by dsimp [c₄]; clear * - ht3 hTime; pm_omega)
  have hc5_X2L : c₅.data.mem P.x2SaveBase = bs₂.length := by
    rw [hmem5, copyMemRange_out (Or.inr (by pm_omega))]; exact hc3_X2L
  have hc5_X2U : unpackWords P.w c₅.data.mem (P.x2SaveBase + 1) bs₂.length = bs₂ :=
    (unpackWords_congr P.w _ _ fun _ _ => by rw [hmem5, copyMemRange_out (Or.inr (by pm_omega))]).trans hc3_X2U
  let preLd : List (RAMInstr (linkRegs R.r (r_A + 2))) :=
    [.const regOutPtr (P.x2SaveBase + 1), .const regTmp1 P.x2SaveBase, .load regStage regTmp1]
  let l3 : RAMCfg (linkRegs R.r (r_A + 2)) :=
    ⟨baseM + 32, straightData preLd c₅.data, c₅.time + 3, c₅.queries,
      straightTouched preLd c₅.data c₅.touched⟩
  have ePreLd : ramExec (spec := W) P.w p maxTime c₅ = ramExec (spec := W) P.w p maxTime l3 :=
    ramExec_straight (spec := W) (w := P.w) (maxTime := maxTime) (is := preLd)
      (by simpa [baseM, preLd, Link2Params.wOut, Nat.add_assoc] using hP_preLd0)
      (by dsimp only [baseM, Link2Params.wOut] at hpc5 ⊢; pm_omega)
      ⟨hL.fits_le (by pm_omega), hL.fits_le (by pm_omega), trivial⟩
      (by dsimp [preLd, c₄] at ht5 ⊢; clear * - ht3 ht5 hTime; pm_omega)
  have hl3_mem : l3.data.mem = c₅.data.mem := straightData_mem_of_no_store preLd c₅.data rfl
  have hl3_tc : l3.touched = insert P.x2SaveBase c₅.touched := by
    dsimp only [l3, preLd, straightTouched]; fast_ram_upd
  have hl3_Fr : ∀ rg, rg ∉ ([regOutPtr, regTmp1, regStage] : List _) →
      l3.data.regs rg = c₅.data.regs rg := fun rg hrg =>
    straightData_regs_of_not_mem preLd c₅.data rg (by simpa [preLd, straightWrittenRegs] using hrg)
  have hl3_OP : l3.data.regs regOutPtr = P.x2SaveBase + 1 := by dsimp [l3, preLd]; fast_ram_upd
  have hl3_Stg : l3.data.regs regStage = bs₂.length := by dsimp [l3, preLd]; fast_ram_upd; exact hc5_X2L
  have hl3_B : l3.data.regs regBank = P.bankBase := (hl3_Fr _ (by l2_nm)).trans ((hFr5 _ (by l2_nm)).trans hc3_B)
  have hBs2WordsLt : 1 + wordsFor P.w bs₂.length ≤ P.saveWords := by
    have := wordsFor_mono P.w hbs₂; dsimp [Link2Params.saveWords]; pm_omega
  obtain ⟨c₆, eld, hpc6, hmem6, hq6, htc6, ht6, hFr6⟩ :=
    ramLdB_exec (W := W) (maxTime := maxTime) hL regOutPtr regStage (baseM + 32)
      (by simpa [baseM, Link2Params.wOut, Nat.add_assoc] using hP_loadB0) l3 rfl
      ((hl3_Fr _ (by l2_nm)).trans ((hFr5 _ (by l2_nm)).trans hc3_Z))
      ((hl3_Fr _ (by l2_nm)).trans ((hFr5 _ (by l2_nm)).trans hc3_1))
      ((hl3_Fr _ (by l2_nm)).trans ((hFr5 _ (by l2_nm)).trans hc3_W))
      (by right; rw [hl3_OP, hl3_Stg, hl3_B]; pm_omega)
      (by rw [hl3_Stg]; have := hL.hNIOFits; unfold Fits at this ⊢; pm_omega)
      (by rw [hl3_OP, hl3_Stg]; pm_omega) (by rw [hl3_Stg, hl3_B]; pm_omega)
      (by rw [hl3_Stg]; dsimp [l3, c₄] at ht5 ⊢; clear * - ht3 ht5 hTime; pm_omega)
  rw [show unpackWords P.w l3.data.mem (l3.data.regs regOutPtr) (l3.data.regs regStage) = bs₂
    by rw [hl3_mem, hl3_OP, hl3_Stg]; exact hc5_X2U, hl3_B] at hmem6
  have hc5_B0 : ∀ a < P.bankBase, c₅.data.mem a = m_mid a := fun a ha => by
    rw [hmem5]
    have hPreEq : copyMemRange c₄.data.mem P.saveBase 0 P.saveWords a =
        copyMemRange (writeWords (copyMemRange m_mid 0 P.saveBase P.saveWords) 0
          (bs₂.length :: packBits P.w bs₂)) P.saveBase 0 P.saveWords a := by
      dsimp only [copyMemRange]
      split_ifs <;> (dsimp [c₄]; rw [hmem3, copyMemRange_out (by pm_omega), hC2Mem _ (by pm_omega), hMemSnap1])
    rw [hPreEq]
    exact restore_ramLoad_bank0 m_mid (bs₂.length :: packBits P.w bs₂) P.saveWords P.bankBase
      P.saveBase hPackLen (by pm_omega) (by pm_omega) a ha
  have hc5_Mid : ∀ a, P.bankBase ≤ a → a < P.x2SaveBase → c₅.data.mem a = m_mid a :=
    fun a haLo haHi => by
      rw [hmem5, copyMemRange_out (Or.inr (by pm_omega))]; dsimp [c₄]
      rw [hmem3, copyMemRange_out (Or.inl haHi), hC2Mem _ (by pm_omega),
        writeWords_out _ 0 _ a (Or.inr (by pm_omega)), hMemSnap1, copyMemRange_out (Or.inl (by pm_omega))]
  have hc6_Fr3 : ∀ rg, rg ∉ ([regOutPtr, regOutLen, regStage, regSrcB, regCur, regTmp1, regTmp2,
      regTmp3] : List _) → c₆.data.regs rg = c₃.data.regs rg := fun rg hrg => by
    rw [hFr6 rg (by l2_sub hrg), hl3_Fr rg (by l2_sub hrg), hFr5 rg (by l2_sub hrg)]
  have htc5_sub : c₅.touched ⊆ Finset.Ico 0 P.memTop :=
    htc5 ▸ tc0_union_ico (by pm_omega) (tc0_union_ico (by pm_omega) htc3)
  refine ⟨c₆, ePre.trans (ebr0.trans (ecp2.trans (ePreLd.trans eld))),
    by dsimp [baseM, Link2Params.resRelocPC₂] at hpc6 ⊢; pm_omega, by rw [hq6, hq5]; exact hq3,
    by rw [hl3_Stg] at ht6; dsimp [l3, c₄] at ht5 ht6; clear * - ht3 ht5 ht6; pm_omega,
    by rw [hl3_OP, hl3_Stg, hl3_B] at htc6
       exact htc6.trans (tc0_union_ico (by pm_omega)
         (tc0_union_ico (by pm_omega) (tc0_ins (by pm_omega) (hl3_tc ▸ tc0_ins (by pm_omega) htc5_sub)))),
    ⟨(hc6_Fr3 _ (by l2_nm)).trans hc3_Z, (hc6_Fr3 _ (by l2_nm)).trans hc3_1,
     (hc6_Fr3 _ (by l2_nm)).trans hc3_B, (hc6_Fr3 _ (by l2_nm)).trans hc3_BSz,
     fun j => by rw [hc6_Fr3 (capReg j) (by l2_nm)]; exact hc3_Caps j,
     fun i => by rw [hc6_Fr3 (fR i) (by l2_nm), hFromC1 _ (by l2_nm), hC1Snap _ (by l2_nm), hRegsR i, hcR_regs i],
     fun a ha => by
       rw [hmem6, hcR_mem]
       exact bank1_load_congr fun _ => by rw [hl3_mem, hc5_Mid _ (by pm_omega) (by pm_omega)]; exact hMemR a ha⟩,
    (hc6_Fr3 _ (by l2_nm)).trans hc3_W, (hc6_Fr3 _ (by l2_nm)).trans hc3_C0,
    by rw [hmem6, writeWords_out _ P.bankBase _ P.x2SaveBase
         (Or.inr (by rw [List.length_cons, packBits_length (w := P.w) (by pm_omega)]; pm_omega)), hl3_mem]
       exact hc5_X2L,
    (unpackWords_congr P.w _ _ fun _ _ => by
      rw [hmem6, writeWords_out _ P.bankBase _ _
        (Or.inr (by rw [List.length_cons, packBits_length (w := P.w) (by pm_omega)]; pm_omega)), hl3_mem]).trans hc5_X2U,
    fun a ha => by rw [hmem6, writeWords_out _ P.bankBase _ a (Or.inl ha), hl3_mem]; exact hc5_B0 a ha,
    fun a haLo haHi => by
      rw [hmem6, writeWords_out _ P.bankBase _ a
        (Or.inr (by rw [List.length_cons, packBits_length (w := P.w) (by pm_omega)]; pm_omega)), hl3_mem]
      exact hc5_Mid a (by pm_omega) haHi,
    fun rg hrg => by rw [hc6_Fr3 rg (by l2_sub hrg), hFromC1 rg (by l2_sub hrg), hC1Snap rg (by l2_sub hrg)]⟩

/-- **Glue 10 (`bootAndPre2_done_exec`):** executes `clampBootHeader ++ segPre2` when `regPaused = 0`. -/
theorem bootAndPre2_done_exec (hL : PrimLink2Layout P p_A)
    {snap₁ : RAMSnapshot (linkRegs R.r (r_A + 2))} {snap_R : RAMSnapshot R.r} {b : Bool}
    {bs₂ : List Bool} {c₀ : RAMCfg (linkRegs R.r (r_A + 2))}
    (hbs₂ : bs₂.length ≤ P.nIO) (hLoadL : ramLoad P.w snap₁ bs₂ = some c₀)
    (hPaused0 : snap₁.data.regs regPaused = 0)
    (hBSave : unpackWords P.w snap₁.data.mem P.bSaveBase 1 = [b])
    (hRegsR : ∀ i : Fin R.r, snap₁.data.regs (fR i) = snap_R.data.regs i)
    (hMemR : ∀ a < P.bankSize, snap₁.data.mem (P.bankBase + a) = snap_R.data.mem a)
    (hTcSnap1 : snap₁.touched ⊆ Finset.Ico 0 P.memTop)
    (hTime : 6 * P.saveWords + 3 * P.wOut + 29 ≤ maxTime) :
    let p := linkProg2 P R p_A
    ∃ c' : RAMCfg (linkRegs R.r (r_A + 2)),
      ramExec (spec := W) P.w p maxTime c₀ = ramExec (spec := W) P.w p maxTime c' ∧
      c'.pc = P.finPrepPC₂ R ∧ c'.queries = 0 ∧
      c'.time ≤ 6 * P.saveWords + 3 * P.wOut + 29 ∧
      c'.touched ⊆ Finset.Ico 0 P.memTop ∧
      c'.data.regs regZero = 0 ∧ c'.data.regs regOne = 1 ∧ c'.data.regs regW = P.w ∧
      c'.data.regs regBank = P.bankBase ∧ c'.data.regs regBankSz = P.bankSize ∧
      c'.data.regs regCap0 = min (snap₁.data.regs regCap0) (min (P.caps₂ 0) (2 ^ P.w - 1)) ∧
      (∀ j : Fin 4, Fits P.w (c'.data.regs (capReg j))) ∧
      (∀ i : Fin R.r, c'.data.regs (fR i) = snap_R.data.regs i) ∧
      (∀ a < P.bankSize, c'.data.mem (P.bankBase + a) = snap_R.data.mem a) ∧
      unpackWords P.w c'.data.mem P.bSaveBase 1 = [b] ∧
      c'.data.mem P.x2SaveBase = bs₂.length ∧
      unpackWords P.w c'.data.mem (P.x2SaveBase + 1) bs₂.length = bs₂ := by
  intro p; have hF := hL.memFacts
  have hPackLen : (packBits P.w bs₂).length + 1 ≤ P.saveWords := by
    rw [packBits_length (by pm_omega)]; have := wordsFor_mono P.w hbs₂; dsimp [Link2Params.saveWords]; pm_omega
  obtain ⟨c₁, c₂, c₃, ePre, hpc3, hq3, ht3, htc3, hc3_Z, hc3_1, hc3_W, hc3_B, hc3_BSz, hc3_P,
      hc3_C0, hc3_Caps, hmem3, hC2Mem, hc3_X2L, hc3_X2U, hFromC1, hC1Snap⟩ :=
    bootAndPre2_prefix_exec (W := W) (maxTime := maxTime) hL hbs₂ hLoadL (by pm_omega) hTcSnap1
      (by clear * - hTime; pm_omega)
  obtain ⟨_, hSegP, _⟩ := linkProg2_segments P R p_A
  obtain ⟨hS0_5, _⟩ := ProgAt.split_append hSegP; obtain ⟨hS0_4, _⟩ := ProgAt.split_append hS0_5
  obtain ⟨hS0_3, _⟩ := ProgAt.split_append hS0_4; obtain ⟨_, hP_brDone0⟩ := ProgAt.split_append hS0_3
  set baseM := 14 + 3 * P.wOut
  let c₄ := RAMCfg.mk (P.finPrepPC₂ R) c₃.data (c₃.time + 1) c₃.queries c₃.touched
  have ebr : ramExec (spec := W) P.w p maxTime c₃ = ramExec (spec := W) P.w p maxTime c₄ :=
    exec_branch_eq_true (spec := W) (w := P.w) (maxTime := maxTime) c₃
      (by rw [hpc3]; simpa [baseM, Link2Params.wOut, Nat.add_assoc] using hP_brDone0 0 (by simp))
      (by rw [hc3_P, hPaused0, hc3_Z]) (by clear * - ht3 hTime; pm_omega)
  refine ⟨c₄, ePre.trans ebr, rfl, hq3, by dsimp [c₄]; pm_omega, htc3,
    hc3_Z, hc3_1, hc3_W, hc3_B, hc3_BSz, hc3_C0, hc3_Caps,
    fun i => by dsimp [c₄]; rw [hFromC1 (fR i) (by l2_nm), hC1Snap (fR i) (by l2_nm), hRegsR i],
    fun a ha => by
      dsimp [c₄]; rw [hmem3, copyMemRange_out (Or.inl (by pm_omega)), hC2Mem _ (by pm_omega),
        writeWords_out _ 0 _ (P.bankBase + a) (Or.inr (by simp; pm_omega))]; exact hMemR a ha,
    (unpackWords_congr P.w _ _ fun q hq => by
      have := wordsFor_le_one_of_le (w := P.w) (k := 1) (by pm_omega) (by pm_omega)
      dsimp [c₄]; rw [hmem3, copyMemRange_out (Or.inl (by pm_omega)), hC2Mem _ (by pm_omega),
        writeWords_out _ 0 _ (P.bSaveBase + q) (Or.inr (by simp; pm_omega))]).trans hBSave,
    hc3_X2L, hc3_X2U⟩

/-- **Glue 11/13 (`segPostStage2_exec`):** unified `segPostRes2` (`saveStage = false`) and
`segPostPost2` (`saveStage = true`) execution + `compileAdvUnit` return dispatch in `linkProg2`. -/
theorem segPostStage2_exec (saveStage : Bool) (hL : PrimLink2Layout P p_A)
    {qBits respBits : List Bool} {k pc_k : ℕ} {ptr_k len_k outR_k outLen_k : Fin r_A}
    (hqLen : qBits.length ≤ P.n) (hkLt : k < (advQuerySitesAux 0 p_A).length)
    (hSite : (advQuerySitesAux 0 p_A)[k]? = some (pc_k, ptr_k, len_k, outR_k, outLen_k))
    (c : RAMCfg (linkRegs R.r (r_A + 2)))
    (hpc : c.pc = if saveStage then P.postPostPC₂ R else P.postResPC₂ R)
    (hZero : c.data.regs regZero = 0) (hOne : c.data.regs regOne = 1) (hW : c.data.regs regW = P.w)
    (hALen : c.data.regs regALen = qBits.length) (hRet : c.data.regs regRetIdx = k)
    (hQSave : unpackWords P.w c.data.mem P.qSaveBase qBits.length = qBits)
    (hOutUnp : unpackWords P.w c.data.mem (c.data.regs regOutPtr) (c.data.regs regOutLen) = respBits)
    (hOutRange : P.bankBase ≤ c.data.regs regOutPtr ∧
      c.data.regs regOutPtr + wordsFor P.w (c.data.regs regOutLen) ≤ P.ioOutBase)
    (hAOutBank0 : c.data.regs regAOut +
      wordsFor P.w (qBits.length + (if respBits.length ≤ P.n then respBits else P.dAnsBits).length) ≤
        P.bankBase)
    (hTime : c.time + (42 * P.n + 2 * P.w + (if saveStage then 19 else 18)) ≤ maxTime) :
    let p := linkProg2 P R p_A
    let effResp := if respBits.length ≤ P.n then respBits else P.dAnsBits
    ∃ c' : RAMCfg (linkRegs R.r (r_A + 2)),
      ramExec (spec := W) P.w p maxTime c = ramExec (spec := W) P.w p maxTime c' ∧
      c'.pc = P.advBasePC₂ R + pc_k + 1 ∧ c'.queries = c.queries ∧
      c'.time ≤ c.time + (42 * P.n + 2 * P.w + (if saveStage then 19 else 18)) ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico 0 P.memTop ∧
      c'.data.regs regStage = (if saveStage then c.data.regs regStage else P.qFuel₂) ∧
      c'.data.regs (embA2 outLen_k) = (qBits ++ effResp).length ∧
      (∀ a < P.bankBase,
        c'.data.mem a =
          writeWords c.data.mem (c.data.regs regAOut) (packBits P.w (qBits ++ effResp)) a) ∧
      (∀ a, P.bankBase ≤ a → a < P.ioOutBase → c'.data.mem a = c.data.mem a) ∧
      (∀ a, P.qSaveBase ≤ a → c'.data.mem a = c.data.mem a) ∧
      ∀ rg : Fin (linkRegs R.r (r_A + 2)),
        rg ∉ ([embA2 outLen_k, if saveStage then regPaused else regStage,
          regOutPtr, regOutLen, regSrcB, regCur, regTmp1, regTmp2, regTmp3] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  intro p effResp; have hF := hL.memFacts
  change c.data.regs regAOut + wordsFor P.w (qBits.length + effResp.length) ≤ P.bankBase at hAOutBank0
  set base := if saveStage then P.postPostPC₂ R else P.postResPC₂ R
  set packPC := base + 5 + 3 * P.wAns2
  obtain ⟨_, _, _, hSegRes, _, _, hSegPost, _, _, _, _, hAdvUnit, _⟩ := linkProg2_segments P R p_A
  have hSeg : ProgAt p base
      ([.const regTmp1 P.nAns, .branch (.lt regTmp1 regOutLen) (base + 3), .jump packPC] ++
       writeConstWordsCode regTmp1 regTmp2 P.ioOutBase (packBits P.w P.dAnsBits) ++
       ([.const regOutPtr P.ioOutBase, .const regOutLen P.dAnsBits.length] ++
         (if saveStage then [.copy regPaused regStage, .const regStage P.qSaveBase]
          else [.const regStage P.qSaveBase])) ++
       concatPackToACode (packPC + (if saveStage then 2 else 1)) ++
       [if saveStage then .copy regStage regPaused else .const regStage P.qFuel₂,
        .jump (advDispBasePC (P.advBasePC₂ R) p_A)]) := by cases saveStage; exact hSegRes; exact hSegPost
  have hEffLen : effResp.length ≤ P.n := by
    dsimp [effResp]; split_ifs with hle; exact hle
    have := hL.hdAns; have := hL.hnMin; unfold ramWireMin at this; pm_omega
  have hLenWC : (writeConstWordsCode (r := linkRegs R.r (r_A + 2)) regTmp1 regTmp2
      P.ioOutBase (packBits P.w P.dAnsBits)).length = 3 * P.wAns2 := by simp [Link2Params.wAns2]
  obtain ⟨hS0_3, hTail2⟩ := ProgAt.split_append hSeg; obtain ⟨hS0_2, _⟩ := ProgAt.split_append hS0_3
  obtain ⟨hS0_1, _⟩ := ProgAt.split_append hS0_2; obtain ⟨hHdr, hWC0⟩ := ProgAt.split_append hS0_1
  obtain ⟨hSet2, hSetup0⟩ := ProgAt.split_append
    (s₁ := [.const regOutPtr P.ioOutBase, .const regOutLen P.dAnsBits.length])
    (progAt_right hS0_2 (off' := base + 3 + 3 * P.wAns2) (by
      simp only [List.length_append, hLenWC]; dsimp only [List.length]; pm_omega))
  obtain ⟨c_pk, eClamp, hpcPk, hqPk, htPk, htcPk, hPkOL, hPkUnp, hPkOP_lo, hPkOP_hi,
      hPkMemLo, hPkMemHi, hPkFr⟩ :=
    clampResp_exec_core (W := W) (maxTime := maxTime) hL false (base := base) (packPC := packPC)
      hHdr hWC0 hSet2 rfl c hpc hOutUnp hOutRange
      (by cases saveStage <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hTime; clear * - hTime; pm_omega))
  simp only [Bool.false_eq_true, ↓reduceIte] at hPkOL hPkUnp
  let setupIs : List (RAMInstr (linkRegs R.r (r_A + 2))) :=
    if saveStage then [.copy regPaused regStage, .const regStage P.qSaveBase]
    else [.const regStage P.qSaveBase]
  have hSetupLen : setupIs.length = if saveStage then 2 else 1 := by cases saveStage <;> rfl
  let p1 : RAMCfg (linkRegs R.r (r_A + 2)) :=
    ⟨packPC + setupIs.length, ⟨(straightData setupIs c_pk.data).regs, c_pk.data.mem⟩,
      c_pk.time + setupIs.length, c_pk.queries, c_pk.touched⟩
  have eSetup : ramExec (spec := W) P.w p maxTime c_pk = ramExec (spec := W) P.w p maxTime p1 :=
    ramExec_straight_noMem (spec := W) (w := P.w) (maxTime := maxTime) (is := setupIs)
      (AutoLinkNativeRamExec.ProgAt.congr_off hSetup0 (by dsimp [packPC]; pm_omega)) hpcPk
      (by cases saveStage <;> rfl) (by cases saveStage <;> exact ⟨hL.fits_le (by pm_omega), trivial⟩)
      (by rw [hSetupLen]; cases saveStage <;>
            (simp only [Bool.false_eq_true, ↓reduceIte] at hTime ⊢; clear * - htPk hTime; pm_omega))
  have hp1_FrPk : ∀ rg, rg ≠ regStage → (saveStage = true → rg ≠ regPaused) →
      p1.data.regs rg = c_pk.data.regs rg := fun rg hS hP => by
    cases saveStage
    · dsimp [p1, setupIs, straightData, RAMData.set]; exact Function.update_of_ne hS _ _
    · dsimp [p1, setupIs, straightData, RAMData.set]; rw [Function.update_of_ne hS, Function.update_of_ne (hP rfl)]
  have hp1_Fr : ∀ rg, rg ∉ ([regStage, regOutPtr, regOutLen, regTmp1, regTmp2] : List _) →
      (saveStage = true → rg ≠ regPaused) → p1.data.regs rg = c.data.regs rg := fun rg hrg hP =>
    (hp1_FrPk rg (by l2_sub hrg) hP).trans (hPkFr rg (by l2_sub hrg))
  have hp1_Stg : p1.data.regs regStage = P.qSaveBase := by cases saveStage <;> (dsimp [p1, setupIs]; fast_ram_upd)
  have hp1_Paused : saveStage = true → p1.data.regs regPaused = c.data.regs regStage := by
    rintro rfl; dsimp [p1, setupIs]; fast_ram_upd; exact hPkFr _ (by l2_nm)
  have hp1_OP : p1.data.regs regOutPtr = c_pk.data.regs regOutPtr := hp1_FrPk _ (by fast_ram_ne) (fun _ => by fast_ram_ne)
  have hp1_OL : p1.data.regs regOutLen = effResp.length := (hp1_FrPk _ (by fast_ram_ne) (fun _ => by fast_ram_ne)).trans hPkOL
  have hp1_AL : p1.data.regs regALen = qBits.length := (hp1_Fr _ (by l2_nm) (fun _ => by fast_ram_ne)).trans hALen
  have hp1_AO : p1.data.regs regAOut = c.data.regs regAOut := hp1_Fr _ (by l2_nm) (fun _ => by fast_ram_ne)
  have hQWordsLt : wordsFor P.w qBits.length ≤ P.saveWords := by
    have := wordsFor_mono P.w (show qBits.length ≤ P.nIO by have := hL.hnIO_ge; pm_omega)
    dsimp [Link2Params.saveWords]; pm_omega
  have hFitTot : Fits P.w (qBits.length + effResp.length) :=
    hL.fits_small (by have := hL.hnMax; unfold ramWireMax at this; pm_omega)
  have hConcat : ProgAt p (packPC + setupIs.length) (concatPackToACode (packPC + setupIs.length)) := by
    rw [hSetupLen]
    exact progAt_right hS0_3 (by
      cases saveStage <;> (simp only [List.length_append, hLenWC, Bool.false_eq_true, ↓reduceIte]; dsimp only [List.length, packPC]; pm_omega))
  obtain ⟨p2, ecat, hpc2, hp2_SB, hp2_mem, hq2, htc2, ht2, hFr2⟩ :=
    concatPackToACode_exec (spec := W) (w := P.w) (maxTime := maxTime) (by pm_omega) hConcat p1 rfl
      ((hp1_Fr _ (by l2_nm) (fun _ => by fast_ram_ne)).trans hZero)
      ((hp1_Fr _ (by l2_nm) (fun _ => by fast_ram_ne)).trans hOne)
      ((hp1_Fr _ (by l2_nm) (fun _ => by fast_ram_ne)).trans hW)
      (by right; rw [hp1_AO, hp1_Stg, hp1_AL]; pm_omega)
      (by right; rw [hp1_AO, hp1_OP, hp1_AL, hp1_OL]; exact le_trans hAOutBank0 hPkOP_lo)
      (by rw [hp1_AL]; unfold Fits at hFitTot ⊢; pm_omega) (by rw [hp1_Stg, hp1_AL]; exact hL.fits_le (by pm_omega))
      (by rw [hp1_OL]; unfold Fits at hFitTot ⊢; pm_omega) (by rw [hp1_OP, hp1_OL, ← hPkOL]; exact hL.fits_le (by pm_omega))
      (by rw [hp1_AL, hp1_OL]; exact hFitTot) (by rw [hp1_AO, hp1_AL, hp1_OL]; exact hL.fits_le (by pm_omega))
      (by rw [hp1_AL, hp1_OL]; dsimp [p1]; rw [hSetupLen]
          cases saveStage <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hTime ⊢; clear * - htPk hqLen hEffLen hTime; pm_omega))
  have hp1_UnpQ : unpackWords P.w p1.data.mem (p1.data.regs regStage) (p1.data.regs regALen) = qBits := by
    rw [hp1_Stg, hp1_AL]; exact (unpackWords_congr P.w _ _ fun _ _ => hPkMemHi _ (by pm_omega)).trans hQSave
  have hp1_UnpR : unpackWords P.w p1.data.mem (p1.data.regs regOutPtr) (p1.data.regs regOutLen) = effResp := by
    rw [hp1_OP, hp1_OL, ← hPkOL]; exact hPkUnp
  rw [hp1_UnpQ, hp1_UnpR, hp1_AO] at hp2_mem; rw [hp1_UnpQ, hp1_UnpR] at hp2_SB; rw [hp1_AL, hp1_OL] at ht2
  have hTail : ProgAt p (packPC + setupIs.length + 45)
      [if saveStage then .copy regStage regPaused else .const regStage P.qFuel₂,
       .jump (advDispBasePC (P.advBasePC₂ R) p_A)] :=
    AutoLinkNativeRamExec.ProgAt.congr_off hTail2 (by
      rw [hSetupLen]; cases saveStage <;>
        (simp only [List.length_append, hLenWC, concatPackToACode_length, Bool.false_eq_true, ↓reduceIte]; dsimp only [List.length, packPC]; pm_omega))
  let tail1 : RAMInstr (linkRegs R.r (r_A + 2)) :=
    if saveStage then .copy regStage regPaused else .const regStage P.qFuel₂
  let p3 : RAMCfg (linkRegs R.r (r_A + 2)) :=
    ⟨packPC + setupIs.length + 46, ⟨(straightData [tail1] p2.data).regs, p2.data.mem⟩,
      p2.time + 1, p2.queries, p2.touched⟩
  have eTail1 : ramExec (spec := W) P.w p maxTime p2 = ramExec (spec := W) P.w p maxTime p3 := by
    simpa [p3, Nat.add_assoc] using ramExec_straight_noMem (spec := W) (w := P.w) (maxTime := maxTime)
      (is := [tail1]) (ProgAt.split_append (s₁ := [tail1]) hTail).1 (by pm_omega)
      (by cases saveStage <;> rfl)
      (by cases saveStage <;> [exact ⟨hL.hQFuelEq ▸ hL.hQFuelFits, trivial⟩; exact trivial])
      (by dsimp [p1] at ht2; rw [hSetupLen] at ht2; cases saveStage <;>
            (simp only [Bool.false_eq_true, ↓reduceIte] at hTime ht2 ⊢; dsimp only [List.length]; clear * - htPk ht2 hqLen hEffLen hTime; pm_omega))
  have hp3_Fr2 : ∀ rg, rg ≠ regStage → p3.data.regs rg = p2.data.regs rg := fun rg hS =>
    straightData_regs_of_not_mem [tail1] p2.data rg (by cases saveStage <;> simpa [tail1, straightWrittenRegs] using hS)
  obtain ⟨c_end, edisp, hpcE, hmemE, hqE, htcE, htE, houtE, hFrE⟩ :=
    dispatchReturn_exec (W := W) (maxTime := maxTime) hL hAdvUnit hkLt hSite p3
      (by simpa [p3, Nat.add_assoc] using hTail 1 (by simp))
      ((hp3_Fr2 _ (by fast_ram_ne)).trans ((hFr2 _ (by l2_nm)).trans ((hp1_Fr _ (by l2_nm) (fun _ => by fast_ram_ne)).trans hRet)))
      (by dsimp [p3, p1] at ht2 ⊢; rw [hSetupLen] at ht2; cases saveStage <;>
            (simp only [Bool.false_eq_true, ↓reduceIte] at hTime ht2 ⊢; clear * - htPk ht2 hqLen hEffLen hTime; pm_omega))
  refine ⟨c_end, eClamp.trans (eSetup.trans (ecat.trans (eTail1.trans edisp))), hpcE,
    hqE.trans (hq2.trans hqPk),
    by dsimp [p3, p1] at ht2 htE; rw [hSetupLen] at ht2; cases saveStage <;>
         (simp only [Bool.false_eq_true, ↓reduceIte] at ht2 htE ⊢; clear * - htPk ht2 htE hqLen hEffLen; pm_omega),
    by rw [htcE]; dsimp only [p3]; rw [hp1_Stg, hp1_AL, hp1_OP, hp1_OL, ← hPkOL, hp1_AO] at htc2
       exact htc2.trans (tc_union_ico (by rw [hPkOL]; dsimp only [effResp] at hAOutBank0; pm_omega)
         (tc_union_ico (by pm_omega) (tc_union_ico (by pm_omega) htcPk))),
    by rw [hFrE _ (by fast_ram_ne) (by l2_ne)]; cases saveStage <;> (dsimp [p3, tail1]; fast_ram_upd)
       rw [hFr2 _ (by l2_nm)]; exact hp1_Paused rfl,
    by rw [houtE, hp3_Fr2 _ (by fast_ram_ne), hp2_SB],
    fun a ha => by rw [hmemE]; dsimp [p3]; rw [hp2_mem]; exact bank0_write_congr (fun x hx => hPkMemLo x (by pm_omega)) ha,
    fun a _ haHi => by
      rw [hmemE]; dsimp [p3]
      rw [hp2_mem, writeWords_out _ _ _ a (Or.inr (by rw [packBits_length (by pm_omega), List.length_append]; pm_omega))]
      exact hPkMemLo a haHi,
    fun a ha => by
      rw [hmemE]; dsimp [p3]
      rw [hp2_mem, writeWords_out _ _ _ a (Or.inr (by rw [packBits_length (by pm_omega), List.length_append]; pm_omega))]
      exact hPkMemHi a ha,
    fun rg hrg => by
      by_cases hStg : rg = regStage
      · subst hStg; cases saveStage
        · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, not_or] at hrg
          exact False.elim (hrg.2.1 trivial)
        · rw [hFrE _ (by fast_ram_ne) (by l2_ne)]; dsimp [p3, tail1]; fast_ram_upd; rw [hFr2 _ (by l2_nm)]; exact hp1_Paused rfl
      · rw [hFrE rg (by l2_sub hrg) (by l2_sub hrg), hp3_Fr2 rg hStg, hFr2 rg (by l2_sub hrg)]
        exact hp1_Fr rg (by clear * - hStg hrg; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg ⊢; tauto)
          (fun hT => by rw [hT] at hrg; simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg; exact hrg.2.1)⟩

/-- **Glue 11 (`segPostRes2_exec`):** Stage-2 post-resume wrapper (`Link2At` seam). -/
theorem segPostRes2_exec (hL : PrimLink2Layout P p_A)
    {qBits respBits : List Bool} {k pc_k : ℕ} {ptr_k len_k outR_k outLen_k : Fin r_A}
    (hqLen : qBits.length ≤ P.n) (hkLt : k < (advQuerySitesAux 0 p_A).length)
    (hSite : (advQuerySitesAux 0 p_A)[k]? = some (pc_k, ptr_k, len_k, outR_k, outLen_k))
    (c : RAMCfg (linkRegs R.r (r_A + 2))) (hpc : c.pc = P.postResPC₂ R)
    (hZero : c.data.regs regZero = 0) (hOne : c.data.regs regOne = 1) (hW : c.data.regs regW = P.w)
    (hALen : c.data.regs regALen = qBits.length) (hRet : c.data.regs regRetIdx = k)
    (hQSave : unpackWords P.w c.data.mem P.qSaveBase qBits.length = qBits)
    (hOutUnp : unpackWords P.w c.data.mem (c.data.regs regOutPtr) (c.data.regs regOutLen) = respBits)
    (hOutRange : P.bankBase ≤ c.data.regs regOutPtr ∧
      c.data.regs regOutPtr + wordsFor P.w (c.data.regs regOutLen) ≤ P.ioOutBase)
    (hAOutBank0 : c.data.regs regAOut +
      wordsFor P.w (qBits.length + (if respBits.length ≤ P.n then respBits else P.dAnsBits).length) ≤
        P.bankBase)
    (hTime : c.time + (42 * P.n + 2 * P.w + 18) ≤ maxTime) :
    let p := linkProg2 P R p_A
    let effResp := if respBits.length ≤ P.n then respBits else P.dAnsBits
    ∃ c' : RAMCfg (linkRegs R.r (r_A + 2)),
      ramExec (spec := W) P.w p maxTime c = ramExec (spec := W) P.w p maxTime c' ∧
      c'.pc = P.advBasePC₂ R + pc_k + 1 ∧ c'.queries = c.queries ∧
      c'.time ≤ c.time + (42 * P.n + 2 * P.w + 18) ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico 0 P.memTop ∧
      c'.data.regs regStage = P.qFuel₂ ∧ c'.data.regs (embA2 outLen_k) = (qBits ++ effResp).length ∧
      (∀ a < P.bankBase, c'.data.mem a = writeWords c.data.mem (c.data.regs regAOut) (packBits P.w (qBits ++ effResp)) a) ∧
      (∀ a, P.bankBase ≤ a → a < P.ioOutBase → c'.data.mem a = c.data.mem a) ∧
      (∀ a, P.qSaveBase ≤ a → c'.data.mem a = c.data.mem a) ∧
      ∀ rg : Fin (linkRegs R.r (r_A + 2)),
        rg ∉ [embA2 outLen_k, regStage, regOutPtr, regOutLen, regSrcB, regCur, regTmp1, regTmp2, regTmp3] →
        c'.data.regs rg = c.data.regs rg :=
  segPostStage2_exec false hL hqLen hkLt hSite c hpc hZero hOne hW hALen hRet hQSave hOutUnp hOutRange hAOutBank0 hTime

/-- **Glue 13 (`segPostPost2_exec`):** Stage-2 post-query wrapper (`Link2At` seam). -/
theorem segPostPost2_exec (hL : PrimLink2Layout P p_A)
    {qBits respBits : List Bool} {k pc_k : ℕ} {ptr_k len_k outR_k outLen_k : Fin r_A}
    (hqLen : qBits.length ≤ P.n) (hkLt : k < (advQuerySitesAux 0 p_A).length)
    (hSite : (advQuerySitesAux 0 p_A)[k]? = some (pc_k, ptr_k, len_k, outR_k, outLen_k))
    (c : RAMCfg (linkRegs R.r (r_A + 2))) (hpc : c.pc = P.postPostPC₂ R)
    (hZero : c.data.regs regZero = 0) (hOne : c.data.regs regOne = 1) (hW : c.data.regs regW = P.w)
    (hALen : c.data.regs regALen = qBits.length) (hRet : c.data.regs regRetIdx = k)
    (hQSave : unpackWords P.w c.data.mem P.qSaveBase qBits.length = qBits)
    (hOutUnp : unpackWords P.w c.data.mem (c.data.regs regOutPtr) (c.data.regs regOutLen) = respBits)
    (hOutRange : P.bankBase ≤ c.data.regs regOutPtr ∧
      c.data.regs regOutPtr + wordsFor P.w (c.data.regs regOutLen) ≤ P.ioOutBase)
    (hAOutBank0 : c.data.regs regAOut +
      wordsFor P.w (qBits.length + (if respBits.length ≤ P.n then respBits else P.dAnsBits).length) ≤
        P.bankBase)
    (hTime : c.time + (42 * P.n + 2 * P.w + 19) ≤ maxTime) :
    let p := linkProg2 P R p_A
    let effResp := if respBits.length ≤ P.n then respBits else P.dAnsBits
    ∃ c' : RAMCfg (linkRegs R.r (r_A + 2)),
      ramExec (spec := W) P.w p maxTime c = ramExec (spec := W) P.w p maxTime c' ∧
      c'.pc = P.advBasePC₂ R + pc_k + 1 ∧ c'.queries = c.queries ∧
      c'.time ≤ c.time + (42 * P.n + 2 * P.w + 19) ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico 0 P.memTop ∧
      c'.data.regs regStage = c.data.regs regStage ∧ c'.data.regs (embA2 outLen_k) = (qBits ++ effResp).length ∧
      (∀ a < P.bankBase, c'.data.mem a = writeWords c.data.mem (c.data.regs regAOut) (packBits P.w (qBits ++ effResp)) a) ∧
      (∀ a, P.bankBase ≤ a → a < P.ioOutBase → c'.data.mem a = c.data.mem a) ∧
      (∀ a, P.qSaveBase ≤ a → c'.data.mem a = c.data.mem a) ∧
      ∀ rg : Fin (linkRegs R.r (r_A + 2)),
        rg ∉ [embA2 outLen_k, regPaused, regOutPtr, regOutLen, regSrcB, regCur, regTmp1, regTmp2, regTmp3] →
        c'.data.regs rg = c.data.regs rg :=
  segPostStage2_exec true hL hqLen hkLt hSite c hpc hZero hOne hW hALen hRet hQSave hOutUnp hOutRange hAOutBank0 hTime

/-- **Glue 14a (`segFinPrep2_exec`):** executes the 52-instruction `finPrep` tail of
`segHAndFinPrep2` (`P.finPrepPC₂ R → P.finRelocPC₂ R`). -/
theorem segFinPrep2_exec (hL : PrimLink2Layout P p_A)
    {snap_R : RAMSnapshot R.r} {b : Bool} {bs₂ : List Bool} {c_R0 : RAMCfg R.r}
    (hbs₂ : bs₂.length ≤ P.nIO)
    (hLoadR : ramLoad P.w snap_R (BitCodec.encode b ++ bs₂) = some c_R0)
    (c : RAMCfg (linkRegs R.r (r_A + 2))) (hpc : c.pc = P.finPrepPC₂ R)
    (hZero : c.data.regs regZero = 0) (hOne : c.data.regs regOne = 1) (hW : c.data.regs regW = P.w)
    (hBank : c.data.regs regBank = P.bankBase) (hBankSz : c.data.regs regBankSz = P.bankSize)
    (hCaps : ∀ j : Fin 4, Fits P.w (c.data.regs (capReg j)))
    (hRegsR : ∀ i : Fin R.r, c.data.regs (fR i) = snap_R.data.regs i)
    (hMemR : ∀ a < P.bankSize, c.data.mem (P.bankBase + a) = snap_R.data.mem a)
    (hBSave : unpackWords P.w c.data.mem P.bSaveBase 1 = [b])
    (hX2Len : c.data.mem P.x2SaveBase = bs₂.length)
    (hX2Unp : unpackWords P.w c.data.mem (P.x2SaveBase + 1) bs₂.length = bs₂)
    (hTime : c.time + (21 * bs₂.length + 34) ≤ maxTime) :
    let p := linkProg2 P R p_A
    ∃ c' : RAMCfg (linkRegs R.r (r_A + 2)),
      ramExec (spec := W) P.w p maxTime c = ramExec (spec := W) P.w p maxTime c' ∧
      c'.pc = P.finRelocPC₂ R ∧ c'.queries = c.queries ∧
      c'.time ≤ c.time + (21 * bs₂.length + 34) ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico 0 P.memTop ∧
      PhaseRel P.w P.bankBase P.bankSize c_R0 c' ∧
      ∀ rg : Fin (linkRegs R.r (r_A + 2)),
        rg ∉ [regStage, regSrcB, regOutLen, regOutPtr, regCur, regTmp1, regTmp2, regTmp3] →
        c'.data.regs rg = c.data.regs rg := by
  intro p; have hF := hL.memFacts
  have hSys : SysBankInv P R snap_R c := ⟨hZero, hOne, hW, hBank, hBankSz, hCaps, hRegsR, hMemR⟩
  have hEncB : BitCodec.encode b = [b] := rfl
  rw [hEncB] at hLoadR
  obtain ⟨_, _, _, _, _, _, _, hSeg, _⟩ := linkProg2_segments P R p_A
  set fp := P.finPrepPC₂ R
  obtain ⟨hS0_3, hStr2_0⟩ := ProgAt.split_append hSeg; obtain ⟨hS0_2, hCstX2_0⟩ := ProgAt.split_append hS0_3
  obtain ⟨hS0_1, hStr1_0⟩ := ProgAt.split_append hS0_2; obtain ⟨_, hPre7_0⟩ := ProgAt.split_append hS0_1
  let pre4 : List (RAMInstr (linkRegs R.r (r_A + 2))) :=
    [.const regTmp1 P.x2SaveBase, .load regStage regTmp1,
     .bin .add regTmp1 regStage regOne, .store regBank regTmp1]
  let pre3 : List (RAMInstr (linkRegs R.r (r_A + 2))) :=
    [.bin .add regSrcB regBank regOne, .const regOutLen 0, .const regOutPtr P.bSaveBase]
  obtain ⟨hPre4, hPre3⟩ := ProgAt.split_append (s₁ := pre4) (s₂ := pre3)
    (AutoLinkNativeRamExec.ProgAt.congr_off hPre7_0 (by dsimp only [fp, Link2Params.finPrepPC₂, packBoolBitCode, List.length]))
  let s4 : RAMCfg (linkRegs R.r (r_A + 2)) :=
    ⟨fp + 4, straightData pre4 c.data, c.time + 4, c.queries, straightTouched pre4 c.data c.touched⟩
  have hFit1Bs2 : Fits P.w (bs₂.length + 1) := lt_of_le_of_lt (Nat.succ_le_succ hbs₂) hL.hNIO1Fits
  have ePre4 : ramExec (spec := W) P.w p maxTime c = ramExec (spec := W) P.w p maxTime s4 :=
    ramExec_straight (spec := W) (w := P.w) (maxTime := maxTime) (is := pre4) hPre4 hpc
      ⟨hL.fits_le (by pm_omega), by fast_ram_upd; rw [hX2Len, hOne]; exact hFit1Bs2, trivial⟩ (by dsimp [pre4]; pm_omega)
  let m1 := Function.update c.data.mem P.bankBase (bs₂.length + 1)
  have hs4_mem : s4.data.mem = m1 := by dsimp only [s4, pre4, m1]; fast_ram_upd; rw [hBank, hX2Len, hOne]
  have hs4_tc : s4.touched = insert P.bankBase (insert P.x2SaveBase c.touched) := by
    dsimp only [s4, pre4, straightTouched]; fast_ram_upd; rw [hBank]
  have hs4_Fr : ∀ rg, rg ≠ regTmp1 → rg ≠ regStage → s4.data.regs rg = c.data.regs rg :=
    fun rg h1 h2 => straightData_regs_of_not_mem pre4 c.data rg
      (by simp [pre4, straightWrittenRegs, h1, h2])
  have hs4_Stg : s4.data.regs regStage = bs₂.length := by dsimp [s4, pre4]; fast_ram_upd; exact hX2Len
  have hs4_Bank : s4.data.regs regBank = P.bankBase := (hs4_Fr _ (by fast_ram_ne) (by fast_ram_ne)).trans hBank
  have hs4_One : s4.data.regs regOne = 1 := (hs4_Fr _ (by fast_ram_ne) (by fast_ram_ne)).trans hOne
  let s7 : RAMCfg (linkRegs R.r (r_A + 2)) :=
    ⟨fp + 7, ⟨(straightData pre3 s4.data).regs, s4.data.mem⟩, s4.time + 3, s4.queries, s4.touched⟩
  have ePre3 : ramExec (spec := W) P.w p maxTime s4 = ramExec (spec := W) P.w p maxTime s7 :=
    ramExec_straight_noMem (spec := W) (w := P.w) (maxTime := maxTime) (is := pre3)
      (AutoLinkNativeRamExec.ProgAt.congr_off hPre3 (by dsimp only [fp, Link2Params.finPrepPC₂, pre4, List.length])) rfl rfl
      ⟨by fast_ram_upd; rw [hs4_Bank, hs4_One]; exact hL.fits_le (by pm_omega), hL.fits_le (by pm_omega), hL.fits_le (by pm_omega), trivial⟩
      (by dsimp [s4, pre3]; pm_omega)
  have hs7_Fr : ∀ rg, rg ∉ ([regTmp1, regStage, regSrcB, regOutLen, regOutPtr] : List _) →
      s7.data.regs rg = c.data.regs rg := fun rg hrg =>
    (straightData_regs_of_not_mem pre3 s4.data rg (by simpa [pre3, straightWrittenRegs] using (by l2_sub hrg : rg ∉ [regSrcB, regOutLen, regOutPtr]))).trans
      (hs4_Fr rg (by l2_sub hrg) (by l2_sub hrg))
  have hwf1_eq : wordsFor P.w 1 = 1 := wordsFor_eq_one_of_pos_le (by pm_omega) le_rfl (by pm_omega)
  have hs7_Z : s7.data.regs regZero = 0 := (hs7_Fr _ (by l2_nm)).trans hZero
  have hs7_1 : s7.data.regs regOne = 1 := (hs7_Fr _ (by l2_nm)).trans hOne
  have hs7_W : s7.data.regs regW = P.w := (hs7_Fr _ (by l2_nm)).trans hW
  have hs7_OP : s7.data.regs regOutPtr = P.bSaveBase := by dsimp [s7, pre3]; fast_ram_upd
  have hs7_OL : s7.data.regs regOutLen = 0 := by dsimp [s7, pre3]; fast_ram_upd
  have hs7_SB : s7.data.regs regSrcB = P.bankBase + 1 := by dsimp [s7, pre3]; fast_ram_upd; rw [hs4_Bank, hs4_One]
  have hs7_Stg : s7.data.regs regStage = bs₂.length := by dsimp [s7, pre3]; fast_ram_upd; exact hs4_Stg
  have hs7_UnpB : unpackWords P.w s7.data.mem P.bSaveBase 1 = [b] := by
    dsimp [s7]; rw [hs4_mem]; exact (unpackWords_congr P.w _ _ fun _ _ => Function.update_of_ne (by pm_omega) _ _).trans hBSave
  obtain ⟨c₁, es_b, hpc1, hc1_OL, hc1_mem, hq1, htc1, ht1, hFr1⟩ :=
    streamAppendCode_exec (spec := W) (w := P.w) (maxTime := maxTime) (by pm_omega)
      (streamAppendRegs_std regOutPtr regOne regSrcB regOutLen)
      (AutoLinkNativeRamExec.ProgAt.congr_off hStr1_0 (by simp only [List.length_append]; dsimp only [fp, Link2Params.finPrepPC₂, packBoolBitCode, List.length]))
      m1 [] s7 rfl hs7_Z hs7_1 hs7_W (by simp [hs7_OL])
      (by dsimp [s7]; rw [hs4_mem, packBits_nil, writeWords_nil])
      (by right; rw [hs7_SB, hs7_OP, hs7_1]; simp only [List.length_nil, Nat.zero_add, hwf1_eq]; pm_omega)
      (by rw [hs7_1]; exact hL.fits_small (by decide)) (by rw [hs7_OP, hs7_1, hwf1_eq]; exact hL.fits_le (by pm_omega))
      (by simp [hs7_1]; exact hL.fits_small (by decide)) (by simp [hs7_SB, hs7_1, hwf1_eq]; exact hL.fits_le (by pm_omega))
      (by change s7.time + (21 * s7.data.regs regOne + 2) ≤ maxTime; rw [hs7_1]; dsimp [s7, s4]; pm_omega)
  rw [hs7_OP, hs7_1, hs7_SB, hs7_UnpB, List.nil_append] at hc1_mem
  rw [hs7_1, List.length_nil, Nat.zero_add] at hc1_OL
  let c₂ : RAMCfg (linkRegs R.r (r_A + 2)) :=
    ⟨fp + 30, c₁.data.set regOutPtr (P.x2SaveBase + 1), c₁.time + 1, c₁.queries, c₁.touched⟩
  have ec2 : ramExec (spec := W) P.w p maxTime c₁ = ramExec (spec := W) P.w p maxTime c₂ := by
    have hR := AutoLinkNativeRamExec.ProgAt.congr_off hCstX2_0
      (by simp only [List.length_append, streamAppendCode_length]; dsimp only [fp, Link2Params.finPrepPC₂, packBoolBitCode, List.length])
    simpa [c₂, show c₁.pc = fp + 29 by pm_omega] using
      exec_const (spec := W) (w := P.w) (maxTime := maxTime) c₁
        (by rw [show c₁.pc = fp + 29 by pm_omega]; exact hR 0 (by simp))
        (hL.fits_le (by pm_omega)) (by rw [hs7_1] at ht1; dsimp [s7, s4] at ht1; clear * - ht1 hTime; pm_omega)
  have hc2_Fr1 : ∀ rg, rg ≠ regOutPtr → c₂.data.regs rg = c₁.data.regs rg := fun _ hne => by
    dsimp [c₂, RAMData.set]; exact Function.update_of_ne hne _ _
  have hc2_Stg : c₂.data.regs regStage = bs₂.length := (hc2_Fr1 _ (by fast_ram_ne)).trans ((hFr1 _ (by l2_nm)).trans hs7_Stg)
  have hc2_SB : c₂.data.regs regSrcB = P.bankBase + 1 := (hc2_Fr1 _ (by fast_ram_ne)).trans ((hFr1 _ (by l2_nm)).trans hs7_SB)
  have hc2_OP : c₂.data.regs regOutPtr = P.x2SaveBase + 1 := by simp [c₂, RAMData.set]
  have hTotWordsLe : 1 + wordsFor P.w (1 + bs₂.length) ≤ P.saveWords := by
    have hwf : wordsFor P.w (1 + bs₂.length) ≤ wordsFor P.w P.nIO + 1 := by
      unfold wordsFor; rw [ite_eq_right_iff.2 fun _ => by pm_omega, ite_eq_right_iff.2 fun _ => by pm_omega]
      calc (1 + bs₂.length + P.w - 1) / P.w ≤ ((P.nIO + P.w - 1) + P.w) / P.w := Nat.div_le_div_right (by pm_omega)
        _ = (P.nIO + P.w - 1) / P.w + 1 := Nat.add_div_right _ (by pm_omega)
    dsimp [Link2Params.saveWords]; pm_omega
  have hX2WordsLe : 1 + wordsFor P.w bs₂.length ≤ P.saveWords := by
    have := wordsFor_mono P.w hbs₂; dsimp [Link2Params.saveWords]; pm_omega
  obtain ⟨c₃, es_x2, hpc3, _, hc3_mem, hq3, htc3, ht3, hFr3⟩ :=
    streamAppendCode_exec (spec := W) (w := P.w) (maxTime := maxTime) (by pm_omega)
      (streamAppendRegs_std regOutPtr regStage regSrcB regOutLen)
      (AutoLinkNativeRamExec.ProgAt.congr_off hStr2_0 (by simp only [List.length_append, streamAppendCode_length]; dsimp only [fp, Link2Params.finPrepPC₂, packBoolBitCode, List.length]))
      m1 [b] c₂ rfl ((hc2_Fr1 _ (by fast_ram_ne)).trans ((hFr1 _ (by l2_nm)).trans hs7_Z))
      ((hc2_Fr1 _ (by fast_ram_ne)).trans ((hFr1 _ (by l2_nm)).trans hs7_1))
      ((hc2_Fr1 _ (by fast_ram_ne)).trans ((hFr1 _ (by l2_nm)).trans hs7_W))
      ((hc2_Fr1 _ (by fast_ram_ne)).trans hc1_OL) (by rw [hc2_SB]; exact hc1_mem)
      (by right; rw [hc2_SB, hc2_OP, hc2_Stg]; simp only [List.length_singleton]; pm_omega)
      (by rw [hc2_Stg]; unfold Fits at hFit1Bs2 ⊢; pm_omega) (by rw [hc2_OP, hc2_Stg]; exact hL.fits_le (by pm_omega))
      (by rw [hc2_Stg]; simpa [Nat.add_comm] using hFit1Bs2)
      (by rw [hc2_SB, hc2_Stg]; simp only [List.length_singleton]; exact hL.fits_le (by pm_omega))
      (by change c₂.time + (21 * c₂.data.regs regStage + 2) ≤ maxTime
          rw [hc2_Stg]; rw [hs7_1] at ht1; dsimp [c₂, s7, s4] at ht1 ⊢; clear * - ht1 hTime; pm_omega)
  have hc2_UnpX2 : unpackWords P.w c₂.data.mem (c₂.data.regs regOutPtr) (c₂.data.regs regStage) = bs₂ := by
    rw [hc2_OP, hc2_Stg]
    exact (unpackWords_congr P.w _ _ fun _ _ => by
      dsimp [c₂]; rw [hc1_mem, writeWords_out _ (P.bankBase + 1) _ _
        (Or.inr (by rw [packBits_length (by pm_omega)]; simp only [List.length_singleton, hwf1_eq]; pm_omega))]
      exact Function.update_of_ne (by pm_omega) _ _).trans hX2Unp
  rw [hc2_UnpX2, hc2_SB] at hc3_mem
  have hc3_Fr : ∀ rg, rg ∉ ([regStage, regSrcB, regOutLen, regOutPtr, regCur, regTmp1,
      regTmp2, regTmp3] : List _) → c₃.data.regs rg = c.data.regs rg := fun rg hrg => by
    rw [hFr3 rg (by l2_sub hrg), hc2_Fr1 rg (by l2_sub hrg), hFr1 rg (by l2_sub hrg), hs7_Fr rg (by l2_sub hrg)]
  obtain ⟨_, _, _, _, hcR_mem, _⟩ := ramLoad_eq_fields hLoadR
  have htc1_sub : c₁.touched ⊆ c.touched ∪ Finset.Ico 0 P.memTop := by
    rw [hs7_OP, hs7_1, hs7_SB] at htc1
    exact htc1.trans (tc_union_ico (by simp [hwf1_eq]; pm_omega) (tc_union_ico (by simp [hwf1_eq]; pm_omega)
      (hs4_tc ▸ tc_ins (by pm_omega) (tc_ins (by pm_omega) Finset.subset_union_left))))
  refine ⟨c₃, (ePre4.trans ePre3).trans (es_b.trans (ec2.trans es_x2)),
    by dsimp [fp, Link2Params.finRelocPC₂] at hpc3 ⊢; pm_omega, hq3.trans hq1,
    by rw [hc2_Stg] at ht3; rw [hs7_1] at ht1; dsimp [c₂, s7, s4] at ht1 ht3; clear * - ht1 ht3; pm_omega,
    by rw [hc2_OP, hc2_Stg, hc2_SB] at htc3
       exact htc3.trans (tc_union_ico (by simp; pm_omega) (tc_union_ico (by pm_omega) htc1_sub)),
    hSys.phaseRel_of_fr hLoadR hc3_Fr (hMem := fun a ha => by
      rw [hc3_mem, hcR_mem]; simp only [List.singleton_append]
      rcases a with _ | a'
      · simp only [Nat.add_zero]; rw [writeWords_out _ (P.bankBase + 1) _ P.bankBase (Or.inl (by pm_omega))]
        dsimp [m1]; rw [Function.update_self]
        simpa [List.length_cons] using (writeWords_in snap_R.data.mem 0 ((b :: bs₂).length :: packBits P.w (b :: bs₂)) 0 (by simp)).symm
      · by_cases haL : a' < (packBits P.w (b :: bs₂)).length
        · have h2 := writeWords_in snap_R.data.mem 0 ((b :: bs₂).length :: packBits P.w (b :: bs₂)) (a' + 1) (by simp [haL])
          rw [show P.bankBase + (a' + 1) = P.bankBase + 1 + a' by pm_omega]; rw [Nat.zero_add] at h2
          exact (writeWords_in m1 (P.bankBase + 1) (packBits P.w (b :: bs₂)) a' haL).trans h2.symm
        · rw [writeWords_out _ (P.bankBase + 1) _ _ (Or.inr (by pm_omega)),
            writeWords_out _ 0 _ (a' + 1) (Or.inr (by simp; pm_omega))]
          dsimp [m1]; rw [Function.update_of_ne (by pm_omega)]; exact hMemR (a' + 1) ha),
    hc3_Fr⟩

/-- **Glue 14b (`segHAndFinPrep2_from_h_exec`):** executes `segHAndFinPrep2` (`P.hHandlerPC₂ R → P.finRelocPC₂ R`). -/
theorem segHAndFinPrep2_from_h_exec (hL : PrimLink2Layout P p_A)
    {snap_R : RAMSnapshot R.r} {b : Bool} {rem bs₂ : List Bool} {c_R0 : RAMCfg R.r}
    (hbs₂ : bs₂.length ≤ P.nIO)
    (hLoadR : ramLoad P.w snap_R (BitCodec.encode b ++ bs₂) = some c_R0)
    (c : RAMCfg (linkRegs R.r (r_A + 2))) (hpc : c.pc = P.hHandlerPC₂ R)
    (hZero : c.data.regs regZero = 0) (hOne : c.data.regs regOne = 1) (hW : c.data.regs regW = P.w)
    (hBank : c.data.regs regBank = P.bankBase) (hBankSz : c.data.regs regBankSz = P.bankSize)
    (hCaps : ∀ j : Fin 4, Fits P.w (c.data.regs (capReg j)))
    (hRegsR : ∀ i : Fin R.r, c.data.regs (fR i) = snap_R.data.regs i)
    (hMemR : ∀ a < P.bankSize, c.data.mem (P.bankBase + a) = snap_R.data.mem a)
    (hAPtrBank0 : c.data.regs regAPtr < P.bankBase)
    (hDec : BitCodec.decode (α := Bool)
      (unpackWords P.w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)) = some (b, rem))
    (hX2Len : c.data.mem P.x2SaveBase = bs₂.length)
    (hX2Unp : unpackWords P.w c.data.mem (P.x2SaveBase + 1) bs₂.length = bs₂)
    (hTime : c.time + (21 * bs₂.length + 38) ≤ maxTime) :
    let p := linkProg2 P R p_A
    ∃ c' : RAMCfg (linkRegs R.r (r_A + 2)),
      ramExec (spec := W) P.w p maxTime c = ramExec (spec := W) P.w p maxTime c' ∧
      c'.pc = P.finRelocPC₂ R ∧ c'.queries = c.queries ∧
      c'.time ≤ c.time + (21 * bs₂.length + 38) ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico 0 P.memTop ∧
      PhaseRel P.w P.bankBase P.bankSize c_R0 c' ∧
      ∀ rg : Fin (linkRegs R.r (r_A + 2)),
        rg ∉ [regStage, regSrcB, regOutLen, regOutPtr, regCur, regTmp1, regTmp2, regTmp3] →
        c'.data.regs rg = c.data.regs rg := by
  intro p; have hF := hL.memFacts
  obtain ⟨_, _, _, _, _, _, _, hSeg, _⟩ := linkProg2_segments P R p_A
  obtain ⟨hS0_3, _⟩ := ProgAt.split_append hSeg; obtain ⟨hS0_2, _⟩ := ProgAt.split_append hS0_3
  obtain ⟨hS0_1, _⟩ := ProgAt.split_append hS0_2; obtain ⟨hPB, _⟩ := ProgAt.split_append hS0_1
  obtain ⟨c₁, epb, hpc1, hmem1, hq1, htc1, ht1, _, hFr1⟩ :=
    packBool_exec (W := W) (maxTime := maxTime) hL (P.hHandlerPC₂ R) hPB c hpc hOne (by pm_omega)
  obtain ⟨c₂, efp, hpc2, hq2, ht2, htc2, hRel2, hFr2⟩ :=
    segFinPrep2_exec (W := W) (maxTime := maxTime) hL hbs₂ hLoadR c₁ hpc1
      ((hFr1 _ (by fast_ram_ne) (by fast_ram_ne)).trans hZero) ((hFr1 _ (by fast_ram_ne) (by fast_ram_ne)).trans hOne)
      ((hFr1 _ (by fast_ram_ne) (by fast_ram_ne)).trans hW) ((hFr1 _ (by fast_ram_ne) (by fast_ram_ne)).trans hBank)
      ((hFr1 _ (by fast_ram_ne) (by fast_ram_ne)).trans hBankSz)
      (fun j => by rw [hFr1 (capReg j) (by fast_ram_ne) (by fast_ram_ne)]; exact hCaps j)
      (fun i => by rw [hFr1 (fR i) (by fast_ram_ne) (by fast_ram_ne)]; exact hRegsR i)
      (fun a ha => by rw [hmem1, writeWords_out _ P.bSaveBase _ _ (Or.inl (by pm_omega))]; exact hMemR a ha)
      (hmem1 ▸ unpackWords_packBool_bSave hL hDec)
      (by rw [hmem1, writeWords_out _ P.bSaveBase _ P.x2SaveBase (Or.inr (by simp; pm_omega))]; exact hX2Len)
      ((unpackWords_congr P.w _ _ fun _ _ => by
        rw [hmem1, writeWords_out _ P.bSaveBase _ _ (Or.inr (by simp; pm_omega))]).trans hX2Unp)
      (by pm_omega)
  exact ⟨c₂, epb.trans efp, hpc2, hq2.trans hq1, by pm_omega,
    tc_trans (htc1 ▸ tc_ins (by pm_omega) (tc_ins (by pm_omega) Finset.subset_union_left)) htc2, hRel2,
    fun rg hrg => (hFr2 rg hrg).trans (hFr1 rg (by l2_sub hrg) (by l2_sub hrg))⟩

end GlueExec

end Computational.Proofs.WordRAM.Link.TransducerLink2Exec
