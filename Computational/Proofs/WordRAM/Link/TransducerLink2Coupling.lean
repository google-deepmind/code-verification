/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Link.TransducerLink2Exec -- proof-setup: allow-public-import
import Computational.Specifications.Pqxdh.Security.NativeCodecs
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Link.AutoLinkNativeTactics
meta import Lean

/-!
# Two-Stage `CoupPure` Simulation & Honest `primBaseImpl` Transfer (`TransducerLink2Coupling`)

Untrusted leaf module (`0` `ReductionDsl` imports, `std3` axioms only) completing the end-to-end
2-stage coupling on top of `TransducerLink2Exec`:

1. **`ShortAnsNonemptyAt` & `min q_prim (2 ^ w - 1)` query bound (`§1`):**
   combines `Res2ForAbstract.queryCaps` (`≤ q_prim`) with `RAMStage1ChainHaltsByKind` +
   `PrimStepBudget.hQUnifFits` (`≤ 2 ^ w - 1`) so `(linkProg1, linkProg2)` never hit `abortPC` even
   without `SetupFits32 S`.
2. **Reusable relocated-phase `CoupPure` combinator (`relocPhase_coup_step`, `§2`):**
   wraps `relocProg_step_classify` + `emitDummy` + `withQueryCount` so every relocated phase of
   `R` (`initP`, `handlePreP`, `chDoneP`, `resumeP`, `handlePostP`, `finishP`) transfers remaining
   `regCap0` budget across arbitrary index families `i : I` (such as Stage-2 inputs `x₂`).
3. **Stage-1 & Stage-2 `CoupPure` inductions (`stage1_exec_coup`, `stage2_exec_coup`, `§3`):**
   couples `(linkProg1, linkProg2)` along `restrictAnsAt pqPrimAnsBudget` against
   `(R.eval1Kernel, R.eval2Kernel)` on `clampGameAns n ans₀ (evalOracleRAM ... p_A)`, extracting
   both worst-case `RAMPhaseHaltsStepAt` and honest `primBaseImpl P` game equality.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Link.TransducerLink2Coupling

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
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits GameWireCodec LawfulBitCodec
  RAMCfg RAMData RAMInstr RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram
  RAMSnapshot RAMStep RAMTransducerMid RAMWidthOK RAMWordWindow ShortAns ShortAnsAt
  TwoStageRAMTransducer TwoStageWireSpec WireCodec capDec capImpl capQ decodeOrDefault eqOnAnsAt
  evalOracleRAM evalRAMPhase nativeWire packBits ramCanonQueriesAt ramInstrPreCost ramKindIO
  ramLoad ramRunHaltsAt ramRunPhase ramRunWithin ramStep ramStepWithin ramWireMax restrictAnsAt
  runRAMHandleLoop runRAMStage1Loop specAnsAt stepFuel supportAnsAt unifBridge unpackWords wordsFor
  writeWords)
open _root_.SignalPqxdh (AeadIndCpa AeadIndCpaAdv AuthResponse Bytes CryptoWellFormedPrimitivesδ
  DRKey KemShCr KemShCrAdv KeyIndResponse MessageKeys PrimBaseSpec PrimQuery Primitives
  QueryBudget Setup aeadIndCpaExp authSpec isPrimQuery₀ kemShCrExp keyIndSpec primBaseImpl
  primImpl primQueryBudget primSpec sampleCoins32 sampleKemKeyGen sampleMessageKeys80)
open _root_.SignalPqxdh.Security (authKindCounts authQueryKind keyIndKindCounts keyIndQueryKind)
open _root_.SignalPqxdh.Security.RAM (authGame cpaAdvOf cpaWire instInhabitedPrimSpecRange
  keyIndGame shcrAdvOf shcrWire)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded authWireMin pqxdhAddrBudget pqxdhTimeH
  primAnsBudget ramWireMin)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (aeadEnc_byte_len_le encode_bool_len
  encode_bytes_len encode_option_some_len encode_prod_len primImpl_shortAnsAt)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_authQuery)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded CpaIn₂Honest
  PrimAnsHonest RAMPhaseHaltsAt RAMRed2ForAbstract RAMStage1ChainHaltsByKind
  RAMStage1ChainHonestResp RAMStage1LoopHaltsByKind RAMStage1LoopHonestResp
  RAMStage2DoneHaltsByKind RAMStage2PausedHaltsByKind RAMStage2PausedHonestResp
  RAMStage2PostLoopHaltsByKind RAMStage2PostLoopHonestResp Res2ForAbstract ShcrIn₁Honest
  ShcrIn₂Honest SpqrOutBoundedLinear UnitInHonest authNIO cpaChOK isGameKind isQueryBoundP_min
  isQueryBoundP_mono_pred pqPrimAnsBudget restrictHonest specHonest supportHonest)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt liftPred ramExec
  ramRunPhase_eq_ramExec ramRunWithin_eq_ramExec ramRunWithin_mono)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode IsRelocPreservedReg ModeSpec
  PhaseRel RAMDataFits capReg capReg_ne_fA capReg_ne_other_sys clsPredOne fA fR fR_ne_fA
  isRelocPreservedReg_fA isRelocPreservedReg_sys linkRegs modeNumClasses modeSpec_one
  packBits_length packBits_nil phaseRemComp ramDataFits_empty ramDataFits_ramLoad regALen regAOut regAPtr
  regBank regBankSz regCap0 regCur regOne regOutLen regOutPtr regPaused regRetIdx regSrcB
  regStage regTmp1 regTmp2 regTmp3 regW regZero relocOff relocProg relocProg_step_classify
  sysReg sysReg_ne sysReg_ne_fA sysReg_ne_fR unpackWords_congr unpackWords_length wordsFor_mono
  writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (AdvStepOutcomeAt AllQueriesShortUnderAt
  CoupPure Link2Params advQuerySitesAux adv_step_classify_at allQueriesShortUnderAt_of_answersFitAt
  compileAdvUnit copyMemRange coupPure_simulateQ_of_ansAt embA2 embA2_injective
  embA2_ne_abortLen embA2_ne_abortPtr eqOnAnsAt_pure_left eqOnAnsAt_queryBind_inl_left
  eqOnAnsAt_queryBind_inr_left linkProg1 linkProg1_segments linkProg2 linkProg2_segments
  np_coupPure_iff np_ramRunHaltsAt_iff ramCanonQueriesAt_at_query ramCanonQueriesAt_of_det
  ramCanonQueriesAt_of_rand regAbortLen regAbortPtr)
open Computational.Proofs.WordRAM.Link.TransducerLink2Exec (PrimLink2Layout PrimStepBudget
  SysBankInv advCompOfCfg bootAndPre2_done_exec bootAndPre2_paused_exec bootAndPreInit1_exec
  chDoneExit1_exec clampAdvComp_detStep clampAdvComp_haltSite clampAdvComp_querySite
  clampAdvComp_randStep clampGameAns clampGameAns_advGameBounded clampGameAns_eqOnAnsAt
  clampGameAns_shortAns emitDummy evalOracleRAM_eq_advCompOfCfg finExit2_exec
  fst_map_withQueryCount isQueryBoundP_emitDummy_iff isQueryBoundP_of_withQueryCount
  isQueryBoundP_phaseRemComp_emitDummy mkPrimLink2Layout mkPrimStepBudget primLink2Params
  ramPhaseHaltsAt_to_ramRunHaltsAt ramRunWithin_withQueryCount segFinPrep2_exec
  segHAndFinPrep2_from_h_exec segHPre1_exec segPostInit1_exec segPostPre1_cont_exec
  segPostPre1_pause_exec segPostStage2_exec segQPre_pos_exec stepFuel_le_unif withQueryCount
  withQueryCount_bind)

local notation "simAns" => simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
local notation "evalP" => evalRAMPhase (spec := primSpec)

local macro "tl2c_nmem" : tactic => `(tactic| fast_ram_not_mem [regAbortPtr, regAbortLen, embA2])

private theorem wordsFor_pos {w len : ℕ} (hw : 0 < w) (hPos : 1 ≤ len) : 1 ≤ wordsFor w len := by
  unfold wordsFor; rw [ite_eq_right_iff.2 fun h => by pm_omega]; exact (Nat.le_div_iff_mul_le hw).2 (by pm_omega)

private theorem ptr_add_wordsFor_le_of_Ico {w ptr len B : ℕ} (hw : 0 < w) (hPos : 1 ≤ len)
    (hRange : ∀ x ∈ Finset.Ico ptr (ptr + wordsFor w len), x < B) : ptr + wordsFor w len ≤ B := by
  have := wordsFor_pos hw hPos
  have := hRange (ptr + wordsFor w len - 1) (Finset.mem_Ico.2 ⟨by pm_omega, by pm_omega⟩); pm_omega

private theorem writeWords_congr_at {m₁ m₂ : ℕ → ℕ} {outR a : ℕ} {ws : List ℕ}
    (hm : m₁ a = m₂ a) : writeWords m₁ outR ws a = writeWords m₂ outR ws a := by
  by_cases hIn : outR ≤ a ∧ a < outR + ws.length
  · obtain ⟨idx, hidx, rfl⟩ : ∃ idx < ws.length, a = outR + idx := ⟨a - outR, by pm_omega, by pm_omega⟩
    rw [NativePhaseReloc.writeWords_in _ _ _ idx hidx, NativePhaseReloc.writeWords_in _ _ _ idx hidx]
  · rw [writeWords_out _ _ _ a (by pm_omega), writeWords_out _ _ _ a (by pm_omega), hm]

private theorem cap_inl_query_unwrap {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {α : Type} {n : ℕ} {k : unifSpec.Range n → OracleComp (unifSpec + W) α} {b : ℕ}
    (h : IsQueryBoundP (simulateQ (restrictAnsAt (spec := W) ansW)
        (query (spec := unifSpec + W) (.inl n) >>= k)) (fun q => q.isRight = true) b) (v : unifSpec.Range n) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := W) ansW) (k v)) (fun q => q.isRight = true) b := by
  rw [simulateQ_bind, simulateQ_HasQuery_query] at h; dsimp only [restrictAnsAt] at h
  change IsQueryBoundP (liftM ((unifSpec + specAnsAt W ansW).query (.inl n)) >>= _) _ _ at h
  rw [isQueryBoundP_query_bind_iff] at h
  simp only [Sum.isRight_inl, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and] at h
  exact h v

private theorem queryBind_eq_liftM_bind {ι : Type} {S : OracleSpec ι} {α : Type}
    (i : S.Domain) (k : S.Range i → OracleComp S α) :
    OracleComp.queryBind i k = (liftM (S.query i) >>= k) := rfl

private theorem remUpd_of_querySite {ιG : Type} {G : OracleSpec ιG} {g : GameWireCodec G}
    {rem : Fin 2 → ℕ} {gq : G.Domain} {k_kind : Fin 2} (hkEq : k_kind.val = g.kind gq)
    {k_cont : G.Range gq → OracleComp (unifSpec + G) Bool} {oa : OracleComp (unifSpec + G) Bool}
    (hEq : oa = OracleComp.queryBind (.inr gq : (unifSpec + G).Domain) k_cont)
    (hRem : ∀ k : Fin 2, IsQueryBoundP oa (fun q => isGameKind g k.val q = true) (rem k)) :
    0 < rem k_kind ∧
      ∀ (a : G.Range gq) (k' : Fin 2),
        IsQueryBoundP (k_cont a) (fun q => isGameKind g k'.val q = true)
          (Function.update rem k_kind (rem k_kind - 1) k') := by
  have hkRem := hRem k_kind
  rw [hEq, queryBind_eq_liftM_bind, isQueryBoundP_query_bind_iff] at hkRem
  have hIsK : isGameKind g k_kind.val (.inr gq) = true := by simp [isGameKind, hkEq]
  simp only [hIsK, not_true_eq_false, false_or, ↓reduceIte] at hkRem
  refine ⟨hkRem.1, fun a k' => ?_⟩
  by_cases hkk : k' = k_kind
  · subst hkk; rw [Function.update_self]; exact hkRem.2 a
  · rw [Function.update_of_ne hkk]
    have hk' := hRem k'; rw [hEq, queryBind_eq_liftM_bind, isQueryBoundP_query_bind_iff] at hk'
    have hNotK : isGameKind g k'.val (.inr gq) = false := by
      simp only [isGameKind, decide_eq_false_iff_not]; intro heq; apply hkk; ext; pm_omega
    simp only [hNotK, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and] at hk'
    exact hk' a

private theorem remInl_of_querySite {ιG : Type} {G : OracleSpec ιG} {g : GameWireCodec G}
    {rem : Fin 2 → ℕ} {u : ℕ} {k_oa : unifSpec.Range u → OracleComp (unifSpec + G) Bool}
    {oa : OracleComp (unifSpec + G) Bool}
    (hEq : oa = OracleComp.queryBind (.inl u : (unifSpec + G).Domain) k_oa)
    (hRem : ∀ k : Fin 2, IsQueryBoundP oa (fun q => isGameKind g k.val q = true) (rem k))
    (r : unifSpec.Range u) (k : Fin 2) :
    IsQueryBoundP (k_oa r) (fun q => isGameKind g k.val q = true) (rem k) := by
  have hk := hRem k; rw [hEq, queryBind_eq_liftM_bind, isQueryBoundP_query_bind_iff] at hk
  simpa [isGameKind] using hk.2 r

private theorem tc_sub_step {α : Type} [DecidableEq α] {s₁ s₂ b : Finset α}
    (h₁ : s₂ ⊆ s₁ ∪ b) (h₂ : s₁ ⊆ b) : s₂ ⊆ b := fun _ hx => (Finset.mem_union.1 (h₁ hx)).elim (fun h => h₂ h) id

private theorem tc_sub_union {α : Type} [DecidableEq α] {s₁ s₂ s₃ b : Finset α}
    (h₁ : s₂ ⊆ s₁ ∪ b) (h₂ : s₃ ⊆ s₂ ∪ b) : s₃ ⊆ s₁ ∪ b := fun _ hx =>
  (Finset.mem_union.1 (h₂ hx)).elim (fun h => h₁ h) (Finset.mem_union_right _)

private theorem fin2_le_max (f : Fin 2 → ℕ) (k : Fin 2) : f k ≤ max (f 0) (f 1) := by fin_cases k <;> simp

private theorem rem_update_le {rem counts : Fin 2 → ℕ} (hLe : ∀ k : Fin 2, rem k ≤ counts k)
    (k₀ k' : Fin 2) : Function.update rem k₀ (rem k₀ - 1) k' ≤ counts k' := by
  by_cases h : k' = k₀
  · subst h; simp only [Function.update_self]; have := hLe k'; pm_omega
  · rw [Function.update_of_ne h]; exact hLe k'

private theorem params_geom (P : Link2Params) :
    P.bankBase ≤ P.memTop ∧ P.bankBase + P.bankSize ≤ P.memTop ∧ P.saveWords ≤ P.memTop ∧
    P.bankBase ≤ P.x2SaveBase ∧ P.ioOutBase ≤ P.x2SaveBase ∧
    P.qSaveBase + P.saveWords ≤ P.x2SaveBase ∧ P.ioOutBase ≤ P.bSaveBase ∧ P.ioOutBase ≤ P.qSaveBase := by
  dsimp [Link2Params.memTop, Link2Params.abortOutBase, Link2Params.saveBase, Link2Params.x2SaveBase,
    Link2Params.bSaveBase, Link2Params.qSaveBase, Link2Params.ioOutBase]; pm_omega

private theorem aPtr_lt_of_halt {w ptr len bankBase : ℕ} {mem : ℕ → ℕ} {outBits : List Bool}
    {b : Bool} {rem_b : List Bool} (hw : 0 < w)
    (hUnp : unpackWords w mem ptr len = outBits)
    (hDec : BitCodec.decode (α := Bool) outBits = some (b, rem_b))
    (hRange : ∀ x ∈ Finset.Ico ptr (ptr + wordsFor w len), x < bankBase) : ptr < bankBase := by
  have hLenPos : 1 ≤ outBits.length := by cases outBits <;> simp [BitCodec.decode] at hDec ⊢
  have hUL := unpackWords_length hw mem ptr len; rw [hUnp] at hUL
  have := wordsFor_pos hw (show 1 ≤ len by pm_omega)
  exact hRange ptr (Finset.mem_Ico.2 ⟨le_rfl, by pm_omega⟩)

private theorem pot_step_le (c₀ c₁ : ℕ) (rem : Fin 2 → ℕ) (k : Fin 2)
    (hPos : 0 < rem k) (v : ℕ) (hv : v ≤ if k.val = 0 then c₀ else c₁) :
    v + (Function.update rem k (rem k - 1) 0 * c₀ + Function.update rem k (rem k - 1) 1 * c₁) ≤
      rem 0 * c₀ + rem 1 * c₁ := by
  fin_cases k <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Function.update_self, one_ne_zero, ↓reduceIte] at hPos hv ⊢;
     rw [Function.update_of_ne (by decide)];
     have hMul : ∀ r c, 0 < r → (r - 1) * c + c = r * c := fun r c hr => by
       conv_rhs => rw [← Nat.sub_add_cancel hr, Nat.add_mul, Nat.one_mul];
     first | (have := hMul _ c₀ hPos; pm_omega) | (have := hMul _ c₁ hPos; pm_omega))

/-! ## 1. `ShortAnsNonemptyAt` on `pqPrimAnsBudget` and `min q_prim (2 ^ w - 1)` query bounds -/

theorem pqPrim_shortAnsAt_iff (q : PrimQuery) (a : primSpec.Range q) :
    NativePhaseReloc.ShortAnsAt primSpec pqPrimAnsBudget q a ↔ (BitCodec.encode a).length ≤ pqPrimAnsBudget q := by
  unfold NativePhaseReloc.ShortAnsAt
  change (BitCodec.encode q ++ BitCodec.encode a).length ≤ (BitCodec.encode q).length + pqPrimAnsBudget q ↔ _
  rw [List.length_append]; pm_omega

/-- Canonical dummy `PrimQuery` used by `emitDummy`. -/
@[expose] def dummyPrimQuery : PrimQuery := .isCanonical []

/-- Canonical short answer for `dummyPrimQuery` (`1` bit `≤ 2 ^ 17`). -/
@[expose] def dummyPrimAns : (specAnsAt primSpec pqPrimAnsBudget).Range dummyPrimQuery :=
  ⟨false, (pqPrim_shortAnsAt_iff dummyPrimQuery false).2 (by decide)⟩

/-- Every `PrimQuery` has at least one answer fitting within `pqPrimAnsBudget`. -/
theorem shortAnsNonemptyAt_pqPrim :
    NativePhaseReloc.ShortAnsNonemptyAt primSpec pqPrimAnsBudget := fun q => by
  cases q <;> refine ⟨default, (pqPrim_shortAnsAt_iff _ default).2 ?_⟩ <;>
    (dsimp only [pqPrimAnsBudget, default, instInhabitedPrimSpecRange, BitCodec.encode, SignalPqxdh.NativeCodecs.enc];
     first | decide | (simp only [MainSecurity.instBitCodecList.encodeList, List.length_cons, List.length_nil]; pm_omega))

theorem isQueryBoundP_mono_bound {ι : Type} {T : OracleSpec ι} {α : Type}
    (X : OracleComp T α) {p : ι → Prop} [DecidablePred p] :
    ∀ {b₁ b₂ : ℕ}, b₁ ≤ b₂ → IsQueryBoundP X p b₁ → IsQueryBoundP X p b₂ := by
  induction X using OracleComp.inductionOn with
  | pure _ => intro _ _ _ _; simp
  | query_bind i mx ih =>
      intro b₁ b₂ hle h; obtain ⟨h0, hCont⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 h
      rw [isQueryBoundP_query_bind_iff]; exact ⟨h0.imp id fun _ => by pm_omega, fun u => ih u (by split_ifs <;> pm_omega) (hCont u)⟩

theorem isQueryBoundP_of_bind_left {ι : Type} {T : OracleSpec ι} {α β : Type}
    (M : OracleComp T α) (N : α → OracleComp T β) (p : ι → Prop) [DecidablePred p] :
    ∀ {b : ℕ}, IsQueryBoundP (M >>= N) p b → IsQueryBoundP M p b := by
  induction M using OracleComp.inductionOn with
  | pure _ => intro _ _; simp
  | query_bind i mx ih =>
      intro b h; rw [bind_assoc, isQueryBoundP_query_bind_iff] at h
      rw [isQueryBoundP_query_bind_iff]; exact ⟨h.1, fun u => ih u (h.2 u)⟩

private theorem isQueryBoundP_bind_add {ι : Type} {S : OracleSpec ι} {α β : Type}
    (M : OracleComp (unifSpec + S) α) (N : α → OracleComp (unifSpec + S) β) :
    ∀ {a b : ℕ},
      IsQueryBoundP M (fun t => t.isRight = true) a →
      (∀ x ∈ support M, IsQueryBoundP (N x) (fun t => t.isRight = true) b) →
      IsQueryBoundP (M >>= N) (fun t => t.isRight = true) (a + b) := by
  induction M using OracleComp.inductionOn with
  | pure x => intro a b _ hN; simpa using isQueryBoundP_mono_bound (N x) (Nat.le_add_left b a) (hN x (by simp))
  | query_bind i mx ih =>
      intro a b hM hN; rw [bind_assoc, isQueryBoundP_query_bind_iff]; rw [isQueryBoundP_query_bind_iff] at hM
      rcases i with u | q
      · simp only [Sum.isRight_inl, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and] at hM ⊢
        exact fun r => ih r (hM r) (fun x hx => hN x (by rw [mem_support_bind_iff]; exact ⟨r, by simp, hx⟩))
      · simp only [Sum.isRight_inr, not_true_eq_false, false_or, ↓reduceIte] at hM ⊢
        refine ⟨by pm_omega, fun v => ?_⟩
        rw [show a + b - 1 = a - 1 + b by pm_omega]
        exact ih v (hM.2 v) (fun x hx => hN x (by rw [mem_support_bind_iff]; exact ⟨v, by simp, hx⟩))

private theorem isQueryBoundP_bind_pure {ι : Type} {T : OracleSpec ι} {α β : Type}
    (X : OracleComp T α) (f : α → β) (p : ι → Prop) [DecidablePred p] (b : ℕ)
    (h : IsQueryBoundP X p b) : IsQueryBoundP (X >>= fun x => pure (f x)) p b := by
  rw [show (X >>= fun x => pure (f x)) = f <$> X from by rw [map_eq_bind_pure_comp]; rfl, isQueryBoundP_map_iff]; exact h

/-- `ramRunHaltsAt` bounds `.inr` queries of `simulateQ (restrictAnsAt ansW) (ramRunWithin ...)` by `Q - c.queries`. -/
private theorem ramRunWithin_isQueryBoundP_of_halts {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r : ℕ} {w maxT Q S : ℕ} {ansW : W.Domain → ℕ} {p : RAMProgram r}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop} :
    ∀ (fuel : ℕ) (c : RAMCfg r),
      NativePhaseReloc.ramRunHaltsAt W w p maxT Q S ansW memOK post fuel c →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := W) ansW)
          (ramRunWithin (spec := W) w RAMMacros.none p maxT fuel c))
        (fun t => t.isRight = true) (Q - c.queries)
  | 0, _, h => False.elim h
  | fuel + 1, c, ⟨_, hcq, _, _, hPreOK, hStep⟩ => by
      unfold ramRunWithin ramStepWithin
      rcases hp : p[c.pc]? with _ | instr; · simp
      dsimp only; split_ifs with hpre; swap; · simp
      rw [bind_assoc, simulateQ_bind]
      have hContOf : ∀ (c' : RAMCfg r), c'.time ≤ maxT →
          RAMStep.next c' ∈ support (simulateQ (restrictAnsAt (spec := W) ansW) (MainSecurity.ramStep (spec := W) w RAMMacros.none p c)) →
          IsQueryBoundP (simulateQ (restrictAnsAt (spec := W) ansW) (ramRunWithin (spec := W) w RAMMacros.none p maxT fuel c'))
            (fun t => t.isRight = true) (Q - c'.queries) := fun c' hT hs =>
        ramRunWithin_isQueryBoundP_of_halts fuel c' (hStep (.next c') (by
          unfold NativePhaseReloc.supportAnsAt ramStepWithin
          simp only [hp, hpre, ↓reduceIte, simulateQ_bind, mem_support_bind_iff]; exact ⟨.next c', hs, by simp [hT]⟩))
      cases instr with
      | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _ | halt _ _ | «macro» _ _ _ _ _ =>
          have hZeroQ : IsQueryBoundP (simulateQ (restrictAnsAt (spec := W) ansW) (MainSecurity.ramStep (spec := W) w RAMMacros.none p c))
              (fun t => t.isRight = true) 0 := by unfold MainSecurity.ramStep; rw [hp]; first | (dsimp only [RAMMacros.none]; split_ifs <;> simp) | simp
          simpa only [Nat.zero_add] using isQueryBoundP_bind_add _ _ hZeroQ fun s hs => by
            cases s with
            | fault => simp
            | halt _ _ => dsimp only; split_ifs <;> simp
            | next c' =>
                dsimp only; split_ifs with hT; swap; · simp
                simp only [pure_bind]
                have hcqEq : c'.queries = c.queries := by
                  unfold MainSecurity.ramStep at hs; rw [hp] at hs
                  first | (dsimp only [RAMMacros.none] at hs; split_ifs at hs <;> (simp at hs; try (subst hs; rfl))) | (simp at hs; subst hs; rfl)
                rw [← hcqEq]; exact hContOf c' hT hs
      | rand d src =>
          unfold MainSecurity.ramStep; rw [hp]; simp only [bind_assoc, simulateQ_bind, simulateQ_HasQuery_query]; dsimp only [restrictAnsAt]
          change IsQueryBoundP (liftM ((unifSpec + specAnsAt W ansW).query (.inl (c.data.regs src))) >>= _) _ _
          rw [isQueryBoundP_query_bind_iff]
          simp only [Sum.isRight_inl, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and]
          intro v; split_ifs with hFV; swap; · simp
          change IsQueryBoundP (simulateQ (restrictAnsAt ansW) (if c.time + 1 ≤ maxT then pure _ else pure RAMStep.fault) >>= _) _ _
          split_ifs with hTO; swap; · simp
          rw [simulateQ_pure, pure_bind]
          exact hContOf _ hTO (by unfold MainSecurity.ramStep; simp only [hp, simulateQ_bind, simulateQ_HasQuery_query, mem_support_bind_iff]; exact ⟨v, by simp [restrictAnsAt], by simp [hFV]⟩)
      | query ptr len outR outLen =>
          have hqLt : c.queries + 1 ≤ Q := by unfold NativeRelocCap.ramQueryPreOK at hPreOK; rw [hp] at hPreOK; exact hPreOK.1
          unfold MainSecurity.ramStep; rw [hp]; dsimp only; split_ifs with hFQ; swap; · simp
          rcases hDec : BitCodec.decode (α := W.Domain) (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with _ | ⟨wq, _⟩; · simp
          simp only [bind_assoc, simulateQ_bind, simulateQ_HasQuery_query]; dsimp only [restrictAnsAt]; rw [bind_map_left]
          change IsQueryBoundP (liftM ((unifSpec + specAnsAt W ansW).query (.inr wq)) >>= _) _ _
          rw [isQueryBoundP_query_bind_iff]; simp only [Sum.isRight_inr, not_true_eq_false, false_or, ↓reduceIte]
          refine ⟨by pm_omega, fun u => ?_⟩; split_ifs with hFO; swap; · simp
          let bits := BitCodec.encode (⟨wq, u.1⟩ : Σ q', W.Range q')
          let c_q : RAMCfg r := ⟨c.pc + 1, ⟨Function.update c.data.regs outLen bits.length, writeWords c.data.mem (c.data.regs outR) (packBits w bits)⟩,
            c.time + 1 + wordsFor w (c.data.regs len) + (packBits w bits).length, c.queries + 1,
            c.touched ∪ Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor w (c.data.regs len)) ∪ Finset.Ico (c.data.regs outR) (c.data.regs outR + (packBits w bits).length)⟩
          change IsQueryBoundP (simulateQ (restrictAnsAt ansW) (if c_q.time ≤ maxT then pure (RAMStep.next c_q) else pure RAMStep.fault) >>= _) _ _
          split_ifs with hTO; swap; · simp
          rw [simulateQ_pure, pure_bind, show Q - c.queries - 1 = Q - c_q.queries from by dsimp [c_q]; pm_omega]
          exact hContOf c_q hTO (by
            unfold MainSecurity.ramStep; simp only [hp, hFQ, hDec, ↓reduceIte, simulateQ_bind, simulateQ_HasQuery_query, mem_support_bind_iff]
            exact ⟨u.1, by dsimp [restrictAnsAt]; rw [support_map]; exact ⟨⟨u.1, u.2⟩, by simp, rfl⟩, by simp [hFO, c_q, bits]⟩)

private theorem evalRAMPhase_isQueryBoundP_of_halts
    {r w T Q S bankSize : ℕ} {p : RAMProgram r}
    {post : List Bool → RAMSnapshot r → Prop} {snap : RAMSnapshot r} {bs : List Bool}
    (hw : 0 < w)
    (hHalts : RAMPhaseHaltsAt primSpec w RAMMacros.none p T Q S pqPrimAnsBudget post snap bs)
    (hAddr : ∀ out snap', post out snap' → ∀ a ∈ snap'.touched, a < bankSize) :
    IsQueryBoundP (simAns (evalP w RAMMacros.none p T snap bs)) (fun t => t.isRight = true) Q := by
  obtain ⟨c₀, hLoad, _, hc0q, hRun⟩ :=
    ramPhaseHaltsAt_to_ramRunHaltsAt primSpec hw shortAnsNonemptyAt_pqPrim hHalts hAddr
  unfold evalRAMPhase ramRunPhase; rw [hLoad]; dsimp only; rw [simulateQ_bind]
  have hBindEq :
      (simAns (ramRunWithin (spec := primSpec) w RAMMacros.none p T T c₀) >>= fun x =>
        simAns (match x with
          | some (out, c) => pure (out, (⟨c.data, c.touched⟩ : RAMSnapshot r))
          | none => pure ([], RAMSnapshot.empty r))) =
      (simAns (ramRunWithin (spec := primSpec) w RAMMacros.none p T T c₀) >>= fun x =>
        pure (match x with
          | some (out, c) => (out, (⟨c.data, c.touched⟩ : RAMSnapshot r))
          | none => ([], RAMSnapshot.empty r))) :=
    bind_congr fun x => by cases x <;> simp
  exact hBindEq ▸ isQueryBoundP_bind_pure _ _ _ _
    (by simpa [hc0q] using ramRunWithin_isQueryBoundP_of_halts T c₀ hRun)

private theorem evalRAMPhase_supportAnsAt_post
    {r w T Q S : ℕ} {p : RAMProgram r}
    {post : List Bool → RAMSnapshot r → Prop} {snap : RAMSnapshot r} {bs : List Bool}
    (hHalts : RAMPhaseHaltsAt primSpec w RAMMacros.none p T Q S pqPrimAnsBudget post snap bs) :
    ∀ x ∈ support (simAns (evalP w RAMMacros.none p T snap bs)), post x.1 x.2 := by
  intro x hx; unfold evalRAMPhase at hx; rw [simulateQ_bind, mem_support_bind_iff] at hx
  obtain ⟨o, ho, hxo⟩ := hx; obtain ⟨out, c, rfl, _, _, _, hPost⟩ := hHalts o ho
  simp at hxo; subst hxo; exact hPost

section QBGen

variable {ιG ιT : Type} {G : OracleSpec ιG} {T : OracleSpec ιT}
  [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
  {In₁ Ch In₂ Out : Type}
  {wire : TwoStageWireSpec G primSpec primSpec T In₁ Ch In₂ Unit Bool Out}
  {R : TwoStageRAMTransducer} {w n nIO S_R bankSize qFuel₂ qCD qRes qFin : ℕ}
  {qPreK qPostK : Fin 2 → ℕ} {chOK : Ch → Prop}

private abbrev postRun (wire : TwoStageWireSpec G primSpec primSpec T In₁ Ch In₂ Unit Bool Out)
    (R : TwoStageRAMTransducer) (w : ℕ) (x₂ : In₂) (oa : OracleComp (unifSpec + G) Bool)
    (fuel : ℕ) (snap : RAMSnapshot R.r) : OracleComp (unifSpec + primSpec) Out :=
  runRAMHandleLoop (W_chal := primSpec) w RAMMacros.none R.handlePostP
    (stepFuel w R.tPost R.tPostK wire.game) wire.game wire.cAOut oa fuel snap >>= fun bs =>
    evalP w RAMMacros.none R.finishP R.tFin bs.2
      (wire.cAOut.encode bs.1 ++ wire.cIn₂.encode x₂) >>= fun p => pure (wire.cOut.decodeOut p.1)

omit [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)] in
private theorem postRun_base_qb (hw : 0 < w) (hS : S_R < bankSize) (x₂ : In₂) {b : Bool}
    {snap : RAMSnapshot R.r}
    (hFin : RAMPhaseHaltsAt primSpec w RAMMacros.none R.finishP R.tFin qFin S_R pqPrimAnsBudget
      (fun out snap' => (∀ a ∈ snap'.touched, a < S_R) ∧ ∃ y rem, wire.cOut.decode out = some (y, rem))
      snap (wire.cAOut.encode b ++ wire.cIn₂.encode x₂)) :
    IsQueryBoundP (simAns (evalP w RAMMacros.none R.finishP R.tFin snap
        (wire.cAOut.encode b ++ wire.cIn₂.encode x₂) >>= fun p => pure (wire.cOut.decodeOut p.1)))
      (fun t => t.isRight = true) qFin := by
  rw [simulateQ_bind]; simp only [simulateQ_pure]
  exact isQueryBoundP_bind_pure _ _ _ _
    (evalRAMPhase_isQueryBoundP_of_halts hw hFin fun _ _ hp a ha => lt_trans (hp.1 a ha) hS)

private theorem stage2PostLoop_isQueryBoundP_gen
    (hw : 0 < w) (hS : S_R < bankSize)
    (hEncQ : wire.game.encQ = BitCodec.encode) (hKindLt : ∀ t : G.Domain, wire.game.kind t < 2)
    (hcAOut : ∀ b : Bool, (wire.cAOut.encode b).length ≤ n) (x₂ : In₂)
    (B2 : ℕ → (Fin 2 → ℕ) → ℕ) (hBase2 : ∀ fuel rem, qFin ≤ B2 fuel rem)
    (hStep2 : ∀ fuel rem k, 0 < rem k →
      qPostK k + B2 fuel (Function.update rem k (rem k - 1)) ≤ B2 (fuel + 1) rem) :
    ∀ (fuel : ℕ) (oa : OracleComp (unifSpec + G) Bool) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R.r),
      (∀ k : Fin 2, IsQueryBoundP oa (fun q => isGameKind wire.game k.val q = true) (rem k)) →
      AllGameQueriesFit n oa →
      RAMStage2PostLoopHaltsByKind wire R w RAMMacros.none 2 qPostK qFin n S_R
        pqPrimAnsBudget x₂ fuel rem snap →
      IsQueryBoundP (simAns (postRun wire R w x₂ oa fuel snap))
        (fun t => t.isRight = true) (B2 fuel rem)
  | fuel, .pure b, rem, snap, _, _, hLoop =>
      isQueryBoundP_mono_bound _ (hBase2 fuel rem) (postRun_base_qb hw hS x₂
        (match fuel, hLoop with | 0, h => h b (hcAOut b) | _ + 1, h => h.1 b (hcAOut b)))
  | fuel, .queryBind (.inl u) k_oa, rem, snap, hRem, hFit, hLoop => by
      change IsQueryBoundP (simAns ((liftM ((unifSpec + primSpec).query (.inl u)) >>= _) >>= _)) _ _
      rw [bind_assoc, simulateQ_bind, simulateQ_spec_query]; dsimp only [restrictAnsAt]
      change IsQueryBoundP (liftM ((unifSpec + specAnsAt primSpec pqPrimAnsBudget).query (.inl u)) >>= _) _ _
      rw [isQueryBoundP_query_bind_iff]
      simp only [Sum.isRight_inl, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and]
      exact fun r => stage2PostLoop_isQueryBoundP_gen hw hS hEncQ hKindLt hcAOut x₂ B2 hBase2
        hStep2 fuel (k_oa r) rem snap (remInl_of_querySite rfl hRem r) (hFit r) hLoop
  | 0, .queryBind (.inr _) _, rem, snap, _, _, hLoop =>
      isQueryBoundP_mono_bound _ (hBase2 0 rem) (postRun_base_qb hw hS x₂ (hLoop _ (hcAOut _)))
  | fuel + 1, .queryBind (.inr t) k_oa, rem, snap, hRem, hFit, hLoop => by
      let k : Fin 2 := ⟨wire.game.kind t, hKindLt t⟩
      obtain ⟨hkPos, hRemUpd⟩ := remUpd_of_querySite (g := wire.game) (k_kind := k) rfl rfl hRem
      have hStep := hLoop.2 t k rfl hkPos (by rw [hEncQ]; exact hFit.1)
      change IsQueryBoundP (simAns ((evalP w RAMMacros.none R.handlePostP
        (stepFuel w R.tPost R.tPostK wire.game t) snap (wire.game.encQ t) >>= _) >>= _)) _ _
      rw [bind_assoc, simulateQ_bind]
      exact isQueryBoundP_mono_bound _ (hStep2 fuel rem k hkPos)
        (isQueryBoundP_bind_add _ _
          (evalRAMPhase_isQueryBoundP_of_halts hw hStep fun _ _ hp a ha => lt_trans (hp.1 a ha) hS)
          fun p hp => stage2PostLoop_isQueryBoundP_gen hw hS hEncQ hKindLt hcAOut x₂ B2 hBase2
            hStep2 fuel (k_oa (wire.game.decR t p.1)) (Function.update rem k (rem k - 1)) p.2
            (hRemUpd _) (hFit.2 _) (evalRAMPhase_supportAnsAt_post hStep p hp).2.2)

omit [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)] in
private theorem stage1_cd_qb (hw : 0 < w) (hS : S_R < bankSize) {x₂ : In₂}
    (hx₂ : (wire.cIn₂.encode x₂).length ≤ nIO) {b : Bool} {snap : RAMSnapshot R.r}
    (hCD : RAMPhaseHaltsAt primSpec w RAMMacros.none R.chDoneP R.tCD qCD S_R pqPrimAnsBudget
      (fun chBits snap' => (∀ a ∈ snap'.touched, a < S_R) ∧
        (∃ ch rem', wire.cCh.decode chBits = some (ch, rem') ∧ chOK ch) ∧
        RAMStage2DoneHaltsByKind wire R w RAMMacros.none qFin nIO S_R pqPrimAnsBudget b snap')
      snap (wire.cAOut.encode b)) :
    IsQueryBoundP (simAns
        ((evalP w RAMMacros.none R.chDoneP R.tCD snap (wire.cAOut.encode b) >>= fun p =>
          pure (wire.cCh.decodeOut p.1, RAMTransducerMid.done b p.2)) >>= fun cm =>
          R.eval2Kernel w RAMMacros.none wire cm.2 x₂ qFuel₂))
      (fun t => t.isRight = true) (qCD + qFin) := by
  rw [bind_assoc, simulateQ_bind]
  refine isQueryBoundP_bind_add _ _
    (evalRAMPhase_isQueryBoundP_of_halts hw hCD fun _ _ hp a ha => lt_trans (hp.1 a ha) hS)
    fun p hp => ?_
  simp only [pure_bind, TwoStageRAMTransducer.eval2Kernel]
  exact postRun_base_qb hw hS x₂ ((evalRAMPhase_supportAnsAt_post hCD p hp).2.2 x₂ hx₂)

private theorem stage1Loop_eval2_isQueryBoundP_gen
    (hw : 0 < w) (hS : S_R < bankSize)
    (hEncQ : wire.game.encQ = BitCodec.encode) (hKindLt : ∀ t : G.Domain, wire.game.kind t < 2)
    (hcAOut : ∀ b : Bool, (wire.cAOut.encode b).length ≤ n)
    {x₂ : In₂} (hx₂ : (wire.cIn₂.encode x₂).length ≤ nIO)
    (B1 B2 : ℕ → (Fin 2 → ℕ) → ℕ)
    (hBase1 : ∀ fuel rem, qCD + qFin ≤ B1 fuel rem)
    (hStep1 : ∀ fuel rem k, 0 < rem k →
      qPreK k + B1 fuel (Function.update rem k (rem k - 1)) ≤ B1 (fuel + 1) rem)
    (hPause1 : ∀ fuel rem k, 0 < rem k →
      qPreK k + (qRes + B2 qFuel₂ (Function.update rem k (rem k - 1))) ≤ B1 (fuel + 1) rem)
    (hBase2 : ∀ fuel rem, qFin ≤ B2 fuel rem)
    (hStep2 : ∀ fuel rem k, 0 < rem k →
      qPostK k + B2 fuel (Function.update rem k (rem k - 1)) ≤ B2 (fuel + 1) rem) :
    ∀ (fuel : ℕ) (oa : OracleComp (unifSpec + G) Bool) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R.r),
      (∀ k : Fin 2, IsQueryBoundP oa (fun q => isGameKind wire.game k.val q = true) (rem k)) →
      AllGameQueriesFit n oa →
      RAMStage1LoopHaltsByKind wire R w RAMMacros.none 2 qFuel₂ qCD qRes qFin qPreK qPostK
        n nIO S_R pqPrimAnsBudget pqPrimAnsBudget chOK fuel rem snap →
      IsQueryBoundP (simAns
          (runRAMStage1Loop (W_chal₁ := primSpec) w RAMMacros.none R.handlePreP
            (stepFuel w R.tPre R.tPreK wire.game) R.chDoneP R.tCD wire.game wire.cCh wire.cAOut
            oa fuel snap >>= fun cm => R.eval2Kernel w RAMMacros.none wire cm.2 x₂ qFuel₂))
        (fun t => t.isRight = true) (B1 fuel rem)
  | fuel, .pure b, rem, snap, _, _, hLoop =>
      isQueryBoundP_mono_bound _ (hBase1 fuel rem) (stage1_cd_qb hw hS hx₂
        (match fuel, hLoop with | 0, h => h b (hcAOut b) | _ + 1, h => h.1 b (hcAOut b)))
  | fuel, .queryBind (.inl u) k_oa, rem, snap, hRem, hFit, hLoop => by
      change IsQueryBoundP (simAns ((liftM ((unifSpec + primSpec).query (.inl u)) >>= _) >>= _)) _ _
      rw [bind_assoc, simulateQ_bind, simulateQ_spec_query]; dsimp only [restrictAnsAt]
      change IsQueryBoundP (liftM ((unifSpec + specAnsAt primSpec pqPrimAnsBudget).query (.inl u)) >>= _) _ _
      rw [isQueryBoundP_query_bind_iff]
      simp only [Sum.isRight_inl, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and]
      exact fun r => stage1Loop_eval2_isQueryBoundP_gen hw hS hEncQ hKindLt hcAOut hx₂ B1 B2
        hBase1 hStep1 hPause1 hBase2 hStep2 fuel (k_oa r) rem snap
        (remInl_of_querySite rfl hRem r) (hFit r) hLoop
  | 0, .queryBind (.inr _) _, rem, snap, _, _, hLoop =>
      isQueryBoundP_mono_bound _ (hBase1 0 rem) (stage1_cd_qb hw hS hx₂ (hLoop _ (hcAOut _)))
  | fuel + 1, .queryBind (.inr t) k_oa, rem, snap, hRem, hFit, hLoop => by
      let k : Fin 2 := ⟨wire.game.kind t, hKindLt t⟩
      obtain ⟨hkPos, hRemUpd⟩ := remUpd_of_querySite (g := wire.game) (k_kind := k) rfl rfl hRem
      have hPre := hLoop.2 t k rfl hkPos (by rw [hEncQ]; exact hFit.1)
      change IsQueryBoundP (simAns ((evalP w RAMMacros.none R.handlePreP
        (stepFuel w R.tPre R.tPreK wire.game t) snap (wire.game.encQ t) >>= fun p =>
          match p.1 with
          | true :: chBits => pure (wire.cCh.decodeOut chBits, .paused t p.2 k_oa)
          | false :: respBits => runRAMStage1Loop w RAMMacros.none R.handlePreP
              (stepFuel w R.tPre R.tPreK wire.game) R.chDoneP R.tCD wire.game wire.cCh
              wire.cAOut (k_oa (wire.game.decR t respBits)) fuel p.2
          | [] => runRAMStage1Loop w RAMMacros.none R.handlePreP
              (stepFuel w R.tPre R.tPreK wire.game) R.chDoneP R.tCD wire.game wire.cCh
              wire.cAOut (k_oa (wire.game.decR t [])) fuel p.2) >>= _)) _ _
      rw [bind_assoc, simulateQ_bind]
      let rem' := Function.update rem k (rem k - 1)
      have hContLe : qPreK k + max (B1 fuel rem') (qRes + B2 qFuel₂ rem') ≤ B1 (fuel + 1) rem := by
        have := hStep1 fuel rem k hkPos; have := hPause1 fuel rem k hkPos; dsimp only [rem']; pm_omega
      refine isQueryBoundP_mono_bound _ hContLe (isQueryBoundP_bind_add _ _
        (evalRAMPhase_isQueryBoundP_of_halts hw hPre fun _ _ hp a ha => lt_trans (hp.1 a ha) hS) fun p hp => ?_)
      have hp' := evalRAMPhase_supportAnsAt_post hPre p hp
      rcases hOut : p.1 with _ | ⟨hd, tl⟩
      · rw [hOut] at hp'; exact False.elim hp'.2
      · cases hd
        · rw [hOut] at hp'; dsimp only
          exact isQueryBoundP_mono_bound _ (Nat.le_max_left _ _)
            (stage1Loop_eval2_isQueryBoundP_gen hw hS hEncQ hKindLt hcAOut hx₂ B1 B2 hBase1 hStep1
              hPause1 hBase2 hStep2 fuel (k_oa (wire.game.decR t tl)) rem' p.2 (hRemUpd _) (hFit.2 _) hp'.2.2)
        · rw [hOut] at hp'; simp only [pure_bind, TwoStageRAMTransducer.eval2Kernel]; rw [simulateQ_bind]
          have hRes := hp'.2.2 x₂ hx₂
          exact isQueryBoundP_mono_bound _ (Nat.le_max_right _ _) (isQueryBoundP_bind_add _ _
            (evalRAMPhase_isQueryBoundP_of_halts hw hRes fun _ _ hr a ha => lt_trans (hr.1 a ha) hS)
            fun pr hpr => stage2PostLoop_isQueryBoundP_gen hw hS hEncQ hKindLt hcAOut x₂ B2 hBase2
              hStep2 qFuel₂ (k_oa (wire.game.decR t pr.1)) rem' pr.2 (hRemUpd _) (hFit.2 _)
              (evalRAMPhase_supportAnsAt_post hRes pr hpr).2.2)

end QBGen

/-- **Unconditional `min q_prim (2 ^ w - 1)` query bound (`eval12_isQueryBoundP_min`):**
combines `Res2ForAbstract.queryCaps` (`≤ q_prim`) with `RAMStage1ChainHaltsByKind` +
`PrimStepBudget.hQMinFits` (`min Q_unif Q_split ≤ 2 ^ w - 1`) without requiring `SetupFits32 S`. -/
theorem eval12_isQueryBoundP_min
    {ιG ιT : Type} {G : OracleSpec ιG} {T : OracleSpec ιT}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    {In₁ Ch In₂ Out : Type}
    {wire : TwoStageWireSpec G primSpec primSpec T In₁ Ch In₂ Unit Bool Out}
    {R : TwoStageRAMTransducer}
    {w n nIO T_A T_H bankSize qFuel q_prim S_R : ℕ}
    {counts : Fin 2 → ℕ}
    {qInit qCD qRes qFin : ℕ} {qPreK qPostK : Fin 2 → ℕ} {chOK : Ch → Prop}
    (hw : 0 < w)
    (hSB : PrimStepBudget wire.game R w n nIO T_A T_H bankSize qFuel counts
      qInit qCD qRes qFin qPreK qPostK S_R)
    (hEncQ : wire.game.encQ = BitCodec.encode)
    (hKindLt : ∀ t : G.Domain, wire.game.kind t < 2)
    (hcAOut : ∀ b : Bool, (wire.cAOut.encode b).length ≤ n)
    (hChain : RAMStage1ChainHaltsByKind wire R w RAMMacros.none 2 qFuel qFuel counts
      qInit qCD qRes qFin qPreK qPostK n nIO S_R pqPrimAnsBudget pqPrimAnsBudget chOK)
    {oa : OracleComp (unifSpec + G) Bool}
    (hB : AdvGameBounded wire.game qFuel counts n oa)
    {x₁ : In₁} {x₂ : In₂}
    (hx₁ : (wire.cIn₁.encode x₁).length ≤ nIO)
    (hx₂ : (wire.cIn₂.encode x₂).length ≤ nIO)
    (hQCap : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget) do
        let (_, mid) ← R.eval1Kernel w RAMMacros.none wire (fun _ => oa) x₁ qFuel
        R.eval2Kernel w RAMMacros.none wire mid x₂ qFuel)
      (fun q => q.isRight = true) q_prim) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget) do
        let (_, mid) ← R.eval1Kernel w RAMMacros.none wire (fun _ => oa) x₁ qFuel
        R.eval2Kernel w RAMMacros.none wire mid x₂ qFuel)
      (fun q => q.isRight = true) (min q_prim (2 ^ w - 1)) := by
  have hInit := hChain x₁ hx₁
  have hInitQ := evalRAMPhase_isQueryBoundP_of_halts hw hInit (fun _ _ hp a ha => lt_trans (hp.1 a ha) hSB.hSpaceLtBank)
  have hInitPost := evalRAMPhase_supportAnsAt_post hInit
  have hUnif : IsQueryBoundP (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget) do
        let (_, mid) ← R.eval1Kernel w RAMMacros.none wire (fun _ => oa) x₁ qFuel; R.eval2Kernel w RAMMacros.none wire mid x₂ qFuel)
      (fun q => q.isRight = true)
      (qInit + qFuel * max (qPreK 0) (qPreK 1) + qCD + qRes + qFuel * max (qPostK 0) (qPostK 1) + qFin) := by
    unfold TwoStageRAMTransducer.eval1Kernel; rw [bind_assoc, simulateQ_bind]
    exact isQueryBoundP_mono_bound _ (by pm_omega) (isQueryBoundP_bind_add _ _ hInitQ fun p₀ hp₀ =>
      stage1Loop_eval2_isQueryBoundP_gen hw hSB.hSpaceLtBank hEncQ hKindLt hcAOut hx₂
        (fun fuel _ => fuel * max (qPreK 0) (qPreK 1) + qCD + qRes + qFuel * max (qPostK 0) (qPostK 1) + qFin)
        (fun fuel _ => fuel * max (qPostK 0) (qPostK 1) + qFin)
        (fun _ _ => by pm_omega)
        (fun _ _ k _ => by have := fin2_le_max qPreK k; rw [Nat.succ_mul]; pm_omega)
        (fun _ _ k _ => by have := fin2_le_max qPreK k; rw [Nat.succ_mul]; pm_omega)
        (fun _ _ => by pm_omega)
        (fun _ _ k _ => by have := fin2_le_max qPostK k; rw [Nat.succ_mul]; pm_omega)
        qFuel oa counts p₀.2 hB.2.1 hB.2.2 (hInitPost p₀ hp₀).2.2)
  have hSplit : IsQueryBoundP (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget) do
        let (_, mid) ← R.eval1Kernel w RAMMacros.none wire (fun _ => oa) x₁ qFuel; R.eval2Kernel w RAMMacros.none wire mid x₂ qFuel)
      (fun q => q.isRight = true)
      (qInit + counts 0 * max (qPreK 0) (qPostK 0) + counts 1 * max (qPreK 1) (qPostK 1) + qCD + qRes + qFin) := by
    unfold TwoStageRAMTransducer.eval1Kernel; rw [bind_assoc, simulateQ_bind]
    exact isQueryBoundP_mono_bound _ (by pm_omega) (isQueryBoundP_bind_add _ _ hInitQ fun p₀ hp₀ =>
      stage1Loop_eval2_isQueryBoundP_gen hw hSB.hSpaceLtBank hEncQ hKindLt hcAOut hx₂
        (fun _ rem => rem 0 * max (qPreK 0) (qPostK 0) + rem 1 * max (qPreK 1) (qPostK 1) + qCD + qRes + qFin)
        (fun _ rem => rem 0 * qPostK 0 + rem 1 * qPostK 1 + qFin)
        (fun _ _ => by pm_omega)
        (fun _ rem k hk => by
          have := pot_step_le (max (qPreK 0) (qPostK 0)) (max (qPreK 1) (qPostK 1)) rem k hk (qPreK k) (by fin_cases k <;> exact Nat.le_max_left _ _)
          pm_omega)
        (fun _ rem k hk => by
          have h1 := pot_step_le (max (qPreK 0) (qPostK 0)) (max (qPreK 1) (qPostK 1)) rem k hk (qPreK k) (by fin_cases k <;> exact Nat.le_max_left _ _)
          have h2 := Nat.mul_le_mul_left (Function.update rem k (rem k - 1) 0) (Nat.le_max_right (qPreK 0) (qPostK 0))
          have h3 := Nat.mul_le_mul_left (Function.update rem k (rem k - 1) 1) (Nat.le_max_right (qPreK 1) (qPostK 1))
          pm_omega)
        (fun _ _ => by pm_omega)
        (fun _ rem k hk => by
          have := pot_step_le (qPostK 0) (qPostK 1) rem k hk (qPostK k) (by fin_cases k <;> exact le_rfl)
          pm_omega)
        qFuel oa counts p₀.2 hB.2.1 hB.2.2 (hInitPost p₀ hp₀).2.2)
  exact isQueryBoundP_min _ hQCap (isQueryBoundP_mono_bound _ hSB.hQMinFits (isQueryBoundP_min _ hUnif hSplit))

/-! ## 2. Reusable relocated-phase `CoupPure` combinator (`relocPhase_coup_step`) -/

private theorem np_restrictAnsAt_eq {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] (ansBudget : spec.Domain → ℕ) :
    NativePhaseReloc.restrictAnsAt (spec := spec) ansBudget = restrictAnsAt (spec := spec) ansBudget := by
  funext t; cases t <;> rfl

/-- Bundled exit conditions passed from `relocProg_exec_coup_mem` to its continuation. -/
private structure RelocExitCond {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A : ℕ} (w bankBase bankSize maxTime_R Q_R exitPC : ℕ)
    (ansBudget : spec.Domain → ℕ) (mode : CapMode) (clsPred : Fin 4 → spec.Domain → Bool)
    (p_R : RAMProgram r_R) (post_R : List Bool → RAMSnapshot r_R → Prop) {γ : Type}
    (W_exit : List Bool → RAMCfg r_R → OracleComp (unifSpec + NativePhaseReloc.specAnsAt spec ansBudget) γ)
    (c_R : RAMCfg r_R) (c_L : RAMCfg (linkRegs r_R r_A))
    (out_R : List Bool) (c_R_end : RAMCfg r_R) (c_exit : RAMCfg (linkRegs r_R r_A)) : Prop where
  mem_supp : some (out_R, c_R_end) ∈ support (simulateQ (NativePhaseReloc.restrictAnsAt (spec := spec) ansBudget) (ramExec (spec := spec) w p_R maxTime_R c_R))
  pc_eq : c_exit.pc = exitPC
  tR_le : c_R.time ≤ c_R_end.time
  qR_le : c_R.queries ≤ c_R_end.queries
  tR_end : c_R_end.time ≤ maxTime_R
  qR_end : c_R_end.queries ≤ Q_R
  post : post_R out_R ⟨c_R_end.data, c_R_end.touched⟩
  fits : RAMDataFits w c_R_end.data
  rel : PhaseRel w bankBase bankSize c_R_end c_exit
  out_eq : unpackWords w c_exit.data.mem (c_exit.data.regs regOutPtr) (c_exit.data.regs regOutLen) = out_R
  out_lo : bankBase ≤ c_exit.data.regs regOutPtr
  out_hi : c_exit.data.regs regOutPtr + wordsFor w (c_exit.data.regs regOutLen) ≤ bankBase + bankSize
  time_le : c_exit.time + 2 * wordsFor w (c_exit.data.regs regOutLen) ≤
    c_L.time + 2 * (c_R_end.time - c_R.time) + 16 * (c_R_end.queries - c_R.queries) + 3
  queries_eq : c_exit.queries = c_L.queries + (c_R_end.queries - c_R.queries)
  tc_sub : c_exit.touched ⊆ c_L.touched ∪ Finset.Ico bankBase (bankBase + bankSize)
  mem_out : ∀ addr, addr < bankBase ∨ bankBase + bankSize ≤ addr → c_exit.data.mem addr = c_L.data.mem addr
  pres : ∀ rg, IsRelocPreservedReg mode rg → c_exit.data.regs rg = c_L.data.regs rg
  cap : ∀ j : Fin 4, j.val < modeNumClasses mode → IsQueryBoundP (W_exit out_R c_R_end) (fun t => liftPred (clsPred j) t = true) (c_exit.data.regs (capReg j))
  qcap_sum : mode = .one ∧ clsPred = clsPredOne → c_exit.queries + c_exit.data.regs (capReg 0) = c_L.queries + c_L.data.regs (capReg 0)

private theorem relocProg_exec_coup_mem {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A : ℕ} {w n_q bankBase bankSize maxTime_R Q_R S_R maxTime_L : ℕ}
    {ansBudget : spec.Domain → ℕ} {mode : CapMode} {clsPred : Fin 4 → spec.Domain → Bool}
    {p_R : RAMProgram r_R} {p_L : RAMProgram (linkRegs r_R r_A)} {basePC exitPC abortPC : ℕ}
    {post_R : List Bool → RAMSnapshot r_R → Prop}
    {β γ : Type} {Rel : Option (List Bool × RAMCfg (linkRegs r_R r_A)) → β → Prop}
    {F_R : Option (List Bool × RAMCfg r_R) → OracleComp (unifSpec + NativePhaseReloc.specAnsAt spec ansBudget) β}
    (W_exit : List Bool → RAMCfg r_R → OracleComp (unifSpec + NativePhaseReloc.specAnsAt spec ansBudget) γ)
    (hw : 2 ≤ w) (hBankPos : 1 ≤ bankSize) (hBankFit : bankBase + bankSize < 2 ^ w)
    (hMode : ModeSpec mode spec w clsPred)
    (hProg : ProgAt p_L basePC (relocProg w n_q mode p_R basePC exitPC abortPC))
    (hQLen : ∀ {c_R' : RAMCfg r_R} {ptr len o ol : Fin r_R},
      RAMDataFits w c_R'.data → p_R[c_R'.pc]? = some (.query ptr len o ol) →
      (∀ x ∈ Finset.Ico (c_R'.data.regs ptr) (c_R'.data.regs ptr + wordsFor w (c_R'.data.regs len)), x < bankSize) →
      (∃ q rem, BitCodec.decode (α := spec.Domain) (unpackWords w c_R'.data.mem (c_R'.data.regs ptr) (c_R'.data.regs len)) = some (q, rem)) →
      c_R'.data.regs len ≤ min n_q (2 ^ w - 1)) :
    ∀ {fuel : ℕ} {c_R : RAMCfg r_R} {c_L : RAMCfg (linkRegs r_R r_A)},
      NativePhaseReloc.ramRunHaltsAt spec w p_R maxTime_R Q_R S_R ansBudget (fun s => ∀ a ∈ s, a < bankSize) post_R fuel c_R →
      RAMDataFits w c_R.data → PhaseRel w bankBase bankSize c_R c_L →
      c_L.pc = basePC + relocOff mode p_R c_R.pc →
      c_L.time + 2 * (maxTime_R - c_R.time) + 16 * (Q_R - c_R.queries) + 3 ≤ maxTime_L →
      (∀ j : Fin 4, j.val < modeNumClasses mode →
        IsQueryBoundP (phaseRemComp w p_R maxTime_R ansBudget W_exit c_R) (fun t => liftPred (clsPred j) t = true) (c_L.data.regs (capReg j))) →
      (∀ out_R c_R_end c_exit,
        RelocExitCond w bankBase bankSize maxTime_R Q_R exitPC ansBudget mode clsPred p_R post_R W_exit c_R c_L out_R c_R_end c_exit →
        NativePhaseReloc.CoupPure Rel
          (simulateQ (NativePhaseReloc.restrictAnsAt (spec := spec) ansBudget) (ramExec (spec := spec) w p_L maxTime_L c_exit))
          (F_R (some (out_R, c_R_end)))) →
      NativePhaseReloc.CoupPure Rel
        (simulateQ (NativePhaseReloc.restrictAnsAt (spec := spec) ansBudget) (ramExec (spec := spec) w p_L maxTime_L c_L))
        (simulateQ (NativePhaseReloc.restrictAnsAt (spec := spec) ansBudget) (ramExec (spec := spec) w p_R maxTime_R c_R) >>= F_R)
  | 0, _, _, hH, _, _, _, _, _, _ => False.elim hH
  | fuel + 1, c_R, c_L, hH, hFits, hRel, hpc, hTime, hCap, hExit => by
      have hqR_le : c_R.queries ≤ Q_R := hH.2.1
      have liftExit : ∀ {c_R' : RAMCfg r_R} {c_L' : RAMCfg (linkRegs r_R r_A)},
          (∀ out_R c_R_end,
            some (out_R, c_R_end) ∈ support (simulateQ (NativePhaseReloc.restrictAnsAt (spec := spec) ansBudget) (ramExec (spec := spec) w p_R maxTime_R c_R')) →
            some (out_R, c_R_end) ∈ support (simulateQ (NativePhaseReloc.restrictAnsAt (spec := spec) ansBudget) (ramExec (spec := spec) w p_R maxTime_R c_R))) →
          c_R.time ≤ c_R'.time → c_R.queries ≤ c_R'.queries →
          c_L'.time ≤ c_L.time + 2 * (c_R'.time - c_R.time) + 16 * (c_R'.queries - c_R.queries) →
          c_L'.queries = c_L.queries + (c_R'.queries - c_R.queries) →
          c_L'.touched ⊆ c_L.touched ∪ Finset.Ico bankBase (bankBase + bankSize) →
          (∀ a, a < bankBase ∨ bankBase + bankSize ≤ a → c_L'.data.mem a = c_L.data.mem a) →
          (∀ rg, IsRelocPreservedReg mode rg → c_L'.data.regs rg = c_L.data.regs rg) →
          (mode = .one ∧ clsPred = clsPredOne → c_L'.queries + c_L'.data.regs (capReg 0) = c_L.queries + c_L.data.regs (capReg 0)) →
          ∀ out_R c_R_end c_ex,
            RelocExitCond w bankBase bankSize maxTime_R Q_R exitPC ansBudget mode clsPred p_R post_R W_exit c_R' c_L' out_R c_R_end c_ex →
            NativePhaseReloc.CoupPure Rel
              (simulateQ (NativePhaseReloc.restrictAnsAt (spec := spec) ansBudget) (ramExec (spec := spec) w p_L maxTime_L c_ex))
              (F_R (some (out_R, c_R_end))) :=
        fun hSupp ht1 hq1 htL1 hqL1 hTc1 hM1 hPr1 hCap1 out_R c_R_end c_ex hE =>
          hExit out_R c_R_end c_ex
            { mem_supp := hSupp _ _ hE.mem_supp, pc_eq := hE.pc_eq,
              tR_le := le_trans ht1 hE.tR_le, qR_le := le_trans hq1 hE.qR_le,
              tR_end := hE.tR_end, qR_end := hE.qR_end, post := hE.post, fits := hE.fits, rel := hE.rel,
              out_eq := hE.out_eq, out_lo := hE.out_lo, out_hi := hE.out_hi,
              time_le := by have := hE.tR_le; have := hE.qR_le; have := hE.time_le; pm_omega,
              queries_eq := by have := hE.qR_le; have := hE.queries_eq; pm_omega,
              tc_sub := tc_sub_union hTc1 hE.tc_sub,
              mem_out := fun a ha => (hE.mem_out a ha).trans (hM1 a ha),
              pres := fun rg hP => (hE.pres rg hP).trans (hPr1 rg hP),
              cap := hE.cap, qcap_sum := fun hm => by have := hCap1 hm; have := hE.qcap_sum hm; pm_omega }
      rcases relocProg_step_classify hw hBankPos hBankFit hMode hProg hH hFits hRel hpc hTime with
        ⟨c_R', c_L', hH', hFits', hExecR, hExecL, hRel', hpc', hTStep, ⟨htLt, htLe⟩, ⟨hqR', hqL'⟩, hTc, hMOut, hPr, hCapEq⟩ |
        ⟨s, nextR, nextL, hSimR, hSimL, hBr⟩ |
        ⟨out_R, c_R_end, c_exit, hExecR, hExecL, ⟨htEnd, hqEnd, _, _, hPost⟩, hFitsEnd, hRelEnd, hpcEx, hOutEq,
          ⟨hOB1, hOB2⟩, ⟨hTEx, htLtEx⟩, ⟨hqREx, hqLEx⟩, hTcEx, hMOutEx, hPrEx, hCapEx⟩ |
        ⟨ptr, len, outR, outLen, q, rem, nextR, c_ab, hpR, hRangeIn, hDec, hSimR, hViol, _, _, _, _, _, _, _, _, _⟩ |
        ⟨q, nextR, nextL, hSimR, hSimL, _, hBr⟩
      · rw [hExecL, hExecR]
        refine relocProg_exec_coup_mem W_exit hw hBankPos hBankFit hMode hProg hQLen hH' hFits' hRel' hpc' (by pm_omega)
          (fun j hj => by rw [hCapEq j hj]; unfold phaseRemComp; rw [← hExecR]; exact hCap j hj)
          (liftExit (fun _ _ hM => by rwa [hExecR]) (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega) hTc hMOut hPr
            (fun hm => by rw [hqL', hCapEq 0 (by rw [hm.1]; simp [modeNumClasses])]))
      · rw [hSimL, hSimR, bind_assoc]
        refine NativePhaseReloc.CoupPure.bind_query (Sum.inl (c_R.data.regs s) : (unifSpec + NativePhaseReloc.specAnsAt spec ansBudget).Domain) fun v => ?_
        obtain ⟨hH', hFits', hRel', hpc', hTStep, ⟨htLt, htLe⟩, ⟨hqR', hqL'⟩, hTc, hMOut, hPr, hCapEq⟩ := hBr v
        refine relocProg_exec_coup_mem W_exit hw hBankPos hBankFit hMode hProg hQLen hH' hFits' hRel' hpc' (by pm_omega)
          (fun j hj => by
            have hCj := hCap j hj; unfold phaseRemComp at hCj; rw [hSimR, bind_assoc] at hCj
            have hSubV := ((isQueryBoundP_query_bind_iff _ _ _ _).1 hCj).2 v
            simp only [liftPred, Bool.false_eq_true, ↓reduceIte] at hSubV; rwa [hCapEq j hj])
          (liftExit (fun _ _ hM => by rw [hSimR, mem_support_bind_iff]; exact ⟨v, by simp, hM⟩) (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega) hTc hMOut hPr
            (fun hm => by rw [hqL', hCapEq 0 (by rw [hm.1]; simp [modeNumClasses])]))
      · rw [hExecL, hExecR, simulateQ_pure, pure_bind]
        exact hExit out_R c_R_end c_exit
          { mem_supp := by rw [hExecR]; simp, pc_eq := hpcEx, tR_le := by pm_omega, qR_le := by pm_omega,
            tR_end := htEnd, qR_end := hqEnd, post := hPost, fits := hFitsEnd, rel := hRelEnd,
            out_eq := hOutEq, out_lo := hOB1, out_hi := hOB2, time_le := by pm_omega, queries_eq := by pm_omega,
            tc_sub := hTcEx, mem_out := hMOutEx, pres := hPrEx,
            cap := fun j hj => by
              have hCj := hCap j hj; unfold phaseRemComp at hCj
              rw [hExecR, simulateQ_pure, pure_bind, isQueryBoundP_map_iff] at hCj; rwa [hCapEx j hj],
            qcap_sum := fun hm => by have := hCapEx 0 (by rw [hm.1]; simp [modeNumClasses]); pm_omega }
      · exact False.elim (hViol ⟨hQLen hFits hpR hRangeIn ⟨q, rem, hDec⟩, fun j hj hPj => by
          have hCj := hCap j hj; unfold phaseRemComp at hCj; rw [hSimR, bind_assoc] at hCj
          exact ((isQueryBoundP_query_bind_iff _ _ _ _).1 hCj).1.elim (fun hNot => absurd hPj (by simpa [liftPred] using hNot)) id⟩)
      · rw [hSimL, hSimR, bind_assoc]
        refine NativePhaseReloc.CoupPure.bind_query (Sum.inr q : (unifSpec + NativePhaseReloc.specAnsAt spec ansBudget).Domain) fun ans => ?_
        obtain ⟨hH', hFits', hRel', hpc', hTStep, ⟨htLt, htLe⟩, ⟨hqR', hqL'⟩, hTc, hMOut, hPr, hCapUpd⟩ := hBr ans
        have hqLe' : (nextR ans).queries ≤ Q_R := by cases fuel with | zero => exact False.elim hH' | succ _ => exact hH'.2.1
        refine relocProg_exec_coup_mem W_exit hw hBankPos hBankFit hMode hProg hQLen hH' hFits' hRel' hpc' (by pm_omega)
          (fun j hj => by
            have hCj := hCap j hj; unfold phaseRemComp at hCj; rw [hSimR, bind_assoc] at hCj
            have hSubA := ((isQueryBoundP_query_bind_iff _ _ _ _).1 hCj).2 ans
            rwa [show (if liftPred (clsPred j) (.inr q) = true then c_L.data.regs (capReg j) - 1 else c_L.data.regs (capReg j)) =
              (nextL ans).data.regs (capReg j) from by rw [hCapUpd j hj]; rfl] at hSubA)
          (liftExit (fun _ _ hM => by rw [hSimR, mem_support_bind_iff]; exact ⟨ans, by simp, hM⟩) (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega) hTc hMOut hPr
            (fun hm => by
              have hj0 : (0 : Fin 4).val < modeNumClasses mode := by rw [hm.1]; simp [modeNumClasses]
              have hc0 := hCapUpd 0 hj0; have hCj0 := hCap 0 hj0; unfold phaseRemComp at hCj0; rw [hSimR, bind_assoc] at hCj0
              have hP0 : clsPred 0 q = true := by rw [hm.2]; rfl
              have hGt0 : 0 < c_L.data.regs (capReg 0) :=
                ((isQueryBoundP_query_bind_iff _ _ _ _).1 hCj0).1.elim (fun hNot => absurd hP0 (by simpa [liftPred] using hNot)) id
              simp only [hP0, ↓reduceIte] at hc0; pm_omega))

private theorem evalRAMPhase_withQueryCount_halt
    {r : ℕ} {w T : ℕ} {p : RAMProgram r} {snap : RAMSnapshot r} {bs : List Bool}
    {c_R0 c_R_end : RAMCfg r} {out_R : List Bool}
    (hLoad : ramLoad w snap bs = some c_R0) (hc0q : c_R0.queries = 0)
    (hMem : some (out_R, c_R_end) ∈ support (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget) (ramExec (spec := primSpec) w p T c_R0))) :
    ((out_R, (⟨c_R_end.data, c_R_end.touched⟩ : RAMSnapshot r)), c_R_end.queries) ∈ support
      (withQueryCount (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget) (evalRAMPhase (spec := primSpec) w RAMMacros.none p T snap bs))) := by
  have hMemW : some (out_R, c_R_end) ∈ support (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
      (ramRunWithin (spec := primSpec) w RAMMacros.none p T T c_R0)) := by rwa [ramRunWithin_eq_ramExec w p T T c_R0 (by pm_omega)]
  have hImg : some (out_R, c_R_end) ∈ Prod.fst '' support (withQueryCount (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
      (ramRunWithin (spec := primSpec) w RAMMacros.none p T T c_R0))) := by rw [← support_map, fst_map_withQueryCount]; exact hMemW
  obtain ⟨⟨_, k⟩, hWC, hFst⟩ := hImg; dsimp only at hFst; subst hFst
  obtain rfl : k = c_R_end.queries := by have := ramRunWithin_withQueryCount T c_R0 out_R c_R_end k hWC; pm_omega
  unfold evalRAMPhase ramRunPhase; rw [hLoad]; dsimp only; rw [simulateQ_bind, withQueryCount_bind]
  simp only [support_bind, Set.mem_iUnion, support_map, Set.mem_image]
  exact ⟨(some (out_R, c_R_end), c_R_end.queries), hWC, ((out_R, ⟨c_R_end.data, c_R_end.touched⟩), 0), by change _ ∈ support (pure _); simp, by simp⟩

/-- **Reusable relocated-phase coupling step (`relocPhase_coup_step`):**
steps `ramExec` on `p_L` across `relocProg P.w (2 ^ P.w - 1) .one p_R basePC exitPC abortPC`
against `evalRAMPhase P.w RAMMacros.none p_R T_R snap_R bs_R >>= Cont_R`, while transporting any
indexed family `K i` (`i : I`) of remaining `IsQueryBoundP` obligations from `c_L.data.regs regCap0`
to `c_exit.data.regs regCap0`. -/
theorem relocPhase_coup_step
    {P : Link2Params} {R : TwoStageRAMTransducer} {r_A : ℕ} {p_A : RAMProgram r_A}
    {p_L : RAMProgram (linkRegs R.r (r_A + 2))}
    {p_R : RAMProgram R.r} {basePC exitPC abortPC maxTime_L T_R Q_R S_R : ℕ}
    {post : List Bool → RAMSnapshot R.r → Prop}
    {snap_R : RAMSnapshot R.r} {bs_R : List Bool}
    {c_R0 : RAMCfg R.r} {c_L : RAMCfg (linkRegs R.r (r_A + 2))}
    {β : Type} {Rel : Option (List Bool × RAMCfg (linkRegs R.r (r_A + 2))) → β → Prop}
    {Cont_R : List Bool × RAMSnapshot R.r → OracleComp (unifSpec + primSpec) β}
    {I : Type} (i₀ : I) {γ : Type}
    {K : I → List Bool × RAMSnapshot R.r → OracleComp (unifSpec + primSpec) γ}
    (hL : PrimLink2Layout P p_A)
    (hProg : ProgAt p_L basePC (relocProg P.w (2 ^ P.w - 1) .one p_R basePC exitPC abortPC))
    (hFitsSnap : RAMDataFits P.w snap_R.data)
    (hLoadR : ramLoad P.w snap_R bs_R = some c_R0)
    (hc0t : c_R0.time = 0) (hc0q : c_R0.queries = 0)
    (hRunR : NativePhaseReloc.ramRunHaltsAt primSpec P.w p_R T_R Q_R S_R pqPrimAnsBudget
      (fun s => ∀ a ∈ s, a < P.bankSize)
      (fun out snap' => post out snap' ∧ 1 + wordsFor P.w out.length ≤ T_R) T_R c_R0)
    (hRel : PhaseRel P.w P.bankBase P.bankSize c_R0 c_L)
    (hpcL : c_L.pc = basePC)
    (hTimeL : c_L.time + 2 * T_R + 16 * Q_R + 3 ≤ maxTime_L)
    (hCapAll : ∀ i : I,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
          (evalRAMPhase (spec := primSpec) P.w RAMMacros.none p_R T_R snap_R bs_R >>= K i))
        (fun t => t.isRight = true) (c_L.data.regs regCap0))
    (hExit : ∀ (out_R : List Bool) (snap_R' : RAMSnapshot R.r)
        (t_phase q_phase : ℕ) (c_exit : RAMCfg (linkRegs R.r (r_A + 2))),
      c_exit.pc = exitPC →
      t_phase ≤ T_R →
      q_phase ≤ Q_R →
      post out_R snap_R' →
      1 + wordsFor P.w out_R.length ≤ T_R →
      RAMDataFits P.w snap_R'.data →
      (∀ u : Fin R.r, c_exit.data.regs (fR u) = snap_R'.data.regs u) →
      (∀ a < P.bankSize, c_exit.data.mem (P.bankBase + a) = snap_R'.data.mem a) →
      c_exit.data.regs regZero = 0 →
      c_exit.data.regs regOne = 1 →
      c_exit.data.regs regBank = P.bankBase →
      c_exit.data.regs regBankSz = P.bankSize →
      (∀ j : Fin 4, Fits P.w (c_exit.data.regs (capReg j))) →
      (∀ q < wordsFor P.w (c_exit.data.regs regOutLen),
        c_exit.data.mem (c_exit.data.regs regOutPtr + q) < 2 ^ P.w) →
      unpackWords P.w c_exit.data.mem (c_exit.data.regs regOutPtr)
        (c_exit.data.regs regOutLen) = out_R →
      P.bankBase ≤ c_exit.data.regs regOutPtr ∧
        c_exit.data.regs regOutPtr + wordsFor P.w (c_exit.data.regs regOutLen) ≤ P.ioOutBase →
      c_exit.time + 2 * wordsFor P.w (c_exit.data.regs regOutLen) ≤
        c_L.time + 2 * t_phase + 16 * q_phase + 3 →
      c_exit.queries = c_L.queries + q_phase →
      c_exit.queries + c_exit.data.regs regCap0 = c_L.queries + c_L.data.regs regCap0 →
      c_exit.touched ⊆ c_L.touched ∪ Finset.Ico 0 P.memTop →
      (∀ addr, (addr < P.bankBase ∨ P.ioOutBase ≤ addr) →
        c_exit.data.mem addr = c_L.data.mem addr) →
      (∀ rg, IsRelocPreservedReg .one rg → c_exit.data.regs rg = c_L.data.regs rg) →
      (∀ i : I,
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget) (K i (out_R, snap_R')))
          (fun t => t.isRight = true) (c_exit.data.regs regCap0)) →
      CoupPure Rel
        (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
          (ramExec (spec := primSpec) P.w p_L maxTime_L c_exit))
        (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
          (Cont_R (out_R, snap_R')))) :
    CoupPure Rel
      (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
        (ramExec (spec := primSpec) P.w p_L maxTime_L c_L))
      (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
        (evalRAMPhase (spec := primSpec) P.w RAMMacros.none p_R T_R snap_R bs_R >>= Cont_R)) := by
  have hw2 : 2 ≤ P.w := by have := hL.hw64; pm_omega
  have hBankPos : 1 ≤ P.bankSize := by
    rw [hL.hBankSzEq]; exact le_trans (by decide : 1 ≤ 2 ^ 60) (Nat.pow_le_pow_right (by decide) (by have := hL.hw64; pm_omega))
  have hBankFit : P.bankBase + P.bankSize < 2 ^ P.w := by
    rw [hL.hBankBaseEq, hL.hBankSzEq]; have := hL.hFourBanksLt; have := Nat.two_pow_pos (P.w - 4); pm_omega
  have hc0pc : c_R0.pc = 0 := by unfold ramLoad at hLoadR; dsimp only at hLoadR; split_ifs at hLoadR; cases hLoadR; rfl
  let E_exec := simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget) (ramExec (spec := primSpec) P.w p_R T_R c_R0)
  have hEvalEq : simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
      (evalRAMPhase (spec := primSpec) P.w RAMMacros.none p_R T_R snap_R bs_R >>= Cont_R) =
      (E_exec >>= fun o => simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
        (Cont_R (match o with | some (out, c') => (out, ⟨c'.data, c'.touched⟩) | none => ([], RAMSnapshot.empty R.r)))) := by
    unfold evalRAMPhase; rw [ramRunPhase_eq_ramExec, hLoadR]; dsimp only; rw [bind_assoc, simulateQ_bind]
    exact bind_congr fun o => by cases o <;> simp
  rw [hEvalEq]
  have hCapPhase : IsQueryBoundP E_exec (fun t => t.isRight = true) (c_L.data.regs regCap0) := by
    have h0 := hCapAll i₀; rw [simulateQ_bind] at h0; have hL0 := isQueryBoundP_of_bind_left _ _ _ h0
    unfold evalRAMPhase at hL0; rw [ramRunPhase_eq_ramExec, hLoadR] at hL0; dsimp only at hL0; rw [simulateQ_bind] at hL0
    exact isQueryBoundP_of_bind_left _ _ _ hL0
  let W_exit : List Bool → RAMCfg R.r → OracleComp (unifSpec + specAnsAt primSpec pqPrimAnsBudget) Unit :=
    fun _ c_R_end => emitDummy pqPrimAnsBudget dummyPrimQuery (c_L.data.regs regCap0 - (c_R_end.queries - c_R0.queries))
  have hNP := np_restrictAnsAt_eq (spec := primSpec) pqPrimAnsBudget
  rw [← np_coupPure_iff]; dsimp only [E_exec]; rw [← hNP]
  refine relocProg_exec_coup_mem W_exit hw2 hBankPos hBankFit (modeSpec_one primSpec (by pm_omega)) hProg
    (fun {c_R'} {ptr len outR outLen} hF _ _ _ => by have := hF.1 len; unfold Fits at this; pm_omega)
    hRunR (ramDataFits_ramLoad hFitsSnap hLoadR) hRel (by simp [hc0pc, relocOff, hpcL])
    (by rw [hc0t, hc0q]; simpa using hTimeL)
    (fun j hj => by
      simp [modeNumClasses] at hj; subst hj
      simpa [W_exit, show capReg (r_R := R.r) (r_A := r_A + 2) 0 = regCap0 from rfl] using
        isQueryBoundP_phaseRemComp_emitDummy dummyPrimQuery dummyPrimAns c_R0 (c_L.data.regs regCap0) hCapPhase)
    (fun out_R c_R_end c_exit hE => ?_)
  rw [hNP, np_coupPure_iff]
  have hWC := evalRAMPhase_withQueryCount_halt hLoadR hc0q (hNP ▸ hE.mem_supp)
  have hCapRem : c_L.data.regs regCap0 - c_R_end.queries ≤ c_exit.data.regs regCap0 := by
    have h0 := hE.cap 0 (by simp [modeNumClasses]); dsimp only [W_exit] at h0; rw [hc0q, Nat.sub_zero] at h0
    exact (isQueryBoundP_emitDummy_iff dummyPrimAns _ _).1 h0
  refine hExit out_R ⟨c_R_end.data, c_R_end.touched⟩ c_R_end.time c_R_end.queries c_exit
    hE.pc_eq hE.tR_end hE.qR_end hE.post.1 hE.post.2 hE.fits hE.rel.regs_eq hE.rel.mem_eq
    hE.rel.zero_ok hE.rel.one_ok hE.rel.bank_ok hE.rel.banksz_ok hE.rel.caps_fit
    (fun q hq => by
      have hOff : c_exit.data.regs regOutPtr - P.bankBase + q < P.bankSize := by have := hE.out_lo; have := hE.out_hi; pm_omega
      rw [show c_exit.data.regs regOutPtr + q = P.bankBase + (c_exit.data.regs regOutPtr - P.bankBase + q) by have := hE.out_lo; pm_omega, hE.rel.mem_eq _ hOff]
      exact hE.fits.2 _)
    hE.out_eq ⟨hE.out_lo, by dsimp [Link2Params.ioOutBase]; exact hE.out_hi⟩
    (by have := hE.time_le; rw [hc0t, hc0q, Nat.sub_zero, Nat.sub_zero] at this; exact this)
    (by have := hE.queries_eq; rw [hc0q, Nat.sub_zero] at this; exact this)
    (hE.qcap_sum ⟨rfl, rfl⟩)
    (fun x hx => (Finset.mem_union.1 (hE.tc_sub hx)).elim (Finset.mem_union_left _) fun hB => by
      have := Finset.mem_Ico.1 hB; have := (params_geom P).2.1; exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨Nat.zero_le _, by pm_omega⟩))
    (fun addr hA => hE.mem_out addr (by dsimp [Link2Params.ioOutBase] at hA; exact hA)) hE.pres
    (fun i => by have hKi := hCapAll i; rw [simulateQ_bind] at hKi; exact isQueryBoundP_mono_bound _ hCapRem (isQueryBoundP_of_withQueryCount _ _ hWC hKi).2)

/-! ## 3. Stage-1 & Stage-2 `CoupPure` simulation along `pqPrimAnsBudget` -/

/-- Wire-codec properties shared by `shcrWire g` and `cpaWire (authGame S)`. -/
structure TwoStageNativeWire {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    {In₁ Ch In₂ Out : Type} [BitCodec In₁] [BitCodec Ch] [BitCodec In₂] [BitCodec Out]
    (P : Link2Params)
    (wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out)
    (dCh : Ch) (dOut : Out) (dIn₂ : In₂)
    (ans₀ : (t : G.Domain) → G.Range t) : Prop where
  lawfulG : LawfulBitCodec G.Domain
  gq_enc_pos : ∀ t : G.Domain, 1 ≤ (BitCodec.encode t).length
  sigG : ∀ (q : G.Domain) (a : G.Range q),
    BitCodec.encode (⟨q, a⟩ : Σ q', G.Range q') = BitCodec.encode q ++ BitCodec.encode a
  encQ_eq : wire.game.encQ = BitCodec.encode
  kind_lt : ∀ t : G.Domain, wire.game.kind t < 2
  cIn₁_enc : wire.cIn₁.encode = BitCodec.encode
  cCh_dec : wire.cCh.decode = BitCodec.decode
  cCh_decOut : wire.cCh.decodeOut = decodeOrDefault dCh
  cIn₂_enc : wire.cIn₂.encode = BitCodec.encode
  cAOut_eq : wire.cAOut = nativeWire false
  cOut_dec : wire.cOut.decode = BitCodec.decode
  cOut_decOut : wire.cOut.decodeOut = decodeOrDefault dOut
  bridge₁_eq : wire.bridge₁ = unifBridge primSpec
  bridge₂_eq : wire.bridge₂ = unifBridge primSpec
  dIn₂_len : (BitCodec.encode dIn₂).length ≤ P.nIO
  ans₀_enc : ∀ t : G.Domain, P.dAnsBits = BitCodec.encode (ans₀ t)

private theorem TwoStageNativeWire.cAOut_len {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)] [BitCodec (Σ q : G.Domain, G.Range q)]
    {In₁ Ch In₂ Out : Type} [BitCodec In₁] [BitCodec Ch] [BitCodec In₂] [BitCodec Out]
    {P : Link2Params} {r_A : ℕ} {p_A : RAMProgram r_A}
    {wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out}
    {dCh : Ch} {dOut : Out} {dIn₂ : In₂} {ans₀ : (t : G.Domain) → G.Range t}
    (hL : PrimLink2Layout P p_A) (hW : TwoStageNativeWire P wire dCh dOut dIn₂ ans₀) (b : Bool) :
    (wire.cAOut.encode b).length ≤ P.n := by
  rw [hW.cAOut_eq]; change 1 ≤ P.n; have := hL.hnMin; unfold ramWireMin at this; pm_omega

private theorem stepFuel_le_split {ιG : Type} {G : OracleSpec ιG}
    {w tStep n : ℕ} {tStepK : List ℕ} {g : GameWireCodec G} {t : G.Domain} {k : Fin 2}
    (hLen : tStepK.length = 2) (hKind : g.kind t = k.val) (hEnc : (g.encQ t).length ≤ n) :
    stepFuel w tStep tStepK g t ≤ tStepK.getD k.val 0 + ramKindIO w n := by
  unfold stepFuel ramKindIO; cases hL : tStepK with
  | nil => simp [hL] at hLen
  | cons _ _ =>
      dsimp only; rw [← hL, hKind]
      have hGetD : tStepK.getD k.val tStep = tStepK.getD k.val 0 := by
        simp [List.getD, List.getElem?_eq_getElem (show k.val < tStepK.length by rw [hLen]; exact k.isLt)]
      rw [hGetD]
      have := Nat.mul_le_mul_left MainSecurity.runnerIOK (show (g.encQ t).length / w + 1 ≤ n / w + 1 by have := Nat.div_le_div_right (c := w) hEnc; pm_omega)
      exact le_trans (Nat.min_le_right _ _) (by pm_omega)

private def tPot (R : TwoStageRAMTransducer) (w n : ℕ) (rem : Fin 2 → ℕ) : ℕ :=
  rem 0 * (max (R.tPreK.getD 0 0) (R.tPostK.getD 0 0) + ramKindIO w n) +
    rem 1 * (max (R.tPreK.getD 1 0) (R.tPostK.getD 1 0) + ramKindIO w n)

private def qPot (qPreK qPostK : Fin 2 → ℕ) (rem : Fin 2 → ℕ) : ℕ :=
  rem 0 * max (qPreK 0) (qPostK 0) + rem 1 * max (qPreK 1) (qPostK 1)

private theorem ramLoad_some_of_le_nIO {P : Link2Params} {r_A r : ℕ} {p_A : RAMProgram r_A}
    (hL : PrimLink2Layout P p_A) (snap : RAMSnapshot r) {bs : List Bool}
    (hbs : bs.length ≤ P.nIO) (hTc : snap.touched ⊆ Finset.Ico 0 P.memTop) :
    ∃ c₀ : RAMCfg r, ramLoad P.w snap bs = some c₀ ∧ c₀.time = 0 ∧ c₀.queries = 0 ∧ c₀.touched ⊆ Finset.Ico 0 P.memTop := by
  have hwPos : 0 < P.w := by have := hL.hw64; pm_omega
  have hWS : (packBits P.w bs).length ≤ P.nIO := by rw [packBits_length hwPos]; exact le_trans (NativePhaseReloc.wordsFor_le_self P.w bs.length) hbs
  have hBoth : Fits P.w bs.length ∧ Fits P.w ((packBits P.w bs).length + 1) := by have := hL.hNIO1Fits; unfold Fits at this ⊢; pm_omega
  refine ⟨⟨0, ⟨snap.data.regs, writeWords snap.data.mem 0 (bs.length :: packBits P.w bs)⟩, 0, 0,
    snap.touched ∪ Finset.range ((packBits P.w bs).length + 1)⟩,
    by unfold ramLoad; dsimp only; rw [ite_eq_left_iff.2 fun h => absurd hBoth h], rfl, rfl, fun x hx => ?_⟩
  rcases Finset.mem_union.1 hx with hxS | hxR
  · exact hTc hxS
  · have hx' := Finset.mem_range.1 hxR; rw [packBits_length hwPos] at hx'; have := wordsFor_mono P.w hbs
    have := (params_geom P).2.2.1; dsimp [Link2Params.saveWords] at this; exact Finset.mem_Ico.2 ⟨Nat.zero_le _, by pm_omega⟩

private theorem embA2_nodup (r_R r_A : ℕ) :
    List.Nodup ([regAPtr, regALen, regAOut, regRetIdx] : List (Fin (linkRegs r_R (r_A + 2)))) := by
  simp [regAPtr, regALen, regAOut, regRetIdx, sysReg, Fin.ext_iff]

private theorem embA2_disj_stubRegs {r_R r_A : ℕ} (j : Fin r_A) :
    embA2 (r_R := r_R) j ∉ ([regAPtr, regALen, regAOut, regRetIdx] : List (Fin (linkRegs r_R (r_A + 2)))) := by tl2c_nmem

private theorem randStep_mem_eq {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A w T_A : ℕ} {p_A : RAMProgram r_A} {c_A : RAMCfg r_A} {d s : Fin r_A}
    {c_A_next : Fin (c_A.data.regs s + 1) → RAMCfg r_A}
    (hpA : p_A[c_A.pc]? = some (.rand d s)) (htA : c_A.time + 1 ≤ T_A)
    (hSW : ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A =
      ((OracleSpec.query (spec := unifSpec + G) (.inl (c_A.data.regs s)) : OracleComp (unifSpec + G) (Fin (c_A.data.regs s + 1))) >>=
        fun v => pure (.next (c_A_next v))))
    (v : Fin (c_A.data.regs s + 1)) : (c_A_next v).data.mem = c_A.data.mem := by
  have hMem : RAMStep.next (c_A_next v) ∈ support (ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A) := by
    rw [hSW, mem_support_bind_iff]; exact ⟨v, by simp, by simp⟩
  unfold ramStepWithin ramStep at hMem; rw [hpA] at hMem; simp only [ramInstrPreCost, htA, ↓reduceIte] at hMem
  rcases (mem_support_bind_iff _ _ _).1 hMem with ⟨st, hst, hcont⟩
  rcases (mem_support_bind_iff _ _ _).1 hst with ⟨r, _, hr⟩; simp at hr; subst hr
  split_ifs at hcont with hFit
  · simp only [htA, ↓reduceIte, support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hcont; rw [hcont]; rfl
  · simp at hcont

private theorem advQuerySitesAux_length_le {r_A : ℕ} :
    ∀ (pc : ℕ) (xs : List (RAMInstr r_A)), (advQuerySitesAux pc xs).length ≤ xs.length
  | _, [] => le_rfl
  | pc, instr :: rest => by have := advQuerySitesAux_length_le (pc + 1) rest; cases instr <;> (simp only [advQuerySitesAux, List.length_cons]; pm_omega)

/-- Next configuration of `p_A` after game query `gq` receives `ans`. -/
@[expose] def nextAdvCfg {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A : ℕ} (w : ℕ) (c_A : RAMCfg r_A) (ptr len outR outLen : Fin r_A)
    (gq : G.Domain) (ans : G.Range gq) : RAMCfg r_A :=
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

/-- Snapshot relation for `.done b snap_R` exiting Stage 1. -/
structure MidRelDone {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    {In₁ Ch In₂ Out : Type} [BitCodec In₂]
    (P : Link2Params) (R : TwoStageRAMTransducer) (r_A : ℕ)
    (wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out)
    (qFin S_R : ℕ)
    (snap₁ : RAMSnapshot (linkRegs R.r (r_A + 2)))
    (b : Bool) (snap_R : RAMSnapshot R.r) : Prop where
  tc_sub : snap₁.touched ⊆ Finset.Ico 0 P.memTop
  paused_zero : snap₁.data.regs regPaused = 0
  cap0_le : snap₁.data.regs regCap0 ≤ min (P.caps₁ 0) (2 ^ P.w - 1)
  bSave_ok : unpackWords P.w snap₁.data.mem P.bSaveBase 1 = [b]
  fits_R : RAMDataFits P.w snap_R.data
  regs_R : ∀ i : Fin R.r, snap₁.data.regs (fR i) = snap_R.data.regs i
  mem_R : ∀ a < P.bankSize, snap₁.data.mem (P.bankBase + a) = snap_R.data.mem a
  done_halts : RAMStage2DoneHaltsByKind wire R P.w RAMMacros.none qFin P.nIO S_R
    pqPrimAnsBudget b snap_R
  eval2_cap : ∀ x₂ : In₂, (BitCodec.encode x₂).length ≤ P.nIO →
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
        (R.eval2Kernel P.w RAMMacros.none wire (.done b snap_R) x₂ P.qFuel₂))
      (fun t => t.isRight = true) (snap₁.data.regs regCap0)

/-- Snapshot relation for `.paused gq snap_R k_oa` exiting Stage 1. -/
structure MidRelPaused {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    {In₁ Ch In₂ Out : Type} [BitCodec In₂]
    (P : Link2Params) (R : TwoStageRAMTransducer) {r_A : ℕ} (p_A : RAMProgram r_A)
    (T_A Sp_A : ℕ) (counts : Fin 2 → ℕ)
    (wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out)
    (ans₀ : (t : G.Domain) → G.Range t)
    (qRes qFin S_R : ℕ) (qPostK : Fin 2 → ℕ)
    (snap₁ : RAMSnapshot (linkRegs R.r (r_A + 2)))
    (gq : G.Domain) (snap_R : RAMSnapshot R.r)
    (k_oa : G.Range gq → OracleComp (unifSpec + G) Bool) : Prop where
  tc_sub : snap₁.touched ⊆ Finset.Ico 0 P.memTop
  paused_one : snap₁.data.regs regPaused = 1
  cap0_le : snap₁.data.regs regCap0 ≤ min (P.caps₁ 0) (2 ^ P.w - 1)
  fits_R : RAMDataFits P.w snap_R.data
  regs_R : ∀ i : Fin R.r, snap₁.data.regs (fR i) = snap_R.data.regs i
  witness :
    ∃ (m_mid : ℕ → ℕ) (fuel_A siteIdx : ℕ) (c_A : RAMCfg r_A)
      (ptr len outR outLen : Fin r_A) (rem_k : Fin 2 → ℕ),
      snap₁.data.mem = copyMemRange m_mid 0 P.saveBase P.saveWords ∧
      (∀ a < P.bankSize, m_mid (P.bankBase + a) = snap_R.data.mem a) ∧
      (∀ j : Fin r_A, snap₁.data.regs (embA2 j) = c_A.data.regs j) ∧
      (∀ a < P.bankBase, m_mid a = c_A.data.mem a) ∧
      snap₁.data.regs regALen = (BitCodec.encode gq).length ∧
      snap₁.data.regs regAOut = c_A.data.regs outR ∧
      snap₁.data.regs regRetIdx = siteIdx ∧
      unpackWords P.w m_mid P.qSaveBase (BitCodec.encode gq).length = BitCodec.encode gq ∧
      (BitCodec.encode gq).length ≤ P.n ∧
      siteIdx < (advQuerySitesAux 0 p_A).length ∧
      (advQuerySitesAux 0 p_A)[siteIdx]? = some (c_A.pc, ptr, len, outR, outLen) ∧
      c_A.queries + 1 ≤ P.qFuel₁ ∧
      (∀ ans : G.Range gq, ShortAnsAt G (fun _ => P.n) gq ans →
        let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')
        let ws := packBits P.w bits
        let c_A' := nextAdvCfg P.w c_A ptr len outR outLen gq ans
        Fits P.w bits.length ∧
        Fits P.w (c_A.data.regs outR + ws.length) ∧
        c_A'.time ≤ T_A ∧
        (∀ x ∈ Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length),
          x < P.bankBase) ∧
        ramRunHaltsAt G P.w p_A T_A P.qFuel₁ Sp_A (fun _ => P.n)
          (fun s => ∀ x ∈ s, x < P.bankBase)
          (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
          fuel_A c_A' ∧
        ramCanonQueriesAt G P.w P.n p_A T_A (fun _ => P.n) fuel_A c_A') ∧
      (k_oa = fun a => clampGameAns P.n ans₀
        (advCompOfCfg P.w p_A P.dAOut T_A
          (nextAdvCfg P.w c_A ptr len outR outLen gq
            (if (BitCodec.encode a).length ≤ P.n then a else ans₀ gq)))) ∧
      (∀ k : Fin 2, rem_k k ≤ counts k) ∧
      (∀ a : G.Range gq,
        (∀ k : Fin 2, IsQueryBoundP (k_oa a) (fun q => isGameKind wire.game k.val q = true)
          (rem_k k)) ∧
        AllGameQueriesFit P.n (k_oa a)) ∧
      RAMStage2PausedHaltsByKind wire R P.w RAMMacros.none 2 P.qFuel₂ rem_k qRes qPostK qFin
        P.n P.nIO S_R pqPrimAnsBudget gq snap_R
  eval2_cap : ∀ x₂ : In₂, (BitCodec.encode x₂).length ≤ P.nIO →
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
        (R.eval2Kernel P.w RAMMacros.none wire (.paused gq snap_R k_oa) x₂ P.qFuel₂))
      (fun t => t.isRight = true) (snap₁.data.regs regCap0)

/-- Combined Stage-1 → Stage-2 snapshot coupling invariant (`MidRel`). -/
@[expose] def MidRel {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    {In₁ Ch In₂ Out : Type} [BitCodec In₂]
    (P : Link2Params) (R : TwoStageRAMTransducer) {r_A : ℕ} (p_A : RAMProgram r_A)
    (T_A Sp_A : ℕ) (counts : Fin 2 → ℕ)
    (wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out)
    (ans₀ : (t : G.Domain) → G.Range t)
    (qRes qFin S_R : ℕ) (qPostK : Fin 2 → ℕ)
    (snap₁ : RAMSnapshot (linkRegs R.r (r_A + 2))) :
    RAMTransducerMid G Bool R.r → Prop
  | .done b snap_R => MidRelDone P R r_A wire qFin S_R snap₁ b snap_R
  | .paused gq snap_R k_oa =>
      MidRelPaused P R p_A T_A Sp_A counts wire ans₀ qRes qFin S_R qPostK snap₁ gq snap_R k_oa

/-- Stage-1 exit coupling relation between `ramExec` on `linkProg1` and `R.eval1Kernel`. -/
@[expose] def Stage1ExitRel {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    {In₁ Ch In₂ Out : Type} [BitCodec Ch] [BitCodec In₂]
    (P : Link2Params) (R : TwoStageRAMTransducer) {r_A : ℕ} (p_A : RAMProgram r_A)
    (T_A Sp_A T_H : ℕ) (counts : Fin 2 → ℕ)
    (wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out)
    (ans₀ : (t : G.Domain) → G.Range t) (chOK : Ch → Prop)
    (qRes qFin S_R : ℕ) (qPostK : Fin 2 → ℕ)
    (res : Option (List Bool × RAMCfg (linkRegs R.r (r_A + 2))))
    (cm : Ch × RAMTransducerMid G Bool R.r) : Prop :=
  ∃ out_L c_end,
    res = some (out_L, c_end) ∧
    c_end.time ≤ T_H ∧
    c_end.queries ≤ P.caps₁ 0 ∧
    c_end.touched ⊆ Finset.Ico 0 P.memTop ∧
    (∃ ch tail, BitCodec.decode (α := Ch) out_L = some (ch, tail) ∧ ch = cm.1 ∧ chOK ch) ∧
    MidRel P R p_A T_A Sp_A counts wire ans₀ qRes qFin S_R qPostK ⟨c_end.data, c_end.touched⟩ cm.2

/-- Shared adversary/transducer state fields common to Stage-1 and Stage-2 loop invariants. -/
private structure LoopCoreInv {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)] [BitCodec (Σ q : G.Domain, G.Range q)]
    {In₁ Ch In₂ Out : Type}
    (P : Link2Params) (R : TwoStageRAMTransducer) {r_A : ℕ} (p_A : RAMProgram r_A)
    (T_A Sp_A : ℕ) (counts : Fin 2 → ℕ)
    (wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out)
    (ans₀ : (t : G.Domain) → G.Range t) (advBase : ℕ)
    (fuel_A : ℕ) (c_A : RAMCfg r_A) (c_L : RAMCfg (linkRegs R.r (r_A + 2)))
    (snap_R : RAMSnapshot R.r) (rem : Fin 2 → ℕ) : Prop where
  pc_eq : c_L.pc = advBase + c_A.pc
  regs_A : ∀ j : Fin r_A, c_L.data.regs (embA2 j) = c_A.data.regs j
  mem_A : ∀ a < P.bankBase, c_L.data.mem a = c_A.data.mem a
  halts_A : ramRunHaltsAt G P.w p_A T_A P.qFuel₁ Sp_A (fun _ => P.n)
    (fun s => ∀ x ∈ s, x < P.bankBase)
    (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel_A c_A
  canon_A : ramCanonQueriesAt G P.w P.n p_A T_A (fun _ => P.n) fuel_A c_A
  rem_le : ∀ k : Fin 2, rem k ≤ counts k
  rem_qb : ∀ k : Fin 2,
    IsQueryBoundP (clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A))
      (fun q => isGameKind wire.game k.val q = true) (rem k)
  fit_oa : AllGameQueriesFit P.n (clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A))
  fits_R : RAMDataFits P.w snap_R.data
  sys : SysBankInv P R snap_R c_L
  tc_sub : c_L.touched ⊆ Finset.Ico 0 P.memTop

private structure Stage1LoopInv {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)] [BitCodec (Σ q : G.Domain, G.Range q)]
    {In₁ Ch In₂ Out : Type} [BitCodec In₂]
    (P : Link2Params) (R : TwoStageRAMTransducer) {r_A : ℕ} (p_A : RAMProgram r_A)
    (T_A Sp_A : ℕ) (counts : Fin 2 → ℕ)
    (wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out)
    (ans₀ : (t : G.Domain) → G.Range t) (chOK : Ch → Prop)
    (qInit qCD qRes qFin S_R : ℕ) (qPreK qPostK : Fin 2 → ℕ)
    (fuel_A : ℕ) (c_A : RAMCfg r_A) (c_L : RAMCfg (linkRegs R.r (r_A + 2)))
    (snap_R : RAMSnapshot R.r) (rem : Fin 2 → ℕ) (tUsed qUsed : ℕ) : Prop where
  core : LoopCoreInv P R p_A T_A Sp_A counts wire ans₀ (P.advBasePC₁ R) fuel_A c_A c_L snap_R rem
  loop_R : RAMStage1LoopHaltsByKind wire R P.w RAMMacros.none 2 P.qFuel₂ qCD qRes qFin qPreK qPostK
    P.n P.nIO S_R pqPrimAnsBudget pqPrimAnsBudget chOK (c_L.data.regs regStage) rem snap_R
  stg_sum : c_A.queries + c_L.data.regs regStage = P.qFuel₁
  qcap_sum : c_L.queries + c_L.data.regs regCap0 = min (P.caps₁ 0) (2 ^ P.w - 1)
  t_unif : tUsed ≤ R.tInit + (P.qFuel₁ - c_L.data.regs regStage) * R.tPre
  q_unif : qUsed ≤ qInit + (P.qFuel₁ - c_L.data.regs regStage) * max (qPreK 0) (qPreK 1)
  t_split : tUsed + tPot R P.w P.n rem ≤ R.tInit + tPot R P.w P.n counts
  q_split : qUsed + qPot qPreK qPostK rem ≤ qInit + qPot qPreK qPostK counts
  time_L : c_L.time ≤ c_A.time + 2 * tUsed + 16 * qUsed +
    (P.qFuel₁ - c_L.data.regs regStage) * (85 * P.nIO) + 11 * P.nIO
  cap_all : ∀ x₂ : { x : In₂ // (BitCodec.encode x).length ≤ P.nIO },
    IsQueryBoundP (simAns
      (runRAMStage1Loop (W_chal₁ := primSpec) P.w RAMMacros.none R.handlePreP
        (stepFuel P.w R.tPre R.tPreK wire.game) R.chDoneP R.tCD wire.game wire.cCh wire.cAOut
        (clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A))
        (c_L.data.regs regStage) snap_R >>= fun cm =>
        R.eval2Kernel P.w RAMMacros.none wire cm.2 x₂.1 P.qFuel₂))
      (fun t => t.isRight = true) (c_L.data.regs regCap0)

/-- Stage-2 exit coupling relation between `ramExec` on `linkProg2` and `R.eval2Kernel`. -/
@[expose] def Stage2ExitRel {Out : Type} [BitCodec Out]
    (P : Link2Params) (R : TwoStageRAMTransducer) (r_A T_H : ℕ)
    (res : Option (List Bool × RAMCfg (linkRegs R.r (r_A + 2)))) (out : Out) : Prop :=
  ∃ out_L c_end,
    res = some (out_L, c_end) ∧ c_end.time ≤ T_H ∧ c_end.queries ≤ P.caps₁ 0 ∧
    c_end.touched ⊆ Finset.Ico 0 P.memTop ∧
    ∃ y tail, BitCodec.decode (α := Out) out_L = some (y, tail) ∧ y = out

private structure Stage2LoopInv {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)] [BitCodec (Σ q : G.Domain, G.Range q)]
    {In₁ Ch In₂ Out : Type} [BitCodec In₂]
    (P : Link2Params) (R : TwoStageRAMTransducer) {r_A : ℕ} (p_A : RAMProgram r_A)
    (T_A Sp_A : ℕ) (counts : Fin 2 → ℕ)
    (wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out)
    (ans₀ : (t : G.Domain) → G.Range t)
    (qInit qCD qRes qFin S_R : ℕ) (qPreK qPostK : Fin 2 → ℕ) (x₂ : In₂)
    (fuel_A : ℕ) (c_A : RAMCfg r_A) (c_L : RAMCfg (linkRegs R.r (r_A + 2)))
    (snap_R : RAMSnapshot R.r) (rem : Fin 2 → ℕ) (tUsed qUsed : ℕ) : Prop where
  core : LoopCoreInv P R p_A T_A Sp_A counts wire ans₀ (P.advBasePC₂ R) fuel_A c_A c_L snap_R rem
  loop_R : RAMStage2PostLoopHaltsByKind wire R P.w RAMMacros.none 2 qPostK qFin P.n S_R
    pqPrimAnsBudget x₂ (c_L.data.regs regStage) rem snap_R
  x2Len_ok : c_L.data.mem P.x2SaveBase = (BitCodec.encode x₂).length
  x2Unp_ok : unpackWords P.w c_L.data.mem (P.x2SaveBase + 1) (BitCodec.encode x₂).length =
    BitCodec.encode x₂
  stg_le : c_L.data.regs regStage ≤ P.qFuel₂
  stg_qA : P.qFuel₂ - c_L.data.regs regStage ≤ c_A.queries
  qcap_le : c_L.queries + c_L.data.regs regCap0 ≤ min (P.caps₁ 0) (2 ^ P.w - 1)
  t_unif : tUsed ≤ R.tRes + (P.qFuel₂ - c_L.data.regs regStage) * R.tPost
  q_unif : qUsed ≤ qRes + (P.qFuel₂ - c_L.data.regs regStage) * max (qPostK 0) (qPostK 1)
  t_split : tUsed + tPot R P.w P.n rem ≤ R.tRes + tPot R P.w P.n counts
  q_split : qUsed + qPot qPreK qPostK rem ≤ qRes + qPot qPreK qPostK counts
  time_L : c_L.time ≤ c_A.time + 2 * tUsed + 16 * qUsed +
    (P.qFuel₂ - c_L.data.regs regStage) * (85 * P.nIO) + 77 * P.nIO
  cap_rem :
    IsQueryBoundP (simAns
      (runRAMHandleLoop (W_chal := primSpec) P.w RAMMacros.none R.handlePostP
        (stepFuel P.w R.tPost R.tPostK wire.game) wire.game wire.cAOut
        (clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A))
        (c_L.data.regs regStage) snap_R >>= fun bs =>
        evalP P.w RAMMacros.none R.finishP R.tFin bs.2
          (wire.cAOut.encode bs.1 ++ wire.cIn₂.encode x₂) >>= fun p =>
          pure (wire.cOut.decodeOut p.1)))
      (fun t => t.isRight = true) (c_L.data.regs regCap0)

section StagesAll

variable {ιG : Type} {G : OracleSpec ιG}
  [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)] [BitCodec (Σ q : G.Domain, G.Range q)]
  {In₁ Ch In₂ Out : Type} [BitCodec In₁] [BitCodec Ch] [BitCodec In₂] [BitCodec Out]
  {P : Link2Params} {R : TwoStageRAMTransducer} {r_A : ℕ} {p_A : RAMProgram r_A}
  {T_A Sp_A T_H : ℕ} {counts : Fin 2 → ℕ}
  {wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out}
  {dCh : Ch} {dOut : Out} {dIn₂ : In₂}
  {ans₀ : (t : G.Domain) → G.Range t} {chOK : Ch → Prop}
  {qInit qCD qRes qFin S_R : ℕ} {qPreK qPostK : Fin 2 → ℕ}

omit [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)] [BitCodec (Σ q : G.Domain, G.Range q)]
  [BitCodec In₁] [BitCodec Ch] [BitCodec In₂] [BitCodec Out] in
private theorem stage_time_bound_apply
    (_hL : PrimLink2Layout P p_A)
    (hSB : PrimStepBudget wire.game R P.w P.n P.nIO T_A T_H P.bankSize P.qFuel₁ counts
      qInit qCD qRes qFin qPreK qPostK S_R)
    {tUsed qUsed nw_pause : ℕ}
    (htU : tUsed ≤ R.tInit + R.tCD + R.tRes + R.tFin + P.qFuel₁ * max R.tPre R.tPost)
    (hqU : qUsed ≤ qInit + P.qFuel₁ * max (qPreK 0) (qPreK 1) + qCD + qRes +
      P.qFuel₁ * max (qPostK 0) (qPostK 1) + qFin)
    (hnwU : nw_pause ≤ R.tPre)
    (htS : tUsed ≤ R.tInit + R.tCD + R.tRes + R.tFin + tPot R P.w P.n counts)
    (hqS : qUsed ≤ qInit + qPot qPreK qPostK counts + qCD + qRes + qFin)
    (hnwS : nw_pause ≤ R.tInit + R.tCD + R.tRes + R.tFin + tPot R P.w P.n counts) :
    T_A + 2 * tUsed + 16 * qUsed + (17 * (nw_pause / 2) - nw_pause) +
      120 * ((P.qFuel₁ + 1) * (P.nIO + 1)) ≤ T_H := by
  have hSumEq : (∑ k : Fin 2, counts k *
      (max (R.tPreK.getD k.val 0) (R.tPostK.getD k.val 0) + ramKindIO P.w P.n)) =
      tPot R P.w P.n counts := by rw [Fin.sum_univ_two]; rfl
  exact hSB.stage_time_le tUsed qUsed nw_pause ⟨htU, hqU, hnwU⟩ fun _ _ h1 h2 => by
    rw [h1, h2, hSumEq]; dsimp [qPot] at hqS; exact ⟨htS, by pm_omega, hnwS⟩

private theorem nIO_pos_large (hL : PrimLink2Layout P p_A) :
    327680 ≤ P.nIO ∧ P.saveWords ≤ P.nIO + 3 ∧ P.w ≤ 192 ∧ P.n + 2 ^ 18 ≤ P.nIO := by
  have := hL.hnMin; unfold ramWireMin at this
  exact ⟨by have := hL.hnIO_ge; pm_omega, hL.hSaveWordsLe, hL.hw192, hL.hnIO_ge⟩

private theorem linkOv_bound {m qFuel nIO a : ℕ} (hm : m ≤ qFuel) (ha : a ≤ 120) :
    m * (85 * nIO) + a * nIO ≤ 120 * ((qFuel + 1) * (nIO + 1)) := by
  have := Nat.mul_le_mul_right (85 * nIO) hm; have := Nat.mul_le_mul_right nIO ha
  have : qFuel * (85 * nIO) = 85 * (qFuel * nIO) := by ring
  have : 120 * ((qFuel + 1) * (nIO + 1)) = 120 * (qFuel * nIO) + 120 * nIO + 120 * qFuel + 120 := by
    ring
  pm_omega

private abbrev stage1Run (P : Link2Params) (R : TwoStageRAMTransducer)
    (wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out)
    (oa : OracleComp (unifSpec + G) Bool) (stg : ℕ) (snap : RAMSnapshot R.r) :
    OracleComp (unifSpec + primSpec) (Ch × RAMTransducerMid G Bool R.r) :=
  runRAMStage1Loop (W_chal₁ := primSpec) P.w RAMMacros.none R.handlePreP
    (stepFuel P.w R.tPre R.tPreK wire.game) R.chDoneP R.tCD wire.game wire.cCh wire.cAOut oa stg snap

private abbrev stage2Run (P : Link2Params) (R : TwoStageRAMTransducer)
    (wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out)
    (x₂ : In₂) (oa : OracleComp (unifSpec + G) Bool) (stg : ℕ) (snap : RAMSnapshot R.r) :
    OracleComp (unifSpec + primSpec) Out :=
  runRAMHandleLoop (W_chal := primSpec) P.w RAMMacros.none R.handlePostP
    (stepFuel P.w R.tPost R.tPostK wire.game) wire.game wire.cAOut oa stg snap >>= fun bs =>
    evalP P.w RAMMacros.none R.finishP R.tFin bs.2
      (wire.cAOut.encode bs.1 ++ wire.cIn₂.encode x₂) >>= fun p => pure (wire.cOut.decodeOut p.1)

omit [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)] [BitCodec (Σ q : G.Domain, G.Range q)]
  [BitCodec In₁] [BitCodec Ch] [BitCodec In₂] [BitCodec Out] in
private theorem pot_step_gen (tS : ℕ) (tSK : List ℕ) (qK : Fin 2 → ℕ) {rem : Fin 2 → ℕ}
    {gq : G.Domain} {k : Fin 2} (hLen : tSK.length = 2)
    (hT : ∀ j : Fin 2, tSK.getD j.val 0 ≤ max (R.tPreK.getD j.val 0) (R.tPostK.getD j.val 0))
    (hQ : ∀ j : Fin 2, qK j ≤ max (qPreK j) (qPostK j))
    (hKind : wire.game.kind gq = k.val) (hEnc : (wire.game.encQ gq).length ≤ P.n) (hPos : 0 < rem k) :
    stepFuel P.w tS tSK wire.game gq + tPot R P.w P.n (Function.update rem k (rem k - 1)) ≤ tPot R P.w P.n rem ∧
    qK k + qPot qPreK qPostK (Function.update rem k (rem k - 1)) ≤ qPot qPreK qPostK rem := by
  have hS := stepFuel_le_split (w := P.w) (tStep := tS) (n := P.n) hLen hKind hEnc
  exact ⟨pot_step_le _ _ rem k hPos _ (by fin_cases k <;> exact le_trans hS (Nat.add_le_add_right (hT _) _)),
    pot_step_le _ _ rem k hPos _ (by fin_cases k <;> exact hQ _)⟩

private theorem effResp_step {fuel_A : ℕ} {c_A : RAMCfg r_A} {ptr len outR outLen : Fin r_A}
    {gq : G.Domain} {respBits : List Bool}
    (hL : PrimLink2Layout P p_A) (hW : TwoStageNativeWire P wire dCh dOut dIn₂ ans₀)
    (hRespEnc : respBits = BitCodec.encode (wire.game.decR gq respBits))
    (hShortStep : ∀ ans : G.Range gq, ShortAnsAt G (fun _ => P.n) gq ans →
      let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')
      let ws := packBits P.w bits
      let c_A' := nextAdvCfg P.w c_A ptr len outR outLen gq ans
      Fits P.w bits.length ∧ Fits P.w (c_A.data.regs outR + ws.length) ∧ c_A'.time ≤ T_A ∧
      (∀ x ∈ Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length), x < P.bankBase) ∧
      ramRunHaltsAt G P.w p_A T_A P.qFuel₁ Sp_A (fun _ => P.n) (fun s => ∀ x ∈ s, x < P.bankBase)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel_A c_A') :
    let effResp := if respBits.length ≤ P.n then respBits else P.dAnsBits
    let a_dec := wire.game.decR gq respBits
    let a_eff := if (BitCodec.encode a_dec).length ≤ P.n then a_dec else ans₀ gq
    let bits := BitCodec.encode (⟨gq, a_eff⟩ : Σ q', G.Range q')
    let c_A' := nextAdvCfg P.w c_A ptr len outR outLen gq a_eff
    ShortAnsAt G (fun _ => P.n) gq a_eff ∧ bits = BitCodec.encode gq ++ effResp ∧
    c_A.data.regs outR + wordsFor P.w ((BitCodec.encode gq).length + effResp.length) ≤ P.bankBase ∧
    Fits P.w bits.length ∧ Fits P.w (c_A.data.regs outR + (packBits P.w bits).length) ∧ c_A'.time ≤ T_A ∧
    ramRunHaltsAt G P.w p_A T_A P.qFuel₁ Sp_A (fun _ => P.n) (fun s => ∀ x ∈ s, x < P.bankBase)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel_A c_A' := by
  have hwPos : 0 < P.w := by have := hL.hw64; pm_omega
  have hdAnsN : P.dAnsBits.length ≤ P.n := by have := hL.hdAns; have := hL.hnMin; unfold ramWireMin at this; pm_omega
  let effResp := if respBits.length ≤ P.n then respBits else P.dAnsBits
  let a_dec := wire.game.decR gq respBits
  let a_eff := if (BitCodec.encode a_dec).length ≤ P.n then a_dec else ans₀ gq
  have hEffEnc : BitCodec.encode a_eff = effResp := by
    dsimp only [a_eff, effResp]; rw [hRespEnc]; split_ifs
    · rfl
    · exact (hW.ans₀_enc gq).symm
  have hShortEff : ShortAnsAt G (fun _ => P.n) gq a_eff :=
    clampGameAns_shortAns hW.sigG hW.ans₀_enc hdAnsN gq a_dec
  obtain ⟨hFitB, hFitO, htA, hRangeO, hHaltsA⟩ := hShortStep a_eff hShortEff
  have hBitsEq : BitCodec.encode (⟨gq, a_eff⟩ : Σ q', G.Range q') = BitCodec.encode gq ++ effResp := by
    rw [hW.sigG, hEffEnc]
  refine ⟨hShortEff, hBitsEq, ?_, hFitB, hFitO, htA, hHaltsA⟩
  rw [← List.length_append, ← hBitsEq]; have := hW.gq_enc_pos gq
  exact ptr_add_wordsFor_le_of_Ico hwPos (by rw [hBitsEq, List.length_append]; pm_omega)
    (by simpa only [packBits_length hwPos] using hRangeO)

private theorem sysBankInv_of_fr {snap_R : RAMSnapshot R.r}
    {c c' : RAMCfg (linkRegs R.r (r_A + 2))} {bad : List (Fin (linkRegs R.r (r_A + 2)))}
    (hS : SysBankInv P R snap_R c)
    (hFr : ∀ rg ∉ bad, c'.data.regs rg = c.data.regs rg)
    (hMem : ∀ a < P.bankSize, c'.data.mem (P.bankBase + a) = c.data.mem (P.bankBase + a))
    (hZ : regZero ∉ bad := by fast_ram_not_mem [regAbortPtr, regAbortLen, embA2])
    (h1 : regOne ∉ bad := by fast_ram_not_mem [regAbortPtr, regAbortLen, embA2])
    (hW : regW ∉ bad := by fast_ram_not_mem [regAbortPtr, regAbortLen, embA2])
    (hB : regBank ∉ bad := by fast_ram_not_mem [regAbortPtr, regAbortLen, embA2])
    (hBS : regBankSz ∉ bad := by fast_ram_not_mem [regAbortPtr, regAbortLen, embA2])
    (hC : ∀ j : Fin 4, capReg j ∉ bad := by intro _; fast_ram_not_mem [regAbortPtr, regAbortLen, embA2])
    (hR : ∀ i : Fin R.r, fR i ∉ bad := by intro _; fast_ram_not_mem [regAbortPtr, regAbortLen, embA2]) :
    SysBankInv P R snap_R c' :=
  ⟨(hFr _ hZ).trans hS.zero, (hFr _ h1).trans hS.one, (hFr _ hW).trans hS.w,
   (hFr _ hB).trans hS.bank, (hFr _ hBS).trans hS.bankSz,
   fun j => by rw [hFr _ (hC j)]; exact hS.caps j,
   fun i => (hFr _ (hR i)).trans (hS.regsR i),
   fun a ha => (hMem a ha).trans (hS.memR a ha)⟩

omit [BitCodec In₁] [BitCodec Ch] [BitCodec In₂] [BitCodec Out] in
private theorem LoopCoreInv.of_advStep {advBase fuel_A : ℕ} {c_A c_A' : RAMCfg r_A}
    {c_L c_L' : RAMCfg (linkRegs R.r (r_A + 2))} {snap_R : RAMSnapshot R.r} {rem : Fin 2 → ℕ}
    (hC : LoopCoreInv P R p_A T_A Sp_A counts wire ans₀ advBase (fuel_A + 1) c_A c_L snap_R rem)
    (hpc : c_L'.pc = advBase + c_A'.pc)
    (hRegsA : ∀ j : Fin r_A, c_L'.data.regs (embA2 j) = c_A'.data.regs j)
    (hFrA : ∀ rg : Fin (linkRegs R.r (r_A + 2)),
      (∀ j : Fin r_A, rg ≠ embA2 j) → c_L'.data.regs rg = c_L.data.regs rg)
    (hMemA : ∀ a < P.bankBase, c_L'.data.mem a = c_A'.data.mem a)
    (hMemR : ∀ a < P.bankSize, c_L'.data.mem (P.bankBase + a) = snap_R.data.mem a)
    (hHalts : ramRunHaltsAt G P.w p_A T_A P.qFuel₁ Sp_A (fun _ => P.n)
      (fun s => ∀ x ∈ s, x < P.bankBase)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel_A c_A')
    (hCanon : ramCanonQueriesAt G P.w P.n p_A T_A (fun _ => P.n) fuel_A c_A')
    (hRemQB : ∀ k : Fin 2,
      IsQueryBoundP (clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A'))
        (fun q => isGameKind wire.game k.val q = true) (rem k))
    (hFit : AllGameQueriesFit P.n (clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A')))
    (hTc : c_L'.touched ⊆ Finset.Ico 0 P.memTop) :
    LoopCoreInv P R p_A T_A Sp_A counts wire ans₀ advBase fuel_A c_A' c_L' snap_R rem :=
  { pc_eq := hpc, regs_A := hRegsA, mem_A := hMemA, halts_A := hHalts, canon_A := hCanon,
    rem_le := hC.rem_le, rem_qb := hRemQB, fit_oa := hFit, fits_R := hC.fits_R,
    sys := ⟨(hFrA regZero fun j => sysReg_ne_fA 0 (by decide) (Fin.castAdd 2 j)).trans hC.sys.zero,
      (hFrA regOne fun j => sysReg_ne_fA 1 (by decide) (Fin.castAdd 2 j)).trans hC.sys.one,
      (hFrA regW fun j => sysReg_ne_fA 2 (by decide) (Fin.castAdd 2 j)).trans hC.sys.w,
      (hFrA regBank fun j => sysReg_ne_fA 3 (by decide) (Fin.castAdd 2 j)).trans hC.sys.bank,
      (hFrA regBankSz fun j => sysReg_ne_fA 4 (by decide) (Fin.castAdd 2 j)).trans hC.sys.bankSz,
      fun j => by rw [hFrA (capReg j) fun i => capReg_ne_fA j (Fin.castAdd 2 i)]; exact hC.sys.caps j,
      fun u => (hFrA (fR u) fun j => fR_ne_fA u (Fin.castAdd 2 j)).trans (hC.sys.regsR u), hMemR⟩,
    tc_sub := hTc }

omit [BitCodec In₁] [BitCodec Ch] [BitCodec In₂] [BitCodec Out] in
private theorem LoopCoreInv.of_detStep {advBase fuel_A : ℕ} {c_A c_A' : RAMCfg r_A}
    {c_L c_L' : RAMCfg (linkRegs R.r (r_A + 2))} {snap_R : RAMSnapshot R.r} {rem : Fin 2 → ℕ}
    (hC : LoopCoreInv P R p_A T_A Sp_A counts wire ans₀ advBase (fuel_A + 1) c_A c_L snap_R rem)
    (hSW : ramStepWithin (spec := G) P.w RAMMacros.none T_A p_A c_A = pure (.next c_A'))
    (hcA_lt : c_A.time < T_A)
    (hHalts' : ramRunHaltsAt G P.w p_A T_A P.qFuel₁ Sp_A (fun _ => P.n)
      (fun s => ∀ x ∈ s, x < P.bankBase)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel_A c_A')
    (hpc : c_L'.pc = advBase + c_A'.pc)
    (hRegsA : ∀ j : Fin r_A, c_L'.data.regs (embA2 j) = c_A'.data.regs j)
    (hFrA : ∀ rg : Fin (linkRegs R.r (r_A + 2)),
      (∀ j : Fin r_A, rg ≠ embA2 j) → c_L'.data.regs rg = c_L.data.regs rg)
    (hMemA : ∀ a < P.bankBase, c_L'.data.mem a = c_A'.data.mem a)
    (hMemHi : ∀ a, P.bankBase ≤ a → c_L'.data.mem a = c_L.data.mem a)
    (hTc : c_L'.touched ⊆ c_L.touched ∪ Finset.Ico 0 P.bankBase) :
    clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A) =
      clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A') ∧
    c_L'.data.regs regStage = c_L.data.regs regStage ∧
    c_L'.data.regs regCap0 = c_L.data.regs regCap0 ∧
    LoopCoreInv P R p_A T_A Sp_A counts wire ans₀ advBase fuel_A c_A' c_L' snap_R rem := by
  have hEqOA := clampAdvComp_detStep (n := P.n) (ans₀ := ans₀) (dAOut := P.dAOut) hSW hcA_lt
  exact ⟨hEqOA, hFrA regStage fun j => sysReg_ne_fA 5 (by decide) (Fin.castAdd 2 j),
    hFrA regCap0 fun j => sysReg_ne_fA 6 (by decide) (Fin.castAdd 2 j),
    hC.of_advStep hpc hRegsA hFrA hMemA
      (fun a ha => (hMemHi (P.bankBase + a) (by pm_omega)).trans (hC.sys.memR a ha))
      hHalts' (ramCanonQueriesAt_of_det hC.canon_A hSW)
      (fun k => by rw [← hEqOA]; exact hC.rem_qb k) (by rw [← hEqOA]; exact hC.fit_oa)
      (fun x hx => (Finset.mem_union.1 (hTc hx)).elim (fun h => hC.tc_sub h) fun h =>
        have := Finset.mem_Ico.1 h; have := (params_geom P).1; Finset.mem_Ico.2 ⟨Nat.zero_le _, by pm_omega⟩)⟩

omit [BitCodec In₁] [BitCodec Ch] [BitCodec In₂] [BitCodec Out] in
private theorem LoopCoreInv.of_randStep {advBase fuel_A : ℕ} {c_A : RAMCfg r_A}
    {d s : Fin r_A} {c_A_next : Fin (c_A.data.regs s + 1) → RAMCfg r_A}
    {c_L : RAMCfg (linkRegs R.r (r_A + 2))} {c_L_next : Fin (c_A.data.regs s + 1) → RAMCfg (linkRegs R.r (r_A + 2))}
    {snap_R : RAMSnapshot R.r} {rem : Fin 2 → ℕ}
    (hC : LoopCoreInv P R p_A T_A Sp_A counts wire ans₀ advBase (fuel_A + 1) c_A c_L snap_R rem)
    (hpA : p_A[c_A.pc]? = some (.rand d s)) (htA1 : c_A.time + 1 ≤ T_A)
    (hSW : ramStepWithin (spec := G) P.w RAMMacros.none T_A p_A c_A =
      ((OracleSpec.query (spec := unifSpec + G) (.inl (c_A.data.regs s)) :
          OracleComp (unifSpec + G) (Fin (c_A.data.regs s + 1))) >>= fun v => pure (.next (c_A_next v))))
    (v : Fin (c_A.data.regs s + 1))
    (hHaltsV : ramRunHaltsAt G P.w p_A T_A P.qFuel₁ Sp_A (fun _ => P.n)
      (fun s => ∀ x ∈ s, x < P.bankBase)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel_A (c_A_next v))
    (hpcV : (c_L_next v).pc = advBase + (c_A_next v).pc)
    (hRegsAV : ∀ j : Fin r_A, (c_L_next v).data.regs (embA2 j) = (c_A_next v).data.regs j)
    (hFrAV : ∀ rg : Fin (linkRegs R.r (r_A + 2)),
      (∀ j : Fin r_A, rg ≠ embA2 j) → (c_L_next v).data.regs rg = c_L.data.regs rg)
    (hMemEqV : (c_L_next v).data.mem = c_L.data.mem) (htcLV : (c_L_next v).touched = c_L.touched) :
    (c_L_next v).data.regs regStage = c_L.data.regs regStage ∧
    (c_L_next v).data.regs regCap0 = c_L.data.regs regCap0 ∧
    LoopCoreInv P R p_A T_A Sp_A counts wire ans₀ advBase fuel_A (c_A_next v) (c_L_next v) snap_R rem := by
  have hEqOA := clampAdvComp_randStep (n := P.n) (ans₀ := ans₀) (dAOut := P.dAOut) hSW (by pm_omega)
  exact ⟨hFrAV regStage fun j => sysReg_ne_fA 5 (by decide) (Fin.castAdd 2 j),
    hFrAV regCap0 fun j => sysReg_ne_fA 6 (by decide) (Fin.castAdd 2 j),
    hC.of_advStep hpcV hRegsAV hFrAV
      (fun a ha => by rw [hMemEqV, randStep_mem_eq hpA htA1 hSW v]; exact hC.mem_A a ha)
      (fun a ha => by rw [hMemEqV]; exact hC.sys.memR a ha)
      hHaltsV (ramCanonQueriesAt_of_rand hC.canon_A hSW v)
      (remInl_of_querySite hEqOA hC.rem_qb v)
      (by have hf := hC.fit_oa; rw [hEqOA] at hf; exact hf v) (by rw [htcLV]; exact hC.tc_sub)⟩

omit [BitCodec In₁] [BitCodec Ch] [BitCodec In₂] [BitCodec Out] in
private theorem LoopCoreInv.of_cont {advBase fuel_A : ℕ} {c_A : RAMCfg r_A}
    {ptr len outR outLen : Fin r_A} {gq : G.Domain} {a_eff : G.Range gq} {effResp : List Bool}
    {c_exit c_cont : RAMCfg (linkRegs R.r (r_A + 2))} {snap_R' : RAMSnapshot R.r} {rem' : Fin 2 → ℕ}
    {excl : List (Fin (linkRegs R.r (r_A + 2)))}
    (hpc : c_cont.pc = advBase + (c_A.pc + 1))
    (hBitsEq : BitCodec.encode (⟨gq, a_eff⟩ : Σ q', G.Range q') = BitCodec.encode gq ++ effResp)
    (hOutLenCont : c_cont.data.regs (embA2 outLen) = (BitCodec.encode gq).length + effResp.length)
    (hFrCont : ∀ rg ∉ embA2 outLen :: excl, c_cont.data.regs rg = c_exit.data.regs rg)
    (hExclA : ∀ j : Fin r_A, embA2 (r_R := R.r) j ∉ excl)
    (hExclR : ∀ u : Fin R.r, fR (r_A := r_A + 2) u ∉ embA2 outLen :: excl)
    (hExclSys : regZero ∉ embA2 outLen :: excl ∧ regOne ∉ embA2 outLen :: excl ∧
      regW ∉ embA2 outLen :: excl ∧ regBank ∉ embA2 outLen :: excl ∧
      regBankSz ∉ embA2 outLen :: excl ∧ ∀ j : Fin 4, capReg j ∉ embA2 outLen :: excl)
    (hExRegsA : ∀ j : Fin r_A, c_exit.data.regs (embA2 j) = c_A.data.regs j)
    (hAOutEx : c_exit.data.regs regAOut = c_A.data.regs outR)
    (hExBank0 : ∀ a < P.bankBase, c_exit.data.mem a = c_A.data.mem a)
    (hMemContLo : ∀ a < P.bankBase,
      c_cont.data.mem a = writeWords c_exit.data.mem (c_exit.data.regs regAOut)
        (packBits P.w (BitCodec.encode gq ++ effResp)) a)
    (hMemContBank : ∀ a, P.bankBase ≤ a → a < P.ioOutBase → c_cont.data.mem a = c_exit.data.mem a)
    (hHalts : ramRunHaltsAt G P.w p_A T_A P.qFuel₁ Sp_A (fun _ => P.n)
      (fun s => ∀ x ∈ s, x < P.bankBase)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
      fuel_A (nextAdvCfg P.w c_A ptr len outR outLen gq a_eff))
    (hCanon : ramCanonQueriesAt G P.w P.n p_A T_A (fun _ => P.n)
      fuel_A (nextAdvCfg P.w c_A ptr len outR outLen gq a_eff))
    (hRemLe : ∀ k : Fin 2, rem' k ≤ counts k)
    (hRemQB : ∀ k : Fin 2,
      IsQueryBoundP (clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A
        (nextAdvCfg P.w c_A ptr len outR outLen gq a_eff)))
        (fun q => isGameKind wire.game k.val q = true) (rem' k))
    (hFit : AllGameQueriesFit P.n (clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A
      (nextAdvCfg P.w c_A ptr len outR outLen gq a_eff))))
    (hFitsEnd : RAMDataFits P.w snap_R'.data) (hSysEx : SysBankInv P R snap_R' c_exit)
    (hTc : c_cont.touched ⊆ Finset.Ico 0 P.memTop) :
    LoopCoreInv P R p_A T_A Sp_A counts wire ans₀ advBase fuel_A
      (nextAdvCfg P.w c_A ptr len outR outLen gq a_eff) c_cont snap_R' rem' :=
  { pc_eq := hpc,
    regs_A := fun j => by
      by_cases hj : j = outLen
      · subst hj; rw [hOutLenCont]; dsimp [nextAdvCfg]; rw [Function.update_self, hBitsEq, List.length_append]
      · rw [hFrCont (embA2 j) (by simp only [List.mem_cons, not_or]; exact ⟨fun h => hj (embA2_injective h), hExclA j⟩),
          hExRegsA j]; dsimp [nextAdvCfg]; rw [Function.update_of_ne hj],
    mem_A := fun a ha => by rw [hMemContLo a ha, hAOutEx]; dsimp [nextAdvCfg]; rw [hBitsEq]; exact writeWords_congr_at (hExBank0 a ha),
    halts_A := hHalts, canon_A := hCanon, rem_le := hRemLe, rem_qb := hRemQB, fit_oa := hFit, fits_R := hFitsEnd,
    sys := sysBankInv_of_fr hSysEx hFrCont
      (fun a ha => hMemContBank (P.bankBase + a) (by pm_omega) (by dsimp [Link2Params.ioOutBase]; pm_omega))
      hExclSys.1 hExclSys.2.1 hExclSys.2.2.1 hExclSys.2.2.2.1 hExclSys.2.2.2.2.1 hExclSys.2.2.2.2.2 hExclR,
    tc_sub := hTc }

/-- Pre-processed adversary query-site data shared by Stage-1 and Stage-2 `.querySite` branches. -/
private structure QueryPrep (P : Link2Params) {r_A : ℕ} (p_A : RAMProgram r_A) (T_A : ℕ)
    (wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out)
    (ans₀ : (t : G.Domain) → G.Range t) (fuel_A : ℕ) (c_A : RAMCfg r_A)
    (rem : Fin 2 → ℕ) (ptr len outR outLen : Fin r_A) (gq : G.Domain) (k_kind : Fin 2) : Prop where
  qLenEnc : (BitCodec.encode gq).length ≤ P.n
  uLen : c_A.data.regs len = (BitCodec.encode gq).length
  unpEnc : unpackWords P.w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len) = BitCodec.encode gq
  eqOA : clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A) =
    OracleComp.queryBind (.inr gq : (unifSpec + G).Domain) fun a : G.Range gq =>
      clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A
        (nextAdvCfg P.w c_A ptr len outR outLen gq (if (BitCodec.encode a).length ≤ P.n then a else ans₀ gq)))
  kPos : 0 < rem k_kind
  remUpd : ∀ a k', IsQueryBoundP (clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A
      (nextAdvCfg P.w c_A ptr len outR outLen gq (if (BitCodec.encode a).length ≤ P.n then a else ans₀ gq))))
    (fun q => isGameKind wire.game k'.val q = true) (Function.update rem k_kind (rem k_kind - 1) k')
  fitUpd : ∀ a, AllGameQueriesFit P.n (clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A
    (nextAdvCfg P.w c_A ptr len outR outLen gq (if (BitCodec.encode a).length ≤ P.n then a else ans₀ gq))))
  canonNext : ∀ ans, ShortAnsAt G (fun _ => P.n) gq ans →
    let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')
    let ws := packBits P.w bits
    let c_A' := nextAdvCfg P.w c_A ptr len outR outLen gq ans
    Fits P.w bits.length → Fits P.w (c_A.data.regs outR + ws.length) → c_A'.time ≤ T_A →
    ramCanonQueriesAt G P.w P.n p_A T_A (fun _ => P.n) fuel_A c_A'

private theorem prep_querySite {advBase fuel_A : ℕ} {c_A : RAMCfg r_A}
    {c_L : RAMCfg (linkRegs R.r (r_A + 2))} {snap_R : RAMSnapshot R.r} {rem : Fin 2 → ℕ}
    {ptr len outR outLen : Fin r_A} {gq : G.Domain} {rem_q : List Bool}
    (hL : PrimLink2Layout P p_A) (hW : TwoStageNativeWire P wire dCh dOut dIn₂ ans₀)
    (hC : LoopCoreInv P R p_A T_A Sp_A counts wire ans₀ advBase (fuel_A + 1) c_A c_L snap_R rem)
    (hpA : p_A[c_A.pc]? = some (.query ptr len outR outLen))
    (hPreT : c_A.time + 1 + wordsFor P.w (c_A.data.regs len) ≤ T_A)
    (hFitQ : Fits P.w (c_A.data.regs ptr + wordsFor P.w (c_A.data.regs len)))
    (hDecQ : BitCodec.decode (α := G.Domain)
      (unpackWords P.w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)) = some (gq, rem_q))
    (hShortStep : ∀ ans : G.Range gq, ShortAnsAt G (fun _ => P.n) gq ans →
      let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')
      let ws := packBits P.w bits
      let c_A' := nextAdvCfg P.w c_A ptr len outR outLen gq ans
      Fits P.w bits.length ∧ Fits P.w (c_A.data.regs outR + ws.length) ∧ c_A'.time ≤ T_A ∧
      (∀ x ∈ Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length), x < P.bankBase) ∧
      ramRunHaltsAt G P.w p_A T_A P.qFuel₁ Sp_A (fun _ => P.n) (fun s => ∀ x ∈ s, x < P.bankBase)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel_A c_A') :
    QueryPrep P p_A T_A wire ans₀ fuel_A c_A rem ptr len outR outLen gq ⟨wire.game.kind gq, hW.kind_lt gq⟩ := by
  have hwPos : 0 < P.w := by have := hL.hw64; pm_omega
  have hdAnsN : P.dAnsBits.length ≤ P.n := by have := hL.hdAns; have := hL.hnMin; unfold ramWireMin at this; pm_omega
  obtain ⟨hqLenN, hUnpEnc, _, hCanonNext⟩ :=
    ramCanonQueriesAt_at_query hW.lawfulG hC.canon_A hpA hPreT hFitQ hDecQ
  have hEqOA : clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A) =
      OracleComp.queryBind (.inr gq : (unifSpec + G).Domain) fun a : G.Range gq =>
        clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A
          (nextAdvCfg P.w c_A ptr len outR outLen gq (if (BitCodec.encode a).length ≤ P.n then a else ans₀ gq))) :=
    clampAdvComp_querySite (dAOut := P.dAOut) hW.sigG hW.ans₀_enc hdAnsN hpA hPreT hFitQ hDecQ
      fun ans hS => let h := hShortStep ans hS; ⟨h.1, h.2.1, h.2.2.1⟩
  let k_kind : Fin 2 := ⟨wire.game.kind gq, hW.kind_lt gq⟩
  obtain ⟨hkRemPos, hRemUpd⟩ := remUpd_of_querySite (g := wire.game) (k_kind := k_kind) rfl hEqOA hC.rem_qb
  have hULen : c_A.data.regs len = (BitCodec.encode gq).length := by
    have := unpackWords_length hwPos c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)
    rw [hUnpEnc] at this; exact this.symm
  exact ⟨by pm_omega, hULen, hUnpEnc, hEqOA, hkRemPos, hRemUpd,
    fun a => by have hf := hC.fit_oa; rw [hEqOA] at hf; exact hf.2 a, hCanonNext⟩

/-- Bundled exit conditions delivered by `stage_queryStep` to Stage-1 / Stage-2 continuations. -/
private structure QueryExit (stage2 : Bool) (P : Link2Params) (R : TwoStageRAMTransducer)
    {r_A : ℕ} (stg' siteIdx T_R Q_R : ℕ) (c_A : RAMCfg r_A) (c_L : RAMCfg (linkRegs R.r (r_A + 2)))
    (outR : Fin r_A) (gq : G.Domain) (post : List Bool → RAMSnapshot R.r → Prop)
    {I γ : Type} (K : I → List Bool × RAMSnapshot R.r → OracleComp (unifSpec + primSpec) γ)
    (out_R : List Bool) (snap_R' : RAMSnapshot R.r) (t_p q_p : ℕ)
    (c_exit : RAMCfg (linkRegs R.r (r_A + 2))) : Prop where
  pc_eq : c_exit.pc = (if stage2 then P.postPostPC₂ R else P.postPrePC₁ R)
  t_le : t_p ≤ T_R
  q_le : q_p ≤ Q_R
  post_ok : post out_R snap_R'
  words_le : 1 + wordsFor P.w out_R.length ≤ T_R
  fits : RAMDataFits P.w snap_R'.data
  sys : SysBankInv P R snap_R' c_exit
  wordsFit : ∀ q < wordsFor P.w (c_exit.data.regs regOutLen),
    c_exit.data.mem (c_exit.data.regs regOutPtr + q) < 2 ^ P.w
  outUnp : unpackWords P.w c_exit.data.mem (c_exit.data.regs regOutPtr) (c_exit.data.regs regOutLen) = out_R
  outRange : P.bankBase ≤ c_exit.data.regs regOutPtr ∧
    c_exit.data.regs regOutPtr + wordsFor P.w (c_exit.data.regs regOutLen) ≤ P.ioOutBase
  time_le : c_exit.time + 2 * wordsFor P.w (c_exit.data.regs regOutLen) ≤
    c_L.time + (42 * (BitCodec.encode gq).length + 18) + 2 * t_p + 16 * q_p + 3
  q_eq : c_exit.queries = c_L.queries + q_p
  qcap_eq : c_exit.queries + c_exit.data.regs regCap0 = c_L.queries + c_L.data.regs regCap0
  tc_sub : c_exit.touched ⊆ Finset.Ico 0 P.memTop
  stg_eq : c_exit.data.regs regStage = stg'
  aLen : c_exit.data.regs regALen = (BitCodec.encode gq).length
  aOut : c_exit.data.regs regAOut = c_A.data.regs outR
  retIdx : c_exit.data.regs regRetIdx = siteIdx
  qSave : unpackWords P.w c_exit.data.mem P.qSaveBase (BitCodec.encode gq).length = BitCodec.encode gq
  memBank0 : ∀ a < P.bankBase, c_exit.data.mem a = c_A.data.mem a
  memHi : ∀ a, P.qSaveBase + P.saveWords ≤ a → c_exit.data.mem a = c_L.data.mem a
  regsA : ∀ j : Fin r_A, c_exit.data.regs (embA2 j) = c_A.data.regs j
  cap : ∀ i : I, IsQueryBoundP (simAns (K i (out_R, snap_R')))
    (fun t => t.isRight = true) (c_exit.data.regs regCap0)

/-- Shared `.querySite` coupling step for both Stage 1 (`stage2 = false`) and Stage 2
(`stage2 = true`): runs the query stub, `segQPre_pos_exec stage2`, and `relocPhase_coup_step`. -/
private theorem stage_queryStep (stage2 : Bool)
    {fuel_A stg' siteIdx T_R Q_R : ℕ} {c_A : RAMCfg r_A} {c_L : RAMCfg (linkRegs R.r (r_A + 2))}
    {snap_R : RAMSnapshot R.r} {rem : Fin 2 → ℕ}
    {ptr len outR outLen : Fin r_A} {gq : G.Domain} {post : List Bool → RAMSnapshot R.r → Prop}
    {β : Type} {Rel : Option (List Bool × RAMCfg (linkRegs R.r (r_A + 2))) → β → Prop}
    {Cont_R : List Bool × RAMSnapshot R.r → OracleComp (unifSpec + primSpec) β}
    {I : Type} (i₀ : I) {γ : Type}
    {K : I → List Bool × RAMSnapshot R.r → OracleComp (unifSpec + primSpec) γ}
    (hL : PrimLink2Layout P p_A) (hW : TwoStageNativeWire P wire dCh dOut dIn₂ ans₀)
    (hSB : PrimStepBudget wire.game R P.w P.n P.nIO T_A T_H P.bankSize P.qFuel₁ counts
      qInit qCD qRes qFin qPreK qPostK S_R)
    (hC : LoopCoreInv P R p_A T_A Sp_A counts wire ans₀
      (if stage2 then P.advBasePC₂ R else P.advBasePC₁ R) (fuel_A + 1) c_A c_L snap_R rem)
    (hQP : QueryPrep P p_A T_A wire ans₀ fuel_A c_A rem ptr len outR outLen gq
      ⟨wire.game.kind gq, hW.kind_lt gq⟩)
    (hStgSucc : c_L.data.regs regStage = stg' + 1) (hFitStg : Fits P.w (stg' + 1))
    (hkLt : siteIdx < (advQuerySitesAux 0 p_A).length)
    (hRangeIn : ∀ x ∈ Finset.Ico (c_A.data.regs ptr)
      (c_A.data.regs ptr + wordsFor P.w (c_A.data.regs len)), x < P.bankBase)
    (hUnpEq : unpackWords P.w c_L.data.mem (c_A.data.regs ptr) (c_A.data.regs len) =
      unpackWords P.w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len))
    (hStepL : Fits P.w siteIdx → c_L.time + 6 ≤ T_H →
      let p_L := if stage2 then linkProg2 P R p_A else linkProg1 P R p_A
      ∃ c_q : RAMCfg (linkRegs R.r (r_A + 2)),
        ramExec (spec := primSpec) P.w p_L T_H c_L = ramExec (spec := primSpec) P.w p_L T_H c_q ∧
        c_q.pc = (if stage2 then P.qHandlerPC₂ R else P.qHandlerPC₁ R) ∧
        c_q.data.mem = c_L.data.mem ∧ c_q.queries = c_L.queries ∧ c_q.touched = c_L.touched ∧
        c_q.time ≤ c_L.time + 6 ∧
        c_q.data.regs regAPtr = c_A.data.regs ptr ∧ c_q.data.regs regALen = c_A.data.regs len ∧
        c_q.data.regs regAOut = c_A.data.regs outR ∧ c_q.data.regs regRetIdx = siteIdx ∧
        ∀ rg ∉ ([regAPtr, regALen, regAOut, regRetIdx] : List _), c_q.data.regs rg = c_L.data.regs rg)
    (hPhaseHalts : RAMPhaseHaltsAt primSpec P.w RAMMacros.none
      (if stage2 then R.handlePostP else R.handlePreP) T_R Q_R S_R pqPrimAnsBudget post snap_R
      (wire.game.encQ gq))
    (hPostAddr : ∀ out snap', post out snap' → ∀ a ∈ snap'.touched, a < S_R)
    (hTimeTotal : c_L.time + 6 + (42 * P.n + 12) + 2 * T_R + 16 * Q_R + 3 ≤ T_H)
    (hCapAll : ∀ i : I, IsQueryBoundP (simAns
        (evalP P.w RAMMacros.none (if stage2 then R.handlePostP else R.handlePreP) T_R snap_R
          (BitCodec.encode gq) >>= K i)) (fun t => t.isRight = true) (c_L.data.regs regCap0))
    (hCont : ∀ out_R snap_R' t_p q_p c_exit,
      QueryExit stage2 P R stg' siteIdx T_R Q_R c_A c_L outR gq post K out_R snap_R' t_p q_p c_exit →
      CoupPure Rel
        (simAns (ramExec (spec := primSpec) P.w (if stage2 then linkProg2 P R p_A else linkProg1 P R p_A) T_H c_exit))
        (simAns (Cont_R (out_R, snap_R')))) :
    CoupPure Rel
      (simAns (ramExec (spec := primSpec) P.w (if stage2 then linkProg2 P R p_A else linkProg1 P R p_A) T_H c_L))
      (simAns (evalP P.w RAMMacros.none (if stage2 then R.handlePostP else R.handlePreP)
        T_R snap_R (BitCodec.encode gq) >>= Cont_R)) := by
  have hwPos : 0 < P.w := by have := hL.hw64; pm_omega
  have hFitSite : Fits P.w siteIdx := by
    have := advQuerySitesAux_length_le 0 p_A; have := hL.hPLenFits; unfold Fits; pm_omega
  obtain ⟨c_q, hExQ, hpcQ, hmemQ, hqQ, htcQ, htQ, hAPtrQ, hALenQ, hAOutQ, hRetQ, hFrQ⟩ :=
    hStepL hFitSite (by pm_omega)
  obtain ⟨c_R0, hLoadR0, hcR0_t, hcR0_q, hRunR⟩ :=
    ramPhaseHaltsAt_to_ramRunHaltsAt primSpec hwPos shortAnsNonemptyAt_pqPrim hPhaseHalts
      (fun out snap' hp a ha => lt_trans (hPostAddr out snap' hp a ha) hSB.hSpaceLtBank)
  have hLoadR0' : ramLoad P.w snap_R (BitCodec.encode gq) = some c_R0 := by rwa [← hW.encQ_eq]
  have hQInBank0 : c_q.data.regs regAPtr + wordsFor P.w (c_q.data.regs regALen) ≤ P.bankBase := by
    rw [hAPtrQ, hALenQ]; have := hW.gq_enc_pos gq
    exact ptr_add_wordsFor_le_of_Ico hwPos (by rw [hQP.uLen]; pm_omega) hRangeIn
  have hStgQ : c_q.data.regs regStage = stg' + 1 := (hFrQ regStage (by tl2c_nmem)).trans hStgSucc
  have hSysQ : SysBankInv P R snap_R c_q :=
    sysBankInv_of_fr hC.sys hFrQ (fun _ _ => by rw [hmemQ])
  obtain ⟨c_pre, hExPre, hpcPre, hqPre, htPre, htcPre, hRelPre, hStgPre, hQSavePre,
      hMemPreLo, hMemPreHi, hFrPre⟩ :=
    segQPre_pos_exec (W := primSpec) (maxTime := T_H) stage2 hL hQP.qLenEnc hLoadR0' c_q hpcQ hSysQ
      (by rw [hStgQ]; pm_omega) (by rw [hStgQ]; exact hFitStg)
      (by rw [hmemQ, hAPtrQ, hALenQ, hUnpEq, hQP.unpEnc]) hQInBank0 (by have := hQP.qLenEnc; pm_omega)
  have hCapPre : c_pre.data.regs regCap0 = c_L.data.regs regCap0 :=
    (hFrPre _ (by tl2c_nmem)).trans (hFrQ _ (by tl2c_nmem))
  have hProg : ProgAt (if stage2 then linkProg2 P R p_A else linkProg1 P R p_A)
      (if stage2 then P.postRelocPC₂ R else P.preRelocPC₁ R)
      (relocProg P.w (2 ^ P.w - 1) .one (if stage2 then R.handlePostP else R.handlePreP)
        (if stage2 then P.postRelocPC₂ R else P.preRelocPC₁ R)
        (if stage2 then P.postPostPC₂ R else P.postPrePC₁ R)
        (if stage2 then P.abortPC₂ R else P.abortPC₁ R)) := by
    cases stage2
    · obtain ⟨_, _, _, _, _, hP, _⟩ := linkProg1_segments P R p_A; rwa [hL.hMode1] at hP
    · obtain ⟨_, _, _, _, _, hP, _⟩ := linkProg2_segments P R p_A; rwa [hL.hMode2] at hP
  rw [hExQ, hExPre]
  refine relocPhase_coup_step (I := I) i₀ (K := K) hL hProg hC.fits_R hLoadR0' hcR0_t hcR0_q hRunR
    hRelPre hpcPre (by have := hQP.qLenEnc; pm_omega) (fun i => by rw [hCapPre]; exact hCapAll i)
    (fun out_R snap_R' t_p q_p c_exit hpcEx htP_le hqP_le hPostP hWordsP hFitsEnd hRegsEnd hMemEnd
      hZeroEx hOneEx hBankEx hBankSzEx hCapsEx hWordsFitEx hOutUnp hOutRange hTEx hqEx hQCapEx
      hTcEx hMemOutEx hPrEx hCapEx => ?_)
  have hWEx : c_exit.data.regs regW = P.w :=
    (hPrEx regW (isRelocPreservedReg_sys .one 2 (by decide) (by decide))).trans
      ((hFrPre _ (by tl2c_nmem)).trans ((hFrQ _ (by tl2c_nmem)).trans hC.sys.w))
  have hG := params_geom P
  exact hCont out_R snap_R' t_p q_p c_exit
    { pc_eq := hpcEx, t_le := htP_le, q_le := hqP_le, post_ok := hPostP, words_le := hWordsP,
      fits := hFitsEnd, sys := ⟨hZeroEx, hOneEx, hWEx, hBankEx, hBankSzEx, hCapsEx, hRegsEnd, hMemEnd⟩,
      wordsFit := hWordsFitEx, outUnp := hOutUnp, outRange := hOutRange,
      time_le := by have := hQP.qLenEnc; pm_omega, q_eq := by rw [hqEx, hqPre, hqQ],
      qcap_eq := by rw [hQCapEx, hqPre, hqQ, hCapPre],
      tc_sub := tc_sub_step hTcEx (tc_sub_step htcPre (htcQ ▸ hC.tc_sub)),
      stg_eq := by rw [hPrEx regStage (isRelocPreservedReg_sys .one 5 (by decide) (by decide)), hStgPre, hStgQ]; pm_omega,
      aLen := by rw [hPrEx regALen (isRelocPreservedReg_sys .one 11 (by decide) (by decide)), hFrPre _ (by tl2c_nmem), hALenQ, hQP.uLen],
      aOut := by rw [hPrEx regAOut (isRelocPreservedReg_sys .one 12 (by decide) (by decide)), hFrPre _ (by tl2c_nmem), hAOutQ],
      retIdx := by rw [hPrEx regRetIdx (isRelocPreservedReg_sys .one 13 (by decide) (by decide)), hFrPre _ (by tl2c_nmem), hRetQ],
      qSave := (unpackWords_congr P.w _ _ fun q _ => hMemOutEx (P.qSaveBase + q) (Or.inr (by pm_omega))).trans hQSavePre,
      memBank0 := fun a ha => (hMemOutEx a (Or.inl ha)).trans ((hMemPreLo a ha).trans (by rw [hmemQ]; exact hC.mem_A a ha)),
      memHi := fun a ha => (hMemOutEx a (Or.inr (by pm_omega))).trans ((hMemPreHi a ha).trans (by rw [hmemQ])),
      regsA := fun j => (hPrEx (embA2 j) (isRelocPreservedReg_fA .one (Fin.castAdd 2 j))).trans
        ((hFrPre (embA2 j) (by tl2c_nmem)).trans ((hFrQ (embA2 j) (embA2_disj_stubRegs j)).trans (hC.regs_A j))),
      cap := hCapEx }

/-- Shared `finishP` + `finExit2_exec` tail for Stage-2 `.done` and Stage-2 loop `.haltSite`. -/
private theorem finish_exit_coup
    (hL : PrimLink2Layout P p_A) (hW : TwoStageNativeWire P wire dCh dOut dIn₂ ans₀)
    (hSB : PrimStepBudget wire.game R P.w P.n P.nIO T_A T_H P.bankSize P.qFuel₁ counts
      qInit qCD qRes qFin qPreK qPostK S_R)
    {b : Bool} {x₂ : In₂} {snap_R : RAMSnapshot R.r}
    {c_fin : RAMCfg (linkRegs R.r (r_A + 2))} {c_R0 : RAMCfg R.r}
    (hFits : RAMDataFits P.w snap_R.data)
    (hFinHalts : RAMPhaseHaltsAt primSpec P.w RAMMacros.none R.finishP R.tFin qFin S_R pqPrimAnsBudget
      (fun out snap' => (∀ a ∈ snap'.touched, a < S_R) ∧ ∃ y rem, wire.cOut.decode out = some (y, rem))
      snap_R (wire.cAOut.encode b ++ wire.cIn₂.encode x₂))
    (hLoadR0 : ramLoad P.w snap_R (BitCodec.encode b ++ BitCodec.encode x₂) = some c_R0)
    (hRelFin : PhaseRel P.w P.bankBase P.bankSize c_R0 c_fin)
    (hpcFin : c_fin.pc = P.finRelocPC₂ R)
    (htcFin : c_fin.touched ⊆ Finset.Ico 0 P.memTop)
    (hqCapLe : c_fin.queries + c_fin.data.regs regCap0 ≤ min (P.caps₁ 0) (2 ^ P.w - 1))
    (hTimeFin : c_fin.time + 2 * R.tFin + 16 * qFin + 3 ≤ T_H)
    (hTimeEnd : ∀ t_fin q_fin, t_fin ≤ R.tFin → q_fin ≤ qFin →
      c_fin.time + 2 * t_fin + 16 * q_fin + 3 + 2 * P.w + 2 ≤ T_H)
    (hCapFin : IsQueryBoundP (simAns (evalP P.w RAMMacros.none R.finishP R.tFin snap_R
        (BitCodec.encode b ++ BitCodec.encode x₂) >>= fun p => pure (wire.cOut.decodeOut p.1)))
      (fun t => t.isRight = true) (c_fin.data.regs regCap0)) :
    CoupPure (Stage2ExitRel P R r_A T_H)
      (simAns (ramExec (spec := primSpec) P.w (linkProg2 P R p_A) T_H c_fin))
      (simAns (evalP P.w RAMMacros.none R.finishP R.tFin snap_R
        (BitCodec.encode b ++ BitCodec.encode x₂) >>= fun p => pure (wire.cOut.decodeOut p.1))) := by
  have hwPos : 0 < P.w := by have := hL.hw64; pm_omega
  have hEncB2Eq : wire.cAOut.encode b ++ wire.cIn₂.encode x₂ = BitCodec.encode b ++ BitCodec.encode x₂ := by
    rw [hW.cAOut_eq, hW.cIn₂_enc]; rfl
  obtain ⟨c_R0', hLoadR0', hcR0_t, hcR0_q, hRunFin⟩ :=
    ramPhaseHaltsAt_to_ramRunHaltsAt primSpec hwPos shortAnsNonemptyAt_pqPrim hFinHalts
      (fun _ _ hp a ha => lt_trans (hp.1 a ha) hSB.hSpaceLtBank)
  rw [hEncB2Eq, hLoadR0] at hLoadR0'; injection hLoadR0' with hEqR0; subst hEqR0
  obtain ⟨_, _, _, _, _, _, _, _, hProgFin, _⟩ := linkProg2_segments P R p_A
  refine relocPhase_coup_step (I := Unit) () (K := fun _ p => pure (wire.cOut.decodeOut p.1))
    hL (by rw [hL.hMode2] at hProgFin; exact hProgFin) hFits hLoadR0 hcR0_t hcR0_q hRunFin hRelFin
    hpcFin hTimeFin (fun _ => hCapFin)
    (fun out_R _ t_fin q_fin c_exit hpcEx htFin_le hqFin_le hPostFin _ _ _ _ _ _ _ _ _ _
      hOutUnp hOutRange hTEx _ hQCapEx hTcEx _ _ _ => ?_)
  have hTE := hTimeEnd t_fin q_fin htFin_le hqFin_le
  obtain ⟨c_end, hExEnd, hqEnd, htEnd, htcEnd⟩ :=
    finExit2_exec (W := primSpec) (maxTime := T_H) hL c_exit hpcEx hOutUnp hOutRange (by pm_omega)
  rw [hExEnd, simulateQ_pure, simulateQ_pure]; refine CoupPure.pure ?_
  obtain ⟨_, out, tail, hDecOut⟩ := hPostFin; rw [hW.cOut_dec] at hDecOut
  exact ⟨out_R, c_end, rfl, by pm_omega,
    by have := Nat.min_le_left (P.caps₁ 0) (2 ^ P.w - 1); pm_omega,
    tc_sub_step htcEnd (tc_sub_step hTcEx htcFin),
    out, tail, hDecOut, by rw [hW.cOut_decOut]; simp [decodeOrDefault, hDecOut]⟩

omit [BitCodec In₁] [BitCodec Ch] [BitCodec Out] in
private theorem stage1_budget_step (hL : PrimLink2Layout P p_A)
    (hSB : PrimStepBudget wire.game R P.w P.n P.nIO T_A T_H P.bankSize P.qFuel₁ counts
      qInit qCD qRes qFin qPreK qPostK S_R)
    {fuel_A : ℕ} {c_A : RAMCfg r_A} {c_L : RAMCfg (linkRegs R.r (r_A + 2))} {snap_R : RAMSnapshot R.r}
    {rem : Fin 2 → ℕ} {tUsed qUsed dt dq nw : ℕ} {k : Fin 2} {gq : G.Domain}
    (hInv : Stage1LoopInv P R p_A T_A Sp_A counts wire ans₀ chOK qInit qCD qRes qFin S_R
      qPreK qPostK fuel_A c_A c_L snap_R rem tUsed qUsed)
    (hm1Le : P.qFuel₁ - c_L.data.regs regStage + 1 ≤ P.qFuel₁)
    (hStepU : stepFuel P.w R.tPre R.tPreK wire.game gq ≤ R.tPre)
    (htPot : stepFuel P.w R.tPre R.tPreK wire.game gq +
      tPot R P.w P.n (Function.update rem k (rem k - 1)) ≤ tPot R P.w P.n rem)
    (hqPot : qPreK k + qPot qPreK qPostK (Function.update rem k (rem k - 1)) ≤ qPot qPreK qPostK rem)
    (hdt : dt ≤ stepFuel P.w R.tPre R.tPreK wire.game gq) (hdq : dq ≤ qPreK k)
    (hnw : nw ≤ stepFuel P.w R.tPre R.tPreK wire.game gq) :
    T_A + 2 * (tUsed + dt) + 16 * (qUsed + dq) + (17 * (nw / 2) - nw) +
      120 * ((P.qFuel₁ + 1) * (P.nIO + 1)) ≤ T_H :=
  stage_time_bound_apply hL hSB
    (by have := hInv.t_unif; have h2 := Nat.mul_le_mul hm1Le (Nat.le_max_left R.tPre R.tPost)
        rw [Nat.add_mul, Nat.one_mul] at h2; pm_omega)
    (by have := hInv.q_unif; have := fin2_le_max qPreK k
        have h2 := Nat.mul_le_mul_right (max (qPreK 0) (qPreK 1)) hm1Le
        rw [Nat.add_mul, Nat.one_mul] at h2; pm_omega)
    (le_trans hnw hStepU) (by have := hInv.t_split; pm_omega) (by have := hInv.q_split; pm_omega)
    (by have := hInv.t_split; pm_omega)

private theorem stage1_loop_coup (Rk2 : R.tPreK.length = 2 ∧ R.tPostK.length = 2)
    (hL : PrimLink2Layout P p_A) (hW : TwoStageNativeWire P wire dCh dOut dIn₂ ans₀)
    (hSB : PrimStepBudget wire.game R P.w P.n P.nIO T_A T_H P.bankSize P.qFuel₁ counts
      qInit qCD qRes qFin qPreK qPostK S_R)
    (hWT : P.w * T_H < 2 ^ P.w) :
    ∀ (fuel_A : ℕ) (c_A : RAMCfg r_A) (c_L : RAMCfg (linkRegs R.r (r_A + 2)))
      (snap_R : RAMSnapshot R.r) (rem : Fin 2 → ℕ) (tUsed qUsed : ℕ),
      Stage1LoopInv P R p_A T_A Sp_A counts wire ans₀ chOK qInit qCD qRes qFin S_R
        qPreK qPostK fuel_A c_A c_L snap_R rem tUsed qUsed →
      CoupPure (Stage1ExitRel P R p_A T_A Sp_A T_H counts wire ans₀ chOK qRes qFin S_R qPostK)
        (simAns (ramExec (spec := primSpec) P.w (linkProg1 P R p_A) T_H c_L))
        (simAns (stage1Run P R wire (clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A))
          (c_L.data.regs regStage) snap_R)) := by
  intro fuel_A; induction fuel_A with
  | zero => intro _ _ _ _ _ _ hInv; exact False.elim hInv.core.halts_A
  | succ fuel_A ih =>
      intro c_A c_L snap_R rem tUsed qUsed hInv
      have hwPos : 0 < P.w := by have := hL.hw64; pm_omega
      obtain ⟨hnIO_num, hSaveLe, hw192, hnIO_ge⟩ := nIO_pos_large hL
      obtain ⟨_, _, _, _, _, _, _, _, hProgCD, _, _, hAdvUnit, _⟩ := linkProg1_segments P R p_A
      have hB0 : ∀ {dt dq}, dt ≤ R.tCD → dq ≤ qCD →
          T_A + 2 * (tUsed + dt) + 16 * (qUsed + dq) + (17 * (0 / 2) - 0) +
            120 * ((P.qFuel₁ + 1) * (P.nIO + 1)) ≤ T_H := fun hdt hdq =>
        stage_time_bound_apply hL hSB
          (by have := hInv.t_unif; have := Nat.mul_le_mul (Nat.sub_le P.qFuel₁ (c_L.data.regs regStage)) (Nat.le_max_left R.tPre R.tPost); pm_omega)
          (by have := hInv.q_unif; have := Nat.mul_le_mul_right (max (qPreK 0) (qPreK 1)) (Nat.sub_le P.qFuel₁ (c_L.data.regs regStage)); pm_omega)
          (Nat.zero_le _) (by have := hInv.t_split; pm_omega) (by have := hInv.q_split; pm_omega) (Nat.zero_le _)
      have hIdleBudget := hB0 (Nat.zero_le _) (Nat.zero_le _)
      have hIdleOv : (P.qFuel₁ - c_L.data.regs regStage) * (85 * P.nIO) + 12 * P.nIO ≤
          120 * ((P.qFuel₁ + 1) * (P.nIO + 1)) := linkOv_bound (Nat.sub_le _ _) (by decide)
      rcases adv_step_classify_at G primSpec embA2 embA2_injective regAPtr regALen regAOut regRetIdx
          regTmp1 regSrcB (embA2_nodup R.r r_A) embA2_disj_stubRegs (addrBound := P.bankBase)
          (maxTime_L := T_H) hAdvUnit hInv.core.halts_A hInv.core.pc_eq hInv.core.regs_A
          hInv.core.mem_A with
        ⟨c_A', hSW, hHalts', htA', hqA', hStepL⟩ |
        ⟨d, s, c_A_next, hpA, htA1, hSW, hHaltsNext, hTimeQNext, hStepL⟩ |
        ⟨ptr, len, outR, outLen, siteIdx, gq, rem_q, hpA, ⟨hkLt, hSiteEq⟩, hqALt, hPreT,
          hFitQ, hRangeIn, hUnpEq, hDecQ, hShortStep, hStepL⟩ |
        ⟨ptr, len, outBits, c_A', _, hSW, _, hUnpL, hPreT, _, hRangeIn, hPostA, hStepL⟩
      · have hcA_lt : c_A.time < T_A := by
          cases fuel_A with | zero => exact False.elim hHalts' | succ _ => have := hHalts'.1; pm_omega
        obtain ⟨c_L', hExL, hpcL', hRegsA', hFrA', hMemA', hMemHi', htL', hqL', htcL'⟩ :=
          hStepL (by have := hInv.time_L; pm_omega)
        obtain ⟨hEqOA, hStg, hCap0, hCore'⟩ :=
          hInv.core.of_detStep hSW hcA_lt hHalts' hpcL' hRegsA' hFrA' hMemA' hMemHi' htcL'
        rw [hExL, hEqOA, ← hStg]
        exact ih c_A' c_L' snap_R rem tUsed qUsed
          { core := hCore', loop_R := by rw [hStg]; exact hInv.loop_R,
            stg_sum := by rw [hqA', hStg]; exact hInv.stg_sum,
            qcap_sum := by rw [hqL', hCap0]; exact hInv.qcap_sum,
            t_unif := by rw [hStg]; exact hInv.t_unif, q_unif := by rw [hStg]; exact hInv.q_unif,
            t_split := hInv.t_split, q_split := hInv.q_split,
            time_L := by rw [htL', htA', hStg]; have := hInv.time_L; pm_omega,
            cap_all := fun x₂ => by rw [hStg, hCap0, ← hEqOA]; exact hInv.cap_all x₂ }
      · obtain ⟨c_L_next, hExL, hNextProps⟩ := hStepL (by have := hInv.time_L; pm_omega)
        have hEqOA := clampAdvComp_randStep (n := P.n) (ans₀ := ans₀) (dAOut := P.dAOut) hSW (by pm_omega)
        rw [hExL, simulateQ_bind, simulateQ_spec_query, hEqOA]
        conv_rhs =>
          change simAns (query (spec := unifSpec + primSpec) (.inl (c_A.data.regs s)) >>= fun v =>
            stage1Run P R wire (clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A (c_A_next v))) (c_L.data.regs regStage) snap_R)
          rw [simulateQ_bind, simulateQ_HasQuery_query]
        dsimp only [restrictAnsAt]; refine CoupPure.query_inl (c_A.data.regs s) _ _ fun v => ?_
        obtain ⟨hpcV, hRegsAV, hFrAV, hMemEqV, htLV, hqLV, htcLV⟩ := hNextProps v
        obtain ⟨htAV, hqAV⟩ := hTimeQNext v
        obtain ⟨hStg, hCap0, hCore'⟩ :=
          hInv.core.of_randStep hpA htA1 hSW v (hHaltsNext v) hpcV hRegsAV hFrAV hMemEqV htcLV
        rw [← hStg]
        exact ih (c_A_next v) (c_L_next v) snap_R rem tUsed qUsed
          { core := hCore', loop_R := by rw [hStg]; exact hInv.loop_R,
            stg_sum := by rw [hqAV, hStg]; exact hInv.stg_sum,
            qcap_sum := by rw [hqLV, hCap0]; exact hInv.qcap_sum,
            t_unif := by rw [hStg]; exact hInv.t_unif, q_unif := by rw [hStg]; exact hInv.q_unif,
            t_split := hInv.t_split, q_split := hInv.q_split,
            time_L := by rw [htLV, htAV, hStg]; have := hInv.time_L; pm_omega,
            cap_all := fun x₂ => by
              rw [hStg, hCap0]; have hCx := hInv.cap_all x₂; rw [hEqOA] at hCx
              change IsQueryBoundP (simAns ((query (spec := unifSpec + primSpec) (.inl (c_A.data.regs s)) >>= _) >>= _)) _ _ at hCx
              rw [bind_assoc] at hCx; exact cap_inl_query_unwrap hCx v }
      · have hStgPos : 0 < c_L.data.regs regStage := by have := hInv.stg_sum; pm_omega
        obtain ⟨stg', hStgSucc⟩ : ∃ stg', c_L.data.regs regStage = stg' + 1 := ⟨c_L.data.regs regStage - 1, by pm_omega⟩
        let k_kind : Fin 2 := ⟨wire.game.kind gq, hW.kind_lt gq⟩
        have hQP := prep_querySite hL hW hInv.core hpA hPreT hFitQ hDecQ hShortStep
        have hStepFuelU := stepFuel_le_unif P.w R.tPre R.tPreK wire.game gq
        have hm1Le : P.qFuel₁ - c_L.data.regs regStage + 1 ≤ P.qFuel₁ := by have := hInv.stg_sum; pm_omega
        obtain ⟨htPotStep, hqPotStep⟩ := pot_step_gen (qPreK := qPreK) (qPostK := qPostK) (k := k_kind)
          R.tPre R.tPreK qPreK Rk2.1 (fun _ => Nat.le_max_left _ _) (fun _ => Nat.le_max_left _ _) rfl
          (by rw [hW.encQ_eq]; exact hQP.qLenEnc) hQP.kPos
        have hPreBudget := stage1_budget_step (nw := 0) hL hSB hInv hm1Le hStepFuelU htPotStep hqPotStep le_rfl le_rfl (Nat.zero_le _)
        have hPreOv : (P.qFuel₁ - c_L.data.regs regStage + 1) * (85 * P.nIO) + 20 * P.nIO ≤
            120 * ((P.qFuel₁ + 1) * (P.nIO + 1)) := linkOv_bound hm1Le (by decide)
        have hPreExpand : (P.qFuel₁ - c_L.data.regs regStage + 1) * (85 * P.nIO) =
            (P.qFuel₁ - c_L.data.regs regStage) * (85 * P.nIO) + 85 * P.nIO := by ring
        have hLoopSucc := hInv.loop_R; rw [hStgSucc] at hLoopSucc
        let k_cont : G.Range gq → OracleComp (unifSpec + G) Bool := fun a =>
          clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A
            (nextAdvCfg P.w c_A ptr len outR outLen gq (if (BitCodec.encode a).length ≤ P.n then a else ans₀ gq)))
        let branchPre : List Bool × RAMSnapshot R.r → OracleComp (unifSpec + primSpec) (Ch × RAMTransducerMid G Bool R.r) := fun p =>
          match p.1 with
          | true :: chBits => pure (wire.cCh.decodeOut chBits, .paused gq p.2 k_cont)
          | false :: respBits => stage1Run P R wire (k_cont (wire.game.decR gq respBits)) stg' p.2
          | [] => stage1Run P R wire (k_cont (wire.game.decR gq [])) stg' p.2
        have hLoopInr : stage1Run P R wire (OracleComp.queryBind (.inr gq : (unifSpec + G).Domain) k_cont) (stg' + 1) snap_R =
            (evalP P.w RAMMacros.none R.handlePreP (stepFuel P.w R.tPre R.tPreK wire.game gq) snap_R (BitCodec.encode gq) >>= branchPre) :=
          (bind_congr fun ⟨_, _⟩ => rfl).trans (congrArg (· >>= branchPre) (by rw [hW.encQ_eq]))
        rw [hQP.eqOA, hStgSucc, hLoopInr]
        refine stage_queryStep false (I := { x : In₂ // (BitCodec.encode x).length ≤ P.nIO }) ⟨dIn₂, hW.dIn₂_len⟩
          (K := fun x₂ p => branchPre p >>= fun cm => R.eval2Kernel P.w RAMMacros.none wire cm.2 x₂.1 P.qFuel₂)
          hL hW hSB hInv.core hQP hStgSucc
          (by have hQF := hL.hQFuelFits; have := hInv.stg_sum; unfold Fits at hQF ⊢; pm_omega)
          hkLt hRangeIn hUnpEq hStepL
          (hLoopSucc.2 gq k_kind rfl hQP.kPos (by rw [hW.encQ_eq]; exact hQP.qLenEnc))
          (fun _ _ hp => hp.1) (by have := hInv.time_L; pm_omega)
          (fun x₂ => by have hCx := hInv.cap_all x₂; rw [hQP.eqOA, hStgSucc] at hCx; change IsQueryBoundP (simAns (stage1Run P R wire _ _ _ >>= _)) _ _ at hCx; rw [hLoopInr, bind_assoc] at hCx; exact hCx)
          (fun out_R snap_R' t_pre q_pre c_exit hE => ?_)
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hPostPre := hE.post_ok; have hOutUnp := hE.outUnp; have hWordsPre := hE.words_le
        rcases hOutCases : out_R with _ | ⟨tag, payload⟩
        · rw [hOutCases] at hPostPre; exact False.elim hPostPre.2
        · cases tag
          · rw [hOutCases] at hPostPre hOutUnp
            obtain ⟨_, hRespEnc, hLoopNext⟩ := hPostPre
            obtain ⟨hShortEff, hBitsEffEq, hAOutBank0', hFitBits, hFitOutR, htA_next, hHaltsA_next⟩ :=
              effResp_step hL hW hRespEnc hShortStep
            let a_dec := wire.game.decR gq payload
            let a_eff := if (BitCodec.encode a_dec).length ≤ P.n then a_dec else ans₀ gq
            obtain ⟨c_cont, hExCont, hpcCont, hqCont, htCont, htcCont, _, hOutLenCont, hMemContLo, hMemContBank, _, hFrCont⟩ :=
              segPostPre1_cont_exec (W := primSpec) (maxTime := T_H) hL hQP.qLenEnc hkLt
                (by rw [List.getElem?_eq_getElem hkLt, hSiteEq]) c_exit hE.pc_eq hE.sys.zero hE.sys.one
                hE.sys.w hE.aLen hE.retIdx hE.qSave hOutUnp hE.outRange
                (hE.wordsFit 0 (by
                  have h1 := unpackWords_length hwPos c_exit.data.mem (c_exit.data.regs regOutPtr) (c_exit.data.regs regOutLen)
                  rw [hOutUnp] at h1; exact wordsFor_pos hwPos (by simp at h1; pm_omega)))
                (by rw [hE.aOut]; exact hAOutBank0') (by have := hInv.time_L; have := hE.time_le; have := hE.t_le; have := hE.q_le; have := hQP.qLenEnc; pm_omega)
            rw [hExCont]; dsimp only [branchPre]
            have hStgCont : c_cont.data.regs regStage = stg' := (hFrCont regStage (by tl2c_nmem)).trans hE.stg_eq
            have hCapCont : c_cont.data.regs regCap0 = c_exit.data.regs regCap0 := hFrCont regCap0 (by tl2c_nmem)
            let c_A_cont := nextAdvCfg P.w c_A ptr len outR outLen gq a_eff
            have hKContEq : k_cont a_dec = clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A_cont) := rfl
            rw [hKContEq, ← hStgCont]
            have hSubEq : P.qFuel₁ - stg' = P.qFuel₁ - c_L.data.regs regStage + 1 := by have := hInv.stg_sum; pm_omega
            refine ih c_A_cont c_cont snap_R' (Function.update rem k_kind (rem k_kind - 1)) (tUsed + t_pre) (qUsed + q_pre)
              { core := LoopCoreInv.of_cont hpcCont hBitsEffEq (by simpa only [List.length_append] using hOutLenCont) hFrCont
                  (fun _ => by tl2c_nmem) (fun _ => by tl2c_nmem)
                  ⟨by tl2c_nmem, by tl2c_nmem, by tl2c_nmem, by tl2c_nmem, by tl2c_nmem, fun _ => by tl2c_nmem⟩
                  hE.regsA hE.aOut hE.memBank0 hMemContLo hMemContBank hHaltsA_next
                  (hQP.canonNext a_eff hShortEff hFitBits hFitOutR htA_next)
                  (rem_update_le hInv.core.rem_le k_kind) (hQP.remUpd a_dec) (hQP.fitUpd a_dec)
                  hE.fits hE.sys (tc_sub_step htcCont hE.tc_sub),
                loop_R := by rw [hStgCont]; exact hLoopNext,
                stg_sum := by dsimp [c_A_cont, nextAdvCfg]; rw [hStgCont]; have := hInv.stg_sum; pm_omega,
                qcap_sum := by rw [hqCont, hCapCont, hE.qcap_eq]; exact hInv.qcap_sum,
                t_unif := by rw [hStgCont, hSubEq, Nat.add_mul, Nat.one_mul]; have := hInv.t_unif; have := hE.t_le; pm_omega,
                q_unif := by rw [hStgCont, hSubEq, Nat.add_mul, Nat.one_mul]; have := fin2_le_max qPreK k_kind; have := hInv.q_unif; have := hE.q_le; pm_omega,
                t_split := by have := hInv.t_split; have := hE.t_le; pm_omega,
                q_split := by have := hInv.q_split; have := hE.q_le; pm_omega,
                time_L := by rw [hStgCont, hSubEq, Nat.add_mul, Nat.one_mul]; dsimp [c_A_cont, nextAdvCfg]; have := hInv.time_L; have := hE.time_le; have := hQP.qLenEnc; pm_omega,
                cap_all := fun x₂ => by have hExX := hE.cap x₂; rw [hOutCases] at hExX; dsimp only [branchPre] at hExX; rwa [hKContEq, ← hStgCont, ← hCapCont] at hExX }
          · rw [hOutCases] at hPostPre hOutUnp hWordsPre
            obtain ⟨_, ⟨ch, tail, hDecCh, hChOK⟩, hPaused2⟩ := hPostPre; rw [hW.cCh_dec] at hDecCh
            have hOutLenEq : c_exit.data.regs regOutLen = (true :: payload).length := by
              have := unpackWords_length hwPos c_exit.data.mem (c_exit.data.regs regOutPtr) (c_exit.data.regs regOutLen)
              rw [hOutUnp] at this; exact this.symm
            have hPauseBudget := stage1_budget_step (nw := wordsFor P.w (c_exit.data.regs regOutLen))
              hL hSB hInv hm1Le hStepFuelU htPotStep hqPotStep hE.t_le hE.q_le (by rw [hOutLenEq]; pm_omega)
            have hFitOutLen : Fits P.w (c_exit.data.regs regOutLen) := by
              unfold Fits; by_cases h0 : c_exit.data.regs regOutLen = 0
              · rw [h0]; exact Nat.two_pow_pos P.w
              · have hWLe : c_exit.data.regs regOutLen ≤ P.w * wordsFor P.w (c_exit.data.regs regOutLen) := by
                  unfold wordsFor; rw [ite_eq_right_iff.2 fun h => by pm_omega]
                  have := Nat.div_add_mod (c_exit.data.regs regOutLen + P.w - 1) P.w
                  have := Nat.mod_lt (c_exit.data.regs regOutLen + P.w - 1) hwPos; pm_omega
                have := Nat.mul_le_mul_left P.w (show wordsFor P.w (c_exit.data.regs regOutLen) ≤ T_H by
                  have := hInv.time_L; have := hE.time_le; have := hE.t_le; have := hE.q_le; have := hQP.qLenEnc; pm_omega)
                pm_omega
            obtain ⟨c_end, m_mid, hExPause, hqPause, htPause, htcPause, hPaused1, hMemPause, hMidLo, hMidHi, hFrPause⟩ :=
              segPostPre1_pause_exec (W := primSpec) (maxTime := T_H) hL c_exit hE.pc_eq hE.sys.zero
                hE.sys.one hE.sys.w hFitOutLen hOutUnp hE.outRange hE.wordsFit
                (by have := hInv.time_L; have := hE.time_le; have := hQP.qLenEnc; pm_omega)
            rw [hExPause]; dsimp only [branchPre]; rw [simulateQ_pure, simulateQ_pure]; refine CoupPure.pure ?_
            have hCapPause : c_end.data.regs regCap0 = c_exit.data.regs regCap0 := hFrPause regCap0 (by tl2c_nmem)
            have hQSumPause : c_end.queries + c_end.data.regs regCap0 = min (P.caps₁ 0) (2 ^ P.w - 1) := by
              rw [hqPause, hCapPause, hE.qcap_eq]; exact hInv.qcap_sum
            have hTcPauseAll : c_end.touched ⊆ Finset.Ico 0 P.memTop := tc_sub_step htcPause hE.tc_sub
            exact ⟨payload, c_end, rfl, by have := hInv.time_L; have := hE.time_le; have := hQP.qLenEnc; pm_omega,
              by have := Nat.min_le_left (P.caps₁ 0) (2 ^ P.w - 1); pm_omega, hTcPauseAll,
              ⟨ch, tail, hDecCh, by rw [hW.cCh_decOut]; simp [decodeOrDefault, hDecCh], hChOK⟩,
              { tc_sub := hTcPauseAll, paused_one := hPaused1, cap0_le := by dsimp only; pm_omega,
                fits_R := hE.fits, regs_R := fun i => (hFrPause (fR i) (by tl2c_nmem)).trans (hE.sys.regsR i),
                witness := ⟨m_mid, fuel_A, siteIdx, c_A, ptr, len, outR, outLen,
                  Function.update rem k_kind (rem k_kind - 1), hMemPause,
                  fun a ha => (hMidLo (P.bankBase + a) (by dsimp [Link2Params.ioOutBase]; pm_omega)).trans (hE.sys.memR a ha),
                  fun j => (hFrPause (embA2 j) (by tl2c_nmem)).trans (hE.regsA j),
                  fun a ha => (hMidLo a (by dsimp [Link2Params.ioOutBase]; pm_omega)).trans (hE.memBank0 a ha),
                  (hFrPause regALen (by tl2c_nmem)).trans hE.aLen, (hFrPause regAOut (by tl2c_nmem)).trans hE.aOut,
                  (hFrPause regRetIdx (by tl2c_nmem)).trans hE.retIdx,
                  (unpackWords_congr P.w _ _ fun q _ => hMidHi (P.qSaveBase + q) (by pm_omega)).trans hE.qSave,
                  hQP.qLenEnc, hkLt, by rw [List.getElem?_eq_getElem hkLt, hSiteEq], hqALt,
                  fun ans hShort => let ⟨h1, h2, h3, h4, h5⟩ := hShortStep ans hShort
                    ⟨h1, h2, h3, h4, h5, hQP.canonNext ans hShort h1 h2 h3⟩,
                  rfl, rem_update_le hInv.core.rem_le k_kind, fun a => ⟨hQP.remUpd a, hQP.fitUpd a⟩, hPaused2⟩,
                eval2_cap := fun x₂ hx₂ => by rw [hCapPause]; have hExX := hE.cap ⟨x₂, hx₂⟩; rw [hOutCases] at hExX; simpa [branchPre] using hExX }⟩
      · obtain ⟨b, rem_b, hDecB⟩ := hPostA
        have hPureB := clampAdvComp_haltSite (n := P.n) (ans₀ := ans₀) (dAOut := P.dAOut) hSW (by pm_omega) hDecB
        have hBudgetCD := hB0 le_rfl le_rfl
        obtain ⟨c_h, hExH, hpcH, hmemH, hqH, htcH, htH, hAPtrH, hALenH, hFrH⟩ := hStepL (by have := hInv.time_L; pm_omega)
        have hCDHalts := match c_L.data.regs regStage, hInv.loop_R with | 0, h => h b (hW.cAOut_len hL b) | _ + 1, h => h.1 b (hW.cAOut_len hL b)
        have hEncBEq : wire.cAOut.encode b = BitCodec.encode b := by rw [hW.cAOut_eq]; rfl
        obtain ⟨c_R0, hLoadR0, hcR0_t, hcR0_q, hRunCD⟩ :=
          ramPhaseHaltsAt_to_ramRunHaltsAt primSpec hwPos shortAnsNonemptyAt_pqPrim hCDHalts
            (fun _ _ hp a ha => lt_trans (hp.1 a ha) hSB.hSpaceLtBank)
        have hLoadR0' : ramLoad P.w snap_R (BitCodec.encode b) = some c_R0 := by rwa [← hEncBEq]
        have hSysH : SysBankInv P R snap_R c_h :=
          sysBankInv_of_fr hInv.core.sys hFrH (fun _ _ => by rw [hmemH])
        obtain ⟨c_cd, hExCD, hpcCD, hqCD, htCD, htcCD, hRelCD, hBSaveCD, _, _, hFrCD⟩ :=
          segHPre1_exec (W := primSpec) (maxTime := T_H) hL hLoadR0' c_h hpcH
            hSysH.zero hSysH.one hSysH.bank hSysH.bankSz hSysH.caps hSysH.regsR hSysH.memR
            (by rw [hAPtrH]; exact aPtr_lt_of_halt hwPos hUnpL hDecB hRangeIn)
            (by rw [hmemH, hAPtrH, hALenH, hUnpL]; exact hDecB) (by have := hInv.time_L; pm_omega)
        rw [hExH, hExCD, hPureB]
        have hLoopPureEq : stage1Run P R wire (.pure b) (c_L.data.regs regStage) snap_R =
            (evalP P.w RAMMacros.none R.chDoneP R.tCD snap_R (BitCodec.encode b) >>= fun p =>
              pure (wire.cCh.decodeOut p.1, RAMTransducerMid.done b p.2)) := by rw [← hEncBEq]; rfl
        rw [hLoopPureEq]
        have hCapCD : c_cd.data.regs regCap0 = c_L.data.regs regCap0 := (hFrCD _ (by tl2c_nmem)).trans (hFrH _ (by tl2c_nmem))
        refine relocPhase_coup_step (I := { x : In₂ // (BitCodec.encode x).length ≤ P.nIO }) ⟨dIn₂, hW.dIn₂_len⟩
          (K := fun x₂ p => R.eval2Kernel P.w RAMMacros.none wire (.done b p.2) x₂.1 P.qFuel₂)
          hL (by rw [hL.hMode1] at hProgCD; exact hProgCD) hInv.core.fits_R hLoadR0' hcR0_t hcR0_q
          hRunCD hRelCD hpcCD (by have := hInv.time_L; pm_omega)
          (fun x₂ => by have hCx := hInv.cap_all x₂; rw [hPureB] at hCx; change IsQueryBoundP (simAns (stage1Run P R wire (.pure b) _ _ >>= _)) _ _ at hCx; rw [hLoopPureEq, bind_assoc] at hCx; simp only [pure_bind] at hCx; rwa [hCapCD])
          (fun out_R snap_R' t_cd q_cd c_exit hpcEx htCD_le hqCD_le hPostCD _ hFitsEnd hRegsEnd
            hMemEnd _ _ _ _ _ _ hOutUnp hOutRange hTEx hqEx hQCapEx hTcEx hMemOutEx _ hCapEx => ?_)
        obtain ⟨c_end, hExEnd, hqEnd, htEnd, htcEnd, hPaused0, hmemEnd, hFrEnd⟩ :=
          chDoneExit1_exec (W := primSpec) (maxTime := T_H) hL c_exit hpcEx hOutUnp hOutRange (by have := hInv.time_L; pm_omega)
        rw [hExEnd, simulateQ_pure, simulateQ_pure]; refine CoupPure.pure ?_
        obtain ⟨_, ⟨ch, tail, hDecCh, hChOK⟩, hDone2⟩ := hPostCD; rw [hW.cCh_dec] at hDecCh
        have hCapEnd : c_end.data.regs regCap0 = c_exit.data.regs regCap0 := hFrEnd _ (sysReg_ne (by decide))
        have hQSumEnd : c_end.queries + c_end.data.regs regCap0 = min (P.caps₁ 0) (2 ^ P.w - 1) := by
          rw [hqEnd, hCapEnd, hQCapEx, hqCD, hqH, hCapCD]; exact hInv.qcap_sum
        have hTcAll : c_end.touched ⊆ Finset.Ico 0 P.memTop :=
          tc_sub_step htcEnd (tc_sub_step hTcEx (tc_sub_step htcCD (htcH ▸ hInv.core.tc_sub)))
        exact ⟨out_R, c_end, rfl, by have := hInv.time_L; pm_omega,
          by have := Nat.min_le_left (P.caps₁ 0) (2 ^ P.w - 1); pm_omega, hTcAll,
          ⟨ch, tail, hDecCh, by rw [hW.cCh_decOut]; simp [decodeOrDefault, hDecCh], hChOK⟩,
          { tc_sub := hTcAll, paused_zero := hPaused0, cap0_le := by dsimp only; pm_omega,
            bSave_ok := by rw [hmemEnd]; exact (unpackWords_congr P.w _ _ fun q _ => hMemOutEx (P.bSaveBase + q) (Or.inr (by have := (params_geom P).2.2.2.2.2.2.1; pm_omega))).trans hBSaveCD,
            fits_R := hFitsEnd, regs_R := fun i => (hFrEnd _ (sysReg_ne_fR 21 (by decide) i).symm).trans (hRegsEnd i),
            mem_R := fun a ha => by rw [hmemEnd]; exact hMemEnd a ha, done_halts := hDone2,
            eval2_cap := fun x₂ hx₂ => by rw [hCapEnd]; exact hCapEx ⟨x₂, hx₂⟩ }⟩

private theorem stage2_loop_coup (Rk2 : R.tPreK.length = 2 ∧ R.tPostK.length = 2)
    (hL : PrimLink2Layout P p_A) (hW : TwoStageNativeWire P wire dCh dOut dIn₂ ans₀)
    (hSB : PrimStepBudget wire.game R P.w P.n P.nIO T_A T_H P.bankSize P.qFuel₁ counts
      qInit qCD qRes qFin qPreK qPostK S_R)
    {x₂ : In₂} (hx₂ : (BitCodec.encode x₂).length ≤ P.nIO) :
    ∀ (fuel_A : ℕ) (c_A : RAMCfg r_A) (c_L : RAMCfg (linkRegs R.r (r_A + 2)))
      (snap_R : RAMSnapshot R.r) (rem : Fin 2 → ℕ) (tUsed qUsed : ℕ),
      Stage2LoopInv P R p_A T_A Sp_A counts wire ans₀ qInit qCD qRes qFin S_R
        qPreK qPostK x₂ fuel_A c_A c_L snap_R rem tUsed qUsed →
      CoupPure (Stage2ExitRel P R r_A T_H)
        (simAns (ramExec (spec := primSpec) P.w (linkProg2 P R p_A) T_H c_L))
        (simAns (stage2Run P R wire x₂ (clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A))
          (c_L.data.regs regStage) snap_R)) := by
  intro fuel_A; induction fuel_A with
  | zero => intro _ _ _ _ _ _ hInv; exact False.elim hInv.core.halts_A
  | succ fuel_A ih =>
      intro c_A c_L snap_R rem tUsed qUsed hInv
      have hwPos : 0 < P.w := by have := hL.hw64; pm_omega
      obtain ⟨hnIO_num, _, hw192, hnIO_ge⟩ := nIO_pos_large hL
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hAdvUnit, _⟩ := linkProg2_segments P R p_A
      have hmLe : P.qFuel₂ - c_L.data.regs regStage ≤ P.qFuel₁ := by rw [← hL.hQFuelEq]; exact Nat.sub_le _ _
      have hB0 : ∀ {dt dq}, dt ≤ R.tFin → dq ≤ qFin →
          T_A + 2 * (tUsed + dt) + 16 * (qUsed + dq) + (17 * (0 / 2) - 0) +
            120 * ((P.qFuel₁ + 1) * (P.nIO + 1)) ≤ T_H := fun hdt hdq =>
        stage_time_bound_apply hL hSB
          (by have := hInv.t_unif; have := Nat.mul_le_mul hmLe (Nat.le_max_right R.tPre R.tPost); pm_omega)
          (by have := hInv.q_unif; have := Nat.mul_le_mul_right (max (qPostK 0) (qPostK 1)) hmLe; pm_omega)
          (Nat.zero_le _) (by have := hInv.t_split; pm_omega) (by have := hInv.q_split; pm_omega) (Nat.zero_le _)
      have hIdleBudget := hB0 (Nat.zero_le _) (Nat.zero_le _)
      have hIdleOv : (P.qFuel₂ - c_L.data.regs regStage) * (85 * P.nIO) + 100 * P.nIO ≤
          120 * ((P.qFuel₁ + 1) * (P.nIO + 1)) := linkOv_bound hmLe (by decide)
      have hX2Ge := (params_geom P).2.2.2.1
      rcases adv_step_classify_at G primSpec embA2 embA2_injective regAPtr regALen regAOut regRetIdx
          regTmp1 regSrcB (embA2_nodup R.r r_A) embA2_disj_stubRegs (addrBound := P.bankBase)
          (maxTime_L := T_H) hAdvUnit hInv.core.halts_A hInv.core.pc_eq hInv.core.regs_A
          hInv.core.mem_A with
        ⟨c_A', hSW, hHalts', htA', hqA', hStepL⟩ |
        ⟨d, s, c_A_next, hpA, htA1, hSW, hHaltsNext, hTimeQNext, hStepL⟩ |
        ⟨ptr, len, outR, outLen, siteIdx, gq, rem_q, hpA, ⟨hkLt, hSiteEq⟩, hqALt, hPreT,
          hFitQ, hRangeIn, hUnpEq, hDecQ, hShortStep, hStepL⟩ |
        ⟨ptr, len, outBits, c_A', _, hSW, _, hUnpL, hPreT, _, hRangeIn, hPostA, hStepL⟩
      · have hcA_lt : c_A.time < T_A := by
          cases fuel_A with | zero => exact False.elim hHalts' | succ _ => have := hHalts'.1; pm_omega
        obtain ⟨c_L', hExL, hpcL', hRegsA', hFrA', hMemA', hMemHi', htL', hqL', htcL'⟩ :=
          hStepL (by have := hInv.time_L; pm_omega)
        obtain ⟨hEqOA, hStg, hCap0, hCore'⟩ :=
          hInv.core.of_detStep hSW hcA_lt hHalts' hpcL' hRegsA' hFrA' hMemA' hMemHi' htcL'
        rw [hExL, hEqOA, ← hStg]
        exact ih c_A' c_L' snap_R rem tUsed qUsed
          { core := hCore', loop_R := by rw [hStg]; exact hInv.loop_R,
            x2Len_ok := (hMemHi' P.x2SaveBase hX2Ge).trans hInv.x2Len_ok,
            x2Unp_ok := (unpackWords_congr P.w _ _ fun q _ => hMemHi' (P.x2SaveBase + 1 + q) (by pm_omega)).trans hInv.x2Unp_ok,
            stg_le := by rw [hStg]; exact hInv.stg_le, stg_qA := by rw [hqA', hStg]; exact hInv.stg_qA,
            qcap_le := by rw [hqL', hCap0]; exact hInv.qcap_le,
            t_unif := by rw [hStg]; exact hInv.t_unif, q_unif := by rw [hStg]; exact hInv.q_unif,
            t_split := hInv.t_split, q_split := hInv.q_split,
            time_L := by rw [htL', htA', hStg]; have := hInv.time_L; pm_omega,
            cap_rem := by rw [hStg, hCap0, ← hEqOA]; exact hInv.cap_rem }
      · obtain ⟨c_L_next, hExL, hNextProps⟩ := hStepL (by have := hInv.time_L; pm_omega)
        have hEqOA := clampAdvComp_randStep (n := P.n) (ans₀ := ans₀) (dAOut := P.dAOut) hSW (by pm_omega)
        rw [hExL, simulateQ_bind, simulateQ_spec_query, hEqOA]
        conv_rhs =>
          change simAns ((query (spec := unifSpec + primSpec) (.inl (c_A.data.regs s)) >>= fun v =>
            runRAMHandleLoop (W_chal := primSpec) P.w RAMMacros.none R.handlePostP (stepFuel P.w R.tPost R.tPostK wire.game)
              wire.game wire.cAOut (clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A (c_A_next v)))
              (c_L.data.regs regStage) snap_R) >>= fun bs =>
            evalP P.w RAMMacros.none R.finishP R.tFin bs.2 (wire.cAOut.encode bs.1 ++ wire.cIn₂.encode x₂) >>= fun p => pure (wire.cOut.decodeOut p.1))
          rw [bind_assoc, simulateQ_bind, simulateQ_HasQuery_query]
        dsimp only [restrictAnsAt]; refine CoupPure.query_inl (c_A.data.regs s) _ _ fun v => ?_
        obtain ⟨hpcV, hRegsAV, hFrAV, hMemEqV, htLV, hqLV, htcLV⟩ := hNextProps v
        obtain ⟨htAV, hqAV⟩ := hTimeQNext v
        obtain ⟨hStg, hCap0, hCore'⟩ :=
          hInv.core.of_randStep hpA htA1 hSW v (hHaltsNext v) hpcV hRegsAV hFrAV hMemEqV htcLV
        rw [← hStg]
        exact ih (c_A_next v) (c_L_next v) snap_R rem tUsed qUsed
          { core := hCore', loop_R := by rw [hStg]; exact hInv.loop_R,
            x2Len_ok := by rw [hMemEqV]; exact hInv.x2Len_ok, x2Unp_ok := by rw [hMemEqV]; exact hInv.x2Unp_ok,
            stg_le := by rw [hStg]; exact hInv.stg_le, stg_qA := by rw [hqAV, hStg]; exact hInv.stg_qA,
            qcap_le := by rw [hqLV, hCap0]; exact hInv.qcap_le,
            t_unif := by rw [hStg]; exact hInv.t_unif, q_unif := by rw [hStg]; exact hInv.q_unif,
            t_split := hInv.t_split, q_split := hInv.q_split,
            time_L := by rw [htLV, htAV, hStg]; have := hInv.time_L; pm_omega,
            cap_rem := by
              rw [hStg, hCap0]; have hCx := hInv.cap_rem; rw [hEqOA] at hCx
              change IsQueryBoundP (simAns ((query (spec := unifSpec + primSpec) (.inl (c_A.data.regs s)) >>= _) >>= _)) _ _ at hCx
              rw [bind_assoc] at hCx; exact cap_inl_query_unwrap hCx v }
      · have hStgPos : 0 < c_L.data.regs regStage := by have := hInv.stg_le; have := hInv.stg_qA; have := hL.hQFuelEq; pm_omega
        obtain ⟨stg', hStgSucc⟩ : ∃ stg', c_L.data.regs regStage = stg' + 1 := ⟨c_L.data.regs regStage - 1, by pm_omega⟩
        let k_kind : Fin 2 := ⟨wire.game.kind gq, hW.kind_lt gq⟩
        have hQP := prep_querySite hL hW hInv.core hpA hPreT hFitQ hDecQ hShortStep
        have hStepFuelU := stepFuel_le_unif P.w R.tPost R.tPostK wire.game gq
        have hm1Le : P.qFuel₂ - c_L.data.regs regStage + 1 ≤ P.qFuel₁ := by have := hInv.stg_le; have := hInv.stg_qA; have := hL.hQFuelEq; pm_omega
        have hkMax := fin2_le_max qPostK k_kind
        obtain ⟨htPotStep, hqPotStep⟩ := pot_step_gen (qPreK := qPreK) (qPostK := qPostK) (k := k_kind)
          R.tPost R.tPostK qPostK Rk2.2 (fun _ => Nat.le_max_right _ _) (fun _ => Nat.le_max_right _ _) rfl
          (by rw [hW.encQ_eq]; exact hQP.qLenEnc) hQP.kPos
        have hPostBudget : T_A + 2 * (tUsed + stepFuel P.w R.tPost R.tPostK wire.game gq) +
            16 * (qUsed + qPostK k_kind) + (17 * (0 / 2) - 0) + 120 * ((P.qFuel₁ + 1) * (P.nIO + 1)) ≤ T_H :=
          stage_time_bound_apply hL hSB
            (by have := hInv.t_unif; have h2 := Nat.mul_le_mul hm1Le (Nat.le_max_right R.tPre R.tPost); rw [Nat.add_mul, Nat.one_mul] at h2; pm_omega)
            (by have := hInv.q_unif; have h2 := Nat.mul_le_mul_right (max (qPostK 0) (qPostK 1)) hm1Le; rw [Nat.add_mul, Nat.one_mul] at h2; pm_omega)
            (Nat.zero_le _) (by have := hInv.t_split; pm_omega) (by have := hInv.q_split; pm_omega) (Nat.zero_le _)
        have hPostOv : (P.qFuel₂ - c_L.data.regs regStage + 1) * (85 * P.nIO) + 78 * P.nIO ≤
            120 * ((P.qFuel₁ + 1) * (P.nIO + 1)) := linkOv_bound hm1Le (by decide)
        have hPostExpand : (P.qFuel₂ - c_L.data.regs regStage + 1) * (85 * P.nIO) =
            (P.qFuel₂ - c_L.data.regs regStage) * (85 * P.nIO) + 85 * P.nIO := by ring
        have hLoopSucc := hInv.loop_R; rw [hStgSucc] at hLoopSucc
        let k_cont : G.Range gq → OracleComp (unifSpec + G) Bool := fun a =>
          clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A
            (nextAdvCfg P.w c_A ptr len outR outLen gq (if (BitCodec.encode a).length ≤ P.n then a else ans₀ gq)))
        let contPost : List Bool × RAMSnapshot R.r → OracleComp (unifSpec + primSpec) Out := fun p =>
          stage2Run P R wire x₂ (k_cont (wire.game.decR gq p.1)) stg' p.2
        have hLoopInr : stage2Run P R wire x₂ (OracleComp.queryBind (.inr gq : (unifSpec + G).Domain) k_cont) (stg' + 1) snap_R =
            (evalP P.w RAMMacros.none R.handlePostP (stepFuel P.w R.tPost R.tPostK wire.game gq) snap_R (BitCodec.encode gq) >>= contPost) := by
          change (evalP P.w RAMMacros.none R.handlePostP (stepFuel P.w R.tPost R.tPostK wire.game gq) snap_R (wire.game.encQ gq) >>= _) >>= _ = _
          rw [bind_assoc]; congr 1; rw [hW.encQ_eq]
        rw [hQP.eqOA, hStgSucc, hLoopInr]
        refine stage_queryStep true (I := Unit) () (K := fun _ => contPost) hL hW hSB hInv.core hQP hStgSucc
          (by have hQF := hL.hQFuelFits; have := hInv.stg_le; have := hL.hQFuelEq; unfold Fits at hQF ⊢; pm_omega)
          hkLt hRangeIn hUnpEq hStepL
          (hLoopSucc.2 gq k_kind rfl hQP.kPos (by rw [hW.encQ_eq]; exact hQP.qLenEnc))
          (fun _ _ hp => hp.1) (by have := hInv.time_L; pm_omega)
          (fun _ => by have hCx := hInv.cap_rem; rw [hQP.eqOA, hStgSucc] at hCx; change IsQueryBoundP (simAns (stage2Run P R wire x₂ _ _ _)) _ _ at hCx; rw [hLoopInr] at hCx; exact hCx)
          (fun respBits snap_R' t_post q_post c_exit hE => ?_)
        simp only [↓reduceIte]
        obtain ⟨_, hRespEnc, hLoopNext⟩ := hE.post_ok
        obtain ⟨hShortEff, hBitsEffEq, hAOutBank0', hFitBits, hFitOutR, htA_next, hHaltsA_next⟩ :=
          effResp_step hL hW hRespEnc hShortStep
        let a_dec := wire.game.decR gq respBits
        let a_eff := if (BitCodec.encode a_dec).length ≤ P.n then a_dec else ans₀ gq
        obtain ⟨c_cont, hExCont, hpcCont, hqCont, htCont, htcCont, hStgCont, hOutLenCont,
            hMemContLo, hMemContBank, hMemContHi, hFrCont⟩ :=
          segPostStage2_exec (W := primSpec) (maxTime := T_H) true hL hQP.qLenEnc hkLt
            (by rw [List.getElem?_eq_getElem hkLt, hSiteEq]) c_exit hE.pc_eq hE.sys.zero hE.sys.one
            hE.sys.w hE.aLen hE.retIdx hE.qSave hE.outUnp hE.outRange
            (by rw [hE.aOut]; exact hAOutBank0') (by simp only [↓reduceIte]; have := hInv.time_L; have := hE.time_le; have := hE.t_le; have := hE.q_le; have := hQP.qLenEnc; pm_omega)
        simp only [↓reduceIte] at htCont hStgCont hFrCont
        rw [hExCont]; dsimp only [contPost]
        have hStgCont' : c_cont.data.regs regStage = stg' := hStgCont.trans hE.stg_eq
        have hCapCont : c_cont.data.regs regCap0 = c_exit.data.regs regCap0 := hFrCont regCap0 (by tl2c_nmem)
        let c_A_cont := nextAdvCfg P.w c_A ptr len outR outLen gq a_eff
        have hKContEq : k_cont a_dec = clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A_cont) := rfl
        rw [hKContEq, ← hStgCont']
        have ⟨_, _, _, _, _, hX2QSave, _, _⟩ := params_geom P
        have hSubEq : P.qFuel₂ - stg' = P.qFuel₂ - c_L.data.regs regStage + 1 := by have := hInv.stg_le; pm_omega
        refine ih c_A_cont c_cont snap_R' (Function.update rem k_kind (rem k_kind - 1)) (tUsed + t_post) (qUsed + q_post)
          { core := LoopCoreInv.of_cont hpcCont hBitsEffEq (by simpa only [List.length_append] using hOutLenCont) hFrCont
              (fun _ => by tl2c_nmem) (fun _ => by tl2c_nmem)
              ⟨by tl2c_nmem, by tl2c_nmem, by tl2c_nmem, by tl2c_nmem, by tl2c_nmem, fun _ => by tl2c_nmem⟩
              hE.regsA hE.aOut hE.memBank0 hMemContLo hMemContBank hHaltsA_next
              (hQP.canonNext a_eff hShortEff hFitBits hFitOutR htA_next)
              (rem_update_le hInv.core.rem_le k_kind) (hQP.remUpd a_dec) (hQP.fitUpd a_dec)
              hE.fits hE.sys (tc_sub_step htcCont hE.tc_sub),
            loop_R := by rw [hStgCont']; exact hLoopNext,
            x2Len_ok := by rw [hMemContHi P.x2SaveBase (by pm_omega), hE.memHi P.x2SaveBase hX2QSave]; exact hInv.x2Len_ok,
            x2Unp_ok := (unpackWords_congr P.w _ _ fun q _ => by
              rw [hMemContHi (P.x2SaveBase + 1 + q) (by pm_omega), hE.memHi (P.x2SaveBase + 1 + q) (by pm_omega)]).trans hInv.x2Unp_ok,
            stg_le := by rw [hStgCont']; have := hInv.stg_le; pm_omega,
            stg_qA := by dsimp [c_A_cont, nextAdvCfg]; rw [hStgCont']; have := hInv.stg_le; have := hInv.stg_qA; pm_omega,
            qcap_le := by rw [hqCont, hCapCont, hE.qcap_eq]; exact hInv.qcap_le,
            t_unif := by rw [hStgCont', hSubEq, Nat.add_mul, Nat.one_mul]; have := hInv.t_unif; have := hE.t_le; pm_omega,
            q_unif := by rw [hStgCont', hSubEq, Nat.add_mul, Nat.one_mul]; have := hInv.q_unif; have := hE.q_le; pm_omega,
            t_split := by have := hInv.t_split; have := hE.t_le; pm_omega,
            q_split := by have := hInv.q_split; have := hE.q_le; pm_omega,
            time_L := by rw [hStgCont', hSubEq, Nat.add_mul, Nat.one_mul]; dsimp [c_A_cont, nextAdvCfg]; have := hInv.time_L; have := hE.time_le; have := hQP.qLenEnc; pm_omega,
            cap_rem := by have hExX := hE.cap (); dsimp only [contPost] at hExX; rwa [hKContEq, ← hStgCont', ← hCapCont] at hExX }
      · obtain ⟨b, rem_b, hDecB⟩ := hPostA
        have hPureB := clampAdvComp_haltSite (n := P.n) (ans₀ := ans₀) (dAOut := P.dAOut) hSW (by pm_omega) hDecB
        have hBudgetFin := hB0 le_rfl le_rfl
        obtain ⟨c_h, hExH, hpcH, hmemH, hqH, htcH, htH, hAPtrH, hALenH, hFrH⟩ := hStepL (by have := hInv.time_L; pm_omega)
        have hFinHalts := match c_L.data.regs regStage, hInv.loop_R with | 0, h => h b (hW.cAOut_len hL b) | _ + 1, h => h.1 b (hW.cAOut_len hL b)
        have hEncB2Eq : wire.cAOut.encode b ++ wire.cIn₂.encode x₂ = BitCodec.encode b ++ BitCodec.encode x₂ := by
          rw [hW.cAOut_eq, hW.cIn₂_enc]; rfl
        obtain ⟨c_R0, hLoadR0, _, _, _⟩ :=
          ramPhaseHaltsAt_to_ramRunHaltsAt primSpec hwPos shortAnsNonemptyAt_pqPrim hFinHalts
            (fun _ _ hp a ha => lt_trans (hp.1 a ha) hSB.hSpaceLtBank)
        have hLoadR0' : ramLoad P.w snap_R (BitCodec.encode b ++ BitCodec.encode x₂) = some c_R0 := by rwa [← hEncB2Eq]
        have hSysH : SysBankInv P R snap_R c_h :=
          sysBankInv_of_fr hInv.core.sys hFrH (fun _ _ => by rw [hmemH])
        obtain ⟨c_fin, hExFin, hpcFin, hqFin, htFin, htcFin, hRelFin, hFrFin⟩ :=
          segHAndFinPrep2_from_h_exec (W := primSpec) (maxTime := T_H) hL hx₂ hLoadR0' c_h hpcH
            hSysH.zero hSysH.one hSysH.w hSysH.bank hSysH.bankSz hSysH.caps hSysH.regsR hSysH.memR
            (by rw [hAPtrH]; exact aPtr_lt_of_halt hwPos hUnpL hDecB hRangeIn)
            (by rw [hmemH, hAPtrH, hALenH, hUnpL]; exact hDecB)
            (by rw [hmemH]; exact hInv.x2Len_ok) (by rw [hmemH]; exact hInv.x2Unp_ok) (by have := hInv.time_L; pm_omega)
        rw [hExH, hExFin, hPureB]
        have hLoopPureEq : stage2Run P R wire x₂ (.pure b) (c_L.data.regs regStage) snap_R =
            (evalP P.w RAMMacros.none R.finishP R.tFin snap_R (BitCodec.encode b ++ BitCodec.encode x₂) >>=
              fun p => pure (wire.cOut.decodeOut p.1)) := by rw [← hEncB2Eq]; rfl
        rw [hLoopPureEq]
        have hCapFin : c_fin.data.regs regCap0 = c_L.data.regs regCap0 := (hFrFin _ (by tl2c_nmem)).trans (hFrH _ (by tl2c_nmem))
        exact finish_exit_coup hL hW hSB hInv.core.fits_R hFinHalts hLoadR0' hRelFin hpcFin
          (tc_sub_step htcFin (htcH ▸ hInv.core.tc_sub))
          (by rw [hqFin, hqH, hCapFin]; exact hInv.qcap_le) (by have := hInv.time_L; pm_omega)
          (fun t_fin q_fin htF hqF => by have := hB0 htF hqF; have := hInv.time_L; pm_omega)
          (by have hCx := hInv.cap_rem; rw [hPureB] at hCx; change IsQueryBoundP (simAns (stage2Run P R wire x₂ (.pure b) _ _)) _ _ at hCx; rw [hLoopPureEq] at hCx; rwa [hCapFin])

/-- **Stage-1 full coupling (`stage1_exec_coup`):**
couples `evalRAMPhase ... (linkProg1 P R p_A) T_H (RAMSnapshot.empty _) (BitCodec.encode x₁)`
against `R.eval1Kernel P.w RAMMacros.none wire (fun _ => oa_C) x₁ P.qFuel₁` along
`restrictAnsAt pqPrimAnsBudget`, yielding `Stage1ExitRel`. -/
theorem stage1_exec_coup
    (Rk2 : R.tPreK.length = 2 ∧ R.tPostK.length = 2) (hL : PrimLink2Layout P p_A)
    (hW : TwoStageNativeWire P wire dCh dOut dIn₂ ans₀)
    (hSB : PrimStepBudget wire.game R P.w P.n P.nIO T_A T_H P.bankSize P.qFuel₁ counts
      qInit qCD qRes qFin qPreK qPostK S_R)
    (hWT : P.w * T_H < 2 ^ P.w)
    (hHaltsA : RAMPhaseHaltsStepAt G P.w p_A T_A P.qFuel₁ Sp_A (fun _ => P.n)
      (fun touched => ∀ a ∈ touched, a < P.bankBase)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
      (RAMSnapshot.empty r_A) (BitCodec.encode ()))
    (hCanonA : RAMPhaseCanonQueriesWhere G P.w
      (fun rawLen bs => rawLen ≤ P.n ∧ ∃ q : G.Domain, bs = BitCodec.encode q)
      p_A T_A (fun _ => P.n) (RAMSnapshot.empty r_A) (BitCodec.encode ()))
    (hChain : RAMStage1ChainHaltsByKind wire R P.w RAMMacros.none 2 P.qFuel₁ P.qFuel₂ counts
      qInit qCD qRes qFin qPreK qPostK P.n P.nIO S_R pqPrimAnsBudget pqPrimAnsBudget chOK)
    (hB_oaC : AdvGameBounded wire.game P.qFuel₁ counts P.n
      (clampGameAns P.n ans₀ (evalOracleRAM P.w RAMMacros.none p_A P.dAOut T_A ())))
    {x₁ : In₁} (hx₁ : (BitCodec.encode x₁).length ≤ P.nIO)
    (hQCapAll : ∀ x₂ : In₂, (BitCodec.encode x₂).length ≤ P.nIO →
      IsQueryBoundP (simAns do
        let (_, mid) ← R.eval1Kernel P.w RAMMacros.none wire
          (fun _ => clampGameAns P.n ans₀ (evalOracleRAM P.w RAMMacros.none p_A P.dAOut T_A ()))
          x₁ P.qFuel₁
        R.eval2Kernel P.w RAMMacros.none wire mid x₂ P.qFuel₂)
        (fun q => q.isRight = true) (P.caps₁ 0)) :
    ∃ c₀ : RAMCfg (linkRegs R.r (r_A + 2)),
      ramLoad P.w (RAMSnapshot.empty (linkRegs R.r (r_A + 2))) (BitCodec.encode x₁) = some c₀ ∧
      CoupPure (Stage1ExitRel P R p_A T_A Sp_A T_H counts wire ans₀ chOK qRes qFin S_R qPostK)
        (simAns (ramExec (spec := primSpec) P.w (linkProg1 P R p_A) T_H c₀))
        (simAns (R.eval1Kernel P.w RAMMacros.none wire
          (fun _ => clampGameAns P.n ans₀ (evalOracleRAM P.w RAMMacros.none p_A P.dAOut T_A ()))
          x₁ P.qFuel₁)) := by
  have hwPos : 0 < P.w := by have := hL.hw64; pm_omega
  obtain ⟨hnIO_num, hSaveLe, hw192, hnIO_ge⟩ := nIO_pos_large hL
  obtain ⟨c₀, hLoadL, _, _, _⟩ :=
    ramLoad_some_of_le_nIO hL (RAMSnapshot.empty (linkRegs R.r (r_A + 2))) hx₁ (by simp [RAMSnapshot.empty])
  refine ⟨c₀, hLoadL, ?_⟩
  obtain ⟨c_A₀, hLoadA₀, hRunA₀⟩ := hHaltsA
  have hCanonA₀ := hCanonA c_A₀ hLoadA₀
  have ⟨hcA₀_pc, hcA₀_t, hcA₀_q, hcA₀_regs, hcA₀_mem⟩ : c_A₀.pc = 0 ∧ c_A₀.time = 0 ∧ c_A₀.queries = 0 ∧
      (∀ j : Fin r_A, c_A₀.data.regs j = 0) ∧ (∀ a < P.bankBase, c_A₀.data.mem a = 0) := by
    unfold ramLoad at hLoadA₀; dsimp only at hLoadA₀; split_ifs at hLoadA₀; cases hLoadA₀
    refine ⟨rfl, rfl, rfl, fun _ => rfl, fun a _ => ?_⟩
    change writeWords (fun _ => 0) 0 ((BitCodec.encode ()).length :: packBits P.w (BitCodec.encode ())) a = 0
    rw [show BitCodec.encode () = [] from rfl, List.length_nil, packBits_nil]
    by_cases ha0 : a < 1
    · obtain rfl : a = 0 := Nat.lt_one_iff.1 ha0; exact NativePhaseReloc.writeWords_in _ 0 [0] 0 (by simp)
    · exact writeWords_out _ 0 [0] a (Or.inr (by simp; pm_omega))
  have hOAEq := evalOracleRAM_eq_advCompOfCfg (G := G) P.w p_A P.dAOut T_A hLoadA₀
  obtain ⟨c_R0, hLoadR0, hcR0_t, hcR0_q, hRunInit⟩ :=
    ramPhaseHaltsAt_to_ramRunHaltsAt primSpec hwPos shortAnsNonemptyAt_pqPrim
      (hChain x₁ (by rw [hW.cIn₁_enc]; exact hx₁))
      (fun _ _ hp a ha => lt_trans (hp.1 a ha) hSB.hSpaceLtBank)
  have hLoadR0' : ramLoad P.w (RAMSnapshot.empty R.r) (BitCodec.encode x₁) = some c_R0 := by rwa [← hW.cIn₁_enc]
  have hInitBudget : T_A + 2 * R.tInit + 16 * qInit + (17 * (0 / 2) - 0) +
      120 * ((P.qFuel₁ + 1) * (P.nIO + 1)) ≤ T_H :=
    stage_time_bound_apply hL hSB (by pm_omega) (by pm_omega) (Nat.zero_le _) (by pm_omega) (by pm_omega) (Nat.zero_le _)
  have hInitOv : 12 * P.nIO ≤ 120 * ((P.qFuel₁ + 1) * (P.nIO + 1)) := by nlinarith
  have hwChLe := hL.hwChLe
  obtain ⟨c_boot, hExBoot, hpcBoot, hqBoot, htBoot, htcBoot, hRelBoot, hWBoot, _, _, _, hCapBoot,
      hRegsABoot, hMemABoot, _⟩ :=
    bootAndPreInit1_exec (W := primSpec) (maxTime := T_H) hL hx₁ hLoadL hLoadR0' (by pm_omega)
  rw [hExBoot]; obtain ⟨_, _, hProgInit, _⟩ := linkProg1_segments P R p_A
  have hEval1Unf : R.eval1Kernel P.w RAMMacros.none wire
        (fun _ => clampGameAns P.n ans₀ (evalOracleRAM P.w RAMMacros.none p_A P.dAOut T_A ())) x₁ P.qFuel₁ =
      (evalP P.w RAMMacros.none R.initP R.tInit (RAMSnapshot.empty R.r) (BitCodec.encode x₁) >>= fun p₀ =>
        stage1Run P R wire (clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A₀)) P.qFuel₁ p₀.2) := by
    unfold TwoStageRAMTransducer.eval1Kernel; rw [hW.cIn₁_enc, hOAEq]
  rw [hEval1Unf]
  refine relocPhase_coup_step (I := { x : In₂ // (BitCodec.encode x).length ≤ P.nIO }) ⟨dIn₂, hW.dIn₂_len⟩
    (K := fun x₂ p₀ => stage1Run P R wire (clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A₀)) P.qFuel₁ p₀.2 >>=
      fun cm => R.eval2Kernel P.w RAMMacros.none wire cm.2 x₂.1 P.qFuel₂)
    hL (by rw [hL.hMode1] at hProgInit; exact hProgInit) (ramDataFits_empty P.w R.r) hLoadR0'
    hcR0_t hcR0_q hRunInit hRelBoot hpcBoot (by pm_omega)
    (fun x₂ => by
      rw [← bind_assoc, hCapBoot, ← hEval1Unf, hL.hQFuelEq]
      exact eval12_isQueryBoundP_min hwPos hSB hW.encQ_eq hW.kind_lt (hW.cAOut_len hL)
        (by rwa [hL.hQFuelEq] at hChain) hB_oaC (by rw [hW.cIn₁_enc]; exact hx₁)
        (by rw [hW.cIn₂_enc]; exact x₂.2) (by have h := hQCapAll x₂.1 x₂.2; rwa [hL.hQFuelEq] at h))
    (fun _ snap_R0 t_init q_init c_exit hpcEx htInit_le hqInit_le hPostInit _ hFitsR0 hRegsR0
      hMemR0 hZeroEx hOneEx hBankEx hBankSzEx hCapsEx _ _ _ hTEx _ hQCapEx hTcEx hMemOutEx hPrEx hCapEx => ?_)
  obtain ⟨c_loop, hExPostInit, hpcLoop, hmemLoop, hqLoop, htcLoop, htLoop, hStgLoop, hFrLoop⟩ :=
    segPostInit1_exec (W := primSpec) (maxTime := T_H) hL c_exit hpcEx (by pm_omega)
  rw [hExPostInit, ← hStgLoop]
  have hCapLoop : c_loop.data.regs regCap0 = c_exit.data.regs regCap0 := hFrLoop regCap0 (sysReg_ne (by decide))
  refine stage1_loop_coup Rk2 hL hW hSB hWT T_A c_A₀ c_loop snap_R0 counts t_init q_init
    { core :=
      { pc_eq := by rw [hpcLoop, hcA₀_pc, Nat.add_zero],
        regs_A := fun j => by
          rw [hFrLoop (embA2 j) (sysReg_ne_fA 5 (by decide) (Fin.castAdd 2 j)).symm,
            hPrEx (embA2 j) (isRelocPreservedReg_fA .one (Fin.castAdd 2 j)), hRegsABoot j, hcA₀_regs j],
        mem_A := fun a ha => by rw [hmemLoop, hMemOutEx a (Or.inl ha), hMemABoot a ha, hcA₀_mem a ha],
        halts_A := hRunA₀, canon_A := hCanonA₀, rem_le := fun _ => le_rfl,
        rem_qb := fun k => by rw [← hOAEq]; exact hB_oaC.2.1 k,
        fit_oa := by rw [← hOAEq]; exact hB_oaC.2.2, fits_R := hFitsR0,
        sys := ⟨(hFrLoop regZero (sysReg_ne (by decide))).trans hZeroEx,
          (hFrLoop regOne (sysReg_ne (by decide))).trans hOneEx,
          (hFrLoop regW (sysReg_ne (by decide))).trans ((hPrEx regW (isRelocPreservedReg_sys .one 2 (by decide) (by decide))).trans hWBoot),
          (hFrLoop regBank (sysReg_ne (by decide))).trans hBankEx,
          (hFrLoop regBankSz (sysReg_ne (by decide))).trans hBankSzEx,
          fun j => by rw [hFrLoop (capReg j) (capReg_ne_other_sys j 5 (by decide) (by decide))]; exact hCapsEx j,
          fun u => (hFrLoop (fR u) (sysReg_ne_fR 5 (by decide) u).symm).trans (hRegsR0 u),
          fun a ha => by rw [hmemLoop]; exact hMemR0 a ha⟩,
        tc_sub := tc_sub_step (htcLoop ▸ hTcEx) htcBoot },
      loop_R := by rw [hStgLoop]; exact hPostInit.2.2,
      stg_sum := by rw [hcA₀_q, hStgLoop, Nat.zero_add],
      qcap_sum := by rw [hqLoop, hCapLoop, hQCapEx, hqBoot, hCapBoot, Nat.zero_add],
      t_unif := by rw [hStgLoop]; pm_omega, q_unif := by rw [hStgLoop]; pm_omega,
      t_split := by pm_omega, q_split := by pm_omega,
      time_L := by rw [hStgLoop, Nat.sub_self, Nat.zero_mul, hcA₀_t]; pm_omega,
      cap_all := fun x₂ => by rw [hStgLoop, hCapLoop]; exact hCapEx x₂ }

/-- **Stage-2 full coupling (`stage2_exec_coup`):**
from any `(snap₁, mid)` satisfying `MidRel`, couples `evalRAMPhase ... (linkProg2 P R p_A) T_H snap₁
(BitCodec.encode x₂)` against `R.eval2Kernel P.w RAMMacros.none wire mid x₂ P.qFuel₂`. -/
theorem stage2_exec_coup
    (Rk2 : R.tPreK.length = 2 ∧ R.tPostK.length = 2) (hL : PrimLink2Layout P p_A)
    (hW : TwoStageNativeWire P wire dCh dOut dIn₂ ans₀)
    (hSB : PrimStepBudget wire.game R P.w P.n P.nIO T_A T_H P.bankSize P.qFuel₁ counts
      qInit qCD qRes qFin qPreK qPostK S_R)
    {snap₁ : RAMSnapshot (linkRegs R.r (r_A + 2))} {mid : RAMTransducerMid G Bool R.r}
    (hMid : MidRel P R p_A T_A Sp_A counts wire ans₀ qRes qFin S_R qPostK snap₁ mid)
    {x₂ : In₂} (hx₂ : (BitCodec.encode x₂).length ≤ P.nIO) :
    ∃ c₀ : RAMCfg (linkRegs R.r (r_A + 2)),
      ramLoad P.w snap₁ (BitCodec.encode x₂) = some c₀ ∧
      CoupPure (Stage2ExitRel P R r_A T_H)
        (simAns (ramExec (spec := primSpec) P.w (linkProg2 P R p_A) T_H c₀))
        (simAns (R.eval2Kernel P.w RAMMacros.none wire mid x₂ P.qFuel₂)) := by
  have hwPos : 0 < P.w := by have := hL.hw64; pm_omega
  obtain ⟨hnIO_num, hSaveLe, hw192, hnIO_ge⟩ := nIO_pos_large hL
  have hwOutLe := hL.hwOutLe
  obtain ⟨_, _, hProgRes, _⟩ := linkProg2_segments P R p_A
  cases mid with
  | done b snap_R =>
      obtain ⟨c₀, hLoadL, _, _, _⟩ := ramLoad_some_of_le_nIO hL snap₁ hx₂ hMid.tc_sub
      refine ⟨c₀, hLoadL, ?_⟩
      have hDoneB : ∀ {dt dq}, dt ≤ R.tFin → dq ≤ qFin →
          T_A + 2 * dt + 16 * dq + (17 * (0 / 2) - 0) + 120 * ((P.qFuel₁ + 1) * (P.nIO + 1)) ≤ T_H :=
        fun _ _ => stage_time_bound_apply hL hSB (by pm_omega) (by pm_omega) (Nat.zero_le _) (by pm_omega) (by pm_omega) (Nat.zero_le _)
      have hDoneBudget := hDoneB le_rfl le_rfl
      have hDoneOv : 30 * P.nIO ≤ 120 * ((P.qFuel₁ + 1) * (P.nIO + 1)) := by nlinarith
      obtain ⟨c_bp, hExBP, hpcBP, hqBP, htBP, htcBP, hZBP, h1BP, hWBP, hBBP, hBSzBP, hCapBP,
          hCapsBP, hRegsRBP, hMemRBP, hBSaveBP, hX2LenBP, hX2UnpBP⟩ :=
        bootAndPre2_done_exec (W := primSpec) (maxTime := T_H) hL hx₂ hLoadL hMid.paused_zero
          hMid.bSave_ok hMid.regs_R hMid.mem_R hMid.tc_sub (by pm_omega)
      have hEncB2Eq : wire.cAOut.encode b ++ wire.cIn₂.encode x₂ = BitCodec.encode b ++ BitCodec.encode x₂ := by
        rw [hW.cAOut_eq, hW.cIn₂_enc]; rfl
      have hDoneH := hMid.done_halts x₂ (by rw [hW.cIn₂_enc]; exact hx₂)
      obtain ⟨c_R0, hLoadR0, _, _, _⟩ :=
        ramPhaseHaltsAt_to_ramRunHaltsAt primSpec hwPos shortAnsNonemptyAt_pqPrim hDoneH
          (fun _ _ hp a ha => lt_trans (hp.1 a ha) hSB.hSpaceLtBank)
      have hLoadR0' : ramLoad P.w snap_R (BitCodec.encode b ++ BitCodec.encode x₂) = some c_R0 := by rwa [← hEncB2Eq]
      obtain ⟨c_fin, hExFin, hpcFin, hqFin, htFin, htcFin, hRelFin, hFrFin⟩ :=
        segFinPrep2_exec (W := primSpec) (maxTime := T_H) hL hx₂ hLoadR0' c_bp hpcBP
          hZBP h1BP hWBP hBBP hBSzBP hCapsBP hRegsRBP hMemRBP
          hBSaveBP hX2LenBP hX2UnpBP (by pm_omega)
      rw [hExBP, hExFin]
      have hCapFin : c_fin.data.regs regCap0 = snap₁.data.regs regCap0 := by
        rw [hFrFin regCap0 (by tl2c_nmem), hCapBP, show P.caps₂ 0 = P.caps₁ 0 by rw [hL.hCapsEq]]
        exact Nat.min_eq_left hMid.cap0_le
      have hEval2Eq : R.eval2Kernel P.w RAMMacros.none wire (.done b snap_R) x₂ P.qFuel₂ =
          (evalP P.w RAMMacros.none R.finishP R.tFin snap_R (BitCodec.encode b ++ BitCodec.encode x₂) >>=
            fun p => pure (wire.cOut.decodeOut p.1)) := by
        dsimp only [TwoStageRAMTransducer.eval2Kernel]; rw [hEncB2Eq]
      rw [hEval2Eq]
      exact finish_exit_coup hL hW hSB hMid.fits_R hDoneH hLoadR0' hRelFin hpcFin
        (tc_sub_step htcFin htcBP) (by rw [hqFin, hqBP, hCapFin, Nat.zero_add]; exact hMid.cap0_le)
        (by pm_omega) (fun t_fin q_fin htF hqF => by have := hDoneB htF hqF; pm_omega)
        (by have hCx := hMid.eval2_cap x₂ hx₂; rw [hEval2Eq] at hCx; rwa [hCapFin])
  | paused gq snap_R k_oa =>
      obtain ⟨c₀, hLoadL, _, _, _⟩ := ramLoad_some_of_le_nIO hL snap₁ hx₂ hMid.tc_sub
      refine ⟨c₀, hLoadL, ?_⟩
      obtain ⟨m_mid, fuel_A, siteIdx, c_A, ptr, len, outR, outLen, rem_k,
        hMemSnap1, hMemMidR, hRegsSnapA, hMemMidA, hALenSnap, hAOutSnap, hRetSnap,
        hQSaveMid, hQLenEnc, hkLt, hSiteOpt, hqALt, hShortStep, hk_oaEq, hRemLeCounts,
        hk_oaBounds, hPausedHalts⟩ := hMid.witness
      obtain ⟨c_R0, hLoadR0, hcR0_t, hcR0_q, hRunRes⟩ :=
        ramPhaseHaltsAt_to_ramRunHaltsAt primSpec hwPos shortAnsNonemptyAt_pqPrim
          (hPausedHalts x₂ (by rw [hW.cIn₂_enc]; exact hx₂))
          (fun _ _ hp a ha => lt_trans (hp.1 a ha) hSB.hSpaceLtBank)
      have hLoadR0' : ramLoad P.w snap_R (BitCodec.encode x₂) = some c_R0 := by rwa [← hW.cIn₂_enc]
      have hResBudget : T_A + 2 * R.tRes + 16 * qRes + (17 * (0 / 2) - 0) +
          120 * ((P.qFuel₁ + 1) * (P.nIO + 1)) ≤ T_H :=
        stage_time_bound_apply hL hSB (by pm_omega) (by pm_omega) (Nat.zero_le _) (by pm_omega) (by pm_omega) (Nat.zero_le _)
      have hResOv : 80 * P.nIO ≤ 120 * ((P.qFuel₁ + 1) * (P.nIO + 1)) := by nlinarith
      obtain ⟨c_bp, hExBP, hpcBP, hqBP, htBP, htcBP, hRelBP, hWBP, hCapBP, hX2LenBP, hX2UnpBP,
          hMemBPLo, hMemBPQS, hFrBP⟩ :=
        bootAndPre2_paused_exec (W := primSpec) (maxTime := T_H) hL hx₂ hLoadL hLoadR0'
          hMid.paused_one hMemSnap1 hMid.regs_R hMemMidR hMid.tc_sub (by pm_omega)
      rw [hExBP]
      have hCapBP' : c_bp.data.regs regCap0 = snap₁.data.regs regCap0 := by
        rw [hCapBP, show P.caps₂ 0 = P.caps₁ 0 by rw [hL.hCapsEq]]; exact Nat.min_eq_left hMid.cap0_le
      let contRes : List Bool × RAMSnapshot R.r → OracleComp (unifSpec + primSpec) Out := fun p =>
        stage2Run P R wire x₂ (k_oa (wire.game.decR gq p.1)) P.qFuel₂ p.2
      have hEval2Eq : R.eval2Kernel P.w RAMMacros.none wire (.paused gq snap_R k_oa) x₂ P.qFuel₂ =
          (evalP P.w RAMMacros.none R.resumeP R.tRes snap_R (BitCodec.encode x₂) >>= contRes) := by
        dsimp only [TwoStageRAMTransducer.eval2Kernel, contRes, stage2Run]; rw [hW.cIn₂_enc]
      rw [hEval2Eq]
      refine relocPhase_coup_step (I := Unit) () (K := fun _ => contRes) hL
        (by rw [hL.hMode2] at hProgRes; exact hProgRes) hMid.fits_R hLoadR0' hcR0_t hcR0_q hRunRes
        hRelBP hpcBP (by pm_omega)
        (fun _ => by have hCx := hMid.eval2_cap x₂ hx₂; rw [hEval2Eq] at hCx; rwa [hCapBP'])
        (fun respBits snap_R1 t_res q_res c_exit hpcEx htRes_le hqRes_le hPostRes _ hFitsR1
          hRegsR1 hMemR1 hZeroEx hOneEx hBankEx hBankSzEx hCapsEx _ hOutUnp hOutRange hTEx _
          hQCapEx hTcEx hMemOutEx hPrEx hCapEx => ?_)
      obtain ⟨_, hRespEnc, hLoopPost⟩ := hPostRes
      obtain ⟨hShortEff, hBitsEffEq, hAOutBank0', _, _, htA_next, hHaltsA_next⟩ :=
        effResp_step hL hW hRespEnc fun ans hS => let ⟨h1, h2, h3, h4, h5, _⟩ := hShortStep ans hS; ⟨h1, h2, h3, h4, h5⟩
      let a_dec := wire.game.decR gq respBits
      let a_eff := if (BitCodec.encode a_dec).length ≤ P.n then a_dec else ans₀ gq
      have hWEx : c_exit.data.regs regW = P.w := (hPrEx regW (isRelocPreservedReg_sys .one 2 (by decide) (by decide))).trans hWBP
      have hALenEx : c_exit.data.regs regALen = (BitCodec.encode gq).length :=
        (hPrEx regALen (isRelocPreservedReg_sys .one 11 (by decide) (by decide))).trans ((hFrBP regALen (by tl2c_nmem)).trans hALenSnap)
      have hAOutEx : c_exit.data.regs regAOut = c_A.data.regs outR :=
        (hPrEx regAOut (isRelocPreservedReg_sys .one 12 (by decide) (by decide))).trans ((hFrBP regAOut (by tl2c_nmem)).trans hAOutSnap)
      have hRetEx : c_exit.data.regs regRetIdx = siteIdx :=
        (hPrEx regRetIdx (isRelocPreservedReg_sys .one 13 (by decide) (by decide))).trans ((hFrBP regRetIdx (by tl2c_nmem)).trans hRetSnap)
      have ⟨_, _, _, _, hX2Io, hX2QSave, _, hQSaveIo⟩ := params_geom P
      have hQSaveEx : unpackWords P.w c_exit.data.mem P.qSaveBase (BitCodec.encode gq).length = BitCodec.encode gq := by
        have hWordsQ : wordsFor P.w (BitCodec.encode gq).length ≤ P.saveWords := by
          have := wordsFor_mono P.w (show (BitCodec.encode gq).length ≤ P.nIO by pm_omega); dsimp [Link2Params.saveWords]; pm_omega
        exact (unpackWords_congr P.w _ _ fun q hq => by
          rw [hMemOutEx (P.qSaveBase + q) (Or.inr (by pm_omega)), hMemBPQS (P.qSaveBase + q) (by pm_omega) (by pm_omega)]).trans hQSaveMid
      obtain ⟨c_loop, hExPostRes, hpcLoop, hqLoop, htLoop, htcLoop, hStgLoop, hOutLenLoop,
          hMemLoopLo, hMemLoopBank, hMemLoopHi, hFrLoop⟩ :=
        segPostStage2_exec (W := primSpec) (maxTime := T_H) false hL hQLenEnc hkLt hSiteOpt c_exit
          hpcEx hZeroEx hOneEx hWEx hALenEx hRetEx hQSaveEx hOutUnp hOutRange
          (by rw [hAOutEx]; exact hAOutBank0') (by simp only [Bool.false_eq_true, ↓reduceIte]; pm_omega)
      simp only [Bool.false_eq_true, ↓reduceIte] at htLoop hStgLoop hFrLoop
      rw [hExPostRes]; dsimp only [contRes]
      let c_A_res := nextAdvCfg P.w c_A ptr len outR outLen gq a_eff
      have hKOaEq : k_oa a_dec = clampGameAns P.n ans₀ (advCompOfCfg P.w p_A P.dAOut T_A c_A_res) := by rw [hk_oaEq]
      rw [hKOaEq, ← hStgLoop]
      have hCapLoop : c_loop.data.regs regCap0 = c_exit.data.regs regCap0 := hFrLoop regCap0 (by tl2c_nmem)
      have hPotMonoT : tPot R P.w P.n rem_k ≤ tPot R P.w P.n counts :=
        Nat.add_le_add (Nat.mul_le_mul_right _ (hRemLeCounts 0)) (Nat.mul_le_mul_right _ (hRemLeCounts 1))
      have hPotMonoQ : qPot qPreK qPostK rem_k ≤ qPot qPreK qPostK counts :=
        Nat.add_le_add (Nat.mul_le_mul_right _ (hRemLeCounts 0)) (Nat.mul_le_mul_right _ (hRemLeCounts 1))
      refine stage2_loop_coup Rk2 hL hW hSB hx₂ fuel_A c_A_res c_loop snap_R1 rem_k t_res q_res
        { core := LoopCoreInv.of_cont hpcLoop hBitsEffEq (by simpa only [List.length_append] using hOutLenLoop) hFrLoop
            (fun _ => by tl2c_nmem) (fun _ => by tl2c_nmem)
            ⟨by tl2c_nmem, by tl2c_nmem, by tl2c_nmem, by tl2c_nmem, by tl2c_nmem, fun _ => by tl2c_nmem⟩
            (fun j => (hPrEx (embA2 j) (isRelocPreservedReg_fA .one (Fin.castAdd 2 j))).trans
              ((hFrBP (embA2 j) (by tl2c_nmem)).trans (hRegsSnapA j)))
            hAOutEx (fun a ha => (hMemOutEx a (Or.inl ha)).trans ((hMemBPLo a ha).trans (hMemMidA a ha)))
            hMemLoopLo hMemLoopBank hHaltsA_next (hShortStep a_eff hShortEff).2.2.2.2.2 hRemLeCounts
            (fun k => by rw [← hKOaEq]; exact (hk_oaBounds a_dec).1 k)
            (by rw [← hKOaEq]; exact (hk_oaBounds a_dec).2)
            hFitsR1 ⟨hZeroEx, hOneEx, hWEx, hBankEx, hBankSzEx, hCapsEx, hRegsR1, hMemR1⟩
            (tc_sub_step htcLoop (tc_sub_step hTcEx htcBP)),
          loop_R := by rw [hStgLoop]; exact hLoopPost,
          x2Len_ok := by rw [hMemLoopHi P.x2SaveBase (by pm_omega), hMemOutEx P.x2SaveBase (Or.inr hX2Io)]; exact hX2LenBP,
          x2Unp_ok := (unpackWords_congr P.w _ _ fun q _ => by
            rw [hMemLoopHi (P.x2SaveBase + 1 + q) (by pm_omega), hMemOutEx (P.x2SaveBase + 1 + q) (Or.inr (by pm_omega))]).trans hX2UnpBP,
          stg_le := by rw [hStgLoop], stg_qA := by rw [hStgLoop, Nat.sub_self]; exact Nat.zero_le _,
          qcap_le := by rw [hqLoop, hCapLoop, hQCapEx, hqBP, hCapBP', Nat.zero_add]; exact hMid.cap0_le,
          t_unif := by rw [hStgLoop]; pm_omega, q_unif := by rw [hStgLoop]; pm_omega,
          t_split := by pm_omega, q_split := by pm_omega,
          time_L := by rw [hStgLoop, Nat.sub_self, Nat.zero_mul]; pm_omega,
          cap_rem := by have hExX := hCapEx (); dsimp only [contRes] at hExX; rwa [hKOaEq, ← hStgLoop, ← hCapLoop] at hExX }

private theorem ramPhaseHaltsStepAt_of_coup {r w T_H Q Sp : ℕ}
    {p : RAMProgram r} {snap : RAMSnapshot r} {bs : List Bool}
    {post : List Bool → RAMSnapshot r → Prop} {c₀ : RAMCfg r} {β : Type}
    {RHS : OracleComp (unifSpec + specAnsAt primSpec pqPrimAnsBudget) β}
    {Rel : Option (List Bool × RAMCfg r) → β → Prop}
    (hLoad : ramLoad w snap bs = some c₀)
    (hCoup : CoupPure Rel (simAns (ramExec (spec := primSpec) w p T_H c₀)) RHS)
    (hRel : ∀ res y, Rel res y → ∃ out_L c_end, res = some (out_L, c_end) ∧ c_end.time ≤ T_H ∧
      c_end.queries ≤ Q ∧ c_end.touched ⊆ Finset.Ico 0 Sp ∧ post out_L ⟨c_end.data, c_end.touched⟩) :
    RAMPhaseHaltsStepAt primSpec w p T_H Q Sp primAnsBudget (fun _ => True) post snap bs := by
  rw [show primAnsBudget = pqPrimAnsBudget from by funext q; cases q <;> rfl]
  refine ⟨c₀, hLoad, (np_ramRunHaltsAt_iff _ _ _ _ _ _ _ _ _ _ _).1
    (NativePhaseReloc.ramRunHaltsAt_of_supportAnsAt primSpec shortAnsNonemptyAt_pqPrim
      (fun _ _ => trivial) fun res hres => ?_)⟩
  have hres' : res ∈ support (simAns (ramExec (spec := primSpec) w p T_H c₀)) := by
    rw [← ramRunWithin_eq_ramExec w p T_H T_H c₀ (by pm_omega), ← np_restrictAnsAt_eq]; exact hres
  obtain ⟨J, hJ1, _, hJR⟩ := hCoup; rw [← hJ1, support_map, Set.mem_image] at hres'
  obtain ⟨⟨res₀, y₀⟩, hpJ, rfl⟩ := hres'
  obtain ⟨out_L, c_end, rfl, ht, hq, htc, hPost⟩ := hRel res₀ y₀ (hJR _ hpJ)
  exact ⟨out_L, c_end, rfl, ht, hq, le_trans (Finset.card_le_card htc) (by simp), hPost, trivial⟩

/-- **Combined worst-case halting theorem (`link12_haltsStepAt`):**
discharges the `halts` conjunct of `Link2ExecSound` (`Sp := P.memTop`). -/
theorem link12_haltsStepAt
    (Rk2 : R.tPreK.length = 2 ∧ R.tPostK.length = 2) (hL : PrimLink2Layout P p_A)
    (hW : TwoStageNativeWire P wire dCh dOut dIn₂ ans₀)
    (hSB : PrimStepBudget wire.game R P.w P.n P.nIO T_A T_H P.bankSize P.qFuel₁ counts
      qInit qCD qRes qFin qPreK qPostK S_R)
    (hWT : P.w * T_H < 2 ^ P.w)
    (hHaltsA : RAMPhaseHaltsStepAt G P.w p_A T_A P.qFuel₁ Sp_A (fun _ => P.n)
      (fun touched => ∀ a ∈ touched, a < P.bankBase)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
      (RAMSnapshot.empty r_A) (BitCodec.encode ()))
    (hCanonA : RAMPhaseCanonQueriesWhere G P.w
      (fun rawLen bs => rawLen ≤ P.n ∧ ∃ q : G.Domain, bs = BitCodec.encode q)
      p_A T_A (fun _ => P.n) (RAMSnapshot.empty r_A) (BitCodec.encode ()))
    (hChain : RAMStage1ChainHaltsByKind wire R P.w RAMMacros.none 2 P.qFuel₁ P.qFuel₂ counts
      qInit qCD qRes qFin qPreK qPostK P.n P.nIO S_R pqPrimAnsBudget pqPrimAnsBudget chOK)
    (hB_oaC : AdvGameBounded wire.game P.qFuel₁ counts P.n
      (clampGameAns P.n ans₀ (evalOracleRAM P.w RAMMacros.none p_A P.dAOut T_A ())))
    {x₁ : In₁} (hx₁ : (BitCodec.encode x₁).length ≤ P.nIO)
    (hQCapAll : ∀ x₂ : In₂, (BitCodec.encode x₂).length ≤ P.nIO →
      IsQueryBoundP (simAns do
        let (_, mid) ← R.eval1Kernel P.w RAMMacros.none wire
          (fun _ => clampGameAns P.n ans₀ (evalOracleRAM P.w RAMMacros.none p_A P.dAOut T_A ()))
          x₁ P.qFuel₁
        R.eval2Kernel P.w RAMMacros.none wire mid x₂ P.qFuel₂)
        (fun q => q.isRight = true) (P.caps₁ 0)) :
    RAMPhaseHaltsStepAt primSpec P.w (linkProg1 P R p_A) T_H (P.caps₁ 0) P.memTop
      primAnsBudget (fun _ => True)
      (fun out σ =>
        (∃ c rem, BitCodec.decode (α := Ch) out = some (c, rem) ∧ chOK c) ∧
        ∀ x₂ : In₂, (BitCodec.encode x₂).length ≤ P.nIO →
          RAMPhaseHaltsStepAt primSpec P.w (linkProg2 P R p_A) T_H (P.caps₁ 0) P.memTop
            primAnsBudget (fun _ => True)
            (fun out' _ => ∃ y rem, BitCodec.decode (α := Out) out' = some (y, rem))
            σ (BitCodec.encode x₂))
      (RAMSnapshot.empty _) (BitCodec.encode x₁) := by
  obtain ⟨c₀, hLoad1, hCoup1⟩ :=
    stage1_exec_coup Rk2 hL hW hSB hWT hHaltsA hCanonA hChain hB_oaC hx₁ hQCapAll
  refine ramPhaseHaltsStepAt_of_coup hLoad1 hCoup1 fun res cm
      ⟨out_L, c_end, hEq1, ht1, hq1, htc1, ⟨ch, tail, hDecCh, _, hChOK⟩, hMid⟩ =>
    ⟨out_L, c_end, hEq1, ht1, hq1, htc1, ⟨⟨ch, tail, hDecCh, hChOK⟩, fun x₂ hx₂ => ?_⟩⟩
  obtain ⟨c₀₂, hLoad2, hCoup2⟩ := stage2_exec_coup Rk2 hL hW hSB hMid hx₂
  exact ramPhaseHaltsStepAt_of_coup hLoad2 hCoup2 fun res₂ out₂
      ⟨out_L2, c_end2, hEq2, ht2, hq2, htc2, y, tail2, hDec2, _⟩ =>
    ⟨out_L2, c_end2, hEq2, ht2, hq2, htc2, ⟨y, tail2, hDec2⟩⟩

end StagesAll

/-! ## 4. Honest-`primBaseImpl` transfer (`oa_C ↔ oa`) and `unifBridge` identity -/

/-- Under `CryptoWellFormedPrimitivesδ P_prim` and `SpqrOutBounded P_prim`, every outcome in
`support (simulateQ (primBaseImpl P_prim) M)` lies in `supportHonest PrimAnsHonest M`. -/
theorem support_primBaseImpl_subset_honest {P_prim : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P_prim) (hSpqr : SpqrOutBounded P_prim)
    {α : Type} (M : OracleComp (unifSpec + primSpec) α) :
    support (simulateQ (primBaseImpl P_prim) M) ⊆ supportHonest PrimAnsHonest M := by
  induction M using OracleComp.inductionOn with
  | pure _ => simp [supportHonest]
  | query_bind i mx ih =>
      intro y hy; dsimp only [primBaseImpl] at hy; rw [simulateQ_bind] at hy
      rcases (mem_support_bind_iff _ _ _).1 hy with ⟨u, hu, hyu⟩
      dsimp only [supportHonest]; rw [simulateQ_bind, mem_support_bind_iff]
      rcases i with _ | pq
      · exact ⟨u, by simp [restrictHonest], ih u hyu⟩
      · have hQ : simulateQ (QueryImpl.ofLift unifSpec ProbComp + primImpl P_prim) (liftM ((unifSpec + primSpec).query (.inr pq))) = primImpl P_prim pq := by simp
        rw [hQ] at hu
        exact ⟨u, by rw [simulateQ_spec_query]; dsimp only [restrictHonest]; rw [support_map]; exact ⟨⟨u, ⟨P_prim, hP, ⟨hSpqr.1, hSpqr.2⟩, hu⟩⟩, by simp, rfl⟩, ih u hyu⟩

/-- `simulateQ (unifBridge W).toQueryImpl` is the identity on `OracleComp (unifSpec + W) α`. -/
theorem simulateQ_unifBridge {ι : Type} {W : OracleSpec ι} {α : Type}
    (M : OracleComp (unifSpec + W) α) : simulateQ (unifBridge W).toQueryImpl M = M := by
  induction M using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind i mx ih =>
      rw [simulateQ_bind, simulateQ_spec_query]
      rcases i with u | q <;> exact bind_congr ih

/-- Intermediate Stage-1 → Stage-2 honest coupling relation between `oa₁` (`clampGameAns`-wrapped
`evalOracleRAM`) and `oa₂` (`oa`) along `primBaseImpl P_prim`. -/
def MidHonestRel {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    {In₁ Ch In₂ Out : Type}
    (wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out)
    (R : TwoStageRAMTransducer) (w qFuel₂ n : ℕ)
    (honestIn₂ : Ch → In₂ → Prop) (ch : Ch) :
    RAMTransducerMid G Bool R.r → RAMTransducerMid G Bool R.r → Prop
  | .done b₁ s₁, .done b₂ s₂ => b₁ = b₂ ∧ s₁ = s₂
  | .paused t₁ s₁ k₁, .paused t₂ s₂ k₂ =>
      ∃ (ht : t₁ = t₂) (rem₂ : Fin 2 → ℕ),
        s₁ = s₂ ∧
        (∀ a : G.Range t₁, ShortAnsAt G (fun _ => n) t₁ a → eqOnAnsAt (spec := G) (fun _ => n) (k₁ a) (k₂ (ht ▸ a))) ∧
        (∀ a : G.Range t₂,
          (∀ k : Fin 2, IsQueryBoundP (k₂ a) (fun q => isGameKind wire.game k.val q = true) (rem₂ k)) ∧
          AllGameQueriesFit n (k₂ a)) ∧
        RAMStage2PausedHonestResp wire R w RAMMacros.none 2 qFuel₂ rem₂ n honestIn₂ PrimAnsHonest ch t₂ s₂
  | _, _ => False

section HonestAll

variable {ιG : Type} {G : OracleSpec ιG}
  [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)] [BitCodec (Σ q : G.Domain, G.Range q)]
  {In₁ Ch In₂ Out : Type} {P_prim : Primitives}
  {wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out}
  {R : TwoStageRAMTransducer} {w qFuel₂ n : ℕ} {honestIn₂ : Ch → In₂ → Prop} {chOK : Ch → Prop}

local notation "simP" => simulateQ (primBaseImpl P_prim)

private abbrev postRunH (wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out)
    (R : TwoStageRAMTransducer) (w : ℕ) (x₂ : In₂) (oa : OracleComp (unifSpec + G) Bool)
    (fuel : ℕ) (snap : RAMSnapshot R.r) : OracleComp (unifSpec + primSpec) Out :=
  runRAMHandleLoop (W_chal := primSpec) w RAMMacros.none R.handlePostP
    (stepFuel w R.tPost R.tPostK wire.game) wire.game wire.cAOut oa fuel snap >>= fun bs =>
    evalP w RAMMacros.none R.finishP R.tFin bs.2
      (wire.cAOut.encode bs.1 ++ wire.cIn₂.encode x₂) >>= fun p => pure (wire.cOut.decodeOut p.1)

private abbrev stage1RunH (wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out)
    (R : TwoStageRAMTransducer) (w : ℕ) (oa : OracleComp (unifSpec + G) Bool)
    (fuel : ℕ) (snap : RAMSnapshot R.r) : OracleComp (unifSpec + primSpec) (Ch × RAMTransducerMid G Bool R.r) :=
  runRAMStage1Loop (W_chal₁ := primSpec) w RAMMacros.none R.handlePreP
    (stepFuel w R.tPre R.tPreK wire.game) R.chDoneP R.tCD wire.game wire.cCh wire.cAOut oa fuel snap

private theorem shortAnsAt_of_resp {g : GameWireCodec G} {t : G.Domain} {respBits : List Bool}
    (hSigG : ∀ (q : G.Domain) (a : G.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q', G.Range q') = BitCodec.encode q ++ BitCodec.encode a)
    (hRespEnc : respBits = BitCodec.encode (g.decR t respBits)) (hRespLen : respBits.length ≤ n) :
    ShortAnsAt G (fun _ => n) t (g.decR t respBits) := by
  dsimp only [ShortAnsAt]; rw [hSigG, List.length_append, ← hRespEnc]; pm_omega

private theorem stage2PostLoop_honest_eq
    (hP : CryptoWellFormedPrimitivesδ P_prim) (hSpqr : SpqrOutBounded P_prim)
    (hSigG : ∀ (q : G.Domain) (a : G.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q', G.Range q') = BitCodec.encode q ++ BitCodec.encode a)
    (hEncQ : wire.game.encQ = BitCodec.encode) (hKindLt : ∀ t : G.Domain, wire.game.kind t < 2)
    (x₂ : In₂) :
    ∀ (fuel : ℕ) (oa₁ oa₂ : OracleComp (unifSpec + G) Bool) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R.r),
      eqOnAnsAt (spec := G) (fun _ => n) oa₁ oa₂ →
      (∀ k : Fin 2, IsQueryBoundP oa₂ (fun q => isGameKind wire.game k.val q = true) (rem k)) →
      AllGameQueriesFit n oa₂ →
      RAMStage2PostLoopHonestResp wire R w RAMMacros.none 2 n PrimAnsHonest fuel rem snap →
      simP (postRunH wire R w x₂ oa₁ fuel snap) = simP (postRunH wire R w x₂ oa₂ fuel snap)
  | _, .pure _, _, _, _, hEq, _, _, _ => by obtain rfl := (eqOnAnsAt_pure_left hEq).symm; rfl
  | fuel, .queryBind (.inl u) k₁, _, rem, snap, hEq, hRem, hFit, hHon => by
      obtain ⟨k₂, rfl, hK⟩ := eqOnAnsAt_queryBind_inl_left hEq
      have hStepL : ∀ k_oa : unifSpec.Range u → OracleComp (unifSpec + G) Bool,
          simP (postRunH wire R w x₂ (.queryBind (.inl u) k_oa) fuel snap) =
            ((query (spec := unifSpec) u : ProbComp (unifSpec.Range u)) >>= fun r =>
              simP (postRunH wire R w x₂ (k_oa r) fuel snap)) := fun _ => by
        change simP ((query (spec := unifSpec + primSpec) (.inl u) >>= _) >>= _) = _
        dsimp only [primBaseImpl]; rw [bind_assoc, simulateQ_bind, simulateQ_HasQuery_query]; rfl
      rw [hStepL k₁, hStepL k₂]
      exact bind_congr fun r => stage2PostLoop_honest_eq hP hSpqr hSigG hEncQ hKindLt x₂ fuel
        (k₁ r) (k₂ r) rem snap (hK r) (remInl_of_querySite rfl hRem r) (hFit r) hHon
  | 0, .queryBind (.inr _) _, _, _, _, hEq, _, _, _ => by
      obtain ⟨_, rfl, _⟩ := eqOnAnsAt_queryBind_inr_left hEq; rfl
  | fuel + 1, .queryBind (.inr t) k₁, _, rem, snap, hEq, hRem, hFit, hHon => by
      obtain ⟨k₂, rfl, hK⟩ := eqOnAnsAt_queryBind_inr_left hEq
      let k : Fin 2 := ⟨wire.game.kind t, hKindLt t⟩
      obtain ⟨hkPos, hRemNext⟩ := remUpd_of_querySite (g := wire.game) (k_kind := k) rfl rfl hRem
      have hUnf : ∀ k_oa : G.Range t → OracleComp (unifSpec + G) Bool,
          simP (postRunH wire R w x₂ (.queryBind (.inr t) k_oa) (fuel + 1) snap) =
            (simP (evalP w RAMMacros.none R.handlePostP (stepFuel w R.tPost R.tPostK wire.game t) snap
              (wire.game.encQ t)) >>= fun p => simP (postRunH wire R w x₂ (k_oa (wire.game.decR t p.1)) fuel p.2)) :=
        fun _ => by
          change simP ((evalP w RAMMacros.none R.handlePostP
            (stepFuel w R.tPost R.tPostK wire.game t) snap (wire.game.encQ t) >>= _) >>= _) = _
          rw [bind_assoc, simulateQ_bind]; exact bind_congr fun ⟨_, _⟩ => rfl
      rw [hUnf k₁, hUnf k₂]
      refine OracleComp.bind_congr_of_forall_mem_support _ fun p hp => ?_
      obtain ⟨hRespEnc, hRespLen, hHonNext⟩ :=
        hHon t k rfl hkPos (by rw [hEncQ]; exact hFit.1) p (support_primBaseImpl_subset_honest hP hSpqr _ hp)
      exact stage2PostLoop_honest_eq hP hSpqr hSigG hEncQ hKindLt x₂ fuel
        (k₁ (wire.game.decR t p.1)) (k₂ (wire.game.decR t p.1)) (Function.update rem k (rem k - 1)) p.2
        (hK _ (shortAnsAt_of_resp hSigG hRespEnc hRespLen)) (hRemNext _) (hFit.2 _) hHonNext

private theorem chDone_honest_coup (snap : RAMSnapshot R.r) (b : Bool) :
    CoupPure (fun x y => x.1 = y.1 ∧ MidHonestRel wire R w qFuel₂ n honestIn₂ x.1 x.2 y.2)
      (simP (evalP w RAMMacros.none R.chDoneP R.tCD snap (wire.cAOut.encode b) >>=
        fun ⟨chBits, snap'⟩ => pure (wire.cCh.decodeOut chBits, .done b snap')))
      (simP (evalP w RAMMacros.none R.chDoneP R.tCD snap (wire.cAOut.encode b) >>=
        fun ⟨chBits, snap'⟩ => pure (wire.cCh.decodeOut chBits, .done b snap'))) := by
  refine CoupPure.mono (CoupPure.refl_mem _) fun ⟨ch, mid⟩ _ ⟨rfl, hMem⟩ => ?_
  rw [simulateQ_bind, mem_support_bind_iff] at hMem; obtain ⟨⟨_, _⟩, _, hEqP⟩ := hMem
  simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hEqP
  rw [hEqP]; exact ⟨rfl, rfl, rfl⟩

private theorem stage1Loop_honest_coup
    (hP : CryptoWellFormedPrimitivesδ P_prim) (hSpqr : SpqrOutBounded P_prim)
    (hSigG : ∀ (q : G.Domain) (a : G.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q', G.Range q') = BitCodec.encode q ++ BitCodec.encode a)
    (hEncQ : wire.game.encQ = BitCodec.encode) (hKindLt : ∀ t : G.Domain, wire.game.kind t < 2) :
    ∀ (fuel : ℕ) (oa₁ oa₂ : OracleComp (unifSpec + G) Bool) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R.r),
      eqOnAnsAt (spec := G) (fun _ => n) oa₁ oa₂ →
      (∀ k : Fin 2, IsQueryBoundP oa₂ (fun q => isGameKind wire.game k.val q = true) (rem k)) →
      AllGameQueriesFit n oa₂ →
      RAMStage1LoopHonestResp wire R w RAMMacros.none 2 qFuel₂ n honestIn₂
        PrimAnsHonest PrimAnsHonest chOK fuel rem snap →
      CoupPure (fun x y => x.1 = y.1 ∧ MidHonestRel wire R w qFuel₂ n honestIn₂ x.1 x.2 y.2)
        (simP (stage1RunH wire R w oa₁ fuel snap)) (simP (stage1RunH wire R w oa₂ fuel snap))
  | _, .pure b, _, _, snap, hEq, _, _, _ => by
      rw [eqOnAnsAt_pure_left hEq]; exact chDone_honest_coup snap b
  | fuel, .queryBind (.inl u) k₁, _, rem, snap, hEq, hRem, hFit, hHon => by
      obtain ⟨k₂, rfl, hK⟩ := eqOnAnsAt_queryBind_inl_left hEq
      have hStepL : ∀ k_oa : unifSpec.Range u → OracleComp (unifSpec + G) Bool,
          simP (stage1RunH wire R w (.queryBind (.inl u) k_oa) fuel snap) =
            ((query (spec := unifSpec) u : ProbComp (unifSpec.Range u)) >>= fun r =>
              simP (stage1RunH wire R w (k_oa r) fuel snap)) := fun _ => by
        change simP (query (spec := unifSpec + primSpec) (.inl u) >>= _) = _
        dsimp only [primBaseImpl]; rw [simulateQ_bind, simulateQ_HasQuery_query]; rfl
      rw [hStepL k₁, hStepL k₂]
      refine CoupPure.bind (CoupPure.refl _) fun r₁ r₂ hr => ?_; subst hr
      exact stage1Loop_honest_coup hP hSpqr hSigG hEncQ hKindLt fuel (k₁ r₁) (k₂ r₁) rem snap
        (hK r₁) (remInl_of_querySite rfl hRem r₁) (hFit r₁) hHon
  | 0, .queryBind (.inr _) _, _, _, snap, hEq, _, _, _ => by
      obtain ⟨_, rfl, _⟩ := eqOnAnsAt_queryBind_inr_left hEq
      exact chDone_honest_coup snap wire.cAOut.defaultVal
  | fuel + 1, .queryBind (.inr t) k₁, _, rem, snap, hEq, hRem, hFit, hHon => by
      obtain ⟨k₂, rfl, hK⟩ := eqOnAnsAt_queryBind_inr_left hEq
      let k : Fin 2 := ⟨wire.game.kind t, hKindLt t⟩
      obtain ⟨hkPos, hRemNext⟩ := remUpd_of_querySite (g := wire.game) (k_kind := k) rfl rfl hRem
      have hUnf : ∀ k_oa : G.Range t → OracleComp (unifSpec + G) Bool,
          simP (stage1RunH wire R w (.queryBind (.inr t) k_oa) (fuel + 1) snap) =
            (simP (evalP w RAMMacros.none R.handlePreP (stepFuel w R.tPre R.tPreK wire.game t) snap
              (wire.game.encQ t)) >>= fun ⟨outBits, snap'⟩ => simP (match outBits with
                | true :: chBits => pure (wire.cCh.decodeOut chBits, .paused t snap' k_oa)
                | false :: respBits => stage1RunH wire R w (k_oa (wire.game.decR t respBits)) fuel snap'
                | [] => stage1RunH wire R w (k_oa (wire.game.decR t [])) fuel snap')) := fun _ => by
        change simP (evalP w RAMMacros.none R.handlePreP
          (stepFuel w R.tPre R.tPreK wire.game t) snap (wire.game.encQ t) >>= _) = _
        rw [simulateQ_bind]; exact bind_congr fun ⟨_, _⟩ => rfl
      rw [hUnf k₁, hUnf k₂]
      refine CoupPure.bind (CoupPure.refl_mem _) fun ⟨outBits, snap'⟩ _ ⟨rfl, hp⟩ => ?_
      have hStepHon := hHon.2 t k rfl hkPos (by rw [hEncQ]; exact hFit.1) (outBits, snap')
        (support_primBaseImpl_subset_honest hP hSpqr _ hp)
      rcases outBits with _ | ⟨tag, payload⟩; · exact False.elim hStepHon
      cases tag
      · obtain ⟨hRespEnc, hRespLen, hHonNext⟩ := hStepHon
        exact stage1Loop_honest_coup hP hSpqr hSigG hEncQ hKindLt fuel
          (k₁ (wire.game.decR t payload)) (k₂ (wire.game.decR t payload))
          (Function.update rem k (rem k - 1)) snap'
          (hK _ (shortAnsAt_of_resp hSigG hRespEnc hRespLen)) (hRemNext _) (hFit.2 _) hHonNext
      · obtain ⟨_, hPausedHon⟩ := hStepHon; dsimp only; rw [simulateQ_pure, simulateQ_pure]
        exact CoupPure.pure ⟨rfl, rfl, Function.update rem k (rem k - 1), rfl, hK,
          fun a => ⟨hRemNext a, hFit.2 a⟩, hPausedHon⟩

/-- Honest Stage-2 equality on `simulateQ (primBaseImpl P_prim)` from `MidHonestRel`. -/
theorem eval2Kernel_honest_eq
    (hP : CryptoWellFormedPrimitivesδ P_prim) (hSpqr : SpqrOutBounded P_prim)
    {ch : Ch} {x₂ : In₂} {mid₁ mid₂ : RAMTransducerMid G Bool R.r}
    (hSigG : ∀ (q : G.Domain) (a : G.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q', G.Range q') = BitCodec.encode q ++ BitCodec.encode a)
    (hEncQ : wire.game.encQ = BitCodec.encode) (hKindLt : ∀ t : G.Domain, wire.game.kind t < 2)
    (hIn₂ : honestIn₂ ch x₂) (hMid : MidHonestRel wire R w qFuel₂ n honestIn₂ ch mid₁ mid₂) :
    simP (R.eval2Kernel w RAMMacros.none wire mid₁ x₂ qFuel₂) =
      simP (R.eval2Kernel w RAMMacros.none wire mid₂ x₂ qFuel₂) := by
  cases mid₁ with
  | done _ _ => cases mid₂ with | done _ _ => obtain ⟨rfl, rfl⟩ := hMid; rfl | paused _ _ _ => exact False.elim hMid
  | paused t₁ _ k₁ =>
      cases mid₂ with
      | done _ _ => exact False.elim hMid
      | paused t₂ s₂ k₂ =>
          obtain ⟨ht, rem₂, rfl, hK, hBounds, hPaused⟩ := hMid; subst ht
          dsimp only [TwoStageRAMTransducer.eval2Kernel]; rw [simulateQ_bind, simulateQ_bind]
          refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨respBits, snap₁⟩ hp => ?_
          obtain ⟨hRespEnc, hRespLen, hPostHon⟩ :=
            hPaused x₂ hIn₂ (respBits, snap₁) (support_primBaseImpl_subset_honest hP hSpqr _ hp)
          exact stage2PostLoop_honest_eq hP hSpqr hSigG hEncQ hKindLt x₂ qFuel₂
            (k₁ (wire.game.decR t₁ respBits)) (k₂ (wire.game.decR t₁ respBits)) rem₂ snap₁
            (hK _ (shortAnsAt_of_resp hSigG hRespEnc hRespLen)) (hBounds _).1 (hBounds _).2 hPostHon

/-- Honest Stage-1 `CoupPure` coupling on `simulateQ (primBaseImpl P_prim)` from `eqOnAnsAt` and
`RAMStage1ChainHonestResp`. -/
theorem eval1Kernel_honest_coup
    (hP : CryptoWellFormedPrimitivesδ P_prim) (hSpqr : SpqrOutBounded P_prim)
    {qFuel₁ : ℕ} {counts : Fin 2 → ℕ} {honestIn₁ : In₁ → Prop}
    {oa₁ oa₂ : OracleComp (unifSpec + G) Bool} {x₁ : In₁}
    (hSigG : ∀ (q : G.Domain) (a : G.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q', G.Range q') = BitCodec.encode q ++ BitCodec.encode a)
    (hEncQ : wire.game.encQ = BitCodec.encode) (hKindLt : ∀ t : G.Domain, wire.game.kind t < 2)
    (hEq : eqOnAnsAt (spec := G) (fun _ => n) oa₁ oa₂)
    (hB : AdvGameBounded wire.game qFuel₁ counts n oa₂)
    (hChainHon : RAMStage1ChainHonestResp wire R w RAMMacros.none 2 qFuel₁ qFuel₂ counts n
      honestIn₁ honestIn₂ PrimAnsHonest PrimAnsHonest chOK)
    (hIn₁ : honestIn₁ x₁) :
    CoupPure (fun x y => x.1 = y.1 ∧ MidHonestRel wire R w qFuel₂ n honestIn₂ x.1 x.2 y.2)
      (simP (R.eval1Kernel w RAMMacros.none wire (fun _ => oa₁) x₁ qFuel₁))
      (simP (R.eval1Kernel w RAMMacros.none wire (fun _ => oa₂) x₁ qFuel₁)) := by
  dsimp only [TwoStageRAMTransducer.eval1Kernel]; rw [simulateQ_bind, simulateQ_bind]
  refine CoupPure.bind (CoupPure.refl_mem _) fun ⟨aBits, snap₀⟩ _ ⟨rfl, hp₀⟩ => ?_
  exact stage1Loop_honest_coup hP hSpqr hSigG hEncQ hKindLt qFuel₁ oa₁ oa₂ counts snap₀ hEq
    hB.2.1 hB.2.2 (hChainHon x₁ hIn₁ (aBits, snap₀) (support_primBaseImpl_subset_honest hP hSpqr _ hp₀))

end HonestAll

end Computational.Proofs.WordRAM.Link.TransducerLink2Coupling
