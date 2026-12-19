/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight -- proof-setup: allow-public-import BankGeom, rChain, relocTransducer1BitsTight, step1MkCode, stageInCodeLen, passAInCodeLen appear in public definitions and signatures
public import Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimRouting -- proof-setup: allow-public-import MPrimGA, mprimAnsBudget, sigAndDdhSpec, sigAndDdhAnsBudget appear in public definitions and signatures
public import Computational.Proofs.WordRAM.Link.BankedChainStages -- proof-setup: allow-public-import AllGameQueriesShortWhere, sBank, stageGameQueryGlue, stagePhaseRouterCode, stageRawQBridgeAndRetCode appear in public definitions and signatures
public import Computational.Proofs.WordRAM.Link.TransducerCompose -- proof-setup: allow-public-import regHubCaller appears in public helper signatures
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep
import Computational.Proofs.WordRAM.Link.BankedChainLink
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.RelocCallUnit2
import Computational.Proofs.WordRAM.Link.TransducerLink2
meta import Lean

/-!
# Flat Multi-Stage KeyInd Coroutine Core (`FlatKeyIndCore`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Provides:
1. Four-class query-bounded `CoupPureQB4`, CPS folder `kiFold`, and 2-class `MPrimGA` hub
   environments `KiPrimEnv` (`kiPrimEnv_sigDdh`, `kiPrimEnv_shcr`).
2. `KiSavedAbove`, stage-`j` register value/disjointness lemmas, `GlobalStateInv` constructors,
   and `KiStepGameHyp` / `KiExitHyp` abbreviations (consolidated from `AutoFlatlinkKiInst`).
3. Unified parametric 4-class `relocCallUnit2_exec_gen` engine shared across stage-phase,
   cap-guarded close-phase, and kind-filtered phase runners.
4. Resumable banked inner coroutine stack `KiInnerSub`, Bank-0 base case `kiInner_of_advAt` /
   `kiInner_of_adv`, and stage-phase runners `kiStagePhase_{disp_pres, ret_step, exec_from,
   exec, resume}`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCore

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


open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec RAMCfg RAMData RAMMacros
  RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMStep ShortAnsAt
  ansBudgetSum decodeOrDefault evalOracleRAM evalRAMPhase instBitCodecAddOracleSigma packBits
  ramCanonQueriesWhere ramInstrBits ramLoad ramRunHaltsAt ramRunPhase ramStepWithin restrictAnsAt
  specAnsAt supportAnsAt unpackWords wordsFor writeWords)
open _root_.SignalPqxdh (sigAndDdhSpec)
open _root_.SignalPqxdh.Security.Abstract (sigAndDdhAnsBudget)
open _root_.CryptoVerification.E2E.Abstract (MPrimGA mprimAnsBudget)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt binTreeAux binTreeAux_exec liftPred
  ramExec ramExec_step ramRunPhase_eq_ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode ModeSpec RAMDataFits capReg
  capReg_ne_fA capReg_ne_fR capReg_ne_sys clsPredFourSum2 clsPredTwoSum fA fA_injective fR
  fR_injective fR_ne_fA isProtectedCapReg linkRegs modeNumClasses not_isProtectedCapReg_fA
  packBits_length packBits_mem_lt packBits_nil queryDispatchLen ramDataFits_empty
  ramDataFits_ramLoad ramDataFits_ramStepWithin regALen regAOut regAPtr regBank regCur regOne
  regOutLen regOutPtr regPaused regRetIdx regSrcB regStage regTmp1 regTmp2 regTmp3 regW regZero
  supportAnsAt_subset_support sysReg sysReg_ne sysReg_ne_fA sysReg_ne_fR unpackWords_congr
  unpackWords_length wordsFor_mono writeWords_bank_eq writeWords_in writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (CoupPure ProgAllowed advDispBasePC
  advDispFuel advDispFuel_le_of_lt_pow advDispLeaves advHaltSitesAux advQuerySitesAux
  adv_step_classify_at compileAdvBodyAux_length compileAdvUnit compileAdvUnit_progAllowed
  compileHaltStubs_length compileQueryStubsAux_length le_two_pow_advDispFuel progAllowed_append
  ramCanonQueriesAt_of_det)
open Computational.Proofs.WordRAM.Link.TransducerCompose (hubPassEntryPC hubStripFalseEntryPC
  regHubCaller shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Link.BankedChainLink (HubCtx IsHubSavedReg hubExec_pass
  hubExec_stripFalse isHubSavedReg_fR isHubSavedReg_otherCap isHubSavedReg_regOne
  isHubSavedReg_regRetIdx isHubSavedReg_regW isHubSavedReg_regZero)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom GlobalStateInv InitBelow
  IsSavedAbove IsSavedMemAbove advQBridgeAndRetCode advQBridgeAndRetCode_length
  advQBridgeAndRetCode_progAllowed advQBridgeAndRetCode_progSmallC advQSaveSlot bankSz embStage
  embStage_injective hrChain hubBuf1Addr hubBuf2Addr immCapC isSavedAbove_mono
  isSavedAbove_ne_embStage isSavedAbove_ne_fA isSavedAbove_ne_low_fR isSavedAbove_ne_sys_work
  isSavedMemAbove_not_hub liftGameToPrim rChain ramInstrBits_sum_le_of_progSmallC regAdvSaveOut
  regAdvSaveQLen regAdvSaveRet sBit sFuel1 sFuel2 sMode sRawQSlot sSaveOut sSavePh sSaveQLen
  sSaveRet slotBase stageBank)
open Computational.Proofs.WordRAM.Link.BankedChainStep (IsSavedBelow IsSavedMemBelow advQBridge_exec
  advQRet_exec compileAdvUnit_instrSum_le_chain isHubSavedReg_of_isSavedBelow isSavedBelow_mono
  isSavedBelow_ne_embStage isSavedBelow_ne_high_fR isSavedBelow_ne_sys isSavedMemBelow_mono
  isSavedMemBelow_not_highSlot isSavedMemBelow_not_hub isSavedMemBelow_not_stageBank upGQSlot)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (callOff2 callOff2_zero
  relocCall2_step_classify relocCallDisp2_exec relocCallDispPC2 relocCallUnit2)
open Computational.Proofs.WordRAM.Link.BankedChainStages (AllGameQueriesShortWhere
  allGameQueriesShortWhere_bind fits_succ_and_wordsFor_succ_of_wordsFor_lt sBank
  stageGameQueryGlue stagePhaseRouterCode stagePhaseRouterCode_exec
  stageRawQBridgeAndRetCode stageRawQBridge_exec stageRawQRet_exec)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep (capReg_val fA_val fR_val
  reg_ne_of_val sysReg_val)

/-! ## §0. Shared Transparent Abbreviations -/

abbrev KiCfg (r_A : ℕ) := RAMCfg (linkRegs rChain r_A)
abbrev KiProg (r_A : ℕ) := RAMProgram (linkRegs rChain r_A)
abbrev KiReg (r_A : ℕ) := Fin (linkRegs rChain r_A)

abbrev KiOutComp {ιOut : Type} (spec_out : OracleSpec.{0, 0} ιOut)
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    (ansOut : spec_out.Domain → ℕ) (β : Type) :=
  OracleComp (unifSpec + specAnsAt spec_out ansOut) β

abbrev KiSimOut {ιOut : Type} (spec_out : OracleSpec.{0, 0} ιOut)
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    (ansOut : spec_out.Domain → ℕ) {r_A : ℕ} (w : ℕ) (p : KiProg r_A)
    (maxTime : ℕ) (c : KiCfg r_A) :=
  simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c)

abbrev KiSimMPrimFn (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    {ιOut : Type} (spec_out : OracleSpec.{0, 0} ιOut)
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    (ansOut : spec_out.Domain → ℕ) :=
  (mpq : (MPrimGA ℓ Pt).Domain) →
    KiOutComp spec_out ansOut
      { a : (MPrimGA ℓ Pt).Range mpq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) mpq a }

abbrev KiStepGameFn (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    {ιG ιOut : Type} (G : OracleSpec.{0, 0} ιG) (spec_out : OracleSpec.{0, 0} ιOut)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    (ansG : G.Domain → ℕ) (ansOut : spec_out.Domain → ℕ) (α σ β : Type) :=
  (gq : G.Domain) → (G.Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) α) → σ →
    (({ a : G.Range gq // ShortAnsAt G ansG gq a } → σ → KiOutComp spec_out ansOut β) →
      KiOutComp spec_out ansOut β)

abbrev kiQRegs {r_A : ℕ} : List (KiReg r_A) :=
  [regAPtr, regALen, regAOut, regRetIdx, regTmp1]
abbrev kiRetRegs {r_A : ℕ} : List (KiReg r_A) :=
  [regOutPtr, regOutLen, regStage, regALen, regAOut, regRetIdx,
   regSrcB, regPaused, regCur, regTmp1, regTmp2, regTmp3]
abbrev kiUpRegs {r_A : ℕ} (j : Fin 8) : List (KiReg r_A) :=
  [sSaveOut j, sSaveRet j, sSaveQLen j, regAPtr, regALen, regOutPtr, regOutLen,
   regStage, regSrcB, regTmp3, regPaused, regCur, regTmp1, regTmp2]
abbrev kiStageInRegs {r_A : ℕ} : List (KiReg r_A) :=
  [regBank, regOutPtr, regOutLen, regStage, regALen, regAOut,
   regSrcB, regCur, regTmp1, regTmp2, regTmp3]
abbrev kiLoadGQRegs {r_A : ℕ} : List (KiReg r_A) :=
  [regAPtr, regALen, regBank, regSrcB, regOutLen, regCur, regTmp1, regTmp2, regTmp3]

/-! ## §1. Four-Class `CoupPureQB4`, `kiFold`, & `KiPrimEnv` -/

section FourClassQB

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}

/-- Four-class query-bounded `CoupPure`: couples `x` and `y` under semantic 4-class query bounds
`caps : Fin 4 → ℕ` on `y`. -/
@[expose] def CoupPureQB4 (P : Fin 4 → (unifSpec + spec).Domain → Bool)
    (Rel : α → β → Prop) (caps : Fin 4 → ℕ)
    (x : OracleComp (unifSpec + spec) α) (y : OracleComp (unifSpec + spec) β) : Prop :=
  (∀ cls : Fin 4, IsQueryBoundP y (fun q => P cls q = true) (caps cls)) → CoupPure Rel x y

theorem CoupPureQB4.pure {P : Fin 4 → (unifSpec + spec).Domain → Bool}
    {Rel : α → β → Prop} {caps : Fin 4 → ℕ} {a : α} {b : β} (h : Rel a b) :
    CoupPureQB4 (spec := spec) P Rel caps (Pure.pure a) (Pure.pure b) :=
  fun _ => CoupPure.pure h

theorem CoupPureQB4.query_inl {P : Fin 4 → (unifSpec + spec).Domain → Bool}
    {Rel : α → β → Prop} {caps : Fin 4 → ℕ} (u : ℕ) (hP : ∀ cls : Fin 4, P cls (.inl u) = false)
    (k₁ : unifSpec.Range u → OracleComp (unifSpec + spec) α)
    (k₂ : unifSpec.Range u → OracleComp (unifSpec + spec) β)
    (hk : ∀ r, CoupPureQB4 P Rel caps (k₁ r) (k₂ r)) :
    CoupPureQB4 P Rel caps
      ((OracleSpec.query (spec := unifSpec + spec) (.inl u) :
        OracleComp (unifSpec + spec) (unifSpec.Range u)) >>= k₁)
      ((OracleSpec.query (spec := unifSpec + spec) (.inl u) :
        OracleComp (unifSpec + spec) (unifSpec.Range u)) >>= k₂) := fun hB =>
  CoupPure.query_inl u k₁ k₂ fun r => hk r fun cls => by
    have h := (isQueryBoundP_query_bind_iff _ _ _ _).1 (hB cls)
    simp only [hP cls, Bool.false_eq_true, ↓reduceIte] at h
    exact h.2 r

theorem isQueryBoundP_inr_step4 (P : Fin 4 → (unifSpec + spec).Domain → Bool) (wq : spec.Domain)
    (k : spec.Range wq → OracleComp (unifSpec + spec) β) (caps : Fin 4 → ℕ) (clsL : Fin 4)
    (hT : P clsL (.inr wq) = true) (hF : ∀ cls : Fin 4, cls ≠ clsL → P cls (.inr wq) = false)
    (hB : ∀ cls : Fin 4,
      IsQueryBoundP
        ((OracleSpec.query (spec := unifSpec + spec) (.inr wq) :
          OracleComp (unifSpec + spec) (spec.Range wq)) >>= k)
        (fun q => P cls q = true) (caps cls)) :
    0 < caps clsL ∧
    ∀ (a : spec.Range wq) (cls : Fin 4),
      IsQueryBoundP (k a) (fun q => P cls q = true)
        (Function.update caps clsL (caps clsL - 1) cls) := by
  have hStep : ∀ cls : Fin 4,
      (P cls (.inr wq) = true → 0 < caps cls) ∧
      ∀ a, IsQueryBoundP (k a) (fun q => P cls q = true)
        (if P cls (.inr wq) = true then caps cls - 1 else caps cls) := fun cls => by
    have h := hB cls
    change IsQueryBoundP (liftM ((unifSpec + spec).query (.inr wq)) >>= k)
      (fun q => P cls q = true) (caps cls) at h
    rw [isQueryBoundP_query_bind_iff] at h
    exact ⟨fun ht => by simpa [ht] using h.1, fun a => h.2 a⟩
  refine ⟨(hStep clsL).1 hT, fun a cls => ?_⟩
  by_cases hEq : cls = clsL
  · subst hEq; simpa only [Function.update_self, hT, ↓reduceIte] using (hStep cls).2 a
  · simpa only [Function.update_of_ne hEq, hF cls hEq, Bool.false_eq_true, ↓reduceIte] using
      (hStep cls).2 a

end FourClassQB

section KiFoldAndPrimEnv

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
  {ιG ιOut : Type} {G : OracleSpec ιG} {spec_out : OracleSpec ιOut}
  [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
  [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
  {ansG : G.Domain → ℕ} {ansOut : spec_out.Domain → ℕ}

/-- Continuation-passing folder over `unifSpec + (MPrimGA ℓ Pt + G)`: passes the raw continuation
`cont` into `stepGame` so Stage-1 `KemShCr` can pause and capture `cont`. -/
@[expose] def kiFold {α σ β : Type}
    (simMPrim : KiSimMPrimFn ℓ Pt spec_out ansOut)
    (stepGame : KiStepGameFn ℓ Pt G spec_out ansG ansOut α σ β)
    (K_halt : α → σ → KiOutComp spec_out ansOut β)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) α) :
    σ → KiOutComp spec_out ansOut β :=
  OracleComp.construct
    (C := fun _ => σ → KiOutComp spec_out ansOut β)
    (fun x st => K_halt x st)
    (fun q cont rec st => match q with
      | .inl u =>
          (OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl u) :
            KiOutComp spec_out ansOut (unifSpec.Range u)) >>= fun r => rec r st
      | .inr (.inl mpq) => simMPrim mpq >>= fun ans => rec ans.1 st
      | .inr (.inr gq) => stepGame gq cont st fun ans st' => rec ans.1 st')
    oa

section KiFoldLemmas
variable {α σ β : Type}
  (simMPrim : KiSimMPrimFn ℓ Pt spec_out ansOut)
  (stepGame : KiStepGameFn ℓ Pt G spec_out ansG ansOut α σ β)

@[simp] theorem kiFold_pure (K_halt : α → σ → KiOutComp spec_out ansOut β) (x : α) (st : σ) :
    kiFold simMPrim stepGame K_halt (pure x) st = K_halt x st := rfl

theorem kiFold_query_inl (K_halt : α → σ → KiOutComp spec_out ansOut β)
    (u : unifSpec.Domain)
    (cont : Fin (u + 1) → OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) α) (st : σ) :
    kiFold simMPrim stepGame K_halt
      ((OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + G)) (.inl u) :
        OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) (Fin (u + 1))) >>= cont) st =
      ((OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl u) :
        KiOutComp spec_out ansOut (Fin (u + 1))) >>= fun r =>
        kiFold simMPrim stepGame K_halt (cont r) st) := by
  dsimp only [kiFold]; rw [OracleComp.construct_query_bind]

theorem kiFold_query_prim (K_halt : α → σ → KiOutComp spec_out ansOut β)
    (mpq : (MPrimGA ℓ Pt).Domain)
    (cont : (MPrimGA ℓ Pt).Range mpq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) α) (st : σ) :
    kiFold simMPrim stepGame K_halt
      ((OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + G)) (.inr (.inl mpq)) :
        OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) ((MPrimGA ℓ Pt).Range mpq)) >>= cont) st =
      (simMPrim mpq >>= fun ans => kiFold simMPrim stepGame K_halt (cont ans.1) st) := by
  dsimp only [kiFold]; rw [OracleComp.construct_query_bind]

theorem kiFold_query_game (K_halt : α → σ → KiOutComp spec_out ansOut β) (gq : G.Domain)
    (cont : G.Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) α) (st : σ) :
    kiFold simMPrim stepGame K_halt
      ((OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + G)) (.inr (.inr gq)) :
        OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) (G.Range gq)) >>= cont) st =
      stepGame gq cont st fun ans st' => kiFold simMPrim stepGame K_halt (cont ans.1) st' := by
  dsimp only [kiFold]; rw [OracleComp.construct_query_bind]

/-- Support congruence for `kiFold`. -/
theorem kiFold_congr_support (K₁ K₂ : α → σ → KiOutComp spec_out ansOut β)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) α)
    (hK : ∀ x ∈ support (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + G)
        (ansBudgetSum (mprimAnsBudget ℓ) ansG)) oa), ∀ st, K₁ x st = K₂ x st)
    (st : σ) :
    kiFold simMPrim stepGame K₁ oa st = kiFold simMPrim stepGame K₂ oa st := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure x => exact hK x (by simp) st
  | query_bind q mx ih =>
      have hMem := fun r hr x hx => hK x (by rw [simulateQ_bind, mem_support_bind_iff]; exact ⟨r, hr, hx⟩)
      rcases q with u | (mpq | gq)
      · exact bind_congr fun v => ih v (hMem v (by simp [restrictAnsAt])) st
      · exact bind_congr fun ans => ih ans.1 (hMem ans.1 (by
          rw [simulateQ_spec_query]; dsimp only [restrictAnsAt]; simp only [support_map, Set.mem_image]
          exact ⟨⟨ans.1, (shortAnsAt_sum_inl_iff (mprimAnsBudget ℓ) ansG mpq ans.1).2 ans.2⟩, by simp, rfl⟩)) st
      · exact congrArg (stepGame gq mx st) (funext fun ans => funext fun st' =>
          ih ans.1 (hMem ans.1 (by
            rw [simulateQ_spec_query]; dsimp only [restrictAnsAt]; simp only [support_map, Set.mem_image]
            exact ⟨⟨ans.1, (shortAnsAt_sum_inr_iff (mprimAnsBudget ℓ) ansG gq ans.1).2 ans.2⟩, by simp, rfl⟩)) st')

end KiFoldLemmas

theorem kiFold_bind {α₁ α₂ σ β : Type}
    (simMPrim : KiSimMPrimFn ℓ Pt spec_out ansOut)
    (stepGame : KiStepGameFn ℓ Pt G spec_out ansG ansOut α₂ σ β)
    (K_halt : α₂ → σ → KiOutComp spec_out ansOut β)
    (t₁ : OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) α₁)
    (t₂ : α₁ → OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) α₂) (st : σ) :
    kiFold simMPrim stepGame K_halt (t₁ >>= t₂) st =
      kiFold simMPrim (fun gq c₁ s K => stepGame gq (fun a => c₁ a >>= t₂) s K)
        (fun x st' => kiFold simMPrim stepGame K_halt (t₂ x) st') t₁ st := by
  induction t₁ using OracleComp.inductionOn generalizing st with
  | pure x => simp [kiFold]
  | query_bind q mx ih =>
      rw [bind_assoc]
      rcases q with u | (mpq | gq)
      · exact bind_congr fun r => ih r st
      · exact bind_congr fun ans => ih ans.1 st
      · exact congrArg (stepGame gq (fun a => mx a >>= t₂) st)
          (funext fun ans => funext fun st' => ih ans.1 st')

/-- Class index of an `MPrimGA ℓ Pt` query: `0` for `.inl` (`primSpec`), `1` for `.inr`. -/
@[expose] def mprimCls : (MPrimGA ℓ Pt).Domain → Fin 4
  | .inl _ => 0
  | .inr _ => 1

/-- Two-class `MPrimGA ℓ Pt` hub environment shared by `GapSig`/`GapDh` (`CapMode.fourSum2`) and
`KemShCr` (`CapMode.twoSum`). -/
structure KiPrimEnv (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    {ιOut : Type} (spec_out : OracleSpec ιOut) (ansOut : spec_out.Domain → ℕ)
    (mode : CapMode) (clsP : Fin 4 → spec_out.Domain → Bool)
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)] where
  midPrimHubPC : ℕ → ℕ
  hMidHubOff : ∀ afterDPC, afterDPC ≤ midPrimHubPC afterDPC ∧ midPrimHubPC afterDPC ≤ afterDPC + 447
  simMPrim : KiSimMPrimFn ℓ Pt spec_out ansOut
  hSimQB : ∀ {β : Type} (mpq : (MPrimGA ℓ Pt).Domain)
    (K : { a : (MPrimGA ℓ Pt).Range mpq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) mpq a } →
      KiOutComp spec_out ansOut β) (caps : Fin 4 → ℕ),
    (∀ cls : Fin 4,
      IsQueryBoundP (simMPrim mpq >>= K) (fun q => liftPred (clsP cls) q = true) (caps cls)) →
    0 < caps (mprimCls mpq) ∧
    ∀ a (cls : Fin 4),
      IsQueryBoundP (K a) (fun q => liftPred (clsP cls) q = true)
        (Function.update caps (mprimCls mpq) (caps (mprimCls mpq) - 1) cls)
  exec_midMPrim : ∀ {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A w slotWords maxTime abortPC dPC faultPC callerID : ℕ}
    {retTargets : List ℕ} {p : KiProg r_A} {rem : List Bool}
    (G_geom : BankGeom w slotWords) (hMode : ModeSpec mode spec_out w clsP)
    (hCaller : callerID < retTargets.length)
    (H : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
      retTargets faultPC p)
    (mpq : (MPrimGA ℓ Pt).Domain) (c : KiCfg r_A)
    (hGInv : GlobalStateInv w c)
    (hpc : c.pc = midPrimHubPC (dPC + queryDispatchLen mode))
    (hHC : c.data.regs (regHubCaller hrChain) = callerID)
    (hCapPos : 0 < c.data.regs (capReg (mprimCls mpq)))
    (hInBank : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ 12 * bankSz w)
    (hLenFit1 : Fits w (c.data.regs regALen + 1))
    (hInBuf1 : wordsFor w (c.data.regs regALen + 1) ≤ bankSz w)
    (hDec : BitCodec.decode (α := (MPrimGA ℓ Pt + G).Domain)
      (unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)) = some (.inl mpq, rem))
    (_hAnsFit : ∀ a : (MPrimGA ℓ Pt).Range mpq, ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) mpq a →
      let callerAns := BitCodec.encode
        (⟨.inl mpq, a⟩ : Σ q' : (MPrimGA ℓ Pt + G).Domain, (MPrimGA ℓ Pt + G).Range q')
      Fits w (callerAns.length + 1) ∧ wordsFor w (callerAns.length + 1) ≤ bankSz w ∧
      c.data.regs regAOut + (packBits w callerAns).length ≤ 12 * bankSz w ∧
      c.time + 150 + 2 * (callerID + 1) + 34 * wordsFor w (c.data.regs regALen) +
        34 * (packBits w callerAns).length ≤ maxTime)
    (_hPreTime : c.time + 85 + 34 * wordsFor w (c.data.regs regALen) ≤ maxTime),
    ∃ nextC : { a : (MPrimGA ℓ Pt).Range mpq //
        ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) mpq a } → KiCfg r_A,
      KiSimOut spec_out ansOut w p maxTime c =
        (simMPrim mpq >>= fun ans => KiSimOut spec_out ansOut w p maxTime (nextC ans)) ∧
      ∀ ans : { a : (MPrimGA ℓ Pt).Range mpq //
          ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) mpq a },
        let bits := BitCodec.encode
          (⟨.inl mpq, ans.1⟩ : Σ q' : (MPrimGA ℓ Pt + G).Domain, (MPrimGA ℓ Pt + G).Range q')
        GlobalStateInv w (nextC ans) ∧
        (nextC ans).pc = retTargets[callerID]'hCaller ∧
        (nextC ans).data.regs regOutLen = bits.length ∧
        (nextC ans).data.regs regAOut = c.data.regs regAOut ∧
        (nextC ans).data.regs (capReg (mprimCls mpq)) =
          c.data.regs (capReg (mprimCls mpq)) - 1 ∧
        (∀ rg : KiReg r_A,
          IsHubSavedReg hrChain (mprimCls mpq) rg → (nextC ans).data.regs rg = c.data.regs rg) ∧
        (∀ j (hj : j < (packBits w bits).length),
          (nextC ans).data.mem (c.data.regs regAOut + j) = (packBits w bits)[j]) ∧
        (∀ a, (a < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ a) →
          (a < c.data.regs regAOut ∨ c.data.regs regAOut + (packBits w bits).length ≤ a) →
          (nextC ans).data.mem a = c.data.mem a) ∧
        (nextC ans).queries = c.queries + 1 ∧
        (nextC ans).time ≤ c.time + 150 + 2 * (callerID + 1) +
          34 * wordsFor w (c.data.regs regALen) + 34 * (packBits w bits).length

theorem decode_inl_retag_ki {α β γ : Type} [BitCodec α] [BitCodec β] [BitCodec γ]
    {bs rem : List Bool} {a : α}
    (h : BitCodec.decode (α := α ⊕ β) bs = some (.inl a, rem)) :
    BitCodec.decode (α := α ⊕ γ) bs = some (.inl a, rem) := by
  rcases bs with _ | ⟨b0, tl⟩
  · simp [BitCodec.decode] at h
  · cases b0
    · simp only [BitCodec.decode, Option.map_eq_some_iff] at h ⊢
      obtain ⟨⟨a', r'⟩, ha, heq⟩ := h; cases heq; exact ⟨(a', r'), ha, rfl⟩
    · simp [BitCodec.decode] at h

private theorem kiPrim_mkGInv {r_A w slotWords aOut wsLen : ℕ} {cls0 : Fin 4}
    {c c' : KiCfg r_A} (G_geom : BankGeom w slotWords) (hGInv : GlobalStateInv w c)
    (hSav : ∀ rg, IsHubSavedReg hrChain cls0 rg → c'.data.regs rg = c.data.regs rg)
    (hCap : c'.data.regs (capReg cls0) = c.data.regs (capReg cls0) - 1)
    (hFits : ∀ a, c'.data.mem a < 2 ^ w)
    (hTc : c'.touched ⊆ insert (c.data.regs regAPtr) c.touched ∪
        Finset.Ico (c.data.regs regAPtr) (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)) ∪
        Finset.Ico aOut (aOut + wsLen) ∪ Finset.Ico (hubBuf1Addr w) (hubBuf2Addr w + bankSz w))
    (hInBank : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ 12 * bankSz w)
    (hOutB : aOut + wsLen ≤ 12 * bankSz w) :
    GlobalStateInv w c' :=
  ⟨(hSav regZero (isHubSavedReg_regZero hrChain _)).trans hGInv.hZero,
   (hSav regOne (isHubSavedReg_regOne hrChain _)).trans hGInv.hOne,
   (hSav regW (isHubSavedReg_regW hrChain _)).trans hGInv.hW, hFits,
   fun a ha => by
     have ha' := hTc ha; have := G_geom.bank_ge_four
     simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at ha'
     rcases ha' with (((rfl | haC) | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, hLt⟩
     · pm_omega
     · exact hGInv.hTouched a haC
     · pm_omega
     · pm_omega
     · unfold hubBuf2Addr at hLt; pm_omega,
   fun cls => by
     by_cases hEq : cls = cls0
     · subst hEq; rw [hCap]; have := hGInv.hCapsFit cls; unfold Fits at this ⊢; pm_omega
     · rw [hSav (capReg cls) (isHubSavedReg_otherCap hrChain hEq)]; exact hGInv.hCapsFit cls⟩

theorem bankOut_end_le_of_ico {bankBase bankSize outR len : ℕ}
    (hIco : ∀ x ∈ Finset.Ico outR (outR + len), x < bankSize) :
    (if outR < bankSize then outR + bankBase else bankBase) + len ≤ bankBase + bankSize := by
  by_cases h0 : len = 0
  · rw [h0]; split_ifs <;> pm_omega
  · have h1 := hIco outR (Finset.mem_Ico.2 ⟨le_rfl, by pm_omega⟩)
    have h2 := hIco (outR + len - 1) (Finset.mem_Ico.2 ⟨by pm_omega, by pm_omega⟩)
    simp only [h1, ↓reduceIte]; pm_omega

/-- 4-class `KiPrimEnv` for `GapSig` & `GapDh` (`CapMode.fourSum2`, `hubPassEntryPC`). -/
@[expose] def kiPrimEnv_sigDdh (ℓ : ℕ) (Pt : Type) [BitCodec Pt] :
    KiPrimEnv ℓ Pt (MPrimGA ℓ Pt + sigAndDdhSpec)
      (ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget) .fourSum2 clsPredFourSum2 where
  midPrimHubPC := hubPassEntryPC
  hMidHubOff _ := by unfold hubPassEntryPC; pm_omega
  simMPrim mpq :=
    (fun a : { x : (MPrimGA ℓ Pt + sigAndDdhSpec).Range (.inl mpq) //
        ShortAnsAt (MPrimGA ℓ Pt + sigAndDdhSpec)
          (ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget) (.inl mpq) x } =>
      ⟨a.1, (shortAnsAt_sum_inl_iff (mprimAnsBudget ℓ) sigAndDdhAnsBudget mpq a.1).1 a.2⟩) <$>
    (OracleSpec.query (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt + sigAndDdhSpec)
      (ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget)) (.inr (.inl mpq)) :
      KiOutComp (MPrimGA ℓ Pt + sigAndDdhSpec)
        (ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget) _)
  hSimQB mpq K caps hB := by
    have hB' : ∀ cls : Fin 4,
        IsQueryBoundP
          ((OracleSpec.query (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt + sigAndDdhSpec)
            (ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget)) (.inr (.inl mpq)) :
            KiOutComp (MPrimGA ℓ Pt + sigAndDdhSpec)
              (ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget) _) >>= fun a =>
            K ⟨a.1, (shortAnsAt_sum_inl_iff (mprimAnsBudget ℓ) sigAndDdhAnsBudget mpq a.1).1 a.2⟩)
          (fun q => liftPred (clsPredFourSum2 cls) q = true) (caps cls) := fun cls => by
      have h := hB cls; rw [map_eq_bind_pure_comp, bind_assoc] at h
      simp only [Function.comp_apply, pure_bind] at h; exact h
    obtain ⟨hPos, hNext⟩ := isQueryBoundP_inr_step4 (fun cls => liftPred (clsPredFourSum2 cls))
      (.inl mpq) _ caps (mprimCls mpq) (by cases mpq <;> rfl)
      (fun cls hne => by cases mpq <;> fin_cases cls <;> first | exact absurd rfl hne | rfl) hB'
    exact ⟨hPos, fun a cls =>
      hNext ⟨a.1, (shortAnsAt_sum_inl_iff (mprimAnsBudget ℓ) sigAndDdhAnsBudget mpq a.1).2 a.2⟩ cls⟩
  exec_midMPrim := fun {ιG G _ _ r_A w slotWords maxTime abortPC dPC faultPC callerID retTargets p rem}
      G_geom hMode hCaller H mpq c hGInv hpc hHC hCapPos hInBank hLenFit1 _ hDec hAnsFit hPreTime => by
    have hPow := G_geom.pow_eq; have hBPos : 0 < bankSz w := Nat.two_pow_pos (w - 4)
    obtain ⟨nextC0, hSim0, hOut0⟩ :=
      hubExec_pass hMode hCaller H (by cases mpq <;> (dsimp [mprimCls, modeNumClasses]; pm_omega))
        (by cases mpq <;> rfl)
        (ansBudget := ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget) c hpc
        hGInv.hZero hGInv.hOne hHC hCapPos (hGInv.hCapsFit _)
        (by unfold Fits at hLenFit1 ⊢; pm_omega) (by unfold Fits; pm_omega) hGInv.hMemFits
        (decode_inl_retag_ki hDec)
        (fun ans => by
          obtain ⟨hF1, _, hOutB, hTm⟩ :=
            hAnsFit ans.1 ((shortAnsAt_sum_inl_iff (mprimAnsBudget ℓ) sigAndDdhAnsBudget mpq ans.1).1 ans.2)
          exact ⟨by unfold Fits at hF1 ⊢; exact Nat.lt_of_succ_lt hF1, by unfold Fits; pm_omega, by pm_omega⟩)
        (by pm_omega)
    let wrap : { a : (MPrimGA ℓ Pt).Range mpq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) mpq a } →
        { a : (MPrimGA ℓ Pt + sigAndDdhSpec).Range (.inl mpq) //
          ShortAnsAt (MPrimGA ℓ Pt + sigAndDdhSpec)
            (ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget) (.inl mpq) a } :=
      fun ans => ⟨ans.1, (shortAnsAt_sum_inl_iff (mprimAnsBudget ℓ) sigAndDdhAnsBudget mpq ans.1).2 ans.2⟩
    refine ⟨fun ans => nextC0 (wrap ans), ?_, fun ans => ?_⟩
    · dsimp only [KiSimOut]; rw [hSim0, map_eq_bind_pure_comp, bind_assoc]
      exact bind_congr fun ⟨_, _⟩ => by simp only [Function.comp_apply, pure_bind, wrap]
    · obtain ⟨hpcN, hOLN, hAON, hCapN, hSavN, hMemN, hMemON, hFitsN, hqN, hTcN, htN⟩ := hOut0 (wrap ans)
      obtain ⟨_, _, hOutB, _⟩ := hAnsFit ans.1 ans.2
      exact ⟨kiPrim_mkGInv G_geom hGInv hSavN hCapN hFitsN hTcN hInBank hOutB,
        hpcN, hOLN, hAON, hCapN, hSavN, hMemN, hMemON, hqN, by dsimp only [wrap] at htN ⊢; pm_omega⟩

/-- 2-class `KiPrimEnv` for `KemShCr` (`CapMode.twoSum`, `hubStripFalseEntryPC`). -/
@[expose] def kiPrimEnv_shcr (ℓ : ℕ) (Pt : Type) [BitCodec Pt] :
    KiPrimEnv ℓ Pt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) .twoSum clsPredTwoSum where
  midPrimHubPC := hubStripFalseEntryPC
  hMidHubOff _ := by unfold hubStripFalseEntryPC; pm_omega
  simMPrim mpq :=
    (OracleSpec.query (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ)) (.inr mpq) :
      KiOutComp (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) _)
  hSimQB mpq K caps hB :=
    isQueryBoundP_inr_step4 (spec := specAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ))
      (fun cls => liftPred (clsPredTwoSum cls)) mpq K caps (mprimCls mpq) (by cases mpq <;> rfl)
      (fun cls hne => by cases mpq <;> fin_cases cls <;> first | exact absurd rfl hne | rfl) hB
  exec_midMPrim := fun {ιG G _ _ r_A w slotWords maxTime abortPC dPC faultPC callerID retTargets p rem}
      G_geom hMode hCaller H mpq c hGInv hpc hHC hCapPos hInBank hLenFit1 hInBuf1 hDec hAnsFit hPreTime => by
    have hPow := G_geom.pow_eq; have hBPos : 0 < bankSz w := Nat.two_pow_pos (w - 4)
    have hw0 : 0 < w := by have := G_geom.hw_lo; pm_omega
    have hPackLe : ∀ a : (MPrimGA ℓ Pt).Range mpq,
        (packBits w (BitCodec.encode (⟨mpq, a⟩ : Σ q', (MPrimGA ℓ Pt).Range q'))).length ≤
        (packBits w (BitCodec.encode (⟨.inl mpq, a⟩ : Σ q', (MPrimGA ℓ Pt + G).Range q'))).length :=
      fun a => by rw [packBits_length hw0, packBits_length hw0]; exact wordsFor_mono w (by simp [BitCodec.encode])
    obtain ⟨nextC, hSim, hOut⟩ :=
      hubExec_stripFalse hMode hCaller H
        (by cases mpq <;> (dsimp [mprimCls, modeNumClasses]; pm_omega)) (by cases mpq <;> rfl)
        (ansBudget := mprimAnsBudget ℓ) c hpc
        hGInv.hZero hGInv.hOne hGInv.hW hHC hCapPos (hGInv.hCapsFit _)
        (by unfold Fits at hLenFit1 ⊢; pm_omega) (by unfold Fits; pm_omega)
        (le_trans (wordsFor_mono w (Nat.le_succ _)) hInBuf1) (Or.inl (by unfold hubBuf1Addr; exact hInBank))
        hGInv.hMemFits hDec
        (fun ans => by
          obtain ⟨hF1, hBuf1, hOutB, hTm⟩ := hAnsFit ans.1 ans.2
          have hPBL : (packBits w (BitCodec.encode (⟨.inl mpq, ans.1⟩ :
              Σ q', (MPrimGA ℓ Pt + G).Range q'))).length ≤ bankSz w := by
            rw [packBits_length hw0]; exact le_trans (wordsFor_mono w (Nat.le_succ _)) hBuf1
          have := hPackLe ans.1
          exact ⟨by unfold Fits at hF1 ⊢; pm_omega, hPBL, by unfold Fits; pm_omega,
            Or.inl (by unfold hubBuf1Addr; pm_omega), by pm_omega⟩)
        (by pm_omega)
    refine ⟨nextC, hSim, fun ans => ?_⟩
    obtain ⟨hpcN, hOLN, hAON, hCapN, hSavN, hMemN, hMemON, hFitsN, hqN, hTcN, htN⟩ := hOut ans
    obtain ⟨_, _, hOutB, _⟩ := hAnsFit ans.1 ans.2; have := hPackLe ans.1
    exact ⟨kiPrim_mkGInv G_geom hGInv hSavN hCapN hFitsN hTcN hInBank hOutB,
      hpcN, hOLN, hAON, hCapN, hSavN, hMemN, hMemON, hqN, by pm_omega⟩

end KiFoldAndPrimEnv

/-! ## §2. `KiSavedAbove`, Stage-`j` Register Disjointness & Hypothesis Abbreviations -/

local macro "ki_sys_all" : tactic =>
  `(tactic| (simp [regZero, regOne, regW, regBank, regStage, regAPtr, regALen, regAOut, regRetIdx,
    regOutPtr, regOutLen, regSrcB, regTmp1, regTmp2, regTmp3, regCur, regPaused, sysReg]))

private theorem stageBank_add_sz (w : ℕ) (j : Fin 8) :
    stageBank w j + bankSz w = (4 + (j.val + 1)) * bankSz w := by
  unfold stageBank; ring

private theorem stageBank_end_le_12 (w : ℕ) (j : Fin 8) :
    stageBank w j + bankSz w ≤ 12 * bankSz w := by
  rw [stageBank_add_sz]; exact Nat.mul_le_mul_right _ (by have := j.isLt; pm_omega)

private theorem isSavedMemAbove_not_stageBank {w slotWords addr : ℕ} (j : Fin 8)
    (hM : IsSavedMemAbove w slotWords (j.val + 1) addr) :
    addr < stageBank w j ∨ stageBank w j + bankSz w ≤ addr := by
  have := stageBank_add_sz w j; have := stageBank_end_le_12 w j
  rcases hM with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
  · exact Or.inr (by pm_omega)
  · unfold slotBase at h1; exact Or.inr (by pm_omega)
  · unfold slotBase at h1; exact Or.inr (by pm_omega)

section KiSavedAndStageRegs

variable {r_A : ℕ}

/-- Registers preserved by inner `KeyInd` stages strictly below `depth`: `IsSavedAbove 0 depth`
excluding `capReg 1` (`sessPrimSpec` cap). -/
@[expose] def KiSavedAbove (depth : ℕ) (rg : KiReg r_A) : Prop :=
  IsSavedAbove 0 depth rg ∧ rg ≠ capReg 1

abbrev KiParentPres {σ_ext : Type} (w slotWords depth : ℕ)
    (parentInv : σ_ext → KiCfg r_A → Prop) : Prop :=
  ∀ {st : σ_ext} {c₁ c₂ : KiCfg r_A}, parentInv st c₁ →
    (∀ rg, KiSavedAbove depth rg → c₂.data.regs rg = c₁.data.regs rg) →
    (∀ addr, IsSavedMemAbove w slotWords depth addr → c₂.data.mem addr = c₁.data.mem addr) →
    parentInv st c₂

abbrev KiLocalPres (w slotWords : ℕ) (j : Fin 8) (localInv : KiCfg r_A → Prop) : Prop :=
  ∀ {c₁ c₂ : KiCfg r_A}, localInv c₁ →
    (∀ rg, IsSavedBelow j.val rg → c₂.data.regs rg = c₁.data.regs rg) →
    (∀ addr, IsSavedMemBelow w slotWords j.val addr → c₂.data.mem addr = c₁.data.mem addr) →
    c₂.data.regs (sFuel1 j) = c₁.data.regs (sFuel1 j) →
    c₂.data.regs (sFuel2 j) = c₁.data.regs (sFuel2 j) →
    c₂.data.regs (sMode j) = c₁.data.regs (sMode j) →
    c₂.data.regs (sBit j) = c₁.data.regs (sBit j) → localInv c₂

theorem kiSavedAbove_mono {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) {rg : KiReg r_A}
    (h : KiSavedAbove d₂ rg) : KiSavedAbove d₁ rg :=
  ⟨isSavedAbove_mono hle h.1, h.2⟩

theorem isHubSavedReg_of_kiSavedAbove {ℓ : ℕ} {Pt : Type} {depth : ℕ} {rg : KiReg r_A}
    (h : KiSavedAbove depth rg) (mpq : (MPrimGA ℓ Pt).Domain) :
    IsHubSavedReg hrChain (mprimCls mpq) rg := by
  rcases h.1 with rfl | rfl | rfl | ⟨cls, hne0, rfl⟩ | ⟨i, hi, rfl⟩
  · exact isHubSavedReg_regZero hrChain _
  · exact isHubSavedReg_regOne hrChain _
  · exact isHubSavedReg_regW hrChain _
  · refine isHubSavedReg_otherCap hrChain fun hEq => ?_
    cases mpq with
    | inl _ => exact hne0 hEq
    | inr _ => exact h.2 (by rw [hEq]; rfl)
  · exact isHubSavedReg_fR hrChain (mprimCls mpq) i (by pm_omega) (by pm_omega)

theorem sFuel1_val (j : Fin 8) : (sFuel1 (r_A := r_A) j).val = 22 + (16 + 12 * j.val) := by
  simp [sFuel1, fR_val]
theorem sFuel2_val (j : Fin 8) : (sFuel2 (r_A := r_A) j).val = 22 + (16 + 12 * j.val + 1) := by
  simp [sFuel2, fR_val]
theorem sMode_val (j : Fin 8) : (sMode (r_A := r_A) j).val = 22 + (16 + 12 * j.val + 2) := by
  simp [sMode, fR_val]
theorem sSaveOut_val (j : Fin 8) : (sSaveOut (r_A := r_A) j).val = 22 + (16 + 12 * j.val + 3) := by
  simp [sSaveOut, fR_val]
theorem sSaveRet_val (j : Fin 8) : (sSaveRet (r_A := r_A) j).val = 22 + (16 + 12 * j.val + 4) := by
  simp [sSaveRet, fR_val]
theorem sSavePh_val (j : Fin 8) : (sSavePh (r_A := r_A) j).val = 22 + (16 + 12 * j.val + 5) := by
  simp [sSavePh, fR_val]
theorem sSaveQLen_val (j : Fin 8) : (sSaveQLen (r_A := r_A) j).val = 22 + (16 + 12 * j.val + 6) := by
  simp [sSaveQLen, fR_val]
theorem sBit_val (j : Fin 8) : (sBit (r_A := r_A) j).val = 22 + (16 + 12 * j.val + 7) := by
  simp [sBit, fR_val]
theorem sBank_val (j : Fin 8) : (sBank (r_A := r_A) j).val = 22 + (16 + 12 * j.val + 8) := by
  simp [sBank, fR_val]
theorem embStage_val {r₀ : ℕ} (j : Fin 8) (hr₀ : r₀ ≤ 256) (i : Fin r₀) :
    (embStage j hr₀ i).val = 128 + 256 * j.val + i.val := rfl
theorem embStage_fR_val {r₀ : ℕ} (j : Fin 8) (hr₀ : r₀ ≤ 256) (i : Fin r₀) :
    (fR (r_A := r_A) (embStage j hr₀ i)).val = 22 + (128 + 256 * j.val + i.val) := by
  simp [embStage, fR_val]
theorem ki_regHubCaller_val : (regHubCaller (r_R := rChain) (r_A := r_A) hrChain).val = 22 := by
  simp [regHubCaller, fR_val]

theorem ki_capReg_ne_sys (cls : Fin 4) {k : ℕ} (hk : k < 22) (h : k < 6 ∨ 10 ≤ k) :
    (capReg cls : KiReg r_A) ≠ sysReg k hk :=
  reg_ne_of_val (by simp only [capReg_val, sysReg_val]; pm_omega)

theorem ki_savedAbove_ne_sys {d : ℕ} {rg : KiReg r_A} (hS : KiSavedAbove d rg) {k : ℕ}
    (hk : k < 22) (h : k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 2 ∧ (k < 6 ∨ 10 ≤ k)) : rg ≠ sysReg k hk :=
  isSavedAbove_ne_sys_work hS.1 hk ⟨h.1, h.2.1, h.2.2.1⟩ ⟨by pm_omega, by pm_omega, by pm_omega, by pm_omega⟩

theorem ki_savedAbove_ne_ctrl {j : Fin 8} {rg : KiReg r_A}
    (hS : KiSavedAbove (j.val + 1) rg) (i : Fin rChain) (hi : i.val < 16 + 12 * (j.val + 1)) :
    rg ≠ fR i := isSavedAbove_ne_low_fR hS.1 i hi

theorem ki_savedBelow_ne_ctrl {j : Fin 8} {rg : KiReg r_A}
    (hB : IsSavedBelow j.val rg) (i : Fin rChain) (h1 : 16 + 12 * j.val ≤ i.val) (h2 : i.val < 128) :
    rg ≠ fR i := isSavedBelow_ne_high_fR hB i h1 h2

section StageCtrlNe
variable {j : Fin 8} {rg : KiReg r_A}

theorem ki_savedAbove_ne_sFuel1 (hS : KiSavedAbove (j.val + 1) rg) : rg ≠ sFuel1 j :=
  isSavedAbove_ne_low_fR hS.1 _ (by dsimp; pm_omega)
theorem ki_savedAbove_ne_sFuel2 (hS : KiSavedAbove (j.val + 1) rg) : rg ≠ sFuel2 j :=
  isSavedAbove_ne_low_fR hS.1 _ (by dsimp; pm_omega)
theorem ki_savedAbove_ne_sMode (hS : KiSavedAbove (j.val + 1) rg) : rg ≠ sMode j :=
  isSavedAbove_ne_low_fR hS.1 _ (by dsimp; pm_omega)
theorem ki_savedAbove_ne_sSavePh (hS : KiSavedAbove (j.val + 1) rg) : rg ≠ sSavePh j :=
  isSavedAbove_ne_low_fR hS.1 _ (by dsimp; pm_omega)
theorem ki_savedAbove_ne_sBit (hS : KiSavedAbove (j.val + 1) rg) : rg ≠ sBit j :=
  isSavedAbove_ne_low_fR hS.1 _ (by dsimp; pm_omega)
theorem ki_savedAbove_ne_sBank (hS : KiSavedAbove (j.val + 1) rg) : rg ≠ sBank j :=
  isSavedAbove_ne_low_fR hS.1 _ (by dsimp; pm_omega)
theorem ki_savedAbove_ne_hubCaller {d : ℕ} (hS : KiSavedAbove d rg) :
    rg ≠ regHubCaller hrChain :=
  isSavedAbove_ne_low_fR hS.1 _ (by dsimp [regHubCaller]; pm_omega)

theorem ki_savedBelow_ne_sFuel1 (hB : IsSavedBelow j.val rg) : rg ≠ sFuel1 j :=
  isSavedBelow_ne_high_fR hB _ (by dsimp; pm_omega) (by dsimp; pm_omega)
theorem ki_savedBelow_ne_sFuel2 (hB : IsSavedBelow j.val rg) : rg ≠ sFuel2 j :=
  isSavedBelow_ne_high_fR hB _ (by dsimp; pm_omega) (by dsimp; pm_omega)
theorem ki_savedBelow_ne_sMode (hB : IsSavedBelow j.val rg) : rg ≠ sMode j :=
  isSavedBelow_ne_high_fR hB _ (by dsimp; pm_omega) (by dsimp; pm_omega)
theorem ki_savedBelow_ne_sSavePh (hB : IsSavedBelow j.val rg) : rg ≠ sSavePh j :=
  isSavedBelow_ne_high_fR hB _ (by dsimp; pm_omega) (by dsimp; pm_omega)
theorem ki_savedBelow_ne_sBank (hB : IsSavedBelow j.val rg) : rg ≠ sBank j :=
  isSavedBelow_ne_high_fR hB _ (by dsimp; pm_omega) (by dsimp; pm_omega)
theorem ki_savedBelow_ne_hubCaller {d : ℕ} (hB : IsSavedBelow d rg) :
    rg ≠ regHubCaller hrChain := by
  rcases hB with ⟨k, rfl⟩ | ⟨i, hI, rfl⟩
  · exact reg_ne_of_val (by have _ : rChain = 2176 := rfl; simp only [fA_val, ki_regHubCaller_val]; pm_omega)
  · exact reg_ne_of_val (by simp only [fR_val, ki_regHubCaller_val]; rcases hI with ⟨_, _⟩ | ⟨_, _⟩ <;> pm_omega)

end StageCtrlNe

section RegListNotMem
variable {depth : ℕ} {rg : KiReg r_A}

theorem ki_not_mem_sysWork_cap (cls : Fin 4) {xs : List (KiReg r_A)}
    (h : ∀ x ∈ xs, x.val ∉ ([6, 7, 8, 9] : List ℕ)) : capReg cls ∉ xs := fun hm => by
  have h1 := h _ hm; fin_cases cls <;> simp [capReg, sysReg] at h1

theorem ki_not_mem_sysWork_abv (hS : KiSavedAbove depth rg) {xs : List (KiReg r_A)}
    (h : ∀ x ∈ xs, x.val < 22 ∧ x.val ∉ ([0, 1, 2, 6, 7, 8, 9] : List ℕ)) : rg ∉ xs := fun hm => by
  obtain ⟨hlt, hnot⟩ := h _ hm
  exact isSavedAbove_ne_sys_work hS.1 hlt (by simp_all) (by simp_all) (Fin.ext rfl)

theorem ki_not_mem_sys_bel (hB : IsSavedBelow depth rg) {xs : List (KiReg r_A)}
    (h : ∀ x ∈ xs, x.val < 22) : rg ∉ xs := fun hm =>
  isSavedBelow_ne_sys hB (h _ hm) (Fin.ext rfl)

theorem ki_not_mem_sys_fR (i : Fin rChain) {xs : List (KiReg r_A)}
    (h : ∀ x ∈ xs, x.val < 22) : fR (r_A := r_A) i ∉ xs := fun hm => by
  have hlt := h _ hm; simp [fR] at hlt

theorem ki_capReg_not_mem_qRegs (cls : Fin 4) : (capReg cls : KiReg r_A) ∉ kiQRegs :=
  ki_not_mem_sysWork_cap cls (by ki_sys_all)
theorem ki_savedAbove_not_mem_qRegs (hS : KiSavedAbove depth rg) : rg ∉ kiQRegs :=
  ki_not_mem_sysWork_abv hS (by ki_sys_all)
theorem ki_savedBelow_not_mem_qRegs (hB : IsSavedBelow depth rg) : rg ∉ kiQRegs :=
  ki_not_mem_sys_bel hB (by ki_sys_all)
theorem ki_fR_not_mem_qRegs (i : Fin rChain) : (fR i : KiReg r_A) ∉ kiQRegs :=
  ki_not_mem_sys_fR i (by ki_sys_all)

theorem ki_capReg_not_mem_retRegs (cls : Fin 4) : (capReg cls : KiReg r_A) ∉ kiRetRegs :=
  ki_not_mem_sysWork_cap cls (by ki_sys_all)
theorem ki_savedAbove_not_mem_retRegs (hS : KiSavedAbove depth rg) : rg ∉ kiRetRegs :=
  ki_not_mem_sysWork_abv hS (by ki_sys_all)
theorem ki_savedBelow_not_mem_retRegs (hB : IsSavedBelow depth rg) : rg ∉ kiRetRegs :=
  ki_not_mem_sys_bel hB (by ki_sys_all)
theorem ki_fR_not_mem_retRegs (i : Fin rChain) : (fR i : KiReg r_A) ∉ kiRetRegs :=
  ki_not_mem_sys_fR i (by ki_sys_all)

private theorem ki_not_mem_cons3 {α : Type} {x a b c : α} {xs : List α}
    (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ c) (hxs : x ∉ xs) : x ∉ a :: b :: c :: xs := by
  simp [ha, hb, hc, hxs]

theorem ki_capReg_not_mem_upRegs (j : Fin 8) (cls : Fin 4) : (capReg cls : KiReg r_A) ∉ kiUpRegs j :=
  ki_not_mem_cons3 (capReg_ne_fR cls _) (capReg_ne_fR cls _) (capReg_ne_fR cls _)
    (ki_not_mem_sysWork_cap cls (by ki_sys_all))
theorem ki_savedAbove_not_mem_upRegs {j : Fin 8} (hS : KiSavedAbove (j.val + 1) rg) :
    rg ∉ kiUpRegs j :=
  ki_not_mem_cons3 (isSavedAbove_ne_low_fR hS.1 _ (by dsimp; pm_omega))
    (isSavedAbove_ne_low_fR hS.1 _ (by dsimp; pm_omega))
    (isSavedAbove_ne_low_fR hS.1 _ (by dsimp; pm_omega)) (ki_not_mem_sysWork_abv hS (by ki_sys_all))
theorem ki_savedBelow_not_mem_upRegs {j : Fin 8} (hB : IsSavedBelow j.val rg) : rg ∉ kiUpRegs j :=
  ki_not_mem_cons3 (isSavedBelow_ne_high_fR hB _ (by dsimp; pm_omega) (by dsimp; pm_omega))
    (isSavedBelow_ne_high_fR hB _ (by dsimp; pm_omega) (by dsimp; pm_omega))
    (isSavedBelow_ne_high_fR hB _ (by dsimp; pm_omega) (by dsimp; pm_omega)) (ki_not_mem_sys_bel hB (by ki_sys_all))
theorem ki_fR_not_mem_upRegs (j : Fin 8) (i : Fin rChain)
    (h1 : fR (r_A := r_A) i ≠ sSaveOut j) (h2 : fR (r_A := r_A) i ≠ sSaveRet j)
    (h3 : fR (r_A := r_A) i ≠ sSaveQLen j) : (fR i : KiReg r_A) ∉ kiUpRegs j :=
  ki_not_mem_cons3 h1 h2 h3 (ki_not_mem_sys_fR i (by ki_sys_all))

theorem ki_savedAbove_not_mem_stageInRegs (hS : KiSavedAbove depth rg) : rg ∉ kiStageInRegs :=
  ki_not_mem_sysWork_abv hS (by ki_sys_all)
theorem ki_savedBelow_not_mem_stageInRegs (hB : IsSavedBelow depth rg) : rg ∉ kiStageInRegs :=
  ki_not_mem_sys_bel hB (by ki_sys_all)
theorem ki_capReg_not_mem_stageInRegs (cls : Fin 4) : (capReg cls : KiReg r_A) ∉ kiStageInRegs :=
  ki_not_mem_sysWork_cap cls (by ki_sys_all)
theorem ki_fR_not_mem_stageInRegs (i : Fin rChain) : (fR i : KiReg r_A) ∉ kiStageInRegs :=
  ki_not_mem_sys_fR i (by ki_sys_all)

theorem ki_savedAbove_not_mem_loadGQRegs (hS : KiSavedAbove depth rg) : rg ∉ kiLoadGQRegs :=
  ki_not_mem_sysWork_abv hS (by ki_sys_all)
theorem ki_savedBelow_not_mem_loadGQRegs (hB : IsSavedBelow depth rg) : rg ∉ kiLoadGQRegs :=
  ki_not_mem_sys_bel hB (by ki_sys_all)
theorem ki_capReg_not_mem_loadGQRegs (cls : Fin 4) : (capReg cls : KiReg r_A) ∉ kiLoadGQRegs :=
  ki_not_mem_sysWork_cap cls (by ki_sys_all)
theorem ki_fR_not_mem_loadGQRegs (i : Fin rChain) : (fR i : KiReg r_A) ∉ kiLoadGQRegs :=
  ki_not_mem_sys_fR i (by ki_sys_all)

end RegListNotMem

theorem kiSavedAbove_sFuel1 (j : Fin 8) : KiSavedAbove j.val (sFuel1 (r_A := r_A) j) :=
  ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨_, Or.inl ⟨by have := j.isLt; dsimp; pm_omega,
    by have := j.isLt; dsimp; pm_omega⟩, rfl⟩))), (capReg_ne_fR 1 _).symm⟩

theorem kiSavedAbove_sBank (j : Fin 8) : KiSavedAbove j.val (sBank (r_A := r_A) j) :=
  ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨_, Or.inl ⟨by have := j.isLt; dsimp [sBank]; pm_omega,
    by have := j.isLt; dsimp [sBank]; pm_omega⟩, rfl⟩))), (capReg_ne_fR 1 _).symm⟩

theorem kiSavedAbove_embStage_self {r₀ : ℕ} (j : Fin 8) (hr₀ : r₀ ≤ 256) (idx : Fin r₀) :
    KiSavedAbove j.val (fR (r_A := r_A) (embStage j hr₀ idx)) :=
  ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨embStage j hr₀ idx,
    Or.inr (by dsimp [embStage]; pm_omega), rfl⟩))), (capReg_ne_fR 1 _).symm⟩

theorem kiSavedMemAbove_stageBank_self {w slotWords u : ℕ} (j : Fin 8) (hu : u < bankSz w) :
    IsSavedMemAbove w slotWords j.val (stageBank w j + u) := by
  left; have := stageBank_end_le_12 w j; unfold stageBank at this ⊢; exact ⟨by pm_omega, by pm_omega⟩

theorem ki_mkGInv_frame {w : ℕ} {P : KiReg r_A → Prop} {c c' : KiCfg r_A} (hG : GlobalStateInv w c)
    (hFr : ∀ rg, P rg → c'.data.regs rg = c.data.regs rg)
    (hZ : P regZero) (hO : P regOne) (hW : P regW) (hCap : ∀ cls : Fin 4, P (capReg cls))
    (hMem : ∀ a, c'.data.mem a < 2 ^ w) (hTc : ∀ a ∈ c'.touched, a < 15 * bankSz w) :
    GlobalStateInv w c' :=
  ⟨(hFr regZero hZ).trans hG.hZero, (hFr regOne hO).trans hG.hOne, (hFr regW hW).trans hG.hW,
   hMem, hTc, fun cls => by rw [hFr (capReg cls) (hCap cls)]; exact hG.hCapsFit cls⟩

theorem ki_mkGInv_data {w : ℕ} {c c' : KiCfg r_A} (hG : GlobalStateInv w c)
    (hData : c'.data = c.data) (hTc : ∀ a ∈ c'.touched, a < 15 * bankSz w) :
    GlobalStateInv w c' :=
  ⟨by rw [hData]; exact hG.hZero, by rw [hData]; exact hG.hOne, by rw [hData]; exact hG.hW,
   by rw [hData]; exact hG.hMemFits, hTc, fun cls => by rw [hData]; exact hG.hCapsFit cls⟩

theorem ki_mkGInv_set_fR {w : ℕ} {c : KiCfg r_A} {pc' t' q' : ℕ} {tc' : Finset ℕ}
    (hG : GlobalStateInv w c) (i : Fin rChain) (v : ℕ) (hTc : ∀ a ∈ tc', a < 15 * bankSz w) :
    GlobalStateInv w ⟨pc', c.data.set (fR i) v, t', q', tc'⟩ :=
  ⟨by simp [RAMData.set, Function.update_of_ne (sysReg_ne_fR 0 (by decide) i), hG.hZero],
   by simp [RAMData.set, Function.update_of_ne (sysReg_ne_fR 1 (by decide) i), hG.hOne],
   by simp [RAMData.set, Function.update_of_ne (sysReg_ne_fR 2 (by decide) i), hG.hW],
   hG.hMemFits, hTc,
   fun cls => by simp [RAMData.set, Function.update_of_ne (capReg_ne_fR cls i)]; exact hG.hCapsFit cls⟩

private theorem ki_mkGInv_not_mem {w : ℕ} {xs : List (KiReg r_A)} {c c' : KiCfg r_A}
    (hG : GlobalStateInv w c) (hFr : ∀ rg, rg ∉ xs → c'.data.regs rg = c.data.regs rg)
    (hMem : c'.data.mem = c.data.mem) (hTc : c'.touched = c.touched)
    (hXS : ∀ x ∈ xs, x.val ∉ ([0, 1, 2, 6, 7, 8, 9] : List ℕ)) :
    GlobalStateInv w c' :=
  ki_mkGInv_frame (P := fun rg => rg ∉ xs) hG hFr
    (fun hm => by have := hXS _ hm; simp [regZero, sysReg] at this)
    (fun hm => by have := hXS _ hm; simp [regOne, sysReg] at this)
    (fun hm => by have := hXS _ hm; simp [regW, sysReg] at this)
    (fun cls => ki_not_mem_sysWork_cap cls (fun x hx => by have := hXS x hx; simp_all))
    (by rw [hMem]; exact hG.hMemFits) (by rw [hTc]; exact hG.hTouched)

section StepAndExitHyps
variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
  {ιG ιOut : Type} {G : OracleSpec ιG} {spec_out : OracleSpec ιOut}
  [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
  [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
  {ansOut : spec_out.Domain → ℕ} {clsP : Fin 4 → spec_out.Domain → Bool}
  {σ_ext β PausedCtx : Type}

/-- Exact `hStepGame` hypothesis shape for a `KiInnerSub` at depth `d` and return PC `retPC`. -/
abbrev KiStepGameHyp (w slotWords maxTime qUpPC retPC : ℕ)
    (ansG : G.Domain → ℕ) (n_G : ℕ) (qPred : G.Domain → Prop) (d : ℕ) (p : KiProg r_A)
    (Rel_final : Option (List Bool × KiCfg r_A) → β → Prop)
    (parentReserve : σ_ext → ℕ) (parentInv : σ_ext → KiCfg r_A → Prop)
    (pausedInv : (gq : G.Domain) → (G.Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool) →
      ℕ → PausedCtx → KiCfg r_A → Prop)
    (stepGame : KiStepGameFn ℓ Pt G spec_out ansG ansOut Bool σ_ext β) : Prop :=
  ∀ (gq : G.Domain) (cont : G.Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool)
    (st : σ_ext) (caps : Fin 4 → ℕ) (bRem : ℕ) (ctx : PausedCtx) (c_up : KiCfg r_A)
    (K_after : { a : G.Range gq // ShortAnsAt G ansG gq a } → σ_ext → KiOutComp spec_out ansOut β),
    qPred gq → (BitCodec.encode gq).length ≤ n_G →
    GlobalStateInv w c_up → parentInv st c_up → pausedInv gq cont bRem ctx c_up →
    (∀ cls : Fin 4, c_up.data.regs (capReg cls) = caps cls) → c_up.pc = qUpPC →
    c_up.data.regs regOutPtr = upGQSlot w slotWords d →
    c_up.data.regs regOutLen = (BitCodec.encode gq).length →
    unpackWords w c_up.data.mem (upGQSlot w slotWords d) (BitCodec.encode gq).length =
      BitCodec.encode gq →
    c_up.time + bRem + parentReserve st ≤ maxTime →
    (∀ (ans : { a : G.Range gq // ShortAnsAt G ansG gq a }) (ansBits : List Bool)
       (st' : σ_ext) (caps' : Fin 4 → ℕ) (cRet : KiCfg r_A),
      BitCodec.encode (⟨gq, ans.1⟩ : Σ q', G.Range q') = BitCodec.encode gq ++ ansBits →
      ansBits.length ≤ ansG gq → GlobalStateInv w cRet → parentInv st' cRet →
      (∀ cls : Fin 4, cRet.data.regs (capReg cls) = caps' cls) →
      cRet.pc = retPC → cRet.data.regs regALen = ansBits.length →
      unpackWords w cRet.data.mem (cRet.data.regs regAPtr) ansBits.length = ansBits →
      (4 + d) * bankSz w ≤ cRet.data.regs regAPtr →
      (cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 12 * bankSz w ∨
        (slotBase w slotWords (4 + 3 * d) ≤ cRet.data.regs regAPtr ∧
          cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 15 * bankSz w)) →
      (∀ rg, IsSavedBelow d rg → cRet.data.regs rg = c_up.data.regs rg) →
      (∀ addr, IsSavedMemBelow w slotWords d addr → cRet.data.mem addr = c_up.data.mem addr) →
      cRet.time + bRem + parentReserve st' ≤ maxTime →
      CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps'
        (KiSimOut spec_out ansOut w p maxTime cRet) (K_after ans st')) →
    CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps
      (KiSimOut spec_out ansOut w p maxTime c_up) (stepGame gq cont st K_after)

theorem ki_stepGame_pc_cast {w slotWords maxTime qUpPC retPC₁ retPC₂ : ℕ}
    {ansG : G.Domain → ℕ} {n_G : ℕ} {qPred : G.Domain → Prop} {d : ℕ} {p : KiProg r_A}
    {Rel_final : Option (List Bool × KiCfg r_A) → β → Prop}
    {parentReserve : σ_ext → ℕ} {parentInv : σ_ext → KiCfg r_A → Prop}
    {pausedInv : (gq : G.Domain) → (G.Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool) →
      ℕ → PausedCtx → KiCfg r_A → Prop}
    {stepGame : KiStepGameFn ℓ Pt G spec_out ansG ansOut Bool σ_ext β}
    (hEq : retPC₁ = retPC₂)
    (h : KiStepGameHyp (ℓ := ℓ) (Pt := Pt) (ansOut := ansOut) (clsP := clsP)
      w slotWords maxTime qUpPC retPC₁ ansG n_G qPred d p Rel_final parentReserve parentInv pausedInv stepGame) :
    KiStepGameHyp (ℓ := ℓ) (Pt := Pt) (ansOut := ansOut) (clsP := clsP)
      w slotWords maxTime qUpPC retPC₂ ansG n_G qPred d p Rel_final parentReserve parentInv pausedInv stepGame := by
  subst hEq; exact h

/-- Exact `hExit` hypothesis shape for a `KiInnerSub` at depth `d` and done PC `hDonePC`. -/
abbrev KiExitHyp (w maxTime hDonePC d : ℕ) (p : KiProg r_A)
    (Rel_final : Option (List Bool × KiCfg r_A) → β → Prop)
    (parentReserve : σ_ext → ℕ) (parentInv : σ_ext → KiCfg r_A → Prop)
    (K_halt : Bool → σ_ext → KiOutComp spec_out ansOut β) : Prop :=
  ∀ (b : Bool) (st : σ_ext) (caps : Fin 4 → ℕ) (c_done : KiCfg r_A),
    GlobalStateInv w c_done → parentInv st c_done →
    (∀ cls : Fin 4, c_done.data.regs (capReg cls) = caps cls) → c_done.pc = hDonePC →
    Fits w (c_done.data.regs regAPtr + wordsFor w (c_done.data.regs regALen)) →
    (∀ x ∈ Finset.Ico (c_done.data.regs regAPtr)
      (c_done.data.regs regAPtr + wordsFor w (c_done.data.regs regALen)), x < (4 + d) * bankSz w) →
    decodeOrDefault false
      (unpackWords w c_done.data.mem (c_done.data.regs regAPtr) (c_done.data.regs regALen)) = b →
    c_done.time + parentReserve st ≤ maxTime →
    CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps
      (KiSimOut spec_out ansOut w p maxTime c_done) (K_halt b st)

end StepAndExitHyps

end KiSavedAndStageRegs

/-! ## §3. Unified Parametric 4-Class `relocCallUnit2` Engine & RAM Step Helpers -/

section RelocCall4Engines

section RamStepHelpers
variable {ι : Type} {spec : OracleSpec.{0, 0} ι} [BitCodec (Σ q : spec.Domain, spec.Range q)]

/-- Next-configuration constructor after a query instruction receives answer `a`. -/
@[expose] def ramQueryNextCfg {r : ℕ} (w : ℕ) (c₀ : RAMCfg r) (ptr len outR outLen : Fin r)
    (q_src : spec.Domain) (a : spec.Range q_src) : RAMCfg r :=
  let bits := BitCodec.encode (⟨q_src, a⟩ : Σ q', spec.Range q')
  let ws := packBits w bits
  { pc := c₀.pc + 1
    data := ⟨Function.update c₀.data.regs outLen bits.length,
             writeWords c₀.data.mem (c₀.data.regs outR) ws⟩
    time := c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length
    queries := c₀.queries + 1
    touched := c₀.touched ∪
      Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) ∪
      Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + ws.length) }

theorem ramDataFits_queryNext {r w : ℕ} {c₀ : RAMCfg r} {ptr len outR outLen : Fin r}
    {q_src : spec.Domain} {a : spec.Range q_src} (hFits₀ : RAMDataFits w c₀.data)
    (hFB : Fits w (BitCodec.encode (⟨q_src, a⟩ : Σ q', spec.Range q')).length) :
    RAMDataFits w (ramQueryNextCfg w c₀ ptr len outR outLen q_src a).data :=
  ⟨fun i => by
    dsimp [ramQueryNextCfg]
    by_cases hi : i = outLen
    · subst hi; simpa [Fits] using hFB
    · simp [Function.update_of_ne hi, hFits₀.1 i],
   fun addr => by
    dsimp [ramQueryNextCfg]; unfold writeWords; split_ifs with hRange
    · have hlt : addr - c₀.data.regs outR <
          (packBits w (BitCodec.encode (⟨q_src, a⟩ : Σ q', spec.Range q'))).length := by pm_omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      exact packBits_mem_lt _ (List.getElem_mem hlt)
    · exact hFits₀.2 addr⟩

variable [BitCodec spec.Domain]

theorem ramDataFits_of_stepWithin_ki {r w maxTime : ℕ} {p : RAMProgram r} {c c' : RAMCfg r}
    (hFits : RAMDataFits w c.data)
    (hMem : RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c)) :
    RAMDataFits w c'.data :=
  (ramDataFits_ramStepWithin hFits hMem).1 c' rfl

theorem ramExec_query_step_eq {r w T_decl : ℕ} {p₀ : RAMProgram r} {c₀ : RAMCfg r}
    {ptr len outR outLen : Fin r} {q_src : spec.Domain} {rem : List Bool}
    (hp₀ : p₀[c₀.pc]? = some (.query ptr len outR outLen))
    (hPre : c₀.time + 1 + wordsFor w (c₀.data.regs len) ≤ T_decl)
    (hFitIn : Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)))
    (hDec : BitCodec.decode (α := spec.Domain)
      (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) = some (q_src, rem)) :
    ramExec (spec := spec) w p₀ T_decl c₀ =
      ((OracleSpec.query (spec := unifSpec + spec) (.inr q_src) :
        OracleComp (unifSpec + spec) (spec.Range q_src)) >>= fun a =>
        let bits := BitCodec.encode (⟨q_src, a⟩ : Σ q', spec.Range q')
        let tNext := c₀.time + 1 + wordsFor w (c₀.data.regs len) + (packBits w bits).length
        if Fits w bits.length ∧ Fits w (c₀.data.regs outR + (packBits w bits).length) ∧ tNext ≤ T_decl then
          ramExec (spec := spec) w p₀ T_decl (ramQueryNextCfg w c₀ ptr len outR outLen q_src a)
        else pure none) := by
  rw [ramExec_step w p₀ T_decl c₀ (by pm_omega)]
  have hPre' : c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T_decl := by pm_omega
  unfold ramStepWithin MainSecurity.ramStep
  simp only [hp₀, MainSecurity.ramInstrPreCost, hPre', hFitIn, hDec, ↓reduceIte, bind_assoc]
  refine bind_congr fun a => ?_
  by_cases h1 : Fits w (BitCodec.encode (⟨q_src, a⟩ : Σ q', spec.Range q')).length ∧
      Fits w (c₀.data.regs outR + (packBits w (BitCodec.encode (⟨q_src, a⟩ : Σ q', spec.Range q'))).length)
  · simp only [h1, true_and, ↓reduceIte, pure_bind]
    split_ifs <;> simp [ramQueryNextCfg]
  · have h1' : ¬(Fits w (BitCodec.encode (⟨q_src, a⟩ : Σ q', spec.Range q')).length ∧
        Fits w (c₀.data.regs outR + (packBits w (BitCodec.encode (⟨q_src, a⟩ : Σ q', spec.Range q'))).length) ∧
        c₀.time + 1 + wordsFor w (c₀.data.regs len) +
          (packBits w (BitCodec.encode (⟨q_src, a⟩ : Σ q', spec.Range q'))).length ≤ T_decl) :=
      fun h => h1 ⟨h.1, h.2.1⟩
    simp only [h1, h1', ↓reduceIte, pure_bind]

theorem ramStepWithin_query_restrict_eq {r w T₀ : ℕ} {ansB : spec.Domain → ℕ}
    {p₀ : RAMProgram r} {c₀ : RAMCfg r} {ptr len outR outLen : Fin r}
    {q_src : spec.Domain} {rem : List Bool}
    (hp₀ : p₀[c₀.pc]? = some (.query ptr len outR outLen))
    (hPre : c₀.time + 1 + wordsFor w (c₀.data.regs len) ≤ T₀)
    (hFitIn : Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)))
    (hDec : BitCodec.decode (α := spec.Domain)
      (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) = some (q_src, rem))
    (hAns : ∀ a (_hS : ShortAnsAt spec ansB q_src a),
      let bits := BitCodec.encode (⟨q_src, a⟩ : Σ q', spec.Range q')
      Fits w bits.length ∧ Fits w (c₀.data.regs outR + (packBits w bits).length) ∧
      c₀.time + 1 + wordsFor w (c₀.data.regs len) + (packBits w bits).length ≤ T₀) :
    simulateQ (restrictAnsAt (spec := spec) ansB)
        (ramStepWithin (spec := spec) w RAMMacros.none T₀ p₀ c₀) =
      ((OracleSpec.query (spec := unifSpec + specAnsAt spec ansB) (.inr q_src) :
        KiOutComp spec ansB { a : spec.Range q_src // ShortAnsAt spec ansB q_src a }) >>=
        fun ans => pure (RAMStep.next (ramQueryNextCfg w c₀ ptr len outR outLen q_src ans.1))) ∧
    simulateQ (restrictAnsAt (spec := spec) ansB) (ramExec (spec := spec) w p₀ T₀ c₀) =
      ((OracleSpec.query (spec := unifSpec + specAnsAt spec ansB) (.inr q_src) :
        KiOutComp spec ansB { a : spec.Range q_src // ShortAnsAt spec ansB q_src a }) >>=
        fun ans => simulateQ (restrictAnsAt (spec := spec) ansB)
          (ramExec (spec := spec) w p₀ T₀ (ramQueryNextCfg w c₀ ptr len outR outLen q_src ans.1))) := by
  have hPre' : c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T₀ := by pm_omega
  have hStep : simulateQ (restrictAnsAt (spec := spec) ansB)
      (ramStepWithin (spec := spec) w RAMMacros.none T₀ p₀ c₀) =
      ((OracleSpec.query (spec := unifSpec + specAnsAt spec ansB) (.inr q_src) :
        KiOutComp spec ansB { a : spec.Range q_src // ShortAnsAt spec ansB q_src a }) >>=
        fun ans => pure (RAMStep.next (ramQueryNextCfg w c₀ ptr len outR outLen q_src ans.1))) := by
    unfold ramStepWithin MainSecurity.ramStep
    simp only [hp₀, MainSecurity.ramInstrPreCost, hPre', hFitIn, hDec, ↓reduceIte, bind_assoc, simulateQ_bind]
    change (Subtype.val <$> (OracleSpec.query (spec := unifSpec + specAnsAt spec ansB) (.inr q_src) :
      KiOutComp spec ansB _)) >>= _ = _
    rw [map_eq_bind_pure_comp, bind_assoc]; simp only [Function.comp_apply, pure_bind]
    refine bind_congr fun ans => ?_
    obtain ⟨hFB, hFO, hTA⟩ := hAns ans.1 ans.2
    simp only [hFB, hFO, hTA, and_self, ↓reduceIte, pure_bind, simulateQ_pure, ramQueryNextCfg]
  refine ⟨hStep, ?_⟩
  rw [ramExec_step w p₀ T₀ c₀ (by pm_omega), simulateQ_bind, hStep, bind_assoc]; simp only [pure_bind]

theorem ramStepWithin_halt_cfg {r w T₀ : ℕ} {p₀ : RAMProgram r} {c₀ c₀' : RAMCfg r}
    {ptr len : Fin r} {outBits : List Bool}
    (hp₀ : p₀[c₀.pc]? = some (.halt ptr len))
    (hPreT : c₀.time + 1 + wordsFor w (c₀.data.regs len) ≤ T₀)
    (hFitH : Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)))
    (hSW : ramStepWithin (spec := spec) w RAMMacros.none T₀ p₀ c₀ = pure (.halt outBits c₀')) :
    c₀' = ⟨c₀.pc, c₀.data, c₀.time + 1 + wordsFor w (c₀.data.regs len), c₀.queries,
      c₀.touched ∪ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len))⟩ := by
  unfold ramStepWithin MainSecurity.ramStep at hSW
  have hPre' : c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T₀ := by pm_omega
  simp only [hp₀, MainSecurity.ramInstrPreCost, hPre', ↓reduceIte, hFitH, pure_bind, hPreT] at hSW
  injection hSW with hEq; cases hEq; rfl

private theorem ramRunHaltsAt_time_lt {r w T Q S fuel : ℕ} {p : RAMProgram r}
    {ansB : spec.Domain → ℕ} {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {c : RAMCfg r} (hH : ramRunHaltsAt spec w p T Q S ansB memOK post (fuel + 1) c) : c.time < T := by
  by_contra hNLt; apply hH.2.2.2.2.2 .fault; unfold ramStepWithin
  rcases hp : p[c.pc]? with _ | ins
  · simp [supportAnsAt]
  · have hPos : 1 ≤ MainSecurity.ramInstrPreCost w RAMMacros.none ins c.data.regs := by
      cases ins <;> (dsimp [MainSecurity.ramInstrPreCost]; pm_omega)
    have hNP : ¬(c.time + MainSecurity.ramInstrPreCost w RAMMacros.none ins c.data.regs ≤ T) := by pm_omega
    simp [hNP, supportAnsAt]

theorem ki_halt_out_fits_of_ramStepWithin {r w maxTime : ℕ} {p : RAMProgram r}
    {c c₁ : RAMCfg r} {out : List Bool} (hw0 : 0 < w) (hFits : RAMDataFits w c.data)
    (hst : RAMStep.halt out c₁ ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c)) :
    Fits w out.length := by
  unfold ramStepWithin at hst
  rcases hp : p[c.pc]? with _ | instr
  · simp [hp] at hst
  · simp only [hp] at hst; split_ifs at hst
    · rw [mem_support_bind_iff] at hst; obtain ⟨s, hs0, hs1⟩ := hst
      cases s with
      | next _ => dsimp only at hs1; split_ifs at hs1 <;> simp at hs1
      | fault => simp at hs1
      | halt out' c' =>
          dsimp only at hs1; split_ifs at hs1
          · simp only [support_pure, Set.mem_singleton_iff, RAMStep.halt.injEq] at hs1
            rcases hs1 with ⟨rfl, rfl⟩
            unfold MainSecurity.ramStep at hs0; rw [hp] at hs0
            cases instr with
            | halt ptr len =>
                dsimp only at hs0; split_ifs at hs0
                · simp only [support_pure, Set.mem_singleton_iff, RAMStep.halt.injEq] at hs0
                  rw [hs0.1, unpackWords_length hw0]; exact hFits.1 len
                · simp at hs0
            | query ptr len _ _ =>
                dsimp only at hs0; split_ifs at hs0
                · cases hDec : BitCodec.decode (α := spec.Domain)
                      (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
                  | none => simp [hDec] at hs0
                  | some _ =>
                      simp only [hDec, mem_support_bind_iff] at hs0
                      obtain ⟨_, _, h2⟩ := hs0; split_ifs at h2 <;> simp at h2
                · simp at hs0
            | rand _ _ =>
                simp only [mem_support_bind_iff] at hs0
                obtain ⟨_, _, h2⟩ := hs0; split_ifs at h2 <;> simp at h2
            | _ =>
                all_goals (dsimp only [RAMMacros.none] at hs0; try split_ifs at hs0)
                all_goals simp at hs0
          · simp at hs1
    · simp at hst

private theorem ramStepWithin_rand_mem {r w T : ℕ} {p : RAMProgram r} {c c' : RAMCfg r}
    {d s : Fin r} (hp : p[c.pc]? = some (.rand d s)) (hPre : c.time + 1 ≤ T)
    (hMem : RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none T p c)) :
    c'.data.mem = c.data.mem := by
  unfold ramStepWithin MainSecurity.ramStep at hMem
  simp only [hp, MainSecurity.ramInstrPreCost, hPre, ↓reduceIte, bind_assoc, pure_bind,
    mem_support_bind_iff] at hMem
  obtain ⟨_, _, hu⟩ := hMem
  split_ifs at hu
  · simp only [hPre, ↓reduceIte, support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hu
    rw [hu]; rfl
  · simp at hu

theorem ki_ramRunHaltsAt_out_fits {r w T Q S : ℕ} {p : RAMProgram r} {ansB : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop} (hw0 : 0 < w) :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      RAMDataFits w c.data → ramRunHaltsAt spec w p T Q S ansB memOK post fuel c →
      ramRunHaltsAt spec w p T Q S ansB memOK (fun out snap => Fits w out.length ∧ post out snap) fuel c
  | 0, _, _, hH => False.elim hH
  | fuel + 1, c, hFits, ⟨hcT, hcQ, hcS, hTc, hUnif, hStep⟩ =>
      ⟨hcT, hcQ, hcS, hTc, hUnif, fun st hst => by
        have hSupp := supportAnsAt_subset_support ansB _ hst; have hNext := hStep st hst
        cases st with
        | fault => exact False.elim hNext
        | halt out _ =>
            exact ⟨hNext.1, hNext.2.1, hNext.2.2.1, hNext.2.2.2.1,
              ki_halt_out_fits_of_ramStepWithin hw0 hFits hSupp, hNext.2.2.2.2⟩
        | next c' =>
            exact ki_ramRunHaltsAt_out_fits hw0 ((ramDataFits_ramStepWithin hFits hSupp).1 c' rfl) hNext⟩

theorem ki_ramRunHaltsAt_mono {r w T Q S : ℕ} {p : RAMProgram r} {ansB : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {P P' : List Bool → RAMSnapshot r → Prop}
    (hImp : ∀ out snap, P out snap → P' out snap) :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      ramRunHaltsAt spec w p T Q S ansB memOK P fuel c →
      ramRunHaltsAt spec w p T Q S ansB memOK P' fuel c
  | 0, _, hH => False.elim hH
  | fuel + 1, c, ⟨hcT, hcQ, hcS, hTc, hUnif, hStep⟩ =>
      ⟨hcT, hcQ, hcS, hTc, hUnif, fun st hst => by
        have hNext := hStep st hst
        cases st with
        | fault => exact False.elim hNext
        | halt out _ => exact ⟨hNext.1, hNext.2.1, hNext.2.2.1, hNext.2.2.2.1, hImp out _ hNext.2.2.2.2⟩
        | next c' => exact ki_ramRunHaltsAt_mono hImp hNext⟩

end RamStepHelpers

/-- **Unified parametric 4-class `relocCallUnit2` execution engine (`relocCallUnit2_exec_gen`):**
factors out the `fuel` induction, `relocCall2_step_classify` dispatch, `detStep`/`randStep`
plumbing, `querySite` short-answer step & `relocCallDisp2_exec` return-dispatch loop, and
`haltSite` extraction across all three callers (`kiStagePhase_exec_from`, `kiClosePhase_exec`,
and `kiKindPhase_exec_from`). -/
theorem relocCallUnit2_exec_gen
    {ιSrc ιOut : Type} {spec_src : OracleSpec ιSrc} {spec_out : OracleSpec ιOut}
    [BitCodec spec_src.Domain] [BitCodec (Σ q : spec_src.Domain, spec_src.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansSrc : spec_src.Domain → ℕ} {ansOut : spec_out.Domain → ℕ}
    {clsP : Fin 4 → spec_out.Domain → Bool} {r₀ r_A : ℕ} {State β : Type}
    (emb : Fin r₀ → Fin rChain) (hInj : Function.Injective emb) (bankReg : KiReg r_A)
    (bankBase bankSize basePC qCallPC exitPC faultPC : ℕ) (p₀ : RAMProgram r₀)
    {w T₀ Q₀ Sp₀ maxTime : ℕ} {post₀ : List Bool → RAMSnapshot r₀ → Prop} {p : KiProg r_A}
    (Inv : ℕ → RAMCfg r₀ → State → (Fin 4 → ℕ) → KiCfg r_A → Prop)
    (RHS : RAMCfg r₀ → State → KiOutComp spec_out ansOut β)
    (Rel_final : Option (List Bool × KiCfg r_A) → β → Prop)
    (hw : 1 ≤ w) (hEndBank : bankBase + bankSize ≤ 2 ^ w)
    (hBankFit : Fits w bankBase) (hBankSzFit : Fits w bankSize)
    (hSitesLt : (advQuerySitesAux 0 p₀).length < 2 ^ w)
    (hProg : ProgAt p basePC
      (relocCallUnit2 (r_A := r_A) emb bankReg bankBase bankSize basePC qCallPC exitPC faultPC p₀))
    (hInvBank : ∀ {fuel c₀ st caps c_L}, Inv (fuel + 1) c₀ st caps c_L → c_L.data.regs bankReg = bankBase)
    (hTimeBudget : ∀ {fuel c₀ st caps c_L}, Inv (fuel + 1) c₀ st caps c_L → c_L.time + 16 ≤ maxTime)
    (hDet : ∀ {fuel c₀ c₀' st caps c_L c_L'},
      RAMDataFits w c₀.data → RAMDataFits w c₀'.data →
      ramStepWithin (spec := spec_src) w RAMMacros.none T₀ p₀ c₀ = pure (.next c₀') →
      RAMStep.next c₀' ∈ supportAnsAt (spec := spec_src) ansSrc
        (ramStepWithin (spec := spec_src) w RAMMacros.none T₀ p₀ c₀) →
      c₀.time < T₀ → c₀'.time = c₀.time + 1 → c₀'.queries = c₀.queries →
      Inv (fuel + 1) c₀ st caps c_L →
      c_L'.time ≤ c_L.time + 2 → c_L'.queries = c_L.queries →
      c_L'.touched ⊆ c_L.touched ∪ Finset.Ico bankBase (bankBase + bankSize) →
      (∀ rg, rg ≠ regTmp1 → (∀ i, rg ≠ fR (emb i)) → c_L'.data.regs rg = c_L.data.regs rg) →
      (∀ addr, (addr < bankBase ∨ bankBase + bankSize ≤ addr) → c_L'.data.mem addr = c_L.data.mem addr) →
      (∀ u < bankSize, c_L'.data.mem (bankBase + u) = c₀'.data.mem u) →
      RHS c₀ st = RHS c₀' st ∧ Inv fuel c₀' st caps c_L')
    (hRand : ∀ {fuel : ℕ} {c₀ : RAMCfg r₀} {st : State} {caps : Fin 4 → ℕ}
      {c_L : KiCfg r_A} {d s : Fin r₀}
      {c₀_next : Fin (c₀.data.regs s + 1) → RAMCfg r₀}
      {c_L_next : Fin (c₀.data.regs s + 1) → KiCfg r_A},
      RAMDataFits w c₀.data → p₀[c₀.pc]? = some (.rand d s) → c₀.time + 1 ≤ T₀ →
      ramStepWithin (spec := spec_src) w RAMMacros.none T₀ p₀ c₀ =
        ((OracleSpec.query (spec := unifSpec + spec_src) (.inl (c₀.data.regs s)) :
          OracleComp (unifSpec + spec_src) (Fin (c₀.data.regs s + 1))) >>= fun v => pure (.next (c₀_next v))) →
      (∀ v, (c₀_next v).time = c₀.time + 1 ∧ (c₀_next v).queries = c₀.queries ∧ (c₀_next v).data.mem = c₀.data.mem) →
      (∀ v, RAMDataFits w (c₀_next v).data) →
      (∀ v, RAMStep.next (c₀_next v) ∈ supportAnsAt (spec := spec_src) ansSrc
        (ramStepWithin (spec := spec_src) w RAMMacros.none T₀ p₀ c₀)) →
      (∀ v, (c_L_next v).time = c_L.time + 1 ∧ (c_L_next v).queries = c_L.queries ∧
        (c_L_next v).touched = c_L.touched ∧ (c_L_next v).data.mem = c_L.data.mem ∧
        (∀ rg, (∀ i, rg ≠ fR (emb i)) → (c_L_next v).data.regs rg = c_L.data.regs rg) ∧
        (∀ u < bankSize, (c_L_next v).data.mem (bankBase + u) = (c₀_next v).data.mem u)) →
      Inv (fuel + 1) c₀ st caps c_L →
      RHS c₀ st =
        ((OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl (c₀.data.regs s)) :
          KiOutComp spec_out ansOut (Fin (c₀.data.regs s + 1))) >>= fun v => RHS (c₀_next v) st) ∧
      ∀ v, Inv fuel (c₀_next v) st caps (c_L_next v))
    (hQuery : ∀ {fuel c₀ st caps c_L c_q ptr len outR outLen k q_src rem},
      let c₀_next := ramQueryNextCfg (spec := spec_src) w c₀ ptr len outR outLen q_src
      RAMDataFits w c₀.data → Inv (fuel + 1) c₀ st caps c_L →
      (hk : k < (advQuerySitesAux 0 p₀).length) →
      (advQuerySitesAux 0 p₀)[k]'hk = (c₀.pc, ptr, len, outR, outLen) →
      p₀[c₀.pc]? = some (.query ptr len outR outLen) →
      c₀.queries + 1 ≤ Q₀ → c₀.time + 1 + wordsFor w (c₀.data.regs len) ≤ T₀ →
      Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) →
      (∀ x ∈ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)), x < bankSize) →
      BitCodec.decode (α := spec_src.Domain)
        (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) = some (q_src, rem) →
      (∀ a (_hS : ShortAnsAt spec_src ansSrc q_src a),
        let bits := BitCodec.encode (⟨q_src, a⟩ : Σ q', spec_src.Range q')
        Fits w bits.length ∧ Fits w (c₀.data.regs outR + (packBits w bits).length) ∧
        c₀.time + 1 + wordsFor w (c₀.data.regs len) + (packBits w bits).length ≤ T₀ ∧
        (∀ x ∈ Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + (packBits w bits).length), x < bankSize) ∧
        RAMDataFits w (c₀_next a).data ∧
        RAMStep.next (c₀_next a) ∈ supportAnsAt (spec := spec_src) ansSrc
          (ramStepWithin (spec := spec_src) w RAMMacros.none T₀ p₀ c₀) ∧
        ramRunHaltsAt spec_src w p₀ T₀ Q₀ Sp₀ ansSrc (fun s => ∀ x ∈ s, x < bankSize) post₀ fuel (c₀_next a)) →
      simulateQ (restrictAnsAt (spec := spec_src) ansSrc) (ramExec (spec := spec_src) w p₀ T₀ c₀) =
        ((OracleSpec.query (spec := unifSpec + specAnsAt spec_src ansSrc) (.inr q_src) :
          KiOutComp spec_src ansSrc { a : spec_src.Range q_src // ShortAnsAt spec_src ansSrc q_src a }) >>=
          fun ans => simulateQ (restrictAnsAt (spec := spec_src) ansSrc)
            (ramExec (spec := spec_src) w p₀ T₀ (c₀_next ans.1))) →
      c_q.pc = qCallPC → c_q.data.regs regZero = 0 →
      c_q.data.regs regALen = c₀.data.regs len → bankBase ≤ c_q.data.regs regAPtr →
      c_q.data.regs regAPtr + wordsFor w (c_q.data.regs regALen) ≤ bankBase + bankSize →
      unpackWords w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) =
        unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len) →
      c_q.data.regs regAOut = (if c₀.data.regs outR < bankSize then c₀.data.regs outR + bankBase else bankBase) →
      c_q.data.regs regRetIdx = k → (∀ i, c_q.data.regs (fR (emb i)) = c₀.data.regs i) →
      (∀ u < bankSize, c_q.data.mem (bankBase + u) = c₀.data.mem u) →
      c_q.time ≤ c_L.time + 11 → c_q.queries = c_L.queries → c_q.touched = c_L.touched → c_q.data.mem = c_L.data.mem →
      (∀ rg, rg ∉ kiQRegs → c_q.data.regs rg = c_L.data.regs rg) →
      (∀ (ans : { a : spec_src.Range q_src // ShortAnsAt spec_src ansSrc q_src a })
         (st₁ : State) (caps' : Fin 4 → ℕ) (c_d : KiCfg r_A),
        c_d.pc = relocCallDispPC2 basePC p₀ → c_d.data.regs regZero = 0 →
        c_d.data.regs regOutLen = (BitCodec.encode (⟨q_src, ans.1⟩ : Σ q', spec_src.Range q')).length →
        c_d.data.regs regRetIdx = k → (∀ i, c_d.data.regs (fR (emb i)) = c₀.data.regs i) →
        (∀ u < bankSize, c_d.data.mem (bankBase + u) =
          writeWords c₀.data.mem (c₀.data.regs outR)
            (packBits w (BitCodec.encode (⟨q_src, ans.1⟩ : Σ q', spec_src.Range q'))) u) →
        c_d.time + 2 * advDispFuel (advQuerySitesAux 0 p₀).length + 2 ≤ maxTime →
        (∀ c_L', c_L'.time ≤ c_d.time + 2 * advDispFuel (advQuerySitesAux 0 p₀).length + 2 →
          c_L'.queries = c_d.queries → c_L'.touched = c_d.touched → c_L'.data.mem = c_d.data.mem →
          (∀ rg, rg ≠ regTmp1 → rg ≠ fR (emb outLen) → c_L'.data.regs rg = c_d.data.regs rg) →
          Inv fuel (c₀_next ans.1) st₁ caps' c_L') →
        CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps'
          (KiSimOut spec_out ansOut w p maxTime c_d) (RHS (c₀_next ans.1) st₁)) →
      CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps
        (KiSimOut spec_out ansOut w p maxTime c_q) (RHS c₀ st))
    (hHalt : ∀ {fuel c₀ st caps c_L c_ex ptr len outBits c₀'},
      RAMDataFits w c₀.data → Inv (fuel + 1) c₀ st caps c_L →
      p₀[c₀.pc]? = some (.halt ptr len) →
      ramStepWithin (spec := spec_src) w RAMMacros.none T₀ p₀ c₀ = pure (.halt outBits c₀') →
      c₀'.time = c₀.time + 1 + wordsFor w (c₀.data.regs len) →
      c₀'.time ≤ T₀ → c₀'.queries = c₀.queries → c₀'.data = c₀.data →
      post₀ outBits ⟨c₀'.data, c₀'.touched⟩ →
      c_ex.pc = exitPC → c_ex.data.regs regZero = 0 → c_ex.data.regs regALen = outBits.length →
      bankBase ≤ c_ex.data.regs regAPtr →
      c_ex.data.regs regAPtr + wordsFor w (c_ex.data.regs regALen) ≤ bankBase + bankSize →
      unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) (c_ex.data.regs regALen) = outBits →
      (∀ i, c_ex.data.regs (fR (emb i)) = c₀'.data.regs i) →
      (∀ u < bankSize, c_ex.data.mem (bankBase + u) = c₀'.data.mem u) →
      c_ex.time ≤ c_L.time + 6 → c_ex.queries = c_L.queries → c_ex.touched = c_L.touched → c_ex.data.mem = c_L.data.mem →
      (∀ rg, rg ∉ ([regAPtr, regALen] : List _) → c_ex.data.regs rg = c_L.data.regs rg) →
      CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps
        (KiSimOut spec_out ansOut w p maxTime c_ex) (RHS c₀ st)) :
    ∀ {fuel : ℕ} {c₀ : RAMCfg r₀} {c_L : KiCfg r_A} {st : State} {caps : Fin 4 → ℕ},
      RAMDataFits w c₀.data →
      ramRunHaltsAt spec_src w p₀ T₀ Q₀ Sp₀ ansSrc (fun s => ∀ x ∈ s, x < bankSize) post₀ fuel c₀ →
      c_L.pc = basePC + callOff2 p₀ c₀.pc → c_L.data.regs regZero = 0 →
      (∀ i, c_L.data.regs (fR (emb i)) = c₀.data.regs i) →
      (∀ u < bankSize, c_L.data.mem (bankBase + u) = c₀.data.mem u) →
      Inv fuel c₀ st caps c_L →
      CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps
        (KiSimOut spec_out ansOut w p maxTime c_L) (RHS c₀ st) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ hH; exact False.elim hH
  | succ fuel ih =>
      intro c₀ c_L st caps hFits₀ hH hpcL hZero hRegs hMem hInv
      have hTB := hTimeBudget hInv
      rcases relocCall2_step_classify spec_src spec_out emb hInj (maxTime_L := maxTime)
          (by pm_omega) hEndBank hBankFit hBankSzFit hProg hH hpcL hZero hRegs hMem (hInvBank hInv) with
        ⟨c₀', hSW, hH', hts, hqs, hStepL⟩ |
        ⟨d, s, c₀_next, hp₀, hPre0, hSW, hHv, hTQv, hStepL⟩ |
        ⟨ptr, len, outR, outLen, k, q_src, rem, hp₀, ⟨hk, hSite⟩, hPreQ, hPreT, hFitIn₀,
          hIcoIn, hDec, hAns₀, hStubL⟩ |
        ⟨ptr, len, outBits, c₀', hp₀, hSW, hts, hPreT, hFitH, _, hPost, hStubL⟩
      · obtain ⟨c_L', hExL, hpcL', hRegs', hFrR, hMem', hMemO, htL', hqL', hTcL'⟩ := hStepL (by pm_omega)
        have hMemS : RAMStep.next c₀' ∈ supportAnsAt (spec := spec_src) ansSrc
            (ramStepWithin (spec := spec_src) w RAMMacros.none T₀ p₀ c₀) := by rw [hSW]; simp [supportAnsAt]
        have hFits' := ramDataFits_of_stepWithin_ki (spec := spec_src) (c' := c₀') hFits₀ (by rw [hSW]; simp)
        obtain ⟨hRhs, hInv'⟩ := hDet hFits₀ hFits' hSW hMemS (ramRunHaltsAt_time_lt hH) hts hqs hInv htL' hqL' hTcL' hFrR hMemO hMem'
        dsimp only [KiSimOut]; rw [hExL, hRhs]
        exact ih hFits' hH' hpcL' ((hFrR regZero (sysReg_ne (by decide)) fun _ => sysReg_ne_fR 0 (by decide) _).trans hZero)
          hRegs' hMem' hInv'
      · obtain ⟨c_L_next, hExL, hBrL⟩ := hStepL (by pm_omega)
        have hSimL : KiSimOut spec_out ansOut w p maxTime c_L =
            ((OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl (c₀.data.regs s)) :
              KiOutComp spec_out ansOut (Fin (c₀.data.regs s + 1))) >>= fun v =>
              KiSimOut spec_out ansOut w p maxTime (c_L_next v)) := by
          dsimp only [KiSimOut]; rw [hExL, simulateQ_bind]
          change (restrictAnsAt (spec := spec_out) ansOut (.inl (c₀.data.regs s)) >>= _) = _; simp [restrictAnsAt]
        have hMemSv : ∀ v, RAMStep.next (c₀_next v) ∈ supportAnsAt (spec := spec_src) ansSrc
            (ramStepWithin (spec := spec_src) w RAMMacros.none T₀ p₀ c₀) := fun v => by
          rw [hSW, supportAnsAt, simulateQ_bind]
          change _ ∈ support (liftM (OracleSpec.query (spec := unifSpec + specAnsAt spec_src ansSrc)
            (.inl (c₀.data.regs s))) >>= _)
          rw [mem_support_bind_iff]; exact ⟨v, by simp, by simp⟩
        have hFitsv : ∀ v, RAMDataFits w (c₀_next v).data := fun v =>
          ramDataFits_of_stepWithin_ki hFits₀ (supportAnsAt_subset_support _ _ (hMemSv v))
        obtain ⟨hRhs, hInvV⟩ := hRand hFits₀ hp₀ hPre0 hSW hTQv hFitsv hMemSv
          (fun v => by
            obtain ⟨_, _, hFrv, hMemv, htLv, hqLv, hTcLv⟩ := hBrL v
            exact ⟨htLv, hqLv, hTcLv, hMemv, hFrv, fun u hu => by rw [hMemv, (hTQv v).2.2]; exact hMem u hu⟩) hInv
        rw [hSimL, hRhs]
        refine CoupPureQB4.query_inl (c₀.data.regs s) (fun _ => rfl) _ _ fun v => ?_
        obtain ⟨hpcLv, hRegsv, hFrv, hMemv, _, _, _⟩ := hBrL v
        exact ih (hFitsv v) (hHv v) hpcLv ((hFrv regZero fun _ => sysReg_ne_fR 0 (by decide) _).trans hZero)
          hRegsv (fun u hu => by rw [hMemv, (hTQv v).2.2]; exact hMem u hu) (hInvV v)
      · obtain ⟨c_q, hExQ, hpcQ, hmemQ, hqQ, htcQ, htQ, hALQ, hAP_lo, hAP_hi, hUnpQ, hAOQ, hRIQ, hFrQ⟩ :=
          hStubL (by unfold Fits; pm_omega) (by pm_omega)
        obtain ⟨hStepQ₀, hSimQ₀⟩ := ramStepWithin_query_restrict_eq (ansB := ansSrc) hp₀ hPreT hFitIn₀ hDec
          (fun a ha => let h := hAns₀ a ha; ⟨h.1, h.2.1, h.2.2.1⟩)
        have hAnsFull : ∀ a (hS : ShortAnsAt spec_src ansSrc q_src a),
            let bits := BitCodec.encode (⟨q_src, a⟩ : Σ q', spec_src.Range q')
            Fits w bits.length ∧ Fits w (c₀.data.regs outR + (packBits w bits).length) ∧
            c₀.time + 1 + wordsFor w (c₀.data.regs len) + (packBits w bits).length ≤ T₀ ∧
            (∀ x ∈ Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + (packBits w bits).length), x < bankSize) ∧
            RAMDataFits w (ramQueryNextCfg w c₀ ptr len outR outLen q_src a).data ∧
            RAMStep.next (ramQueryNextCfg w c₀ ptr len outR outLen q_src a) ∈
              supportAnsAt (spec := spec_src) ansSrc (ramStepWithin (spec := spec_src) w RAMMacros.none T₀ p₀ c₀) ∧
            ramRunHaltsAt spec_src w p₀ T₀ Q₀ Sp₀ ansSrc (fun s => ∀ x ∈ s, x < bankSize) post₀ fuel
              (ramQueryNextCfg w c₀ ptr len outR outLen q_src a) := fun a hS => by
          obtain ⟨hFB, hFO, hTA, hIco, hHAns⟩ := hAns₀ a hS
          refine ⟨hFB, hFO, hTA, hIco, ramDataFits_queryNext hFits₀ hFB, ?_, hHAns⟩
          rw [supportAnsAt, hStepQ₀, mem_support_bind_iff]; exact ⟨⟨a, hS⟩, by simp, by simp⟩
        dsimp only [KiSimOut]; rw [hExQ]
        refine hQuery hFits₀ hInv hk hSite hp₀ hPreQ hPreT hFitIn₀ hIcoIn hDec hAnsFull hSimQ₀
          hpcQ ((hFrQ regZero (by simp [sysReg, Fin.ext_iff])).trans hZero) hALQ hAP_lo hAP_hi hUnpQ hAOQ hRIQ
          (fun i => (hFrQ (fR (emb i)) (ki_fR_not_mem_qRegs _)).trans (hRegs i))
          (fun u hu => by rw [hmemQ]; exact hMem u hu) htQ hqQ htcQ hmemQ hFrQ
          fun ans st₁ caps' c_d hpcD hZD hOLD hRID hRegsD hMemD hTD hMkInv => ?_
        obtain ⟨c_L', hExD, hpcD', hmemD', hqD', htcD', htD', hOLSet, hFrD⟩ :=
          relocCallDisp2_exec (spec := spec_out) (maxTime := maxTime) emb bankReg bankBase bankSize
            basePC qCallPC exitPC faultPC p₀ hProg hk hSite (by unfold Fits; exact hSitesLt) c_d hpcD hRID (by pm_omega)
        obtain ⟨_, _, _, _, hFitsAns, _, hHAns⟩ := hAnsFull ans.1 ans.2
        dsimp only [KiSimOut]; rw [hExD]
        exact ih hFitsAns hHAns hpcD'
          ((hFrD regZero (sysReg_ne (by decide)) (sysReg_ne_fR 0 (by decide) _)).trans hZD)
          (fun i => by
            by_cases hi : i = outLen
            · subst hi; rw [hOLSet, hOLD]; simp [ramQueryNextCfg]
            · rw [hFrD (fR (emb i)) (sysReg_ne_fR 16 (by decide) _).symm ((fR_injective.comp hInj).ne hi), hRegsD i]
              simp [ramQueryNextCfg, Function.update_of_ne hi])
          (fun u hu => by rw [hmemD']; exact hMemD u hu) (hMkInv c_L' (by pm_omega) hqD' htcD' hmemD' hFrD)
      · obtain ⟨c_ex, hExH, hpcEx, hmemEx, hqEx, htcEx, htEx, hALEx, hAPEx_lo, hAPEx_hi, hUnpEx, hFrEx⟩ :=
          hStubL (by pm_omega)
        have hc₀'_eq := ramStepWithin_halt_cfg hp₀ hPreT hFitH hSW
        have hc₀_data : c₀'.data = c₀.data := by rw [hc₀'_eq]
        dsimp only [KiSimOut]; rw [hExH]
        exact hHalt hFits₀ hInv hp₀ hSW (by rw [hc₀'_eq]) (by rw [hc₀'_eq]; pm_omega)
          (by rw [hc₀'_eq]) hc₀_data hPost hpcEx
          ((hFrEx regZero (by simp [sysReg, Fin.ext_iff])).trans hZero)
          (by rw [hALEx, hts, unpackWords_length (by pm_omega)]) hAPEx_lo hAPEx_hi hUnpEx
          (fun i => by rw [hc₀_data]; exact (hFrEx (fR (emb i)) (ki_not_mem_sys_fR _ (by ki_sys_all))).trans (hRegs i))
          (fun u hu => by rw [hmemEx, hc₀_data]; exact hMem u hu) htEx hqEx htcEx hmemEx hFrEx

end RelocCall4Engines

/-! ## §4. Resumable Banked Inner Stack (`KiInnerSub`, `kiInner_of_advAt`, `kiInner_of_adv`) -/

section KiInnerStack

/-- Resumable banked inner coroutine stack at `depth` over any `KiPrimEnv`.
Stores zero PCs in `RAMSnapshot`, so `execResume` can resume a Stage-1 paused `PausedCtx` in a
different Stage-2 `RAMProgram` (`KemShCr`). -/
structure KiInnerSub {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιG ιOut : Type} {G : OracleSpec ιG} {spec_out : OracleSpec ιOut}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (PE : KiPrimEnv ℓ Pt spec_out ansOut mode clsP)
    (ansG : G.Domain → ℕ) (n_G : ℕ) (qPred : G.Domain → Prop)
    (aIn : Type) [BitCodec aIn] (r_A w slotWords : ℕ)
    (initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop) (depth : ℕ) where
  aInLen : ℕ
  comp : aIn → OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool
  hShort : ∀ a : aIn,
    AllGameQueriesShortWhere (MPrimGA ℓ Pt) G (mprimAnsBudget ℓ) ansG n_G qPred (comp a)
  numCallers : ℕ
  mkRetTargets : ℕ → List ℕ
  hRetLen : ∀ basePC, (mkRetTargets basePC).length = numCallers
  codeLen : ℕ
  entryOff : ℕ
  qRetOff : ℕ
  hEntryOff : entryOff ≤ codeLen
  hQRetOff : qRetOff ≤ codeLen
  mkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → KiProg r_A
  hCodeLen : ∀ basePC qUpPC hDonePC midPrimPC faultPC,
    (mkCode basePC qUpPC hDonePC midPrimPC faultPC).length = codeLen
  hRetBounds : ∀ basePC t, t ∈ mkRetTargets basePC → basePC ≤ t ∧ t ≤ basePC + codeLen
  hProgAllowed : ∀ {tgtOK : ℕ → Prop} (basePC qUpPC hDonePC midPrimPC faultPC : ℕ),
    tgtOK qUpPC → tgtOK hDonePC → tgtOK midPrimPC → tgtOK faultPC →
    (∀ t, basePC ≤ t → tgtOK t) →
    ProgAllowed (fun rg : KiReg r_A => !isProtectedCapReg rg) tgtOK
      (mkCode basePC qUpPC hDonePC midPrimPC faultPC)
  instrBitsBound : ℕ
  hInstrBits : ∀ basePC qUpPC hDonePC midPrimPC faultPC,
    basePC + codeLen + 10 < immCapC →
    qUpPC < immCapC → hDonePC < immCapC → midPrimPC < immCapC → faultPC < immCapC →
    ((mkCode basePC qUpPC hDonePC midPrimPC faultPC).map ramInstrBits).sum ≤ instrBitsBound
  timeBudget : ℕ
  PausedCtx : Type
  pausedInv : (gq : G.Domain) →
    (G.Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool) →
    (bRem : ℕ) → PausedCtx → KiCfg r_A → Prop
  pausedInv_ext : ∀ {gq cont bRem ctx c₁ c₂},
    pausedInv gq cont bRem ctx c₁ →
    (∀ rg, IsSavedBelow depth rg → c₂.data.regs rg = c₁.data.regs rg) →
    (∀ addr, IsSavedMemBelow w slotWords depth addr → c₂.data.mem addr = c₁.data.mem addr) →
    pausedInv gq cont bRem ctx c₂
  pausedBRem_le : ∀ {gq cont bRem ctx c}, pausedInv gq cont bRem ctx c → bRem ≤ timeBudget
  pausedContShort : ∀ {gq cont bRem ctx c}, pausedInv gq cont bRem ctx c →
    ∀ a : G.Range gq, ShortAnsAt G ansG gq a →
      AllGameQueriesShortWhere (MPrimGA ℓ Pt) G (mprimAnsBudget ℓ) ansG n_G qPred (cont a)
  execStart : ∀ {σ_ext β : Type}
    {maxTime abortPC dPC faultPC basePC qUpPC hDonePC : ℕ}
    {extraRets : List ℕ} {p : KiProg r_A}
    (_hMode : ModeSpec mode spec_out w clsP)
    (_H : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
      (mkRetTargets basePC ++ extraRets) faultPC p)
    (_hCallerFit : Fits w (numCallers + extraRets.length))
    (_hProg : ProgAt p basePC
      (mkCode basePC qUpPC hDonePC (PE.midPrimHubPC (dPC + queryDispatchLen mode)) faultPC))
    (Rel_final : Option (List Bool × KiCfg r_A) → β → Prop)
    (parentReserve : σ_ext → ℕ) (parentInv : σ_ext → KiCfg r_A → Prop)
    (_hParentPres : KiParentPres w slotWords depth parentInv)
    (stepGame : KiStepGameFn ℓ Pt G spec_out ansG ansOut Bool σ_ext β)
    (K_halt : Bool → σ_ext → KiOutComp spec_out ansOut β)
    (_hStepGame : KiStepGameHyp (ℓ := ℓ) (Pt := Pt) (ansOut := ansOut) (clsP := clsP)
      w slotWords maxTime qUpPC (basePC + qRetOff) ansG n_G qPred depth p
      Rel_final parentReserve parentInv pausedInv stepGame)
    (_hExit : KiExitHyp (ansOut := ansOut) (clsP := clsP)
      w maxTime hDonePC depth p Rel_final parentReserve parentInv K_halt)
    (a : aIn) (st₀ : σ_ext) (caps : Fin 4 → ℕ) (c_in : KiCfg r_A),
    GlobalStateInv w c_in → InitBelow w initP0 depth c_in → parentInv st₀ c_in →
    (∀ cls : Fin 4, c_in.data.regs (capReg cls) = caps cls) →
    c_in.pc = basePC + entryOff →
    unpackWords w c_in.data.mem (upGQSlot w slotWords depth) aInLen = BitCodec.encode a →
    c_in.time + timeBudget + parentReserve st₀ ≤ maxTime →
    CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps
      (KiSimOut spec_out ansOut w p maxTime c_in)
      (kiFold PE.simMPrim stepGame K_halt (comp a) st₀)
  execResume : ∀ {σ_ext β : Type}
    {maxTime abortPC dPC faultPC basePC qUpPC hDonePC : ℕ}
    {extraRets : List ℕ} {p : KiProg r_A}
    (_hMode : ModeSpec mode spec_out w clsP)
    (_H : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
      (mkRetTargets basePC ++ extraRets) faultPC p)
    (_hCallerFit : Fits w (numCallers + extraRets.length))
    (_hProg : ProgAt p basePC
      (mkCode basePC qUpPC hDonePC (PE.midPrimHubPC (dPC + queryDispatchLen mode)) faultPC))
    (Rel_final : Option (List Bool × KiCfg r_A) → β → Prop)
    (parentReserve : σ_ext → ℕ) (parentInv : σ_ext → KiCfg r_A → Prop)
    (_hParentPres : KiParentPres w slotWords depth parentInv)
    (stepGame : KiStepGameFn ℓ Pt G spec_out ansG ansOut Bool σ_ext β)
    (K_halt : Bool → σ_ext → KiOutComp spec_out ansOut β)
    (_hStepGame : KiStepGameHyp (ℓ := ℓ) (Pt := Pt) (ansOut := ansOut) (clsP := clsP)
      w slotWords maxTime qUpPC (basePC + qRetOff) ansG n_G qPred depth p
      Rel_final parentReserve parentInv pausedInv stepGame)
    (_hExit : KiExitHyp (ansOut := ansOut) (clsP := clsP)
      w maxTime hDonePC depth p Rel_final parentReserve parentInv K_halt)
    (gq : G.Domain) (cont : G.Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool)
    (bRem : ℕ) (ctx : PausedCtx) (ans : { a : G.Range gq // ShortAnsAt G ansG gq a })
    (ansBits : List Bool) (st₀ : σ_ext) (caps : Fin 4 → ℕ) (cRet : KiCfg r_A),
    BitCodec.encode (⟨gq, ans.1⟩ : Σ q', G.Range q') = BitCodec.encode gq ++ ansBits →
    ansBits.length ≤ ansG gq →
    GlobalStateInv w cRet → parentInv st₀ cRet → pausedInv gq cont bRem ctx cRet →
    (∀ cls : Fin 4, cRet.data.regs (capReg cls) = caps cls) →
    cRet.pc = basePC + qRetOff → cRet.data.regs regALen = ansBits.length →
    unpackWords w cRet.data.mem (cRet.data.regs regAPtr) ansBits.length = ansBits →
    (4 + depth) * bankSz w ≤ cRet.data.regs regAPtr →
    (cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 12 * bankSz w ∨
      (slotBase w slotWords (4 + 3 * depth) ≤ cRet.data.regs regAPtr ∧
        cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 15 * bankSz w)) →
    cRet.time + bRem + parentReserve st₀ ≤ maxTime →
    CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps
      (KiSimOut spec_out ansOut w p maxTime cRet)
      (kiFold PE.simMPrim stepGame K_halt (cont ans.1) st₀)

/-- Program-independent paused context for a Bank-0 external adversary `p_A`. -/
structure AdvPausedCtx (r_A : ℕ) where
  c_A : RAMCfg r_A
  ptr : Fin r_A
  len : Fin r_A
  outR : Fin r_A
  outLen : Fin r_A
  k : ℕ
  fuelNext : ℕ

abbrev kiAdvUnit {r_A : ℕ} (basePC qB hD flt : ℕ) (p_A : RAMProgram r_A) : KiProg r_A :=
  compileAdvUnit (fA (r_R := rChain) (r_A := r_A)) regAPtr regALen regAOut regRetIdx regTmp1
    regSrcB basePC qB hD flt p_A

private theorem compileAdvUnit_length_eq_zero_ki {r_A : ℕ}
    (basePC qB hD flt : ℕ) (p_A : RAMProgram r_A) :
    (kiAdvUnit basePC qB hD flt p_A).length = (kiAdvUnit 0 0 0 0 p_A).length := by
  dsimp only [kiAdvUnit, compileAdvUnit]
  simp only [List.length_append, compileAdvBodyAux_length, compileQueryStubsAux_length,
    compileHaltStubs_length]
  have hBT := Computational.Proofs.WordRAM.Link.BankedChainStages.binTreeAux_length_of_eq_len
    (r := linkRegs rChain r_A) regRetIdx regTmp1 regSrcB
    (advDispFuel (advQuerySitesAux 0 p_A).length)
    0 (basePC + p_A.length + 1 + 5 * (advQuerySitesAux 0 p_A).length + 3 * (advHaltSitesAux 0 p_A).length)
    0 (0 + p_A.length + 1 + 5 * (advQuerySitesAux 0 p_A).length + 3 * (advHaltSitesAux 0 p_A).length)
    (advDispLeaves (fA (r_R := rChain) (r_A := r_A)) basePC (advQuerySitesAux 0 p_A))
    (advDispLeaves (fA (r_R := rChain) (r_A := r_A)) 0 (advQuerySitesAux 0 p_A))
    (by simp [advDispLeaves])
  pm_omega

private theorem mem_supportAnsAt_of_liftGame {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {ansG : G.Domain → ℕ} {α : Type} {m : OracleComp (unifSpec + G) α} {x : α}
    (hx : x ∈ support (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + G)
      (ansBudgetSum (mprimAnsBudget ℓ) ansG)) (simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G) m))) :
    x ∈ supportAnsAt (spec := G) ansG m := by
  induction m using OracleComp.inductionOn generalizing x with
  | pure a => simpa [supportAnsAt] using hx
  | query_bind q mx ih =>
      rw [simulateQ_bind, simulateQ_bind, mem_support_bind_iff] at hx
      obtain ⟨r, hr, hx'⟩ := hx
      rw [supportAnsAt, simulateQ_bind, mem_support_bind_iff]
      rcases q with u | gq
      · exact ⟨r, by simp [restrictAnsAt], ih r hx'⟩
      · refine ⟨r, ?_, ih r hx'⟩
        simp only [liftGameToPrim, simulateQ_spec_query, restrictAnsAt, support_map, Set.mem_image] at hr ⊢
        obtain ⟨⟨a', ha'⟩, _, rfl⟩ := hr
        exact ⟨⟨a', (shortAnsAt_sum_inr_iff (mprimAnsBudget ℓ) ansG gq a').1 ha'⟩, by simp, rfl⟩

theorem advRamExec_short_ki {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιG : Type} {G : OracleSpec ιG} [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (hLawG : LawfulBitCodec G.Domain)
    {r_A w addrBound n T_A Q_A Sp_A : ℕ} {ansG : G.Domain → ℕ} (p_A : RAMProgram r_A) (hw0 : 0 < w) :
    ∀ (fuel : ℕ) (c : RAMCfg r_A),
      ramRunHaltsAt G w p_A T_A Q_A Sp_A ansG (fun s => ∀ a ∈ s, a < addrBound)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel c →
      ramCanonQueriesWhere G w
        (fun rawLen bs => rawLen ≤ n ∧ ∃ q : G.Domain, bs = BitCodec.encode q) p_A T_A ansG fuel c →
      AllGameQueriesShortWhere (MPrimGA ℓ Pt) G (mprimAnsBudget ℓ) ansG n (fun _ => True)
        (simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G) (ramExec (spec := G) w p_A T_A c))
  | 0, _, hH, _ => False.elim hH
  | fuel + 1, c, hH, ⟨hCHere, hCNext⟩ => by
      rw [ramExec_step w p_A T_A c (ramRunHaltsAt_time_lt hH), simulateQ_bind]
      have hStepShort : AllGameQueriesShortWhere (MPrimGA ℓ Pt) G (mprimAnsBudget ℓ) ansG n (fun _ => True)
          (simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G) (ramStepWithin (spec := G) w RAMMacros.none T_A p_A c)) := by
        unfold ramStepWithin
        rcases hp : p_A[c.pc]? with _ | ins
        · trivial
        · dsimp only; split_ifs with hPre
          · rw [simulateQ_bind]
            refine allGameQueriesShortWhere_bind ?_ (fun s _ => by cases s <;> (dsimp only; try split_ifs) <;> trivial)
            unfold MainSecurity.ramStep; rw [hp]
            cases ins with
            | query ptr len _ _ =>
                dsimp only; split_ifs with hFitQ
                · rw [hp] at hCHere; simp only [MainSecurity.ramInstrPreCost] at hPre
                  obtain ⟨hLenLe, q₀, hBsEq⟩ := hCHere (by pm_omega)
                  have hDec : BitCodec.decode (α := G.Domain)
                      (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q₀, []) := by
                    rw [hBsEq]; simpa using hLawG q₀ []
                  have hLenEq : (BitCodec.encode q₀).length = c.data.regs len := by
                    rw [← hBsEq, unpackWords_length hw0]
                  simp only [hDec, simulateQ_bind]
                  exact allGameQueriesShortWhere_bind ⟨trivial, by pm_omega, fun _ _ => trivial⟩
                    (fun _ _ => by split_ifs <;> trivial)
                · trivial
            | rand _ _ =>
                simp only [simulateQ_bind]
                exact allGameQueriesShortWhere_bind (fun _ => trivial) (fun _ _ => by split_ifs <;> trivial)
            | halt _ _ => dsimp only; split_ifs <;> trivial
            | «macro» _ _ _ _ _ => dsimp only; split_ifs <;> simp [RAMMacros.none, AllGameQueriesShortWhere]
            | _ => trivial
          · trivial
      exact allGameQueriesShortWhere_bind hStepShort fun st hst => by
        have hstG := mem_supportAnsAt_of_liftGame hst
        cases st with
        | fault => exact False.elim (hH.2.2.2.2.2 .fault hstG)
        | halt _ _ => trivial
        | next c' => exact advRamExec_short_ki hLawG p_A hw0 fuel c' (hH.2.2.2.2.2 (.next c') hstG) (hCNext (.next c') hstG)

theorem advExec_short_ki {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιG : Type} {G : OracleSpec ιG} [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (hLawG : LawfulBitCodec G.Domain)
    {r_A w addrBound n T_A Q_A Sp_A : ℕ} {ansG : G.Domain → ℕ} (p_A : RAMProgram r_A) (dOut : Bool) (hw0 : 0 < w)
    (hHalts : RAMPhaseHaltsStepAt G w p_A T_A Q_A Sp_A ansG (fun s => ∀ a ∈ s, a < addrBound)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) (RAMSnapshot.empty r_A) [])
    (hCanon : RAMPhaseCanonQueriesWhere G w
      (fun rawLen bs => rawLen ≤ n ∧ ∃ q : G.Domain, bs = BitCodec.encode q) p_A T_A ansG (RAMSnapshot.empty r_A) []) :
    AllGameQueriesShortWhere (MPrimGA ℓ Pt) G (mprimAnsBudget ℓ) ansG n (fun _ => True)
      (simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G) (evalOracleRAM w RAMMacros.none p_A dOut T_A ())) := by
  obtain ⟨c₀, hLoad, hH₀⟩ := hHalts
  unfold evalOracleRAM
  change AllGameQueriesShortWhere _ _ _ _ _ _ (simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G)
    (ramRunPhase w RAMMacros.none p_A T_A (RAMSnapshot.empty r_A) [] >>= _))
  rw [ramRunPhase_eq_ramExec, hLoad, simulateQ_bind]
  refine allGameQueriesShortWhere_bind (advRamExec_short_ki hLawG p_A hw0 T_A c₀ hH₀ (hCanon c₀ hLoad)) fun o _ => ?_
  cases o with
  | none => trivial
  | some oc => dsimp only; cases BitCodec.decode (α := Bool) oc.1 <;> trivial

private theorem ki_mkGInv_fA_frame {r_A w : ℕ} {c c' : KiCfg r_A} (hG : GlobalStateInv w c)
    (hFr : ∀ rg, (∀ j : Fin r_A, rg ≠ fA (r_R := rChain) j) → c'.data.regs rg = c.data.regs rg)
    (hMem : ∀ a, c'.data.mem a < 2 ^ w) (hTc : ∀ a ∈ c'.touched, a < 15 * bankSz w) :
    GlobalStateInv w c' :=
  ki_mkGInv_frame (P := fun rg => ∀ j : Fin r_A, rg ≠ fA j) hG hFr
    (fun j => sysReg_ne_fA 0 (by decide) j) (fun j => sysReg_ne_fA 1 (by decide) j)
    (fun j => sysReg_ne_fA 2 (by decide) j) (fun cls j => capReg_ne_fA cls j) hMem hTc

private theorem ki_advSave_below {r_A : ℕ} {k : ℕ} (hk : 3 ≤ k ∧ k < 16) :
    IsSavedBelow (r_A := r_A) 0 (fR ⟨k, by unfold rChain; pm_omega⟩) :=
  Or.inr ⟨⟨k, by unfold rChain; pm_omega⟩, Or.inl hk, rfl⟩

private theorem ki_advQSave_mem_below {w slotWords n idx : ℕ}
    (hSlot : wordsFor w n ≤ slotWords) (hidx : idx < wordsFor w n) :
    IsSavedMemBelow w slotWords 0 (advQSaveSlot w slotWords + idx) :=
  Or.inr ⟨by unfold advQSaveSlot slotBase; pm_omega, by unfold advQSaveSlot slotBase; pm_omega⟩

private theorem kiAdv_prog_parts {r_A w slotWords basePC qUpPC hDonePC faultPC : ℕ}
    (p_A : RAMProgram r_A) {p : KiProg r_A}
    (hProg : ProgAt p basePC
      (kiAdvUnit basePC (basePC + (kiAdvUnit 0 0 0 0 p_A).length) hDonePC faultPC p_A ++
       advQBridgeAndRetCode w slotWords
        (basePC + (kiAdvUnit 0 0 0 0 p_A).length) qUpPC (advDispBasePC basePC p_A))) :
    let unitLen := (kiAdvUnit 0 0 0 0 p_A).length
    ProgAt p basePC (kiAdvUnit basePC (basePC + unitLen) hDonePC faultPC p_A) ∧
    ProgAt p (basePC + unitLen) (advQBridgeAndRetCode w slotWords (basePC + unitLen) qUpPC (advDispBasePC basePC p_A)) ∧
    ProgAt p (advDispBasePC basePC p_A)
      (binTreeAux regRetIdx regTmp1 regSrcB (advDispFuel (advQuerySitesAux 0 p_A).length)
        0 (advDispBasePC basePC p_A) (advDispLeaves (fA (r_R := rChain) (r_A := r_A)) basePC (advQuerySitesAux 0 p_A))) := by
  let unitLen := (kiAdvUnit 0 0 0 0 p_A).length
  have hUL := compileAdvUnit_length_eq_zero_ki (r_A := r_A) basePC (basePC + unitLen) hDonePC faultPC p_A
  obtain ⟨hProgUnit, hProgBr0⟩ := ProgAt.split_append hProg
  refine ⟨hProgUnit, by rw [hUL] at hProgBr0; exact hProgBr0, ?_⟩
  dsimp only [kiAdvUnit, compileAdvUnit] at hProgUnit
  obtain ⟨_, hP3⟩ := ProgAt.split_append hProgUnit
  convert hP3 using 1
  · simp [compileAdvBodyAux_length, compileQueryStubsAux_length, compileHaltStubs_length, advDispBasePC]; pm_omega
  · rfl

private theorem kiAdv_retDisp_step {ιG ιOut : Type} {G : OracleSpec ιG} {spec_out : OracleSpec ιOut}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {σ_ext : Type} {r_A w slotWords addrBound n nAns maxTime basePC qUpPC : ℕ}
    (p_A : RAMProgram r_A) (G_geom : BankGeom w slotWords)
    (hAddr : addrBound ≤ 4 * bankSz w) (hSlotG : wordsFor w (n + nAns + 1) ≤ slotWords)
    (hFitTot : Fits w (n + nAns + 1)) (hSitesLt : (advQuerySitesAux 0 p_A).length < 2 ^ w)
    {p : KiProg r_A} (parentInv : σ_ext → KiCfg r_A → Prop)
    (hParentPres : KiParentPres w slotWords 0 parentInv)
    (hProgBr : ProgAt p (basePC + (kiAdvUnit 0 0 0 0 p_A).length)
      (advQBridgeAndRetCode w slotWords
        (basePC + (kiAdvUnit 0 0 0 0 p_A).length) qUpPC (advDispBasePC basePC p_A)))
    (hProgDisp : ProgAt p (advDispBasePC basePC p_A)
      (binTreeAux regRetIdx regTmp1 regSrcB (advDispFuel (advQuerySitesAux 0 p_A).length)
        0 (advDispBasePC basePC p_A) (advDispLeaves (fA (r_R := rChain) (r_A := r_A)) basePC (advQuerySitesAux 0 p_A))))
    {c_A : RAMCfg r_A} {ptr len outR outLen : Fin r_A} {k : ℕ} (hk : k < (advQuerySitesAux 0 p_A).length)
    (hSite : (advQuerySitesAux 0 p_A)[k]'hk = (c_A.pc, ptr, len, outR, outLen))
    {gq : G.Domain} {ans : G.Range gq} {ansBits : List Bool} {st' : σ_ext} {caps' : Fin 4 → ℕ}
    {cRet : KiCfg r_A}
    (hPairEnc : BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q') = BitCodec.encode gq ++ ansBits)
    (hQLenN : (BitCodec.encode gq).length ≤ n) (hAnsLe : ansBits.length ≤ nAns)
    (hFO : Fits w (c_A.data.regs outR + (packBits w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q'))).length))
    (hIcoOut : ∀ x ∈ Finset.Ico (c_A.data.regs outR)
      (c_A.data.regs outR + (packBits w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q'))).length), x < addrBound)
    (hGRet : GlobalStateInv w cRet) (hPRet : parentInv st' cRet)
    (hCapsRet : ∀ cls : Fin 4, cRet.data.regs (capReg cls) = caps' cls)
    (hpcRet : cRet.pc = basePC + ((kiAdvUnit 0 0 0 0 p_A).length + 53))
    (hALRet : cRet.data.regs regALen = ansBits.length)
    (hAnsUnp : unpackWords w cRet.data.mem (cRet.data.regs regAPtr) ansBits.length = ansBits)
    (hAPGe : (4 + 0) * bankSz w ≤ cRet.data.regs regAPtr)
    (hAPLoc : cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 12 * bankSz w ∨
      (slotBase w slotWords (4 + 3 * 0) ≤ cRet.data.regs regAPtr ∧
        cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 15 * bankSz w))
    (hSO : cRet.data.regs regAdvSaveOut = c_A.data.regs outR)
    (hSR : cRet.data.regs regAdvSaveRet = k)
    (hSL : cRet.data.regs regAdvSaveQLen = (BitCodec.encode gq).length)
    (hSQ : unpackWords w cRet.data.mem (advQSaveSlot w slotWords) (BitCodec.encode gq).length = BitCodec.encode gq)
    (hFARet : ∀ j : Fin r_A, cRet.data.regs (fA (r_R := rChain) j) = c_A.data.regs j)
    (hMARet : ∀ a < addrBound, cRet.data.mem a = c_A.data.mem a)
    (hTimeRet : cRet.time + (21 * ((BitCodec.encode gq).length + nAns) + 14) + (2 * w + 4) ≤ maxTime) :
    let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')
    let ws := packBits w bits
    ∃ c_L' : KiCfg r_A,
      ramExec (spec := spec_out) w p maxTime cRet = ramExec (spec := spec_out) w p maxTime c_L' ∧
      GlobalStateInv w c_L' ∧ parentInv st' c_L' ∧
      (∀ cls : Fin 4, c_L'.data.regs (capReg cls) = caps' cls) ∧
      c_L'.pc = basePC + (c_A.pc + 1) ∧
      (∀ j : Fin r_A, c_L'.data.regs (fA (r_R := rChain) j) = Function.update c_A.data.regs outLen bits.length j) ∧
      (∀ a < addrBound, c_L'.data.mem a = writeWords c_A.data.mem (c_A.data.regs outR) ws a) ∧
      c_L'.time ≤ cRet.time + (21 * ((BitCodec.encode gq).length + nAns) + 14) + (2 * w + 4) := by
  have hw1 : 1 ≤ w := by have := G_geom.hw_lo; pm_omega
  have hPackEq : (packBits w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q'))).length =
      wordsFor w ((BitCodec.encode gq).length + ansBits.length) := by
    rw [packBits_length (by pm_omega), hPairEnc, List.length_append]
  obtain ⟨c_d, hExRet, hGD, hpcD, hSBD, _, hRID, hMemD, _, htD, hFAD, hSavD, hCapsD⟩ :=
    advQRet_exec (spec := spec_out) (maxTime := maxTime) (BitCodec.encode gq) ansBits G_geom
      hProgBr cRet (by pm_omega) hGRet hSQ hSL hALRet hAnsUnp ⟨by simpa using hAPGe, by simpa using hAPLoc⟩
      (by rw [hSO, ← hPackEq]; exact hFO)
      (fun x hx => by rw [hSO, ← hPackEq] at hx; exact lt_of_lt_of_le (hIcoOut x hx) hAddr)
      (le_trans (wordsFor_mono w (by pm_omega)) hSlotG) (by unfold Fits at hFitTot ⊢; pm_omega) (by pm_omega)
  have hLL : (advDispLeaves (fA (r_R := rChain) (r_A := r_A)) basePC (advQuerySitesAux 0 p_A)).length =
      (advQuerySitesAux 0 p_A).length := by simp [advDispLeaves]
  have hLeafEq : (advDispLeaves (fA (r_R := rChain) (r_A := r_A)) basePC (advQuerySitesAux 0 p_A))[k]'(hLL ▸ hk) =
      (fA (r_R := rChain) outLen, basePC + (c_A.pc + 1)) := by
    simp only [advDispLeaves, List.getElem_map, hSite, Nat.add_assoc]
  have hFuelLe := advDispFuel_le_of_lt_pow hw1 hSitesLt
  obtain ⟨c_L', hExDisp, hpcL', hMemL', _, hTcL', htL', hSetOL, hFrL'⟩ :=
    binTreeAux_exec (spec := spec_out) (w := w) (maxTime := maxTime)
      regRetIdx regTmp1 regSrcB (sysReg_ne (by decide)) (sysReg_ne (by decide))
      (advDispFuel (advQuerySitesAux 0 p_A).length) 0 (advDispBasePC basePC p_A)
      (advDispLeaves (fA (r_R := rChain) (r_A := r_A)) basePC (advQuerySitesAux 0 p_A)) k (hLL ▸ hk)
      (hLL ▸ le_two_pow_advDispFuel (advQuerySitesAux 0 p_A).length)
      (by unfold Fits; rw [hLL]; pm_omega) hProgDisp c_d hpcD (by rw [hRID, hSR]; pm_omega) (by pm_omega)
  rw [hLeafEq] at hpcL' hSetOL hFrL'
  refine ⟨c_L', hExRet.trans hExDisp,
    ki_mkGInv_frame (P := fun rg => rg ≠ regTmp1 ∧ rg ≠ fA outLen) hGD (fun rg h => hFrL' rg h.1 h.2)
      ⟨sysReg_ne (by decide), sysReg_ne_fA 0 (by decide) _⟩ ⟨sysReg_ne (by decide), sysReg_ne_fA 1 (by decide) _⟩
      ⟨sysReg_ne (by decide), sysReg_ne_fA 2 (by decide) _⟩
      (fun cls => ⟨ki_capReg_ne_sys cls (by decide) (by pm_omega), capReg_ne_fA cls _⟩)
      (by rw [hMemL']; exact hGD.hMemFits) (by rw [hTcL']; exact hGD.hTouched),
    hParentPres hPRet
      (fun rg hS => by rw [hFrL' rg (ki_savedAbove_ne_sys hS (by decide) (by pm_omega)) (isSavedAbove_ne_fA hS.1 _), hSavD rg hS.1])
      (fun addr hM => by
        rw [hMemL', hMemD, writeWords_out _ _ _ addr]
        rw [hSO, ← hPairEnc]
        by_cases h0 : (packBits w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q'))).length = 0
        · by_cases hlt : addr < c_A.data.regs outR <;> [left; right] <;> pm_omega
        · have hEnd : c_A.data.regs outR + (packBits w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q'))).length ≤ addrBound := by
            have := hIcoOut (c_A.data.regs outR + (packBits w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q'))).length - 1)
              (Finset.mem_Ico.2 ⟨by pm_omega, by pm_omega⟩); pm_omega
          rcases hM with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> [right; (right; unfold slotBase at h1); (right; unfold slotBase at h1)] <;> pm_omega),
    fun cls => by rw [hFrL' (capReg cls) (ki_capReg_ne_sys cls (by decide) (by pm_omega)) (capReg_ne_fA cls _), hCapsD cls, hCapsRet cls],
    hpcL',
    fun j => by
      by_cases hj : j = outLen
      · subst hj; rw [hSetOL, hSBD, ← hPairEnc]; simp
      · rw [hFrL' (fA j) (sysReg_ne_fA 16 (by decide) j).symm (fA_injective.ne hj), hFAD j, hFARet j, Function.update_of_ne hj],
    fun a ha => by rw [hMemL', hMemD, hSO, ← hPairEnc]; unfold writeWords; split_ifs; rfl; exact hMARet a ha,
    by pm_omega⟩

/-- **Bank-0 resumable `KiInnerSub` base case (`kiInner_of_advAt`):** wraps an external adversary
`p_A` into a `depth = 0` `KiInnerSub` with full cross-program `execResume`. -/
@[expose] def kiInner_of_advAt {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιG ιOut : Type} {G : OracleSpec ιG} {spec_out : OracleSpec ιOut}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (PE : KiPrimEnv ℓ Pt spec_out ansOut mode clsP) (hLawfulG : LawfulBitCodec G.Domain)
    {r_A w slotWords addrBound n nAns T_A Q_A Sp_A : ℕ}
    (ansG : G.Domain → ℕ) (hAnsGLe : ∀ q, ansG q ≤ nAns) (p_A : RAMProgram r_A) (dOut : Bool)
    (G_geom : BankGeom w slotWords) (hAddr : addrBound ≤ 4 * bankSz w)
    (hSlotG : wordsFor w (n + nAns + 1) ≤ slotWords) (hFitTot : Fits w (n + nAns + 1))
    (hSitesLt : (advQuerySitesAux 0 p_A).length < 2 ^ w)
    (hHalts0 : RAMPhaseHaltsStepAt G w p_A T_A Q_A Sp_A ansG (fun s => ∀ a ∈ s, a < addrBound)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) (RAMSnapshot.empty r_A) [])
    (hCanon0 : RAMPhaseCanonQueriesWhere G w
      (fun rawLen bs => rawLen ≤ n ∧ ∃ q : G.Domain, bs = BitCodec.encode q)
      p_A T_A ansG (RAMSnapshot.empty r_A) []) :
    KiInnerSub (G := G) PE ansG n (fun _ => True) Unit r_A w slotWords
      (fun mem regs => (∀ a < addrBound, mem a = 0) ∧ ∀ k : Fin r_A, regs k = 0) 0 :=
  let embA := fA (r_R := rChain) (r_A := r_A)
  let unitLen := (kiAdvUnit 0 0 0 0 p_A).length
  let perQueryGlue := 63 * n + 21 * nAns + 2 * w + 40
  let postDec : Option (List Bool × RAMCfg r_A) → OracleComp (unifSpec + G) Bool := fun res =>
    match res with | some (out, _) => pure (decodeOrDefault dOut out) | none => pure dOut
  let advPaused : (gq : G.Domain) → (G.Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool) →
      ℕ → AdvPausedCtx r_A → KiCfg r_A → Prop :=
    fun gq cont bRem ctx c =>
      let qBits := BitCodec.encode gq
      ctx.k < (advQuerySitesAux 0 p_A).length ∧
      (advQuerySitesAux 0 p_A)[ctx.k]? = some (ctx.c_A.pc, ctx.ptr, ctx.len, ctx.outR, ctx.outLen) ∧
      p_A[ctx.c_A.pc]? = some (.query ctx.ptr ctx.len ctx.outR ctx.outLen) ∧
      RAMDataFits w ctx.c_A.data ∧
      ctx.c_A.time + 1 + wordsFor w qBits.length ≤ T_A ∧ ctx.c_A.queries + 1 ≤ Q_A ∧
      ctx.c_A.data.regs ctx.len = qBits.length ∧ qBits.length ≤ n ∧
      unpackWords w ctx.c_A.data.mem (ctx.c_A.data.regs ctx.ptr) qBits.length = qBits ∧
      (∀ ans : { a : G.Range gq // ShortAnsAt G ansG gq a },
        let bits := BitCodec.encode (⟨gq, ans.1⟩ : Σ q', G.Range q')
        let ws := packBits w bits
        let cNext := ramQueryNextCfg (spec := G) w ctx.c_A ctx.ptr ctx.len ctx.outR ctx.outLen gq ans.1
        Fits w bits.length ∧ Fits w (ctx.c_A.data.regs ctx.outR + ws.length) ∧ cNext.time ≤ T_A ∧
        (∀ x ∈ Finset.Ico (ctx.c_A.data.regs ctx.outR) (ctx.c_A.data.regs ctx.outR + ws.length), x < addrBound) ∧
        RAMDataFits w cNext.data ∧
        ramRunHaltsAt G w p_A T_A Q_A Sp_A ansG (fun s => ∀ a ∈ s, a < addrBound)
          (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) ctx.fuelNext cNext ∧
        ramCanonQueriesWhere G w (fun rawLen bs => rawLen ≤ n ∧ ∃ q : G.Domain, bs = BitCodec.encode q)
          p_A T_A ansG ctx.fuelNext cNext ∧
        cont ans.1 = simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G) (ramExec (spec := G) w p_A T_A cNext >>= postDec)) ∧
      c.data.regs regAdvSaveOut = ctx.c_A.data.regs ctx.outR ∧
      c.data.regs regAdvSaveRet = ctx.k ∧ c.data.regs regAdvSaveQLen = qBits.length ∧
      unpackWords w c.data.mem (advQSaveSlot w slotWords) qBits.length = qBits ∧
      (∀ j : Fin r_A, c.data.regs (embA j) = ctx.c_A.data.regs j) ∧
      (∀ a < addrBound, c.data.mem a = ctx.c_A.data.mem a) ∧
      bRem = (21 * (qBits.length + nAns) + 14) + (2 * w + 4) +
        ((T_A - (ctx.c_A.time + 1 + wordsFor w qBits.length)) + (Q_A - (ctx.c_A.queries + 1)) * perQueryGlue + 10)
  have hAdvLoop : ∀ {σ_ext β : Type} {maxTime basePC qUpPC hDonePC faultPC : ℕ} {p : KiProg r_A}
      (_ : ProgAt p basePC (kiAdvUnit basePC (basePC + unitLen) hDonePC faultPC p_A ++
         advQBridgeAndRetCode w slotWords (basePC + unitLen) qUpPC (advDispBasePC basePC p_A)))
      (Rel_final : Option (List Bool × KiCfg r_A) → β → Prop)
      (parentReserve : σ_ext → ℕ) (parentInv : σ_ext → KiCfg r_A → Prop)
      (_ : KiParentPres w slotWords 0 parentInv)
      (stepGame : KiStepGameFn ℓ Pt G spec_out ansG ansOut Bool σ_ext β)
      (K_halt : Bool → σ_ext → KiOutComp spec_out ansOut β)
      (_ : KiStepGameHyp (ℓ := ℓ) (Pt := Pt) (ansOut := ansOut) (clsP := clsP)
        w slotWords maxTime qUpPC (basePC + (unitLen + 53)) ansG n (fun _ => True) 0 p
        Rel_final parentReserve parentInv advPaused stepGame)
      (_ : KiExitHyp (ansOut := ansOut) (clsP := clsP) w maxTime hDonePC 0 p Rel_final parentReserve parentInv K_halt)
      (fuel : ℕ) (c_A : RAMCfg r_A) (c_L : KiCfg r_A) (st : σ_ext) (caps : Fin 4 → ℕ),
      RAMDataFits w c_A.data →
      ramRunHaltsAt G w p_A T_A Q_A Sp_A ansG (fun s => ∀ a ∈ s, a < addrBound)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel c_A →
      ramCanonQueriesWhere G w (fun rawLen bs => rawLen ≤ n ∧ ∃ q : G.Domain, bs = BitCodec.encode q) p_A T_A ansG fuel c_A →
      GlobalStateInv w c_L → parentInv st c_L → (∀ cls : Fin 4, c_L.data.regs (capReg cls) = caps cls) →
      c_L.pc = basePC + c_A.pc → (∀ j : Fin r_A, c_L.data.regs (embA j) = c_A.data.regs j) →
      (∀ a < addrBound, c_L.data.mem a = c_A.data.mem a) →
      c_L.time + ((T_A - c_A.time) + (Q_A - c_A.queries) * perQueryGlue + 10) + parentReserve st ≤ maxTime →
      CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps (KiSimOut spec_out ansOut w p maxTime c_L)
        (kiFold PE.simMPrim stepGame K_halt
          (simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G) (ramExec (spec := G) w p_A T_A c_A >>= postDec)) st) := by
    intro σ_ext β maxTime basePC qUpPC hDonePC faultPC p hProg Rel_final parentReserve parentInv
      hParentPres stepGame K_halt hStepGame hExit
    have hw0 : 0 < w := by have := G_geom.hw_lo; pm_omega
    obtain ⟨hProgUnit, hProgBr, hProgDisp⟩ := kiAdv_prog_parts p_A hProg
    have hNodupSys : List.Nodup ([regAPtr, regALen, regAOut, regRetIdx] : List (KiReg r_A)) := by
      simp [List.nodup_cons, sysReg, Fin.ext_iff]
    have hDisjSysA : ∀ j : Fin r_A, embA j ∉ ([regAPtr, regALen, regAOut, regRetIdx] : List _) := fun j => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, embA]
      exact ⟨(sysReg_ne_fA 10 (by decide) j).symm, (sysReg_ne_fA 11 (by decide) j).symm,
        (sysReg_ne_fA 12 (by decide) j).symm, (sysReg_ne_fA 13 (by decide) j).symm⟩
    intro fuel
    induction fuel with
    | zero => intro _ _ _ _ _ hH; exact False.elim hH
    | succ fuel ih =>
        intro c_A c_L st caps hFitsA hH hC hGL hPL hCaps hpcL hRegs hMem hTime
        have hcAT : c_A.time ≤ T_A := hH.1; have hcAQ : c_A.queries ≤ Q_A := hH.2.1
        rcases adv_step_classify_at G spec_out embA fA_injective regAPtr regALen regAOut regRetIdx
            regTmp1 regSrcB hNodupSys hDisjSysA (maxTime_L := maxTime) (faultPC := faultPC)
            hProgUnit hH hpcL hRegs hMem with
          ⟨c_A', hSW, hH', hts, hqs, hStepL⟩ |
          ⟨d, s, c_A_next, hpA, hPreT, hSW, hHv, hTQv, hStepL⟩ |
          ⟨ptr, len, outR, outLen, k, gq, rem, hpA, ⟨hk, hSite⟩, hPreQ, hPreT, hFitInA,
            hIcoIn, hUnpL, hDec, hAnsA, hStubL⟩ |
          ⟨ptr, len, outBits, c_A', hpA, hSW, hts, hUnpH, hPreT, hFitH, hIcoH, hPost, hStubL⟩
        · obtain ⟨c_L', hExL, hpcL', hRegs', hFrR, hMem', hMemO, htL', _, hTcL'⟩ := hStepL (by pm_omega)
          have hFitsA' := ramDataFits_of_stepWithin_ki (spec := G) (c' := c_A') hFitsA (by rw [hSW]; simp)
          have hGL' := ki_mkGInv_fA_frame hGL hFrR
            (fun a => if ha : a < addrBound then by rw [hMem' a ha]; exact hFitsA'.2 a else by rw [hMemO a (by pm_omega)]; exact hGL.hMemFits a)
            (fun a ha => by rcases Finset.mem_union.1 (hTcL' ha) with ha0 | haI; exact hGL.hTouched a ha0; simp only [Finset.mem_Ico] at haI; pm_omega)
          have hPL' := hParentPres hPL (fun rg hS => hFrR rg fun j => isSavedAbove_ne_fA hS.1 j)
            (fun addr hM => hMemO addr (by rcases hM with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> [pm_omega; (unfold slotBase at h1; pm_omega); (unfold slotBase at h1; pm_omega)]))
          dsimp only [KiSimOut]; rw [hExL, ramExec_step w p_A T_A c_A (ramRunHaltsAt_time_lt hH), hSW, pure_bind]
          exact ih c_A' c_L' st caps hFitsA' hH' (ramCanonQueriesAt_of_det hC hSW) hGL' hPL'
            (fun cls => (hFrR (capReg cls) fun j => capReg_ne_fA cls j).trans (hCaps cls))
            hpcL' hRegs' hMem' (by have := ramRunHaltsAt_time_lt hH; rw [hts, hqs, htL']; pm_omega)
        · obtain ⟨c_L_next, hExL, hBrL⟩ := hStepL (by pm_omega)
          have hSimL : KiSimOut spec_out ansOut w p maxTime c_L =
              ((OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl (c_A.data.regs s)) :
                KiOutComp spec_out ansOut (Fin (c_A.data.regs s + 1))) >>= fun v =>
                KiSimOut spec_out ansOut w p maxTime (c_L_next v)) := by
            dsimp only [KiSimOut]; rw [hExL, simulateQ_bind]
            change (restrictAnsAt (spec := spec_out) ansOut (.inl (c_A.data.regs s)) >>= _) = _; simp [restrictAnsAt]
          have hExA : simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G) (ramExec (spec := G) w p_A T_A c_A >>= postDec) =
              ((OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + G)) (.inl (c_A.data.regs s)) :
                OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) (Fin (c_A.data.regs s + 1))) >>= fun v =>
                simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G) (ramExec (spec := G) w p_A T_A (c_A_next v) >>= postDec)) := by
            rw [ramExec_step w p_A T_A c_A (by pm_omega), hSW, bind_assoc, bind_assoc, simulateQ_bind]; simp only [pure_bind]; rfl
          rw [hSimL, hExA, kiFold_query_inl]
          refine CoupPureQB4.query_inl (c_A.data.regs s) (fun _ => rfl) _ _ fun v => ?_
          obtain ⟨htv, hqv⟩ := hTQv v; obtain ⟨hpcLv, hRegsv, hFrv, hMemv, htLv, _, hTcLv⟩ := hBrL v
          have hMemSv : RAMStep.next (c_A_next v) ∈ supportAnsAt (spec := G) ansG (ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A) := by
            rw [hSW, supportAnsAt, simulateQ_bind]
            change _ ∈ support (liftM (OracleSpec.query (spec := unifSpec + specAnsAt G ansG) (.inl (c_A.data.regs s))) >>= _)
            rw [mem_support_bind_iff]; exact ⟨v, by simp, by simp⟩
          have hMemAv := ramStepWithin_rand_mem hpA (by pm_omega) (supportAnsAt_subset_support _ _ hMemSv)
          exact ih (c_A_next v) (c_L_next v) st caps
            (ramDataFits_of_stepWithin_ki hFitsA (supportAnsAt_subset_support _ _ hMemSv)) (hHv v) (hC.2 (.next (c_A_next v)) hMemSv)
            (ki_mkGInv_fA_frame hGL hFrv (by rw [hMemv]; exact hGL.hMemFits) (by rw [hTcLv]; exact hGL.hTouched))
            (hParentPres hPL (fun rg hS => hFrv rg fun j => isSavedAbove_ne_fA hS.1 j) (fun _ _ => by rw [hMemv]))
            (fun cls => (hFrv (capReg cls) fun j => capReg_ne_fA cls j).trans (hCaps cls))
            hpcLv hRegsv (fun a ha => by rw [hMemv, hMemAv]; exact hMem a ha) (by rw [htv, hqv, htLv]; pm_omega)
        · have hCanonHere := hC.1; rw [hpA] at hCanonHere
          obtain ⟨hLenLeN, q₀, hBsEq⟩ := hCanonHere hPreT
          have hDec0 : BitCodec.decode (α := G.Domain) (unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)) = some (q₀, []) := by
            rw [hBsEq]; simpa using hLawfulG q₀ []
          rw [hDec] at hDec0; injection hDec0 with hPair; cases (Prod.mk.inj hPair).1
          have hQBitsLen : (BitCodec.encode gq).length = c_A.data.regs len := by rw [← hBsEq, unpackWords_length hw0]
          obtain ⟨c_q, hExQ, hpcQ, hmemQ, _, htcQ, htQ, hAPQ, hALQ, hAOQ, hRIQ, hFrQ⟩ := hStubL (by unfold Fits; pm_omega) (by pm_omega)
          have hSlotQ : wordsFor w (BitCodec.encode gq).length ≤ slotWords := le_trans (wordsFor_mono w (by pm_omega)) hSlotG
          have hMul : (Q_A - c_A.queries) * perQueryGlue = (Q_A - (c_A.queries + 1)) * perQueryGlue + perQueryGlue := by
            rw [show Q_A - c_A.queries = (Q_A - (c_A.queries + 1)) + 1 by pm_omega, Nat.add_mul, Nat.one_mul]
          obtain ⟨c_up, hExBr, hGUp, hpcUp, hSO, hSR, hSL, hOP, hOL, hSaveQ, hUpQ, hMemUp, _, htUp, hFAUp, hSavUp, hCapsUp⟩ :=
            advQBridge_exec (spec := spec_out) (maxTime := maxTime) (BitCodec.encode gq) G_geom hProgBr c_q hpcQ
              (ki_mkGInv_not_mem hGL hFrQ hmemQ htcQ (by ki_sys_all))
              (by rw [hALQ, hQBitsLen]) (by rw [hmemQ, hAPQ, hQBitsLen, hUnpL]; exact hBsEq)
              (by rw [hAPQ, hQBitsLen]; exact hFitInA)
              (fun x hx => by rw [hAPQ, hQBitsLen] at hx; exact lt_of_lt_of_le (hIcoIn x hx) hAddr)
              (by unfold Fits at hFitTot ⊢; pm_omega) hSlotQ (by dsimp only [perQueryGlue] at hTime hMul; pm_omega)
          let c_A_next := ramQueryNextCfg (spec := G) w c_A ptr len outR outLen gq
          have hExA : simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G) (ramExec (spec := G) w p_A T_A c_A >>= postDec) =
              ((OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + G)) (.inr (.inr gq)) :
                OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) (G.Range gq)) >>= fun a =>
                let bits := BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q')
                let tNext := c_A.time + 1 + wordsFor w (c_A.data.regs len) + (packBits w bits).length
                if Fits w bits.length ∧ Fits w (c_A.data.regs outR + (packBits w bits).length) ∧ tNext ≤ T_A then
                  simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G) (ramExec (spec := G) w p_A T_A (c_A_next a) >>= postDec)
                else pure dOut) := by
            rw [ramExec_query_step_eq hpA hPreT hFitInA hDec, bind_assoc, simulateQ_bind]
            exact bind_congr fun a => by dsimp only; split_ifs <;> simp only [pure_bind, postDec, simulateQ_pure, c_A_next]
          have hCondShort : ∀ (a : G.Range gq), ShortAnsAt G ansG gq a →
              (let bits := BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q')
               let tNext := c_A.time + 1 + wordsFor w (c_A.data.regs len) + (packBits w bits).length
               if Fits w bits.length ∧ Fits w (c_A.data.regs outR + (packBits w bits).length) ∧ tNext ≤ T_A then
                 simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G) (ramExec (spec := G) w p_A T_A (c_A_next a) >>= postDec)
               else pure dOut) =
              simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G) (ramExec (spec := G) w p_A T_A (c_A_next a) >>= postDec) :=
            fun a ha => by obtain ⟨hFB, hFO, hTA, _, _⟩ := hAnsA a ha; simp only [hFB, hFO, hTA, and_self, ↓reduceIte]
          have hPUp : parentInv st c_up := hParentPres hPL
            (fun rg hS => (hSavUp rg hS.1).trans (hFrQ rg (ki_not_mem_sysWork_abv hS (by ki_sys_all))))
            (fun addr hM => by
              have hSF := G_geom.hSlot_fit; have hSLo := G_geom.hSlot_lo
              rw [hMemUp addr _ _, hmemQ]
              · rcases hM with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> [left; right; right] <;> (unfold advQSaveSlot slotBase at *; pm_omega)
              · rcases hM with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ <;> [left; left; right] <;> (unfold upGQSlot slotBase at *; pm_omega))
          have hRegsUp : ∀ j : Fin r_A, c_up.data.regs (embA j) = c_A.data.regs j := fun j =>
            (hFAUp j).trans ((hFrQ (embA j) (hDisjSysA j)).trans (hRegs j))
          have hMemUpA : ∀ a < addrBound, c_up.data.mem a = c_A.data.mem a := fun a ha => by
            rw [hMemUp a (Or.inl (by unfold advQSaveSlot slotBase; pm_omega)) (Or.inl (by unfold upGQSlot slotBase; pm_omega)), hmemQ]
            exact hMem a ha
          let bRem := (21 * ((BitCodec.encode gq).length + nAns) + 14) + (2 * w + 4) +
            ((T_A - (c_A.time + 1 + wordsFor w (BitCodec.encode gq).length)) + (Q_A - (c_A.queries + 1)) * perQueryGlue + 10)
          let ctx : AdvPausedCtx r_A := ⟨c_A, ptr, len, outR, outLen, k, fuel⟩
          have hStepQ := (ramStepWithin_query_restrict_eq (ansB := ansG) hpA hPreT hFitInA hDec
            (fun a ha => let h := hAnsA a ha; ⟨h.1, h.2.1, h.2.2.1⟩)).1
          have hAnsStep : ∀ ans : { a : G.Range gq // ShortAnsAt G ansG gq a },
              RAMDataFits w (c_A_next ans.1).data ∧
              ramCanonQueriesWhere G w (fun rawLen bs => rawLen ≤ n ∧ ∃ q : G.Domain, bs = BitCodec.encode q)
                p_A T_A ansG fuel (c_A_next ans.1) := fun ans =>
            ⟨ramDataFits_queryNext hFitsA (hAnsA ans.1 ans.2).1,
             hC.2 (.next (c_A_next ans.1)) (by rw [supportAnsAt, hStepQ, mem_support_bind_iff]; exact ⟨ans, by simp, by simp [c_A_next]⟩)⟩
          let contA : G.Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G)) Bool := fun a =>
            let bits := BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q')
            let tNext := c_A.time + 1 + wordsFor w (c_A.data.regs len) + (packBits w bits).length
            if Fits w bits.length ∧ Fits w (c_A.data.regs outR + (packBits w bits).length) ∧ tNext ≤ T_A then
              simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G) (ramExec (spec := G) w p_A T_A (c_A_next a) >>= postDec)
            else pure dOut
          have hPausedUp : advPaused gq contA bRem ctx c_up :=
            ⟨hk, by rw [List.getElem?_eq_getElem hk, hSite], hpA, hFitsA,
              by rw [hQBitsLen]; exact hPreT, by pm_omega, hQBitsLen.symm, by pm_omega,
              by rw [hQBitsLen]; exact hBsEq, fun ans => by
                obtain ⟨hFB, hFO, hTA, hIco, hHAns⟩ := hAnsA ans.1 ans.2
                obtain ⟨hFitsAns, hCAns⟩ := hAnsStep ans
                exact ⟨hFB, hFO, hTA, hIco, hFitsAns, hHAns, hCAns, hCondShort ans.1 ans.2⟩,
              by rw [hSO, hAOQ], by rw [hSR, hRIQ], hSL, hSaveQ, hRegsUp, hMemUpA, rfl⟩
          dsimp only [KiSimOut]; rw [hExQ, hExBr, hExA, kiFold_query_game]
          refine hStepGame gq contA st caps bRem ctx c_up _ trivial (by pm_omega) hGUp hPUp hPausedUp
            (fun cls => (hCapsUp cls).trans ((hFrQ (capReg cls) (ki_not_mem_sysWork_cap cls (by ki_sys_all))).trans (hCaps cls)))
            hpcUp hOP hOL hUpQ (by dsimp only [bRem, perQueryGlue] at hTime hMul ⊢; pm_omega)
            fun ans ansBits st' caps' cRet hPairEnc hAnsLe hGRet hPRet hCapsRet hpcRet hALRet
              hAnsUnp hAPGe hAPLoc hSavRet hMemRet hTimeRet => ?_
          rw [hCondShort ans.1 ans.2]
          obtain ⟨_, hFO, _, hIcoOut, hHAns⟩ := hAnsA ans.1 ans.2; obtain ⟨hFitsAns, hCAns⟩ := hAnsStep ans
          obtain ⟨c_L', hExRD, hGL', hPL', hCapsL', hpcL', hRegsL', hMemL'A, htRD⟩ :=
            kiAdv_retDisp_step (spec_out := spec_out) (maxTime := maxTime) p_A G_geom hAddr hSlotG hFitTot hSitesLt
              parentInv hParentPres hProgBr hProgDisp hk hSite hPairEnc (by pm_omega) (hAnsLe.trans (hAnsGLe gq))
              hFO hIcoOut hGRet hPRet hCapsRet hpcRet hALRet hAnsUnp hAPGe hAPLoc
              (by rw [hSavRet regAdvSaveOut (ki_advSave_below (by decide)), hSO, hAOQ])
              (by rw [hSavRet regAdvSaveRet (ki_advSave_below (by decide)), hSR, hRIQ])
              (by rw [hSavRet regAdvSaveQLen (ki_advSave_below (by decide)), hSL])
              (by rw [unpackWords_congr w _ _ fun _ hj => hMemRet _ (ki_advQSave_mem_below hSlotQ hj)]; exact hSaveQ)
              (fun j => by rw [hSavRet (embA j) (Or.inl ⟨j, rfl⟩)]; exact hRegsUp j)
              (fun a ha => by rw [hMemRet a (Or.inl (lt_of_lt_of_le ha hAddr))]; exact hMemUpA a ha)
              (by dsimp [bRem] at hTimeRet; pm_omega)
          dsimp only [KiSimOut]; rw [hExRD]
          exact ih (c_A_next ans.1) c_L' st' caps' hFitsAns hHAns hCAns hGL' hPL' hCapsL' hpcL' hRegsL' hMemL'A
            (by dsimp [bRem, c_A_next, ramQueryNextCfg] at hTimeRet ⊢; rw [hQBitsLen] at hTimeRet; pm_omega)
        · obtain ⟨c_h, hExH, hpcH, hmemH, _, htcH, htH, hAPH, hALH, hFrH⟩ := hStubL (by pm_omega)
          have hExA : simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G) (ramExec (spec := G) w p_A T_A c_A >>= postDec) =
              pure (decodeOrDefault dOut outBits) := by
            rw [ramExec_step w p_A T_A c_A (by pm_omega), hSW, pure_bind, pure_bind]; simp [postDec]
          obtain ⟨y, rem, hDecB⟩ := hPost
          dsimp only [KiSimOut]; rw [hExH, hExA, kiFold_pure]
          exact hExit (decodeOrDefault dOut outBits) st caps c_h
            (ki_mkGInv_not_mem hGL hFrH hmemH htcH (by ki_sys_all))
            (hParentPres hPL (fun rg hS => hFrH rg (ki_not_mem_sysWork_abv hS (by ki_sys_all))) (fun _ _ => by rw [hmemH]))
            (fun cls => (hFrH (capReg cls) (ki_not_mem_sysWork_cap cls (by ki_sys_all))).trans (hCaps cls))
            hpcH (by rw [hAPH, hALH]; exact hFitH)
            (fun x hx => by rw [hAPH, hALH] at hx; exact lt_of_lt_of_le (hIcoH x hx) (by simpa using hAddr))
            (by rw [hmemH, hAPH, hALH, hUnpH]; simp [decodeOrDefault, hDecB]) (by pm_omega)
  { aInLen := 0
    comp := fun () => simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G) (evalOracleRAM w RAMMacros.none p_A dOut T_A ())
    hShort := fun () => advExec_short_ki hLawfulG p_A dOut (by have := G_geom.hw_lo; pm_omega) hHalts0 hCanon0
    numCallers := 0, mkRetTargets := fun _ => [], hRetLen := fun _ => rfl
    codeLen := unitLen + 106, entryOff := 0, qRetOff := unitLen + 53
    hEntryOff := Nat.zero_le _, hQRetOff := by pm_omega
    mkCode := fun basePC qUpPC hDonePC _ faultPC =>
      kiAdvUnit basePC (basePC + unitLen) hDonePC faultPC p_A ++
      advQBridgeAndRetCode w slotWords (basePC + unitLen) qUpPC (advDispBasePC basePC p_A)
    hCodeLen := fun basePC qUpPC hDonePC _ faultPC => by
      dsimp only [unitLen]
      simp only [List.length_append, compileAdvUnit_length_eq_zero_ki, advQBridgeAndRetCode_length]
    hRetBounds := fun _ _ ht => by simp at ht
    hProgAllowed := fun {tgtOK} basePC qUpPC hDonePC _ faultPC hQUp hHD _ hFlt hGe =>
      progAllowed_append
        (compileAdvUnit_progAllowed embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
          basePC (basePC + unitLen) hDonePC faultPC p_A (fun _ => by simp [embA, not_isProtectedCapReg_fA])
          rfl rfl rfl rfl rfl (hGe _ (by pm_omega)) hHD hFlt hGe)
        (advQBridgeAndRetCode_progAllowed w slotWords (basePC + unitLen) qUpPC (advDispBasePC basePC p_A)
          hQUp (hGe _ (by unfold advDispBasePC; pm_omega)) (fun t ht1 _ => hGe t (by pm_omega)))
    instrBitsBound := 512 * (p_A.map ramInstrBits).sum + 53456
    hInstrBits := fun basePC qUpPC hDonePC _ faultPC hEnd hQUp hHD _ hFlt => by
      have hUL := compileAdvUnit_length_eq_zero_ki (r_A := r_A) basePC (basePC + unitLen) hDonePC faultPC p_A
      have hU := compileAdvUnit_instrSum_le_chain basePC (basePC + unitLen) hDonePC faultPC p_A
        (by rw [hUL]; dsimp only [unitLen, kiAdvUnit] at hEnd ⊢; unfold immCapC at hEnd; pm_omega)
        (by unfold immCapC at hEnd; pm_omega) (by unfold immCapC at hHD; pm_omega) (by unfold immCapC at hFlt; pm_omega)
      have hDispLe : advDispBasePC basePC p_A ≤ basePC + unitLen := by
        dsimp only [unitLen]; rw [← hUL]; unfold advDispBasePC kiAdvUnit compileAdvUnit
        simp only [List.length_append, compileAdvBodyAux_length, compileQueryStubsAux_length, compileHaltStubs_length]; pm_omega
      have hB := ramInstrBits_sum_le_of_progSmallC (advQBridgeAndRetCode_progSmallC (r_A := r_A)
        (w := w) (slotWords := slotWords) (qBridgePC := basePC + unitLen) (qUpPC := qUpPC)
        (advDispPC := advDispBasePC basePC p_A) G_geom (by pm_omega) hQUp (by pm_omega))
      rw [advQBridgeAndRetCode_length] at hB
      simp only [List.map_append, List.sum_append, kiAdvUnit]; pm_omega
    timeBudget := T_A + Q_A * perQueryGlue + 10
    PausedCtx := AdvPausedCtx r_A, pausedInv := advPaused
    pausedInv_ext := fun {gq _ _ _ _ _} hP hReg hMem => by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hSO, hSR, hSL, hSQ, hFA, hMA, hBR⟩ := hP
      have hSlotQ : wordsFor w (BitCodec.encode gq).length ≤ slotWords := le_trans (wordsFor_mono w (by pm_omega)) hSlotG
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
        (hReg regAdvSaveOut (ki_advSave_below (by decide))).trans hSO,
        (hReg regAdvSaveRet (ki_advSave_below (by decide))).trans hSR,
        (hReg regAdvSaveQLen (ki_advSave_below (by decide))).trans hSL,
        (unpackWords_congr w _ _ fun _ hj => hMem _ (ki_advQSave_mem_below hSlotQ hj)).trans hSQ,
        fun j => (hReg (embA j) (Or.inl ⟨j, rfl⟩)).trans (hFA j),
        fun a ha => (hMem a (Or.inl (lt_of_lt_of_le ha hAddr))).trans (hMA a ha), hBR⟩
    pausedBRem_le := fun {gq cont bRem ctx c} hP => by
      obtain ⟨_, _, _, _, _, hQ1, _, hQL, _, _, _, _, _, _, _, _, hBR⟩ := hP
      have hMul : (Q_A - (ctx.c_A.queries + 1)) * perQueryGlue + perQueryGlue ≤ Q_A * perQueryGlue := by
        rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right _ (by pm_omega)
      dsimp only [perQueryGlue] at hMul hBR ⊢; pm_omega
    pausedContShort := fun hP a ha => by
      obtain ⟨_, _, _, _, _, hHAns, hCAns, hContEq⟩ := hP.2.2.2.2.2.2.2.2.2.1 ⟨a, ha⟩
      rw [hContEq, simulateQ_bind]
      exact allGameQueriesShortWhere_bind
        (advRamExec_short_ki hLawfulG p_A (by have := G_geom.hw_lo; pm_omega) _ _ hHAns hCAns)
        fun o _ => by cases o <;> trivial
    execStart := fun _ _ _ hProg Rel_final parentReserve parentInv hParentPres
        stepGame K_halt hStepGame hExit _a st₀ caps c_in hGIn hInit0 hPIn hCapsIn hpcIn _ hTimeIn => by
      have hLoad0 : ramLoad w (RAMSnapshot.empty r_A) ([] : List Bool) =
          some { pc := 0, data := ⟨fun _ => 0, fun _ => 0⟩, time := 0, queries := 0, touched := Finset.range 1 } := by
        unfold ramLoad
        have hF0 : Fits w 0 := Nat.two_pow_pos w
        have hF1 : Fits w 1 := by unfold Fits; have := G_geom.hw_lo; have := Nat.lt_two_pow_self (n := w); pm_omega
        have hWW : writeWords (fun _ => 0) 0 [0] = (fun _ => 0) := funext fun addr => by
          by_cases ha : addr = 0; · subst ha; rfl
          · exact writeWords_out _ 0 [0] addr (by simp; pm_omega)
        simp only [RAMSnapshot.empty, RAMData.zero, List.length_nil, Nat.zero_add, packBits_nil, hF0, hF1, and_self, ↓reduceIte, Finset.empty_union, hWW]
      let c_A₀ : RAMCfg r_A := { pc := 0, data := ⟨fun _ => 0, fun _ => 0⟩, time := 0, queries := 0, touched := Finset.range 1 }
      have hEvalEq : evalOracleRAM w RAMMacros.none p_A dOut T_A () = (ramExec (spec := G) w p_A T_A c_A₀ >>= postDec) := by
        unfold evalOracleRAM; change (ramRunPhase w RAMMacros.none p_A T_A (RAMSnapshot.empty r_A) [] >>= _) = _
        rw [ramRunPhase_eq_ramExec, hLoad0]; dsimp only
        exact bind_congr fun res => by cases res with | none => rfl | some oc => dsimp only [postDec, decodeOrDefault]; cases BitCodec.decode (α := Bool) oc.1 <;> rfl
      rw [hEvalEq]; obtain ⟨c_A₀_raw, hLoadRaw, hH₀_raw⟩ := hHalts0
      rw [hLoad0] at hLoadRaw; injection hLoadRaw with hEq; cases hEq
      exact hAdvLoop hProg Rel_final parentReserve parentInv hParentPres stepGame K_halt hStepGame hExit
        T_A c_A₀ c_in st₀ caps (ramDataFits_ramLoad (ramDataFits_empty w r_A) hLoad0)
        hH₀_raw (hCanon0 c_A₀ hLoad0) hGIn hPIn hCapsIn (by simpa [c_A₀] using hpcIn)
        (fun j => by simpa [c_A₀, embA] using hInit0.1.2 j) (fun a ha => by simpa [c_A₀] using hInit0.1.1 a ha)
        (by simpa [c_A₀] using hTimeIn)
    execResume := fun {_ _ maxTime _ _ _ _ _ _ _ _} _ _ _ hProg Rel_final parentReserve parentInv hParentPres
        stepGame K_halt hStepGame hExit gq cont bRem ctx ans ansBits st₀ caps cRet
        hPairEnc hAnsLe hGRet hPRet hPaused hCapsRet hpcRet hALRet hAnsUnp hAPGe hAPLoc hTimeRet => by
      obtain ⟨hk, hSite?, _, _, _, _, hLenEq, hQLenN, _, hAnsAll, hSO, hSR, hSL, hSQ, hFARet, hMARet, hBR⟩ := hPaused
      have hSite : (advQuerySitesAux 0 p_A)[ctx.k]'hk = (ctx.c_A.pc, ctx.ptr, ctx.len, ctx.outR, ctx.outLen) := by
        rw [List.getElem?_eq_getElem hk] at hSite?; exact Option.some.inj hSite?
      obtain ⟨_, hFO, _, hIcoOut, hFitsAns, hHAns, hCAns, hContEq⟩ := hAnsAll ans
      rw [hContEq]; obtain ⟨_, hProgBr, hProgDisp⟩ := kiAdv_prog_parts p_A hProg
      obtain ⟨c_L', hExRD, hGL', hPL', hCapsL', hpcL', hRegsL', hMemL'A, htRD⟩ :=
        kiAdv_retDisp_step (spec_out := spec_out) (maxTime := maxTime) p_A G_geom hAddr hSlotG hFitTot hSitesLt
          parentInv hParentPres hProgBr hProgDisp hk hSite hPairEnc hQLenN (hAnsLe.trans (hAnsGLe gq))
          hFO hIcoOut hGRet hPRet hCapsRet hpcRet hALRet hAnsUnp hAPGe hAPLoc hSO hSR hSL hSQ hFARet hMARet
          (by rw [hBR] at hTimeRet; pm_omega)
      dsimp only [KiSimOut]; rw [hExRD]
      exact hAdvLoop hProg Rel_final parentReserve parentInv hParentPres stepGame K_halt hStepGame hExit
        ctx.fuelNext (ramQueryNextCfg (spec := G) w ctx.c_A ctx.ptr ctx.len ctx.outR ctx.outLen gq ans.1)
        c_L' st₀ caps hFitsAns hHAns hCAns hGL' hPL' hCapsL' hpcL' hRegsL' hMemL'A
        (by rw [hBR] at hTimeRet; dsimp [ramQueryNextCfg] at ⊢; rw [hLenEq]; pm_omega) }

/-! ## §5. Resumable Banked Stage-Phase Runners (`kiStagePhase_*`) -/

/-- Query-buffer canonicality for game-only stage phases (0 `MPrimGA` queries, every `G_out` query
encoded canonically as `true :: BitCodec.encode gq` with `rawLen ≤ n_out + 1`). -/
@[expose] def kiOnlyGameQBufOK {ιG : Type} (G_out : OracleSpec ιG) [BitCodec G_out.Domain]
    (n_out : ℕ) (rawLen : ℕ) (bs : List Bool) : Prop :=
  rawLen ≤ n_out + 1 ∧ ∃ gq : G_out.Domain, bs = true :: BitCodec.encode gq

/-- Paused mid-phase state for a single relocated game-only stage phase `p₀` at bank `stageBank w j`. -/
structure StagePhasePausedCtx (r₀ : ℕ) where
  c₀ : RAMCfg r₀
  ptr : Fin r₀
  len : Fin r₀
  outR : Fin r₀
  outLen : Fin r₀
  k : ℕ

private theorem ki_sRawQSlot_mem_below {w slotWords n : ℕ} (j : Fin 8)
    (hSlotQ : wordsFor w n ≤ slotWords) {idx : ℕ} (hidx : idx < wordsFor w n) :
    IsSavedMemBelow w slotWords (j.val + 1) (sRawQSlot w slotWords j + idx) :=
  Or.inr ⟨by unfold sRawQSlot slotBase; pm_omega, by
    unfold sRawQSlot slotBase
    have h := Nat.mul_le_mul_right slotWords (show 4 + 3 * j.val + 1 ≤ 3 + 3 * (j.val + 1) by pm_omega)
    rw [Nat.add_mul, Nat.one_mul] at h; pm_omega⟩

section StagePhasePausedSec
variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
  {ιG : Type} {G_out : OracleSpec ιG}
  [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]

/-- Invariant certifying `c` is paused at a `G_out` query `gq` inside game-only phase `p₀` of stage `j`. -/
@[expose] def stagePhasePaused (ansG_out : G_out.Domain → ℕ) (n_out nAns_out : ℕ) {r₀ r_A : ℕ}
    (w slotWords subNumCallers phIdx T₀ Q₀ Sp₀ : ℕ)
    (j : Fin 8) (hr₀ : r₀ ≤ 256) (p₀ : RAMProgram r₀) (post₀ : List Bool → RAMSnapshot r₀ → Prop)
    (postReserve : ℕ) (localInv : KiCfg r_A → Prop)
    (tail : Option (List Bool × RAMCfg r₀) → OracleComp (unifSpec + (MPrimGA ℓ Pt + G_out)) Bool)
    (gq : G_out.Domain) (cont : G_out.Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G_out)) Bool)
    (bRem : ℕ) (ctx : StagePhasePausedCtx r₀) (c : KiCfg r_A) : Prop :=
  let qBits := BitCodec.encode gq
  ctx.k < (advQuerySitesAux 0 p₀).length ∧
  (advQuerySitesAux 0 p₀)[ctx.k]? = some (ctx.c₀.pc, ctx.ptr, ctx.len, ctx.outR, ctx.outLen) ∧
  p₀[ctx.c₀.pc]? = some (.query ctx.ptr ctx.len ctx.outR ctx.outLen) ∧
  RAMDataFits w ctx.c₀.data ∧ ctx.c₀.time + 1 + wordsFor w (ctx.c₀.data.regs ctx.len) ≤ T₀ ∧
  ctx.c₀.queries + 1 ≤ Q₀ ∧ qBits.length ≤ n_out ∧
  (∀ ans : { a : G_out.Range gq // ShortAnsAt G_out ansG_out gq a },
    let bits := BitCodec.encode (⟨.inr gq, ans.1⟩ : Σ q', (MPrimGA ℓ Pt + G_out).Range q')
    let ws := packBits w bits
    let cNext := ramQueryNextCfg (spec := MPrimGA ℓ Pt + G_out) w ctx.c₀ ctx.ptr ctx.len ctx.outR ctx.outLen (.inr gq) ans.1
    cNext.time ≤ T₀ ∧ Fits w bits.length ∧
    (∀ x ∈ Finset.Ico (ctx.c₀.data.regs ctx.outR) (ctx.c₀.data.regs ctx.outR + ws.length), x < bankSz w) ∧
    (∃ fuelNext : ℕ, RAMDataFits w cNext.data ∧
      ramRunHaltsAt (MPrimGA ℓ Pt + G_out) w p₀ T₀ Q₀ Sp₀ (ansBudgetSum (mprimAnsBudget ℓ) ansG_out)
        (fun s => ∀ x ∈ s, x < bankSz w) post₀ fuelNext cNext ∧
      ramCanonQueriesWhere (MPrimGA ℓ Pt + G_out) w (kiOnlyGameQBufOK G_out n_out) p₀ T₀
        (ansBudgetSum (mprimAnsBudget ℓ) ansG_out) fuelNext cNext) ∧
    cont ans.1 = (ramExec (spec := MPrimGA ℓ Pt + G_out) w p₀ T₀ cNext >>= tail)) ∧
  c.data.regs (sBank j) = stageBank w j ∧ c.data.regs (sSavePh j) = phIdx ∧
  c.data.regs (sSaveQLen j) = qBits.length ∧
  c.data.regs (sSaveOut j) = (if ctx.c₀.data.regs ctx.outR < bankSz w then ctx.c₀.data.regs ctx.outR + stageBank w j else stageBank w j) ∧
  c.data.regs (sSaveRet j) = ctx.k ∧
  unpackWords w c.data.mem (sRawQSlot w slotWords j) qBits.length = qBits ∧
  (∀ idx : Fin r₀, c.data.regs (fR (embStage j hr₀ idx)) = ctx.c₀.data.regs idx) ∧
  (∀ u < bankSz w, c.data.mem (stageBank w j + u) = ctx.c₀.data.mem u) ∧
  localInv c ∧
  bRem = (2 * (T₀ - ctx.c₀.time) + (Q₀ - (ctx.c₀.queries + 1)) * stageGameQueryGlue w subNumCallers n_out nAns_out + 20) +
    (2 * n_out + 22 * nAns_out + 21 * w + 2 * phIdx + 40 + (2 * w + 4)) + postReserve

section StagePhasePausedLemmas
variable {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ}
  {r₀ r_A w slotWords subNumCallers phIdx T₀ Q₀ Sp₀ : ℕ}
  {j : Fin 8} {hr₀ : r₀ ≤ 256} {p₀ : RAMProgram r₀} {post₀ : List Bool → RAMSnapshot r₀ → Prop}
  {postReserve : ℕ}

theorem stagePhasePaused_ext {localInv : KiCfg r_A → Prop}
    (hSlotOut : wordsFor w n_out ≤ slotWords) (hLocalPres : KiLocalPres w slotWords j localInv)
    {tail gq cont bRem ctx c₁ c₂}
    (hP : stagePhasePaused (ℓ := ℓ) (Pt := Pt) ansG_out n_out nAns_out
      w slotWords subNumCallers phIdx T₀ Q₀ Sp₀ j hr₀ p₀ post₀ postReserve localInv tail gq cont bRem ctx c₁)
    (hReg : ∀ rg, IsSavedBelow (j.val + 1) rg → c₂.data.regs rg = c₁.data.regs rg)
    (hMem : ∀ addr, IsSavedMemBelow w slotWords (j.val + 1) addr → c₂.data.mem addr = c₁.data.mem addr) :
    stagePhasePaused (ℓ := ℓ) (Pt := Pt) ansG_out n_out nAns_out
      w slotWords subNumCallers phIdx T₀ Q₀ Sp₀ j hr₀ p₀ post₀ postReserve localInv tail gq cont bRem ctx c₂ := by
  have hj8 := j.isLt
  obtain ⟨h1, h2, h3, h4, h5, h6, hQL, hAns, hBk, hPh, hSL, hSO, hSR, hRaw, hEmb, hBm, hLoc, hBR⟩ := hP
  have hCtrlB : ∀ (r : Fin rChain), 16 ≤ r.val → r.val < 16 + 12 * (j.val + 1) →
      c₂.data.regs (fR r) = c₁.data.regs (fR r) := fun r hr1 hr2 =>
    hReg (fR r) (Or.inr ⟨r, Or.inl ⟨by pm_omega, hr2⟩, rfl⟩)
  refine ⟨h1, h2, h3, h4, h5, h6, hQL, hAns,
    (hCtrlB _ (by dsimp [sBank]; pm_omega) (by dsimp [sBank]; pm_omega)).trans hBk,
    (hCtrlB _ (by dsimp; pm_omega) (by dsimp; pm_omega)).trans hPh,
    (hCtrlB _ (by dsimp; pm_omega) (by dsimp; pm_omega)).trans hSL,
    (hCtrlB _ (by dsimp; pm_omega) (by dsimp; pm_omega)).trans hSO,
    (hCtrlB _ (by dsimp; pm_omega) (by dsimp; pm_omega)).trans hSR,
    (unpackWords_congr w (sRawQSlot w slotWords j) (BitCodec.encode gq).length
      fun _ hi => hMem _ (ki_sRawQSlot_mem_below j (le_trans (wordsFor_mono w hQL) hSlotOut) hi)).trans hRaw,
    fun idx => by have hi := idx.isLt; exact (hReg _ (Or.inr ⟨embStage j hr₀ idx, Or.inr ⟨by dsimp [embStage]; pm_omega, by dsimp [embStage]; pm_omega⟩, rfl⟩)).trans (hEmb idx),
    fun u hu => (hMem _ (Or.inl (by have := stageBank_add_sz w j; pm_omega))).trans (hBm u hu),
    hLocalPres hLoc (fun rg hB => hReg rg (isSavedBelow_mono (Nat.le_succ _) hB))
      (fun addr hM => hMem addr (isSavedMemBelow_mono (Nat.le_succ _) hM))
      (hCtrlB _ (by dsimp; pm_omega) (by dsimp; pm_omega)) (hCtrlB _ (by dsimp; pm_omega) (by dsimp; pm_omega))
      (hCtrlB _ (by dsimp; pm_omega) (by dsimp; pm_omega)) (hCtrlB _ (by dsimp; pm_omega) (by dsimp; pm_omega)), hBR⟩

theorem stagePhasePaused_bRem_le {localInv : KiCfg r_A → Prop} {tail gq cont bRem ctx c}
    (hPhLt6 : phIdx < 6)
    (hP : stagePhasePaused (ℓ := ℓ) (Pt := Pt) ansG_out n_out nAns_out
      w slotWords subNumCallers phIdx T₀ Q₀ Sp₀ j hr₀ p₀ post₀ postReserve localInv tail gq cont bRem ctx c) :
    bRem ≤ 2 * T₀ + Q₀ * stageGameQueryGlue w subNumCallers n_out nAns_out + 20 + postReserve := by
  obtain ⟨_, _, _, _, _, hQ1, _, _, _, _, _, _, _, _, _, _, _, hBR⟩ := hP
  have h2 := Nat.mul_le_mul_right (stageGameQueryGlue w subNumCallers n_out nAns_out)
    (show (Q₀ - (ctx.c₀.queries + 1)) + 1 ≤ Q₀ by pm_omega)
  rw [Nat.add_mul, Nat.one_mul] at h2
  have hG : 2 * n_out + 22 * nAns_out + 21 * w + 2 * phIdx + 40 + (2 * w + 4) ≤
      stageGameQueryGlue w subNumCallers n_out nAns_out := by unfold stageGameQueryGlue; pm_omega
  pm_omega

theorem stagePhasePaused_mono_localInv {L₁ L₂ : KiCfg r_A → Prop}
    (hImp : ∀ c, L₁ c → L₂ c) {tail gq cont bRem ctx c}
    (hP : stagePhasePaused (ℓ := ℓ) (Pt := Pt) ansG_out n_out nAns_out
      w slotWords subNumCallers phIdx T₀ Q₀ Sp₀ j hr₀ p₀ post₀ postReserve L₁ tail gq cont bRem ctx c) :
    stagePhasePaused (ℓ := ℓ) (Pt := Pt) ansG_out n_out nAns_out
      w slotWords subNumCallers phIdx T₀ Q₀ Sp₀ j hr₀ p₀ post₀ postReserve L₂ tail gq cont bRem ctx c := by
  obtain ⟨h1, h2, h3, h4, h5, h6, hQL, hAns, hBk, hPh, hSL, hSO, hSR, hRaw, hEmb, hBm, hLoc, hBR⟩ := hP
  exact ⟨h1, h2, h3, h4, h5, h6, hQL, hAns, hBk, hPh, hSL, hSO, hSR, hRaw, hEmb, hBm, hImp c hLoc, hBR⟩

end StagePhasePausedLemmas
end StagePhasePausedSec

theorem kiStagePhase_mkGInv {r₀ r_A w bankBase : ℕ} {c_L : KiCfg r_A} {d₀ : RAMData r₀}
    (hFits₀ : RAMDataFits w d₀) (hMemBank : ∀ u < bankSz w, c_L.data.mem (bankBase + u) = d₀.mem u)
    (hZ : c_L.data.regs regZero = 0) (hO : c_L.data.regs regOne = 1) (hW : c_L.data.regs regW = w)
    (hMemOut : ∀ addr, (addr < bankBase ∨ bankBase + bankSz w ≤ addr) → Fits w (c_L.data.mem addr))
    (hTc : ∀ addr ∈ c_L.touched, addr < 15 * bankSz w)
    (hCF : ∀ cls : Fin 4, Fits w (c_L.data.regs (capReg cls))) : GlobalStateInv w c_L :=
  ⟨hZ, hO, hW, fun addr => by
    by_cases hIn : bankBase ≤ addr ∧ addr < bankBase + bankSz w
    · have hu : addr - bankBase < bankSz w := by pm_omega
      rw [show addr = bankBase + (addr - bankBase) by pm_omega, hMemBank _ hu]; exact hFits₀.2 _
    · exact hMemOut addr (by pm_omega), hTc, hCF⟩

@[expose] def ramPhaseToPair {r₀ : ℕ} : Option (List Bool × RAMCfg r₀) → (List Bool × RAMSnapshot r₀)
  | some (out, c) => (out, ⟨c.data, c.touched⟩)
  | none => ([], RAMSnapshot.empty r₀)

abbrev KiStageStepGameH {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιG ιOut : Type} {G_out : OracleSpec ιG} {spec_out : OracleSpec ιOut}
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    (ansG_out : G_out.Domain → ℕ) (ansOut : spec_out.Domain → ℕ) (clsP : Fin 4 → spec_out.Domain → Bool)
    {r₀ r_A : ℕ} (w slotWords maxTime rawBridgePC qUpPC subNumCallers phIdx n_out nAns_out T₀ Q₀ Sp₀ : ℕ)
    (p : KiProg r_A) (j : Fin 8) (hr₀ : r₀ ≤ 256) (p₀ : RAMProgram r₀)
    (post₀ : List Bool → RAMSnapshot r₀ → Prop) {σ_ext β : Type}
    (Rel_final : Option (List Bool × KiCfg r_A) → β → Prop)
    (parentReserve : σ_ext → ℕ) (parentInv : σ_ext → KiCfg r_A → Prop)
    (localInv : KiCfg r_A → Prop)
    (tail : Option (List Bool × RAMCfg r₀) → OracleComp (unifSpec + (MPrimGA ℓ Pt + G_out)) Bool)
    (postReserve : ℕ)
    (stepGame : KiStepGameFn ℓ Pt G_out spec_out ansG_out ansOut Bool σ_ext β) : Prop :=
  KiStepGameHyp (ℓ := ℓ) (Pt := Pt) (ansOut := ansOut) (clsP := clsP)
    w slotWords maxTime qUpPC (rawBridgePC + 58) ansG_out n_out (fun _ => True) (j.val + 1) p
    Rel_final parentReserve parentInv
    (stagePhasePaused (ℓ := ℓ) (Pt := Pt) ansG_out n_out nAns_out
      w slotWords subNumCallers phIdx T₀ Q₀ Sp₀ j hr₀ p₀ post₀ postReserve localInv tail)
    stepGame

abbrev KiStageExitH {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    (ansOut : spec_out.Domain → ℕ) (clsP : Fin 4 → spec_out.Domain → Bool)
    {r₀ r_A : ℕ} (w maxTime exitPC : ℕ) (p : KiProg r_A)
    (j : Fin 8) (hr₀ : r₀ ≤ 256) (post₀ : List Bool → RAMSnapshot r₀ → Prop) {σ_ext β : Type}
    (Rel_final : Option (List Bool × KiCfg r_A) → β → Prop)
    (parentReserve : σ_ext → ℕ) (parentInv : σ_ext → KiCfg r_A → Prop)
    (localInv : KiCfg r_A → Prop) (postReserve : ℕ)
    (K_exit : (List Bool × RAMSnapshot r₀) → σ_ext → KiOutComp spec_out ansOut β) : Prop :=
  ∀ (out₀ : List Bool) (snap' : RAMSnapshot r₀) (st : σ_ext) (caps' : Fin 4 → ℕ) (c_ex : KiCfg r_A),
    RAMDataFits w snap'.data → post₀ out₀ snap' →
    GlobalStateInv w c_ex → parentInv st c_ex → localInv c_ex →
    (∀ cls : Fin 4, c_ex.data.regs (capReg cls) = caps' cls) →
    c_ex.data.regs (sBank j) = stageBank w j → c_ex.pc = exitPC →
    (c_ex.data.regs regALen = out₀.length ∧ Fits w out₀.length) →
    stageBank w j ≤ c_ex.data.regs regAPtr →
    c_ex.data.regs regAPtr + wordsFor w out₀.length ≤ stageBank w j + bankSz w →
    unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) out₀.length = out₀ →
    (∀ i : Fin r₀, c_ex.data.regs (fR (embStage j hr₀ i)) = snap'.data.regs i) →
    (∀ u < bankSz w, c_ex.data.mem (stageBank w j + u) = snap'.data.mem u) →
    c_ex.time + postReserve + parentReserve st ≤ maxTime →
    CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps'
      (KiSimOut spec_out ansOut w p maxTime c_ex) (K_exit (out₀, snap') st)

/-- Shared post-`relocCallDisp2_exec` invariant preservation (public for reuse by `KindCore`). -/
theorem kiStagePhase_disp_pres {r₀ r_A w slotWords : ℕ} {σ_ext : Type}
    (j : Fin 8) (hr₀ : r₀ ≤ 256) (outLen : Fin r₀)
    {parentInv : σ_ext → KiCfg r_A → Prop} (hParentPres : KiParentPres w slotWords (j.val + 1) parentInv)
    {localInv : KiCfg r_A → Prop} (hLocalPres : KiLocalPres w slotWords j localInv)
    {st : σ_ext} {caps : Fin 4 → ℕ} {c_d c_L' : KiCfg r_A}
    (hGD : GlobalStateInv w c_d) (hPD : parentInv st c_d) (hLD : localInv c_d)
    (hCapsD : ∀ cls : Fin 4, c_d.data.regs (capReg cls) = caps cls) (hBkD : c_d.data.regs (sBank j) = stageBank w j)
    (htcL' : c_L'.touched = c_d.touched) (hmemL' : c_L'.data.mem = c_d.data.mem)
    (hFrL' : ∀ rg : KiReg r_A, rg ≠ regTmp1 → rg ≠ fR (embStage j hr₀ outLen) →
      c_L'.data.regs rg = c_d.data.regs rg) :
    GlobalStateInv w c_L' ∧ parentInv st c_L' ∧ localInv c_L' ∧
      (∀ cls : Fin 4, c_L'.data.regs (capReg cls) = caps cls) ∧
      c_L'.data.regs (sBank j) = stageBank w j := by
  have hCapEq : ∀ cls : Fin 4, c_L'.data.regs (capReg cls) = c_d.data.regs (capReg cls) := fun cls =>
    hFrL' (capReg cls) (ki_capReg_ne_sys cls (by decide) (by pm_omega)) (capReg_ne_fR cls _)
  have hCtrlEq : ∀ r : Fin rChain, r.val < 128 → c_L'.data.regs (fR r) = c_d.data.regs (fR r) := fun r hr =>
    hFrL' (fR r) (sysReg_ne_fR 16 (by decide) _).symm
      (fun h => by have := congrArg Fin.val (fR_injective h); unfold embStage at this; dsimp at this; pm_omega)
  exact ⟨ki_mkGInv_frame (P := fun rg => rg ≠ regTmp1 ∧ rg ≠ fR (embStage j hr₀ outLen)) hGD (fun rg h => hFrL' rg h.1 h.2)
      ⟨sysReg_ne (by decide), sysReg_ne_fR 0 (by decide) _⟩ ⟨sysReg_ne (by decide), sysReg_ne_fR 1 (by decide) _⟩
      ⟨sysReg_ne (by decide), sysReg_ne_fR 2 (by decide) _⟩
      (fun cls => ⟨ki_capReg_ne_sys cls (by decide) (by pm_omega), capReg_ne_fR cls _⟩)
      (by rw [hmemL']; exact hGD.hMemFits) (by rw [htcL']; exact hGD.hTouched),
    hParentPres hPD (fun rg hS => hFrL' rg (ki_savedAbove_ne_sys hS (by decide) (by pm_omega))
      (isSavedAbove_ne_embStage hS.1 j (Nat.lt_succ_self _) hr₀ outLen)) (fun _ _ => by rw [hmemL']),
    hLocalPres hLD (fun rg hB => hFrL' rg (isSavedBelow_ne_sys hB (by decide)) (isSavedBelow_ne_embStage hB j le_rfl hr₀ outLen))
      (fun _ _ => by rw [hmemL']) (hCtrlEq _ (by dsimp; pm_omega)) (hCtrlEq _ (by dsimp; pm_omega))
      (hCtrlEq _ (by dsimp; pm_omega)) (hCtrlEq _ (by dsimp; pm_omega)),
    fun cls => (hCapEq cls).trans (hCapsD cls), (hCtrlEq _ (by dsimp; pm_omega)).trans hBkD⟩

/-- Shared `stageRawQRet_exec` return-bridge step (public for reuse by `KindCore`). -/
theorem kiStagePhase_ret_step {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {r_A w slotWords maxTime rawBridgePC phIdx : ℕ} {phaseDispPCs : List ℕ}
    {p : KiProg r_A} (j : Fin 8) (qBits ansBits bits : List Bool) {qUpPC faultPC : ℕ}
    (G_geom : BankGeom w slotWords) (hPhLt : phIdx < phaseDispPCs.length) (hFitPh : Fits w phIdx)
    (hProgRawBr : ProgAt p rawBridgePC (stageRawQBridgeAndRetCode w slotWords j rawBridgePC qUpPC phaseDispPCs faultPC))
    {σ_ext : Type} {parentInv : σ_ext → KiCfg r_A → Prop} (hParentPres : KiParentPres w slotWords (j.val + 1) parentInv)
    {localInv : KiCfg r_A → Prop} (hLocalPres : KiLocalPres w slotWords j localInv)
    {outR : ℕ} {mem₀ : ℕ → ℕ} {st' : σ_ext} {caps' : Fin 4 → ℕ} {cRet c_loc : KiCfg r_A}
    (hBitsEq : bits = true :: (qBits ++ ansBits)) (hpcRet : cRet.pc = rawBridgePC + 58)
    (hGRet : GlobalStateInv w cRet) (hPRet : parentInv st' cRet) (hLLoc : localInv c_loc)
    (hLocR : ∀ rg, IsSavedBelow j.val rg → cRet.data.regs rg = c_loc.data.regs rg)
    (hLocM : ∀ addr, IsSavedMemBelow w slotWords j.val addr → cRet.data.mem addr = c_loc.data.mem addr)
    (hLocCtrl : cRet.data.regs (sFuel1 j) = c_loc.data.regs (sFuel1 j) ∧
      cRet.data.regs (sFuel2 j) = c_loc.data.regs (sFuel2 j) ∧
      cRet.data.regs (sMode j) = c_loc.data.regs (sMode j) ∧ cRet.data.regs (sBit j) = c_loc.data.regs (sBit j))
    (hCapsRet : ∀ cls : Fin 4, cRet.data.regs (capReg cls) = caps' cls)
    (hBkRet : cRet.data.regs (sBank j) = stageBank w j) (hPhRet : cRet.data.regs (sSavePh j) = phIdx)
    (hRawSaveRet : unpackWords w cRet.data.mem (sRawQSlot w slotWords j) qBits.length = qBits)
    (hSLRet : cRet.data.regs (sSaveQLen j) = qBits.length)
    (hSORet : cRet.data.regs (sSaveOut j) = if outR < bankSz w then outR + stageBank w j else stageBank w j)
    (hALRet : cRet.data.regs regALen = ansBits.length)
    (hUnpRet : unpackWords w cRet.data.mem (cRet.data.regs regAPtr) ansBits.length = ansBits)
    (hAnsLoc : cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 12 * bankSz w ∨
      (slotBase w slotWords (4 + 3 * (j.val + 1)) ≤ cRet.data.regs regAPtr ∧
        cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 15 * bankSz w))
    (hBankMemRet : ∀ u < bankSz w, cRet.data.mem (stageBank w j + u) = mem₀ u)
    (hIcoAns : ∀ x ∈ Finset.Ico outR (outR + (packBits w bits).length), x < bankSz w)
    (hSlotQ : wordsFor w qBits.length ≤ slotWords) (hFitTot : Fits w (qBits.length + ansBits.length + 1))
    (hBufTot : wordsFor w (qBits.length + ansBits.length) ≤ bankSz w)
    (hTimeRet : cRet.time + (2 * qBits.length + 22 * ansBits.length + 21 * w + 2 * phIdx + 40) ≤ maxTime) :
    ∃ c_d : KiCfg r_A,
      ramExec (spec := spec_out) w p maxTime cRet = ramExec (spec := spec_out) w p maxTime c_d ∧
      GlobalStateInv w c_d ∧ c_d.pc = phaseDispPCs[phIdx]'hPhLt ∧
      c_d.data.regs regOutLen = bits.length ∧ c_d.data.regs regRetIdx = cRet.data.regs (sSaveRet j) ∧
      (∀ u < bankSz w, c_d.data.mem (stageBank w j + u) = (writeWords mem₀ outR (packBits w bits)) u) ∧
      parentInv st' c_d ∧ localInv c_d ∧
      (∀ cls : Fin 4, c_d.data.regs (capReg cls) = caps' cls) ∧
      c_d.data.regs (sBank j) = stageBank w j ∧
      c_d.time ≤ cRet.time + (2 * qBits.length + 22 * ansBits.length + 21 * w + 2 * phIdx + 40) ∧
      (∀ rg : KiReg r_A, rg ∉ kiRetRegs → c_d.data.regs rg = cRet.data.regs rg) := by
  have hw1 : 1 ≤ w := by have := G_geom.hw_lo; pm_omega
  have hBankEnd12 := stageBank_end_le_12 w j
  have hOutBankRet : cRet.data.regs (sSaveOut j) + (packBits w (true :: (qBits ++ ansBits))).length ≤ stageBank w j + bankSz w := by
    rw [hSORet, ← hBitsEq]; exact bankOut_end_le_of_ico hIcoAns
  obtain ⟨c_d, hExRet, hGD, hpcD, hOLD, hRID, hMemWD, _, htD, hFrD⟩ :=
    stageRawQRet_exec (spec := spec_out) (maxTime := maxTime) j qBits ansBits G_geom
      hPhLt hFitPh hProgRawBr cRet hpcRet hGRet hPhRet hRawSaveRet hSLRet hALRet hUnpRet
      hAnsLoc (le_trans hOutBankRet hBankEnd12) hSlotQ hFitTot hBufTot hTimeRet
  have hBankEq := writeWords_bank_eq (bankBase := stageBank w j) (bankSize := bankSz w)
    (outR := outR) (mem_R := mem₀) (mem_L := cRet.data.mem) (ws := packBits w bits) hBankMemRet hIcoAns
  dsimp only at hBankEq; rw [← hSORet] at hBankEq
  refine ⟨c_d, hExRet, hGD, hpcD, by rw [hOLD, ← hBitsEq], hRID,
    fun u hu => by rw [hMemWD (stageBank w j + u) (Or.inl (by unfold hubBuf1Addr; pm_omega)), ← hBitsEq]; exact hBankEq.1 u hu,
    hParentPres hPRet (fun rg hS => hFrD rg (ki_savedAbove_not_mem_retRegs hS)) fun addr hM => by
      rw [hMemWD addr (by have := isSavedMemAbove_not_hub G_geom hM; unfold hubBuf1Addr hubBuf2Addr at this; unfold hubBuf1Addr; pm_omega), ← hBitsEq]
      exact hBankEq.2 addr (isSavedMemAbove_not_stageBank j hM),
    hLocalPres hLLoc (fun rg hB => (hFrD rg (ki_savedBelow_not_mem_retRegs hB)).trans (hLocR rg hB))
      (fun addr hM => by
        rw [hMemWD addr (by have := isSavedMemBelow_not_hub (by pm_omega) hM; unfold hubBuf1Addr hubBuf2Addr at this; unfold hubBuf1Addr; pm_omega),
          ← hBitsEq, hBankEq.2 addr (isSavedMemBelow_not_stageBank j le_rfl hM)]; exact hLocM addr hM)
      ((hFrD (sFuel1 j) (ki_fR_not_mem_retRegs _)).trans hLocCtrl.1)
      ((hFrD (sFuel2 j) (ki_fR_not_mem_retRegs _)).trans hLocCtrl.2.1)
      ((hFrD (sMode j) (ki_fR_not_mem_retRegs _)).trans hLocCtrl.2.2.1)
      ((hFrD (sBit j) (ki_fR_not_mem_retRegs _)).trans hLocCtrl.2.2.2),
    fun cls => (hFrD (capReg cls) (ki_capReg_not_mem_retRegs cls)).trans (hCapsRet cls),
    (hFrD (sBank j) (ki_fR_not_mem_retRegs _)).trans hBkRet, htD, hFrD⟩

section KiStageSharedSteps

theorem kiStage_stepInv {r₀ r_A w slotWords : ℕ} {σ_ext : Type}
    (j : Fin 8) (hr₀ : r₀ ≤ 256)
    {parentInv : σ_ext → KiCfg r_A → Prop} (hParentPres : KiParentPres w slotWords (j.val + 1) parentInv)
    {localInv : KiCfg r_A → Prop} (hLocalPres : KiLocalPres w slotWords j localInv)
    {c₀' : RAMCfg r₀} {st : σ_ext} {caps : Fin 4 → ℕ} {c₁ c₂ : KiCfg r_A}
    (hF' : RAMDataFits w c₀'.data) (hG1 : GlobalStateInv w c₁)
    (hP1 : parentInv st c₁) (hL1 : localInv c₁)
    (hCaps1 : ∀ cls : Fin 4, c₁.data.regs (capReg cls) = caps cls)
    (hBk1 : c₁.data.regs (sBank j) = stageBank w j)
    (hTc2 : ∀ a ∈ c₂.touched, a < 15 * bankSz w)
    (hFrR : ∀ rg, rg ≠ regTmp1 → (∀ i, rg ≠ fR (embStage j hr₀ i)) → c₂.data.regs rg = c₁.data.regs rg)
    (hMemO : ∀ addr, (addr < stageBank w j ∨ stageBank w j + bankSz w ≤ addr) → c₂.data.mem addr = c₁.data.mem addr)
    (hMem' : ∀ u < bankSz w, c₂.data.mem (stageBank w j + u) = c₀'.data.mem u) :
    GlobalStateInv w c₂ ∧ parentInv st c₂ ∧ localInv c₂ ∧
      (∀ cls : Fin 4, c₂.data.regs (capReg cls) = caps cls) ∧
      c₂.data.regs (sBank j) = stageBank w j := by
  have hCtrl : ∀ r : Fin rChain, r.val < 128 → c₂.data.regs (fR r) = c₁.data.regs (fR r) :=
    fun r hr => hFrR (fR r) (sysReg_ne_fR 16 (by decide) _).symm fun idx h => by
      have := congrArg Fin.val (fR_injective h); unfold embStage at this; dsimp at this; pm_omega
  have hCap : ∀ cls : Fin 4, c₂.data.regs (capReg cls) = c₁.data.regs (capReg cls) := fun cls =>
    hFrR (capReg cls) (ki_capReg_ne_sys cls (by decide) (by pm_omega)) fun _ => capReg_ne_fR cls _
  refine ⟨kiStagePhase_mkGInv hF' hMem'
      ((hFrR regZero (sysReg_ne (by decide)) fun _ => sysReg_ne_fR 0 (by decide) _).trans hG1.hZero)
      ((hFrR regOne (sysReg_ne (by decide)) fun _ => sysReg_ne_fR 1 (by decide) _).trans hG1.hOne)
      ((hFrR regW (sysReg_ne (by decide)) fun _ => sysReg_ne_fR 2 (by decide) _).trans hG1.hW)
      (fun addr hOut => by rw [hMemO addr hOut]; exact hG1.hMemFits addr) hTc2
      (fun cls => by rw [hCap cls]; exact hG1.hCapsFit cls),
    hParentPres hP1
      (fun rg hS => hFrR rg (ki_savedAbove_ne_sys hS (by decide) (by pm_omega))
        (fun idx => isSavedAbove_ne_embStage hS.1 j (Nat.lt_succ_self _) hr₀ idx))
      (fun addr hM => hMemO addr (isSavedMemAbove_not_stageBank j hM)),
    hLocalPres hL1
      (fun rg hB => hFrR rg (isSavedBelow_ne_sys hB (by decide))
        (fun idx => isSavedBelow_ne_embStage hB j le_rfl hr₀ idx))
      (fun addr hM => hMemO addr (isSavedMemBelow_not_stageBank j le_rfl hM))
      (hCtrl _ (by dsimp; pm_omega)) (hCtrl _ (by dsimp; pm_omega))
      (hCtrl _ (by dsimp; pm_omega)) (hCtrl _ (by dsimp; pm_omega)),
    fun cls => (hCap cls).trans (hCaps1 cls), (hCtrl _ (by dsimp; pm_omega)).trans hBk1⟩

theorem kiStage_haltInv {r_A w slotWords : ℕ} {σ_ext : Type} (j : Fin 8)
    {parentInv : σ_ext → KiCfg r_A → Prop} (hParentPres : KiParentPres w slotWords (j.val + 1) parentInv)
    {localInv : KiCfg r_A → Prop} (hLocalPres : KiLocalPres w slotWords j localInv)
    {st : σ_ext} {caps : Fin 4 → ℕ} {c_L c_ex : KiCfg r_A}
    (hGPre : GlobalStateInv w c_L) (hPPre : parentInv st c_L) (hLPre : localInv c_L)
    (hCapsPre : ∀ cls : Fin 4, c_L.data.regs (capReg cls) = caps cls)
    (hBkPre : c_L.data.regs (sBank j) = stageBank w j)
    (htcEx : c_ex.touched = c_L.touched) (hmemEx : c_ex.data.mem = c_L.data.mem)
    (hFrEx : ∀ rg, rg ∉ ([regAPtr, regALen] : List _) → c_ex.data.regs rg = c_L.data.regs rg) :
    GlobalStateInv w c_ex ∧ parentInv st c_ex ∧ localInv c_ex ∧
      (∀ cls : Fin 4, c_ex.data.regs (capReg cls) = caps cls) ∧
      c_ex.data.regs (sBank j) = stageBank w j :=
  ⟨ki_mkGInv_not_mem hGPre hFrEx hmemEx htcEx (by ki_sys_all),
   hParentPres hPPre (fun rg hS => hFrEx rg (ki_not_mem_sysWork_abv hS (by ki_sys_all))) (fun _ _ => by rw [hmemEx]),
   hLocalPres hLPre (fun rg hB => hFrEx rg (ki_not_mem_sys_bel hB (by ki_sys_all))) (fun _ _ => by rw [hmemEx])
     (hFrEx (sFuel1 j) (ki_not_mem_sys_fR _ (by ki_sys_all)))
     (hFrEx (sFuel2 j) (ki_not_mem_sys_fR _ (by ki_sys_all)))
     (hFrEx (sMode j) (ki_not_mem_sys_fR _ (by ki_sys_all)))
     (hFrEx (sBit j) (ki_not_mem_sys_fR _ (by ki_sys_all))),
   fun cls => (hFrEx (capReg cls) (ki_not_mem_sysWork_cap cls (by ki_sys_all))).trans (hCapsPre cls),
   (hFrEx (sBank j) (ki_not_mem_sys_fR _ (by ki_sys_all))).trans hBkPre⟩

/-- Shared Stage-1/Stage-2 `MPrimGA` mid-query step: runs `stagePhaseRouterCode_exec` (false branch)
followed by `PE.exec_midMPrim` and re-establishes all stage invariants plus an open frame lemma. -/
theorem kiStage_midMPrim_step {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιG ιOut : Type} {G_out : OracleSpec ιG} {spec_out : OracleSpec ιOut}
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (PE : KiPrimEnv ℓ Pt spec_out ansOut mode clsP)
    {r₀ r_A w slotWords maxTime abortPC dPC faultPC unitPC routerPC midNextPC : ℕ}
    {subNumCallers phIdx T₀ : ℕ} {phaseDispPCs subRets extraRets : List ℕ}
    {p : KiProg r_A} (j : Fin 8) (hr₀ : r₀ ≤ 256) (p₀ : RAMProgram r₀)
    (G_geom : BankGeom w slotWords) (hMode : ModeSpec mode spec_out w clsP)
    (hSubRetsLen : subRets.length = subNumCallers)
    (hPhLt : phIdx < phaseDispPCs.length)
    (hPhDisp : phaseDispPCs[phIdx]'hPhLt = relocCallDispPC2 unitPC p₀)
    (H : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
      ((subRets ++ phaseDispPCs) ++ extraRets) faultPC p)
    (hCallerFit : Fits w ((subNumCallers + phaseDispPCs.length) + extraRets.length))
    (hT₀Bank : T₀ ≤ bankSz w) (hwT₀ : w * T₀ < 2 ^ w)
    (hProgRouter : ProgAt p routerPC
      (stagePhaseRouterCode j phIdx (subNumCallers + phIdx)
        (PE.midPrimHubPC (dPC + queryDispatchLen mode)) midNextPC))
    {σ_ext : Type} {parentInv : σ_ext → KiCfg r_A → Prop} (hParentPres : KiParentPres w slotWords (j.val + 1) parentInv)
    {localInv : KiCfg r_A → Prop} (hLocalPres : KiLocalPres w slotWords j localInv)
    {c₀ : RAMCfg r₀} {len outR : Fin r₀} {mpq : (MPrimGA ℓ Pt).Domain} {rem tl_mp : List Bool}
    {st : σ_ext} {caps : Fin 4 → ℕ} {c_L c_q : KiCfg r_A}
    (hGPre : GlobalStateInv w c_L) (hPPre : parentInv st c_L) (hLPre : localInv c_L)
    (hCapsPre : ∀ cls : Fin 4, c_L.data.regs (capReg cls) = caps cls)
    (hBkPre : c_L.data.regs (sBank j) = stageBank w j)
    (hCapPos : 0 < caps (mprimCls mpq))
    (hpcQ : c_q.pc = routerPC) (hALQ : c_q.data.regs regALen = c₀.data.regs len)
    (hAPHiQ : c_q.data.regs regAPtr + wordsFor w (c_q.data.regs regALen) ≤ stageBank w j + bankSz w)
    (hAOQ : c_q.data.regs regAOut =
      if c₀.data.regs outR < bankSz w then c₀.data.regs outR + stageBank w j else stageBank w j)
    (hDecQ : BitCodec.decode (α := (MPrimGA ℓ Pt + G_out).Domain)
      (unpackWords w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen)) = some (.inl mpq, rem))
    (hBsFalse : unpackWords w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) = false :: tl_mp)
    (hRegsQ : ∀ idx : Fin r₀, c_q.data.regs (fR (embStage j hr₀ idx)) = c₀.data.regs idx)
    (hMemBankQ : ∀ u < bankSz w, c_q.data.mem (stageBank w j + u) = c₀.data.mem u)
    (htcQ : c_q.touched = c_L.touched) (hmemQ : c_q.data.mem = c_L.data.mem)
    (hFrQ : ∀ rg, rg ∉ kiQRegs → c_q.data.regs rg = c_L.data.regs rg)
    (hPreT : c₀.time + 1 + wordsFor w (c₀.data.regs len) ≤ T₀)
    (hTimeRouter : c_q.time + 15 ≤ maxTime)
    (hTimePrePrim : c_q.time + 15 + 85 + 34 * wordsFor w (c₀.data.regs len) ≤ maxTime)
    (hAnsFit : ∀ a : (MPrimGA ℓ Pt).Range mpq, ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) mpq a →
      let bits := BitCodec.encode (⟨.inl mpq, a⟩ : Σ q', (MPrimGA ℓ Pt + G_out).Range q')
      c₀.time + 1 + wordsFor w (c₀.data.regs len) + (packBits w bits).length ≤ T₀ ∧
      (∀ x ∈ Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + (packBits w bits).length), x < bankSz w) ∧
      c_q.time + 15 + 150 + 2 * (subNumCallers + phIdx + 1) +
        34 * wordsFor w (c₀.data.regs len) + 34 * (packBits w bits).length ≤ maxTime) :
    ∃ nextC : { a : (MPrimGA ℓ Pt).Range mpq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) mpq a } → KiCfg r_A,
      KiSimOut spec_out ansOut w p maxTime c_q =
        (PE.simMPrim mpq >>= fun ans => KiSimOut spec_out ansOut w p maxTime (nextC ans)) ∧
      ∀ ans₁,
        let bits := BitCodec.encode (⟨.inl mpq, ans₁.1⟩ : Σ q', (MPrimGA ℓ Pt + G_out).Range q')
        GlobalStateInv w (nextC ans₁) ∧ (nextC ans₁).pc = relocCallDispPC2 unitPC p₀ ∧
        (nextC ans₁).data.regs regOutLen = bits.length ∧
        (nextC ans₁).data.regs regRetIdx = c_q.data.regs regRetIdx ∧
        parentInv st (nextC ans₁) ∧ localInv (nextC ans₁) ∧
        (∀ cls : Fin 4, (nextC ans₁).data.regs (capReg cls) =
          Function.update caps (mprimCls mpq) (caps (mprimCls mpq) - 1) cls) ∧
        (nextC ans₁).data.regs (sBank j) = stageBank w j ∧
        (∀ idx : Fin r₀, (nextC ans₁).data.regs (fR (embStage j hr₀ idx)) = c₀.data.regs idx) ∧
        (∀ u < bankSz w, (nextC ans₁).data.mem (stageBank w j + u) =
          writeWords c₀.data.mem (c₀.data.regs outR) (packBits w bits) u) ∧
        (nextC ans₁).time ≤ c_q.time + 165 + 2 * (subNumCallers + phIdx + 1) +
          34 * wordsFor w (c₀.data.regs len) + 34 * (packBits w bits).length ∧
        (∀ rg : KiReg r_A, IsHubSavedReg hrChain (mprimCls mpq) rg →
          rg ≠ sSavePh j → rg ≠ regHubCaller hrChain → rg ≠ regTmp1 → rg ∉ kiQRegs →
          (nextC ans₁).data.regs rg = c_L.data.regs rg) := by
  have hw2 : 2 ≤ w := by have := G_geom.hw_lo; pm_omega
  have hw0 : 0 < w := by pm_omega
  have hPow := G_geom.pow_eq; have hBankEnd12 := stageBank_end_le_12 w j
  have hCallerLt : subNumCallers + phIdx < ((subRets ++ phaseDispPCs) ++ extraRets).length := by
    simp only [List.length_append, hSubRetsLen]; pm_omega
  have hCallerTgt : ((subRets ++ phaseDispPCs) ++ extraRets)[subNumCallers + phIdx]'hCallerLt =
      relocCallDispPC2 unitPC p₀ := by
    rw [List.getElem_append_left (by simp [hSubRetsLen]; pm_omega),
      List.getElem_append_right (by rw [hSubRetsLen]; pm_omega)]
    simpa [hSubRetsLen, Nat.add_sub_cancel_left] using hPhDisp
  have hFitCaller : Fits w (subNumCallers + phIdx) := by unfold Fits at hCallerFit ⊢; pm_omega
  have hFitPh : Fits w phIdx := by unfold Fits at hFitCaller ⊢; pm_omega
  have hGQ := ki_mkGInv_not_mem hGPre hFrQ hmemQ htcQ (by ki_sys_all)
  have hWFPosP : 1 ≤ wordsFor w (c_q.data.regs regALen) := by
    have hLenPos : 1 ≤ c_q.data.regs regALen := by
      have := congrArg List.length hBsFalse; rw [unpackWords_length hw0] at this; simp at this; pm_omega
    unfold wordsFor; simp only [show ¬w = 0 by pm_omega, ↓reduceIte]; exact Nat.div_pos (by pm_omega) hw0
  obtain ⟨c_rt, hExRt, hGRt, hpcRt, _, hHCRt, hFrRt, hmemRt, _, htRt⟩ :=
    stagePhaseRouterCode_exec (spec := spec_out) (maxTime := maxTime) j G_geom hFitPh hFitCaller
      hProgRouter c_q hpcQ hGQ (by pm_omega) hBsFalse (by pm_omega)
  simp only [Bool.false_eq_true, ↓reduceIte] at hpcRt
  have hAPRt := hFrRt regAPtr (sysReg_ne_fR 10 (by decide) _) (sysReg_ne_fR 10 (by decide) _) (sysReg_ne (by decide))
  have hALRt := hFrRt regALen (sysReg_ne_fR 11 (by decide) _) (sysReg_ne_fR 11 (by decide) _) (sysReg_ne (by decide))
  have hAORt := hFrRt regAOut (sysReg_ne_fR 12 (by decide) _) (sysReg_ne_fR 12 (by decide) _) (sysReg_ne (by decide))
  have hRIRt := hFrRt regRetIdx (sysReg_ne_fR 13 (by decide) _) (sysReg_ne_fR 13 (by decide) _) (sysReg_ne (by decide))
  have hCapsRt : ∀ cls : Fin 4, c_rt.data.regs (capReg cls) = caps cls := fun cls =>
    (hFrRt (capReg cls) (capReg_ne_fR cls _) (capReg_ne_fR cls _) (ki_capReg_ne_sys cls (by decide) (by pm_omega))).trans
      ((hFrQ (capReg cls) (ki_capReg_not_mem_qRegs cls)).trans (hCapsPre cls))
  obtain ⟨hFitLen1, hWLen1⟩ := fits_succ_and_wordsFor_succ_of_wordsFor_lt (m := c₀.data.regs len)
    hw2 hT₀Bank hwT₀ (by pm_omega)
  obtain ⟨nextC, hSimP, hPropsP⟩ := PE.exec_midMPrim (G := G_out) G_geom hMode hCallerLt H mpq c_rt
    hGRt hpcRt hHCRt (by rw [hCapsRt]; exact hCapPos) (by rw [hAPRt, hALRt]; pm_omega)
    (by rw [hALRt, hALQ]; exact hFitLen1) (by rw [hALRt, hALQ]; exact hWLen1)
    (by rw [hmemRt, hAPRt, hALRt]; exact hDecQ)
    (fun a ha => by
      obtain ⟨hTAns, hIcoAns, hTmAns⟩ := hAnsFit a ha
      let callerAns := BitCodec.encode (⟨.inl mpq, a⟩ : Σ q', (MPrimGA ℓ Pt + G_out).Range q')
      obtain ⟨hFA1, hWA1⟩ := fits_succ_and_wordsFor_succ_of_wordsFor_lt (m := callerAns.length) hw2 hT₀Bank hwT₀
        (by rw [← packBits_length hw0 callerAns]; dsimp only [callerAns]; pm_omega)
      refine ⟨hFA1, hWA1, le_trans (by rw [hAORt, hAOQ]; exact bankOut_end_le_of_ico hIcoAns) hBankEnd12, ?_⟩
      rw [hALRt, hALQ]; pm_omega)
    (by rw [hALRt, hALQ]; pm_omega)
  refine ⟨nextC, (congrArg (simulateQ (restrictAnsAt (spec := spec_out) ansOut)) hExRt).trans hSimP, fun ans₁ => ?_⟩
  obtain ⟨hGNext, hpcNext, hOLNext, _, hCapNext, hSavedNext, hInNext, hOutNext, _, htNext⟩ := hPropsP ans₁
  obtain ⟨_, hIcoAns, _⟩ := hAnsFit ans₁.1 ans₁.2
  let bits := BitCodec.encode (⟨.inl mpq, ans₁.1⟩ : Σ q', (MPrimGA ℓ Pt + G_out).Range q')
  let ws := packBits w bits
  have hOutBankAns : c_rt.data.regs regAOut + ws.length ≤ stageBank w j + bankSz w := by
    rw [hAORt, hAOQ]; exact bankOut_end_le_of_ico hIcoAns
  have hNextMemW : ∀ addr, (addr < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ addr) →
      (nextC ans₁).data.mem addr = (writeWords c_rt.data.mem (c_rt.data.regs regAOut) ws) addr := fun addr hNH => by
    by_cases hInW : c_rt.data.regs regAOut ≤ addr ∧ addr < c_rt.data.regs regAOut + ws.length
    · have hlt : addr - c_rt.data.regs regAOut < ws.length := by pm_omega
      rw [show addr = c_rt.data.regs regAOut + (addr - c_rt.data.regs regAOut) by pm_omega,
        hInNext _ hlt, writeWords_in _ _ _ _ hlt]
    · exact (hOutNext addr hNH (by dsimp only [ws, bits] at hInW ⊢; pm_omega)).trans
        (writeWords_out _ _ _ _ (by pm_omega)).symm
  have hBankEq := writeWords_bank_eq (bankBase := stageBank w j) (bankSize := bankSz w)
    (outR := c₀.data.regs outR) (mem_R := c₀.data.mem) (mem_L := c_rt.data.mem) (ws := ws)
    (fun u hu => by rw [hmemRt]; exact hMemBankQ u hu) hIcoAns
  dsimp only at hBankEq
  rw [show (if c₀.data.regs outR < bankSz w then c₀.data.regs outR + stageBank w j else stageBank w j) =
    c_rt.data.regs regAOut by rw [hAORt, hAOQ]] at hBankEq
  have hExtra : ∀ rg : KiReg r_A, IsHubSavedReg hrChain (mprimCls mpq) rg → rg ≠ sSavePh j →
      rg ≠ regHubCaller hrChain → rg ≠ regTmp1 → rg ∉ kiQRegs → (nextC ans₁).data.regs rg = c_L.data.regs rg :=
    fun rg h1 h2 h3 h4 h5 => (hSavedNext rg h1).trans ((hFrRt rg h2 h3 h4).trans (hFrQ rg h5))
  have hCtrlNext : ∀ r : Fin rChain, 16 ≤ r.val → r.val < 128 → r.val ≠ 16 + 12 * j.val + 5 →
      (nextC ans₁).data.regs (fR r) = c_L.data.regs (fR r) := fun r hr1 hr2 hne =>
    hExtra (fR r) (isHubSavedReg_fR hrChain (mprimCls mpq) r (by pm_omega) (by pm_omega))
      (reg_ne_of_val (by rw [fR_val, sSavePh_val]; pm_omega))
      (reg_ne_of_val (by rw [fR_val, ki_regHubCaller_val]; pm_omega))
      (sysReg_ne_fR 16 (by decide) _).symm (ki_fR_not_mem_qRegs r)
  refine ⟨hGNext, hpcNext.trans hCallerTgt, hOLNext,
    (hSavedNext regRetIdx (isHubSavedReg_regRetIdx hrChain (mprimCls mpq))).trans hRIRt,
    hParentPres hPPre
      (fun rg hS => hExtra rg (isHubSavedReg_of_kiSavedAbove hS mpq) (ki_savedAbove_ne_sSavePh hS)
        (ki_savedAbove_ne_hubCaller hS) (ki_savedAbove_ne_sys hS (by decide) (by pm_omega))
        (ki_savedAbove_not_mem_qRegs hS))
      (fun addr hM => by
        have := isSavedMemAbove_not_stageBank j hM
        have hAO_ge : stageBank w j ≤ c_rt.data.regs regAOut := by rw [hAORt, hAOQ]; split_ifs <;> pm_omega
        rw [hNextMemW addr (isSavedMemAbove_not_hub G_geom hM), writeWords_out _ _ _ _ (by pm_omega), hmemRt, hmemQ]),
    hLocalPres hLPre
      (fun rg hB => hExtra rg (isHubSavedReg_of_isSavedBelow (mprimCls mpq) hB) (ki_savedBelow_ne_sSavePh hB)
        (ki_savedBelow_ne_hubCaller hB) (isSavedBelow_ne_sys hB (by decide)) (ki_savedBelow_not_mem_qRegs hB))
      (fun addr hM => by
        have hOutB := isSavedMemBelow_not_stageBank j le_rfl hM
        have hAO_ge : stageBank w j ≤ c_rt.data.regs regAOut := by rw [hAORt, hAOQ]; split_ifs <;> pm_omega
        rw [hNextMemW addr (isSavedMemBelow_not_hub (by pm_omega) hM), writeWords_out _ _ _ _ (by pm_omega), hmemRt, hmemQ])
      (hCtrlNext _ (by dsimp; pm_omega) (by dsimp; pm_omega) (by dsimp; pm_omega))
      (hCtrlNext _ (by dsimp; pm_omega) (by dsimp; pm_omega) (by dsimp; pm_omega))
      (hCtrlNext _ (by dsimp; pm_omega) (by dsimp; pm_omega) (by dsimp; pm_omega))
      (hCtrlNext _ (by dsimp; pm_omega) (by dsimp; pm_omega) (by dsimp; pm_omega)),
    fun cls => by
      by_cases hEq : cls = mprimCls mpq
      · subst hEq; rw [Function.update_self, hCapNext, hCapsRt]
      · rw [Function.update_of_ne hEq, hSavedNext (capReg cls) (isHubSavedReg_otherCap hrChain hEq), hCapsRt],
    (hCtrlNext _ (by dsimp [sBank]; pm_omega) (by dsimp [sBank]; pm_omega) (by dsimp [sBank]; pm_omega)).trans hBkPre,
    fun idx =>
      (hSavedNext _ (isHubSavedReg_fR hrChain (mprimCls mpq) _ (by dsimp [embStage]; pm_omega)
        (by dsimp [embStage]; pm_omega))).trans
        ((hFrRt _ (reg_ne_of_val (by simp [embStage_fR_val, sSavePh_val]; pm_omega))
          (reg_ne_of_val (by simp [embStage_fR_val, ki_regHubCaller_val]))
          (sysReg_ne_fR 16 (by decide) _).symm).trans (hRegsQ idx)),
    fun u hu => (hNextMemW (stageBank w j + u) (Or.inl (by unfold hubBuf1Addr; pm_omega))).trans (hBankEq.1 u hu),
    by rw [hALRt, hALQ] at htNext; pm_omega, hExtra⟩

/-- Shared Stage-1/Stage-2 `stageRawQBridge_exec` step from any `c_gd` at `rawBridgePC`. -/
theorem kiStage_rawBridge_step {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {r₀ r_A w slotWords maxTime rawBridgePC qUpPC faultPC phIdx : ℕ} {phaseDispPCs : List ℕ}
    {p : KiProg r_A} (j : Fin 8) (hr₀ : r₀ ≤ 256) (qBits : List Bool)
    (G_geom : BankGeom w slotWords)
    (hProgRawBr : ProgAt p rawBridgePC
      (stageRawQBridgeAndRetCode w slotWords j rawBridgePC qUpPC phaseDispPCs faultPC))
    {σ_ext : Type} {parentInv : σ_ext → KiCfg r_A → Prop} (hParentPres : KiParentPres w slotWords (j.val + 1) parentInv)
    {localInv : KiCfg r_A → Prop} (hLocalPres : KiLocalPres w slotWords j localInv)
    {c₀ : RAMCfg r₀} {st : σ_ext} {caps : Fin 4 → ℕ} {c_gd : KiCfg r_A}
    (hpcGd : c_gd.pc = rawBridgePC) (hGGd : GlobalStateInv w c_gd)
    (hPGd : parentInv st c_gd) (hLGd : localInv c_gd)
    (hCapsGd : ∀ cls : Fin 4, c_gd.data.regs (capReg cls) = caps cls)
    (hBkGd : c_gd.data.regs (sBank j) = stageBank w j) (hPhGd : c_gd.data.regs (sSavePh j) = phIdx)
    (hALGd : c_gd.data.regs regALen = qBits.length + 1)
    (hUnpGd : unpackWords w c_gd.data.mem (c_gd.data.regs regAPtr) (qBits.length + 1) = true :: qBits)
    (hAPEnd : c_gd.data.regs regAPtr + wordsFor w (qBits.length + 1) ≤ 12 * bankSz w)
    (hEmbGd : ∀ idx : Fin r₀, c_gd.data.regs (fR (embStage j hr₀ idx)) = c₀.data.regs idx)
    (hBankMemGd : ∀ u < bankSz w, c_gd.data.mem (stageBank w j + u) = c₀.data.mem u)
    (hFitLen1 : Fits w (qBits.length + 1)) (hSlotQ : wordsFor w qBits.length ≤ slotWords)
    (hTime : c_gd.time + (2 * qBits.length + 21 * w + 40) ≤ maxTime) :
    ∃ c_up : KiCfg r_A,
      ramExec (spec := spec_out) w p maxTime c_gd = ramExec (spec := spec_out) w p maxTime c_up ∧
      GlobalStateInv w c_up ∧ c_up.pc = qUpPC ∧
      c_up.data.regs (sSaveOut j) = c_gd.data.regs regAOut ∧
      c_up.data.regs (sSaveRet j) = c_gd.data.regs regRetIdx ∧
      c_up.data.regs (sSaveQLen j) = qBits.length ∧
      c_up.data.regs regOutPtr = upGQSlot w slotWords (j.val + 1) ∧
      c_up.data.regs regOutLen = qBits.length ∧
      unpackWords w c_up.data.mem (sRawQSlot w slotWords j) qBits.length = qBits ∧
      unpackWords w c_up.data.mem (upGQSlot w slotWords (j.val + 1)) qBits.length = qBits ∧
      parentInv st c_up ∧ localInv c_up ∧
      (∀ cls : Fin 4, c_up.data.regs (capReg cls) = caps cls) ∧
      c_up.data.regs (sBank j) = stageBank w j ∧ c_up.data.regs (sSavePh j) = phIdx ∧
      (∀ idx : Fin r₀, c_up.data.regs (fR (embStage j hr₀ idx)) = c₀.data.regs idx) ∧
      (∀ u < bankSz w, c_up.data.mem (stageBank w j + u) = c₀.data.mem u) ∧
      c_up.time ≤ c_gd.time + (2 * qBits.length + 21 * w + 40) ∧
      (∀ rg : KiReg r_A, rg ∉ kiUpRegs j → c_up.data.regs rg = c_gd.data.regs rg) := by
  have hj8 := j.isLt; have hSF := G_geom.hSlot_fit; have hBankEnd12 := stageBank_end_le_12 w j
  obtain ⟨c_up, hExBr, hGUp, hpcUp, hSOUp, hSRUp, hSLUp, hOPUp, hOLUp, hRawUnpUp, hUpUnpUp,
    hMemOUp, _, htUp, hFrUp⟩ :=
    stageRawQBridge_exec (spec := spec_out) (maxTime := maxTime) j qBits G_geom hProgRawBr
      c_gd hpcGd hGGd hALGd (by rw [hALGd]; exact hUnpGd) (by rw [hALGd]; exact hAPEnd) hFitLen1 hSlotQ hTime
  have hCtrlUp : ∀ r : Fin rChain, r.val < 128 → r.val ≠ 16 + 12 * j.val + 3 →
      r.val ≠ 16 + 12 * j.val + 4 → r.val ≠ 16 + 12 * j.val + 6 →
      c_up.data.regs (fR r) = c_gd.data.regs (fR r) := fun r _ h3 h4 h6 =>
    hFrUp (fR r) (ki_fR_not_mem_upRegs j r
      (reg_ne_of_val (by simp [fR_val, sSaveOut_val]; pm_omega))
      (reg_ne_of_val (by simp [fR_val, sSaveRet_val]; pm_omega))
      (reg_ne_of_val (by simp [fR_val, sSaveQLen_val]; pm_omega)))
  refine ⟨c_up, hExBr, hGUp, hpcUp, hSOUp, hSRUp, hSLUp, hOPUp, hOLUp, hRawUnpUp, hUpUnpUp,
    hParentPres hPGd (fun rg hS => hFrUp rg (ki_savedAbove_not_mem_upRegs hS)) (fun addr hM => by
      have hRawB : sRawQSlot w slotWords j + slotWords ≤ slotBase w slotWords (4 + 3 * (j.val + 1)) := by
        unfold sRawQSlot slotBase
        have := Nat.mul_le_mul_right slotWords (show 4 + 3 * j.val + 1 ≤ 4 + 3 * (j.val + 1) by pm_omega)
        rw [Nat.add_mul, Nat.one_mul] at this; pm_omega
      have hUpB : upGQSlot w slotWords (j.val + 1) + slotWords ≤ slotBase w slotWords (4 + 3 * (j.val + 1)) := by
        unfold upGQSlot slotBase
        have := Nat.mul_le_mul_right slotWords (show 3 + 3 * (j.val + 1) + 1 ≤ 4 + 3 * (j.val + 1) by pm_omega)
        rw [Nat.add_mul, Nat.one_mul] at this; pm_omega
      have hCR : slotBase w slotWords 2 ≤ sRawQSlot w slotWords j := by
        unfold sRawQSlot slotBase; have := Nat.mul_le_mul_right slotWords (show 2 ≤ 4 + 3 * j.val by pm_omega); pm_omega
      have hCU : slotBase w slotWords 2 ≤ upGQSlot w slotWords (j.val + 1) := by
        unfold upGQSlot slotBase; have := Nat.mul_le_mul_right slotWords (show 2 ≤ 3 + 3 * (j.val + 1) by pm_omega); pm_omega
      exact hMemOUp addr
        (by rcases hM with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩; exact Or.inl (by unfold sRawQSlot slotBase; pm_omega); exact Or.inl (by pm_omega); exact Or.inr (by pm_omega))
        (by rcases hM with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩; exact Or.inl (by unfold upGQSlot slotBase; pm_omega); exact Or.inl (by pm_omega); exact Or.inr (by pm_omega))),
    hLocalPres hLGd (fun rg hB => hFrUp rg (ki_savedBelow_not_mem_upRegs hB)) (fun addr hM => by
      have hLtS := isSavedMemBelow_not_highSlot (by pm_omega) hM
      exact hMemOUp addr
        (Or.inl (by unfold sRawQSlot; unfold slotBase at hLtS ⊢; have := Nat.mul_le_mul_right slotWords (show 3 + 3 * j.val ≤ 4 + 3 * j.val by pm_omega); pm_omega))
        (Or.inl (by unfold upGQSlot; unfold slotBase at hLtS ⊢; have := Nat.mul_le_mul_right slotWords (show 3 + 3 * j.val ≤ 3 + 3 * (j.val + 1) by pm_omega); pm_omega)))
      (hCtrlUp _ (by dsimp; pm_omega) (by dsimp; pm_omega) (by dsimp; pm_omega) (by dsimp; pm_omega))
      (hCtrlUp _ (by dsimp; pm_omega) (by dsimp; pm_omega) (by dsimp; pm_omega) (by dsimp; pm_omega))
      (hCtrlUp _ (by dsimp; pm_omega) (by dsimp; pm_omega) (by dsimp; pm_omega) (by dsimp; pm_omega))
      (hCtrlUp _ (by dsimp; pm_omega) (by dsimp; pm_omega) (by dsimp; pm_omega) (by dsimp; pm_omega)),
    fun cls => (hFrUp (capReg cls) (ki_capReg_not_mem_upRegs j cls)).trans (hCapsGd cls),
    (hCtrlUp _ (by dsimp [sBank]; pm_omega) (by dsimp [sBank]; pm_omega) (by dsimp [sBank]; pm_omega) (by dsimp [sBank]; pm_omega)).trans hBkGd,
    (hCtrlUp _ (by dsimp; pm_omega) (by dsimp; pm_omega) (by dsimp; pm_omega) (by dsimp; pm_omega)).trans hPhGd,
    fun idx => (hFrUp _ (ki_fR_not_mem_upRegs j _
      (reg_ne_of_val (by simp [embStage_fR_val, sSaveOut_val]; pm_omega))
      (reg_ne_of_val (by simp [embStage_fR_val, sSaveRet_val]; pm_omega))
      (reg_ne_of_val (by simp [embStage_fR_val, sSaveQLen_val]; pm_omega)))).trans (hEmbGd idx),
    fun u hu => (hMemOUp _ (Or.inl (by unfold sRawQSlot slotBase; pm_omega))
      (Or.inl (by unfold upGQSlot slotBase; pm_omega))).trans (hBankMemGd u hu),
    htUp, hFrUp⟩

end KiStageSharedSteps

/-- Shared `kiStagePhase_ret_step` wrapper when `cRet` preserves `IsSavedBelow (j.val + 1)` and
`IsSavedMemBelow (j.val + 1)` from a paused `c_up` (reused by both `Core` and `KindCore`). -/
theorem kiStage_ret_of_savedBelow {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {r₀ r_A w slotWords maxTime rawBridgePC phIdx : ℕ} {phaseDispPCs : List ℕ}
    {p : KiProg r_A} (j : Fin 8) (hr₀ : r₀ ≤ 256) (qBits ansBits bits : List Bool) {qUpPC faultPC : ℕ}
    (G_geom : BankGeom w slotWords) (hPhLt : phIdx < phaseDispPCs.length) (hFitPh : Fits w phIdx)
    (hProgRawBr : ProgAt p rawBridgePC (stageRawQBridgeAndRetCode w slotWords j rawBridgePC qUpPC phaseDispPCs faultPC))
    {σ_ext : Type} {parentInv : σ_ext → KiCfg r_A → Prop} (hParentPres : KiParentPres w slotWords (j.val + 1) parentInv)
    {localInv : KiCfg r_A → Prop} (hLocalPres : KiLocalPres w slotWords j localInv)
    {c₀ : RAMCfg r₀} {outR : Fin r₀} {k : ℕ} {st' : σ_ext} {caps' : Fin 4 → ℕ} {c_up cRet : KiCfg r_A}
    (hBitsEq : bits = true :: (qBits ++ ansBits)) (hpcRet : cRet.pc = rawBridgePC + 58)
    (hGRet : GlobalStateInv w cRet) (hPRet : parentInv st' cRet) (hLUp : localInv c_up)
    (hSavedBRet : ∀ rg, IsSavedBelow (j.val + 1) rg → cRet.data.regs rg = c_up.data.regs rg)
    (hSavedMBRet : ∀ addr, IsSavedMemBelow w slotWords (j.val + 1) addr → cRet.data.mem addr = c_up.data.mem addr)
    (hCapsRet : ∀ cls : Fin 4, cRet.data.regs (capReg cls) = caps' cls)
    (hBkUp : c_up.data.regs (sBank j) = stageBank w j) (hPhUp : c_up.data.regs (sSavePh j) = phIdx)
    (hRawUnpUp : unpackWords w c_up.data.mem (sRawQSlot w slotWords j) qBits.length = qBits)
    (hSLUp : c_up.data.regs (sSaveQLen j) = qBits.length)
    (hSOUp : c_up.data.regs (sSaveOut j) = if c₀.data.regs outR < bankSz w then c₀.data.regs outR + stageBank w j else stageBank w j)
    (hSRUp : c_up.data.regs (sSaveRet j) = k)
    (hEmbUp : ∀ idx : Fin r₀, c_up.data.regs (fR (embStage j hr₀ idx)) = c₀.data.regs idx)
    (hBankMemUp : ∀ u < bankSz w, c_up.data.mem (stageBank w j + u) = c₀.data.mem u)
    (hALRet : cRet.data.regs regALen = ansBits.length)
    (hUnpRet : unpackWords w cRet.data.mem (cRet.data.regs regAPtr) ansBits.length = ansBits)
    (hAnsLoc : cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 12 * bankSz w ∨
      (slotBase w slotWords (4 + 3 * (j.val + 1)) ≤ cRet.data.regs regAPtr ∧
        cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 15 * bankSz w))
    (hIcoAns : ∀ x ∈ Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + (packBits w bits).length), x < bankSz w)
    (hSlotQ : wordsFor w qBits.length ≤ slotWords) (hFitTot : Fits w (qBits.length + ansBits.length + 1))
    (hBufTot : wordsFor w (qBits.length + ansBits.length) ≤ bankSz w)
    (hTimeRet : cRet.time + (2 * qBits.length + 22 * ansBits.length + 21 * w + 2 * phIdx + 40) ≤ maxTime) :
    ∃ c_d : KiCfg r_A,
      ramExec (spec := spec_out) w p maxTime cRet = ramExec (spec := spec_out) w p maxTime c_d ∧
      GlobalStateInv w c_d ∧ c_d.pc = phaseDispPCs[phIdx]'hPhLt ∧
      c_d.data.regs regOutLen = bits.length ∧ c_d.data.regs regRetIdx = k ∧
      (∀ idx : Fin r₀, c_d.data.regs (fR (embStage j hr₀ idx)) = c₀.data.regs idx) ∧
      (∀ u < bankSz w, c_d.data.mem (stageBank w j + u) = (writeWords c₀.data.mem (c₀.data.regs outR) (packBits w bits)) u) ∧
      parentInv st' c_d ∧ localInv c_d ∧
      (∀ cls : Fin 4, c_d.data.regs (capReg cls) = caps' cls) ∧
      c_d.data.regs (sBank j) = stageBank w j ∧
      c_d.time ≤ cRet.time + (2 * qBits.length + 22 * ansBits.length + 21 * w + 2 * phIdx + 40) ∧
      (∀ rg : KiReg r_A, rg ∉ kiRetRegs → c_d.data.regs rg = cRet.data.regs rg) := by
  have hj8 := j.isLt
  have hCtrlRet : ∀ (r : Fin rChain), 16 ≤ r.val → r.val < 16 + 12 * (j.val + 1) →
      cRet.data.regs (fR r) = c_up.data.regs (fR r) := fun r hr1 hr2 =>
    hSavedBRet (fR r) (Or.inr ⟨r, Or.inl ⟨by pm_omega, hr2⟩, rfl⟩)
  obtain ⟨c_d, hExRet, hGD, hpcD, hOLD, hRID, hMemBankD, hPD, hLD, hCapsD, hBkD, htD, hFrD⟩ :=
    kiStagePhase_ret_step (spec_out := spec_out) (maxTime := maxTime) (parentInv := parentInv)
      j qBits ansBits bits G_geom hPhLt hFitPh hProgRawBr hParentPres hLocalPres
      hBitsEq hpcRet hGRet hPRet hLUp
      (fun rg hB => hSavedBRet rg (isSavedBelow_mono (Nat.le_succ _) hB))
      (fun addr hM => hSavedMBRet addr (isSavedMemBelow_mono (Nat.le_succ _) hM))
      ⟨hCtrlRet _ (by dsimp; pm_omega) (by dsimp; pm_omega), hCtrlRet _ (by dsimp; pm_omega) (by dsimp; pm_omega),
       hCtrlRet _ (by dsimp; pm_omega) (by dsimp; pm_omega), hCtrlRet _ (by dsimp; pm_omega) (by dsimp; pm_omega)⟩
      hCapsRet ((hCtrlRet _ (by dsimp [sBank]; pm_omega) (by dsimp [sBank]; pm_omega)).trans hBkUp)
      ((hCtrlRet _ (by dsimp; pm_omega) (by dsimp; pm_omega)).trans hPhUp)
      ((unpackWords_congr w (sRawQSlot w slotWords j) qBits.length
        fun _ hi => hSavedMBRet _ (ki_sRawQSlot_mem_below j hSlotQ hi)).trans hRawUnpUp)
      ((hCtrlRet _ (by dsimp; pm_omega) (by dsimp; pm_omega)).trans hSLUp)
      ((hCtrlRet _ (by dsimp; pm_omega) (by dsimp; pm_omega)).trans hSOUp)
      hALRet hUnpRet hAnsLoc
      (fun u hu => (hSavedMBRet _ (Or.inl (by have := stageBank_add_sz w j; pm_omega))).trans (hBankMemUp u hu))
      hIcoAns hSlotQ hFitTot hBufTot hTimeRet
  exact ⟨c_d, hExRet, hGD, hpcD, hOLD,
    hRID.trans ((hCtrlRet _ (by dsimp; pm_omega) (by dsimp; pm_omega)).trans hSRUp),
    fun idx => (hFrD _ (ki_fR_not_mem_retRegs _)).trans
      ((hSavedBRet _ (Or.inr ⟨embStage j hr₀ idx,
        Or.inr ⟨by dsimp [embStage]; pm_omega, by have := idx.isLt; dsimp [embStage]; pm_omega⟩, rfl⟩)).trans (hEmbUp idx)),
    hMemBankD, hPD, hLD, hCapsD, hBkD, htD, hFrD⟩

theorem decode_of_kiOnlyGameQBufOK {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιG : Type} {G_out : OracleSpec ιG} [BitCodec G_out.Domain]
    (hLawOut : LawfulBitCodec G_out.Domain) {n_out rawLen : ℕ} {bs : List Bool}
    {q : (MPrimGA ℓ Pt + G_out).Domain} {rem : List Bool}
    (hLen : bs.length = rawLen) (hOK : kiOnlyGameQBufOK G_out n_out rawLen bs)
    (hDec : BitCodec.decode (α := (MPrimGA ℓ Pt + G_out).Domain) bs = some (q, rem)) :
    ∃ gq : G_out.Domain, q = .inr gq ∧ bs = true :: BitCodec.encode gq ∧
      (BitCodec.encode gq).length ≤ n_out ∧ rem = [] := by
  obtain ⟨hRL, gq, rfl⟩ := hOK
  have hD : BitCodec.decode (α := (MPrimGA ℓ Pt + G_out).Domain) (true :: BitCodec.encode gq) =
      some (.inr gq, []) := by
    change (BitCodec.decode (α := G_out.Domain) (BitCodec.encode gq)).map (fun p => (Sum.inr p.1, p.2)) = _
    have hL := hLawOut gq []; rw [List.append_nil] at hL; rw [hL]; rfl
  rw [hD] at hDec; cases hDec
  exact ⟨gq, rfl, rfl, by simp at hLen; pm_omega, rfl⟩

section KiStagePhaseExec

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
  {ιG ιOut : Type} {G_out : OracleSpec ιG} {spec_out : OracleSpec ιOut}
  [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
  [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
  {ansG_out : G_out.Domain → ℕ} {ansOut : spec_out.Domain → ℕ}
  {clsP : Fin 4 → spec_out.Domain → Bool}
  {r₀ r_A w slotWords maxTime faultPC : ℕ}
  {unitPC routerPC midPrimPC rawBridgePC qUpPC exitPC subNumCallers phIdx : ℕ}
  {n_out nAns_out T₀ Q₀ Sp₀ : ℕ} {phaseDispPCs : List ℕ}
  {p : KiProg r_A} {post₀ : List Bool → RAMSnapshot r₀ → Prop} {σ_ext β : Type}
  (hLawOut : LawfulBitCodec G_out.Domain)
  (simMPrim : KiSimMPrimFn ℓ Pt spec_out ansOut)
  (j : Fin 8) (hr₀ : r₀ ≤ 256) (p₀ : RAMProgram r₀) (G_geom : BankGeom w slotWords)
  (hPhLt : phIdx < phaseDispPCs.length) (hPhLe6 : phaseDispPCs.length ≤ 6)
  (hPhDisp : phaseDispPCs[phIdx]'hPhLt = relocCallDispPC2 unitPC p₀)
  (hFitCaller : Fits w (subNumCallers + phIdx))
  (hSitesLt : (advQuerySitesAux 0 p₀).length < 2 ^ w)
  (hSlotOut : wordsFor w n_out ≤ slotWords)
  (hAnsOutLe : ∀ gq : G_out.Domain, (BitCodec.encode gq).length ≤ n_out → ansG_out gq ≤ nAns_out)
  (hFitTotOut : Fits w (n_out + nAns_out + 1)) (hBufOut : wordsFor w (n_out + nAns_out) ≤ bankSz w)
  (hProgUnit : ProgAt p unitPC
    (relocCallUnit2 (r_A := r_A) (embStage j hr₀) (sBank j) (stageBank w j) (bankSz w)
      unitPC routerPC exitPC faultPC p₀))
  (hProgRouter : ProgAt p routerPC
    (stagePhaseRouterCode j phIdx (subNumCallers + phIdx) midPrimPC rawBridgePC))
  (hProgRawBr : ProgAt p rawBridgePC
    (stageRawQBridgeAndRetCode w slotWords j rawBridgePC qUpPC phaseDispPCs faultPC))
  (Rel_final : Option (List Bool × KiCfg r_A) → β → Prop)
  (parentReserve : σ_ext → ℕ) (parentInv : σ_ext → KiCfg r_A → Prop)
  (hParentPres : KiParentPres w slotWords (j.val + 1) parentInv)
  (localInv : KiCfg r_A → Prop) (hLocalPres : KiLocalPres w slotWords j localInv)

include hLawOut G_geom hPhLt hPhLe6 hPhDisp hFitCaller hSitesLt
  hSlotOut hAnsOutLe hFitTotOut hBufOut hProgUnit hProgRouter hProgRawBr
  hParentPres hLocalPres

set_option maxHeartbeats 400000 in
/-- Resumable 4-class banked game-only stage-phase runner from any `c₀ : RAMCfg r₀`. -/
theorem kiStagePhase_exec_from
    (tail : Option (List Bool × RAMCfg r₀) → OracleComp (unifSpec + (MPrimGA ℓ Pt + G_out)) Bool)
    (postReserve : ℕ)
    (stepGame : KiStepGameFn ℓ Pt G_out spec_out ansG_out ansOut Bool σ_ext β)
    (K_exit : (List Bool × RAMSnapshot r₀) → σ_ext → KiOutComp spec_out ansOut β)
    (hStepGame : KiStageStepGameH ansG_out ansOut clsP w slotWords maxTime rawBridgePC qUpPC
      subNumCallers phIdx n_out nAns_out T₀ Q₀ Sp₀ p j hr₀ p₀ post₀
      Rel_final parentReserve parentInv localInv tail postReserve stepGame)
    (hExit : KiStageExitH ansOut clsP w maxTime exitPC p j hr₀ post₀
      Rel_final parentReserve parentInv localInv postReserve K_exit)
    {fuel : ℕ} {st₀ : σ_ext} {caps₀ : Fin 4 → ℕ} {c₀ : RAMCfg r₀} {c_start : KiCfg r_A}
    (hFits₀ : RAMDataFits w c₀.data)
    (hHalts : ramRunHaltsAt (MPrimGA ℓ Pt + G_out) w p₀ T₀ Q₀ Sp₀
      (ansBudgetSum (mprimAnsBudget ℓ) ansG_out) (fun s => ∀ x ∈ s, x < bankSz w) post₀ fuel c₀)
    (hCanon : ramCanonQueriesWhere (MPrimGA ℓ Pt + G_out) w
      (kiOnlyGameQBufOK G_out n_out) p₀ T₀ (ansBudgetSum (mprimAnsBudget ℓ) ansG_out) fuel c₀)
    (hGStart : GlobalStateInv w c_start) (hPStart : parentInv st₀ c_start) (hLStart : localInv c_start)
    (hCapsStart : ∀ cls : Fin 4, c_start.data.regs (capReg cls) = caps₀ cls)
    (hBankStart : c_start.data.regs (sBank j) = stageBank w j)
    (hpcStart : c_start.pc = unitPC + callOff2 p₀ c₀.pc)
    (hRegsStart : ∀ i : Fin r₀, c_start.data.regs (fR (embStage j hr₀ i)) = c₀.data.regs i)
    (hMemStart : ∀ u < bankSz w, c_start.data.mem (stageBank w j + u) = c₀.data.mem u)
    (hTimeStart : c_start.time +
      (2 * (T₀ - c₀.time) + (Q₀ - c₀.queries) * stageGameQueryGlue w subNumCallers n_out nAns_out + 20) +
      postReserve + parentReserve st₀ ≤ maxTime) :
    CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps₀
      (KiSimOut spec_out ansOut w p maxTime c_start)
      (kiFold simMPrim (fun gq c₁ s K => stepGame gq (fun a => c₁ a >>= tail) s K)
        (fun o₀ st' => K_exit (ramPhaseToPair o₀) st')
        (ramExec (spec := MPrimGA ℓ Pt + G_out) w p₀ T₀ c₀) st₀) := by
  have hw1 : 1 ≤ w := by have := G_geom.hw_lo; pm_omega
  have hw0 : 0 < w := by pm_omega
  have hPow := G_geom.pow_eq
  have hBankEnd12 := stageBank_end_le_12 w j
  have hFitPh : Fits w phIdx := by unfold Fits at hFitCaller ⊢; pm_omega
  have hFuelLeW := advDispFuel_le_of_lt_pow hw1 hSitesLt
  let gameGlue := stageGameQueryGlue w subNumCallers n_out nAns_out
  let Inv : ℕ → RAMCfg r₀ → σ_ext → (Fin 4 → ℕ) → KiCfg r_A → Prop := fun f c₀' st caps c =>
    ramCanonQueriesWhere (MPrimGA ℓ Pt + G_out) w (kiOnlyGameQBufOK G_out n_out) p₀ T₀
      (ansBudgetSum (mprimAnsBudget ℓ) ansG_out) f c₀' ∧
    GlobalStateInv w c ∧ parentInv st c ∧ localInv c ∧
    (∀ cls, c.data.regs (capReg cls) = caps cls) ∧ c.data.regs (sBank j) = stageBank w j ∧
    c.time + (2 * (T₀ - c₀'.time) + (Q₀ - c₀'.queries) * gameGlue + 20) +
      postReserve + parentReserve st ≤ maxTime
  let RHS : RAMCfg r₀ → σ_ext → KiOutComp spec_out ansOut β := fun c₀' st =>
    kiFold simMPrim (fun gq c₁ s K => stepGame gq (fun a => c₁ a >>= tail) s K)
      (fun o₀ st' => K_exit (ramPhaseToPair o₀) st')
      (ramExec (spec := MPrimGA ℓ Pt + G_out) w p₀ T₀ c₀') st
  refine relocCallUnit2_exec_gen (spec_src := MPrimGA ℓ Pt + G_out) (spec_out := spec_out)
    (ansSrc := ansBudgetSum (mprimAnsBudget ℓ) ansG_out) (ansOut := ansOut) (clsP := clsP)
    (embStage j hr₀) (embStage_injective j hr₀) (sBank j) (stageBank w j) (bankSz w)
    unitPC routerPC exitPC faultPC p₀ Inv RHS Rel_final
    hw1 (by pm_omega) (by unfold Fits; pm_omega) (by unfold Fits; pm_omega) hSitesLt hProgUnit
    (fun h => h.2.2.2.2.2.1) (fun h => by have := h.2.2.2.2.2.2; pm_omega) ?_ ?_ ?_ ?_
    hFits₀ (ki_ramRunHaltsAt_out_fits (by pm_omega) hFits₀ hHalts) hpcStart hGStart.hZero hRegsStart hMemStart
    ⟨hCanon, hGStart, hPStart, hLStart, hCapsStart, hBankStart, hTimeStart⟩
  · intro f c₀_d c₀' st caps c_L c_L' _ hF' hSW hMemS hcTLt hts hqs
      ⟨hCN, hG1, hP1, hL1, hC1, hB1, hT1⟩ htL' _ hTcL' hFrR hMemO hMem'
    have hEx₀ : ramExec (spec := MPrimGA ℓ Pt + G_out) w p₀ T₀ c₀_d =
        ramExec (spec := MPrimGA ℓ Pt + G_out) w p₀ T₀ c₀' := by
      rw [ramExec_step w p₀ T₀ c₀_d hcTLt, hSW, pure_bind]
    obtain ⟨hG2, hP2, hL2, hC2, hB2⟩ := kiStage_stepInv (parentInv := parentInv) j hr₀ hParentPres hLocalPres
      hF' hG1 hP1 hL1 hC1 hB1
      (fun a ha => by
        rcases Finset.mem_union.1 (hTcL' ha) with ha0 | haI
        · exact hG1.hTouched a ha0
        · simp only [Finset.mem_Ico] at haI; pm_omega)
      hFrR hMemO hMem'
    exact ⟨by dsimp [RHS]; rw [hEx₀], hCN.2 (.next c₀') hMemS, hG2, hP2, hL2, hC2, hB2, by rw [hqs]; pm_omega⟩
  · intro f c₀_r st caps c_L d sR c₀_next c_L_next _ _ hPre0 hSW hTQv hFitsv hMemSv hBrL
      ⟨hCN, hG1, hP1, hL1, hC1, hB1, hT1⟩
    have hEx₀ : ramExec (spec := MPrimGA ℓ Pt + G_out) w p₀ T₀ c₀_r =
        ((OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + G_out)) (.inl (c₀_r.data.regs sR)) :
          OracleComp (unifSpec + (MPrimGA ℓ Pt + G_out)) (Fin (c₀_r.data.regs sR + 1))) >>= fun v =>
          ramExec (spec := MPrimGA ℓ Pt + G_out) w p₀ T₀ (c₀_next v)) := by
      rw [ramExec_step w p₀ T₀ c₀_r (by pm_omega), hSW, bind_assoc]; simp only [pure_bind]
    refine ⟨by dsimp [RHS]; rw [hEx₀, kiFold_query_inl]; rfl, fun v => ?_⟩
    obtain ⟨htLv, _, hTcLv, hMemv, hFrv, hMemBankv⟩ := hBrL v
    obtain ⟨hG2, hP2, hL2, hC2, hB2⟩ := kiStage_stepInv (parentInv := parentInv) j hr₀ hParentPres hLocalPres
      (hFitsv v) hG1 hP1 hL1 hC1 hB1 (by rw [hTcLv]; exact hG1.hTouched)
      (fun rg _ hNE => hFrv rg hNE) (fun _ _ => by rw [hMemv]) hMemBankv
    exact ⟨hCN.2 (.next (c₀_next v)) (hMemSv v), hG2, hP2, hL2, hC2, hB2,
      by rw [(hTQv v).2.1]; have := (hTQv v).1; pm_omega⟩
  · intro f c₀_q st caps c_L c_q ptr len outR outLen k q_src rem c₀_next
      hFitsQ ⟨hCN, hGPre, hPPre, hLPre, hCapsPre, hBkPre, hTPre⟩
      hk hSiteQ hp₀Q hQ1 hPreTQ hFitInQ _ hDecQ hAnsQ _ hpcQ _ hALQ _ hAPHiQ hUnpQ hAOQ hRIQ
      hRegsQ hMemBankQ htQ _ htcQ hmemQ hFrQ hCont
    have hQBQ : kiOnlyGameQBufOK G_out n_out (c₀_q.data.regs len)
        (unpackWords w c₀_q.data.mem (c₀_q.data.regs ptr) (c₀_q.data.regs len)) := by
      unfold ramCanonQueriesWhere at hCN; rw [hp₀Q] at hCN; exact hCN.1 hPreTQ
    have hRawLen := unpackWords_length hw0 c₀_q.data.mem (c₀_q.data.regs ptr) (c₀_q.data.regs len)
    obtain ⟨gq, rfl, hBsTrue, hGQLen, _⟩ := decode_of_kiOnlyGameQBufOK hLawOut hRawLen hQBQ hDecQ
    let qBits := BitCodec.encode gq
    have hUnpQTrue : unpackWords w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) =
        true :: qBits := hUnpQ.trans hBsTrue
    have hALQEq : c_q.data.regs regALen = qBits.length + 1 := by
      rw [hALQ, ← hRawLen, hBsTrue, List.length_cons]
    have hWFPosG : 1 ≤ wordsFor w (c_q.data.regs regALen) := by
      unfold wordsFor; simp only [show ¬w = 0 by pm_omega, ↓reduceIte]; exact Nat.div_pos (by pm_omega) hw0
    have hGlueDef : gameGlue = 4 * n_out + 22 * nAns_out + 46 * w + 2 * (subNumCallers + 6) + 200 := rfl
    have hQGameSplit : (Q₀ - c₀_q.queries) * gameGlue = (Q₀ - (c₀_q.queries + 1)) * gameGlue + gameGlue := by
      rw [show Q₀ - c₀_q.queries = (Q₀ - (c₀_q.queries + 1)) + 1 by pm_omega, Nat.add_mul, Nat.one_mul]
    obtain ⟨c_rt, hExRt, hGRt, hpcRt, hPhRt, _, hFrRt, hmemRt, _, htRt⟩ :=
      stagePhaseRouterCode_exec (spec := spec_out) (maxTime := maxTime) j G_geom hFitPh hFitCaller hProgRouter
        c_q hpcQ (ki_mkGInv_not_mem hGPre hFrQ hmemQ htcQ (by ki_sys_all))
        (by clear * - hALQEq hAPHiQ hBankEnd12 hWFPosG; pm_omega) hUnpQTrue
        (by clear * - hTPre htQ hQGameSplit hGlueDef; pm_omega)
    simp only [↓reduceIte] at hpcRt
    have hAPRt := hFrRt regAPtr (sysReg_ne_fR 10 (by decide) _) (sysReg_ne_fR 10 (by decide) _) (sysReg_ne (by decide))
    have hALRt : c_rt.data.regs regALen = qBits.length + 1 :=
      (hFrRt regALen (sysReg_ne_fR 11 (by decide) _) (sysReg_ne_fR 11 (by decide) _) (sysReg_ne (by decide))).trans hALQEq
    have hAORt := hFrRt regAOut (sysReg_ne_fR 12 (by decide) _) (sysReg_ne_fR 12 (by decide) _) (sysReg_ne (by decide))
    have hRIRt := hFrRt regRetIdx (sysReg_ne_fR 13 (by decide) _) (sysReg_ne_fR 13 (by decide) _) (sysReg_ne (by decide))
    have hCtrlRt : ∀ r : Fin rChain, r.val < 128 → r.val ≠ 16 + 12 * j.val + 5 → r.val ≠ 0 →
        c_rt.data.regs (fR r) = c_L.data.regs (fR r) := fun r _ h5 h0 =>
      (hFrRt (fR r) (reg_ne_of_val (by rw [fR_val, sSavePh_val]; pm_omega))
        (reg_ne_of_val (by rw [fR_val, ki_regHubCaller_val]; pm_omega))
        (sysReg_ne_fR 16 (by decide) _).symm).trans (hFrQ (fR r) (ki_fR_not_mem_qRegs r))
    have hSlotQ : wordsFor w qBits.length ≤ slotWords := le_trans (wordsFor_mono w hGQLen) hSlotOut
    obtain ⟨c_up, hExBr, hGUp, hpcUp, hSOUp, hSRUp, hSLUp, hOPUp, hOLUp, hRawUnpUp, hUpUnpUp,
      hPUp, hLUp, hCapsUp, hBkUp, hPhUp, hEmbUp, hBankMemUp, htUp, _⟩ :=
      kiStage_rawBridge_step (spec_out := spec_out) (maxTime := maxTime) (parentInv := parentInv)
        j hr₀ qBits G_geom hProgRawBr hParentPres hLocalPres hpcRt hGRt
        (hParentPres hPPre (fun rg hS => (hFrRt rg (ki_savedAbove_ne_sSavePh hS) (ki_savedAbove_ne_hubCaller hS)
            (ki_savedAbove_ne_sys hS (by decide) (by pm_omega))).trans (hFrQ rg (ki_savedAbove_not_mem_qRegs hS)))
          (fun _ _ => by rw [hmemRt, hmemQ]))
        (hLocalPres hLPre (fun rg hB => (hFrRt rg (ki_savedBelow_ne_sSavePh hB) (ki_savedBelow_ne_hubCaller hB)
            (isSavedBelow_ne_sys hB (by decide))).trans (hFrQ rg (ki_savedBelow_not_mem_qRegs hB)))
          (fun _ _ => by rw [hmemRt, hmemQ])
          (hCtrlRt _ (by dsimp; pm_omega) (by dsimp; pm_omega) (by dsimp; pm_omega))
          (hCtrlRt _ (by dsimp; pm_omega) (by dsimp; pm_omega) (by dsimp; pm_omega))
          (hCtrlRt _ (by dsimp; pm_omega) (by dsimp; pm_omega) (by dsimp; pm_omega))
          (hCtrlRt _ (by dsimp; pm_omega) (by dsimp; pm_omega) (by dsimp; pm_omega)))
        (fun cls => (hFrRt (capReg cls) (capReg_ne_fR cls _) (capReg_ne_fR cls _)
          (ki_capReg_ne_sys cls (by decide) (by pm_omega))).trans ((hFrQ (capReg cls) (ki_capReg_not_mem_qRegs cls)).trans (hCapsPre cls)))
        ((hCtrlRt _ (by dsimp [sBank]; pm_omega) (by dsimp [sBank]; pm_omega) (by dsimp [sBank]; pm_omega)).trans hBkPre)
        hPhRt hALRt (by rw [hmemRt, hAPRt, ← hALQEq]; exact hUnpQTrue)
        (by rw [hAPRt, ← hALQEq]; exact le_trans hAPHiQ hBankEnd12)
        (fun idx => (hFrRt _ (reg_ne_of_val (by simp [embStage_fR_val, sSavePh_val]; pm_omega))
          (reg_ne_of_val (by simp [embStage_fR_val, ki_regHubCaller_val]))
          (sysReg_ne_fR 16 (by decide) _).symm).trans (hRegsQ idx))
        (fun u hu => by rw [hmemRt]; exact hMemBankQ u hu)
        (by unfold Fits at hFitTotOut ⊢; dsimp only [qBits]; pm_omega) hSlotQ
        (by dsimp only [qBits]; clear * - hTPre htQ htRt hQGameSplit hGlueDef hGQLen; pm_omega)
    let bRem := (2 * (T₀ - c₀_q.time) + (Q₀ - (c₀_q.queries + 1)) * gameGlue + 20) +
      (2 * n_out + 22 * nAns_out + 21 * w + 2 * phIdx + 40 + (2 * w + 4)) + postReserve
    let pCtx : StagePhasePausedCtx r₀ := ⟨c₀_q, ptr, len, outR, outLen, k⟩
    have hCondShort : ∀ (a : G_out.Range gq)
        (ha : ShortAnsAt (MPrimGA ℓ Pt + G_out) (ansBudgetSum (mprimAnsBudget ℓ) ansG_out) (.inr gq) a),
        (let bits := BitCodec.encode (⟨.inr gq, a⟩ : Σ q', (MPrimGA ℓ Pt + G_out).Range q')
         let tNext := c₀_q.time + 1 + wordsFor w (c₀_q.data.regs len) + (packBits w bits).length
         if Fits w bits.length ∧ Fits w (c₀_q.data.regs outR + (packBits w bits).length) ∧ tNext ≤ T₀ then
           ramExec (spec := MPrimGA ℓ Pt + G_out) w p₀ T₀ (c₀_next a)
         else pure none) = ramExec (spec := MPrimGA ℓ Pt + G_out) w p₀ T₀ (c₀_next a) :=
      fun a ha => by obtain ⟨hFB, hFO, hTA, _⟩ := hAnsQ a ha; simp only [hFB, hFO, hTA, and_self, ↓reduceIte]
    let contG : G_out.Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G_out)) Bool := fun a =>
      (let bits := BitCodec.encode (⟨.inr gq, a⟩ : Σ q', (MPrimGA ℓ Pt + G_out).Range q')
       let tNext := c₀_q.time + 1 + wordsFor w (c₀_q.data.regs len) + (packBits w bits).length
       if Fits w bits.length ∧ Fits w (c₀_q.data.regs outR + (packBits w bits).length) ∧ tNext ≤ T₀ then
         ramExec (spec := MPrimGA ℓ Pt + G_out) w p₀ T₀ (c₀_next a)
       else pure none) >>= tail
    have hPausedUp : stagePhasePaused (ℓ := ℓ) (Pt := Pt) ansG_out n_out nAns_out
        w slotWords subNumCallers phIdx T₀ Q₀ Sp₀ j hr₀ p₀ post₀ postReserve localInv tail gq contG bRem pCtx c_up :=
      ⟨hk, by rw [List.getElem?_eq_getElem hk, hSiteQ], hp₀Q, hFitsQ, hPreTQ, hQ1, hGQLen,
        fun ans => by
          have hS := (shortAnsAt_sum_inr_iff (mprimAnsBudget (Pt := Pt) ℓ) ansG_out gq ans.1).2 ans.2
          obtain ⟨hFB, _, hTA, hIco, hFN_fits, hMemAns, hFN_h⟩ := hAnsQ ans.1 hS
          exact ⟨hTA, hFB, hIco, ⟨f, hFN_fits, ki_ramRunHaltsAt_mono (fun _ _ h => h.2) hFN_h,
            hCN.2 (.next _) hMemAns⟩, by dsimp only [pCtx, contG]; rw [hCondShort ans.1 hS]⟩,
        hBkUp, hPhUp, hSLUp, by rw [hSOUp, hAORt, hAOQ], by rw [hSRUp, hRIRt, hRIQ],
        hRawUnpUp, hEmbUp, hBankMemUp, hLUp, rfl⟩
    dsimp only [KiSimOut, RHS]
    rw [hExRt, hExBr, ramExec_query_step_eq hp₀Q hPreTQ hFitInQ hDecQ, kiFold_query_game]
    refine hStepGame gq contG st caps bRem pCtx c_up _ trivial hGQLen hGUp hPUp hPausedUp hCapsUp
      hpcUp hOPUp hOLUp hUpUnpUp
      (by have hQL : qBits.length ≤ n_out := hGQLen
          dsimp only [bRem] at htUp ⊢
          clear * - hTPre htQ htRt htUp hQGameSplit hGlueDef hQL hPhLt hPhLe6 hWFPosG hALQEq; pm_omega)
      fun ans ansBits st' caps' cRet hPairEnc hAnsBitsLe hGRet hPRet hCapsRet hpcRet
        hALRet hUnpRet _ hAnsLoc hSavedBRet hSavedMBRet hTimeRet => ?_
    have hS := (shortAnsAt_sum_inr_iff (mprimAnsBudget (Pt := Pt) ℓ) ansG_out gq ans.1).2 ans.2
    have hAnsLeMax := le_trans hAnsBitsLe (hAnsOutLe gq hGQLen)
    obtain ⟨_, _, _, hIcoAns, _, hMemAns, _⟩ := hAnsQ ans.1 hS
    let bits := BitCodec.encode (⟨.inr gq, ans.1⟩ : Σ q', (MPrimGA ℓ Pt + G_out).Range q')
    obtain ⟨c_d, hExRet, hGD, hpcD, hOLD, hRID, hEmbD, hMemBankD, hPD, hLD, hCapsD, hBkD, htD, _⟩ :=
      kiStage_ret_of_savedBelow (spec_out := spec_out) (maxTime := maxTime) (parentInv := parentInv)
        j hr₀ qBits ansBits bits G_geom hPhLt hFitPh hProgRawBr hParentPres hLocalPres
        (by change true :: BitCodec.encode (⟨gq, ans.1⟩ : Σ q', G_out.Range q') = _; rw [hPairEnc])
        hpcRet hGRet hPRet hLUp hSavedBRet hSavedMBRet hCapsRet hBkUp hPhUp hRawUnpUp hSLUp
        (hSOUp.trans (hAORt.trans hAOQ)) (hSRUp.trans (hRIRt.trans hRIQ)) hEmbUp hBankMemUp
        hALRet hUnpRet hAnsLoc hIcoAns hSlotQ (by unfold Fits at hFitTotOut ⊢; dsimp only [qBits]; pm_omega)
        (le_trans (wordsFor_mono w (by dsimp only [qBits]; pm_omega)) hBufOut)
        (by dsimp only [bRem, qBits] at hTimeRet ⊢; clear * - hTimeRet hGQLen hAnsLeMax; pm_omega)
    have hTSubLeG : 2 * (T₀ - (c₀_next ans.1).time) ≤ 2 * (T₀ - c₀_q.time) :=
      Nat.mul_le_mul_left 2 (Nat.sub_le_sub_left (by dsimp [c₀_next, ramQueryNextCfg]; pm_omega) T₀)
    have hTimeD2W : c_d.time + (2 * w + 4) +
        (2 * (T₀ - (c₀_next ans.1).time) + (Q₀ - (c₀_next ans.1).queries) * gameGlue + 20) +
        postReserve + parentReserve st' ≤ maxTime := by
      have hQEq : (c₀_next ans.1).queries = c₀_q.queries + 1 := rfl
      rw [hQEq]; dsimp only [bRem, qBits] at hTimeRet htD ⊢
      clear * - hTimeRet htD hTSubLeG hGQLen hAnsLeMax; pm_omega
    dsimp only [KiSimOut]; rw [hExRet, hCondShort ans.1 hS]
    exact hCont ⟨ans.1, hS⟩ st' caps' c_d (hpcD.trans hPhDisp) hGD.hZero hOLD hRID hEmbD hMemBankD
      (by clear * - hTimeD2W hFuelLeW; pm_omega)
      fun c_L' htL' _ htcL' hmemL' hFrL' => by
        obtain ⟨hGL', hPL', hLL', hCL', hBL'⟩ := kiStagePhase_disp_pres (parentInv := parentInv) j hr₀ outLen
          hParentPres hLocalPres hGD hPD hLD hCapsD hBkD htcL' hmemL' hFrL'
        exact ⟨hCN.2 (.next _) hMemAns, hGL', hPL', hLL', hCL', hBL',
          by dsimp only; clear * - hTimeD2W htL' hFuelLeW; pm_omega⟩
  · intro f c₀_h st caps c_L c_ex ptr len outBits c₀' hFitsH ⟨_, hG1, hP1, hL1, hC1, hB1, hTPre⟩
      _ hSW _ hcT' _ hcData ⟨hFitOut, hPostEnd⟩ hpcEx _ hALEx hAPLoEx hAPHiEx hUnpEx hRegsEx hMemBankEx
      htEx _ htcEx hmemEx hFrEx
    obtain ⟨hGEx, hPEx, hLEx, hCEx, hBEx⟩ := kiStage_haltInv (parentInv := parentInv) j
      hParentPres hLocalPres hG1 hP1 hL1 hC1 hB1 htcEx hmemEx hFrEx
    have hSimH : ramExec (spec := MPrimGA ℓ Pt + G_out) w p₀ T₀ c₀_h = pure (some (outBits, c₀')) := by
      rw [ramExec_step w p₀ T₀ c₀_h (by pm_omega), hSW]; simp
    dsimp only [RHS]; rw [hSimH, kiFold_pure]
    exact hExit outBits ⟨c₀'.data, c₀'.touched⟩ st caps c_ex (hcData ▸ hFitsH) hPostEnd
      hGEx hPEx hLEx hCEx hBEx hpcEx ⟨hALEx, hFitOut⟩ hAPLoEx
      (by rw [← hALEx]; exact hAPHiEx) (by rw [← hALEx]; exact hUnpEx)
      hRegsEx hMemBankEx (by pm_omega)

/-- Start-of-phase 4-class banked game-only stage runner. -/
theorem kiStagePhase_exec
    (tailPair : (List Bool × RAMSnapshot r₀) → OracleComp (unifSpec + (MPrimGA ℓ Pt + G_out)) Bool)
    (postReserve : ℕ)
    (stepGame : KiStepGameFn ℓ Pt G_out spec_out ansG_out ansOut Bool σ_ext β)
    (K_exit : (List Bool × RAMSnapshot r₀) → σ_ext → KiOutComp spec_out ansOut β)
    (hStepGame : KiStageStepGameH ansG_out ansOut clsP w slotWords maxTime rawBridgePC qUpPC
      subNumCallers phIdx n_out nAns_out T₀ Q₀ Sp₀ p j hr₀ p₀ post₀
      Rel_final parentReserve parentInv localInv (fun o => tailPair (ramPhaseToPair o)) postReserve stepGame)
    (hExit : KiStageExitH ansOut clsP w maxTime exitPC p j hr₀ post₀
      Rel_final parentReserve parentInv localInv postReserve K_exit)
    {snap : RAMSnapshot r₀} {bs : List Bool} {st₀ : σ_ext} {caps₀ : Fin 4 → ℕ} {c_start : KiCfg r_A}
    (hSnapFits : RAMDataFits w snap.data)
    (hHalts : RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + G_out) w p₀ T₀ Q₀ Sp₀
      (ansBudgetSum (mprimAnsBudget ℓ) ansG_out) (fun s => ∀ x ∈ s, x < bankSz w) post₀ snap bs)
    (hCanon : RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + G_out) w
      (kiOnlyGameQBufOK G_out n_out) p₀ T₀ (ansBudgetSum (mprimAnsBudget ℓ) ansG_out) snap bs)
    (hGStart : GlobalStateInv w c_start) (hPStart : parentInv st₀ c_start) (hLStart : localInv c_start)
    (hCapsStart : ∀ cls : Fin 4, c_start.data.regs (capReg cls) = caps₀ cls)
    (hBankStart : c_start.data.regs (sBank j) = stageBank w j) (hpcStart : c_start.pc = unitPC)
    (hRegsStart : ∀ i : Fin r₀, c_start.data.regs (fR (embStage j hr₀ i)) = snap.data.regs i)
    (hMemStart : ∀ u < bankSz w, c_start.data.mem (stageBank w j + u) =
      (writeWords snap.data.mem 0 (bs.length :: packBits w bs)) u)
    (hTimeStart : c_start.time +
      (2 * T₀ + Q₀ * stageGameQueryGlue w subNumCallers n_out nAns_out + 20) +
      postReserve + parentReserve st₀ ≤ maxTime) :
    CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps₀
      (KiSimOut spec_out ansOut w p maxTime c_start)
      (kiFold simMPrim (fun gq c₁ s K => stepGame gq (fun a => c₁ a >>= tailPair) s K) K_exit
        (evalRAMPhase (spec := MPrimGA ℓ Pt + G_out) w RAMMacros.none p₀ T₀ snap bs) st₀) := by
  obtain ⟨c₀, hLoad, hH₀⟩ := hHalts
  have hc₀Props : c₀.pc = 0 ∧ c₀.time = 0 ∧ c₀.queries = 0 ∧ c₀.data.regs = snap.data.regs ∧
      c₀.data.mem = writeWords snap.data.mem 0 (bs.length :: packBits w bs) := by
    unfold ramLoad at hLoad; dsimp only at hLoad; split_ifs at hLoad
    injection hLoad with hEq; subst hEq; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hEvalEq : evalRAMPhase (spec := MPrimGA ℓ Pt + G_out) w RAMMacros.none p₀ T₀ snap bs =
      (ramExec (spec := MPrimGA ℓ Pt + G_out) w p₀ T₀ c₀ >>= fun o => pure (ramPhaseToPair o)) := by
    unfold evalRAMPhase; rw [ramRunPhase_eq_ramExec, hLoad]; dsimp only
    exact bind_congr fun o => by cases o <;> rfl
  rw [hEvalEq, kiFold_bind]
  have hStepEq : (fun gq (c₁ : G_out.Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G_out)) (Option (List Bool × RAMCfg r₀))) s K =>
        stepGame gq (fun a => (c₁ a >>= fun o => pure (ramPhaseToPair o)) >>= tailPair) s K) =
      (fun gq c₁ s K => stepGame gq (fun a => c₁ a >>= fun o => tailPair (ramPhaseToPair o)) s K) := by
    funext gq c₁ s K; congr 1; funext a; rw [bind_assoc]; simp only [pure_bind]
  rw [hStepEq, show (fun o₀ st' => kiFold simMPrim (fun gq c₁ s K => stepGame gq (fun a => c₁ a >>= tailPair) s K)
      K_exit (pure (ramPhaseToPair o₀)) st') = (fun o₀ st' => K_exit (ramPhaseToPair o₀) st') from rfl]
  exact kiStagePhase_exec_from hLawOut simMPrim j hr₀ p₀ G_geom hPhLt hPhLe6 hPhDisp
    hFitCaller hSitesLt hSlotOut hAnsOutLe hFitTotOut hBufOut hProgUnit hProgRouter hProgRawBr
    Rel_final parentReserve parentInv hParentPres localInv hLocalPres (fun o => tailPair (ramPhaseToPair o))
    postReserve stepGame K_exit hStepGame hExit (ramDataFits_ramLoad hSnapFits hLoad) hH₀ (hCanon c₀ hLoad)
    hGStart hPStart hLStart hCapsStart hBankStart
    (by rw [hc₀Props.1, callOff2_zero, Nat.add_zero]; exact hpcStart)
    (fun i => by rw [hc₀Props.2.2.2.1]; exact hRegsStart i)
    (fun u hu => by rw [hc₀Props.2.2.2.2]; exact hMemStart u hu)
    (by rw [hc₀Props.2.1, hc₀Props.2.2.1, Nat.sub_zero, Nat.sub_zero]; exact hTimeStart)

set_option maxHeartbeats 600000 in
/-- Cross-program game-only stage-phase resume from `rawBridgePC + 58`. -/
theorem kiStagePhase_resume
    (tailPair : (List Bool × RAMSnapshot r₀) → OracleComp (unifSpec + (MPrimGA ℓ Pt + G_out)) Bool)
    (postReserve : ℕ)
    (stepGame : KiStepGameFn ℓ Pt G_out spec_out ansG_out ansOut Bool σ_ext β)
    (K_halt : Bool → σ_ext → KiOutComp spec_out ansOut β)
    (hStepGame : KiStageStepGameH ansG_out ansOut clsP w slotWords maxTime rawBridgePC qUpPC
      subNumCallers phIdx n_out nAns_out T₀ Q₀ Sp₀ p j hr₀ p₀ post₀
      Rel_final parentReserve parentInv localInv (fun o => tailPair (ramPhaseToPair o)) postReserve stepGame)
    (hExit : KiStageExitH ansOut clsP w maxTime exitPC p j hr₀ post₀
      Rel_final parentReserve parentInv localInv postReserve
      (fun res st => kiFold simMPrim stepGame K_halt (tailPair res) st))
    {gq : G_out.Domain} {cont : G_out.Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + G_out)) Bool}
    {bRem : ℕ} {pCtx : StagePhasePausedCtx r₀} {ans : { a : G_out.Range gq // ShortAnsAt G_out ansG_out gq a }}
    {ansBits : List Bool} {st₀ : σ_ext} {caps₀ : Fin 4 → ℕ} {cRet : KiCfg r_A}
    (hPairEnc : BitCodec.encode (⟨gq, ans.1⟩ : Σ q', G_out.Range q') = BitCodec.encode gq ++ ansBits)
    (hAnsBitsLe : ansBits.length ≤ ansG_out gq)
    (hGRet : GlobalStateInv w cRet) (hPRet : parentInv st₀ cRet)
    (hPaused : stagePhasePaused (ℓ := ℓ) (Pt := Pt) ansG_out n_out nAns_out
      w slotWords subNumCallers phIdx T₀ Q₀ Sp₀ j hr₀ p₀ post₀ postReserve localInv
      (fun o => tailPair (ramPhaseToPair o)) gq cont bRem pCtx cRet)
    (hCapsRet : ∀ cls : Fin 4, cRet.data.regs (capReg cls) = caps₀ cls) (hpcRet : cRet.pc = rawBridgePC + 58)
    (hALRet : cRet.data.regs regALen = ansBits.length)
    (hUnpRet : unpackWords w cRet.data.mem (cRet.data.regs regAPtr) ansBits.length = ansBits)
    (hAnsLoc : cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 12 * bankSz w ∨
      (slotBase w slotWords (4 + 3 * (j.val + 1)) ≤ cRet.data.regs regAPtr ∧
        cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 15 * bankSz w))
    (hTimeRet : cRet.time + bRem + parentReserve st₀ ≤ maxTime) :
    CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps₀
      (KiSimOut spec_out ansOut w p maxTime cRet)
      (kiFold simMPrim stepGame K_halt (cont ans.1) st₀) := by
  have hw1 : 1 ≤ w := by have := G_geom.hw_lo; pm_omega
  have hFitPh : Fits w phIdx := by unfold Fits at hFitCaller ⊢; pm_omega
  obtain ⟨hk, hSite?, _, _, _, _, hGQLen, hAnsAll,
    hBkRet, hPhRet, hSLRet, hSORet, hSRRet, hRawSaveRet, hEmbRet, hBankMemRet, hLRet, hBR⟩ := hPaused
  have hSite : (advQuerySitesAux 0 p₀)[pCtx.k]'hk = (pCtx.c₀.pc, pCtx.ptr, pCtx.len, pCtx.outR, pCtx.outLen) := by
    rw [List.getElem?_eq_getElem hk] at hSite?; exact Option.some.inj hSite?
  obtain ⟨_, _, hIcoAns, ⟨fuelNext, hFitsNext, hHNext, hCNext⟩, hContEq⟩ := hAnsAll ans
  let qBits := BitCodec.encode gq
  let bits := BitCodec.encode (⟨.inr gq, ans.1⟩ : Σ q', (MPrimGA ℓ Pt + G_out).Range q')
  let cNext := ramQueryNextCfg (spec := MPrimGA ℓ Pt + G_out) w pCtx.c₀ pCtx.ptr pCtx.len pCtx.outR pCtx.outLen (.inr gq) ans.1
  have hAnsLeMax := le_trans hAnsBitsLe (hAnsOutLe gq hGQLen)
  have hSlotQ : wordsFor w qBits.length ≤ slotWords := le_trans (wordsFor_mono w hGQLen) hSlotOut
  obtain ⟨c_d, hExRet, hGD, hpcD, hOLD, hRID, hMemBankD, hPD, hLD, hCapsD, hBkD, htD, hFrD⟩ :=
    kiStagePhase_ret_step (spec_out := spec_out) (maxTime := maxTime) (parentInv := parentInv) j qBits ansBits bits G_geom
      hPhLt hFitPh hProgRawBr hParentPres hLocalPres
      (by change true :: BitCodec.encode (⟨gq, ans.1⟩ : Σ q', G_out.Range q') = _; rw [hPairEnc])
      hpcRet hGRet hPRet hLRet (fun _ _ => rfl) (fun _ _ => rfl) ⟨rfl, rfl, rfl, rfl⟩
      hCapsRet hBkRet hPhRet hRawSaveRet hSLRet hSORet hALRet hUnpRet hAnsLoc hBankMemRet hIcoAns hSlotQ
      (by dsimp only [qBits]; unfold Fits at hFitTotOut ⊢; pm_omega)
      (le_trans (wordsFor_mono w (by dsimp only [qBits]; pm_omega)) hBufOut)
      (by rw [hBR] at hTimeRet; dsimp only [qBits]; clear * - hTimeRet hGQLen hAnsLeMax; pm_omega)
  have hFuelLeW := advDispFuel_le_of_lt_pow hw1 hSitesLt
  have hTSubLe : 2 * (T₀ - cNext.time) ≤ 2 * (T₀ - pCtx.c₀.time) :=
    Nat.mul_le_mul_left 2 (Nat.sub_le_sub_left (by dsimp [cNext, ramQueryNextCfg]; pm_omega) T₀)
  have hTimeD2W : c_d.time + (2 * w + 4) +
      (2 * (T₀ - cNext.time) + (Q₀ - cNext.queries) * stageGameQueryGlue w subNumCallers n_out nAns_out + 20) +
      postReserve + parentReserve st₀ ≤ maxTime := by
    have hQEq : cNext.queries = pCtx.c₀.queries + 1 := rfl
    rw [hQEq]; rw [hBR] at hTimeRet; dsimp only [qBits] at htD
    clear * - hTimeRet htD hTSubLe hGQLen hAnsLeMax; pm_omega
  obtain ⟨c_L', hExDisp, hpcL', hmemL', _, htcL', htL', hOLSet, hFrL'⟩ :=
    relocCallDisp2_exec (spec := spec_out) (maxTime := maxTime) (embStage j hr₀) (sBank j)
      (stageBank w j) (bankSz w) unitPC routerPC exitPC faultPC p₀ hProgUnit hk hSite
      (by unfold Fits; exact hSitesLt) c_d (hpcD.trans hPhDisp) (hRID.trans hSRRet)
      (by clear * - hTimeD2W hFuelLeW; pm_omega)
  obtain ⟨hGL', hPL', hLL', hCapsL', hBkL'⟩ := kiStagePhase_disp_pres (parentInv := parentInv) j hr₀ pCtx.outLen
    hParentPres hLocalPres hGD hPD hLD hCapsD hBkD htcL' hmemL' hFrL'
  have hRegsL' : ∀ idx : Fin r₀, c_L'.data.regs (fR (embStage j hr₀ idx)) = cNext.data.regs idx := fun idx => by
    by_cases hIdx : idx = pCtx.outLen
    · subst hIdx; rw [hOLSet, hOLD]; simp [cNext, ramQueryNextCfg, bits]
    · rw [hFrL' _ (sysReg_ne_fR 16 (by decide) _).symm ((fR_injective.comp (embStage_injective j hr₀)).ne hIdx),
        hFrD _ (ki_fR_not_mem_retRegs _), hEmbRet idx]; simp [cNext, ramQueryNextCfg, Function.update_of_ne hIdx]
  dsimp only [KiSimOut]; rw [hExRet, hExDisp, hContEq, kiFold_bind]
  exact kiStagePhase_exec_from hLawOut simMPrim j hr₀ p₀ G_geom hPhLt hPhLe6 hPhDisp
    hFitCaller hSitesLt hSlotOut hAnsOutLe hFitTotOut hBufOut hProgUnit hProgRouter hProgRawBr
    Rel_final parentReserve parentInv hParentPres localInv hLocalPres (fun o => tailPair (ramPhaseToPair o)) postReserve
    stepGame (fun res st' => kiFold simMPrim stepGame K_halt (tailPair res) st') hStepGame hExit
    hFitsNext hHNext hCNext hGL' hPL' hLL' hCapsL' hBkL' hpcL' hRegsL'
    (fun u hu => by rw [hmemL']; exact hMemBankD u hu) (by dsimp only [cNext, ramQueryNextCfg, bits] at hTimeD2W ⊢; pm_omega)

end KiStagePhaseExec

private theorem isQueryBoundP_bind_zero {ι : Type} {T : OracleSpec ι} {α β : Type}
    {P : T.Domain → Prop} [DecidablePred P] {oa : OracleComp T α} {ob : α → OracleComp T β}
    (h1 : IsQueryBoundP oa P 0) (h2 : ∀ x ∈ support oa, IsQueryBoundP (ob x) P 0) :
    IsQueryBoundP (oa >>= ob) P 0 := by
  induction oa using OracleComp.inductionOn with
  | pure x => simpa using h2 x (by simp)
  | query_bind q k ih =>
      rw [bind_assoc, isQueryBoundP_query_bind_iff]; rw [isQueryBoundP_query_bind_iff] at h1
      have hNq : ¬ P q := h1.1.resolve_right (by pm_omega)
      simp only [hNq, ↓reduceIte] at h1 ⊢
      exact ⟨Or.inl not_false, fun a => ih a (h1.2 a) fun x hx => h2 x (by simp; exact ⟨a, hx⟩)⟩

/-- Game-only stage phases satisfy both `AllGameQueriesShortWhere` and `0` `MPrimGA` queries. -/
theorem ki_ramExec_short_and_zeroMPrim {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιG : Type} {G_out : OracleSpec ιG} [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    (hLaw : LawfulBitCodec G_out.Domain) {r w T Q S n_out : ℕ} {p : RAMProgram r}
    {ansG : G_out.Domain → ℕ} {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop} (hw0 : 0 < w) :
    ∀ (fuel : ℕ) (c : RAMCfg r),
      ramRunHaltsAt (MPrimGA ℓ Pt + G_out) w p T Q S (ansBudgetSum (mprimAnsBudget ℓ) ansG) memOK post fuel c →
      ramCanonQueriesWhere (MPrimGA ℓ Pt + G_out) w
        (kiOnlyGameQBufOK G_out n_out) p T (ansBudgetSum (mprimAnsBudget ℓ) ansG) fuel c →
      AllGameQueriesShortWhere (MPrimGA ℓ Pt) G_out (mprimAnsBudget ℓ) ansG n_out (fun _ => True)
        (ramExec (spec := MPrimGA ℓ Pt + G_out) w p T c) ∧
      ∀ (P : (unifSpec + specAnsAt (MPrimGA ℓ Pt + G_out) (ansBudgetSum (mprimAnsBudget ℓ) ansG)).Domain → Prop)
        [DecidablePred P],
        (∀ u, ¬ P (.inl u)) → (∀ gq, ¬ P (.inr (.inr gq))) →
        IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + G_out) (ansBudgetSum (mprimAnsBudget ℓ) ansG))
          (ramExec (spec := MPrimGA ℓ Pt + G_out) w p T c)) P 0 := by
  intro fuel
  induction fuel with
  | zero => intro _ hH; exact False.elim hH
  | succ fuel ih =>
      intro c hH hC
      have hTLt := ramRunHaltsAt_time_lt hH
      obtain ⟨hCHere, hCNext⟩ := hC; obtain ⟨_, _, _, _, _, hStep⟩ := hH
      rw [ramExec_step w p T c hTLt]
      have hStepBoth :
          AllGameQueriesShortWhere (MPrimGA ℓ Pt) G_out (mprimAnsBudget ℓ) ansG n_out (fun _ => True)
            (ramStepWithin (spec := MPrimGA ℓ Pt + G_out) w RAMMacros.none T p c) ∧
          ∀ (P : (unifSpec + specAnsAt (MPrimGA ℓ Pt + G_out) (ansBudgetSum (mprimAnsBudget ℓ) ansG)).Domain → Prop)
            [DecidablePred P],
            (∀ u, ¬ P (.inl u)) → (∀ gq, ¬ P (.inr (.inr gq))) →
            IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + G_out) (ansBudgetSum (mprimAnsBudget ℓ) ansG))
              (ramStepWithin (spec := MPrimGA ℓ Pt + G_out) w RAMMacros.none T p c)) P 0 := by
        unfold ramStepWithin
        rcases hp : p[c.pc]? with _ | ins
        · exact ⟨trivial, fun _ _ _ _ => isQueryBoundP_pure _ _ 0⟩
        · dsimp only; split_ifs with hPre
          · have hRaw :
                AllGameQueriesShortWhere (MPrimGA ℓ Pt) G_out (mprimAnsBudget ℓ) ansG n_out (fun _ => True)
                  (MainSecurity.ramStep (spec := MPrimGA ℓ Pt + G_out) w RAMMacros.none p c) ∧
                ∀ (P : (unifSpec + specAnsAt (MPrimGA ℓ Pt + G_out) (ansBudgetSum (mprimAnsBudget ℓ) ansG)).Domain → Prop)
                  [DecidablePred P],
                  (∀ u, ¬ P (.inl u)) → (∀ gq, ¬ P (.inr (.inr gq))) →
                  IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + G_out) (ansBudgetSum (mprimAnsBudget ℓ) ansG))
                    (MainSecurity.ramStep (spec := MPrimGA ℓ Pt + G_out) w RAMMacros.none p c)) P 0 := by
              unfold MainSecurity.ramStep; rw [hp]
              cases ins with
              | query ptr len outR outLen =>
                  dsimp only; split_ifs with hFitQ
                  · rcases hDec : BitCodec.decode (α := (MPrimGA ℓ Pt + G_out).Domain)
                        (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with _ | ⟨q_src, rem⟩
                    · exact ⟨trivial, fun _ _ _ _ => isQueryBoundP_pure _ _ 0⟩
                    · rw [hp] at hCHere; simp only [MainSecurity.ramInstrPreCost] at hPre
                      obtain ⟨gq, rfl, _, hGQLen, _⟩ := decode_of_kiOnlyGameQBufOK hLaw
                        (unpackWords_length hw0 c.data.mem (c.data.regs ptr) (c.data.regs len)) (hCHere (by pm_omega)) hDec
                      refine ⟨allGameQueriesShortWhere_bind ⟨trivial, hGQLen, fun _ _ => trivial⟩
                          (fun _ _ => by split_ifs <;> trivial),
                        fun P _ _ hPG => ?_⟩
                      rw [simulateQ_bind]
                      change IsQueryBoundP
                        ((Subtype.val <$> (liftM ((unifSpec + specAnsAt (MPrimGA ℓ Pt + G_out)
                          (ansBudgetSum (mprimAnsBudget ℓ) ansG)).query (.inr (.inr gq))) :
                          OracleComp _ _)) >>= _) P 0
                      rw [map_eq_bind_pure_comp, bind_assoc]; simp only [pure_bind, Function.comp_apply]
                      rw [isQueryBoundP_query_bind_iff]
                      simp only [hPG gq, not_false_eq_true, true_or, ↓reduceIte, true_and]
                      intro _; split_ifs <;> exact isQueryBoundP_pure _ _ 0
                  · exact ⟨trivial, fun _ _ _ _ => isQueryBoundP_pure _ _ 0⟩
              | rand _ _ =>
                  refine ⟨allGameQueriesShortWhere_bind (fun _ => trivial) (fun _ _ => by dsimp only; split_ifs <;> trivial),
                    fun P _ hPU _ => ?_⟩
                  rw [simulateQ_bind]
                  change IsQueryBoundP
                    ((liftM ((unifSpec + specAnsAt (MPrimGA ℓ Pt + G_out)
                      (ansBudgetSum (mprimAnsBudget ℓ) ansG)).query (.inl (c.data.regs _))) :
                      OracleComp _ _) >>= _) P 0
                  rw [isQueryBoundP_query_bind_iff]
                  simp only [hPU _, not_false_eq_true, true_or, ↓reduceIte, true_and]
                  intro _; split_ifs <;> exact isQueryBoundP_pure _ _ 0
              | halt _ _ =>
                  exact ⟨by dsimp only; split_ifs <;> trivial,
                    fun _ _ _ _ => by dsimp only; split_ifs <;> exact isQueryBoundP_pure _ _ 0⟩
              | «macro» _ _ _ _ _ =>
                  exact ⟨by dsimp only; split_ifs <;> simp [RAMMacros.none, AllGameQueriesShortWhere],
                    fun _ _ _ _ => by dsimp only; split_ifs <;> simp [RAMMacros.none, isQueryBoundP_pure]⟩
              | _ =>
                  exact ⟨by dsimp only; (try split_ifs) <;> trivial,
                    fun _ _ _ _ => by dsimp only; (try split_ifs) <;> (rw [simulateQ_pure]; exact isQueryBoundP_pure _ _ 0)⟩
            refine ⟨allGameQueriesShortWhere_bind hRaw.1 (fun s _ => by cases s <;> (dsimp only; try split_ifs) <;> trivial),
              fun P _ hPU hPG => ?_⟩
            rw [simulateQ_bind]
            exact isQueryBoundP_bind_zero (hRaw.2 P hPU hPG)
              fun s _ => by cases s <;> (dsimp only; try split_ifs) <;> exact isQueryBoundP_pure _ _ 0
          · exact ⟨trivial, fun _ _ _ _ => isQueryBoundP_pure _ _ 0⟩
      refine ⟨allGameQueriesShortWhere_bind hStepBoth.1 fun st hst => ?_,
        fun P _ hPU hPG => ?_⟩
      · cases st with
        | fault => exact False.elim (hStep .fault hst)
        | halt _ _ => trivial
        | next c' => exact (ih c' (hStep (.next c') hst) (hCNext (.next c') hst)).1
      · rw [simulateQ_bind]
        refine isQueryBoundP_bind_zero (hStepBoth.2 P hPU hPG) fun st hst => ?_
        cases st with
        | fault => exact False.elim (hStep .fault hst)
        | halt _ _ => exact isQueryBoundP_pure _ _ 0
        | next c' => exact (ih c' (hStep (.next c') hst) (hCNext (.next c') hst)).2 P hPU hPG

theorem ki_evalRAMPhase_zeroMPrim {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιG : Type} {G_out : OracleSpec ιG} [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    (hLaw : LawfulBitCodec G_out.Domain) {r w T Q S n_out : ℕ} {p : RAMProgram r}
    {ansG : G_out.Domain → ℕ} {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool} (hw0 : 0 < w)
    (hH : RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + G_out) w p T Q S (ansBudgetSum (mprimAnsBudget ℓ) ansG) memOK post snap bs)
    (hC : RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + G_out) w (kiOnlyGameQBufOK G_out n_out) p T
      (ansBudgetSum (mprimAnsBudget ℓ) ansG) snap bs)
    {P : (unifSpec + specAnsAt (MPrimGA ℓ Pt + G_out) (ansBudgetSum (mprimAnsBudget ℓ) ansG)).Domain → Prop}
    [DecidablePred P]
    (hPU : ∀ u, ¬ P (.inl u)) (hPG : ∀ gq, ¬ P (.inr (.inr gq))) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + G_out) (ansBudgetSum (mprimAnsBudget ℓ) ansG))
      (evalRAMPhase (spec := MPrimGA ℓ Pt + G_out) w RAMMacros.none p T snap bs)) P 0 := by
  obtain ⟨c₀, hLoad, hH₀⟩ := hH
  unfold evalRAMPhase; rw [ramRunPhase_eq_ramExec, hLoad]; dsimp only; rw [simulateQ_bind]
  exact isQueryBoundP_bind_zero
    ((ki_ramExec_short_and_zeroMPrim hLaw hw0 T c₀ hH₀ (hC c₀ hLoad)).2 P hPU hPG)
    fun o _ => by cases o <;> exact isQueryBoundP_pure _ _ 0

end KiInnerStack

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCore
