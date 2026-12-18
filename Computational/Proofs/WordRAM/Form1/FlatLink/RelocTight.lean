/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Link.BankedChainStages -- proof-setup: allow-public-import AdvSubWhere, Step1Spec, Step2Spec, step1AdvSub, step2AdvSubShared, BankGeom, rChain appear in public signatures
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import ProofLib.Solvers
meta import Lean

/-!
# Tight Site-Aware Relocation Bit Bounds (`RelocTight`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Sharpens the description-bit accounting of `RelocCallUnit2.relocCallUnit2` and
`BankedChainStages.{step1MkCode,step2MkCodeG}` from the loose `10000 * p.length` /
`11500 * p.length` upper bounds to exact site-aware linear bounds:

1. **Parametric (`relocCallUnit2_instrSum_le_param`):**
   for any `immB`, `pcB` bounding `natFieldBits bankBase`, `natFieldBits bankSize`, and
   `natFieldBits t` for PCs/indices `< endPC`,
   `bits ≤ (p.map ramInstrBits).sum + max 136 (51 + pcB) * p.length`
   `  + (617 + 3 * immB + 8 * pcB) * qSites.length`
   `  + (233 + immB + 2 * pcB) * hSites.length + (114 + pcB)`.
2. **Universal `< immCapC` (`2 ^ 195`) specialization (`relocCallUnit2_instrSum_le_sites_immCapC`):**
   `bits ≤ ramProgramBits p + 443 * p.length + 4929 * qSites.length + 1409 * hSites.length + 506`,
   a `~22.5×` improvement over `10000 * p.length` on compiled DSL reductions (`qSites + hSites ≪ p.length`),
   plus a site-free worst-case corollary `ramProgramBits p + 5372 * p.length + 506`.
3. **Low-PC (`< 2 ^ 40`) specialization (`relocCallUnit2_instrSum_le_sites_lowPC`):**
   `bits ≤ ramProgramBits p + 136 * p.length + 2449 * qSites.length + 789 * hSites.length + 196`
   (`~73×` improvement over `10000 * p.length`).
4. **Tight `step1MkCode` / `step2MkCodeG` bit bounds & `AdvSubWhere` wrappers:**
   `step1MkCode_instrBits_tight`, `step2MkCodeG_instrBits_tight`, `advSubWhere_withTightBits`,
   and `step1AdvSubTight`, tightening `AdvSubWhere.instrBitsBound` without modifying `BankedChainStages`.
5. **Shifted-`fA` `compileAdvUnit` bound (`compileAdvUnit_instrSum_le_shifted`):**
   proves `≤ 512 * (p_A.map ramInstrBits).sum + 456` for any register shift `shift ≤ 512` inside
   `Fin (linkRegs rChain (shift + r_A))`, supporting bank-`0..3` flat prologues.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight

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
open _root_.MainSecurity (BitCodec OracleRAMTransducer RAMInstr RAMProgram TwoStageRAMTransducer
  TransducerWireSpec natFieldBits natToBits ramInstrBits ramProgramBits)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (binTreeAux natFieldBits_le_of_lt_pow
  natFieldBits_mono natToBits_length_mono)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode fA fA_injective fR linkRegs
  natFieldBits_pos_two ramInstrBits_ge_six regALen regAOut regAPtr regOne regOutLen regRetIdx
  regSrcB regTmp1 regZero sysReg)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advDispFuel advDispLeaves advHaltSitesAux
  advQuerySitesAux compileAdvBodyAux compileAdvBodyAux_length compileAdvUnit compileHaltStub
  compileHaltStubs compileHaltStubs_length compileQueryStub compileQueryStubsAux
  compileQueryStubsAux_length mapCond)
open Computational.Proofs.WordRAM.Link.TransducerCompose (compileCallHStub compileCallHStubsAux
  compileCallQStub compileCallQStubsAux extractBoolBitCode extractBoolBitCode_length)
open Computational.Proofs.WordRAM.Link.BankedChainLink (RegSmall regSmall_sys)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom InstrSmallC ProgSmallC bankSz
  embStage extractBoolBitCode_progSmallC immCapC progSmallC_append rChain
  ramInstrBits_sum_le_of_progSmallC regSmall_fR_chain sBit sFuel1 sFuel2 sMode stageBank)
open Computational.Proofs.WordRAM.Link.BankedChainStep (AmbEnv PassAInMode StageInMode
  passAInCode passAInCode_progSmallC stageInCode stageInCode_progSmallC)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (callDispLeaves2 callInstrLen2 callOff2
  callOff2_le_sum compileCallBodyAux2 compileCallBodyAux2_length compileCallInstr2 relocCallUnit2)
open Computational.Proofs.WordRAM.Link.BankedChainStages (AdvSubWhere PhaseQSpec
  StageInSmall Step1Spec loadBoolForStageCode loadBoolForStageCode_length
  loadBoolForStageCode_progSmallC loadEmptyAtStageBankCode_length loadEmptyAtStageBankCode_progSmallC
  loadGQWordsAtStageBankCode loadGQWordsAtStageBankCode_length loadGQWordsAtStageBankCode_progSmallC
  passAInCode_length passAInCodeLen preExitCode_length preExitCode_progSmallC
  relocCallUnit2_stage_length sBank stageInCode_length stageInCodeLen stagePhaseRouterCode
  stagePhaseRouterCode_length stagePhaseRouterCode_progSmallC stageRawQBridgeAndRetCode_length
  stageRawQBridgeAndRetCode_progSmallC stageUnitLen2 step1AdvSub step1CodeLen step1MkCode
  step1PhaseDispPCs step1PhaseDispPCs_bounds step1PhaseDispPCs_length step1RawBridgeOff
  step2CodeLen step2MkCode step2MkCodeG step2PhaseDispPCs step2PhaseDispPCs_bounds
  step2PhaseDispPCs_length step2RawBridgeOff)

local notation:max "BitPair " S:arg => BitCodec (Sigma (OracleSpec.Range S))
local notation:max "sumBits " p:arg => List.sum (List.map ramInstrBits p)

/-! ## §1. Parametric Site-Aware Bit Bound for `relocCallUnit2` -/

section RelocCallUnit2Tight

theorem natFieldBits_of_regSmall {r : ℕ} {rg : Fin r} (h : RegSmall rg = true) :
    natFieldBits rg.val ≤ 26 := by
  simp only [RegSmall, decide_eq_true_eq] at h
  exact le_trans (natFieldBits_le_of_lt_pow h) (by decide)

theorem advQuerySitesAux_len_shift {r₀ : ℕ} :
    ∀ (pc₁ pc₂ : ℕ) (ys : List (RAMInstr r₀)),
      (advQuerySitesAux pc₁ ys).length = (advQuerySitesAux pc₂ ys).length
  | _, _, [] => rfl
  | pc₁, pc₂, y :: rest => by
      have ih := advQuerySitesAux_len_shift (pc₁ + 1) (pc₂ + 1) rest
      cases y <;> simp [advQuerySitesAux, ih]

theorem advHaltSitesAux_len_shift {r₀ : ℕ} :
    ∀ (pc₁ pc₂ : ℕ) (ys : List (RAMInstr r₀)),
      (advHaltSitesAux pc₁ ys).length = (advHaltSitesAux pc₂ ys).length
  | _, _, [] => rfl
  | pc₁, pc₂, y :: rest => by
      have ih := advHaltSitesAux_len_shift (pc₁ + 1) (pc₂ + 1) rest
      cases y <;> simp [advHaltSitesAux, ih]

private theorem compileCallQStub_instrSum_le {r₀ r_R r_A : ℕ}
    (emb : Fin r₀ → Fin r_R)
    (hReg : ∀ i : Fin r₀, RegSmall (fR (r_A := r_A) (emb i)) = true)
    (immB pcB bankBase bankSize qCallPC off k : ℕ)
    (hBank : natFieldBits bankBase ≤ immB) (hBankSz : natFieldBits bankSize ≤ immB)
    (hOff4 : natFieldBits (off + 4) ≤ pcB) (hOff8 : natFieldBits (off + 8) ≤ pcB)
    (hOff9 : natFieldBits (off + 9) ≤ pcB) (hK : natFieldBits k ≤ pcB)
    (hQC : natFieldBits qCallPC ≤ pcB)
    (site : ℕ × Fin r₀ × Fin r₀ × Fin r₀ × Fin r₀) :
    ((compileCallQStub (r_A := r_A) emb bankBase bankSize qCallPC off k site).map
        ramInstrBits).sum ≤ 470 + 3 * immB + 5 * pcB := by
  rcases site with ⟨_, ptr, len, outR, _⟩
  have hSys : ∀ (k : ℕ) (hk : k < 22),
      natFieldBits (sysReg (r_R := r_R) (r_A := r_A) k hk).val ≤ 26 :=
    fun _ hk => natFieldBits_of_regSmall (regSmall_sys hk)
  have hAP := hSys 10 (by decide); have hAL := hSys 11 (by decide)
  have hAO := hSys 12 (by decide); have hRT := hSys 13 (by decide)
  have hT1 := hSys 16 (by decide); have hZ := hSys 0 (by decide)
  have hP := natFieldBits_of_regSmall (hReg ptr)
  have hL := natFieldBits_of_regSmall (hReg len)
  have hO := natFieldBits_of_regSmall (hReg outR)
  simp only [compileCallQStub, regAPtr, regALen, regAOut, regRetIdx, regTmp1, regZero,
    List.map, List.sum_cons, List.sum_nil, ramInstrBits]
  pm_omega

theorem compileCallQStubsAux_instrSum_le {r₀ r_R r_A : ℕ}
    (emb : Fin r₀ → Fin r_R) (hReg : ∀ i : Fin r₀, RegSmall (fR (r_A := r_A) (emb i)) = true)
    (immB pcB bankBase bankSize qCallPC endPC : ℕ)
    (hBank : natFieldBits bankBase ≤ immB) (hBankSz : natFieldBits bankSize ≤ immB)
    (hQC : natFieldBits qCallPC ≤ pcB) (hPC : ∀ t < endPC, natFieldBits t ≤ pcB) :
    ∀ (off k₀ : ℕ) (sites : List (ℕ × Fin r₀ × Fin r₀ × Fin r₀ × Fin r₀)),
      off + 11 * sites.length ≤ endPC → k₀ + sites.length ≤ endPC →
      sumBits (compileCallQStubsAux (r_A := r_A) emb bankBase bankSize qCallPC off k₀ sites) ≤
        (470 + 3 * immB + 5 * pcB) * sites.length
  | _, _, [], _, _ => by simp [compileCallQStubsAux]
  | off, k₀, site :: rest, hOff, hK => by
      simp only [List.length_cons] at hOff hK
      have hHead := compileCallQStub_instrSum_le emb hReg immB pcB bankBase bankSize qCallPC off k₀
        hBank hBankSz (hPC _ (by pm_omega)) (hPC _ (by pm_omega)) (hPC _ (by pm_omega))
        (hPC _ (by pm_omega)) hQC site
      have hTail := compileCallQStubsAux_instrSum_le emb hReg immB pcB bankBase bankSize qCallPC
        endPC hBank hBankSz hQC hPC (off + 11) (k₀ + 1) rest (by pm_omega) (by pm_omega)
      simp only [compileCallQStubsAux, List.length_cons, Nat.mul_succ]; list_sum_solve

private theorem compileCallHStub_instrSum_le {r₀ r_R r_A : ℕ}
    (emb : Fin r₀ → Fin r_R) (hReg : ∀ i : Fin r₀, RegSmall (fR (r_A := r_A) (emb i)) = true)
    (immB pcB bankBase exitPC off : ℕ) (hBank : natFieldBits bankBase ≤ immB)
    (hOff4 : natFieldBits (off + 4) ≤ pcB) (hEx : natFieldBits exitPC ≤ pcB)
    (site : ℕ × Fin r₀ × Fin r₀) :
    sumBits (compileCallHStub (r_A := r_A) emb bankBase exitPC off site) ≤
      233 + immB + 2 * pcB := by
  rcases site with ⟨_, ptr, len⟩
  have hSys : ∀ (k : ℕ) (hk : k < 22),
      natFieldBits (sysReg (r_R := r_R) (r_A := r_A) k hk).val ≤ 26 :=
    fun _ hk => natFieldBits_of_regSmall (regSmall_sys hk)
  have := hSys 10 (by decide); have := hSys 11 (by decide); have := hSys 0 (by decide)
  have := natFieldBits_of_regSmall (hReg ptr); have := natFieldBits_of_regSmall (hReg len)
  simp only [compileCallHStub, regAPtr, regALen, regZero, List.map, List.sum_cons, List.sum_nil,
    ramInstrBits]; pm_omega

theorem compileCallHStubsAux_instrSum_le {r₀ r_R r_A : ℕ}
    (emb : Fin r₀ → Fin r_R) (hReg : ∀ i : Fin r₀, RegSmall (fR (r_A := r_A) (emb i)) = true)
    (immB pcB bankBase exitPC endPC : ℕ) (hBank : natFieldBits bankBase ≤ immB)
    (hEx : natFieldBits exitPC ≤ pcB) (hPC : ∀ t < endPC, natFieldBits t ≤ pcB) :
    ∀ (off : ℕ) (sites : List (ℕ × Fin r₀ × Fin r₀)), off + 5 * sites.length ≤ endPC →
      sumBits (compileCallHStubsAux (r_A := r_A) emb bankBase exitPC off sites) ≤
        (233 + immB + 2 * pcB) * sites.length
  | _, [], _ => by simp [compileCallHStubsAux]
  | off, site :: rest, hOff => by
      simp only [List.length_cons] at hOff
      have hHead := compileCallHStub_instrSum_le emb hReg immB pcB bankBase exitPC off
        hBank (hPC _ (by pm_omega)) hEx site
      have hTail := compileCallHStubsAux_instrSum_le emb hReg immB pcB bankBase exitPC endPC
        hBank hEx hPC (off + 5) rest (by pm_omega)
      simp only [compileCallHStubsAux, List.length_cons, Nat.mul_succ]; list_sum_solve

private theorem binTreeAux_instrSum_weighted {r : ℕ}
    (regRet regTmp regVal : Fin r) (endPC headC : ℕ)
    (P : Fin r × ℕ → Prop) (wLeaf : Fin r × ℕ → ℕ)
    (hHeadB : ∀ mid leftPC, mid < endPC → leftPC < endPC →
      (([RAMInstr.const regTmp mid, .branch (.lt regRet regTmp) leftPC]).map ramInstrBits).sum ≤ headC)
    (hLeaf1 : ∀ l, P l →
      (([RAMInstr.copy l.1 regVal, .jump l.2]).map ramInstrBits).sum + headC ≤ wLeaf l)
    (hFuel0 : ∀ l₁ l₂,
      (([RAMInstr.const regTmp 0, .«macro» 0 regTmp regTmp regTmp regTmp]).map ramInstrBits).sum +
        headC ≤ wLeaf l₁ + wLeaf l₂) :
    ∀ (fuel idxBase basePC : ℕ) (leaves : List (Fin r × ℕ)),
      leaves ≠ [] → idxBase + leaves.length ≤ endPC →
      basePC + (binTreeAux regRet regTmp regVal fuel idxBase basePC leaves).length ≤ endPC →
      (∀ l ∈ leaves, P l) →
      ((binTreeAux regRet regTmp regVal fuel idxBase basePC leaves).map ramInstrBits).sum + headC ≤
        (leaves.map wLeaf).sum
  | _, _, _, [], hne, _, _, _ => absurd rfl hne
  | _, _, _, [(outR, retPC)], _, _, _, hL => by
      simpa [binTreeAux] using hLeaf1 (outR, retPC) (hL (outR, retPC) (List.mem_singleton_self _))
  | 0, _, _, l₁ :: l₂ :: rest, _, _, _, _ => by
      have h0 := hFuel0 l₁ l₂
      simp only [binTreeAux, List.map_cons, List.sum_cons] at h0 ⊢
      pm_omega
  | fuel + 1, idxBase, basePC, l₁ :: l₂ :: rest, _, hIdx, hEnd, hL => by
      let leaves := l₁ :: l₂ :: rest
      let m := leaves.length / 2
      have hm_pos : 1 ≤ m := by simp [m, leaves]; pm_omega
      have hm_lt : m < leaves.length := by simp [m, leaves]; pm_omega
      have hneR : leaves.drop m ≠ [] := by
        intro h; have := congrArg List.length h; simp [List.length_drop] at this; pm_omega
      have hneL : leaves.take m ≠ [] := by
        intro h; have := congrArg List.length h
        rw [List.length_take_of_le (Nat.le_of_lt hm_lt)] at this; simp at this; pm_omega
      let codeR := binTreeAux regRet regTmp regVal fuel (idxBase + m) (basePC + 2) (leaves.drop m)
      let leftPC := basePC + 2 + codeR.length
      let codeL := binTreeAux regRet regTmp regVal fuel idxBase leftPC (leaves.take m)
      have hUnf : binTreeAux regRet regTmp regVal (fuel + 1) idxBase basePC leaves =
          [.const regTmp (idxBase + m), .branch (.lt regRet regTmp) leftPC] ++ codeR ++ codeL := rfl
      have hLenUnf : (binTreeAux regRet regTmp regVal (fuel + 1) idxBase basePC leaves).length =
          2 + codeR.length + codeL.length := by rw [hUnf]; simp [List.length_append]; pm_omega
      have hCodeLPos : 1 ≤ codeL.length := by
        cases hCL : leaves.take m with
        | nil => exact absurd hCL hneL
        | cons x xs =>
            cases xs with
            | nil => rcases x with ⟨o, rp⟩; simp [codeL, hCL, binTreeAux]
            | cons y ys => cases fuel <;> simp [codeL, hCL, binTreeAux]
      have hEnd' : basePC + (2 + codeR.length + codeL.length) ≤ endPC := by rw [← hLenUnf]; exact hEnd
      have hIdx' : idxBase + leaves.length ≤ endPC := hIdx
      have hBR := binTreeAux_instrSum_weighted regRet regTmp regVal endPC headC P wLeaf hHeadB hLeaf1 hFuel0
        fuel (idxBase + m) (basePC + 2) (leaves.drop m) hneR (by rw [List.length_drop]; pm_omega)
        (by change basePC + 2 + codeR.length ≤ endPC; pm_omega)
        (fun l hl => hL l (List.mem_of_mem_drop hl))
      have hBL := binTreeAux_instrSum_weighted regRet regTmp regVal endPC headC P wLeaf hHeadB hLeaf1 hFuel0
        fuel idxBase leftPC (leaves.take m) hneL
        (by rw [List.length_take_of_le (Nat.le_of_lt hm_lt)]; pm_omega)
        (by change leftPC + codeL.length ≤ endPC; dsimp only [leftPC]; pm_omega)
        (fun l hl => hL l (List.mem_of_mem_take hl))
      have hHead := hHeadB (idxBase + m) leftPC (by pm_omega) (by dsimp only [leftPC]; pm_omega)
      have hSumSplit : (leaves.map wLeaf).sum =
          ((leaves.take m).map wLeaf).sum + ((leaves.drop m).map wLeaf).sum := by
        conv_lhs => rw [← List.take_append_drop m leaves, List.map_append, List.sum_append]
      change ((binTreeAux regRet regTmp regVal (fuel + 1) idxBase basePC leaves).map
          ramInstrBits).sum + headC ≤ (leaves.map wLeaf).sum
      rw [hUnf, hSumSplit]; simp only [List.map_append, List.sum_append]
      change (codeR.map ramInstrBits).sum + headC ≤ ((leaves.drop m).map wLeaf).sum at hBR
      change (codeL.map ramInstrBits).sum + headC ≤ ((leaves.take m).map wLeaf).sum at hBL
      pm_omega

theorem binTreeAux_instrSum_le_param {r : ℕ}
    (regRet regTmp regVal : Fin r)
    (hRet : RegSmall regRet = true) (hTmp : RegSmall regTmp = true) (hVal : RegSmall regVal = true)
    (pcB endPC : ℕ) (hPC : ∀ t < endPC, natFieldBits t ≤ pcB)
    (fuel idxBase basePC : ℕ) (leaves : List (Fin r × ℕ))
    (hIdx : idxBase + leaves.length ≤ endPC)
    (hEnd : basePC + (binTreeAux regRet regTmp regVal fuel idxBase basePC leaves).length ≤ endPC)
    (hL : ∀ l ∈ leaves, RegSmall l.1 = true ∧ natFieldBits l.2 ≤ pcB) :
    ((binTreeAux regRet regTmp regVal fuel idxBase basePC leaves).map ramInstrBits).sum ≤
      (147 + 3 * pcB) * leaves.length + 110 := by
  have hRt := natFieldBits_of_regSmall hRet
  have hTm := natFieldBits_of_regSmall hTmp
  have hVl := natFieldBits_of_regSmall hVal
  have h0 : natFieldBits 0 ≤ 2 := natFieldBits_le_of_lt_pow (k := 0) Nat.one_pos
  cases leaves with
  | nil =>
      simp only [binTreeAux, List.map, List.sum_cons, List.sum_nil, List.length_nil,
        Nat.mul_zero, Nat.zero_add, ramInstrBits]; pm_omega
  | cons hd tl =>
      have h := binTreeAux_instrSum_weighted regRet regTmp regVal endPC (87 + 2 * pcB)
        (fun l => RegSmall l.1 = true ∧ natFieldBits l.2 ≤ pcB) (fun _ => 147 + 3 * pcB)
        (fun mid lpc hm hl => by
          have := hPC mid hm; have := hPC lpc hl
          simp only [List.map, List.sum_cons, List.sum_nil, ramInstrBits]; pm_omega)
        (fun l ⟨hOR, hRP⟩ => by
          have := natFieldBits_of_regSmall hOR
          simp only [List.map, List.sum_cons, List.sum_nil, ramInstrBits]; pm_omega)
        (fun _ _ => by simp only [List.map, List.sum_cons, List.sum_nil, ramInstrBits]; pm_omega)
        fuel idxBase basePC (hd :: tl) (List.cons_ne_nil _ _) hIdx hEnd hL
      have hMapSum : ((hd :: tl).map (fun _ => 147 + 3 * pcB)).sum =
          (147 + 3 * pcB) * (hd :: tl).length := by
        rw [List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_comm]
      rw [hMapSum] at h; pm_omega

/-- **Parametric site-aware description-bit bound for `relocCallUnit2`:**
bounds every instruction of `compileCallBodyAux2`, `compileCallQStubsAux`, `compileCallHStubsAux`,
and `binTreeAux` separately in terms of `immB` (bound on `natFieldBits bankBase` / `bankSize`) and
`pcB` (bound on `natFieldBits t` for PCs and query-site indices `< endPC`). -/
theorem relocCallUnit2_instrSum_le_param {r₀ r_R r_A : ℕ}
    (emb : Fin r₀ → Fin r_R)
    (bankReg : Fin (linkRegs r_R r_A))
    (bankBase bankSize basePC qCallPC exitPC faultPC immB pcB endPC : ℕ) (p : RAMProgram r₀)
    (hReg : ∀ i : Fin r₀, RegSmall (fR (r_A := r_A) (emb i)) = true)
    (hBankReg : RegSmall bankReg = true)
    (hBank : natFieldBits bankBase ≤ immB) (hBankSz : natFieldBits bankSize ≤ immB)
    (hEnd : basePC + (relocCallUnit2 (r_A := r_A) emb bankReg bankBase bankSize basePC qCallPC
      exitPC faultPC p).length ≤ endPC)
    (hQC : natFieldBits qCallPC ≤ pcB) (hEx : natFieldBits exitPC ≤ pcB)
    (hFl : natFieldBits faultPC ≤ pcB) (hPC : ∀ t < endPC, natFieldBits t ≤ pcB) :
    ((relocCallUnit2 (r_A := r_A) emb bankReg bankBase bankSize basePC qCallPC exitPC faultPC p).map
        ramInstrBits).sum ≤
      (p.map ramInstrBits).sum + max 136 (51 + pcB) * p.length +
        (617 + 3 * immB + 8 * pcB) * (advQuerySitesAux 0 p).length +
        (233 + immB + 2 * pcB) * (advHaltSitesAux 0 p).length + (114 + pcB) := by
  let qSites := advQuerySitesAux 0 p
  let hSites := advHaltSitesAux 0 p
  let qStubsBase := basePC + (p.map callInstrLen2).sum + 1
  let hStubsBase := qStubsBase + 11 * qSites.length
  let dispBase := hStubsBase + 5 * hSites.length
  let leaves := callDispLeaves2 (r_A := r_A) emb basePC p qSites
  have hLenEq : (relocCallUnit2 (r_A := r_A) emb bankReg bankBase bankSize basePC qCallPC exitPC
      faultPC p).length =
      ((p.map callInstrLen2).sum + 1) + 11 * qSites.length + 5 * hSites.length +
        (binTreeAux regRetIdx regTmp1 regOutLen (advDispFuel qSites.length) 0 dispBase
          leaves).length := by
    simp [relocCallUnit2, qSites, hSites, qStubsBase, hStubsBase, dispBase, leaves]; pm_omega
  rw [hLenEq] at hEnd
  have hT1 : natFieldBits (regTmp1 (r_R := r_R) (r_A := r_A)).val ≤ 26 :=
    natFieldBits_of_regSmall (regSmall_sys (by decide))
  have hBk := natFieldBits_of_regSmall hBankReg
  have hRegB : ∀ i : Fin r₀, natFieldBits (fR (r_A := r_A) (emb i)).val ≤ 26 :=
    fun i => natFieldBits_of_regSmall (hReg i)
  have hBody : ∀ (qOrd hOrd : ℕ) (xs : List (RAMInstr r₀)),
      qStubsBase + 11 * (qOrd + (advQuerySitesAux 0 xs).length) ≤ hStubsBase →
      hStubsBase + 5 * (hOrd + (advHaltSitesAux 0 xs).length) ≤ dispBase →
      ((compileCallBodyAux2 (r_A := r_A) emb bankReg basePC qStubsBase hStubsBase faultPC p
          qOrd hOrd xs).map ramInstrBits).sum ≤
        (xs.map ramInstrBits).sum + max 136 (51 + pcB) * xs.length + (4 + pcB) := by
    intro qOrd hOrd xs
    induction xs generalizing qOrd hOrd with
    | nil =>
        intro _ _
        simp only [compileCallBodyAux2, List.map, List.sum_cons, List.sum_nil, List.length_nil,
          Nat.mul_zero, ramInstrBits]
        pm_omega
    | cons instr rest ih =>
        intro hQB hHB
        have hSafeB : ∀ t, natFieldBits (if t < p.length then basePC + callOff2 p t else faultPC) ≤ pcB := by
          intro t; split_ifs with ht
          · have hco := callOff2_le_sum p t; exact hPC _ (by pm_omega)
          · exact hFl
        have h6 := ramInstrBits_ge_six instr
        let qOrd' := match instr with | .query _ _ _ _ => qOrd + 1 | _ => qOrd
        let hOrd' := match instr with | .halt _ _ => hOrd + 1 | _ => hOrd
        have ih' := ih qOrd' hOrd'
          (by have := advQuerySitesAux_len_shift (0 + 1) 0 rest
              cases instr <;> simp only [qOrd', advQuerySitesAux, List.length_cons] at hQB ⊢ <;> pm_omega)
          (by have := advHaltSitesAux_len_shift (0 + 1) 0 rest
              cases instr <;> simp only [hOrd', advHaltSitesAux, List.length_cons] at hHB ⊢ <;> pm_omega)
        have hIns : sumBits (compileCallInstr2 (r_A := r_A) emb bankReg basePC qStubsBase hStubsBase
            faultPC p qOrd hOrd instr) ≤ ramInstrBits instr + max 136 (51 + pcB) := by
          cases instr with
          | const d _ => have := hRegB d; simp only [compileCallInstr2, List.map, List.sum_cons, List.sum_nil, ramInstrBits] at h6 ⊢; pm_omega
          | copy d s | load d s | store d s | rand d s =>
              have := hRegB d; have := hRegB s; simp only [compileCallInstr2, List.map, List.sum_cons, List.sum_nil, ramInstrBits] at h6 ⊢; pm_omega
          | bin _ d j₁ j₂ =>
              have := hRegB d; have := hRegB j₁; have := hRegB j₂; simp only [compileCallInstr2, List.map, List.sum_cons, List.sum_nil, ramInstrBits] at h6 ⊢; pm_omega
          | jump t =>
              have := hSafeB t; simp only [compileCallInstr2, List.map, List.sum_cons, List.sum_nil, ramInstrBits] at h6 ⊢; pm_omega
          | branch cnd t =>
              have := hSafeB t
              cases cnd with
              | eq i j | lt i j =>
                  have := hRegB i; have := hRegB j; simp only [compileCallInstr2, mapCond, List.map, List.sum_cons, List.sum_nil, ramInstrBits] at h6 ⊢; pm_omega
          | «macro» _ _ _ _ _ => simp only [compileCallInstr2, List.map, List.sum_cons, List.sum_nil, ramInstrBits] at h6 ⊢; pm_omega
          | query _ _ _ _ =>
              simp only [advQuerySitesAux, advQuerySitesAux_len_shift 1 0 rest, List.length_cons] at hQB
              have := hPC (qStubsBase + 11 * qOrd) (by pm_omega)
              simp only [compileCallInstr2, List.map, List.sum_cons, List.sum_nil, ramInstrBits] at h6 ⊢; pm_omega
          | halt _ _ =>
              simp only [advHaltSitesAux, advHaltSitesAux_len_shift 1 0 rest, List.length_cons] at hHB
              have := hPC (hStubsBase + 5 * hOrd) (by pm_omega)
              simp only [compileCallInstr2, List.map, List.sum_cons, List.sum_nil, ramInstrBits] at h6 ⊢; pm_omega
        simp only [compileCallBodyAux2, List.map_append, List.sum_append, List.map_cons,
          List.sum_cons, List.length_cons, Nat.mul_succ]
        cases instr <;> (dsimp only [qOrd', hOrd'] at ih' ⊢; pm_omega)
  have hB0 := hBody 0 0 p (by simp [qStubsBase, hStubsBase, qSites])
    (by simp [hStubsBase, dispBase, hSites])
  have hQS := compileCallQStubsAux_instrSum_le emb hReg immB pcB bankBase bankSize qCallPC endPC
    hBank hBankSz hQC hPC qStubsBase 0 qSites (by pm_omega) (by pm_omega)
  have hHS := compileCallHStubsAux_instrSum_le emb hReg immB pcB bankBase exitPC endPC
    hBank hEx hPC hStubsBase hSites (by pm_omega)
  have hLeavesLen : leaves.length = qSites.length := by simp [leaves, callDispLeaves2]
  have hLeavesOK : ∀ l ∈ leaves, RegSmall l.1 = true ∧ natFieldBits l.2 ≤ pcB := by
    intro l hl
    dsimp only [leaves, callDispLeaves2] at hl
    obtain ⟨⟨pc, _, _, _, outLen⟩, _, rfl⟩ := List.mem_map.1 hl
    exact ⟨hReg outLen, hPC _ (by have := callOff2_le_sum p (pc + 1); dsimp only; pm_omega)⟩
  have hBT := binTreeAux_instrSum_le_param regRetIdx regTmp1 regOutLen
    (regSmall_sys (k := 13) (by decide)) (regSmall_sys (k := 16) (by decide))
    (regSmall_sys (k := 15) (by decide)) pcB endPC hPC (advDispFuel qSites.length) 0 dispBase
    leaves (by rw [hLeavesLen]; pm_omega) (by pm_omega) hLeavesOK
  rw [hLeavesLen] at hBT
  have hQAdd : (470 + 3 * immB + 5 * pcB) * qSites.length + (147 + 3 * pcB) * qSites.length =
      (617 + 3 * immB + 8 * pcB) * qSites.length := by nat_ring
  dsimp only [relocCallUnit2]
  dsimp only [qSites, hSites, qStubsBase, hStubsBase, dispBase, leaves] at hB0 hQS hHS hBT hQAdd
  list_sum_solve

/-- Site-aware `< immCapC` (`2 ^ 195`) description-bit bound for a single `relocCallUnit2` phase. -/
@[expose] def relocPhaseBitsTight {r₀ : ℕ} (p : RAMProgram r₀) : ℕ :=
  ramProgramBits p + 443 * p.length +
    4929 * (advQuerySitesAux 0 p).length +
    1409 * (advHaltSitesAux 0 p).length + 506

/-- **Universal `< immCapC` site-aware `relocCallUnit2` bound:**
sharpens `RelocCallUnit2.relocCallUnit2_instrSum_le_len_immCapC` (`+ 10000 * len`) to
`+ 443 * len + 4929 * qSites + 1409 * hSites + 506`. -/
theorem relocCallUnit2_instrSum_le_sites_immCapC {r₀ r_R r_A : ℕ}
    (emb : Fin r₀ → Fin r_R) (bankReg : Fin (linkRegs r_R r_A))
    (bankBase bankSize basePC qCallPC exitPC faultPC : ℕ) (p : RAMProgram r₀)
    (hReg : ∀ i : Fin r₀, RegSmall (fR (r_A := r_A) (emb i)) = true)
    (hBankReg : RegSmall bankReg = true)
    (hBank : bankBase < immCapC) (hBankSz : bankSize < immCapC)
    (hEnd : basePC + (relocCallUnit2 (r_A := r_A) emb bankReg bankBase bankSize basePC qCallPC
      exitPC faultPC p).length < immCapC)
    (hQC : qCallPC < immCapC) (hEx : exitPC < immCapC) (hFl : faultPC < immCapC) :
    ((relocCallUnit2 (r_A := r_A) emb bankReg bankBase bankSize basePC qCallPC exitPC faultPC p).map
        ramInstrBits).sum ≤ relocPhaseBitsTight p := by
  have hImm : ∀ v, v < immCapC → natFieldBits v ≤ 392 := fun v hv => by
    unfold immCapC at hv; exact le_trans (natFieldBits_le_of_lt_pow hv) (by decide)
  have h := relocCallUnit2_instrSum_le_param emb bankReg bankBase bankSize basePC qCallPC exitPC
    faultPC 392 392 immCapC p hReg hBankReg (hImm _ hBank) (hImm _ hBankSz) (Nat.le_of_lt hEnd)
    (hImm _ hQC) (hImm _ hEx) (hImm _ hFl) hImm
  have hSumLe : (p.map ramInstrBits).sum ≤ ramProgramBits p := by unfold ramProgramBits; pm_omega
  dsimp only [relocPhaseBitsTight]
  have hMax : max 136 (51 + 392) = 443 := by decide
  rw [hMax] at h; pm_omega

/-- Combined tight `< immCapC` relocation bit budget for a 1-stage `OracleRAMTransducer`. -/
@[expose] def relocTransducer1BitsTight (R : OracleRAMTransducer) : ℕ :=
  relocPhaseBitsTight R.initP + relocPhaseBitsTight R.handleP + relocPhaseBitsTight R.finishP

/-- Combined tight `< immCapC` relocation bit budget for a 2-stage `TwoStageRAMTransducer`. -/
@[expose] def relocTransducer2BitsTight (R : TwoStageRAMTransducer) : ℕ :=
  relocPhaseBitsTight R.initP + relocPhaseBitsTight R.handlePreP +
    relocPhaseBitsTight R.resumeP + relocPhaseBitsTight R.handlePostP +
    relocPhaseBitsTight R.chDoneP + relocPhaseBitsTight R.finishP

end RelocCallUnit2Tight

/-! ## §2. Tight `step1MkCode` / `step2MkCodeG` Bit Bounds & `AdvSubWhere` Combinators -/

section StageBitsTight

theorem instrBits_append_le {r : ℕ} {p₁ p₂ : RAMProgram r} {b₁ b₂ : ℕ}
    (h₁ : (p₁.map ramInstrBits).sum ≤ b₁) (h₂ : (p₂.map ramInstrBits).sum ≤ b₂) :
    ((p₁ ++ p₂).map ramInstrBits).sum ≤ b₁ + b₂ := by
  list_sum_solve

private theorem stageUnit2_bits_le {r₀ r_A w slotWords basePC qCallPC exitPC faultPC : ℕ}
    (j : Fin 8) (hr₀ : r₀ ≤ 256) (G_geom : BankGeom w slotWords) (p : RAMProgram r₀)
    (hEnd : basePC + stageUnitLen2 r_A j hr₀ p < immCapC)
    (hQC : qCallPC < immCapC) (hEx : exitPC < immCapC) (hFl : faultPC < immCapC) :
    ((relocCallUnit2 (r_A := r_A) (embStage j hr₀) (sBank j) (stageBank w j) (bankSz w)
      basePC qCallPC exitPC faultPC p).map ramInstrBits).sum ≤ relocPhaseBitsTight p := by
  have hj8 := j.isLt
  exact relocCallUnit2_instrSum_le_sites_immCapC (r_A := r_A) (embStage j hr₀) (sBank j)
    (stageBank w j) (bankSz w) basePC qCallPC exitPC faultPC p (fun _ => regSmall_fR_chain _)
    (regSmall_fR_chain _) (G_geom.bank_lt_immCap (by pm_omega))
    (by simpa using G_geom.bank_lt_immCap (k := 1) (by decide))
    (by rwa [relocCallUnit2_stage_length]) hQC hEx hFl

private theorem stageIn_hdr_bits_le {r_A w slotWords basePC : ℕ}
    (j : Fin 8) (G_geom : BankGeom w slotWords) (inMode : StageInMode)
    (hdr : RAMProgram (linkRegs rChain r_A)) (hHdr : ProgSmallC hdr)
    (hEnd : basePC + stageInCodeLen w inMode + 10 < immCapC)
    (hInSmall : StageInSmall w slotWords inMode) :
    ((hdr ++ stageInCode (r_A := r_A) w slotWords j.val (stageBank w j) basePC inMode).map
      ramInstrBits).sum ≤ 500 * (hdr.length + stageInCodeLen w inMode) := by
  have hj8 := j.isLt
  have hBankEnd : stageBank w j + bankSz w < immCapC := by
    have h12 := G_geom.bank_lt_immCap (k := 12) (by decide)
    have hLe : stageBank w j + bankSz w ≤ 12 * bankSz w := by
      calc stageBank w j + bankSz w = (4 + j.val + 1) * bankSz w := by unfold stageBank; nat_ring
        _ ≤ 12 * bankSz w := by bound_solve
    pm_omega
  simpa only [List.length_append, stageInCode_length] using
    ramInstrBits_sum_le_of_progSmallC (progSmallC_append hHdr
      (stageInCode_progSmallC (r_A := r_A) (depth := j.val) (bankBase := stageBank w j)
        (basePC := basePC) G_geom (by pm_omega) inMode hBankEnd
        (by rw [stageInCode_length]; pm_omega) (by cases inMode <;> exact hInSmall)))

private theorem passAIn_jmp_bits_le {r_A w slotWords passPC tgtPC : ℕ}
    (j : Fin 8) (G_geom : BankGeom w slotWords) (paMode : PassAInMode)
    (hEnd : passPC + 30 < immCapC) (hTgt : tgtPC < immCapC) :
    ((passAInCode (r_A := r_A) w slotWords j.val passPC paMode ++ [RAMInstr.jump tgtPC]).map
      ramInstrBits).sum ≤ 500 * (passAInCodeLen paMode + 1) := by
  simpa [passAInCode_length] using
    ramInstrBits_sum_le_of_progSmallC (progSmallC_append (p₂ := [RAMInstr.jump tgtPC])
      (passAInCode_progSmallC (r_A := r_A) G_geom (d_sub := j.val) (by have := j.isLt; pm_omega) paMode
        (basePC := passPC) hEnd)
      (by simp [ProgSmallC, InstrSmallC, hTgt]))

private theorem loadGQWords_hdr_bits_le {r_A w slotWords basePC : ℕ}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (hdr : RAMProgram (linkRegs rChain r_A)) (hHdr : ProgSmallC hdr)
    (hEnd : basePC + 41 < immCapC) :
    ((hdr ++ loadGQWordsAtStageBankCode (r_A := r_A) w j basePC).map ramInstrBits).sum ≤
      500 * (hdr.length + 39) := by
  simpa only [List.length_append, loadGQWordsAtStageBankCode_length] using
    ramInstrBits_sum_le_of_progSmallC (progSmallC_append hHdr
      (loadGQWordsAtStageBankCode_progSmallC j basePC G_geom hEnd))

private theorem extractBool_loadBool_bits_le {r_A w slotWords basePC : ℕ}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (tail : RAMProgram (linkRegs rChain r_A)) (hTail : ProgSmallC tail)
    (hEnd : basePC + 6 < immCapC) :
    ((extractBoolBitCode (r_R := rChain) (r_A := r_A) (sBit j) basePC ++ tail ++
        loadBoolForStageCode w j).map ramInstrBits).sum ≤ 500 * (5 + tail.length + 4) := by
  have h := ramInstrBits_sum_le_of_progSmallC (progSmallC_append
    (progSmallC_append (extractBoolBitCode_progSmallC (r_A := r_A) (sBit j) basePC (regSmall_fR_chain _) (by pm_omega)) hTail)
    (loadBoolForStageCode_progSmallC j G_geom))
  simpa only [List.length_append, loadBoolForStageCode_length, extractBoolBitCode_length] using h

private theorem stageRouters3_progSmallC {r_A k₀ subC midPrimPC rawBridgePC : ℕ} (j : Fin 8)
    (hK : k₀ + 2 < immCapC) (hC : subC + k₀ + 2 < immCapC)
    (hMid : midPrimPC < immCapC) (hRaw : rawBridgePC < immCapC) :
    ProgSmallC (stagePhaseRouterCode (r_A := r_A) j k₀ (subC + k₀) midPrimPC rawBridgePC ++
      stagePhaseRouterCode j (k₀ + 1) (subC + (k₀ + 1)) midPrimPC rawBridgePC ++
      stagePhaseRouterCode j (k₀ + 2) (subC + (k₀ + 2)) midPrimPC rawBridgePC) :=
  progSmallC_append (progSmallC_append
    (stagePhaseRouterCode_progSmallC j k₀ (subC + k₀) midPrimPC rawBridgePC
      (by pm_omega) (by pm_omega) hMid hRaw)
    (stagePhaseRouterCode_progSmallC j (k₀ + 1) (subC + (k₀ + 1)) midPrimPC rawBridgePC
      (by pm_omega) (by pm_omega) hMid hRaw))
    (stagePhaseRouterCode_progSmallC j (k₀ + 2) (subC + (k₀ + 2)) midPrimPC rawBridgePC
      hK hC hMid hRaw)

/-- Tight site-aware instruction-bit bound for `BankedChainStages.step1MkCode`, replacing
`11500 * len` with `relocTransducer1BitsTight R`. -/
theorem step1MkCode_instrBits_tight {r_A w slotWords : ℕ} (j : Fin 8)
    (G_geom : BankGeom w slotWords)
    (subCodeLen subEntryOff subQRetOff subNumCallers subBitsBound : ℕ)
    (subMkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → RAMProgram (linkRegs rChain r_A))
    (hSubEntry : subEntryOff ≤ subCodeLen)
    (hSubQRet : subQRetOff ≤ subCodeLen)
    (hSubCallers : subNumCallers + 3 < immCapC)
    (hSubBits : ∀ b q h m f,
      b + subCodeLen + 10 < immCapC →
      q < immCapC → h < immCapC → m < immCapC → f < immCapC →
      ((subMkCode b q h m f).map ramInstrBits).sum ≤ subBitsBound)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (inMode : StageInMode) (paMode : PassAInMode) (qFuel : ℕ)
    (hQFSmall : qFuel < immCapC)
    (hInSmall : StageInSmall w slotWords inMode)
    (basePC qUpPC hDonePC midPrimPC faultPC : ℕ)
    (hEnd : basePC + step1CodeLen r_A j R hr₀ subCodeLen w inMode paMode + 10 < immCapC)
    (hQUp : qUpPC < immCapC) (hHD : hDonePC < immCapC)
    (hMid : midPrimPC < immCapC) (hFlt : faultPC < immCapC) :
    ((step1MkCode w slotWords j subCodeLen subEntryOff subQRetOff subNumCallers subMkCode
        R hr₀ inMode paMode qFuel basePC qUpPC hDonePC midPrimPC faultPC).map ramInstrBits).sum ≤
      subBitsBound + relocTransducer1BitsTight R +
        500 * stageInCodeLen w inMode + 500 * passAInCodeLen paMode + 125000 := by
  have hj8 := j.isLt
  have hBank : stageBank w j < immCapC := G_geom.bank_lt_immCap (by pm_omega)
  have hSm : ∀ k < 10, k < immCapC := fun k hk => lt_trans hk (by unfold immCapC; decide)
  have rsF1 : RegSmall (sFuel1 (r_A := r_A) j) = true := regSmall_fR_chain _
  have rsBk : RegSmall (sBank (r_A := r_A) j) = true := regSmall_fR_chain _
  have rsBit : RegSmall (sBit (r_A := r_A) j) = true := regSmall_fR_chain _
  unfold step1MkCode; dsimp only
  set uInit := stageUnitLen2 r_A j hr₀ R.initP
  set uHandle := stageUnitLen2 r_A j hr₀ R.handleP
  set uFin := stageUnitLen2 r_A j hr₀ R.finishP
  set stLen := stageInCodeLen w inMode
  set paLen := passAInCodeLen paMode
  set o1 := subCodeLen + 2 + stLen
  set o2 := o1 + uInit
  set o3 := o2 + paLen + 1
  set o4 := o3 + 41
  set o5 := o4 + uHandle
  set o6 := o5 + 6
  set o7 := o6 + 1
  set o8 := o7 + 4
  set o9 := o8 + uFin
  set o10 := o9 + 6
  set o11 := o10 + 6
  set o12 := o11 + 6
  have hEnd' : basePC + o12 + 158 + 10 < immCapC := by
    change basePC + (o12 + 158) + 10 < immCapC at hEnd; pm_omega
  have bLt : ∀ x, x ≤ basePC + o12 + 158 + 10 → x < immCapC := fun _ hx => lt_of_le_of_lt hx hEnd'
  have hMon : subCodeLen ≤ o1 ∧ o1 + uInit = o2 ∧ o2 + paLen + 1 = o3 ∧ o3 + 41 = o4 ∧
      o4 + uHandle = o5 ∧ o5 + 6 = o6 ∧ o6 + 1 = o7 ∧ o7 + 4 = o8 ∧ o8 + uFin = o9 ∧
      o9 + 18 = o12 := ⟨by pm_omega, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by pm_omega⟩
  have mkU := fun p b q e hb hq he =>
    stageUnit2_bits_le (r_A := r_A) j hr₀ G_geom p (basePC := b) (qCallPC := q)
      (exitPC := e) (faultPC := faultPC) (bLt _ hb) (bLt _ hq) he hFlt
  have hSub := hSubBits basePC (basePC + o3) (basePC + o5) midPrimPC faultPC
    (bLt _ (by pm_omega)) (bLt _ (by pm_omega)) (bLt _ (by pm_omega)) hMid hFlt
  have hG1 := stageIn_hdr_bits_le (r_A := r_A) (basePC := basePC + subCodeLen + 2) j G_geom inMode
    [.const (sFuel1 j) qFuel, .const (sBank j) (stageBank w j)]
    (by simp [ProgSmallC, InstrSmallC, rsF1, rsBk, hQFSmall, hBank]) (bLt _ (by pm_omega)) hInSmall
  have hUInit := mkU R.initP (basePC + o1) (basePC + o9) (basePC + o2)
    (by pm_omega) (by pm_omega) (bLt _ (by pm_omega))
  have hG2 := passAIn_jmp_bits_le (r_A := r_A) (passPC := basePC + o2)
    (tgtPC := basePC + subEntryOff) j G_geom paMode (bLt _ (by pm_omega)) (bLt _ (by pm_omega))
  have hG3 := loadGQWords_hdr_bits_le (r_A := r_A) (basePC := basePC + o3 + 2) j G_geom
    [.branch (.eq (sFuel1 j) regZero) (basePC + o6), .bin .sub (sFuel1 j) (sFuel1 j) regOne]
    (by simp [ProgSmallC, InstrSmallC, rsF1, regSmall_sys, bLt _ (by pm_omega : basePC + o6 ≤ _)])
    (bLt _ (by pm_omega))
  have hUHandle := mkU R.handleP (basePC + o4) (basePC + o10) (basePC + subQRetOff)
    (by pm_omega) (by pm_omega) (bLt _ (by pm_omega))
  have hG4 := extractBool_loadBool_bits_le (r_A := r_A) (basePC := basePC + o5) j G_geom
    [.jump (basePC + o7), .const (sBit j) 0]
    (by simp [ProgSmallC, InstrSmallC, rsBit, hSm 0 (by decide), bLt _ (by pm_omega : basePC + o7 ≤ _)])
    (bLt _ (by pm_omega))
  have hUFin := mkU R.finishP (basePC + o8) (basePC + o11) hDonePC (by pm_omega) (by pm_omega) hHD
  have hG5 := ramInstrBits_sum_le_of_progSmallC (by
    simpa only [Nat.zero_add, Nat.reduceAdd] using stageRouters3_progSmallC (r_A := r_A) (k₀ := 0)
      (subC := subNumCallers) (rawBridgePC := basePC + o12) j
      (hSm _ (by decide)) (by pm_omega) hMid (bLt _ (by pm_omega)))
  have hbPhDisp : ∀ t ∈ step1PhaseDispPCs (r_A := r_A) j R hr₀ subCodeLen w inMode paMode basePC, t < immCapC := fun t ht =>
    lt_of_le_of_lt (step1PhaseDispPCs_bounds j R hr₀ subCodeLen w inMode paMode basePC t ht).2
      (lt_trans (Nat.lt_add_of_pos_right (by decide)) hEnd)
  have hDispLen := step1PhaseDispPCs_length (r_A := r_A) j R hr₀ subCodeLen w inMode paMode basePC
  have hG6 := ramInstrBits_sum_le_of_progSmallC (r := linkRegs rChain r_A)
    (stageRawQBridgeAndRetCode_progSmallC j (basePC + o12) qUpPC
      (step1PhaseDispPCs (r_A := r_A) j R hr₀ subCodeLen w inMode paMode basePC) faultPC G_geom
      (by rw [hDispLen]; exact bLt _ (by pm_omega)) hQUp hFlt (by rw [hDispLen]; exact hSm 3 (by decide)) hbPhDisp)
  simp only [List.length_append, List.length_cons, List.length_nil, stagePhaseRouterCode_length,
    stageRawQBridgeAndRetCode_length, hDispLen] at hG1 hG2 hG3 hG4 hG5 hG6
  dsimp only [relocTransducer1BitsTight]
  clear hMon hEnd' bLt hbPhDisp hDispLen rsF1 rsBk rsBit hSm hBank hj8 mkU
  simp only [List.map_append, List.sum_append] at hG1 hG2 hG3 hG4 hG5 hG6 ⊢
  pm_omega

/-- Tight site-aware instruction-bit bound for `BankedChainStages.step2MkCodeG`, replacing
`11500 * len` with `relocTransducer2BitsTight R`. -/
theorem step2MkCodeG_instrBits_tight (sharedFuel : Bool) {r_A w slotWords : ℕ} (j : Fin 8)
    (G_geom : BankGeom w slotWords)
    (subCodeLen subEntryOff subQRetOff subNumCallers subBitsBound : ℕ)
    (subMkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → RAMProgram (linkRegs rChain r_A))
    (hSubEntry : subEntryOff ≤ subCodeLen)
    (hSubQRet : subQRetOff ≤ subCodeLen)
    (hSubCallers : subNumCallers + 6 < immCapC)
    (hSubBits : ∀ b q h m f,
      b + subCodeLen + 10 < immCapC →
      q < immCapC → h < immCapC → m < immCapC → f < immCapC →
      ((subMkCode b q h m f).map ramInstrBits).sum ≤ subBitsBound)
    (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (inMode : StageInMode) (paMode : PassAInMode) (qFuel₁ qFuel₂ : ℕ)
    (hQF1Small : qFuel₁ < immCapC) (hQF2Small : qFuel₂ < immCapC)
    (hInSmall : StageInSmall w slotWords inMode)
    (basePC qUpPC hDonePC midPrimPC faultPC : ℕ)
    (hEnd : basePC + step2CodeLen r_A j R hr₀ subCodeLen w inMode paMode + 10 < immCapC)
    (hQUp : qUpPC < immCapC) (hHD : hDonePC < immCapC)
    (hMid : midPrimPC < immCapC) (hFlt : faultPC < immCapC) :
    ((step2MkCodeG sharedFuel w slotWords j subCodeLen subEntryOff subQRetOff subNumCallers subMkCode
        R hr₀ inMode paMode qFuel₁ qFuel₂ basePC qUpPC hDonePC midPrimPC faultPC).map
          ramInstrBits).sum ≤
      subBitsBound + relocTransducer2BitsTight R +
        500 * stageInCodeLen w inMode + 500 * passAInCodeLen paMode + 200000 := by
  have hj8 := j.isLt
  have hBank : stageBank w j < immCapC := G_geom.bank_lt_immCap (by pm_omega)
  have hSm : ∀ k < 10, k < immCapC := fun k hk => lt_trans hk (by unfold immCapC; decide)
  have rsF1 : RegSmall (sFuel1 (r_A := r_A) j) = true := regSmall_fR_chain _
  have rsF2 : RegSmall (sFuel2 (r_A := r_A) j) = true := regSmall_fR_chain _
  have rsMd : RegSmall (sMode (r_A := r_A) j) = true := regSmall_fR_chain _
  have rsBk : RegSmall (sBank (r_A := r_A) j) = true := regSmall_fR_chain _
  have rsBit : RegSmall (sBit (r_A := r_A) j) = true := regSmall_fR_chain _
  have rsPF : RegSmall (if sharedFuel then sFuel1 (r_A := r_A) j else sFuel2 j) = true := by
    cases sharedFuel <;> simp [rsF1, rsF2]
  have hbPhDisp : ∀ t ∈ step2PhaseDispPCs (r_A := r_A) j R hr₀ subCodeLen w inMode paMode basePC, t < immCapC := fun t ht =>
    lt_of_le_of_lt (step2PhaseDispPCs_bounds j R hr₀ subCodeLen w inMode paMode basePC t ht).2
      (lt_trans (Nat.lt_add_of_pos_right (by decide)) hEnd)
  have hDispLen := step2PhaseDispPCs_length (r_A := r_A) j R hr₀ subCodeLen w inMode paMode basePC
  unfold step2MkCodeG; dsimp only
  set uInit := stageUnitLen2 r_A j hr₀ R.initP
  set uPre := stageUnitLen2 r_A j hr₀ R.handlePreP
  set uRes := stageUnitLen2 r_A j hr₀ R.resumeP
  set uPost := stageUnitLen2 r_A j hr₀ R.handlePostP
  set uCD := stageUnitLen2 r_A j hr₀ R.chDoneP
  set uFin := stageUnitLen2 r_A j hr₀ R.finishP
  set stLen := stageInCodeLen w inMode
  set paLen := passAInCodeLen paMode
  set o1 := subCodeLen + 4 + stLen
  set o2 := o1 + uInit
  set o3 := o2 + paLen + 1
  set o4 := o3 + 42
  set o5 := o4 + uPre
  set o6 := o5 + 34
  set o7 := o6 + 3
  set o8 := o7 + uRes
  set o9 := o8 + 41
  set o10 := o9 + uPost
  set o11 := o10 + 7
  set o12 := o10 + 9
  set o13 := o10 + 11
  set o14 := o13 + 4
  set o15 := o14 + uCD
  set o16 := o15 + 4
  set o17 := o16 + uFin
  set o18 := o17 + 6
  set o19 := o18 + 6
  set o20 := o19 + 6
  set o21 := o20 + 6
  set o22 := o21 + 6
  set o23 := o22 + 6
  have hEnd' : basePC + o23 + 164 + 10 < immCapC := by
    change basePC + (o23 + 164) + 10 < immCapC at hEnd; pm_omega
  have bLt : ∀ x, x ≤ basePC + o23 + 164 + 10 → x < immCapC := fun _ hx => lt_of_le_of_lt hx hEnd'
  have hMon : subCodeLen ≤ o1 ∧ o1 + uInit = o2 ∧ o2 + paLen + 1 = o3 ∧ o3 + 42 = o4 ∧
      o4 + uPre = o5 ∧ o5 + 34 = o6 ∧ o6 + 3 = o7 ∧ o7 + uRes = o8 ∧ o8 + 41 = o9 ∧
      o9 + uPost = o10 ∧ o10 + 11 = o13 ∧ o13 + 4 = o14 ∧ o14 + uCD = o15 ∧ o15 + 4 = o16 ∧
      o16 + uFin = o17 ∧ o17 + 36 = o23 :=
    ⟨by pm_omega, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by pm_omega⟩
  have mkU := fun p b q e hb hq he =>
    stageUnit2_bits_le (r_A := r_A) j hr₀ G_geom p (basePC := b) (qCallPC := q)
      (exitPC := e) (faultPC := faultPC) (bLt _ hb) (bLt _ hq) he hFlt
  have hSub := hSubBits basePC (basePC + o3) (basePC + o10) midPrimPC faultPC
    (bLt _ (by pm_omega)) (bLt _ (by pm_omega)) (bLt _ (by pm_omega)) hMid hFlt
  have hG1 := stageIn_hdr_bits_le (r_A := r_A) (basePC := basePC + subCodeLen + 4) j G_geom inMode
    [ .const (sFuel1 j) qFuel₁, .const (sFuel2 j) qFuel₂, .const (sMode j) 0, .const (sBank j) (stageBank w j) ]
    (by simp [ProgSmallC, InstrSmallC, rsF1, rsF2, rsMd, rsBk, hQF1Small, hQF2Small, hSm 0 (by decide), hBank])
    (bLt _ (by pm_omega)) hInSmall
  have hUInit := mkU R.initP (basePC + o1) (basePC + o17) (basePC + o2)
    (by pm_omega) (by pm_omega) (bLt _ (by pm_omega))
  have hG2 := passAIn_jmp_bits_le (r_A := r_A) (passPC := basePC + o2) (tgtPC := basePC + subEntryOff) j G_geom paMode
    (bLt _ (by pm_omega)) (bLt _ (by pm_omega))
  have hG3 := loadGQWords_hdr_bits_le (r_A := r_A) (basePC := basePC + o3 + 3) j G_geom
    [ .branch (.eq (sMode j) regOne) (basePC + o8), .branch (.eq (sFuel1 j) regZero) (basePC + o11),
      .bin .sub (sFuel1 j) (sFuel1 j) regOne ]
    (by simp [ProgSmallC, InstrSmallC, rsMd, rsF1, regSmall_sys, bLt _ (by pm_omega : basePC + o8 ≤ _),
        bLt _ (by pm_omega : basePC + o11 ≤ _)]) (bLt _ (by pm_omega))
  have hUPre := mkU R.handlePreP (basePC + o4) (basePC + o18) (basePC + o5)
    (by pm_omega) (by pm_omega) (bLt _ (by pm_omega))
  have hG4 := ramInstrBits_sum_le_of_progSmallC (r := linkRegs rChain r_A)
    (preExitCode_progSmallC j (basePC + o5) (basePC + subQRetOff) (basePC + o6)
      G_geom (bLt _ (by pm_omega)) (bLt _ (by pm_omega)) (bLt _ (by pm_omega)))
  have hG5 := ramInstrBits_sum_le_of_progSmallC (progSmallC_append
    (p₁ := [.const (sMode (r_A := r_A) j) 1]) (by simp [ProgSmallC, InstrSmallC, rsMd, hSm 1 (by decide)])
    (loadEmptyAtStageBankCode_progSmallC j G_geom))
  have hURes := mkU R.resumeP (basePC + o7) (basePC + o19) (basePC + subQRetOff)
    (by pm_omega) (by pm_omega) (bLt _ (by pm_omega))
  have hG6 := loadGQWords_hdr_bits_le (r_A := r_A) (basePC := basePC + o8 + 2) j G_geom
    [ .branch (.eq (if sharedFuel then sFuel1 j else sFuel2 j) regZero) (basePC + o12),
      .bin .sub (if sharedFuel then sFuel1 j else sFuel2 j) (if sharedFuel then sFuel1 j else sFuel2 j) regOne ]
    (by simp [ProgSmallC, InstrSmallC, rsPF, regSmall_sys, bLt _ (by pm_omega : basePC + o12 ≤ _)]) (bLt _ (by pm_omega))
  have hUPost := mkU R.handlePostP (basePC + o9) (basePC + o20) (basePC + subQRetOff)
    (by pm_omega) (by pm_omega) (bLt _ (by pm_omega))
  have hG7 := extractBool_loadBool_bits_le (r_A := r_A) (basePC := basePC + o10) j G_geom
    [ .branch (.eq (sMode j) regOne) (basePC + o15), .jump (basePC + o13), .const (sBit j) 0,
      .jump (basePC + o13), .const (sBit j) 0, .jump (basePC + o15) ]
    (by simp [ProgSmallC, InstrSmallC, rsMd, rsBit, regSmall_sys, hSm 0 (by decide), bLt _ (by pm_omega : basePC + o15 ≤ _),
        bLt _ (by pm_omega : basePC + o13 ≤ _)]) (bLt _ (by pm_omega))
  have hUCD := mkU R.chDoneP (basePC + o14) (basePC + o21) (basePC + o15)
    (by pm_omega) (by pm_omega) (bLt _ (by pm_omega))
  have hG8 := ramInstrBits_sum_le_of_progSmallC (r := linkRegs rChain r_A) (loadBoolForStageCode_progSmallC j G_geom)
  have hUFin := mkU R.finishP (basePC + o16) (basePC + o22) hDonePC (by pm_omega) (by pm_omega) hHD
  have hG9a := ramInstrBits_sum_le_of_progSmallC (by
    simpa only [Nat.zero_add, Nat.reduceAdd] using stageRouters3_progSmallC (r_A := r_A) (k₀ := 0)
      (subC := subNumCallers) (rawBridgePC := basePC + o23) j
      (hSm _ (by decide)) (by pm_omega) hMid (bLt _ (by pm_omega)))
  have hG9b := ramInstrBits_sum_le_of_progSmallC (by
    simpa only [Nat.reduceAdd] using stageRouters3_progSmallC (r_A := r_A) (k₀ := 3)
      (subC := subNumCallers) (rawBridgePC := basePC + o23) j
      (hSm _ (by decide)) (by pm_omega) hMid (bLt _ (by pm_omega)))
  have hG10 := ramInstrBits_sum_le_of_progSmallC (r := linkRegs rChain r_A)
    (stageRawQBridgeAndRetCode_progSmallC j (basePC + o23) qUpPC
      (step2PhaseDispPCs (r_A := r_A) j R hr₀ subCodeLen w inMode paMode basePC) faultPC G_geom
      (by rw [hDispLen]; exact bLt _ (by pm_omega)) hQUp hFlt (by rw [hDispLen]; exact hSm 6 (by decide)) hbPhDisp)
  simp only [List.length_append, List.length_cons, List.length_nil, preExitCode_length,
    loadEmptyAtStageBankCode_length, loadBoolForStageCode_length, stagePhaseRouterCode_length,
    stageRawQBridgeAndRetCode_length, hDispLen] at hG1 hG3 hG4 hG5 hG6 hG7 hG8 hG9a hG9b hG10
  dsimp only [relocTransducer2BitsTight]
  clear hMon hEnd' bLt hbPhDisp hDispLen rsF1 rsF2 rsMd rsBk rsBit rsPF hSm hBank hj8 mkU
  simp only [List.map_append, List.sum_append] at hG1 hG2 hG3 hG4 hG5 hG6 hG7 hG8 hG9a hG9b hG10 ⊢
  pm_omega

/-- Replace `AdvSubWhere.instrBitsBound` with any tighter certified bound, preserving every other
field (`comp`, `mkCode`, `exec`, `timeBudget`, `queryBudget`) definitionally. -/
@[expose] def advSubWhere_withTightBits {ιP ιA ιG ιOut : Type}
    {Prim : OracleSpec ιP} {Prim_amb : OracleSpec ιA} {G : OracleSpec ιG} {spec_out : OracleSpec ιOut}
    [BitCodec Prim.Domain] [BitPair Prim] [BitCodec Prim_amb.Domain] [BitPair Prim_amb]
    [BitCodec G.Domain] [BitPair G] [BitCodec spec_out.Domain] [BitPair spec_out]
    {bPrim : Prim.Domain → ℕ} {bAmb : Prim_amb.Domain → ℕ} {ansOut : spec_out.Domain → ℕ}
    {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP}
    {ansG : G.Domain → ℕ} {n_G : ℕ} {qPred : G.Domain → Prop} {aIn : Type} [BitCodec aIn]
    {r_A w slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop} {depth : ℕ}
    (sub : AdvSubWhere AE ansG n_G qPred aIn r_A w slotWords initP0 depth) (newBound : ℕ)
    (hNew : ∀ basePC qUpPC hDonePC midPrimPC faultPC,
      basePC + sub.codeLen + 10 < immCapC → qUpPC < immCapC → hDonePC < immCapC →
      midPrimPC < immCapC → faultPC < immCapC →
      sumBits (sub.mkCode basePC qUpPC hDonePC midPrimPC faultPC) ≤ newBound) :
    AdvSubWhere AE ansG n_G qPred aIn r_A w slotWords initP0 depth :=
  { sub with instrBitsBound := newBound, hInstrBits := hNew }

/-- Tight-description-budget wrapper around `BankedChainStages.step1AdvSub`: identical machine code
and execution semantics, with `instrBitsBound` sharpened to `sub.instrBitsBound +
relocTransducer1BitsTight R + 500 * stageInCodeLen w inMode + 500 * passAInCodeLen paMode + 125000`. -/
@[expose] def step1AdvSubTight {ιP ιA ιG ιW ιOut ιT : Type}
    {Prim : OracleSpec ιP} {Prim_amb : OracleSpec ιA} {G_in : OracleSpec ιG} {G_out : OracleSpec ιW}
    {spec_out : OracleSpec ιOut} {T : OracleSpec ιT}
    [BitCodec Prim.Domain] [BitPair Prim] [BitCodec Prim_amb.Domain] [BitPair Prim_amb]
    [BitCodec G_in.Domain] [BitPair G_in] [BitCodec G_out.Domain] [BitPair G_out]
    [BitCodec spec_out.Domain] [BitPair spec_out]
    {bPrim : Prim.Domain → ℕ} {bAmb : Prim_amb.Domain → ℕ} {ansOut : spec_out.Domain → ℕ}
    {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP}
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    {outIn In aIn : Type} [BitCodec outIn] [BitCodec aIn] {r_A w slotWords : ℕ}
    {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop} (j : Fin 8) (G_geom : BankGeom w slotWords)
    (sub : AdvSubWhere AE ansG_in n_in qPredIn aIn r_A w slotWords initP0 j.val)
    (hSubCallers : sub.numCallers + 3 < immCapC) (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TransducerWireSpec G_in (Prim + G_out) T In aIn Bool Bool) (outInLen : ℕ)
    (toIn : outIn → In) (inMode : StageInMode) (paMode : PassAInMode) (qFuel : ℕ)
    (Q_init Q_step Q_fin : PhaseQSpec) {Inv : ℕ → _root_.MainSecurity.RAMSnapshot R.r → Prop}
    (S : Step1Spec AE ansG_in n_in ansG_out n_out nAns_out qPredOut j G_geom sub R hr₀ ws outInLen
      toIn inMode paMode qFuel Q_init Q_step Q_fin Inv) :
    AdvSubWhere AE ansG_out n_out qPredOut outIn r_A w slotWords initP0 (j.val + 1) :=
  advSubWhere_withTightBits
    (step1AdvSub j G_geom sub hSubCallers R hr₀ ws outInLen toIn inMode paMode qFuel Q_init Q_step
      Q_fin S)
    (sub.instrBitsBound + relocTransducer1BitsTight R +
      500 * stageInCodeLen w inMode + 500 * passAInCodeLen paMode + 125000)
    (fun basePC qUpPC hDonePC midPrimPC faultPC hEnd hQUp hHD hMid hFlt =>
      step1MkCode_instrBits_tight j G_geom sub.codeLen sub.entryOff sub.qRetOff sub.numCallers
        sub.instrBitsBound sub.mkCode sub.hEntryOff sub.hQRetOff hSubCallers sub.hInstrBits R hr₀
        inMode paMode qFuel S.hQFuelSmall S.hInSmall basePC qUpPC hDonePC midPrimPC faultPC hEnd
        hQUp hHD hMid hFlt)

end StageBitsTight

/-! ## §3. Shifted-`fA` `compileAdvUnit` Bit Bound (`shift ≤ 512`) -/

section ShiftedAdvUnitBits

/-- Embed an adversary register `k : Fin r_A` into `Fin (linkRegs r_R (shift + r_A))` at offset
`shift` inside the `fA` pool. -/
@[expose] def fAShift {r_R shift r_A : ℕ} (k : Fin r_A) : Fin (linkRegs r_R (shift + r_A)) :=
  fA ⟨shift + k.val, by pm_omega⟩

theorem fAShift_injective {r_R shift r_A : ℕ} :
    Function.Injective (fAShift (r_R := r_R) (shift := shift) (r_A := r_A)) := by
  intro k₁ k₂ h
  have h1 := fA_injective h
  simp only [Fin.mk.injEq] at h1
  exact Fin.ext (by pm_omega)

theorem fAShift_val {r_R shift r_A : ℕ} (k : Fin r_A) :
    (fAShift (r_R := r_R) (shift := shift) (r_A := r_A) k).val = 22 + r_R + shift + k.val := by
  simp [fAShift, fA]
  pm_omega

private theorem natToBits_length_add_le (c k : ℕ) (hc : c < 2 ^ 12) :
    (natToBits (c + k)).length ≤ (natToBits k).length + 13 := by
  by_cases hk : k < 2 ^ 12
  · have hlt : c + k < 2 ^ 13 := by pm_omega
    have hL : (natToBits (c + k)).length ≤ 13 := by
      have := natFieldBits_le_of_lt_pow hlt
      unfold natFieldBits at this
      pm_omega
    pm_omega
  · have hle : c + k ≤ 2 * k := by pm_omega
    have hmono := natToBits_length_mono hle
    have h2 : (natToBits (2 * k)).length ≤ (natToBits k).length + 1 := by
      cases k with
      | zero => pm_omega
      | succ m =>
          have hEq : 2 * (m + 1) = (2 * m + 1) + 1 := by pm_omega
          have hDiv : (2 * m + 1 + 1) / 2 = m + 1 := by pm_omega
          have hStep : (natToBits (2 * (m + 1))).length = (natToBits (m + 1)).length + 1 := by
            rw [hEq, natToBits]
            simp only [List.length_cons, hDiv]
          pm_omega
    pm_omega

theorem natFieldBits_add_le_small {c : ℕ} (hc : c < 2 ^ 12) (k : ℕ) :
    natFieldBits (c + k) ≤ natFieldBits k + 26 := by
  unfold natFieldBits
  have := natToBits_length_add_le c k hc
  pm_omega

private theorem natFieldBits_fAShift_le {r_R shift r_A : ℕ} (hOff : 22 + r_R + shift < 2 ^ 12)
    (k : Fin r_A) :
    natFieldBits (fAShift (r_R := r_R) (shift := shift) (r_A := r_A) k).val ≤
      natFieldBits k.val + 26 := by
  rw [fAShift_val]
  exact natFieldBits_add_le_small hOff k.val

private theorem sysReg_lt_32 {r_R r_A : ℕ} (k : ℕ) (hk : k < 22) :
    (sysReg (r_R := r_R) (r_A := r_A) k hk).val < 2 ^ 5 := by
  simp [sysReg]; pm_omega

private theorem binTreeAux_instrSum_shift {r : ℕ}
    (regRet regTmp regVal : Fin r)
    (hRet : regRet.val < 2 ^ 5) (hTmp : regTmp.val < 2 ^ 5) (hVal : regVal.val < 2 ^ 5)
    (fuel idxBase basePC : ℕ) (leaves : List (Fin r × ℕ))
    (hne : leaves ≠ [])
    (hIdx : idxBase + leaves.length < 2 ^ 198)
    (hEnd : basePC + (binTreeAux regRet regTmp regVal fuel idxBase basePC leaves).length < 2 ^ 198)
    (hL : ∀ l ∈ leaves, l.2 < 2 ^ 198) :
    ((binTreeAux regRet regTmp regVal fuel idxBase basePC leaves).map ramInstrBits).sum + 841 ≤
      (leaves.map (fun l => 1259 + natFieldBits l.1.val)).sum :=
  have hRt := natFieldBits_le_of_lt_pow hRet
  have hTm := natFieldBits_le_of_lt_pow hTmp
  have hVl := natFieldBits_le_of_lt_pow hVal
  have h0 : natFieldBits 0 ≤ 2 := natFieldBits_le_of_lt_pow (k := 0) Nat.one_pos
  binTreeAux_instrSum_weighted regRet regTmp regVal (2 ^ 198) 841 (fun l => l.2 < 2 ^ 198)
    (fun l => 1259 + natFieldBits l.1.val)
    (fun mid lpc hm hl => by
      have := natFieldBits_le_of_lt_pow hm; have := natFieldBits_le_of_lt_pow hl
      simp only [List.map, List.sum_cons, List.sum_nil, ramInstrBits]; pm_omega)
    (fun l hl => by
      have := natFieldBits_le_of_lt_pow hl
      simp only [List.map, List.sum_cons, List.sum_nil, ramInstrBits]; pm_omega)
    (fun _ _ => by simp only [List.map, List.sum_cons, List.sum_nil, ramInstrBits]; pm_omega)
    fuel idxBase basePC leaves hne (by pm_omega) (by pm_omega) hL

/-- **Shifted-`fA` `compileAdvUnit` description-bit bound:**
for any `r_R` and `shift` with `22 + r_R + shift < 2 ^ 12` (covering `r_R = rChain = 2176` with
any `shift ≤ 1897`!), compiling an arbitrary `p_A : RAMProgram r_A` into `fAShift` preserves the
exact `512 * (p_A.map ramInstrBits).sum + 456` upper bound (no extra `r_A` dependence). -/
theorem compileAdvUnit_instrSum_le_shifted {r_R shift r_A : ℕ}
    (hOff : 22 + r_R + shift < 2 ^ 12)
    (advBasePC qHandlerPC hHandlerPC faultPC : ℕ) (p_A : RAMProgram r_A)
    (hEnd : advBasePC + (compileAdvUnit (fAShift (r_R := r_R) (shift := shift) (r_A := r_A))
      regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
      advBasePC qHandlerPC hHandlerPC faultPC p_A).length < 2 ^ 198)
    (hQH : qHandlerPC < 2 ^ 198)
    (hHH : hHandlerPC < 2 ^ 198)
    (hFl : faultPC < 2 ^ 198) :
    ((compileAdvUnit (fAShift (r_R := r_R) (shift := shift) (r_A := r_A))
        regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
        advBasePC qHandlerPC hHandlerPC faultPC p_A).map ramInstrBits).sum ≤
      512 * (p_A.map ramInstrBits).sum + 456 := by
  let embA := fAShift (r_R := r_R) (shift := shift) (r_A := r_A)
  let qSites := advQuerySitesAux 0 p_A
  let hSites := advHaltSitesAux 0 p_A
  let qStubsBase := advBasePC + p_A.length + 1
  let hStubsBase := qStubsBase + 5 * qSites.length
  let dispBase := hStubsBase + 3 * hSites.length
  let leaves := advDispLeaves embA advBasePC qSites
  have hLenEq : (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
      advBasePC qHandlerPC hHandlerPC faultPC p_A).length =
      (p_A.length + 1) + 5 * qSites.length + 3 * hSites.length +
        (binTreeAux regRetIdx regTmp1 regSrcB (advDispFuel qSites.length) 0 dispBase leaves).length := by
    simp [compileAdvUnit, qSites, hSites, qStubsBase, hStubsBase, dispBase, leaves,
      compileAdvBodyAux_length, compileQueryStubsAux_length, compileHaltStubs_length]
    pm_omega
  rw [hLenEq] at hEnd
  have hFltB := natFieldBits_le_of_lt_pow hFl
  have hQHB := natFieldBits_le_of_lt_pow hQH
  have hHHB := natFieldBits_le_of_lt_pow hHH
  have hSys12 : ∀ (k : ℕ) (hk : k < 22), natFieldBits (sysReg (r_R := r_R) (r_A := shift + r_A) k hk).val ≤ 12 :=
    fun k hk => natFieldBits_le_of_lt_pow (sysReg_lt_32 k hk)
  have hAP : natFieldBits (regAPtr (r_R := r_R) (r_A := shift + r_A)).val ≤ 12 := hSys12 10 (by decide)
  have hAL : natFieldBits (regALen (r_R := r_R) (r_A := shift + r_A)).val ≤ 12 := hSys12 11 (by decide)
  have hAO : natFieldBits (regAOut (r_R := r_R) (r_A := shift + r_A)).val ≤ 12 := hSys12 12 (by decide)
  have hRT : natFieldBits (regRetIdx (r_R := r_R) (r_A := shift + r_A)).val ≤ 12 := hSys12 13 (by decide)
  have hT1 : natFieldBits (regTmp1 (r_R := r_R) (r_A := shift + r_A)).val ≤ 12 := hSys12 16 (by decide)
  have hSB : natFieldBits (regSrcB (r_R := r_R) (r_A := shift + r_A)).val ≤ 12 := hSys12 20 (by decide)
  have hEmb : ∀ k : Fin r_A, natFieldBits (embA k).val ≤ natFieldBits k.val + 26 :=
    natFieldBits_fAShift_le (r_R := r_R) (shift := shift) (r_A := r_A) hOff
  let fQ : ℕ × Fin r_A × Fin r_A × Fin r_A × Fin r_A → ℕ := fun s =>
    2551 + natFieldBits s.2.1.val + natFieldBits s.2.2.1.val +
      natFieldBits s.2.2.2.1.val + natFieldBits s.2.2.2.2.val
  let fH : ℕ × Fin r_A × Fin r_A → ℕ := fun s =>
    486 + natFieldBits s.2.1.val + natFieldBits s.2.2.val
  have hQMapShift : ∀ (pc₁ pc₂ : ℕ) (ys : List (RAMInstr r_A)),
      ((advQuerySitesAux pc₁ ys).map fQ).sum = ((advQuerySitesAux pc₂ ys).map fQ).sum := fun pc₁ pc₂ ys => by
    induction ys generalizing pc₁ pc₂ with
    | nil => rfl
    | cons y rest ih => cases y <;> simp [advQuerySitesAux, fQ, ih (pc₁ + 1) (pc₂ + 1)]
  have hHMapShift : ∀ (pc₁ pc₂ : ℕ) (ys : List (RAMInstr r_A)),
      ((advHaltSitesAux pc₁ ys).map fH).sum = ((advHaltSitesAux pc₂ ys).map fH).sum := fun pc₁ pc₂ ys => by
    induction ys generalizing pc₁ pc₂ with
    | nil => rfl
    | cons y rest ih => cases y <;> simp [advHaltSitesAux, fH, ih (pc₁ + 1) (pc₂ + 1)]
  have hBodyQ : ∀ (qOrd hOrd : ℕ) (xs : List (RAMInstr r_A)),
      qStubsBase + 5 * (qOrd + (advQuerySitesAux 0 xs).length) ≤ hStubsBase →
      hStubsBase + 3 * (hOrd + (advHaltSitesAux 0 xs).length) ≤ dispBase →
      sumBits (compileAdvBodyAux embA advBasePC qStubsBase hStubsBase faultPC p_A.length qOrd hOrd xs) +
        ((advQuerySitesAux 0 xs).map fQ).sum + ((advHaltSitesAux 0 xs).map fH).sum ≤
        512 * sumBits xs + 402 := by
    intro qOrd hOrd xs
    induction xs generalizing qOrd hOrd with
    | nil => intro _ _; simp only [compileAdvBodyAux, advQuerySitesAux, advHaltSitesAux, List.map, List.sum_cons, List.sum_nil, ramInstrBits]; pm_omega
    | cons instr rest ih =>
        intro hQB hHB
        have hSafeT : ∀ t, natFieldBits (if t < p_A.length then advBasePC + t else faultPC) ≤ 398 := fun t => by
          split_ifs with ht; exact natFieldBits_le_of_lt_pow (show advBasePC + t < 2 ^ 198 by pm_omega); exact hFltB
        let qOrd' := match instr with | .query _ _ _ _ => qOrd + 1 | _ => qOrd
        let hOrd' := match instr with | .halt _ _ => hOrd + 1 | _ => hOrd
        have ih' := ih qOrd' hOrd'
          (by have := advQuerySitesAux_len_shift 1 0 rest; cases instr <;> simp only [qOrd', advQuerySitesAux, Nat.zero_add, List.length_cons] at hQB ⊢ <;> pm_omega)
          (by have := advHaltSitesAux_len_shift 1 0 rest; cases instr <;> simp only [hOrd', advHaltSitesAux, Nat.zero_add, List.length_cons] at hHB ⊢ <;> pm_omega)
        have h6 := ramInstrBits_ge_six instr
        have hStep0 (a : ℕ) (h : a ≤ 512 * ramInstrBits instr) :
            a + sumBits (compileAdvBodyAux embA advBasePC qStubsBase hStubsBase faultPC p_A.length qOrd' hOrd' rest) +
            ((advQuerySitesAux 1 rest).map fQ).sum + ((advHaltSitesAux 1 rest).map fH).sum ≤
            512 * (ramInstrBits instr + sumBits rest) + 402 := by
          rw [hQMapShift 1 0 rest, hHMapShift 1 0 rest]; pm_omega
        cases instr with
        | const d _ =>
            have := hEmb d; exact hStep0 _ (by simp only [ramInstrBits] at h6 ⊢; pm_omega)
        | copy d s | load d s | store d s | rand d s =>
            have := hEmb d; have := hEmb s; exact hStep0 _ (by simp only [ramInstrBits] at h6 ⊢; pm_omega)
        | bin _ d j₁ j₂ =>
            have := hEmb d; have := hEmb j₁; have := hEmb j₂; exact hStep0 _ (by simp only [ramInstrBits] at h6 ⊢; pm_omega)
        | jump t =>
            have := hSafeT t; exact hStep0 _ (by simp only [ramInstrBits] at h6 ⊢; pm_omega)
        | branch cnd t =>
            have := hSafeT t
            cases cnd with
            | eq i j | lt i j =>
                have := hEmb i; have := hEmb j; exact hStep0 _ (by simp only [mapCond, ramInstrBits] at h6 ⊢; pm_omega)
        | «macro» _ _ _ _ _ => exact hStep0 _ (by simp only [ramInstrBits] at h6 ⊢; pm_omega)
        | query _ _ _ _ =>
            simp only [advQuerySitesAux, advQuerySitesAux_len_shift 1 0 rest, Nat.zero_add, List.length_cons] at hQB
            have := natFieldBits_le_of_lt_pow (show qStubsBase + 5 * qOrd < 2 ^ 198 by pm_omega)
            simp only [compileAdvBodyAux, advQuerySitesAux, advHaltSitesAux, hQMapShift 1 0 rest,
              hHMapShift 1 0 rest, Nat.zero_add, List.map_cons, List.sum_cons, fQ, ramInstrBits, qOrd', hOrd'] at ih' h6 ⊢
            pm_omega
        | halt _ _ =>
            simp only [advHaltSitesAux, advHaltSitesAux_len_shift 1 0 rest, Nat.zero_add, List.length_cons] at hHB
            have := natFieldBits_le_of_lt_pow (show hStubsBase + 3 * hOrd < 2 ^ 198 by pm_omega)
            simp only [compileAdvBodyAux, advQuerySitesAux, advHaltSitesAux, hQMapShift 1 0 rest,
              hHMapShift 1 0 rest, Nat.zero_add, List.map_cons, List.sum_cons, fH, ramInstrBits, qOrd', hOrd'] at ih' h6 ⊢
            pm_omega
  have hQStubs : ∀ (k₀ : ℕ) (sites : List (ℕ × Fin r_A × Fin r_A × Fin r_A × Fin r_A)),
      k₀ + sites.length < 2 ^ 198 →
      ((compileQueryStubsAux embA regAPtr regALen regAOut regRetIdx qHandlerPC k₀ sites).map ramInstrBits).sum ≤
        (sites.map (fun s => 946 + natFieldBits s.2.1.val + natFieldBits s.2.2.1.val + natFieldBits s.2.2.2.1.val)).sum := by
    intro k₀ sites; induction sites generalizing k₀ with
    | nil => intro _; simp [compileQueryStubsAux]
    | cons s rest ih =>
        rcases s with ⟨pc, ptr, len, out, outLen⟩
        intro hK; simp only [List.length_cons] at hK
        have := natFieldBits_le_of_lt_pow (show k₀ < 2 ^ 198 by pm_omega)
        have := hEmb ptr; have := hEmb len; have := hEmb out; have ih' := ih (k₀ + 1) (by pm_omega)
        simp only [compileQueryStubsAux, compileQueryStub, List.map_append, List.sum_append,
          List.map, List.sum_cons, List.sum_nil, ramInstrBits] at ih' ⊢; pm_omega
  have hHStubs : ∀ (sites : List (ℕ × Fin r_A × Fin r_A)),
      ((compileHaltStubs embA regAPtr regALen hHandlerPC sites).map ramInstrBits).sum ≤
        (sites.map (fun s => 486 + natFieldBits s.2.1.val + natFieldBits s.2.2.val)).sum := fun sites => by
    induction sites with
    | nil => simp [compileHaltStubs]
    | cons s rest ih =>
        rcases s with ⟨pc, ptr, len⟩
        have := hEmb ptr; have := hEmb len
        simp only [compileHaltStubs, compileHaltStub, List.map_append, List.sum_append,
          List.map, List.sum_cons, List.sum_nil, ramInstrBits] at ih ⊢; pm_omega
  have hSitePCLt : ∀ (pc₀ : ℕ) (xs : List (RAMInstr r_A)), ∀ s ∈ advQuerySitesAux pc₀ xs, s.1 < pc₀ + xs.length := by
    intro pc₀ xs; induction xs generalizing pc₀ with
    | nil => intro s hs; simp [advQuerySitesAux] at hs
    | cons x rest ih =>
        intro s hs; cases x with
        | query _ _ _ _ =>
            rcases List.mem_cons.1 hs with rfl | hs'; simp; have := ih (pc₀ + 1) s hs'; simp only [List.length_cons]; pm_omega
        | _ => have := ih (pc₀ + 1) s hs; simp only [List.length_cons]; pm_omega
  have hTree : ((binTreeAux regRetIdx regTmp1 regSrcB (advDispFuel qSites.length) 0 dispBase leaves).map ramInstrBits).sum ≤
      (qSites.map (fun s => 1285 + natFieldBits s.2.2.2.2.val)).sum + 54 := by
    by_cases hne : leaves = []
    · rw [hne]; have : natFieldBits 0 ≤ 2 := natFieldBits_le_of_lt_pow (k := 0) Nat.one_pos
      simp only [binTreeAux, List.map, List.sum_cons, List.sum_nil, ramInstrBits]; pm_omega
    · have hBT := binTreeAux_instrSum_shift regRetIdx regTmp1 regSrcB
        (sysReg_lt_32 13 (by decide)) (sysReg_lt_32 16 (by decide)) (sysReg_lt_32 20 (by decide))
        (advDispFuel qSites.length) 0 dispBase leaves hne (by simp [leaves, advDispLeaves]; pm_omega) (by pm_omega)
        (fun l hl => by obtain ⟨⟨pc, _⟩, hs, rfl⟩ := List.mem_map.1 hl; have := hSitePCLt 0 p_A _ hs; dsimp only at this ⊢; pm_omega)
      have hMapLe : (leaves.map (fun l => 1259 + natFieldBits l.1.val)).sum ≤
          (qSites.map (fun s => 1285 + natFieldBits s.2.2.2.2.val)).sum := by
        dsimp only [leaves, advDispLeaves]; rw [List.map_map]; clear hBT hne hBodyQ hQStubs hHStubs
        induction qSites with
        | nil => simp
        | cons s rest ih =>
            rcases s with ⟨pc, ptr, len, out, outLen⟩
            have := hEmb outLen
            simp only [List.map_cons, Function.comp_apply, List.sum_cons]; pm_omega
      pm_omega
  have hQComb : (qSites.map (fun s => 946 + natFieldBits s.2.1.val + natFieldBits s.2.2.1.val + natFieldBits s.2.2.2.1.val)).sum +
      (qSites.map (fun s => 1285 + natFieldBits s.2.2.2.2.val)).sum ≤
      (qSites.map fQ).sum := by
    clear hBodyQ hQStubs hHStubs hTree
    induction qSites with | nil => simp | cons _ _ ih => simp only [fQ, List.map_cons, List.sum_cons] at ih ⊢; pm_omega
  have hB0 := hBodyQ 0 0 p_A (by simp [qStubsBase, hStubsBase, qSites])
    (by simp [hStubsBase, dispBase, hSites])
  have hQS0 := hQStubs 0 qSites (by pm_omega)
  have hHS0 := hHStubs hSites
  dsimp only [compileAdvUnit]
  dsimp only [embA, qSites, hSites, qStubsBase, hStubsBase, dispBase, leaves, fQ, fH] at hB0 hQS0 hHS0 hTree hQComb
  list_sum_solve

end ShiftedAdvUnitBits

end Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight
